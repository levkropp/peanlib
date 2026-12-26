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



open Peanis
namespace CompactPA
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
abbrev Key := List Bool

/-- Untrusted topological hint rows. Only PA rules, no hole/ACA0 or
embedded Lean proof. Child bit keys index earlier validated results. -/
inductive Hint where
 | hyp
 | law (l : Law)
 | intro (body : Key)
 | app (a : Form) (f x : Key)
 | dne (d : Key)
 | genN (d : Key)
 | specN (p : Form) (t : Term) (d : Key)
 | subst (p : Form) (a b : Term) (e d : Key)
 | ind (p : Form)
 deriving Repr
structure Row where
 key : Key
 ctx : List Form
 goal : Form
 hint : Hint
structure Result where
 ctx : List Form
 goal : Form
 certificate : Proof

/-- A direct, persistent binary trie rather than axiom-dependent library
array invariants. Node keys are entire bit paths, never a hash. -/
inductive Store where
 | empty
 | branch (slot : Option Result) (zero one : Store)

def lookup : Key → Store → Option Result
 | _, .empty => none
 | [], .branch x _ _ => x
 | false::k, .branch _ l _ => lookup k l
 | true::k, .branch _ _ r => lookup k r

def put : Key → Store → Result → Store
 | [], .empty, x => .branch (some x) .empty .empty
 | [], .branch _ l r, x => .branch (some x) l r
 | false::k, .empty, x => .branch none (put k .empty x) .empty
 | true::k, .empty, x => .branch none .empty (put k .empty x)
 | false::k, .branch y l r, x => .branch y (put k l x) r
 | true::k, .branch y l r, x => .branch y l (put k r x)

def Valid (x : Result) : Prop := check .pa x.ctx x.goal x.certificate = true
def ValidSlot : Option Result → Prop
 | none => True
 | some x => Valid x
def Good : Store → Prop
 | .empty => True
 | .branch slot l r => ValidSlot slot ∧ Good l ∧ Good r

theorem lookup_good {xs : Store} (g : Good xs) {k n} (h : lookup k xs = some n) : Valid n := by
 induction k generalizing xs with
 | nil =>
   cases xs with
   | empty => cases h
   | branch slot l r =>
     cases slot with
     | none => cases h
     | some x =>
       change some x = some n at h
       cases h
       exact g.1
 | cons k ks ih =>
   cases xs with
   | empty => cases h
   | branch slot l r =>
     cases k with
     | false => exact ih g.2.1 h
     | true => exact ih g.2.2 h

theorem put_good (xs : Store) (g : Good xs) (k : Key) (x : Result) (hx : Valid x) :
 Good (put k xs x) := by
 induction k generalizing xs with
 | nil =>
   cases xs with
   | empty => exact ⟨hx,True.intro,True.intro⟩
   | branch slot l r => exact ⟨hx,g.2⟩
 | cons b ks ih =>
   cases b with
   | false =>
     cases xs with
     | empty => exact ⟨True.intro,ih .empty True.intro,True.intro⟩
     | branch slot l r => exact ⟨g.1, ih l g.2.1,g.2.2⟩
   | true =>
     cases xs with
     | empty => exact ⟨True.intro,True.intro,ih .empty True.intro⟩
     | branch slot l r => exact ⟨g.1,g.2.1,ih r g.2.2⟩

theorem put_here (xs : Store) (k : Key) (x : Result) : lookup k (put k xs x) = some x := by
 induction k generalizing xs with
 | nil => cases xs <;> rfl
 | cons b ks ih =>
   cases xs <;> cases b <;> exact ih _

theorem lookup_empty (k : Key) : lookup k .empty = none := by
 cases k with
 | nil => rfl
 | cons b k => cases b <;> rfl

theorem put_other (xs : Store) (k q : Key) (x : Result) (h : k ≠ q) :
 lookup q (put k xs x) = lookup q xs := by
 induction k generalizing xs q with
 | nil =>
   cases q with
   | nil => exact False.elim (h rfl)
   | cons c qs =>
     cases xs with
     | empty => cases c <;> exact lookup_empty qs
     | branch slot l r => cases c <;> rfl
 | cons b ks ih =>
   cases q with
   | nil => cases xs <;> cases b <;> rfl
   | cons c qs =>
     cases b <;> cases c
     · have ne : ks ≠ qs := fun e => h (congrArg (List.cons false) e)
       cases xs with
       | empty => exact (ih .empty qs ne).trans (lookup_empty qs)
       | branch slot l r => exact ih l qs ne
     · cases xs with
       | empty => exact lookup_empty qs
       | branch slot l r => rfl
     · cases xs with
       | empty => exact lookup_empty qs
       | branch slot l r => rfl
     · have ne : ks ≠ qs := fun e => h (congrArg (List.cons true) e)
       cases xs with
       | empty => exact (ih .empty qs ne).trans (lookup_empty qs)
       | branch slot l r => exact ih r qs ne

def use (xs : Store) (i : Key) (g : List Form) (p : Form) : Option Proof := do
 let n ← lookup i xs
 if decide (n.ctx = g ∧ n.goal = p) then some n.certificate else none

def gate (b : Bool) (x : Option Proof) : Option Proof :=
 if b then x else none
def one (x : Option Proof) (f : Proof → Proof) : Option Proof := x.map f
def two (x y : Option Proof) (f : Proof → Proof → Proof) : Option Proof := do
 let a ← x
 let b ← y
 return f a b

def derive (xs : Store) (r : Row) : Option Proof :=
 let g := r.ctx
 let p := r.goal
 match r.hint with
 | .hyp => gate (check .pa g p .hyp) (some .hyp)
 | .law l => gate (check .pa g p (.law l)) (some (.law l))
 | .intro d => match p with
   | .imp a b => gate (Theory.pa.permits a) (one (use xs d (a::g) b) Proof.intro)
   | .bot | .eq .. | .mem .. | .allN .. | .allS .. => none
 | .app a f x => gate (Theory.pa.permits a)
     (two (use xs f g (.imp a p)) (use xs x g a) (Proof.app a))
 | .dne d => one (use xs d g p.neg.neg) Proof.dne
 | .genN d => match p with
   | .allN q => one (use xs d (g.map Form.upN) q) Proof.genN
   | .bot | .eq .. | .mem .. | .imp .. | .allS .. => none
 | .specN q t d => gate (Theory.pa.permits q && decide (p = q.atN t))
     (one (use xs d g (.allN q)) (Proof.specN q t))
 | .subst q a b e d => gate (Theory.pa.permits q && decide (p = q.atN b))
     (two (use xs e g (.eq a b)) (use xs d g (q.atN a)) (Proof.subst q a b))
 | .ind q => gate (check .pa g p (.ind q)) (some (.ind q))

theorem use_sound {xs : Store} (good : Good xs) {i g p d}
 (h : use xs i g p = some d) : check .pa g p d = true := by
 unfold use at h
 cases hn : lookup i xs with
 | none => rw [hn] at h; cases h
 | some n =>
   rw [hn] at h
   change (if decide (n.ctx=g ∧ n.goal=p) then some n.certificate else none) = some d at h
   cases hb : decide (n.ctx=g ∧ n.goal=p) with
   | false => rw [hb] at h; cases h
   | true =>
     rw [hb] at h
     change some n.certificate = some d at h
     cases h
     have eqs : n.ctx = g ∧ n.goal = p := of_decide_eq_true hb
     have hv : check .pa n.ctx n.goal n.certificate = true := lookup_good good hn
     rw [eqs.1,eqs.2] at hv
     exact hv

theorem gate_some {b x d} (h : gate b x = some d) : b = true ∧ x = some d := by
 cases b with
 | false => cases h
 | true => exact ⟨rfl,h⟩
theorem one_some {x f d} (h : one x f = some d) : ∃ e, x = some e ∧ d = f e := by
 cases x with
 | none => cases h
 | some e =>
   change some (f e) = some d at h
   cases h
   exact ⟨e,rfl,rfl⟩
theorem two_some {x y f d} (h : two x y f = some d) :
 ∃ a b, x = some a ∧ y = some b ∧ d = f a b := by
 cases x with
 | none => cases h
 | some a => cases y with
   | none => cases h
   | some b =>
     change some (f a b) = some d at h
     cases h
     exact ⟨a,b,rfl,rfl,rfl⟩
theorem splitAnd {a b : Bool} (h : (a && b)=true) : a=true ∧ b=true := by
 cases a <;> cases b
 · cases h
 · cases h
 · cases h
 · exact ⟨rfl,rfl⟩

theorem derive_sound {xs : Store} (good : Good xs) {r d}
 (h : derive xs r = some d) : check .pa r.ctx r.goal d = true := by
 rcases r with ⟨k,g,p,rule⟩
 cases rule with
 | hyp =>
   have hs := gate_some h
   cases hs.2
   exact hs.1
 | law l =>
   have hs := gate_some h
   cases hs.2
   exact hs.1
 | intro i =>
   cases p with
   | bot => cases h
   | eq x y => cases h
   | mem x s => cases h
   | allN p => cases h
   | allS p => cases h
   | imp a b =>
     have hs := gate_some h
     obtain ⟨e,he,rfl⟩ := one_some hs.2
     change (Theory.pa.permits a && check .pa (a::g) b e) = true
     rw [hs.1,use_sound good he];rfl
 | app a f x =>
   have hs := gate_some h
   obtain ⟨u,v,hu,hv,rfl⟩ := two_some hs.2
   change (Theory.pa.permits a && check .pa g (.imp a p) u && check .pa g a v) = true
   rw [hs.1,use_sound good hu,use_sound good hv];rfl
 | dne i =>
   obtain ⟨e,he,rfl⟩ := one_some h
   change check .pa g p.neg.neg e = true
   exact use_sound good he
 | genN i =>
   cases p with
   | bot => cases h
   | eq x y => cases h
   | mem x s => cases h
   | imp a b => cases h
   | allS q => cases h
   | allN q =>
     obtain ⟨e,he,rfl⟩ := one_some h
     change check .pa (g.map Form.upN) q e = true
     exact use_sound good he
 | specN q t i =>
   have hs := gate_some h
   obtain ⟨e,he,rfl⟩ := one_some hs.2
   have hguard := splitAnd hs.1
   change (Theory.pa.permits q && decide (p = q.atN t) && check .pa g (.allN q) e) = true
   rw [hguard.1,hguard.2,use_sound good he];rfl
 | subst q a b i j =>
   have hs := gate_some h
   obtain ⟨u,v,hu,hv,rfl⟩ := two_some hs.2
   have hguard := splitAnd hs.1
   change (Theory.pa.permits q && decide (p = q.atN b) && check .pa g (.eq a b) u && check .pa g (q.atN a) v) = true
   rw [hguard.1,hguard.2,use_sound good hu,use_sound good hv];rfl
 | ind q =>
   have hs := gate_some h
   cases hs.2
   exact hs.1

def build : List Row → Store → Option Store
 | [], xs => some xs
 | r::rs, xs => do
   if (lookup r.key xs).isSome then none else
     let d ← derive xs r
     build rs (put r.key xs ⟨r.ctx,r.goal,d⟩)

theorem build_sound (rows : List Row) (xs : Store) (good : Good xs) {ys}
 (h : build rows xs = some ys) : Good ys := by
 induction rows generalizing xs with
 | nil =>
   change some xs = some ys at h
   cases h
   exact good
 | cons r rs ih =>
   unfold build at h
   cases hk : (lookup r.key xs).isSome with
   | true => rw [hk] at h; cases h
   | false =>
     rw [hk] at h
     change ((derive xs r).bind (fun d => build rs (put r.key xs ⟨r.ctx,r.goal,d⟩))) = some ys at h
     cases hd : derive xs r with
     | none => rw [hd] at h; cases h
     | some d =>
       rw [hd] at h
       change build rs (put r.key xs ⟨r.ctx,r.goal,d⟩) = some ys at h
       exact ih _ (put_good xs good r.key ⟨r.ctx,r.goal,d⟩ (derive_sound good hd)) h

def lastKey : List Row → Option Key
 | [] => none
 | r::rs => match lastKey rs with
   | none => some r.key
   | some k => some k

def verified (p : Form) (rows : List Row) (root : Key) : Option Proof := do
 if decide (lastKey rows = some root) then
   let xs ← build rows .empty
   gate (p.scoped 0 0 && Theory.pa.permits p) (use xs root [] p)
 else none

theorem verify_sound {p rows root d}
 (h : verified p rows root = some d) : accept .pa p d = true := by
 unfold verified at h
 cases hk : decide (lastKey rows=some root) with
 | false => rw [hk] at h; cases h
 | true =>
   rw [hk] at h
   change ((build rows .empty).bind (fun xs => gate (p.scoped 0 0 && Theory.pa.permits p) (use xs root [] p))) = some d at h
   cases hb : build rows .empty with
   | none => rw [hb] at h; cases h
   | some xs =>
     rw [hb] at h
     have hs := gate_some h
     have hd := use_sound (build_sound rows .empty True.intro hb) hs.2
     change (p.scoped 0 0 && Theory.pa.permits p && check .pa [] p d) = true
     rw [hs.1,hd];rfl

theorem verify_derives {p rows root d}
 (h : verified p rows root = some d) : Derives .pa [] p :=
 (accept_iff.mp ⟨d,verify_sound h⟩).2.2

theorem verify_holds {p rows root d}
 (h : verified p rows root = some d) (ρ : Env) : Holds ρ p :=
 accept_sound (verify_sound h) ρ

end CompactPA


namespace CompactPlanTable
open Lean

def nilFor (n : Name) : Expr := mkApp (mkConst `List.nil [.zero]) (mkConst n)
def consFor (n : Name) : Expr := mkApp (mkConst `List.cons [.zero]) (mkConst n)

/-- Constructor-only shared data elaborator. No evaluation or proof
construction. All references must be prior. Kernel checks types. -/
def resolve : String → Option Expr
 | "v"=>some (mkConst `Peanis.Term.var)
 | "z"=>some (mkConst `Peanis.Term.zero)
 | "s"=>some (mkConst `Peanis.Term.succ)
 | "+"=>some (mkConst `Peanis.Term.add)
 | "*"=>some (mkConst `Peanis.Term.mul)
 | "bot"=>some (mkConst `Peanis.Form.bot)
 | "="=>some (mkConst `Peanis.Form.eq)
 | "in"=>some (mkConst `Peanis.Form.mem)
 | "imp"=>some (mkConst `Peanis.Form.imp)
 | "all"=>some (mkConst `Peanis.Form.allN)
 | "allS"=>some (mkConst `Peanis.Form.allS)
 | "refl"=>some (mkConst `Peanis.Law.refl)
 | "inj"=>some (mkConst `Peanis.Law.injective)
 | "nz"=>some (mkConst `Peanis.Law.nonzero)
 | "add0"=>some (mkConst `Peanis.Law.addZero)
 | "addS"=>some (mkConst `Peanis.Law.addSucc)
 | "mul0"=>some (mkConst `Peanis.Law.mulZero)
 | "mulS"=>some (mkConst `Peanis.Law.mulSucc)
 | "b0"=>some (mkConst `Bool.false)
 | "b1"=>some (mkConst `Bool.true)
 | "kn"=>some (nilFor `Bool)
 | "kc"=>some (consFor `Bool)
 | "cn"=>some (nilFor `Peanis.Form)
 | "cc"=>some (consFor `Peanis.Form)
 | "rn"=>some (nilFor `CompactPA.Row)
 | "rc"=>some (consFor `CompactPA.Row)
 | "hyp"=>some (mkConst `CompactPA.Hint.hyp)
 | "law"=>some (mkConst `CompactPA.Hint.law)
 | "intro"=>some (mkConst `CompactPA.Hint.intro)
 | "mp"=>some (mkConst `CompactPA.Hint.app)
 | "dne"=>some (mkConst `CompactPA.Hint.dne)
 | "gen"=>some (mkConst `CompactPA.Hint.genN)
 | "spec"=>some (mkConst `CompactPA.Hint.specN)
 | "subst"=>some (mkConst `CompactPA.Hint.subst)
 | "ind"=>some (mkConst `CompactPA.Hint.ind)
 | "row"=>some (mkConst `CompactPA.Row.mk)
 | _=>none

def readTable (table : String) : Elab.Term.TermElabM Expr := do
 let mut nodes : Array Expr := #[]
 for line in table.splitOn "\n" do
   let op::args := line.splitOn " " | throwError "missing compact constructor"
   let some head := resolve op | throwError "unsupported compact constructor {op}"
   let mut e:=head
   for arg in args do
     if arg.startsWith "n" then
       let some n := (arg.drop 1).toString.toNat? | throwError "bad natural"
       e:=mkApp e (mkRawNatLit n)
     else
       let some i := arg.toNat? | throwError "bad compact reference"
       let some a := nodes[i]? | throwError "forward compact reference"
       e:=mkApp e a
   nodes:=nodes.push e
 let some e := nodes.back? | throwError "empty compact table"
 return e
elab "compact_plan_table% " table:str : term => readTable table.getString

end CompactPlanTable

namespace CompactHints
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
def rows : List CompactPA.Row := compact_plan_table% "kn
z
s 1
s 2
s 3
s 4
= 5 1
v n0
v n1
* 3 8
+ 9 2
* 10 10
= 7 11
imp 6 12
+ 2 7
= 14 5
bot
imp 15 16
all 17
imp 18 16
s 8
+ 20 7
= 21 5
imp 22 16
all 23
imp 24 16
* 5 7
+ 26 8
v n2
* 3 28
+ 29 2
* 30 30
= 27 31
imp 32 16
all 33
imp 34 16
imp 35 16
imp 25 36
imp 37 16
imp 19 38
imp 39 16
imp 13 40
imp 41 16
= 7 2
imp 42 43
all 44
all 45
= 14 31
imp 47 16
all 48
imp 49 16
= 14 11
imp 50 51
+ 31 7
= 53 2
imp 54 16
all 55
imp 56 16
= 7 1
imp 57 58
imp 59 16
imp 52 60
imp 61 16
s 5
s 63
s 64
s 65
* 66 7
= 67 8
imp 68 16
all 69
imp 70 16
imp 62 71
all 72
all 73
imp 74 16
imp 46 75
+ 67 2
= 11 77
imp 78 16
all 79
imp 80 16
all 81
* 3 7
+ 8 2
* 8 84
= 83 85
imp 86 16
all 87
imp 88 16
all 89
+ 7 7
= 85 91
imp 92 16
all 93
imp 94 16
all 95
= 84 91
imp 97 16
all 98
imp 99 16
= 8 91
imp 101 16
all 102
imp 103 16
imp 104 16
imp 100 105
imp 105 100
imp 107 16
imp 106 108
imp 109 16
all 110
+ 28 8
= 112 91
imp 113 16
all 114
imp 115 16
= 28 91
imp 117 16
all 118
imp 119 16
imp 120 104
imp 104 120
imp 122 16
imp 121 123
imp 124 16
imp 116 125
imp 125 116
imp 127 16
imp 126 128
imp 129 16
all 130
all 131
v n4
v n5
* 134 8
+ 133 135
v n3
* 134 7
+ 137 138
= 136 139
imp 140 16
all 141
imp 142 16
imp 143 16
all 144
imp 145 16
+ 133 28
+ 147 135
+ 137 28
+ 149 138
= 148 150
imp 151 16
all 152
imp 153 16
imp 154 16
all 155
imp 156 16
imp 146 157
all 158
all 159
all 160
all 161
imp 157 146
all 163
all 164
all 165
all 166
+ 137 9
+ 28 83
= 168 169
imp 170 16
all 171
imp 172 16
imp 173 16
all 174
imp 175 16
imp 176 125
imp 125 176
imp 178 16
imp 177 179
imp 180 16
all 181
all 182
= 2 91
imp 184 16
all 185
imp 186 16
imp 187 16
* 28 8
= 189 91
imp 190 16
all 191
imp 192 16
imp 120 16
imp 194 104
imp 193 195
imp 195 193
imp 197 16
imp 196 198
imp 199 16
all 200
all 201
= 3 1
= 7 28
imp 203 204
= 14 3
imp 206 16
all 207
imp 208 16
= 21 3
imp 210 16
all 211
imp 212 16
+ 83 8
= 214 137
imp 215 16
all 216
imp 217 16
imp 218 16
imp 213 219
imp 220 16
imp 209 221
imp 222 16
imp 205 223
imp 224 16
imp 225 43
all 226
= 7 8
imp 203 228
= 214 28
imp 230 16
all 231
imp 232 16
imp 233 16
imp 213 234
imp 235 16
imp 209 236
imp 237 16
imp 229 238
imp 239 16
imp 240 43
all 241
= 7 189
imp 203 243
* 137 28
= 214 245
imp 246 16
all 247
imp 248 16
imp 249 16
imp 213 250
imp 251 16
imp 209 252
imp 253 16
imp 244 254
imp 255 16
imp 256 43
all 257
imp 242 258
imp 227 259
all 260
all 261
v n6
* 263 8
+ 134 264
* 263 7
+ 133 266
= 265 267
imp 268 16
all 269
imp 270 16
imp 271 16
all 272
imp 273 16
+ 137 264
+ 28 266
= 275 276
imp 277 16
all 278
imp 279 16
imp 280 16
all 281
imp 282 16
* 134 137
+ 284 264
* 133 28
+ 286 266
= 285 287
imp 288 16
all 289
imp 290 16
imp 291 16
all 292
imp 293 16
imp 283 294
imp 274 295
all 296
all 297
all 298
all 299
all 300
* 28 133
+ 302 135
* 28 137
+ 304 138
= 303 305
imp 306 16
all 307
imp 308 16
imp 309 16
all 310
imp 311 16
imp 146 312
all 313
all 314
all 315
all 316
+ 286 135
+ 245 138
= 318 319
imp 320 16
all 321
imp 322 16
imp 323 16
all 324
imp 325 16
imp 146 326
all 327
all 328
all 329
all 330
imp 105 242
imp 242 105
imp 333 16
imp 332 334
imp 335 16
all 336
imp 240 58
all 338
imp 104 339
imp 339 104
imp 341 16
imp 340 342
imp 343 16
all 344
+ 133 189
* 28 7
+ 137 347
= 346 348
imp 349 16
all 350
imp 351 16
imp 352 16
all 353
imp 354 16
s 28
+ 356 7
= 357 8
imp 358 16
all 359
imp 360 16
= 8 1
= 7 137
imp 362 363
= 14 28
imp 365 16
all 366
imp 367 16
= 21 28
imp 369 16
all 370
imp 371 16
+ 347 8
= 373 133
imp 374 16
all 375
imp 376 16
imp 377 16
imp 372 378
imp 379 16
imp 368 380
imp 381 16
imp 364 382
imp 383 16
imp 384 204
all 385
imp 361 386
imp 355 387
all 388
all 389
all 390
imp 362 204
= 373 137
imp 393 16
all 394
imp 395 16
imp 396 16
imp 372 397
imp 398 16
imp 368 399
imp 400 16
imp 392 401
imp 402 16
= 347 137
imp 404 16
all 405
imp 406 16
imp 58 407
imp 407 58
imp 409 16
imp 408 410
imp 411 16
imp 403 412
all 413
all 414
all 415
imp 362 58
= 373 1
imp 418 16
all 419
imp 420 16
imp 421 16
imp 372 422
imp 423 16
imp 368 424
imp 425 16
imp 417 426
imp 427 16
imp 428 58
all 429
all 430
= 133 1
= 8 137
imp 432 433
= 14 134
imp 435 16
all 436
imp 437 16
= 357 134
imp 439 16
all 440
imp 441 16
+ 138 28
= 443 133
imp 444 16
all 445
imp 446 16
imp 447 16
imp 442 448
imp 449 16
imp 438 450
imp 451 16
imp 434 452
imp 453 16
imp 432 204
= 21 134
imp 456 16
all 457
imp 458 16
+ 138 8
= 460 137
imp 461 16
all 462
imp 463 16
imp 464 16
imp 459 465
imp 466 16
imp 438 467
imp 468 16
imp 455 469
imp 470 16
= 8 7
imp 274 472
imp 472 274
imp 474 16
imp 473 475
imp 476 16
imp 471 477
imp 454 478
all 479
all 480
all 481
all 482
all 483
* 1 8
+ 137 485
* 1 7
+ 28 487
= 486 488
imp 489 16
all 490
imp 491 16
imp 492 16
all 493
imp 494 16
imp 495 472
imp 472 495
imp 497 16
imp 496 498
imp 499 16
all 500
all 501
* 137 8
+ 28 503
* 137 7
+ 28 505
= 504 506
imp 507 16
all 508
imp 509 16
imp 510 16
all 511
imp 512 16
all 513
all 514
+ 137 135
+ 28 138
= 516 517
imp 518 16
all 519
imp 520 16
imp 521 16
all 522
imp 523 16
= 136 517
imp 525 16
all 526
imp 527 16
imp 528 16
all 529
imp 530 16
imp 524 531
imp 146 532
all 533
all 534
all 535
all 536
* 133 8
+ 137 538
* 133 7
+ 28 540
= 539 541
imp 542 16
all 543
imp 544 16
imp 545 16
all 546
imp 547 16
= 357 137
imp 549 16
all 550
imp 551 16
= 21 137
imp 553 16
all 554
imp 555 16
imp 556 472
imp 552 557
imp 548 558
all 559
all 560
all 561
+ 8 137
= 357 563
imp 564 16
all 565
imp 566 16
+ 28 7
= 568 8
imp 569 16
all 570
imp 571 16
imp 567 572
imp 548 573
all 574
all 575
all 576
+ 28 137
+ 578 7
= 579 8
imp 580 16
all 581
imp 582 16
imp 361 583
imp 548 584
all 585
all 586
all 587
+ 149 540
= 539 589
imp 590 16
all 591
imp 592 16
imp 593 16
all 594
imp 595 16
= 505 8
imp 597 16
all 598
imp 599 16
imp 596 600
imp 600 596
imp 602 16
imp 601 603
imp 604 16
all 605
all 606
all 607
= 347 8
imp 609 16
all 610
imp 611 16
+ 1 505
= 504 613
imp 614 16
all 615
imp 616 16
imp 617 16
all 618
imp 619 16
imp 612 620
all 621
all 622
+ 28 133
+ 624 135
+ 578 138
= 625 626
imp 627 16
all 628
imp 629 16
imp 630 16
all 631
imp 632 16
imp 146 633
all 634
all 635
all 636
all 637
imp 633 146
all 639
all 640
all 641
all 642
imp 58 16
imp 644 572
imp 612 645
all 646
all 647
= 14 8
imp 649 16
all 650
imp 651 16
= 568 189
imp 653 16
all 654
imp 655 16
imp 652 656
all 657
all 658
imp 403 16
all 660
imp 661 16
all 662
all 663
+ 189 7
= 665 137
imp 666 16
imp 556 667
imp 668 16
= 28 1
imp 670 363
= 14 137
imp 672 16
all 673
imp 674 16
+ 505 8
= 676 133
imp 677 16
all 678
imp 679 16
imp 680 16
imp 556 681
imp 682 16
imp 675 683
imp 684 16
imp 671 685
imp 686 16
imp 669 687
all 688
all 689
all 690
all 691
+ 133 505
= 504 693
imp 694 16
all 695
imp 696 16
imp 697 16
all 698
imp 699 16
imp 403 700
all 701
all 702
all 703
imp 670 362
= 21 133
imp 706 16
all 707
imp 708 16
+ 245 7
= 710 133
imp 711 16
imp 709 712
imp 713 16
imp 714 16
all 715
imp 716 16
imp 675 717
imp 718 16
imp 705 719
imp 720 16
imp 687 666
imp 721 722
all 723
all 724
all 725
all 726
imp 687 669
imp 721 728
imp 675 729
all 730
all 731
all 732
all 733
imp 669 16
all 735
imp 736 16
imp 368 737
imp 738 16
imp 417 739
imp 740 16
imp 741 16
all 742
imp 743 16
all 744
all 745
imp 669 721
all 747
all 748
all 749
all 750
imp 737 16
all 752
imp 753 16
imp 652 754
all 755
all 756
s 137
= 21 758
imp 759 16
all 760
imp 761 16
* 758 7
+ 763 8
= 764 28
imp 765 16
all 766
imp 767 16
imp 768 16
imp 762 769
imp 770 16
imp 771 16
all 772
imp 773 16
all 774
all 775
+ 28 538
+ 137 540
= 777 778
imp 779 16
all 780
imp 781 16
imp 782 16
all 783
imp 784 16
imp 548 785
all 786
all 787
all 788
imp 620 612
all 790
all 791
= 505 112
imp 793 16
all 794
imp 795 16
= 505 28
imp 797 16
all 798
imp 799 16
imp 796 800
imp 600 801
all 802
all 803
all 804
imp 796 600
imp 800 806
all 807
all 808
all 809
+ 8 7
= 811 1
imp 812 16
all 813
imp 814 16
imp 815 58
all 816
imp 644 43
imp 240 818
all 819
all 820
= 14 20
imp 822 16
all 823
imp 824 16
all 825
= 357 20
imp 827 16
all 828
imp 829 16
imp 830 572
all 831
all 832
= 83 8
imp 834 16
all 835
imp 836 16
imp 104 837
imp 837 104
imp 839 16
imp 838 840
imp 841 16
all 842
imp 670 433
+ 505 28
= 845 133
imp 846 16
all 847
imp 848 16
imp 849 16
imp 552 850
imp 851 16
imp 675 852
imp 853 16
imp 844 854
imp 855 16
imp 687 472
imp 856 857
all 858
all 859
all 860
all 861
+ 758 7
= 863 134
imp 864 16
all 865
imp 866 16
* 133 137
+ 868 28
= 869 134
imp 870 16
imp 867 871
imp 872 16
+ 538 7
= 874 134
imp 875 16
imp 459 876
imp 877 16
= 137 8
= 28 7
imp 880 16
imp 879 881
imp 882 16
imp 878 883
imp 873 884
all 885
all 886
all 887
all 888
all 889
all 890
s 133
+ 892 7
s 134
= 893 894
imp 895 16
all 896
imp 897 16
* 892 8
+ 899 137
= 900 134
* 892 7
+ 902 28
= 903 134
= 811 28
imp 905 16
all 906
imp 907 16
imp 904 908
imp 901 909
imp 898 910
all 911
all 912
all 913
all 914
all 915
all 916
imp 572 16
imp 918 372
all 919
all 920
s 7
= 8 922
imp 923 16
all 924
imp 925 16
imp 652 926
all 927
imp 908 472
imp 572 929
all 930
all 931
imp 472 16
imp 933 361
imp 572 934
all 935
all 936
imp 918 908
all 938
all 939
imp 644 926
all 941
imp 361 933
all 943
all 944
= 21 8
imp 946 16
all 947
imp 948 16
imp 949 16
all 950
imp 572 830
all 952
all 953
+ 137 8
+ 955 7
= 956 112
imp 957 16
all 958
imp 959 16
+ 137 7
= 961 28
imp 962 16
all 963
imp 964 16
imp 960 965
all 966
all 967
all 968
+ 133 7
= 970 137
imp 971 16
all 972
imp 973 16
+ 286 7
= 975 503
imp 976 16
all 977
imp 978 16
imp 572 979
imp 974 980
all 981
all 982
all 983
all 984
+ 147 7
= 986 955
imp 987 16
all 988
imp 989 16
imp 572 990
imp 974 991
all 992
all 993
all 994
all 995
= 961 8
imp 997 16
all 998
imp 999 16
imp 572 1000
imp 965 1001
all 1002
all 1003
all 1004
imp 472 572
all 1006
all 1007
= 811 20
imp 1009 16
all 1010
imp 1011 16
all 1012
+ 1 7
= 1014 8
imp 1015 16
all 1016
imp 1017 16
all 1018
= 811 8
imp 1020 16
all 1021
imp 1022 16
all 1023
* 8 7
= 1025 1
imp 1026 16
all 1027
imp 1028 16
all 1029
* 189 7
* 28 1025
= 1031 1032
all 1033
all 1034
all 1035
* 112 7
+ 347 1025
= 1037 1038
all 1039
all 1040
all 1041
* 28 811
+ 189 347
= 1043 1044
all 1045
all 1046
all 1047
* 7 8
= 1025 1049
all 1050
all 1051
* 20 7
+ 1025 7
= 1053 1054
all 1055
all 1056
* 2 7
= 1058 7
all 1059
* 7 2
= 1061 7
all 1062
= 487 1
all 1064
+ 7 28
+ 7 8
= 1066 1067
= 28 8
imp 1068 1069
all 1070
all 1071
all 1072
= 568 811
imp 1074 1069
all 1075
all 1076
all 1077
+ 28 811
+ 8 568
= 1079 1080
all 1081
all 1082
all 1083
+ 112 7
+ 568 8
= 1085 1086
all 1087
all 1088
all 1089
= 1085 1079
all 1091
all 1092
all 1093
= 811 1067
all 1095
all 1096
s 811
= 21 1098
all 1099
all 1100
= 1014 7
all 1102
cn
cc 1103 1104
cc 1101 1105
cc 1097 1106
cc 1094 1107
cc 1090 1108
cc 1084 1109
cc 1078 1110
cc 1073 1111
cc 1065 1112
cc 1063 1113
cc 1060 1114
cc 1057 1115
cc 1052 1116
cc 1048 1117
cc 1042 1118
cc 1036 1119
cc 1030 1120
cc 1024 1121
cc 1019 1122
cc 1013 1123
cc 1008 1124
cc 1005 1125
cc 996 1126
cc 985 1127
cc 969 1128
cc 954 1129
cc 951 1130
cc 945 1131
cc 942 1132
cc 940 1133
cc 937 1134
cc 932 1135
cc 928 1136
cc 921 1137
cc 917 1138
cc 891 1139
cc 862 1140
cc 843 1141
cc 833 1142
cc 826 1143
cc 821 1144
cc 817 1145
cc 810 1146
cc 805 1147
cc 792 1148
cc 789 1149
cc 776 1150
cc 757 1151
cc 751 1152
cc 746 1153
cc 734 1154
cc 727 1155
cc 704 1156
cc 692 1157
cc 664 1158
cc 659 1159
cc 648 1160
cc 643 1161
cc 638 1162
cc 623 1163
cc 608 1164
cc 588 1165
cc 577 1166
cc 562 1167
cc 537 1168
cc 515 1169
cc 502 1170
cc 484 1171
cc 431 1172
cc 416 1173
cc 391 1174
cc 345 1175
cc 337 1176
cc 331 1177
cc 317 1178
cc 301 1179
cc 262 1180
cc 202 1181
cc 188 1182
cc 183 1183
cc 167 1184
cc 162 1185
cc 132 1186
cc 111 1187
cc 96 1188
cc 90 1189
cc 82 1190
cc 46 1191
cc 74 1192
cc 76 1193
hyp
row 0 1194 76 1195
b1
kc 1197 0
row 1198 1194 46 1195
b0
kc 1200 1198
mp 46 0 1198
row 1201 1194 75 1202
kc 1197 1198
row 1204 1194 74 1195
kc 1200 1201
mp 74 1201 1204
row 1206 1194 16 1207
kc 1197 1201
imp 76 16
intro 1206
row 1209 1193 1210 1211
kc 1200 1204
imp 74 1210
intro 1209
row 1213 1192 1214 1215
kc 1197 1204
imp 71 16
cc 62 1192
cc 1218 1219
row 1217 1220 82 1195
kc 1200 1206
= 31 77
imp 1223 16
all 1224
imp 1225 16
spec 81 8 1217
row 1222 1220 1226 1227
kc 1197 1206
= 67 28
imp 1230 16
all 1231
imp 1232 16
imp 1233 16
* 3 137
+ 1235 2
* 1236 1236
= 14 1237
imp 1238 16
all 1239
imp 1240 16
+ 2 8
= 1242 31
imp 1241 1243
+ 1237 7
= 1245 2
imp 1246 16
all 1247
imp 1248 16
imp 1249 362
imp 1250 16
imp 1244 1251
imp 1252 16
cc 1253 1192
cc 1234 1254
cc 1223 1255
row 1229 1256 1234 1195
kc 1200 1209
cc 1232 1256
row 1258 1259 1232 1195
kc 1197 1209
spec 1231 7 1258
row 1261 1259 69 1262
kc 1200 1213
row 1264 1259 1073 1195
kc 1197 1213
* 66 28
+ 7 1267
= 1268 1067
= 1267 8
imp 1269 1270
all 1271
all 1272
spec 1072 67 1264
row 1266 1259 1273 1274
kc 1200 1217
* 66 8
+ 7 1277
= 1278 1066
= 1277 28
imp 1279 1280
all 1281
spec 1272 8 1266
row 1276 1259 1282 1283
kc 1197 1217
+ 2 67
= 1286 1242
imp 1287 68
spec 1281 2 1276
row 1285 1259 1288 1289
kc 1200 1222
imp 1244 16
cc 1292 1259
row 1291 1293 1253 1195
kc 1197 1222
cc 1244 1293
cc 1250 1296
row 1295 1297 1292 1195
kc 1200 1229
row 1299 1297 1244 1195
kc 1197 1229
mp 1244 1295 1299
row 1301 1297 16 1302
kc 1200 1258
intro 1301
row 1304 1296 1251 1305
kc 1197 1258
intro 1304
row 1307 1293 1252 1308
kc 1200 1261
mp 1252 1291 1307
row 1310 1293 16 1311
kc 1197 1261
imp 1292 16
intro 1310
row 1313 1259 1314 1315
kc 1200 1264
dne 1313
row 1317 1259 1244 1318
kc 1197 1264
cc 1240 1259
row 1320 1321 1240 1195
kc 1200 1266
= 1286 31
imp 1324 16
spec 1239 67 1320
row 1323 1321 1325 1326
kc 1197 1266
row 1328 1321 1223 1195
kc 1200 1276
= 31 31
refl 31
law 1332
row 1330 1321 1331 1333
kc 1197 1276
= 77 31
= 7 1237
subst 1337 31 77 1328 1330
row 1335 1321 1336 1338
kc 1200 1285
row 1340 1321 1084 1195
kc 1197 1285
spec 1083 7 1340
row 1342 1321 1083 1343
kc 1200 1291
+ 8 14
+ 2 811
= 1346 1347
all 1348
spec 1082 2 1342
row 1345 1321 1349 1350
kc 1197 1291
+ 7 91
+ 7 1353
+ 7 1354
+ 7 1355
+ 7 1356
+ 2 1357
+ 7 1358
+ 7 1357
+ 2 1360
= 1359 1361
spec 1348 1357 1345
row 1352 1321 1362 1363
kc 1200 1295
row 1365 1321 1084 1195
kc 1197 1295
spec 1083 7 1365
row 1367 1321 1083 1368
kc 1200 1299
spec 1082 2 1367
row 1370 1321 1349 1371
kc 1197 1299
+ 2 1356
+ 7 1374
= 1375 1358
spec 1348 1356 1370
row 1373 1321 1376 1377
kc 1200 1301
row 1379 1321 1084 1195
kc 1197 1301
spec 1083 7 1379
row 1381 1321 1083 1382
kc 1200 1304
spec 1082 2 1381
row 1384 1321 1349 1385
kc 1197 1304
+ 2 1355
+ 7 1388
= 1389 1374
spec 1348 1355 1384
row 1387 1321 1390 1391
kc 1200 1307
row 1393 1321 1084 1195
kc 1197 1307
spec 1083 7 1393
row 1395 1321 1083 1396
kc 1200 1310
spec 1082 2 1395
row 1398 1321 1349 1399
kc 1197 1310
+ 2 1354
+ 7 1402
= 1403 1388
spec 1348 1354 1398
row 1401 1321 1404 1405
kc 1200 1313
row 1407 1321 1084 1195
kc 1197 1313
spec 1083 7 1407
row 1409 1321 1083 1410
kc 1200 1317
spec 1082 2 1409
row 1412 1321 1349 1413
kc 1197 1317
+ 2 1353
+ 7 1416
= 1417 1402
spec 1348 1353 1412
row 1415 1321 1418 1419
kc 1200 1320
row 1421 1321 1084 1195
kc 1197 1320
spec 1083 7 1421
row 1423 1321 1083 1424
kc 1200 1323
spec 1082 2 1423
row 1426 1321 1349 1427
kc 1197 1323
+ 2 91
+ 7 1430
= 1431 1416
spec 1348 91 1426
row 1429 1321 1432 1433
kc 1200 1328
row 1435 1321 1084 1195
kc 1197 1328
spec 1083 7 1435
row 1437 1321 1083 1438
kc 1200 1330
spec 1082 2 1437
row 1440 1321 1349 1441
kc 1197 1330
+ 7 14
= 1444 1430
spec 1348 7 1440
row 1443 1321 1445 1446
kc 1200 1335
row 1448 1321 1097 1195
kc 1197 1335
spec 1096 7 1448
row 1450 1321 1096 1451
kc 1200 1340
+ 7 2
= 1454 14
spec 1095 2 1450
row 1453 1321 1455 1456
kc 1197 1340
+ 7 1454
= 1459 1459
refl 1459
law 1461
row 1458 1321 1460 1462
kc 1200 1342
= 1459 1444
+ 8 84
= 1466 811
subst 1467 1454 14 1453 1458
row 1464 1321 1465 1468
kc 1197 1342
row 1470 1321 1094 1195
kc 1200 1345
spec 1093 7 1470
row 1472 1321 1093 1473
kc 1197 1345
+ 8 8
+ 1476 7
+ 8 811
= 1477 1478
all 1479
spec 1092 7 1472
row 1475 1321 1480 1481
kc 1200 1352
+ 91 2
= 1484 1459
spec 1479 2 1475
row 1483 1321 1485 1486
kc 1197 1352
= 1484 1444
+ 1476 2
= 1490 7
subst 1491 1459 1444 1464 1483
row 1488 1321 1489 1492
kc 1200 1365
= 1484 1430
subst 1491 1444 1430 1443 1488
row 1494 1321 1495 1496
kc 1197 1365
+ 7 1484
= 1499 1499
refl 1499
law 1501
row 1498 1321 1500 1502
kc 1200 1367
= 1499 1431
+ 8 1490
= 1506 811
subst 1507 1484 1430 1494 1498
row 1504 1321 1505 1508
kc 1197 1367
row 1510 1321 1094 1195
kc 1200 1370
spec 1093 7 1510
row 1512 1321 1093 1513
kc 1197 1370
+ 8 1476
+ 1516 7
+ 8 1477
= 1517 1518
all 1519
spec 1092 91 1512
row 1515 1321 1520 1521
kc 1200 1373
+ 1353 2
= 1524 1499
spec 1519 2 1515
row 1523 1321 1525 1526
kc 1197 1373
= 1524 1431
+ 1516 2
= 1530 7
subst 1531 1499 1431 1504 1523
row 1528 1321 1529 1532
kc 1200 1379
= 1524 1416
subst 1531 1431 1416 1429 1528
row 1534 1321 1535 1536
kc 1197 1379
+ 7 1524
= 1539 1539
refl 1539
law 1541
row 1538 1321 1540 1542
kc 1200 1381
= 1539 1417
+ 8 1530
= 1546 811
subst 1547 1524 1416 1534 1538
row 1544 1321 1545 1548
kc 1197 1381
row 1550 1321 1094 1195
kc 1200 1384
spec 1093 7 1550
row 1552 1321 1093 1553
kc 1197 1384
+ 8 1516
+ 1556 7
+ 8 1517
= 1557 1558
all 1559
spec 1092 1353 1552
row 1555 1321 1560 1561
kc 1200 1387
+ 1354 2
= 1564 1539
spec 1559 2 1555
row 1563 1321 1565 1566
kc 1197 1387
= 1564 1417
+ 1556 2
= 1570 7
subst 1571 1539 1417 1544 1563
row 1568 1321 1569 1572
kc 1200 1393
= 1564 1402
subst 1571 1417 1402 1415 1568
row 1574 1321 1575 1576
kc 1197 1393
+ 7 1564
= 1579 1579
refl 1579
law 1581
row 1578 1321 1580 1582
kc 1200 1395
= 1579 1403
+ 8 1570
= 1586 811
subst 1587 1564 1402 1574 1578
row 1584 1321 1585 1588
kc 1197 1395
row 1590 1321 1094 1195
kc 1200 1398
spec 1093 7 1590
row 1592 1321 1093 1593
kc 1197 1398
+ 8 1556
+ 1596 7
+ 8 1557
= 1597 1598
all 1599
spec 1092 1354 1592
row 1595 1321 1600 1601
kc 1200 1401
+ 1355 2
= 1604 1579
spec 1599 2 1595
row 1603 1321 1605 1606
kc 1197 1401
= 1604 1403
+ 1596 2
= 1610 7
subst 1611 1579 1403 1584 1603
row 1608 1321 1609 1612
kc 1200 1407
= 1604 1388
subst 1611 1403 1388 1401 1608
row 1614 1321 1615 1616
kc 1197 1407
+ 7 1604
= 1619 1619
refl 1619
law 1621
row 1618 1321 1620 1622
kc 1200 1409
= 1619 1389
+ 8 1610
= 1626 811
subst 1627 1604 1388 1614 1618
row 1624 1321 1625 1628
kc 1197 1409
row 1630 1321 1094 1195
kc 1200 1412
spec 1093 7 1630
row 1632 1321 1093 1633
kc 1197 1412
+ 8 1596
+ 1636 7
+ 8 1597
= 1637 1638
all 1639
spec 1092 1355 1632
row 1635 1321 1640 1641
kc 1200 1415
+ 1356 2
= 1644 1619
spec 1639 2 1635
row 1643 1321 1645 1646
kc 1197 1415
= 1644 1389
+ 1636 2
= 1650 7
subst 1651 1619 1389 1624 1643
row 1648 1321 1649 1652
kc 1200 1421
= 1644 1374
subst 1651 1389 1374 1387 1648
row 1654 1321 1655 1656
kc 1197 1421
+ 7 1644
= 1659 1659
refl 1659
law 1661
row 1658 1321 1660 1662
kc 1200 1423
= 1659 1375
+ 8 1650
= 1666 811
subst 1667 1644 1374 1654 1658
row 1664 1321 1665 1668
kc 1197 1423
row 1670 1321 1094 1195
kc 1200 1426
spec 1093 7 1670
row 1672 1321 1093 1673
kc 1197 1426
+ 8 1636
+ 1676 7
+ 8 1637
= 1677 1678
all 1679
spec 1092 1356 1672
row 1675 1321 1680 1681
kc 1200 1429
+ 1357 2
= 1684 1659
spec 1679 2 1675
row 1683 1321 1685 1686
kc 1197 1429
= 1684 1375
+ 1676 2
= 1690 7
subst 1691 1659 1375 1664 1683
row 1688 1321 1689 1692
kc 1200 1435
= 1684 1358
subst 1691 1375 1358 1373 1688
row 1694 1321 1695 1696
kc 1197 1435
+ 7 1684
= 1699 1699
refl 1699
law 1701
row 1698 1321 1700 1702
kc 1200 1437
= 1699 1359
+ 8 1690
= 1706 811
subst 1707 1684 1358 1694 1698
row 1704 1321 1705 1708
kc 1197 1437
row 1710 1321 1094 1195
kc 1200 1440
spec 1093 7 1710
row 1712 1321 1093 1713
kc 1197 1440
+ 8 1676
+ 1716 7
+ 8 1677
= 1717 1718
all 1719
spec 1092 1357 1712
row 1715 1321 1720 1721
kc 1200 1443
+ 1360 2
= 1724 1699
spec 1719 2 1715
row 1723 1321 1725 1726
kc 1197 1443
= 1724 1359
+ 1716 2
= 1730 7
subst 1731 1699 1359 1704 1723
row 1728 1321 1729 1732
kc 1200 1448
= 1724 1361
subst 1731 1359 1361 1352 1728
row 1734 1321 1735 1736
kc 1197 1448
row 1738 1321 1060 1195
kc 1200 1450
spec 1059 7 1738
row 1740 1321 1059 1741
kc 1197 1450
+ 7 1058
= 1744 1744
refl 1744
law 1746
row 1743 1321 1745 1747
kc 1200 1453
= 1744 91
* 2 8
+ 8 1751
= 1752 811
subst 1753 1058 7 1740 1743
row 1749 1321 1750 1754
kc 1197 1453
row 1756 1321 1060 1195
kc 1200 1458
spec 1059 7 1756
row 1758 1321 1059 1759
kc 1197 1458
+ 1058 1058
= 1762 1762
refl 1762
law 1764
row 1761 1321 1763 1765
kc 1200 1464
= 1762 1744
+ 1751 1751
+ 7 1751
= 1769 1770
subst 1771 1058 7 1758 1761
row 1767 1321 1768 1772
kc 1197 1464
= 1762 91
= 1769 7
subst 1776 1744 91 1749 1767
row 1774 1321 1775 1777
kc 1200 1470
row 1779 1321 1042 1195
kc 1197 1470
* 1242 7
+ 1058 1025
= 1782 1783
all 1784
all 1785
spec 1041 2 1779
row 1781 1321 1786 1787
kc 1200 1472
+ 2 2
* 1790 7
= 1791 1762
all 1792
spec 1785 2 1781
row 1789 1321 1793 1794
kc 1197 1472
spec 1792 7 1789
row 1796 1321 1792 1797
kc 1200 1475
= 1791 91
* 1790 8
= 1801 7
subst 1802 1762 91 1774 1796
row 1799 1321 1800 1803
kc 1197 1475
+ 7 1791
= 1806 1806
refl 1806
law 1808
row 1805 1321 1807 1809
kc 1200 1483
= 1806 1353
+ 8 1801
= 1813 811
subst 1814 1791 91 1799 1805
row 1811 1321 1812 1815
kc 1197 1483
row 1817 1321 1060 1195
kc 1200 1488
spec 1059 7 1817
row 1819 1321 1059 1820
kc 1197 1488
+ 1058 1791
= 1823 1823
refl 1823
law 1825
row 1822 1321 1824 1826
kc 1200 1494
= 1823 1806
+ 1751 1801
+ 7 1801
= 1830 1831
subst 1832 1058 7 1819 1822
row 1828 1321 1829 1833
kc 1197 1494
= 1823 1353
= 1830 7
subst 1837 1806 1353 1811 1828
row 1835 1321 1836 1838
kc 1200 1498
row 1840 1321 1042 1195
kc 1197 1498
spec 1041 2 1840
row 1842 1321 1786 1843
kc 1200 1504
+ 2 1790
* 1846 7
= 1847 1823
all 1848
spec 1785 1790 1842
row 1845 1321 1849 1850
kc 1197 1504
spec 1848 7 1845
row 1852 1321 1848 1853
kc 1200 1510
= 1847 1353
* 1846 8
= 1857 7
subst 1858 1823 1353 1835 1852
row 1855 1321 1856 1859
kc 1197 1510
+ 7 1847
= 1862 1862
refl 1862
law 1864
row 1861 1321 1863 1865
kc 1200 1512
= 1862 1354
+ 8 1857
= 1869 811
subst 1870 1847 1353 1855 1861
row 1867 1321 1868 1871
kc 1197 1512
row 1873 1321 1060 1195
kc 1200 1515
spec 1059 7 1873
row 1875 1321 1059 1876
kc 1197 1515
+ 1058 1847
= 1879 1879
refl 1879
law 1881
row 1878 1321 1880 1882
kc 1200 1523
= 1879 1862
+ 1751 1857
+ 7 1857
= 1886 1887
subst 1888 1058 7 1875 1878
row 1884 1321 1885 1889
kc 1197 1523
= 1879 1354
= 1886 7
subst 1893 1862 1354 1867 1884
row 1891 1321 1892 1894
kc 1200 1528
row 1896 1321 1042 1195
kc 1197 1528
spec 1041 2 1896
row 1898 1321 1786 1899
kc 1200 1534
+ 2 1846
* 1902 7
= 1903 1879
all 1904
spec 1785 1846 1898
row 1901 1321 1905 1906
kc 1197 1534
spec 1904 7 1901
row 1908 1321 1904 1909
kc 1200 1538
= 1903 1354
* 1902 8
= 1913 7
subst 1914 1879 1354 1891 1908
row 1911 1321 1912 1915
kc 1197 1538
+ 7 1903
= 1918 1918
refl 1918
law 1920
row 1917 1321 1919 1921
kc 1200 1544
= 1918 1355
+ 8 1913
= 1925 811
subst 1926 1903 1354 1911 1917
row 1923 1321 1924 1927
kc 1197 1544
row 1929 1321 1060 1195
kc 1200 1550
spec 1059 7 1929
row 1931 1321 1059 1932
kc 1197 1550
+ 1058 1903
= 1935 1935
refl 1935
law 1937
row 1934 1321 1936 1938
kc 1200 1552
= 1935 1918
+ 1751 1913
+ 7 1913
= 1942 1943
subst 1944 1058 7 1931 1934
row 1940 1321 1941 1945
kc 1197 1552
= 1935 1355
= 1942 7
subst 1949 1918 1355 1923 1940
row 1947 1321 1948 1950
kc 1200 1555
row 1952 1321 1042 1195
kc 1197 1555
spec 1041 2 1952
row 1954 1321 1786 1955
kc 1200 1563
+ 2 1902
* 1958 7
= 1959 1935
all 1960
spec 1785 1902 1954
row 1957 1321 1961 1962
kc 1197 1563
spec 1960 7 1957
row 1964 1321 1960 1965
kc 1200 1568
= 1959 1355
* 1958 8
= 1969 7
subst 1970 1935 1355 1947 1964
row 1967 1321 1968 1971
kc 1197 1568
+ 7 1959
= 1974 1974
refl 1974
law 1976
row 1973 1321 1975 1977
kc 1200 1574
= 1974 1356
+ 8 1969
= 1981 811
subst 1982 1959 1355 1967 1973
row 1979 1321 1980 1983
kc 1197 1574
row 1985 1321 1060 1195
kc 1200 1578
spec 1059 7 1985
row 1987 1321 1059 1988
kc 1197 1578
+ 1058 1959
= 1991 1991
refl 1991
law 1993
row 1990 1321 1992 1994
kc 1200 1584
= 1991 1974
+ 1751 1969
+ 7 1969
= 1998 1999
subst 2000 1058 7 1987 1990
row 1996 1321 1997 2001
kc 1197 1584
= 1991 1356
= 1998 7
subst 2005 1974 1356 1979 1996
row 2003 1321 2004 2006
kc 1200 1590
row 2008 1321 1042 1195
kc 1197 1590
spec 1041 2 2008
row 2010 1321 1786 2011
kc 1200 1592
+ 2 1958
* 2014 7
= 2015 1991
all 2016
spec 1785 1958 2010
row 2013 1321 2017 2018
kc 1197 1592
spec 2016 7 2013
row 2020 1321 2016 2021
kc 1200 1595
= 2015 1356
* 2014 8
= 2025 7
subst 2026 1991 1356 2003 2020
row 2023 1321 2024 2027
kc 1197 1595
+ 7 2015
= 2030 2030
refl 2030
law 2032
row 2029 1321 2031 2033
kc 1200 1603
= 2030 1357
+ 8 2025
= 2037 811
subst 2038 2015 1356 2023 2029
row 2035 1321 2036 2039
kc 1197 1603
row 2041 1321 1060 1195
kc 1200 1608
spec 1059 7 2041
row 2043 1321 1059 2044
kc 1197 1608
+ 1058 2015
= 2047 2047
refl 2047
law 2049
row 2046 1321 2048 2050
kc 1200 1614
= 2047 2030
+ 1751 2025
+ 7 2025
= 2054 2055
subst 2056 1058 7 2043 2046
row 2052 1321 2053 2057
kc 1197 1614
= 2047 1357
= 2054 7
subst 2061 2030 1357 2035 2052
row 2059 1321 2060 2062
kc 1200 1618
row 2064 1321 1042 1195
kc 1197 1618
spec 1041 2 2064
row 2066 1321 1786 2067
kc 1200 1624
+ 2 2014
* 2070 7
= 2071 2047
all 2072
spec 1785 2014 2066
row 2069 1321 2073 2074
kc 1197 1624
spec 2072 7 2069
row 2076 1321 2072 2077
kc 1200 1630
= 2071 1357
* 2070 8
= 2081 7
subst 2082 2047 1357 2059 2076
row 2079 1321 2080 2083
kc 1197 1630
+ 7 2071
= 2086 2086
refl 2086
law 2088
row 2085 1321 2087 2089
kc 1200 1632
= 2086 1360
+ 8 2081
= 2093 811
subst 2094 2071 1357 2079 2085
row 2091 1321 2092 2095
kc 1197 1632
row 2097 1321 1060 1195
kc 1200 1635
spec 1059 7 2097
row 2099 1321 1059 2100
kc 1197 1635
+ 1058 2071
= 2103 2103
refl 2103
law 2105
row 2102 1321 2104 2106
kc 1200 1643
= 2103 2086
+ 1751 2081
+ 7 2081
= 2110 2111
subst 2112 1058 7 2099 2102
row 2108 1321 2109 2113
kc 1197 1643
= 2103 1360
= 2110 7
subst 2117 2086 1360 2091 2108
row 2115 1321 2116 2118
kc 1200 1648
row 2120 1321 1042 1195
kc 1197 1648
spec 1041 2 2120
row 2122 1321 1786 2123
kc 1200 1654
+ 2 2070
* 2126 7
= 2127 2103
all 2128
spec 1785 2070 2122
row 2125 1321 2129 2130
kc 1197 1654
spec 2128 7 2125
row 2132 1321 2128 2133
kc 1200 1658
= 2127 1360
* 2126 8
= 2137 7
subst 2138 2103 1360 2115 2132
row 2135 1321 2136 2139
kc 1197 1658
row 2141 1321 1094 1195
kc 1200 1664
+ 1242 7
= 2144 1347
all 2145
all 2146
spec 1093 2 2141
row 2143 1321 2147 2148
kc 1197 1664
+ 1790 7
+ 2 14
= 2151 2152
all 2153
spec 2146 2 2143
row 2150 1321 2154 2155
kc 1200 1670
+ 1790 2
= 2158 1846
spec 2153 2 2150
row 2157 1321 2159 2160
kc 1197 1670
+ 2 2158
= 2163 2163
refl 2163
law 2165
row 2162 1321 2164 2166
kc 1200 1672
= 2163 1902
= 2163 14
subst 2170 2158 1846 2157 2162
row 2168 1321 2169 2171
kc 1197 1672
row 2173 1321 1094 1195
kc 1200 1675
spec 1093 2 2173
row 2175 1321 2147 2176
kc 1197 1675
+ 1846 7
+ 2 2151
= 2179 2180
all 2181
spec 2146 1790 2175
row 2178 1321 2182 2183
kc 1200 1683
+ 1846 2
= 2186 2163
spec 2181 2 2178
row 2185 1321 2187 2188
kc 1197 1683
= 2186 1902
= 2186 7
subst 2192 2163 1902 2168 2185
row 2190 1321 2191 2193
kc 1200 1688
+ 2 2186
= 2196 2196
refl 2196
law 2198
row 2195 1321 2197 2199
kc 1197 1688
= 2196 1958
= 2196 14
subst 2203 2186 1902 2190 2195
row 2201 1321 2202 2204
kc 1200 1694
row 2206 1321 1094 1195
kc 1197 1694
spec 1093 2 2206
row 2208 1321 2147 2209
kc 1200 1698
+ 1902 7
+ 2 2179
= 2212 2213
all 2214
spec 2146 1846 2208
row 2211 1321 2215 2216
kc 1197 1698
+ 1902 2
= 2219 2196
spec 2214 2 2211
row 2218 1321 2220 2221
kc 1200 1704
= 2219 1958
= 2219 7
subst 2225 2196 1958 2201 2218
row 2223 1321 2224 2226
kc 1197 1704
+ 2 2219
= 2229 2229
refl 2229
law 2231
row 2228 1321 2230 2232
kc 1200 1710
= 2229 2014
= 2229 14
subst 2236 2219 1958 2223 2228
row 2234 1321 2235 2237
kc 1197 1710
row 2239 1321 1094 1195
kc 1200 1712
spec 1093 2 2239
row 2241 1321 2147 2242
kc 1197 1712
+ 1958 7
+ 2 2212
= 2245 2246
all 2247
spec 2146 1902 2241
row 2244 1321 2248 2249
kc 1200 1715
+ 1958 2
= 2252 2229
spec 2247 2 2244
row 2251 1321 2253 2254
kc 1197 1715
= 2252 2014
= 2252 7
subst 2258 2229 2014 2234 2251
row 2256 1321 2257 2259
kc 1200 1723
+ 2 2252
= 2262 2262
refl 2262
law 2264
row 2261 1321 2263 2265
kc 1197 1723
= 2262 2070
= 2262 14
subst 2269 2252 2014 2256 2261
row 2267 1321 2268 2270
kc 1200 1728
row 2272 1321 1094 1195
kc 1197 1728
spec 1093 2 2272
row 2274 1321 2147 2275
kc 1200 1734
+ 2014 7
+ 2 2245
= 2278 2279
all 2280
spec 2146 1958 2274
row 2277 1321 2281 2282
kc 1197 1734
+ 2014 2
= 2285 2262
spec 2280 2 2277
row 2284 1321 2286 2287
kc 1200 1738
= 2285 2070
= 2285 7
subst 2291 2262 2070 2267 2284
row 2289 1321 2290 2292
kc 1197 1738
+ 2 2285
= 2295 2295
refl 2295
law 2297
row 2294 1321 2296 2298
kc 1200 1740
= 2295 2126
= 2295 14
subst 2302 2285 2070 2289 2294
row 2300 1321 2301 2303
kc 1197 1740
row 2305 1321 1094 1195
kc 1200 1743
spec 1093 2 2305
row 2307 1321 2147 2308
kc 1197 1743
+ 2070 7
+ 2 2278
= 2311 2312
all 2313
spec 2146 2014 2307
row 2310 1321 2314 2315
kc 1200 1749
+ 2070 2
= 2318 2295
spec 2313 2 2310
row 2317 1321 2319 2320
kc 1197 1749
= 2318 2126
= 2318 7
subst 2324 2295 2126 2300 2317
row 2322 1321 2323 2325
kc 1200 1756
+ 2070 1
= 2328 2070
add0 2070
law 2330
row 2327 1321 2329 2331
kc 1197 1756
s 2328
= 2334 2334
refl 2334
law 2336
row 2333 1321 2335 2337
kc 1200 1758
s 2070
= 2334 2340
= 2334 922
subst 2342 2328 2070 2327 2333
row 2339 1321 2341 2343
kc 1197 1758
= 2318 2334
addS 2070 1
law 2347
row 2345 1321 2346 2348
kc 1200 1761
= 2318 2340
subst 2324 2334 2340 2339 2345
row 2350 1321 2351 2352
kc 1197 1761
= 2318 2318
refl 2318
law 2356
row 2354 1321 2355 2357
kc 1200 1767
= 2340 2318
= 7 2318
subst 2361 2318 2340 2350 2354
row 2359 1321 2360 2362
kc 1197 1767
row 2364 1321 1094 1195
kc 1200 1774
spec 1093 2 2364
row 2366 1321 2147 2367
kc 1197 1774
spec 2146 2 2366
row 2369 1321 2154 2370
kc 1200 1779
spec 2153 2 2369
row 2372 1321 2159 2373
kc 1197 1779
row 2375 1321 2164 2166
kc 1200 1781
subst 2170 2158 1846 2372 2375
row 2377 1321 2169 2378
kc 1197 1781
row 2380 1321 1094 1195
kc 1200 1789
spec 1093 2 2380
row 2382 1321 2147 2383
kc 1197 1789
spec 2146 1790 2382
row 2385 1321 2182 2386
kc 1200 1796
spec 2181 2 2385
row 2388 1321 2187 2389
kc 1197 1796
subst 2192 2163 1902 2377 2388
row 2391 1321 2191 2392
kc 1200 1799
row 2394 1321 2197 2199
kc 1197 1799
subst 2203 2186 1902 2391 2394
row 2396 1321 2202 2397
kc 1200 1805
row 2399 1321 1094 1195
kc 1197 1805
spec 1093 2 2399
row 2401 1321 2147 2402
kc 1200 1811
spec 2146 1846 2401
row 2404 1321 2215 2405
kc 1197 1811
spec 2214 2 2404
row 2407 1321 2220 2408
kc 1200 1817
subst 2225 2196 1958 2396 2407
row 2410 1321 2224 2411
kc 1197 1817
row 2413 1321 2230 2232
kc 1200 1819
subst 2236 2219 1958 2410 2413
row 2415 1321 2235 2416
kc 1197 1819
row 2418 1321 1094 1195
kc 1200 1822
spec 1093 2 2418
row 2420 1321 2147 2421
kc 1197 1822
spec 2146 1902 2420
row 2423 1321 2248 2424
kc 1200 1828
spec 2247 2 2423
row 2426 1321 2253 2427
kc 1197 1828
subst 2258 2229 2014 2415 2426
row 2429 1321 2257 2430
kc 1200 1835
row 2432 1321 2263 2265
kc 1197 1835
subst 2269 2252 2014 2429 2432
row 2434 1321 2268 2435
kc 1200 1840
row 2437 1321 1094 1195
kc 1197 1840
spec 1093 2 2437
row 2439 1321 2147 2440
kc 1200 1842
spec 2146 1958 2439
row 2442 1321 2281 2443
kc 1197 1842
spec 2280 2 2442
row 2445 1321 2286 2446
kc 1200 1845
subst 2291 2262 2070 2434 2445
row 2448 1321 2290 2449
kc 1197 1845
+ 2014 1
= 2452 2014
add0 2014
law 2454
row 2451 1321 2453 2455
kc 1200 1852
s 2452
= 2458 2458
refl 2458
law 2460
row 2457 1321 2459 2461
kc 1197 1852
s 2014
= 2458 2464
= 2458 922
subst 2466 2452 2014 2451 2457
row 2463 1321 2465 2467
kc 1200 1855
= 2285 2458
addS 2014 1
law 2471
row 2469 1321 2470 2472
kc 1197 1855
= 2285 2464
subst 2291 2458 2464 2463 2469
row 2474 1321 2475 2476
kc 1200 1861
= 2285 2285
refl 2285
law 2480
row 2478 1321 2479 2481
kc 1197 1861
= 2464 2285
= 7 2285
subst 2485 2285 2464 2474 2478
row 2483 1321 2484 2486
kc 1200 1867
row 2488 1321 1094 1195
kc 1197 1867
spec 1093 2 2488
row 2490 1321 2147 2491
kc 1200 1873
spec 2146 2 2490
row 2493 1321 2154 2494
kc 1197 1873
spec 2153 2 2493
row 2496 1321 2159 2497
kc 1200 1875
row 2499 1321 2164 2166
kc 1197 1875
subst 2170 2158 1846 2496 2499
row 2501 1321 2169 2502
kc 1200 1878
row 2504 1321 1094 1195
kc 1197 1878
spec 1093 2 2504
row 2506 1321 2147 2507
kc 1200 1884
spec 2146 1790 2506
row 2509 1321 2182 2510
kc 1197 1884
spec 2181 2 2509
row 2512 1321 2187 2513
kc 1200 1891
subst 2192 2163 1902 2501 2512
row 2515 1321 2191 2516
kc 1197 1891
row 2518 1321 2197 2199
kc 1200 1896
subst 2203 2186 1902 2515 2518
row 2520 1321 2202 2521
kc 1197 1896
row 2523 1321 1094 1195
kc 1200 1898
spec 1093 2 2523
row 2525 1321 2147 2526
kc 1197 1898
spec 2146 1846 2525
row 2528 1321 2215 2529
kc 1200 1901
spec 2214 2 2528
row 2531 1321 2220 2532
kc 1197 1901
subst 2225 2196 1958 2520 2531
row 2534 1321 2224 2535
kc 1200 1908
row 2537 1321 2230 2232
kc 1197 1908
subst 2236 2219 1958 2534 2537
row 2539 1321 2235 2540
kc 1200 1911
row 2542 1321 1094 1195
kc 1197 1911
spec 1093 2 2542
row 2544 1321 2147 2545
kc 1200 1917
spec 2146 1902 2544
row 2547 1321 2248 2548
kc 1197 1917
spec 2247 2 2547
row 2550 1321 2253 2551
kc 1200 1923
subst 2258 2229 2014 2539 2550
row 2553 1321 2257 2554
kc 1197 1923
+ 1958 1
= 2557 1958
add0 1958
law 2559
row 2556 1321 2558 2560
kc 1200 1929
s 2557
= 2563 2563
refl 2563
law 2565
row 2562 1321 2564 2566
kc 1197 1929
s 1958
= 2563 2569
= 2563 922
subst 2571 2557 1958 2556 2562
row 2568 1321 2570 2572
kc 1200 1931
= 2252 2563
addS 1958 1
law 2576
row 2574 1321 2575 2577
kc 1197 1931
= 2252 2569
subst 2258 2563 2569 2568 2574
row 2579 1321 2580 2581
kc 1200 1934
= 2252 2252
refl 2252
law 2585
row 2583 1321 2584 2586
kc 1197 1934
= 2569 2252
= 7 2252
subst 2590 2252 2569 2579 2583
row 2588 1321 2589 2591
kc 1200 1940
row 2593 1321 1094 1195
kc 1197 1940
spec 1093 2 2593
row 2595 1321 2147 2596
kc 1200 1947
spec 2146 2 2595
row 2598 1321 2154 2599
kc 1197 1947
spec 2153 2 2598
row 2601 1321 2159 2602
kc 1200 1952
row 2604 1321 2164 2166
kc 1197 1952
subst 2170 2158 1846 2601 2604
row 2606 1321 2169 2607
kc 1200 1954
row 2609 1321 1094 1195
kc 1197 1954
spec 1093 2 2609
row 2611 1321 2147 2612
kc 1200 1957
spec 2146 1790 2611
row 2614 1321 2182 2615
kc 1197 1957
spec 2181 2 2614
row 2617 1321 2187 2618
kc 1200 1964
subst 2192 2163 1902 2606 2617
row 2620 1321 2191 2621
kc 1197 1964
row 2623 1321 2197 2199
kc 1200 1967
subst 2203 2186 1902 2620 2623
row 2625 1321 2202 2626
kc 1197 1967
row 2628 1321 1094 1195
kc 1200 1973
spec 1093 2 2628
row 2630 1321 2147 2631
kc 1197 1973
spec 2146 1846 2630
row 2633 1321 2215 2634
kc 1200 1979
spec 2214 2 2633
row 2636 1321 2220 2637
kc 1197 1979
subst 2225 2196 1958 2625 2636
row 2639 1321 2224 2640
kc 1200 1985
+ 1902 1
= 2643 1902
add0 1902
law 2645
row 2642 1321 2644 2646
kc 1197 1985
s 2643
= 2649 2649
refl 2649
law 2651
row 2648 1321 2650 2652
kc 1200 1987
s 1902
= 2649 2655
= 2649 922
subst 2657 2643 1902 2642 2648
row 2654 1321 2656 2658
kc 1197 1987
= 2219 2649
addS 1902 1
law 2662
row 2660 1321 2661 2663
kc 1200 1990
= 2219 2655
subst 2225 2649 2655 2654 2660
row 2665 1321 2666 2667
kc 1197 1990
= 2219 2219
refl 2219
law 2671
row 2669 1321 2670 2672
kc 1200 1996
= 2655 2219
= 7 2219
subst 2676 2219 2655 2665 2669
row 2674 1321 2675 2677
kc 1197 1996
row 2679 1321 1094 1195
kc 1200 2003
spec 1093 2 2679
row 2681 1321 2147 2682
kc 1197 2003
spec 2146 2 2681
row 2684 1321 2154 2685
kc 1200 2008
spec 2153 2 2684
row 2687 1321 2159 2688
kc 1197 2008
row 2690 1321 2164 2166
kc 1200 2010
subst 2170 2158 1846 2687 2690
row 2692 1321 2169 2693
kc 1197 2010
row 2695 1321 1094 1195
kc 1200 2013
spec 1093 2 2695
row 2697 1321 2147 2698
kc 1197 2013
spec 2146 1790 2697
row 2700 1321 2182 2701
kc 1200 2020
spec 2181 2 2700
row 2703 1321 2187 2704
kc 1197 2020
subst 2192 2163 1902 2692 2703
row 2706 1321 2191 2707
kc 1200 2023
+ 1846 1
= 2710 1846
add0 1846
law 2712
row 2709 1321 2711 2713
kc 1197 2023
s 2710
= 2716 2716
refl 2716
law 2718
row 2715 1321 2717 2719
kc 1200 2029
s 1846
= 2716 2722
= 2716 922
subst 2724 2710 1846 2709 2715
row 2721 1321 2723 2725
kc 1197 2029
= 2186 2716
addS 1846 1
law 2729
row 2727 1321 2728 2730
kc 1200 2035
= 2186 2722
subst 2192 2716 2722 2721 2727
row 2732 1321 2733 2734
kc 1197 2035
= 2186 2186
refl 2186
law 2738
row 2736 1321 2737 2739
kc 1200 2041
= 2722 2186
= 7 2186
subst 2743 2186 2722 2732 2736
row 2741 1321 2742 2744
kc 1197 2041
row 2746 1321 1094 1195
kc 1200 2043
spec 1093 2 2746
row 2748 1321 2147 2749
kc 1197 2043
spec 2146 2 2748
row 2751 1321 2154 2752
kc 1200 2046
spec 2153 2 2751
row 2754 1321 2159 2755
kc 1197 2046
+ 1790 1
= 2758 1790
add0 1790
law 2760
row 2757 1321 2759 2761
kc 1200 2052
s 2758
= 2764 2764
refl 2764
law 2766
row 2763 1321 2765 2767
kc 1197 2052
s 1790
= 2764 2770
= 2764 922
subst 2772 2758 1790 2757 2763
row 2769 1321 2771 2773
kc 1200 2059
= 2158 2764
addS 1790 1
law 2777
row 2775 1321 2776 2778
kc 1197 2059
= 2158 2770
= 2158 7
subst 2782 2764 2770 2769 2775
row 2780 1321 2781 2783
kc 1200 2064
= 2158 2158
refl 2158
law 2787
row 2785 1321 2786 2788
kc 1197 2064
= 2770 2158
= 7 2158
subst 2792 2158 2770 2780 2785
row 2790 1321 2791 2793
kc 1200 2066
+ 2 1
= 2796 2
add0 2
law 2798
row 2795 1321 2797 2799
kc 1197 2066
s 2796
= 2802 2802
refl 2802
law 2804
row 2801 1321 2803 2805
kc 1200 2069
= 2802 3
= 2802 922
subst 2809 2796 2 2795 2801
row 2807 1321 2808 2810
kc 1197 2069
= 1790 2802
addS 2 1
law 2814
row 2812 1321 2813 2815
kc 1200 2076
= 1790 3
= 1790 7
subst 2819 2802 3 2807 2812
row 2817 1321 2818 2820
kc 1197 2076
= 1790 1790
refl 1790
law 2824
row 2822 1321 2823 2825
kc 1200 2079
= 3 1790
= 7 1790
subst 2829 1790 3 2817 2822
row 2827 1321 2828 2830
kc 1197 2079
= 4 4
refl 4
law 2834
row 2832 1321 2833 2835
kc 1200 2085
= 4 2770
= 4 922
subst 2839 3 1790 2827 2832
row 2837 1321 2838 2840
kc 1197 2085
= 4 2158
= 4 7
subst 2844 2770 2158 2790 2837
row 2842 1321 2843 2845
kc 1200 2091
= 4 1846
subst 2844 2158 1846 2754 2842
row 2847 1321 2848 2849
kc 1197 2091
= 5 5
refl 5
law 2853
row 2851 1321 2852 2854
kc 1200 2097
= 5 2722
= 5 922
subst 2858 4 1846 2847 2851
row 2856 1321 2857 2859
kc 1197 2097
= 5 2186
= 5 7
subst 2863 2722 2186 2741 2856
row 2861 1321 2862 2864
kc 1200 2099
= 5 1902
subst 2863 2186 1902 2706 2861
row 2866 1321 2867 2868
kc 1197 2099
= 63 63
refl 63
law 2872
row 2870 1321 2871 2873
kc 1200 2102
= 63 2655
= 63 922
subst 2877 5 1902 2866 2870
row 2875 1321 2876 2878
kc 1197 2102
= 63 2219
= 63 7
subst 2882 2655 2219 2674 2875
row 2880 1321 2881 2883
kc 1200 2108
= 63 1958
subst 2882 2219 1958 2639 2880
row 2885 1321 2886 2887
kc 1197 2108
= 64 64
refl 64
law 2891
row 2889 1321 2890 2892
kc 1200 2115
= 64 2569
= 64 922
subst 2896 63 1958 2885 2889
row 2894 1321 2895 2897
kc 1197 2115
= 64 2252
= 64 7
subst 2901 2569 2252 2588 2894
row 2899 1321 2900 2902
kc 1200 2120
= 64 2014
subst 2901 2252 2014 2553 2899
row 2904 1321 2905 2906
kc 1197 2120
= 65 65
refl 65
law 2910
row 2908 1321 2909 2911
kc 1200 2122
= 65 2464
= 65 922
subst 2915 64 2014 2904 2908
row 2913 1321 2914 2916
kc 1197 2122
= 65 2285
= 65 7
subst 2920 2464 2285 2483 2913
row 2918 1321 2919 2921
kc 1200 2125
= 65 2070
subst 2920 2285 2070 2448 2918
row 2923 1321 2924 2925
kc 1197 2125
= 66 66
refl 66
law 2929
row 2927 1321 2928 2930
kc 1200 2132
= 66 2340
= 66 922
subst 2934 65 2070 2923 2927
row 2932 1321 2933 2935
kc 1197 2132
= 66 2318
= 66 7
subst 2939 2340 2318 2359 2932
row 2937 1321 2938 2940
kc 1200 2135
= 66 2126
subst 2939 2318 2126 2322 2937
row 2942 1321 2943 2944
kc 1197 2135
= 67 67
refl 67
law 2948
row 2946 1321 2947 2949
kc 1200 2141
= 67 2127
= 1277 1049
subst 2953 66 2126 2942 2946
row 2951 1321 2952 2954
kc 1197 2141
= 67 1360
= 1277 7
subst 2958 2127 1360 2135 2951
row 2956 1321 2957 2959
kc 1200 2143
= 77 77
refl 77
law 2963
row 2961 1321 2962 2964
kc 1197 2143
= 77 1724
+ 1277 2
= 2968 1454
subst 2969 67 1360 2956 2961
row 2966 1321 2967 2970
kc 1200 2150
= 77 1361
= 2968 7
subst 2974 1724 1361 1734 2966
row 2972 1321 2973 2975
kc 1197 2150
row 2977 1321 2962 2964
kc 1200 2157
= 1361 77
= 7 2968
subst 2981 77 1361 2972 2977
row 2979 1321 2980 2982
kc 1197 2157
row 2984 1321 1060 1195
kc 1200 2162
spec 1059 7 2984
row 2986 1321 1059 2987
kc 1197 2162
row 2989 1321 1745 1747
kc 1200 2168
subst 1753 1058 7 2986 2989
row 2991 1321 1750 2992
kc 1197 2168
row 2994 1321 1060 1195
kc 1200 2173
spec 1059 7 2994
row 2996 1321 1059 2997
kc 1197 2173
row 2999 1321 1763 1765
kc 1200 2175
subst 1771 1058 7 2996 2999
row 3001 1321 1768 3002
kc 1197 2175
subst 1776 1744 91 2991 3001
row 3004 1321 1775 3005
kc 1200 2178
row 3007 1321 1042 1195
kc 1197 2178
spec 1041 2 3007
row 3009 1321 1786 3010
kc 1200 2185
spec 1785 2 3009
row 3012 1321 1793 3013
kc 1197 2185
spec 1792 7 3012
row 3015 1321 1792 3016
kc 1200 2190
subst 1802 1762 91 3004 3015
row 3018 1321 1800 3019
kc 1197 2190
row 3021 1321 1807 1809
kc 1200 2195
subst 1814 1791 91 3018 3021
row 3023 1321 1812 3024
kc 1197 2195
row 3026 1321 1060 1195
kc 1200 2201
spec 1059 7 3026
row 3028 1321 1059 3029
kc 1197 2201
row 3031 1321 1824 1826
kc 1200 2206
subst 1832 1058 7 3028 3031
row 3033 1321 1829 3034
kc 1197 2206
subst 1837 1806 1353 3023 3033
row 3036 1321 1836 3037
kc 1200 2208
row 3039 1321 1042 1195
kc 1197 2208
spec 1041 2 3039
row 3041 1321 1786 3042
kc 1200 2211
spec 1785 1790 3041
row 3044 1321 1849 3045
kc 1197 2211
spec 1848 7 3044
row 3047 1321 1848 3048
kc 1200 2218
subst 1858 1823 1353 3036 3047
row 3050 1321 1856 3051
kc 1197 2218
row 3053 1321 1863 1865
kc 1200 2223
subst 1870 1847 1353 3050 3053
row 3055 1321 1868 3056
kc 1197 2223
row 3058 1321 1060 1195
kc 1200 2228
spec 1059 7 3058
row 3060 1321 1059 3061
kc 1197 2228
row 3063 1321 1880 1882
kc 1200 2234
subst 1888 1058 7 3060 3063
row 3065 1321 1885 3066
kc 1197 2234
subst 1893 1862 1354 3055 3065
row 3068 1321 1892 3069
kc 1200 2239
row 3071 1321 1042 1195
kc 1197 2239
spec 1041 2 3071
row 3073 1321 1786 3074
kc 1200 2241
spec 1785 1846 3073
row 3076 1321 1905 3077
kc 1197 2241
spec 1904 7 3076
row 3079 1321 1904 3080
kc 1200 2244
subst 1914 1879 1354 3068 3079
row 3082 1321 1912 3083
kc 1197 2244
row 3085 1321 1919 1921
kc 1200 2251
subst 1926 1903 1354 3082 3085
row 3087 1321 1924 3088
kc 1197 2251
row 3090 1321 1060 1195
kc 1200 2256
spec 1059 7 3090
row 3092 1321 1059 3093
kc 1197 2256
row 3095 1321 1936 1938
kc 1200 2261
subst 1944 1058 7 3092 3095
row 3097 1321 1941 3098
kc 1197 2261
subst 1949 1918 1355 3087 3097
row 3100 1321 1948 3101
kc 1200 2267
row 3103 1321 1042 1195
kc 1197 2267
spec 1041 2 3103
row 3105 1321 1786 3106
kc 1200 2272
spec 1785 1902 3105
row 3108 1321 1961 3109
kc 1197 2272
spec 1960 7 3108
row 3111 1321 1960 3112
kc 1200 2274
subst 1970 1935 1355 3100 3111
row 3114 1321 1968 3115
kc 1197 2274
row 3117 1321 1975 1977
kc 1200 2277
subst 1982 1959 1355 3114 3117
row 3119 1321 1980 3120
kc 1197 2277
row 3122 1321 1060 1195
kc 1200 2284
spec 1059 7 3122
row 3124 1321 1059 3125
kc 1197 2284
row 3127 1321 1992 1994
kc 1200 2289
subst 2000 1058 7 3124 3127
row 3129 1321 1997 3130
kc 1197 2289
subst 2005 1974 1356 3119 3129
row 3132 1321 2004 3133
kc 1200 2294
row 3135 1321 1042 1195
kc 1197 2294
spec 1041 2 3135
row 3137 1321 1786 3138
kc 1200 2300
spec 1785 1958 3137
row 3140 1321 2017 3141
kc 1197 2300
spec 2016 7 3140
row 3143 1321 2016 3144
kc 1200 2305
subst 2026 1991 1356 3132 3143
row 3146 1321 2024 3147
kc 1197 2305
row 3149 1321 2031 2033
kc 1200 2307
subst 2038 2015 1356 3146 3149
row 3151 1321 2036 3152
kc 1197 2307
row 3154 1321 1060 1195
kc 1200 2310
spec 1059 7 3154
row 3156 1321 1059 3157
kc 1197 2310
row 3159 1321 2048 2050
kc 1200 2317
subst 2056 1058 7 3156 3159
row 3161 1321 2053 3162
kc 1197 2317
subst 2061 2030 1357 3151 3161
row 3164 1321 2060 3165
kc 1200 2322
row 3167 1321 1042 1195
kc 1197 2322
spec 1041 2 3167
row 3169 1321 1786 3170
kc 1200 2327
spec 1785 2014 3169
row 3172 1321 2073 3173
kc 1197 2327
spec 2072 7 3172
row 3175 1321 2072 3176
kc 1200 2333
subst 2082 2047 1357 3164 3175
row 3178 1321 2080 3179
kc 1197 2333
row 3181 1321 2087 2089
kc 1200 2339
subst 2094 2071 1357 3178 3181
row 3183 1321 2092 3184
kc 1197 2339
row 3186 1321 1060 1195
kc 1200 2345
spec 1059 7 3186
row 3188 1321 1059 3189
kc 1197 2345
row 3191 1321 2104 2106
kc 1200 2350
subst 2112 1058 7 3188 3191
row 3193 1321 2109 3194
kc 1197 2350
subst 2117 2086 1360 3183 3193
row 3196 1321 2116 3197
kc 1200 2354
row 3199 1321 1042 1195
kc 1197 2354
spec 1041 2 3199
row 3201 1321 1786 3202
kc 1200 2359
spec 1785 2070 3201
row 3204 1321 2129 3205
kc 1197 2359
spec 2128 7 3204
row 3207 1321 2128 3208
kc 1200 2364
subst 2138 2103 1360 3196 3207
row 3210 1321 2136 3211
kc 1197 2364
row 3213 1321 1094 1195
kc 1200 2366
spec 1093 2 3213
row 3215 1321 2147 3216
kc 1197 2366
spec 2146 2 3215
row 3218 1321 2154 3219
kc 1200 2369
spec 2153 2 3218
row 3221 1321 2159 3222
kc 1197 2369
row 3224 1321 2164 2166
kc 1200 2372
subst 2170 2158 1846 3221 3224
row 3226 1321 2169 3227
kc 1197 2372
row 3229 1321 1094 1195
kc 1200 2375
spec 1093 2 3229
row 3231 1321 2147 3232
kc 1197 2375
spec 2146 1790 3231
row 3234 1321 2182 3235
kc 1200 2377
spec 2181 2 3234
row 3237 1321 2187 3238
kc 1197 2377
subst 2192 2163 1902 3226 3237
row 3240 1321 2191 3241
kc 1200 2380
row 3243 1321 2197 2199
kc 1197 2380
subst 2203 2186 1902 3240 3243
row 3245 1321 2202 3246
kc 1200 2382
row 3248 1321 1094 1195
kc 1197 2382
spec 1093 2 3248
row 3250 1321 2147 3251
kc 1200 2385
spec 2146 1846 3250
row 3253 1321 2215 3254
kc 1197 2385
spec 2214 2 3253
row 3256 1321 2220 3257
kc 1200 2388
subst 2225 2196 1958 3245 3256
row 3259 1321 2224 3260
kc 1197 2388
row 3262 1321 2230 2232
kc 1200 2391
subst 2236 2219 1958 3259 3262
row 3264 1321 2235 3265
kc 1197 2391
row 3267 1321 1094 1195
kc 1200 2394
spec 1093 2 3267
row 3269 1321 2147 3270
kc 1197 2394
spec 2146 1902 3269
row 3272 1321 2248 3273
kc 1200 2396
spec 2247 2 3272
row 3275 1321 2253 3276
kc 1197 2396
subst 2258 2229 2014 3264 3275
row 3278 1321 2257 3279
kc 1200 2399
row 3281 1321 2263 2265
kc 1197 2399
subst 2269 2252 2014 3278 3281
row 3283 1321 2268 3284
kc 1200 2401
row 3286 1321 1094 1195
kc 1197 2401
spec 1093 2 3286
row 3288 1321 2147 3289
kc 1200 2404
spec 2146 1958 3288
row 3291 1321 2281 3292
kc 1197 2404
spec 2280 2 3291
row 3294 1321 2286 3295
kc 1200 2407
subst 2291 2262 2070 3283 3294
row 3297 1321 2290 3298
kc 1197 2407
row 3300 1321 2296 2298
kc 1200 2410
subst 2302 2285 2070 3297 3300
row 3302 1321 2301 3303
kc 1197 2410
row 3305 1321 1094 1195
kc 1200 2413
spec 1093 2 3305
row 3307 1321 2147 3308
kc 1197 2413
spec 2146 2014 3307
row 3310 1321 2314 3311
kc 1200 2415
spec 2313 2 3310
row 3313 1321 2319 3314
kc 1197 2415
subst 2324 2295 2126 3302 3313
row 3316 1321 2323 3317
kc 1200 2418
row 3319 1321 2329 2331
kc 1197 2418
row 3321 1321 2335 2337
kc 1200 2420
subst 2342 2328 2070 3319 3321
row 3323 1321 2341 3324
kc 1197 2420
row 3326 1321 2346 2348
kc 1200 2423
subst 2324 2334 2340 3323 3326
row 3328 1321 2351 3329
kc 1197 2423
row 3331 1321 2355 2357
kc 1200 2426
subst 2361 2318 2340 3328 3331
row 3333 1321 2360 3334
kc 1197 2426
row 3336 1321 1094 1195
kc 1200 2429
spec 1093 2 3336
row 3338 1321 2147 3339
kc 1197 2429
spec 2146 2 3338
row 3341 1321 2154 3342
kc 1200 2432
spec 2153 2 3341
row 3344 1321 2159 3345
kc 1197 2432
row 3347 1321 2164 2166
kc 1200 2434
subst 2170 2158 1846 3344 3347
row 3349 1321 2169 3350
kc 1197 2434
row 3352 1321 1094 1195
kc 1200 2437
spec 1093 2 3352
row 3354 1321 2147 3355
kc 1197 2437
spec 2146 1790 3354
row 3357 1321 2182 3358
kc 1200 2439
spec 2181 2 3357
row 3360 1321 2187 3361
kc 1197 2439
subst 2192 2163 1902 3349 3360
row 3363 1321 2191 3364
kc 1200 2442
row 3366 1321 2197 2199
kc 1197 2442
subst 2203 2186 1902 3363 3366
row 3368 1321 2202 3369
kc 1200 2445
row 3371 1321 1094 1195
kc 1197 2445
spec 1093 2 3371
row 3373 1321 2147 3374
kc 1200 2448
spec 2146 1846 3373
row 3376 1321 2215 3377
kc 1197 2448
spec 2214 2 3376
row 3379 1321 2220 3380
kc 1200 2451
subst 2225 2196 1958 3368 3379
row 3382 1321 2224 3383
kc 1197 2451
row 3385 1321 2230 2232
kc 1200 2457
subst 2236 2219 1958 3382 3385
row 3387 1321 2235 3388
kc 1197 2457
row 3390 1321 1094 1195
kc 1200 2463
spec 1093 2 3390
row 3392 1321 2147 3393
kc 1197 2463
spec 2146 1902 3392
row 3395 1321 2248 3396
kc 1200 2469
spec 2247 2 3395
row 3398 1321 2253 3399
kc 1197 2469
subst 2258 2229 2014 3387 3398
row 3401 1321 2257 3402
kc 1200 2474
row 3404 1321 2263 2265
kc 1197 2474
subst 2269 2252 2014 3401 3404
row 3406 1321 2268 3407
kc 1200 2478
row 3409 1321 1094 1195
kc 1197 2478
spec 1093 2 3409
row 3411 1321 2147 3412
kc 1200 2483
spec 2146 1958 3411
row 3414 1321 2281 3415
kc 1197 2483
spec 2280 2 3414
row 3417 1321 2286 3418
kc 1200 2488
subst 2291 2262 2070 3406 3417
row 3420 1321 2290 3421
kc 1197 2488
row 3423 1321 2453 2455
kc 1200 2490
row 3425 1321 2459 2461
kc 1197 2490
subst 2466 2452 2014 3423 3425
row 3427 1321 2465 3428
kc 1200 2493
row 3430 1321 2470 2472
kc 1197 2493
subst 2291 2458 2464 3427 3430
row 3432 1321 2475 3433
kc 1200 2496
row 3435 1321 2479 2481
kc 1197 2496
subst 2485 2285 2464 3432 3435
row 3437 1321 2484 3438
kc 1200 2499
row 3440 1321 1094 1195
kc 1197 2499
spec 1093 2 3440
row 3442 1321 2147 3443
kc 1200 2501
spec 2146 2 3442
row 3445 1321 2154 3446
kc 1197 2501
spec 2153 2 3445
row 3448 1321 2159 3449
kc 1200 2504
row 3451 1321 2164 2166
kc 1197 2504
subst 2170 2158 1846 3448 3451
row 3453 1321 2169 3454
kc 1200 2506
row 3456 1321 1094 1195
kc 1197 2506
spec 1093 2 3456
row 3458 1321 2147 3459
kc 1200 2509
spec 2146 1790 3458
row 3461 1321 2182 3462
kc 1197 2509
spec 2181 2 3461
row 3464 1321 2187 3465
kc 1200 2512
subst 2192 2163 1902 3453 3464
row 3467 1321 2191 3468
kc 1197 2512
row 3470 1321 2197 2199
kc 1200 2515
subst 2203 2186 1902 3467 3470
row 3472 1321 2202 3473
kc 1197 2515
row 3475 1321 1094 1195
kc 1200 2518
spec 1093 2 3475
row 3477 1321 2147 3478
kc 1197 2518
spec 2146 1846 3477
row 3480 1321 2215 3481
kc 1200 2520
spec 2214 2 3480
row 3483 1321 2220 3484
kc 1197 2520
subst 2225 2196 1958 3472 3483
row 3486 1321 2224 3487
kc 1200 2523
row 3489 1321 2230 2232
kc 1197 2523
subst 2236 2219 1958 3486 3489
row 3491 1321 2235 3492
kc 1200 2525
row 3494 1321 1094 1195
kc 1197 2525
spec 1093 2 3494
row 3496 1321 2147 3497
kc 1200 2528
spec 2146 1902 3496
row 3499 1321 2248 3500
kc 1197 2528
spec 2247 2 3499
row 3502 1321 2253 3503
kc 1200 2531
subst 2258 2229 2014 3491 3502
row 3505 1321 2257 3506
kc 1197 2531
row 3508 1321 2558 2560
kc 1200 2534
row 3510 1321 2564 2566
kc 1197 2534
subst 2571 2557 1958 3508 3510
row 3512 1321 2570 3513
kc 1200 2537
row 3515 1321 2575 2577
kc 1197 2537
subst 2258 2563 2569 3512 3515
row 3517 1321 2580 3518
kc 1200 2539
row 3520 1321 2584 2586
kc 1197 2539
subst 2590 2252 2569 3517 3520
row 3522 1321 2589 3523
kc 1200 2542
row 3525 1321 1094 1195
kc 1197 2542
spec 1093 2 3525
row 3527 1321 2147 3528
kc 1200 2544
spec 2146 2 3527
row 3530 1321 2154 3531
kc 1197 2544
spec 2153 2 3530
row 3533 1321 2159 3534
kc 1200 2547
row 3536 1321 2164 2166
kc 1197 2547
subst 2170 2158 1846 3533 3536
row 3538 1321 2169 3539
kc 1200 2550
row 3541 1321 1094 1195
kc 1197 2550
spec 1093 2 3541
row 3543 1321 2147 3544
kc 1200 2553
spec 2146 1790 3543
row 3546 1321 2182 3547
kc 1197 2553
spec 2181 2 3546
row 3549 1321 2187 3550
kc 1200 2556
subst 2192 2163 1902 3538 3549
row 3552 1321 2191 3553
kc 1197 2556
row 3555 1321 2197 2199
kc 1200 2562
subst 2203 2186 1902 3552 3555
row 3557 1321 2202 3558
kc 1197 2562
row 3560 1321 1094 1195
kc 1200 2568
spec 1093 2 3560
row 3562 1321 2147 3563
kc 1197 2568
spec 2146 1846 3562
row 3565 1321 2215 3566
kc 1200 2574
spec 2214 2 3565
row 3568 1321 2220 3569
kc 1197 2574
subst 2225 2196 1958 3557 3568
row 3571 1321 2224 3572
kc 1200 2579
row 3574 1321 2644 2646
kc 1197 2579
row 3576 1321 2650 2652
kc 1200 2583
subst 2657 2643 1902 3574 3576
row 3578 1321 2656 3579
kc 1197 2583
row 3581 1321 2661 2663
kc 1200 2588
subst 2225 2649 2655 3578 3581
row 3583 1321 2666 3584
kc 1197 2588
row 3586 1321 2670 2672
kc 1200 2593
subst 2676 2219 2655 3583 3586
row 3588 1321 2675 3589
kc 1197 2593
row 3591 1321 1094 1195
kc 1200 2595
spec 1093 2 3591
row 3593 1321 2147 3594
kc 1197 2595
spec 2146 2 3593
row 3596 1321 2154 3597
kc 1200 2598
spec 2153 2 3596
row 3599 1321 2159 3600
kc 1197 2598
row 3602 1321 2164 2166
kc 1200 2601
subst 2170 2158 1846 3599 3602
row 3604 1321 2169 3605
kc 1197 2601
row 3607 1321 1094 1195
kc 1200 2604
spec 1093 2 3607
row 3609 1321 2147 3610
kc 1197 2604
spec 2146 1790 3609
row 3612 1321 2182 3613
kc 1200 2606
spec 2181 2 3612
row 3615 1321 2187 3616
kc 1197 2606
subst 2192 2163 1902 3604 3615
row 3618 1321 2191 3619
kc 1200 2609
row 3621 1321 2711 2713
kc 1197 2609
row 3623 1321 2717 2719
kc 1200 2611
subst 2724 2710 1846 3621 3623
row 3625 1321 2723 3626
kc 1197 2611
row 3628 1321 2728 2730
kc 1200 2614
subst 2192 2716 2722 3625 3628
row 3630 1321 2733 3631
kc 1197 2614
row 3633 1321 2737 2739
kc 1200 2617
subst 2743 2186 2722 3630 3633
row 3635 1321 2742 3636
kc 1197 2617
row 3638 1321 1094 1195
kc 1200 2620
spec 1093 2 3638
row 3640 1321 2147 3641
kc 1197 2620
spec 2146 2 3640
row 3643 1321 2154 3644
kc 1200 2623
spec 2153 2 3643
row 3646 1321 2159 3647
kc 1197 2623
row 3649 1321 2759 2761
kc 1200 2625
row 3651 1321 2765 2767
kc 1197 2625
subst 2772 2758 1790 3649 3651
row 3653 1321 2771 3654
kc 1200 2628
row 3656 1321 2776 2778
kc 1197 2628
subst 2782 2764 2770 3653 3656
row 3658 1321 2781 3659
kc 1200 2630
row 3661 1321 2786 2788
kc 1197 2630
subst 2792 2158 2770 3658 3661
row 3663 1321 2791 3664
kc 1200 2633
row 3666 1321 2797 2799
kc 1197 2633
row 3668 1321 2803 2805
kc 1200 2636
subst 2809 2796 2 3666 3668
row 3670 1321 2808 3671
kc 1197 2636
row 3673 1321 2813 2815
kc 1200 2639
subst 2819 2802 3 3670 3673
row 3675 1321 2818 3676
kc 1197 2639
row 3678 1321 2823 2825
kc 1200 2642
subst 2829 1790 3 3675 3678
row 3680 1321 2828 3681
kc 1197 2642
row 3683 1321 2833 2835
kc 1200 2648
subst 2839 3 1790 3680 3683
row 3685 1321 2838 3686
kc 1197 2648
subst 2844 2770 2158 3663 3685
row 3688 1321 2843 3689
kc 1200 2654
subst 2844 2158 1846 3646 3688
row 3691 1321 2848 3692
kc 1197 2654
row 3694 1321 2852 2854
kc 1200 2660
subst 2858 4 1846 3691 3694
row 3696 1321 2857 3697
kc 1197 2660
subst 2863 2722 2186 3635 3696
row 3699 1321 2862 3700
kc 1200 2665
subst 2863 2186 1902 3618 3699
row 3702 1321 2867 3703
kc 1197 2665
row 3705 1321 2871 2873
kc 1200 2669
subst 2877 5 1902 3702 3705
row 3707 1321 2876 3708
kc 1197 2669
subst 2882 2655 2219 3588 3707
row 3710 1321 2881 3711
kc 1200 2674
subst 2882 2219 1958 3571 3710
row 3713 1321 2886 3714
kc 1197 2674
row 3716 1321 2890 2892
kc 1200 2679
subst 2896 63 1958 3713 3716
row 3718 1321 2895 3719
kc 1197 2679
subst 2901 2569 2252 3522 3718
row 3721 1321 2900 3722
kc 1200 2681
subst 2901 2252 2014 3505 3721
row 3724 1321 2905 3725
kc 1197 2681
row 3727 1321 2909 2911
kc 1200 2684
subst 2915 64 2014 3724 3727
row 3729 1321 2914 3730
kc 1197 2684
subst 2920 2464 2285 3437 3729
row 3732 1321 2919 3733
kc 1200 2687
subst 2920 2285 2070 3420 3732
row 3735 1321 2924 3736
kc 1197 2687
row 3738 1321 2928 2930
kc 1200 2690
subst 2934 65 2070 3735 3738
row 3740 1321 2933 3741
kc 1197 2690
subst 2939 2340 2318 3333 3740
row 3743 1321 2938 3744
kc 1200 2692
subst 2939 2318 2126 3316 3743
row 3746 1321 2943 3747
kc 1197 2692
row 3749 1321 2947 2949
kc 1200 2695
subst 2953 66 2126 3746 3749
row 3751 1321 2952 3752
kc 1197 2695
subst 2958 2127 1360 3210 3751
row 3754 1321 2957 3755
kc 1200 2697
= 1286 1286
refl 1286
law 3759
row 3757 1321 3758 3760
kc 1197 2697
= 1286 1361
+ 2 1277
= 3764 14
subst 3765 67 1360 3754 3757
row 3762 1321 3763 3766
kc 1200 2700
= 1286 77
= 3764 7
subst 3770 1361 77 2979 3762
row 3768 1321 3769 3771
kc 1197 2700
subst 3770 77 31 1335 3768
row 3773 1321 1324 3774
kc 1200 2703
mp 1324 1323 3773
row 3776 1321 16 3777
kc 1197 2703
intro 3776
row 3779 1259 1241 3780
kc 1200 2706
mp 1241 1317 3779
row 3782 1259 1243 3783
kc 1197 2706
= 1242 1242
refl 1242
law 3787
row 3785 1259 3786 3788
kc 1200 2709
= 31 1242
+ 2 28
= 7 3792
subst 3793 1242 31 3782 3785
row 3790 1259 3791 3794
kc 1197 2709
row 3796 1259 1223 1195
kc 1200 2715
row 3798 1259 1331 1333
kc 1197 2715
subst 1337 31 77 3796 3798
row 3800 1259 1336 3801
kc 1200 2721
row 3803 1259 1084 1195
kc 1197 2721
spec 1083 7 3803
row 3805 1259 1083 3806
kc 1200 2727
spec 1082 2 3805
row 3808 1259 1349 3809
kc 1197 2727
spec 1348 1357 3808
row 3811 1259 1362 3812
kc 1200 2732
row 3814 1259 1084 1195
kc 1197 2732
spec 1083 7 3814
row 3816 1259 1083 3817
kc 1200 2736
spec 1082 2 3816
row 3819 1259 1349 3820
kc 1197 2736
spec 1348 1356 3819
row 3822 1259 1376 3823
kc 1200 2741
row 3825 1259 1084 1195
kc 1197 2741
spec 1083 7 3825
row 3827 1259 1083 3828
kc 1200 2746
spec 1082 2 3827
row 3830 1259 1349 3831
kc 1197 2746
spec 1348 1355 3830
row 3833 1259 1390 3834
kc 1200 2748
row 3836 1259 1084 1195
kc 1197 2748
spec 1083 7 3836
row 3838 1259 1083 3839
kc 1200 2751
spec 1082 2 3838
row 3841 1259 1349 3842
kc 1197 2751
spec 1348 1354 3841
row 3844 1259 1404 3845
kc 1200 2754
row 3847 1259 1084 1195
kc 1197 2754
spec 1083 7 3847
row 3849 1259 1083 3850
kc 1200 2757
spec 1082 2 3849
row 3852 1259 1349 3853
kc 1197 2757
spec 1348 1353 3852
row 3855 1259 1418 3856
kc 1200 2763
row 3858 1259 1084 1195
kc 1197 2763
spec 1083 7 3858
row 3860 1259 1083 3861
kc 1200 2769
spec 1082 2 3860
row 3863 1259 1349 3864
kc 1197 2769
spec 1348 91 3863
row 3866 1259 1432 3867
kc 1200 2775
row 3869 1259 1084 1195
kc 1197 2775
spec 1083 7 3869
row 3871 1259 1083 3872
kc 1200 2780
spec 1082 2 3871
row 3874 1259 1349 3875
kc 1197 2780
spec 1348 7 3874
row 3877 1259 1445 3878
kc 1200 2785
row 3880 1259 1097 1195
kc 1197 2785
spec 1096 7 3880
row 3882 1259 1096 3883
kc 1200 2790
spec 1095 2 3882
row 3885 1259 1455 3886
kc 1197 2790
row 3888 1259 1460 1462
kc 1200 2795
subst 1467 1454 14 3885 3888
row 3890 1259 1465 3891
kc 1197 2795
row 3893 1259 1094 1195
kc 1200 2801
spec 1093 7 3893
row 3895 1259 1093 3896
kc 1197 2801
spec 1092 7 3895
row 3898 1259 1480 3899
kc 1200 2807
spec 1479 2 3898
row 3901 1259 1485 3902
kc 1197 2807
subst 1491 1459 1444 3890 3901
row 3904 1259 1489 3905
kc 1200 2812
subst 1491 1444 1430 3877 3904
row 3907 1259 1495 3908
kc 1197 2812
row 3910 1259 1500 1502
kc 1200 2817
subst 1507 1484 1430 3907 3910
row 3912 1259 1505 3913
kc 1197 2817
row 3915 1259 1094 1195
kc 1200 2822
spec 1093 7 3915
row 3917 1259 1093 3918
kc 1197 2822
spec 1092 91 3917
row 3920 1259 1520 3921
kc 1200 2827
spec 1519 2 3920
row 3923 1259 1525 3924
kc 1197 2827
subst 1531 1499 1431 3912 3923
row 3926 1259 1529 3927
kc 1200 2832
subst 1531 1431 1416 3866 3926
row 3929 1259 1535 3930
kc 1197 2832
row 3932 1259 1540 1542
kc 1200 2837
subst 1547 1524 1416 3929 3932
row 3934 1259 1545 3935
kc 1197 2837
row 3937 1259 1094 1195
kc 1200 2842
spec 1093 7 3937
row 3939 1259 1093 3940
kc 1197 2842
spec 1092 1353 3939
row 3942 1259 1560 3943
kc 1200 2847
spec 1559 2 3942
row 3945 1259 1565 3946
kc 1197 2847
subst 1571 1539 1417 3934 3945
row 3948 1259 1569 3949
kc 1200 2851
subst 1571 1417 1402 3855 3948
row 3951 1259 1575 3952
kc 1197 2851
row 3954 1259 1580 1582
kc 1200 2856
subst 1587 1564 1402 3951 3954
row 3956 1259 1585 3957
kc 1197 2856
row 3959 1259 1094 1195
kc 1200 2861
spec 1093 7 3959
row 3961 1259 1093 3962
kc 1197 2861
spec 1092 1354 3961
row 3964 1259 1600 3965
kc 1200 2866
spec 1599 2 3964
row 3967 1259 1605 3968
kc 1197 2866
subst 1611 1579 1403 3956 3967
row 3970 1259 1609 3971
kc 1200 2870
subst 1611 1403 1388 3844 3970
row 3973 1259 1615 3974
kc 1197 2870
row 3976 1259 1620 1622
kc 1200 2875
subst 1627 1604 1388 3973 3976
row 3978 1259 1625 3979
kc 1197 2875
row 3981 1259 1094 1195
kc 1200 2880
spec 1093 7 3981
row 3983 1259 1093 3984
kc 1197 2880
spec 1092 1355 3983
row 3986 1259 1640 3987
kc 1200 2885
spec 1639 2 3986
row 3989 1259 1645 3990
kc 1197 2885
subst 1651 1619 1389 3978 3989
row 3992 1259 1649 3993
kc 1200 2889
subst 1651 1389 1374 3833 3992
row 3995 1259 1655 3996
kc 1197 2889
row 3998 1259 1660 1662
kc 1200 2894
subst 1667 1644 1374 3995 3998
row 4000 1259 1665 4001
kc 1197 2894
row 4003 1259 1094 1195
kc 1200 2899
spec 1093 7 4003
row 4005 1259 1093 4006
kc 1197 2899
spec 1092 1356 4005
row 4008 1259 1680 4009
kc 1200 2904
spec 1679 2 4008
row 4011 1259 1685 4012
kc 1197 2904
subst 1691 1659 1375 4000 4011
row 4014 1259 1689 4015
kc 1200 2908
subst 1691 1375 1358 3822 4014
row 4017 1259 1695 4018
kc 1197 2908
row 4020 1259 1700 1702
kc 1200 2913
subst 1707 1684 1358 4017 4020
row 4022 1259 1705 4023
kc 1197 2913
row 4025 1259 1094 1195
kc 1200 2918
spec 1093 7 4025
row 4027 1259 1093 4028
kc 1197 2918
spec 1092 1357 4027
row 4030 1259 1720 4031
kc 1200 2923
spec 1719 2 4030
row 4033 1259 1725 4034
kc 1197 2923
subst 1731 1699 1359 4022 4033
row 4036 1259 1729 4037
kc 1200 2927
subst 1731 1359 1361 3811 4036
row 4039 1259 1735 4040
kc 1197 2927
row 4042 1259 1060 1195
kc 1200 2932
spec 1059 7 4042
row 4044 1259 1059 4045
kc 1197 2932
row 4047 1259 1745 1747
kc 1200 2937
subst 1753 1058 7 4044 4047
row 4049 1259 1750 4050
kc 1197 2937
row 4052 1259 1060 1195
kc 1200 2942
spec 1059 7 4052
row 4054 1259 1059 4055
kc 1197 2942
row 4057 1259 1763 1765
kc 1200 2946
subst 1771 1058 7 4054 4057
row 4059 1259 1768 4060
kc 1197 2946
subst 1776 1744 91 4049 4059
row 4062 1259 1775 4063
kc 1200 2951
row 4065 1259 1042 1195
kc 1197 2951
spec 1041 2 4065
row 4067 1259 1786 4068
kc 1200 2956
spec 1785 2 4067
row 4070 1259 1793 4071
kc 1197 2956
spec 1792 7 4070
row 4073 1259 1792 4074
kc 1200 2961
subst 1802 1762 91 4062 4073
row 4076 1259 1800 4077
kc 1197 2961
row 4079 1259 1807 1809
kc 1200 2966
subst 1814 1791 91 4076 4079
row 4081 1259 1812 4082
kc 1197 2966
row 4084 1259 1060 1195
kc 1200 2972
spec 1059 7 4084
row 4086 1259 1059 4087
kc 1197 2972
row 4089 1259 1824 1826
kc 1200 2977
subst 1832 1058 7 4086 4089
row 4091 1259 1829 4092
kc 1197 2977
subst 1837 1806 1353 4081 4091
row 4094 1259 1836 4095
kc 1200 2979
row 4097 1259 1042 1195
kc 1197 2979
spec 1041 2 4097
row 4099 1259 1786 4100
kc 1200 2984
spec 1785 1790 4099
row 4102 1259 1849 4103
kc 1197 2984
spec 1848 7 4102
row 4105 1259 1848 4106
kc 1200 2986
subst 1858 1823 1353 4094 4105
row 4108 1259 1856 4109
kc 1197 2986
row 4111 1259 1863 1865
kc 1200 2989
subst 1870 1847 1353 4108 4111
row 4113 1259 1868 4114
kc 1197 2989
row 4116 1259 1060 1195
kc 1200 2991
spec 1059 7 4116
row 4118 1259 1059 4119
kc 1197 2991
row 4121 1259 1880 1882
kc 1200 2994
subst 1888 1058 7 4118 4121
row 4123 1259 1885 4124
kc 1197 2994
subst 1893 1862 1354 4113 4123
row 4126 1259 1892 4127
kc 1200 2996
row 4129 1259 1042 1195
kc 1197 2996
spec 1041 2 4129
row 4131 1259 1786 4132
kc 1200 2999
spec 1785 1846 4131
row 4134 1259 1905 4135
kc 1197 2999
spec 1904 7 4134
row 4137 1259 1904 4138
kc 1200 3001
subst 1914 1879 1354 4126 4137
row 4140 1259 1912 4141
kc 1197 3001
row 4143 1259 1919 1921
kc 1200 3004
subst 1926 1903 1354 4140 4143
row 4145 1259 1924 4146
kc 1197 3004
row 4148 1259 1060 1195
kc 1200 3007
spec 1059 7 4148
row 4150 1259 1059 4151
kc 1197 3007
row 4153 1259 1936 1938
kc 1200 3009
subst 1944 1058 7 4150 4153
row 4155 1259 1941 4156
kc 1197 3009
subst 1949 1918 1355 4145 4155
row 4158 1259 1948 4159
kc 1200 3012
row 4161 1259 1042 1195
kc 1197 3012
spec 1041 2 4161
row 4163 1259 1786 4164
kc 1200 3015
spec 1785 1902 4163
row 4166 1259 1961 4167
kc 1197 3015
spec 1960 7 4166
row 4169 1259 1960 4170
kc 1200 3018
subst 1970 1935 1355 4158 4169
row 4172 1259 1968 4173
kc 1197 3018
row 4175 1259 1975 1977
kc 1200 3021
subst 1982 1959 1355 4172 4175
row 4177 1259 1980 4178
kc 1197 3021
row 4180 1259 1060 1195
kc 1200 3023
spec 1059 7 4180
row 4182 1259 1059 4183
kc 1197 3023
row 4185 1259 1992 1994
kc 1200 3026
subst 2000 1058 7 4182 4185
row 4187 1259 1997 4188
kc 1197 3026
subst 2005 1974 1356 4177 4187
row 4190 1259 2004 4191
kc 1200 3028
row 4193 1259 1042 1195
kc 1197 3028
spec 1041 2 4193
row 4195 1259 1786 4196
kc 1200 3031
spec 1785 1958 4195
row 4198 1259 2017 4199
kc 1197 3031
spec 2016 7 4198
row 4201 1259 2016 4202
kc 1200 3033
subst 2026 1991 1356 4190 4201
row 4204 1259 2024 4205
kc 1197 3033
row 4207 1259 2031 2033
kc 1200 3036
subst 2038 2015 1356 4204 4207
row 4209 1259 2036 4210
kc 1197 3036
row 4212 1259 1060 1195
kc 1200 3039
spec 1059 7 4212
row 4214 1259 1059 4215
kc 1197 3039
row 4217 1259 2048 2050
kc 1200 3041
subst 2056 1058 7 4214 4217
row 4219 1259 2053 4220
kc 1197 3041
subst 2061 2030 1357 4209 4219
row 4222 1259 2060 4223
kc 1200 3044
row 4225 1259 1042 1195
kc 1197 3044
spec 1041 2 4225
row 4227 1259 1786 4228
kc 1200 3047
spec 1785 2014 4227
row 4230 1259 2073 4231
kc 1197 3047
spec 2072 7 4230
row 4233 1259 2072 4234
kc 1200 3050
subst 2082 2047 1357 4222 4233
row 4236 1259 2080 4237
kc 1197 3050
row 4239 1259 2087 2089
kc 1200 3053
subst 2094 2071 1357 4236 4239
row 4241 1259 2092 4242
kc 1197 3053
row 4244 1259 1060 1195
kc 1200 3055
spec 1059 7 4244
row 4246 1259 1059 4247
kc 1197 3055
row 4249 1259 2104 2106
kc 1200 3058
subst 2112 1058 7 4246 4249
row 4251 1259 2109 4252
kc 1197 3058
subst 2117 2086 1360 4241 4251
row 4254 1259 2116 4255
kc 1200 3060
row 4257 1259 1042 1195
kc 1197 3060
spec 1041 2 4257
row 4259 1259 1786 4260
kc 1200 3063
spec 1785 2070 4259
row 4262 1259 2129 4263
kc 1197 3063
spec 2128 7 4262
row 4265 1259 2128 4266
kc 1200 3065
subst 2138 2103 1360 4254 4265
row 4268 1259 2136 4269
kc 1197 3065
row 4271 1259 1094 1195
kc 1200 3068
spec 1093 2 4271
row 4273 1259 2147 4274
kc 1197 3068
spec 2146 2 4273
row 4276 1259 2154 4277
kc 1200 3071
spec 2153 2 4276
row 4279 1259 2159 4280
kc 1197 3071
row 4282 1259 2164 2166
kc 1200 3073
subst 2170 2158 1846 4279 4282
row 4284 1259 2169 4285
kc 1197 3073
row 4287 1259 1094 1195
kc 1200 3076
spec 1093 2 4287
row 4289 1259 2147 4290
kc 1197 3076
spec 2146 1790 4289
row 4292 1259 2182 4293
kc 1200 3079
spec 2181 2 4292
row 4295 1259 2187 4296
kc 1197 3079
subst 2192 2163 1902 4284 4295
row 4298 1259 2191 4299
kc 1200 3082
row 4301 1259 2197 2199
kc 1197 3082
subst 2203 2186 1902 4298 4301
row 4303 1259 2202 4304
kc 1200 3085
row 4306 1259 1094 1195
kc 1197 3085
spec 1093 2 4306
row 4308 1259 2147 4309
kc 1200 3087
spec 2146 1846 4308
row 4311 1259 2215 4312
kc 1197 3087
spec 2214 2 4311
row 4314 1259 2220 4315
kc 1200 3090
subst 2225 2196 1958 4303 4314
row 4317 1259 2224 4318
kc 1197 3090
row 4320 1259 2230 2232
kc 1200 3092
subst 2236 2219 1958 4317 4320
row 4322 1259 2235 4323
kc 1197 3092
row 4325 1259 1094 1195
kc 1200 3095
spec 1093 2 4325
row 4327 1259 2147 4328
kc 1197 3095
spec 2146 1902 4327
row 4330 1259 2248 4331
kc 1200 3097
spec 2247 2 4330
row 4333 1259 2253 4334
kc 1197 3097
subst 2258 2229 2014 4322 4333
row 4336 1259 2257 4337
kc 1200 3100
row 4339 1259 2263 2265
kc 1197 3100
subst 2269 2252 2014 4336 4339
row 4341 1259 2268 4342
kc 1200 3103
row 4344 1259 1094 1195
kc 1197 3103
spec 1093 2 4344
row 4346 1259 2147 4347
kc 1200 3105
spec 2146 1958 4346
row 4349 1259 2281 4350
kc 1197 3105
spec 2280 2 4349
row 4352 1259 2286 4353
kc 1200 3108
subst 2291 2262 2070 4341 4352
row 4355 1259 2290 4356
kc 1197 3108
row 4358 1259 2296 2298
kc 1200 3111
subst 2302 2285 2070 4355 4358
row 4360 1259 2301 4361
kc 1197 3111
row 4363 1259 1094 1195
kc 1200 3114
spec 1093 2 4363
row 4365 1259 2147 4366
kc 1197 3114
spec 2146 2014 4365
row 4368 1259 2314 4369
kc 1200 3117
spec 2313 2 4368
row 4371 1259 2319 4372
kc 1197 3117
subst 2324 2295 2126 4360 4371
row 4374 1259 2323 4375
kc 1200 3119
row 4377 1259 2329 2331
kc 1197 3119
row 4379 1259 2335 2337
kc 1200 3122
subst 2342 2328 2070 4377 4379
row 4381 1259 2341 4382
kc 1197 3122
row 4384 1259 2346 2348
kc 1200 3124
subst 2324 2334 2340 4381 4384
row 4386 1259 2351 4387
kc 1197 3124
row 4389 1259 2355 2357
kc 1200 3127
subst 2361 2318 2340 4386 4389
row 4391 1259 2360 4392
kc 1197 3127
row 4394 1259 1094 1195
kc 1200 3129
spec 1093 2 4394
row 4396 1259 2147 4397
kc 1197 3129
spec 2146 2 4396
row 4399 1259 2154 4400
kc 1200 3132
spec 2153 2 4399
row 4402 1259 2159 4403
kc 1197 3132
row 4405 1259 2164 2166
kc 1200 3135
subst 2170 2158 1846 4402 4405
row 4407 1259 2169 4408
kc 1197 3135
row 4410 1259 1094 1195
kc 1200 3137
spec 1093 2 4410
row 4412 1259 2147 4413
kc 1197 3137
spec 2146 1790 4412
row 4415 1259 2182 4416
kc 1200 3140
spec 2181 2 4415
row 4418 1259 2187 4419
kc 1197 3140
subst 2192 2163 1902 4407 4418
row 4421 1259 2191 4422
kc 1200 3143
row 4424 1259 2197 2199
kc 1197 3143
subst 2203 2186 1902 4421 4424
row 4426 1259 2202 4427
kc 1200 3146
row 4429 1259 1094 1195
kc 1197 3146
spec 1093 2 4429
row 4431 1259 2147 4432
kc 1200 3149
spec 2146 1846 4431
row 4434 1259 2215 4435
kc 1197 3149
spec 2214 2 4434
row 4437 1259 2220 4438
kc 1200 3151
subst 2225 2196 1958 4426 4437
row 4440 1259 2224 4441
kc 1197 3151
row 4443 1259 2230 2232
kc 1200 3154
subst 2236 2219 1958 4440 4443
row 4445 1259 2235 4446
kc 1197 3154
row 4448 1259 1094 1195
kc 1200 3156
spec 1093 2 4448
row 4450 1259 2147 4451
kc 1197 3156
spec 2146 1902 4450
row 4453 1259 2248 4454
kc 1200 3159
spec 2247 2 4453
row 4456 1259 2253 4457
kc 1197 3159
subst 2258 2229 2014 4445 4456
row 4459 1259 2257 4460
kc 1200 3161
row 4462 1259 2263 2265
kc 1197 3161
subst 2269 2252 2014 4459 4462
row 4464 1259 2268 4465
kc 1200 3164
row 4467 1259 1094 1195
kc 1197 3164
spec 1093 2 4467
row 4469 1259 2147 4470
kc 1200 3167
spec 2146 1958 4469
row 4472 1259 2281 4473
kc 1197 3167
spec 2280 2 4472
row 4475 1259 2286 4476
kc 1200 3169
subst 2291 2262 2070 4464 4475
row 4478 1259 2290 4479
kc 1197 3169
row 4481 1259 2453 2455
kc 1200 3172
row 4483 1259 2459 2461
kc 1197 3172
subst 2466 2452 2014 4481 4483
row 4485 1259 2465 4486
kc 1200 3175
row 4488 1259 2470 2472
kc 1197 3175
subst 2291 2458 2464 4485 4488
row 4490 1259 2475 4491
kc 1200 3178
row 4493 1259 2479 2481
kc 1197 3178
subst 2485 2285 2464 4490 4493
row 4495 1259 2484 4496
kc 1200 3181
row 4498 1259 1094 1195
kc 1197 3181
spec 1093 2 4498
row 4500 1259 2147 4501
kc 1200 3183
spec 2146 2 4500
row 4503 1259 2154 4504
kc 1197 3183
spec 2153 2 4503
row 4506 1259 2159 4507
kc 1200 3186
row 4509 1259 2164 2166
kc 1197 3186
subst 2170 2158 1846 4506 4509
row 4511 1259 2169 4512
kc 1200 3188
row 4514 1259 1094 1195
kc 1197 3188
spec 1093 2 4514
row 4516 1259 2147 4517
kc 1200 3191
spec 2146 1790 4516
row 4519 1259 2182 4520
kc 1197 3191
spec 2181 2 4519
row 4522 1259 2187 4523
kc 1200 3193
subst 2192 2163 1902 4511 4522
row 4525 1259 2191 4526
kc 1197 3193
row 4528 1259 2197 2199
kc 1200 3196
subst 2203 2186 1902 4525 4528
row 4530 1259 2202 4531
kc 1197 3196
row 4533 1259 1094 1195
kc 1200 3199
spec 1093 2 4533
row 4535 1259 2147 4536
kc 1197 3199
spec 2146 1846 4535
row 4538 1259 2215 4539
kc 1200 3201
spec 2214 2 4538
row 4541 1259 2220 4542
kc 1197 3201
subst 2225 2196 1958 4530 4541
row 4544 1259 2224 4545
kc 1200 3204
row 4547 1259 2230 2232
kc 1197 3204
subst 2236 2219 1958 4544 4547
row 4549 1259 2235 4550
kc 1200 3207
row 4552 1259 1094 1195
kc 1197 3207
spec 1093 2 4552
row 4554 1259 2147 4555
kc 1200 3210
spec 2146 1902 4554
row 4557 1259 2248 4558
kc 1197 3210
spec 2247 2 4557
row 4560 1259 2253 4561
kc 1200 3213
subst 2258 2229 2014 4549 4560
row 4563 1259 2257 4564
kc 1197 3213
row 4566 1259 2558 2560
kc 1200 3215
row 4568 1259 2564 2566
kc 1197 3215
subst 2571 2557 1958 4566 4568
row 4570 1259 2570 4571
kc 1200 3218
row 4573 1259 2575 2577
kc 1197 3218
subst 2258 2563 2569 4570 4573
row 4575 1259 2580 4576
kc 1200 3221
row 4578 1259 2584 2586
kc 1197 3221
subst 2590 2252 2569 4575 4578
row 4580 1259 2589 4581
kc 1200 3224
row 4583 1259 1094 1195
kc 1197 3224
spec 1093 2 4583
row 4585 1259 2147 4586
kc 1200 3226
spec 2146 2 4585
row 4588 1259 2154 4589
kc 1197 3226
spec 2153 2 4588
row 4591 1259 2159 4592
kc 1200 3229
row 4594 1259 2164 2166
kc 1197 3229
subst 2170 2158 1846 4591 4594
row 4596 1259 2169 4597
kc 1200 3231
row 4599 1259 1094 1195
kc 1197 3231
spec 1093 2 4599
row 4601 1259 2147 4602
kc 1200 3234
spec 2146 1790 4601
row 4604 1259 2182 4605
kc 1197 3234
spec 2181 2 4604
row 4607 1259 2187 4608
kc 1200 3237
subst 2192 2163 1902 4596 4607
row 4610 1259 2191 4611
kc 1197 3237
row 4613 1259 2197 2199
kc 1200 3240
subst 2203 2186 1902 4610 4613
row 4615 1259 2202 4616
kc 1197 3240
row 4618 1259 1094 1195
kc 1200 3243
spec 1093 2 4618
row 4620 1259 2147 4621
kc 1197 3243
spec 2146 1846 4620
row 4623 1259 2215 4624
kc 1200 3245
spec 2214 2 4623
row 4626 1259 2220 4627
kc 1197 3245
subst 2225 2196 1958 4615 4626
row 4629 1259 2224 4630
kc 1200 3248
row 4632 1259 2644 2646
kc 1197 3248
row 4634 1259 2650 2652
kc 1200 3250
subst 2657 2643 1902 4632 4634
row 4636 1259 2656 4637
kc 1197 3250
row 4639 1259 2661 2663
kc 1200 3253
subst 2225 2649 2655 4636 4639
row 4641 1259 2666 4642
kc 1197 3253
row 4644 1259 2670 2672
kc 1200 3256
subst 2676 2219 2655 4641 4644
row 4646 1259 2675 4647
kc 1197 3256
row 4649 1259 1094 1195
kc 1200 3259
spec 1093 2 4649
row 4651 1259 2147 4652
kc 1197 3259
spec 2146 2 4651
row 4654 1259 2154 4655
kc 1200 3262
spec 2153 2 4654
row 4657 1259 2159 4658
kc 1197 3262
row 4660 1259 2164 2166
kc 1200 3264
subst 2170 2158 1846 4657 4660
row 4662 1259 2169 4663
kc 1197 3264
row 4665 1259 1094 1195
kc 1200 3267
spec 1093 2 4665
row 4667 1259 2147 4668
kc 1197 3267
spec 2146 1790 4667
row 4670 1259 2182 4671
kc 1200 3269
spec 2181 2 4670
row 4673 1259 2187 4674
kc 1197 3269
subst 2192 2163 1902 4662 4673
row 4676 1259 2191 4677
kc 1200 3272
row 4679 1259 2711 2713
kc 1197 3272
row 4681 1259 2717 2719
kc 1200 3275
subst 2724 2710 1846 4679 4681
row 4683 1259 2723 4684
kc 1197 3275
row 4686 1259 2728 2730
kc 1200 3278
subst 2192 2716 2722 4683 4686
row 4688 1259 2733 4689
kc 1197 3278
row 4691 1259 2737 2739
kc 1200 3281
subst 2743 2186 2722 4688 4691
row 4693 1259 2742 4694
kc 1197 3281
row 4696 1259 1094 1195
kc 1200 3283
spec 1093 2 4696
row 4698 1259 2147 4699
kc 1197 3283
spec 2146 2 4698
row 4701 1259 2154 4702
kc 1200 3286
spec 2153 2 4701
row 4704 1259 2159 4705
kc 1197 3286
row 4707 1259 2759 2761
kc 1200 3288
row 4709 1259 2765 2767
kc 1197 3288
subst 2772 2758 1790 4707 4709
row 4711 1259 2771 4712
kc 1200 3291
row 4714 1259 2776 2778
kc 1197 3291
subst 2782 2764 2770 4711 4714
row 4716 1259 2781 4717
kc 1200 3294
row 4719 1259 2786 2788
kc 1197 3294
subst 2792 2158 2770 4716 4719
row 4721 1259 2791 4722
kc 1200 3297
row 4724 1259 2797 2799
kc 1197 3297
row 4726 1259 2803 2805
kc 1200 3300
subst 2809 2796 2 4724 4726
row 4728 1259 2808 4729
kc 1197 3300
row 4731 1259 2813 2815
kc 1200 3302
subst 2819 2802 3 4728 4731
row 4733 1259 2818 4734
kc 1197 3302
row 4736 1259 2823 2825
kc 1200 3305
subst 2829 1790 3 4733 4736
row 4738 1259 2828 4739
kc 1197 3305
row 4741 1259 2833 2835
kc 1200 3307
subst 2839 3 1790 4738 4741
row 4743 1259 2838 4744
kc 1197 3307
subst 2844 2770 2158 4721 4743
row 4746 1259 2843 4747
kc 1200 3310
subst 2844 2158 1846 4704 4746
row 4749 1259 2848 4750
kc 1197 3310
row 4752 1259 2852 2854
kc 1200 3313
subst 2858 4 1846 4749 4752
row 4754 1259 2857 4755
kc 1197 3313
subst 2863 2722 2186 4693 4754
row 4757 1259 2862 4758
kc 1200 3316
subst 2863 2186 1902 4676 4757
row 4760 1259 2867 4761
kc 1197 3316
row 4763 1259 2871 2873
kc 1200 3319
subst 2877 5 1902 4760 4763
row 4765 1259 2876 4766
kc 1197 3319
subst 2882 2655 2219 4646 4765
row 4768 1259 2881 4769
kc 1200 3321
subst 2882 2219 1958 4629 4768
row 4771 1259 2886 4772
kc 1197 3321
row 4774 1259 2890 2892
kc 1200 3323
subst 2896 63 1958 4771 4774
row 4776 1259 2895 4777
kc 1197 3323
subst 2901 2569 2252 4580 4776
row 4779 1259 2900 4780
kc 1200 3326
subst 2901 2252 2014 4563 4779
row 4782 1259 2905 4783
kc 1197 3326
row 4785 1259 2909 2911
kc 1200 3328
subst 2915 64 2014 4782 4785
row 4787 1259 2914 4788
kc 1197 3328
subst 2920 2464 2285 4495 4787
row 4790 1259 2919 4791
kc 1200 3331
subst 2920 2285 2070 4478 4790
row 4793 1259 2924 4794
kc 1197 3331
row 4796 1259 2928 2930
kc 1200 3333
subst 2934 65 2070 4793 4796
row 4798 1259 2933 4799
kc 1197 3333
subst 2939 2340 2318 4391 4798
row 4801 1259 2938 4802
kc 1200 3336
subst 2939 2318 2126 4374 4801
row 4804 1259 2943 4805
kc 1197 3336
row 4807 1259 2947 2949
kc 1200 3338
subst 2953 66 2126 4804 4807
row 4809 1259 2952 4810
kc 1197 3338
subst 2958 2127 1360 4268 4809
row 4812 1259 2957 4813
kc 1200 3341
row 4815 1259 2962 2964
kc 1197 3341
subst 2969 67 1360 4812 4815
row 4817 1259 2967 4818
kc 1200 3344
subst 2974 1724 1361 4039 4817
row 4820 1259 2973 4821
kc 1197 3344
row 4823 1259 2962 2964
kc 1200 3347
subst 2981 77 1361 4820 4823
row 4825 1259 2980 4826
kc 1197 3347
row 4828 1259 1060 1195
kc 1200 3349
spec 1059 7 4828
row 4830 1259 1059 4831
kc 1197 3349
row 4833 1259 1745 1747
kc 1200 3352
subst 1753 1058 7 4830 4833
row 4835 1259 1750 4836
kc 1197 3352
row 4838 1259 1060 1195
kc 1200 3354
spec 1059 7 4838
row 4840 1259 1059 4841
kc 1197 3354
row 4843 1259 1763 1765
kc 1200 3357
subst 1771 1058 7 4840 4843
row 4845 1259 1768 4846
kc 1197 3357
subst 1776 1744 91 4835 4845
row 4848 1259 1775 4849
kc 1200 3360
row 4851 1259 1042 1195
kc 1197 3360
spec 1041 2 4851
row 4853 1259 1786 4854
kc 1200 3363
spec 1785 2 4853
row 4856 1259 1793 4857
kc 1197 3363
spec 1792 7 4856
row 4859 1259 1792 4860
kc 1200 3366
subst 1802 1762 91 4848 4859
row 4862 1259 1800 4863
kc 1197 3366
row 4865 1259 1807 1809
kc 1200 3368
subst 1814 1791 91 4862 4865
row 4867 1259 1812 4868
kc 1197 3368
row 4870 1259 1060 1195
kc 1200 3371
spec 1059 7 4870
row 4872 1259 1059 4873
kc 1197 3371
row 4875 1259 1824 1826
kc 1200 3373
subst 1832 1058 7 4872 4875
row 4877 1259 1829 4878
kc 1197 3373
subst 1837 1806 1353 4867 4877
row 4880 1259 1836 4881
kc 1200 3376
row 4883 1259 1042 1195
kc 1197 3376
spec 1041 2 4883
row 4885 1259 1786 4886
kc 1200 3379
spec 1785 1790 4885
row 4888 1259 1849 4889
kc 1197 3379
spec 1848 7 4888
row 4891 1259 1848 4892
kc 1200 3382
subst 1858 1823 1353 4880 4891
row 4894 1259 1856 4895
kc 1197 3382
row 4897 1259 1863 1865
kc 1200 3385
subst 1870 1847 1353 4894 4897
row 4899 1259 1868 4900
kc 1197 3385
row 4902 1259 1060 1195
kc 1200 3387
spec 1059 7 4902
row 4904 1259 1059 4905
kc 1197 3387
row 4907 1259 1880 1882
kc 1200 3390
subst 1888 1058 7 4904 4907
row 4909 1259 1885 4910
kc 1197 3390
subst 1893 1862 1354 4899 4909
row 4912 1259 1892 4913
kc 1200 3392
row 4915 1259 1042 1195
kc 1197 3392
spec 1041 2 4915
row 4917 1259 1786 4918
kc 1200 3395
spec 1785 1846 4917
row 4920 1259 1905 4921
kc 1197 3395
spec 1904 7 4920
row 4923 1259 1904 4924
kc 1200 3398
subst 1914 1879 1354 4912 4923
row 4926 1259 1912 4927
kc 1197 3398
row 4929 1259 1919 1921
kc 1200 3401
subst 1926 1903 1354 4926 4929
row 4931 1259 1924 4932
kc 1197 3401
row 4934 1259 1060 1195
kc 1200 3404
spec 1059 7 4934
row 4936 1259 1059 4937
kc 1197 3404
row 4939 1259 1936 1938
kc 1200 3406
subst 1944 1058 7 4936 4939
row 4941 1259 1941 4942
kc 1197 3406
subst 1949 1918 1355 4931 4941
row 4944 1259 1948 4945
kc 1200 3409
row 4947 1259 1042 1195
kc 1197 3409
spec 1041 2 4947
row 4949 1259 1786 4950
kc 1200 3411
spec 1785 1902 4949
row 4952 1259 1961 4953
kc 1197 3411
spec 1960 7 4952
row 4955 1259 1960 4956
kc 1200 3414
subst 1970 1935 1355 4944 4955
row 4958 1259 1968 4959
kc 1197 3414
row 4961 1259 1975 1977
kc 1200 3417
subst 1982 1959 1355 4958 4961
row 4963 1259 1980 4964
kc 1197 3417
row 4966 1259 1060 1195
kc 1200 3420
spec 1059 7 4966
row 4968 1259 1059 4969
kc 1197 3420
row 4971 1259 1992 1994
kc 1200 3423
subst 2000 1058 7 4968 4971
row 4973 1259 1997 4974
kc 1197 3423
subst 2005 1974 1356 4963 4973
row 4976 1259 2004 4977
kc 1200 3425
row 4979 1259 1042 1195
kc 1197 3425
spec 1041 2 4979
row 4981 1259 1786 4982
kc 1200 3427
spec 1785 1958 4981
row 4984 1259 2017 4985
kc 1197 3427
spec 2016 7 4984
row 4987 1259 2016 4988
kc 1200 3430
subst 2026 1991 1356 4976 4987
row 4990 1259 2024 4991
kc 1197 3430
row 4993 1259 2031 2033
kc 1200 3432
subst 2038 2015 1356 4990 4993
row 4995 1259 2036 4996
kc 1197 3432
row 4998 1259 1060 1195
kc 1200 3435
spec 1059 7 4998
row 5000 1259 1059 5001
kc 1197 3435
row 5003 1259 2048 2050
kc 1200 3437
subst 2056 1058 7 5000 5003
row 5005 1259 2053 5006
kc 1197 3437
subst 2061 2030 1357 4995 5005
row 5008 1259 2060 5009
kc 1200 3440
row 5011 1259 1042 1195
kc 1197 3440
spec 1041 2 5011
row 5013 1259 1786 5014
kc 1200 3442
spec 1785 2014 5013
row 5016 1259 2073 5017
kc 1197 3442
spec 2072 7 5016
row 5019 1259 2072 5020
kc 1200 3445
subst 2082 2047 1357 5008 5019
row 5022 1259 2080 5023
kc 1197 3445
row 5025 1259 2087 2089
kc 1200 3448
subst 2094 2071 1357 5022 5025
row 5027 1259 2092 5028
kc 1197 3448
row 5030 1259 1060 1195
kc 1200 3451
spec 1059 7 5030
row 5032 1259 1059 5033
kc 1197 3451
row 5035 1259 2104 2106
kc 1200 3453
subst 2112 1058 7 5032 5035
row 5037 1259 2109 5038
kc 1197 3453
subst 2117 2086 1360 5027 5037
row 5040 1259 2116 5041
kc 1200 3456
row 5043 1259 1042 1195
kc 1197 3456
spec 1041 2 5043
row 5045 1259 1786 5046
kc 1200 3458
spec 1785 2070 5045
row 5048 1259 2129 5049
kc 1197 3458
spec 2128 7 5048
row 5051 1259 2128 5052
kc 1200 3461
subst 2138 2103 1360 5040 5051
row 5054 1259 2136 5055
kc 1197 3461
row 5057 1259 1094 1195
kc 1200 3464
spec 1093 2 5057
row 5059 1259 2147 5060
kc 1197 3464
spec 2146 2 5059
row 5062 1259 2154 5063
kc 1200 3467
spec 2153 2 5062
row 5065 1259 2159 5066
kc 1197 3467
row 5068 1259 2164 2166
kc 1200 3470
subst 2170 2158 1846 5065 5068
row 5070 1259 2169 5071
kc 1197 3470
row 5073 1259 1094 1195
kc 1200 3472
spec 1093 2 5073
row 5075 1259 2147 5076
kc 1197 3472
spec 2146 1790 5075
row 5078 1259 2182 5079
kc 1200 3475
spec 2181 2 5078
row 5081 1259 2187 5082
kc 1197 3475
subst 2192 2163 1902 5070 5081
row 5084 1259 2191 5085
kc 1200 3477
row 5087 1259 2197 2199
kc 1197 3477
subst 2203 2186 1902 5084 5087
row 5089 1259 2202 5090
kc 1200 3480
row 5092 1259 1094 1195
kc 1197 3480
spec 1093 2 5092
row 5094 1259 2147 5095
kc 1200 3483
spec 2146 1846 5094
row 5097 1259 2215 5098
kc 1197 3483
spec 2214 2 5097
row 5100 1259 2220 5101
kc 1200 3486
subst 2225 2196 1958 5089 5100
row 5103 1259 2224 5104
kc 1197 3486
row 5106 1259 2230 2232
kc 1200 3489
subst 2236 2219 1958 5103 5106
row 5108 1259 2235 5109
kc 1197 3489
row 5111 1259 1094 1195
kc 1200 3491
spec 1093 2 5111
row 5113 1259 2147 5114
kc 1197 3491
spec 2146 1902 5113
row 5116 1259 2248 5117
kc 1200 3494
spec 2247 2 5116
row 5119 1259 2253 5120
kc 1197 3494
subst 2258 2229 2014 5108 5119
row 5122 1259 2257 5123
kc 1200 3496
row 5125 1259 2263 2265
kc 1197 3496
subst 2269 2252 2014 5122 5125
row 5127 1259 2268 5128
kc 1200 3499
row 5130 1259 1094 1195
kc 1197 3499
spec 1093 2 5130
row 5132 1259 2147 5133
kc 1200 3502
spec 2146 1958 5132
row 5135 1259 2281 5136
kc 1197 3502
spec 2280 2 5135
row 5138 1259 2286 5139
kc 1200 3505
subst 2291 2262 2070 5127 5138
row 5141 1259 2290 5142
kc 1197 3505
row 5144 1259 2296 2298
kc 1200 3508
subst 2302 2285 2070 5141 5144
row 5146 1259 2301 5147
kc 1197 3508
row 5149 1259 1094 1195
kc 1200 3510
spec 1093 2 5149
row 5151 1259 2147 5152
kc 1197 3510
spec 2146 2014 5151
row 5154 1259 2314 5155
kc 1200 3512
spec 2313 2 5154
row 5157 1259 2319 5158
kc 1197 3512
subst 2324 2295 2126 5146 5157
row 5160 1259 2323 5161
kc 1200 3515
row 5163 1259 2329 2331
kc 1197 3515
row 5165 1259 2335 2337
kc 1200 3517
subst 2342 2328 2070 5163 5165
row 5167 1259 2341 5168
kc 1197 3517
row 5170 1259 2346 2348
kc 1200 3520
subst 2324 2334 2340 5167 5170
row 5172 1259 2351 5173
kc 1197 3520
row 5175 1259 2355 2357
kc 1200 3522
subst 2361 2318 2340 5172 5175
row 5177 1259 2360 5178
kc 1197 3522
row 5180 1259 1094 1195
kc 1200 3525
spec 1093 2 5180
row 5182 1259 2147 5183
kc 1197 3525
spec 2146 2 5182
row 5185 1259 2154 5186
kc 1200 3527
spec 2153 2 5185
row 5188 1259 2159 5189
kc 1197 3527
row 5191 1259 2164 2166
kc 1200 3530
subst 2170 2158 1846 5188 5191
row 5193 1259 2169 5194
kc 1197 3530
row 5196 1259 1094 1195
kc 1200 3533
spec 1093 2 5196
row 5198 1259 2147 5199
kc 1197 3533
spec 2146 1790 5198
row 5201 1259 2182 5202
kc 1200 3536
spec 2181 2 5201
row 5204 1259 2187 5205
kc 1197 3536
subst 2192 2163 1902 5193 5204
row 5207 1259 2191 5208
kc 1200 3538
row 5210 1259 2197 2199
kc 1197 3538
subst 2203 2186 1902 5207 5210
row 5212 1259 2202 5213
kc 1200 3541
row 5215 1259 1094 1195
kc 1197 3541
spec 1093 2 5215
row 5217 1259 2147 5218
kc 1200 3543
spec 2146 1846 5217
row 5220 1259 2215 5221
kc 1197 3543
spec 2214 2 5220
row 5223 1259 2220 5224
kc 1200 3546
subst 2225 2196 1958 5212 5223
row 5226 1259 2224 5227
kc 1197 3546
row 5229 1259 2230 2232
kc 1200 3549
subst 2236 2219 1958 5226 5229
row 5231 1259 2235 5232
kc 1197 3549
row 5234 1259 1094 1195
kc 1200 3552
spec 1093 2 5234
row 5236 1259 2147 5237
kc 1197 3552
spec 2146 1902 5236
row 5239 1259 2248 5240
kc 1200 3555
spec 2247 2 5239
row 5242 1259 2253 5243
kc 1197 3555
subst 2258 2229 2014 5231 5242
row 5245 1259 2257 5246
kc 1200 3557
row 5248 1259 2263 2265
kc 1197 3557
subst 2269 2252 2014 5245 5248
row 5250 1259 2268 5251
kc 1200 3560
row 5253 1259 1094 1195
kc 1197 3560
spec 1093 2 5253
row 5255 1259 2147 5256
kc 1200 3562
spec 2146 1958 5255
row 5258 1259 2281 5259
kc 1197 3562
spec 2280 2 5258
row 5261 1259 2286 5262
kc 1200 3565
subst 2291 2262 2070 5250 5261
row 5264 1259 2290 5265
kc 1197 3565
row 5267 1259 2453 2455
kc 1200 3568
row 5269 1259 2459 2461
kc 1197 3568
subst 2466 2452 2014 5267 5269
row 5271 1259 2465 5272
kc 1200 3571
row 5274 1259 2470 2472
kc 1197 3571
subst 2291 2458 2464 5271 5274
row 5276 1259 2475 5277
kc 1200 3574
row 5279 1259 2479 2481
kc 1197 3574
subst 2485 2285 2464 5276 5279
row 5281 1259 2484 5282
kc 1200 3576
row 5284 1259 1094 1195
kc 1197 3576
spec 1093 2 5284
row 5286 1259 2147 5287
kc 1200 3578
spec 2146 2 5286
row 5289 1259 2154 5290
kc 1197 3578
spec 2153 2 5289
row 5292 1259 2159 5293
kc 1200 3581
row 5295 1259 2164 2166
kc 1197 3581
subst 2170 2158 1846 5292 5295
row 5297 1259 2169 5298
kc 1200 3583
row 5300 1259 1094 1195
kc 1197 3583
spec 1093 2 5300
row 5302 1259 2147 5303
kc 1200 3586
spec 2146 1790 5302
row 5305 1259 2182 5306
kc 1197 3586
spec 2181 2 5305
row 5308 1259 2187 5309
kc 1200 3588
subst 2192 2163 1902 5297 5308
row 5311 1259 2191 5312
kc 1197 3588
row 5314 1259 2197 2199
kc 1200 3591
subst 2203 2186 1902 5311 5314
row 5316 1259 2202 5317
kc 1197 3591
row 5319 1259 1094 1195
kc 1200 3593
spec 1093 2 5319
row 5321 1259 2147 5322
kc 1197 3593
spec 2146 1846 5321
row 5324 1259 2215 5325
kc 1200 3596
spec 2214 2 5324
row 5327 1259 2220 5328
kc 1197 3596
subst 2225 2196 1958 5316 5327
row 5330 1259 2224 5331
kc 1200 3599
row 5333 1259 2230 2232
kc 1197 3599
subst 2236 2219 1958 5330 5333
row 5335 1259 2235 5336
kc 1200 3602
row 5338 1259 1094 1195
kc 1197 3602
spec 1093 2 5338
row 5340 1259 2147 5341
kc 1200 3604
spec 2146 1902 5340
row 5343 1259 2248 5344
kc 1197 3604
spec 2247 2 5343
row 5346 1259 2253 5347
kc 1200 3607
subst 2258 2229 2014 5335 5346
row 5349 1259 2257 5350
kc 1197 3607
row 5352 1259 2558 2560
kc 1200 3609
row 5354 1259 2564 2566
kc 1197 3609
subst 2571 2557 1958 5352 5354
row 5356 1259 2570 5357
kc 1200 3612
row 5359 1259 2575 2577
kc 1197 3612
subst 2258 2563 2569 5356 5359
row 5361 1259 2580 5362
kc 1200 3615
row 5364 1259 2584 2586
kc 1197 3615
subst 2590 2252 2569 5361 5364
row 5366 1259 2589 5367
kc 1200 3618
row 5369 1259 1094 1195
kc 1197 3618
spec 1093 2 5369
row 5371 1259 2147 5372
kc 1200 3621
spec 2146 2 5371
row 5374 1259 2154 5375
kc 1197 3621
spec 2153 2 5374
row 5377 1259 2159 5378
kc 1200 3623
row 5380 1259 2164 2166
kc 1197 3623
subst 2170 2158 1846 5377 5380
row 5382 1259 2169 5383
kc 1200 3625
row 5385 1259 1094 1195
kc 1197 3625
spec 1093 2 5385
row 5387 1259 2147 5388
kc 1200 3628
spec 2146 1790 5387
row 5390 1259 2182 5391
kc 1197 3628
spec 2181 2 5390
row 5393 1259 2187 5394
kc 1200 3630
subst 2192 2163 1902 5382 5393
row 5396 1259 2191 5397
kc 1197 3630
row 5399 1259 2197 2199
kc 1200 3633
subst 2203 2186 1902 5396 5399
row 5401 1259 2202 5402
kc 1197 3633
row 5404 1259 1094 1195
kc 1200 3635
spec 1093 2 5404
row 5406 1259 2147 5407
kc 1197 3635
spec 2146 1846 5406
row 5409 1259 2215 5410
kc 1200 3638
spec 2214 2 5409
row 5412 1259 2220 5413
kc 1197 3638
subst 2225 2196 1958 5401 5412
row 5415 1259 2224 5416
kc 1200 3640
row 5418 1259 2644 2646
kc 1197 3640
row 5420 1259 2650 2652
kc 1200 3643
subst 2657 2643 1902 5418 5420
row 5422 1259 2656 5423
kc 1197 3643
row 5425 1259 2661 2663
kc 1200 3646
subst 2225 2649 2655 5422 5425
row 5427 1259 2666 5428
kc 1197 3646
row 5430 1259 2670 2672
kc 1200 3649
subst 2676 2219 2655 5427 5430
row 5432 1259 2675 5433
kc 1197 3649
row 5435 1259 1094 1195
kc 1200 3651
spec 1093 2 5435
row 5437 1259 2147 5438
kc 1197 3651
spec 2146 2 5437
row 5440 1259 2154 5441
kc 1200 3653
spec 2153 2 5440
row 5443 1259 2159 5444
kc 1197 3653
row 5446 1259 2164 2166
kc 1200 3656
subst 2170 2158 1846 5443 5446
row 5448 1259 2169 5449
kc 1197 3656
row 5451 1259 1094 1195
kc 1200 3658
spec 1093 2 5451
row 5453 1259 2147 5454
kc 1197 3658
spec 2146 1790 5453
row 5456 1259 2182 5457
kc 1200 3661
spec 2181 2 5456
row 5459 1259 2187 5460
kc 1197 3661
subst 2192 2163 1902 5448 5459
row 5462 1259 2191 5463
kc 1200 3663
row 5465 1259 2711 2713
kc 1197 3663
row 5467 1259 2717 2719
kc 1200 3666
subst 2724 2710 1846 5465 5467
row 5469 1259 2723 5470
kc 1197 3666
row 5472 1259 2728 2730
kc 1200 3668
subst 2192 2716 2722 5469 5472
row 5474 1259 2733 5475
kc 1197 3668
row 5477 1259 2737 2739
kc 1200 3670
subst 2743 2186 2722 5474 5477
row 5479 1259 2742 5480
kc 1197 3670
row 5482 1259 1094 1195
kc 1200 3673
spec 1093 2 5482
row 5484 1259 2147 5485
kc 1197 3673
spec 2146 2 5484
row 5487 1259 2154 5488
kc 1200 3675
spec 2153 2 5487
row 5490 1259 2159 5491
kc 1197 3675
row 5493 1259 2759 2761
kc 1200 3678
row 5495 1259 2765 2767
kc 1197 3678
subst 2772 2758 1790 5493 5495
row 5497 1259 2771 5498
kc 1200 3680
row 5500 1259 2776 2778
kc 1197 3680
subst 2782 2764 2770 5497 5500
row 5502 1259 2781 5503
kc 1200 3683
row 5505 1259 2786 2788
kc 1197 3683
subst 2792 2158 2770 5502 5505
row 5507 1259 2791 5508
kc 1200 3685
row 5510 1259 2797 2799
kc 1197 3685
row 5512 1259 2803 2805
kc 1200 3688
subst 2809 2796 2 5510 5512
row 5514 1259 2808 5515
kc 1197 3688
row 5517 1259 2813 2815
kc 1200 3691
subst 2819 2802 3 5514 5517
row 5519 1259 2818 5520
kc 1197 3691
row 5522 1259 2823 2825
kc 1200 3694
subst 2829 1790 3 5519 5522
row 5524 1259 2828 5525
kc 1197 3694
row 5527 1259 2833 2835
kc 1200 3696
subst 2839 3 1790 5524 5527
row 5529 1259 2838 5530
kc 1197 3696
subst 2844 2770 2158 5507 5529
row 5532 1259 2843 5533
kc 1200 3699
subst 2844 2158 1846 5490 5532
row 5535 1259 2848 5536
kc 1197 3699
row 5538 1259 2852 2854
kc 1200 3702
subst 2858 4 1846 5535 5538
row 5540 1259 2857 5541
kc 1197 3702
subst 2863 2722 2186 5479 5540
row 5543 1259 2862 5544
kc 1200 3705
subst 2863 2186 1902 5462 5543
row 5546 1259 2867 5547
kc 1197 3705
row 5549 1259 2871 2873
kc 1200 3707
subst 2877 5 1902 5546 5549
row 5551 1259 2876 5552
kc 1197 3707
subst 2882 2655 2219 5432 5551
row 5554 1259 2881 5555
kc 1200 3710
subst 2882 2219 1958 5415 5554
row 5557 1259 2886 5558
kc 1197 3710
row 5560 1259 2890 2892
kc 1200 3713
subst 2896 63 1958 5557 5560
row 5562 1259 2895 5563
kc 1197 3713
subst 2901 2569 2252 5366 5562
row 5565 1259 2900 5566
kc 1200 3716
subst 2901 2252 2014 5349 5565
row 5568 1259 2905 5569
kc 1197 3716
row 5571 1259 2909 2911
kc 1200 3718
subst 2915 64 2014 5568 5571
row 5573 1259 2914 5574
kc 1197 3718
subst 2920 2464 2285 5281 5573
row 5576 1259 2919 5577
kc 1200 3721
subst 2920 2285 2070 5264 5576
row 5579 1259 2924 5580
kc 1197 3721
row 5582 1259 2928 2930
kc 1200 3724
subst 2934 65 2070 5579 5582
row 5584 1259 2933 5585
kc 1197 3724
subst 2939 2340 2318 5177 5584
row 5587 1259 2938 5588
kc 1200 3727
subst 2939 2318 2126 5160 5587
row 5590 1259 2943 5591
kc 1197 3727
row 5593 1259 2947 2949
kc 1200 3729
subst 2953 66 2126 5590 5593
row 5595 1259 2952 5596
kc 1197 3729
subst 2958 2127 1360 5054 5595
row 5598 1259 2957 5599
kc 1200 3732
row 5601 1259 3758 3760
kc 1197 3732
subst 3765 67 1360 5598 5601
row 5603 1259 3763 5604
kc 1200 3735
subst 3770 1361 77 4825 5603
row 5606 1259 3769 5607
kc 1197 3735
subst 3770 77 31 3800 5606
row 5609 1259 1324 5610
kc 1200 3738
subst 3770 31 1242 3790 5609
row 5612 1259 1287 5613
kc 1197 3738
mp 1287 1285 5612
row 5615 1259 68 5616
kc 1200 3740
mp 68 1261 5615
row 5618 1259 16 5619
kc 1197 3740
intro 5618
row 5621 1256 1233 5622
kc 1200 3743
mp 1233 1229 5621
row 5624 1256 16 5625
kc 1197 3743
intro 5624
row 5627 1255 1224 5628
kc 1200 3746
gen 5627
row 5630 1220 1225 5631
kc 1197 3746
mp 1225 1222 5630
row 5633 1220 16 5634
kc 1200 3749
imp 1218 16
intro 5633
row 5636 1219 5637 5638
kc 1197 3749
dne 5636
row 5640 1219 71 5641
kc 1200 3751
intro 5640
row 5643 1192 72 5644
kc 1197 3751
gen 5643
row 5646 1192 73 5647
kc 1200 3754
gen 5646
row 5649 1192 74 5650
kc 1197 3754
mp 74 1213 5649
row 5652 1192 1210 5653
kc 1200 3757
imp 46 1210
intro 5652
row 5655 1191 5656 5657
kc 1197 3757
cc 42 1191
row 5659 5660 862 1195
kc 1200 3762
* 3 133
+ 5663 2
* 5664 5664
= 8 5665
imp 670 5666
* 3 134
+ 5668 2
* 5669 5669
= 845 5670
imp 5671 16
all 5672
imp 5673 16
imp 5674 16
imp 552 5675
imp 5676 16
imp 675 5677
imp 5678 16
imp 5667 5679
imp 5680 16
= 7 5665
imp 670 5682
= 676 5670
imp 5684 16
all 5685
imp 5686 16
imp 5687 16
imp 556 5688
imp 5689 16
imp 675 5690
imp 5691 16
imp 5683 5692
imp 5693 16
imp 5694 472
imp 5681 5695
all 5696
all 5697
all 5698
spec 861 11 5659
row 5662 5660 5699 5700
kc 1197 3762
= 8 1237
imp 6 5703
= 357 5
imp 5705 16
all 5706
imp 5707 16
+ 26 28
= 5709 5665
imp 5710 16
all 5711
imp 5712 16
imp 5713 16
imp 5708 5714
imp 5715 16
imp 19 5716
imp 5717 16
imp 5704 5718
imp 5719 16
imp 6 1337
= 27 5665
imp 5722 16
all 5723
imp 5724 16
imp 5725 16
imp 25 5726
imp 5727 16
imp 19 5728
imp 5729 16
imp 5721 5730
imp 5731 16
imp 5732 472
imp 5720 5733
all 5734
all 5735
spec 5698 5 5662
row 5702 5660 5736 5737
kc 1200 3768
= 8 31
imp 6 5740
= 5709 1237
imp 5742 16
all 5743
imp 5744 16
imp 5745 16
imp 5708 5746
imp 5747 16
imp 19 5748
imp 5749 16
imp 5741 5750
imp 5751 16
= 7 31
imp 6 5753
= 27 1237
imp 5755 16
all 5756
imp 5757 16
imp 5758 16
imp 25 5759
imp 5760 16
imp 19 5761
imp 5762 16
imp 5754 5763
imp 5764 16
imp 5765 472
imp 5752 5766
all 5767
spec 5735 7 5702
row 5739 5660 5768 5769
kc 1197 3768
= 2 11
imp 6 5772
+ 3 7
= 5774 5
imp 5775 16
all 5776
imp 5777 16
+ 26 2
= 5779 31
imp 5780 16
all 5781
imp 5782 16
imp 5783 16
imp 5778 5784
imp 5785 16
imp 19 5786
imp 5787 16
imp 5773 5788
imp 5789 16
imp 5790 43
imp 42 5791
spec 5767 2 5739
row 5771 5660 5792 5793
kc 1200 3773
row 5795 5660 42 1195
kc 1197 3773
mp 42 5771 5795
row 5797 5660 5791 5798
kc 1200 3776
imp 5790 16
cc 5801 5660
row 5800 5802 82 1195
kc 1197 3776
spec 81 8 5800
row 5804 5802 1226 5805
kc 1200 3779
= 2 31
imp 6 5808
= 5779 1237
imp 5810 16
all 5811
imp 5812 16
imp 5813 16
imp 5778 5814
imp 5815 16
imp 19 5816
imp 5817 16
imp 5809 5818
imp 5819 16
imp 5820 16
cc 5752 1191
cc 5821 5822
cc 1223 5823
row 5807 5824 5821 1195
kc 1197 3779
row 5826 5824 692 1195
kc 1200 3782
= 665 5670
imp 5829 16
imp 556 5830
imp 5831 16
= 7 5670
imp 670 5833
* 3 263
+ 5835 2
* 5836 5836
= 676 5837
imp 5838 16
all 5839
imp 5840 16
imp 5841 16
imp 556 5842
imp 5843 16
imp 675 5844
imp 5845 16
imp 5834 5846
imp 5847 16
imp 5832 5848
all 5849
all 5850
all 5851
spec 691 31 5826
row 5828 5824 5852 5853
kc 1197 3782
* 5 8
+ 5856 7
= 5857 5665
imp 5858 16
imp 25 5859
imp 5860 16
imp 6 5682
= 27 5670
imp 5863 16
all 5864
imp 5865 16
imp 5866 16
imp 25 5867
imp 5868 16
imp 19 5869
imp 5870 16
imp 5862 5871
imp 5872 16
imp 5861 5873
all 5874
all 5875
spec 5851 5 5828
row 5855 5824 5876 5877
kc 1200 3785
* 5 9
+ 5880 7
= 5881 1237
imp 5882 16
imp 25 5883
imp 5884 16
imp 5885 5732
all 5886
spec 5875 83 5855
row 5879 5824 5887 5888
kc 1197 3785
* 5 83
+ 5891 2
= 5892 31
imp 5893 16
imp 5778 5894
imp 5895 16
imp 5896 5820
spec 5886 2 5879
row 5890 5824 5897 5898
kc 1200 3790
cc 5895 5824
row 5900 5901 5895 1195
kc 1197 3790
cc 5777 5901
row 5903 5904 5777 1195
kc 1200 3796
+ 3 3
= 5907 5
imp 5908 16
spec 5776 3 5903
row 5906 5904 5909 5910
kc 1197 3796
row 5912 5904 1094 1195
kc 1200 3798
spec 1093 2 5912
row 5914 5904 2147 5915
kc 1197 3798
spec 2146 2 5914
row 5917 5904 2154 5918
kc 1200 3800
spec 2153 2 5917
row 5920 5904 2159 5921
kc 1197 3800
row 5923 5904 2164 2166
kc 1200 3803
subst 2170 2158 1846 5920 5923
row 5925 5904 2169 5926
kc 1197 3803
row 5928 5904 1094 1195
kc 1200 3805
spec 1093 2 5928
row 5930 5904 2147 5931
kc 1197 3805
spec 2146 1790 5930
row 5933 5904 2182 5934
kc 1200 3808
spec 2181 2 5933
row 5936 5904 2187 5937
kc 1197 3808
subst 2192 2163 1902 5925 5936
row 5939 5904 2191 5940
kc 1200 3811
row 5942 5904 2711 2713
kc 1197 3811
row 5944 5904 2717 2719
kc 1200 3814
subst 2724 2710 1846 5942 5944
row 5946 5904 2723 5947
kc 1197 3814
row 5949 5904 2728 2730
kc 1200 3816
subst 2192 2716 2722 5946 5949
row 5951 5904 2733 5952
kc 1197 3816
row 5954 5904 2737 2739
kc 1200 3819
subst 2743 2186 2722 5951 5954
row 5956 5904 2742 5957
kc 1197 3819
row 5959 5904 1094 1195
kc 1200 3822
spec 1093 2 5959
row 5961 5904 2147 5962
kc 1197 3822
spec 2146 2 5961
row 5964 5904 2154 5965
kc 1200 3825
spec 2153 2 5964
row 5967 5904 2159 5968
kc 1197 3825
row 5970 5904 2759 2761
kc 1200 3827
row 5972 5904 2765 2767
kc 1197 3827
subst 2772 2758 1790 5970 5972
row 5974 5904 2771 5975
kc 1200 3830
row 5977 5904 2776 2778
kc 1197 3830
subst 2782 2764 2770 5974 5977
row 5979 5904 2781 5980
kc 1200 3833
row 5982 5904 2786 2788
kc 1197 3833
subst 2792 2158 2770 5979 5982
row 5984 5904 2791 5985
kc 1200 3836
row 5987 5904 2797 2799
kc 1197 3836
row 5989 5904 2803 2805
kc 1200 3838
subst 2809 2796 2 5987 5989
row 5991 5904 2808 5992
kc 1197 3838
row 5994 5904 2813 2815
kc 1200 3841
subst 2819 2802 3 5991 5994
row 5996 5904 2818 5997
kc 1197 3841
row 5999 5904 2823 2825
kc 1200 3844
subst 2829 1790 3 5996 5999
row 6001 5904 2828 6002
kc 1197 3844
row 6004 5904 2833 2835
kc 1200 3847
subst 2839 3 1790 6001 6004
row 6006 5904 2838 6007
kc 1197 3847
subst 2844 2770 2158 5984 6006
row 6009 5904 2843 6010
kc 1200 3849
subst 2844 2158 1846 5967 6009
row 6012 5904 2848 6013
kc 1197 3849
row 6015 5904 2852 2854
kc 1200 3852
subst 2858 4 1846 6012 6015
row 6017 5904 2857 6018
kc 1197 3852
subst 2863 2722 2186 5956 6017
row 6020 5904 2862 6021
kc 1200 3855
subst 2863 2186 1902 5939 6020
row 6023 5904 2867 6024
kc 1197 3855
row 6026 5904 2852 2854
kc 1200 3858
= 1902 5
= 7 5
subst 6030 5 1902 6023 6026
row 6028 5904 6029 6031
kc 1197 3858
row 6033 5904 1094 1195
kc 1200 3860
spec 1093 2 6033
row 6035 5904 2147 6036
kc 1197 3860
spec 2146 2 6035
row 6038 5904 2154 6039
kc 1200 3863
+ 1790 1790
= 6042 1902
spec 2153 1790 6038
row 6041 5904 6043 6044
kc 1197 3863
row 6046 5904 2797 2799
kc 1200 3866
row 6048 5904 2803 2805
kc 1197 3866
subst 2809 2796 2 6046 6048
row 6050 5904 2808 6051
kc 1200 3869
row 6053 5904 2813 2815
kc 1197 3869
subst 2819 2802 3 6050 6053
row 6055 5904 2818 6056
kc 1200 3871
row 6058 5904 2823 2825
kc 1197 3871
subst 2829 1790 3 6055 6058
row 6060 5904 2828 6061
kc 1200 3874
+ 1790 3
= 6064 6064
refl 6064
law 6066
row 6063 5904 6065 6067
kc 1197 3874
= 6064 6042
= 6064 2151
subst 6071 3 1790 6060 6063
row 6069 5904 6070 6072
kc 1200 3877
row 6074 5904 2797 2799
kc 1197 3877
row 6076 5904 2803 2805
kc 1200 3880
subst 2809 2796 2 6074 6076
row 6078 5904 2808 6079
kc 1197 3880
row 6081 5904 2813 2815
kc 1200 3882
subst 2819 2802 3 6078 6081
row 6083 5904 2818 6084
kc 1197 3882
row 6086 5904 2823 2825
kc 1200 3885
subst 2829 1790 3 6083 6086
row 6088 5904 2828 6089
kc 1197 3885
= 5907 5907
refl 5907
law 6093
row 6091 5904 6092 6094
kc 1200 3888
= 5907 6064
+ 7 3
= 5907 6098
subst 6099 3 1790 6088 6091
row 6096 5904 6097 6100
kc 1197 3888
= 5907 6042
= 5907 7
subst 6104 6064 6042 6069 6096
row 6102 5904 6103 6105
kc 1200 3890
= 5907 1902
subst 6104 6042 1902 6041 6102
row 6107 5904 6108 6109
kc 1197 3890
subst 6104 1902 5 6028 6107
row 6111 5904 5908 6112
kc 1200 3893
mp 5908 5906 6111
row 6114 5904 16 6115
kc 1197 3893
intro 6114
row 6117 5901 5778 6118
kc 1200 3895
mp 5778 5900 6117
row 6120 5901 5894 6121
kc 1197 3895
row 6123 5901 1223 1195
kc 1200 3898
row 6125 5901 1331 1333
kc 1197 3898
subst 1337 31 77 6123 6125
row 6127 5901 1336 6128
kc 1200 3901
row 6130 5901 1084 1195
kc 1197 3901
spec 1083 7 6130
row 6132 5901 1083 6133
kc 1200 3904
spec 1082 2 6132
row 6135 5901 1349 6136
kc 1197 3904
spec 1348 1357 6135
row 6138 5901 1362 6139
kc 1200 3907
row 6141 5901 1084 1195
kc 1197 3907
spec 1083 7 6141
row 6143 5901 1083 6144
kc 1200 3910
spec 1082 2 6143
row 6146 5901 1349 6147
kc 1197 3910
spec 1348 1356 6146
row 6149 5901 1376 6150
kc 1200 3912
row 6152 5901 1084 1195
kc 1197 3912
spec 1083 7 6152
row 6154 5901 1083 6155
kc 1200 3915
spec 1082 2 6154
row 6157 5901 1349 6158
kc 1197 3915
spec 1348 1355 6157
row 6160 5901 1390 6161
kc 1200 3917
row 6163 5901 1084 1195
kc 1197 3917
spec 1083 7 6163
row 6165 5901 1083 6166
kc 1200 3920
spec 1082 2 6165
row 6168 5901 1349 6169
kc 1197 3920
spec 1348 1354 6168
row 6171 5901 1404 6172
kc 1200 3923
row 6174 5901 1084 1195
kc 1197 3923
spec 1083 7 6174
row 6176 5901 1083 6177
kc 1200 3926
spec 1082 2 6176
row 6179 5901 1349 6180
kc 1197 3926
spec 1348 1353 6179
row 6182 5901 1418 6183
kc 1200 3929
row 6185 5901 1084 1195
kc 1197 3929
spec 1083 7 6185
row 6187 5901 1083 6188
kc 1200 3932
spec 1082 2 6187
row 6190 5901 1349 6191
kc 1197 3932
spec 1348 91 6190
row 6193 5901 1432 6194
kc 1200 3934
row 6196 5901 1084 1195
kc 1197 3934
spec 1083 7 6196
row 6198 5901 1083 6199
kc 1200 3937
spec 1082 2 6198
row 6201 5901 1349 6202
kc 1197 3937
spec 1348 7 6201
row 6204 5901 1445 6205
kc 1200 3939
row 6207 5901 1097 1195
kc 1197 3939
spec 1096 7 6207
row 6209 5901 1096 6210
kc 1200 3942
spec 1095 2 6209
row 6212 5901 1455 6213
kc 1197 3942
row 6215 5901 1460 1462
kc 1200 3945
subst 1467 1454 14 6212 6215
row 6217 5901 1465 6218
kc 1197 3945
row 6220 5901 1094 1195
kc 1200 3948
spec 1093 7 6220
row 6222 5901 1093 6223
kc 1197 3948
spec 1092 7 6222
row 6225 5901 1480 6226
kc 1200 3951
spec 1479 2 6225
row 6228 5901 1485 6229
kc 1197 3951
subst 1491 1459 1444 6217 6228
row 6231 5901 1489 6232
kc 1200 3954
subst 1491 1444 1430 6204 6231
row 6234 5901 1495 6235
kc 1197 3954
row 6237 5901 1500 1502
kc 1200 3956
subst 1507 1484 1430 6234 6237
row 6239 5901 1505 6240
kc 1197 3956
row 6242 5901 1094 1195
kc 1200 3959
spec 1093 7 6242
row 6244 5901 1093 6245
kc 1197 3959
spec 1092 91 6244
row 6247 5901 1520 6248
kc 1200 3961
spec 1519 2 6247
row 6250 5901 1525 6251
kc 1197 3961
subst 1531 1499 1431 6239 6250
row 6253 5901 1529 6254
kc 1200 3964
subst 1531 1431 1416 6193 6253
row 6256 5901 1535 6257
kc 1197 3964
row 6259 5901 1540 1542
kc 1200 3967
subst 1547 1524 1416 6256 6259
row 6261 5901 1545 6262
kc 1197 3967
row 6264 5901 1094 1195
kc 1200 3970
spec 1093 7 6264
row 6266 5901 1093 6267
kc 1197 3970
spec 1092 1353 6266
row 6269 5901 1560 6270
kc 1200 3973
spec 1559 2 6269
row 6272 5901 1565 6273
kc 1197 3973
subst 1571 1539 1417 6261 6272
row 6275 5901 1569 6276
kc 1200 3976
subst 1571 1417 1402 6182 6275
row 6278 5901 1575 6279
kc 1197 3976
row 6281 5901 1580 1582
kc 1200 3978
subst 1587 1564 1402 6278 6281
row 6283 5901 1585 6284
kc 1197 3978
row 6286 5901 1094 1195
kc 1200 3981
spec 1093 7 6286
row 6288 5901 1093 6289
kc 1197 3981
spec 1092 1354 6288
row 6291 5901 1600 6292
kc 1200 3983
spec 1599 2 6291
row 6294 5901 1605 6295
kc 1197 3983
subst 1611 1579 1403 6283 6294
row 6297 5901 1609 6298
kc 1200 3986
subst 1611 1403 1388 6171 6297
row 6300 5901 1615 6301
kc 1197 3986
row 6303 5901 1620 1622
kc 1200 3989
subst 1627 1604 1388 6300 6303
row 6305 5901 1625 6306
kc 1197 3989
row 6308 5901 1094 1195
kc 1200 3992
spec 1093 7 6308
row 6310 5901 1093 6311
kc 1197 3992
spec 1092 1355 6310
row 6313 5901 1640 6314
kc 1200 3995
spec 1639 2 6313
row 6316 5901 1645 6317
kc 1197 3995
subst 1651 1619 1389 6305 6316
row 6319 5901 1649 6320
kc 1200 3998
subst 1651 1389 1374 6160 6319
row 6322 5901 1655 6323
kc 1197 3998
row 6325 5901 1660 1662
kc 1200 4000
subst 1667 1644 1374 6322 6325
row 6327 5901 1665 6328
kc 1197 4000
row 6330 5901 1094 1195
kc 1200 4003
spec 1093 7 6330
row 6332 5901 1093 6333
kc 1197 4003
spec 1092 1356 6332
row 6335 5901 1680 6336
kc 1200 4005
spec 1679 2 6335
row 6338 5901 1685 6339
kc 1197 4005
subst 1691 1659 1375 6327 6338
row 6341 5901 1689 6342
kc 1200 4008
subst 1691 1375 1358 6149 6341
row 6344 5901 1695 6345
kc 1197 4008
row 6347 5901 1700 1702
kc 1200 4011
subst 1707 1684 1358 6344 6347
row 6349 5901 1705 6350
kc 1197 4011
row 6352 5901 1094 1195
kc 1200 4014
spec 1093 7 6352
row 6354 5901 1093 6355
kc 1197 4014
spec 1092 1357 6354
row 6357 5901 1720 6358
kc 1200 4017
spec 1719 2 6357
row 6360 5901 1725 6361
kc 1197 4017
subst 1731 1699 1359 6349 6360
row 6363 5901 1729 6364
kc 1200 4020
subst 1731 1359 1361 6138 6363
row 6366 5901 1735 6367
kc 1197 4020
row 6369 5901 1060 1195
kc 1200 4022
spec 1059 7 6369
row 6371 5901 1059 6372
kc 1197 4022
row 6374 5901 1745 1747
kc 1200 4025
subst 1753 1058 7 6371 6374
row 6376 5901 1750 6377
kc 1197 4025
row 6379 5901 1060 1195
kc 1200 4027
spec 1059 7 6379
row 6381 5901 1059 6382
kc 1197 4027
row 6384 5901 1763 1765
kc 1200 4030
subst 1771 1058 7 6381 6384
row 6386 5901 1768 6387
kc 1197 4030
subst 1776 1744 91 6376 6386
row 6389 5901 1775 6390
kc 1200 4033
row 6392 5901 1042 1195
kc 1197 4033
spec 1041 2 6392
row 6394 5901 1786 6395
kc 1200 4036
spec 1785 2 6394
row 6397 5901 1793 6398
kc 1197 4036
spec 1792 7 6397
row 6400 5901 1792 6401
kc 1200 4039
subst 1802 1762 91 6389 6400
row 6403 5901 1800 6404
kc 1197 4039
row 6406 5901 1807 1809
kc 1200 4042
subst 1814 1791 91 6403 6406
row 6408 5901 1812 6409
kc 1197 4042
row 6411 5901 1060 1195
kc 1200 4044
spec 1059 7 6411
row 6413 5901 1059 6414
kc 1197 4044
row 6416 5901 1824 1826
kc 1200 4047
subst 1832 1058 7 6413 6416
row 6418 5901 1829 6419
kc 1197 4047
subst 1837 1806 1353 6408 6418
row 6421 5901 1836 6422
kc 1200 4049
row 6424 5901 1042 1195
kc 1197 4049
spec 1041 2 6424
row 6426 5901 1786 6427
kc 1200 4052
spec 1785 1790 6426
row 6429 5901 1849 6430
kc 1197 4052
spec 1848 7 6429
row 6432 5901 1848 6433
kc 1200 4054
subst 1858 1823 1353 6421 6432
row 6435 5901 1856 6436
kc 1197 4054
row 6438 5901 1863 1865
kc 1200 4057
subst 1870 1847 1353 6435 6438
row 6440 5901 1868 6441
kc 1197 4057
row 6443 5901 1060 1195
kc 1200 4059
spec 1059 7 6443
row 6445 5901 1059 6446
kc 1197 4059
row 6448 5901 1880 1882
kc 1200 4062
subst 1888 1058 7 6445 6448
row 6450 5901 1885 6451
kc 1197 4062
subst 1893 1862 1354 6440 6450
row 6453 5901 1892 6454
kc 1200 4065
row 6456 5901 1042 1195
kc 1197 4065
spec 1041 2 6456
row 6458 5901 1786 6459
kc 1200 4067
spec 1785 1846 6458
row 6461 5901 1905 6462
kc 1197 4067
spec 1904 7 6461
row 6464 5901 1904 6465
kc 1200 4070
subst 1914 1879 1354 6453 6464
row 6467 5901 1912 6468
kc 1197 4070
row 6470 5901 1919 1921
kc 1200 4073
subst 1926 1903 1354 6467 6470
row 6472 5901 1924 6473
kc 1197 4073
row 6475 5901 1060 1195
kc 1200 4076
spec 1059 7 6475
row 6477 5901 1059 6478
kc 1197 4076
row 6480 5901 1936 1938
kc 1200 4079
subst 1944 1058 7 6477 6480
row 6482 5901 1941 6483
kc 1197 4079
subst 1949 1918 1355 6472 6482
row 6485 5901 1948 6486
kc 1200 4081
row 6488 5901 1042 1195
kc 1197 4081
spec 1041 2 6488
row 6490 5901 1786 6491
kc 1200 4084
spec 1785 1902 6490
row 6493 5901 1961 6494
kc 1197 4084
spec 1960 7 6493
row 6496 5901 1960 6497
kc 1200 4086
subst 1970 1935 1355 6485 6496
row 6499 5901 1968 6500
kc 1197 4086
row 6502 5901 1975 1977
kc 1200 4089
subst 1982 1959 1355 6499 6502
row 6504 5901 1980 6505
kc 1197 4089
row 6507 5901 1060 1195
kc 1200 4091
spec 1059 7 6507
row 6509 5901 1059 6510
kc 1197 4091
row 6512 5901 1992 1994
kc 1200 4094
subst 2000 1058 7 6509 6512
row 6514 5901 1997 6515
kc 1197 4094
subst 2005 1974 1356 6504 6514
row 6517 5901 2004 6518
kc 1200 4097
row 6520 5901 1042 1195
kc 1197 4097
spec 1041 2 6520
row 6522 5901 1786 6523
kc 1200 4099
spec 1785 1958 6522
row 6525 5901 2017 6526
kc 1197 4099
spec 2016 7 6525
row 6528 5901 2016 6529
kc 1200 4102
subst 2026 1991 1356 6517 6528
row 6531 5901 2024 6532
kc 1197 4102
row 6534 5901 2031 2033
kc 1200 4105
subst 2038 2015 1356 6531 6534
row 6536 5901 2036 6537
kc 1197 4105
row 6539 5901 1060 1195
kc 1200 4108
spec 1059 7 6539
row 6541 5901 1059 6542
kc 1197 4108
row 6544 5901 2048 2050
kc 1200 4111
subst 2056 1058 7 6541 6544
row 6546 5901 2053 6547
kc 1197 4111
subst 2061 2030 1357 6536 6546
row 6549 5901 2060 6550
kc 1200 4113
row 6552 5901 1042 1195
kc 1197 4113
spec 1041 2 6552
row 6554 5901 1786 6555
kc 1200 4116
spec 1785 2014 6554
row 6557 5901 2073 6558
kc 1197 4116
spec 2072 7 6557
row 6560 5901 2072 6561
kc 1200 4118
subst 2082 2047 1357 6549 6560
row 6563 5901 2080 6564
kc 1197 4118
row 6566 5901 2087 2089
kc 1200 4121
subst 2094 2071 1357 6563 6566
row 6568 5901 2092 6569
kc 1197 4121
row 6571 5901 1060 1195
kc 1200 4123
spec 1059 7 6571
row 6573 5901 1059 6574
kc 1197 4123
row 6576 5901 2104 2106
kc 1200 4126
subst 2112 1058 7 6573 6576
row 6578 5901 2109 6579
kc 1197 4126
subst 2117 2086 1360 6568 6578
row 6581 5901 2116 6582
kc 1200 4129
row 6584 5901 1042 1195
kc 1197 4129
spec 1041 2 6584
row 6586 5901 1786 6587
kc 1200 4131
spec 1785 2070 6586
row 6589 5901 2129 6590
kc 1197 4131
spec 2128 7 6589
row 6592 5901 2128 6593
kc 1200 4134
subst 2138 2103 1360 6581 6592
row 6595 5901 2136 6596
kc 1197 4134
row 6598 5901 1094 1195
kc 1200 4137
spec 1093 2 6598
row 6600 5901 2147 6601
kc 1197 4137
spec 2146 2 6600
row 6603 5901 2154 6604
kc 1200 4140
spec 2153 2 6603
row 6606 5901 2159 6607
kc 1197 4140
row 6609 5901 2164 2166
kc 1200 4143
subst 2170 2158 1846 6606 6609
row 6611 5901 2169 6612
kc 1197 4143
row 6614 5901 1094 1195
kc 1200 4145
spec 1093 2 6614
row 6616 5901 2147 6617
kc 1197 4145
spec 2146 1790 6616
row 6619 5901 2182 6620
kc 1200 4148
spec 2181 2 6619
row 6622 5901 2187 6623
kc 1197 4148
subst 2192 2163 1902 6611 6622
row 6625 5901 2191 6626
kc 1200 4150
row 6628 5901 2197 2199
kc 1197 4150
subst 2203 2186 1902 6625 6628
row 6630 5901 2202 6631
kc 1200 4153
row 6633 5901 1094 1195
kc 1197 4153
spec 1093 2 6633
row 6635 5901 2147 6636
kc 1200 4155
spec 2146 1846 6635
row 6638 5901 2215 6639
kc 1197 4155
spec 2214 2 6638
row 6641 5901 2220 6642
kc 1200 4158
subst 2225 2196 1958 6630 6641
row 6644 5901 2224 6645
kc 1197 4158
row 6647 5901 2230 2232
kc 1200 4161
subst 2236 2219 1958 6644 6647
row 6649 5901 2235 6650
kc 1197 4161
row 6652 5901 1094 1195
kc 1200 4163
spec 1093 2 6652
row 6654 5901 2147 6655
kc 1197 4163
spec 2146 1902 6654
row 6657 5901 2248 6658
kc 1200 4166
spec 2247 2 6657
row 6660 5901 2253 6661
kc 1197 4166
subst 2258 2229 2014 6649 6660
row 6663 5901 2257 6664
kc 1200 4169
row 6666 5901 2263 2265
kc 1197 4169
subst 2269 2252 2014 6663 6666
row 6668 5901 2268 6669
kc 1200 4172
row 6671 5901 1094 1195
kc 1197 4172
spec 1093 2 6671
row 6673 5901 2147 6674
kc 1200 4175
spec 2146 1958 6673
row 6676 5901 2281 6677
kc 1197 4175
spec 2280 2 6676
row 6679 5901 2286 6680
kc 1200 4177
subst 2291 2262 2070 6668 6679
row 6682 5901 2290 6683
kc 1197 4177
row 6685 5901 2296 2298
kc 1200 4180
subst 2302 2285 2070 6682 6685
row 6687 5901 2301 6688
kc 1197 4180
row 6690 5901 1094 1195
kc 1200 4182
spec 1093 2 6690
row 6692 5901 2147 6693
kc 1197 4182
spec 2146 2014 6692
row 6695 5901 2314 6696
kc 1200 4185
spec 2313 2 6695
row 6698 5901 2319 6699
kc 1197 4185
subst 2324 2295 2126 6687 6698
row 6701 5901 2323 6702
kc 1200 4187
row 6704 5901 2329 2331
kc 1197 4187
row 6706 5901 2335 2337
kc 1200 4190
subst 2342 2328 2070 6704 6706
row 6708 5901 2341 6709
kc 1197 4190
row 6711 5901 2346 2348
kc 1200 4193
subst 2324 2334 2340 6708 6711
row 6713 5901 2351 6714
kc 1197 4193
row 6716 5901 2355 2357
kc 1200 4195
subst 2361 2318 2340 6713 6716
row 6718 5901 2360 6719
kc 1197 4195
row 6721 5901 1094 1195
kc 1200 4198
spec 1093 2 6721
row 6723 5901 2147 6724
kc 1197 4198
spec 2146 2 6723
row 6726 5901 2154 6727
kc 1200 4201
spec 2153 2 6726
row 6729 5901 2159 6730
kc 1197 4201
row 6732 5901 2164 2166
kc 1200 4204
subst 2170 2158 1846 6729 6732
row 6734 5901 2169 6735
kc 1197 4204
row 6737 5901 1094 1195
kc 1200 4207
spec 1093 2 6737
row 6739 5901 2147 6740
kc 1197 4207
spec 2146 1790 6739
row 6742 5901 2182 6743
kc 1200 4209
spec 2181 2 6742
row 6745 5901 2187 6746
kc 1197 4209
subst 2192 2163 1902 6734 6745
row 6748 5901 2191 6749
kc 1200 4212
row 6751 5901 2197 2199
kc 1197 4212
subst 2203 2186 1902 6748 6751
row 6753 5901 2202 6754
kc 1200 4214
row 6756 5901 1094 1195
kc 1197 4214
spec 1093 2 6756
row 6758 5901 2147 6759
kc 1200 4217
spec 2146 1846 6758
row 6761 5901 2215 6762
kc 1197 4217
spec 2214 2 6761
row 6764 5901 2220 6765
kc 1200 4219
subst 2225 2196 1958 6753 6764
row 6767 5901 2224 6768
kc 1197 4219
row 6770 5901 2230 2232
kc 1200 4222
subst 2236 2219 1958 6767 6770
row 6772 5901 2235 6773
kc 1197 4222
row 6775 5901 1094 1195
kc 1200 4225
spec 1093 2 6775
row 6777 5901 2147 6778
kc 1197 4225
spec 2146 1902 6777
row 6780 5901 2248 6781
kc 1200 4227
spec 2247 2 6780
row 6783 5901 2253 6784
kc 1197 4227
subst 2258 2229 2014 6772 6783
row 6786 5901 2257 6787
kc 1200 4230
row 6789 5901 2263 2265
kc 1197 4230
subst 2269 2252 2014 6786 6789
row 6791 5901 2268 6792
kc 1200 4233
row 6794 5901 1094 1195
kc 1197 4233
spec 1093 2 6794
row 6796 5901 2147 6797
kc 1200 4236
spec 2146 1958 6796
row 6799 5901 2281 6800
kc 1197 4236
spec 2280 2 6799
row 6802 5901 2286 6803
kc 1200 4239
subst 2291 2262 2070 6791 6802
row 6805 5901 2290 6806
kc 1197 4239
row 6808 5901 2453 2455
kc 1200 4241
row 6810 5901 2459 2461
kc 1197 4241
subst 2466 2452 2014 6808 6810
row 6812 5901 2465 6813
kc 1200 4244
row 6815 5901 2470 2472
kc 1197 4244
subst 2291 2458 2464 6812 6815
row 6817 5901 2475 6818
kc 1200 4246
row 6820 5901 2479 2481
kc 1197 4246
subst 2485 2285 2464 6817 6820
row 6822 5901 2484 6823
kc 1200 4249
row 6825 5901 1094 1195
kc 1197 4249
spec 1093 2 6825
row 6827 5901 2147 6828
kc 1200 4251
spec 2146 2 6827
row 6830 5901 2154 6831
kc 1197 4251
spec 2153 2 6830
row 6833 5901 2159 6834
kc 1200 4254
row 6836 5901 2164 2166
kc 1197 4254
subst 2170 2158 1846 6833 6836
row 6838 5901 2169 6839
kc 1200 4257
row 6841 5901 1094 1195
kc 1197 4257
spec 1093 2 6841
row 6843 5901 2147 6844
kc 1200 4259
spec 2146 1790 6843
row 6846 5901 2182 6847
kc 1197 4259
spec 2181 2 6846
row 6849 5901 2187 6850
kc 1200 4262
subst 2192 2163 1902 6838 6849
row 6852 5901 2191 6853
kc 1197 4262
row 6855 5901 2197 2199
kc 1200 4265
subst 2203 2186 1902 6852 6855
row 6857 5901 2202 6858
kc 1197 4265
row 6860 5901 1094 1195
kc 1200 4268
spec 1093 2 6860
row 6862 5901 2147 6863
kc 1197 4268
spec 2146 1846 6862
row 6865 5901 2215 6866
kc 1200 4271
spec 2214 2 6865
row 6868 5901 2220 6869
kc 1197 4271
subst 2225 2196 1958 6857 6868
row 6871 5901 2224 6872
kc 1200 4273
row 6874 5901 2230 2232
kc 1197 4273
subst 2236 2219 1958 6871 6874
row 6876 5901 2235 6877
kc 1200 4276
row 6879 5901 1094 1195
kc 1197 4276
spec 1093 2 6879
row 6881 5901 2147 6882
kc 1200 4279
spec 2146 1902 6881
row 6884 5901 2248 6885
kc 1197 4279
spec 2247 2 6884
row 6887 5901 2253 6888
kc 1200 4282
subst 2258 2229 2014 6876 6887
row 6890 5901 2257 6891
kc 1197 4282
row 6893 5901 2558 2560
kc 1200 4284
row 6895 5901 2564 2566
kc 1197 4284
subst 2571 2557 1958 6893 6895
row 6897 5901 2570 6898
kc 1200 4287
row 6900 5901 2575 2577
kc 1197 4287
subst 2258 2563 2569 6897 6900
row 6902 5901 2580 6903
kc 1200 4289
row 6905 5901 2584 2586
kc 1197 4289
subst 2590 2252 2569 6902 6905
row 6907 5901 2589 6908
kc 1200 4292
row 6910 5901 1094 1195
kc 1197 4292
spec 1093 2 6910
row 6912 5901 2147 6913
kc 1200 4295
spec 2146 2 6912
row 6915 5901 2154 6916
kc 1197 4295
spec 2153 2 6915
row 6918 5901 2159 6919
kc 1200 4298
row 6921 5901 2164 2166
kc 1197 4298
subst 2170 2158 1846 6918 6921
row 6923 5901 2169 6924
kc 1200 4301
row 6926 5901 1094 1195
kc 1197 4301
spec 1093 2 6926
row 6928 5901 2147 6929
kc 1200 4303
spec 2146 1790 6928
row 6931 5901 2182 6932
kc 1197 4303
spec 2181 2 6931
row 6934 5901 2187 6935
kc 1200 4306
subst 2192 2163 1902 6923 6934
row 6937 5901 2191 6938
kc 1197 4306
row 6940 5901 2197 2199
kc 1200 4308
subst 2203 2186 1902 6937 6940
row 6942 5901 2202 6943
kc 1197 4308
row 6945 5901 1094 1195
kc 1200 4311
spec 1093 2 6945
row 6947 5901 2147 6948
kc 1197 4311
spec 2146 1846 6947
row 6950 5901 2215 6951
kc 1200 4314
spec 2214 2 6950
row 6953 5901 2220 6954
kc 1197 4314
subst 2225 2196 1958 6942 6953
row 6956 5901 2224 6957
kc 1200 4317
row 6959 5901 2644 2646
kc 1197 4317
row 6961 5901 2650 2652
kc 1200 4320
subst 2657 2643 1902 6959 6961
row 6963 5901 2656 6964
kc 1197 4320
row 6966 5901 2661 2663
kc 1200 4322
subst 2225 2649 2655 6963 6966
row 6968 5901 2666 6969
kc 1197 4322
row 6971 5901 2670 2672
kc 1200 4325
subst 2676 2219 2655 6968 6971
row 6973 5901 2675 6974
kc 1197 4325
row 6976 5901 1094 1195
kc 1200 4327
spec 1093 2 6976
row 6978 5901 2147 6979
kc 1197 4327
spec 2146 2 6978
row 6981 5901 2154 6982
kc 1200 4330
spec 2153 2 6981
row 6984 5901 2159 6985
kc 1197 4330
row 6987 5901 2164 2166
kc 1200 4333
subst 2170 2158 1846 6984 6987
row 6989 5901 2169 6990
kc 1197 4333
row 6992 5901 1094 1195
kc 1200 4336
spec 1093 2 6992
row 6994 5901 2147 6995
kc 1197 4336
spec 2146 1790 6994
row 6997 5901 2182 6998
kc 1200 4339
spec 2181 2 6997
row 7000 5901 2187 7001
kc 1197 4339
subst 2192 2163 1902 6989 7000
row 7003 5901 2191 7004
kc 1200 4341
row 7006 5901 2711 2713
kc 1197 4341
row 7008 5901 2717 2719
kc 1200 4344
subst 2724 2710 1846 7006 7008
row 7010 5901 2723 7011
kc 1197 4344
row 7013 5901 2728 2730
kc 1200 4346
subst 2192 2716 2722 7010 7013
row 7015 5901 2733 7016
kc 1197 4346
row 7018 5901 2737 2739
kc 1200 4349
subst 2743 2186 2722 7015 7018
row 7020 5901 2742 7021
kc 1197 4349
row 7023 5901 1094 1195
kc 1200 4352
spec 1093 2 7023
row 7025 5901 2147 7026
kc 1197 4352
spec 2146 2 7025
row 7028 5901 2154 7029
kc 1200 4355
spec 2153 2 7028
row 7031 5901 2159 7032
kc 1197 4355
row 7034 5901 2759 2761
kc 1200 4358
row 7036 5901 2765 2767
kc 1197 4358
subst 2772 2758 1790 7034 7036
row 7038 5901 2771 7039
kc 1200 4360
row 7041 5901 2776 2778
kc 1197 4360
subst 2782 2764 2770 7038 7041
row 7043 5901 2781 7044
kc 1200 4363
row 7046 5901 2786 2788
kc 1197 4363
subst 2792 2158 2770 7043 7046
row 7048 5901 2791 7049
kc 1200 4365
row 7051 5901 2797 2799
kc 1197 4365
row 7053 5901 2803 2805
kc 1200 4368
subst 2809 2796 2 7051 7053
row 7055 5901 2808 7056
kc 1197 4368
row 7058 5901 2813 2815
kc 1200 4371
subst 2819 2802 3 7055 7058
row 7060 5901 2818 7061
kc 1197 4371
row 7063 5901 2823 2825
kc 1200 4374
subst 2829 1790 3 7060 7063
row 7065 5901 2828 7066
kc 1197 4374
row 7068 5901 2833 2835
kc 1200 4377
subst 2839 3 1790 7065 7068
row 7070 5901 2838 7071
kc 1197 4377
subst 2844 2770 2158 7048 7070
row 7073 5901 2843 7074
kc 1200 4379
subst 2844 2158 1846 7031 7073
row 7076 5901 2848 7077
kc 1197 4379
row 7079 5901 2852 2854
kc 1200 4381
subst 2858 4 1846 7076 7079
row 7081 5901 2857 7082
kc 1197 4381
subst 2863 2722 2186 7020 7081
row 7084 5901 2862 7085
kc 1200 4384
subst 2863 2186 1902 7003 7084
row 7087 5901 2867 7088
kc 1197 4384
row 7090 5901 2871 2873
kc 1200 4386
subst 2877 5 1902 7087 7090
row 7092 5901 2876 7093
kc 1197 4386
subst 2882 2655 2219 6973 7092
row 7095 5901 2881 7096
kc 1200 4389
subst 2882 2219 1958 6956 7095
row 7098 5901 2886 7099
kc 1197 4389
row 7101 5901 2890 2892
kc 1200 4391
subst 2896 63 1958 7098 7101
row 7103 5901 2895 7104
kc 1197 4391
subst 2901 2569 2252 6907 7103
row 7106 5901 2900 7107
kc 1200 4394
subst 2901 2252 2014 6890 7106
row 7109 5901 2905 7110
kc 1197 4394
row 7112 5901 2909 2911
kc 1200 4396
subst 2915 64 2014 7109 7112
row 7114 5901 2914 7115
kc 1197 4396
subst 2920 2464 2285 6822 7114
row 7117 5901 2919 7118
kc 1200 4399
subst 2920 2285 2070 6805 7117
row 7120 5901 2924 7121
kc 1197 4399
row 7123 5901 2928 2930
kc 1200 4402
subst 2934 65 2070 7120 7123
row 7125 5901 2933 7126
kc 1197 4402
subst 2939 2340 2318 6718 7125
row 7128 5901 2938 7129
kc 1200 4405
subst 2939 2318 2126 6701 7128
row 7131 5901 2943 7132
kc 1197 4405
row 7134 5901 2947 2949
kc 1200 4407
subst 2953 66 2126 7131 7134
row 7136 5901 2952 7137
kc 1197 4407
subst 2958 2127 1360 6595 7136
row 7139 5901 2957 7140
kc 1200 4410
row 7142 5901 2962 2964
kc 1197 4410
subst 2969 67 1360 7139 7142
row 7144 5901 2967 7145
kc 1200 4412
subst 2974 1724 1361 6366 7144
row 7147 5901 2973 7148
kc 1197 4412
row 7150 5901 2962 2964
kc 1200 4415
subst 2981 77 1361 7147 7150
row 7152 5901 2980 7153
kc 1197 4415
row 7155 5901 1084 1195
kc 1200 4418
spec 1083 7 7155
row 7157 5901 1083 7158
kc 1197 4418
spec 1082 2 7157
row 7160 5901 1349 7161
kc 1200 4421
spec 1348 1357 7160
row 7163 5901 1362 7164
kc 1197 4421
row 7166 5901 1084 1195
kc 1200 4424
spec 1083 7 7166
row 7168 5901 1083 7169
kc 1197 4424
spec 1082 2 7168
row 7171 5901 1349 7172
kc 1200 4426
spec 1348 1356 7171
row 7174 5901 1376 7175
kc 1197 4426
row 7177 5901 1084 1195
kc 1200 4429
spec 1083 7 7177
row 7179 5901 1083 7180
kc 1197 4429
spec 1082 2 7179
row 7182 5901 1349 7183
kc 1200 4431
spec 1348 1355 7182
row 7185 5901 1390 7186
kc 1197 4431
row 7188 5901 1084 1195
kc 1200 4434
spec 1083 7 7188
row 7190 5901 1083 7191
kc 1197 4434
spec 1082 2 7190
row 7193 5901 1349 7194
kc 1200 4437
spec 1348 1354 7193
row 7196 5901 1404 7197
kc 1197 4437
row 7199 5901 1084 1195
kc 1200 4440
spec 1083 7 7199
row 7201 5901 1083 7202
kc 1197 4440
spec 1082 2 7201
row 7204 5901 1349 7205
kc 1200 4443
spec 1348 1353 7204
row 7207 5901 1418 7208
kc 1197 4443
row 7210 5901 1084 1195
kc 1200 4445
spec 1083 7 7210
row 7212 5901 1083 7213
kc 1197 4445
spec 1082 2 7212
row 7215 5901 1349 7216
kc 1200 4448
spec 1348 91 7215
row 7218 5901 1432 7219
kc 1197 4448
row 7221 5901 1084 1195
kc 1200 4450
spec 1083 7 7221
row 7223 5901 1083 7224
kc 1197 4450
spec 1082 2 7223
row 7226 5901 1349 7227
kc 1200 4453
spec 1348 7 7226
row 7229 5901 1445 7230
kc 1197 4453
row 7232 5901 1097 1195
kc 1200 4456
spec 1096 7 7232
row 7234 5901 1096 7235
kc 1197 4456
spec 1095 2 7234
row 7237 5901 1455 7238
kc 1200 4459
row 7240 5901 1460 1462
kc 1197 4459
subst 1467 1454 14 7237 7240
row 7242 5901 1465 7243
kc 1200 4462
row 7245 5901 1094 1195
kc 1197 4462
spec 1093 7 7245
row 7247 5901 1093 7248
kc 1200 4464
spec 1092 7 7247
row 7250 5901 1480 7251
kc 1197 4464
spec 1479 2 7250
row 7253 5901 1485 7254
kc 1200 4467
subst 1491 1459 1444 7242 7253
row 7256 5901 1489 7257
kc 1197 4467
subst 1491 1444 1430 7229 7256
row 7259 5901 1495 7260
kc 1200 4469
row 7262 5901 1500 1502
kc 1197 4469
subst 1507 1484 1430 7259 7262
row 7264 5901 1505 7265
kc 1200 4472
row 7267 5901 1094 1195
kc 1197 4472
spec 1093 7 7267
row 7269 5901 1093 7270
kc 1200 4475
spec 1092 91 7269
row 7272 5901 1520 7273
kc 1197 4475
spec 1519 2 7272
row 7275 5901 1525 7276
kc 1200 4478
subst 1531 1499 1431 7264 7275
row 7278 5901 1529 7279
kc 1197 4478
subst 1531 1431 1416 7218 7278
row 7281 5901 1535 7282
kc 1200 4481
row 7284 5901 1540 1542
kc 1197 4481
subst 1547 1524 1416 7281 7284
row 7286 5901 1545 7287
kc 1200 4483
row 7289 5901 1094 1195
kc 1197 4483
spec 1093 7 7289
row 7291 5901 1093 7292
kc 1200 4485
spec 1092 1353 7291
row 7294 5901 1560 7295
kc 1197 4485
spec 1559 2 7294
row 7297 5901 1565 7298
kc 1200 4488
subst 1571 1539 1417 7286 7297
row 7300 5901 1569 7301
kc 1197 4488
subst 1571 1417 1402 7207 7300
row 7303 5901 1575 7304
kc 1200 4490
row 7306 5901 1580 1582
kc 1197 4490
subst 1587 1564 1402 7303 7306
row 7308 5901 1585 7309
kc 1200 4493
row 7311 5901 1094 1195
kc 1197 4493
spec 1093 7 7311
row 7313 5901 1093 7314
kc 1200 4495
spec 1092 1354 7313
row 7316 5901 1600 7317
kc 1197 4495
spec 1599 2 7316
row 7319 5901 1605 7320
kc 1200 4498
subst 1611 1579 1403 7308 7319
row 7322 5901 1609 7323
kc 1197 4498
subst 1611 1403 1388 7196 7322
row 7325 5901 1615 7326
kc 1200 4500
row 7328 5901 1620 1622
kc 1197 4500
subst 1627 1604 1388 7325 7328
row 7330 5901 1625 7331
kc 1200 4503
row 7333 5901 1094 1195
kc 1197 4503
spec 1093 7 7333
row 7335 5901 1093 7336
kc 1200 4506
spec 1092 1355 7335
row 7338 5901 1640 7339
kc 1197 4506
spec 1639 2 7338
row 7341 5901 1645 7342
kc 1200 4509
subst 1651 1619 1389 7330 7341
row 7344 5901 1649 7345
kc 1197 4509
subst 1651 1389 1374 7185 7344
row 7347 5901 1655 7348
kc 1200 4511
row 7350 5901 1660 1662
kc 1197 4511
subst 1667 1644 1374 7347 7350
row 7352 5901 1665 7353
kc 1200 4514
row 7355 5901 1094 1195
kc 1197 4514
spec 1093 7 7355
row 7357 5901 1093 7358
kc 1200 4516
spec 1092 1356 7357
row 7360 5901 1680 7361
kc 1197 4516
spec 1679 2 7360
row 7363 5901 1685 7364
kc 1200 4519
subst 1691 1659 1375 7352 7363
row 7366 5901 1689 7367
kc 1197 4519
subst 1691 1375 1358 7174 7366
row 7369 5901 1695 7370
kc 1200 4522
row 7372 5901 1700 1702
kc 1197 4522
subst 1707 1684 1358 7369 7372
row 7374 5901 1705 7375
kc 1200 4525
row 7377 5901 1094 1195
kc 1197 4525
spec 1093 7 7377
row 7379 5901 1093 7380
kc 1200 4528
spec 1092 1357 7379
row 7382 5901 1720 7383
kc 1197 4528
spec 1719 2 7382
row 7385 5901 1725 7386
kc 1200 4530
subst 1731 1699 1359 7374 7385
row 7388 5901 1729 7389
kc 1197 4530
subst 1731 1359 1361 7163 7388
row 7391 5901 1735 7392
kc 1200 4533
row 7394 5901 1094 1195
kc 1197 4533
spec 1093 7 7394
row 7396 5901 1093 7397
kc 1200 4535
spec 1092 7 7396
row 7399 5901 1480 7400
kc 1197 4535
+ 91 1356
= 7403 1360
spec 1479 1356 7399
row 7402 5901 7404 7405
kc 1200 4538
row 7407 5901 1094 1195
kc 1197 4538
spec 1093 7 7407
row 7409 5901 1093 7410
kc 1200 4541
spec 1092 7 7409
row 7412 5901 1480 7413
kc 1197 4541
+ 91 1354
= 7416 1356
spec 1479 1354 7412
row 7415 5901 7417 7418
kc 1200 4544
row 7420 5901 1094 1195
kc 1197 4544
spec 1093 7 7420
row 7422 5901 1093 7423
kc 1200 4547
spec 1092 7 7422
row 7425 5901 1480 7426
kc 1197 4547
+ 91 91
= 7429 1354
spec 1479 91 7425
row 7428 5901 7430 7431
kc 1200 4549
row 7433 5901 1060 1195
kc 1197 4549
spec 1059 7 7433
row 7435 5901 1059 7436
kc 1200 4552
row 7438 5901 1745 1747
kc 1197 4552
subst 1753 1058 7 7435 7438
row 7440 5901 1750 7441
kc 1200 4554
row 7443 5901 1060 1195
kc 1197 4554
spec 1059 7 7443
row 7445 5901 1059 7446
kc 1200 4557
row 7448 5901 1763 1765
kc 1197 4557
subst 1771 1058 7 7445 7448
row 7450 5901 1768 7451
kc 1200 4560
subst 1776 1744 91 7440 7450
row 7453 5901 1775 7454
kc 1197 4560
row 7456 5901 1048 1195
kc 1200 4563
* 2 811
+ 1751 1058
= 7459 7460
all 7461
all 7462
spec 1047 2 7456
row 7458 5901 7463 7464
kc 1197 4563
spec 7462 7 7458
row 7466 5901 7462 7467
kc 1200 4566
* 2 91
= 7470 1762
spec 7461 7 7466
row 7469 5901 7471 7472
kc 1197 4566
= 7470 91
* 2 1476
= 7476 7
subst 7477 1762 91 7453 7469
row 7474 5901 7475 7478
kc 1200 4568
+ 91 7470
= 7481 7481
refl 7481
law 7483
row 7480 5901 7482 7484
kc 1197 4568
= 7481 7429
+ 1476 7476
= 7488 1477
subst 7489 7470 91 7474 7480
row 7486 5901 7487 7490
kc 1200 4570
row 7492 5901 1060 1195
kc 1197 4570
spec 1059 7 7492
row 7494 5901 1059 7495
kc 1200 4573
row 7497 5901 1745 1747
kc 1197 4573
subst 1753 1058 7 7494 7497
row 7499 5901 1750 7500
kc 1200 4575
row 7502 5901 1060 1195
kc 1197 4575
spec 1059 7 7502
row 7504 5901 1059 7505
kc 1200 4578
row 7507 5901 1763 1765
kc 1197 4578
subst 1771 1058 7 7504 7507
row 7509 5901 1768 7510
kc 1200 4580
subst 1776 1744 91 7499 7509
row 7512 5901 1775 7513
kc 1197 4580
row 7515 5901 1048 1195
kc 1200 4583
spec 1047 2 7515
row 7517 5901 7463 7518
kc 1197 4583
spec 7462 7 7517
row 7520 5901 7462 7521
kc 1200 4585
spec 7461 7 7520
row 7523 5901 7471 7524
kc 1197 4585
subst 7477 1762 91 7512 7523
row 7526 5901 7475 7527
kc 1200 4588
+ 7470 7470
= 7530 7530
refl 7530
law 7532
row 7529 5901 7531 7533
kc 1197 4588
= 7530 7481
+ 7476 7476
+ 7 7476
= 7537 7538
subst 7539 7470 91 7526 7529
row 7535 5901 7536 7540
kc 1200 4591
= 7530 7429
= 7537 7
subst 7544 7481 7429 7486 7535
row 7542 5901 7543 7545
kc 1197 4591
row 7547 5901 1042 1195
kc 1200 4594
spec 1041 2 7547
row 7549 5901 1786 7550
kc 1197 4594
spec 1785 2 7549
row 7552 5901 1793 7553
kc 1200 4596
* 1790 91
= 7556 7530
spec 1792 91 7552
row 7555 5901 7557 7558
kc 1197 4596
= 7556 7429
* 1790 1476
= 7562 7
subst 7563 7530 7429 7542 7555
row 7560 5901 7561 7564
kc 1200 4599
= 7556 1354
subst 7563 7429 1354 7428 7560
row 7566 5901 7567 7568
kc 1197 4599
+ 91 7556
= 7571 7571
refl 7571
law 7573
row 7570 5901 7572 7574
kc 1200 4601
= 7571 7416
+ 1476 7562
= 7578 1477
subst 7579 7556 1354 7566 7570
row 7576 5901 7577 7580
kc 1197 4601
row 7582 5901 1060 1195
kc 1200 4604
spec 1059 7 7582
row 7584 5901 1059 7585
kc 1197 4604
row 7587 5901 1745 1747
kc 1200 4607
subst 1753 1058 7 7584 7587
row 7589 5901 1750 7590
kc 1197 4607
row 7592 5901 1060 1195
kc 1200 4610
spec 1059 7 7592
row 7594 5901 1059 7595
kc 1197 4610
row 7597 5901 1763 1765
kc 1200 4613
subst 1771 1058 7 7594 7597
row 7599 5901 1768 7600
kc 1197 4613
subst 1776 1744 91 7589 7599
row 7602 5901 1775 7603
kc 1200 4615
row 7605 5901 1048 1195
kc 1197 4615
spec 1047 2 7605
row 7607 5901 7463 7608
kc 1200 4618
spec 7462 7 7607
row 7610 5901 7462 7611
kc 1197 4618
spec 7461 7 7610
row 7613 5901 7471 7614
kc 1200 4620
subst 7477 1762 91 7602 7613
row 7616 5901 7475 7617
kc 1197 4620
+ 7470 7556
= 7620 7620
refl 7620
law 7622
row 7619 5901 7621 7623
kc 1200 4623
= 7620 7571
+ 7476 7562
+ 7 7562
= 7627 7628
subst 7629 7470 91 7616 7619
row 7625 5901 7626 7630
kc 1197 4623
= 7620 7416
= 7627 7
subst 7634 7571 7416 7576 7625
row 7632 5901 7633 7635
kc 1200 4626
row 7637 5901 1042 1195
kc 1197 4626
spec 1041 2 7637
row 7639 5901 1786 7640
kc 1200 4629
spec 1785 1790 7639
row 7642 5901 1849 7643
kc 1197 4629
* 1846 91
= 7646 7620
spec 1848 91 7642
row 7645 5901 7647 7648
kc 1200 4632
= 7646 7416
* 1846 1476
= 7652 7
subst 7653 7620 7416 7632 7645
row 7650 5901 7651 7654
kc 1197 4632
= 7646 1356
subst 7653 7416 1356 7415 7650
row 7656 5901 7657 7658
kc 1200 4634
+ 91 7646
= 7661 7661
refl 7661
law 7663
row 7660 5901 7662 7664
kc 1197 4634
= 7661 7403
+ 1476 7652
= 7668 1477
subst 7669 7646 1356 7656 7660
row 7666 5901 7667 7670
kc 1200 4636
row 7672 5901 1060 1195
kc 1197 4636
spec 1059 7 7672
row 7674 5901 1059 7675
kc 1200 4639
row 7677 5901 1745 1747
kc 1197 4639
subst 1753 1058 7 7674 7677
row 7679 5901 1750 7680
kc 1200 4641
row 7682 5901 1060 1195
kc 1197 4641
spec 1059 7 7682
row 7684 5901 1059 7685
kc 1200 4644
row 7687 5901 1763 1765
kc 1197 4644
subst 1771 1058 7 7684 7687
row 7689 5901 1768 7690
kc 1200 4646
subst 1776 1744 91 7679 7689
row 7692 5901 1775 7693
kc 1197 4646
row 7695 5901 1048 1195
kc 1200 4649
spec 1047 2 7695
row 7697 5901 7463 7698
kc 1197 4649
spec 7462 7 7697
row 7700 5901 7462 7701
kc 1200 4651
spec 7461 7 7700
row 7703 5901 7471 7704
kc 1197 4651
subst 7477 1762 91 7692 7703
row 7706 5901 7475 7707
kc 1200 4654
+ 7470 7646
= 7710 7710
refl 7710
law 7712
row 7709 5901 7711 7713
kc 1197 4654
= 7710 7661
+ 7476 7652
+ 7 7652
= 7717 7718
subst 7719 7470 91 7706 7709
row 7715 5901 7716 7720
kc 1200 4657
= 7710 7403
= 7717 7
subst 7724 7661 7403 7666 7715
row 7722 5901 7723 7725
kc 1197 4657
row 7727 5901 1042 1195
kc 1200 4660
spec 1041 2 7727
row 7729 5901 1786 7730
kc 1197 4660
spec 1785 1846 7729
row 7732 5901 1905 7733
kc 1200 4662
* 1902 91
= 7736 7710
spec 1904 91 7732
row 7735 5901 7737 7738
kc 1197 4662
= 7736 7403
* 1902 1476
= 7742 7
subst 7743 7710 7403 7722 7735
row 7740 5901 7741 7744
kc 1200 4665
= 7736 1360
subst 7743 7403 1360 7402 7740
row 7746 5901 7747 7748
kc 1197 4665
row 7750 5901 1060 1195
kc 1200 4667
spec 1059 7 7750
row 7752 5901 1059 7753
kc 1197 4667
row 7755 5901 1745 1747
kc 1200 4670
subst 1753 1058 7 7752 7755
row 7757 5901 1750 7758
kc 1197 4670
row 7760 5901 1060 1195
kc 1200 4673
spec 1059 7 7760
row 7762 5901 1059 7763
kc 1197 4673
row 7765 5901 1763 1765
kc 1200 4676
subst 1771 1058 7 7762 7765
row 7767 5901 1768 7768
kc 1197 4676
subst 1776 1744 91 7757 7767
row 7770 5901 1775 7771
kc 1200 4679
row 7773 5901 1042 1195
kc 1197 4679
spec 1041 2 7773
row 7775 5901 1786 7776
kc 1200 4681
spec 1785 2 7775
row 7778 5901 1793 7779
kc 1197 4681
spec 1792 7 7778
row 7781 5901 1792 7782
kc 1200 4683
subst 1802 1762 91 7770 7781
row 7784 5901 1800 7785
kc 1197 4683
row 7787 5901 2797 2799
kc 1200 4686
row 7789 5901 2803 2805
kc 1197 4686
subst 2809 2796 2 7787 7789
row 7791 5901 2808 7792
kc 1200 4688
row 7794 5901 2813 2815
kc 1197 4688
subst 2819 2802 3 7791 7794
row 7796 5901 2818 7797
kc 1200 4691
row 7799 5901 2823 2825
kc 1197 4691
subst 2829 1790 3 7796 7799
row 7801 5901 2828 7802
kc 1200 4693
= 83 83
refl 83
law 7806
row 7804 5901 7805 7807
kc 1197 4693
= 83 1791
= 9 1049
subst 7811 3 1790 7801 7804
row 7809 5901 7810 7812
kc 1200 4696
= 83 91
= 9 7
subst 7816 1791 91 7784 7809
row 7814 5901 7815 7817
kc 1197 4696
* 1902 83
= 7820 7820
refl 7820
law 7822
row 7819 5901 7821 7823
kc 1200 4698
= 7820 7736
* 1902 9
= 7827 1903
subst 7828 83 91 7814 7819
row 7825 5901 7826 7829
kc 1197 4698
row 7831 5901 1094 1195
kc 1200 4701
spec 1093 2 7831
row 7833 5901 2147 7834
kc 1197 4701
spec 2146 2 7833
row 7836 5901 2154 7837
kc 1200 4704
spec 2153 2 7836
row 7839 5901 2159 7840
kc 1197 4704
row 7842 5901 2164 2166
kc 1200 4707
subst 2170 2158 1846 7839 7842
row 7844 5901 2169 7845
kc 1197 4707
row 7847 5901 1094 1195
kc 1200 4709
spec 1093 2 7847
row 7849 5901 2147 7850
kc 1197 4709
spec 2146 1790 7849
row 7852 5901 2182 7853
kc 1200 4711
spec 2181 2 7852
row 7855 5901 2187 7856
kc 1197 4711
subst 2192 2163 1902 7844 7855
row 7858 5901 2191 7859
kc 1200 4714
row 7861 5901 2711 2713
kc 1197 4714
row 7863 5901 2717 2719
kc 1200 4716
subst 2724 2710 1846 7861 7863
row 7865 5901 2723 7866
kc 1197 4716
row 7868 5901 2728 2730
kc 1200 4719
subst 2192 2716 2722 7865 7868
row 7870 5901 2733 7871
kc 1197 4719
row 7873 5901 2737 2739
kc 1200 4721
subst 2743 2186 2722 7870 7873
row 7875 5901 2742 7876
kc 1197 4721
row 7878 5901 1094 1195
kc 1200 4724
spec 1093 2 7878
row 7880 5901 2147 7881
kc 1197 4724
spec 2146 2 7880
row 7883 5901 2154 7884
kc 1200 4726
spec 2153 2 7883
row 7886 5901 2159 7887
kc 1197 4726
row 7889 5901 2759 2761
kc 1200 4728
row 7891 5901 2765 2767
kc 1197 4728
subst 2772 2758 1790 7889 7891
row 7893 5901 2771 7894
kc 1200 4731
row 7896 5901 2776 2778
kc 1197 4731
subst 2782 2764 2770 7893 7896
row 7898 5901 2781 7899
kc 1200 4733
row 7901 5901 2786 2788
kc 1197 4733
subst 2792 2158 2770 7898 7901
row 7903 5901 2791 7904
kc 1200 4736
row 7906 5901 2797 2799
kc 1197 4736
row 7908 5901 2803 2805
kc 1200 4738
subst 2809 2796 2 7906 7908
row 7910 5901 2808 7911
kc 1197 4738
row 7913 5901 2813 2815
kc 1200 4741
subst 2819 2802 3 7910 7913
row 7915 5901 2818 7916
kc 1197 4741
row 7918 5901 2823 2825
kc 1200 4743
subst 2829 1790 3 7915 7918
row 7920 5901 2828 7921
kc 1197 4743
row 7923 5901 2833 2835
kc 1200 4746
subst 2839 3 1790 7920 7923
row 7925 5901 2838 7926
kc 1197 4746
subst 2844 2770 2158 7903 7925
row 7928 5901 2843 7929
kc 1200 4749
subst 2844 2158 1846 7886 7928
row 7931 5901 2848 7932
kc 1197 4749
row 7934 5901 2852 2854
kc 1200 4752
subst 2858 4 1846 7931 7934
row 7936 5901 2857 7937
kc 1197 4752
subst 2863 2722 2186 7875 7936
row 7939 5901 2862 7940
kc 1200 4754
subst 2863 2186 1902 7858 7939
row 7942 5901 2867 7943
kc 1197 4754
= 5891 5891
refl 5891
law 7947
row 7945 5901 7946 7948
kc 1200 4757
= 5891 7820
* 7 9
= 5880 7952
subst 7953 5 1902 7942 7945
row 7950 5901 7951 7954
kc 1197 4757
= 5891 7736
= 5880 7
subst 7958 7820 7736 7825 7950
row 7956 5901 7957 7959
kc 1200 4760
= 5891 1360
subst 7958 7736 1360 7746 7956
row 7961 5901 7962 7963
kc 1197 4760
= 5892 5892
refl 5892
law 7967
row 7965 5901 7966 7968
kc 1200 4763
= 5892 1724
+ 5880 2
= 7972 1454
subst 7973 5891 1360 7961 7965
row 7970 5901 7971 7974
kc 1197 4763
= 5892 1361
= 7972 7
subst 7978 1724 1361 7391 7970
row 7976 5901 7977 7979
kc 1200 4765
= 5892 77
subst 7978 1361 77 7152 7976
row 7981 5901 7982 7983
kc 1197 4765
subst 7978 77 31 6127 7981
row 7985 5901 5893 7986
kc 1200 4768
mp 5893 6120 7985
row 7988 5901 16 7989
kc 1197 4768
intro 7988
row 7991 5824 5896 7992
kc 1200 4771
mp 5896 5890 7991
row 7994 5824 5820 7995
kc 1197 4771
mp 5820 5807 7994
row 7997 5824 16 7998
kc 1200 4774
intro 7997
row 8000 5823 1224 8001
kc 1197 4774
gen 8000
row 8003 5802 1225 8004
kc 1200 4776
mp 1225 5804 8003
row 8006 5802 16 8007
kc 1197 4776
imp 5801 16
intro 8006
row 8009 5660 8010 8011
kc 1200 4779
dne 8009
row 8013 5660 5790 8014
kc 1197 4779
mp 5790 5797 8013
row 8016 5660 43 8017
kc 1200 4782
intro 8016
row 8019 1191 44 8020
kc 1197 4782
gen 8019
row 8022 1191 45 8023
kc 1200 4785
gen 8022
row 8025 1191 46 8026
kc 1197 4785
mp 46 5655 8025
row 8028 1191 1210 8029
kc 1200 4787
imp 82 1210
intro 8028
row 8031 1190 8032 8033
kc 1197 4787
imp 81 16
cc 8036 1190
row 8035 8037 90 1195
kc 1200 4790
spec 89 7 8035
row 8039 8037 89 8040
kc 1197 4790
imp 1226 16
cc 8043 1190
cc 86 8044
row 8042 8045 8043 1195
kc 1200 4793
cc 1225 8045
row 8047 8048 1225 1195
kc 1197 4793
spec 1224 7 8047
row 8050 8048 79 8051
kc 1200 4796
row 8053 8048 1084 1195
kc 1197 4796
spec 1083 7 8053
row 8055 8048 1083 8056
kc 1200 4798
spec 1082 2 8055
row 8058 8048 1349 8059
kc 1197 4798
spec 1348 1357 8058
row 8061 8048 1362 8062
kc 1200 4801
row 8064 8048 1084 1195
kc 1197 4801
spec 1083 7 8064
row 8066 8048 1083 8067
kc 1200 4804
spec 1082 2 8066
row 8069 8048 1349 8070
kc 1197 4804
spec 1348 1356 8069
row 8072 8048 1376 8073
kc 1200 4807
row 8075 8048 1084 1195
kc 1197 4807
spec 1083 7 8075
row 8077 8048 1083 8078
kc 1200 4809
spec 1082 2 8077
row 8080 8048 1349 8081
kc 1197 4809
spec 1348 1355 8080
row 8083 8048 1390 8084
kc 1200 4812
row 8086 8048 1084 1195
kc 1197 4812
spec 1083 7 8086
row 8088 8048 1083 8089
kc 1200 4815
spec 1082 2 8088
row 8091 8048 1349 8092
kc 1197 4815
spec 1348 1354 8091
row 8094 8048 1404 8095
kc 1200 4817
row 8097 8048 1084 1195
kc 1197 4817
spec 1083 7 8097
row 8099 8048 1083 8100
kc 1200 4820
spec 1082 2 8099
row 8102 8048 1349 8103
kc 1197 4820
spec 1348 1353 8102
row 8105 8048 1418 8106
kc 1200 4823
row 8108 8048 1084 1195
kc 1197 4823
spec 1083 7 8108
row 8110 8048 1083 8111
kc 1200 4825
spec 1082 2 8110
row 8113 8048 1349 8114
kc 1197 4825
spec 1348 91 8113
row 8116 8048 1432 8117
kc 1200 4828
row 8119 8048 1084 1195
kc 1197 4828
spec 1083 7 8119
row 8121 8048 1083 8122
kc 1200 4830
spec 1082 2 8121
row 8124 8048 1349 8125
kc 1197 4830
spec 1348 7 8124
row 8127 8048 1445 8128
kc 1200 4833
row 8130 8048 1097 1195
kc 1197 4833
spec 1096 7 8130
row 8132 8048 1096 8133
kc 1200 4835
spec 1095 2 8132
row 8135 8048 1455 8136
kc 1197 4835
row 8138 8048 1460 1462
kc 1200 4838
subst 1467 1454 14 8135 8138
row 8140 8048 1465 8141
kc 1197 4838
row 8143 8048 1094 1195
kc 1200 4840
spec 1093 7 8143
row 8145 8048 1093 8146
kc 1197 4840
spec 1092 7 8145
row 8148 8048 1480 8149
kc 1200 4843
spec 1479 2 8148
row 8151 8048 1485 8152
kc 1197 4843
subst 1491 1459 1444 8140 8151
row 8154 8048 1489 8155
kc 1200 4845
subst 1491 1444 1430 8127 8154
row 8157 8048 1495 8158
kc 1197 4845
row 8160 8048 1500 1502
kc 1200 4848
subst 1507 1484 1430 8157 8160
row 8162 8048 1505 8163
kc 1197 4848
row 8165 8048 1094 1195
kc 1200 4851
spec 1093 7 8165
row 8167 8048 1093 8168
kc 1197 4851
spec 1092 91 8167
row 8170 8048 1520 8171
kc 1200 4853
spec 1519 2 8170
row 8173 8048 1525 8174
kc 1197 4853
subst 1531 1499 1431 8162 8173
row 8176 8048 1529 8177
kc 1200 4856
subst 1531 1431 1416 8116 8176
row 8179 8048 1535 8180
kc 1197 4856
row 8182 8048 1540 1542
kc 1200 4859
subst 1547 1524 1416 8179 8182
row 8184 8048 1545 8185
kc 1197 4859
row 8187 8048 1094 1195
kc 1200 4862
spec 1093 7 8187
row 8189 8048 1093 8190
kc 1197 4862
spec 1092 1353 8189
row 8192 8048 1560 8193
kc 1200 4865
spec 1559 2 8192
row 8195 8048 1565 8196
kc 1197 4865
subst 1571 1539 1417 8184 8195
row 8198 8048 1569 8199
kc 1200 4867
subst 1571 1417 1402 8105 8198
row 8201 8048 1575 8202
kc 1197 4867
row 8204 8048 1580 1582
kc 1200 4870
subst 1587 1564 1402 8201 8204
row 8206 8048 1585 8207
kc 1197 4870
row 8209 8048 1094 1195
kc 1200 4872
spec 1093 7 8209
row 8211 8048 1093 8212
kc 1197 4872
spec 1092 1354 8211
row 8214 8048 1600 8215
kc 1200 4875
spec 1599 2 8214
row 8217 8048 1605 8218
kc 1197 4875
subst 1611 1579 1403 8206 8217
row 8220 8048 1609 8221
kc 1200 4877
subst 1611 1403 1388 8094 8220
row 8223 8048 1615 8224
kc 1197 4877
row 8226 8048 1620 1622
kc 1200 4880
subst 1627 1604 1388 8223 8226
row 8228 8048 1625 8229
kc 1197 4880
row 8231 8048 1094 1195
kc 1200 4883
spec 1093 7 8231
row 8233 8048 1093 8234
kc 1197 4883
spec 1092 1355 8233
row 8236 8048 1640 8237
kc 1200 4885
spec 1639 2 8236
row 8239 8048 1645 8240
kc 1197 4885
subst 1651 1619 1389 8228 8239
row 8242 8048 1649 8243
kc 1200 4888
subst 1651 1389 1374 8083 8242
row 8245 8048 1655 8246
kc 1197 4888
row 8248 8048 1660 1662
kc 1200 4891
subst 1667 1644 1374 8245 8248
row 8250 8048 1665 8251
kc 1197 4891
row 8253 8048 1094 1195
kc 1200 4894
spec 1093 7 8253
row 8255 8048 1093 8256
kc 1197 4894
spec 1092 1356 8255
row 8258 8048 1680 8259
kc 1200 4897
spec 1679 2 8258
row 8261 8048 1685 8262
kc 1197 4897
subst 1691 1659 1375 8250 8261
row 8264 8048 1689 8265
kc 1200 4899
subst 1691 1375 1358 8072 8264
row 8267 8048 1695 8268
kc 1197 4899
row 8270 8048 1700 1702
kc 1200 4902
subst 1707 1684 1358 8267 8270
row 8272 8048 1705 8273
kc 1197 4902
row 8275 8048 1094 1195
kc 1200 4904
spec 1093 7 8275
row 8277 8048 1093 8278
kc 1197 4904
spec 1092 1357 8277
row 8280 8048 1720 8281
kc 1200 4907
spec 1719 2 8280
row 8283 8048 1725 8284
kc 1197 4907
subst 1731 1699 1359 8272 8283
row 8286 8048 1729 8287
kc 1200 4909
subst 1731 1359 1361 8061 8286
row 8289 8048 1735 8290
kc 1197 4909
row 8292 8048 1060 1195
kc 1200 4912
spec 1059 7 8292
row 8294 8048 1059 8295
kc 1197 4912
row 8297 8048 1745 1747
kc 1200 4915
subst 1753 1058 7 8294 8297
row 8299 8048 1750 8300
kc 1197 4915
row 8302 8048 1060 1195
kc 1200 4917
spec 1059 7 8302
row 8304 8048 1059 8305
kc 1197 4917
row 8307 8048 1763 1765
kc 1200 4920
subst 1771 1058 7 8304 8307
row 8309 8048 1768 8310
kc 1197 4920
subst 1776 1744 91 8299 8309
row 8312 8048 1775 8313
kc 1200 4923
row 8315 8048 1042 1195
kc 1197 4923
spec 1041 2 8315
row 8317 8048 1786 8318
kc 1200 4926
spec 1785 2 8317
row 8320 8048 1793 8321
kc 1197 4926
spec 1792 7 8320
row 8323 8048 1792 8324
kc 1200 4929
subst 1802 1762 91 8312 8323
row 8326 8048 1800 8327
kc 1197 4929
row 8329 8048 1807 1809
kc 1200 4931
subst 1814 1791 91 8326 8329
row 8331 8048 1812 8332
kc 1197 4931
row 8334 8048 1060 1195
kc 1200 4934
spec 1059 7 8334
row 8336 8048 1059 8337
kc 1197 4934
row 8339 8048 1824 1826
kc 1200 4936
subst 1832 1058 7 8336 8339
row 8341 8048 1829 8342
kc 1197 4936
subst 1837 1806 1353 8331 8341
row 8344 8048 1836 8345
kc 1200 4939
row 8347 8048 1042 1195
kc 1197 4939
spec 1041 2 8347
row 8349 8048 1786 8350
kc 1200 4941
spec 1785 1790 8349
row 8352 8048 1849 8353
kc 1197 4941
spec 1848 7 8352
row 8355 8048 1848 8356
kc 1200 4944
subst 1858 1823 1353 8344 8355
row 8358 8048 1856 8359
kc 1197 4944
row 8361 8048 1863 1865
kc 1200 4947
subst 1870 1847 1353 8358 8361
row 8363 8048 1868 8364
kc 1197 4947
row 8366 8048 1060 1195
kc 1200 4949
spec 1059 7 8366
row 8368 8048 1059 8369
kc 1197 4949
row 8371 8048 1880 1882
kc 1200 4952
subst 1888 1058 7 8368 8371
row 8373 8048 1885 8374
kc 1197 4952
subst 1893 1862 1354 8363 8373
row 8376 8048 1892 8377
kc 1200 4955
row 8379 8048 1042 1195
kc 1197 4955
spec 1041 2 8379
row 8381 8048 1786 8382
kc 1200 4958
spec 1785 1846 8381
row 8384 8048 1905 8385
kc 1197 4958
spec 1904 7 8384
row 8387 8048 1904 8388
kc 1200 4961
subst 1914 1879 1354 8376 8387
row 8390 8048 1912 8391
kc 1197 4961
row 8393 8048 1919 1921
kc 1200 4963
subst 1926 1903 1354 8390 8393
row 8395 8048 1924 8396
kc 1197 4963
row 8398 8048 1060 1195
kc 1200 4966
spec 1059 7 8398
row 8400 8048 1059 8401
kc 1197 4966
row 8403 8048 1936 1938
kc 1200 4968
subst 1944 1058 7 8400 8403
row 8405 8048 1941 8406
kc 1197 4968
subst 1949 1918 1355 8395 8405
row 8408 8048 1948 8409
kc 1200 4971
row 8411 8048 1042 1195
kc 1197 4971
spec 1041 2 8411
row 8413 8048 1786 8414
kc 1200 4973
spec 1785 1902 8413
row 8416 8048 1961 8417
kc 1197 4973
spec 1960 7 8416
row 8419 8048 1960 8420
kc 1200 4976
subst 1970 1935 1355 8408 8419
row 8422 8048 1968 8423
kc 1197 4976
row 8425 8048 1975 1977
kc 1200 4979
subst 1982 1959 1355 8422 8425
row 8427 8048 1980 8428
kc 1197 4979
row 8430 8048 1060 1195
kc 1200 4981
spec 1059 7 8430
row 8432 8048 1059 8433
kc 1197 4981
row 8435 8048 1992 1994
kc 1200 4984
subst 2000 1058 7 8432 8435
row 8437 8048 1997 8438
kc 1197 4984
subst 2005 1974 1356 8427 8437
row 8440 8048 2004 8441
kc 1200 4987
row 8443 8048 1042 1195
kc 1197 4987
spec 1041 2 8443
row 8445 8048 1786 8446
kc 1200 4990
spec 1785 1958 8445
row 8448 8048 2017 8449
kc 1197 4990
spec 2016 7 8448
row 8451 8048 2016 8452
kc 1200 4993
subst 2026 1991 1356 8440 8451
row 8454 8048 2024 8455
kc 1197 4993
row 8457 8048 2031 2033
kc 1200 4995
subst 2038 2015 1356 8454 8457
row 8459 8048 2036 8460
kc 1197 4995
row 8462 8048 1060 1195
kc 1200 4998
spec 1059 7 8462
row 8464 8048 1059 8465
kc 1197 4998
row 8467 8048 2048 2050
kc 1200 5000
subst 2056 1058 7 8464 8467
row 8469 8048 2053 8470
kc 1197 5000
subst 2061 2030 1357 8459 8469
row 8472 8048 2060 8473
kc 1200 5003
row 8475 8048 1042 1195
kc 1197 5003
spec 1041 2 8475
row 8477 8048 1786 8478
kc 1200 5005
spec 1785 2014 8477
row 8480 8048 2073 8481
kc 1197 5005
spec 2072 7 8480
row 8483 8048 2072 8484
kc 1200 5008
subst 2082 2047 1357 8472 8483
row 8486 8048 2080 8487
kc 1197 5008
row 8489 8048 2087 2089
kc 1200 5011
subst 2094 2071 1357 8486 8489
row 8491 8048 2092 8492
kc 1197 5011
row 8494 8048 1060 1195
kc 1200 5013
spec 1059 7 8494
row 8496 8048 1059 8497
kc 1197 5013
row 8499 8048 2104 2106
kc 1200 5016
subst 2112 1058 7 8496 8499
row 8501 8048 2109 8502
kc 1197 5016
subst 2117 2086 1360 8491 8501
row 8504 8048 2116 8505
kc 1200 5019
row 8507 8048 1042 1195
kc 1197 5019
spec 1041 2 8507
row 8509 8048 1786 8510
kc 1200 5022
spec 1785 2070 8509
row 8512 8048 2129 8513
kc 1197 5022
spec 2128 7 8512
row 8515 8048 2128 8516
kc 1200 5025
subst 2138 2103 1360 8504 8515
row 8518 8048 2136 8519
kc 1197 5025
row 8521 8048 1094 1195
kc 1200 5027
spec 1093 2 8521
row 8523 8048 2147 8524
kc 1197 5027
spec 2146 2 8523
row 8526 8048 2154 8527
kc 1200 5030
spec 2153 2 8526
row 8529 8048 2159 8530
kc 1197 5030
row 8532 8048 2164 2166
kc 1200 5032
subst 2170 2158 1846 8529 8532
row 8534 8048 2169 8535
kc 1197 5032
row 8537 8048 1094 1195
kc 1200 5035
spec 1093 2 8537
row 8539 8048 2147 8540
kc 1197 5035
spec 2146 1790 8539
row 8542 8048 2182 8543
kc 1200 5037
spec 2181 2 8542
row 8545 8048 2187 8546
kc 1197 5037
subst 2192 2163 1902 8534 8545
row 8548 8048 2191 8549
kc 1200 5040
row 8551 8048 2197 2199
kc 1197 5040
subst 2203 2186 1902 8548 8551
row 8553 8048 2202 8554
kc 1200 5043
row 8556 8048 1094 1195
kc 1197 5043
spec 1093 2 8556
row 8558 8048 2147 8559
kc 1200 5045
spec 2146 1846 8558
row 8561 8048 2215 8562
kc 1197 5045
spec 2214 2 8561
row 8564 8048 2220 8565
kc 1200 5048
subst 2225 2196 1958 8553 8564
row 8567 8048 2224 8568
kc 1197 5048
row 8570 8048 2230 2232
kc 1200 5051
subst 2236 2219 1958 8567 8570
row 8572 8048 2235 8573
kc 1197 5051
row 8575 8048 1094 1195
kc 1200 5054
spec 1093 2 8575
row 8577 8048 2147 8578
kc 1197 5054
spec 2146 1902 8577
row 8580 8048 2248 8581
kc 1200 5057
spec 2247 2 8580
row 8583 8048 2253 8584
kc 1197 5057
subst 2258 2229 2014 8572 8583
row 8586 8048 2257 8587
kc 1200 5059
row 8589 8048 2263 2265
kc 1197 5059
subst 2269 2252 2014 8586 8589
row 8591 8048 2268 8592
kc 1200 5062
row 8594 8048 1094 1195
kc 1197 5062
spec 1093 2 8594
row 8596 8048 2147 8597
kc 1200 5065
spec 2146 1958 8596
row 8599 8048 2281 8600
kc 1197 5065
spec 2280 2 8599
row 8602 8048 2286 8603
kc 1200 5068
subst 2291 2262 2070 8591 8602
row 8605 8048 2290 8606
kc 1197 5068
row 8608 8048 2296 2298
kc 1200 5070
subst 2302 2285 2070 8605 8608
row 8610 8048 2301 8611
kc 1197 5070
row 8613 8048 1094 1195
kc 1200 5073
spec 1093 2 8613
row 8615 8048 2147 8616
kc 1197 5073
spec 2146 2014 8615
row 8618 8048 2314 8619
kc 1200 5075
spec 2313 2 8618
row 8621 8048 2319 8622
kc 1197 5075
subst 2324 2295 2126 8610 8621
row 8624 8048 2323 8625
kc 1200 5078
row 8627 8048 2329 2331
kc 1197 5078
row 8629 8048 2335 2337
kc 1200 5081
subst 2342 2328 2070 8627 8629
row 8631 8048 2341 8632
kc 1197 5081
row 8634 8048 2346 2348
kc 1200 5084
subst 2324 2334 2340 8631 8634
row 8636 8048 2351 8637
kc 1197 5084
row 8639 8048 2355 2357
kc 1200 5087
subst 2361 2318 2340 8636 8639
row 8641 8048 2360 8642
kc 1197 5087
row 8644 8048 1094 1195
kc 1200 5089
spec 1093 2 8644
row 8646 8048 2147 8647
kc 1197 5089
spec 2146 2 8646
row 8649 8048 2154 8650
kc 1200 5092
spec 2153 2 8649
row 8652 8048 2159 8653
kc 1197 5092
row 8655 8048 2164 2166
kc 1200 5094
subst 2170 2158 1846 8652 8655
row 8657 8048 2169 8658
kc 1197 5094
row 8660 8048 1094 1195
kc 1200 5097
spec 1093 2 8660
row 8662 8048 2147 8663
kc 1197 5097
spec 2146 1790 8662
row 8665 8048 2182 8666
kc 1200 5100
spec 2181 2 8665
row 8668 8048 2187 8669
kc 1197 5100
subst 2192 2163 1902 8657 8668
row 8671 8048 2191 8672
kc 1200 5103
row 8674 8048 2197 2199
kc 1197 5103
subst 2203 2186 1902 8671 8674
row 8676 8048 2202 8677
kc 1200 5106
row 8679 8048 1094 1195
kc 1197 5106
spec 1093 2 8679
row 8681 8048 2147 8682
kc 1200 5108
spec 2146 1846 8681
row 8684 8048 2215 8685
kc 1197 5108
spec 2214 2 8684
row 8687 8048 2220 8688
kc 1200 5111
subst 2225 2196 1958 8676 8687
row 8690 8048 2224 8691
kc 1197 5111
row 8693 8048 2230 2232
kc 1200 5113
subst 2236 2219 1958 8690 8693
row 8695 8048 2235 8696
kc 1197 5113
row 8698 8048 1094 1195
kc 1200 5116
spec 1093 2 8698
row 8700 8048 2147 8701
kc 1197 5116
spec 2146 1902 8700
row 8703 8048 2248 8704
kc 1200 5119
spec 2247 2 8703
row 8706 8048 2253 8707
kc 1197 5119
subst 2258 2229 2014 8695 8706
row 8709 8048 2257 8710
kc 1200 5122
row 8712 8048 2263 2265
kc 1197 5122
subst 2269 2252 2014 8709 8712
row 8714 8048 2268 8715
kc 1200 5125
row 8717 8048 1094 1195
kc 1197 5125
spec 1093 2 8717
row 8719 8048 2147 8720
kc 1200 5127
spec 2146 1958 8719
row 8722 8048 2281 8723
kc 1197 5127
spec 2280 2 8722
row 8725 8048 2286 8726
kc 1200 5130
subst 2291 2262 2070 8714 8725
row 8728 8048 2290 8729
kc 1197 5130
row 8731 8048 2453 2455
kc 1200 5132
row 8733 8048 2459 2461
kc 1197 5132
subst 2466 2452 2014 8731 8733
row 8735 8048 2465 8736
kc 1200 5135
row 8738 8048 2470 2472
kc 1197 5135
subst 2291 2458 2464 8735 8738
row 8740 8048 2475 8741
kc 1200 5138
row 8743 8048 2479 2481
kc 1197 5138
subst 2485 2285 2464 8740 8743
row 8745 8048 2484 8746
kc 1200 5141
row 8748 8048 1094 1195
kc 1197 5141
spec 1093 2 8748
row 8750 8048 2147 8751
kc 1200 5144
spec 2146 2 8750
row 8753 8048 2154 8754
kc 1197 5144
spec 2153 2 8753
row 8756 8048 2159 8757
kc 1200 5146
row 8759 8048 2164 2166
kc 1197 5146
subst 2170 2158 1846 8756 8759
row 8761 8048 2169 8762
kc 1200 5149
row 8764 8048 1094 1195
kc 1197 5149
spec 1093 2 8764
row 8766 8048 2147 8767
kc 1200 5151
spec 2146 1790 8766
row 8769 8048 2182 8770
kc 1197 5151
spec 2181 2 8769
row 8772 8048 2187 8773
kc 1200 5154
subst 2192 2163 1902 8761 8772
row 8775 8048 2191 8776
kc 1197 5154
row 8778 8048 2197 2199
kc 1200 5157
subst 2203 2186 1902 8775 8778
row 8780 8048 2202 8781
kc 1197 5157
row 8783 8048 1094 1195
kc 1200 5160
spec 1093 2 8783
row 8785 8048 2147 8786
kc 1197 5160
spec 2146 1846 8785
row 8788 8048 2215 8789
kc 1200 5163
spec 2214 2 8788
row 8791 8048 2220 8792
kc 1197 5163
subst 2225 2196 1958 8780 8791
row 8794 8048 2224 8795
kc 1200 5165
row 8797 8048 2230 2232
kc 1197 5165
subst 2236 2219 1958 8794 8797
row 8799 8048 2235 8800
kc 1200 5167
row 8802 8048 1094 1195
kc 1197 5167
spec 1093 2 8802
row 8804 8048 2147 8805
kc 1200 5170
spec 2146 1902 8804
row 8807 8048 2248 8808
kc 1197 5170
spec 2247 2 8807
row 8810 8048 2253 8811
kc 1200 5172
subst 2258 2229 2014 8799 8810
row 8813 8048 2257 8814
kc 1197 5172
row 8816 8048 2558 2560
kc 1200 5175
row 8818 8048 2564 2566
kc 1197 5175
subst 2571 2557 1958 8816 8818
row 8820 8048 2570 8821
kc 1200 5177
row 8823 8048 2575 2577
kc 1197 5177
subst 2258 2563 2569 8820 8823
row 8825 8048 2580 8826
kc 1200 5180
row 8828 8048 2584 2586
kc 1197 5180
subst 2590 2252 2569 8825 8828
row 8830 8048 2589 8831
kc 1200 5182
row 8833 8048 1094 1195
kc 1197 5182
spec 1093 2 8833
row 8835 8048 2147 8836
kc 1200 5185
spec 2146 2 8835
row 8838 8048 2154 8839
kc 1197 5185
spec 2153 2 8838
row 8841 8048 2159 8842
kc 1200 5188
row 8844 8048 2164 2166
kc 1197 5188
subst 2170 2158 1846 8841 8844
row 8846 8048 2169 8847
kc 1200 5191
row 8849 8048 1094 1195
kc 1197 5191
spec 1093 2 8849
row 8851 8048 2147 8852
kc 1200 5193
spec 2146 1790 8851
row 8854 8048 2182 8855
kc 1197 5193
spec 2181 2 8854
row 8857 8048 2187 8858
kc 1200 5196
subst 2192 2163 1902 8846 8857
row 8860 8048 2191 8861
kc 1197 5196
row 8863 8048 2197 2199
kc 1200 5198
subst 2203 2186 1902 8860 8863
row 8865 8048 2202 8866
kc 1197 5198
row 8868 8048 1094 1195
kc 1200 5201
spec 1093 2 8868
row 8870 8048 2147 8871
kc 1197 5201
spec 2146 1846 8870
row 8873 8048 2215 8874
kc 1200 5204
spec 2214 2 8873
row 8876 8048 2220 8877
kc 1197 5204
subst 2225 2196 1958 8865 8876
row 8879 8048 2224 8880
kc 1200 5207
row 8882 8048 2644 2646
kc 1197 5207
row 8884 8048 2650 2652
kc 1200 5210
subst 2657 2643 1902 8882 8884
row 8886 8048 2656 8887
kc 1197 5210
row 8889 8048 2661 2663
kc 1200 5212
subst 2225 2649 2655 8886 8889
row 8891 8048 2666 8892
kc 1197 5212
row 8894 8048 2670 2672
kc 1200 5215
subst 2676 2219 2655 8891 8894
row 8896 8048 2675 8897
kc 1197 5215
row 8899 8048 1094 1195
kc 1200 5217
spec 1093 2 8899
row 8901 8048 2147 8902
kc 1197 5217
spec 2146 2 8901
row 8904 8048 2154 8905
kc 1200 5220
spec 2153 2 8904
row 8907 8048 2159 8908
kc 1197 5220
row 8910 8048 2164 2166
kc 1200 5223
subst 2170 2158 1846 8907 8910
row 8912 8048 2169 8913
kc 1197 5223
row 8915 8048 1094 1195
kc 1200 5226
spec 1093 2 8915
row 8917 8048 2147 8918
kc 1197 5226
spec 2146 1790 8917
row 8920 8048 2182 8921
kc 1200 5229
spec 2181 2 8920
row 8923 8048 2187 8924
kc 1197 5229
subst 2192 2163 1902 8912 8923
row 8926 8048 2191 8927
kc 1200 5231
row 8929 8048 2711 2713
kc 1197 5231
row 8931 8048 2717 2719
kc 1200 5234
subst 2724 2710 1846 8929 8931
row 8933 8048 2723 8934
kc 1197 5234
row 8936 8048 2728 2730
kc 1200 5236
subst 2192 2716 2722 8933 8936
row 8938 8048 2733 8939
kc 1197 5236
row 8941 8048 2737 2739
kc 1200 5239
subst 2743 2186 2722 8938 8941
row 8943 8048 2742 8944
kc 1197 5239
row 8946 8048 1094 1195
kc 1200 5242
spec 1093 2 8946
row 8948 8048 2147 8949
kc 1197 5242
spec 2146 2 8948
row 8951 8048 2154 8952
kc 1200 5245
spec 2153 2 8951
row 8954 8048 2159 8955
kc 1197 5245
row 8957 8048 2759 2761
kc 1200 5248
row 8959 8048 2765 2767
kc 1197 5248
subst 2772 2758 1790 8957 8959
row 8961 8048 2771 8962
kc 1200 5250
row 8964 8048 2776 2778
kc 1197 5250
subst 2782 2764 2770 8961 8964
row 8966 8048 2781 8967
kc 1200 5253
row 8969 8048 2786 2788
kc 1197 5253
subst 2792 2158 2770 8966 8969
row 8971 8048 2791 8972
kc 1200 5255
row 8974 8048 2797 2799
kc 1197 5255
row 8976 8048 2803 2805
kc 1200 5258
subst 2809 2796 2 8974 8976
row 8978 8048 2808 8979
kc 1197 5258
row 8981 8048 2813 2815
kc 1200 5261
subst 2819 2802 3 8978 8981
row 8983 8048 2818 8984
kc 1197 5261
row 8986 8048 2823 2825
kc 1200 5264
subst 2829 1790 3 8983 8986
row 8988 8048 2828 8989
kc 1197 5264
row 8991 8048 2833 2835
kc 1200 5267
subst 2839 3 1790 8988 8991
row 8993 8048 2838 8994
kc 1197 5267
subst 2844 2770 2158 8971 8993
row 8996 8048 2843 8997
kc 1200 5269
subst 2844 2158 1846 8954 8996
row 8999 8048 2848 9000
kc 1197 5269
row 9002 8048 2852 2854
kc 1200 5271
subst 2858 4 1846 8999 9002
row 9004 8048 2857 9005
kc 1197 5271
subst 2863 2722 2186 8943 9004
row 9007 8048 2862 9008
kc 1200 5274
subst 2863 2186 1902 8926 9007
row 9010 8048 2867 9011
kc 1197 5274
row 9013 8048 2871 2873
kc 1200 5276
subst 2877 5 1902 9010 9013
row 9015 8048 2876 9016
kc 1197 5276
subst 2882 2655 2219 8896 9015
row 9018 8048 2881 9019
kc 1200 5279
subst 2882 2219 1958 8879 9018
row 9021 8048 2886 9022
kc 1197 5279
row 9024 8048 2890 2892
kc 1200 5281
subst 2896 63 1958 9021 9024
row 9026 8048 2895 9027
kc 1197 5281
subst 2901 2569 2252 8830 9026
row 9029 8048 2900 9030
kc 1200 5284
subst 2901 2252 2014 8813 9029
row 9032 8048 2905 9033
kc 1197 5284
row 9035 8048 2909 2911
kc 1200 5286
subst 2915 64 2014 9032 9035
row 9037 8048 2914 9038
kc 1197 5286
subst 2920 2464 2285 8745 9037
row 9040 8048 2919 9041
kc 1200 5289
subst 2920 2285 2070 8728 9040
row 9043 8048 2924 9044
kc 1197 5289
row 9046 8048 2928 2930
kc 1200 5292
subst 2934 65 2070 9043 9046
row 9048 8048 2933 9049
kc 1197 5292
subst 2939 2340 2318 8641 9048
row 9051 8048 2938 9052
kc 1200 5295
subst 2939 2318 2126 8624 9051
row 9054 8048 2943 9055
kc 1197 5295
row 9057 8048 2947 2949
kc 1200 5297
subst 2953 66 2126 9054 9057
row 9059 8048 2952 9060
kc 1197 5297
subst 2958 2127 1360 8518 9059
row 9062 8048 2957 9063
kc 1200 5300
row 9065 8048 2962 2964
kc 1197 5300
subst 2969 67 1360 9062 9065
row 9067 8048 2967 9068
kc 1200 5302
subst 2974 1724 1361 8289 9067
row 9070 8048 2973 9071
kc 1197 5302
row 9073 8048 2962 2964
kc 1200 5305
subst 2981 77 1361 9070 9073
row 9075 8048 2980 9076
kc 1197 5305
row 9078 8048 1084 1195
kc 1200 5308
spec 1083 7 9078
row 9080 8048 1083 9081
kc 1197 5308
spec 1082 2 9080
row 9083 8048 1349 9084
kc 1200 5311
spec 1348 1357 9083
row 9086 8048 1362 9087
kc 1197 5311
row 9089 8048 1084 1195
kc 1200 5314
spec 1083 7 9089
row 9091 8048 1083 9092
kc 1197 5314
spec 1082 2 9091
row 9094 8048 1349 9095
kc 1200 5316
spec 1348 1356 9094
row 9097 8048 1376 9098
kc 1197 5316
row 9100 8048 1084 1195
kc 1200 5319
spec 1083 7 9100
row 9102 8048 1083 9103
kc 1197 5319
spec 1082 2 9102
row 9105 8048 1349 9106
kc 1200 5321
spec 1348 1355 9105
row 9108 8048 1390 9109
kc 1197 5321
row 9111 8048 1084 1195
kc 1200 5324
spec 1083 7 9111
row 9113 8048 1083 9114
kc 1197 5324
spec 1082 2 9113
row 9116 8048 1349 9117
kc 1200 5327
spec 1348 1354 9116
row 9119 8048 1404 9120
kc 1197 5327
row 9122 8048 1084 1195
kc 1200 5330
spec 1083 7 9122
row 9124 8048 1083 9125
kc 1197 5330
spec 1082 2 9124
row 9127 8048 1349 9128
kc 1200 5333
spec 1348 1353 9127
row 9130 8048 1418 9131
kc 1197 5333
row 9133 8048 1084 1195
kc 1200 5335
spec 1083 7 9133
row 9135 8048 1083 9136
kc 1197 5335
spec 1082 2 9135
row 9138 8048 1349 9139
kc 1200 5338
spec 1348 91 9138
row 9141 8048 1432 9142
kc 1197 5338
row 9144 8048 1084 1195
kc 1200 5340
spec 1083 7 9144
row 9146 8048 1083 9147
kc 1197 5340
spec 1082 2 9146
row 9149 8048 1349 9150
kc 1200 5343
spec 1348 7 9149
row 9152 8048 1445 9153
kc 1197 5343
row 9155 8048 1097 1195
kc 1200 5346
spec 1096 7 9155
row 9157 8048 1096 9158
kc 1197 5346
spec 1095 2 9157
row 9160 8048 1455 9161
kc 1200 5349
row 9163 8048 1460 1462
kc 1197 5349
subst 1467 1454 14 9160 9163
row 9165 8048 1465 9166
kc 1200 5352
row 9168 8048 1094 1195
kc 1197 5352
spec 1093 7 9168
row 9170 8048 1093 9171
kc 1200 5354
spec 1092 7 9170
row 9173 8048 1480 9174
kc 1197 5354
spec 1479 2 9173
row 9176 8048 1485 9177
kc 1200 5356
subst 1491 1459 1444 9165 9176
row 9179 8048 1489 9180
kc 1197 5356
subst 1491 1444 1430 9152 9179
row 9182 8048 1495 9183
kc 1200 5359
row 9185 8048 1500 1502
kc 1197 5359
subst 1507 1484 1430 9182 9185
row 9187 8048 1505 9188
kc 1200 5361
row 9190 8048 1094 1195
kc 1197 5361
spec 1093 7 9190
row 9192 8048 1093 9193
kc 1200 5364
spec 1092 91 9192
row 9195 8048 1520 9196
kc 1197 5364
spec 1519 2 9195
row 9198 8048 1525 9199
kc 1200 5366
subst 1531 1499 1431 9187 9198
row 9201 8048 1529 9202
kc 1197 5366
subst 1531 1431 1416 9141 9201
row 9204 8048 1535 9205
kc 1200 5369
row 9207 8048 1540 1542
kc 1197 5369
subst 1547 1524 1416 9204 9207
row 9209 8048 1545 9210
kc 1200 5371
row 9212 8048 1094 1195
kc 1197 5371
spec 1093 7 9212
row 9214 8048 1093 9215
kc 1200 5374
spec 1092 1353 9214
row 9217 8048 1560 9218
kc 1197 5374
spec 1559 2 9217
row 9220 8048 1565 9221
kc 1200 5377
subst 1571 1539 1417 9209 9220
row 9223 8048 1569 9224
kc 1197 5377
subst 1571 1417 1402 9130 9223
row 9226 8048 1575 9227
kc 1200 5380
row 9229 8048 1580 1582
kc 1197 5380
subst 1587 1564 1402 9226 9229
row 9231 8048 1585 9232
kc 1200 5382
row 9234 8048 1094 1195
kc 1197 5382
spec 1093 7 9234
row 9236 8048 1093 9237
kc 1200 5385
spec 1092 1354 9236
row 9239 8048 1600 9240
kc 1197 5385
spec 1599 2 9239
row 9242 8048 1605 9243
kc 1200 5387
subst 1611 1579 1403 9231 9242
row 9245 8048 1609 9246
kc 1197 5387
subst 1611 1403 1388 9119 9245
row 9248 8048 1615 9249
kc 1200 5390
row 9251 8048 1620 1622
kc 1197 5390
subst 1627 1604 1388 9248 9251
row 9253 8048 1625 9254
kc 1200 5393
row 9256 8048 1094 1195
kc 1197 5393
spec 1093 7 9256
row 9258 8048 1093 9259
kc 1200 5396
spec 1092 1355 9258
row 9261 8048 1640 9262
kc 1197 5396
spec 1639 2 9261
row 9264 8048 1645 9265
kc 1200 5399
subst 1651 1619 1389 9253 9264
row 9267 8048 1649 9268
kc 1197 5399
subst 1651 1389 1374 9108 9267
row 9270 8048 1655 9271
kc 1200 5401
row 9273 8048 1660 1662
kc 1197 5401
subst 1667 1644 1374 9270 9273
row 9275 8048 1665 9276
kc 1200 5404
row 9278 8048 1094 1195
kc 1197 5404
spec 1093 7 9278
row 9280 8048 1093 9281
kc 1200 5406
spec 1092 1356 9280
row 9283 8048 1680 9284
kc 1197 5406
spec 1679 2 9283
row 9286 8048 1685 9287
kc 1200 5409
subst 1691 1659 1375 9275 9286
row 9289 8048 1689 9290
kc 1197 5409
subst 1691 1375 1358 9097 9289
row 9292 8048 1695 9293
kc 1200 5412
row 9295 8048 1700 1702
kc 1197 5412
subst 1707 1684 1358 9292 9295
row 9297 8048 1705 9298
kc 1200 5415
row 9300 8048 1094 1195
kc 1197 5415
spec 1093 7 9300
row 9302 8048 1093 9303
kc 1200 5418
spec 1092 1357 9302
row 9305 8048 1720 9306
kc 1197 5418
spec 1719 2 9305
row 9308 8048 1725 9309
kc 1200 5420
subst 1731 1699 1359 9297 9308
row 9311 8048 1729 9312
kc 1197 5420
subst 1731 1359 1361 9086 9311
row 9314 8048 1735 9315
kc 1200 5422
row 9317 8048 1094 1195
kc 1197 5422
spec 1093 7 9317
row 9319 8048 1093 9320
kc 1200 5425
spec 1092 7 9319
row 9322 8048 1480 9323
kc 1197 5425
spec 1479 1356 9322
row 9325 8048 7404 9326
kc 1200 5427
row 9328 8048 1094 1195
kc 1197 5427
spec 1093 7 9328
row 9330 8048 1093 9331
kc 1200 5430
spec 1092 7 9330
row 9333 8048 1480 9334
kc 1197 5430
spec 1479 1354 9333
row 9336 8048 7417 9337
kc 1200 5432
row 9339 8048 1094 1195
kc 1197 5432
spec 1093 7 9339
row 9341 8048 1093 9342
kc 1200 5435
spec 1092 7 9341
row 9344 8048 1480 9345
kc 1197 5435
spec 1479 91 9344
row 9347 8048 7430 9348
kc 1200 5437
row 9350 8048 1060 1195
kc 1197 5437
spec 1059 7 9350
row 9352 8048 1059 9353
kc 1200 5440
row 9355 8048 1745 1747
kc 1197 5440
subst 1753 1058 7 9352 9355
row 9357 8048 1750 9358
kc 1200 5443
row 9360 8048 1060 1195
kc 1197 5443
spec 1059 7 9360
row 9362 8048 1059 9363
kc 1200 5446
row 9365 8048 1763 1765
kc 1197 5446
subst 1771 1058 7 9362 9365
row 9367 8048 1768 9368
kc 1200 5448
subst 1776 1744 91 9357 9367
row 9370 8048 1775 9371
kc 1197 5448
row 9373 8048 1048 1195
kc 1200 5451
spec 1047 2 9373
row 9375 8048 7463 9376
kc 1197 5451
spec 7462 7 9375
row 9378 8048 7462 9379
kc 1200 5453
spec 7461 7 9378
row 9381 8048 7471 9382
kc 1197 5453
subst 7477 1762 91 9370 9381
row 9384 8048 7475 9385
kc 1200 5456
row 9387 8048 7482 7484
kc 1197 5456
subst 7489 7470 91 9384 9387
row 9389 8048 7487 9390
kc 1200 5459
row 9392 8048 1060 1195
kc 1197 5459
spec 1059 7 9392
row 9394 8048 1059 9395
kc 1200 5462
row 9397 8048 1745 1747
kc 1197 5462
subst 1753 1058 7 9394 9397
row 9399 8048 1750 9400
kc 1200 5465
row 9402 8048 1060 1195
kc 1197 5465
spec 1059 7 9402
row 9404 8048 1059 9405
kc 1200 5467
row 9407 8048 1763 1765
kc 1197 5467
subst 1771 1058 7 9404 9407
row 9409 8048 1768 9410
kc 1200 5469
subst 1776 1744 91 9399 9409
row 9412 8048 1775 9413
kc 1197 5469
row 9415 8048 1048 1195
kc 1200 5472
spec 1047 2 9415
row 9417 8048 7463 9418
kc 1197 5472
spec 7462 7 9417
row 9420 8048 7462 9421
kc 1200 5474
spec 7461 7 9420
row 9423 8048 7471 9424
kc 1197 5474
subst 7477 1762 91 9412 9423
row 9426 8048 7475 9427
kc 1200 5477
row 9429 8048 7531 7533
kc 1197 5477
subst 7539 7470 91 9426 9429
row 9431 8048 7536 9432
kc 1200 5479
subst 7544 7481 7429 9389 9431
row 9434 8048 7543 9435
kc 1197 5479
row 9437 8048 1042 1195
kc 1200 5482
spec 1041 2 9437
row 9439 8048 1786 9440
kc 1197 5482
spec 1785 2 9439
row 9442 8048 1793 9443
kc 1200 5484
spec 1792 91 9442
row 9445 8048 7557 9446
kc 1197 5484
subst 7563 7530 7429 9434 9445
row 9448 8048 7561 9449
kc 1200 5487
subst 7563 7429 1354 9347 9448
row 9451 8048 7567 9452
kc 1197 5487
row 9454 8048 7572 7574
kc 1200 5490
subst 7579 7556 1354 9451 9454
row 9456 8048 7577 9457
kc 1197 5490
row 9459 8048 1060 1195
kc 1200 5493
spec 1059 7 9459
row 9461 8048 1059 9462
kc 1197 5493
row 9464 8048 1745 1747
kc 1200 5495
subst 1753 1058 7 9461 9464
row 9466 8048 1750 9467
kc 1197 5495
row 9469 8048 1060 1195
kc 1200 5497
spec 1059 7 9469
row 9471 8048 1059 9472
kc 1197 5497
row 9474 8048 1763 1765
kc 1200 5500
subst 1771 1058 7 9471 9474
row 9476 8048 1768 9477
kc 1197 5500
subst 1776 1744 91 9466 9476
row 9479 8048 1775 9480
kc 1200 5502
row 9482 8048 1048 1195
kc 1197 5502
spec 1047 2 9482
row 9484 8048 7463 9485
kc 1200 5505
spec 7462 7 9484
row 9487 8048 7462 9488
kc 1197 5505
spec 7461 7 9487
row 9490 8048 7471 9491
kc 1200 5507
subst 7477 1762 91 9479 9490
row 9493 8048 7475 9494
kc 1197 5507
row 9496 8048 7621 7623
kc 1200 5510
subst 7629 7470 91 9493 9496
row 9498 8048 7626 9499
kc 1197 5510
subst 7634 7571 7416 9456 9498
row 9501 8048 7633 9502
kc 1200 5512
row 9504 8048 1042 1195
kc 1197 5512
spec 1041 2 9504
row 9506 8048 1786 9507
kc 1200 5514
spec 1785 1790 9506
row 9509 8048 1849 9510
kc 1197 5514
spec 1848 91 9509
row 9512 8048 7647 9513
kc 1200 5517
subst 7653 7620 7416 9501 9512
row 9515 8048 7651 9516
kc 1197 5517
subst 7653 7416 1356 9336 9515
row 9518 8048 7657 9519
kc 1200 5519
row 9521 8048 7662 7664
kc 1197 5519
subst 7669 7646 1356 9518 9521
row 9523 8048 7667 9524
kc 1200 5522
row 9526 8048 1060 1195
kc 1197 5522
spec 1059 7 9526
row 9528 8048 1059 9529
kc 1200 5524
row 9531 8048 1745 1747
kc 1197 5524
subst 1753 1058 7 9528 9531
row 9533 8048 1750 9534
kc 1200 5527
row 9536 8048 1060 1195
kc 1197 5527
spec 1059 7 9536
row 9538 8048 1059 9539
kc 1200 5529
row 9541 8048 1763 1765
kc 1197 5529
subst 1771 1058 7 9538 9541
row 9543 8048 1768 9544
kc 1200 5532
subst 1776 1744 91 9533 9543
row 9546 8048 1775 9547
kc 1197 5532
row 9549 8048 1048 1195
kc 1200 5535
spec 1047 2 9549
row 9551 8048 7463 9552
kc 1197 5535
spec 7462 7 9551
row 9554 8048 7462 9555
kc 1200 5538
spec 7461 7 9554
row 9557 8048 7471 9558
kc 1197 5538
subst 7477 1762 91 9546 9557
row 9560 8048 7475 9561
kc 1200 5540
row 9563 8048 7711 7713
kc 1197 5540
subst 7719 7470 91 9560 9563
row 9565 8048 7716 9566
kc 1200 5543
subst 7724 7661 7403 9523 9565
row 9568 8048 7723 9569
kc 1197 5543
row 9571 8048 1042 1195
kc 1200 5546
spec 1041 2 9571
row 9573 8048 1786 9574
kc 1197 5546
spec 1785 1846 9573
row 9576 8048 1905 9577
kc 1200 5549
spec 1904 91 9576
row 9579 8048 7737 9580
kc 1197 5549
subst 7743 7710 7403 9568 9579
row 9582 8048 7741 9583
kc 1200 5551
subst 7743 7403 1360 9325 9582
row 9585 8048 7747 9586
kc 1197 5551
row 9588 8048 1060 1195
kc 1200 5554
spec 1059 7 9588
row 9590 8048 1059 9591
kc 1197 5554
row 9593 8048 1745 1747
kc 1200 5557
subst 1753 1058 7 9590 9593
row 9595 8048 1750 9596
kc 1197 5557
row 9598 8048 1060 1195
kc 1200 5560
spec 1059 7 9598
row 9600 8048 1059 9601
kc 1197 5560
row 9603 8048 1763 1765
kc 1200 5562
subst 1771 1058 7 9600 9603
row 9605 8048 1768 9606
kc 1197 5562
subst 1776 1744 91 9595 9605
row 9608 8048 1775 9609
kc 1200 5565
row 9611 8048 1042 1195
kc 1197 5565
spec 1041 2 9611
row 9613 8048 1786 9614
kc 1200 5568
spec 1785 2 9613
row 9616 8048 1793 9617
kc 1197 5568
spec 1792 7 9616
row 9619 8048 1792 9620
kc 1200 5571
subst 1802 1762 91 9608 9619
row 9622 8048 1800 9623
kc 1197 5571
row 9625 8048 2797 2799
kc 1200 5573
row 9627 8048 2803 2805
kc 1197 5573
subst 2809 2796 2 9625 9627
row 9629 8048 2808 9630
kc 1200 5576
row 9632 8048 2813 2815
kc 1197 5576
subst 2819 2802 3 9629 9632
row 9634 8048 2818 9635
kc 1200 5579
row 9637 8048 2823 2825
kc 1197 5579
subst 2829 1790 3 9634 9637
row 9639 8048 2828 9640
kc 1200 5582
row 9642 8048 7805 7807
kc 1197 5582
subst 7811 3 1790 9639 9642
row 9644 8048 7810 9645
kc 1200 5584
subst 7816 1791 91 9622 9644
row 9647 8048 7815 9648
kc 1197 5584
row 9650 8048 7821 7823
kc 1200 5587
subst 7828 83 91 9647 9650
row 9652 8048 7826 9653
kc 1197 5587
row 9655 8048 1094 1195
kc 1200 5590
spec 1093 2 9655
row 9657 8048 2147 9658
kc 1197 5590
spec 2146 2 9657
row 9660 8048 2154 9661
kc 1200 5593
spec 2153 2 9660
row 9663 8048 2159 9664
kc 1197 5593
row 9666 8048 2164 2166
kc 1200 5595
subst 2170 2158 1846 9663 9666
row 9668 8048 2169 9669
kc 1197 5595
row 9671 8048 1094 1195
kc 1200 5598
spec 1093 2 9671
row 9673 8048 2147 9674
kc 1197 5598
spec 2146 1790 9673
row 9676 8048 2182 9677
kc 1200 5601
spec 2181 2 9676
row 9679 8048 2187 9680
kc 1197 5601
subst 2192 2163 1902 9668 9679
row 9682 8048 2191 9683
kc 1200 5603
row 9685 8048 2711 2713
kc 1197 5603
row 9687 8048 2717 2719
kc 1200 5606
subst 2724 2710 1846 9685 9687
row 9689 8048 2723 9690
kc 1197 5606
row 9692 8048 2728 2730
kc 1200 5609
subst 2192 2716 2722 9689 9692
row 9694 8048 2733 9695
kc 1197 5609
row 9697 8048 2737 2739
kc 1200 5612
subst 2743 2186 2722 9694 9697
row 9699 8048 2742 9700
kc 1197 5612
row 9702 8048 1094 1195
kc 1200 5615
spec 1093 2 9702
row 9704 8048 2147 9705
kc 1197 5615
spec 2146 2 9704
row 9707 8048 2154 9708
kc 1200 5618
spec 2153 2 9707
row 9710 8048 2159 9711
kc 1197 5618
row 9713 8048 2759 2761
kc 1200 5621
row 9715 8048 2765 2767
kc 1197 5621
subst 2772 2758 1790 9713 9715
row 9717 8048 2771 9718
kc 1200 5624
row 9720 8048 2776 2778
kc 1197 5624
subst 2782 2764 2770 9717 9720
row 9722 8048 2781 9723
kc 1200 5627
row 9725 8048 2786 2788
kc 1197 5627
subst 2792 2158 2770 9722 9725
row 9727 8048 2791 9728
kc 1200 5630
row 9730 8048 2797 2799
kc 1197 5630
row 9732 8048 2803 2805
kc 1200 5633
subst 2809 2796 2 9730 9732
row 9734 8048 2808 9735
kc 1197 5633
row 9737 8048 2813 2815
kc 1200 5636
subst 2819 2802 3 9734 9737
row 9739 8048 2818 9740
kc 1197 5636
row 9742 8048 2823 2825
kc 1200 5640
subst 2829 1790 3 9739 9742
row 9744 8048 2828 9745
kc 1197 5640
row 9747 8048 2833 2835
kc 1200 5643
subst 2839 3 1790 9744 9747
row 9749 8048 2838 9750
kc 1197 5643
subst 2844 2770 2158 9727 9749
row 9752 8048 2843 9753
kc 1200 5646
subst 2844 2158 1846 9710 9752
row 9755 8048 2848 9756
kc 1197 5646
row 9758 8048 2852 2854
kc 1200 5649
subst 2858 4 1846 9755 9758
row 9760 8048 2857 9761
kc 1197 5649
subst 2863 2722 2186 9699 9760
row 9763 8048 2862 9764
kc 1200 5652
subst 2863 2186 1902 9682 9763
row 9766 8048 2867 9767
kc 1197 5652
row 9769 8048 7946 7948
kc 1200 5655
subst 7953 5 1902 9766 9769
row 9771 8048 7951 9772
kc 1197 5655
subst 7958 7820 7736 9652 9771
row 9774 8048 7957 9775
kc 1200 5659
subst 7958 7736 1360 9585 9774
row 9777 8048 7962 9778
kc 1197 5659
row 9780 8048 7966 7968
kc 1200 5662
subst 7973 5891 1360 9777 9780
row 9782 8048 7971 9783
kc 1197 5662
subst 7978 1724 1361 9314 9782
row 9785 8048 7977 9786
kc 1200 5702
subst 7978 1361 77 9075 9785
row 9788 8048 7982 9789
kc 1197 5702
row 9791 8048 86 1195
kc 1200 5739
row 9793 8048 7805 7807
kc 1197 5739
= 85 83
= 7 9
subst 9797 83 85 9791 9793
row 9795 8048 9796 9798
kc 1200 5771
* 5 85
+ 9801 2
= 9802 9802
refl 9802
law 9804
row 9800 8048 9803 9805
kc 1197 5771
= 9802 5892
+ 28 2
* 28 9809
* 5 9810
+ 9811 2
= 9812 5779
subst 9813 85 83 9795 9800
row 9807 8048 9808 9814
kc 1200 5795
= 9802 77
= 9812 7
subst 9818 5892 77 9788 9807
row 9816 8048 9817 9819
kc 1197 5795
row 9821 8048 1084 1195
kc 1200 5797
+ 137 811
+ 8 961
= 9824 9825
all 9826
all 9827
spec 1083 8 9821
row 9823 8048 9828 9829
kc 1197 5797
+ 28 14
+ 2 568
= 9832 9833
all 9834
spec 9827 2 9823
row 9831 8048 9835 9836
kc 1200 5800
* 8 8
+ 9839 9839
+ 9839 9840
+ 9839 9841
+ 8 9842
+ 8 9843
+ 8 9844
+ 2 9845
+ 8 9846
+ 8 9845
+ 2 9848
= 9847 9849
spec 9834 9845 9831
row 9838 8048 9850 9851
kc 1197 5800
row 9853 8048 1084 1195
kc 1200 5804
spec 1083 8 9853
row 9855 8048 9828 9856
kc 1197 5804
spec 9827 2 9855
row 9858 8048 9835 9859
kc 1200 5807
+ 2 9844
+ 8 9862
= 9863 9846
spec 9834 9844 9858
row 9861 8048 9864 9865
kc 1197 5807
row 9867 8048 1084 1195
kc 1200 5826
spec 1083 8 9867
row 9869 8048 9828 9870
kc 1197 5826
spec 9827 2 9869
row 9872 8048 9835 9873
kc 1200 5828
+ 2 9843
+ 8 9876
= 9877 9862
spec 9834 9843 9872
row 9875 8048 9878 9879
kc 1197 5828
row 9881 8048 1084 1195
kc 1200 5855
spec 1083 8 9881
row 9883 8048 9828 9884
kc 1197 5855
spec 9827 2 9883
row 9886 8048 9835 9887
kc 1200 5879
+ 2 9842
+ 8 9890
= 9891 9876
spec 9834 9842 9886
row 9889 8048 9892 9893
kc 1197 5879
row 9895 8048 1084 1195
kc 1200 5890
* 137 137
+ 9898 811
+ 9898 7
+ 8 9900
= 9899 9901
all 9902
all 9903
spec 1083 9839 9895
row 9897 8048 9904 9905
kc 1197 5890
* 28 28
+ 9908 14
+ 9908 7
+ 2 9910
= 9909 9911
all 9912
spec 9903 2 9897
row 9907 8048 9913 9914
kc 1200 5900
+ 2 9841
+ 9839 9917
= 9918 9890
spec 9912 9841 9907
row 9916 8048 9919 9920
kc 1197 5900
row 9922 8048 1084 1195
kc 1200 5903
spec 1083 9839 9922
row 9924 8048 9904 9925
kc 1197 5903
spec 9903 2 9924
row 9927 8048 9913 9928
kc 1200 5906
+ 2 9840
+ 9839 9931
= 9932 9917
spec 9912 9840 9927
row 9930 8048 9933 9934
kc 1197 5906
row 9936 8048 1084 1195
kc 1200 5912
spec 1083 9839 9936
row 9938 8048 9904 9939
kc 1197 5912
spec 9903 2 9938
row 9941 8048 9913 9942
kc 1200 5914
+ 2 9839
+ 9839 9945
= 9946 9931
spec 9912 9839 9941
row 9944 8048 9947 9948
kc 1197 5914
row 9950 8048 1097 1195
kc 1200 5917
+ 7 9908
= 9910 9953
all 9954
spec 1096 9839 9950
row 9952 8048 9955 9956
kc 1197 5917
+ 9839 2
= 9959 9945
spec 9954 2 9952
row 9958 8048 9960 9961
kc 1200 5920
+ 9839 9959
= 9964 9964
refl 9964
law 9966
row 9963 8048 9965 9967
kc 1197 5920
= 9964 9946
+ 9908 2
+ 9908 9971
= 9972 9910
subst 9973 9959 9945 9958 9963
row 9969 8048 9970 9974
kc 1200 5923
row 9976 8048 1094 1195
kc 1197 5923
+ 9898 8
+ 9979 7
= 9980 9899
all 9981
all 9982
spec 1093 9839 9976
row 9978 8048 9983 9984
kc 1200 5925
+ 9908 9908
+ 9987 7
+ 9908 9910
= 9988 9989
all 9990
spec 9982 9839 9978
row 9986 8048 9991 9992
kc 1197 5925
+ 9840 2
= 9995 9964
spec 9990 2 9986
row 9994 8048 9996 9997
kc 1200 5928
= 9995 9946
+ 9987 2
= 10001 7
subst 10002 9964 9946 9969 9994
row 9999 8048 10000 10003
kc 1197 5928
= 9995 9931
subst 10002 9946 9931 9944 9999
row 10005 8048 10006 10007
kc 1200 5930
+ 9839 9995
= 10010 10010
refl 10010
law 10012
row 10009 8048 10011 10013
kc 1197 5930
= 10010 9932
+ 9908 10001
= 10017 9910
subst 10018 9995 9931 10005 10009
row 10015 8048 10016 10019
kc 1200 5933
row 10021 8048 1094 1195
kc 1197 5933
spec 1093 9839 10021
row 10023 8048 9983 10024
kc 1200 5936
+ 9908 9987
+ 10027 7
+ 9908 9988
= 10028 10029
all 10030
spec 9982 9840 10023
row 10026 8048 10031 10032
kc 1197 5936
+ 9841 2
= 10035 10010
spec 10030 2 10026
row 10034 8048 10036 10037
kc 1200 5939
= 10035 9932
+ 10027 2
= 10041 7
subst 10042 10010 9932 10015 10034
row 10039 8048 10040 10043
kc 1197 5939
= 10035 9917
subst 10042 9932 9917 9930 10039
row 10045 8048 10046 10047
kc 1200 5942
+ 9839 10035
= 10050 10050
refl 10050
law 10052
row 10049 8048 10051 10053
kc 1197 5942
= 10050 9918
+ 9908 10041
= 10057 9910
subst 10058 10035 9917 10045 10049
row 10055 8048 10056 10059
kc 1200 5944
row 10061 8048 1094 1195
kc 1197 5944
spec 1093 9839 10061
row 10063 8048 9983 10064
kc 1200 5946
+ 9908 10027
+ 10067 7
+ 9908 10028
= 10068 10069
all 10070
spec 9982 9841 10063
row 10066 8048 10071 10072
kc 1197 5946
+ 9842 2
= 10075 10050
spec 10070 2 10066
row 10074 8048 10076 10077
kc 1200 5949
= 10075 9918
+ 10067 2
= 10081 7
subst 10082 10050 9918 10055 10074
row 10079 8048 10080 10083
kc 1197 5949
= 10075 9890
subst 10082 9918 9890 9916 10079
row 10085 8048 10086 10087
kc 1200 5951
+ 8 10075
= 10090 10090
refl 10090
law 10092
row 10089 8048 10091 10093
kc 1197 5951
= 10090 9891
+ 28 10081
= 10097 568
subst 10098 10075 9890 10085 10089
row 10095 8048 10096 10099
kc 1200 5954
row 10101 8048 1094 1195
kc 1197 5954
= 956 9824
all 10104
all 10105
spec 1093 8 10101
row 10103 8048 10106 10107
kc 1200 5956
+ 28 10067
+ 10110 7
+ 28 10068
= 10111 10112
all 10113
spec 10105 9842 10103
row 10109 8048 10114 10115
kc 1197 5956
+ 9843 2
= 10118 10090
spec 10113 2 10109
row 10117 8048 10119 10120
kc 1200 5959
= 10118 9891
+ 10110 2
= 10124 7
subst 10125 10090 9891 10095 10117
row 10122 8048 10123 10126
kc 1197 5959
= 10118 9876
subst 10125 9891 9876 9889 10122
row 10128 8048 10129 10130
kc 1200 5961
+ 8 10118
= 10133 10133
refl 10133
law 10135
row 10132 8048 10134 10136
kc 1197 5961
= 10133 9877
+ 28 10124
= 10140 568
subst 10141 10118 9876 10128 10132
row 10138 8048 10139 10142
kc 1200 5964
row 10144 8048 1094 1195
kc 1197 5964
spec 1093 8 10144
row 10146 8048 10106 10147
kc 1200 5967
+ 28 10110
+ 10150 7
+ 28 10111
= 10151 10152
all 10153
spec 10105 9843 10146
row 10149 8048 10154 10155
kc 1197 5967
+ 9844 2
= 10158 10133
spec 10153 2 10149
row 10157 8048 10159 10160
kc 1200 5970
= 10158 9877
+ 10150 2
= 10164 7
subst 10165 10133 9877 10138 10157
row 10162 8048 10163 10166
kc 1197 5970
= 10158 9862
subst 10165 9877 9862 9875 10162
row 10168 8048 10169 10170
kc 1200 5972
+ 8 10158
= 10173 10173
refl 10173
law 10175
row 10172 8048 10174 10176
kc 1197 5972
= 10173 9863
+ 28 10164
= 10180 568
subst 10181 10158 9862 10168 10172
row 10178 8048 10179 10182
kc 1200 5974
row 10184 8048 1094 1195
kc 1197 5974
spec 1093 8 10184
row 10186 8048 10106 10187
kc 1200 5977
+ 28 10150
+ 10190 7
+ 28 10151
= 10191 10192
all 10193
spec 10105 9844 10186
row 10189 8048 10194 10195
kc 1197 5977
+ 9845 2
= 10198 10173
spec 10193 2 10189
row 10197 8048 10199 10200
kc 1200 5979
= 10198 9863
+ 10190 2
= 10204 7
subst 10205 10173 9863 10178 10197
row 10202 8048 10203 10206
kc 1197 5979
= 10198 9846
subst 10205 9863 9846 9861 10202
row 10208 8048 10209 10210
kc 1200 5982
+ 8 10198
= 10213 10213
refl 10213
law 10215
row 10212 8048 10214 10216
kc 1197 5982
= 10213 9847
+ 28 10204
= 10220 568
subst 10221 10198 9846 10208 10212
row 10218 8048 10219 10222
kc 1200 5984
row 10224 8048 1094 1195
kc 1197 5984
spec 1093 8 10224
row 10226 8048 10106 10227
kc 1200 5987
+ 28 10190
+ 10230 7
+ 28 10191
= 10231 10232
all 10233
spec 10105 9845 10226
row 10229 8048 10234 10235
kc 1197 5987
+ 9848 2
= 10238 10213
spec 10233 2 10229
row 10237 8048 10239 10240
kc 1200 5989
= 10238 9847
+ 10230 2
= 10244 7
subst 10245 10213 9847 10218 10237
row 10242 8048 10243 10246
kc 1197 5989
= 10238 9849
subst 10245 9847 9849 9838 10242
row 10248 8048 10249 10250
kc 1200 5991
row 10252 8048 1084 1195
kc 1197 5991
spec 1083 9839 10252
row 10254 8048 9904 10255
kc 1200 5994
+ 9908 568
+ 28 9910
= 10258 10259
all 10260
spec 9903 8 10254
row 10257 8048 10261 10262
kc 1197 5994
+ 8 9841
+ 9839 10265
= 10266 9843
spec 10260 9841 10257
row 10264 8048 10267 10268
kc 1200 5996
+ 8 10266
= 10271 10271
refl 10271
law 10273
row 10270 8048 10272 10274
kc 1197 5996
= 10271 9844
+ 28 10027
+ 9908 10278
+ 28 10279
= 10280 568
subst 10281 10266 9843 10264 10270
row 10276 8048 10277 10282
kc 1200 5999
row 10284 8048 1084 1195
kc 1197 5999
spec 1083 9839 10284
row 10286 8048 9904 10287
kc 1200 6001
spec 9903 8 10286
row 10289 8048 10261 10290
kc 1197 6001
+ 8 10265
+ 9839 10293
= 10294 10271
spec 10260 10265 10289
row 10292 8048 10295 10296
kc 1200 6004
= 10294 9844
+ 28 10278
+ 9908 10300
= 10301 7
subst 10302 10271 9844 10276 10292
row 10298 8048 10299 10303
kc 1197 6004
+ 8 10294
= 10306 10306
refl 10306
law 10308
row 10305 8048 10307 10309
kc 1200 6006
= 10306 9845
+ 28 10301
= 10313 568
subst 10314 10294 9844 10298 10305
row 10311 8048 10312 10315
kc 1197 6006
row 10317 8048 1084 1195
kc 1200 6009
spec 1083 9839 10317
row 10319 8048 9904 10320
kc 1197 6009
spec 9903 8 10319
row 10322 8048 10261 10323
kc 1200 6012
+ 8 10293
+ 9839 10326
= 10327 10306
spec 10260 10293 10322
row 10325 8048 10328 10329
kc 1197 6012
= 10327 9845
+ 28 10300
+ 9908 10333
= 10334 7
subst 10335 10306 9845 10311 10325
row 10331 8048 10332 10336
kc 1200 6015
+ 8 10327
= 10339 10339
refl 10339
law 10341
row 10338 8048 10340 10342
kc 1197 6015
= 10339 9848
+ 28 10334
= 10346 568
subst 10347 10327 9845 10331 10338
row 10344 8048 10345 10348
kc 1200 6017
row 10350 8048 1094 1195
kc 1197 6017
spec 1093 8 10350
row 10352 8048 10106 10353
kc 1200 6020
+ 28 9908
+ 10356 7
= 10357 10259
all 10358
spec 10105 9839 10352
row 10355 8048 10359 10360
kc 1197 6020
+ 8 9839
+ 10363 10326
= 10364 10339
spec 10358 10326 10355
row 10362 8048 10365 10366
kc 1200 6023
= 10364 9848
+ 10356 10333
= 10370 7
subst 10371 10339 9848 10344 10362
row 10368 8048 10369 10372
kc 1197 6023
row 10374 8048 1084 1195
kc 1200 6026
spec 1083 9839 10374
row 10376 8048 9904 10377
kc 1197 6026
spec 9903 8 10376
row 10379 8048 10261 10380
kc 1200 6028
+ 8 9840
+ 9839 10383
= 10384 10265
spec 10260 9840 10379
row 10382 8048 10385 10386
kc 1197 6028
+ 8 10384
= 10389 10389
refl 10389
law 10391
row 10388 8048 10390 10392
kc 1200 6033
= 10389 10293
+ 28 9987
+ 9908 10396
+ 28 10397
= 10398 568
subst 10399 10384 10265 10382 10388
row 10394 8048 10395 10400
kc 1197 6033
row 10402 8048 1084 1195
kc 1200 6035
spec 1083 9839 10402
row 10404 8048 9904 10405
kc 1197 6035
spec 9903 8 10404
row 10407 8048 10261 10408
kc 1200 6038
+ 8 10383
+ 9839 10411
= 10412 10389
spec 10260 10383 10407
row 10410 8048 10413 10414
kc 1197 6038
= 10412 10293
+ 28 10396
+ 9908 10418
= 10419 7
subst 10420 10389 10293 10394 10410
row 10416 8048 10417 10421
kc 1200 6041
+ 8 10412
= 10424 10424
refl 10424
law 10426
row 10423 8048 10425 10427
kc 1197 6041
= 10424 10326
+ 28 10419
= 10431 568
subst 10432 10412 10293 10416 10423
row 10429 8048 10430 10433
kc 1200 6046
row 10435 8048 1094 1195
kc 1197 6046
spec 1093 8 10435
row 10437 8048 10106 10438
kc 1200 6048
spec 10105 9839 10437
row 10440 8048 10359 10441
kc 1197 6048
+ 10363 10411
= 10444 10424
spec 10358 10411 10440
row 10443 8048 10445 10446
kc 1200 6050
= 10444 10326
+ 10356 10418
= 10450 7
subst 10451 10424 10326 10429 10443
row 10448 8048 10449 10452
kc 1197 6050
row 10454 8048 1084 1195
kc 1200 6053
spec 1083 9839 10454
row 10456 8048 9904 10457
kc 1197 6053
spec 9903 8 10456
row 10459 8048 10261 10460
kc 1200 6055
+ 9839 10363
= 10463 10383
spec 10260 9839 10459
row 10462 8048 10464 10465
kc 1197 6055
+ 8 10463
= 10468 10468
refl 10468
law 10470
row 10467 8048 10469 10471
kc 1200 6058
= 10468 10411
+ 9908 10356
+ 28 10475
= 10476 568
subst 10477 10463 10383 10462 10467
row 10473 8048 10474 10478
kc 1197 6058
row 10480 8048 1094 1195
kc 1200 6060
spec 1093 8 10480
row 10482 8048 10106 10483
kc 1197 6060
spec 10105 9839 10482
row 10485 8048 10359 10486
kc 1200 6063
+ 10363 10363
= 10489 10468
spec 10358 10363 10485
row 10488 8048 10490 10491
kc 1197 6063
= 10489 10411
+ 10356 10356
= 10495 7
subst 10496 10468 10411 10473 10488
row 10493 8048 10494 10497
kc 1200 6069
row 10499 8048 1060 1195
kc 1197 6069
* 2 9839
= 10502 9839
spec 1059 9839 10499
row 10501 8048 10503 10504
kc 1200 6074
+ 8 10502
= 10507 10507
refl 10507
law 10509
row 10506 8048 10508 10510
kc 1197 6074
= 10507 10363
* 2 9908
+ 28 10514
= 10515 568
subst 10516 10502 9839 10501 10506
row 10512 8048 10513 10517
kc 1200 6076
row 10519 8048 1060 1195
kc 1197 6076
= 1751 8
spec 1059 8 10519
row 10521 8048 10522 10523
kc 1200 6078
+ 1751 10502
= 10526 10526
refl 10526
law 10528
row 10525 8048 10527 10529
kc 1197 6078
= 10526 10507
* 2 28
+ 10533 10514
+ 7 10514
= 10534 10535
subst 10536 1751 8 10521 10525
row 10531 8048 10532 10537
kc 1200 6081
= 10526 10363
= 10534 7
subst 10541 10507 10363 10512 10531
row 10539 8048 10540 10542
kc 1197 6081
row 10544 8048 1048 1195
kc 1200 6083
spec 1047 2 10544
row 10546 8048 7463 10547
kc 1197 6083
* 2 568
+ 10533 1058
= 10550 10551
all 10552
spec 7462 8 10546
row 10549 8048 10553 10554
kc 1200 6086
* 2 10363
= 10557 10526
spec 10552 9839 10549
row 10556 8048 10558 10559
kc 1197 6086
= 10557 10363
* 2 10356
= 10563 7
subst 10564 10526 10363 10539 10556
row 10561 8048 10562 10565
kc 1200 6088
+ 10363 10557
= 10568 10568
refl 10568
law 10570
row 10567 8048 10569 10571
kc 1197 6088
= 10568 10489
+ 10356 10563
= 10575 10357
subst 10576 10557 10363 10561 10567
row 10573 8048 10574 10577
kc 1200 6091
row 10579 8048 1060 1195
kc 1197 6091
spec 1059 9839 10579
row 10581 8048 10503 10582
kc 1200 6096
row 10584 8048 10508 10510
kc 1197 6096
subst 10516 10502 9839 10581 10584
row 10586 8048 10513 10587
kc 1200 6102
row 10589 8048 1060 1195
kc 1197 6102
spec 1059 8 10589
row 10591 8048 10522 10592
kc 1200 6107
row 10594 8048 10527 10529
kc 1197 6107
subst 10536 1751 8 10591 10594
row 10596 8048 10532 10597
kc 1200 6111
subst 10541 10507 10363 10586 10596
row 10599 8048 10540 10600
kc 1197 6111
row 10602 8048 1048 1195
kc 1200 6114
spec 1047 2 10602
row 10604 8048 7463 10605
kc 1197 6114
spec 7462 8 10604
row 10607 8048 10553 10608
kc 1200 6117
spec 10552 9839 10607
row 10610 8048 10558 10611
kc 1197 6117
subst 10564 10526 10363 10599 10610
row 10613 8048 10562 10614
kc 1200 6120
+ 10557 10557
= 10617 10617
refl 10617
law 10619
row 10616 8048 10618 10620
kc 1197 6120
= 10617 10568
+ 10563 10563
+ 7 10563
= 10624 10625
subst 10626 10557 10363 10613 10616
row 10622 8048 10623 10627
kc 1200 6123
= 10617 10489
= 10624 7
subst 10631 10568 10489 10573 10622
row 10629 8048 10630 10632
kc 1197 6123
row 10634 8048 1042 1195
kc 1200 6125
spec 1041 2 10634
row 10636 8048 1786 10637
kc 1197 6125
spec 1785 2 10636
row 10639 8048 1793 10640
kc 1200 6127
* 1790 10363
= 10643 10617
spec 1792 10363 10639
row 10642 8048 10644 10645
kc 1197 6127
= 10643 10489
* 1790 10356
= 10649 7
subst 10650 10617 10489 10629 10642
row 10647 8048 10648 10651
kc 1200 6130
= 10643 10411
subst 10650 10489 10411 10493 10647
row 10653 8048 10654 10655
kc 1197 6130
+ 10363 10643
= 10658 10658
refl 10658
law 10660
row 10657 8048 10659 10661
kc 1200 6132
= 10658 10444
+ 10356 10649
= 10665 10357
subst 10666 10643 10411 10653 10657
row 10663 8048 10664 10667
kc 1197 6132
row 10669 8048 1060 1195
kc 1200 6135
spec 1059 9839 10669
row 10671 8048 10503 10672
kc 1197 6135
row 10674 8048 10508 10510
kc 1200 6138
subst 10516 10502 9839 10671 10674
row 10676 8048 10513 10677
kc 1197 6138
row 10679 8048 1060 1195
kc 1200 6141
spec 1059 8 10679
row 10681 8048 10522 10682
kc 1197 6141
row 10684 8048 10527 10529
kc 1200 6143
subst 10536 1751 8 10681 10684
row 10686 8048 10532 10687
kc 1197 6143
subst 10541 10507 10363 10676 10686
row 10689 8048 10540 10690
kc 1200 6146
row 10692 8048 1048 1195
kc 1197 6146
spec 1047 2 10692
row 10694 8048 7463 10695
kc 1200 6149
spec 7462 8 10694
row 10697 8048 10553 10698
kc 1197 6149
spec 10552 9839 10697
row 10700 8048 10558 10701
kc 1200 6152
subst 10564 10526 10363 10689 10700
row 10703 8048 10562 10704
kc 1197 6152
+ 10557 10643
= 10707 10707
refl 10707
law 10709
row 10706 8048 10708 10710
kc 1200 6154
= 10707 10658
+ 10563 10649
+ 7 10649
= 10714 10715
subst 10716 10557 10363 10703 10706
row 10712 8048 10713 10717
kc 1197 6154
= 10707 10444
= 10714 7
subst 10721 10658 10444 10663 10712
row 10719 8048 10720 10722
kc 1200 6157
row 10724 8048 1042 1195
kc 1197 6157
spec 1041 2 10724
row 10726 8048 1786 10727
kc 1200 6160
spec 1785 1790 10726
row 10729 8048 1849 10730
kc 1197 6160
* 1846 10363
= 10733 10707
spec 1848 10363 10729
row 10732 8048 10734 10735
kc 1200 6163
= 10733 10444
* 1846 10356
= 10739 7
subst 10740 10707 10444 10719 10732
row 10737 8048 10738 10741
kc 1197 6163
= 10733 10326
subst 10740 10444 10326 10448 10737
row 10743 8048 10744 10745
kc 1200 6165
+ 10363 10733
= 10748 10748
refl 10748
law 10750
row 10747 8048 10749 10751
kc 1197 6165
= 10748 10364
+ 10356 10739
= 10755 10357
subst 10756 10733 10326 10743 10747
row 10753 8048 10754 10757
kc 1200 6168
row 10759 8048 1060 1195
kc 1197 6168
spec 1059 9839 10759
row 10761 8048 10503 10762
kc 1200 6171
row 10764 8048 10508 10510
kc 1197 6171
subst 10516 10502 9839 10761 10764
row 10766 8048 10513 10767
kc 1200 6174
row 10769 8048 1060 1195
kc 1197 6174
spec 1059 8 10769
row 10771 8048 10522 10772
kc 1200 6176
row 10774 8048 10527 10529
kc 1197 6176
subst 10536 1751 8 10771 10774
row 10776 8048 10532 10777
kc 1200 6179
subst 10541 10507 10363 10766 10776
row 10779 8048 10540 10780
kc 1197 6179
row 10782 8048 1048 1195
kc 1200 6182
spec 1047 2 10782
row 10784 8048 7463 10785
kc 1197 6182
spec 7462 8 10784
row 10787 8048 10553 10788
kc 1200 6185
spec 10552 9839 10787
row 10790 8048 10558 10791
kc 1197 6185
subst 10564 10526 10363 10779 10790
row 10793 8048 10562 10794
kc 1200 6187
+ 10557 10733
= 10797 10797
refl 10797
law 10799
row 10796 8048 10798 10800
kc 1197 6187
= 10797 10748
+ 10563 10739
+ 7 10739
= 10804 10805
subst 10806 10557 10363 10793 10796
row 10802 8048 10803 10807
kc 1200 6190
= 10797 10364
= 10804 7
subst 10811 10748 10364 10753 10802
row 10809 8048 10810 10812
kc 1197 6190
row 10814 8048 1042 1195
kc 1200 6193
spec 1041 2 10814
row 10816 8048 1786 10817
kc 1197 6193
spec 1785 1846 10816
row 10819 8048 1905 10820
kc 1200 6196
* 1902 10363
= 10823 10797
spec 1904 10363 10819
row 10822 8048 10824 10825
kc 1197 6196
= 10823 10364
* 1902 10356
= 10829 7
subst 10830 10797 10364 10809 10822
row 10827 8048 10828 10831
kc 1200 6198
= 10823 9848
subst 10830 10364 9848 10368 10827
row 10833 8048 10834 10835
kc 1197 6198
row 10837 8048 1063 1195
kc 1200 6201
* 8 2
= 10840 8
spec 1062 8 10837
row 10839 8048 10841 10842
kc 1197 6201
+ 10840 9839
= 10845 10845
refl 10845
law 10847
row 10844 8048 10846 10848
kc 1200 6204
= 10845 10363
* 28 2
+ 10852 9908
= 10853 9953
subst 10854 10840 8 10839 10844
row 10850 8048 10851 10855
kc 1197 6204
row 10857 8048 1048 1195
kc 1200 6207
* 137 811
+ 503 505
= 10860 10861
all 10862
all 10863
spec 1047 8 10857
row 10859 8048 10864 10865
kc 1197 6207
* 28 14
+ 10852 347
= 10868 10869
all 10870
spec 10863 2 10859
row 10867 8048 10871 10872
kc 1200 6209
* 8 1242
= 10875 10845
spec 10870 8 10867
row 10874 8048 10876 10877
kc 1197 6209
= 10875 10363
* 28 3792
= 10881 7
subst 10882 10845 10363 10850 10874
row 10879 8048 10880 10883
kc 1200 6212
row 10885 8048 1097 1195
kc 1197 6212
= 568 1066
all 10888
spec 1096 8 10885
row 10887 8048 10889 10890
kc 1200 6215
= 84 1242
spec 10888 2 10887
row 10892 8048 10893 10894
kc 1197 6215
= 85 85
refl 85
law 10898
row 10896 8048 10897 10899
kc 1200 6217
= 85 10875
= 9810 347
subst 10903 84 1242 10892 10896
row 10901 8048 10902 10904
kc 1197 6217
= 85 10363
= 9810 7
subst 10908 10875 10363 10879 10901
row 10906 8048 10907 10909
kc 1200 6220
* 1902 85
= 10912 10912
refl 10912
law 10914
row 10911 8048 10913 10915
kc 1197 6220
= 10912 10823
* 1902 9810
= 10919 1903
subst 10920 85 10363 10906 10911
row 10917 8048 10918 10921
kc 1200 6222
row 10923 8048 1094 1195
kc 1197 6222
spec 1093 2 10923
row 10925 8048 2147 10926
kc 1200 6225
spec 2146 2 10925
row 10928 8048 2154 10929
kc 1197 6225
spec 2153 2 10928
row 10931 8048 2159 10932
kc 1200 6228
row 10934 8048 2164 2166
kc 1197 6228
subst 2170 2158 1846 10931 10934
row 10936 8048 2169 10937
kc 1200 6231
row 10939 8048 1094 1195
kc 1197 6231
spec 1093 2 10939
row 10941 8048 2147 10942
kc 1200 6234
spec 2146 1790 10941
row 10944 8048 2182 10945
kc 1197 6234
spec 2181 2 10944
row 10947 8048 2187 10948
kc 1200 6237
subst 2192 2163 1902 10936 10947
row 10950 8048 2191 10951
kc 1197 6237
row 10953 8048 2711 2713
kc 1200 6239
row 10955 8048 2717 2719
kc 1197 6239
subst 2724 2710 1846 10953 10955
row 10957 8048 2723 10958
kc 1200 6242
row 10960 8048 2728 2730
kc 1197 6242
subst 2192 2716 2722 10957 10960
row 10962 8048 2733 10963
kc 1200 6244
row 10965 8048 2737 2739
kc 1197 6244
subst 2743 2186 2722 10962 10965
row 10967 8048 2742 10968
kc 1200 6247
row 10970 8048 1094 1195
kc 1197 6247
spec 1093 2 10970
row 10972 8048 2147 10973
kc 1200 6250
spec 2146 2 10972
row 10975 8048 2154 10976
kc 1197 6250
spec 2153 2 10975
row 10978 8048 2159 10979
kc 1200 6253
row 10981 8048 2759 2761
kc 1197 6253
row 10983 8048 2765 2767
kc 1200 6256
subst 2772 2758 1790 10981 10983
row 10985 8048 2771 10986
kc 1197 6256
row 10988 8048 2776 2778
kc 1200 6259
subst 2782 2764 2770 10985 10988
row 10990 8048 2781 10991
kc 1197 6259
row 10993 8048 2786 2788
kc 1200 6261
subst 2792 2158 2770 10990 10993
row 10995 8048 2791 10996
kc 1197 6261
row 10998 8048 2797 2799
kc 1200 6264
row 11000 8048 2803 2805
kc 1197 6264
subst 2809 2796 2 10998 11000
row 11002 8048 2808 11003
kc 1200 6266
row 11005 8048 2813 2815
kc 1197 6266
subst 2819 2802 3 11002 11005
row 11007 8048 2818 11008
kc 1200 6269
row 11010 8048 2823 2825
kc 1197 6269
subst 2829 1790 3 11007 11010
row 11012 8048 2828 11013
kc 1200 6272
row 11015 8048 2833 2835
kc 1197 6272
subst 2839 3 1790 11012 11015
row 11017 8048 2838 11018
kc 1200 6275
subst 2844 2770 2158 10995 11017
row 11020 8048 2843 11021
kc 1197 6275
subst 2844 2158 1846 10978 11020
row 11023 8048 2848 11024
kc 1200 6278
row 11026 8048 2852 2854
kc 1197 6278
subst 2858 4 1846 11023 11026
row 11028 8048 2857 11029
kc 1200 6281
subst 2863 2722 2186 10967 11028
row 11031 8048 2862 11032
kc 1197 6281
subst 2863 2186 1902 10950 11031
row 11034 8048 2867 11035
kc 1200 6283
= 9801 9801
refl 9801
law 11039
row 11037 8048 11038 11040
kc 1197 6283
= 9801 10912
* 7 9810
= 9811 11044
subst 11045 5 1902 11034 11037
row 11042 8048 11043 11046
kc 1200 6286
= 9801 10823
= 9811 7
subst 11050 10912 10823 10917 11042
row 11048 8048 11049 11051
kc 1197 6286
= 9801 9848
subst 11050 10823 9848 10833 11048
row 11053 8048 11054 11055
kc 1200 6288
row 11057 8048 9803 9805
kc 1197 6288
= 9802 10238
= 9812 1454
subst 11061 9801 9848 11053 11057
row 11059 8048 11060 11062
kc 1200 6291
= 9802 9849
subst 9818 10238 9849 10248 11059
row 11064 8048 11065 11066
kc 1197 6291
row 11068 8048 9803 9805
kc 1200 6294
= 9849 9802
= 7 9812
subst 11072 9802 9849 11064 11068
row 11070 8048 11071 11073
kc 1197 6294
row 11075 8048 1094 1195
kc 1200 6297
spec 1093 8 11075
row 11077 8048 10106 11078
kc 1197 6297
+ 28 28
+ 11081 7
+ 28 568
= 11082 11083
all 11084
spec 10105 8 11077
row 11080 8048 11085 11086
kc 1200 6300
+ 1476 9844
= 11089 9848
spec 11084 9844 11080
row 11088 8048 11090 11091
kc 1197 6300
+ 2 11089
= 11094 11094
refl 11094
law 11096
row 11093 8048 11095 11097
kc 1200 6303
= 11094 9849
+ 11081 10150
+ 2 11101
= 11102 14
subst 11103 11089 9848 11088 11093
row 11099 8048 11100 11104
kc 1197 6303
row 11106 8048 1094 1195
kc 1200 6305
spec 1093 2 11106
row 11108 8048 2147 11109
kc 1197 6305
+ 2 11081
+ 11112 7
+ 2 11082
= 11113 11114
all 11115
spec 2146 1476 11108
row 11111 8048 11116 11117
kc 1200 6308
+ 2 1476
+ 11120 9844
= 11121 11094
spec 11115 9844 11111
row 11119 8048 11122 11123
kc 1197 6308
= 11121 9849
+ 11112 10150
= 11127 7
subst 11128 11094 9849 11099 11119
row 11125 8048 11126 11129
kc 1200 6310
row 11131 8048 1084 1195
kc 1197 6310
spec 1083 9839 11131
row 11133 8048 9904 11134
kc 1200 6313
spec 9903 8 11133
row 11136 8048 10261 11137
kc 1197 6313
spec 10260 9841 11136
row 11139 8048 10267 11140
kc 1200 6316
row 11142 8048 1084 1195
kc 1197 6316
spec 1083 9839 11142
row 11144 8048 9904 11145
kc 1200 6319
spec 9903 8 11144
row 11147 8048 10261 11148
kc 1197 6319
spec 10260 9840 11147
row 11150 8048 10385 11151
kc 1200 6322
+ 9839 10384
= 11154 11154
refl 11154
law 11156
row 11153 8048 11155 11157
kc 1197 6322
= 11154 10266
+ 9908 10397
= 11161 9910
subst 11162 10384 10265 11150 11153
row 11159 8048 11160 11163
kc 1200 6325
row 11165 8048 1094 1195
kc 1197 6325
spec 1093 9839 11165
row 11167 8048 9983 11168
kc 1200 6327
spec 9982 9839 11167
row 11170 8048 9991 11171
kc 1197 6327
+ 9840 10383
= 11174 11154
spec 9990 10383 11170
row 11173 8048 11175 11176
kc 1200 6330
= 11174 10266
+ 9987 10396
= 11180 7
subst 11181 11154 10266 11159 11173
row 11178 8048 11179 11182
kc 1197 6330
= 11174 9843
subst 11181 10266 9843 11139 11178
row 11184 8048 11185 11186
kc 1200 6332
+ 8 11174
= 11189 11189
refl 11189
law 11191
row 11188 8048 11190 11192
kc 1197 6332
= 11189 9844
+ 28 11180
= 11196 568
subst 11197 11174 9843 11184 11188
row 11194 8048 11195 11198
kc 1200 6335
row 11200 8048 1094 1195
kc 1197 6335
spec 1093 8 11200
row 11202 8048 10106 11203
kc 1200 6338
+ 10396 7
+ 28 9988
= 11206 11207
all 11208
spec 10105 9840 11202
row 11205 8048 11209 11210
kc 1197 6338
+ 10383 10383
= 11213 11189
spec 11208 10383 11205
row 11212 8048 11214 11215
kc 1200 6341
= 11213 9844
+ 10396 10396
= 11219 7
subst 11220 11189 9844 11194 11212
row 11217 8048 11218 11221
kc 1197 6341
row 11223 8048 1048 1195
kc 1200 6344
spec 1047 8 11223
row 11225 8048 10864 11226
kc 1197 6344
* 28 568
+ 9908 347
= 11229 11230
all 11231
spec 10863 8 11225
row 11228 8048 11232 11233
kc 1200 6347
* 8 1476
= 11236 9840
spec 11231 8 11228
row 11235 8048 11237 11238
kc 1197 6347
+ 8 11236
= 11241 11241
refl 11241
law 11243
row 11240 8048 11242 11244
kc 1200 6349
= 11241 10383
* 28 11081
+ 28 11248
= 11249 568
subst 11250 11236 9840 11235 11240
row 11246 8048 11247 11251
kc 1197 6349
row 11253 8048 1063 1195
kc 1200 6352
spec 1062 8 11253
row 11255 8048 10841 11256
kc 1197 6352
+ 10840 11236
= 11259 11259
refl 11259
law 11261
row 11258 8048 11260 11262
kc 1200 6354
= 11259 11241
+ 10852 11248
+ 7 11248
= 11266 11267
subst 11268 10840 8 11255 11258
row 11264 8048 11265 11269
kc 1197 6354
= 11259 10383
= 11266 7
subst 11273 11241 10383 11246 11264
row 11271 8048 11272 11274
kc 1200 6357
row 11276 8048 1048 1195
kc 1197 6357
spec 1047 8 11276
row 11278 8048 10864 11279
kc 1200 6360
spec 10863 2 11278
row 11281 8048 10871 11282
kc 1197 6360
* 8 11120
= 11285 11259
spec 10870 1476 11281
row 11284 8048 11286 11287
kc 1200 6363
= 11285 10383
* 28 11112
= 11291 7
subst 11292 11259 10383 11271 11284
row 11289 8048 11290 11293
kc 1197 6363
+ 10383 11285
= 11296 11296
refl 11296
law 11298
row 11295 8048 11297 11299
kc 1200 6366
= 11296 11213
+ 10396 11291
= 11303 11206
subst 11304 11285 10383 11289 11295
row 11301 8048 11302 11305
kc 1197 6366
row 11307 8048 1048 1195
kc 1200 6369
spec 1047 8 11307
row 11309 8048 10864 11310
kc 1197 6369
spec 10863 8 11309
row 11312 8048 11232 11313
kc 1200 6371
spec 11231 8 11312
row 11315 8048 11237 11316
kc 1197 6371
row 11318 8048 11242 11244
kc 1200 6374
subst 11250 11236 9840 11315 11318
row 11320 8048 11247 11321
kc 1197 6374
row 11323 8048 1063 1195
kc 1200 6376
spec 1062 8 11323
row 11325 8048 10841 11326
kc 1197 6376
row 11328 8048 11260 11262
kc 1200 6379
subst 11268 10840 8 11325 11328
row 11330 8048 11265 11331
kc 1197 6379
subst 11273 11241 10383 11320 11330
row 11333 8048 11272 11334
kc 1200 6381
row 11336 8048 1048 1195
kc 1197 6381
spec 1047 8 11336
row 11338 8048 10864 11339
kc 1200 6384
spec 10863 2 11338
row 11341 8048 10871 11342
kc 1197 6384
spec 10870 1476 11341
row 11344 8048 11286 11345
kc 1200 6386
subst 11292 11259 10383 11333 11344
row 11347 8048 11290 11348
kc 1197 6386
+ 11285 11285
= 11351 11351
refl 11351
law 11353
row 11350 8048 11352 11354
kc 1200 6389
= 11351 11296
+ 11291 11291
+ 7 11291
= 11358 11359
subst 11360 11285 10383 11347 11350
row 11356 8048 11357 11361
kc 1197 6389
= 11351 11213
= 11358 7
subst 11365 11296 11213 11301 11356
row 11363 8048 11364 11366
kc 1200 6392
row 11368 8048 1042 1195
kc 1197 6392
* 955 7
+ 505 1025
= 11371 11372
all 11373
all 11374
spec 1041 8 11368
row 11370 8048 11375 11376
kc 1200 6394
* 11081 7
+ 347 347
= 11379 11380
all 11381
spec 11374 8 11370
row 11378 8048 11382 11383
kc 1197 6394
* 1476 11120
= 11386 11351
spec 11381 11120 11378
row 11385 8048 11387 11388
kc 1200 6397
= 11386 11213
* 11081 11112
= 11392 7
subst 11393 11351 11213 11363 11385
row 11390 8048 11391 11394
kc 1197 6397
= 11386 9844
subst 11393 11213 9844 11217 11390
row 11396 8048 11397 11398
kc 1200 6400
+ 11120 11386
= 11401 11401
refl 11401
law 11403
row 11400 8048 11402 11404
kc 1197 6400
= 11401 11121
+ 11112 11392
= 11408 11113
subst 11409 11386 9844 11396 11400
row 11406 8048 11407 11410
kc 1200 6403
row 11412 8048 1060 1195
kc 1197 6403
spec 1059 8 11412
row 11414 8048 10522 11415
kc 1200 6406
= 1752 1752
refl 1752
law 11419
row 11417 8048 11418 11420
kc 1197 6406
= 1752 1476
+ 28 10533
= 11424 568
subst 11425 1751 8 11414 11417
row 11422 8048 11423 11426
kc 1200 6408
row 11428 8048 1060 1195
kc 1197 6408
spec 1059 8 11428
row 11430 8048 10522 11431
kc 1200 6411
= 1769 1769
refl 1769
law 11435
row 11433 8048 11434 11436
kc 1197 6411
= 1769 1752
+ 10533 10533
+ 7 10533
= 11440 11441
subst 11442 1751 8 11430 11433
row 11438 8048 11439 11443
kc 1200 6413
= 1769 1476
= 11440 7
subst 11447 1752 1476 11422 11438
row 11445 8048 11446 11448
kc 1197 6413
row 11450 8048 1048 1195
kc 1200 6416
spec 1047 2 11450
row 11452 8048 7463 11453
kc 1197 6416
spec 7462 8 11452
row 11455 8048 10553 11456
kc 1200 6418
= 7476 1769
spec 10552 8 11455
row 11458 8048 11459 11460
kc 1197 6418
= 7476 1476
* 2 11081
= 11464 7
subst 11465 1769 1476 11445 11458
row 11462 8048 11463 11466
kc 1200 6421
+ 2 7476
= 11469 11469
refl 11469
law 11471
row 11468 8048 11470 11472
kc 1197 6421
= 11469 11120
+ 2 11464
= 11476 14
subst 11477 7476 1476 11462 11468
row 11474 8048 11475 11478
kc 1200 6424
row 11480 8048 1060 1195
kc 1197 6424
* 2 2
= 11483 2
spec 1059 2 11480
row 11482 8048 11484 11485
kc 1200 6426
+ 11483 7476
= 11488 11488
refl 11488
law 11490
row 11487 8048 11489 11491
kc 1197 6426
= 11488 11469
+ 11483 11464
+ 7 11464
= 11495 11496
subst 11497 11483 2 11482 11487
row 11493 8048 11494 11498
kc 1200 6429
= 11488 11120
= 11495 7
subst 11502 11469 11120 11474 11493
row 11500 8048 11501 11503
kc 1197 6429
row 11505 8048 1048 1195
kc 1200 6432
spec 1047 2 11505
row 11507 8048 7463 11508
kc 1197 6432
* 2 14
+ 11483 1058
= 11511 11512
all 11513
spec 7462 2 11507
row 11510 8048 11514 11515
kc 1200 6435
* 2 11120
= 11518 11488
spec 11513 1476 11510
row 11517 8048 11519 11520
kc 1197 6435
= 11518 11120
* 2 11112
= 11524 7
subst 11525 11488 11120 11500 11517
row 11522 8048 11523 11526
kc 1200 6438
+ 11518 11386
= 11529 11529
refl 11529
law 11531
row 11528 8048 11530 11532
kc 1197 6438
= 11529 11401
+ 11524 11392
+ 7 11392
= 11536 11537
subst 11538 11518 11120 11522 11528
row 11534 8048 11535 11539
kc 1200 6440
= 11529 11121
= 11536 7
subst 11543 11401 11121 11406 11534
row 11541 8048 11542 11544
kc 1197 6440
row 11546 8048 1042 1195
kc 1200 6443
spec 1041 2 11546
row 11548 8048 1786 11549
kc 1197 6443
* 11112 7
+ 1058 11379
= 11552 11553
all 11554
spec 1785 1476 11548
row 11551 8048 11555 11556
kc 1200 6445
* 11120 11120
= 11559 11529
spec 11554 11120 11551
row 11558 8048 11560 11561
kc 1197 6445
= 11559 11121
* 11112 11112
= 11565 7
subst 11566 11529 11121 11541 11558
row 11563 8048 11564 11567
kc 1200 6448
= 11559 9849
subst 11566 11121 9849 11125 11563
row 11569 8048 11570 11571
kc 1197 6448
row 11573 8048 1084 1195
kc 1200 6450
spec 1083 8 11573
row 11575 8048 9828 11576
kc 1197 6450
spec 9827 2 11575
row 11578 8048 9835 11579
kc 1200 6453
+ 8 1242
= 11582 11120
spec 9834 8 11578
row 11581 8048 11583 11584
kc 1197 6453
row 11586 8048 1097 1195
kc 1200 6456
spec 1096 8 11586
row 11588 8048 10889 11589
kc 1197 6456
spec 10888 2 11588
row 11591 8048 10893 11592
kc 1200 6458
= 1466 1466
refl 1466
law 11596
row 11594 8048 11595 11597
kc 1197 6458
= 1466 11582
+ 28 9809
= 11601 568
subst 11602 84 1242 11591 11594
row 11599 8048 11600 11603
kc 1200 6461
row 11605 8048 1094 1195
kc 1197 6461
spec 1093 8 11605
row 11607 8048 10106 11608
kc 1200 6464
spec 10105 8 11607
row 11610 8048 11085 11611
kc 1197 6464
= 1490 1466
spec 11084 2 11610
row 11613 8048 11614 11615
kc 1200 6467
= 1490 11582
+ 11081 2
= 11619 7
subst 11620 1466 11582 11599 11613
row 11617 8048 11618 11621
kc 1197 6467
= 1490 11120
subst 11620 11582 11120 11581 11617
row 11623 8048 11624 11625
kc 1200 6470
row 11627 8048 1060 1195
kc 1197 6470
spec 1059 8 11627
row 11629 8048 10522 11630
kc 1200 6472
row 11632 8048 11418 11420
kc 1197 6472
subst 11425 1751 8 11629 11632
row 11634 8048 11423 11635
kc 1200 6475
row 11637 8048 1060 1195
kc 1197 6475
spec 1059 8 11637
row 11639 8048 10522 11640
kc 1200 6477
row 11642 8048 11434 11436
kc 1197 6477
subst 11442 1751 8 11639 11642
row 11644 8048 11439 11645
kc 1200 6480
subst 11447 1752 1476 11634 11644
row 11647 8048 11446 11648
kc 1197 6480
row 11650 8048 1042 1195
kc 1200 6482
spec 1041 2 11650
row 11652 8048 1786 11653
kc 1197 6482
spec 1785 2 11652
row 11655 8048 1793 11656
kc 1200 6485
= 1801 1769
spec 1792 8 11655
row 11658 8048 11659 11660
kc 1197 6485
= 1801 1476
* 1790 28
= 11664 7
subst 11665 1769 1476 11647 11658
row 11662 8048 11663 11666
kc 1200 6488
row 11668 8048 2797 2799
kc 1197 6488
row 11670 8048 2803 2805
kc 1200 6490
subst 2809 2796 2 11668 11670
row 11672 8048 2808 11673
kc 1197 6490
row 11675 8048 2813 2815
kc 1200 6493
subst 2819 2802 3 11672 11675
row 11677 8048 2818 11678
kc 1197 6493
row 11680 8048 2823 2825
kc 1200 6496
subst 2829 1790 3 11677 11680
row 11682 8048 2828 11683
kc 1197 6496
= 9 9
refl 9
law 11687
row 11685 8048 11686 11688
kc 1200 6499
= 9 1801
* 7 28
= 29 11692
subst 11693 3 1790 11682 11685
row 11690 8048 11691 11694
kc 1197 6499
= 9 1476
= 29 7
subst 11698 1801 1476 11662 11690
row 11696 8048 11697 11699
kc 1200 6502
= 10 10
refl 10
law 11703
row 11701 8048 11702 11704
kc 1197 6502
= 10 1490
= 30 1454
subst 11708 9 1476 11696 11701
row 11706 8048 11707 11709
kc 1200 6504
= 10 11120
= 30 7
subst 11713 1490 11120 11623 11706
row 11711 8048 11712 11714
kc 1197 6504
* 11120 10
= 11717 11717
refl 11717
law 11719
row 11716 8048 11718 11720
kc 1200 6507
= 11717 11559
* 11112 30
= 11724 11552
subst 11725 10 11120 11711 11716
row 11722 8048 11723 11726
kc 1197 6507
row 11728 8048 1084 1195
kc 1200 6509
spec 1083 8 11728
row 11730 8048 9828 11731
kc 1197 6509
spec 9827 2 11730
row 11733 8048 9835 11734
kc 1200 6512
spec 9834 8 11733
row 11736 8048 11583 11737
kc 1197 6512
row 11739 8048 1097 1195
kc 1200 6514
spec 1096 8 11739
row 11741 8048 10889 11742
kc 1197 6514
spec 10888 2 11741
row 11744 8048 10893 11745
kc 1200 6517
row 11747 8048 11595 11597
kc 1197 6517
subst 11602 84 1242 11744 11747
row 11749 8048 11600 11750
kc 1200 6520
row 11752 8048 1094 1195
kc 1197 6520
spec 1093 8 11752
row 11754 8048 10106 11755
kc 1200 6522
spec 10105 8 11754
row 11757 8048 11085 11758
kc 1197 6522
spec 11084 2 11757
row 11760 8048 11614 11761
kc 1200 6525
subst 11620 1466 11582 11749 11760
row 11763 8048 11618 11764
kc 1197 6525
subst 11620 11582 11120 11736 11763
row 11766 8048 11624 11767
kc 1200 6528
row 11769 8048 1060 1195
kc 1197 6528
spec 1059 8 11769
row 11771 8048 10522 11772
kc 1200 6531
row 11774 8048 11418 11420
kc 1197 6531
subst 11425 1751 8 11771 11774
row 11776 8048 11423 11777
kc 1200 6534
row 11779 8048 1060 1195
kc 1197 6534
spec 1059 8 11779
row 11781 8048 10522 11782
kc 1200 6536
row 11784 8048 11434 11436
kc 1197 6536
subst 11442 1751 8 11781 11784
row 11786 8048 11439 11787
kc 1200 6539
subst 11447 1752 1476 11776 11786
row 11789 8048 11446 11790
kc 1197 6539
row 11792 8048 1042 1195
kc 1200 6541
spec 1041 2 11792
row 11794 8048 1786 11795
kc 1197 6541
spec 1785 2 11794
row 11797 8048 1793 11798
kc 1200 6544
spec 1792 8 11797
row 11800 8048 11659 11801
kc 1197 6544
subst 11665 1769 1476 11789 11800
row 11803 8048 11663 11804
kc 1200 6546
row 11806 8048 2797 2799
kc 1197 6546
row 11808 8048 2803 2805
kc 1200 6549
subst 2809 2796 2 11806 11808
row 11810 8048 2808 11811
kc 1197 6549
row 11813 8048 2813 2815
kc 1200 6552
subst 2819 2802 3 11810 11813
row 11815 8048 2818 11816
kc 1197 6552
row 11818 8048 2823 2825
kc 1200 6554
subst 2829 1790 3 11815 11818
row 11820 8048 2828 11821
kc 1197 6554
row 11823 8048 11686 11688
kc 1200 6557
subst 11693 3 1790 11820 11823
row 11825 8048 11691 11826
kc 1197 6557
subst 11698 1801 1476 11803 11825
row 11828 8048 11697 11829
kc 1200 6560
row 11831 8048 11702 11704
kc 1197 6560
subst 11708 9 1476 11828 11831
row 11833 8048 11707 11834
kc 1200 6563
subst 11713 1490 11120 11766 11833
row 11836 8048 11712 11837
kc 1197 6563
= 11 11
refl 11
law 11841
row 11839 8048 11840 11842
kc 1200 6566
= 11 11717
* 7 30
= 31 11846
subst 11847 10 11120 11836 11839
row 11844 8048 11845 11848
kc 1197 6566
= 11 11559
= 31 7
subst 11852 11717 11559 11722 11844
row 11850 8048 11851 11853
kc 1200 6568
= 11 9849
subst 11852 11559 9849 11569 11850
row 11855 8048 11856 11857
kc 1197 6568
= 11 9802
subst 11852 9849 9802 11070 11855
row 11859 8048 11860 11861
kc 1200 6571
subst 11852 9802 77 9816 11859
row 11863 8048 78 11864
kc 1197 6571
mp 78 8050 11863
row 11866 8048 16 11867
kc 1200 6573
intro 11866
row 11869 8045 1226 11870
kc 1197 6573
mp 1226 8042 11869
row 11872 8045 16 11873
kc 1200 6576
intro 11872
row 11875 8044 87 11876
kc 1197 6576
gen 11875
row 11878 8037 88 11879
kc 1200 6578
mp 88 8039 11878
row 11881 8037 16 11882
kc 1197 6578
imp 8036 16
intro 11881
row 11884 1190 11885 11886
kc 1200 6581
dne 11884
row 11888 1190 81 11889
kc 1197 6581
gen 11888
row 11891 1190 82 11892
kc 1200 6584
mp 82 8031 11891
row 11894 1190 1210 11895
kc 1197 6584
imp 90 1210
intro 11894
row 11897 1189 11898 11899
kc 1200 6586
imp 95 89
imp 11902 16
cc 11903 1189
row 11901 11904 843 1195
kc 1197 6586
imp 89 95
imp 11907 16
imp 11902 11908
imp 11909 16
* 7 1454
spec 842 11911 11901
row 11906 11904 11910 11912
kc 1200 6589
cc 11902 11904
cc 11907 11915
row 11914 11916 11903 1195
kc 1197 6589
row 11918 11916 11902 1195
kc 1200 6592
mp 11902 11914 11918
row 11920 11916 16 11921
kc 1197 6592
intro 11920
row 11923 11915 11908 11924
kc 1200 6595
intro 11923
row 11926 11904 11909 11927
kc 1197 6595
mp 11909 11906 11926
row 11929 11904 16 11930
kc 1200 6598
imp 11903 16
intro 11929
row 11932 1189 11933 11934
kc 1197 6598
dne 11932
row 11936 1189 11902 11937
kc 1200 6600
row 11939 1189 96 1195
kc 1197 6600
spec 95 7 11939
row 11941 1189 95 11942
kc 1200 6603
mp 95 11936 11941
row 11944 1189 89 11945
kc 1197 6603
gen 11944
row 11947 1189 90 11948
kc 1200 6606
mp 90 11897 11947
row 11950 1189 1210 11951
kc 1197 6606
imp 96 1210
intro 11950
row 11953 1188 11954 11955
kc 1200 6609
imp 107 95
imp 11958 16
cc 11959 1188
row 11957 11960 202 1195
kc 1197 6609
spec 201 7 11957
row 11962 11960 201 11963
kc 1200 6611
imp 95 107
imp 11966 11959
imp 11967 16
spec 200 1454 11962
row 11965 11960 11968 11969
kc 1197 6611
cc 11966 11960
cc 11958 11972
row 11971 11973 11959 1195
kc 1200 6614
row 11975 11973 11958 1195
kc 1197 6614
mp 11958 11971 11975
row 11977 11973 16 11978
kc 1200 6616
intro 11977
row 11980 11972 11959 11981
kc 1197 6616
intro 11980
row 11983 11960 11967 11984
kc 1200 6619
mp 11967 11965 11983
row 11986 11960 16 11987
kc 1197 6619
imp 11959 16
intro 11986
row 11989 1188 11990 11991
kc 1200 6622
dne 11989
row 11993 1188 11958 11994
kc 1197 6622
cc 105 1188
cc 108 11997
row 11996 11998 111 1195
kc 1200 6625
spec 110 7 11996
row 12000 11998 110 12001
kc 1197 6625
cc 106 11998
cc 107 12004
row 12003 12005 108 1195
kc 1200 6628
row 12007 12005 107 1195
kc 1197 6628
mp 107 12003 12007
row 12009 12005 16 12010
kc 1200 6630
intro 12009
row 12012 12004 108 12013
kc 1197 6630
intro 12012
row 12015 11998 109 12016
kc 1200 6633
mp 109 12000 12015
row 12018 11998 16 12019
kc 1197 6633
imp 108 16
intro 12018
row 12021 11997 12022 12023
kc 1200 6635
dne 12021
row 12025 11997 107 12026
kc 1197 6635
row 12028 11997 105 1195
kc 1200 6638
mp 105 12025 12028
row 12030 11997 100 12031
kc 1197 6638
intro 12030
row 12033 1188 107 12034
kc 1200 6641
mp 107 11993 12033
row 12036 1188 95 12037
kc 1197 6641
gen 12036
row 12039 1188 96 12040
kc 1200 6644
mp 96 11953 12039
row 12042 1188 1210 12043
kc 1197 6644
imp 111 1210
intro 12042
row 12045 1187 12046 12047
kc 1200 6647
cc 109 1187
row 12049 12050 109 1195
kc 1197 6647
cc 100 12050
cc 104 12053
row 12052 12054 188 1195
kc 1200 6649
imp 104 187
imp 187 104
imp 12058 16
imp 12057 12059
imp 12060 16
imp 100 12061
imp 12062 16
imp 12057 16
cc 12064 12054
cc 12063 12065
row 12056 12066 132 1195
kc 1197 6649
spec 131 7 12056
row 12068 12066 131 12069
kc 1200 6652
imp 12061 100
imp 12072 16
imp 12062 12073
imp 12074 16
spec 130 2 12068
row 12071 12066 12075 12076
kc 1197 6652
cc 12062 12066
cc 12072 12079
row 12078 12080 12063 1195
kc 1200 6654
row 12082 12080 12062 1195
kc 1197 6654
mp 12062 12078 12082
row 12084 12080 16 12085
kc 1200 6657
intro 12084
row 12087 12079 12073 12088
kc 1197 6657
intro 12087
row 12090 12066 12074 12091
kc 1200 6660
mp 12074 12071 12090
row 12093 12066 16 12094
kc 1197 6660
imp 12063 16
intro 12093
row 12096 12065 12097 12098
kc 1200 6663
dne 12096
row 12100 12065 12062 12101
kc 1197 6663
row 12103 12065 100 1195
kc 1200 6666
mp 100 12100 12103
row 12105 12065 12061 12106
kc 1197 6666
cc 12057 12065
cc 12058 12109
row 12108 12110 12064 1195
kc 1200 6668
row 12112 12110 12057 1195
kc 1197 6668
mp 12057 12108 12112
row 12114 12110 16 12115
kc 1200 6671
intro 12114
row 12117 12109 12059 12118
kc 1197 6671
intro 12117
row 12120 12065 12060 12121
kc 1200 6673
mp 12060 12105 12120
row 12123 12065 16 12124
kc 1197 6673
imp 12064 16
intro 12123
row 12126 12054 12127 12128
kc 1200 6676
dne 12126
row 12130 12054 12057 12131
kc 1197 6676
row 12133 12054 104 1195
kc 1200 6679
mp 104 12130 12133
row 12135 12054 187 12136
kc 1197 6679
mp 187 12052 12135
row 12138 12054 16 12139
kc 1200 6682
intro 12138
row 12141 12053 105 12142
kc 1197 6682
intro 12141
row 12144 12050 106 12145
kc 1200 6685
mp 106 12049 12144
row 12147 12050 108 12148
kc 1197 6685
cc 105 12050
cc 12073 12151
row 12150 12152 132 1195
kc 1200 6687
spec 131 7 12150
row 12154 12152 131 12155
kc 1197 6687
spec 130 2 12154
row 12157 12152 12075 12158
kc 1200 6690
cc 12062 12152
cc 12072 12161
row 12160 12162 12073 1195
kc 1197 6690
row 12164 12162 12072 1195
kc 1200 6692
mp 12072 12160 12164
row 12166 12162 16 12167
kc 1197 6692
intro 12166
row 12169 12161 12073 12170
kc 1200 6695
intro 12169
row 12172 12152 12074 12173
kc 1197 6695
mp 12074 12157 12172
row 12175 12152 16 12176
kc 1200 6698
imp 12073 16
intro 12175
row 12178 12151 12179 12180
kc 1197 6698
dne 12178
row 12182 12151 12072 12183
kc 1200 6701
cc 12060 12151
row 12185 12186 12060 1195
kc 1197 6701
cc 104 12186
cc 188 12189
row 12188 12190 105 1195
kc 1200 6704
row 12192 12190 104 1195
kc 1197 6704
mp 104 12188 12192
row 12194 12190 16 12195
kc 1200 6706
imp 188 16
intro 12194
row 12197 12189 12198 12199
kc 1197 6706
dne 12197
row 12201 12189 187 12202
kc 1200 6708
intro 12201
row 12204 12186 12057 12205
kc 1197 6708
mp 12057 12185 12204
row 12207 12186 12059 12208
kc 1200 6711
cc 187 12186
cc 105 12211
row 12210 12212 188 1195
kc 1197 6711
row 12214 12212 187 1195
kc 1200 6713
mp 187 12210 12214
row 12216 12212 16 12217
kc 1197 6713
imp 105 16
intro 12216
row 12219 12211 12220 12221
kc 1200 6716
dne 12219
row 12223 12211 104 12224
kc 1197 6716
intro 12223
row 12226 12186 12058 12227
kc 1200 6718
mp 12058 12207 12226
row 12229 12186 16 12230
kc 1197 6718
intro 12229
row 12232 12151 12061 12233
kc 1200 6721
mp 12061 12182 12232
row 12235 12151 100 12236
kc 1197 6721
intro 12235
row 12238 12050 107 12239
kc 1200 6723
mp 107 12147 12238
row 12241 12050 16 12242
kc 1197 6723
intro 12241
row 12244 1187 110 12245
kc 1200 6726
gen 12244
row 12247 1187 111 12248
kc 1197 6726
mp 111 12045 12247
row 12250 1187 1210 12251
kc 1200 6729
imp 132 1210
intro 12250
row 12253 1186 12254 12255
kc 1197 6729
cc 129 1186
row 12257 12258 129 1195
kc 1200 6732
imp 177 16
cc 116 12258
cc 12261 12262
row 12260 12263 183 1195
kc 1197 6732
+ 133 9
= 12266 169
imp 12267 16
all 12268
imp 12269 16
imp 12270 16
all 12271
imp 12272 16
= 137 91
imp 12274 16
all 12275
imp 12276 16
imp 12277 104
imp 104 12277
imp 12279 16
imp 12278 12280
imp 12281 16
imp 12273 12282
imp 12282 12273
imp 12284 16
imp 12283 12285
imp 12286 16
all 12287
spec 182 8 12260
row 12265 12263 12288 12289
kc 1200 6734
spec 12287 7 12265
row 12291 12263 181 12292
kc 1197 6734
cc 177 12263
cc 178 12295
row 12294 12296 12261 1195
kc 1200 6737
row 12298 12296 177 1195
kc 1197 6737
mp 177 12294 12298
row 12300 12296 16 12301
kc 1200 6739
intro 12300
row 12303 12295 179 12304
kc 1197 6739
intro 12303
row 12306 12263 180 12307
kc 1200 6742
mp 180 12291 12306
row 12309 12263 16 12310
kc 1197 6742
imp 12261 16
intro 12309
row 12312 12262 12313 12314
kc 1200 6745
dne 12312
row 12316 12262 177 12317
kc 1197 6745
row 12319 12262 167 1195
kc 1200 6748
+ 147 9
+ 149 83
= 12322 12323
imp 12324 16
all 12325
imp 12326 16
imp 12327 16
all 12328
imp 12329 16
+ 137 83
= 12266 12331
imp 12332 16
all 12333
imp 12334 16
imp 12335 16
all 12336
imp 12337 16
imp 12330 12338
all 12339
all 12340
all 12341
spec 166 3 12319
row 12321 12262 12342 12343
kc 1197 6748
+ 134 28
+ 12346 9
= 12347 12323
imp 12348 16
all 12349
imp 12350 16
imp 12351 16
all 12352
imp 12353 16
+ 134 9
= 12355 12331
imp 12356 16
all 12357
imp 12358 16
imp 12359 16
all 12360
imp 12361 16
imp 12354 12362
all 12363
all 12364
spec 12341 8 12321
row 12345 12262 12365 12366
kc 1200 6751
spec 12364 7 12345
row 12368 12262 12340 12369
kc 1197 6751
+ 149 9
+ 11081 83
= 12372 12373
imp 12374 16
all 12375
imp 12376 16
imp 12377 16
all 12378
imp 12379 16
imp 12380 176
spec 12339 7 12368
row 12371 12262 12381 12382
kc 1200 6753
row 12384 12262 537 1195
kc 1197 6753
imp 176 12273
imp 12338 12387
all 12388
all 12389
all 12390
spec 536 3 12384
row 12386 12262 12391 12392
kc 1200 6756
+ 134 133
+ 12395 9
= 12396 12331
imp 12397 16
all 12398
imp 12399 16
imp 12400 16
all 12401
imp 12402 16
= 12396 169
imp 12404 16
all 12405
imp 12406 16
imp 12407 16
all 12408
imp 12409 16
imp 176 12410
imp 12403 12411
all 12412
all 12413
spec 12390 811 12386
row 12394 12262 12414 12415
kc 1197 6756
+ 133 137
+ 12418 9
+ 1 83
= 12419 12420
imp 12421 16
all 12422
imp 12423 16
imp 12424 16
all 12425
imp 12426 16
+ 1 9
= 12428 169
imp 12429 16
all 12430
imp 12431 16
imp 12432 16
all 12433
imp 12434 16
= 12419 169
imp 12436 16
all 12437
imp 12438 16
imp 12439 16
all 12440
imp 12441 16
imp 12435 12442
imp 12427 12443
all 12444
spec 12413 1 12394
row 12417 12262 12445 12446
kc 1200 6758
= 12372 12420
imp 12449 16
all 12450
imp 12451 16
imp 12452 16
all 12453
imp 12454 16
= 12428 12373
imp 12456 16
all 12457
imp 12458 16
imp 12459 16
all 12460
imp 12461 16
imp 12462 12380
imp 12455 12463
spec 12444 91 12417
row 12448 12262 12464 12465
kc 1197 6758
row 12467 12262 623 1195
kc 1200 6761
+ 28 9
= 12470 12420
imp 12471 16
all 12472
imp 12473 16
imp 12474 16
all 12475
imp 12476 16
imp 837 12477
all 12478
spec 622 3 12467
row 12469 12262 12479 12480
kc 1197 6761
= 83 112
imp 12483 16
all 12484
imp 12485 16
imp 12486 12455
spec 12478 811 12469
row 12482 12262 12487 12488
kc 1200 6764
imp 116 12486
imp 12491 16
cc 12492 12262
row 12490 12493 843 1195
kc 1197 6764
imp 12486 116
imp 12496 16
imp 12491 12497
imp 12498 16
spec 842 811 12490
row 12495 12493 12499 12500
kc 1200 6767
cc 12491 12493
cc 12496 12503
row 12502 12504 12492 1195
kc 1197 6767
row 12506 12504 12491 1195
kc 1200 6770
mp 12491 12502 12506
row 12508 12504 16 12509
kc 1197 6770
intro 12508
row 12511 12503 12497 12512
kc 1200 6772
intro 12511
row 12514 12493 12498 12515
kc 1197 6772
mp 12498 12495 12514
row 12517 12493 16 12518
kc 1200 6775
imp 12492 16
intro 12517
row 12520 12262 12521 12522
kc 1197 6775
dne 12520
row 12524 12262 12491 12525
kc 1200 6777
row 12527 12262 116 1195
kc 1197 6777
mp 116 12524 12527
row 12529 12262 12486 12530
kc 1200 6780
mp 12486 12482 12529
row 12532 12262 12455 12533
kc 1197 6780
mp 12455 12448 12532
row 12535 12262 12463 12536
kc 1200 6783
row 12538 12262 789 1195
kc 1197 6783
= 12470 12331
imp 12541 16
all 12542
imp 12543 16
imp 12544 16
all 12545
imp 12546 16
imp 176 12547
all 12548
all 12549
spec 788 3 12538
row 12540 12262 12550 12551
kc 1200 6786
+ 137 137
+ 12554 9
= 12555 169
imp 12556 16
all 12557
imp 12558 16
imp 12559 16
all 12560
imp 12561 16
+ 12554 83
= 12470 12563
imp 12564 16
all 12565
imp 12566 16
imp 12567 16
all 12568
imp 12569 16
imp 12562 12570
all 12571
spec 12549 91 12540
row 12553 12262 12572 12573
kc 1197 6786
+ 11081 9
= 12576 12420
imp 12577 16
all 12578
imp 12579 16
imp 12580 16
all 12581
imp 12582 16
imp 12583 12462
spec 12571 1 12553
row 12575 12262 12584 12585
kc 1200 6789
row 12587 12262 623 1195
kc 1197 6789
spec 622 3 12587
row 12589 12262 12479 12590
kc 1200 6791
= 83 1476
imp 12593 16
all 12594
imp 12595 16
imp 12596 12583
spec 12478 91 12589
row 12592 12262 12597 12598
kc 1197 6791
= 1476 91
imp 12601 16
all 12602
imp 12603 16
imp 12604 12596
imp 12605 16
cc 12606 12262
row 12600 12607 843 1195
kc 1200 6794
imp 12596 12604
imp 12610 16
imp 12605 12611
imp 12612 16
spec 842 91 12600
row 12609 12607 12613 12614
kc 1197 6794
cc 12605 12607
cc 12610 12617
row 12616 12618 12606 1195
kc 1200 6796
row 12620 12618 12605 1195
kc 1197 6796
mp 12605 12616 12620
row 12622 12618 16 12623
kc 1200 6799
intro 12622
row 12625 12617 12611 12626
kc 1197 6799
intro 12625
row 12628 12607 12612 12629
kc 1200 6802
mp 12612 12609 12628
row 12631 12607 16 12632
kc 1197 6802
imp 12606 16
intro 12631
row 12634 12262 12635 12636
kc 1200 6805
dne 12634
row 12638 12262 12605 12639
kc 1197 6805
cc 12603 12262
row 12641 12642 12603 1195
kc 1200 6808
= 91 91
imp 12645 16
spec 12602 7 12641
row 12644 12642 12646 12647
kc 1197 6808
refl 91
law 12650
row 12649 12642 12645 12651
kc 1200 6810
mp 12645 12644 12649
row 12653 12642 16 12654
kc 1197 6810
intro 12653
row 12656 12262 12604 12657
kc 1200 6812
mp 12604 12638 12656
row 12659 12262 12596 12660
kc 1197 6812
mp 12596 12592 12659
row 12662 12262 12583 12663
kc 1200 6815
mp 12583 12575 12662
row 12665 12262 12462 12666
kc 1197 6815
mp 12462 12535 12665
row 12668 12262 12380 12669
kc 1200 6817
mp 12380 12371 12668
row 12671 12262 176 12672
kc 1197 6817
mp 176 12316 12671
row 12674 12262 125 12675
kc 1200 6820
intro 12674
row 12677 12258 126 12678
kc 1197 6820
mp 126 12257 12677
row 12680 12258 128 12681
kc 1200 6822
cc 125 12258
cc 12497 12684
row 12683 12685 843 1195
kc 1197 6822
spec 842 811 12683
row 12687 12685 12499 12688
kc 1200 6825
cc 12491 12685
cc 12496 12691
row 12690 12692 12497 1195
kc 1197 6825
row 12694 12692 12496 1195
kc 1200 6827
mp 12496 12690 12694
row 12696 12692 16 12697
kc 1197 6827
intro 12696
row 12699 12691 12497 12700
kc 1200 6830
intro 12699
row 12702 12685 12498 12703
kc 1197 6830
mp 12498 12687 12702
row 12705 12685 16 12706
kc 1200 6833
imp 12497 16
intro 12705
row 12708 12684 12709 12710
kc 1197 6833
dne 12708
row 12712 12684 12496 12713
kc 1200 6836
row 12715 12684 792 1195
kc 1197 6836
imp 12477 837
all 12718
spec 791 3 12715
row 12717 12684 12719 12720
kc 1200 6838
imp 12455 12486
spec 12718 811 12717
row 12722 12684 12723 12724
kc 1197 6838
row 12726 12684 537 1195
kc 1200 6841
spec 536 3 12726
row 12728 12684 12391 12729
kc 1197 6841
spec 12390 811 12728
row 12731 12684 12414 12732
kc 1200 6843
= 12419 12563
imp 12735 16
all 12736
imp 12737 16
imp 12738 16
all 12739
imp 12740 16
imp 12562 12442
imp 12741 12742
all 12743
spec 12413 91 12731
row 12734 12684 12744 12745
kc 1197 6843
imp 12583 12455
imp 12380 12748
spec 12743 1 12734
row 12747 12684 12749 12750
kc 1200 6846
row 12752 12684 162 1195
kc 1197 6846
imp 12338 12330
all 12755
all 12756
all 12757
spec 161 3 12752
row 12754 12684 12758 12759
kc 1200 6849
imp 12362 12354
all 12762
all 12763
spec 12757 8 12754
row 12761 12684 12764 12765
kc 1197 6849
spec 12763 7 12761
row 12767 12684 12756 12768
kc 1200 6852
imp 176 12380
spec 12755 7 12767
row 12770 12684 12771 12772
kc 1197 6852
cc 179 12684
row 12774 12775 183 1195
kc 1200 6855
spec 182 8 12774
row 12777 12775 12288 12778
kc 1197 6855
spec 12287 7 12777
row 12780 12775 181 12781
kc 1200 6857
cc 177 12775
cc 178 12784
row 12783 12785 179 1195
kc 1197 6857
row 12787 12785 178 1195
kc 1200 6860
mp 178 12783 12787
row 12789 12785 16 12790
kc 1197 6860
intro 12789
row 12792 12784 179 12793
kc 1200 6862
intro 12792
row 12795 12775 180 12796
kc 1197 6862
mp 180 12780 12795
row 12798 12775 16 12799
kc 1200 6865
imp 179 16
intro 12798
row 12801 12684 12802 12803
kc 1197 6865
dne 12801
row 12805 12684 178 12806
kc 1200 6868
row 12808 12684 125 1195
kc 1197 6868
mp 125 12805 12808
row 12810 12684 176 12811
kc 1200 6871
mp 176 12770 12810
row 12813 12684 12380 12814
kc 1197 6871
mp 12380 12747 12813
row 12816 12684 12748 12817
kc 1200 6874
row 12819 12684 623 1195
kc 1197 6874
spec 622 3 12819
row 12821 12684 12479 12822
kc 1200 6876
spec 12478 91 12821
row 12824 12684 12597 12825
kc 1197 6876
cc 12606 12684
row 12827 12828 843 1195
kc 1200 6879
spec 842 91 12827
row 12830 12828 12613 12831
kc 1197 6879
cc 12605 12828
cc 12610 12834
row 12833 12835 12606 1195
kc 1200 6881
row 12837 12835 12605 1195
kc 1197 6881
mp 12605 12833 12837
row 12839 12835 16 12840
kc 1200 6884
intro 12839
row 12842 12834 12611 12843
kc 1197 6884
intro 12842
row 12845 12828 12612 12846
kc 1200 6887
mp 12612 12830 12845
row 12848 12828 16 12849
kc 1197 6887
intro 12848
row 12851 12684 12635 12852
kc 1200 6890
dne 12851
row 12854 12684 12605 12855
kc 1197 6890
cc 12603 12684
row 12857 12858 12603 1195
kc 1200 6893
spec 12602 7 12857
row 12860 12858 12646 12861
kc 1197 6893
row 12863 12858 12645 12651
kc 1200 6895
mp 12645 12860 12863
row 12865 12858 16 12866
kc 1197 6895
intro 12865
row 12868 12684 12604 12869
kc 1200 6897
mp 12604 12854 12868
row 12871 12684 12596 12872
kc 1197 6897
mp 12596 12824 12871
row 12874 12684 12583 12875
kc 1200 6900
mp 12583 12816 12874
row 12877 12684 12455 12878
kc 1197 6900
mp 12455 12722 12877
row 12880 12684 12486 12881
kc 1200 6902
mp 12486 12712 12880
row 12883 12684 116 12884
kc 1197 6902
intro 12883
row 12886 12258 127 12887
kc 1200 6905
mp 127 12680 12886
row 12889 12258 16 12890
kc 1197 6905
intro 12889
row 12892 1186 130 12893
kc 1200 6907
gen 12892
row 12895 1186 131 12896
kc 1197 6907
gen 12895
row 12898 1186 132 12899
kc 1200 6910
mp 132 12253 12898
row 12901 1186 1210 12902
kc 1197 6910
imp 162 1210
intro 12901
row 12904 1185 12905 12906
kc 1200 6912
imp 157 16
cc 146 1185
cc 12909 12910
row 12908 12911 146 1195
kc 1197 6912
+ 134 137
+ 12914 264
+ 12418 266
= 12915 12916
imp 12917 16
all 12918
imp 12919 16
imp 12920 16
all 12921
imp 12922 16
imp 12923 16
cc 274 1185
cc 12924 12925
cc 143 12926
row 12913 12927 12924 1195
kc 1200 6915
cc 12924 12927
row 12929 12930 143 1195
kc 1197 6915
+ 263 133
v n7
* 12934 8
+ 12933 12935
* 12934 7
+ 12395 12937
= 12936 12938
imp 12939 16
all 12940
imp 12941 16
imp 12942 16
all 12943
imp 12944 16
imp 12945 16
* 263 28
+ 134 12947
= 12948 267
imp 12949 16
all 12950
imp 12951 16
+ 263 12935
+ 134 12937
= 12953 12954
imp 12955 16
all 12956
imp 12957 16
imp 12958 16
all 12959
imp 12960 16
cc 12961 1185
cc 12946 12962
cc 12952 12963
cc 12946 12964
cc 140 12965
row 12932 12966 12946 1195
kc 1200 6918
cc 12944 12966
row 12968 12969 12944 1195
kc 1197 6918
+ 12914 12947
= 12972 12916
imp 12973 16
all 12974
imp 12975 16
imp 12976 16
spec 12943 8 12968
row 12971 12969 12977 12978
kc 1200 6921
cc 12975 12969
row 12980 12981 12975 1195
kc 1197 6921
spec 12974 7 12980
row 12983 12981 152 12984
kc 1200 6923
row 12986 12981 1084 1195
kc 1197 6923
+ 133 811
+ 8 970
= 12989 12990
all 12991
all 12992
spec 1083 28 12986
row 12988 12981 12993 12994
kc 1200 6926
* 8 263
+ 12997 7
+ 137 12998
+ 12997 961
= 12999 13000
all 13001
* 7 134
spec 12992 13003 12988
row 12996 12981 13002 13004
kc 1197 6926
+ 13003 137
+ 28 13007
+ 13003 578
= 13008 13009
spec 13001 137 12996
row 13006 12981 13010 13011
kc 1200 6928
row 13013 12981 1097 1195
kc 1197 6928
+ 7 133
= 970 13016
all 13017
spec 1096 137 13013
row 13015 12981 13018 13019
kc 1200 6931
+ 137 13003
= 13022 13007
spec 13017 13003 13015
row 13021 12981 13023 13024
kc 1197 6931
+ 28 13022
= 13027 13027
refl 13027
law 13029
row 13026 12981 13028 13030
kc 1200 6934
= 13027 13008
+ 133 12997
+ 137 13034
= 13035 961
subst 13036 13022 13007 13021 13026
row 13032 12981 13033 13037
kc 1197 6934
row 13039 12981 1094 1195
kc 1200 6937
+ 133 8
+ 13042 7
= 13043 12989
all 13044
all 13045
spec 1093 28 13039
row 13041 12981 13046 13047
kc 1197 6937
+ 137 133
+ 13050 7
+ 137 970
= 13051 13052
all 13053
spec 13045 137 13041
row 13049 12981 13054 13055
kc 1200 6940
+ 578 13003
= 13058 13027
spec 13053 13003 13049
row 13057 12981 13059 13060
kc 1197 6940
= 13058 13008
+ 13050 12997
= 13064 7
subst 13065 13027 13008 13032 13057
row 13062 12981 13063 13066
kc 1200 6942
= 13058 13009
subst 13065 13008 13009 13006 13062
row 13068 12981 13069 13070
kc 1197 6942
row 13072 12981 1052 1195
kc 1200 6945
* 7 263
= 266 13075
all 13076
spec 1051 134 13072
row 13074 12981 13077 13078
kc 1197 6945
= 138 13003
spec 13076 7 13074
row 13080 12981 13081 13082
kc 1200 6947
= 626 626
refl 626
law 13086
row 13084 12981 13085 13087
kc 1197 6947
= 626 13058
+ 13050 264
= 13091 13051
subst 13092 138 13003 13080 13084
row 13089 12981 13090 13093
kc 1200 6950
row 13095 12981 1097 1195
kc 1197 6950
spec 1096 137 13095
row 13097 12981 13018 13098
kc 1200 6953
= 149 578
spec 13017 28 13097
row 13100 12981 13101 13102
kc 1197 6953
= 150 150
refl 150
law 13106
row 13104 12981 13105 13107
kc 1200 6956
= 150 626
+ 12418 264
+ 7 264
= 13111 13112
subst 13113 149 578 13100 13104
row 13109 12981 13110 13114
kc 1197 6956
= 150 13058
= 13111 7
subst 13118 626 13058 13089 13109
row 13116 12981 13117 13119
kc 1200 6959
= 150 13009
subst 13118 13058 13009 13068 13116
row 13121 12981 13122 13123
kc 1197 6959
row 13125 12981 13105 13107
kc 1200 6961
= 13009 150
= 7 13111
subst 13129 150 13009 13121 13125
row 13127 12981 13128 13130
kc 1197 6961
row 13132 12981 1097 1195
kc 1200 6963
spec 1096 137 13132
row 13134 12981 13018 13135
kc 1197 6963
spec 13017 28 13134
row 13137 12981 13101 13138
kc 1200 6966
+ 13003 149
= 13141 13141
refl 13141
law 13143
row 13140 12981 13142 13144
kc 1197 6966
= 13141 13009
+ 12997 12418
= 13148 12998
subst 13149 149 578 13137 13140
row 13146 12981 13147 13150
kc 1200 6968
row 13152 12981 1094 1195
kc 1197 6968
* 28 12934
+ 13155 8
+ 13156 7
+ 13155 811
= 13157 13158
all 13159
all 13160
spec 1093 13003 13152
row 13154 12981 13161 13162
kc 1200 6971
+ 12997 133
+ 13165 7
+ 12997 970
= 13166 13167
all 13168
spec 13160 137 13154
row 13164 12981 13169 13170
kc 1197 6971
+ 13007 28
= 13173 13141
spec 13168 28 13164
row 13172 12981 13174 13175
kc 1200 6973
= 13173 13009
+ 13165 137
= 13179 7
subst 13180 13141 13009 13146 13172
row 13177 12981 13178 13181
kc 1197 6973
row 13183 12981 1097 1195
kc 1200 6976
spec 1096 137 13183
row 13185 12981 13018 13186
kc 1197 6976
spec 13017 13003 13185
row 13188 12981 13023 13189
kc 1200 6978
row 13191 12981 1052 1195
kc 1197 6978
spec 1051 134 13191
row 13193 12981 13077 13194
kc 1200 6981
spec 13076 7 13193
row 13196 12981 13081 13197
kc 1197 6981
= 139 139
refl 139
law 13201
row 13199 12981 13200 13202
kc 1200 6984
= 139 13022
+ 133 264
= 13206 970
subst 13207 138 13003 13196 13199
row 13204 12981 13205 13208
kc 1197 6984
= 139 13007
= 13206 7
subst 13212 13022 13007 13188 13204
row 13210 12981 13211 13213
kc 1200 6987
+ 139 28
= 13216 13216
refl 13216
law 13218
row 13215 12981 13217 13219
kc 1197 6987
= 13216 13173
+ 13206 137
+ 7 137
= 13223 13224
subst 13225 139 13007 13210 13215
row 13221 12981 13222 13226
kc 1200 6989
= 13216 13009
= 13223 7
subst 13230 13173 13009 13177 13221
row 13228 12981 13229 13231
kc 1197 6989
= 13216 150
subst 13230 13009 150 13127 13228
row 13233 12981 13234 13235
kc 1200 6992
row 13237 12981 140 1195
kc 1197 6992
+ 136 28
= 13240 13240
refl 13240
law 13242
row 13239 12981 13241 13243
kc 1200 6994
= 13240 13216
+ 12948 137
= 13247 13224
subst 13248 136 139 13237 13239
row 13245 12981 13246 13249
kc 1197 6994
= 13240 150
= 13247 7
subst 13253 13216 150 13233 13245
row 13251 12981 13252 13254
kc 1200 6997
row 13256 12981 1097 1195
kc 1197 6997
+ 134 7
+ 7 134
= 13259 13260
all 13261
spec 1096 133 13256
row 13258 12981 13262 13263
kc 1200 7000
= 147 624
spec 13261 28 13258
row 13265 12981 13266 13267
kc 1197 7000
* 8 134
+ 13270 147
= 13271 13271
refl 13271
law 13273
row 13269 12981 13272 13274
kc 1200 7003
+ 13270 624
= 13271 13277
* 28 263
+ 13279 12914
+ 13279 7
= 13280 13281
subst 13282 147 624 13265 13269
row 13276 12981 13278 13283
kc 1197 7003
row 13285 12981 1094 1195
kc 1200 7006
* 137 12934
+ 13288 8
+ 13289 7
+ 13288 811
= 13290 13291
all 13292
all 13293
spec 1093 13270 13285
row 13287 12981 13294 13295
kc 1197 7006
+ 13279 134
+ 13298 7
+ 13279 13259
= 13299 13300
all 13301
spec 13293 133 13287
row 13297 12981 13302 13303
kc 1200 7008
+ 13270 133
+ 13306 28
= 13307 13271
spec 13301 28 13297
row 13305 12981 13308 13309
kc 1197 7008
= 13307 13277
+ 13298 137
= 13313 7
subst 13314 13271 13277 13276 13305
row 13311 12981 13312 13315
kc 1200 7010
row 13317 12981 1097 1195
kc 1197 7010
spec 1096 133 13317
row 13319 12981 13262 13320
kc 1200 7013
+ 133 13270
= 13323 13306
spec 13261 13270 13319
row 13322 12981 13324 13325
kc 1197 7013
row 13327 12981 1052 1195
kc 1200 7015
spec 1051 134 13327
row 13329 12981 13077 13330
kc 1197 7015
= 135 13270
spec 13076 8 13329
row 13332 12981 13333 13334
kc 1200 7018
= 136 136
refl 136
law 13338
row 13336 12981 13337 13339
kc 1197 7018
= 136 13323
= 12948 13259
subst 13343 135 13270 13332 13336
row 13341 12981 13342 13344
kc 1200 7020
= 136 13306
= 12948 7
subst 13348 13323 13306 13322 13341
row 13346 12981 13347 13349
kc 1197 7020
row 13351 12981 13241 13243
kc 1200 7023
= 13240 13307
subst 13248 136 13306 13346 13351
row 13353 12981 13354 13355
kc 1197 7023
= 13240 13277
subst 13253 13307 13277 13311 13353
row 13357 12981 13358 13359
kc 1200 7025
row 13361 12981 13241 13243
kc 1197 7025
= 13277 13240
= 7 13247
subst 13365 13240 13277 13357 13361
row 13363 12981 13364 13366
kc 1200 7028
row 13368 12981 1084 1195
kc 1197 7028
spec 1083 28 13368
row 13370 12981 12993 13371
kc 1200 7031
+ 137 13281
+ 13279 961
= 13374 13375
all 13376
spec 12992 13270 13370
row 13373 12981 13377 13378
kc 1197 7031
+ 28 13306
= 13381 13277
spec 13376 133 13373
row 13380 12981 13382 13383
kc 1200 7034
row 13385 12981 1097 1195
kc 1197 7034
spec 1096 133 13385
row 13387 12981 13262 13388
kc 1200 7036
spec 13261 13270 13387
row 13390 12981 13324 13391
kc 1197 7036
+ 28 13323
= 13394 13394
refl 13394
law 13396
row 13393 12981 13395 13397
kc 1200 7038
= 13394 13381
+ 134 13279
+ 137 13401
= 13402 961
subst 13403 13323 13306 13390 13393
row 13399 12981 13400 13404
kc 1197 7038
row 13406 12981 1094 1195
kc 1200 7041
spec 1093 28 13406
row 13408 12981 13046 13409
kc 1197 7041
+ 137 134
+ 13412 7
+ 137 13259
= 13413 13414
all 13415
spec 13045 133 13408
row 13411 12981 13416 13417
kc 1200 7043
+ 624 13270
= 13420 13394
spec 13415 13270 13411
row 13419 12981 13421 13422
kc 1197 7043
= 13420 13381
+ 13412 13279
= 13426 7
subst 13427 13394 13381 13399 13419
row 13424 12981 13425 13428
kc 1200 7046
= 13420 13277
subst 13427 13381 13277 13380 13424
row 13430 12981 13431 13432
kc 1197 7046
row 13434 12981 1052 1195
kc 1200 7048
spec 1051 134 13434
row 13436 12981 13077 13437
kc 1197 7048
spec 13076 8 13436
row 13439 12981 13333 13440
kc 1200 7051
= 625 625
refl 625
law 13444
row 13442 12981 13443 13445
kc 1197 7051
= 625 13420
+ 13412 12947
= 13449 13413
subst 13450 135 13270 13439 13442
row 13447 12981 13448 13451
kc 1200 7053
row 13453 12981 1097 1195
kc 1197 7053
spec 1096 133 13453
row 13455 12981 13262 13456
kc 1200 7055
spec 13261 28 13455
row 13458 12981 13266 13459
kc 1197 7055
= 148 148
refl 148
law 13463
row 13461 12981 13462 13464
kc 1200 7058
= 148 625
+ 7 12947
= 12972 13468
subst 13469 147 624 13458 13461
row 13466 12981 13467 13470
kc 1197 7058
= 148 13420
= 12972 7
subst 13474 625 13420 13447 13466
row 13472 12981 13473 13475
kc 1200 7060
= 148 13277
subst 13474 13420 13277 13430 13472
row 13477 12981 13478 13479
kc 1197 7060
= 148 13240
subst 13474 13277 13240 13363 13477
row 13481 12981 13482 13483
kc 1200 7063
subst 13474 13240 150 13251 13481
row 13485 12981 151 13486
kc 1197 7063
mp 151 12983 13485
row 13488 12981 16 13489
kc 1200 7065
intro 13488
row 13491 12969 12976 13492
kc 1197 7065
mp 12976 12971 13491
row 13494 12969 16 13495
kc 1200 7068
intro 13494
row 13497 12966 12945 13498
kc 1197 7068
mp 12945 12932 13497
row 13500 12966 16 13501
kc 1200 7070
intro 13500
row 13503 12965 141 13504
kc 1197 7070
gen 13503
row 13506 12930 142 13507
kc 1200 7073
mp 142 12929 13506
row 13509 12930 16 13510
kc 1197 7073
imp 12924 16
intro 13509
row 13512 12927 13513 13514
kc 1200 7076
dne 13512
row 13516 12927 12923 13517
kc 1197 7076
mp 12923 12913 13516
row 13519 12927 16 13520
kc 1200 7079
intro 13519
row 13522 12926 144 13523
kc 1197 7079
gen 13522
row 13525 12911 145 13526
kc 1200 7081
mp 145 12908 13525
row 13528 12911 16 13529
kc 1197 7081
imp 12909 16
intro 13528
row 13531 12910 13532 13533
kc 1200 7084
dne 13531
row 13535 12910 157 13536
kc 1197 7084
intro 13535
row 13538 1185 158 13539
kc 1200 7087
gen 13538
row 13541 1185 159 13542
kc 1197 7087
gen 13541
row 13544 1185 160 13545
kc 1200 7090
gen 13544
row 13547 1185 161 13548
kc 1197 7090
gen 13547
row 13550 1185 162 13551
kc 1200 7092
mp 162 12904 13550
row 13553 1185 1210 13554
kc 1197 7092
imp 167 1210
intro 13553
row 13556 1184 13557 13558
kc 1200 7095
imp 146 16
cc 157 1184
cc 13561 13562
row 13560 13563 157 1195
kc 1197 7095
imp 274 16
cc 12923 1184
cc 13566 13567
cc 154 13568
row 13565 13569 13566 1195
kc 1200 7098
cc 13566 13569
row 13571 13572 154 1195
kc 1197 7098
imp 12961 16
cc 12945 1184
cc 13575 13576
cc 12976 13577
cc 13575 13578
cc 151 13579
row 13574 13580 13575 1195
kc 1200 7101
cc 12960 13580
row 13582 13583 12960 1195
kc 1197 7101
imp 12952 16
spec 12959 8 13582
row 13585 13583 13586 13587
kc 1200 7103
cc 12951 13583
row 13589 13590 12951 1195
kc 1197 7103
spec 12950 7 13589
row 13592 13590 141 13593
kc 1200 7106
row 13595 13590 1073 1195
kc 1197 7106
* 12934 137
+ 263 13598
+ 7 13599
= 13600 1067
= 13599 8
imp 13601 13602
all 13603
all 13604
spec 1072 136 13595
row 13597 13590 13605 13606
kc 1200 7109
+ 7 12948
+ 7 13206
= 13609 13610
= 12948 13206
imp 13611 13612
all 13613
spec 13604 139 13597
row 13608 13590 13614 13615
kc 1197 7109
+ 28 136
+ 28 139
= 13618 13619
imp 13620 140
spec 13613 28 13608
row 13617 13590 13621 13622
kc 1200 7112
row 13624 13590 1084 1195
kc 1197 7112
spec 1083 28 13624
row 13626 13590 12993 13627
kc 1200 7114
spec 12992 13003 13626
row 13629 13590 13002 13630
kc 1197 7114
spec 13001 137 13629
row 13632 13590 13010 13633
kc 1200 7117
row 13635 13590 1097 1195
kc 1197 7117
spec 1096 137 13635
row 13637 13590 13018 13638
kc 1200 7120
spec 13017 13003 13637
row 13640 13590 13023 13641
kc 1197 7120
row 13643 13590 1052 1195
kc 1200 7123
spec 1051 134 13643
row 13645 13590 13077 13646
kc 1197 7123
spec 13076 7 13645
row 13648 13590 13081 13649
kc 1200 7125
row 13651 13590 13200 13202
kc 1197 7125
subst 13207 138 13003 13648 13651
row 13653 13590 13205 13654
kc 1200 7128
subst 13212 13022 13007 13640 13653
row 13656 13590 13211 13657
kc 1197 7128
= 13619 13619
refl 13619
law 13661
row 13659 13590 13660 13662
kc 1200 7131
= 13619 13008
+ 137 13206
= 13666 961
subst 13667 139 13007 13656 13659
row 13664 13590 13665 13668
kc 1197 7131
= 13619 13009
= 13666 7
subst 13672 13008 13009 13632 13664
row 13670 13590 13671 13673
kc 1200 7134
row 13675 13590 13660 13662
kc 1197 7134
= 13009 13619
= 7 13666
subst 13679 13619 13009 13670 13675
row 13677 13590 13678 13680
kc 1200 7136
row 13682 13590 1084 1195
kc 1197 7136
spec 1083 28 13682
row 13684 13590 12993 13685
kc 1200 7139
spec 12992 13003 13684
row 13687 13590 13002 13688
kc 1197 7139
spec 13001 137 13687
row 13690 13590 13010 13691
kc 1200 7142
row 13693 13590 1097 1195
kc 1197 7142
spec 1096 137 13693
row 13695 13590 13018 13696
kc 1200 7144
spec 13017 13003 13695
row 13698 13590 13023 13699
kc 1197 7144
row 13701 13590 13028 13030
kc 1200 7147
subst 13036 13022 13007 13698 13701
row 13703 13590 13033 13704
kc 1197 7147
row 13706 13590 1094 1195
kc 1200 7150
spec 1093 28 13706
row 13708 13590 13046 13709
kc 1197 7150
spec 13045 137 13708
row 13711 13590 13054 13712
kc 1200 7152
spec 13053 13003 13711
row 13714 13590 13059 13715
kc 1197 7152
subst 13065 13027 13008 13703 13714
row 13717 13590 13063 13718
kc 1200 7155
subst 13065 13008 13009 13690 13717
row 13720 13590 13069 13721
kc 1197 7155
row 13723 13590 1052 1195
kc 1200 7157
spec 1051 134 13723
row 13725 13590 13077 13726
kc 1197 7157
spec 13076 7 13725
row 13728 13590 13081 13729
kc 1200 7160
row 13731 13590 13085 13087
kc 1197 7160
subst 13092 138 13003 13728 13731
row 13733 13590 13090 13734
kc 1200 7163
row 13736 13590 1097 1195
kc 1197 7163
spec 1096 137 13736
row 13738 13590 13018 13739
kc 1200 7166
spec 13017 28 13738
row 13741 13590 13101 13742
kc 1197 7166
row 13744 13590 13105 13107
kc 1200 7168
subst 13113 149 578 13741 13744
row 13746 13590 13110 13747
kc 1197 7168
subst 13118 626 13058 13733 13746
row 13749 13590 13117 13750
kc 1200 7171
subst 13118 13058 13009 13720 13749
row 13752 13590 13122 13753
kc 1197 7171
= 150 13619
subst 13118 13009 13619 13677 13752
row 13755 13590 13756 13757
kc 1200 7174
row 13759 13590 151 1195
kc 1197 7174
= 148 13619
subst 13474 150 13619 13755 13759
row 13761 13590 13762 13763
kc 1200 7177
row 13765 13590 1084 1195
kc 1197 7177
spec 1083 28 13765
row 13767 13590 12993 13768
kc 1200 7179
spec 12992 13270 13767
row 13770 13590 13377 13771
kc 1197 7179
spec 13376 133 13770
row 13773 13590 13382 13774
kc 1200 7182
row 13776 13590 1097 1195
kc 1197 7182
spec 1096 133 13776
row 13778 13590 13262 13779
kc 1200 7185
spec 13261 13270 13778
row 13781 13590 13324 13782
kc 1197 7185
row 13784 13590 13395 13397
kc 1200 7188
subst 13403 13323 13306 13781 13784
row 13786 13590 13400 13787
kc 1197 7188
row 13789 13590 1094 1195
kc 1200 7190
spec 1093 28 13789
row 13791 13590 13046 13792
kc 1197 7190
spec 13045 133 13791
row 13794 13590 13416 13795
kc 1200 7193
spec 13415 13270 13794
row 13797 13590 13421 13798
kc 1197 7193
subst 13427 13394 13381 13786 13797
row 13800 13590 13425 13801
kc 1200 7196
subst 13427 13381 13277 13773 13800
row 13803 13590 13431 13804
kc 1197 7196
row 13806 13590 1052 1195
kc 1200 7199
spec 1051 134 13806
row 13808 13590 13077 13809
kc 1197 7199
spec 13076 8 13808
row 13811 13590 13333 13812
kc 1200 7201
row 13814 13590 13443 13445
kc 1197 7201
subst 13450 135 13270 13811 13814
row 13816 13590 13448 13817
kc 1200 7204
row 13819 13590 1097 1195
kc 1197 7204
spec 1096 133 13819
row 13821 13590 13262 13822
kc 1200 7207
spec 13261 28 13821
row 13824 13590 13266 13825
kc 1197 7207
row 13827 13590 13462 13464
kc 1200 7210
subst 13469 147 624 13824 13827
row 13829 13590 13467 13830
kc 1197 7210
subst 13474 625 13420 13816 13829
row 13832 13590 13473 13833
kc 1200 7212
subst 13474 13420 13277 13803 13832
row 13835 13590 13478 13836
kc 1197 7212
row 13838 13590 13462 13464
kc 1200 7215
= 13277 148
= 7 12972
subst 13842 148 13277 13835 13838
row 13840 13590 13841 13843
kc 1197 7215
row 13845 13590 1084 1195
kc 1200 7218
spec 1083 28 13845
row 13847 13590 12993 13848
kc 1197 7218
spec 12992 13270 13847
row 13850 13590 13377 13851
kc 1200 7221
spec 13376 133 13850
row 13853 13590 13382 13854
kc 1197 7221
row 13856 13590 1097 1195
kc 1200 7223
spec 1096 133 13856
row 13858 13590 13262 13859
kc 1197 7223
spec 13261 13270 13858
row 13861 13590 13324 13862
kc 1200 7226
row 13864 13590 1052 1195
kc 1197 7226
spec 1051 134 13864
row 13866 13590 13077 13867
kc 1200 7229
spec 13076 8 13866
row 13869 13590 13333 13870
kc 1197 7229
row 13872 13590 13337 13339
kc 1200 7232
subst 13343 135 13270 13869 13872
row 13874 13590 13342 13875
kc 1197 7232
subst 13348 13323 13306 13861 13874
row 13877 13590 13347 13878
kc 1200 7234
= 13618 13618
refl 13618
law 13882
row 13880 13590 13881 13883
kc 1197 7234
= 13618 13381
+ 137 12948
= 13887 961
subst 13888 136 13306 13877 13880
row 13885 13590 13886 13889
kc 1200 7237
= 13618 13277
= 13887 7
subst 13893 13381 13277 13853 13885
row 13891 13590 13892 13894
kc 1197 7237
= 13618 148
subst 13893 13277 148 13840 13891
row 13896 13590 13897 13898
kc 1200 7240
subst 13893 148 13619 13761 13896
row 13900 13590 13620 13901
kc 1197 7240
mp 13620 13617 13900
row 13903 13590 140 13904
kc 1200 7242
mp 140 13592 13903
row 13906 13590 16 13907
kc 1197 7242
intro 13906
row 13909 13583 12952 13910
kc 1200 7245
mp 12952 13585 13909
row 13912 13583 16 13913
kc 1197 7245
intro 13912
row 13915 13580 12961 13916
kc 1200 7247
mp 12961 13574 13915
row 13918 13580 16 13919
kc 1197 7247
intro 13918
row 13921 13579 152 13922
kc 1200 7250
gen 13921
row 13924 13572 153 13925
kc 1197 7250
mp 153 13571 13924
row 13927 13572 16 13928
kc 1200 7253
imp 13566 16
intro 13927
row 13930 13569 13931 13932
kc 1197 7253
dne 13930
row 13934 13569 274 13935
kc 1200 7256
mp 274 13565 13934
row 13937 13569 16 13938
kc 1197 7256
intro 13937
row 13940 13568 155 13941
kc 1200 7259
gen 13940
row 13943 13563 156 13944
kc 1197 7259
mp 156 13560 13943
row 13946 13563 16 13947
kc 1200 7262
imp 13561 16
intro 13946
row 13949 13562 13950 13951
kc 1197 7262
dne 13949
row 13953 13562 146 13954
kc 1200 7264
intro 13953
row 13956 1184 163 13957
kc 1197 7264
gen 13956
row 13959 1184 164 13960
kc 1200 7267
gen 13959
row 13962 1184 165 13963
kc 1197 7267
gen 13962
row 13965 1184 166 13966
kc 1200 7269
gen 13965
row 13968 1184 167 13969
kc 1197 7269
mp 167 13556 13968
row 13971 1184 1210 13972
kc 1200 7272
imp 183 1210
intro 13971
row 13974 1183 13975 13976
kc 1197 7272
cc 180 1183
row 13978 13979 180 1195
kc 1200 7275
cc 176 13979
cc 124 13982
row 13981 13983 124 1195
kc 1197 7275
cc 120 13983
cc 840 13986
row 13985 13987 843 1195
kc 1200 7278
spec 842 7 13985
row 13989 13987 842 13990
kc 1197 7278
cc 838 13987
cc 839 13993
row 13992 13994 840 1195
kc 1200 7281
row 13996 13994 839 1195
kc 1197 7281
mp 839 13992 13996
row 13998 13994 16 13999
kc 1200 7284
intro 13998
row 14001 13993 840 14002
kc 1197 7284
intro 14001
row 14004 13987 841 14005
kc 1200 7286
mp 841 13989 14004
row 14007 13987 16 14008
kc 1197 7286
imp 840 16
intro 14007
row 14010 13986 14011 14012
kc 1200 7289
dne 14010
row 14014 13986 839 14015
kc 1197 7289
row 14017 13986 792 1195
kc 1200 7291
spec 791 3 14017
row 14019 13986 12719 14020
kc 1197 7291
spec 12718 7 14019
row 14022 13986 12718 14023
kc 1200 7294
row 14025 13986 537 1195
kc 1197 7294
spec 536 3 14025
row 14027 13986 12391 14028
kc 1200 7297
spec 12390 7 14027
row 14030 13986 12390 14031
kc 1197 7297
+ 133 83
= 168 14034
imp 14035 16
all 14036
imp 14037 16
imp 14038 16
all 14039
imp 14040 16
imp 12273 176
imp 14041 14042
all 14043
spec 12389 8 14030
row 14033 13986 14044 14045
kc 1200 7300
= 168 12420
imp 14048 16
all 14049
imp 14050 16
imp 14051 16
all 14052
imp 14053 16
imp 14054 12477
imp 12547 14055
spec 14043 1 14033
row 14047 13986 14056 14057
kc 1197 7300
row 14059 13986 789 1195
kc 1200 7303
spec 788 3 14059
row 14061 13986 12550 14062
kc 1197 7303
= 12470 14034
imp 14065 16
all 14066
imp 14067 16
imp 14068 16
all 14069
imp 14070 16
imp 12273 14071
all 14072
spec 12549 8 14061
row 14064 13986 14073 14074
kc 1200 7306
spec 14072 7 14064
row 14076 13986 12548 14077
kc 1197 7306
row 14079 13986 176 1195
kc 1200 7308
mp 176 14076 14079
row 14081 13986 12547 14082
kc 1197 7308
mp 12547 14047 14081
row 14084 13986 14055 14085
kc 1200 7311
row 14087 13986 623 1195
kc 1197 7311
spec 622 3 14087
row 14089 13986 12479 14090
kc 1200 7313
= 83 28
imp 14093 16
all 14094
imp 14095 16
imp 14096 14054
spec 12478 8 14089
row 14092 13986 14097 14098
kc 1197 7313
imp 120 14096
imp 14101 16
cc 14102 13986
row 14100 14103 843 1195
kc 1200 7316
imp 14096 120
imp 14106 16
imp 14101 14107
imp 14108 16
spec 842 8 14100
row 14105 14103 14109 14110
kc 1197 7316
cc 14101 14103
cc 14106 14113
row 14112 14114 14102 1195
kc 1200 7319
row 14116 14114 14101 1195
kc 1197 7319
mp 14101 14112 14116
row 14118 14114 16 14119
kc 1200 7322
intro 14118
row 14121 14113 14107 14122
kc 1197 7322
intro 14121
row 14124 14103 14108 14125
kc 1200 7325
mp 14108 14105 14124
row 14127 14103 16 14128
kc 1197 7325
imp 14102 16
intro 14127
row 14130 13986 14131 14132
kc 1200 7328
dne 14130
row 14134 13986 14101 14135
kc 1197 7328
row 14137 13986 120 1195
kc 1200 7330
mp 120 14134 14137
row 14139 13986 14096 14140
kc 1197 7330
mp 14096 14092 14139
row 14142 13986 14054 14143
kc 1200 7333
mp 14054 14084 14142
row 14145 13986 12477 14146
kc 1197 7333
mp 12477 14022 14145
row 14148 13986 837 14149
kc 1200 7335
mp 837 14014 14148
row 14151 13986 104 14152
kc 1197 7335
intro 14151
row 14154 13983 121 14155
kc 1200 7338
mp 121 13981 14154
row 14157 13983 123 14158
kc 1197 7338
cc 104 13983
cc 14107 14161
row 14160 14162 843 1195
kc 1200 7341
spec 842 8 14160
row 14164 14162 14109 14165
kc 1197 7341
cc 14101 14162
cc 14106 14168
row 14167 14169 14107 1195
kc 1200 7344
row 14171 14169 14106 1195
kc 1197 7344
mp 14106 14167 14171
row 14173 14169 16 14174
kc 1200 7347
intro 14173
row 14176 14168 14107 14177
kc 1197 7347
intro 14176
row 14179 14162 14108 14180
kc 1200 7350
mp 14108 14164 14179
row 14182 14162 16 14183
kc 1197 7350
imp 14107 16
intro 14182
row 14185 14161 14186 14187
kc 1200 7352
dne 14185
row 14189 14161 14106 14190
kc 1197 7352
row 14192 14161 792 1195
kc 1200 7355
spec 791 3 14192
row 14194 14161 12719 14195
kc 1197 7355
imp 14054 14096
spec 12718 8 14194
row 14197 14161 14198 14199
kc 1200 7357
row 14201 14161 537 1195
kc 1197 7357
spec 536 3 14201
row 14203 14161 12391 14204
kc 1200 7360
= 12355 169
imp 14207 16
all 14208
imp 14209 16
imp 14210 16
all 14211
imp 14212 16
imp 176 14213
imp 12362 14214
all 14215
all 14216
spec 12390 8 14203
row 14206 14161 14217 14218
kc 1197 7360
spec 14216 7 14206
row 14220 14161 12389 14221
kc 1200 7363
imp 12477 14054
imp 176 14224
spec 12388 1 14220
row 14223 14161 14225 14226
kc 1197 7363
row 14228 14161 789 1195
kc 1200 7366
spec 788 3 14228
row 14230 14161 12550 14231
kc 1197 7366
spec 12549 7 14230
row 14233 14161 12549 14234
kc 1200 7369
imp 12547 176
spec 12548 8 14233
row 14236 14161 14237 14238
kc 1197 7369
row 14240 14161 789 1195
kc 1200 7372
spec 788 3 14240
row 14242 14161 12550 14243
kc 1197 7372
spec 12549 8 14242
row 14245 14161 14073 14246
kc 1200 7374
spec 14072 7 14245
row 14248 14161 12548 14249
kc 1197 7374
row 14251 14161 176 1195
kc 1200 7377
mp 176 14248 14251
row 14253 14161 12547 14254
kc 1197 7377
mp 12547 14236 14253
row 14256 14161 176 14257
kc 1200 7379
mp 176 14223 14256
row 14259 14161 14224 14260
kc 1197 7379
row 14262 14161 623 1195
kc 1200 7382
spec 622 3 14262
row 14264 14161 12479 14265
kc 1197 7382
spec 12478 7 14264
row 14267 14161 12478 14268
kc 1200 7385
imp 838 16
cc 14271 14161
row 14270 14272 843 1195
kc 1197 7385
spec 842 7 14270
row 14274 14272 842 14275
kc 1200 7388
cc 838 14272
cc 839 14278
row 14277 14279 14271 1195
kc 1197 7388
row 14281 14279 838 1195
kc 1200 7391
mp 838 14277 14281
row 14283 14279 16 14284
kc 1197 7391
intro 14283
row 14286 14278 840 14287
kc 1200 7394
intro 14286
row 14289 14272 841 14290
kc 1197 7394
mp 841 14274 14289
row 14292 14272 16 14293
kc 1200 7396
imp 14271 16
intro 14292
row 14295 14161 14296 14297
kc 1197 7396
dne 14295
row 14299 14161 838 14300
kc 1200 7399
row 14302 14161 104 1195
kc 1197 7399
mp 104 14299 14302
row 14304 14161 837 14305
kc 1200 7402
mp 837 14267 14304
row 14307 14161 12477 14308
kc 1197 7402
mp 12477 14259 14307
row 14310 14161 14054 14311
kc 1200 7407
mp 14054 14197 14310
row 14313 14161 14096 14314
kc 1197 7407
mp 14096 14189 14313
row 14316 14161 120 14317
kc 1200 7409
intro 14316
row 14319 13983 122 14320
kc 1197 7409
mp 122 14157 14319
row 14322 13983 16 14323
kc 1200 7412
intro 14322
row 14325 13982 125 14326
kc 1197 7412
intro 14325
row 14328 13979 177 14329
kc 1200 7415
mp 177 13978 14328
row 14331 13979 179 14332
kc 1197 7415
imp 176 16
cc 125 13979
cc 14335 14336
cc 194 14337
row 14334 14338 14335 1195
kc 1200 7420
row 14340 14338 537 1195
kc 1197 7420
spec 536 3 14340
row 14342 14338 12391 14343
kc 1200 7422
spec 12390 8 14342
row 14345 14338 14217 14346
kc 1197 7422
+ 2 83
= 12266 14349
imp 14350 16
all 14351
imp 14352 16
imp 14353 16
all 14354
imp 14355 16
+ 2 9
= 14357 169
imp 14358 16
all 14359
imp 14360 16
imp 14361 16
all 14362
imp 14363 16
imp 14364 12273
imp 14356 14365
all 14366
spec 14216 2 14345
row 14348 14338 14367 14368
kc 1200 7425
= 168 14349
imp 14371 16
all 14372
imp 14373 16
imp 14374 16
all 14375
imp 14376 16
imp 14364 176
imp 14377 14378
spec 14366 7 14348
row 14370 14338 14379 14380
kc 1197 7425
imp 14377 16
cc 14383 14338
row 14382 14384 664 1195
kc 1200 7428
imp 384 16
all 14387
imp 14388 16
all 14389
spec 663 8 14382
row 14386 14384 14390 14391
kc 1197 7428
imp 225 16
all 14394
imp 14395 16
spec 14389 3 14386
row 14393 14384 14396 14397
kc 1200 7433
imp 14356 16
imp 12277 16
imp 12338 16
imp 12277 120
imp 120 12277
imp 14404 16
imp 14403 14405
imp 14406 16
imp 12338 14407
imp 14407 12338
imp 14409 16
imp 14408 14410
cc 14411 1183
cc 14407 14412
cc 14402 14413
cc 14401 14414
cc 14400 14415
cc 225 14416
row 14399 14417 14400 1195
kc 1197 7433
imp 203 363
= 214 133
imp 14421 16
all 14422
imp 14423 16
imp 14424 16
imp 213 14425
imp 14426 16
imp 209 14427
imp 14428 16
imp 14420 14429
imp 14430 16
imp 14431 43
all 14432
imp 14401 14433
imp 14434 16
cc 14435 14417
row 14419 14436 337 1195
kc 1200 7435
imp 14433 14401
imp 14439 16
imp 14434 14440
imp 14441 16
spec 336 28 14419
row 14438 14436 14442 14443
kc 1197 7435
cc 14434 14436
cc 14439 14446
row 14445 14447 14435 1195
kc 1200 7438
row 14449 14447 14434 1195
kc 1197 7438
mp 14434 14445 14449
row 14451 14447 16 14452
kc 1200 7440
intro 14451
row 14454 14446 14440 14455
kc 1197 7440
intro 14454
row 14457 14436 14441 14458
kc 1200 7443
mp 14441 14438 14457
row 14460 14436 16 14461
kc 1197 7443
imp 14435 16
intro 14460
row 14463 14417 14464 14465
kc 1200 7445
dne 14463
row 14467 14417 14434 14468
kc 1197 7445
row 14470 14417 14401 1195
kc 1200 7448
mp 14401 14467 14470
row 14472 14417 14433 14473
kc 1197 7448
spec 14432 7 14472
row 14475 14417 226 14476
kc 1200 7450
row 14478 14417 225 1195
kc 1197 7450
mp 225 14475 14478
row 14480 14417 43 14481
kc 1200 7453
row 14483 14417 789 1195
kc 1197 7453
spec 788 3 14483
row 14485 14417 12550 14486
kc 1200 7456
spec 12549 7 14485
row 14488 14417 12549 14489
kc 1197 7456
imp 14071 12273
spec 12548 28 14488
row 14491 14417 14492 14493
kc 1200 7458
row 14495 14417 704 1195
kc 1197 7458
= 7 133
imp 362 14498
= 373 134
imp 14500 16
all 14501
imp 14502 16
imp 14503 16
imp 372 14504
imp 14505 16
imp 368 14506
imp 14507 16
imp 14499 14508
imp 14509 16
+ 263 505
= 504 14511
imp 14512 16
all 14513
imp 14514 16
imp 14515 16
all 14516
imp 14517 16
imp 14510 14518
all 14519
all 14520
spec 703 28 14495
row 14497 14417 14521 14522
kc 1200 7466
+ 134 83
= 12470 14525
imp 14526 16
all 14527
imp 14528 16
imp 14529 16
all 14530
imp 14531 16
imp 14431 14532
all 14533
spec 14520 3 14497
row 14524 14417 14534 14535
kc 1197 7466
imp 225 14071
spec 14533 7 14524
row 14537 14417 14538 14539
kc 1200 7469
row 14541 14417 225 1195
kc 1197 7469
mp 225 14537 14541
row 14543 14417 14071 14544
kc 1200 7474
mp 14071 14491 14543
row 14546 14417 12273 14547
kc 1197 7474
subst 14213 7 2 14480 14546
row 14549 14417 14356 14550
kc 1200 7480
mp 14356 14399 14549
row 14552 14417 16 14553
kc 1197 7480
intro 14552
row 14555 14416 14394 14556
kc 1200 7486
gen 14555
row 14558 14384 14395 14559
kc 1197 7486
mp 14395 14393 14558
row 14561 14384 16 14562
kc 1200 7492
imp 14383 16
intro 14561
row 14564 14338 14565 14566
kc 1197 7492
dne 14564
row 14568 14338 14377 14569
kc 1200 7494
mp 14377 14370 14568
row 14571 14338 14378 14572
kc 1197 7494
row 14574 14338 789 1195
kc 1200 7497
spec 788 3 14574
row 14576 14338 12550 14577
kc 1197 7497
spec 12549 7 14576
row 14579 14338 12549 14580
kc 1200 7499
= 12470 14349
imp 14583 16
all 14584
imp 14585 16
imp 14586 16
all 14587
imp 14588 16
imp 14589 14364
spec 12548 2 14579
row 14582 14338 14590 14591
kc 1197 7499
imp 14589 16
cc 14594 14338
row 14593 14595 664 1195
kc 1200 7502
spec 663 7 14593
row 14597 14595 663 14598
kc 1197 7502
imp 240 16
all 14601
imp 14602 16
spec 662 3 14597
row 14600 14595 14603 14604
kc 1200 7504
cc 14383 14415
cc 240 14607
row 14606 14608 14383 1195
kc 1197 7504
imp 194 227
imp 14611 16
cc 14612 14608
row 14610 14613 337 1195
kc 1200 7507
imp 227 194
imp 14616 16
imp 14611 14617
imp 14618 16
spec 336 8 14610
row 14615 14613 14619 14620
kc 1197 7507
cc 14611 14613
cc 14616 14623
row 14622 14624 14612 1195
kc 1200 7509
row 14626 14624 14611 1195
kc 1197 7509
mp 14611 14622 14626
row 14628 14624 16 14629
kc 1200 7512
intro 14628
row 14631 14623 14617 14632
kc 1197 7512
intro 14631
row 14634 14613 14618 14635
kc 1200 7515
mp 14618 14615 14634
row 14637 14613 16 14638
kc 1197 7515
imp 14612 16
intro 14637
row 14640 14608 14641 14642
kc 1200 7517
dne 14640
row 14644 14608 14611 14645
kc 1197 7517
cc 120 14608
row 14647 14648 14401 1195
kc 1200 7520
cc 14405 14648
row 14650 14651 14407 1195
kc 1197 7520
cc 14403 14651
cc 14404 14654
row 14653 14655 14405 1195
kc 1200 7523
row 14657 14655 14404 1195
kc 1197 7523
mp 14404 14653 14657
row 14659 14655 16 14660
kc 1200 7526
intro 14659
row 14662 14654 14405 14663
kc 1197 7526
intro 14662
row 14665 14651 14406 14666
kc 1200 7529
mp 14406 14650 14665
row 14668 14651 16 14669
kc 1197 7529
imp 14405 16
intro 14668
row 14671 14648 14672 14673
kc 1200 7535
dne 14671
row 14675 14648 14404 14676
kc 1197 7535
row 14678 14648 120 1195
kc 1200 7542
mp 120 14675 14678
row 14680 14648 12277 14681
kc 1197 7542
mp 12277 14647 14680
row 14683 14648 16 14684
kc 1200 7547
intro 14683
row 14686 14608 194 14687
kc 1197 7547
mp 194 14644 14686
row 14689 14608 227 14690
kc 1200 7549
spec 226 7 14689
row 14692 14608 241 14693
kc 1197 7549
row 14695 14608 240 1195
kc 1200 7552
mp 240 14692 14695
row 14697 14608 43 14698
kc 1197 7552
row 14700 14608 789 1195
kc 1200 7555
spec 788 3 14700
row 14702 14608 12550 14703
kc 1197 7555
spec 12549 7 14702
row 14705 14608 12549 14706
kc 1200 7560
spec 12548 8 14705
row 14708 14608 14237 14709
kc 1197 7560
row 14711 14608 704 1195
kc 1200 7566
+ 134 505
= 504 14714
imp 14715 16
all 14716
imp 14717 16
imp 14718 16
all 14719
imp 14720 16
imp 384 14721
all 14722
all 14723
spec 703 8 14711
row 14713 14608 14724 14725
kc 1197 7566
all 14538
spec 14723 3 14713
row 14727 14608 14728 14729
kc 1200 7570
imp 240 12547
spec 14538 7 14727
row 14731 14608 14732 14733
kc 1197 7570
row 14735 14608 240 1195
kc 1200 7576
mp 240 14731 14735
row 14737 14608 12547 14738
kc 1197 7576
mp 12547 14708 14737
row 14740 14608 176 14741
kc 1200 7582
subst 12273 7 2 14697 14740
row 14743 14608 14377 14744
kc 1197 7582
mp 14377 14606 14743
row 14746 14608 16 14747
kc 1200 7584
intro 14746
row 14749 14607 14601 14750
kc 1197 7584
gen 14749
row 14752 14595 14602 14753
kc 1200 7587
mp 14602 14600 14752
row 14755 14595 16 14756
kc 1197 7587
imp 14594 16
intro 14755
row 14758 14338 14759 14760
kc 1200 7589
dne 14758
row 14762 14338 14589 14763
kc 1197 7589
mp 14589 14582 14762
row 14765 14338 14364 14766
kc 1200 7592
mp 14364 14571 14765
row 14768 14338 176 14769
kc 1197 7592
mp 176 14334 14768
row 14771 14338 16 14772
kc 1200 7594
imp 194 16
intro 14771
row 14774 14337 14775 14776
kc 1197 7594
cc 120 14337
row 14778 14779 14335 1195
kc 1200 7597
row 14781 14779 537 1195
kc 1197 7597
spec 536 3 14781
row 14783 14779 12391 14784
kc 1200 7599
spec 12390 8 14783
row 14786 14779 14217 14787
kc 1197 7599
= 12266 12420
imp 14790 16
all 14791
imp 14792 16
imp 14793 16
all 14794
imp 14795 16
imp 12435 12273
imp 14796 14797
all 14798
spec 14216 1 14786
row 14789 14779 14799 14800
kc 1200 7602
imp 12435 176
imp 14054 14803
spec 14798 7 14789
row 14802 14779 14804 14805
kc 1197 7602
row 14807 14779 623 1195
kc 1200 7605
spec 622 3 14807
row 14809 14779 12479 14810
kc 1197 7605
spec 12478 8 14809
row 14812 14779 14097 14813
kc 1200 7607
cc 14102 14779
row 14815 14816 843 1195
kc 1197 7607
spec 842 8 14815
row 14818 14816 14109 14819
kc 1200 7610
cc 14101 14816
cc 14106 14822
row 14821 14823 14102 1195
kc 1197 7610
row 14825 14823 14101 1195
kc 1200 7613
mp 14101 14821 14825
row 14827 14823 16 14828
kc 1197 7613
intro 14827
row 14830 14822 14107 14831
kc 1200 7616
intro 14830
row 14833 14816 14108 14834
kc 1197 7616
mp 14108 14818 14833
row 14836 14816 16 14837
kc 1200 7619
intro 14836
row 14839 14779 14131 14840
kc 1197 7619
dne 14839
row 14842 14779 14101 14843
kc 1200 7625
row 14845 14779 120 1195
kc 1197 7625
mp 120 14842 14845
row 14847 14779 14096 14848
kc 1200 7632
mp 14096 14812 14847
row 14850 14779 14054 14851
kc 1197 7632
mp 14054 14802 14850
row 14853 14779 14803 14854
kc 1200 7637
row 14856 14779 789 1195
kc 1197 7637
spec 788 3 14856
row 14858 14779 12550 14859
kc 1200 7639
spec 12549 7 14858
row 14861 14779 12549 14862
kc 1197 7639
imp 12477 12435
spec 12548 1 14861
row 14864 14779 14865 14866
kc 1200 7642
row 14868 14779 623 1195
kc 1197 7642
spec 622 3 14868
row 14870 14779 12479 14871
kc 1200 7645
spec 12478 7 14870
row 14873 14779 12478 14874
kc 1197 7645
cc 14271 14779
row 14876 14877 843 1195
kc 1200 7650
spec 842 7 14876
row 14879 14877 842 14880
kc 1197 7650
cc 838 14877
cc 839 14883
row 14882 14884 14271 1195
kc 1200 7656
row 14886 14884 838 1195
kc 1197 7656
mp 838 14882 14886
row 14888 14884 16 14889
kc 1200 7660
intro 14888
row 14891 14883 840 14892
kc 1197 7660
intro 14891
row 14894 14877 841 14895
kc 1200 7666
mp 841 14879 14894
row 14897 14877 16 14898
kc 1197 7666
intro 14897
row 14900 14779 14296 14901
kc 1200 7672
dne 14900
row 14903 14779 838 14904
kc 1197 7672
imp 121 16
cc 14907 14779
row 14906 14908 125 1195
kc 1200 7674
cc 121 14908
cc 122 14911
row 14910 14912 14907 1195
kc 1197 7674
row 14914 14912 121 1195
kc 1200 7677
mp 121 14910 14914
row 14916 14912 16 14917
kc 1197 7677
intro 14916
row 14919 14911 123 14920
kc 1200 7679
intro 14919
row 14922 14908 124 14923
kc 1197 7679
mp 124 14906 14922
row 14925 14908 16 14926
kc 1200 7682
imp 14907 16
intro 14925
row 14928 14779 14929 14930
kc 1197 7682
dne 14928
row 14932 14779 121 14933
kc 1200 7684
row 14935 14779 120 1195
kc 1197 7684
mp 120 14932 14935
row 14937 14779 104 14938
kc 1200 7687
mp 104 14903 14937
row 14940 14779 837 14941
kc 1197 7687
mp 837 14873 14940
row 14943 14779 12477 14944
kc 1200 7689
mp 12477 14864 14943
row 14946 14779 12435 14947
kc 1197 7689
mp 12435 14853 14946
row 14949 14779 176 14950
kc 1200 7692
mp 176 14778 14949
row 14952 14779 16 14953
kc 1197 7692
intro 14952
row 14955 14337 194 14956
kc 1200 7695
mp 194 14774 14955
row 14958 14337 16 14959
kc 1197 7695
imp 14335 16
intro 14958
row 14961 14336 14962 14963
kc 1200 7697
dne 14961
row 14965 14336 176 14966
kc 1197 7697
intro 14965
row 14968 13979 178 14969
kc 1200 7700
mp 178 14331 14968
row 14971 13979 16 14972
kc 1197 7700
intro 14971
row 14974 1183 181 14975
kc 1200 7703
gen 14974
row 14977 1183 182 14978
kc 1197 7703
gen 14977
row 14980 1183 183 14981
kc 1200 7706
mp 183 13974 14980
row 14983 1183 1210 14984
kc 1197 7706
imp 188 1210
intro 14983
row 14986 1182 14987 14988
kc 1200 7709
imp 203 43
= 214 2
imp 14992 16
all 14993
imp 14994 16
imp 14995 16
imp 213 14996
imp 14997 16
imp 209 14998
imp 14999 16
imp 14991 15000
imp 15001 16
imp 15002 43
all 15003
imp 15004 188
imp 15005 16
cc 15006 1182
row 14990 15007 337 1195
kc 1197 7709
imp 188 15004
imp 15010 15006
imp 15011 16
spec 336 2 14990
row 15009 15007 15012 15013
kc 1200 7715
cc 15010 15007
cc 15005 15016
row 15015 15017 15006 1195
kc 1197 7715
row 15019 15017 15005 1195
kc 1200 7722
mp 15005 15015 15019
row 15021 15017 16 15022
kc 1197 7722
intro 15021
row 15024 15016 15006 15025
kc 1200 7727
intro 15024
row 15027 15007 15011 15028
kc 1197 7727
mp 15011 15009 15027
row 15030 15007 16 15031
kc 1200 7729
imp 15006 16
intro 15030
row 15033 1182 15034 15035
kc 1197 7729
dne 15033
row 15037 1182 15005 15038
kc 1200 7732
row 15040 1182 391 1195
kc 1197 7732
+ 2 189
= 15043 348
imp 15044 16
all 15045
imp 15046 16
imp 15047 16
all 15048
imp 15049 16
imp 362 43
= 373 2
imp 15052 16
all 15053
imp 15054 16
imp 15055 16
imp 372 15056
imp 15057 16
imp 368 15058
imp 15059 16
imp 15051 15060
imp 15061 16
imp 15062 204
all 15063
imp 361 15064
imp 15050 15065
all 15066
all 15067
spec 390 2 15040
row 15042 1182 15068 15069
kc 1200 7735
+ 2 347
= 15043 15072
imp 15073 16
all 15074
imp 15075 16
imp 15076 16
all 15077
imp 15078 16
= 5774 8
imp 15080 16
all 15081
imp 15082 16
imp 15062 43
all 15084
imp 15083 15085
imp 15079 15086
all 15087
spec 15067 2 15042
row 15071 1182 15088 15089
kc 1197 7735
= 14357 14349
imp 15092 16
all 15093
imp 15094 16
imp 15095 16
all 15096
imp 15097 16
= 5774 3
imp 15099 16
all 15100
imp 15101 16
imp 15102 15004
imp 15098 15103
spec 15087 3 15071
row 15091 1182 15104 15105
kc 1200 7740
row 15107 1182 515 1195
kc 1197 7740
= 12470 169
imp 15110 16
all 15111
imp 15112 16
imp 15113 16
all 15114
imp 15115 16
all 15116
spec 514 3 15107
row 15109 1182 15117 15118
kc 1200 7746
spec 15116 2 15109
row 15120 1182 15098 15121
kc 1197 7746
mp 15098 15091 15120
row 15123 1182 15103 15124
kc 1200 7750
cc 15101 1182
row 15126 15127 15101 1195
kc 1197 7750
+ 3 1
= 15130 3
imp 15131 16
spec 15100 1 15126
row 15129 15127 15132 15133
kc 1200 7752
row 15135 15127 2797 2799
kc 1197 7752
row 15137 15127 2803 2805
kc 1200 7755
subst 2809 2796 2 15135 15137
row 15139 15127 2808 15140
kc 1197 7755
row 15142 15127 2813 2815
kc 1200 7757
subst 2819 2802 3 15139 15142
row 15144 15127 2818 15145
kc 1197 7757
row 15147 15127 2823 2825
kc 1200 7760
subst 2829 1790 3 15144 15147
row 15149 15127 2828 15150
kc 1197 7760
= 3 3
refl 3
law 15154
row 15152 15127 15153 15155
kc 1200 7762
= 7 3
subst 15158 3 1790 15149 15152
row 15157 15127 2818 15159
kc 1197 7762
row 15161 15127 2759 2761
kc 1200 7765
row 15163 15127 2797 2799
kc 1197 7765
row 15165 15127 2803 2805
kc 1200 7767
subst 2809 2796 2 15163 15165
row 15167 15127 2808 15168
kc 1197 7767
row 15170 15127 2813 2815
kc 1200 7770
subst 2819 2802 3 15167 15170
row 15172 15127 2818 15173
kc 1197 7770
row 15175 15127 2823 2825
kc 1200 7773
subst 2829 1790 3 15172 15175
row 15177 15127 2828 15178
kc 1197 7773
= 15130 15130
refl 15130
law 15182
row 15180 15127 15181 15183
kc 1200 7775
= 15130 2758
+ 7 1
= 15130 15187
subst 15188 3 1790 15177 15180
row 15185 15127 15186 15189
kc 1197 7775
= 15130 1790
= 15130 7
subst 15193 2758 1790 15161 15185
row 15191 15127 15192 15194
kc 1200 7778
subst 15193 1790 3 15157 15191
row 15196 15127 15131 15197
kc 1197 7778
mp 15131 15129 15196
row 15199 15127 16 15200
kc 1200 7781
intro 15199
row 15202 1182 15102 15203
kc 1197 7781
mp 15102 15123 15202
row 15205 1182 15004 15206
kc 1200 7784
mp 15004 15037 15205
row 15208 1182 188 15209
kc 1197 7784
mp 188 14986 15208
row 15211 1182 1210 15212
kc 1200 7787
imp 202 1210
intro 15211
row 15214 1181 15215 15216
kc 1197 7787
cc 199 1181
row 15218 15219 199 1195
kc 1200 7789
imp 193 16
imp 258 15222
imp 15223 16
cc 193 15219
cc 194 15225
cc 105 15226
cc 15224 15227
row 15221 15228 337 1195
kc 1197 7789
imp 15222 258
imp 15231 15224
imp 15232 16
spec 336 1025 15221
row 15230 15228 15233 15234
kc 1200 7791
cc 15231 15228
cc 15223 15237
row 15236 15238 15224 1195
kc 1197 7791
row 15240 15238 15223 1195
kc 1200 7794
mp 15223 15236 15240
row 15242 15238 16 15243
kc 1197 7794
intro 15242
row 15245 15237 15224 15246
kc 1200 7796
intro 15245
row 15248 15228 15232 15249
kc 1197 7796
mp 15232 15230 15248
row 15251 15228 16 15252
kc 1200 7799
imp 15224 16
intro 15251
row 15254 15227 15255 15256
kc 1197 7799
dne 15254
row 15258 15227 15223 15259
kc 1200 7801
row 15261 15227 262 1195
kc 1197 7801
= 7 503
imp 203 15264
= 214 286
imp 15266 16
all 15267
imp 15268 16
imp 15269 16
imp 213 15270
imp 15271 16
imp 209 15272
imp 15273 16
imp 15265 15274
imp 15275 16
imp 15276 43
all 15277
imp 242 15278
imp 14433 15279
all 15280
spec 261 8 15261
row 15263 15227 15281 15282
kc 1200 7804
spec 15280 7 15263
row 15284 15227 260 15285
kc 1197 7804
cc 14612 15227
row 15287 15288 337 1195
kc 1200 7809
spec 336 8 15287
row 15290 15288 14619 15291
kc 1197 7809
cc 14611 15288
cc 14616 15294
row 15293 15295 14612 1195
kc 1200 7814
row 15297 15295 14611 1195
kc 1197 7814
mp 14611 15293 15297
row 15299 15295 16 15300
kc 1200 7819
intro 15299
row 15302 15294 14617 15303
kc 1197 7819
intro 15302
row 15305 15288 14618 15306
kc 1200 7825
mp 14618 15290 15305
row 15308 15288 16 15309
kc 1197 7825
intro 15308
row 15311 15227 14641 15312
kc 1200 7831
dne 15311
row 15314 15227 14611 15315
kc 1197 7831
row 15317 15227 194 1195
kc 1200 7833
mp 194 15314 15317
row 15319 15227 227 15320
kc 1197 7833
mp 227 15284 15319
row 15322 15227 259 15323
kc 1200 7836
imp 332 16
cc 15326 15227
row 15325 15327 337 1195
kc 1197 7836
spec 336 7 15325
row 15329 15327 336 15330
kc 1200 7839
cc 332 15327
cc 333 15333
row 15332 15334 15326 1195
kc 1197 7839
row 15336 15334 332 1195
kc 1200 7842
mp 332 15332 15336
row 15338 15334 16 15339
kc 1197 7842
intro 15338
row 15341 15333 334 15342
kc 1200 7844
intro 15341
row 15344 15327 335 15345
kc 1197 7844
mp 335 15329 15344
row 15347 15327 16 15348
kc 1200 7847
imp 15326 16
intro 15347
row 15350 15227 15351 15352
kc 1197 7847
dne 15350
row 15354 15227 332 15355
kc 1200 7849
row 15357 15227 105 1195
kc 1197 7849
mp 105 15354 15357
row 15359 15227 242 15360
kc 1200 7852
mp 242 15322 15359
row 15362 15227 258 15363
kc 1197 7852
mp 258 15258 15362
row 15365 15227 15222 15366
kc 1200 7855
row 15368 15227 193 1195
kc 1197 7855
mp 193 15365 15368
row 15370 15227 16 15371
kc 1200 7858
intro 15370
row 15373 15226 12220 15374
kc 1197 7858
dne 15373
row 15376 15226 104 15377
kc 1200 7861
intro 15376
row 15379 15225 195 15380
kc 1197 7861
intro 15379
row 15382 15219 196 15383
kc 1200 7863
mp 196 15218 15382
row 15385 15219 198 15386
kc 1197 7863
cc 195 15219
cc 15222 15389
cc 194 15390
row 15388 15391 15222 1195
kc 1200 7865
cc 104 15391
cc 15222 15394
cc 14271 15395
row 15393 15396 843 1195
kc 1197 7865
spec 842 7 15393
row 15398 15396 842 15399
kc 1200 7868
cc 838 15396
cc 839 15402
row 15401 15403 14271 1195
kc 1197 7868
row 15405 15403 838 1195
kc 1200 7870
mp 838 15401 15405
row 15407 15403 16 15408
kc 1197 7870
intro 15407
row 15410 15402 840 15411
kc 1200 7873
intro 15410
row 15413 15396 841 15414
kc 1197 7873
mp 841 15398 15413
row 15416 15396 16 15417
kc 1200 7875
intro 15416
row 15419 15395 14296 15420
kc 1197 7875
dne 15419
row 15422 15395 838 15423
kc 1200 7878
row 15425 15395 104 1195
kc 1197 7878
mp 104 15422 15425
row 15427 15395 837 15428
kc 1200 7880
= 245 91
imp 15431 16
all 15432
imp 15433 16
imp 15434 16
imp 14401 120
imp 15434 15436
imp 15436 15434
imp 15438 16
imp 15437 15439
cc 15440 1181
cc 15436 15441
cc 15435 15442
cc 14401 15443
cc 120 15444
cc 15435 15445
cc 834 15446
row 15430 15447 15435 1195
kc 1197 7880
= 83 245
imp 15450 16
all 15451
imp 15452 16
imp 15453 15434
imp 15454 16
cc 15455 15447
row 15449 15456 843 1195
kc 1200 7883
imp 15434 15453
imp 15459 15455
imp 15460 16
spec 842 189 15449
row 15458 15456 15461 15462
kc 1197 7883
cc 15459 15456
cc 15454 15465
row 15464 15466 15455 1195
kc 1200 7886
row 15468 15466 15454 1195
kc 1197 7886
mp 15454 15464 15468
row 15470 15466 16 15471
kc 1200 7889
intro 15470
row 15473 15465 15455 15474
kc 1197 7889
intro 15473
row 15476 15456 15460 15477
kc 1200 7891
mp 15460 15458 15476
row 15479 15456 16 15480
kc 1197 7891
imp 15455 16
intro 15479
row 15482 15447 15483 15484
kc 1200 7893
dne 15482
row 15486 15447 15454 15487
kc 1197 7893
cc 15452 15447
row 15489 15490 15452 1195
kc 1200 7896
* 3 11692
= 15493 189
imp 15494 16
spec 15451 11692 15489
row 15492 15490 15495 15496
kc 1197 7896
row 15498 15490 834 1195
kc 1200 7898
* 28 83
= 15501 15501
refl 15501
law 15503
row 15500 15490 15502 15504
kc 1197 7898
= 15501 189
* 137 9
= 15508 505
subst 15509 83 8 15498 15500
row 15506 15490 15507 15510
kc 1200 7901
row 15512 15490 1052 1195
kc 1197 7901
* 7 137
= 505 15515
all 15516
spec 1051 28 15512
row 15514 15490 15517 15518
kc 1200 7903
= 347 11692
spec 15516 7 15514
row 15520 15490 15521 15522
kc 1197 7903
+ 11692 347
= 15525 15525
refl 15525
law 15527
row 15524 15490 15526 15528
kc 1200 7906
+ 11692 11692
= 15525 15531
* 8 137
+ 15533 503
+ 15533 7
= 15534 15535
subst 15536 347 11692 15520 15524
row 15530 15490 15532 15537
kc 1197 7906
row 15539 15490 1052 1195
kc 1200 7908
spec 1051 28 15539
row 15541 15490 15517 15542
kc 1197 7908
spec 15516 7 15541
row 15544 15490 15521 15545
kc 1200 7910
= 11380 11380
refl 11380
law 15549
row 15547 15490 15548 15550
kc 1197 7910
= 11380 15525
+ 503 503
+ 7 503
= 15554 15555
subst 15556 347 11692 15544 15547
row 15552 15490 15553 15557
kc 1200 7913
= 11380 15531
= 15554 7
subst 15561 15525 15531 15530 15552
row 15559 15490 15560 15562
kc 1197 7913
row 15564 15490 1048 1195
kc 1200 7915
* 133 811
+ 538 540
= 15567 15568
all 15569
all 15570
spec 1047 28 15564
row 15566 15490 15571 15572
kc 1197 7915
spec 15570 7 15566
row 15574 15490 10863 15575
kc 1200 7918
* 28 91
= 15578 11380
spec 10862 7 15574
row 15577 15490 15579 15580
kc 1197 7918
= 15578 15531
* 137 1476
= 15584 7
subst 15585 11380 15531 15559 15577
row 15582 15490 15583 15586
kc 1200 7920
row 15588 15490 1060 1195
kc 1197 7920
spec 1059 7 15588
row 15590 15490 1059 15591
kc 1200 7923
row 15593 15490 1745 1747
kc 1197 7923
subst 1753 1058 7 15590 15593
row 15595 15490 1750 15596
kc 1200 7925
row 15598 15490 1060 1195
kc 1197 7925
spec 1059 7 15598
row 15600 15490 1059 15601
kc 1200 7928
row 15603 15490 1763 1765
kc 1197 7928
subst 1771 1058 7 15600 15603
row 15605 15490 1768 15606
kc 1200 7931
subst 1776 1744 91 15595 15605
row 15608 15490 1775 15609
kc 1197 7931
row 15611 15490 1042 1195
kc 1200 7934
spec 1041 2 15611
row 15613 15490 1786 15614
kc 1197 7934
spec 1785 2 15613
row 15616 15490 1793 15617
kc 1200 7936
spec 1792 7 15616
row 15619 15490 1792 15620
kc 1197 7936
subst 1802 1762 91 15608 15619
row 15622 15490 1800 15623
kc 1200 7939
row 15625 15490 2797 2799
kc 1197 7939
row 15627 15490 2803 2805
kc 1200 7942
subst 2809 2796 2 15625 15627
row 15629 15490 2808 15630
kc 1197 7942
row 15632 15490 2813 2815
kc 1200 7945
subst 2819 2802 3 15629 15632
row 15634 15490 2818 15635
kc 1197 7945
row 15637 15490 2823 2825
kc 1200 7950
subst 2829 1790 3 15634 15637
row 15639 15490 2828 15640
kc 1197 7950
row 15642 15490 7805 7807
kc 1200 7956
subst 7811 3 1790 15639 15642
row 15644 15490 7810 15645
kc 1197 7956
subst 7816 1791 91 15622 15644
row 15647 15490 7815 15648
kc 1200 7961
row 15650 15490 15502 15504
kc 1197 7961
= 15501 15578
subst 15509 83 91 15647 15650
row 15652 15490 15653 15654
kc 1200 7965
= 15501 15531
= 15508 7
subst 15658 15578 15531 15582 15652
row 15656 15490 15657 15659
kc 1197 7965
row 15661 15490 15502 15504
kc 1200 7970
= 15531 15501
= 7 15508
subst 15665 15501 15531 15656 15661
row 15663 15490 15664 15666
kc 1197 7970
row 15668 15490 1060 1195
kc 1200 7976
* 2 11692
= 15671 11692
spec 1059 11692 15668
row 15670 15490 15672 15673
kc 1197 7976
+ 11692 15671
= 15676 15676
refl 15676
law 15678
row 15675 15490 15677 15679
kc 1200 7981
= 15676 15531
* 2 15533
+ 15533 15683
= 15684 15535
subst 15685 15671 11692 15670 15675
row 15681 15490 15682 15686
kc 1197 7981
row 15688 15490 1060 1195
kc 1200 7985
spec 1059 11692 15688
row 15690 15490 15672 15691
kc 1197 7985
+ 15671 15671
= 15694 15694
refl 15694
law 15696
row 15693 15490 15695 15697
kc 1200 7988
= 15694 15676
+ 15683 15683
+ 7 15683
= 15701 15702
subst 15703 15671 11692 15690 15693
row 15699 15490 15700 15704
kc 1197 7988
= 15694 15531
= 15701 7
subst 15708 15676 15531 15681 15699
row 15706 15490 15707 15709
kc 1200 7991
row 15711 15490 1042 1195
kc 1197 7991
spec 1041 2 15711
row 15713 15490 1786 15714
kc 1200 7994
spec 1785 2 15713
row 15716 15490 1793 15717
kc 1197 7994
* 1790 11692
= 15720 15694
spec 1792 11692 15716
row 15719 15490 15721 15722
kc 1200 7997
= 15720 15531
* 1790 15533
= 15726 7
subst 15727 15694 15531 15706 15719
row 15724 15490 15725 15728
kc 1197 7997
row 15730 15490 2797 2799
kc 1200 8000
row 15732 15490 2803 2805
kc 1197 8000
subst 2809 2796 2 15730 15732
row 15734 15490 2808 15735
kc 1200 8003
row 15737 15490 2813 2815
kc 1197 8003
subst 2819 2802 3 15734 15737
row 15739 15490 2818 15740
kc 1200 8006
row 15742 15490 2823 2825
kc 1197 8006
subst 2829 1790 3 15739 15742
row 15744 15490 2828 15745
kc 1200 8009
= 15493 15493
refl 15493
law 15749
row 15747 15490 15748 15750
kc 1197 8009
= 15493 15720
* 3 15533
* 7 15533
= 15754 15755
subst 15756 3 1790 15744 15747
row 15752 15490 15753 15757
kc 1200 8013
= 15493 15531
= 15754 7
subst 15761 15720 15531 15724 15752
row 15759 15490 15760 15762
kc 1197 8013
= 15493 15501
subst 15761 15531 15501 15663 15759
row 15764 15490 15765 15766
kc 1200 8016
subst 15761 15501 189 15506 15764
row 15768 15490 15494 15769
kc 1197 8016
mp 15494 15492 15768
row 15771 15490 16 15772
kc 1200 8019
intro 15771
row 15774 15447 15453 15775
kc 1197 8019
mp 15453 15486 15774
row 15777 15447 15434 15778
kc 1200 8022
mp 15434 15430 15777
row 15780 15447 16 15781
kc 1197 8022
intro 15780
row 15783 15446 835 15784
kc 1200 8025
gen 15783
row 15786 15395 836 15787
kc 1197 8025
mp 836 15427 15786
row 15789 15395 16 15790
kc 1200 8028
imp 15222 16
intro 15789
row 15792 15394 15793 15794
kc 1197 8028
dne 15792
row 15796 15394 193 15797
kc 1200 8031
imp 104 193
intro 15796
row 15799 15391 15800 15801
kc 1197 8031
row 15803 15391 195 1195
kc 1200 8035
row 15805 15391 194 1195
kc 1197 8035
mp 194 15803 15805
row 15807 15391 104 15808
kc 1200 8039
mp 104 15799 15807
row 15810 15391 193 15811
kc 1197 8039
mp 193 15388 15810
row 15813 15391 16 15814
kc 1200 8042
intro 15813
row 15816 15390 14775 15817
kc 1197 8042
cc 120 15390
row 15819 15820 15222 1195
kc 1200 8047
cc 15222 15820
cc 14102 15823
row 15822 15824 843 1195
kc 1197 8047
spec 842 8 15822
row 15826 15824 14109 15827
kc 1200 8050
cc 14101 15824
cc 14106 15830
row 15829 15831 14102 1195
kc 1197 8050
row 15833 15831 14101 1195
kc 1200 8053
mp 14101 15829 15833
row 15835 15831 16 15836
kc 1197 8053
intro 15835
row 15838 15830 14107 15839
kc 1200 8055
intro 15838
row 15841 15824 14108 15842
kc 1197 8055
mp 14108 15826 15841
row 15844 15824 16 15845
kc 1200 8058
intro 15844
row 15847 15823 14131 15848
kc 1197 8058
dne 15847
row 15850 15823 14101 15851
kc 1200 8061
row 15853 15823 120 1195
kc 1197 8061
mp 120 15850 15853
row 15855 15823 14096 15856
kc 1200 8064
cc 12277 15443
cc 15435 15859
cc 14093 15860
row 15858 15861 15435 1195
kc 1197 8064
cc 15455 15861
row 15863 15864 843 1195
kc 1200 8066
spec 842 189 15863
row 15866 15864 15461 15867
kc 1197 8066
cc 15459 15864
cc 15454 15870
row 15869 15871 15455 1195
kc 1200 8069
row 15873 15871 15454 1195
kc 1197 8069
mp 15454 15869 15873
row 15875 15871 16 15876
kc 1200 8072
intro 15875
row 15878 15870 15455 15879
kc 1197 8072
intro 15878
row 15881 15864 15460 15882
kc 1200 8075
mp 15460 15866 15881
row 15884 15864 16 15885
kc 1197 8075
intro 15884
row 15887 15861 15483 15888
kc 1200 8077
dne 15887
row 15890 15861 15454 15891
kc 1197 8077
cc 15452 15861
row 15893 15894 15452 1195
kc 1200 8080
* 3 1049
= 15897 189
imp 15898 16
spec 15451 1049 15893
row 15896 15894 15899 15900
kc 1197 8080
row 15902 15894 14093 1195
kc 1200 8083
* 83 8
= 15905 15905
refl 15905
law 15907
row 15904 15894 15906 15908
kc 1197 8083
= 15905 189
* 9 28
= 15912 11692
subst 15913 83 28 15902 15904
row 15910 15894 15911 15914
kc 1200 8086
row 15916 15894 1042 1195
kc 1197 8086
spec 1041 7 15916
row 15918 15894 1041 15919
kc 1200 8088
* 1476 7
+ 1025 1025
= 15922 15923
all 15924
spec 1040 7 15918
row 15921 15894 15925 15926
kc 1197 8088
* 91 8
+ 1049 1049
= 15929 15930
spec 15924 8 15921
row 15928 15894 15931 15932
kc 1200 8091
row 15934 15894 1060 1195
kc 1197 8091
spec 1059 7 15934
row 15936 15894 1059 15937
kc 1200 8094
row 15939 15894 1745 1747
kc 1197 8094
subst 1753 1058 7 15936 15939
row 15941 15894 1750 15942
kc 1200 8097
row 15944 15894 1060 1195
kc 1197 8097
spec 1059 7 15944
row 15946 15894 1059 15947
kc 1200 8099
row 15949 15894 1763 1765
kc 1197 8099
subst 1771 1058 7 15946 15949
row 15951 15894 1768 15952
kc 1200 8102
subst 1776 1744 91 15941 15951
row 15954 15894 1775 15955
kc 1197 8102
row 15957 15894 1042 1195
kc 1200 8105
spec 1041 2 15957
row 15959 15894 1786 15960
kc 1197 8105
spec 1785 2 15959
row 15962 15894 1793 15963
kc 1200 8108
spec 1792 7 15962
row 15965 15894 1792 15966
kc 1197 8108
subst 1802 1762 91 15954 15965
row 15968 15894 1800 15969
kc 1200 8110
row 15971 15894 2797 2799
kc 1197 8110
row 15973 15894 2803 2805
kc 1200 8113
subst 2809 2796 2 15971 15973
row 15975 15894 2808 15976
kc 1197 8113
row 15978 15894 2813 2815
kc 1200 8116
subst 2819 2802 3 15975 15978
row 15980 15894 2818 15981
kc 1197 8116
row 15983 15894 2823 2825
kc 1200 8119
subst 2829 1790 3 15980 15983
row 15985 15894 2828 15986
kc 1197 8119
row 15988 15894 7805 7807
kc 1200 8121
subst 7811 3 1790 15985 15988
row 15990 15894 7810 15991
kc 1197 8121
subst 7816 1791 91 15968 15990
row 15993 15894 7815 15994
kc 1200 8124
row 15996 15894 15906 15908
kc 1197 8124
= 15905 15929
subst 15913 83 91 15993 15996
row 15998 15894 15999 16000
kc 1200 8127
= 15905 15930
= 15912 7
subst 16004 15929 15930 15928 15998
row 16002 15894 16003 16005
kc 1197 8127
row 16007 15894 15906 15908
kc 1200 8130
= 15930 15905
= 7 15912
subst 16011 15905 15930 16002 16007
row 16009 15894 16010 16012
kc 1197 8130
row 16014 15894 1060 1195
kc 1200 8132
* 2 1049
= 16017 1049
spec 1059 1049 16014
row 16016 15894 16018 16019
kc 1197 8132
+ 1049 16017
= 16022 16022
refl 16022
law 16024
row 16021 15894 16023 16025
kc 1200 8135
= 16022 15930
* 8 28
* 2 16029
+ 16029 16030
+ 16029 7
= 16031 16032
subst 16033 16017 1049 16016 16021
row 16027 15894 16028 16034
kc 1197 8135
row 16036 15894 1060 1195
kc 1200 8138
spec 1059 1049 16036
row 16038 15894 16018 16039
kc 1197 8138
+ 16017 16017
= 16042 16042
refl 16042
law 16044
row 16041 15894 16043 16045
kc 1200 8140
= 16042 16022
+ 16030 16030
+ 7 16030
= 16049 16050
subst 16051 16017 1049 16038 16041
row 16047 15894 16048 16052
kc 1197 8140
= 16042 15930
= 16049 7
subst 16056 16022 15930 16027 16047
row 16054 15894 16055 16057
kc 1200 8143
row 16059 15894 1042 1195
kc 1197 8143
spec 1041 2 16059
row 16061 15894 1786 16062
kc 1200 8145
spec 1785 2 16061
row 16064 15894 1793 16065
kc 1197 8145
* 1790 1049
= 16068 16042
spec 1792 1049 16064
row 16067 15894 16069 16070
kc 1200 8148
= 16068 15930
* 1790 16029
= 16074 7
subst 16075 16042 15930 16054 16067
row 16072 15894 16073 16076
kc 1197 8148
row 16078 15894 2797 2799
kc 1200 8151
row 16080 15894 2803 2805
kc 1197 8151
subst 2809 2796 2 16078 16080
row 16082 15894 2808 16083
kc 1200 8154
row 16085 15894 2813 2815
kc 1197 8154
subst 2819 2802 3 16082 16085
row 16087 15894 2818 16088
kc 1200 8157
row 16090 15894 2823 2825
kc 1197 8157
subst 2829 1790 3 16087 16090
row 16092 15894 2828 16093
kc 1200 8160
= 15897 15897
refl 15897
law 16097
row 16095 15894 16096 16098
kc 1197 8160
= 15897 16068
* 3 16029
* 7 16029
= 16102 16103
subst 16104 3 1790 16092 16095
row 16100 15894 16101 16105
kc 1200 8162
= 15897 15930
= 16102 7
subst 16109 16068 15930 16072 16100
row 16107 15894 16108 16110
kc 1197 8162
= 15897 15905
subst 16109 15930 15905 16009 16107
row 16112 15894 16113 16114
kc 1200 8165
subst 16109 15905 189 15910 16112
row 16116 15894 15898 16117
kc 1197 8165
mp 15898 15896 16116
row 16119 15894 16 16120
kc 1200 8167
intro 16119
row 16122 15861 15453 16123
kc 1197 8167
mp 15453 15890 16122
row 16125 15861 15434 16126
kc 1200 8170
mp 15434 15858 16125
row 16128 15861 16 16129
kc 1197 8170
intro 16128
row 16131 15860 14094 16132
kc 1200 8173
gen 16131
row 16134 15823 14095 16135
kc 1197 8173
mp 14095 15855 16134
row 16137 15823 16 16138
kc 1200 8176
intro 16137
row 16140 15820 15793 16141
kc 1197 8176
dne 16140
row 16143 15820 193 16144
kc 1200 8179
mp 193 15819 16143
row 16146 15820 16 16147
kc 1197 8179
intro 16146
row 16149 15390 194 16150
kc 1200 8182
mp 194 15816 16149
row 16152 15390 16 16153
kc 1197 8182
intro 16152
row 16155 15389 15793 16156
kc 1200 8184
dne 16155
row 16158 15389 193 16159
kc 1197 8184
intro 16158
row 16161 15219 197 16162
kc 1200 8187
mp 197 15385 16161
row 16164 15219 16 16165
kc 1197 8187
intro 16164
row 16167 1181 200 16168
kc 1200 8189
gen 16167
row 16170 1181 201 16171
kc 1197 8189
gen 16170
row 16173 1181 202 16174
kc 1200 8192
mp 202 15214 16173
row 16176 1181 1210 16177
kc 1197 8192
imp 262 1210
intro 16176
row 16179 1180 16180 16181
kc 1200 8195
cc 227 1180
cc 242 16184
row 16183 16185 391 1195
kc 1197 8195
* 134 133
+ 16188 189
= 16189 348
imp 16190 16
all 16191
imp 16192 16
imp 16193 16
all 16194
imp 16195 16
= 7 868
imp 362 16197
= 373 16188
imp 16199 16
all 16200
imp 16201 16
imp 16202 16
imp 372 16203
imp 16204 16
imp 368 16205
imp 16206 16
imp 16198 16207
imp 16208 16
imp 16209 204
all 16210
imp 361 16211
imp 16196 16212
all 16213
all 16214
spec 390 1025 16183
row 16187 16185 16215 16216
kc 1200 8198
+ 868 189
= 16219 15072
imp 16220 16
all 16221
imp 16222 16
imp 16223 16
all 16224
imp 16225 16
= 7 245
imp 362 16227
= 373 868
imp 16229 16
all 16230
imp 16231 16
imp 16232 16
imp 372 16233
imp 16234 16
imp 368 16235
imp 16236 16
imp 16228 16237
imp 16238 16
imp 16239 43
all 16240
imp 15083 16241
imp 16226 16242
all 16243
spec 16214 2 16187
row 16218 16185 16244 16245
kc 1197 8198
+ 245 9
= 16248 14349
imp 16249 16
all 16250
imp 16251 16
imp 16252 16
all 16253
imp 16254 16
imp 15102 258
imp 16255 16256
spec 16243 3 16218
row 16247 16185 16257 16258
kc 1200 8201
row 16260 16185 1060 1195
kc 1197 8201
spec 1059 2 16260
row 16262 16185 11484 16263
kc 1200 8204
= 1025 1025
refl 1025
law 16267
row 16265 16185 16266 16268
kc 1197 8204
row 16270 16185 301 1195
kc 1200 8206
= 12355 14034
imp 16273 16
all 16274
imp 16275 16
imp 16276 16
all 16277
imp 16278 16
+ 284 9
+ 286 83
= 16280 16281
imp 16282 16
all 16283
imp 16284 16
imp 16285 16
all 16286
imp 16287 16
imp 176 16288
imp 16279 16289
all 16290
all 16291
all 16292
all 16293
spec 300 3 16270
row 16272 16185 16294 16295
kc 1197 8206
+ 263 9
= 16298 14034
imp 16299 16
all 16300
imp 16301 16
imp 16302 16
all 16303
imp 16304 16
* 263 137
+ 16306 9
= 16307 16281
imp 16308 16
all 16309
imp 16310 16
imp 16311 16
all 16312
imp 16313 16
imp 176 16314
imp 16305 16315
all 16316
all 16317
all 16318
spec 16293 8 16272
row 16297 16185 16319 16320
kc 1200 8209
= 12355 14349
imp 16323 16
all 16324
imp 16325 16
imp 16326 16
all 16327
imp 16328 16
+ 10533 83
= 16280 16330
imp 16331 16
all 16332
imp 16333 16
imp 16334 16
all 16335
imp 16336 16
imp 176 16337
imp 16329 16338
all 16339
all 16340
spec 16318 2 16297
row 16322 16185 16341 16342
kc 1197 8209
+ 868 9
= 16345 16330
imp 16346 16
all 16347
imp 16348 16
imp 16349 16
all 16350
imp 16351 16
imp 176 16352
imp 14356 16353
all 16354
spec 16340 7 16322
row 16344 16185 16355 16356
kc 1200 8211
+ 11483 83
= 16248 16359
imp 16360 16
all 16361
imp 16362 16
imp 16363 16
all 16364
imp 16365 16
imp 14589 16366
imp 14377 16367
spec 16354 2 16344
row 16358 16185 16368 16369
kc 1197 8211
cc 14383 16185
row 16371 16372 664 1195
kc 1200 8214
spec 663 8 16371
row 16374 16372 14390 16375
kc 1197 8214
spec 14389 3 16374
row 16377 16372 14396 16378
kc 1200 8217
cc 14433 1180
cc 227 16381
cc 14400 16382
cc 225 16383
row 16380 16384 14400 1195
kc 1197 8217
row 16386 16384 14433 1195
kc 1200 8220
spec 14432 7 16386
row 16388 16384 226 16389
kc 1197 8220
row 16391 16384 225 1195
kc 1200 8223
mp 225 16388 16391
row 16393 16384 43 16394
kc 1197 8223
row 16396 16384 789 1195
kc 1200 8226
spec 788 3 16396
row 16398 16384 12550 16399
kc 1197 8226
spec 12549 7 16398
row 16401 16384 12549 16402
kc 1200 8228
spec 12548 28 16401
row 16404 16384 14492 16405
kc 1197 8228
row 16407 16384 704 1195
kc 1200 8231
spec 703 28 16407
row 16409 16384 14521 16410
kc 1197 8231
spec 14520 3 16409
row 16412 16384 14534 16413
kc 1200 8233
spec 14533 7 16412
row 16415 16384 14538 16416
kc 1197 8233
row 16418 16384 225 1195
kc 1200 8236
mp 225 16415 16418
row 16420 16384 14071 16421
kc 1197 8236
mp 14071 16404 16420
row 16423 16384 12273 16424
kc 1200 8239
subst 14213 7 2 16393 16423
row 16426 16384 14356 16427
kc 1197 8239
mp 14356 16380 16426
row 16429 16384 16 16430
kc 1200 8242
intro 16429
row 16432 16383 14394 16433
kc 1197 8242
gen 16432
row 16435 16372 14395 16436
kc 1200 8245
mp 14395 16377 16435
row 16438 16372 16 16439
kc 1197 8245
intro 16438
row 16441 16185 14565 16442
kc 1200 8248
dne 16441
row 16444 16185 14377 16445
kc 1197 8248
mp 14377 16358 16444
row 16447 16185 16367 16448
kc 1200 8250
cc 14594 16185
row 16450 16451 664 1195
kc 1197 8250
spec 663 7 16450
row 16453 16451 663 16454
kc 1200 8253
spec 662 3 16453
row 16456 16451 14603 16457
kc 1197 8253
cc 14383 16382
cc 240 16460
row 16459 16461 14383 1195
kc 1200 8255
row 16463 16461 227 1195
kc 1197 8255
spec 226 7 16463
row 16465 16461 241 16466
kc 1200 8258
row 16468 16461 240 1195
kc 1197 8258
mp 240 16465 16468
row 16470 16461 43 16471
kc 1200 8261
row 16473 16461 789 1195
kc 1197 8261
spec 788 3 16473
row 16475 16461 12550 16476
kc 1200 8264
spec 12549 7 16475
row 16478 16461 12549 16479
kc 1197 8264
spec 12548 8 16478
row 16481 16461 14237 16482
kc 1200 8267
row 16484 16461 704 1195
kc 1197 8267
spec 703 8 16484
row 16486 16461 14724 16487
kc 1200 8270
spec 14723 3 16486
row 16489 16461 14728 16490
kc 1197 8270
spec 14538 7 16489
row 16492 16461 14732 16493
kc 1200 8272
row 16495 16461 240 1195
kc 1197 8272
mp 240 16492 16495
row 16497 16461 12547 16498
kc 1200 8275
mp 12547 16481 16497
row 16500 16461 176 16501
kc 1197 8275
subst 12273 7 2 16470 16500
row 16503 16461 14377 16504
kc 1200 8277
mp 14377 16459 16503
row 16506 16461 16 16507
kc 1197 8277
intro 16506
row 16509 16460 14601 16510
kc 1200 8280
gen 16509
row 16512 16451 14602 16513
kc 1197 8280
mp 14602 16456 16512
row 16515 16451 16 16516
kc 1200 8283
intro 16515
row 16518 16185 14759 16519
kc 1197 8283
dne 16518
row 16521 16185 14589 16522
kc 1200 8286
mp 14589 16447 16521
row 16524 16185 16366 16525
kc 1197 8286
= 12470 16359
imp 16528 16
all 16529
imp 16530 16
imp 16531 16
all 16532
imp 16533 16
subst 16534 1025 1025 16265 16524
row 16527 16185 16366 16535
kc 1200 8289
= 16345 169
imp 16538 16
all 16539
imp 16540 16
imp 16541 16
all 16542
imp 16543 16
subst 16544 11483 2 16262 16527
row 16537 16185 16255 16545
kc 1197 8289
mp 16255 16247 16537
row 16547 16185 16256 16548
kc 1200 8292
cc 15101 16185
row 16550 16551 15101 1195
kc 1197 8292
spec 15100 1 16550
row 16553 16551 15132 16554
kc 1200 8294
row 16556 16551 2797 2799
kc 1197 8294
row 16558 16551 2803 2805
kc 1200 8297
subst 2809 2796 2 16556 16558
row 16560 16551 2808 16561
kc 1197 8297
row 16563 16551 2813 2815
kc 1200 8299
subst 2819 2802 3 16560 16563
row 16565 16551 2818 16566
kc 1197 8299
row 16568 16551 2823 2825
kc 1200 8302
subst 2829 1790 3 16565 16568
row 16570 16551 2828 16571
kc 1197 8302
row 16573 16551 15153 15155
kc 1200 8304
subst 15158 3 1790 16570 16573
row 16575 16551 2818 16576
kc 1197 8304
row 16578 16551 2759 2761
kc 1200 8307
row 16580 16551 2797 2799
kc 1197 8307
row 16582 16551 2803 2805
kc 1200 8309
subst 2809 2796 2 16580 16582
row 16584 16551 2808 16585
kc 1197 8309
row 16587 16551 2813 2815
kc 1200 8312
subst 2819 2802 3 16584 16587
row 16589 16551 2818 16590
kc 1197 8312
row 16592 16551 2823 2825
kc 1200 8315
subst 2829 1790 3 16589 16592
row 16594 16551 2828 16595
kc 1197 8315
row 16597 16551 15181 15183
kc 1200 8317
subst 15188 3 1790 16594 16597
row 16599 16551 15186 16600
kc 1197 8317
subst 15193 2758 1790 16578 16599
row 16602 16551 15192 16603
kc 1200 8320
subst 15193 1790 3 16575 16602
row 16605 16551 15131 16606
kc 1197 8320
mp 15131 16553 16605
row 16608 16551 16 16609
kc 1200 8323
intro 16608
row 16611 16185 15102 16612
kc 1197 8323
mp 15102 16547 16611
row 16614 16185 258 16615
kc 1200 8326
intro 16614
row 16617 16184 259 16618
kc 1197 8326
intro 16617
row 16620 1180 260 16621
kc 1200 8329
gen 16620
row 16623 1180 261 16624
kc 1197 8329
gen 16623
row 16626 1180 262 16627
kc 1200 8331
mp 262 16179 16626
row 16629 1180 1210 16630
kc 1197 8331
imp 301 1210
intro 16629
row 16632 1179 16633 16634
kc 1200 8334
cc 274 1179
cc 283 16637
row 16636 16638 537 1195
kc 1197 8334
v n9
* 16641 8
+ 133 16642
* 16641 7
+ 137 16644
= 16643 16645
imp 16646 16
all 16647
imp 16648 16
imp 16649 16
all 16650
imp 16651 16
+ 137 16642
+ 28 16644
= 16653 16654
imp 16655 16
all 16656
imp 16657 16
imp 16658 16
all 16659
imp 16660 16
= 16643 16654
imp 16662 16
all 16663
imp 16664 16
imp 16665 16
all 16666
imp 16667 16
imp 16661 16668
imp 16652 16669
all 16670
all 16671
all 16672
spec 536 133 16636
row 16640 16638 16673 16674
kc 1200 8336
* 12934 134
v n8
* 16678 8
+ 16677 16679
* 16678 7
+ 137 16681
= 16680 16682
imp 16683 16
all 16684
imp 16685 16
imp 16686 16
all 16687
imp 16688 16
+ 137 16679
+ 28 16681
= 16690 16691
imp 16692 16
all 16693
imp 16694 16
imp 16695 16
all 16696
imp 16697 16
= 16680 16691
imp 16699 16
all 16700
imp 16701 16
imp 16702 16
all 16703
imp 16704 16
imp 16698 16705
imp 16689 16706
all 16707
all 16708
spec 16672 503 16640
row 16676 16638 16709 16710
kc 1197 8336
* 263 133
+ 16713 12935
+ 16188 12937
= 16714 16715
imp 16716 16
all 16717
imp 16718 16
imp 16719 16
all 16720
imp 16721 16
+ 16188 12935
+ 28 12937
= 16723 16724
imp 16725 16
all 16726
imp 16727 16
imp 16728 16
all 16729
imp 16730 16
= 16714 16724
imp 16732 16
all 16733
imp 16734 16
imp 16735 16
all 16736
imp 16737 16
imp 16731 16738
imp 16722 16739
all 16740
spec 16708 189 16676
row 16712 16638 16741 16742
kc 1200 8339
+ 868 266
= 285 16745
imp 16746 16
all 16747
imp 16748 16
imp 16749 16
all 16750
imp 16751 16
+ 868 264
= 16753 287
imp 16754 16
all 16755
imp 16756 16
imp 16757 16
all 16758
imp 16759 16
imp 16760 294
imp 16752 16761
spec 16740 347 16712
row 16744 16638 16762 16763
kc 1197 8339
row 16765 16638 331 1195
kc 1200 8341
+ 286 16642
+ 245 16644
= 16768 16769
imp 16770 16
all 16771
imp 16772 16
imp 16773 16
all 16774
imp 16775 16
imp 16652 16776
all 16777
all 16778
all 16779
spec 330 133 16765
row 16767 16638 16780 16781
kc 1197 8341
+ 12934 16679
= 16784 16682
imp 16785 16
all 16786
imp 16787 16
imp 16788 16
all 16789
imp 16790 16
* 12934 28
+ 16792 16679
+ 245 16681
= 16793 16794
imp 16795 16
all 16796
imp 16797 16
imp 16798 16
all 16799
imp 16800 16
imp 16791 16801
all 16802
all 16803
spec 16779 137 16767
row 16783 16638 16804 16805
kc 1200 8344
+ 12947 12935
* 134 28
+ 16809 12937
= 16808 16810
imp 16811 16
all 16812
imp 16813 16
imp 16814 16
all 16815
imp 16816 16
imp 12961 16817
all 16818
spec 16803 28 16783
row 16807 16638 16819 16820
kc 1197 8344
imp 274 16752
spec 16818 8 16807
row 16822 16638 16823 16824
kc 1200 8347
row 16826 16638 274 1195
kc 1197 8347
mp 274 16822 16826
row 16828 16638 16752 16829
kc 1200 8349
mp 16752 16744 16828
row 16831 16638 16761 16832
kc 1197 8349
row 16834 16638 317 1195
kc 1200 8352
+ 302 16642
+ 304 16644
= 16837 16838
imp 16839 16
all 16840
imp 16841 16
imp 16842 16
all 16843
imp 16844 16
imp 16652 16845
all 16846
all 16847
all 16848
spec 316 133 16834
row 16836 16638 16849 16850
kc 1197 8352
+ 134 16679
= 16853 16682
imp 16854 16
all 16855
imp 16856 16
imp 16857 16
all 16858
imp 16859 16
* 28 134
+ 16861 16679
+ 304 16681
= 16862 16863
imp 16864 16
all 16865
imp 16866 16
imp 16867 16
all 16868
imp 16869 16
imp 16860 16870
all 16871
all 16872
spec 16848 8 16836
row 16852 16638 16873 16874
kc 1200 8355
+ 133 12935
+ 137 12937
= 16877 16878
imp 16879 16
all 16880
imp 16881 16
imp 16882 16
all 16883
imp 16884 16
+ 302 12935
+ 304 12937
= 16886 16887
imp 16888 16
all 16889
imp 16890 16
imp 16891 16
all 16892
imp 16893 16
imp 16885 16894
all 16895
spec 16872 7 16852
row 16876 16638 16896 16897
kc 1197 8355
imp 283 16760
spec 16895 28 16876
row 16899 16638 16900 16901
kc 1200 8358
row 16903 16638 283 1195
kc 1197 8358
mp 283 16899 16903
row 16905 16638 16760 16906
kc 1200 8361
mp 16760 16831 16905
row 16908 16638 294 16909
kc 1197 8361
intro 16908
row 16911 16637 295 16912
kc 1200 8363
intro 16911
row 16914 1179 296 16915
kc 1197 8363
gen 16914
row 16917 1179 297 16918
kc 1200 8366
gen 16917
row 16920 1179 298 16921
kc 1197 8366
gen 16920
row 16923 1179 299 16924
kc 1200 8368
gen 16923
row 16926 1179 300 16927
kc 1197 8368
gen 16926
row 16929 1179 301 16930
kc 1200 8371
mp 301 16632 16929
row 16932 1179 1210 16933
kc 1197 8371
imp 317 1210
intro 16932
row 16935 1178 16936 16937
kc 1200 8373
imp 312 16
cc 146 1178
cc 16940 16941
row 16939 16942 146 1195
kc 1197 8373
* 137 134
+ 16945 264
* 137 133
+ 16947 266
= 16946 16948
imp 16949 16
all 16950
imp 16951 16
imp 16952 16
all 16953
imp 16954 16
imp 16955 16
cc 274 1178
cc 16956 16957
cc 143 16958
row 16944 16959 16956 1195
kc 1200 8376
cc 16956 16959
row 16961 16962 143 1195
kc 1197 8376
* 133 263
+ 16965 12935
* 133 134
+ 16967 12937
= 16966 16968
imp 16969 16
all 16970
imp 16971 16
imp 16972 16
all 16973
imp 16974 16
imp 16975 16
cc 12961 1178
cc 16976 16977
cc 12952 16978
cc 16976 16979
cc 140 16980
row 16964 16981 16976 1195
kc 1200 8379
cc 16974 16981
row 16983 16984 16974 1195
kc 1197 8379
* 263 245
+ 16945 16987
= 16988 16948
imp 16989 16
all 16990
imp 16991 16
imp 16992 16
spec 16973 189 16983
row 16986 16984 16993 16994
kc 1200 8381
cc 16991 16984
row 16996 16997 16991 1195
kc 1197 8381
* 134 189
+ 302 17000
* 134 347
+ 304 17002
= 17001 17003
imp 17004 16
spec 16990 347 16996
row 16999 16997 17005 17006
kc 1200 8384
row 17008 16997 1097 1195
kc 1197 8384
+ 16947 7
+ 7 16947
= 17011 17012
all 17013
spec 1096 304 17008
row 17010 16997 17014 17015
kc 1200 8387
* 7 16861
+ 304 17018
+ 17018 304
= 17019 17020
spec 17013 17018 17010
row 17017 16997 17021 17022
kc 1197 8387
row 17024 16997 1052 1195
kc 1200 8390
spec 1051 134 17024
row 17026 16997 13077 17027
kc 1197 8390
= 16809 16861
spec 13076 28 17026
row 17029 16997 17030 17031
kc 1200 8393
* 7 16809
= 17034 17034
refl 17034
law 17036
row 17033 16997 17035 17037
kc 1197 8393
= 17034 17018
* 8 16306
= 17041 1025
subst 17042 16809 16861 17029 17033
row 17039 16997 17040 17043
kc 1200 8395
row 17045 16997 1036 1195
kc 1197 8395
spec 1035 7 17045
row 17047 16997 1035 17048
kc 1200 8398
* 12997 7
* 8 266
= 17051 17052
all 17053
spec 1034 134 17047
row 17050 16997 17054 17055
kc 1197 8398
* 13003 28
= 17058 17034
spec 17053 28 17050
row 17057 16997 17059 17060
kc 1200 8400
row 17062 16997 1052 1195
kc 1197 8400
spec 1051 134 17062
row 17064 16997 13077 17065
kc 1200 8403
spec 13076 7 17064
row 17067 16997 13081 17068
kc 1197 8403
* 138 28
= 17071 17071
refl 17071
law 17073
row 17070 16997 17072 17074
kc 1200 8405
= 17071 17058
* 264 137
= 17078 15515
subst 17079 138 13003 17067 17070
row 17076 16997 17077 17080
kc 1197 8405
row 17082 16997 1036 1195
kc 1200 8408
* 12935 7
* 12934 1025
= 17085 17086
all 17087
all 17088
spec 1035 134 17082
row 17084 16997 17089 17090
kc 1197 8408
* 264 7
* 263 1025
= 17093 17094
all 17095
spec 17088 7 17084
row 17092 16997 17096 17097
kc 1200 8411
* 134 11692
= 17071 17100
spec 17095 28 17092
row 17099 16997 17101 17102
kc 1197 8411
row 17104 16997 17072 17074
kc 1200 8413
= 17100 17071
= 7 17078
subst 17108 17071 17100 17099 17104
row 17106 16997 17107 17109
kc 1197 8413
= 17100 17058
* 263 15533
= 17113 7
subst 17114 17071 17058 17076 17106
row 17111 16997 17112 17115
kc 1200 8416
= 17100 17034
subst 17114 17058 17034 17057 17111
row 17117 16997 17118 17119
kc 1197 8416
= 17100 17018
subst 17114 17034 17018 17039 17117
row 17121 16997 17122 17123
kc 1200 8419
row 17125 16997 1052 1195
kc 1197 8419
spec 1051 28 17125
row 17127 16997 15517 17128
kc 1200 8422
spec 15516 7 17127
row 17130 16997 15521 17131
kc 1197 8422
= 17002 17002
refl 17002
law 17135
row 17133 16997 17134 17136
kc 1200 8425
= 17002 17100
* 263 503
= 17140 266
subst 17141 347 11692 17130 17133
row 17138 16997 17139 17142
kc 1197 8425
= 17002 17018
= 17140 7
subst 17146 17100 17018 17121 17138
row 17144 16997 17145 17147
kc 1200 8427
= 17003 17003
refl 17003
law 17151
row 17149 16997 17150 17152
kc 1197 8427
= 17003 17019
+ 16947 17140
= 17156 17011
subst 17157 17002 17018 17144 17149
row 17154 16997 17155 17158
kc 1200 8430
= 17003 17020
= 17156 7
subst 17162 17019 17020 17017 17154
row 17160 16997 17161 17163
kc 1197 8430
row 17165 16997 17150 17152
kc 1200 8432
= 17020 17003
= 7 17156
subst 17169 17003 17020 17160 17165
row 17167 16997 17168 17170
kc 1197 8432
row 17172 16997 1036 1195
kc 1200 8435
spec 1035 7 17172
row 17174 16997 1035 17175
kc 1197 8435
* 15533 7
* 8 505
= 17178 17179
all 17180
spec 1034 28 17174
row 17177 16997 17181 17182
kc 1200 8437
* 11692 134
= 17185 17018
spec 17180 134 17177
row 17184 16997 17186 17187
kc 1197 8437
row 17189 16997 1052 1195
kc 1200 8440
spec 1051 28 17189
row 17191 16997 15517 17192
kc 1197 8440
spec 15516 7 17191
row 17194 16997 15521 17195
kc 1200 8443
* 347 134
= 17198 17198
refl 17198
law 17200
row 17197 16997 17199 17201
kc 1197 8443
= 17198 17185
* 503 263
= 17205 13075
subst 17206 347 11692 17194 17197
row 17203 16997 17204 17207
kc 1200 8445
row 17209 16997 1036 1195
kc 1197 8445
* 538 7
* 133 1025
= 17212 17213
all 17214
all 17215
spec 1035 28 17209
row 17211 16997 17216 17217
kc 1200 8448
* 503 7
* 137 1025
= 17220 17221
all 17222
spec 17215 7 17211
row 17219 16997 17223 17224
kc 1197 8448
* 28 13003
= 17198 17227
spec 17222 134 17219
row 17226 16997 17228 17229
kc 1200 8451
row 17231 16997 17199 17201
kc 1197 8451
= 17227 17198
= 7 17205
subst 17235 17198 17227 17226 17231
row 17233 16997 17234 17236
kc 1200 8454
= 17227 17185
* 137 12997
= 17240 7
subst 17241 17198 17185 17203 17233
row 17238 16997 17239 17242
kc 1197 8454
= 17227 17018
subst 17241 17185 17018 17184 17238
row 17244 16997 17245 17246
kc 1200 8457
+ 17227 304
= 17249 17249
refl 17249
law 17251
row 17248 16997 17250 17252
kc 1197 8457
= 17249 17020
+ 17240 16947
= 17256 17012
subst 17257 17227 17018 17244 17248
row 17254 16997 17255 17258
kc 1200 8459
row 17260 16997 1048 1195
kc 1197 8459
spec 1047 28 17260
row 17262 16997 15571 17263
kc 1200 8462
* 137 12998
+ 17240 505
= 17266 17267
all 17268
spec 15570 13003 17262
row 17265 16997 17269 17270
kc 1197 8462
* 28 13007
= 17273 17249
spec 17268 137 17265
row 17272 16997 17274 17275
kc 1200 8464
= 17273 17020
* 137 13165
= 17279 7
subst 17280 17249 17020 17254 17272
row 17277 16997 17278 17281
kc 1197 8464
row 17283 16997 1097 1195
kc 1200 8467
spec 1096 137 17283
row 17285 16997 13018 17286
kc 1197 8467
spec 13017 13003 17285
row 17288 16997 13023 17289
kc 1200 8469
row 17291 16997 1052 1195
kc 1197 8469
spec 1051 134 17291
row 17293 16997 13077 17294
kc 1200 8472
spec 13076 7 17293
row 17296 16997 13081 17297
kc 1197 8472
row 17299 16997 13200 13202
kc 1200 8475
subst 13207 138 13003 17296 17299
row 17301 16997 13205 17302
kc 1197 8475
subst 13212 13022 13007 17288 17301
row 17304 16997 13211 17305
kc 1200 8477
* 28 139
= 17308 17308
refl 17308
law 17310
row 17307 16997 17309 17311
kc 1197 8477
= 17308 17273
* 137 13206
= 17315 505
subst 17316 139 13007 17304 17307
row 17313 16997 17314 17317
kc 1200 8480
= 17308 17020
= 17315 7
subst 17321 17273 17020 17277 17313
row 17319 16997 17320 17322
kc 1197 8480
= 17308 17003
subst 17321 17020 17003 17167 17319
row 17324 16997 17325 17326
kc 1200 8483
row 17328 16997 140 1195
kc 1197 8483
* 28 136
= 17331 17331
refl 17331
law 17333
row 17330 16997 17332 17334
kc 1200 8486
= 17331 17308
* 137 12948
= 17338 505
subst 17339 136 139 17328 17330
row 17336 16997 17337 17340
kc 1197 8486
= 17331 17003
= 17338 7
subst 17344 17308 17003 17324 17336
row 17342 16997 17343 17345
kc 1200 8489
row 17347 16997 1036 1195
kc 1197 8489
all 17223
spec 1035 8 17347
row 17349 16997 17350 17351
kc 1200 8491
* 304 7
* 28 505
= 17354 17355
all 17356
spec 17223 28 17349
row 17353 16997 17357 17358
kc 1197 8491
* 16029 134
* 8 16861
= 17361 17362
spec 17356 134 17353
row 17360 16997 17363 17364
kc 1200 8494
row 17366 16997 1052 1195
kc 1197 8494
spec 1051 28 17366
row 17368 16997 15517 17369
kc 1200 8496
= 189 16029
spec 15516 8 17368
row 17371 16997 17372 17373
kc 1197 8496
* 189 134
= 17376 17376
refl 17376
law 17378
row 17375 16997 17377 17379
kc 1200 8499
= 17376 17361
* 245 263
= 17383 13075
subst 17384 189 16029 17371 17375
row 17381 16997 17382 17385
kc 1197 8499
row 17387 16997 1036 1195
kc 1200 8501
spec 1035 28 17387
row 17389 16997 17216 17390
kc 1197 8501
* 245 7
* 137 347
= 17393 17394
all 17395
spec 17215 8 17389
row 17392 16997 17396 17397
kc 1200 8504
* 28 13270
= 17376 17400
spec 17395 134 17392
row 17399 16997 17401 17402
kc 1197 8504
row 17404 16997 17377 17379
kc 1200 8507
= 17400 17376
= 7 17383
subst 17408 17376 17400 17399 17404
row 17406 16997 17407 17409
kc 1197 8507
= 17400 17361
* 137 13279
= 17413 7
subst 17414 17376 17361 17381 17406
row 17411 16997 17412 17415
kc 1200 8509
= 17400 17362
subst 17414 17361 17362 17360 17411
row 17417 16997 17418 17419
kc 1197 8509
+ 17400 302
= 17422 17422
refl 17422
law 17424
row 17421 16997 17423 17425
kc 1200 8512
+ 17362 302
= 17422 17428
+ 17413 16945
+ 7 16945
= 17430 17431
subst 17432 17400 17362 17417 17421
row 17427 16997 17429 17433
kc 1197 8512
row 17435 16997 1048 1195
kc 1200 8515
spec 1047 28 17435
row 17437 16997 15571 17438
kc 1197 8515
* 137 13281
+ 17413 505
= 17441 17442
all 17443
spec 15570 13270 17437
row 17440 16997 17444 17445
kc 1200 8518
* 28 13306
= 17448 17422
spec 17443 133 17440
row 17447 16997 17449 17450
kc 1197 8518
= 17448 17428
* 137 13298
= 17454 7
subst 17455 17422 17428 17427 17447
row 17452 16997 17453 17456
kc 1200 8521
row 17458 16997 1097 1195
kc 1197 8521
spec 1096 133 17458
row 17460 16997 13262 17461
kc 1200 8523
spec 13261 13270 17460
row 17463 16997 13324 17464
kc 1197 8523
row 17466 16997 1052 1195
kc 1200 8526
spec 1051 134 17466
row 17468 16997 13077 17469
kc 1197 8526
spec 13076 8 17468
row 17471 16997 13333 17472
kc 1200 8529
row 17474 16997 13337 13339
kc 1197 8529
subst 13343 135 13270 17471 17474
row 17476 16997 13342 17477
kc 1200 8532
subst 13348 13323 13306 17463 17476
row 17479 16997 13347 17480
kc 1197 8532
row 17482 16997 17332 17334
kc 1200 8534
= 17331 17448
subst 17339 136 13306 17479 17482
row 17484 16997 17485 17486
kc 1197 8534
= 17331 17428
subst 17344 17448 17428 17452 17484
row 17488 16997 17489 17490
kc 1200 8537
row 17492 16997 17332 17334
kc 1197 8537
= 17428 17331
= 7 17338
subst 17496 17331 17428 17488 17492
row 17494 16997 17495 17497
kc 1200 8539
row 17499 16997 1097 1195
kc 1197 8539
+ 16945 7
= 17502 17431
all 17503
spec 1096 302 17499
row 17501 16997 17504 17505
kc 1200 8542
+ 302 17362
= 17508 17428
spec 17503 17362 17501
row 17507 16997 17509 17510
kc 1197 8542
row 17512 16997 1052 1195
kc 1200 8545
spec 1051 134 17512
row 17514 16997 13077 17515
kc 1197 8545
spec 13076 28 17514
row 17517 16997 17030 17518
kc 1200 8548
* 8 16809
= 17521 17521
refl 17521
law 17523
row 17520 16997 17522 17524
kc 1197 8548
= 17521 17362
* 28 16306
= 17528 347
subst 17529 16809 16861 17517 17520
row 17526 16997 17527 17530
kc 1200 8551
row 17532 16997 1036 1195
kc 1197 8551
spec 1035 8 17532
row 17534 16997 17350 17535
kc 1200 8553
* 13279 7
* 28 266
= 17538 17539
all 17540
spec 17223 134 17534
row 17537 16997 17541 17542
kc 1197 8553
* 13270 28
= 17545 17521
spec 17540 28 17537
row 17544 16997 17546 17547
kc 1200 8556
row 17549 16997 1052 1195
kc 1197 8556
spec 1051 134 17549
row 17551 16997 13077 17552
kc 1200 8558
spec 13076 8 17551
row 17554 16997 13333 17555
kc 1197 8558
* 135 28
= 17558 17558
refl 17558
law 17560
row 17557 16997 17559 17561
kc 1200 8561
= 17558 17545
* 12947 137
= 17565 15515
subst 17566 135 13270 17554 17557
row 17563 16997 17564 17567
kc 1197 8561
row 17569 16997 1036 1195
kc 1200 8564
spec 1035 134 17569
row 17571 16997 17089 17572
kc 1197 8564
* 12947 7
* 263 347
= 17575 17576
all 17577
spec 17088 8 17571
row 17574 16997 17578 17579
kc 1200 8567
* 134 16029
= 17558 17582
spec 17577 28 17574
row 17581 16997 17583 17584
kc 1197 8567
row 17586 16997 17559 17561
kc 1200 8570
= 17582 17558
= 7 17565
subst 17590 17558 17582 17581 17586
row 17588 16997 17589 17591
kc 1197 8570
= 17582 17545
* 263 304
= 17595 7
subst 17596 17558 17545 17563 17588
row 17593 16997 17594 17597
kc 1200 8572
= 17582 17521
subst 17596 17545 17521 17544 17593
row 17599 16997 17600 17601
kc 1197 8572
= 17582 17362
subst 17596 17521 17362 17526 17599
row 17603 16997 17604 17605
kc 1200 8575
row 17607 16997 1052 1195
kc 1197 8575
spec 1051 28 17607
row 17609 16997 15517 17610
kc 1200 8577
spec 15516 8 17609
row 17612 16997 17372 17613
kc 1197 8577
= 17000 17000
refl 17000
law 17617
row 17615 16997 17616 17618
kc 1200 8580
= 17000 17582
= 16987 266
subst 17622 189 16029 17612 17615
row 17620 16997 17621 17623
kc 1197 8580
= 17000 17362
= 16987 7
subst 17627 17582 17362 17603 17620
row 17625 16997 17626 17628
kc 1200 8583
= 17001 17001
refl 17001
law 17632
row 17630 16997 17631 17633
kc 1197 8583
= 17001 17508
= 16988 17502
subst 17637 17000 17362 17625 17630
row 17635 16997 17636 17638
kc 1200 8586
= 17001 17428
= 16988 7
subst 17642 17508 17428 17507 17635
row 17640 16997 17641 17643
kc 1197 8586
= 17001 17331
subst 17642 17428 17331 17494 17640
row 17645 16997 17646 17647
kc 1200 8589
subst 17642 17331 17003 17342 17645
row 17649 16997 17004 17650
kc 1197 8589
mp 17004 16999 17649
row 17652 16997 16 17653
kc 1200 8591
intro 17652
row 17655 16984 16992 17656
kc 1197 8591
mp 16992 16986 17655
row 17658 16984 16 17659
kc 1200 8594
intro 17658
row 17661 16981 16975 17662
kc 1197 8594
mp 16975 16964 17661
row 17664 16981 16 17665
kc 1200 8596
intro 17664
row 17667 16980 141 17668
kc 1197 8596
gen 17667
row 17670 16962 142 17671
kc 1200 8599
mp 142 16961 17670
row 17673 16962 16 17674
kc 1197 8599
imp 16956 16
intro 17673
row 17676 16959 17677 17678
kc 1200 8602
dne 17676
row 17680 16959 16955 17681
kc 1197 8602
mp 16955 16944 17680
row 17683 16959 16 17684
kc 1200 8605
intro 17683
row 17686 16958 144 17687
kc 1197 8605
gen 17686
row 17689 16942 145 17690
kc 1200 8608
mp 145 16939 17689
row 17692 16942 16 17693
kc 1197 8608
imp 16940 16
intro 17692
row 17695 16941 17696 17697
kc 1200 8610
dne 17695
row 17699 16941 312 17700
kc 1197 8610
intro 17699
row 17702 1178 313 17703
kc 1200 8613
gen 17702
row 17705 1178 314 17706
kc 1197 8613
gen 17705
row 17708 1178 315 17709
kc 1200 8615
gen 17708
row 17711 1178 316 17712
kc 1197 8615
gen 17711
row 17714 1178 317 17715
kc 1200 8618
mp 317 16935 17714
row 17717 1178 1210 17718
kc 1197 8618
imp 331 1210
intro 17717
row 17720 1177 17721 17722
kc 1200 8621
imp 326 16
cc 146 1177
cc 17725 17726
row 17724 17727 146 1195
kc 1197 8621
imp 16752 16
cc 274 1177
cc 17730 17731
cc 143 17732
row 17729 17733 17730 1195
kc 1200 8624
cc 17730 17733
row 17735 17736 143 1195
kc 1197 8624
imp 16722 16
cc 12961 1177
cc 17739 17740
cc 12952 17741
cc 17739 17742
cc 140 17743
row 17738 17744 17739 1195
kc 1200 8627
cc 16721 17744
row 17746 17747 16721 1195
kc 1197 8627
+ 284 16987
= 17750 16745
imp 17751 16
all 17752
imp 17753 16
imp 17754 16
spec 16720 189 17746
row 17749 17747 17755 17756
kc 1200 8629
cc 17753 17747
row 17758 17759 17753 1195
kc 1197 8629
+ 286 17000
+ 245 17002
= 17762 17763
imp 17764 16
spec 17752 347 17758
row 17761 17759 17765 17766
kc 1200 8631
row 17768 17759 1097 1195
kc 1197 8631
spec 1096 304 17768
row 17770 17759 17014 17771
kc 1200 8634
spec 17013 17018 17770
row 17773 17759 17021 17774
kc 1197 8634
row 17776 17759 1052 1195
kc 1200 8636
spec 1051 134 17776
row 17778 17759 13077 17779
kc 1197 8636
spec 13076 28 17778
row 17781 17759 17030 17782
kc 1200 8639
row 17784 17759 17035 17037
kc 1197 8639
subst 17042 16809 16861 17781 17784
row 17786 17759 17040 17787
kc 1200 8641
row 17789 17759 1036 1195
kc 1197 8641
spec 1035 7 17789
row 17791 17759 1035 17792
kc 1200 8644
spec 1034 134 17791
row 17794 17759 17054 17795
kc 1197 8644
spec 17053 28 17794
row 17797 17759 17059 17798
kc 1200 8646
row 17800 17759 1052 1195
kc 1197 8646
spec 1051 134 17800
row 17802 17759 13077 17803
kc 1200 8649
spec 13076 7 17802
row 17805 17759 13081 17806
kc 1197 8649
row 17808 17759 17072 17074
kc 1200 8652
subst 17079 138 13003 17805 17808
row 17810 17759 17077 17811
kc 1197 8652
row 17813 17759 1036 1195
kc 1200 8655
spec 1035 134 17813
row 17815 17759 17089 17816
kc 1197 8655
spec 17088 7 17815
row 17818 17759 17096 17819
kc 1200 8657
spec 17095 28 17818
row 17821 17759 17101 17822
kc 1197 8657
row 17824 17759 17072 17074
kc 1200 8660
subst 17108 17071 17100 17821 17824
row 17826 17759 17107 17827
kc 1197 8660
subst 17114 17071 17058 17810 17826
row 17829 17759 17112 17830
kc 1200 8662
subst 17114 17058 17034 17797 17829
row 17832 17759 17118 17833
kc 1197 8662
subst 17114 17034 17018 17786 17832
row 17835 17759 17122 17836
kc 1200 8665
row 17838 17759 1052 1195
kc 1197 8665
spec 1051 28 17838
row 17840 17759 15517 17841
kc 1200 8668
spec 15516 7 17840
row 17843 17759 15521 17844
kc 1197 8668
row 17846 17759 17134 17136
kc 1200 8671
subst 17141 347 11692 17843 17846
row 17848 17759 17139 17849
kc 1197 8671
subst 17146 17100 17018 17835 17848
row 17851 17759 17145 17852
kc 1200 8674
row 17854 17759 17150 17152
kc 1197 8674
subst 17157 17002 17018 17851 17854
row 17856 17759 17155 17857
kc 1200 8676
row 17859 17759 1052 1195
kc 1197 8676
* 7 133
= 540 17862
all 17863
spec 1051 137 17859
row 17861 17759 17864 17865
kc 1200 8679
= 245 304
spec 17863 28 17861
row 17867 17759 17868 17869
kc 1197 8679
= 17763 17763
refl 17763
law 17873
row 17871 17759 17872 17874
kc 1200 8681
= 17763 17003
+ 868 17140
+ 7 17140
= 17878 17879
subst 17880 245 304 17867 17871
row 17876 17759 17877 17881
kc 1197 8681
= 17763 17019
= 17878 7
subst 17885 17003 17019 17856 17876
row 17883 17759 17884 17886
kc 1200 8684
= 17763 17020
subst 17885 17019 17020 17773 17883
row 17888 17759 17889 17890
kc 1197 8684
row 17892 17759 17872 17874
kc 1200 8687
= 17020 17763
= 7 17878
subst 17896 17763 17020 17888 17892
row 17894 17759 17895 17897
kc 1197 8687
row 17899 17759 1052 1195
kc 1200 8690
spec 1051 137 17899
row 17901 17759 17864 17902
kc 1197 8690
spec 17863 28 17901
row 17904 17759 17868 17905
kc 1200 8693
+ 17018 245
= 17908 17908
refl 17908
law 17910
row 17907 17759 17909 17911
kc 1197 8693
= 17908 17020
* 137 263
* 8 17915
+ 17916 868
+ 17916 7
= 17917 17918
subst 17919 245 304 17904 17907
row 17913 17759 17914 17920
kc 1200 8695
row 17922 17759 1052 1195
kc 1197 8695
spec 1051 134 17922
row 17924 17759 13077 17925
kc 1200 8698
spec 13076 28 17924
row 17927 17759 17030 17928
kc 1197 8698
row 17930 17759 17035 17037
kc 1200 8700
subst 17042 16809 16861 17927 17930
row 17932 17759 17040 17933
kc 1197 8700
row 17935 17759 1036 1195
kc 1200 8703
spec 1035 7 17935
row 17937 17759 1035 17938
kc 1197 8703
spec 1034 134 17937
row 17940 17759 17054 17941
kc 1200 8706
spec 17053 28 17940
row 17943 17759 17059 17944
kc 1197 8706
= 17058 17018
* 12997 137
= 17948 7
subst 17949 17034 17018 17932 17943
row 17946 17759 17947 17950
kc 1200 8709
+ 17058 245
= 17953 17953
refl 17953
law 17955
row 17952 17759 17954 17956
kc 1197 8709
= 17953 17908
+ 17948 868
+ 7 868
= 17960 17961
subst 17962 17058 17018 17946 17952
row 17958 17759 17959 17963
kc 1200 8712
= 17953 17020
= 17960 7
subst 17967 17908 17020 17913 17958
row 17965 17759 17966 17968
kc 1197 8712
row 17970 17759 1042 1195
kc 1200 8714
* 13156 7
* 13155 7
+ 17974 1025
= 17973 17975
all 17976
all 17977
spec 1041 13003 17970
row 17972 17759 17978 17979
kc 1197 8714
* 13165 7
+ 17051 540
= 17982 17983
all 17984
spec 17977 137 17972
row 17981 17759 17985 17986
kc 1200 8717
* 13007 28
= 17989 17953
spec 17984 28 17981
row 17988 17759 17990 17991
kc 1197 8717
= 17989 17020
* 13165 137
= 17995 7
subst 17996 17953 17020 17965 17988
row 17993 17759 17994 17997
kc 1200 8719
row 17999 17759 1097 1195
kc 1197 8719
spec 1096 137 17999
row 18001 17759 13018 18002
kc 1200 8722
spec 13017 13003 18001
row 18004 17759 13023 18005
kc 1197 8722
row 18007 17759 1052 1195
kc 1200 8725
spec 1051 134 18007
row 18009 17759 13077 18010
kc 1197 8725
spec 13076 7 18009
row 18012 17759 13081 18013
kc 1200 8728
row 18015 17759 13200 13202
kc 1197 8728
subst 13207 138 13003 18012 18015
row 18017 17759 13205 18018
kc 1200 8731
subst 13212 13022 13007 18004 18017
row 18020 17759 13211 18021
kc 1197 8731
* 139 28
= 18024 18024
refl 18024
law 18026
row 18023 17759 18025 18027
kc 1200 8733
= 18024 17989
* 13206 137
= 18031 15515
subst 18032 139 13007 18020 18023
row 18029 17759 18030 18033
kc 1197 8733
= 18024 17020
= 18031 7
subst 18037 17989 17020 17993 18029
row 18035 17759 18036 18038
kc 1200 8735
= 18024 17763
subst 18037 17020 17763 17894 18035
row 18040 17759 18041 18042
kc 1197 8735
row 18044 17759 140 1195
kc 1200 8738
* 136 28
= 18047 18047
refl 18047
law 18049
row 18046 17759 18048 18050
kc 1197 8738
= 18047 18024
* 12948 137
= 18054 15515
subst 18055 136 139 18044 18046
row 18052 17759 18053 18056
kc 1200 8740
= 18047 17763
= 18054 7
subst 18060 18024 17763 18040 18052
row 18058 17759 18059 18061
kc 1197 8740
row 18063 17759 1052 1195
kc 1200 8743
all 13081
spec 1051 133 18063
row 18065 17759 18066 18067
kc 1197 8743
= 286 302
spec 13081 28 18065
row 18069 17759 18070 18071
kc 1200 8745
+ 17362 286
= 18074 18074
refl 18074
law 18076
row 18073 17759 18075 18077
kc 1197 8745
= 18074 17428
* 28 17915
+ 18081 284
+ 18081 7
= 18082 18083
subst 18084 286 302 18069 18073
row 18079 17759 18080 18085
kc 1200 8748
row 18087 17759 1052 1195
kc 1197 8748
spec 1051 134 18087
row 18089 17759 13077 18090
kc 1200 8750
spec 13076 28 18089
row 18092 17759 17030 18093
kc 1197 8750
row 18095 17759 17522 17524
kc 1200 8753
subst 17529 16809 16861 18092 18095
row 18097 17759 17527 18098
kc 1197 8753
row 18100 17759 1036 1195
kc 1200 8756
spec 1035 8 18100
row 18102 17759 17350 18103
kc 1197 8756
spec 17223 134 18102
row 18105 17759 17541 18106
kc 1200 8759
spec 17540 28 18105
row 18108 17759 17546 18109
kc 1197 8759
= 17545 17362
* 13279 137
= 18113 7
subst 18114 17521 17362 18097 18108
row 18111 17759 18112 18115
kc 1200 8761
+ 17545 286
= 18118 18118
refl 18118
law 18120
row 18117 17759 18119 18121
kc 1197 8761
= 18118 18074
+ 18113 284
+ 7 284
= 18125 18126
subst 18127 17545 17362 18111 18117
row 18123 17759 18124 18128
kc 1200 8764
= 18118 17428
= 18125 7
subst 18132 18074 17428 18079 18123
row 18130 17759 18131 18133
kc 1197 8764
row 18135 17759 1042 1195
kc 1200 8766
* 13289 7
* 13288 7
+ 18139 1025
= 18138 18140
all 18141
all 18142
spec 1041 13270 18135
row 18137 17759 18143 18144
kc 1197 8766
* 13298 7
+ 17538 138
= 18147 18148
all 18149
spec 18142 133 18137
row 18146 17759 18150 18151
kc 1200 8769
* 13306 28
= 18154 18118
spec 18149 28 18146
row 18153 17759 18155 18156
kc 1197 8769
= 18154 17428
* 13298 137
= 18160 7
subst 18161 18118 17428 18130 18153
row 18158 17759 18159 18162
kc 1200 8772
row 18164 17759 1097 1195
kc 1197 8772
spec 1096 133 18164
row 18166 17759 13262 18167
kc 1200 8775
spec 13261 13270 18166
row 18169 17759 13324 18170
kc 1197 8775
row 18172 17759 1052 1195
kc 1200 8778
spec 1051 134 18172
row 18174 17759 13077 18175
kc 1197 8778
spec 13076 8 18174
row 18177 17759 13333 18178
kc 1200 8780
row 18180 17759 13337 13339
kc 1197 8780
subst 13343 135 13270 18177 18180
row 18182 17759 13342 18183
kc 1200 8783
subst 13348 13323 13306 18169 18182
row 18185 17759 13347 18186
kc 1197 8783
row 18188 17759 18048 18050
kc 1200 8785
= 18047 18154
subst 18055 136 13306 18185 18188
row 18190 17759 18191 18192
kc 1197 8785
= 18047 17428
subst 18060 18154 17428 18158 18190
row 18194 17759 18195 18196
kc 1200 8788
row 18198 17759 18048 18050
kc 1197 8788
= 17428 18047
= 7 18054
subst 18202 18047 17428 18194 18198
row 18200 17759 18201 18203
kc 1200 8791
row 18205 17759 1097 1195
kc 1197 8791
spec 1096 302 18205
row 18207 17759 17504 18208
kc 1200 8794
spec 17503 17362 18207
row 18210 17759 17509 18211
kc 1197 8794
row 18213 17759 1052 1195
kc 1200 8797
spec 1051 134 18213
row 18215 17759 13077 18216
kc 1197 8797
spec 13076 28 18215
row 18218 17759 17030 18219
kc 1200 8799
row 18221 17759 17522 17524
kc 1197 8799
subst 17529 16809 16861 18218 18221
row 18223 17759 17527 18224
kc 1200 8802
row 18226 17759 1036 1195
kc 1197 8802
spec 1035 8 18226
row 18228 17759 17350 18229
kc 1200 8804
spec 17223 134 18228
row 18231 17759 17541 18232
kc 1197 8804
spec 17540 28 18231
row 18234 17759 17546 18235
kc 1200 8807
row 18237 17759 1052 1195
kc 1197 8807
spec 1051 134 18237
row 18239 17759 13077 18240
kc 1200 8810
spec 13076 8 18239
row 18242 17759 13333 18243
kc 1197 8810
row 18245 17759 17559 17561
kc 1200 8813
subst 17566 135 13270 18242 18245
row 18247 17759 17564 18248
kc 1197 8813
row 18250 17759 1036 1195
kc 1200 8816
spec 1035 134 18250
row 18252 17759 17089 18253
kc 1197 8816
spec 17088 8 18252
row 18255 17759 17578 18256
kc 1200 8818
spec 17577 28 18255
row 18258 17759 17583 18259
kc 1197 8818
row 18261 17759 17559 17561
kc 1200 8820
subst 17590 17558 17582 18258 18261
row 18263 17759 17589 18264
kc 1197 8820
subst 17596 17558 17545 18247 18263
row 18266 17759 17594 18267
kc 1200 8823
subst 17596 17545 17521 18234 18266
row 18269 17759 17600 18270
kc 1197 8823
subst 17596 17521 17362 18223 18269
row 18272 17759 17604 18273
kc 1200 8825
row 18275 17759 1052 1195
kc 1197 8825
spec 1051 28 18275
row 18277 17759 15517 18278
kc 1200 8828
spec 15516 8 18277
row 18280 17759 17372 18281
kc 1197 8828
row 18283 17759 17616 17618
kc 1200 8830
subst 17622 189 16029 18280 18283
row 18285 17759 17621 18286
kc 1197 8830
subst 17627 17582 17362 18272 18285
row 18288 17759 17626 18289
kc 1200 8833
row 18291 17759 17631 17633
kc 1197 8833
subst 17637 17000 17362 18288 18291
row 18293 17759 17636 18294
kc 1200 8835
row 18296 17759 1052 1195
kc 1197 8835
spec 1051 133 18296
row 18298 17759 18066 18299
kc 1200 8838
spec 13081 28 18298
row 18301 17759 18070 18302
kc 1197 8838
= 17762 17762
refl 17762
law 18306
row 18304 17759 18305 18307
kc 1200 8841
= 17762 17001
+ 7 16987
= 17750 18311
subst 18312 286 302 18301 18304
row 18309 17759 18310 18313
kc 1197 8841
= 17762 17508
= 17750 7
subst 18317 17001 17508 18293 18309
row 18315 17759 18316 18318
kc 1200 8844
= 17762 17428
subst 18317 17508 17428 18210 18315
row 18320 17759 18321 18322
kc 1197 8844
= 17762 18047
subst 18317 17428 18047 18200 18320
row 18324 17759 18325 18326
kc 1200 8846
subst 18317 18047 17763 18058 18324
row 18328 17759 17764 18329
kc 1197 8846
mp 17764 17761 18328
row 18331 17759 16 18332
kc 1200 8849
intro 18331
row 18334 17747 17754 18335
kc 1197 8849
mp 17754 17749 18334
row 18337 17747 16 18338
kc 1200 8851
intro 18337
row 18340 17744 16722 18341
kc 1197 8851
mp 16722 17738 18340
row 18343 17744 16 18344
kc 1200 8854
intro 18343
row 18346 17743 141 18347
kc 1197 8854
gen 18346
row 18349 17736 142 18350
kc 1200 8857
mp 142 17735 18349
row 18352 17736 16 18353
kc 1197 8857
imp 17730 16
intro 18352
row 18355 17733 18356 18357
kc 1200 8860
dne 18355
row 18359 17733 16752 18360
kc 1197 8860
mp 16752 17729 18359
row 18362 17733 16 18363
kc 1200 8863
intro 18362
row 18365 17732 144 18366
kc 1197 8863
gen 18365
row 18368 17727 145 18369
kc 1200 8865
mp 145 17724 18368
row 18371 17727 16 18372
kc 1197 8865
imp 17725 16
intro 18371
row 18374 17726 18375 18376
kc 1200 8868
dne 18374
row 18378 17726 326 18379
kc 1197 8868
intro 18378
row 18381 1177 327 18382
kc 1200 8870
gen 18381
row 18384 1177 328 18385
kc 1197 8870
gen 18384
row 18387 1177 329 18388
kc 1200 8873
gen 18387
row 18390 1177 330 18391
kc 1197 8873
gen 18390
row 18393 1177 331 18394
kc 1200 8876
mp 331 17720 18393
row 18396 1177 1210 18397
kc 1197 8876
imp 337 1210
intro 18396
row 18399 1176 18400 18401
kc 1200 8879
cc 335 1176
row 18403 18404 335 1195
kc 1197 8879
cc 14618 1176
cc 194 18407
cc 240 18408
row 18406 18409 821 1195
kc 1200 8882
imp 225 818
all 18412
spec 820 8 18406
row 18411 18409 18413 18414
kc 1197 8882
spec 18412 7 18411
row 18416 18409 819 18417
kc 1200 8884
row 18419 18409 240 1195
kc 1197 8884
mp 240 18416 18419
row 18421 18409 818 18422
kc 1200 8886
cc 58 18409
row 18424 18425 194 1195
kc 1197 8886
cc 14107 18425
row 18427 18428 843 1195
kc 1200 8889
spec 842 8 18427
row 18430 18428 14109 18431
kc 1197 8889
cc 14101 18428
cc 14106 18434
row 18433 18435 14107 1195
kc 1200 8891
row 18437 18435 14106 1195
kc 1197 8891
mp 14106 18433 18437
row 18439 18435 16 18440
kc 1200 8894
intro 18439
row 18442 18434 14107 18443
kc 1197 8894
intro 18442
row 18445 18428 14108 18446
kc 1200 8896
mp 14108 18430 18445
row 18448 18428 16 18449
kc 1197 8896
intro 18448
row 18451 18425 14186 18452
kc 1200 8899
dne 18451
row 18454 18425 14106 18455
kc 1197 8899
imp 58 14096
imp 18458 16
cc 18459 18425
row 18457 18460 416 1195
kc 1200 8901
= 347 133
imp 18463 16
all 18464
imp 18465 16
imp 58 18466
imp 18466 58
imp 18468 16
imp 18467 18469
imp 18470 16
imp 384 18471
all 18472
all 18473
spec 415 8 18457
row 18462 18460 18474 18475
kc 1197 8901
= 83 137
imp 18478 16
all 18479
imp 18480 16
imp 58 18481
imp 18481 58
imp 18483 16
imp 18482 18484
imp 18485 16
imp 225 18486
all 18487
spec 18473 3 18462
row 18477 18460 18488 18489
kc 1200 8904
imp 14096 58
imp 18492 16
imp 18458 18493
imp 18494 16
imp 240 18495
spec 18487 7 18477
row 18491 18460 18496 18497
kc 1197 8904
row 18499 18460 240 1195
kc 1200 8907
mp 240 18491 18499
row 18501 18460 18495 18502
kc 1197 8907
cc 18458 18460
cc 18492 18505
row 18504 18506 18459 1195
kc 1200 8910
row 18508 18506 18458 1195
kc 1197 8910
mp 18458 18504 18508
row 18510 18506 16 18511
kc 1200 8912
intro 18510
row 18513 18505 18493 18514
kc 1197 8912
intro 18513
row 18516 18460 18494 18517
kc 1200 8915
mp 18494 18501 18516
row 18519 18460 16 18520
kc 1197 8915
imp 18459 16
intro 18519
row 18522 18425 18523 18524
kc 1200 8917
dne 18522
row 18526 18425 18458 18527
kc 1197 8917
row 18529 18425 58 1195
kc 1200 8920
mp 58 18526 18529
row 18531 18425 14096 18532
kc 1197 8920
mp 14096 18454 18531
row 18534 18425 120 18535
kc 1200 8923
mp 120 18424 18534
row 18537 18425 16 18538
kc 1197 8923
intro 18537
row 18540 18409 644 18541
kc 1200 8926
mp 644 18421 18540
row 18543 18409 43 18544
kc 1197 8926
intro 18543
row 18546 18408 241 18547
kc 1200 8929
cc 105 18404
gen 18546
row 18549 18550 242 18551
kc 1197 8929
intro 18549
row 18553 18404 332 18554
kc 1200 8931
mp 332 18403 18553
row 18556 18404 334 18557
kc 1197 8931
imp 16 16
cc 242 18404
cc 104 18561
cc 18560 18562
row 18559 18563 664 1195
kc 1200 8933
spec 663 7 18559
row 18565 18563 663 18566
kc 1197 8933
spec 662 3 18565
row 18568 18563 14603 18569
kc 1200 8936
cc 227 18407
cc 120 18572
cc 18560 18573
cc 240 18574
row 18571 18575 18560 1195
kc 1197 8936
row 18577 18575 945 1195
kc 1200 8938
= 1 7
imp 18580 16
imp 652 18581
all 18582
spec 944 1 18577
row 18579 18575 18583 18584
kc 1197 8938
= 14 2
imp 18587 16
all 18588
imp 18589 16
= 1 2
imp 18591 16
imp 18590 18592
spec 18582 2 18579
row 18586 18575 18593 18594
kc 1200 8941
row 18596 18575 826 1195
kc 1197 8941
spec 825 1 18596
row 18598 18575 18590 18599
kc 1200 8943
mp 18590 18586 18598
row 18601 18575 18592 18602
kc 1197 8943
row 18604 18575 227 1195
kc 1200 8946
spec 226 7 18604
row 18606 18575 241 18607
kc 1197 8946
row 18609 18575 240 1195
kc 1200 8948
mp 240 18606 18609
row 18611 18575 43 18612
kc 1197 8948
imp 225 58
all 18615
imp 120 18616
imp 18617 16
cc 18618 18575
row 18614 18619 345 1195
kc 1200 8951
imp 18616 120
imp 18622 16
imp 18617 18623
imp 18624 16
spec 344 8 18614
row 18621 18619 18625 18626
kc 1197 8951
cc 18617 18619
cc 18622 18629
row 18628 18630 18618 1195
kc 1200 8954
row 18632 18630 18617 1195
kc 1197 8954
mp 18617 18628 18632
row 18634 18630 16 18635
kc 1200 8957
intro 18634
row 18637 18629 18623 18638
kc 1197 8957
intro 18637
row 18640 18619 18624 18641
kc 1200 8959
mp 18624 18621 18640
row 18643 18619 16 18644
kc 1197 8959
imp 18618 16
intro 18643
row 18646 18575 18647 18648
kc 1200 8961
dne 18646
row 18650 18575 18617 18651
kc 1197 8961
row 18653 18575 120 1195
kc 1200 8964
mp 120 18650 18653
row 18655 18575 18616 18656
kc 1197 8964
spec 18615 7 18655
row 18658 18575 338 18659
kc 1200 8966
row 18661 18575 240 1195
kc 1197 8966
mp 240 18658 18661
row 18663 18575 58 18664
kc 1200 8969
= 7 7
refl 7
law 18668
row 18666 18575 18667 18669
kc 1197 8969
subst 228 7 1 18663 18666
row 18671 18575 18580 18672
kc 1200 8971
subst 18580 7 2 18611 18671
row 18674 18575 18591 18675
kc 1197 8971
mp 18591 18601 18674
row 18677 18575 16 18678
kc 1200 8974
mp 16 18571 18677
row 18680 18575 16 18681
kc 1197 8974
intro 18680
row 18683 18574 14601 18684
kc 1200 8976
gen 18683
row 18686 18563 14602 18687
kc 1197 8976
mp 14602 18568 18686
row 18689 18563 16 18690
kc 1200 8978
imp 18560 16
intro 18689
row 18692 18562 18693 18694
kc 1197 8978
dne 18692
row 18696 18562 16 18697
kc 1200 8981
intro 18696
row 18699 18561 105 18700
kc 1197 8981
intro 18699
row 18702 18404 333 18703
kc 1200 8983
mp 333 18556 18702
row 18705 18404 16 18706
kc 1197 8983
intro 18705
row 18708 1176 336 18709
kc 1200 8986
gen 18708
row 18711 1176 337 18712
kc 1197 8986
mp 337 18399 18711
row 18714 1176 1210 18715
kc 1200 8988
imp 345 1210
intro 18714
row 18717 1175 18718 18719
kc 1197 8988
cc 343 1175
row 18721 18722 343 1195
kc 1200 8991
cc 104 18722
row 18724 18725 391 1195
kc 1197 8991
spec 390 7 18724
row 18727 18725 390 18728
kc 1200 8993
+ 137 189
+ 1 347
= 18731 18732
imp 18733 16
all 18734
imp 18735 16
imp 18736 16
all 18737
imp 18738 16
imp 403 58
all 18740
imp 652 18741
imp 18739 18742
all 18743
spec 389 1 18727
row 18730 18725 18744 18745
kc 1197 8993
imp 209 339
imp 12477 18748
spec 18743 3 18730
row 18747 18725 18749 18750
kc 1200 8996
row 18752 18725 623 1195
kc 1197 8996
spec 622 3 18752
row 18754 18725 12479 18755
kc 1200 8999
spec 12478 7 18754
row 18757 18725 12478 18758
kc 1197 8999
cc 14271 18725
row 18760 18761 843 1195
kc 1200 9002
spec 842 7 18760
row 18763 18761 842 18764
kc 1197 9002
cc 838 18761
cc 839 18767
row 18766 18768 14271 1195
kc 1200 9004
row 18770 18768 838 1195
kc 1197 9004
mp 838 18766 18770
row 18772 18768 16 18773
kc 1200 9007
intro 18772
row 18775 18767 840 18776
kc 1197 9007
intro 18775
row 18778 18761 841 18779
kc 1200 9010
mp 841 18763 18778
row 18781 18761 16 18782
kc 1197 9010
intro 18781
row 18784 18725 14296 18785
kc 1200 9013
dne 18784
row 18787 18725 838 18788
kc 1197 9013
row 18790 18725 104 1195
kc 1200 9015
mp 104 18787 18790
row 18792 18725 837 18793
kc 1197 9015
mp 837 18757 18792
row 18795 18725 12477 18796
kc 1200 9018
mp 12477 18747 18795
row 18798 18725 18748 18799
kc 1197 9018
cc 208 18725
row 18801 18802 208 1195
kc 1200 9021
imp 2818 16
spec 207 2 18801
row 18804 18802 18805 18806
kc 1197 9021
row 18808 18802 2797 2799
kc 1200 9024
row 18810 18802 2803 2805
kc 1197 9024
subst 2809 2796 2 18808 18810
row 18812 18802 2808 18813
kc 1200 9026
row 18815 18802 2813 2815
kc 1197 9026
subst 2819 2802 3 18812 18815
row 18817 18802 2818 18818
kc 1200 9029
row 18820 18802 2823 2825
kc 1197 9029
subst 2829 1790 3 18817 18820
row 18822 18802 2828 18823
kc 1200 9032
row 18825 18802 15153 15155
kc 1197 9032
subst 15158 3 1790 18822 18825
row 18827 18802 2818 18828
kc 1200 9035
mp 2818 18804 18827
row 18830 18802 16 18831
kc 1197 9035
intro 18830
row 18833 18725 209 18834
kc 1200 9037
mp 209 18798 18833
row 18836 18725 339 18837
kc 1197 9037
intro 18836
row 18839 18722 340 18840
kc 1200 9040
mp 340 18721 18839
row 18842 18722 342 18843
kc 1197 9040
cc 339 18722
cc 840 18846
row 18845 18847 843 1195
kc 1200 9043
spec 842 7 18845
row 18849 18847 842 18850
kc 1197 9043
cc 838 18847
cc 839 18853
row 18852 18854 840 1195
kc 1200 9046
row 18856 18854 839 1195
kc 1197 9046
mp 839 18852 18856
row 18858 18854 16 18859
kc 1200 9048
intro 18858
row 18861 18853 840 18862
kc 1197 9048
intro 18861
row 18864 18847 841 18865
kc 1200 9051
mp 841 18849 18864
row 18867 18847 16 18868
kc 1197 9051
intro 18867
row 18870 18846 14011 18871
kc 1200 9054
dne 18870
row 18873 18846 839 18874
kc 1197 9054
row 18876 18846 792 1195
kc 1200 9057
spec 791 3 18876
row 18878 18846 12719 18879
kc 1197 9057
spec 12718 7 18878
row 18881 18846 12718 18882
kc 1200 9059
imp 12477 16
cc 18885 18846
row 18884 18886 664 1195
kc 1197 9059
spec 663 7 18884
row 18888 18886 663 18889
kc 1200 9062
spec 662 3 18888
row 18891 18886 14603 18892
kc 1197 9062
imp 14054 16
cc 18624 1175
cc 18616 18896
cc 18895 18897
cc 240 18898
row 18894 18899 18895 1195
kc 1200 9065
row 18901 18899 18616 1195
kc 1197 9065
spec 18615 7 18901
row 18903 18899 338 18904
kc 1200 9067
row 18906 18899 240 1195
kc 1197 9067
mp 240 18903 18906
row 18908 18899 58 18909
kc 1200 9070
row 18911 18899 789 1195
kc 1197 9070
spec 788 3 18911
row 18913 18899 12550 18914
kc 1200 9073
spec 12549 7 18913
row 18916 18899 12549 18917
kc 1197 9073
spec 12548 8 18916
row 18919 18899 14237 18920
kc 1200 9075
row 18922 18899 704 1195
kc 1197 9075
spec 703 8 18922
row 18924 18899 14724 18925
kc 1200 9078
spec 14723 3 18924
row 18927 18899 14728 18928
kc 1197 9078
spec 14538 7 18927
row 18930 18899 14732 18931
kc 1200 9080
row 18933 18899 240 1195
kc 1197 9080
mp 240 18930 18933
row 18935 18899 12547 18936
kc 1200 9083
mp 12547 18919 18935
row 18938 18899 176 18939
kc 1197 9083
subst 12273 7 1 18908 18938
row 18941 18899 14054 18942
kc 1200 9086
mp 14054 18894 18941
row 18944 18899 16 18945
kc 1197 9086
intro 18944
row 18947 18898 14601 18948
kc 1200 9089
gen 18947
row 18950 18886 14602 18951
kc 1197 9089
mp 14602 18891 18950
row 18953 18886 16 18954
kc 1200 9091
imp 18885 16
intro 18953
row 18956 18846 18957 18958
kc 1197 9091
dne 18956
row 18960 18846 12477 18961
kc 1200 9094
mp 12477 18881 18960
row 18963 18846 837 18964
kc 1197 9094
mp 837 18873 18963
row 18966 18846 104 18967
kc 1200 9097
intro 18966
row 18969 18722 341 18970
kc 1197 9097
mp 341 18842 18969
row 18972 18722 16 18973
kc 1200 9100
intro 18972
row 18975 1175 344 18976
kc 1197 9100
gen 18975
row 18978 1175 345 18979
kc 1200 9102
mp 345 18717 18978
row 18981 1175 1210 18982
kc 1197 9102
imp 391 1210
intro 18981
row 18984 1174 18985 18986
kc 1200 9105
= 863 28
imp 18989 16
all 18990
imp 18991 16
+ 134 503
= 18993 693
imp 18994 16
all 18995
imp 18996 16
imp 18997 16
all 18998
imp 18999 16
cc 19000 1174
cc 18992 19001
cc 384 19002
row 18988 19003 562 1195
kc 1197 9105
= 357 133
imp 19006 16
all 19007
imp 19008 16
imp 709 472
imp 19009 19010
imp 524 19011
all 19012
all 19013
spec 561 8 18988
row 19005 19003 19014 19015
kc 1200 9108
spec 19013 7 19005
row 19017 19003 560 19018
kc 1197 9108
imp 18992 204
imp 372 19021
imp 700 19022
spec 559 28 19017
row 19020 19003 19023 19024
kc 1200 9111
row 19026 19003 537 1195
kc 1197 9111
+ 137 266
= 13206 19029
imp 19030 16
all 19031
imp 19032 16
imp 19033 16
all 19034
imp 19035 16
= 13206 276
imp 19037 16
all 19038
imp 19039 16
imp 19040 16
all 19041
imp 19042 16
imp 283 19043
imp 19036 19044
all 19045
all 19046
all 19047
spec 536 8 19026
row 19028 19003 19048 19049
kc 1200 9113
spec 19047 7 19028
row 19051 19003 535 19052
kc 1197 9113
+ 263 540
= 539 19055
imp 19056 16
all 19057
imp 19058 16
imp 19059 16
all 19060
imp 19061 16
+ 263 538
= 19063 541
imp 19064 16
all 19065
imp 19066 16
imp 19067 16
all 19068
imp 19069 16
imp 19070 548
imp 19062 19071
all 19072
spec 534 137 19051
row 19054 19003 19073 19074
kc 1200 9116
imp 19000 700
imp 14721 19077
spec 19072 28 19054
row 19076 19003 19078 19079
kc 1197 9116
row 19081 19003 704 1195
kc 1200 9119
= 7 134
imp 362 19084
= 373 263
imp 19086 16
all 19087
imp 19088 16
imp 19089 16
imp 372 19090
imp 19091 16
imp 368 19092
imp 19093 16
imp 19085 19094
imp 19095 16
+ 12934 505
= 504 19097
imp 19098 16
all 19099
imp 19100 16
imp 19101 16
all 19102
imp 19103 16
imp 19096 19104
all 19105
all 19106
spec 703 137 19081
row 19083 19003 19107 19108
kc 1197 9119
imp 670 14498
= 676 134
imp 19112 16
all 19113
imp 19114 16
imp 19115 16
imp 556 19116
imp 19117 16
imp 675 19118
imp 19119 16
imp 19111 19120
imp 19121 16
= 777 19055
imp 19123 16
all 19124
imp 19125 16
imp 19126 16
all 19127
imp 19128 16
imp 19122 19129
all 19130
spec 19106 8 19083
row 19110 19003 19131 19132
kc 1200 9122
spec 19130 7 19110
row 19134 19003 14722 19135
kc 1197 9122
row 19137 19003 384 1195
kc 1200 9124
mp 384 19134 19137
row 19139 19003 14721 19140
kc 1197 9124
mp 14721 19076 19139
row 19142 19003 19077 19143
kc 1200 9127
row 19145 19003 19000 1195
kc 1197 9127
mp 19000 19142 19145
row 19147 19003 700 19148
kc 1200 9130
mp 700 19020 19147
row 19150 19003 19022 19151
kc 1197 9130
imp 372 16
cc 19154 19003
cc 382 19155
row 19153 19156 384 1195
kc 1200 9133
cc 364 19156
cc 381 19159
row 19158 19160 382 1195
kc 1197 9133
row 19162 19160 381 1195
kc 1200 9135
mp 381 19158 19162
row 19164 19160 16 19165
kc 1197 9135
intro 19164
row 19167 19159 382 19168
kc 1200 9138
intro 19167
row 19170 19156 383 19171
kc 1197 9138
mp 383 19153 19170
row 19173 19156 16 19174
kc 1200 9141
imp 382 16
intro 19173
row 19176 19155 19177 19178
kc 1197 9141
dne 19176
row 19180 19155 381 19181
kc 1200 9144
row 19183 19155 1005 1195
kc 1197 9144
imp 572 652
imp 368 19186
all 19187
all 19188
spec 1004 2 19183
row 19185 19155 19189 19190
kc 1200 9146
= 14 892
imp 19193 16
all 19194
imp 19195 16
= 893 8
imp 19197 16
all 19198
imp 19199 16
imp 19200 652
imp 19196 19201
all 19202
spec 19188 356 19185
row 19192 19155 19203 19204
kc 1197 9146
= 14 758
imp 19207 16
all 19208
imp 19209 16
imp 18992 368
imp 19210 19211
spec 19202 8 19192
row 19206 19155 19212 19213
kc 1200 9149
row 19215 19155 954 1195
kc 1197 9149
imp 1018 825
all 19218
spec 953 1 19215
row 19217 19155 19219 19220
kc 1200 9152
= 1014 137
imp 19223 16
all 19224
imp 19225 16
imp 19226 19210
spec 19218 28 19217
row 19222 19155 19227 19228
kc 1197 9152
row 19230 19155 1019 1195
kc 1200 9155
spec 1018 28 19230
row 19232 19155 19226 19233
kc 1197 9155
mp 19226 19222 19232
row 19235 19155 19210 19236
kc 1200 9157
mp 19210 19206 19235
row 19238 19155 19211 19239
kc 1197 9157
row 19241 19155 18992 1195
kc 1200 9160
mp 18992 19238 19241
row 19243 19155 368 19244
kc 1197 9160
mp 368 19180 19243
row 19246 19155 380 19247
kc 1200 9163
cc 372 19155
cc 377 19250
row 19249 19251 19154 1195
kc 1197 9163
row 19253 19251 372 1195
kc 1200 9165
mp 372 19249 19253
row 19255 19251 16 19256
kc 1197 9165
intro 19255
row 19258 19250 378 19259
kc 1200 9168
intro 19258
row 19261 19155 379 19262
kc 1197 9168
mp 379 19246 19261
row 19264 19155 16 19265
kc 1200 9170
imp 19154 16
intro 19264
row 19267 19003 19268 19269
kc 1197 9170
dne 19267
row 19271 19003 372 19272
kc 1200 9173
mp 372 19150 19271
row 19274 19003 19021 19275
kc 1197 9173
row 19277 19003 18992 1195
kc 1200 9176
mp 18992 19274 19277
row 19279 19003 204 19280
kc 1197 9176
intro 19279
row 19282 19002 385 19283
kc 1200 9179
cc 355 1174
cc 361 19286
gen 19282
row 19285 19287 386 19288
kc 1197 9179
intro 19285
row 19290 19286 387 19291
kc 1200 9182
intro 19290
row 19293 1174 388 19294
kc 1197 9182
gen 19293
row 19296 1174 389 19297
kc 1200 9185
gen 19296
row 19299 1174 390 19300
kc 1197 9185
gen 19299
row 19302 1174 391 19303
kc 1200 9187
mp 391 18984 19302
row 19305 1174 1210 19306
kc 1197 9187
imp 416 1210
intro 19305
row 19308 1173 19309 19310
kc 1200 9190
cc 403 1173
cc 411 19313
row 19312 19314 411 1195
kc 1197 9190
cc 58 19314
row 19316 19317 792 1195
kc 1200 9192
+ 1 540
= 777 19320
imp 19321 16
all 19322
imp 19323 16
imp 19324 16
all 19325
imp 19326 16
imp 19327 600
all 19328
spec 791 8 19316
row 19319 19317 19329 19330
kc 1197 9192
+ 133 503
= 19333 613
imp 19334 16
all 19335
imp 19336 16
imp 19337 16
all 19338
imp 19339 16
imp 19340 407
spec 19328 28 19319
row 19332 19317 19341 19342
kc 1200 9195
row 19344 19317 58 1195
kc 1197 9195
row 19346 19317 789 1195
kc 1200 9198
+ 28 135
= 19349 139
imp 19350 16
all 19351
imp 19352 16
imp 19353 16
all 19354
imp 19355 16
imp 524 19356
all 19357
all 19358
spec 788 8 19346
row 19348 19317 19359 19360
kc 1197 9198
spec 19358 7 19348
row 19362 19317 787 19363
kc 1200 9201
= 19333 506
imp 19366 16
all 19367
imp 19368 16
imp 19369 16
all 19370
imp 19371 16
imp 700 19372
spec 786 28 19362
row 19365 19317 19373 19374
kc 1197 9201
row 19376 19317 704 1195
kc 1200 9204
spec 703 28 19376
row 19378 19317 14521 19379
kc 1197 9204
+ 134 540
= 777 19382
imp 19383 16
all 19384
imp 19385 16
imp 19386 16
all 19387
imp 19388 16
imp 687 19389
all 19390
spec 14520 8 19378
row 19381 19317 19391 19392
kc 1200 9207
spec 19390 7 19381
row 19394 19317 701 19395
kc 1197 9207
row 19397 19317 403 1195
kc 1200 9209
mp 403 19394 19397
row 19399 19317 700 19400
kc 1197 9209
mp 700 19365 19399
row 19402 19317 19372 19403
kc 1200 9212
+ 134 538
= 19406 541
imp 19407 16
all 19408
imp 19409 16
imp 19410 16
all 19411
imp 19412 16
subst 19413 7 1 19344 19402
row 19405 19317 19340 19414
kc 1197 9212
mp 19340 19332 19405
row 19416 19317 407 19417
kc 1200 9214
intro 19416
row 19419 19314 408 19420
kc 1197 9214
mp 408 19312 19419
row 19422 19314 410 19423
kc 1200 9217
cc 407 19314
cc 644 19426
row 19425 19427 664 1195
kc 1197 9217
imp 428 16
all 19430
imp 19431 16
all 19432
spec 663 1 19425
row 19429 19427 19433 19434
kc 1200 9220
imp 670 58
= 676 1
imp 19438 16
all 19439
imp 19440 16
imp 19441 16
imp 556 19442
imp 19443 16
imp 675 19444
imp 19445 16
imp 19437 19446
imp 19447 16
imp 19448 16
all 19449
imp 19450 16
spec 19432 8 19429
row 19436 19427 19451 19452
kc 1197 9220
imp 362 16
= 505 133
imp 19456 16
all 19457
imp 19458 16
imp 362 19459
imp 19459 362
imp 19461 16
imp 19460 19462
cc 856 1173
cc 19463 19464
cc 19459 19465
cc 19455 19466
cc 19448 19467
row 19454 19468 19455 1195
kc 1200 9223
row 19470 19468 431 1195
kc 1197 9223
= 137 1
imp 19473 58
= 14 133
imp 19475 16
all 19476
imp 19477 16
+ 540 8
= 19479 1
imp 19480 16
all 19481
imp 19482 16
imp 19483 16
imp 709 19484
imp 19485 16
imp 19478 19486
imp 19487 16
imp 19474 19488
imp 19489 16
imp 19490 58
all 19491
spec 430 28 19470
row 19472 19468 19492 19493
kc 1200 9226
imp 19448 58
spec 19491 7 19472
row 19495 19468 19496 19497
kc 1197 9226
row 19499 19468 19448 1195
kc 1200 9229
mp 19448 19495 19499
row 19501 19468 58 19502
kc 1197 9229
= 19406 19320
imp 19505 16
all 19506
imp 19507 16
imp 19508 16
all 19509
imp 19510 16
imp 19511 472
imp 19512 16
cc 19513 19468
row 19504 19514 484 1195
kc 1200 9231
= 263 1
imp 19517 433
= 14 12934
imp 19519 16
all 19520
imp 19521 16
= 357 12934
imp 19523 16
all 19524
imp 19525 16
+ 12937 28
= 19527 133
imp 19528 16
all 19529
imp 19530 16
imp 19531 16
imp 19526 19532
imp 19533 16
imp 19522 19534
imp 19535 16
imp 19518 19536
imp 19537 16
imp 19517 204
= 21 12934
imp 19540 16
all 19541
imp 19542 16
+ 12937 8
= 19544 137
imp 19545 16
all 19546
imp 19547 16
imp 19548 16
imp 19543 19549
imp 19550 16
imp 19522 19551
imp 19552 16
imp 19539 19553
imp 19554 16
+ 133 16681
= 16853 19556
imp 19557 16
all 19558
imp 19559 16
imp 19560 16
all 19561
imp 19562 16
imp 19563 472
imp 472 19563
imp 19565 16
imp 19564 19566
imp 19567 16
imp 19555 19568
imp 19538 19569
all 19570
all 19571
all 19572
all 19573
spec 483 28 19504
row 19516 19514 19574 19575
kc 1197 9231
= 134 1
= 8 263
imp 19578 19579
= 14 263
imp 19581 16
all 19582
imp 19583 16
= 357 263
imp 19585 16
all 19586
imp 19587 16
+ 266 28
= 19589 12934
imp 19590 16
all 19591
imp 19592 16
imp 19593 16
imp 19588 19594
imp 19595 16
imp 19584 19596
imp 19597 16
imp 19580 19598
imp 19599 16
imp 19578 204
= 21 263
imp 19602 16
all 19603
imp 19604 16
+ 266 8
= 19606 137
imp 19607 16
all 19608
imp 19609 16
imp 19610 16
imp 19605 19611
imp 19612 16
imp 19584 19613
imp 19614 16
imp 19601 19615
imp 19616 16
+ 16678 12935
+ 133 12937
= 19618 19619
imp 19620 16
all 19621
imp 19622 16
imp 19623 16
all 19624
imp 19625 16
imp 19626 472
imp 472 19626
imp 19628 16
imp 19627 19629
imp 19630 16
imp 19617 19631
imp 19600 19632
all 19633
all 19634
all 19635
spec 19573 137 19516
row 19577 19514 19636 19637
kc 1200 9234
= 8 134
imp 432 19640
= 443 263
imp 19642 16
all 19643
imp 19644 16
imp 19645 16
imp 442 19646
imp 19647 16
imp 438 19648
imp 19649 16
imp 19641 19650
imp 19651 16
imp 432 58
= 460 1
imp 19654 16
all 19655
imp 19656 16
imp 19657 16
imp 459 19658
imp 19659 16
imp 438 19660
imp 19661 16
imp 19653 19662
imp 19663 16
+ 12934 264
+ 1 266
= 19665 19666
imp 19667 16
all 19668
imp 19669 16
imp 19670 16
all 19671
imp 19672 16
imp 19673 472
imp 472 19673
imp 19675 16
imp 19674 19676
imp 19677 16
imp 19664 19678
imp 19652 19679
all 19680
all 19681
spec 19635 1 19577
row 19639 19514 19682 19683
kc 1197 9234
= 28 133
imp 19473 19686
= 863 133
imp 19688 16
all 19689
imp 19690 16
+ 540 137
= 19692 134
imp 19693 16
all 19694
imp 19695 16
imp 19696 16
imp 19691 19697
imp 19698 16
imp 19478 19699
imp 19700 16
imp 19687 19701
imp 19702 16
+ 263 135
+ 1 138
= 19704 19705
imp 19706 16
all 19707
imp 19708 16
imp 19709 16
all 19710
imp 19711 16
imp 19712 880
imp 880 19712
imp 19714 16
imp 19713 19715
imp 19716 16
imp 19490 19717
imp 19703 19718
all 19719
spec 19681 8 19639
row 19685 19514 19720 19721
kc 1200 9236
imp 472 19511
imp 19724 16
imp 19512 19725
imp 19726 16
imp 19448 19727
imp 856 19728
spec 19719 7 19685
row 19723 19514 19729 19730
kc 1197 9236
row 19732 19514 856 1195
kc 1200 9239
mp 856 19723 19732
row 19734 19514 19728 19735
kc 1197 9239
row 19737 19514 19448 1195
kc 1200 9242
mp 19448 19734 19737
row 19739 19514 19727 19740
kc 1197 9242
cc 19512 19514
cc 19724 19743
row 19742 19744 19513 1195
kc 1200 9245
row 19746 19744 19512 1195
kc 1197 9245
mp 19512 19742 19746
row 19748 19744 16 19749
kc 1200 9248
intro 19748
row 19751 19743 19725 19752
kc 1197 9248
intro 19751
row 19754 19514 19726 19755
kc 1200 9251
mp 19726 19739 19754
row 19757 19514 16 19758
kc 1197 9251
imp 19513 16
intro 19757
row 19760 19468 19761 19762
kc 1200 9253
dne 19760
row 19764 19468 19512 19765
kc 1197 9253
row 19767 19468 623 1195
kc 1200 9256
= 540 8
imp 19770 16
all 19771
imp 19772 16
= 19349 19705
imp 19774 16
all 19775
imp 19776 16
imp 19777 16
all 19778
imp 19779 16
imp 19773 19780
all 19781
spec 622 28 19767
row 19769 19468 19782 19783
kc 1197 9256
imp 19459 19511
spec 19781 137 19769
row 19785 19468 19786 19787
kc 1200 9258
row 19789 19468 19459 1195
kc 1197 9258
mp 19459 19785 19789
row 19791 19468 19511 19792
kc 1200 9261
mp 19511 19764 19791
row 19794 19468 472 19795
kc 1197 9261
subst 880 7 1 19501 19794
row 19797 19468 362 19798
kc 1200 9264
mp 362 19454 19797
row 19800 19468 16 19801
kc 1197 9264
intro 19800
row 19803 19467 19449 19804
kc 1200 9267
gen 19803
row 19806 19427 19450 19807
kc 1197 9267
mp 19450 19436 19806
row 19809 19427 16 19810
kc 1200 9270
imp 644 16
intro 19809
row 19812 19426 19813 19814
kc 1197 9270
dne 19812
row 19816 19426 58 19817
kc 1200 9273
intro 19816
row 19819 19314 409 19820
kc 1197 9273
mp 409 19422 19819
row 19822 19314 16 19823
kc 1200 9275
intro 19822
row 19825 19313 412 19826
kc 1197 9275
intro 19825
row 19828 1173 413 19829
kc 1200 9278
gen 19828
row 19831 1173 414 19832
kc 1197 9278
gen 19831
row 19834 1173 415 19835
kc 1200 9280
gen 19834
row 19837 1173 416 19838
kc 1197 9280
mp 416 19308 19837
row 19840 1173 1210 19841
kc 1200 9283
imp 431 1210
intro 19840
row 19843 1172 19844 19845
kc 1197 9283
cc 428 1172
row 19847 19848 862 1195
kc 1200 9286
= 845 1
imp 19851 16
all 19852
imp 19853 16
imp 19854 16
imp 552 19855
imp 19856 16
imp 675 19857
imp 19858 16
imp 705 19859
imp 19860 16
imp 19448 472
imp 19861 19862
all 19863
all 19864
all 19865
spec 861 1 19847
row 19850 19848 19866 19867
kc 1197 9286
imp 19473 362
+ 540 28
= 19871 1
imp 19872 16
all 19873
imp 19874 16
imp 19875 16
imp 19009 19876
imp 19877 16
imp 19478 19878
imp 19879 16
imp 19870 19880
imp 19881 16
imp 19490 472
imp 19882 19883
all 19884
all 19885
spec 19865 8 19850
row 19869 19848 19886 19887
kc 1200 9289
spec 19885 7 19869
row 19889 19848 19864 19890
kc 1197 9289
= 1 1
imp 362 19893
+ 347 1
= 19895 1
imp 19896 16
all 19897
imp 19898 16
imp 19899 16
imp 368 19900
imp 19901 16
imp 368 19902
imp 19903 16
imp 19894 19904
imp 19905 16
imp 19906 58
imp 428 19907
spec 19863 1 19889
row 19892 19848 19908 19909
kc 1200 9292
row 19911 19848 428 1195
kc 1197 9292
mp 428 19892 19911
row 19913 19848 19907 19914
kc 1200 9295
cc 19905 19848
row 19916 19917 19905 1195
kc 1197 9295
cc 362 19917
refl 1
law 19921
row 19919 19920 19893 19922
kc 1200 9297
intro 19919
row 19924 19917 19894 19925
kc 1197 9297
mp 19894 19916 19924
row 19927 19917 19904 19928
kc 1200 9300
cc 368 19917
cc 19901 19931
row 19930 19932 19901 1195
kc 1197 9300
row 19934 19932 368 1195
kc 1200 9302
mp 368 19930 19934
row 19936 19932 19900 19937
kc 1197 9302
cc 19898 19932
row 19939 19940 19898 1195
kc 1200 9305
* 8 1
+ 19943 1
= 19944 1
imp 19945 16
spec 19897 1 19939
row 19942 19940 19946 19947
kc 1197 9305
+ 1 1
= 19950 1
add0 1
law 19952
row 19949 19940 19951 19953
kc 1200 9308
= 19943 1
mul0 8
law 19957
row 19955 19940 19956 19958
kc 1197 9308
= 19944 19944
refl 19944
law 19962
row 19960 19940 19961 19963
kc 1200 9311
= 19944 19950
* 28 1
+ 19967 1
= 19968 15187
subst 19969 19943 1 19955 19960
row 19965 19940 19966 19970
kc 1197 9311
= 19968 7
subst 19973 19950 1 19949 19965
row 19972 19940 19945 19974
kc 1200 9314
mp 19945 19942 19972
row 19976 19940 16 19977
kc 1197 9314
intro 19976
row 19979 19932 19899 19980
kc 1200 9317
mp 19899 19936 19979
row 19982 19932 16 19983
kc 1197 9317
intro 19982
row 19985 19931 19902 19986
kc 1200 9319
intro 19985
row 19988 19917 19903 19989
kc 1197 9319
mp 19903 19927 19988
row 19991 19917 16 19992
kc 1200 9322
intro 19991
row 19994 19848 19906 19995
kc 1197 9322
mp 19906 19913 19994
row 19997 19848 58 19998
kc 1200 9325
intro 19997
row 20000 1172 429 20001
kc 1197 9325
gen 20000
row 20003 1172 430 20004
kc 1200 9328
gen 20003
row 20006 1172 431 20007
kc 1197 9328
mp 431 19843 20006
row 20009 1172 1210 20010
kc 1200 9330
imp 484 1210
intro 20009
row 20012 1171 20013 20014
kc 1197 9330
cc 454 1171
cc 471 20017
cc 476 20018
row 20016 20019 476 1195
kc 1200 9333
imp 432 16
cc 274 20019
cc 933 20023
cc 20022 20024
row 20021 20025 933 1195
kc 1197 9333
row 20027 20025 562 1195
kc 1200 9336
imp 19543 472
imp 19526 20030
imp 16698 20031
all 20032
all 20033
spec 561 133 20027
row 20029 20025 20034 20035
kc 1197 9336
= 16877 16724
imp 20038 16
all 20039
imp 20040 16
imp 20041 16
all 20042
imp 20043 16
= 863 263
imp 20045 16
all 20046
imp 20047 16
imp 19605 880
imp 20048 20049
imp 20044 20050
all 20051
spec 20033 8 20029
row 20037 20025 20052 20053
kc 1200 9339
imp 459 472
imp 442 20056
imp 283 20057
spec 20051 7 20037
row 20055 20025 20058 20059
kc 1197 9339
row 20061 20025 537 1195
kc 1200 9341
spec 536 133 20061
row 20063 20025 16673 20064
kc 1197 9341
= 16853 16691
imp 20067 16
all 20068
imp 20069 16
imp 20070 16
all 20071
imp 20072 16
imp 16698 20073
imp 16860 20074
all 20075
all 20076
spec 16672 8 20063
row 20066 20025 20077 20078
kc 1200 9344
+ 263 12937
= 16877 20081
imp 20082 16
all 20083
imp 20084 16
imp 20085 16
all 20086
imp 20087 16
= 12953 16724
imp 20089 16
all 20090
imp 20091 16
imp 20092 16
all 20093
imp 20094 16
imp 20095 20044
imp 20088 20096
all 20097
spec 20076 137 20066
row 20080 20025 20098 20099
kc 1197 9344
+ 134 266
= 275 20102
imp 20103 16
all 20104
imp 20105 16
imp 20106 16
all 20107
imp 20108 16
= 265 276
imp 20110 16
all 20111
imp 20112 16
imp 20113 16
all 20114
imp 20115 16
imp 20116 283
imp 20109 20117
spec 20097 7 20080
row 20101 20025 20118 20119
kc 1200 9347
row 20121 20025 704 1195
kc 1197 9347
spec 703 137 20121
row 20123 20025 19107 20124
kc 1200 9350
imp 19578 14498
= 19606 134
imp 20128 16
all 20129
imp 20130 16
imp 20131 16
imp 19605 20132
imp 20133 16
imp 19584 20134
imp 20135 16
imp 20127 20136
imp 20137 16
+ 28 12935
= 20139 20081
imp 20140 16
all 20141
imp 20142 16
imp 20143 16
all 20144
imp 20145 16
imp 20138 20146
all 20147
spec 19106 133 20123
row 20126 20025 20148 20149
kc 1197 9350
imp 454 20109
spec 20147 8 20126
row 20151 20025 20152 20153
kc 1200 9352
row 20155 20025 454 1195
kc 1197 9352
mp 454 20151 20155
row 20157 20025 20109 20158
kc 1200 9355
mp 20109 20101 20157
row 20160 20025 20117 20161
kc 1197 9355
row 20163 20025 537 1195
kc 1200 9357
spec 536 133 20163
row 20165 20025 16673 20166
kc 1197 9357
= 16784 16691
imp 20169 16
all 20170
imp 20171 16
imp 20172 16
all 20173
imp 20174 16
imp 16698 20175
imp 16791 20176
all 20177
all 20178
spec 16672 137 20165
row 20168 20025 20179 20180
kc 1200 9360
+ 134 12935
= 20183 16724
imp 20184 16
all 20185
imp 20186 16
imp 20187 16
all 20188
imp 20189 16
imp 20190 20095
imp 12961 20191
all 20192
spec 20178 28 20168
row 20182 20025 20193 20194
kc 1197 9360
imp 19043 20116
imp 274 20197
spec 20192 7 20182
row 20196 20025 20198 20199
kc 1200 9362
row 20201 20025 274 1195
kc 1197 9362
mp 274 20196 20201
row 20203 20025 20197 20204
kc 1200 9365
row 20206 20025 789 1195
kc 1197 9365
+ 28 16679
= 20209 16682
imp 20210 16
all 20211
imp 20212 16
imp 20213 16
all 20214
imp 20215 16
imp 16698 20216
all 20217
all 20218
spec 788 133 20206
row 20208 20025 20219 20220
kc 1200 9367
+ 137 12935
= 20223 16724
imp 20224 16
all 20225
imp 20226 16
imp 20227 16
all 20228
imp 20229 16
= 20139 16878
imp 20231 16
all 20232
imp 20233 16
imp 20234 16
all 20235
imp 20236 16
imp 20230 20237
all 20238
spec 20218 7 20208
row 20222 20025 20239 20240
kc 1197 9367
+ 28 264
= 20243 267
imp 20244 16
all 20245
imp 20246 16
imp 20247 16
all 20248
imp 20249 16
imp 20250 19043
spec 20238 28 20222
row 20242 20025 20251 20252
kc 1200 9370
row 20254 20025 704 1195
kc 1197 9370
spec 703 28 20254
row 20256 20025 14521 20257
kc 1200 9373
imp 19578 363
= 19606 133
imp 20261 16
all 20262
imp 20263 16
imp 20264 16
imp 19605 20265
imp 20266 16
imp 19584 20267
imp 20268 16
imp 20260 20269
imp 20270 16
= 20139 12954
imp 20272 16
all 20273
imp 20274 16
imp 20275 16
all 20276
imp 20277 16
imp 20271 20278
all 20279
spec 14520 133 20256
row 20259 20025 20280 20281
kc 1197 9373
imp 471 20250
spec 20279 7 20259
row 20283 20025 20284 20285
kc 1200 9375
row 20287 20025 471 1195
kc 1197 9375
mp 471 20283 20287
row 20289 20025 20250 20290
kc 1200 9378
mp 20250 20242 20289
row 20292 20025 19043 20293
kc 1197 9378
mp 19043 20203 20292
row 20295 20025 20116 20296
kc 1200 9381
mp 20116 20160 20295
row 20298 20025 283 20299
kc 1197 9381
mp 283 20055 20298
row 20301 20025 20057 20302
kc 1200 9384
imp 442 16
cc 20305 20025
cc 452 20306
row 20304 20307 454 1195
kc 1197 9384
cc 434 20307
cc 451 20310
row 20309 20311 452 1195
kc 1200 9387
row 20313 20311 451 1195
kc 1197 9387
mp 451 20309 20313
row 20315 20311 16 20316
kc 1200 9389
intro 20315
row 20318 20310 452 20319
kc 1197 9389
intro 20318
row 20321 20307 453 20322
kc 1200 9392
mp 453 20304 20321
row 20324 20307 16 20325
kc 1197 9392
imp 452 16
intro 20324
row 20327 20306 20328 20329
kc 1200 9394
dne 20327
row 20331 20306 451 20332
kc 1197 9394
row 20334 20306 937 1195
kc 1200 9397
imp 18581 652
imp 1018 20337
all 20338
spec 936 1 20334
row 20336 20306 20339 20340
kc 1197 9397
= 1014 134
imp 20343 16
all 20344
imp 20345 16
= 1 133
imp 20347 16
imp 20348 438
imp 20346 20349
spec 20338 133 20336
row 20342 20306 20350 20351
kc 1200 9399
row 20353 20306 1019 1195
kc 1197 9399
spec 1018 133 20353
row 20355 20306 20346 20356
kc 1200 9402
mp 20346 20342 20355
row 20358 20306 20349 20359
kc 1197 9402
cc 20347 20306
row 20361 20362 20022 1195
kc 1200 9404
row 20364 20362 20347 1195
kc 1197 9404
row 20366 20362 19893 19922
kc 1200 9407
subst 58 1 133 20364 20366
row 20368 20362 432 20369
kc 1197 9407
mp 432 20361 20368
row 20371 20362 16 20372
kc 1200 9409
intro 20371
row 20374 20306 20348 20375
kc 1197 9409
mp 20348 20358 20374
row 20377 20306 438 20378
kc 1200 9412
mp 438 20331 20377
row 20380 20306 450 20381
kc 1197 9412
cc 442 20306
cc 447 20384
row 20383 20385 20305 1195
kc 1200 9415
row 20387 20385 442 1195
kc 1197 9415
mp 442 20383 20387
row 20389 20385 16 20390
kc 1200 9417
intro 20389
row 20392 20384 448 20393
kc 1197 9417
intro 20392
row 20395 20306 449 20396
kc 1200 9420
mp 449 20380 20395
row 20398 20306 16 20399
kc 1197 9420
imp 20305 16
intro 20398
row 20401 20025 20402 20403
kc 1200 9423
dne 20401
row 20405 20025 442 20406
kc 1197 9423
mp 442 20301 20405
row 20408 20025 20056 20409
kc 1200 9426
imp 459 16
cc 20412 20025
cc 469 20413
row 20411 20414 471 1195
kc 1197 9426
cc 455 20414
cc 468 20417
row 20416 20418 469 1195
kc 1200 9429
row 20420 20418 468 1195
kc 1197 9429
mp 468 20416 20420
row 20422 20418 16 20423
kc 1200 9431
intro 20422
row 20425 20417 469 20426
kc 1197 9431
intro 20425
row 20428 20414 470 20429
kc 1200 9434
mp 470 20411 20428
row 20431 20414 16 20432
kc 1197 9434
imp 469 16
intro 20431
row 20434 20413 20435 20436
kc 1200 9437
dne 20434
row 20438 20413 468 20439
kc 1197 9437
row 20441 20413 937 1195
kc 1200 9439
spec 936 1 20441
row 20443 20413 20339 20444
kc 1197 9439
spec 20338 133 20443
row 20446 20413 20350 20447
kc 1200 9442
row 20449 20413 1019 1195
kc 1197 9442
spec 1018 133 20449
row 20451 20413 20346 20452
kc 1200 9445
mp 20346 20446 20451
row 20454 20413 20349 20455
kc 1197 9445
cc 20347 20413
row 20457 20458 20022 1195
kc 1200 9448
row 20460 20458 20347 1195
kc 1197 9448
row 20462 20458 19893 19922
kc 1200 9451
subst 58 1 133 20460 20462
row 20464 20458 432 20465
kc 1197 9451
mp 432 20457 20464
row 20467 20458 16 20468
kc 1200 9454
intro 20467
row 20470 20413 20348 20471
kc 1197 9454
mp 20348 20454 20470
row 20473 20413 438 20474
kc 1200 9456
mp 438 20438 20473
row 20476 20413 467 20477
kc 1197 9456
cc 459 20413
cc 464 20480
row 20479 20481 20412 1195
kc 1200 9459
row 20483 20481 459 1195
kc 1197 9459
mp 459 20479 20483
row 20485 20481 16 20486
kc 1200 9461
intro 20485
row 20488 20480 465 20489
kc 1197 9461
intro 20488
row 20491 20413 466 20492
kc 1200 9464
mp 466 20476 20491
row 20494 20413 16 20495
kc 1197 9464
imp 20412 16
intro 20494
row 20497 20025 20498 20499
kc 1200 9466
dne 20497
row 20501 20025 459 20502
kc 1197 9466
mp 459 20408 20501
row 20504 20025 472 20505
kc 1200 9469
mp 472 20021 20504
row 20507 20025 16 20508
kc 1197 9469
imp 20022 16
intro 20507
row 20510 20024 20511 20512
kc 1200 9471
cc 432 20024
row 20514 20515 933 1195
kc 1197 9471
imp 455 16
cc 20518 20515
row 20517 20519 471 1195
kc 1200 9474
cc 455 20519
cc 468 20522
row 20521 20523 20518 1195
kc 1197 9474
row 20525 20523 455 1195
kc 1200 9476
mp 455 20521 20525
row 20527 20523 16 20528
kc 1197 9476
intro 20527
row 20530 20522 469 20531
kc 1200 9479
intro 20530
row 20533 20519 470 20534
kc 1197 9479
mp 470 20517 20533
row 20536 20519 16 20537
kc 1200 9482
imp 20518 16
intro 20536
row 20539 20515 20540 20541
kc 1197 9482
dne 20539
row 20543 20515 455 20544
kc 1200 9484
row 20546 20515 432 1195
kc 1197 9484
mp 432 20543 20546
row 20548 20515 204 20549
kc 1200 9487
row 20551 20515 18667 18669
kc 1197 9487
subst 228 7 28 20548 20551
row 20553 20515 880 20554
kc 1200 9490
+ 134 485
+ 133 487
= 20557 20558
imp 20559 16
all 20560
imp 20561 16
imp 20562 16
all 20563
imp 20564 16
= 137 28
imp 20565 20566
imp 20567 16
cc 20568 20515
row 20556 20569 502 1195
kc 1197 9490
+ 263 485
= 20572 488
imp 20573 16
all 20574
imp 20575 16
imp 20576 16
all 20577
imp 20578 16
= 133 7
imp 20579 20580
imp 20580 20579
imp 20582 16
imp 20581 20583
imp 20584 16
all 20585
spec 501 137 20556
row 20571 20569 20586 20587
kc 1200 9493
imp 20566 20565
imp 20590 16
imp 20567 20591
imp 20592 16
spec 20585 28 20571
row 20589 20569 20593 20594
kc 1197 9493
cc 20567 20569
cc 20590 20597
row 20596 20598 20568 1195
kc 1200 9496
row 20600 20598 20567 1195
kc 1197 9496
mp 20567 20596 20600
row 20602 20598 16 20603
kc 1200 9498
intro 20602
row 20605 20597 20591 20606
kc 1197 9498
intro 20605
row 20608 20569 20592 20609
kc 1200 9501
mp 20592 20589 20608
row 20611 20569 16 20612
kc 1197 9501
imp 20568 16
intro 20611
row 20614 20515 20615 20616
kc 1200 9504
dne 20614
row 20618 20515 20567 20619
kc 1197 9504
row 20621 20515 432 1195
kc 1200 9506
row 20623 20515 274 1195
kc 1197 9506
+ 263 189
+ 134 347
= 20626 20627
imp 20628 16
all 20629
imp 20630 16
imp 20631 16
all 20632
imp 20633 16
subst 20634 133 1 20621 20623
row 20625 20515 20565 20635
kc 1200 9509
mp 20565 20618 20625
row 20637 20515 20566 20638
kc 1197 9509
= 137 7
subst 20580 28 7 20553 20637
row 20640 20515 20641 20642
kc 1200 9512
imp 434 16
cc 20645 20515
row 20644 20646 454 1195
kc 1197 9512
cc 434 20646
cc 451 20649
row 20648 20650 20645 1195
kc 1200 9515
row 20652 20650 434 1195
kc 1197 9515
mp 434 20648 20652
row 20654 20650 16 20655
kc 1200 9518
intro 20654
row 20657 20649 452 20658
kc 1197 9518
intro 20657
row 20660 20646 453 20661
kc 1200 9521
mp 453 20644 20660
row 20663 20646 16 20664
kc 1197 9521
imp 20645 16
intro 20663
row 20666 20515 20667 20668
kc 1200 9523
dne 20666
row 20670 20515 434 20671
kc 1197 9523
row 20673 20515 432 1195
kc 1200 9526
mp 432 20670 20673
row 20675 20515 433 20676
kc 1197 9526
subst 880 137 7 20640 20675
row 20678 20515 472 20679
kc 1200 9528
mp 472 20514 20678
row 20681 20515 16 20682
kc 1197 9528
intro 20681
row 20684 20024 20022 20685
kc 1200 9531
mp 20022 20510 20684
row 20687 20024 16 20688
kc 1197 9531
imp 933 16
intro 20687
row 20690 20023 20691 20692
kc 1200 9533
dne 20690
row 20694 20023 472 20695
kc 1197 9533
intro 20694
row 20697 20019 473 20698
kc 1200 9536
mp 473 20016 20697
row 20700 20019 475 20701
kc 1197 9536
cc 472 20019
row 20703 20704 537 1195
kc 1200 9538
spec 536 133 20703
row 20706 20704 16673 20707
kc 1197 9538
spec 16672 137 20706
row 20709 20704 20179 20710
kc 1200 9541
= 12953 19619
imp 20713 16
all 20714
imp 20715 16
imp 20716 16
all 20717
imp 20718 16
imp 20044 20095
imp 20719 20720
all 20721
spec 20178 8 20709
row 20712 20704 20722 20723
kc 1197 9541
= 265 19029
imp 20726 16
all 20727
imp 20728 16
imp 20729 16
all 20730
imp 20731 16
= 275 267
imp 20733 16
all 20734
imp 20735 16
imp 20736 16
all 20737
imp 20738 16
imp 20739 274
imp 20732 20740
spec 20721 28 20712
row 20725 20704 20741 20742
kc 1200 9543
row 20744 20704 789 1195
kc 1197 9543
spec 788 133 20744
row 20746 20704 20219 20747
kc 1200 9546
= 20139 19619
imp 20750 16
all 20751
imp 20752 16
imp 20753 16
all 20754
imp 20755 16
imp 20044 20756
all 20757
spec 20218 8 20746
row 20749 20704 20758 20759
kc 1197 9546
imp 20109 20732
spec 20757 137 20749
row 20761 20704 20762 20763
kc 1200 9549
row 20765 20704 704 1195
kc 1197 9549
spec 703 137 20765
row 20767 20704 19107 20768
kc 1200 9551
spec 19106 133 20767
row 20770 20704 20148 20771
kc 1197 9551
spec 20147 8 20770
row 20773 20704 20152 20774
kc 1200 9554
row 20776 20704 454 1195
kc 1197 9554
mp 454 20773 20776
row 20778 20704 20109 20779
kc 1200 9557
mp 20109 20761 20778
row 20781 20704 20732 20782
kc 1197 9557
mp 20732 20725 20781
row 20784 20704 20740 20785
kc 1200 9560
row 20787 20704 472 1195
kc 1197 9560
= 8 8
refl 8
law 20791
row 20789 20704 20790 20792
kc 1200 9563
subst 204 8 7 20787 20789
row 20794 20704 228 20795
kc 1197 9563
row 20797 20704 704 1195
kc 1200 9565
spec 703 28 20797
row 20799 20704 14521 20800
kc 1197 9565
spec 14520 133 20799
row 20802 20704 20280 20803
kc 1200 9568
spec 20279 7 20802
row 20805 20704 20284 20806
kc 1197 9568
row 20808 20704 471 1195
kc 1200 9571
mp 471 20805 20808
row 20810 20704 20250 20811
kc 1197 9571
subst 20278 7 8 20794 20810
row 20813 20704 20739 20814
kc 1200 9573
mp 20739 20784 20813
row 20816 20704 274 20817
kc 1197 9573
intro 20816
row 20819 20019 474 20820
kc 1200 9576
mp 474 20700 20819
row 20822 20019 16 20823
kc 1197 9576
intro 20822
row 20825 20018 477 20826
kc 1200 9579
intro 20825
row 20828 20017 478 20829
kc 1197 9579
intro 20828
row 20831 1171 479 20832
kc 1200 9582
gen 20831
row 20834 1171 480 20835
kc 1197 9582
gen 20834
row 20837 1171 481 20838
kc 1200 9585
gen 20837
row 20840 1171 482 20841
kc 1197 9585
gen 20840
row 20843 1171 483 20844
kc 1200 9588
gen 20843
row 20846 1171 484 20847
kc 1197 9588
mp 484 20012 20846
row 20849 1171 1210 20850
kc 1200 9590
imp 502 1210
intro 20849
row 20852 1170 20853 20854
kc 1197 9590
cc 499 1170
row 20856 20857 499 1195
kc 1200 9593
cc 495 20857
cc 933 20860
row 20859 20861 495 1195
kc 1197 9593
imp 1069 16
+ 133 485
+ 137 487
= 20865 20866
imp 20867 16
all 20868
imp 20869 16
imp 20870 16
all 20871
imp 20872 16
imp 20873 1069
imp 1069 20873
imp 20875 16
imp 20874 20876
cc 20877 1170
cc 20873 20878
cc 20864 20879
cc 492 20880
row 20863 20881 20864 1195
kc 1200 9595
cc 20864 20881
row 20883 20884 492 1195
kc 1197 9595
imp 20566 16
* 1 28
+ 133 20888
= 20889 20866
imp 20890 16
all 20891
imp 20892 16
cc 20592 1170
cc 20565 20894
cc 20887 20895
cc 20893 20896
cc 20887 20897
cc 489 20898
row 20886 20899 20887 1195
kc 1200 9598
+ 28 1
= 20902 28
add0 28
law 20904
row 20901 20899 20903 20905
kc 1197 9598
row 20907 20899 1065 1195
kc 1200 9600
spec 1064 7 20907
row 20909 20899 1064 20910
kc 1197 9600
= 488 488
refl 488
law 20914
row 20912 20899 20913 20915
kc 1200 9603
= 488 20902
= 486 961
subst 20919 487 1 20909 20912
row 20917 20899 20918 20920
kc 1197 9603
= 488 28
= 486 7
subst 20924 20902 28 20901 20917
row 20922 20899 20923 20925
kc 1200 9605
row 20927 20899 489 1195
kc 1197 9605
= 486 28
= 20889 7
subst 20931 488 28 20922 20927
row 20929 20899 20930 20932
kc 1200 9608
+ 137 1
= 20935 137
add0 137
law 20937
row 20934 20899 20936 20938
kc 1197 9608
row 20940 20899 1065 1195
kc 1200 9611
= 485 1
spec 1064 8 20940
row 20942 20899 20943 20944
kc 1197 9611
= 486 486
refl 486
law 20948
row 20946 20899 20947 20949
kc 1200 9613
= 486 20935
= 20889 970
subst 20953 485 1 20942 20946
row 20951 20899 20952 20954
kc 1197 9613
= 486 137
subst 20931 20935 137 20934 20951
row 20956 20899 20957 20958
kc 1200 9616
row 20960 20899 20947 20949
kc 1197 9616
= 137 486
= 7 20889
subst 20964 486 137 20956 20960
row 20962 20899 20963 20965
kc 1200 9619
subst 20580 486 28 20929 20962
row 20967 20899 20566 20968
kc 1197 9619
mp 20566 20886 20967
row 20970 20899 16 20971
kc 1200 9622
intro 20970
row 20973 20898 490 20974
kc 1197 9622
gen 20973
row 20976 20884 491 20977
kc 1200 9625
mp 491 20883 20976
row 20979 20884 16 20980
kc 1197 9625
imp 20864 16
intro 20979
row 20982 20881 20983 20984
kc 1200 9627
dne 20982
row 20986 20881 1069 20987
kc 1197 9627
mp 1069 20863 20986
row 20989 20881 16 20990
kc 1200 9629
intro 20989
row 20992 20880 493 20993
kc 1197 9629
gen 20992
row 20995 20861 494 20996
kc 1200 9632
mp 494 20859 20995
row 20998 20861 16 20999
kc 1197 9632
intro 20998
row 21001 20860 20691 21002
kc 1200 9634
dne 21001
row 21004 20860 472 21005
kc 1197 9634
intro 21004
row 21007 20857 496 21008
kc 1200 9637
mp 496 20856 21007
row 21010 20857 498 21011
kc 1197 9637
cc 472 20857
row 21013 21014 472 1195
kc 1200 9639
row 21016 21014 515 1195
kc 1197 9639
+ 28 485
= 21019 488
imp 21020 16
all 21021
imp 21022 16
imp 21023 16
all 21024
imp 21025 16
all 21026
spec 514 1 21016
row 21018 21014 21027 21028
kc 1200 9642
= 486 20866
imp 21031 16
all 21032
imp 21033 16
imp 21034 16
all 21035
imp 21036 16
spec 21026 8 21018
row 21030 21014 21037 21038
kc 1197 9642
= 20865 488
imp 21041 16
all 21042
imp 21043 16
imp 21044 16
all 21045
imp 21046 16
subst 21047 8 7 21013 21030
row 21040 21014 495 21048
kc 1200 9644
intro 21040
row 21050 20857 497 21051
kc 1197 9644
mp 497 21010 21050
row 21053 20857 16 21054
kc 1200 9647
intro 21053
row 21056 1170 500 21057
kc 1197 9647
gen 21056
row 21059 1170 501 21060
kc 1200 9650
gen 21059
row 21062 1170 502 21063
kc 1197 9650
mp 502 20852 21062
row 21065 1170 1210 21066
kc 1200 9652
imp 515 1210
intro 21065
row 21068 1169 21069 21070
kc 1197 9652
cc 512 1169
row 21072 21073 512 1195
kc 1200 9655
+ 8 19967
+ 8 347
= 21076 21077
imp 21078 16
all 21079
imp 21080 16
imp 21081 16
spec 511 1 21072
row 21075 21073 21082 21083
kc 1197 9655
cc 21080 21073
row 21085 21086 21080 1195
kc 1200 9657
+ 7 19943
= 21089 21089
imp 21090 16
spec 21079 1 21085
row 21088 21086 21091 21092
kc 1197 9657
refl 21089
law 21095
row 21094 21086 21090 21096
kc 1200 9660
mp 21090 21088 21094
row 21098 21086 16 21099
kc 1197 9660
intro 21098
row 21101 21073 21081 21102
kc 1200 9663
mp 21081 21075 21101
row 21104 21073 16 21105
kc 1197 9663
intro 21104
row 21107 1169 513 21108
kc 1200 9666
gen 21107
row 21110 1169 514 21111
kc 1197 9666
gen 21110
row 21113 1169 515 21114
kc 1200 9668
mp 515 21068 21113
row 21116 1169 1210 21117
kc 1197 9668
imp 537 1210
intro 21116
row 21119 1168 21120 21121
kc 1200 9671
imp 531 16
cc 146 1168
cc 524 21125
cc 21124 21126
row 21123 21127 146 1195
kc 1197 9671
imp 20732 16
cc 274 1168
cc 19036 21131
cc 21130 21132
cc 143 21133
row 21129 21134 21130 1195
kc 1200 9673
cc 21130 21134
row 21136 21137 143 1195
kc 1197 9673
imp 20719 16
= 20183 19619
imp 21141 16
all 21142
imp 21143 16
imp 21144 16
all 21145
imp 21146 16
cc 12961 1168
cc 21147 21148
cc 21140 21149
cc 12952 21150
cc 21140 21151
cc 140 21152
row 21139 21153 21140 1195
kc 1200 9676
cc 21140 21153
row 21155 21156 21147 1195
kc 1197 9676
+ 134 16681
= 16784 21159
imp 21160 16
all 21161
imp 21162 16
imp 21163 16
all 21164
imp 21165 16
imp 21166 16
= 13599 12954
imp 21168 16
all 21169
imp 21170 16
+ 263 16679
= 21172 21159
imp 21173 16
all 21174
imp 21175 16
imp 21176 16
all 21177
imp 21178 16
+ 263 16681
= 16784 21180
imp 21181 16
all 21182
imp 21183 16
imp 21184 16
all 21185
imp 21186 16
cc 21187 1168
cc 21179 21188
cc 21167 21189
cc 21171 21190
cc 21167 21191
cc 13612 21192
cc 21167 21193
cc 21144 21194
row 21158 21195 21167 1195
kc 1200 9679
cc 21167 21195
row 21197 21198 21144 1195
kc 1197 9679
+ 16678 16642
+ 263 16644
= 21201 21202
imp 21203 16
all 21204
imp 21205 16
imp 21206 16
all 21207
imp 21208 16
imp 21209 16
* 16678 28
+ 263 21211
= 21212 21159
imp 21213 16
all 21214
imp 21215 16
+ 134 16792
= 13599 21217
* 16678 133
+ 12934 21219
= 21220 21180
imp 21221 16
all 21222
imp 21223 16
+ 12934 16642
= 21225 21202
imp 21226 16
all 21227
imp 21228 16
imp 21229 16
all 21230
imp 21231 16
+ 12934 16644
= 21201 21233
imp 21234 16
all 21235
imp 21236 16
imp 21237 16
all 21238
imp 21239 16
cc 21240 1168
cc 21232 21241
cc 21210 21242
cc 21224 21243
cc 21210 21244
cc 21218 21245
cc 21210 21246
cc 21216 21247
cc 21210 21248
cc 21141 21249
row 21200 21250 21210 1195
kc 1200 9682
cc 21208 21250
row 21252 21253 21208 1195
kc 1197 9682
* 16678 147
+ 12934 21256
= 21257 21159
imp 21258 16
all 21259
imp 21260 16
imp 21261 16
spec 21207 955 21252
row 21255 21253 21262 21263
kc 1200 9685
cc 21260 21253
row 21265 21266 21260 1195
kc 1197 9685
* 12934 955
+ 263 21269
* 12934 568
+ 133 21271
= 21270 21272
imp 21273 16
spec 21259 568 21265
row 21268 21266 21274 21275
kc 1200 9687
row 21277 21266 1097 1195
kc 1197 9687
spec 1096 133 21277
row 21279 21266 13262 21280
kc 1200 9689
+ 133 13155
+ 13155 133
= 21283 21284
spec 13261 13155 21279
row 21282 21266 21285 21286
kc 1197 9689
* 7 12934
+ 21289 21283
= 21290 21290
refl 21290
law 21292
row 21288 21266 21291 21293
kc 1200 9692
+ 21289 21284
= 21290 21296
* 8 16678
* 137 16678
+ 134 21299
+ 21298 21300
+ 21298 7
= 21301 21302
subst 21303 21283 21284 21282 21288
row 21295 21266 21297 21304
kc 1197 9692
row 21306 21266 1084 1195
kc 1200 9694
+ 263 811
+ 263 7
+ 8 21310
= 21309 21311
all 21312
all 21313
spec 1083 133 21306
row 21308 21266 21314 21315
kc 1197 9694
+ 134 21302
+ 21298 13259
= 21318 21319
all 21320
spec 21313 21289 21308
row 21317 21266 21321 21322
kc 1200 9697
+ 21289 13155
+ 133 21325
= 21326 21290
spec 21320 13155 21317
row 21324 21266 21327 21328
kc 1197 9697
= 21326 21296
+ 21298 21299
+ 134 21332
= 21333 7
subst 21334 21290 21296 21295 21324
row 21330 21266 21331 21335
kc 1200 9699
row 21337 21266 1052 1195
kc 1197 9699
* 7 16678
= 16681 21340
all 21341
spec 1051 12934 21337
row 21339 21266 21342 21343
kc 1200 9702
= 16792 13155
spec 21341 28 21339
row 21345 21266 21346 21347
kc 1197 9702
+ 21289 16792
= 21350 21350
refl 21350
law 21352
row 21349 21266 21351 21353
kc 1200 9704
= 21350 21325
* 16678 137
+ 21298 21357
= 21358 21302
subst 21359 16792 13155 21345 21349
row 21355 21266 21356 21360
kc 1197 9704
row 21362 21266 1052 1195
kc 1200 9707
spec 1051 12934 21362
row 21364 21266 21342 21365
kc 1197 9707
= 12937 21289
spec 21341 7 21364
row 21367 21266 21368 21369
kc 1200 9710
+ 12937 16792
= 21372 21372
refl 21372
law 21374
row 21371 21266 21373 21375
kc 1197 9710
= 21372 21350
+ 16679 21357
+ 7 21357
= 21379 21380
subst 21381 12937 21289 21367 21371
row 21377 21266 21378 21382
kc 1200 9713
= 21372 21325
= 21379 7
subst 21386 21350 21325 21355 21377
row 21384 21266 21385 21387
kc 1197 9713
row 21389 21266 1048 1195
kc 1200 9715
* 16641 811
+ 16642 16644
= 21392 21393
all 21394
all 21395
spec 1047 12934 21389
row 21391 21266 21396 21397
kc 1197 9715
* 16678 811
+ 16679 16681
= 21400 21401
all 21402
spec 21395 7 21391
row 21399 21266 21403 21404
kc 1200 9717
* 12934 1066
= 21407 21372
spec 21402 28 21399
row 21406 21266 21408 21409
kc 1197 9717
= 21407 21325
* 16678 563
= 21413 7
subst 21414 21372 21325 21384 21406
row 21411 21266 21412 21415
kc 1200 9720
row 21417 21266 1097 1195
kc 1197 9720
= 961 13224
all 21420
spec 1096 28 21417
row 21419 21266 21421 21422
kc 1200 9722
spec 21420 7 21419
row 21424 21266 10888 21425
kc 1197 9722
= 21271 21271
refl 21271
law 21429
row 21427 21266 21428 21430
kc 1200 9725
= 21271 21407
* 16678 955
= 21434 16681
subst 21435 568 1066 21424 21427
row 21432 21266 21433 21436
kc 1197 9725
= 21271 21325
= 21434 7
subst 21440 21407 21325 21411 21432
row 21438 21266 21439 21441
kc 1200 9727
= 21272 21272
refl 21272
law 21445
row 21443 21266 21444 21446
kc 1197 9727
= 21272 21326
+ 134 21434
= 21450 13259
subst 21451 21271 21325 21438 21443
row 21448 21266 21449 21452
kc 1200 9730
= 21272 21296
= 21450 7
subst 21456 21326 21296 21330 21448
row 21454 21266 21455 21457
kc 1197 9730
row 21459 21266 21444 21446
kc 1200 9732
= 21296 21272
= 7 21450
subst 21463 21272 21296 21454 21459
row 21461 21266 21462 21464
kc 1197 9732
row 21466 21266 1097 1195
kc 1200 9734
spec 1096 133 21466
row 21468 21266 13262 21469
kc 1197 9734
spec 13261 13155 21468
row 21471 21266 21285 21472
kc 1200 9737
row 21474 21266 21291 21293
kc 1197 9737
subst 21303 21283 21284 21471 21474
row 21476 21266 21297 21477
kc 1200 9739
row 21479 21266 1094 1195
kc 1197 9739
* 28 16641
+ 21482 8
+ 21483 7
+ 21482 811
= 21484 21485
all 21486
all 21487
spec 1093 21289 21479
row 21481 21266 21488 21489
kc 1200 9742
+ 21298 134
+ 21492 7
= 21493 21319
all 21494
spec 21487 133 21481
row 21491 21266 21495 21496
kc 1197 9742
+ 21289 133
+ 21499 13155
= 21500 21290
spec 21494 13155 21491
row 21498 21266 21501 21502
kc 1200 9744
= 21500 21296
+ 21492 21299
= 21506 7
subst 21507 21290 21296 21476 21498
row 21504 21266 21505 21508
kc 1197 9744
row 21510 21266 1052 1195
kc 1200 9747
spec 1051 12934 21510
row 21512 21266 21342 21513
kc 1197 9747
spec 21341 28 21512
row 21515 21266 21346 21516
kc 1200 9749
+ 21499 16792
= 21519 21519
refl 21519
law 21521
row 21518 21266 21520 21522
kc 1197 9749
= 21519 21500
+ 21492 21357
= 21526 21493
subst 21527 16792 13155 21515 21518
row 21524 21266 21525 21528
kc 1200 9752
row 21530 21266 1097 1195
kc 1197 9752
spec 1096 133 21530
row 21532 21266 13262 21533
kc 1200 9755
+ 133 21289
= 21536 21499
spec 13261 21289 21532
row 21535 21266 21537 21538
kc 1197 9755
row 21540 21266 1052 1195
kc 1200 9758
spec 1051 12934 21540
row 21542 21266 21342 21543
kc 1197 9758
spec 21341 7 21542
row 21545 21266 21368 21546
kc 1200 9760
= 19619 19619
refl 19619
law 21550
row 21548 21266 21549 21551
kc 1197 9760
= 19619 21536
= 16853 13259
subst 21555 12937 21289 21545 21548
row 21553 21266 21554 21556
kc 1200 9763
= 19619 21499
= 16853 7
subst 21560 21536 21499 21535 21553
row 21558 21266 21559 21561
kc 1197 9763
+ 19619 16792
= 21564 21564
refl 21564
law 21566
row 21563 21266 21565 21567
kc 1200 9766
= 21564 21519
+ 16853 21357
= 21571 21380
subst 21572 19619 21499 21558 21563
row 21569 21266 21570 21573
kc 1197 9766
= 21564 21500
= 21571 7
subst 21577 21519 21500 21524 21569
row 21575 21266 21576 21578
kc 1200 9769
= 21564 21296
subst 21577 21500 21296 21504 21575
row 21580 21266 21581 21582
kc 1197 9769
= 21564 21272
subst 21577 21296 21272 21461 21580
row 21584 21266 21585 21586
kc 1200 9771
row 21588 21266 21141 1195
kc 1197 9771
+ 20183 16792
= 21591 21591
refl 21591
law 21593
row 21590 21266 21592 21594
kc 1200 9774
= 21591 21564
+ 21212 21357
= 21598 21380
subst 21599 20183 19619 21588 21590
row 21596 21266 21597 21600
kc 1197 9774
= 21591 21272
= 21598 7
subst 21604 21564 21272 21584 21596
row 21602 21266 21603 21605
kc 1200 9777
row 21607 21266 1097 1195
kc 1197 9777
+ 7 263
= 21310 21610
all 21611
spec 1096 134 21607
row 21609 21266 21612 21613
kc 1200 9780
+ 134 13155
+ 13155 134
= 21616 21617
spec 21611 13155 21609
row 21615 21266 21618 21619
kc 1197 9780
* 8 12934
+ 21622 21616
= 21623 21623
refl 21623
law 21625
row 21621 21266 21624 21626
kc 1200 9782
+ 21622 21617
= 21623 21629
* 28 16678
+ 263 21299
+ 21631 21632
+ 21631 7
= 21633 21634
subst 21635 21616 21617 21615 21621
row 21628 21266 21630 21636
kc 1197 9782
row 21638 21266 1094 1195
kc 1200 9785
* 137 16641
+ 21641 8
+ 21642 7
+ 21641 811
= 21643 21644
all 21645
all 21646
spec 1093 21622 21638
row 21640 21266 21647 21648
kc 1197 9785
+ 21631 263
+ 21651 7
+ 21631 21310
= 21652 21653
all 21654
spec 21646 134 21640
row 21650 21266 21655 21656
kc 1200 9788
+ 21622 134
+ 21659 13155
= 21660 21623
spec 21654 13155 21650
row 21658 21266 21661 21662
kc 1197 9788
= 21660 21629
+ 21651 21299
= 21666 7
subst 21667 21623 21629 21628 21658
row 21664 21266 21665 21668
kc 1200 9791
row 21670 21266 1052 1195
kc 1197 9791
spec 1051 12934 21670
row 21672 21266 21342 21673
kc 1200 9793
spec 21341 28 21672
row 21675 21266 21346 21676
kc 1197 9793
+ 21659 16792
= 21679 21679
refl 21679
law 21681
row 21678 21266 21680 21682
kc 1200 9795
= 21679 21660
+ 21651 21357
= 21686 21652
subst 21687 16792 13155 21675 21678
row 21684 21266 21685 21688
kc 1197 9795
row 21690 21266 1097 1195
kc 1200 9800
spec 1096 134 21690
row 21692 21266 21612 21693
kc 1197 9800
+ 134 21622
= 21696 21659
spec 21611 21622 21692
row 21695 21266 21697 21698
kc 1200 9807
row 21700 21266 1052 1195
kc 1197 9807
spec 1051 12934 21700
row 21702 21266 21342 21703
kc 1200 9816
= 12935 21622
spec 21341 8 21702
row 21705 21266 21706 21707
kc 1197 9816
= 20183 20183
refl 20183
law 21711
row 21709 21266 21710 21712
kc 1200 9821
= 20183 21696
= 21212 21310
subst 21716 12935 21622 21705 21709
row 21714 21266 21715 21717
kc 1197 9821
= 20183 21659
= 21212 7
subst 21721 21696 21659 21695 21714
row 21719 21266 21720 21722
kc 1200 9823
row 21724 21266 21592 21594
kc 1197 9823
= 21591 21679
subst 21599 20183 21659 21719 21724
row 21726 21266 21727 21728
kc 1200 9831
= 21591 21660
subst 21604 21679 21660 21684 21726
row 21730 21266 21731 21732
kc 1197 9831
= 21591 21629
subst 21604 21660 21629 21664 21730
row 21734 21266 21735 21736
kc 1200 9838
row 21738 21266 21592 21594
kc 1197 9838
= 21629 21591
= 7 21598
subst 21742 21591 21629 21734 21738
row 21740 21266 21741 21743
kc 1200 9853
row 21745 21266 1084 1195
kc 1197 9853
* 133 16641
+ 21748 811
+ 21748 7
+ 8 21750
= 21749 21751
all 21752
all 21753
spec 1083 13155 21745
row 21747 21266 21754 21755
kc 1200 9855
+ 21299 21634
+ 21299 7
+ 21631 21759
= 21758 21760
all 21761
spec 21753 21622 21747
row 21757 21266 21762 21763
kc 1197 9855
+ 13155 21659
= 21766 21629
spec 21761 134 21757
row 21765 21266 21767 21768
kc 1200 9858
row 21770 21266 1097 1195
kc 1197 9858
spec 1096 134 21770
row 21772 21266 21612 21773
kc 1200 9861
spec 21611 21622 21772
row 21775 21266 21697 21776
kc 1197 9861
+ 13155 21696
= 21779 21779
refl 21779
law 21781
row 21778 21266 21780 21782
kc 1200 9867
= 21779 21766
+ 263 21631
+ 21299 21786
= 21787 21759
subst 21788 21696 21659 21775 21778
row 21784 21266 21785 21789
kc 1197 9867
row 21791 21266 1094 1195
kc 1200 9869
+ 21748 8
+ 21794 7
= 21795 21749
all 21796
all 21797
spec 1093 13155 21791
row 21793 21266 21798 21799
kc 1197 9869
+ 21299 263
+ 21802 7
+ 21299 21310
= 21803 21804
all 21805
spec 21797 134 21793
row 21801 21266 21806 21807
kc 1200 9872
+ 21617 21622
= 21810 21779
spec 21805 21622 21801
row 21809 21266 21811 21812
kc 1197 9872
= 21810 21766
+ 21802 21631
= 21816 7
subst 21817 21779 21766 21784 21809
row 21814 21266 21815 21818
kc 1200 9875
= 21810 21629
subst 21817 21766 21629 21765 21814
row 21820 21266 21821 21822
kc 1197 9875
row 21824 21266 1052 1195
kc 1200 9881
spec 1051 12934 21824
row 21826 21266 21342 21827
kc 1197 9881
spec 21341 8 21826
row 21829 21266 21706 21830
kc 1200 9883
+ 21617 12935
= 21833 21833
refl 21833
law 21835
row 21832 21266 21834 21836
kc 1197 9883
= 21833 21810
+ 21802 21211
= 21840 21803
subst 21841 12935 21622 21829 21832
row 21838 21266 21839 21842
kc 1200 9886
row 21844 21266 1097 1195
kc 1197 9886
spec 1096 134 21844
row 21846 21266 21612 21847
kc 1200 9889
spec 21611 13155 21846
row 21849 21266 21618 21850
kc 1197 9889
row 21852 21266 1052 1195
kc 1200 9895
spec 1051 12934 21852
row 21854 21266 21342 21855
kc 1197 9895
spec 21341 28 21854
row 21857 21266 21346 21858
kc 1200 9897
= 21217 21217
refl 21217
law 21862
row 21860 21266 21861 21863
kc 1197 9897
= 21217 21616
+ 263 21357
= 21867 21310
subst 21868 16792 13155 21857 21860
row 21865 21266 21866 21869
kc 1200 9907
= 21217 21617
= 21867 7
subst 21873 21616 21617 21849 21865
row 21871 21266 21872 21874
kc 1197 9907
+ 21217 12935
= 21877 21877
refl 21877
law 21879
row 21876 21266 21878 21880
kc 1200 9916
= 21877 21833
+ 21867 21211
+ 7 21211
= 21884 21885
subst 21886 21217 21617 21871 21876
row 21882 21266 21883 21887
kc 1197 9916
= 21877 21810
= 21884 7
subst 21891 21833 21810 21838 21882
row 21889 21266 21890 21892
kc 1200 9922
= 21877 21629
subst 21891 21810 21629 21820 21889
row 21894 21266 21895 21896
kc 1197 9922
= 21877 21591
subst 21891 21629 21591 21740 21894
row 21898 21266 21899 21900
kc 1200 9924
= 21877 21272
subst 21891 21591 21272 21602 21898
row 21902 21266 21903 21904
kc 1197 9924
row 21906 21266 21218 1195
kc 1200 9927
+ 13599 12935
= 21909 21909
refl 21909
law 21911
row 21908 21266 21910 21912
kc 1197 9927
= 21909 21877
+ 21220 21211
= 21916 21885
subst 21917 13599 21217 21906 21908
row 21914 21266 21915 21918
kc 1200 9930
= 21909 21272
= 21916 7
subst 21922 21877 21272 21902 21914
row 21920 21266 21921 21923
kc 1197 9930
row 21925 21266 1084 1195
kc 1200 9936
* 134 16641
+ 21928 811
+ 21928 7
+ 8 21930
= 21929 21931
all 21932
all 21933
spec 1083 13288 21925
row 21927 21266 21934 21935
kc 1197 9936
* 133 16678
+ 21938 21634
+ 21938 7
+ 21631 21940
= 21939 21941
all 21942
spec 21933 21622 21927
row 21937 21266 21943 21944
kc 1200 9938
+ 21622 263
+ 13288 21947
+ 13288 263
+ 21622 21949
= 21948 21950
spec 21942 263 21937
row 21946 21266 21951 21952
kc 1197 9938
row 21954 21266 1097 1195
kc 1200 9941
+ 12934 7
+ 7 12934
= 21957 21958
all 21959
spec 1096 263 21954
row 21956 21266 21960 21961
kc 1197 9941
+ 263 21622
= 21964 21947
spec 21959 21622 21956
row 21963 21266 21965 21966
kc 1200 9944
+ 13288 21964
= 21969 21969
refl 21969
law 21971
row 21968 21266 21970 21972
kc 1197 9944
= 21969 21948
+ 12934 21631
+ 21938 21976
= 21977 21940
subst 21978 21964 21947 21963 21968
row 21974 21266 21975 21979
kc 1200 9950
row 21981 21266 1094 1195
kc 1197 9950
+ 21928 8
+ 21984 7
= 21985 21929
all 21986
all 21987
spec 1093 13288 21981
row 21983 21266 21988 21989
kc 1200 9952
+ 21938 12934
+ 21992 7
+ 21938 21957
= 21993 21994
all 21995
spec 21987 263 21983
row 21991 21266 21996 21997
kc 1197 9952
+ 21949 21622
= 22000 21969
spec 21995 21622 21991
row 21999 21266 22001 22002
kc 1200 9958
= 22000 21948
+ 21992 21631
= 22006 7
subst 22007 21969 21948 21974 21999
row 22004 21266 22005 22008
kc 1197 9958
= 22000 21950
subst 22007 21948 21950 21946 22004
row 22010 21266 22011 22012
kc 1200 9963
row 22014 21266 1052 1195
kc 1197 9963
spec 1051 12934 22014
row 22016 21266 21342 22017
kc 1200 9969
spec 21341 8 22016
row 22019 21266 21706 22020
kc 1197 9969
+ 21949 12935
= 22023 22023
refl 22023
law 22025
row 22022 21266 22024 22026
kc 1200 9976
= 22023 22000
+ 21992 21211
= 22030 21993
subst 22031 12935 21622 22019 22022
row 22028 21266 22029 22032
kc 1197 9976
row 22034 21266 1097 1195
kc 1200 9978
spec 1096 263 22034
row 22036 21266 21960 22037
kc 1197 9978
+ 263 13288
= 22040 21949
spec 21959 13288 22036
row 22039 21266 22041 22042
kc 1200 9986
row 22044 21266 1052 1195
kc 1197 9986
spec 1051 12934 22044
row 22046 21266 21342 22047
kc 1200 9994
= 13598 13288
spec 21341 137 22046
row 22049 21266 22050 22051
kc 1197 9994
= 13599 13599
refl 13599
law 22055
row 22053 21266 22054 22056
kc 1200 9999
= 13599 22040
= 21220 21957
subst 22060 13598 13288 22049 22053
row 22058 21266 22059 22061
kc 1197 9999
= 13599 21949
= 21220 7
subst 22065 22040 21949 22039 22058
row 22063 21266 22064 22066
kc 1200 10005
row 22068 21266 21910 21912
kc 1197 10005
= 21909 22023
subst 21917 13599 21949 22063 22068
row 22070 21266 22071 22072
kc 1200 10009
= 21909 22000
subst 21922 22023 22000 22028 22070
row 22074 21266 22075 22076
kc 1197 10009
= 21909 21950
subst 21922 22000 21950 22010 22074
row 22078 21266 22079 22080
kc 1200 10015
row 22082 21266 21910 21912
kc 1197 10015
= 21950 21909
= 7 21916
subst 22086 21909 21950 22078 22082
row 22084 21266 22085 22087
kc 1200 10021
row 22089 21266 1097 1195
kc 1197 10021
spec 1096 263 22089
row 22091 21266 21960 22092
kc 1200 10023
spec 21959 13288 22091
row 22094 21266 22041 22095
kc 1197 10023
+ 21622 22040
= 22098 22098
refl 22098
law 22100
row 22097 21266 22099 22101
kc 1200 10026
= 22098 21950
+ 12934 21938
+ 21631 22105
= 22106 21634
subst 22107 22040 21949 22094 22097
row 22103 21266 22104 22108
kc 1197 10026
row 22110 21266 1084 1195
kc 1200 10034
+ 16678 811
+ 16678 7
+ 8 22114
= 22113 22115
all 22116
all 22117
spec 1083 263 22110
row 22112 21266 22118 22119
kc 1197 10034
+ 12934 21634
+ 21631 21957
= 22122 22123
all 22124
spec 22117 21622 22112
row 22121 21266 22125 22126
kc 1200 10039
+ 21622 13288
+ 263 22129
= 22130 22098
spec 22124 13288 22121
row 22128 21266 22131 22132
kc 1197 10039
= 22130 21950
+ 21631 21938
+ 12934 22136
= 22137 7
subst 22138 22098 21950 22103 22128
row 22134 21266 22135 22139
kc 1200 10045
row 22141 21266 1052 1195
kc 1197 10045
spec 1051 12934 22141
row 22143 21266 21342 22144
kc 1200 10049
spec 21341 137 22143
row 22146 21266 22050 22147
kc 1197 10049
+ 21622 13598
= 22150 22150
refl 22150
law 22152
row 22149 21266 22151 22153
kc 1200 10055
= 22150 22129
+ 21631 21219
= 22157 21634
subst 22158 13598 13288 22146 22149
row 22155 21266 22156 22159
kc 1197 10055
row 22161 21266 1052 1195
kc 1200 10061
spec 1051 12934 22161
row 22163 21266 21342 22164
kc 1197 10061
spec 21341 8 22163
row 22166 21266 21706 22167
kc 1200 10063
+ 12935 13598
= 22170 22170
refl 22170
law 22172
row 22169 21266 22171 22173
kc 1197 10063
= 22170 22150
+ 21211 21219
+ 7 21219
= 22177 22178
subst 22179 12935 21622 22166 22169
row 22175 21266 22176 22180
kc 1200 10066
= 22170 22129
= 22177 7
subst 22184 22150 22129 22155 22175
row 22182 21266 22183 22185
kc 1197 10066
row 22187 21266 1048 1195
kc 1200 10074
spec 1047 12934 22187
row 22189 21266 21396 22190
kc 1197 10074
* 16678 568
+ 21211 16681
= 22193 22194
all 22195
spec 21395 8 22189
row 22192 21266 22196 22197
kc 1200 10079
* 12934 563
= 22200 22170
spec 22195 137 22192
row 22199 21266 22201 22202
kc 1197 10079
= 22200 22129
* 16678 624
= 22206 7
subst 22207 22170 22129 22182 22199
row 22204 21266 22205 22208
kc 1200 10085
row 22210 21266 1097 1195
kc 1197 10085
spec 1096 137 22210
row 22212 21266 13018 22213
kc 1200 10089
= 955 563
spec 13017 8 22212
row 22215 21266 22216 22217
kc 1197 10089
= 21269 21269
refl 21269
law 22221
row 22219 21266 22220 22222
kc 1200 10095
= 21269 22200
= 21256 16681
subst 22226 955 563 22215 22219
row 22224 21266 22225 22227
kc 1197 10095
= 21269 22129
= 21256 7
subst 22231 22200 22129 22204 22224
row 22229 21266 22230 22232
kc 1200 10101
= 21270 21270
refl 21270
law 22236
row 22234 21266 22235 22237
kc 1197 10101
= 21270 22130
= 21257 21957
subst 22241 21269 22129 22229 22234
row 22239 21266 22240 22242
kc 1200 10103
= 21270 21950
= 21257 7
subst 22246 22130 21950 22134 22239
row 22244 21266 22245 22247
kc 1197 10103
= 21270 21909
subst 22246 21950 21909 22084 22244
row 22249 21266 22250 22251
kc 1200 10109
subst 22246 21909 21272 21920 22249
row 22253 21266 21273 22254
kc 1197 10109
mp 21273 21268 22253
row 22256 21266 16 22257
kc 1200 10117
intro 22256
row 22259 21253 21261 22260
kc 1197 10117
mp 21261 21255 22259
row 22262 21253 16 22263
kc 1200 10122
intro 22262
row 22265 21250 21209 22266
kc 1197 10122
mp 21209 21200 22265
row 22268 21250 16 22269
kc 1200 10128
intro 22268
row 22271 21249 21142 22272
kc 1197 10128
gen 22271
row 22274 21198 21143 22275
kc 1200 10132
mp 21143 21197 22274
row 22277 21198 16 22278
kc 1197 10132
imp 21167 16
intro 22277
row 22280 21195 22281 22282
kc 1200 10138
dne 22280
row 22284 21195 21166 22285
kc 1197 10138
mp 21166 21158 22284
row 22287 21195 16 22288
kc 1200 10144
intro 22287
row 22290 21194 21145 22291
kc 1197 10144
gen 22290
row 22293 21156 21146 22294
kc 1200 10146
mp 21146 21155 22293
row 22296 21156 16 22297
kc 1197 10146
imp 21140 16
intro 22296
row 22299 21153 22300 22301
kc 1200 10149
dne 22299
row 22303 21153 20719 22304
kc 1197 10149
mp 20719 21139 22303
row 22306 21153 16 22307
kc 1200 10157
intro 22306
row 22309 21152 141 22310
kc 1197 10157
gen 22309
row 22312 21137 142 22313
kc 1200 10162
mp 142 21136 22312
row 22315 21137 16 22316
kc 1197 10162
imp 21130 16
intro 22315
row 22318 21134 22319 22320
kc 1200 10168
dne 22318
row 22322 21134 20732 22323
kc 1197 10168
mp 20732 21129 22322
row 22325 21134 16 22326
kc 1200 10172
intro 22325
row 22328 21133 144 22329
kc 1197 10172
gen 22328
row 22331 21127 145 22332
kc 1200 10178
mp 145 21123 22331
row 22334 21127 16 22335
kc 1197 10178
imp 21124 16
intro 22334
row 22337 21126 22338 22339
kc 1200 10184
dne 22337
row 22341 21126 531 22342
kc 1197 10184
intro 22341
row 22344 21125 532 22345
kc 1200 10186
intro 22344
row 22347 1168 533 22348
kc 1197 10186
gen 22347
row 22350 1168 534 22351
kc 1200 10189
gen 22350
row 22353 1168 535 22354
kc 1197 10189
gen 22353
row 22356 1168 536 22357
kc 1200 10197
gen 22356
row 22359 1168 537 22360
kc 1197 10197
mp 537 21119 22359
row 22362 1168 1210 22363
kc 1200 10202
imp 562 1210
intro 22362
row 22365 1167 22366 22367
kc 1197 10202
cc 548 1167
cc 552 22370
cc 556 22371
row 22369 22372 932 1195
kc 1200 10208
= 811 137
imp 22375 16
all 22376
imp 22377 16
imp 22378 880
imp 1000 22379
all 22380
spec 931 8 22369
row 22374 22372 22381 22382
kc 1197 10208
spec 22380 7 22374
row 22384 22372 930 22385
kc 1200 10212
row 22387 22372 577 1195
kc 1197 10212
+ 8 134
= 357 22390
imp 22391 16
all 22392
imp 22393 16
imp 22394 572
imp 283 22395
all 22396
all 22397
spec 576 28 22387
row 22389 22372 22398 22399
kc 1200 10218
+ 8 133
= 863 22402
imp 22403 16
all 22404
imp 22405 16
imp 22406 1000
imp 531 22407
all 22408
spec 22397 8 22389
row 22401 22372 22409 22410
kc 1197 10218
spec 22408 7 22401
row 22412 22372 574 22413
kc 1200 10224
row 22415 22372 548 1195
kc 1197 10224
mp 548 22412 22415
row 22417 22372 573 22418
kc 1200 10226
row 22420 22372 1005 1195
kc 1197 10226
= 893 28
imp 22423 16
all 22424
imp 22425 16
imp 572 19200
imp 22426 22427
all 22428
all 22429
spec 1004 20 22420
row 22422 22372 22430 22431
kc 1200 10229
= 970 8
imp 22434 16
all 22435
imp 22436 16
= 863 8
imp 22438 16
all 22439
imp 22440 16
imp 22437 22441
imp 19691 22442
all 22443
spec 22429 28 22422
row 22433 22372 22444 22445
kc 1197 10229
= 961 563
imp 22448 16
all 22449
imp 22450 16
imp 22451 567
imp 552 22452
spec 22443 1066 22433
row 22447 22372 22453 22454
kc 1200 10237
row 22456 22372 552 1195
kc 1197 10237
mp 552 22447 22456
row 22458 22372 22452 22459
kc 1200 10242
cc 22450 22372
row 22461 22462 22450 1195
kc 1197 10242
imp 10888 16
spec 22449 7 22461
row 22464 22462 22465 22466
kc 1200 10248
row 22468 22462 1097 1195
kc 1197 10248
spec 1096 28 22468
row 22470 22462 21421 22471
kc 1200 10252
spec 21420 7 22470
row 22473 22462 10888 22474
kc 1197 10252
mp 10888 22464 22473
row 22476 22462 16 22477
kc 1200 10254
intro 22476
row 22479 22372 22451 22480
kc 1197 10254
mp 22451 22458 22479
row 22482 22372 567 22483
kc 1200 10257
mp 567 22417 22482
row 22485 22372 572 22486
kc 1197 10257
mp 572 22384 22485
row 22488 22372 929 22489
kc 1200 10264
row 22491 22372 577 1195
kc 1197 10264
spec 576 28 22491
row 22493 22372 22398 22494
kc 1200 10270
= 357 22402
imp 22497 16
all 22498
imp 22499 16
imp 22500 572
imp 524 22501
all 22502
spec 22397 7 22493
row 22496 22372 22503 22504
kc 1197 10270
= 21 578
imp 22507 16
all 22508
imp 22509 16
imp 22510 908
imp 785 22511
spec 22502 8 22496
row 22506 22372 22512 22513
kc 1200 10276
row 22515 22372 789 1195
kc 1197 10276
= 20243 19029
imp 22518 16
all 22519
imp 22520 16
imp 22521 16
all 22522
imp 22523 16
imp 283 22524
all 22525
all 22526
spec 788 28 22515
row 22517 22372 22527 22528
kc 1200 10284
+ 133 138
= 19349 22531
imp 22532 16
all 22533
imp 22534 16
imp 22535 16
all 22536
imp 22537 16
imp 531 22538
all 22539
spec 22526 8 22517
row 22530 22372 22540 22541
kc 1197 10284
spec 22539 7 22530
row 22543 22372 786 22544
kc 1200 10286
row 22546 22372 548 1195
kc 1197 10286
mp 548 22543 22546
row 22548 22372 785 22549
kc 1200 10289
mp 785 22506 22548
row 22551 22372 22511 22552
kc 1197 10289
row 22554 22372 1005 1195
kc 1200 10292
imp 572 22441
imp 18992 22557
all 22558
all 22559
spec 1004 922 22554
row 22556 22372 22560 22561
kc 1197 10292
imp 22437 361
imp 19009 22564
all 22565
spec 22559 28 22556
row 22563 22372 22566 22567
kc 1200 10298
= 961 578
imp 22570 16
all 22571
imp 22572 16
imp 22573 22510
imp 556 22574
+ 8 28
spec 22565 22576 22563
row 22569 22372 22575 22577
kc 1197 10298
row 22579 22372 556 1195
kc 1200 10305
mp 556 22569 22579
row 22581 22372 22574 22582
kc 1197 10305
cc 22572 22372
row 22584 22585 22572 1195
kc 1200 10311
= 112 22576
imp 22588 16
spec 22571 8 22584
row 22587 22585 22589 22590
kc 1197 10311
row 22592 22585 1097 1195
kc 1200 10317
spec 1096 28 22592
row 22594 22585 21421 22595
kc 1197 10317
spec 21420 8 22594
row 22597 22585 22588 22598
kc 1200 10319
mp 22588 22587 22597
row 22600 22585 16 22601
kc 1197 10319
intro 22600
row 22603 22372 22573 22604
kc 1200 10322
mp 22573 22581 22603
row 22606 22372 22510 22607
kc 1197 10322
mp 22510 22551 22606
row 22609 22372 908 22610
kc 1200 10325
mp 908 22488 22609
row 22612 22372 472 22613
kc 1197 10325
intro 22612
row 22615 22371 557 22616
kc 1200 10331
intro 22615
row 22618 22370 558 22619
kc 1197 10331
intro 22618
row 22621 1167 559 22622
kc 1200 10338
gen 22621
row 22624 1167 560 22625
kc 1197 10338
gen 22624
row 22627 1167 561 22628
kc 1200 10344
gen 22627
row 22630 1167 562 22631
kc 1197 10344
mp 562 22365 22630
row 22633 1167 1210 22634
kc 1200 10350
imp 577 1210
intro 22633
row 22636 1166 22637 22638
kc 1197 10350
cc 548 1166
cc 567 22641
cc 918 22642
row 22640 22643 951 1195
kc 1200 10352
= 357 28
imp 22646 16
all 22647
imp 22648 16
imp 22649 16
spec 950 8 22640
row 22645 22643 22650 22651
kc 1197 10352
row 22653 22643 1005 1195
kc 1200 10355
spec 1004 20 22653
row 22655 22643 22430 22656
kc 1197 10355
= 863 624
imp 22659 16
all 22660
imp 22661 16
+ 624 7
= 22663 8
imp 22664 16
all 22665
imp 22666 16
imp 22667 22441
imp 22662 22668
all 22669
spec 22429 1066 22655
row 22658 22643 22670 22671
kc 1200 10362
+ 563 7
= 22674 28
imp 22675 16
all 22676
imp 22677 16
imp 22678 22649
imp 567 22679
spec 22669 8 22658
row 22673 22643 22680 22681
kc 1197 10362
row 22683 22643 567 1195
kc 1200 10368
mp 567 22673 22683
row 22685 22643 22679 22686
kc 1197 10368
row 22688 22643 588 1195
kc 1200 10374
+ 28 134
+ 22691 7
= 22692 8
imp 22693 16
all 22694
imp 22695 16
imp 361 22696
imp 283 22697
all 22698
all 22699
spec 587 28 22688
row 22690 22643 22700 22701
kc 1197 10374
imp 361 22667
imp 524 22704
all 22705
spec 22699 7 22690
row 22703 22643 22706 22707
kc 1200 10376
imp 372 22678
imp 785 22710
spec 22705 8 22703
row 22709 22643 22711 22712
kc 1197 10376
row 22714 22643 789 1195
kc 1200 10379
spec 788 28 22714
row 22716 22643 22527 22717
kc 1197 10379
spec 22526 8 22716
row 22719 22643 22540 22720
kc 1200 10382
spec 22539 7 22719
row 22722 22643 786 22723
kc 1197 10382
row 22725 22643 548 1195
kc 1200 10388
mp 548 22722 22725
row 22727 22643 785 22728
kc 1197 10388
mp 785 22709 22727
row 22730 22643 22710 22731
kc 1200 10394
row 22733 22643 921 1195
kc 1197 10394
imp 1000 16
imp 22736 556
all 22737
spec 920 8 22733
row 22735 22643 22738 22739
kc 1200 10402
spec 22737 7 22735
row 22741 22643 919 22742
kc 1197 10402
row 22744 22643 918 1195
kc 1200 10404
mp 918 22741 22744
row 22746 22643 372 22747
kc 1197 10404
mp 372 22730 22746
row 22749 22643 22678 22750
kc 1200 10407
mp 22678 22685 22749
row 22752 22643 22649 22753
kc 1197 10407
mp 22649 22645 22752
row 22755 22643 16 22756
kc 1200 10410
imp 918 16
intro 22755
row 22758 22642 22759 22760
kc 1197 10410
dne 22758
row 22762 22642 572 22763
kc 1200 10416
intro 22762
row 22765 22641 573 22766
kc 1197 10416
intro 22765
row 22768 1166 574 22769
kc 1200 10423
gen 22768
row 22771 1166 575 22772
kc 1197 10423
gen 22771
row 22774 1166 576 22775
kc 1200 10429
gen 22774
row 22777 1166 577 22778
kc 1197 10429
mp 577 22636 22777
row 22780 1166 1210 22781
kc 1200 10435
imp 588 1210
intro 22780
row 22783 1165 22784 22785
kc 1197 10435
imp 583 16
cc 548 1165
cc 361 22789
cc 22788 22790
row 22787 22791 1005 1195
kc 1200 10437
= 970 28
imp 22794 16
all 22795
imp 22796 16
imp 572 22437
imp 22797 22798
all 22799
all 22800
spec 1004 8 22787
row 22793 22791 22801 22802
kc 1197 10437
= 961 758
imp 22805 16
all 22806
imp 22807 16
imp 22441 1000
imp 22808 22809
all 22810
spec 22800 20 22793
row 22804 22791 22811 22812
kc 1200 10440
= 568 356
imp 22815 16
all 22816
imp 22817 16
imp 361 572
imp 22818 22819
spec 22810 7 22804
row 22814 22791 22820 22821
kc 1197 10440
row 22823 22791 1013 1195
kc 1200 10443
spec 1012 8 22823
row 22825 22791 22818 22826
kc 1197 10443
mp 22818 22814 22825
row 22828 22791 22819 22829
kc 1200 10448
row 22831 22791 361 1195
kc 1197 10448
mp 361 22828 22831
row 22833 22791 572 22834
kc 1200 10454
= 13051 28
imp 22837 16
all 22838
imp 22839 16
imp 22840 16
cc 146 1165
cc 18992 22842
cc 22841 22843
cc 569 22844
row 22836 22845 22841 1195
kc 1197 10454
cc 644 22845
row 22847 22848 1005 1195
kc 1200 10456
+ 134 263
+ 22851 7
= 22852 28
imp 22853 16
all 22854
imp 22855 16
= 22852 8
imp 22857 16
all 22858
imp 22859 16
imp 572 22860
imp 22856 22861
all 22862
all 22863
spec 1004 578 22847
row 22850 22848 22864 22865
kc 1197 10456
+ 133 134
+ 22868 7
= 22869 147
imp 22870 16
all 22871
imp 22872 16
= 986 8
imp 22874 16
all 22875
imp 22876 16
= 22869 8
imp 22878 16
all 22879
imp 22880 16
imp 22877 22881
imp 22873 22882
all 22883
spec 22863 568 22850
row 22867 22848 22884 22885
kc 1200 10459
= 13051 955
imp 22888 16
all 22889
imp 22890 16
= 956 28
imp 22892 16
all 22893
imp 22894 16
imp 22895 22840
imp 22891 22896
spec 22883 8 22867
row 22887 22848 22897 22898
kc 1197 10459
row 22900 22848 996 1195
kc 1200 10462
= 21310 137
imp 22903 16
all 22904
imp 22905 16
+ 263 28
+ 22907 7
= 22908 955
imp 22909 16
all 22910
imp 22911 16
imp 572 22912
imp 22906 22913
all 22914
all 22915
all 22916
spec 995 28 22900
row 22902 22848 22917 22918
kc 1197 10462
= 13259 134
imp 22921 16
all 22922
imp 22923 16
+ 12346 7
+ 134 8
= 22925 22926
imp 22927 16
all 22928
imp 22929 16
imp 572 22930
imp 22924 22931
all 22932
all 22933
spec 22916 28 22902
row 22920 22848 22934 22935
kc 1200 10467
= 970 133
imp 22938 16
all 22939
imp 22940 16
= 13259 8
imp 22942 16
all 22943
imp 22944 16
= 22869 13042
imp 22946 16
all 22947
imp 22948 16
imp 22945 22949
imp 22941 22950
all 22951
spec 22933 137 22920
row 22937 22848 22952 22953
kc 1197 10467
= 961 137
imp 22956 16
all 22957
imp 22958 16
imp 22437 22891
imp 22959 22960
spec 22951 7 22937
row 22955 22848 22961 22962
kc 1200 10473
row 22964 22848 1024 1195
kc 1197 10473
spec 1023 28 22964
row 22966 22848 22959 22967
kc 1200 10480
mp 22959 22955 22966
row 22969 22848 22960 22970
kc 1197 10480
row 22972 22848 648 1195
kc 1200 10482
= 138 8
imp 22975 16
all 22976
imp 22977 16
imp 644 22945
imp 22978 22979
all 22980
spec 647 137 22972
row 22974 22848 22981 22982
kc 1197 10482
imp 644 22437
imp 19773 22985
spec 22980 7 22974
row 22984 22848 22986 22987
kc 1200 10485
+ 147 138
= 136 22990
imp 22991 16
all 22992
imp 22993 16
imp 22994 16
all 22995
imp 22996 16
imp 22997 19773
imp 22998 16
cc 22999 22848
row 22989 23000 608 1195
kc 1197 10485
+ 149 12937
= 20223 23003
imp 23004 16
all 23005
imp 23006 16
imp 23007 16
all 23008
imp 23009 16
= 266 8
imp 23011 16
all 23012
imp 23013 16
imp 23010 23014
imp 23014 23010
imp 23016 16
imp 23015 23017
imp 23018 16
all 23019
all 23020
spec 607 137 22989
row 23002 23000 23021 23022
kc 1200 10488
+ 12346 266
= 265 23025
imp 23026 16
all 23027
imp 23028 16
imp 23029 16
all 23030
imp 23031 16
imp 23032 22978
imp 22978 23032
imp 23034 16
imp 23033 23035
imp 23036 16
all 23037
spec 23020 28 23002
row 23024 23000 23038 23039
kc 1197 10488
imp 19773 22997
imp 23042 16
imp 22998 23043
imp 23044 16
spec 23037 7 23024
row 23041 23000 23045 23046
kc 1200 10493
cc 22998 23000
cc 23042 23049
row 23048 23050 22999 1195
kc 1197 10493
row 23052 23050 22998 1195
kc 1200 10499
mp 22998 23048 23052
row 23054 23050 16 23055
kc 1197 10499
intro 23054
row 23057 23049 23043 23058
kc 1200 10501
intro 23057
row 23060 23000 23044 23061
kc 1197 10501
mp 23044 23041 23060
row 23063 23000 16 23064
kc 1200 10506
imp 22999 16
intro 23063
row 23066 22848 23067 23068
kc 1197 10506
dne 23066
row 23070 22848 22998 23071
kc 1200 10512
row 23073 22848 569 1195
kc 1197 10512
= 568 568
refl 568
law 23077
row 23075 22848 23076 23078
kc 1200 10519
= 8 568
= 7 955
subst 23082 568 8 23073 23075
row 23080 22848 23081 23083
kc 1197 10519
row 23085 22848 146 1195
kc 1200 10521
subst 20116 8 568 23080 23085
row 23087 22848 22997 23088
kc 1197 10521
mp 22997 23070 23087
row 23090 22848 19773 23091
kc 1200 10525
mp 19773 22984 23090
row 23093 22848 22985 23094
kc 1197 10525
row 23096 22848 644 1195
kc 1200 10531
mp 644 23093 23096
row 23098 22848 22437 23099
kc 1197 10531
mp 22437 22969 23098
row 23101 22848 22891 23102
kc 1200 10539
mp 22891 22887 23101
row 23104 22848 22896 23105
kc 1197 10539
row 23107 22848 1008 1195
kc 1200 10544
= 955 7
imp 23110 22877
all 23111
spec 1007 568 23107
row 23109 22848 23112 23113
kc 1197 10544
imp 569 22895
spec 23111 8 23109
row 23115 22848 23116 23117
kc 1200 10546
row 23119 22848 569 1195
kc 1197 10546
mp 569 23115 23119
row 23121 22848 22895 23122
kc 1200 10549
mp 22895 23104 23121
row 23124 22848 22840 23125
kc 1197 10549
imp 644 22840
intro 23124
row 23127 22845 23128 23129
kc 1200 10556
cc 58 22845
row 23131 23132 945 1195
kc 1197 10556
imp 20641 16
imp 19200 23135
all 23136
spec 944 28 23131
row 23134 23132 23137 23138
kc 1200 10561
imp 18992 20864
spec 23136 8 23134
row 23140 23132 23141 23142
kc 1197 10561
row 23144 23132 18992 1195
kc 1200 10567
mp 18992 23140 23144
row 23146 23132 20864 23147
kc 1197 10567
row 23149 23132 569 1195
kc 1200 10573
row 23151 23132 58 1195
kc 1197 10573
row 23153 23132 18667 18669
kc 1200 10579
subst 228 7 1 23151 23153
row 23155 23132 18580 23156
kc 1197 10579
= 20902 20902
refl 20902
law 23160
row 23158 23132 23159 23161
kc 1200 10581
= 20902 568
= 20935 961
subst 23165 1 7 23155 23158
row 23163 23132 23164 23166
kc 1197 10581
= 20902 8
= 20935 7
subst 23170 568 8 23149 23163
row 23168 23132 23169 23171
kc 1200 10584
row 23173 23132 20903 20905
kc 1197 10584
row 23175 23132 23159 23161
kc 1200 10586
= 28 20902
= 7 20935
subst 23179 20902 28 23173 23175
row 23177 23132 23178 23180
kc 1197 10586
subst 20641 20902 8 23168 23177
row 23182 23132 1069 23183
kc 1200 10589
mp 1069 23146 23182
row 23185 23132 16 23186
kc 1197 10589
intro 23185
row 23188 22845 644 23189
kc 1200 10591
mp 644 23127 23188
row 23191 22845 22840 23192
kc 1197 10591
mp 22840 22836 23191
row 23194 22845 16 23195
kc 1200 10594
intro 23194
row 23197 22844 570 23198
kc 1197 10594
gen 23197
row 23200 22791 571 23201
kc 1200 10596
mp 571 22833 23200
row 23203 22791 16 23204
kc 1197 10596
imp 22788 16
intro 23203
row 23206 22790 23207 23208
kc 1200 10599
dne 23206
row 23210 22790 583 23211
kc 1197 10599
intro 23210
row 23213 22789 584 23214
kc 1200 10602
intro 23213
row 23216 1165 585 23217
kc 1197 10602
gen 23216
row 23219 1165 586 23220
kc 1200 10604
gen 23219
row 23222 1165 587 23223
kc 1197 10604
gen 23222
row 23225 1165 588 23226
kc 1200 10607
mp 588 22783 23225
row 23228 1165 1210 23229
kc 1197 10607
imp 608 1210
intro 23228
row 23231 1164 23232 23233
kc 1200 10610
cc 604 1164
row 23235 23236 604 1195
kc 1197 10610
cc 596 23236
row 23238 23239 792 1195
kc 1200 10613
imp 19780 19773
all 23242
spec 791 28 23238
row 23241 23239 23243 23244
kc 1197 10613
spec 23242 7 23241
row 23246 23239 19328 23247
kc 1200 10616
row 23249 23239 643 1195
kc 1197 10616
+ 624 12935
+ 578 12937
= 23252 23253
imp 23254 16
all 23255
imp 23256 16
imp 23257 16
all 23258
imp 23259 16
imp 23260 16885
all 23261
all 23262
all 23263
spec 642 28 23249
row 23251 23239 23264 23265
kc 1200 10622
+ 624 264
+ 578 266
= 23268 23269
imp 23270 16
all 23271
imp 23272 16
imp 23273 16
all 23274
imp 23275 16
imp 23276 19036
all 23277
all 23278
spec 23263 7 23251
row 23267 23239 23279 23280
kc 1197 10622
+ 578 135
+ 20902 138
= 23283 23284
imp 23285 16
all 23286
imp 23287 16
imp 23288 16
all 23289
imp 23290 16
= 516 19705
imp 23292 16
all 23293
imp 23294 16
imp 23295 16
all 23296
imp 23297 16
imp 23291 23298
all 23299
spec 23278 1 23267
row 23282 23239 23300 23301
kc 1200 10629
+ 149 538
+ 20935 540
= 23304 23305
imp 23306 16
all 23307
imp 23308 16
imp 23309 16
all 23310
imp 23311 16
imp 23312 19327
spec 23299 8 23282
row 23303 23239 23313 23314
kc 1197 10629
+ 8 1
= 23317 8
add0 8
law 23319
row 23316 23239 23318 23320
kc 1200 10634
= 23317 23317
refl 23317
law 23324
row 23322 23239 23323 23325
kc 1197 10634
= 8 23317
= 7 20902
subst 23329 23317 8 23316 23322
row 23327 23239 23328 23330
kc 1200 10636
= 811 811
refl 811
law 23334
row 23332 23239 23333 23335
kc 1197 10636
row 23337 23239 789 1195
kc 1200 10639
spec 788 28 23337
row 23339 23239 22527 23340
kc 1197 10639
spec 22526 8 23339
row 23342 23239 22540 23343
kc 1200 10642
= 23304 778
imp 23346 16
all 23347
imp 23348 16
imp 23349 16
all 23350
imp 23351 16
imp 596 23352
spec 22539 811 23342
row 23345 23239 23353 23354
kc 1197 10642
row 23356 23239 596 1195
kc 1200 10647
mp 596 23345 23356
row 23358 23239 23352 23359
kc 1197 10647
subst 22538 811 811 23332 23358
row 23361 23239 23352 23362
kc 1200 10653
+ 12418 135
= 23365 517
imp 23366 16
all 23367
imp 23368 16
imp 23369 16
all 23370
imp 23371 16
subst 23372 8 23317 23327 23361
row 23364 23239 23312 23373
kc 1197 10653
mp 23312 23303 23364
row 23375 23239 19327 23376
kc 1200 10657
mp 19327 23246 23375
row 23378 23239 600 23379
kc 1197 10657
intro 23378
row 23381 23236 601 23382
kc 1200 10663
mp 601 23235 23381
row 23384 23236 603 23385
kc 1197 10663
cc 600 23236
row 23387 23388 789 1195
kc 1200 10669
spec 788 28 23387
row 23390 23388 22527 23391
kc 1197 10669
+ 12418 138
= 19349 23394
imp 23395 16
all 23396
imp 23397 16
imp 23398 16
all 23399
imp 23400 16
imp 23372 23401
all 23402
spec 22526 811 23390
row 23393 23388 23403 23404
kc 1200 10671
imp 23352 596
spec 23402 8 23393
row 23406 23388 23407 23408
kc 1197 10671
row 23410 23388 23318 23320
kc 1200 10674
row 23412 23388 23333 23335
kc 1197 10674
row 23414 23388 638 1195
kc 1200 10676
imp 16885 23260
all 23417
all 23418
all 23419
spec 637 28 23414
row 23416 23388 23420 23421
kc 1197 10676
imp 19036 23276
all 23424
all 23425
spec 23419 7 23416
row 23423 23388 23426 23427
kc 1200 10679
imp 23298 23291
all 23430
spec 23425 1 23423
row 23429 23388 23431 23432
kc 1197 10679
imp 19327 23312
spec 23430 8 23429
row 23434 23388 23435 23436
kc 1200 10681
row 23438 23388 623 1195
kc 1197 10681
spec 622 28 23438
row 23440 23388 19782 23441
kc 1200 10684
imp 600 19327
spec 19781 7 23440
row 23443 23388 23444 23445
kc 1197 10684
row 23447 23388 600 1195
kc 1200 10686
mp 600 23443 23447
row 23449 23388 19327 23450
kc 1197 10686
mp 19327 23434 23449
row 23452 23388 23312 23453
kc 1200 10689
+ 133 1
+ 23456 138
= 19349 23457
imp 23458 16
all 23459
imp 23460 16
imp 23461 16
all 23462
imp 23463 16
subst 23464 811 811 23412 23452
row 23455 23388 23312 23465
kc 1197 10689
subst 23372 23317 8 23410 23455
row 23467 23388 23352 23468
kc 1200 10692
mp 23352 23406 23467
row 23470 23388 596 23471
kc 1197 10692
intro 23470
row 23473 23236 602 23474
kc 1200 10694
mp 602 23384 23473
row 23476 23236 16 23477
kc 1197 10694
intro 23476
row 23479 1164 605 23480
kc 1200 10697
gen 23479
row 23482 1164 606 23483
kc 1197 10697
gen 23482
row 23485 1164 607 23486
kc 1200 10700
gen 23485
row 23488 1164 608 23489
kc 1197 10700
mp 608 23231 23488
row 23491 1164 1210 23492
kc 1200 10703
imp 623 1210
intro 23491
row 23494 1163 23495 23496
kc 1197 10703
imp 620 16
cc 612 1163
cc 23499 23500
row 23498 23501 612 1195
kc 1200 10706
= 539 19320
imp 23504 16
all 23505
imp 23506 16
imp 23507 16
all 23508
imp 23509 16
imp 23510 16
cc 800 1163
cc 23511 23512
cc 609 23513
row 23503 23514 23511 1195
kc 1197 10706
cc 23509 23514
row 23516 23517 23509 1195
kc 1200 10712
* 137 1
+ 28 23520
= 23521 613
imp 23522 16
all 23523
imp 23524 16
imp 23525 16
spec 23508 1 23516
row 23519 23517 23526 23527
kc 1197 10712
cc 23524 23517
row 23529 23530 23524 1195
kc 1200 10719
= 21076 18732
imp 23533 16
spec 23523 7 23529
row 23532 23530 23534 23535
kc 1197 10719
row 23537 23530 1103 1195
kc 1200 10724
+ 1 11692
= 23540 11692
spec 1102 11692 23537
row 23539 23530 23541 23542
kc 1197 10724
row 23544 23530 1052 1195
kc 1200 10726
spec 1051 28 23544
row 23546 23530 15517 23547
kc 1197 10726
spec 15516 7 23546
row 23549 23530 15521 23550
kc 1200 10729
= 18732 18732
refl 18732
law 23554
row 23552 23530 23553 23555
kc 1197 10729
= 18732 23540
+ 1 503
= 23559 1014
subst 23560 347 11692 23549 23552
row 23557 23530 23558 23561
kc 1200 10732
= 18732 11692
= 23559 7
subst 23565 23540 11692 23539 23557
row 23563 23530 23564 23566
kc 1197 10732
row 23568 23530 23553 23555
kc 1200 10737
= 11692 18732
= 7 23559
subst 23572 18732 11692 23563 23568
row 23570 23530 23571 23573
kc 1197 10737
row 23575 23530 1052 1195
kc 1200 10743
spec 1051 28 23575
row 23577 23530 15517 23578
kc 1197 10743
spec 15516 7 23577
row 23580 23530 15521 23581
kc 1200 10747
= 347 18732
= 503 7
subst 23585 11692 18732 23570 23580
row 23583 23530 23584 23586
kc 1197 10747
row 23588 23530 609 1195
kc 1200 10753
= 347 347
refl 347
law 23592
row 23590 23530 23591 23593
kc 1197 10753
= 8 347
subst 15264 347 8 23588 23590
row 23595 23530 23596 23597
kc 1200 10759
= 8 18732
subst 880 347 18732 23583 23595
row 23599 23530 23600 23601
kc 1197 10759
row 23603 23530 23318 23320
kc 1200 10761
= 19967 1
mul0 28
law 23607
row 23605 23530 23606 23608
kc 1197 10761
= 21076 21076
refl 21076
law 23612
row 23610 23530 23611 23613
kc 1200 10764
= 21076 23317
= 23521 568
subst 23617 19967 1 23605 23610
row 23615 23530 23616 23618
kc 1197 10764
= 21076 8
= 23521 7
subst 23622 23317 8 23603 23615
row 23620 23530 23621 23623
kc 1200 10766
subst 23622 8 18732 23599 23620
row 23625 23530 23533 23626
kc 1197 10766
mp 23533 23532 23625
row 23628 23530 16 23629
kc 1200 10769
intro 23628
row 23631 23517 23525 23632
kc 1197 10769
mp 23525 23519 23631
row 23634 23517 16 23635
kc 1200 10771
intro 23634
row 23637 23514 23510 23638
kc 1197 10771
mp 23510 23503 23637
row 23640 23514 16 23641
kc 1200 10774
intro 23640
row 23643 23513 610 23644
kc 1197 10774
gen 23643
row 23646 23501 611 23647
kc 1200 10776
mp 611 23498 23646
row 23649 23501 16 23650
kc 1197 10776
imp 23499 16
intro 23649
row 23652 23500 23653 23654
kc 1200 10779
dne 23652
row 23656 23500 620 23657
kc 1197 10779
intro 23656
row 23659 1163 621 23660
kc 1200 10782
gen 23659
row 23662 1163 622 23663
kc 1197 10782
gen 23662
row 23665 1163 623 23666
kc 1200 10784
mp 623 23494 23665
row 23668 1163 1210 23669
kc 1197 10784
imp 638 1210
intro 23668
row 23671 1162 23672 23673
kc 1200 10787
imp 633 16
cc 146 1162
cc 23676 23677
row 23675 23678 146 1195
kc 1197 10787
+ 13412 264
+ 13050 266
= 23681 23682
imp 23683 16
all 23684
imp 23685 16
imp 23686 16
all 23687
imp 23688 16
imp 23689 16
cc 274 1162
cc 23690 23691
cc 143 23692
row 23680 23693 23690 1195
kc 1200 10790
cc 23690 23693
row 23695 23696 143 1195
kc 1197 10790
+ 133 263
+ 23699 12935
+ 22868 12937
= 23700 23701
imp 23702 16
all 23703
imp 23704 16
imp 23705 16
all 23706
imp 23707 16
imp 23708 16
cc 12961 1162
cc 23709 23710
cc 12952 23711
cc 23709 23712
cc 140 23713
row 23698 23714 23709 1195
kc 1200 10793
cc 23707 23714
row 23716 23717 23707 1195
kc 1197 10793
= 13449 23682
imp 23720 16
all 23721
imp 23722 16
imp 23723 16
spec 23706 8 23716
row 23719 23717 23724 23725
kc 1200 10796
cc 23722 23717
row 23727 23728 23722 1195
kc 1197 10796
spec 23721 7 23727
row 23730 23728 628 23731
kc 1200 10802
row 23733 23728 1084 1195
kc 1197 10802
spec 1083 28 23733
row 23735 23728 12993 23736
kc 1200 10809
spec 12992 13003 23735
row 23738 23728 13002 23739
kc 1197 10809
spec 13001 137 23738
row 23741 23728 13010 23742
kc 1200 10814
row 23744 23728 1097 1195
kc 1197 10814
spec 1096 137 23744
row 23746 23728 13018 23747
kc 1200 10816
spec 13017 13003 23746
row 23749 23728 13023 23750
kc 1197 10816
row 23752 23728 13028 13030
kc 1200 10819
subst 13036 13022 13007 23749 23752
row 23754 23728 13033 23755
kc 1197 10819
row 23757 23728 1094 1195
kc 1200 10822
spec 1093 28 23757
row 23759 23728 13046 23760
kc 1197 10822
spec 13045 137 23759
row 23762 23728 13054 23763
kc 1200 10827
spec 13053 13003 23762
row 23765 23728 13059 23766
kc 1197 10827
subst 13065 13027 13008 23754 23765
row 23768 23728 13063 23769
kc 1200 10833
subst 13065 13008 13009 23741 23768
row 23771 23728 13069 23772
kc 1197 10833
row 23774 23728 1052 1195
kc 1200 10837
spec 1051 134 23774
row 23776 23728 13077 23777
kc 1197 10837
spec 13076 7 23776
row 23779 23728 13081 23780
kc 1200 10839
row 23782 23728 13085 13087
kc 1197 10839
subst 13092 138 13003 23779 23782
row 23784 23728 13090 23785
kc 1200 10844
= 626 13009
= 13091 7
subst 23789 13058 13009 23771 23784
row 23787 23728 23788 23790
kc 1197 10844
row 23792 23728 13085 13087
kc 1200 10850
= 13009 626
= 7 13091
subst 23796 626 13009 23787 23792
row 23794 23728 23795 23797
kc 1197 10850
row 23799 23728 1084 1195
kc 1200 10857
spec 1083 28 23799
row 23801 23728 12993 23802
kc 1197 10857
spec 12992 13003 23801
row 23804 23728 13002 23805
kc 1200 10859
spec 13001 137 23804
row 23807 23728 13010 23808
kc 1197 10859
row 23810 23728 1097 1195
kc 1200 10867
spec 1096 137 23810
row 23812 23728 13018 23813
kc 1197 10867
spec 13017 13003 23812
row 23815 23728 13023 23816
kc 1200 10874
row 23818 23728 1052 1195
kc 1197 10874
spec 1051 134 23818
row 23820 23728 13077 23821
kc 1200 10879
spec 13076 7 23820
row 23823 23728 13081 23824
kc 1197 10879
row 23826 23728 13200 13202
kc 1200 10885
subst 13207 138 13003 23823 23826
row 23828 23728 13205 23829
kc 1197 10885
subst 13212 13022 13007 23815 23828
row 23831 23728 13211 23832
kc 1200 10887
row 23834 23728 13660 13662
kc 1197 10887
subst 13667 139 13007 23831 23834
row 23836 23728 13665 23837
kc 1200 10892
subst 13672 13008 13009 23807 23836
row 23839 23728 13671 23840
kc 1197 10892
= 13619 626
subst 13672 13009 626 23794 23839
row 23842 23728 23843 23844
kc 1200 10896
row 23846 23728 140 1195
kc 1197 10896
row 23848 23728 13881 13883
kc 1200 10901
subst 13888 136 139 23846 23848
row 23850 23728 13620 23851
kc 1197 10901
= 13618 626
subst 13893 13619 626 23842 23850
row 23853 23728 23854 23855
kc 1200 10906
row 23857 23728 1084 1195
kc 1197 10906
spec 1083 28 23857
row 23859 23728 12993 23860
kc 1200 10911
spec 12992 13270 23859
row 23862 23728 13377 23863
kc 1197 10911
spec 13376 133 23862
row 23865 23728 13382 23866
kc 1200 10917
row 23868 23728 1097 1195
kc 1197 10917
spec 1096 133 23868
row 23870 23728 13262 23871
kc 1200 10923
spec 13261 13270 23870
row 23873 23728 13324 23874
kc 1197 10923
row 23876 23728 1052 1195
kc 1200 10925
spec 1051 134 23876
row 23878 23728 13077 23879
kc 1197 10925
spec 13076 8 23878
row 23881 23728 13333 23882
kc 1200 10928
row 23884 23728 13337 13339
kc 1197 10928
subst 13343 135 13270 23881 23884
row 23886 23728 13342 23887
kc 1200 10931
subst 13348 13323 13306 23873 23886
row 23889 23728 13347 23890
kc 1197 10931
row 23892 23728 13881 13883
kc 1200 10934
subst 13888 136 13306 23889 23892
row 23894 23728 13886 23895
kc 1197 10934
subst 13893 13381 13277 23865 23894
row 23897 23728 13892 23898
kc 1200 10936
row 23900 23728 13881 13883
kc 1197 10936
= 13277 13618
= 7 13887
subst 23904 13618 13277 23897 23900
row 23902 23728 23903 23905
kc 1200 10939
row 23907 23728 1084 1195
kc 1197 10939
spec 1083 28 23907
row 23909 23728 12993 23910
kc 1200 10941
spec 12992 13270 23909
row 23912 23728 13377 23913
kc 1197 10941
spec 13376 133 23912
row 23915 23728 13382 23916
kc 1200 10944
row 23918 23728 1097 1195
kc 1197 10944
spec 1096 133 23918
row 23920 23728 13262 23921
kc 1200 10947
spec 13261 13270 23920
row 23923 23728 13324 23924
kc 1197 10947
row 23926 23728 13395 13397
kc 1200 10950
subst 13403 13323 13306 23923 23926
row 23928 23728 13400 23929
kc 1197 10950
row 23931 23728 1094 1195
kc 1200 10953
spec 1093 28 23931
row 23933 23728 13046 23934
kc 1197 10953
spec 13045 133 23933
row 23936 23728 13416 23937
kc 1200 10955
spec 13415 13270 23936
row 23939 23728 13421 23940
kc 1197 10955
subst 13427 13394 13381 23928 23939
row 23942 23728 13425 23943
kc 1200 10957
subst 13427 13381 13277 23915 23942
row 23945 23728 13431 23946
kc 1197 10957
row 23948 23728 1052 1195
kc 1200 10960
spec 1051 134 23948
row 23950 23728 13077 23951
kc 1197 10960
spec 13076 8 23950
row 23953 23728 13333 23954
kc 1200 10962
row 23956 23728 13443 13445
kc 1197 10962
subst 13450 135 13270 23953 23956
row 23958 23728 13448 23959
kc 1200 10965
= 625 13277
= 13449 7
subst 23963 13420 13277 23945 23958
row 23961 23728 23962 23964
kc 1197 10965
= 625 13618
subst 23963 13277 13618 23902 23961
row 23966 23728 23967 23968
kc 1200 10967
subst 23963 13618 626 23853 23966
row 23970 23728 627 23971
kc 1197 10967
mp 627 23730 23970
row 23973 23728 16 23974
kc 1200 10970
intro 23973
row 23976 23717 23723 23977
kc 1197 10970
mp 23723 23719 23976
row 23979 23717 16 23980
kc 1200 10972
intro 23979
row 23982 23714 23708 23983
kc 1197 10972
mp 23708 23698 23982
row 23985 23714 16 23986
kc 1200 10975
intro 23985
row 23988 23713 141 23989
kc 1197 10975
gen 23988
row 23991 23696 142 23992
kc 1200 10978
mp 142 23695 23991
row 23994 23696 16 23995
kc 1197 10978
imp 23690 16
intro 23994
row 23997 23693 23998 23999
kc 1200 10981
dne 23997
row 24001 23693 23689 24002
kc 1197 10981
mp 23689 23680 24001
row 24004 23693 16 24005
kc 1200 10983
intro 24004
row 24007 23692 144 24008
kc 1197 10983
gen 24007
row 24010 23678 145 24011
kc 1200 10985
mp 145 23675 24010
row 24013 23678 16 24014
kc 1197 10985
imp 23676 16
intro 24013
row 24016 23677 24017 24018
kc 1200 10988
dne 24016
row 24020 23677 633 24021
kc 1197 10988
intro 24020
row 24023 1162 634 24024
kc 1200 10990
gen 24023
row 24026 1162 635 24027
kc 1197 10990
gen 24026
row 24029 1162 636 24030
kc 1200 10993
gen 24029
row 24032 1162 637 24033
kc 1197 10993
gen 24032
row 24035 1162 638 24036
kc 1200 10995
mp 638 23671 24035
row 24038 1162 1210 24039
kc 1197 10995
imp 643 1210
intro 24038
row 24041 1161 24042 24043
kc 1200 10998
cc 633 1161
cc 13561 24046
row 24045 24047 633 1195
kc 1197 10998
cc 23689 1161
cc 13566 24050
cc 630 24051
row 24049 24052 13566 1195
kc 1200 11000
cc 13566 24052
row 24054 24055 630 1195
kc 1197 11000
cc 23708 1161
cc 13575 24058
cc 23723 24059
cc 13575 24060
cc 627 24061
row 24057 24062 13575 1195
kc 1200 11002
cc 12960 24062
row 24064 24065 12960 1195
kc 1197 11002
spec 12959 8 24064
row 24067 24065 13586 24068
kc 1200 11005
cc 12951 24065
row 24070 24071 12951 1195
kc 1197 11005
spec 12950 7 24070
row 24073 24071 141 24074
kc 1200 11007
row 24076 24071 1073 1195
kc 1197 11007
spec 1072 136 24076
row 24078 24071 13605 24079
kc 1200 11010
spec 13604 139 24078
row 24081 24071 13614 24082
kc 1197 11010
spec 13613 28 24081
row 24084 24071 13621 24085
kc 1200 11012
row 24087 24071 1084 1195
kc 1197 11012
spec 1083 28 24087
row 24089 24071 12993 24090
kc 1200 11015
spec 12992 13003 24089
row 24092 24071 13002 24093
kc 1197 11015
spec 13001 137 24092
row 24095 24071 13010 24096
kc 1200 11017
row 24098 24071 1097 1195
kc 1197 11017
spec 1096 137 24098
row 24100 24071 13018 24101
kc 1200 11020
spec 13017 13003 24100
row 24103 24071 13023 24104
kc 1197 11020
row 24106 24071 1052 1195
kc 1200 11023
spec 1051 134 24106
row 24108 24071 13077 24109
kc 1197 11023
spec 13076 7 24108
row 24111 24071 13081 24112
kc 1200 11026
row 24114 24071 13200 13202
kc 1197 11026
subst 13207 138 13003 24111 24114
row 24116 24071 13205 24117
kc 1200 11028
subst 13212 13022 13007 24103 24116
row 24119 24071 13211 24120
kc 1197 11028
row 24122 24071 13660 13662
kc 1200 11031
subst 13667 139 13007 24119 24122
row 24124 24071 13665 24125
kc 1197 11031
subst 13672 13008 13009 24095 24124
row 24127 24071 13671 24128
kc 1200 11034
row 24130 24071 13660 13662
kc 1197 11034
subst 13679 13619 13009 24127 24130
row 24132 24071 13678 24133
kc 1200 11037
row 24135 24071 1084 1195
kc 1197 11037
spec 1083 28 24135
row 24137 24071 12993 24138
kc 1200 11042
spec 12992 13003 24137
row 24140 24071 13002 24141
kc 1197 11042
spec 13001 137 24140
row 24143 24071 13010 24144
kc 1200 11048
row 24146 24071 1097 1195
kc 1197 11048
spec 1096 137 24146
row 24148 24071 13018 24149
kc 1200 11053
spec 13017 13003 24148
row 24151 24071 13023 24152
kc 1197 11053
row 24154 24071 13028 13030
kc 1200 11057
subst 13036 13022 13007 24151 24154
row 24156 24071 13033 24157
kc 1197 11057
row 24159 24071 1094 1195
kc 1200 11059
spec 1093 28 24159
row 24161 24071 13046 24162
kc 1197 11059
spec 13045 137 24161
row 24164 24071 13054 24165
kc 1200 11064
spec 13053 13003 24164
row 24167 24071 13059 24168
kc 1197 11064
subst 13065 13027 13008 24156 24167
row 24170 24071 13063 24171
kc 1200 11068
subst 13065 13008 13009 24143 24170
row 24173 24071 13069 24174
kc 1197 11068
row 24176 24071 1052 1195
kc 1200 11070
spec 1051 134 24176
row 24178 24071 13077 24179
kc 1197 11070
spec 13076 7 24178
row 24181 24071 13081 24182
kc 1200 11075
row 24184 24071 13085 13087
kc 1197 11075
subst 13092 138 13003 24181 24184
row 24186 24071 13090 24187
kc 1200 11077
subst 23789 13058 13009 24173 24186
row 24189 24071 23788 24190
kc 1197 11077
= 626 13619
subst 23789 13009 13619 24132 24189
row 24192 24071 24193 24194
kc 1200 11080
row 24196 24071 627 1195
kc 1197 11080
= 625 13619
subst 23963 626 13619 24192 24196
row 24198 24071 24199 24200
kc 1200 11088
row 24202 24071 1084 1195
kc 1197 11088
spec 1083 28 24202
row 24204 24071 12993 24205
kc 1200 11093
spec 12992 13270 24204
row 24207 24071 13377 24208
kc 1197 11093
spec 13376 133 24207
row 24210 24071 13382 24211
kc 1200 11099
row 24213 24071 1097 1195
kc 1197 11099
spec 1096 133 24213
row 24215 24071 13262 24216
kc 1200 11106
spec 13261 13270 24215
row 24218 24071 13324 24219
kc 1197 11106
row 24221 24071 13395 13397
kc 1200 11108
subst 13403 13323 13306 24218 24221
row 24223 24071 13400 24224
kc 1197 11108
row 24226 24071 1094 1195
kc 1200 11111
spec 1093 28 24226
row 24228 24071 13046 24229
kc 1197 11111
spec 13045 133 24228
row 24231 24071 13416 24232
kc 1200 11119
spec 13415 13270 24231
row 24234 24071 13421 24235
kc 1197 11119
subst 13427 13394 13381 24223 24234
row 24237 24071 13425 24238
kc 1200 11125
subst 13427 13381 13277 24210 24237
row 24240 24071 13431 24241
kc 1197 11125
row 24243 24071 1052 1195
kc 1200 11131
spec 1051 134 24243
row 24245 24071 13077 24246
kc 1197 11131
spec 13076 8 24245
row 24248 24071 13333 24249
kc 1200 11133
row 24251 24071 13443 13445
kc 1197 11133
subst 13450 135 13270 24248 24251
row 24253 24071 13448 24254
kc 1200 11136
subst 23963 13420 13277 24240 24253
row 24256 24071 23962 24257
kc 1197 11136
row 24259 24071 13443 13445
kc 1200 11139
= 13277 625
= 7 13449
subst 24263 625 13277 24256 24259
row 24261 24071 24262 24264
kc 1197 11139
row 24266 24071 1084 1195
kc 1200 11142
spec 1083 28 24266
row 24268 24071 12993 24269
kc 1197 11142
spec 12992 13270 24268
row 24271 24071 13377 24272
kc 1200 11144
spec 13376 133 24271
row 24274 24071 13382 24275
kc 1197 11144
row 24277 24071 1097 1195
kc 1200 11147
spec 1096 133 24277
row 24279 24071 13262 24280
kc 1197 11147
spec 13261 13270 24279
row 24282 24071 13324 24283
kc 1200 11150
row 24285 24071 1052 1195
kc 1197 11150
spec 1051 134 24285
row 24287 24071 13077 24288
kc 1200 11153
spec 13076 8 24287
row 24290 24071 13333 24291
kc 1197 11153
row 24293 24071 13337 13339
kc 1200 11159
subst 13343 135 13270 24290 24293
row 24295 24071 13342 24296
kc 1197 11159
subst 13348 13323 13306 24282 24295
row 24298 24071 13347 24299
kc 1200 11165
row 24301 24071 13881 13883
kc 1197 11165
subst 13888 136 13306 24298 24301
row 24303 24071 13886 24304
kc 1200 11167
subst 13893 13381 13277 24274 24303
row 24306 24071 13892 24307
kc 1197 11167
= 13618 625
subst 13893 13277 625 24261 24306
row 24309 24071 24310 24311
kc 1200 11170
subst 13893 625 13619 24198 24309
row 24313 24071 13620 24314
kc 1197 11170
mp 13620 24084 24313
row 24316 24071 140 24317
kc 1200 11173
mp 140 24073 24316
row 24319 24071 16 24320
kc 1197 11173
intro 24319
row 24322 24065 12952 24323
kc 1200 11178
mp 12952 24067 24322
row 24325 24065 16 24326
kc 1197 11178
intro 24325
row 24328 24062 12961 24329
kc 1200 11184
mp 12961 24057 24328
row 24331 24062 16 24332
kc 1197 11184
intro 24331
row 24334 24061 628 24335
kc 1200 11188
gen 24334
row 24337 24055 629 24338
kc 1197 11188
mp 629 24054 24337
row 24340 24055 16 24341
kc 1200 11194
intro 24340
row 24343 24052 13931 24344
kc 1197 11194
dne 24343
row 24346 24052 274 24347
kc 1200 11200
mp 274 24049 24346
row 24349 24052 16 24350
kc 1197 11200
intro 24349
row 24352 24051 631 24353
kc 1200 11202
gen 24352
row 24355 24047 632 24356
kc 1197 11202
mp 632 24045 24355
row 24358 24047 16 24359
kc 1200 11205
intro 24358
row 24361 24046 13950 24362
kc 1197 11205
dne 24361
row 24364 24046 146 24365
kc 1200 11212
intro 24364
row 24367 1161 639 24368
kc 1197 11212
gen 24367
row 24370 1161 640 24371
kc 1200 11217
gen 24370
row 24373 1161 641 24374
kc 1197 11217
gen 24373
row 24376 1161 642 24377
kc 1200 11223
gen 24376
row 24379 1161 643 24380
kc 1197 11223
mp 643 24041 24379
row 24382 1161 1210 24383
kc 1200 11225
imp 648 1210
intro 24382
row 24385 1160 24386 24387
kc 1197 11225
cc 612 1160
cc 644 24390
cc 918 24391
row 24389 24392 612 1195
kc 1200 11228
imp 965 16
cc 800 1160
cc 19455 24396
cc 24395 24397
cc 609 24398
row 24394 24399 24395 1195
kc 1197 11228
cc 644 24399
row 24401 24402 1005 1195
kc 1200 11235
= 13259 28
imp 24405 16
all 24406
imp 24407 16
imp 572 22945
imp 24408 24409
all 24410
all 24411
spec 1004 28 24401
row 24404 24402 24412 24413
kc 1197 11235
= 970 286
imp 24416 16
all 24417
imp 24418 16
= 975 8
imp 24420 16
all 24421
imp 24422 16
imp 24423 22437
imp 24419 24424
all 24425
spec 24411 347 24404
row 24415 24402 24426 24427
kc 1200 11240
= 961 503
imp 24430 16
all 24431
imp 24432 16
+ 503 7
= 24434 28
imp 24435 16
all 24436
imp 24437 16
imp 24438 965
imp 24433 24439
spec 24425 8 24415
row 24429 24402 24440 24441
kc 1197 11240
row 24443 24402 659 1195
kc 1200 11246
= 970 538
imp 24446 16
all 24447
imp 24448 16
imp 652 24449
all 24450
spec 658 28 24443
row 24445 24402 24451 24452
kc 1197 11246
imp 652 24433
spec 24450 7 24445
row 24454 24402 24455 24456
kc 1200 11253
row 24458 24402 937 1195
kc 1197 11253
spec 936 1 24458
row 24460 24402 20339 24461
kc 1200 11255
spec 20338 7 24460
row 24463 24402 20338 24464
kc 1197 11255
row 24466 24402 1019 1195
kc 1200 11258
spec 1018 7 24466
row 24468 24402 1018 24469
kc 1197 11258
mp 1018 24463 24468
row 24471 24402 20337 24472
kc 1200 11264
cc 18580 24402
row 24474 24475 644 1195
kc 1197 11264
row 24477 24475 18580 1195
kc 1200 11271
row 24479 24475 19893 19922
kc 1197 11271
subst 58 1 7 24477 24479
row 24481 24475 58 24482
kc 1200 11276
mp 58 24474 24481
row 24484 24475 16 24485
kc 1197 11276
intro 24484
row 24487 24402 18581 24488
kc 1200 11278
mp 18581 24471 24487
row 24490 24402 652 24491
kc 1197 11278
mp 652 24454 24490
row 24493 24402 24433 24494
kc 1200 11281
mp 24433 24429 24493
row 24496 24402 24439 24497
kc 1197 11281
row 24499 24402 1008 1195
kc 1200 11284
imp 23585 24423
all 24502
spec 1007 347 24499
row 24501 24402 24503 24504
kc 1197 11284
imp 609 24438
spec 24502 8 24501
row 24506 24402 24507 24508
kc 1200 11289
row 24510 24402 609 1195
kc 1197 11289
mp 609 24506 24510
row 24512 24402 24438 24513
kc 1200 11295
mp 24438 24496 24512
row 24515 24402 965 24516
kc 1197 11295
imp 644 965
intro 24515
row 24518 24399 24519 24520
kc 1200 11301
cc 58 24399
row 24522 24523 19455 1195
kc 1197 11301
row 24525 24523 23606 23608
kc 1200 11307
row 24527 24523 58 1195
kc 1197 11307
row 24529 24523 23591 23593
kc 1200 11309
= 347 19967
= 503 505
subst 24533 7 1 24527 24529
row 24531 24523 24532 24534
kc 1197 11309
= 347 1
subst 23585 19967 1 24525 24531
row 24536 24523 24537 24538
kc 1200 11312
row 24540 24523 609 1195
kc 1197 11312
row 24542 24523 23591 23593
kc 1200 11315
subst 15264 347 8 24540 24542
row 24544 24523 23596 24545
kc 1197 11315
subst 880 347 1 24536 24544
row 24547 24523 362 24548
kc 1200 11318
mp 362 24522 24547
row 24550 24523 16 24551
kc 1197 11318
intro 24550
row 24553 24399 644 24554
kc 1200 11320
mp 644 24518 24553
row 24556 24399 965 24557
kc 1197 11320
mp 965 24394 24556
row 24559 24399 16 24560
kc 1200 11323
intro 24559
row 24562 24398 610 24563
kc 1197 11323
gen 24562
row 24565 24392 611 24566
kc 1200 11325
mp 611 24389 24565
row 24568 24392 16 24569
kc 1197 11325
intro 24568
row 24571 24391 22759 24572
kc 1200 11328
dne 24571
row 24574 24391 572 24575
kc 1197 11328
intro 24574
row 24577 24390 645 24578
kc 1200 11330
intro 24577
row 24580 1160 646 24581
kc 1197 11330
gen 24580
row 24583 1160 647 24584
kc 1200 11333
gen 24583
row 24586 1160 648 24587
kc 1197 11333
mp 648 24385 24586
row 24589 1160 1210 24590
kc 1200 11336
imp 659 1210
intro 24589
row 24592 1159 24593 24594
kc 1197 11336
cc 652 1159
row 24596 24597 1005 1195
kc 1200 11338
spec 1004 8 24596
row 24599 24597 22801 24600
kc 1197 11338
* 137 2
= 961 24603
imp 24604 16
all 24605
imp 24606 16
+ 24603 7
= 24608 8
imp 24609 16
all 24610
imp 24611 16
imp 24612 1000
imp 24607 24613
all 24614
spec 22800 10840 24599
row 24602 24597 24615 24616
kc 1200 11341
= 568 10852
imp 24619 16
all 24620
imp 24621 16
+ 10852 7
= 24623 189
imp 24624 16
all 24625
imp 24626 16
imp 24627 656
imp 24622 24628
spec 24614 1025 24602
row 24618 24597 24629 24630
kc 1197 11341
row 24632 24597 1008 1195
kc 1200 11344
imp 880 1000
all 24635
spec 1007 8 24632
row 24634 24597 24636 24637
kc 1197 11344
= 8 10840
imp 24640 24622
spec 24635 10840 24634
row 24639 24597 24641 24642
kc 1200 11347
row 24644 24597 1063 1195
kc 1197 11347
spec 1062 8 24644
row 24646 24597 10841 24647
kc 1200 11350
= 10840 10840
refl 10840
law 24651
row 24649 24597 24650 24652
kc 1197 11350
= 7 10852
subst 24655 10840 8 24646 24649
row 24654 24597 24640 24656
kc 1200 11356
mp 24640 24639 24654
row 24658 24597 24622 24659
kc 1197 11356
mp 24622 24618 24658
row 24661 24597 24628 24662
kc 1200 11363
row 24664 24597 985 1195
kc 1197 11363
= 13259 137
imp 24667 16
all 24668
imp 24669 16
+ 16809 7
= 24671 503
imp 24672 16
all 24673
imp 24674 16
imp 572 24675
imp 24670 24676
all 24677
all 24678
all 24679
spec 984 8 24664
row 24666 24597 24680 24681
kc 1200 11368
= 975 538
imp 24684 16
all 24685
imp 24686 16
imp 572 24687
imp 22941 24688
all 24689
all 24690
spec 24679 8 24666
row 24683 24597 24691 24692
kc 1197 11368
= 24608 503
imp 24695 16
all 24696
imp 24697 16
imp 652 24698
imp 22959 24699
all 24700
spec 24690 2 24683
row 24694 24597 24701 24702
kc 1200 11370
= 568 28
imp 24705 16
all 24706
imp 24707 16
imp 652 24627
imp 24708 24709
spec 24700 7 24694
row 24704 24597 24710 24711
kc 1197 11370
row 24713 24597 1024 1195
kc 1200 11378
spec 1023 8 24713
row 24715 24597 24708 24716
kc 1197 11378
mp 24708 24704 24715
row 24718 24597 24709 24719
kc 1200 11385
row 24721 24597 652 1195
kc 1197 11385
mp 652 24718 24721
row 24723 24597 24627 24724
kc 1200 11390
mp 24627 24661 24723
row 24726 24597 656 24727
kc 1197 11390
intro 24726
row 24729 1159 657 24730
kc 1200 11396
gen 24729
row 24732 1159 658 24733
kc 1197 11396
gen 24732
row 24735 1159 659 24736
kc 1200 11400
mp 659 24592 24735
row 24738 1159 1210 24739
kc 1197 11400
imp 664 1210
intro 24738
row 24741 1158 24742 24743
kc 1200 11406
imp 662 16
cc 24746 1158
cc 644 24747
row 24745 24748 24746 1195
kc 1197 11406
cc 24746 24748
row 24750 24751 757 1195
kc 1200 11412
= 665 133
imp 24754 16
imp 556 24755
imp 24756 16
imp 24757 16
all 24758
imp 24759 16
imp 24760 16
all 24761
imp 24762 16
imp 652 24763
all 24764
spec 756 8 24750
row 24753 24751 24765 24766
kc 1197 11412
spec 24764 7 24753
row 24768 24751 755 24769
kc 1200 11414
row 24771 24751 937 1195
kc 1197 11414
spec 936 1 24771
row 24773 24751 20339 24774
kc 1200 11417
spec 20338 7 24773
row 24776 24751 20338 24777
kc 1197 11417
row 24779 24751 1019 1195
kc 1200 11422
spec 1018 7 24779
row 24781 24751 1018 24782
kc 1197 11422
mp 1018 24776 24781
row 24784 24751 20337 24785
kc 1200 11428
cc 18580 24751
row 24787 24788 644 1195
kc 1197 11428
row 24790 24788 18580 1195
kc 1200 11430
row 24792 24788 19893 19922
kc 1197 11430
subst 58 1 7 24790 24792
row 24794 24788 58 24795
kc 1200 11433
mp 58 24787 24794
row 24797 24788 16 24798
kc 1197 11433
intro 24797
row 24800 24751 18581 24801
kc 1200 11438
mp 18581 24784 24800
row 24803 24751 652 24804
kc 1197 11438
mp 652 24768 24803
row 24806 24751 754 24807
kc 1200 11445
imp 687 16
all 24810
imp 24811 16
imp 24812 16
cc 24813 1158
cc 19455 24814
cc 24813 24815
cc 737 24816
row 24809 24817 24813 1195
kc 1197 11445
cc 24813 24817
row 24819 24820 737 1195
kc 1200 11450
imp 19473 14498
= 19479 134
imp 24824 16
all 24825
imp 24826 16
imp 24827 16
imp 709 24828
imp 24829 16
imp 19478 24830
imp 24831 16
imp 24823 24832
imp 24833 16
imp 24834 16
all 24835
imp 24836 16
imp 24837 16
imp 670 16
cc 24838 1158
cc 24839 24840
cc 24838 24841
cc 717 24842
cc 24838 24843
cc 669 24844
row 24822 24845 24838 1195
kc 1197 11450
cc 24836 24845
row 24847 24848 24836 1195
kc 1200 11452
spec 24835 7 24847
row 24850 24848 24810 24851
kc 1197 11452
row 24853 24848 692 1195
kc 1200 11455
= 665 263
imp 24856 16
imp 556 24857
imp 24858 16
= 7 263
imp 670 24860
= 676 12934
imp 24862 16
all 24863
imp 24864 16
imp 24865 16
imp 556 24866
imp 24867 16
imp 675 24868
imp 24869 16
imp 24861 24870
imp 24871 16
imp 24859 24872
all 24873
all 24874
all 24875
spec 691 137 24853
row 24855 24848 24876 24877
kc 1197 11455
imp 432 19084
= 460 263
imp 24881 16
all 24882
imp 24883 16
imp 24884 16
imp 459 24885
imp 24886 16
imp 438 24887
imp 24888 16
imp 24880 24889
imp 24890 16
imp 878 24891
all 24892
all 24893
spec 24875 28 24855
row 24879 24848 24894 24895
kc 1200 11458
imp 714 24834
all 24898
spec 24893 8 24879
row 24897 24848 24899 24900
kc 1197 11458
spec 24898 7 24897
row 24902 24848 688 24903
kc 1200 11462
row 24905 24848 669 1195
kc 1197 11462
mp 669 24902 24905
row 24907 24848 687 24908
kc 1200 11468
mp 687 24850 24907
row 24910 24848 16 24911
kc 1197 11468
intro 24910
row 24913 24845 24837 24914
kc 1200 11474
mp 24837 24822 24913
row 24916 24845 16 24917
kc 1197 11474
intro 24916
row 24919 24844 735 24920
kc 1200 11480
gen 24919
row 24922 24820 736 24923
kc 1197 11480
mp 736 24819 24922
row 24925 24820 16 24926
kc 1200 11482
imp 24813 16
intro 24925
row 24928 24817 24929 24930
kc 1197 11482
dne 24928
row 24932 24817 24812 24933
kc 1200 11487
mp 24812 24809 24932
row 24935 24817 16 24936
kc 1197 11487
intro 24935
row 24938 24816 752 24939
kc 1200 11493
gen 24938
row 24941 24751 753 24942
kc 1197 11493
mp 753 24806 24941
row 24944 24751 16 24945
kc 1200 11500
imp 24746 16
intro 24944
row 24947 24748 24948 24949
kc 1197 11500
dne 24947
row 24951 24748 662 24952
kc 1200 11505
mp 662 24745 24951
row 24954 24748 16 24955
kc 1197 11505
intro 24954
row 24957 24747 19813 24958
kc 1200 11507
cc 58 24747
row 24960 24961 24746 1195
kc 1197 11507
cc 661 24961
row 24963 24964 661 1195
kc 1200 11510
imp 58 20790
+ 1025 28
= 24968 28
imp 24969 16
all 24970
imp 24971 16
imp 24972 16
imp 361 24973
imp 24974 16
imp 652 24975
imp 24976 16
imp 24967 24977
imp 24978 16
imp 24979 16
spec 660 8 24963
row 24966 24964 24980 24981
kc 1197 11510
cc 24978 24964
row 24983 24984 24978 1195
kc 1200 11517
cc 58 24984
row 24986 24987 20790 20792
kc 1197 11517
intro 24986
row 24989 24984 24967 24990
kc 1200 11522
mp 24967 24983 24989
row 24992 24984 24977 24993
kc 1197 11522
imp 24975 16
cc 652 24984
cc 24996 24997
row 24995 24998 945 1195
kc 1200 11528
spec 944 1 24995
row 25000 24998 18583 25001
kc 1197 11528
spec 18582 7 25000
row 25003 24998 18582 25004
kc 1200 11534
row 25006 24998 652 1195
kc 1197 11534
mp 652 25003 25006
row 25008 24998 18581 25009
kc 1200 11541
row 25011 24998 58 1195
kc 1197 11541
row 25013 24998 18667 18669
kc 1200 11546
subst 228 7 1 25011 25013
row 25015 24998 18580 25016
kc 1197 11546
mp 18580 25008 25015
row 25018 24998 16 25019
kc 1200 11548
imp 24996 16
intro 25018
row 25021 24997 25022 25023
kc 1197 11548
dne 25021
row 25025 24997 24975 25026
kc 1200 11551
intro 25025
row 25028 24984 24976 25029
kc 1197 11551
mp 24976 24992 25028
row 25031 24984 16 25032
kc 1200 11558
intro 25031
row 25034 24964 24979 25035
kc 1197 11558
mp 24979 24966 25034
row 25037 24964 16 25038
kc 1200 11563
intro 25037
row 25040 24961 662 25041
kc 1197 11563
mp 662 24960 25040
row 25043 24961 16 25044
kc 1200 11569
intro 25043
row 25046 24747 644 25047
kc 1197 11569
mp 644 24957 25046
row 25049 24747 16 25050
kc 1200 11573
intro 25049
row 25052 1158 24948 25053
kc 1197 11573
dne 25052
row 25055 1158 662 25056
kc 1200 11575
gen 25055
row 25058 1158 663 25059
kc 1197 11575
gen 25058
row 25061 1158 664 25062
kc 1200 11578
mp 664 24741 25061
row 25064 1158 1210 25065
kc 1197 11578
imp 692 1210
intro 25064
row 25067 1157 25068 25069
kc 1200 11581
cc 669 1157
cc 686 25072
row 25071 25073 686 1195
kc 1197 11581
imp 363 16
cc 670 25073
cc 25076 25077
row 25075 25078 945 1195
kc 1200 11586
spec 944 1 25075
row 25080 25078 18583 25081
kc 1197 11586
= 1 28
imp 25084 16
imp 675 25085
spec 18582 28 25080
row 25083 25078 25086 25087
kc 1200 11588
row 25089 25078 1005 1195
kc 1197 11588
spec 1004 2 25089
row 25091 25078 19189 25092
kc 1200 11591
= 14 356
imp 25095 16
all 25096
imp 25097 16
imp 361 652
imp 25098 25099
all 25100
spec 19188 922 25091
row 25094 25078 25101 25102
kc 1197 11591
imp 556 675
imp 825 25105
spec 25100 28 25094
row 25104 25078 25106 25107
kc 1200 11594
row 25109 25078 954 1195
kc 1197 11594
spec 953 1 25109
row 25111 25078 19219 25112
kc 1200 11599
spec 19218 7 25111
row 25114 25078 19218 25115
kc 1197 11599
row 25117 25078 1019 1195
kc 1200 11605
spec 1018 7 25117
row 25119 25078 1018 25120
kc 1197 11605
mp 1018 25114 25119
row 25122 25078 825 25123
kc 1200 11607
mp 825 25104 25122
row 25125 25078 25105 25126
kc 1197 11607
imp 556 16
cc 25129 25078
row 25128 25130 669 1195
kc 1200 11610
cc 556 25130
cc 666 25133
row 25132 25134 25129 1195
kc 1197 11610
row 25136 25134 556 1195
kc 1200 11613
mp 556 25132 25136
row 25138 25134 16 25139
kc 1197 11613
intro 25138
row 25141 25133 667 25142
kc 1200 11617
intro 25141
row 25144 25130 668 25145
kc 1197 11617
mp 668 25128 25144
row 25147 25130 16 25148
kc 1200 11623
imp 25129 16
intro 25147
row 25150 25078 25151 25152
kc 1197 11623
dne 25150
row 25154 25078 556 25155
kc 1200 11627
mp 556 25125 25154
row 25157 25078 675 25158
kc 1197 11627
mp 675 25083 25157
row 25160 25078 25085 25161
kc 1200 11629
row 25163 25078 670 1195
kc 1197 11629
= 28 28
refl 28
law 25167
row 25165 25078 25166 25168
kc 1200 11632
subst 363 28 1 25163 25165
row 25170 25078 25084 25171
kc 1197 11632
mp 25084 25160 25170
row 25173 25078 16 25174
kc 1200 11634
imp 25076 16
intro 25173
row 25176 25077 25177 25178
kc 1197 11634
dne 25176
row 25180 25077 363 25181
kc 1200 11637
intro 25180
row 25183 25073 671 25184
kc 1197 11637
mp 671 25071 25183
row 25186 25073 685 25187
kc 1200 11639
cc 675 25073
cc 682 25190
row 25189 25191 682 1195
kc 1197 11639
cc 25129 25191
row 25193 25194 669 1195
kc 1200 11642
cc 556 25194
cc 666 25197
row 25196 25198 25129 1195
kc 1197 11642
row 25200 25198 556 1195
kc 1200 11644
mp 556 25196 25200
row 25202 25198 16 25203
kc 1197 11644
intro 25202
row 25205 25197 667 25206
kc 1200 11647
intro 25205
row 25208 25194 668 25209
kc 1197 11647
mp 668 25193 25208
row 25211 25194 16 25212
kc 1200 11650
intro 25211
row 25214 25191 25151 25215
kc 1197 11650
dne 25214
row 25217 25191 556 25218
kc 1200 11652
mp 556 25189 25217
row 25220 25191 681 25221
kc 1197 11652
cc 679 25191
row 25223 25224 679 1195
kc 1200 11655
spec 678 8 25223
row 25226 25224 667 25227
kc 1197 11655
cc 667 25224
row 25229 25230 669 1195
kc 1200 11658
cc 556 25230
cc 666 25233
row 25232 25234 667 1195
kc 1197 11658
row 25236 25234 666 1195
kc 1200 11662
mp 666 25232 25236
row 25238 25234 16 25239
kc 1197 11662
intro 25238
row 25241 25233 667 25242
kc 1200 11668
intro 25241
row 25244 25230 668 25245
kc 1197 11668
mp 668 25229 25244
row 25247 25230 16 25248
kc 1200 11670
imp 667 16
intro 25247
row 25250 25224 25251 25252
kc 1197 11670
dne 25250
row 25254 25224 666 25255
kc 1200 11672
mp 666 25226 25254
row 25257 25224 16 25258
kc 1197 11672
intro 25257
row 25260 25191 680 25261
kc 1200 11675
mp 680 25220 25260
row 25263 25191 16 25264
kc 1197 11675
intro 25263
row 25266 25190 683 25267
kc 1200 11677
intro 25266
row 25269 25073 684 25270
kc 1197 11677
mp 684 25186 25269
row 25272 25073 16 25273
kc 1200 11680
intro 25272
row 25275 25072 687 25276
kc 1197 11680
intro 25275
row 25278 1157 688 25279
kc 1200 11682
gen 25278
row 25281 1157 689 25282
kc 1197 11682
gen 25281
row 25284 1157 690 25285
kc 1200 11685
gen 25284
row 25287 1157 691 25288
kc 1197 11685
gen 25287
row 25290 1157 692 25291
kc 1200 11690
mp 692 25067 25290
row 25293 1157 1210 25294
kc 1197 11690
imp 704 1210
intro 25293
row 25296 1156 25297 25298
kc 1200 11696
imp 700 16
cc 403 1156
cc 25301 25302
row 25300 25303 746 1195
kc 1197 11696
= 665 134
imp 25306 16
imp 556 25307
imp 25308 16
imp 25309 16
all 25310
imp 25311 16
imp 368 25312
imp 25313 16
imp 417 25314
imp 25315 16
imp 25316 16
all 25317
imp 25318 16
all 25319
spec 745 28 25300
row 25305 25303 25320 25321
kc 1200 11701
= 24434 133
imp 25324 16
imp 709 25325
imp 25326 16
imp 25327 16
all 25328
imp 25329 16
imp 675 25330
imp 25331 16
imp 19437 25332
imp 25333 16
imp 25334 16
all 25335
imp 25336 16
spec 25319 8 25305
row 25323 25303 25337 25338
kc 1197 11701
= 539 19382
imp 25341 16
all 25342
imp 25343 16
imp 25344 16
all 25345
imp 25346 16
imp 25347 16
cc 856 1156
cc 25348 25349
cc 25334 25350
row 25340 25351 25348 1195
kc 1200 11706
cc 25346 25351
row 25353 25354 25346 1195
kc 1197 11706
spec 25345 7 25353
row 25356 25354 698 25357
kc 1200 11711
cc 696 25354
row 25359 25360 696 1195
kc 1197 11711
+ 137 19967
= 21077 25363
imp 25364 16
spec 695 1 25359
row 25362 25360 25365 25366
kc 1200 11716
row 25368 25360 20936 20938
kc 1197 11716
row 25370 25360 23606 23608
kc 1200 11722
= 25363 25363
refl 25363
law 25374
row 25372 25360 25373 25375
kc 1197 11722
= 25363 20935
+ 133 23520
= 25379 970
subst 25380 19967 1 25370 25372
row 25377 25360 25378 25381
kc 1200 11728
= 25363 137
= 25379 7
subst 25385 20935 137 25368 25377
row 25383 25360 25384 25386
kc 1197 11728
row 25388 25360 25373 25375
kc 1200 11730
= 137 25363
= 7 25379
subst 25392 25363 137 25383 25388
row 25390 25360 25391 25393
kc 1197 11730
row 25395 25360 727 1195
kc 1200 11733
= 710 12934
imp 25398 16
imp 709 25399
imp 25400 16
imp 25401 16
all 25402
imp 25403 16
imp 675 25404
imp 25405 16
imp 705 25406
imp 25407 16
imp 24872 24856
imp 25408 25409
all 25410
all 25411
all 25412
spec 726 137 25395
row 25397 25360 25413 25414
kc 1197 11733
imp 432 362
= 24671 263
imp 25418 16
imp 19605 25419
imp 25420 16
imp 25421 16
all 25422
imp 25423 16
imp 438 25424
imp 25425 16
imp 25417 25426
imp 25427 16
imp 24891 875
imp 25428 25429
all 25430
all 25431
spec 25412 28 25397
row 25416 25360 25432 25433
kc 1200 11736
= 975 134
imp 25436 16
imp 459 25437
imp 25438 16
imp 25439 16
all 25440
imp 25441 16
imp 19478 25442
imp 25443 16
imp 19870 25444
imp 25445 16
imp 24834 25324
imp 25446 25447
all 25448
spec 25431 7 25416
row 25435 25360 25449 25450
kc 1197 11736
imp 856 393
imp 25334 25453
spec 25448 8 25435
row 25452 25360 25454 25455
kc 1200 11739
row 25457 25360 25334 1195
kc 1197 11739
mp 25334 25452 25457
row 25459 25360 25453 25460
kc 1200 11741
row 25462 25360 856 1195
kc 1197 11741
mp 856 25459 25462
row 25464 25360 393 25465
kc 1200 11744
= 373 25363
+ 503 28
= 25469 7
subst 25470 137 25363 25390 25464
row 25467 25360 25468 25471
kc 1197 11744
row 25473 25360 1052 1195
kc 1200 11747
spec 1051 28 25473
row 25475 25360 15517 25476
kc 1197 11747
spec 15516 7 25475
row 25478 25360 15521 25479
kc 1200 11749
= 373 373
refl 373
law 25483
row 25481 25360 25482 25484
kc 1197 11749
+ 11692 8
= 373 25487
= 25469 1066
subst 25489 347 11692 25478 25481
row 25486 25360 25488 25490
kc 1200 11752
row 25492 25360 25482 25484
kc 1197 11752
= 25487 373
= 7 25469
subst 25496 373 25487 25486 25492
row 25494 25360 25495 25497
kc 1200 11754
row 25499 25360 1097 1195
kc 1197 11754
spec 1096 8 25499
row 25501 25360 10889 25502
kc 1200 11757
+ 8 11692
= 25505 25487
spec 10888 11692 25501
row 25504 25360 25506 25507
kc 1197 11757
row 25509 25360 1052 1195
kc 1200 11760
spec 1051 28 25509
row 25511 25360 15517 25512
kc 1197 11760
spec 15516 7 25511
row 25514 25360 15521 25515
kc 1200 11763
= 21077 21077
refl 21077
law 25519
row 25517 25360 25518 25520
kc 1197 11763
= 21077 25505
= 504 568
subst 25524 347 11692 25514 25517
row 25522 25360 25523 25525
kc 1200 11766
= 21077 25487
= 504 7
subst 25529 25505 25487 25504 25522
row 25527 25360 25528 25530
kc 1197 11766
= 21077 373
subst 25529 25487 373 25494 25527
row 25532 25360 25533 25534
kc 1200 11769
subst 25529 373 25363 25467 25532
row 25536 25360 25364 25537
kc 1197 11769
mp 25364 25362 25536
row 25539 25360 16 25540
kc 1200 11771
intro 25539
row 25542 25354 697 25543
kc 1197 11771
mp 697 25356 25542
row 25545 25354 16 25546
kc 1200 11774
intro 25545
row 25548 25351 25347 25549
kc 1197 11774
mp 25347 25340 25548
row 25551 25351 16 25552
kc 1200 11776
intro 25551
row 25554 25350 25335 25555
kc 1197 11776
gen 25554
row 25557 25303 25336 25558
kc 1200 11779
mp 25336 25323 25557
row 25560 25303 16 25561
kc 1197 11779
imp 25301 16
intro 25560
row 25563 25302 25564 25565
kc 1200 11781
dne 25563
row 25567 25302 700 25568
kc 1197 11781
intro 25567
row 25570 1156 701 25571
kc 1200 11784
gen 25570
row 25573 1156 702 25574
kc 1197 11784
gen 25573
row 25576 1156 703 25577
kc 1200 11786
gen 25576
row 25579 1156 704 25580
kc 1197 11786
mp 704 25296 25579
row 25582 1156 1210 25583
kc 1200 11789
imp 727 1210
intro 25582
row 25585 1155 25586 25587
kc 1197 11789
cc 721 1155
cc 687 25590
cc 667 25591
cc 24839 25592
row 25589 25593 667 1195
kc 1200 11792
cc 667 25593
row 25595 25596 734 1195
kc 1197 11792
imp 24872 24859
imp 25408 25599
imp 675 25600
all 25601
all 25602
all 25603
spec 733 137 25595
row 25598 25596 25604 25605
kc 1200 11794
imp 24891 878
imp 25428 25608
imp 438 25609
all 25610
all 25611
spec 25603 28 25598
row 25607 25596 25612 25613
kc 1197 11794
imp 19473 670
+ 868 7
= 25617 134
imp 25618 16
imp 459 25619
imp 25620 16
imp 25621 16
all 25622
imp 25623 16
imp 19478 25624
imp 25625 16
imp 25616 25626
imp 25627 16
imp 24834 714
imp 25628 25629
imp 19478 25630
all 25631
spec 25611 8 25607
row 25615 25596 25632 25633
kc 1200 11797
spec 25631 7 25615
row 25635 25596 730 25636
kc 1197 11797
row 25638 25596 937 1195
kc 1200 11800
spec 936 1 25638
row 25640 25596 20339 25641
kc 1197 11800
imp 25085 675
imp 19226 25644
spec 20338 28 25640
row 25643 25596 25645 25646
kc 1200 11803
row 25648 25596 1019 1195
kc 1197 11803
spec 1018 28 25648
row 25650 25596 19226 25651
kc 1200 11806
mp 19226 25643 25650
row 25653 25596 25644 25654
kc 1197 11806
cc 25084 25596
row 25656 25657 24839 1195
kc 1200 11808
row 25659 25657 25084 1195
kc 1197 11808
row 25661 25657 19893 19922
kc 1200 11810
subst 58 1 28 25659 25661
row 25663 25657 670 25664
kc 1197 11810
mp 670 25656 25663
row 25666 25657 16 25667
kc 1200 11813
intro 25666
row 25669 25596 25085 25670
kc 1197 11813
mp 25085 25653 25669
row 25672 25596 675 25673
kc 1200 11815
mp 675 25635 25672
row 25675 25596 729 25676
kc 1197 11815
row 25678 25596 721 1195
kc 1200 11818
mp 721 25675 25678
row 25680 25596 728 25681
kc 1197 11818
row 25683 25596 687 1195
kc 1200 11820
mp 687 25680 25683
row 25685 25596 669 25686
kc 1197 11820
cc 556 25596
cc 666 25689
row 25688 25690 667 1195
kc 1200 11823
row 25692 25690 666 1195
kc 1197 11823
mp 666 25688 25692
row 25694 25690 16 25695
kc 1200 11825
intro 25694
row 25697 25689 667 25698
kc 1197 11825
intro 25697
row 25700 25596 668 25701
kc 1200 11828
mp 668 25685 25700
row 25703 25596 16 25704
kc 1197 11828
intro 25703
row 25706 25593 25251 25707
kc 1200 11831
dne 25706
row 25709 25593 666 25710
kc 1197 11831
mp 666 25589 25709
row 25712 25593 16 25713
kc 1200 11833
imp 24839 16
intro 25712
row 25715 25592 25716 25717
kc 1197 11833
cc 670 25592
row 25719 25720 667 1195
kc 1200 11836
imp 671 16
cc 25723 25720
row 25722 25724 687 1195
kc 1197 11836
cc 671 25724
cc 684 25727
row 25726 25728 25723 1195
kc 1200 11839
row 25730 25728 671 1195
kc 1197 11839
mp 671 25726 25730
row 25732 25728 16 25733
kc 1200 11844
intro 25732
row 25735 25727 685 25736
kc 1197 11844
intro 25735
row 25738 25724 686 25739
kc 1200 11850
mp 686 25722 25738
row 25741 25724 16 25742
kc 1197 11850
imp 25723 16
intro 25741
row 25744 25720 25745 25746
kc 1200 11855
dne 25744
row 25748 25720 671 25749
kc 1197 11855
row 25751 25720 670 1195
kc 1200 11859
mp 670 25748 25751
row 25753 25720 363 25754
kc 1197 11859
row 25756 25720 1103 1195
kc 1200 11863
spec 1102 7 25756
row 25758 25720 1102 25759
kc 1197 11863
row 25761 25720 1065 1195
kc 1200 11866
spec 1064 8 25761
row 25763 25720 20943 25764
kc 1197 11866
row 25766 25720 670 1195
kc 1200 11869
= 189 189
refl 189
law 25770
row 25768 25720 25769 25771
kc 1197 11869
= 189 485
= 245 11692
subst 25775 28 1 25766 25768
row 25773 25720 25774 25776
kc 1200 11872
= 189 1
= 245 7
subst 25780 485 1 25763 25773
row 25778 25720 25779 25781
kc 1197 11872
= 665 665
refl 665
law 25785
row 25783 25720 25784 25786
kc 1200 11875
= 665 1014
+ 245 8
= 25790 1067
subst 25791 189 1 25778 25783
row 25788 25720 25789 25792
kc 1197 11875
= 665 7
= 25790 7
subst 25796 1014 7 25758 25788
row 25794 25720 25795 25797
kc 1200 11878
subst 25796 7 137 25753 25794
row 25799 25720 666 25800
kc 1197 11878
mp 666 25719 25799
row 25802 25720 16 25803
kc 1200 11881
intro 25802
row 25805 25592 24839 25806
kc 1197 11881
mp 24839 25715 25805
row 25808 25592 16 25809
kc 1200 11884
intro 25808
row 25811 25591 25251 25812
kc 1197 11884
dne 25811
row 25814 25591 666 25815
kc 1200 11888
intro 25814
row 25817 25590 722 25818
kc 1197 11888
intro 25817
row 25820 1155 723 25821
kc 1200 11891
gen 25820
row 25823 1155 724 25824
kc 1197 11891
gen 25823
row 25826 1155 725 25827
kc 1200 11894
gen 25826
row 25829 1155 726 25830
kc 1197 11894
gen 25829
row 25832 1155 727 25833
kc 1200 11897
mp 727 25585 25832
row 25835 1155 1210 25836
kc 1197 11897
imp 734 1210
intro 25835
row 25838 1154 25839 25840
kc 1200 11901
cc 675 1154
cc 721 25843
cc 687 25844
cc 735 25845
cc 719 25846
row 25842 25847 721 1195
kc 1197 11901
cc 705 25847
cc 718 25850
row 25849 25851 719 1195
kc 1200 11906
row 25853 25851 718 1195
kc 1197 11906
mp 718 25849 25853
row 25855 25851 16 25856
kc 1200 11914
intro 25855
row 25858 25850 719 25859
kc 1197 11914
intro 25858
row 25861 25847 720 25862
kc 1200 11918
mp 720 25842 25861
row 25864 25847 16 25865
kc 1197 11918
imp 719 16
intro 25864
row 25867 25846 25868 25869
kc 1200 11920
dne 25867
row 25871 25846 718 25872
kc 1197 11920
row 25874 25846 675 1195
kc 1200 11923
mp 675 25871 25874
row 25876 25846 717 25877
kc 1197 11923
= 25790 133
imp 25880 16
imp 19009 25881
imp 25882 16
imp 25883 16
= 8 133
imp 19473 25885
= 19871 134
imp 25887 16
all 25888
imp 25889 16
imp 25890 16
imp 19009 25891
imp 25892 16
imp 19478 25893
imp 25894 16
imp 25886 25895
imp 25896 16
cc 19478 1154
cc 25628 25898
cc 25897 25899
cc 25884 25900
cc 714 25901
row 25879 25902 25884 1195
kc 1200 11926
cc 714 25902
cc 709 25905
cc 711 25906
cc 25893 25907
cc 19009 25908
cc 25890 25909
cc 25884 25910
row 25904 25911 25890 1195
kc 1197 11926
imp 873 16
+ 138 137
= 25915 263
imp 25916 16
all 25917
imp 25918 16
imp 25919 16
imp 867 25920
imp 25921 16
+ 868 8
= 25923 134
imp 25924 16
imp 442 25925
imp 25926 16
= 28 134
imp 432 25928
imp 438 25922
imp 25930 16
imp 25929 25931
imp 25932 16
imp 432 19473
+ 16188 7
= 25935 263
imp 25936 16
imp 19605 25937
imp 25938 16
imp 25939 16
all 25940
imp 25941 16
imp 438 25942
imp 25943 16
imp 25934 25944
imp 25945 16
cc 438 1154
cc 25946 25947
cc 25933 25948
cc 25914 25949
cc 25927 25950
cc 25927 25951
cc 442 25952
cc 25924 25953
cc 25922 25954
cc 867 25955
cc 25919 25956
cc 25914 25957
cc 25887 25958
row 25913 25959 25914 1195
kc 1200 11929
= 8 28
imp 25962 16
imp 867 25888
imp 25964 16
cc 25965 25959
cc 25963 25966
row 25961 25967 891 1195
kc 1197 11929
v n10
= 869 25970
imp 25971 16
imp 867 25972
imp 25973 16
= 874 25970
imp 25975 16
imp 459 25976
imp 25977 16
imp 25978 883
imp 25974 25979
all 25980
all 25981
all 25982
all 25983
all 25984
spec 890 134 25961
row 25969 25967 25985 25986
kc 1200 11932
= 863 16641
imp 25989 16
all 25990
imp 25991 16
+ 21357 28
= 25993 16641
imp 25994 16
imp 25992 25995
imp 25996 16
= 21 16641
imp 25998 16
all 25999
imp 26000 16
+ 16679 7
= 26002 16641
imp 26003 16
imp 26001 26004
imp 26005 16
imp 26006 883
imp 25997 26007
all 26008
all 26009
all 26010
all 26011
spec 25984 133 25969
row 25988 25967 26012 26013
kc 1197 11932
= 863 16678
imp 26016 16
all 26017
imp 26018 16
* 12934 263
+ 26020 28
= 26021 16678
imp 26022 16
imp 26019 26023
imp 26024 16
= 21 16678
imp 26026 16
all 26027
imp 26028 16
+ 12935 7
= 26030 16678
imp 26031 16
imp 26029 26032
imp 26033 16
= 263 8
imp 26035 881
imp 26036 16
imp 26034 26037
imp 26025 26038
all 26039
all 26040
all 26041
spec 26011 137 25988
row 26015 25967 26042 26043
kc 1200 11936
= 893 12934
imp 26046 16
all 26047
imp 26048 16
* 263 134
+ 26050 137
= 26051 12934
imp 26052 16
imp 26049 26053
imp 26054 16
+ 264 7
= 26056 12934
imp 26057 16
imp 19543 26058
imp 26059 16
= 134 8
imp 26061 23135
imp 26062 16
imp 26060 26063
imp 26055 26064
all 26065
all 26066
spec 26041 8 26015
row 26045 25967 26067 26068
kc 1197 11936
+ 16188 28
= 26071 263
imp 26072 16
imp 20048 26073
imp 26074 16
+ 135 7
= 26076 263
imp 26077 16
imp 19605 26078
imp 26079 16
= 133 8
imp 26081 881
imp 26082 16
imp 26080 26083
imp 26075 26084
all 26085
spec 26066 7 26045
row 26070 25967 26086 26087
kc 1200 11939
imp 20641 25963
imp 26090 16
imp 25965 26091
imp 25927 26092
spec 26085 28 26070
row 26089 25967 26093 26094
kc 1197 11939
row 26096 25967 25927 1195
kc 1200 11941
mp 25927 26089 26096
row 26098 25967 26092 26099
kc 1197 11941
row 26101 25967 25965 1195
kc 1200 11944
mp 25965 26098 26101
row 26103 25967 26091 26104
kc 1197 11944
cc 20641 25967
cc 25962 26107
row 26106 26108 25963 1195
kc 1200 11947
row 26110 26108 25962 1195
kc 1197 11947
mp 25962 26106 26110
row 26112 26108 16 26113
kc 1200 11950
intro 26112
row 26115 26107 25963 26116
kc 1197 11950
intro 26115
row 26118 25967 26090 26119
kc 1200 11953
mp 26090 26103 26118
row 26121 25967 16 26122
kc 1197 11953
imp 25963 16
intro 26121
row 26124 25966 26125 26126
kc 1200 11957
dne 26124
row 26128 25966 25962 26129
kc 1197 11957
row 26131 25966 25927 1195
kc 1200 11962
subst 25939 8 28 26128 26131
row 26133 25966 873 26134
kc 1197 11962
imp 25965 873
intro 26133
row 26136 25959 26137 26138
kc 1200 11965
cc 25964 25959
row 26140 26141 25964 1195
kc 1197 11965
row 26143 26141 867 1195
kc 1200 11971
mp 867 26140 26143
row 26145 26141 25888 26146
kc 1197 11971
row 26148 26141 25887 1195
kc 1200 11975
mp 25887 26145 26148
row 26150 26141 16 26151
kc 1197 11975
intro 26150
row 26153 25959 25965 26154
kc 1200 11977
mp 25965 26136 26153
row 26156 25959 873 26157
kc 1197 11977
mp 873 25913 26156
row 26159 25959 16 26160
kc 1200 11980
intro 26159
row 26162 25958 25888 26163
kc 1197 11980
gen 26162
row 26165 25911 25889 26166
kc 1200 11983
mp 25889 25904 26165
row 26168 25911 16 26169
kc 1197 11983
imp 25884 16
intro 26168
row 26171 25910 26172 26173
kc 1200 11986
dne 26171
row 26175 25910 25883 26176
kc 1197 11986
imp 25890 25883
intro 26175
row 26178 25909 26179 26180
kc 1200 11989
cc 25891 25909
row 26182 26183 25893 1195
kc 1197 11989
cc 19009 26183
cc 25890 26186
row 26185 26187 25891 1195
kc 1200 11993
row 26189 26187 25890 1195
kc 1197 11993
mp 25890 26185 26189
row 26191 26187 16 26192
kc 1200 11996
intro 26191
row 26194 26186 25891 26195
kc 1197 11996
intro 26194
row 26197 26183 25892 26198
kc 1200 12000
mp 25892 26182 26197
row 26200 26183 16 26201
kc 1197 12000
imp 25891 16
intro 26200
row 26203 25909 26204 26205
kc 1200 12003
dne 26203
row 26207 25909 25890 26208
kc 1197 12003
mp 25890 26178 26207
row 26210 25909 25883 26211
kc 1200 12007
imp 19009 25883
intro 26210
row 26213 25908 26214 26215
kc 1197 12007
imp 19009 16
cc 26218 25908
row 26217 26219 25893 1195
kc 1200 12009
cc 19009 26219
cc 25890 26222
row 26221 26223 26218 1195
kc 1197 12009
row 26225 26223 19009 1195
kc 1200 12012
mp 19009 26221 26225
row 26227 26223 16 26228
kc 1197 12012
intro 26227
row 26230 26222 25891 26231
kc 1200 12015
intro 26230
row 26233 26219 25892 26234
kc 1197 12015
mp 25892 26217 26233
row 26236 26219 16 26237
kc 1200 12018
imp 26218 16
intro 26236
row 26239 25908 26240 26241
kc 1197 12018
dne 26239
row 26243 25908 19009 26244
kc 1200 12021
mp 19009 26213 26243
row 26246 25908 25883 26247
kc 1197 12021
imp 25893 25883
intro 26246
row 26249 25907 26250 26251
kc 1200 12025
cc 25895 25907
row 26253 26254 25897 1195
kc 1197 12025
cc 25886 26254
cc 25894 26257
row 26256 26258 25895 1195
kc 1200 12028
row 26260 26258 25894 1195
kc 1197 12028
mp 25894 26256 26260
row 26262 26258 16 26263
kc 1200 12030
intro 26262
row 26265 26257 25895 26266
kc 1197 12030
intro 26265
row 26268 26254 25896 26269
kc 1200 12033
mp 25896 26253 26268
row 26271 26254 16 26272
kc 1197 12033
imp 25895 16
intro 26271
row 26274 25907 26275 26276
kc 1200 12036
dne 26274
row 26278 25907 25894 26279
kc 1197 12036
row 26281 25907 19478 1195
kc 1200 12039
mp 19478 26278 26281
row 26283 25907 25893 26284
kc 1197 12039
mp 25893 26249 26283
row 26286 25907 25883 26287
kc 1200 12042
imp 711 25883
intro 26286
row 26289 25906 26290 26291
kc 1197 12042
cc 712 25906
row 26293 26294 714 1195
kc 1200 12045
cc 709 26294
cc 711 26297
row 26296 26298 712 1195
kc 1197 12045
row 26300 26298 711 1195
kc 1200 12049
mp 711 26296 26300
row 26302 26298 16 26303
kc 1197 12049
intro 26302
row 26305 26297 712 26306
kc 1200 12052
intro 26305
row 26308 26294 713 26309
kc 1197 12052
mp 713 26293 26308
row 26311 26294 16 26312
kc 1200 12056
imp 712 16
intro 26311
row 26314 25906 26315 26316
kc 1197 12056
dne 26314
row 26318 25906 711 26319
kc 1200 12068
mp 711 26289 26318
row 26321 25906 25883 26322
kc 1197 12068
imp 709 25883
intro 26321
row 26324 25905 26325 26326
kc 1200 12071
imp 709 16
cc 26329 25905
row 26328 26330 714 1195
kc 1197 12071
cc 709 26330
cc 711 26333
row 26332 26334 26329 1195
kc 1200 12078
row 26336 26334 709 1195
kc 1197 12078
mp 709 26332 26336
row 26338 26334 16 26339
kc 1200 12082
intro 26338
row 26341 26333 712 26342
kc 1197 12082
intro 26341
row 26344 26330 713 26345
kc 1200 12084
mp 713 26328 26344
row 26347 26330 16 26348
kc 1197 12084
imp 26329 16
intro 26347
row 26350 25905 26351 26352
kc 1200 12087
dne 26350
row 26354 25905 709 26355
kc 1197 12087
mp 709 26324 26354
row 26357 25905 25883 26358
kc 1200 12090
imp 714 25883
intro 26357
row 26360 25902 26361 26362
kc 1197 12090
row 26364 25902 714 1195
kc 1200 12093
mp 714 26360 26364
row 26366 25902 25883 26367
kc 1197 12093
mp 25883 25879 26366
row 26369 25902 16 26370
kc 1200 12096
intro 26369
row 26372 25901 715 26373
kc 1197 12096
gen 26372
row 26375 25846 716 26376
kc 1200 12100
mp 716 25876 26375
row 26378 25846 16 26379
kc 1197 12100
imp 735 16
intro 26378
row 26381 25845 26382 26383
kc 1200 12103
dne 26381
row 26385 25845 669 26386
kc 1197 12103
intro 26385
row 26388 25844 728 26389
kc 1200 12105
intro 26388
row 26391 25843 729 26392
kc 1197 12105
intro 26391
row 26394 1154 730 26395
kc 1200 12108
gen 26394
row 26397 1154 731 26398
kc 1197 12108
gen 26397
row 26400 1154 732 26401
kc 1200 12112
gen 26400
row 26403 1154 733 26404
kc 1197 12112
gen 26403
row 26406 1154 734 26407
kc 1200 12114
mp 734 25838 26406
row 26409 1154 1210 26410
kc 1197 12114
imp 746 1210
intro 26409
row 26412 1153 26413 26414
kc 1200 12117
imp 744 16
cc 26417 1153
cc 644 26418
row 26416 26419 26417 1195
kc 1197 12117
cc 26417 26419
row 26421 26422 757 1195
kc 1200 12120
spec 756 8 26421
row 26424 26422 24765 26425
kc 1197 12120
spec 24764 7 26424
row 26427 26422 755 26428
kc 1200 12123
row 26430 26422 937 1195
kc 1197 12123
spec 936 1 26430
row 26432 26422 20339 26433
kc 1200 12126
spec 20338 7 26432
row 26435 26422 20338 26436
kc 1197 12126
row 26438 26422 1019 1195
kc 1200 12130
spec 1018 7 26438
row 26440 26422 1018 26441
kc 1197 12130
mp 1018 26435 26440
row 26443 26422 20337 26444
kc 1200 12133
cc 18580 26422
row 26446 26447 644 1195
kc 1197 12133
row 26449 26447 18580 1195
kc 1200 12135
row 26451 26447 19893 19922
kc 1197 12135
subst 58 1 7 26449 26451
row 26453 26447 58 26454
kc 1200 12138
mp 58 26446 26453
row 26456 26447 16 26457
kc 1197 12138
intro 26456
row 26459 26422 18581 26460
kc 1200 12141
mp 18581 26443 26459
row 26462 26422 652 26463
kc 1197 12141
mp 652 26427 26462
row 26465 26422 754 26466
kc 1200 12144
imp 25337 16
cc 26469 1153
cc 19455 26470
cc 26469 26471
cc 737 26472
row 26468 26473 26469 1195
kc 1197 12144
cc 26469 26473
row 26475 26476 737 1195
kc 1200 12147
imp 878 16
all 26479
imp 26480 16
imp 19478 26481
imp 26482 16
imp 19474 26483
imp 26484 16
imp 26485 16
all 26486
imp 26487 16
imp 26488 16
cc 26489 1153
cc 24839 26490
cc 26489 26491
cc 717 26492
cc 26489 26493
cc 669 26494
row 26478 26495 26489 1195
kc 1197 12147
cc 26487 26495
row 26497 26498 26487 1195
kc 1200 12150
imp 721 16
spec 26486 8 26497
row 26500 26498 26501 26502
kc 1197 12150
row 26504 26498 751 1195
kc 1200 12154
imp 24859 25408
all 26507
all 26508
all 26509
spec 750 137 26504
row 26506 26498 26510 26511
kc 1197 12154
imp 878 25428
all 26514
all 26515
spec 26509 28 26506
row 26513 26498 26516 26517
kc 1200 12157
imp 714 25628
all 26520
spec 26515 8 26513
row 26519 26498 26521 26522
kc 1197 12157
spec 26520 7 26519
row 26524 26498 747 26525
kc 1200 12160
row 26527 26498 669 1195
kc 1197 12160
mp 669 26524 26527
row 26529 26498 721 26530
kc 1200 12164
mp 721 26500 26529
row 26532 26498 16 26533
kc 1197 12164
intro 26532
row 26535 26495 26488 26536
kc 1200 12166
mp 26488 26478 26535
row 26538 26495 16 26539
kc 1197 12166
intro 26538
row 26541 26494 735 26542
kc 1200 12169
gen 26541
row 26544 26476 736 26545
kc 1197 12169
mp 736 26475 26544
row 26547 26476 16 26548
kc 1200 12172
imp 26469 16
intro 26547
row 26550 26473 26551 26552
kc 1197 12172
dne 26550
row 26554 26473 25337 26555
kc 1200 12175
mp 25337 26468 26554
row 26557 26473 16 26558
kc 1197 12175
intro 26557
row 26560 26472 752 26561
kc 1200 12178
gen 26560
row 26563 26422 753 26564
kc 1197 12178
mp 753 26465 26563
row 26566 26422 16 26567
kc 1200 12182
imp 26417 16
intro 26566
row 26569 26419 26570 26571
kc 1197 12182
dne 26569
row 26573 26419 744 26574
kc 1200 12185
mp 744 26416 26573
row 26576 26419 16 26577
kc 1197 12185
intro 26576
row 26579 26418 19813 26580
kc 1200 12188
cc 58 26418
row 26582 26583 26417 1195
kc 1197 12188
cc 743 26583
row 26585 26586 743 1195
kc 1200 12192
imp 58 19893
+ 19943 7
= 26590 28
imp 26591 16
imp 372 26592
imp 26593 16
imp 26594 16
all 26595
imp 26596 16
imp 652 26597
imp 26598 16
imp 26589 26599
imp 26600 16
imp 26601 16
spec 742 1 26585
row 26588 26586 26602 26603
kc 1197 12192
cc 26600 26586
row 26605 26606 26600 1195
kc 1200 12194
cc 58 26606
row 26608 26609 19893 19922
kc 1197 12194
intro 26608
row 26611 26606 26589 26612
kc 1200 12197
mp 26589 26605 26611
row 26614 26606 26599 26615
kc 1197 12197
imp 26597 16
cc 652 26606
cc 26618 26619
row 26617 26620 945 1195
kc 1200 12201
spec 944 1 26617
row 26622 26620 18583 26623
kc 1197 12201
spec 18582 7 26622
row 26625 26620 18582 26626
kc 1200 12204
row 26628 26620 652 1195
kc 1197 12204
mp 652 26625 26628
row 26630 26620 18581 26631
kc 1200 12207
row 26633 26620 58 1195
kc 1197 12207
row 26635 26620 18667 18669
kc 1200 12210
subst 228 7 1 26633 26635
row 26637 26620 18580 26638
kc 1197 12210
mp 18580 26630 26637
row 26640 26620 16 26641
kc 1200 12214
imp 26618 16
intro 26640
row 26643 26619 26644 26645
kc 1197 12214
dne 26643
row 26647 26619 26597 26648
kc 1200 12216
intro 26647
row 26650 26606 26598 26651
kc 1197 12216
mp 26598 26614 26650
row 26653 26606 16 26654
kc 1200 12219
intro 26653
row 26656 26586 26601 26657
kc 1197 12219
mp 26601 26588 26656
row 26659 26586 16 26660
kc 1200 12223
intro 26659
row 26662 26583 744 26663
kc 1197 12223
mp 744 26582 26662
row 26665 26583 16 26666
kc 1200 12226
intro 26665
row 26668 26418 644 26669
kc 1197 12226
mp 644 26579 26668
row 26671 26418 16 26672
kc 1200 12229
intro 26671
row 26674 1153 26570 26675
kc 1197 12229
dne 26674
row 26677 1153 744 26678
kc 1200 12232
gen 26677
row 26680 1153 745 26681
kc 1197 12232
gen 26680
row 26683 1153 746 26684
kc 1200 12235
mp 746 26412 26683
row 26686 1153 1210 26687
kc 1197 12235
imp 751 1210
intro 26686
row 26689 1152 26690 26691
kc 1200 12238
cc 669 1152
cc 720 26694
row 26693 26695 720 1195
kc 1197 12238
cc 670 26695
cc 19455 26698
row 26697 26699 945 1195
kc 1200 12241
spec 944 1 26697
row 26701 26699 18583 26702
kc 1197 12241
spec 18582 28 26701
row 26704 26699 25086 26705
kc 1200 12244
row 26707 26699 1005 1195
kc 1197 12244
spec 1004 2 26707
row 26709 26699 19189 26710
kc 1200 12247
spec 19188 922 26709
row 26712 26699 25101 26713
kc 1197 12247
spec 25100 28 26712
row 26715 26699 25106 26716
kc 1200 12250
row 26718 26699 954 1195
kc 1197 12250
spec 953 1 26718
row 26720 26699 19219 26721
kc 1200 12253
spec 19218 7 26720
row 26723 26699 19218 26724
kc 1197 12253
row 26726 26699 1019 1195
kc 1200 12257
spec 1018 7 26726
row 26728 26699 1018 26729
kc 1197 12257
mp 1018 26723 26728
row 26731 26699 825 26732
kc 1200 12260
mp 825 26715 26731
row 26734 26699 25105 26735
kc 1197 12260
cc 25129 26699
row 26737 26738 669 1195
kc 1200 12265
cc 556 26738
cc 666 26741
row 26740 26742 25129 1195
kc 1197 12265
row 26744 26742 556 1195
kc 1200 12291
mp 556 26740 26744
row 26746 26742 16 26747
kc 1197 12291
intro 26746
row 26749 26741 667 26750
kc 1200 12294
intro 26749
row 26752 26738 668 26753
kc 1197 12294
mp 668 26737 26752
row 26755 26738 16 26756
kc 1200 12298
intro 26755
row 26758 26699 25151 26759
kc 1197 12298
dne 26758
row 26761 26699 556 26762
kc 1200 12300
mp 556 26734 26761
row 26764 26699 675 26765
kc 1197 12300
mp 675 26704 26764
row 26767 26699 25085 26768
kc 1200 12303
row 26770 26699 670 1195
kc 1197 12303
row 26772 26699 25166 25168
kc 1200 12306
subst 363 28 1 26770 26772
row 26774 26699 25084 26775
kc 1197 12306
mp 25084 26767 26774
row 26777 26699 16 26778
kc 1200 12309
imp 19455 16
intro 26777
row 26780 26698 26781 26782
kc 1197 12309
dne 26780
row 26784 26698 362 26785
kc 1200 12312
intro 26784
row 26787 26695 705 26788
kc 1197 12312
mp 705 26693 26787
row 26790 26695 719 26791
kc 1200 12316
cc 675 26695
cc 716 26794
row 26793 26795 716 1195
kc 1197 12316
spec 715 7 26793
row 26797 26795 735 26798
kc 1200 12319
row 26800 26795 669 1195
kc 1197 12319
mp 669 26797 26800
row 26802 26795 16 26803
kc 1200 12321
intro 26802
row 26805 26794 717 26806
kc 1197 12321
intro 26805
row 26808 26695 718 26809
kc 1200 12345
mp 718 26790 26808
row 26811 26695 16 26812
kc 1197 12345
intro 26811
row 26814 26694 721 26815
kc 1200 12368
intro 26814
row 26817 1152 747 26818
kc 1197 12368
gen 26817
row 26820 1152 748 26821
kc 1200 12371
gen 26820
row 26823 1152 749 26824
kc 1197 12371
gen 26823
row 26826 1152 750 26827
kc 1200 12384
gen 26826
row 26829 1152 751 26830
kc 1197 12384
mp 751 26689 26829
row 26832 1152 1210 26833
kc 1200 12386
imp 757 1210
intro 26832
row 26835 1151 26836 26837
kc 1197 12386
imp 754 16
cc 652 1151
cc 26840 26841
row 26839 26842 928 1195
kc 1200 12394
spec 927 7 26839
row 26844 26842 927 26845
kc 1197 12394
row 26847 26842 652 1195
kc 1200 12417
mp 652 26844 26847
row 26849 26842 926 26850
kc 1197 12417
imp 25330 16
all 26853
imp 26854 16
imp 26855 16
cc 368 1151
cc 26856 26857
cc 923 26858
row 26852 26859 26856 1195
kc 1200 12448
row 26861 26859 923 1195
kc 1197 12448
row 26863 26859 20790 20792
kc 1200 12467
= 922 8
subst 204 8 922 26861 26863
row 26865 26859 26866 26867
kc 1197 12467
* 356 8
+ 26870 7
= 26871 133
imp 26872 16
imp 762 26873
imp 26874 16
imp 26875 16
all 26876
imp 26877 16
imp 26878 16
all 26879
imp 26880 16
imp 26881 16
cc 26882 26859
row 26869 26883 776 1195
kc 1200 12469
spec 775 7 26869
row 26885 26883 775 26886
kc 1197 12469
= 21 356
imp 26889 16
all 26890
imp 26891 16
* 356 7
+ 26893 8
= 26894 133
imp 26895 16
all 26896
imp 26897 16
imp 26898 16
imp 26892 26899
imp 26900 16
imp 26901 16
all 26902
imp 26903 16
spec 774 28 26885
row 26888 26883 26904 26905
kc 1200 12482
= 21 892
imp 26908 16
all 26909
imp 26910 16
* 758 8
+ 26912 7
= 26913 134
imp 26914 16
imp 26911 26915
imp 26916 16
imp 26917 16
all 26918
imp 26919 16
imp 26920 16
all 26921
imp 26922 16
imp 26923 16
= 28 20
imp 26481 16
all 26926
imp 26927 16
imp 26928 16
cc 675 1151
cc 26929 26930
cc 26925 26931
cc 26924 26932
cc 26901 26933
row 26907 26934 26924 1195
kc 1197 12482
cc 26901 26934
cc 26892 26937
cc 26898 26938
cc 26924 26939
row 26936 26940 26898 1195
kc 1200 12490
= 21 894
imp 26943 16
all 26944
imp 26945 16
+ 899 7
= 26947 263
imp 26948 16
imp 26946 26949
imp 26950 16
imp 26951 16
all 26952
imp 26953 16
imp 26954 16
all 26955
imp 26956 16
imp 26957 16
+ 763 28
= 26959 134
imp 26960 16
all 26961
imp 26962 16
= 357 758
imp 26964 16
all 26965
imp 26966 16
imp 26963 16
imp 26967 26968
imp 26969 16
= 137 356
imp 26080 16
all 26972
imp 26973 16
imp 26974 16
all 26975
imp 26976 16
imp 26977 16
cc 19478 1151
cc 26978 26979
cc 26971 26980
cc 26958 26981
cc 26970 26982
cc 26970 26983
cc 26967 26984
cc 26963 26985
cc 26958 26986
cc 26895 26987
row 26942 26988 26958 1195
kc 1197 12490
cc 26956 26988
row 26990 26991 26956 1195
kc 1200 12495
spec 26955 7 26990
row 26993 26991 26921 26994
kc 1197 12495
cc 26919 26991
row 26996 26997 26919 1195
kc 1200 12502
imp 26967 26896
imp 27000 16
imp 27001 16
spec 26918 8 26996
row 26999 26997 27002 27003
kc 1197 12502
cc 27000 26997
row 27005 27006 27000 1195
kc 1200 12506
row 27008 27006 26967 1195
kc 1197 12506
mp 26967 27005 27008
row 27010 27006 26896 27011
kc 1200 12508
row 27013 27006 26895 1195
kc 1197 12508
mp 26895 27010 27013
row 27015 27006 16 27016
kc 1200 12511
intro 27015
row 27018 26997 27001 27019
kc 1197 12511
mp 27001 26999 27018
row 27021 26997 16 27022
kc 1200 12514
intro 27021
row 27024 26991 26920 27025
kc 1197 12514
mp 26920 26993 27024
row 27027 26991 16 27028
kc 1200 12517
intro 27027
row 27030 26988 26957 27031
kc 1197 12517
mp 26957 26942 27030
row 27033 26988 16 27034
kc 1200 12520
intro 27033
row 27036 26987 26896 27037
kc 1197 12520
gen 27036
row 27039 26940 26897 27040
kc 1200 12524
mp 26897 26936 27039
row 27042 26940 16 27043
kc 1197 12524
imp 26924 16
intro 27042
row 27045 26939 27046 27047
kc 1200 12527
dne 27045
row 27049 26939 26923 27050
kc 1197 12527
imp 26898 26923
intro 27049
row 27052 26938 27053 27054
kc 1200 12529
cc 26899 26938
row 27056 27057 26901 1195
kc 1197 12529
cc 26892 27057
cc 26898 27060
row 27059 27061 26899 1195
kc 1200 12532
row 27063 27061 26898 1195
kc 1197 12532
mp 26898 27059 27063
row 27065 27061 16 27066
kc 1200 12535
intro 27065
row 27068 27060 26899 27069
kc 1197 12535
intro 27068
row 27071 27057 26900 27072
kc 1200 12538
mp 26900 27056 27071
row 27074 27057 16 27075
kc 1197 12538
imp 26899 16
intro 27074
row 27077 26938 27078 27079
kc 1200 12540
dne 27077
row 27081 26938 26898 27082
kc 1197 12540
mp 26898 27052 27081
row 27084 26938 26923 27085
kc 1200 12553
imp 26892 26923
intro 27084
row 27087 26937 27088 27089
kc 1197 12553
imp 26892 16
cc 27092 26937
row 27091 27093 26901 1195
kc 1200 12575
cc 26892 27093
cc 26898 27096
row 27095 27097 27092 1195
kc 1197 12575
row 27099 27097 26892 1195
kc 1200 12587
mp 26892 27095 27099
row 27101 27097 16 27102
kc 1197 12587
intro 27101
row 27104 27096 26899 27105
kc 1200 12589
intro 27104
row 27107 27093 26900 27108
kc 1197 12589
mp 26900 27091 27107
row 27110 27093 16 27111
kc 1200 12592
imp 27092 16
intro 27110
row 27113 26937 27114 27115
kc 1197 12592
dne 27113
row 27117 26937 26892 27118
kc 1200 12600
mp 26892 27087 27117
row 27120 26937 26923 27121
kc 1197 12600
imp 26901 26923
intro 27120
row 27123 26934 27124 27125
kc 1200 12609
row 27127 26934 26901 1195
kc 1197 12609
mp 26901 27123 27127
row 27129 26934 26923 27130
kc 1200 12616
mp 26923 26907 27129
row 27132 26934 16 27133
kc 1197 12616
intro 27132
row 27135 26933 26902 27136
kc 1200 12620
gen 27135
row 27138 26883 26903 27139
kc 1197 12620
mp 26903 26888 27138
row 27141 26883 16 27142
kc 1200 12622
imp 26882 16
intro 27141
row 27144 26859 27145 27146
kc 1197 12622
dne 27144
row 27148 26859 26881 27149
kc 1200 12625
imp 25312 16
all 27152
imp 27153 16
subst 27154 922 8 26865 27148
row 27151 26859 26855 27155
kc 1197 12625
mp 26855 26852 27151
row 27157 26859 16 27158
kc 1200 12628
intro 27157
row 27160 26858 924 27161
kc 1197 12628
gen 27160
row 27163 26842 925 27164
kc 1200 12631
mp 925 26849 27163
row 27166 26842 16 27167
kc 1197 12631
imp 26840 16
intro 27166
row 27169 26841 27170 27171
kc 1200 12634
dne 27169
row 27173 26841 754 27174
kc 1197 12634
intro 27173
row 27176 1151 755 27177
kc 1200 12638
gen 27176
row 27179 1151 756 27180
kc 1197 12638
gen 27179
row 27182 1151 757 27183
kc 1200 12641
mp 757 26835 27182
row 27185 1151 1210 27186
kc 1197 12641
imp 776 1210
intro 27185
row 27188 1150 27189 27190
kc 1200 12644
= 26894 1
imp 27193 16
all 27194
imp 27195 16
imp 27196 16
imp 26892 27197
imp 27198 16
imp 27199 16
all 27200
imp 27201 16
= 764 356
imp 27203 16
all 27204
imp 27205 16
imp 27206 16
imp 762 27207
imp 27208 16
imp 27209 16
all 27210
imp 27211 16
imp 774 27212
all 27213
imp 27214 775
imp 27202 27215
ind 774
row 27192 1150 27216 27217
kc 1197 12644
cc 27201 1150
row 27219 27220 27201 1195
kc 1200 12649
+ 1053 1
= 27223 1
imp 27224 16
all 27225
imp 27226 16
imp 27227 16
imp 825 27228
imp 27229 16
imp 27230 16
spec 27200 1 27219
row 27222 27220 27231 27232
kc 1197 12649
cc 27229 27220
row 27234 27235 27229 1195
kc 1200 12653
row 27237 27235 826 1195
kc 1197 12653
spec 825 7 27237
row 27239 27235 825 27240
kc 1200 12656
mp 825 27234 27239
row 27242 27235 27228 27243
kc 1197 12656
cc 27226 27235
row 27245 27246 27226 1195
kc 1200 12659
* 922 1
+ 27249 1
= 27250 1
imp 27251 16
spec 27225 1 27245
row 27248 27246 27252 27253
kc 1197 12659
= 27249 1
mul0 922
law 27257
row 27255 27246 27256 27258
kc 1200 12662
= 27250 27249
add0 27249
law 27262
row 27260 27246 27261 27263
kc 1197 12662
* 20 1
+ 27266 1
= 27267 7
subst 27268 27249 1 27255 27260
row 27265 27246 27251 27269
kc 1200 12665
mp 27251 27248 27265
row 27271 27246 16 27272
kc 1197 12665
intro 27271
row 27274 27235 27227 27275
kc 1200 12668
mp 27227 27242 27274
row 27277 27235 16 27278
kc 1197 12668
intro 27277
row 27280 27220 27230 27281
kc 1200 12671
mp 27230 27222 27280
row 27283 27220 16 27284
kc 1197 12671
intro 27283
row 27286 1150 27202 27287
kc 1200 12674
mp 27202 27192 27286
row 27289 1150 27215 27290
kc 1197 12674
imp 27212 16
cc 774 1150
cc 27293 27294
row 27292 27295 774 1195
kc 1200 12677
+ 902 8
= 27298 758
imp 27299 16
all 27300
imp 27301 16
imp 27302 16
imp 26911 27303
imp 27304 16
imp 27305 16
all 27306
imp 27307 16
imp 27308 16
= 27298 137
imp 27310 16
all 27311
imp 27312 16
imp 27313 16
imp 26911 27314
imp 27315 16
imp 27316 16
all 27317
imp 27318 16
cc 27319 1150
cc 27309 27320
cc 771 27321
row 27297 27322 27309 1195
kc 1197 12677
cc 762 27322
cc 27309 27325
cc 769 27326
row 27324 27327 771 1195
kc 1200 12680
cc 762 27327
cc 768 27330
row 27329 27331 769 1195
kc 1197 12680
row 27333 27331 768 1195
kc 1200 12683
mp 768 27329 27333
row 27335 27331 16 27336
kc 1197 12683
intro 27335
row 27338 27330 769 27339
kc 1200 12687
intro 27338
row 27341 27327 770 27342
kc 1197 12687
mp 770 27324 27341
row 27344 27327 16 27345
kc 1200 12690
imp 769 16
intro 27344
row 27347 27326 27348 27349
kc 1197 12690
dne 27347
row 27351 27326 768 27352
kc 1200 12694
* 894 7
+ 27355 8
= 27356 892
imp 27357 16
all 27358
imp 27359 16
imp 27360 16
imp 26946 27361
imp 27362 16
imp 27363 16
all 27364
imp 27365 16
imp 27366 16
= 357 892
imp 27368 16
all 27369
imp 27370 16
= 903 137
imp 27372 16
all 27373
imp 27374 16
imp 27375 16
imp 27371 27376
imp 27377 16
= 27356 133
imp 27379 16
all 27380
imp 27381 16
imp 27382 16
imp 26946 27383
imp 27384 16
imp 27385 16
all 27386
imp 27387 16
cc 27388 1150
cc 27367 27389
cc 27378 27390
cc 27371 27391
cc 27367 27392
cc 765 27393
row 27354 27394 27367 1195
kc 1197 12694
= 20 758
imp 27397 16
cc 27367 27394
cc 27398 27399
row 27396 27400 27367 1195
kc 1200 12696
cc 27365 27400
row 27402 27403 27365 1195
kc 1197 12696
s 356
+ 27406 7
= 27407 892
imp 27408 16
all 27409
imp 27410 16
+ 902 356
= 27412 758
imp 27413 16
all 27414
imp 27415 16
imp 27416 16
imp 27411 27417
imp 27418 16
imp 27419 16
spec 27364 20 27402
row 27405 27403 27420 27421
kc 1200 12699
cc 27418 27403
row 27423 27424 27418 1195
kc 1197 12699
row 27426 27424 937 1195
kc 1200 12702
= 356 7
imp 27429 16
s 758
+ 27431 7
= 27432 8
imp 27433 16
all 27434
imp 27435 16
imp 27430 27436
imp 22441 27437
all 27438
spec 936 20 27426
row 27428 27424 27439 27440
kc 1197 12702
imp 27398 27411
imp 27371 27443
spec 27438 758 27428
row 27442 27424 27444 27445
kc 1200 12705
row 27447 27424 27371 1195
kc 1197 12705
mp 27371 27442 27447
row 27449 27424 27443 27450
kc 1200 12708
row 27452 27424 27398 1195
kc 1197 12708
mp 27398 27449 27452
row 27454 27424 27411 27455
kc 1200 12712
mp 27411 27423 27454
row 27457 27424 27417 27458
kc 1197 12712
cc 27415 27424
row 27460 27461 27415 1195
kc 1200 12715
+ 763 20
= 27464 356
imp 27465 16
spec 27414 7 27460
row 27463 27461 27466 27467
kc 1197 12715
row 27469 27461 765 1195
kc 1200 12717
s 764
= 27472 27472
refl 27472
law 27474
row 27471 27461 27473 27475
kc 1197 12717
= 27472 356
+ 899 28
s 27479
= 27480 922
subst 27481 764 28 27469 27471
row 27477 27461 27478 27482
kc 1200 12722
= 27464 27472
addS 763 8
law 27486
row 27484 27461 27485 27487
kc 1197 12722
+ 899 356
= 27490 7
subst 27491 27472 356 27477 27484
row 27489 27461 27465 27492
kc 1200 12726
mp 27465 27463 27489
row 27494 27461 16 27495
kc 1197 12726
intro 27494
row 27497 27424 27416 27498
kc 1200 12728
mp 27416 27457 27497
row 27500 27424 16 27501
kc 1197 12728
intro 27500
row 27503 27403 27419 27504
kc 1200 12731
mp 27419 27405 27503
row 27506 27403 16 27507
kc 1197 12731
intro 27506
row 27509 27400 27366 27510
kc 1200 12734
mp 27366 27396 27509
row 27512 27400 16 27513
kc 1197 12734
imp 27398 16
intro 27512
row 27515 27399 27516 27517
kc 1200 12747
cc 27397 27399
row 27519 27520 27367 1195
kc 1197 12747
cc 27365 27520
row 27522 27523 27365 1195
kc 1200 12752
+ 902 1
= 27526 758
imp 27527 16
all 27528
imp 27529 16
imp 27530 16
imp 19196 27531
imp 27532 16
imp 27533 16
spec 27364 1 27522
row 27525 27523 27534 27535
kc 1197 12752
cc 27532 27523
row 27537 27538 27532 1195
kc 1200 12754
row 27540 27538 826 1195
kc 1197 12754
spec 825 137 27540
row 27542 27538 19196 27543
kc 1200 12761
mp 19196 27537 27542
row 27545 27538 27531 27546
kc 1197 12761
cc 27529 27538
row 27548 27549 27529 1195
kc 1200 12767
* 758 922
+ 27552 1
= 27553 356
imp 27554 16
spec 27528 922 27548
row 27551 27549 27555 27556
kc 1197 12767
row 27558 27549 765 1195
kc 1200 12770
row 27560 27549 27473 27475
kc 1197 12770
subst 27481 764 28 27558 27560
row 27562 27549 27478 27563
kc 1200 12774
row 27565 27549 27485 27487
kc 1197 12774
subst 27491 27472 356 27562 27565
row 27567 27549 27465 27568
kc 1200 12777
row 27570 27549 27397 1195
kc 1197 12777
= 20 20
refl 20
law 27574
row 27572 27549 27573 27575
kc 1200 12780
= 758 20
= 7 356
subst 27579 20 758 27570 27572
row 27577 27549 27578 27580
kc 1197 12780
= 758 758
refl 758
law 27584
row 27582 27549 27583 27585
kc 1200 12783
= 7 892
subst 27588 758 20 27577 27582
row 27587 27549 27397 27589
kc 1197 12783
+ 1053 20
= 27592 27592
refl 27592
law 27594
row 27591 27549 27593 27595
kc 1200 12787
+ 763 758
= 27598 27464
+ 1049 7
+ 1049 356
= 27600 27601
subst 27602 20 758 27587 27591
row 27597 27549 27599 27603
kc 1197 12787
= 27598 356
+ 899 892
= 27607 7
subst 27608 27464 356 27567 27597
row 27605 27549 27606 27609
kc 1200 12789
= 27552 27598
mulS 758 7
law 27613
row 27611 27549 27612 27614
kc 1197 12789
= 27553 27552
add0 27552
law 27618
row 27616 27549 27617 27619
kc 1200 12792
= 27553 27598
* 892 20
+ 27623 1
= 27624 7
subst 27625 27552 27598 27611 27616
row 27621 27549 27622 27626
kc 1197 12792
subst 27625 27598 356 27605 27621
row 27628 27549 27554 27629
kc 1200 12795
mp 27554 27551 27628
row 27631 27549 16 27632
kc 1197 12795
intro 27631
row 27634 27538 27530 27635
kc 1200 12798
mp 27530 27545 27634
row 27637 27538 16 27638
kc 1197 12798
intro 27637
row 27640 27523 27533 27641
kc 1200 12801
mp 27533 27525 27640
row 27643 27523 16 27644
kc 1197 12801
intro 27643
row 27646 27520 27366 27647
kc 1200 12805
mp 27366 27519 27646
row 27649 27520 16 27650
kc 1197 12805
intro 27649
row 27652 27399 27398 27653
kc 1200 12808
mp 27398 27515 27652
row 27655 27399 16 27656
kc 1197 12808
imp 27367 16
intro 27655
row 27658 27394 27659 27660
kc 1200 12810
dne 27658
row 27662 27394 27366 27663
kc 1197 12810
mp 27366 27354 27662
row 27665 27394 16 27666
kc 1200 12813
intro 27665
row 27668 27393 766 27669
kc 1197 12813
gen 27668
row 27671 27326 767 27672
kc 1200 12816
mp 767 27351 27671
row 27674 27326 16 27675
kc 1197 12816
imp 27309 16
intro 27674
row 27677 27325 27678 27679
kc 1200 12819
dne 27677
row 27681 27325 27308 27682
kc 1197 12819
imp 762 27308
intro 27681
row 27684 27322 27685 27686
kc 1200 12821
imp 762 16
cc 27689 27322
row 27688 27690 771 1195
kc 1197 12821
cc 762 27690
cc 768 27693
row 27692 27694 27689 1195
kc 1200 12824
row 27696 27694 762 1195
kc 1197 12824
mp 762 27692 27696
row 27698 27694 16 27699
kc 1200 12827
intro 27698
row 27701 27693 769 27702
kc 1197 12827
intro 27701
row 27704 27690 770 27705
kc 1200 12830
mp 770 27688 27704
row 27707 27690 16 27708
kc 1197 12830
imp 27689 16
intro 27707
row 27710 27322 27711 27712
kc 1200 12833
dne 27710
row 27714 27322 762 27715
kc 1197 12833
mp 762 27684 27714
row 27717 27322 27308 27718
kc 1200 12837
mp 27308 27297 27717
row 27720 27322 16 27721
kc 1197 12837
intro 27720
row 27723 27321 772 27724
kc 1200 12839
gen 27723
row 27726 27295 773 27727
kc 1197 12839
mp 773 27292 27726
row 27729 27295 16 27730
kc 1200 12842
imp 27293 16
intro 27729
row 27732 27294 27733 27734
kc 1197 12842
dne 27732
row 27736 27294 27212 27737
kc 1200 12845
intro 27736
row 27739 1150 27213 27740
kc 1197 12845
gen 27739
row 27742 1150 27214 27743
kc 1200 12848
mp 27214 27289 27742
row 27745 1150 775 27746
kc 1197 12848
gen 27745
row 27748 1150 776 27749
kc 1200 12851
mp 776 27188 27748
row 27751 1150 1210 27752
kc 1197 12851
imp 789 1210
intro 27751
row 27754 1149 27755 27756
kc 1200 12854
imp 785 16
cc 548 1149
cc 27759 27760
row 27758 27761 548 1195
kc 1197 12854
= 516 22531
imp 27764 16
all 27765
imp 27766 16
imp 27767 16
all 27768
imp 27769 16
imp 27770 16
cc 146 1149
cc 27771 27772
cc 545 27773
row 27763 27774 27771 1195
kc 1200 12857
cc 27771 27774
row 27776 27777 545 1195
kc 1197 12857
= 13206 20102
imp 27780 16
all 27781
imp 27782 16
imp 27783 16
all 27784
imp 27785 16
imp 27786 16
+ 133 16809
= 27788 139
imp 27789 16
all 27790
imp 27791 16
cc 274 1149
cc 27787 27793
cc 27792 27794
cc 27787 27795
cc 542 27796
row 27779 27797 27787 1195
kc 1200 12860
cc 27785 27797
row 27799 27800 27785 1195
kc 1197 12860
spec 27784 7 27799
row 27802 27800 27768 27803
kc 1200 12863
cc 27766 27800
row 27805 27806 27766 1195
kc 1197 12863
= 541 539
imp 27809 16
spec 27765 8 27805
row 27808 27806 27810 27811
kc 1200 12865
row 27813 27806 542 1195
kc 1197 12865
= 539 539
refl 539
law 27817
row 27815 27806 27816 27818
kc 1200 12868
= 7 27788
subst 27821 539 541 27813 27815
row 27820 27806 27809 27822
kc 1197 12868
mp 27809 27808 27820
row 27824 27806 16 27825
kc 1200 12871
intro 27824
row 27827 27800 27767 27828
kc 1197 12871
mp 27767 27802 27827
row 27830 27800 16 27831
kc 1200 12874
intro 27830
row 27833 27797 27786 27834
kc 1197 12874
mp 27786 27779 27833
row 27836 27797 16 27837
kc 1200 12877
intro 27836
row 27839 27796 543 27840
kc 1197 12877
gen 27839
row 27842 27777 544 27843
kc 1200 12880
mp 544 27776 27842
row 27845 27777 16 27846
kc 1197 12880
imp 27771 16
intro 27845
row 27848 27774 27849 27850
kc 1200 12883
dne 27848
row 27852 27774 27770 27853
kc 1197 12883
mp 27770 27763 27852
row 27855 27774 16 27856
kc 1200 12886
intro 27855
row 27858 27773 546 27859
kc 1197 12886
gen 27858
row 27861 27761 547 27862
kc 1200 12889
mp 547 27758 27861
row 27864 27761 16 27865
kc 1197 12889
imp 27759 16
intro 27864
row 27867 27760 27868 27869
kc 1200 12892
dne 27867
row 27871 27760 785 27872
kc 1197 12892
intro 27871
row 27874 1149 786 27875
kc 1200 12895
gen 27874
row 27877 1149 787 27878
kc 1197 12895
gen 27877
row 27880 1149 788 27881
kc 1200 12898
gen 27880
row 27883 1149 789 27884
kc 1197 12898
mp 789 27754 27883
row 27886 1149 1210 27887
kc 1200 12901
imp 792 1210
intro 27886
row 27889 1148 27890 27891
kc 1197 12901
imp 612 16
cc 620 1148
cc 27894 27895
row 27893 27896 620 1195
kc 1200 12904
imp 800 16
cc 23510 1148
cc 27899 27900
cc 617 27901
row 27898 27902 27899 1195
kc 1197 12904
cc 27899 27902
row 27904 27905 617 1195
kc 1200 12908
= 540 137
imp 27908 16
all 27909
imp 27910 16
imp 27911 16
+ 137 286
= 27913 19320
imp 27914 16
all 27915
imp 27916 16
= 136 19705
imp 27918 16
all 27919
imp 27920 16
imp 27921 16
all 27922
imp 27923 16
cc 27924 1148
cc 27912 27925
cc 27917 27926
cc 27912 27927
cc 614 27928
row 27907 27929 27912 1195
kc 1197 12908
row 27931 27929 805 1195
kc 1200 12913
= 266 112
imp 27934 16
all 27935
imp 27936 16
= 266 28
imp 27938 16
all 27939
imp 27940 16
imp 27937 27941
imp 23014 27942
all 27943
all 27944
spec 804 137 27931
row 27933 27929 27945 27946
kc 1197 12913
= 138 13042
imp 27949 16
all 27950
imp 27951 16
= 138 133
imp 27953 16
all 27954
imp 27955 16
imp 27952 27956
imp 22978 27957
all 27958
spec 27944 28 27933
row 27948 27929 27959 27960
kc 1200 12929
= 540 286
imp 27963 16
all 27964
imp 27965 16
= 540 27913
imp 27967 16
all 27968
imp 27969 16
imp 27970 27911
imp 27966 27971
spec 27958 503 27948
row 27962 27929 27972 27973
kc 1197 12929
cc 27965 27929
row 27975 27976 27965 1195
kc 1200 12932
= 503 503
imp 27979 16
spec 27964 8 27975
row 27978 27976 27980 27981
kc 1197 12932
refl 503
law 27984
row 27983 27976 27979 27985
kc 1200 12968
mp 27979 27978 27983
row 27987 27976 16 27988
kc 1197 12968
intro 27987
row 27990 27929 27966 27991
kc 1200 12971
mp 27966 27962 27990
row 27993 27929 27971 27994
kc 1197 12971
cc 27969 27929
row 27996 27997 27969 1195
kc 1200 12980
= 505 504
imp 28000 16
spec 27968 7 27996
row 27999 27997 28001 28002
kc 1197 12980
row 28004 27997 614 1195
kc 1200 12983
= 504 504
refl 504
law 28008
row 28006 27997 28007 28009
kc 1197 12983
= 613 504
= 7 27913
subst 28013 504 613 28004 28006
row 28011 27997 28012 28014
kc 1200 12986
row 28016 27997 1103 1195
kc 1197 12986
+ 1 15515
= 28019 15515
spec 1102 15515 28016
row 28018 27997 28020 28021
kc 1200 12988
row 28023 27997 1052 1195
kc 1197 12988
spec 1051 137 28023
row 28025 27997 17864 28026
kc 1200 12996
spec 17863 7 28025
row 28028 27997 15516 28029
kc 1197 12996
= 613 613
refl 613
law 28033
row 28031 27997 28032 28034
kc 1200 13006
= 613 28019
+ 1 538
= 28038 1014
subst 28039 505 15515 28028 28031
row 28036 27997 28037 28040
kc 1197 13006
= 613 15515
= 28038 7
subst 28044 28019 15515 28018 28036
row 28042 27997 28043 28045
kc 1200 13013
row 28047 27997 28032 28034
kc 1197 13013
= 15515 613
= 7 28038
subst 28051 613 15515 28042 28047
row 28049 27997 28050 28052
kc 1200 13015
row 28054 27997 1052 1195
kc 1197 13015
spec 1051 137 28054
row 28056 27997 17864 28057
kc 1200 13021
spec 17863 7 28056
row 28059 27997 15516 28060
kc 1197 13021
= 505 613
= 538 7
subst 28064 15515 613 28049 28059
row 28062 27997 28063 28065
kc 1200 13026
subst 28064 613 504 28011 28062
row 28067 27997 28000 28068
kc 1197 13026
mp 28000 27999 28067
row 28070 27997 16 28071
kc 1200 13032
intro 28070
row 28073 27929 27970 28074
kc 1197 13032
mp 27970 27993 28073
row 28076 27929 27911 28077
kc 1200 13039
mp 27911 27907 28076
row 28079 27929 16 28080
kc 1197 13039
intro 28079
row 28082 27928 615 28083
kc 1200 13041
gen 28082
row 28085 27905 616 28086
kc 1197 13041
mp 616 27904 28085
row 28088 27905 16 28089
kc 1200 13049
imp 27899 16
intro 28088
row 28091 27902 28092 28093
kc 1197 13049
dne 28091
row 28095 27902 800 28096
kc 1200 13057
mp 800 27898 28095
row 28098 27902 16 28099
kc 1197 13057
intro 28098
row 28101 27901 618 28102
kc 1200 13062
gen 28101
row 28104 27896 619 28105
kc 1197 13062
mp 619 27893 28104
row 28107 27896 16 28108
kc 1200 13068
imp 27894 16
intro 28107
row 28110 27895 28111 28112
kc 1197 13068
dne 28110
row 28114 27895 612 28115
kc 1200 13072
intro 28114
row 28117 1148 790 28118
kc 1197 13072
gen 28117
row 28120 1148 791 28121
kc 1200 13074
gen 28120
row 28123 1148 792 28124
kc 1197 13074
mp 792 27889 28123
row 28126 1148 1210 28127
kc 1200 13080
imp 805 1210
intro 28126
row 28129 1147 28130 28131
kc 1197 13080
cc 600 1147
cc 796 28134
row 28133 28135 810 1195
kc 1200 13084
= 138 28
imp 28138 16
all 28139
imp 28140 16
= 138 112
imp 28142 16
all 28143
imp 28144 16
imp 28145 22978
imp 28141 28146
all 28147
all 28148
spec 809 28 28133
row 28137 28135 28149 28150
kc 1197 13084
= 540 28
imp 28153 16
all 28154
imp 28155 16
= 540 112
imp 28157 16
all 28158
imp 28159 16
imp 28160 19773
imp 28156 28161
all 28162
spec 28148 7 28137
row 28152 28135 28163 28164
kc 1200 13089
= 505 22576
imp 28167 16
all 28168
imp 28169 16
imp 28170 800
imp 600 28171
spec 28162 8 28152
row 28166 28135 28172 28173
kc 1197 13089
row 28175 28135 600 1195
kc 1200 13095
mp 600 28166 28175
row 28177 28135 28171 28178
kc 1197 13095
row 28180 28135 1097 1195
kc 1200 13097
spec 1096 8 28180
row 28182 28135 10889 28183
kc 1197 13097
spec 10888 7 28182
row 28185 28135 1095 28186
kc 1200 13100
row 28188 28135 796 1195
kc 1197 13100
subst 19773 811 1067 28185 28188
row 28190 28135 28170 28191
kc 1200 13104
mp 28170 28177 28190
row 28193 28135 800 28194
kc 1197 13104
intro 28193
row 28196 28134 801 28197
kc 1200 13109
intro 28196
row 28199 1147 802 28200
kc 1197 13109
gen 28199
row 28202 1147 803 28203
kc 1200 13116
gen 28202
row 28205 1147 804 28206
kc 1197 13116
gen 28205
row 28208 1147 805 28209
kc 1200 13121
mp 805 28129 28208
row 28211 1147 1210 28212
kc 1197 13121
imp 810 1210
intro 28211
row 28214 1146 28215 28216
kc 1200 13125
imp 600 16
cc 800 1146
cc 796 28220
cc 28219 28221
row 28218 28222 800 1195
kc 1197 13125
imp 28156 16
= 540 149
imp 28226 16
all 28227
imp 28228 16
cc 27911 1146
cc 28229 28230
cc 28225 28231
cc 797 28232
row 28224 28233 28225 1195
kc 1200 13127
cc 28225 28233
row 28235 28236 28229 1195
kc 1197 13127
= 138 137
imp 28239 16
all 28240
imp 28241 16
imp 28242 16
= 538 137
= 138 12418
imp 28245 16
all 28246
imp 28247 16
cc 27956 1146
cc 28248 28249
cc 28243 28250
cc 28244 28251
cc 28243 28252
cc 28226 28253
row 28238 28254 28243 1195
kc 1200 13132
cc 28243 28254
cc 918 28257
row 28256 28258 28243 1195
kc 1197 13132
+ 12418 7
= 28261 133
imp 28262 16
all 28263
imp 28264 16
cc 28265 28258
cc 670 28266
row 28260 28267 670 1195
kc 1200 13134
row 28269 28267 25166 25168
kc 1197 13134
subst 363 28 1 28260 28269
row 28271 28267 25084 28272
kc 1200 13137
row 28274 28267 1030 1195
kc 1197 13137
= 138 1
imp 28277 16
all 28278
imp 28279 16
spec 1029 133 28274
row 28276 28267 28280 28281
kc 1200 13140
subst 23014 1 28 28271 28276
row 28283 28267 28242 28284
kc 1197 13140
imp 670 28242
intro 28283
row 28286 28266 28287 28288
kc 1200 13146
row 28290 28266 817 1195
kc 1197 13146
= 961 1
imp 28293 16
all 28294
imp 28295 16
imp 28296 670
spec 816 28 28290
row 28292 28266 28297 28298
kc 1200 13152
row 28300 28266 969 1195
kc 1197 13152
+ 22926 7
= 28303 112
imp 28304 16
all 28305
imp 28306 16
imp 28307 24408
all 28308
all 28309
spec 968 28 28300
row 28302 28266 28310 28311
kc 1200 13154
+ 1 8
= 13043 28314
imp 28315 16
all 28316
imp 28317 16
= 970 1
imp 28319 16
all 28320
imp 28321 16
imp 28318 28322
all 28323
spec 28309 1 28302
row 28313 28266 28324 28325
kc 1197 13154
+ 1 133
= 13051 28328
imp 28329 16
all 28330
imp 28331 16
imp 28332 28296
spec 28323 137 28313
row 28327 28266 28333 28334
kc 1200 13164
row 28336 28266 1005 1195
kc 1197 13164
spec 1004 578 28336
row 28338 28266 22864 28339
kc 1200 13172
= 22869 12395
imp 28342 16
all 28343
imp 28344 16
+ 12395 7
= 28346 8
imp 28347 16
all 28348
imp 28349 16
imp 28350 22881
imp 28345 28351
all 28352
spec 22863 149 28338
row 28341 28266 28353 28354
kc 1197 13172
= 13051 12418
imp 28357 16
all 28358
imp 28359 16
= 28261 28328
imp 28361 16
all 28362
imp 28363 16
imp 28364 28332
imp 28360 28365
+ 1 137
spec 28352 28367 28341
row 28356 28266 28366 28368
kc 1200 13177
row 28370 28266 1008 1195
kc 1197 13177
= 13050 7
imp 28373 22881
all 28374
spec 1007 578 28370
row 28372 28266 28375 28376
kc 1200 13183
= 578 149
imp 28379 28360
spec 28374 149 28372
row 28378 28266 28380 28381
kc 1197 13183
row 28383 28266 1097 1195
kc 1200 13185
spec 1096 137 28383
row 28385 28266 13018 28386
kc 1197 13185
spec 13017 28 28385
row 28388 28266 13101 28389
kc 1200 13188
= 149 149
refl 149
law 28393
row 28391 28266 28392 28394
kc 1197 13188
= 7 12418
subst 28397 149 578 28388 28391
row 28396 28266 28379 28398
kc 1200 13191
mp 28379 28378 28396
row 28400 28266 28360 28401
kc 1197 13191
mp 28360 28356 28400
row 28403 28266 28365 28404
kc 1200 13193
row 28406 28266 1005 1195
kc 1197 13193
+ 263 134
+ 28409 7
= 28410 28
imp 28411 16
all 28412
imp 28413 16
= 28410 8
imp 28415 16
all 28416
imp 28417 16
imp 572 28418
imp 28414 28419
all 28420
all 28421
spec 1004 149 28406
row 28408 28266 28422 28423
kc 1200 13196
= 28346 134
imp 28426 16
all 28427
imp 28428 16
imp 22945 28350
imp 28429 28430
all 28431
spec 28421 137 28408
row 28425 28266 28432 28433
kc 1197 13196
= 970 28328
imp 28436 16
all 28437
imp 28438 16
imp 28439 28364
imp 28265 28440
spec 28431 28367 28425
row 28435 28266 28441 28442
kc 1200 13199
row 28444 28266 28265 1195
kc 1197 13199
mp 28265 28435 28444
row 28446 28266 28440 28447
kc 1200 13204
row 28449 28266 1008 1195
kc 1197 13204
imp 20580 22945
all 28452
spec 1007 137 28449
row 28451 28266 28453 28454
kc 1200 13210
= 137 28367
imp 28457 28439
spec 28452 28367 28451
row 28456 28266 28458 28459
kc 1197 13210
row 28461 28266 1103 1195
kc 1200 13215
= 28367 137
spec 1102 137 28461
row 28463 28266 28464 28465
kc 1197 13215
= 28367 28367
refl 28367
law 28469
row 28467 28266 28468 28470
kc 1200 13221
= 7 28328
subst 28473 28367 137 28463 28467
row 28472 28266 28457 28474
kc 1197 13221
mp 28457 28456 28472
row 28476 28266 28439 28477
kc 1200 13228
mp 28439 28446 28476
row 28479 28266 28364 28480
kc 1197 13228
mp 28364 28403 28479
row 28482 28266 28332 28483
kc 1200 13233
mp 28332 28327 28482
row 28485 28266 28296 28486
kc 1197 13233
mp 28296 28292 28485
row 28488 28266 670 28489
kc 1200 13237
mp 670 28286 28488
row 28491 28266 28242 28492
kc 1197 13237
imp 28265 28242
intro 28491
row 28494 28258 28495 28496
kc 1200 13239
row 28498 28258 1005 1195
kc 1197 13239
spec 1004 149 28498
row 28500 28258 28422 28501
kc 1200 13245
= 28346 12947
imp 28504 16
all 28505
imp 28506 16
+ 12947 7
= 28508 8
imp 28509 16
all 28510
imp 28511 16
imp 28512 28350
imp 28507 28513
all 28514
spec 28421 540 28500
row 28503 28258 28515 28516
kc 1197 13245
= 28261 135
imp 28519 16
all 28520
imp 28521 16
= 26076 133
imp 28523 16
all 28524
imp 28525 16
imp 28526 28265
imp 28522 28527
spec 28514 137 28503
row 28518 28258 28528 28529
kc 1200 13251
row 28531 28258 1008 1195
kc 1197 13251
= 12418 7
imp 28534 28350
all 28535
spec 1007 149 28531
row 28533 28258 28536 28537
kc 1200 13256
= 149 540
imp 28540 28522
spec 28535 540 28533
row 28539 28258 28541 28542
kc 1197 13256
row 28544 28258 28226 1195
kc 1200 13258
= 540 540
refl 540
law 28548
row 28546 28258 28547 28549
kc 1197 13258
= 7 135
subst 28552 540 149 28544 28546
row 28551 28258 28540 28553
kc 1200 13265
mp 28540 28539 28551
row 28555 28258 28522 28556
kc 1197 13265
mp 28522 28518 28555
row 28558 28258 28527 28559
kc 1200 13269
row 28561 28258 1005 1195
kc 1197 13269
+ 13598 7
= 28564 28
imp 28565 16
all 28566
imp 28567 16
= 28564 8
imp 28569 16
all 28570
imp 28571 16
imp 572 28572
imp 28568 28573
all 28574
all 28575
spec 1004 540 28561
row 28563 28258 28576 28577
kc 1200 13276
= 28508 16306
imp 28580 16
all 28581
imp 28582 16
+ 16306 7
= 28584 8
imp 28585 16
all 28586
imp 28587 16
imp 28588 28512
imp 28583 28589
all 28590
spec 28575 538 28563
row 28579 28258 28591 28592
kc 1197 13276
= 26076 16809
imp 28595 16
all 28596
imp 28597 16
= 24671 133
imp 28599 16
all 28600
imp 28601 16
imp 28602 28526
imp 28598 28603
spec 28590 137 28579
row 28594 28258 28604 28605
kc 1200 13285
row 28607 28258 985 1195
kc 1197 13285
= 22114 137
imp 28610 16
all 28611
imp 28612 16
+ 21211 7
= 28614 503
imp 28615 16
all 28616
imp 28617 16
imp 572 28618
imp 28613 28619
all 28620
all 28621
all 28622
spec 984 133 28607
row 28609 28258 28623 28624
kc 1200 13287
= 21957 12934
imp 28627 16
all 28628
imp 28629 16
+ 16792 7
= 28631 12935
imp 28632 16
all 28633
imp 28634 16
imp 572 28635
imp 28630 28636
all 28637
all 28638
spec 28622 133 28609
row 28626 28258 28639 28640
kc 1197 13287
= 21310 263
imp 28643 16
all 28644
imp 28645 16
= 28508 264
imp 28647 16
all 28648
imp 28649 16
imp 572 28650
imp 28646 28651
all 28652
spec 28638 7 28626
row 28642 28258 28653 28654
kc 1200 13297
imp 908 28598
imp 22924 28657
spec 28652 8 28642
row 28656 28258 28658 28659
kc 1197 13297
row 28661 28258 1024 1195
kc 1200 13305
spec 1023 133 28661
row 28663 28258 22924 28664
kc 1197 13305
mp 22924 28656 28663
row 28666 28258 28657 28667
kc 1200 13311
row 28669 28258 940 1195
kc 1197 13311
imp 22736 22378
all 28672
spec 939 8 28669
row 28671 28258 28673 28674
kc 1200 13317
spec 28672 7 28671
row 28676 28258 938 28677
kc 1197 13317
row 28679 28258 918 1195
kc 1200 13319
mp 918 28676 28679
row 28681 28258 908 28682
kc 1197 13319
mp 908 28666 28681
row 28684 28258 28598 28685
kc 1200 13322
mp 28598 28594 28684
row 28687 28258 28603 28688
kc 1197 13322
row 28690 28258 1008 1195
kc 1200 13327
= 16809 7
imp 28693 28588
all 28694
spec 1007 538 28690
row 28692 28258 28695 28696
kc 1197 13327
imp 28244 28602
spec 28694 137 28692
row 28698 28258 28699 28700
kc 1200 13329
row 28702 28258 28244 1195
kc 1197 13329
mp 28244 28698 28702
row 28704 28258 28602 28705
kc 1200 13332
mp 28602 28687 28704
row 28707 28258 28526 28708
kc 1197 13332
mp 28526 28558 28707
row 28710 28258 28265 28711
kc 1200 13336
mp 28265 28494 28710
row 28713 28258 28242 28714
kc 1197 13336
mp 28242 28256 28713
row 28716 28258 16 28717
kc 1200 13341
intro 28716
row 28719 28257 22759 28720
kc 1197 13341
cc 572 28257
row 28722 28723 28243 1195
kc 1200 13346
cc 28243 28723
row 28725 28726 572 1195
kc 1197 13346
= 266 133
imp 28729 16
all 28730
imp 28731 16
imp 28732 16
= 135 12418
= 16809 133
= 266 12395
imp 28736 16
all 28737
imp 28738 16
= 266 134
imp 28740 16
all 28741
imp 28742 16
cc 28743 1146
cc 28739 28744
cc 28733 28745
cc 28735 28746
cc 28733 28747
cc 28734 28748
cc 28733 28749
cc 965 28750
cc 28733 28751
cc 569 28752
row 28728 28753 28733 1195
kc 1200 13351
cc 28731 28753
row 28755 28756 28731 1195
kc 1197 13351
spec 28730 7 28755
row 28758 28756 28240 28759
kc 1200 13353
row 28761 28756 1073 1195
kc 1197 13353
+ 7 16792
= 28764 1067
= 16792 8
imp 28765 28766
all 28767
all 28768
spec 1072 138 28761
row 28763 28756 28769 28770
kc 1200 13357
= 13112 13016
= 264 133
imp 28773 28774
all 28775
spec 28768 137 28763
row 28772 28756 28776 28777
kc 1197 13357
= 22531 12418
imp 28780 28239
spec 28775 133 28772
row 28779 28756 28781 28782
kc 1200 13361
row 28784 28756 28734 1195
kc 1197 13361
row 28786 28756 569 1195
kc 1200 13363
* 134 568
= 28789 28789
refl 28789
law 28791
row 28788 28756 28790 28792
kc 1197 13363
= 28789 135
* 263 955
= 28796 266
subst 28797 568 8 28786 28788
row 28794 28756 28795 28798
kc 1200 13368
= 28789 12418
= 28796 7
subst 28802 135 12418 28784 28794
row 28800 28756 28801 28803
kc 1197 13368
row 28805 28756 1048 1195
kc 1200 13370
* 12934 811
+ 12935 12937
= 28808 28809
all 28810
all 28811
spec 1047 134 28805
row 28807 28756 28812 28813
kc 1197 13370
* 263 961
+ 16306 266
= 28816 28817
all 28818
spec 28811 28 28807
row 28815 28756 28819 28820
kc 1200 13373
+ 16809 138
= 28789 28823
spec 28818 7 28815
row 28822 28756 28824 28825
kc 1197 13373
row 28827 28756 28790 28792
kc 1200 13380
= 28823 28789
= 7 28796
subst 28831 28789 28823 28822 28827
row 28829 28756 28830 28832
kc 1197 13380
= 28823 12418
+ 16306 264
= 28836 7
subst 28837 28789 12418 28800 28829
row 28834 28756 28835 28838
kc 1200 13385
row 28840 28756 28735 1195
kc 1197 13385
= 16809 16809
refl 16809
law 28844
row 28842 28756 28843 28845
kc 1200 13387
= 133 16809
= 7 16306
subst 28849 16809 133 28840 28842
row 28847 28756 28848 28850
kc 1197 13387
= 22531 22531
refl 22531
law 28854
row 28852 28756 28853 28855
kc 1200 13390
= 22531 28823
= 265 13112
subst 28859 133 16809 28847 28852
row 28857 28756 28858 28860
kc 1197 13390
= 265 7
subst 28863 28823 12418 28834 28857
row 28862 28756 28780 28864
kc 1200 13393
mp 28780 28779 28862
row 28866 28756 28239 28867
kc 1197 13393
mp 28239 28758 28866
row 28869 28756 16 28870
kc 1200 13399
intro 28869
row 28872 28753 28732 28873
kc 1197 13399
mp 28732 28728 28872
row 28875 28753 16 28876
kc 1200 13406
intro 28875
row 28878 28752 570 28879
kc 1197 13406
gen 28878
row 28881 28726 571 28882
kc 1200 13408
mp 571 28725 28881
row 28884 28726 16 28885
kc 1197 13408
imp 28243 16
intro 28884
row 28887 28723 28888 28889
kc 1200 13411
dne 28887
row 28891 28723 28242 28892
kc 1197 13411
mp 28242 28722 28891
row 28894 28723 16 28895
kc 1200 13419
intro 28894
row 28897 28257 918 28898
kc 1197 13419
mp 918 28719 28897
row 28900 28257 16 28901
kc 1200 13424
intro 28900
row 28903 28254 28888 28904
kc 1197 13424
dne 28903
row 28906 28254 28242 28907
kc 1200 13430
mp 28242 28238 28906
row 28909 28254 16 28910
kc 1197 13430
intro 28909
row 28912 28253 28227 28913
kc 1200 13434
gen 28912
row 28915 28236 28228 28916
kc 1197 13434
mp 28228 28235 28915
row 28918 28236 16 28919
kc 1200 13436
imp 28225 16
intro 28918
row 28921 28233 28922 28923
kc 1197 13436
dne 28921
row 28925 28233 28156 28926
kc 1200 13439
mp 28156 28224 28925
row 28928 28233 16 28929
kc 1197 13439
intro 28928
row 28931 28232 798 28932
kc 1200 13442
gen 28931
row 28934 28222 799 28935
kc 1197 13442
mp 799 28218 28934
row 28937 28222 16 28938
kc 1200 13447
imp 28219 16
intro 28937
row 28940 28221 28941 28942
kc 1197 13447
dne 28940
row 28944 28221 600 28945
kc 1200 13453
intro 28944
row 28947 28220 806 28948
kc 1197 13453
intro 28947
row 28950 1146 807 28951
kc 1200 13455
gen 28950
row 28953 1146 808 28954
kc 1197 13455
gen 28953
row 28956 1146 809 28957
kc 1200 13458
gen 28956
row 28959 1146 810 28960
kc 1197 13458
mp 810 28214 28959
row 28962 1146 1210 28963
kc 1200 13461
imp 817 1210
intro 28962
row 28965 1145 28966 28967
kc 1197 13461
cc 815 1145
row 28969 28970 932 1195
kc 1200 13466
spec 931 7 28969
row 28972 28970 931 28973
kc 1197 13466
imp 1018 58
imp 815 28976
spec 930 1 28972
row 28975 28970 28977 28978
kc 1200 13472
row 28980 28970 815 1195
kc 1197 13472
mp 815 28975 28980
row 28982 28970 28976 28983
kc 1200 13477
row 28985 28970 1019 1195
kc 1197 13477
spec 1018 7 28985
row 28987 28970 1018 28988
kc 1200 13481
mp 1018 28982 28987
row 28990 28970 58 28991
kc 1197 13481
intro 28990
row 28993 1145 816 28994
kc 1200 13485
gen 28993
row 28996 1145 817 28997
kc 1197 13485
mp 817 28965 28996
row 28999 1145 1210 29000
kc 1200 13488
imp 821 1210
intro 28999
row 29002 1144 29003 29004
kc 1197 13488
cc 240 1144
cc 644 29007
row 29006 29008 932 1195
kc 1200 13491
spec 931 7 29006
row 29010 29008 931 29011
kc 1197 13491
= 811 2
imp 29014 16
all 29015
imp 29016 16
imp 652 43
imp 29017 29018
spec 930 2 29010
row 29013 29008 29019 29020
kc 1200 13494
row 29022 29008 833 1195
kc 1197 13494
spec 832 7 29022
row 29024 29008 832 29025
kc 1200 13497
imp 213 29017
spec 831 2 29024
row 29027 29008 29028 29029
kc 1197 13497
imp 213 16
cc 29032 29008
cc 238 29033
row 29031 29034 240 1195
kc 1200 13500
cc 229 29034
cc 237 29037
row 29036 29038 238 1195
kc 1197 13500
row 29040 29038 237 1195
kc 1200 13503
mp 237 29036 29040
row 29042 29038 16 29043
kc 1197 13503
intro 29042
row 29045 29037 238 29046
kc 1200 13506
intro 29045
row 29048 29034 239 29049
kc 1197 13506
mp 239 29031 29048
row 29051 29034 16 29052
kc 1200 13509
imp 238 16
intro 29051
row 29054 29033 29055 29056
kc 1197 13509
dne 29054
row 29058 29033 237 29059
kc 1200 13512
row 29061 29033 826 1195
kc 1197 13512
spec 825 2 29061
row 29063 29033 209 29064
kc 1200 13516
mp 209 29058 29063
row 29066 29033 236 29067
kc 1197 13516
cc 213 29033
cc 233 29070
row 29069 29071 29032 1195
kc 1200 13519
row 29073 29071 213 1195
kc 1197 13519
mp 213 29069 29073
row 29075 29071 16 29076
kc 1200 13522
intro 29075
row 29078 29070 234 29079
kc 1197 13522
intro 29078
row 29081 29033 235 29082
kc 1200 13525
mp 235 29066 29081
row 29084 29033 16 29085
kc 1197 13525
imp 29032 16
intro 29084
row 29087 29008 29088 29089
kc 1200 13528
dne 29087
row 29091 29008 213 29092
kc 1197 13528
mp 213 29027 29091
row 29094 29008 29017 29095
kc 1200 13531
mp 29017 29013 29094
row 29097 29008 29018 29098
kc 1197 13531
row 29100 29008 937 1195
kc 1200 13535
spec 936 1 29100
row 29102 29008 20339 29103
kc 1197 13535
spec 20338 7 29102
row 29105 29008 20338 29106
kc 1200 13538
row 29108 29008 1019 1195
kc 1197 13538
spec 1018 7 29108
row 29110 29008 1018 29111
kc 1200 13541
mp 1018 29105 29110
row 29113 29008 20337 29114
kc 1197 13541
cc 18580 29008
row 29116 29117 644 1195
kc 1200 13544
row 29119 29117 18580 1195
kc 1197 13544
row 29121 29117 19893 19922
kc 1200 13547
subst 58 1 7 29119 29121
row 29123 29117 58 29124
kc 1197 13547
mp 58 29116 29123
row 29126 29117 16 29127
kc 1200 13550
intro 29126
row 29129 29008 18581 29130
kc 1197 13550
mp 18581 29113 29129
row 29132 29008 652 29133
kc 1200 13553
mp 652 29097 29132
row 29135 29008 43 29136
kc 1197 13553
intro 29135
row 29138 29007 818 29139
kc 1200 13556
intro 29138
row 29141 1144 819 29142
kc 1197 13556
gen 29141
row 29144 1144 820 29145
kc 1200 13560
gen 29144
row 29147 1144 821 29148
kc 1197 13560
mp 821 29002 29147
row 29150 1144 1210 29151
kc 1200 13565
imp 826 1210
intro 29150
row 29153 1143 29154 29155
kc 1197 13565
row 29157 1143 954 1195
kc 1200 13571
spec 953 1 29157
row 29159 1143 19219 29160
kc 1197 13571
spec 19218 7 29159
row 29162 1143 19218 29163
kc 1200 13574
row 29165 1143 1019 1195
kc 1197 13574
spec 1018 7 29165
row 29167 1143 1018 29168
kc 1200 13582
mp 1018 29162 29167
row 29170 1143 825 29171
kc 1197 13582
gen 29170
row 29173 1143 826 29174
kc 1200 13585
mp 826 29153 29173
row 29176 1143 1210 29177
kc 1197 13585
imp 833 1210
intro 29176
row 29179 1142 29180 29181
kc 1200 13589
cc 830 1142
row 29183 29184 969 1195
kc 1197 13589
= 13043 112
imp 29187 16
all 29188
imp 29189 16
imp 29190 22797
all 29191
all 29192
spec 968 8 29183
row 29186 29184 29193 29194
kc 1200 13592
spec 29192 7 29186
row 29196 29184 967 29197
kc 1197 13592
+ 9809 7
= 29200 84
imp 29201 16
all 29202
imp 29203 16
imp 29204 572
spec 966 2 29196
row 29199 29184 29205 29206
kc 1200 13595
row 29208 29184 1005 1195
kc 1197 13595
+ 133 2
+ 29211 7
= 29212 28
imp 29213 16
all 29214
imp 29215 16
= 29212 8
imp 29217 16
all 29218
imp 29219 16
imp 572 29220
imp 29216 29221
all 29222
all 29223
spec 1004 84 29208
row 29210 29184 29224 29225
kc 1200 13597
+ 137 2
+ 29228 7
= 29229 758
imp 29230 16
all 29231
imp 29232 16
= 29229 8
imp 29234 16
all 29235
imp 29236 16
imp 22441 29237
imp 29233 29238
all 29239
spec 29223 20 29210
row 29227 29184 29240 29241
kc 1197 13597
= 29200 356
imp 29244 16
all 29245
imp 29246 16
= 357 84
imp 29248 16
all 29249
imp 29250 16
imp 29251 29204
imp 29247 29252
spec 29239 1454 29227
row 29243 29184 29253 29254
kc 1200 13608
row 29256 29184 1008 1195
kc 1197 13608
= 9809 7
imp 29259 29237
all 29260
spec 1007 84 29256
row 29258 29184 29261 29262
kc 1200 13617
= 84 20
imp 29265 29247
spec 29260 20 29258
row 29264 29184 29266 29267
kc 1197 13617
row 29269 29184 1097 1195
kc 1200 13624
spec 1096 8 29269
row 29271 29184 10889 29272
kc 1197 13624
spec 10888 2 29271
row 29274 29184 10893 29275
kc 1200 13626
row 29277 29184 23318 23320
kc 1197 13626
s 23317
= 29280 29280
refl 29280
law 29282
row 29279 29184 29281 29283
kc 1200 13629
= 29280 20
s 20902
= 29287 922
subst 29288 23317 8 29277 29279
row 29285 29184 29286 29289
kc 1197 13629
= 84 29280
addS 8 1
law 29293
row 29291 29184 29292 29294
kc 1200 13632
subst 29259 29280 20 29285 29291
row 29296 29184 29265 29297
kc 1197 13632
= 84 84
refl 84
law 29301
row 29299 29184 29300 29302
kc 1200 13635
= 20 84
= 7 9809
subst 29306 84 20 29296 29299
row 29304 29184 29305 29307
kc 1197 13635
= 20 1242
subst 27429 84 1242 29274 29304
row 29309 29184 29310 29311
kc 1200 13637
row 29313 29184 27573 27575
kc 1197 13637
= 1242 20
subst 27579 20 1242 29309 29313
row 29315 29184 29316 29317
kc 1200 13640
row 29319 29184 1097 1195
kc 1197 13640
spec 1096 8 29319
row 29321 29184 10889 29322
kc 1200 13643
spec 10888 2 29321
row 29324 29184 10893 29325
kc 1197 13643
subst 29259 1242 20 29315 29324
row 29327 29184 29265 29328
kc 1200 13645
mp 29265 29264 29327
row 29330 29184 29247 29331
kc 1197 13645
mp 29247 29243 29330
row 29333 29184 29252 29334
kc 1200 13648
row 29336 29184 1005 1195
kc 1197 13648
spec 1004 20 29336
row 29338 29184 22430 29339
kc 1200 13651
= 863 356
imp 29342 16
all 29343
imp 29344 16
imp 361 22441
imp 29345 29346
all 29347
spec 22429 922 29338
row 29341 29184 29348 29349
kc 1197 13651
= 21 84
imp 29352 16
all 29353
imp 29354 16
imp 29355 29251
imp 830 29356
spec 29347 1454 29341
row 29351 29184 29357 29358
kc 1200 13653
row 29360 29184 830 1195
kc 1197 13653
mp 830 29351 29360
row 29362 29184 29356 29363
kc 1200 13656
row 29365 29184 1008 1195
kc 1197 13656
= 20 7
imp 29368 361
all 29369
spec 1007 922 29365
row 29367 29184 29370 29371
kc 1200 13659
= 922 1454
imp 29374 29355
spec 29369 1454 29367
row 29373 29184 29375 29376
kc 1197 13659
row 29378 29184 1097 1195
kc 1200 13664
spec 1096 7 29378
row 29380 29184 1096 29381
kc 1197 13664
spec 1095 2 29380
row 29383 29184 1455 29384
kc 1200 13670
= 1454 1454
refl 1454
law 29388
row 29386 29184 29387 29389
kc 1197 13670
= 14 1454
= 7 84
subst 29393 1454 14 29383 29386
row 29391 29184 29392 29394
kc 1200 13675
row 29396 29184 1097 1195
kc 1197 13675
spec 1096 7 29396
row 29398 29184 1096 29399
kc 1200 13677
spec 1095 2 29398
row 29401 29184 1455 29402
kc 1197 13677
= 15187 7
add0 7
law 29406
row 29404 29184 29405 29407
kc 1200 13682
s 15187
= 29410 29410
refl 29410
law 29412
row 29409 29184 29411 29413
kc 1197 13682
= 29410 922
= 29280 922
subst 29417 15187 7 29404 29409
row 29415 29184 29416 29418
kc 1200 13684
= 1454 29410
addS 7 1
law 29422
row 29420 29184 29421 29423
kc 1197 13684
= 1454 922
= 84 7
subst 29427 29410 922 29415 29420
row 29425 29184 29426 29428
kc 1200 13687
row 29430 29184 29387 29389
kc 1197 13687
subst 29393 1454 922 29425 29430
row 29432 29184 29374 29433
kc 1200 13690
= 922 14
subst 29368 1454 14 29401 29432
row 29435 29184 29436 29437
kc 1197 13690
subst 29368 14 1454 29391 29435
row 29439 29184 29374 29440
kc 1200 13693
mp 29374 29373 29439
row 29442 29184 29355 29443
kc 1197 13693
mp 29355 29362 29442
row 29445 29184 29251 29446
kc 1200 13695
mp 29251 29333 29445
row 29448 29184 29204 29449
kc 1197 13695
mp 29204 29199 29448
row 29451 29184 572 29452
kc 1200 13698
intro 29451
row 29454 1142 831 29455
kc 1197 13698
gen 29454
row 29457 1142 832 29458
kc 1200 13701
gen 29457
row 29460 1142 833 29461
kc 1197 13701
mp 833 29179 29460
row 29463 1142 1210 29464
kc 1200 13703
imp 843 1210
intro 29463
row 29466 1141 29467 29468
kc 1197 13703
cc 841 1141
row 29470 29471 841 1195
kc 1200 13706
imp 837 16
cc 104 29471
cc 29474 29475
row 29473 29476 104 1195
kc 1197 13706
imp 14096 16
cc 14108 1141
cc 120 29480
cc 29479 29481
cc 101 29482
row 29478 29483 29479 1195
kc 1200 13708
cc 14095 29483
row 29485 29486 14095 1195
kc 1197 13708
spec 14094 7 29485
row 29488 29486 835 29489
kc 1200 13711
row 29491 29486 101 1195
kc 1197 13711
row 29493 29486 20790 20792
kc 1200 13714
= 91 8
subst 204 8 91 29491 29493
row 29495 29486 29496 29497
kc 1197 13714
row 29499 29486 1060 1195
kc 1200 13717
spec 1059 7 29499
row 29501 29486 1059 29502
kc 1197 13717
row 29504 29486 1745 1747
kc 1200 13720
subst 1753 1058 7 29501 29504
row 29506 29486 1750 29507
kc 1197 13720
row 29509 29486 1060 1195
kc 1200 13723
spec 1059 7 29509
row 29511 29486 1059 29512
kc 1197 13723
row 29514 29486 1763 1765
kc 1200 13725
subst 1771 1058 7 29511 29514
row 29516 29486 1768 29517
kc 1197 13725
subst 1776 1744 91 29506 29516
row 29519 29486 1775 29520
kc 1200 13728
row 29522 29486 1042 1195
kc 1197 13728
spec 1041 2 29522
row 29524 29486 1786 29525
kc 1200 13731
spec 1785 2 29524
row 29527 29486 1793 29528
kc 1197 13731
spec 1792 7 29527
row 29530 29486 1792 29531
kc 1200 13733
subst 1802 1762 91 29519 29530
row 29533 29486 1800 29534
kc 1197 13733
row 29536 29486 2797 2799
kc 1200 13736
row 29538 29486 2803 2805
kc 1197 13736
subst 2809 2796 2 29536 29538
row 29540 29486 2808 29541
kc 1200 13738
row 29543 29486 2813 2815
kc 1197 13738
subst 2819 2802 3 29540 29543
row 29545 29486 2818 29546
kc 1200 13741
row 29548 29486 2823 2825
kc 1197 13741
subst 2829 1790 3 29545 29548
row 29550 29486 2828 29551
kc 1200 13744
row 29553 29486 7805 7807
kc 1197 13744
subst 7811 3 1790 29550 29553
row 29555 29486 7810 29556
kc 1200 13746
subst 7816 1791 91 29533 29555
row 29558 29486 7815 29559
kc 1197 13746
subst 7816 91 8 29495 29558
row 29561 29486 834 29562
kc 1200 13749
mp 834 29488 29561
row 29564 29486 16 29565
kc 1197 13749
intro 29564
row 29567 29483 14096 29568
kc 1200 13752
mp 14096 29478 29567
row 29570 29483 16 29571
kc 1197 13752
intro 29570
row 29573 29482 102 29574
kc 1200 13755
gen 29573
row 29576 29476 103 29577
kc 1197 13755
mp 103 29473 29576
row 29579 29476 16 29580
kc 1200 13759
imp 29474 16
intro 29579
row 29582 29475 29583 29584
kc 1197 13759
dne 29582
row 29586 29475 837 29587
kc 1200 13761
intro 29586
row 29589 29471 838 29590
kc 1197 13761
mp 838 29470 29589
row 29592 29471 840 29593
kc 1200 13765
cc 837 29471
cc 105 29596
row 29595 29597 837 1195
kc 1197 13765
cc 14096 29480
cc 194 29600
cc 834 29601
row 29599 29602 194 1195
kc 1200 13767
cc 119 29602
row 29604 29605 119 1195
kc 1197 13767
spec 118 7 29604
row 29607 29605 102 29608
kc 1200 13770
row 29610 29605 1060 1195
kc 1197 13770
spec 1059 7 29610
row 29612 29605 1059 29613
kc 1200 13773
row 29615 29605 1745 1747
kc 1197 13773
subst 1753 1058 7 29612 29615
row 29617 29605 1750 29618
kc 1200 13776
row 29620 29605 1060 1195
kc 1197 13776
spec 1059 7 29620
row 29622 29605 1059 29623
kc 1200 13778
row 29625 29605 1763 1765
kc 1197 13778
subst 1771 1058 7 29622 29625
row 29627 29605 1768 29628
kc 1200 13781
subst 1776 1744 91 29617 29627
row 29630 29605 1775 29631
kc 1197 13781
row 29633 29605 1042 1195
kc 1200 13784
spec 1041 2 29633
row 29635 29605 1786 29636
kc 1197 13784
spec 1785 2 29635
row 29638 29605 1793 29639
kc 1200 13786
spec 1792 7 29638
row 29641 29605 1792 29642
kc 1197 13786
subst 1802 1762 91 29630 29641
row 29644 29605 1800 29645
kc 1200 13789
row 29647 29605 2797 2799
kc 1197 13789
row 29649 29605 2803 2805
kc 1200 13791
subst 2809 2796 2 29647 29649
row 29651 29605 2808 29652
kc 1197 13791
row 29654 29605 2813 2815
kc 1200 13794
subst 2819 2802 3 29651 29654
row 29656 29605 2818 29657
kc 1197 13794
row 29659 29605 2823 2825
kc 1200 13797
subst 2829 1790 3 29656 29659
row 29661 29605 2828 29662
kc 1197 13797
row 29664 29605 7805 7807
kc 1200 13800
subst 7811 3 1790 29661 29664
row 29666 29605 7810 29667
kc 1197 13800
subst 7816 1791 91 29644 29666
row 29669 29605 7815 29670
kc 1200 13803
row 29672 29605 834 1195
kc 1197 13803
row 29674 29605 7805 7807
kc 1200 13806
= 8 83
subst 9797 83 8 29672 29674
row 29676 29605 29677 29678
kc 1197 13806
subst 880 83 91 29669 29676
row 29680 29605 101 29681
kc 1200 13808
mp 101 29607 29680
row 29683 29605 16 29684
kc 1197 13808
intro 29683
row 29686 29602 120 29687
kc 1200 13811
mp 120 29599 29686
row 29689 29602 16 29690
kc 1197 13811
intro 29689
row 29692 29601 835 29693
kc 1200 13814
gen 29692
row 29695 29597 836 29696
kc 1197 13814
mp 836 29595 29695
row 29698 29597 16 29699
kc 1200 13816
intro 29698
row 29701 29596 12220 29702
kc 1197 13816
dne 29701
row 29704 29596 104 29705
kc 1200 13819
intro 29704
row 29707 29471 839 29708
kc 1197 13819
mp 839 29592 29707
row 29710 29471 16 29711
kc 1200 13821
intro 29710
row 29713 1141 842 29714
kc 1197 13821
gen 29713
row 29716 1141 843 29717
kc 1200 13824
mp 843 29466 29716
row 29719 1141 1210 29720
kc 1197 13824
imp 862 1210
intro 29719
row 29722 1140 29723 29724
kc 1200 13827
cc 856 1140
cc 687 29727
cc 933 29728
cc 24839 29729
row 29726 29730 933 1195
kc 1197 13827
cc 852 29730
cc 552 29733
cc 849 29734
cc 933 29735
row 29732 29736 849 1195
kc 1200 13829
imp 19473 16
cc 19703 1140
cc 25897 29740
cc 20864 29741
cc 29739 29742
cc 19699 29743
cc 19691 29744
cc 19696 29745
cc 20864 29746
cc 846 29747
row 29738 29748 20864 1195
kc 1197 13829
imp 19691 847
imp 29751 16
cc 29752 29748
cc 25893 29753
cc 19009 29754
cc 25890 29755
cc 20864 29756
row 29750 29757 25890 1195
kc 1200 13832
= 893 134
imp 29760 16
all 29761
imp 29762 16
+ 538 137
= 29764 134
imp 29765 16
imp 29763 29766
imp 29767 16
+ 138 133
= 29769 263
imp 29770 16
all 29771
imp 29772 16
imp 29773 16
imp 29763 29774
imp 29775 16
= 137 134
imp 432 29777
imp 438 29776
imp 29779 16
imp 29778 29780
imp 29781 16
cc 29782 1140
cc 25933 29783
cc 20887 29784
cc 20022 29785
cc 29776 29786
cc 29763 29787
cc 29773 29788
cc 20887 29789
cc 29765 29790
cc 29768 29791
cc 25922 29792
cc 867 29793
cc 25919 29794
cc 20887 29795
cc 25887 29796
row 29759 29797 20887 1195
kc 1197 13832
cc 25965 29797
cc 20887 29800
row 29799 29801 891 1195
kc 1200 13835
spec 890 134 29799
row 29803 29801 25985 29804
kc 1197 13835
spec 25984 133 29803
row 29806 29801 26012 29807
kc 1200 13838
* 12934 133
+ 29810 28
= 29811 16678
imp 29812 16
imp 26019 29813
imp 29814 16
imp 26034 26083
imp 29815 29816
all 29817
all 29818
all 29819
spec 26011 8 29806
row 29809 29801 29820 29821
kc 1197 13838
s 263
+ 29824 7
= 29825 12934
imp 29826 16
all 29827
imp 29828 16
+ 16306 134
= 29830 12934
imp 29831 16
imp 29829 29832
imp 29833 16
= 134 7
imp 29835 16
imp 879 29836
imp 29837 16
imp 26060 29838
imp 29834 29839
all 29840
all 29841
spec 29819 137 29809
row 29823 29801 29842 29843
kc 1200 13840
+ 894 7
= 29846 263
imp 29847 16
all 29848
imp 29849 16
+ 16809 133
= 29851 263
imp 29852 16
imp 29850 29853
imp 29854 16
imp 20580 16
imp 1069 29856
imp 29857 16
imp 26080 29858
imp 29855 29859
all 29860
spec 29841 7 29823
row 29845 29801 29861 29862
kc 1197 13840
imp 472 20887
imp 29865 16
imp 25965 29866
imp 29768 29867
spec 29860 28 29845
row 29864 29801 29868 29869
kc 1200 13845
row 29871 29801 29768 1195
kc 1197 13845
mp 29768 29864 29871
row 29873 29801 29867 29874
kc 1200 13847
row 29876 29801 25965 1195
kc 1197 13847
mp 25965 29873 29876
row 29878 29801 29866 29879
kc 1200 13850
cc 472 29801
cc 20566 29882
row 29881 29883 20887 1195
kc 1197 13850
row 29885 29883 20566 1195
kc 1200 13853
mp 20566 29881 29885
row 29887 29883 16 29888
kc 1197 13853
intro 29887
row 29890 29882 20887 29891
kc 1200 13856
intro 29890
row 29893 29801 29865 29894
kc 1197 13856
mp 29865 29878 29893
row 29896 29801 16 29897
kc 1200 13858
imp 20887 16
intro 29896
row 29899 29800 29900 29901
kc 1197 13858
dne 29899
row 29903 29800 20566 29904
kc 1200 13861
imp 25965 20566
intro 29903
row 29906 29797 29907 29908
kc 1197 13861
cc 25964 29797
row 29910 29911 25964 1195
kc 1200 13864
row 29913 29911 867 1195
kc 1197 13864
mp 867 29910 29913
row 29915 29911 25888 29916
kc 1200 13866
row 29918 29911 25887 1195
kc 1197 13866
mp 25887 29915 29918
row 29920 29911 16 29921
kc 1200 13869
intro 29920
row 29923 29797 25965 29924
kc 1197 13869
mp 25965 29906 29923
row 29926 29797 20566 29927
kc 1200 13872
mp 20566 29759 29926
row 29929 29797 16 29930
kc 1197 13872
intro 29929
row 29932 29796 25888 29933
kc 1200 13874
gen 29932
row 29935 29757 25889 29936
kc 1197 13874
mp 25889 29750 29935
row 29938 29757 16 29939
kc 1200 13877
intro 29938
row 29941 29756 20983 29942
kc 1197 13877
dne 29941
row 29944 29756 1069 29945
kc 1200 13880
imp 25890 1069
intro 29944
row 29947 29755 29948 29949
kc 1197 13880
cc 25891 29755
row 29951 29952 25893 1195
kc 1200 13885
cc 19009 29952
cc 25890 29955
row 29954 29956 25891 1195
kc 1197 13885
row 29958 29956 25890 1195
kc 1200 13891
mp 25890 29954 29958
row 29960 29956 16 29961
kc 1197 13891
intro 29960
row 29963 29955 25891 29964
kc 1200 13896
intro 29963
row 29966 29952 25892 29967
kc 1197 13896
mp 25892 29951 29966
row 29969 29952 16 29970
kc 1200 13900
intro 29969
row 29972 29755 26204 29973
kc 1197 13900
dne 29972
row 29975 29755 25890 29976
kc 1200 13903
mp 25890 29947 29975
row 29978 29755 1069 29979
kc 1197 13903
imp 19009 1069
intro 29978
row 29981 29754 29982 29983
kc 1200 13906
cc 26218 29754
row 29985 29986 25893 1195
kc 1197 13906
cc 19009 29986
cc 25890 29989
row 29988 29990 26218 1195
kc 1200 13909
row 29992 29990 19009 1195
kc 1197 13909
mp 19009 29988 29992
row 29994 29990 16 29995
kc 1200 13912
intro 29994
row 29997 29989 25891 29998
kc 1197 13912
intro 29997
row 30000 29986 25892 30001
kc 1200 13915
mp 25892 29985 30000
row 30003 29986 16 30004
kc 1197 13915
intro 30003
row 30006 29754 26240 30007
kc 1200 13918
dne 30006
row 30009 29754 19009 30010
kc 1197 13918
mp 19009 29981 30009
row 30012 29754 1069 30013
kc 1200 13921
imp 25893 1069
intro 30012
row 30015 29753 30016 30017
kc 1197 13921
cc 25895 29753
row 30019 30020 25897 1195
kc 1200 13924
cc 25886 30020
cc 25894 30023
row 30022 30024 25895 1195
kc 1197 13924
row 30026 30024 25894 1195
kc 1200 13927
mp 25894 30022 30026
row 30028 30024 16 30029
kc 1197 13927
intro 30028
row 30031 30023 25895 30032
kc 1200 13930
intro 30031
row 30034 30020 25896 30035
kc 1197 13930
mp 25896 30019 30034
row 30037 30020 16 30038
kc 1200 13934
intro 30037
row 30040 29753 26275 30041
kc 1197 13934
dne 30040
row 30043 29753 25894 30044
kc 1200 13937
row 30046 29753 937 1195
kc 1197 13937
spec 936 1 30046
row 30048 29753 20339 30049
kc 1200 13940
= 1014 133
imp 30052 16
all 30053
imp 30054 16
= 1 137
imp 30056 16
imp 30057 19478
imp 30055 30058
spec 20338 137 30048
row 30051 29753 30059 30060
kc 1197 13940
row 30062 29753 1019 1195
kc 1200 13943
spec 1018 137 30062
row 30064 29753 30055 30065
kc 1197 13943
mp 30055 30051 30064
row 30067 29753 30058 30068
kc 1200 13946
cc 30056 29753
row 30070 30071 29739 1195
kc 1197 13946
row 30073 30071 30056 1195
kc 1200 13949
row 30075 30071 19893 19922
kc 1197 13949
subst 58 1 137 30073 30075
row 30077 30071 19473 30078
kc 1200 13953
mp 19473 30070 30077
row 30080 30071 16 30081
kc 1197 13953
intro 30080
row 30083 29753 30057 30084
kc 1200 13956
mp 30057 30067 30083
row 30086 29753 19478 30087
kc 1197 13956
mp 19478 30043 30086
row 30089 29753 25893 30090
kc 1200 13959
mp 25893 30015 30089
row 30092 29753 1069 30093
kc 1197 13959
imp 29752 1069
intro 30092
row 30095 29748 30096 30097
kc 1200 13962
cc 29751 29748
row 30099 30100 29751 1195
kc 1197 13962
row 30102 30100 19691 1195
kc 1200 13965
mp 19691 30099 30102
row 30104 30100 847 30105
kc 1197 13965
row 30107 30100 846 1195
kc 1200 13968
mp 846 30104 30107
row 30109 30100 16 30110
kc 1197 13968
intro 30109
row 30112 29748 29752 30113
kc 1200 13971
mp 29752 30095 30112
row 30115 29748 1069 30116
kc 1197 13971
mp 1069 29738 30115
row 30118 29748 16 30119
kc 1200 13974
intro 30118
row 30121 29747 847 30122
kc 1197 13974
gen 30121
row 30124 29736 848 30125
kc 1200 13978
mp 848 29732 30124
row 30127 29736 16 30128
kc 1197 13978
intro 30127
row 30130 29735 20691 30131
kc 1200 13981
dne 30130
row 30133 29735 472 30134
kc 1197 13981
imp 849 472
intro 30133
row 30136 29734 30137 30138
kc 1200 13985
cc 850 29734
row 30140 30141 852 1195
kc 1197 13985
cc 552 30141
cc 849 30144
row 30143 30145 850 1195
kc 1200 13989
row 30147 30145 849 1195
kc 1197 13989
mp 849 30143 30147
row 30149 30145 16 30150
kc 1200 13992
intro 30149
row 30152 30144 850 30153
kc 1197 13992
intro 30152
row 30155 30141 851 30156
kc 1200 13996
mp 851 30140 30155
row 30158 30141 16 30159
kc 1197 13996
imp 850 16
intro 30158
row 30161 29734 30162 30163
kc 1200 13998
dne 30161
row 30165 29734 849 30166
kc 1197 13998
mp 849 30136 30165
row 30168 29734 472 30169
kc 1200 14001
imp 552 472
intro 30168
row 30171 29733 30172 30173
kc 1197 14001
imp 552 16
cc 30176 29733
row 30175 30177 852 1195
kc 1200 14004
cc 552 30177
cc 849 30180
row 30179 30181 30176 1195
kc 1197 14004
row 30183 30181 552 1195
kc 1200 14007
mp 552 30179 30183
row 30185 30181 16 30186
kc 1197 14007
intro 30185
row 30188 30180 850 30189
kc 1200 14010
intro 30188
row 30191 30177 851 30192
kc 1197 14010
mp 851 30175 30191
row 30194 30177 16 30195
kc 1200 14014
imp 30176 16
intro 30194
row 30197 29733 30198 30199
kc 1197 14014
dne 30197
row 30201 29733 552 30202
kc 1200 14017
mp 552 30171 30201
row 30204 29733 472 30205
kc 1197 14017
imp 852 472
intro 30204
row 30207 29730 30208 30209
kc 1200 14019
cc 854 29730
row 30211 30212 856 1195
kc 1197 14019
cc 844 30212
cc 853 30215
row 30214 30216 854 1195
kc 1200 14022
row 30218 30216 853 1195
kc 1197 14022
mp 853 30214 30218
row 30220 30216 16 30221
kc 1200 14025
intro 30220
row 30223 30215 854 30224
kc 1197 14025
intro 30223
row 30226 30212 855 30227
kc 1200 14027
mp 855 30211 30226
row 30229 30212 16 30230
kc 1197 14027
imp 854 16
intro 30229
row 30232 29730 30233 30234
kc 1200 14030
dne 30232
row 30236 29730 853 30237
kc 1197 14030
row 30239 29730 937 1195
kc 1200 14033
spec 936 1 30239
row 30241 29730 20339 30242
kc 1197 14033
spec 20338 28 30241
row 30244 29730 25645 30245
kc 1200 14047
row 30247 29730 1019 1195
kc 1197 14047
spec 1018 28 30247
row 30249 29730 19226 30250
kc 1200 14059
mp 19226 30244 30249
row 30252 29730 25644 30253
kc 1197 14059
cc 25084 29730
row 30255 30256 24839 1195
kc 1200 14061
row 30258 30256 25084 1195
kc 1197 14061
row 30260 30256 19893 19922
kc 1200 14064
subst 58 1 28 30258 30260
row 30262 30256 670 30263
kc 1197 14064
mp 670 30255 30262
row 30265 30256 16 30266
kc 1200 14076
intro 30265
row 30268 29730 25085 30269
kc 1197 14076
mp 25085 30252 30268
row 30271 29730 675 30272
kc 1200 14079
mp 675 30236 30271
row 30274 29730 852 30275
kc 1197 14079
mp 852 30207 30274
row 30277 29730 472 30278
kc 1200 14081
mp 472 29726 30277
row 30280 29730 16 30281
kc 1197 14081
intro 30280
row 30283 29729 25716 30284
kc 1200 14084
cc 670 29729
row 30286 30287 933 1195
kc 1197 14084
cc 25723 30287
row 30289 30290 687 1195
kc 1200 14087
cc 671 30290
cc 684 30293
row 30292 30294 25723 1195
kc 1197 14087
row 30296 30294 671 1195
kc 1200 14089
mp 671 30292 30296
row 30298 30294 16 30299
kc 1197 14089
intro 30298
row 30301 30293 685 30302
kc 1200 14092
intro 30301
row 30304 30290 686 30305
kc 1197 14092
mp 686 30289 30304
row 30307 30290 16 30308
kc 1200 14100
intro 30307
row 30310 30287 25745 30311
kc 1197 14100
dne 30310
row 30313 30287 671 30314
kc 1200 14105
row 30316 30287 670 1195
kc 1197 14105
mp 670 30313 30316
row 30318 30287 363 30319
kc 1200 14112
row 30321 30287 18667 18669
kc 1197 14112
subst 228 7 137 30318 30321
row 30323 30287 20641 30324
kc 1200 14116
imp 844 16
cc 30327 30287
row 30326 30328 856 1195
kc 1197 14116
cc 844 30328
cc 853 30331
row 30330 30332 30327 1195
kc 1200 14118
row 30334 30332 844 1195
kc 1197 14118
mp 844 30330 30334
row 30336 30332 16 30337
kc 1200 14121
intro 30336
row 30339 30331 854 30340
kc 1197 14121
intro 30339
row 30342 30328 855 30343
kc 1200 14124
mp 855 30326 30342
row 30345 30328 16 30346
kc 1197 14124
imp 30327 16
intro 30345
row 30348 30287 30349 30350
kc 1200 14127
dne 30348
row 30352 30287 844 30353
kc 1197 14127
row 30355 30287 670 1195
kc 1200 14130
mp 670 30352 30355
row 30357 30287 433 30358
kc 1197 14130
subst 880 137 7 30323 30357
row 30360 30287 472 30361
kc 1200 14134
mp 472 30286 30360
row 30363 30287 16 30364
kc 1197 14134
intro 30363
row 30366 29729 24839 30367
kc 1200 14137
mp 24839 30283 30366
row 30369 29729 16 30370
kc 1197 14137
intro 30369
row 30372 29728 20691 30373
kc 1200 14139
dne 30372
row 30375 29728 472 30376
kc 1197 14139
intro 30375
row 30378 29727 857 30379
kc 1200 14142
intro 30378
row 30381 1140 858 30382
kc 1197 14142
gen 30381
row 30384 1140 859 30385
kc 1200 14145
gen 30384
row 30387 1140 860 30388
kc 1197 14145
gen 30387
row 30390 1140 861 30391
kc 1200 14148
gen 30390
row 30393 1140 862 30394
kc 1197 14148
mp 862 29722 30393
row 30396 1140 1210 30397
kc 1200 14151
imp 891 1210
intro 30396
row 30399 1139 30400 30401
kc 1197 14151
imp 883 16
cc 873 1139
cc 878 30405
cc 30404 30406
row 30403 30407 928 1195
kc 1200 14154
= 134 922
imp 30410 16
all 30411
imp 30412 16
imp 438 30413
spec 927 133 30403
row 30409 30407 30414 30415
kc 1197 14154
row 30417 30407 1005 1195
kc 1200 14157
spec 1004 2 30417
row 30419 30407 19189 30420
kc 1197 14157
spec 19188 356 30419
row 30422 30407 19203 30423
kc 1200 14160
imp 867 438
imp 19210 30426
spec 19202 133 30422
row 30425 30407 30427 30428
kc 1197 14160
row 30430 30407 954 1195
kc 1200 14164
spec 953 1 30430
row 30432 30407 19219 30433
kc 1197 14164
spec 19218 28 30432
row 30435 30407 19227 30436
kc 1200 14167
row 30438 30407 1019 1195
kc 1197 14167
spec 1018 28 30438
row 30440 30407 19226 30441
kc 1200 14171
mp 19226 30435 30440
row 30443 30407 19210 30444
kc 1197 14171
mp 19210 30425 30443
row 30446 30407 30426 30447
kc 1200 14173
imp 867 16
cc 30450 30407
row 30449 30451 873 1195
kc 1197 14173
cc 867 30451
cc 870 30454
row 30453 30455 30450 1195
kc 1200 14176
row 30457 30455 867 1195
kc 1197 14176
mp 867 30453 30457
row 30459 30455 16 30460
kc 1200 14179
intro 30459
row 30462 30454 871 30463
kc 1197 14179
intro 30462
row 30465 30451 872 30466
kc 1200 14182
mp 872 30449 30465
row 30468 30451 16 30469
kc 1197 14182
imp 30450 16
intro 30468
row 30471 30407 30472 30473
kc 1200 14185
dne 30471
row 30475 30407 867 30476
kc 1197 14185
mp 867 30446 30475
row 30478 30407 438 30479
kc 1200 14189
mp 438 30409 30478
row 30481 30407 30413 30482
kc 1197 14189
= 133 28
imp 879 16
imp 30485 30486
imp 30487 16
imp 30488 16
+ 16809 8
= 30490 263
imp 30491 16
imp 19588 30492
imp 30493 16
= 893 263
imp 30495 16
all 30496
imp 30497 16
+ 16188 137
= 30499 263
imp 30500 16
imp 30498 30501
imp 30502 16
cc 30503 1139
cc 30494 30504
cc 30489 30505
cc 30410 30506
row 30484 30507 30489 1195
kc 1200 14192
* 922 28
+ 30510 8
= 30511 263
imp 30512 16
imp 830 30513
imp 30514 16
* 922 133
+ 30516 137
= 30517 263
= 893 20
imp 30519 16
all 30520
imp 30521 16
imp 30518 16
imp 30522 30523
imp 30524 16
cc 30525 30507
cc 30522 30526
cc 30518 30527
cc 30515 30528
cc 830 30529
cc 30512 30530
cc 30487 30531
row 30509 30532 30487 1195
kc 1197 14192
row 30534 30532 932 1195
kc 1200 14194
= 21310 8
imp 30537 16
all 30538
imp 30539 16
= 811 263
imp 30541 16
all 30542
imp 30543 16
imp 30544 29835
imp 30540 30545
all 30546
spec 931 133 30534
row 30536 30532 30547 30548
kc 1197 14194
= 961 134
imp 30551 16
all 30552
imp 30553 16
imp 30554 30485
imp 24670 30555
spec 30546 28 30536
row 30550 30532 30556 30557
kc 1200 14197
row 30559 30532 917 1195
kc 1197 14197
v n11
= 900 30562
= 903 30562
imp 30564 908
imp 30563 30565
imp 898 30566
all 30567
all 30568
all 30569
all 30570
all 30571
spec 916 263 30559
row 30561 30532 30572 30573
kc 1200 14201
= 900 25970
= 903 25970
imp 30577 908
imp 30576 30578
imp 898 30579
all 30580
all 30581
all 30582
all 30583
spec 30571 7 30561
row 30575 30532 30584 30585
kc 1197 14201
= 29846 892
imp 30588 16
all 30589
imp 30590 16
+ 26912 133
= 30592 16641
= 26959 16641
imp 30594 908
imp 30593 30595
imp 30591 30596
all 30597
all 30598
all 30599
spec 30583 8 30575
row 30587 30532 30600 30601
kc 1200 14203
= 893 758
imp 30604 16
all 30605
imp 30606 16
+ 26870 137
= 30608 16678
+ 26893 134
= 30610 16678
imp 30611 908
imp 30609 30612
imp 30607 30613
all 30614
all 30615
spec 30599 137 30587
row 30603 30532 30616 30617
kc 1197 14203
* 20 137
+ 30620 28
= 30621 12934
+ 1053 133
= 30623 12934
= 811 133
imp 30625 16
all 30626
imp 30627 16
imp 30624 30628
imp 30622 30629
imp 29345 30630
all 30631
spec 30615 28 30603
row 30619 30532 30632 30633
kc 1200 14206
imp 30518 24670
imp 30512 30636
imp 830 30637
spec 30631 133 30619
row 30635 30532 30638 30639
kc 1197 14206
row 30641 30532 830 1195
kc 1200 14220
mp 830 30635 30641
row 30643 30532 30637 30644
kc 1197 14220
row 30646 30532 30512 1195
kc 1200 14223
mp 30512 30643 30646
row 30648 30532 30636 30649
kc 1197 14223
row 30651 30532 30518 1195
kc 1200 14228
mp 30518 30648 30651
row 30653 30532 24670 30654
kc 1197 14228
mp 24670 30550 30653
row 30656 30532 30555 30657
kc 1200 14230
row 30659 30532 917 1195
kc 1197 14230
spec 916 263 30659
row 30661 30532 30572 30662
kc 1200 14233
spec 30571 7 30661
row 30664 30532 30584 30665
kc 1197 14233
s 12934
+ 30668 7
= 30669 892
imp 30670 16
all 30671
imp 30672 16
+ 26912 263
= 30674 16641
imp 30675 30595
imp 30673 30676
all 30677
all 30678
all 30679
spec 30583 137 30664
row 30667 30532 30680 30681
kc 1200 14236
= 29825 758
imp 30684 16
all 30685
imp 30686 16
+ 26870 134
= 30688 16678
+ 26893 137
= 30690 16678
imp 30691 908
imp 30689 30692
imp 30687 30693
all 30694
all 30695
spec 30679 8 30667
row 30683 30532 30696 30697
kc 1197 14236
= 29846 356
imp 30700 16
all 30701
imp 30702 16
* 20 134
+ 30704 133
= 30705 12934
+ 1053 28
= 30707 12934
imp 30708 30544
imp 30706 30709
imp 30703 30710
all 30711
spec 30695 133 30683
row 30699 30532 30712 30713
kc 1200 14240
imp 30512 30554
imp 30518 30716
imp 30522 30717
spec 30711 28 30699
row 30715 30532 30718 30719
kc 1197 14240
row 30721 30532 30522 1195
kc 1200 14242
mp 30522 30715 30721
row 30723 30532 30717 30724
kc 1197 14242
row 30726 30532 30518 1195
kc 1200 14245
mp 30518 30723 30726
row 30728 30532 30716 30729
kc 1197 14245
row 30731 30532 30512 1195
kc 1200 14248
mp 30512 30728 30731
row 30733 30532 30554 30734
kc 1197 14248
mp 30554 30656 30733
row 30736 30532 30485 30737
kc 1200 14251
mp 30485 30509 30736
row 30739 30532 30486 30740
kc 1197 14251
row 30742 30532 1073 1195
kc 1200 14253
= 13260 1067
imp 30745 26061
all 30746
all 30747
spec 1072 137 30742
row 30744 30532 30748 30749
kc 1197 14253
= 13016 1066
imp 30752 30485
all 30753
spec 30747 8 30744
row 30751 30532 30754 30755
kc 1200 14256
+ 30516 8
= 30517 30758
imp 30759 879
spec 30753 30516 30751
row 30757 30532 30760 30761
kc 1197 14256
row 30763 30532 932 1195
kc 1200 14259
spec 931 133 30763
row 30765 30532 30547 30766
kc 1197 14259
spec 30546 28 30765
row 30768 30532 30556 30769
kc 1200 14262
row 30771 30532 917 1195
kc 1197 14262
spec 916 263 30771
row 30773 30532 30572 30774
kc 1200 14264
spec 30571 7 30773
row 30776 30532 30584 30777
kc 1197 14264
spec 30583 8 30776
row 30779 30532 30600 30780
kc 1200 14267
spec 30599 137 30779
row 30782 30532 30616 30783
kc 1197 14267
spec 30615 28 30782
row 30785 30532 30632 30786
kc 1200 14270
spec 30631 133 30785
row 30788 30532 30638 30789
kc 1197 14270
row 30791 30532 830 1195
kc 1200 14274
mp 830 30788 30791
row 30793 30532 30637 30794
kc 1197 14274
row 30796 30532 30512 1195
kc 1200 14277
mp 30512 30793 30796
row 30798 30532 30636 30799
kc 1197 14277
row 30801 30532 30518 1195
kc 1200 14281
mp 30518 30798 30801
row 30803 30532 24670 30804
kc 1197 14281
mp 24670 30768 30803
row 30806 30532 30555 30807
kc 1200 14283
row 30809 30532 917 1195
kc 1197 14283
spec 916 263 30809
row 30811 30532 30572 30812
kc 1200 14286
spec 30571 7 30811
row 30814 30532 30584 30815
kc 1197 14286
spec 30583 137 30814
row 30817 30532 30680 30818
kc 1200 14289
spec 30679 8 30817
row 30820 30532 30696 30821
kc 1197 14289
spec 30695 133 30820
row 30823 30532 30712 30824
kc 1200 14292
spec 30711 28 30823
row 30826 30532 30718 30827
kc 1197 14292
row 30829 30532 30522 1195
kc 1200 14295
mp 30522 30826 30829
row 30831 30532 30717 30832
kc 1197 14295
row 30834 30532 30518 1195
kc 1200 14299
mp 30518 30831 30834
row 30836 30532 30716 30837
kc 1197 14299
row 30839 30532 30512 1195
kc 1200 14302
mp 30512 30836 30839
row 30841 30532 30554 30842
kc 1197 14302
mp 30554 30806 30841
row 30844 30532 30485 30845
kc 1200 14304
= 133 133
refl 133
law 30849
row 30847 30532 30848 30850
kc 1197 14304
subst 19084 133 28 30844 30847
row 30852 30532 19686 30853
kc 1200 14307
= 30511 30511
refl 30511
law 30857
row 30855 30532 30856 30858
kc 1197 14307
= 30511 30758
= 30621 30707
subst 30862 28 133 30852 30855
row 30860 30532 30861 30863
kc 1200 14310
row 30865 30532 30512 1195
kc 1197 14310
row 30867 30532 30856 30858
kc 1200 14313
= 263 30511
= 7 30621
subst 30871 30511 263 30865 30867
row 30869 30532 30870 30872
kc 1197 14313
= 263 30758
= 12934 7
subst 30876 30511 30758 30860 30869
row 30874 30532 30875 30877
kc 1200 14316
row 30879 30532 30518 1195
kc 1197 14316
= 30705 7
subst 30882 263 30758 30874 30879
row 30881 30532 30759 30883
kc 1200 14319
mp 30759 30757 30881
row 30885 30532 879 30886
kc 1197 14319
mp 879 30739 30885
row 30888 30532 16 30889
kc 1200 14322
intro 30888
row 30891 30531 30488 30892
kc 1197 14322
imp 30512 30488
intro 30891
row 30894 30530 30895 30896
kc 1200 14325
cc 30513 30530
row 30898 30899 30515 1195
kc 1197 14325
cc 830 30899
cc 30512 30902
row 30901 30903 30513 1195
kc 1200 14328
row 30905 30903 30512 1195
kc 1197 14328
mp 30512 30901 30905
row 30907 30903 16 30908
kc 1200 14331
intro 30907
row 30910 30902 30513 30911
kc 1197 14331
intro 30910
row 30913 30899 30514 30914
kc 1200 14334
mp 30514 30898 30913
row 30916 30899 16 30917
kc 1197 14334
imp 30513 16
intro 30916
row 30919 30530 30920 30921
kc 1200 14340
dne 30919
row 30923 30530 30512 30924
kc 1197 14340
mp 30512 30894 30923
row 30926 30530 30488 30927
kc 1200 14342
imp 830 30488
intro 30926
row 30929 30529 30930 30931
kc 1197 14342
imp 830 16
cc 30934 30529
row 30933 30935 30515 1195
kc 1200 14345
cc 830 30935
cc 30512 30938
row 30937 30939 30934 1195
kc 1197 14345
row 30941 30939 830 1195
kc 1200 14348
mp 830 30937 30941
row 30943 30939 16 30944
kc 1197 14348
intro 30943
row 30946 30938 30513 30947
kc 1200 14370
intro 30946
row 30949 30935 30514 30950
kc 1197 14370
mp 30514 30933 30949
row 30952 30935 16 30953
kc 1200 14382
imp 30934 16
intro 30952
row 30955 30529 30956 30957
kc 1197 14382
dne 30955
row 30959 30529 830 30960
kc 1200 14386
mp 830 30929 30959
row 30962 30529 30488 30963
kc 1197 14386
imp 30515 30488
intro 30962
row 30965 30528 30966 30967
kc 1200 14393
row 30969 30528 30410 1195
kc 1197 14393
row 30971 30528 30494 1195
kc 1200 14399
+ 15515 28
= 30974 12934
imp 30975 16
imp 22441 30976
imp 30977 16
subst 30978 134 922 30969 30971
row 30973 30528 30515 30979
kc 1197 14399
mp 30515 30965 30973
row 30981 30528 30488 30982
kc 1200 14419
imp 30518 30488
intro 30981
row 30984 30527 30985 30986
kc 1197 14419
cc 30523 30527
row 30988 30989 30525 1195
kc 1200 14438
cc 30522 30989
cc 30518 30992
row 30991 30993 30523 1195
kc 1197 14438
row 30995 30993 30518 1195
kc 1200 14445
mp 30518 30991 30995
row 30997 30993 16 30998
kc 1197 14445
intro 30997
row 31000 30992 30523 31001
kc 1200 14449
intro 31000
row 31003 30989 30524 31004
kc 1197 14449
mp 30524 30988 31003
row 31006 30989 16 31007
kc 1200 14451
imp 30523 16
intro 31006
row 31009 30527 31010 31011
kc 1197 14451
dne 31009
row 31013 30527 30518 31014
kc 1200 14454
mp 30518 30984 31013
row 31016 30527 30488 31017
kc 1197 14454
imp 30522 30488
intro 31016
row 31019 30526 31020 31021
kc 1200 14457
imp 30522 16
cc 31024 30526
row 31023 31025 30525 1195
kc 1197 14457
cc 30522 31025
cc 30518 31028
row 31027 31029 31024 1195
kc 1200 14460
row 31031 31029 30522 1195
kc 1197 14460
mp 30522 31027 31031
row 31033 31029 16 31034
kc 1200 14463
intro 31033
row 31036 31028 30523 31037
kc 1197 14463
intro 31036
row 31039 31025 30524 31040
kc 1200 14467
mp 30524 31023 31039
row 31042 31025 16 31043
kc 1197 14467
imp 31024 16
intro 31042
row 31045 30526 31046 31047
kc 1200 14470
dne 31045
row 31049 30526 30522 31050
kc 1197 14470
mp 30522 31019 31049
row 31052 30526 30488 31053
kc 1200 14472
imp 30525 30488
intro 31052
row 31055 30507 31056 31057
kc 1197 14472
row 31059 30507 30410 1195
kc 1200 14475
row 31061 30507 30503 1195
kc 1197 14475
= 29846 8
imp 31064 16
all 31065
imp 31066 16
+ 13003 133
= 31068 12934
imp 31069 16
imp 31067 31070
imp 31071 16
subst 31072 134 922 31059 31061
row 31063 30507 30525 31073
kc 1200 14478
mp 30525 31055 31063
row 31075 30507 30488 31076
kc 1197 14478
mp 30488 30484 31075
row 31078 30507 16 31079
kc 1200 14480
intro 31078
row 31081 30506 30411 31082
kc 1197 14480
gen 31081
row 31084 30407 30412 31085
kc 1200 14483
mp 30412 30481 31084
row 31087 30407 16 31088
kc 1197 14483
imp 30404 16
intro 31087
row 31090 30406 31091 31092
kc 1200 14485
dne 31090
row 31094 30406 883 31095
kc 1197 14485
intro 31094
row 31097 30405 884 31098
kc 1200 14488
intro 31097
row 31100 1139 885 31101
kc 1197 14488
gen 31100
row 31103 1139 886 31104
kc 1200 14491
gen 31103
row 31106 1139 887 31107
kc 1197 14491
gen 31106
row 31109 1139 888 31110
kc 1200 14495
gen 31109
row 31112 1139 889 31113
kc 1197 14495
gen 31112
row 31115 1139 890 31116
kc 1200 14497
gen 31115
row 31118 1139 891 31119
kc 1197 14497
mp 891 30399 31118
row 31121 1139 1210 31122
kc 1200 14524
imp 917 1210
intro 31121
row 31124 1138 31125 31126
kc 1197 14524
imp 908 16
cc 898 1138
cc 901 31130
cc 904 31131
cc 31129 31132
cc 361 31133
row 31128 31134 951 1195
kc 1200 14537
* 894 28
+ 31137 133
s 31138
+ 31139 7
= 31140 31138
imp 31141 16
all 31142
imp 31143 16
imp 31144 16
spec 950 900 31128
row 31136 31134 31145 31146
kc 1197 14537
row 31148 31134 1005 1195
kc 1200 14541
* 30668 133
+ 31151 263
s 31152
+ 31153 7
= 31154 28
imp 31155 16
all 31156
imp 31157 16
= 31154 8
imp 31159 16
all 31160
imp 31161 16
imp 572 31162
imp 31158 31163
all 31164
all 31165
s 900
spec 1004 31167 31148
row 31150 31134 31166 31168
kc 1197 14541
* 29824 137
+ 31171 134
s 31172
+ 31173 7
* 29824 28
+ 31175 133
= 31174 31176
imp 31177 16
all 31178
imp 31179 16
+ 31176 7
= 31181 8
imp 31182 16
all 31183
imp 31184 16
= 31174 8
imp 31186 16
all 31187
imp 31188 16
imp 31185 31189
imp 31180 31190
all 31191
spec 31165 903 31150
row 31170 31134 31192 31193
kc 1200 14543
* 894 8
+ 31196 137
= 31140 31197
imp 31198 16
all 31199
imp 31200 16
+ 31197 7
= 31202 31138
imp 31203 16
all 31204
imp 31205 16
imp 31206 31144
imp 31201 31207
spec 31191 900 31170
row 31195 31134 31208 31209
kc 1197 14543
row 31211 31134 1005 1195
kc 1200 14546
spec 1004 31167 31211
row 31213 31134 31166 31214
kc 1197 14546
+ 31171 29824
= 31174 31217
imp 31218 16
all 31219
imp 31220 16
+ 31217 7
= 31222 8
imp 31223 16
all 31224
imp 31225 16
imp 31226 31189
imp 31221 31227
all 31228
spec 31165 27607 31213
row 31216 31134 31229 31230
kc 1200 14549
+ 31137 894
= 31140 31233
imp 31234 16
all 31235
imp 31236 16
+ 31233 7
= 31238 31197
imp 31239 16
all 31240
imp 31241 16
imp 31242 31201
imp 31237 31243
spec 31228 903 31216
row 31232 31134 31244 31245
kc 1197 14549
row 31247 31134 1005 1195
kc 1200 14552
spec 1004 31167 31247
row 31249 31134 31166 31250
kc 1197 14552
+ 31171 894
= 31174 31253
imp 31254 16
all 31255
imp 31256 16
+ 31253 7
= 31258 8
imp 31259 16
all 31260
imp 31261 16
imp 31262 31189
imp 31257 31263
all 31264
+ 899 758
spec 31165 31266 31249
row 31252 31134 31265 31267
kc 1200 14555
+ 31137 892
= 31140 31270
imp 31271 16
all 31272
imp 31273 16
+ 31270 7
= 31275 31233
imp 31276 16
all 31277
imp 31278 16
imp 31279 31237
imp 31274 31280
spec 31264 27607 31252
row 31269 31134 31281 31282
kc 1197 14555
row 31284 31134 1008 1195
kc 1200 14558
= 31139 7
imp 31287 31189
all 31288
spec 1007 31167 31284
row 31286 31134 31289 31290
kc 1197 14558
= 31167 31266
imp 31293 31274
spec 31288 31266 31286
row 31292 31134 31294 31295
kc 1200 14561
= 31266 31167
addS 899 137
law 31299
row 31297 31134 31298 31300
kc 1197 14561
= 31266 31266
refl 31266
law 31304
row 31302 31134 31303 31305
kc 1200 14564
= 7 31270
subst 31308 31266 31167 31297 31302
row 31307 31134 31293 31309
kc 1197 14564
mp 31293 31292 31307
row 31311 31134 31274 31312
kc 1200 14568
mp 31274 31269 31311
row 31314 31134 31280 31315
kc 1197 14568
row 31317 31134 996 1195
kc 1200 14571
s 16678
* 31320 134
+ 31321 7
= 31322 137
imp 31323 16
all 31324
imp 31325 16
+ 31321 28
+ 31327 7
= 31328 955
imp 31329 16
all 31330
imp 31331 16
imp 572 31332
imp 31326 31333
all 31334
all 31335
all 31336
spec 995 899 31317
row 31319 31134 31337 31338
kc 1197 14571
+ 31151 7
= 31341 31151
imp 31342 16
all 31343
imp 31344 16
+ 31151 28
+ 31346 7
+ 31151 8
= 31347 31348
imp 31349 16
all 31350
imp 31351 16
imp 572 31352
imp 31345 31353
all 31354
all 31355
spec 31336 899 31319
row 31340 31134 31356 31357
kc 1200 14574
+ 31171 7
= 31360 31171
imp 31361 16
all 31362
imp 31363 16
+ 31171 8
= 31258 31365
imp 31366 16
all 31367
imp 31368 16
imp 31067 31369
imp 31364 31370
all 31371
spec 31355 758 31340
row 31359 31134 31372 31373
kc 1197 14574
+ 31137 7
= 31376 31137
imp 31377 16
all 31378
imp 31379 16
imp 898 31279
imp 31380 31381
spec 31371 892 31359
row 31375 31134 31382 31383
kc 1200 14576
row 31385 31134 1024 1195
kc 1197 14576
spec 1023 899 31385
row 31387 31134 31380 31388
kc 1200 14579
mp 31380 31375 31387
row 31390 31134 31381 31391
kc 1197 14579
row 31393 31134 898 1195
kc 1200 14582
mp 898 31390 31393
row 31395 31134 31279 31396
kc 1197 14582
mp 31279 31314 31395
row 31398 31134 31237 31399
kc 1200 14593
mp 31237 31232 31398
row 31401 31134 31243 31402
kc 1197 14593
row 31404 31134 1005 1195
kc 1200 14597
+ 31151 30668
+ 31407 7
= 31408 28
imp 31409 16
all 31410
imp 31411 16
= 31408 8
imp 31413 16
all 31414
imp 31415 16
imp 572 31416
imp 31412 31417
all 31418
all 31419
spec 1004 27607 31404
row 31406 31134 31420 31421
kc 1197 14597
= 31222 31175
imp 31424 16
all 31425
imp 31426 16
+ 31175 7
= 31428 8
imp 31429 16
all 31430
imp 31431 16
imp 31432 31226
imp 31427 31433
all 31434
spec 31419 902 31406
row 31423 31134 31435 31436
kc 1200 14600
= 31238 31196
imp 31439 16
all 31440
imp 31441 16
+ 31196 7
= 31443 31197
imp 31444 16
all 31445
imp 31446 16
imp 31447 31242
imp 31442 31448
spec 31434 903 31423
row 31438 31134 31449 31450
kc 1197 14600
row 31452 31134 1005 1195
kc 1200 14606
spec 1004 27607 31452
row 31454 31134 31420 31455
kc 1197 14606
* 29824 758
= 31222 31458
imp 31459 16
all 31460
imp 31461 16
+ 31458 7
= 31463 8
imp 31464 16
all 31465
imp 31466 16
imp 31467 31226
imp 31462 31468
all 31469
spec 31419 27623 31454
row 31457 31134 31470 31471
kc 1200 14610
* 894 356
= 31238 31474
imp 31475 16
all 31476
imp 31477 16
+ 31474 7
= 31479 31196
imp 31480 16
all 31481
imp 31482 16
imp 31483 31442
imp 31478 31484
spec 31469 902 31457
row 31473 31134 31485 31486
kc 1197 14610
row 31488 31134 1008 1195
kc 1200 14615
= 31233 7
imp 31491 31226
all 31492
spec 1007 27607 31488
row 31490 31134 31493 31494
kc 1197 14615
= 27607 27623
imp 31497 31478
spec 31492 27623 31490
row 31496 31134 31498 31499
kc 1200 14622
= 27623 27607
mulS 892 8
law 31503
row 31501 31134 31502 31504
kc 1197 14622
= 27623 27623
refl 27623
law 31508
row 31506 31134 31507 31509
kc 1200 14626
= 7 31474
subst 31512 27623 27607 31501 31506
row 31511 31134 31497 31513
kc 1197 14626
mp 31497 31496 31511
row 31515 31134 31478 31516
kc 1200 14628
mp 31478 31473 31515
row 31518 31134 31484 31519
kc 1197 14628
row 31521 31134 985 1195
kc 1200 14631
+ 31320 7
= 31524 137
imp 31525 16
all 31526
imp 31527 16
* 31320 28
+ 31529 7
= 31530 503
imp 31531 16
all 31532
imp 31533 16
imp 572 31534
imp 31528 31535
all 31536
all 31537
all 31538
spec 984 892 31521
row 31523 31134 31539 31540
kc 1197 14631
= 30669 30668
imp 31543 16
all 31544
imp 31545 16
* 30668 28
+ 31547 7
* 30668 8
= 31548 31549
imp 31550 16
all 31551
imp 31552 16
imp 572 31553
imp 31546 31554
all 31555
all 31556
spec 31538 892 31523
row 31542 31134 31557 31558
kc 1200 14634
= 29825 29824
imp 31561 16
all 31562
imp 31563 16
* 29824 8
= 31463 31565
imp 31566 16
all 31567
imp 31568 16
imp 22441 31569
imp 31564 31570
all 31571
spec 31556 20 31542
row 31560 31134 31572 31573
kc 1197 14634
= 29846 894
imp 31576 16
all 31577
imp 31578 16
imp 361 31483
imp 31579 31580
spec 31571 7 31560
row 31575 31134 31581 31582
kc 1200 14637
row 31584 31134 1024 1195
kc 1197 14637
spec 1023 892 31584
row 31586 31134 31579 31587
kc 1200 14640
mp 31579 31575 31586
row 31589 31134 31580 31590
kc 1197 14640
row 31592 31134 361 1195
kc 1200 14644
mp 361 31589 31592
row 31594 31134 31483 31595
kc 1197 14644
mp 31483 31518 31594
row 31597 31134 31442 31598
kc 1200 14647
mp 31442 31438 31597
row 31600 31134 31448 31601
kc 1197 14647
cc 31446 31134
row 31603 31604 31446 1195
kc 1200 14650
= 903 903
imp 31607 16
spec 31445 28 31603
row 31606 31604 31608 31609
kc 1197 14650
refl 903
law 31612
row 31611 31604 31607 31613
kc 1200 14653
mp 31607 31606 31611
row 31615 31604 16 31616
kc 1197 14653
intro 31615
row 31618 31134 31447 31619
kc 1200 14657
mp 31447 31600 31618
row 31621 31134 31242 31622
kc 1197 14657
mp 31242 31401 31621
row 31624 31134 31201 31625
kc 1200 14659
mp 31201 31195 31624
row 31627 31134 31207 31628
kc 1197 14659
row 31630 31134 1008 1195
kc 1200 14662
= 31197 7
imp 31633 31185
all 31634
spec 1007 903 31630
row 31632 31134 31635 31636
kc 1197 14662
= 903 900
imp 31639 31206
spec 31634 900 31632
row 31638 31134 31640 31641
kc 1200 14665
row 31643 31134 901 1195
kc 1197 14665
= 900 900
refl 900
law 31647
row 31645 31134 31646 31648
kc 1200 14668
= 134 900
= 7 31138
subst 31652 900 134 31643 31645
row 31650 31134 31651 31653
kc 1197 14668
row 31655 31134 904 1195
kc 1200 14671
subst 31633 134 900 31650 31655
row 31657 31134 31639 31658
kc 1197 14671
mp 31639 31638 31657
row 31660 31134 31206 31661
kc 1200 14675
mp 31206 31627 31660
row 31663 31134 31144 31664
kc 1197 14675
mp 31144 31136 31663
row 31666 31134 16 31667
kc 1200 14678
imp 361 16
intro 31666
row 31669 31133 31670 31671
kc 1197 14678
row 31673 31133 921 1195
kc 1200 14680
spec 920 7 31673
row 31675 31133 920 31676
kc 1197 14680
imp 31129 361
spec 919 8 31675
row 31678 31133 31679 31680
kc 1200 14683
row 31682 31133 31129 1195
kc 1197 14683
mp 31129 31678 31682
row 31684 31133 361 31685
kc 1200 14686
mp 361 31669 31684
row 31687 31133 16 31688
kc 1197 14686
imp 31129 16
intro 31687
row 31690 31132 31691 31692
kc 1200 14689
dne 31690
row 31694 31132 908 31695
kc 1197 14689
intro 31694
row 31697 31131 909 31698
kc 1200 14692
intro 31697
row 31700 31130 910 31701
kc 1197 14692
intro 31700
row 31703 1138 911 31704
kc 1200 14695
gen 31703
row 31706 1138 912 31707
kc 1197 14695
gen 31706
row 31709 1138 913 31710
kc 1200 14697
gen 31709
row 31712 1138 914 31713
kc 1197 14697
gen 31712
row 31715 1138 915 31716
kc 1200 14700
gen 31715
row 31718 1138 916 31719
kc 1197 14700
gen 31718
row 31721 1138 917 31722
kc 1200 14702
mp 917 31124 31721
row 31724 1138 1210 31725
kc 1197 14702
imp 921 1210
intro 31724
row 31727 1137 31728 31729
kc 1200 14705
cc 918 1137
row 31731 31732 937 1195
kc 1197 14705
spec 936 7 31731
row 31734 31732 936 31735
kc 1200 14708
imp 228 16
imp 31738 372
imp 908 31739
spec 935 8 31734
row 31737 31732 31740 31741
kc 1197 14708
row 31743 31732 940 1195
kc 1200 14711
spec 939 8 31743
row 31745 31732 28673 31746
kc 1197 14711
spec 28672 7 31745
row 31748 31732 938 31749
kc 1200 14713
row 31751 31732 918 1195
kc 1197 14713
mp 918 31748 31751
row 31753 31732 908 31754
kc 1200 14727
mp 908 31737 31753
row 31756 31732 31739 31757
kc 1197 14727
cc 228 31732
row 31759 31760 918 1195
kc 1200 14731
row 31762 31760 1008 1195
kc 1197 14731
spec 1007 8 31762
row 31764 31760 24636 31765
kc 1200 14735
spec 24635 7 31764
row 31767 31760 1006 31768
kc 1197 14735
row 31770 31760 228 1195
kc 1200 14737
row 31772 31760 18667 18669
kc 1197 14737
subst 228 7 8 31770 31772
row 31774 31760 472 31775
kc 1200 14740
mp 472 31767 31774
row 31777 31760 572 31778
kc 1197 14740
mp 572 31759 31777
row 31780 31760 16 31781
kc 1200 14743
intro 31780
row 31783 31732 31738 31784
kc 1197 14743
mp 31738 31756 31783
row 31786 31732 372 31787
kc 1200 14746
intro 31786
row 31789 1137 919 31790
kc 1197 14746
gen 31789
row 31792 1137 920 31793
kc 1200 14749
gen 31792
row 31795 1137 921 31796
kc 1197 14749
mp 921 31727 31795
row 31798 1137 1210 31799
kc 1200 14752
imp 928 1210
intro 31798
row 31801 1136 31802 31803
kc 1197 14752
cc 652 1136
row 31805 31806 942 1195
kc 1200 14755
spec 941 7 31805
row 31808 31806 941 31809
kc 1197 14755
cc 58 31806
row 31811 31812 945 1195
kc 1200 14758
spec 944 1 31811
row 31814 31812 18583 31815
kc 1197 14758
spec 18582 7 31814
row 31817 31812 18582 31818
kc 1200 14762
row 31820 31812 652 1195
kc 1197 14762
mp 652 31817 31820
row 31822 31812 18581 31823
kc 1200 14765
row 31825 31812 58 1195
kc 1197 14765
row 31827 31812 18667 18669
kc 1200 14768
subst 228 7 1 31825 31827
row 31829 31812 18580 31830
kc 1197 14768
mp 18580 31822 31829
row 31832 31812 16 31833
kc 1200 14771
intro 31832
row 31835 31806 644 31836
kc 1197 14771
mp 644 31808 31835
row 31838 31806 926 31839
kc 1200 14774
intro 31838
row 31841 1136 927 31842
kc 1197 14774
gen 31841
row 31844 1136 928 31845
kc 1200 14778
mp 928 31801 31844
row 31847 1136 1210 31848
kc 1197 14778
imp 932 1210
intro 31847
row 31850 1135 31851 31852
kc 1200 14781
cc 572 1135
cc 908 31855
cc 933 31856
row 31854 31857 951 1195
kc 1197 14781
spec 950 8 31854
row 31859 31857 22650 31860
kc 1200 14783
row 31862 31857 1005 1195
kc 1197 14783
spec 1004 20 31862
row 31864 31857 22430 31865
kc 1200 14786
spec 22429 7 31864
row 31867 31857 22559 31868
kc 1197 14786
imp 908 22649
imp 361 31871
spec 22558 8 31867
row 31870 31857 31872 31873
kc 1200 14789
row 31875 31857 937 1195
kc 1197 14789
imp 881 22441
imp 1000 31878
all 31879
spec 936 8 31875
row 31877 31857 31880 31881
kc 1200 14802
spec 31879 7 31877
row 31883 31857 935 31884
kc 1197 14802
row 31886 31857 572 1195
kc 1200 14807
mp 572 31883 31886
row 31888 31857 934 31889
kc 1197 14807
row 31891 31857 933 1195
kc 1200 14809
mp 933 31888 31891
row 31893 31857 361 31894
kc 1197 14809
mp 361 31870 31893
row 31896 31857 31871 31897
kc 1200 14812
row 31899 31857 908 1195
kc 1197 14812
mp 908 31896 31899
row 31901 31857 22649 31902
kc 1200 14815
mp 22649 31859 31901
row 31904 31857 16 31905
kc 1197 14815
intro 31904
row 31907 31856 20691 31908
kc 1200 14818
dne 31907
row 31910 31856 472 31911
kc 1197 14818
intro 31910
row 31913 31855 929 31914
kc 1200 14821
intro 31913
row 31916 1135 930 31917
kc 1197 14821
gen 31916
row 31919 1135 931 31920
kc 1200 14825
gen 31919
row 31922 1135 932 31923
kc 1197 14825
mp 932 31850 31922
row 31925 1135 1210 31926
kc 1200 14827
imp 937 1210
intro 31925
row 31928 1134 31929 31930
kc 1197 14827
cc 572 1134
cc 933 31933
cc 31670 31934
row 31932 31935 572 1195
kc 1200 14830
imp 18992 16
cc 965 1134
cc 20864 31939
cc 31938 31940
cc 569 31941
row 31937 31942 31938 1195
kc 1197 14830
cc 31938 31942
cc 644 31945
row 31944 31946 31938 1195
kc 1200 14833
cc 31938 31946
row 31948 31949 942 1195
kc 1197 14833
spec 941 7 31948
row 31951 31949 941 31952
kc 1200 14836
row 31954 31949 644 1195
kc 1197 14836
mp 644 31951 31954
row 31956 31949 926 31957
kc 1200 14839
= 893 137
imp 31960 16
all 31961
imp 31962 16
imp 31963 16
= 955 28
cc 974 1134
cc 20887 31966
cc 31964 31967
cc 31965 31968
cc 31964 31969
cc 19455 31970
cc 31964 31971
cc 923 31972
row 31959 31973 31964 1195
kc 1197 14839
cc 31962 31973
row 31975 31976 31962 1195
kc 1200 14842
spec 31961 7 31975
row 31978 31976 18990 31979
kc 1197 14842
row 31981 31976 31965 1195
kc 1200 14845
= 955 955
refl 955
law 31985
row 31983 31976 31984 31986
kc 1197 14845
= 28 955
= 7 147
subst 31990 955 28 31981 31983
row 31988 31976 31989 31991
kc 1200 14847
row 31993 31976 25166 25168
kc 1197 14847
subst 363 28 955 31988 31993
row 31995 31976 31965 31996
kc 1200 14850
row 31998 31976 923 1195
kc 1197 14850
row 32000 31976 20790 20792
kc 1200 14853
subst 204 8 922 31998 32000
row 32002 31976 26866 32003
kc 1197 14853
row 32005 31976 1097 1195
kc 1200 14856
spec 1096 137 32005
row 32007 31976 13018 32008
kc 1197 14856
spec 13017 7 32007
row 32010 31976 21420 32011
kc 1200 14858
+ 2 961
= 32014 32014
refl 32014
law 32016
row 32013 31976 32015 32017
kc 1197 14858
+ 2 13224
= 32014 32020
+ 2 13042
= 32022 14
subst 32023 961 13224 32010 32013
row 32019 31976 32021 32024
kc 1200 14861
row 32026 31976 1084 1195
kc 1197 14861
+ 134 811
+ 8 13259
= 32029 32030
all 32031
all 32032
spec 1083 137 32026
row 32028 31976 32033 32034
kc 1200 14864
+ 133 14
+ 2 970
= 32037 32038
all 32039
spec 32032 2 32028
row 32036 31976 32040 32041
kc 1197 14864
+ 137 14
= 32044 32014
spec 32039 7 32036
row 32043 31976 32045 32046
kc 1200 14868
= 32044 32020
+ 133 1242
= 32050 7
subst 32051 32014 32020 32019 32043
row 32048 31976 32049 32052
kc 1197 14868
row 32054 31976 1097 1195
kc 1200 14870
spec 1096 7 32054
row 32056 31976 1096 32057
kc 1197 14870
spec 1095 2 32056
row 32059 31976 1455 32060
kc 1200 14873
row 32062 31976 29405 29407
kc 1197 14873
row 32064 31976 29411 29413
kc 1200 14876
subst 29417 15187 7 32062 32064
row 32066 31976 29416 32067
kc 1197 14876
row 32069 31976 29421 29423
kc 1200 14879
subst 29427 29410 922 32066 32069
row 32071 31976 29426 32072
kc 1197 14879
row 32074 31976 29387 29389
kc 1200 14882
subst 29393 1454 922 32071 32074
row 32076 31976 29374 32077
kc 1197 14882
subst 29368 1454 14 32059 32076
row 32079 31976 29436 32080
kc 1200 14886
+ 137 922
= 32083 32083
refl 32083
law 32085
row 32082 31976 32084 32086
kc 1197 14886
= 32083 32044
+ 133 20
= 32090 970
subst 32091 922 14 32079 32082
row 32088 31976 32089 32092
kc 1200 14888
= 32083 32020
= 32090 7
subst 32096 32044 32020 32048 32088
row 32094 31976 32095 32097
kc 1197 14888
row 32099 31976 32084 32086
kc 1200 14891
= 32020 32083
= 7 32090
subst 32103 32083 32020 32094 32099
row 32101 31976 32102 32104
kc 1197 14891
row 32106 31976 1097 1195
kc 1200 14894
spec 1096 137 32106
row 32108 31976 13018 32109
kc 1197 14894
spec 13017 7 32108
row 32111 31976 21420 32112
kc 1200 14897
row 32114 31976 32015 32017
kc 1197 14897
subst 32023 961 13224 32111 32114
row 32116 31976 32021 32117
kc 1200 14900
row 32119 31976 1094 1195
kc 1197 14900
spec 1093 2 32119
row 32121 31976 2147 32122
kc 1200 14903
+ 2 133
+ 32125 7
= 32126 32038
all 32127
spec 2146 137 32121
row 32124 31976 32128 32129
kc 1197 14903
+ 2 137
+ 32132 7
= 32133 32014
spec 32127 7 32124
row 32131 31976 32134 32135
kc 1200 14906
= 32133 32020
+ 32125 8
= 32139 7
subst 32140 32014 32020 32116 32131
row 32137 31976 32138 32141
kc 1197 14906
row 32143 31976 1097 1195
kc 1200 14910
spec 1096 137 32143
row 32145 31976 13018 32146
kc 1197 14910
= 29228 32132
spec 13017 2 32145
row 32148 31976 32149 32150
kc 1200 14914
row 32152 31976 20936 20938
kc 1197 14914
s 20935
= 32155 32155
refl 32155
law 32157
row 32154 31976 32156 32158
kc 1200 14916
= 32155 758
s 23456
= 32162 922
subst 32163 20935 137 32152 32154
row 32160 31976 32161 32164
kc 1197 14916
= 29228 32155
addS 137 1
law 32168
row 32166 31976 32167 32169
kc 1200 14919
= 29228 758
= 29211 7
subst 32173 32155 758 32160 32166
row 32171 31976 32172 32174
kc 1197 14919
= 29228 29228
refl 29228
law 32178
row 32176 31976 32177 32179
kc 1200 14922
= 758 29228
= 7 29211
subst 32183 29228 758 32171 32176
row 32181 31976 32182 32184
kc 1197 14922
= 758 32132
= 892 7
subst 32188 29228 32132 32148 32181
row 32186 31976 32187 32189
kc 1200 14925
= 863 863
refl 863
law 32193
row 32191 31976 32192 32194
kc 1197 14925
= 863 32133
+ 892 8
= 32198 1067
subst 32199 758 32132 32186 32191
row 32196 31976 32197 32200
kc 1200 14928
= 863 32020
= 32198 7
subst 32204 32133 32020 32137 32196
row 32202 31976 32203 32205
kc 1197 14928
= 863 32083
subst 32204 32020 32083 32101 32202
row 32207 31976 32208 32209
kc 1200 14932
= 863 955
= 32198 970
subst 32213 922 8 32002 32207
row 32211 31976 32212 32214
kc 1197 14932
subst 32204 955 28 31995 32211
row 32216 31976 18989 32217
kc 1200 14935
mp 18989 31978 32216
row 32219 31976 16 32220
kc 1197 14935
intro 32219
row 32222 31973 31963 32223
kc 1200 14937
mp 31963 31959 32222
row 32225 31973 16 32226
kc 1197 14937
intro 32225
row 32228 31972 924 32229
kc 1200 14940
gen 32228
row 32231 31949 925 32232
kc 1197 14940
mp 925 31956 32231
row 32234 31949 16 32235
kc 1200 14943
imp 31938 16
intro 32234
row 32237 31946 32238 32239
kc 1197 14943
dne 32237
row 32241 31946 18992 32242
kc 1200 14946
mp 18992 31944 32241
row 32244 31946 16 32245
kc 1197 14946
intro 32244
row 32247 31945 19813 32248
kc 1200 14949
cc 58 31945
row 32250 32251 31938 1195
kc 1197 14949
cc 31938 32251
row 32253 32254 20864 1195
kc 1200 14952
row 32256 32254 569 1195
kc 1197 14952
row 32258 32254 58 1195
kc 1200 14955
row 32260 32254 18667 18669
kc 1197 14955
subst 228 7 1 32258 32260
row 32262 32254 18580 32263
kc 1200 14958
row 32265 32254 20903 20905
kc 1197 14958
row 32267 32254 23159 23161
kc 1200 14961
subst 23179 20902 28 32265 32267
row 32269 32254 23178 32270
kc 1197 14961
= 28 568
= 137 961
subst 32274 1 7 32262 32269
row 32272 32254 32273 32275
kc 1200 14965
subst 20641 568 8 32256 32272
row 32277 32254 1069 32278
kc 1197 14965
mp 1069 32253 32277
row 32280 32254 16 32281
kc 1200 14968
intro 32280
row 32283 32251 32238 32284
kc 1197 14968
dne 32283
row 32286 32251 18992 32287
kc 1200 14971
mp 18992 32250 32286
row 32289 32251 16 32290
kc 1197 14971
intro 32289
row 32292 31945 644 32293
kc 1200 14974
mp 644 32247 32292
row 32295 31945 16 32296
kc 1197 14974
intro 32295
row 32298 31942 32238 32299
kc 1200 14977
dne 32298
row 32301 31942 18992 32302
kc 1197 14977
mp 18992 31937 32301
row 32304 31942 16 32305
kc 1200 14980
intro 32304
row 32307 31941 570 32308
kc 1197 14980
gen 32307
row 32310 31935 571 32311
kc 1200 14983
mp 571 31932 32310
row 32313 31935 16 32314
kc 1197 14983
imp 31670 16
intro 32313
row 32316 31934 32317 32318
kc 1200 14986
dne 32316
row 32320 31934 361 32321
kc 1197 14986
intro 32320
row 32323 31933 934 32324
kc 1200 14990
intro 32323
row 32326 1134 935 32327
kc 1197 14990
gen 32326
row 32329 1134 936 32330
kc 1200 15009
gen 32329
row 32332 1134 937 32333
kc 1197 15009
mp 937 31928 32332
row 32335 1134 1210 32336
kc 1200 15015
imp 940 1210
intro 32335
row 32338 1133 32339 32340
kc 1197 15015
imp 1018 16
imp 32343 815
all 32344
= 811 356
imp 32346 16
all 32347
imp 32348 16
imp 31670 32349
all 32350
imp 939 32351
all 32352
imp 32353 940
imp 32345 32354
ind 939
row 32342 1133 32355 32356
kc 1200 15019
imp 815 16
cc 32343 1133
cc 32359 32360
row 32358 32361 32343 1195
kc 1197 15019
row 32363 32361 1019 1195
kc 1200 15021
spec 1018 7 32363
row 32365 32361 1018 32366
kc 1197 15021
mp 1018 32358 32365
row 32368 32361 16 32369
kc 1200 15024
imp 32359 16
intro 32368
row 32371 32360 32372 32373
kc 1197 15024
dne 32371
row 32375 32360 815 32376
kc 1200 15027
intro 32375
row 32378 1133 32344 32379
kc 1197 15027
gen 32378
row 32381 1133 32345 32382
kc 1200 15030
mp 32345 32342 32381
row 32384 1133 32354 32385
kc 1197 15030
imp 32349 16
cc 28673 1133
cc 31670 32389
cc 32388 32390
cc 644 32391
row 32387 32392 32388 1195
kc 1200 15033
cc 32388 32392
row 32394 32395 942 1195
kc 1197 15033
spec 941 7 32394
row 32397 32395 941 32398
kc 1200 15037
row 32400 32395 644 1195
kc 1197 15037
mp 644 32397 32400
row 32402 32395 926 32403
kc 1200 15040
= 568 758
imp 32406 16
all 32407
imp 32408 16
imp 32409 16
imp 22437 16
imp 32411 30628
all 32412
cc 32413 1133
cc 31938 32414
cc 32410 32415
cc 19455 32416
cc 32410 32417
cc 923 32418
row 32405 32419 32410 1195
kc 1197 15040
row 32421 32419 923 1195
kc 1200 15042
row 32423 32419 20790 20792
kc 1197 15042
subst 204 8 922 32421 32423
row 32425 32419 26866 32426
kc 1200 15071
row 32428 32419 954 1195
kc 1197 15071
spec 953 7 32428
row 32430 32419 953 32431
kc 1200 15091
imp 22378 762
spec 952 28 32430
row 32433 32419 32434 32435
kc 1197 15091
row 32437 32419 32413 1195
kc 1200 15107
spec 32412 7 32437
row 32439 32419 28672 32440
kc 1197 15107
cc 1000 32419
row 32442 32443 31938 1195
kc 1200 15109
row 32445 32443 923 1195
kc 1197 15109
row 32447 32443 20790 20792
kc 1200 15120
subst 204 8 922 32445 32447
row 32449 32443 26866 32450
kc 1197 15120
row 32452 32443 954 1195
kc 1200 15123
imp 22437 30522
all 32455
spec 953 28 32452
row 32454 32443 32456 32457
kc 1197 15123
= 863 20
imp 32460 16
all 32461
imp 32462 16
imp 1000 32463
spec 32455 7 32454
row 32459 32443 32464 32465
kc 1200 15126
row 32467 32443 1000 1195
kc 1197 15126
mp 1000 32459 32467
row 32469 32443 32463 32470
kc 1200 15129
subst 19200 922 8 32449 32469
row 32472 32443 18992 32473
kc 1197 15129
mp 18992 32442 32472
row 32475 32443 16 32476
kc 1200 15135
intro 32475
row 32478 32419 22736 32479
kc 1197 15135
mp 22736 32439 32478
row 32481 32419 22378 32482
kc 1200 15137
mp 22378 32433 32481
row 32484 32419 762 32485
kc 1197 15137
= 811 892
imp 32488 16
all 32489
imp 32490 16
subst 32491 922 8 32425 32484
row 32487 32419 32409 32492
kc 1200 15139
mp 32409 32405 32487
row 32494 32419 16 32495
kc 1197 15139
intro 32494
row 32497 32418 924 32498
kc 1200 15142
gen 32497
row 32500 32395 925 32501
kc 1197 15142
mp 925 32402 32500
row 32503 32395 16 32504
kc 1200 15144
imp 32388 16
intro 32503
row 32506 32392 32507 32508
kc 1197 15144
dne 32506
row 32510 32392 32349 32511
kc 1200 15147
mp 32349 32387 32510
row 32513 32392 16 32514
kc 1197 15147
intro 32513
row 32516 32391 19813 32517
kc 1200 15149
cc 58 32391
row 32519 32520 32388 1195
kc 1197 15149
row 32522 32520 58 1195
kc 1200 15152
row 32524 32520 18667 18669
kc 1197 15152
subst 228 7 1 32522 32524
row 32526 32520 18580 32527
kc 1200 15157
row 32529 32520 1019 1195
kc 1197 15157
= 1014 356
imp 32532 16
all 32533
imp 32534 16
spec 1018 20 32529
row 32531 32520 32535 32536
kc 1200 15161
= 811 758
imp 32539 16
all 32540
imp 32541 16
subst 32542 1 7 32526 32531
row 32538 32520 32349 32543
kc 1197 15161
mp 32349 32519 32538
row 32545 32520 16 32546
kc 1200 15163
intro 32545
row 32548 32391 644 32549
kc 1197 15163
mp 644 32516 32548
row 32551 32391 16 32552
kc 1200 15165
intro 32551
row 32554 32390 32507 32555
kc 1197 15165
dne 32554
row 32557 32390 32349 32558
kc 1200 15167
intro 32557
row 32560 32389 32350 32561
kc 1197 15167
cc 939 1133
gen 32560
row 32563 32564 32351 32565
kc 1200 15170
intro 32563
row 32567 1133 32352 32568
kc 1197 15170
gen 32567
row 32570 1133 32353 32571
kc 1200 15172
mp 32353 32384 32570
row 32573 1133 940 32574
kc 1197 15172
mp 940 32338 32573
row 32576 1133 1210 32577
kc 1200 15175
imp 942 1210
intro 32576
row 32579 1132 32580 32581
kc 1197 15175
imp 19893 16
= 1 922
imp 32585 16
all 32586
imp 32587 16
imp 32584 32588
= 922 1
imp 32590 16
= 20 922
imp 32592 16
all 32593
imp 32594 16
imp 32591 32595
imp 941 32596
all 32597
imp 32598 942
imp 32589 32599
ind 941
row 32583 1132 32600 32601
kc 1200 15177
imp 32588 16
cc 32584 1132
cc 32604 32605
row 32603 32606 32584 1195
kc 1197 15177
row 32608 32606 19893 19922
kc 1200 15180
mp 19893 32603 32608
row 32610 32606 16 32611
kc 1197 15180
imp 32604 16
intro 32610
row 32613 32605 32614 32615
kc 1200 15185
dne 32613
row 32617 32605 32588 32618
kc 1197 15185
intro 32617
row 32620 1132 32589 32621
kc 1200 15191
mp 32589 32583 32620
row 32623 1132 32599 32624
kc 1197 15191
cc 941 1132
cc 32591 32627
cc 32594 32628
row 32626 32629 32594 1195
kc 1200 15196
= 922 922
imp 32632 16
spec 32593 7 32626
row 32631 32629 32633 32634
kc 1197 15196
refl 922
law 32637
row 32636 32629 32632 32638
kc 1200 15199
mp 32632 32631 32636
row 32640 32629 16 32641
kc 1197 15199
intro 32640
row 32643 32628 32595 32644
kc 1200 15202
intro 32643
row 32646 32627 32596 32647
kc 1197 15202
intro 32646
row 32649 1132 32597 32650
kc 1200 15205
gen 32649
row 32652 1132 32598 32653
kc 1197 15205
mp 32598 32623 32652
row 32655 1132 942 32656
kc 1200 15208
mp 942 32579 32655
row 32658 1132 1210 32659
kc 1197 15208
imp 945 1210
intro 32658
row 32661 1131 32662 32663
kc 1200 15211
cc 361 1131
cc 472 32666
row 32665 32667 951 1195
kc 1197 15211
spec 950 8 32665
row 32669 32667 22650 32670
kc 1200 15214
row 32672 32667 1005 1195
kc 1197 15214
spec 1004 20 32672
row 32674 32667 22430 32675
kc 1200 15218
spec 22429 7 32674
row 32677 32667 22559 32678
kc 1197 15218
spec 22558 8 32677
row 32680 32667 31872 32681
kc 1200 15221
row 32683 32667 361 1195
kc 1197 15221
mp 361 32680 32683
row 32685 32667 31871 32686
kc 1200 15230
row 32688 32667 1008 1195
kc 1197 15230
spec 1007 7 32688
row 32690 32667 1007 32691
kc 1200 15236
imp 228 908
spec 1006 8 32690
row 32693 32667 32694 32695
kc 1197 15236
row 32697 32667 472 1195
kc 1200 15240
row 32699 32667 20790 20792
kc 1197 15240
subst 204 8 7 32697 32699
row 32701 32667 228 32702
kc 1200 15242
mp 228 32693 32701
row 32704 32667 908 32705
kc 1197 15242
mp 908 32685 32704
row 32707 32667 22649 32708
kc 1200 15245
mp 22649 32669 32707
row 32710 32667 16 32711
kc 1197 15245
intro 32710
row 32713 32666 933 32714
kc 1200 15248
intro 32713
row 32716 1131 943 32717
kc 1197 15248
gen 32716
row 32719 1131 944 32720
kc 1200 15251
gen 32719
row 32722 1131 945 32723
kc 1197 15251
mp 945 32661 32722
row 32725 1131 1210 32726
kc 1200 15254
imp 951 1210
intro 32725
row 32728 1130 32729 32730
kc 1197 15254
cc 949 1130
cc 18560 32733
row 32732 32734 949 1195
kc 1200 15258
cc 22649 1130
cc 18560 32737
cc 946 32738
row 32736 32739 18560 1195
kc 1197 15258
nz 7
law 32742
row 32741 32739 32591 32743
kc 1200 15261
row 32745 32739 1073 1195
kc 1197 15261
+ 7 356
= 32748 1067
= 356 8
imp 32749 32750
all 32751
all 32752
spec 1072 922 32745
row 32747 32739 32753 32754
kc 1200 15263
+ 7 20
= 32757 15187
= 20 1
imp 32758 32759
all 32760
spec 32752 1 32747
row 32756 32739 32761 32762
kc 1197 15263
+ 8 922
= 32765 23317
imp 32766 32590
spec 32760 8 32756
row 32764 32739 32767 32768
kc 1200 15284
row 32770 32739 23318 23320
kc 1197 15284
row 32772 32739 23323 23325
kc 1200 15287
subst 23329 23317 8 32770 32772
row 32774 32739 23328 32775
kc 1197 15287
row 32777 32739 946 1195
kc 1200 15290
= 21 23317
+ 356 8
= 32781 7
subst 32782 8 23317 32774 32777
row 32779 32739 32780 32783
kc 1197 15290
row 32785 32739 1097 1195
kc 1200 15293
spec 1096 8 32785
row 32787 32739 10889 32788
kc 1197 15293
spec 10888 7 32787
row 32790 32739 1095 32791
kc 1200 15297
= 1347 1347
refl 1347
law 32795
row 32793 32739 32794 32796
kc 1197 15297
+ 2 1067
= 1347 32799
+ 2 112
= 32801 14
subst 32802 811 1067 32790 32793
row 32798 32739 32800 32803
kc 1200 15299
row 32805 32739 1094 1195
kc 1197 15299
spec 1093 2 32805
row 32807 32739 2147 32808
kc 1200 15302
+ 3792 7
= 32811 9833
all 32812
spec 2146 8 32807
row 32810 32739 32813 32814
kc 1197 15302
spec 32812 7 32810
row 32816 32739 2145 32817
kc 1200 15305
= 2144 32799
+ 3792 8
= 32821 7
subst 32822 1347 32799 32798 32816
row 32819 32739 32820 32823
kc 1197 15305
row 32825 32739 1097 1195
kc 1200 15308
spec 1096 8 32825
row 32827 32739 10889 32828
kc 1197 15308
spec 10888 2 32827
row 32830 32739 10893 32831
kc 1200 15311
row 32833 32739 23318 23320
kc 1197 15311
row 32835 32739 29281 29283
kc 1200 15314
subst 29288 23317 8 32833 32835
row 32837 32739 29286 32838
kc 1197 15314
row 32840 32739 29292 29294
kc 1200 15317
subst 29259 29280 20 32837 32840
row 32842 32739 29265 32843
kc 1197 15317
row 32845 32739 29300 29302
kc 1200 15319
subst 29306 84 20 32842 32845
row 32847 32739 29305 32848
kc 1197 15319
subst 27429 84 1242 32830 32847
row 32850 32739 29310 32851
kc 1200 15322
= 21 21
refl 21
law 32855
row 32853 32739 32854 32856
kc 1197 15322
= 21 2144
= 32781 1067
subst 32860 20 1242 32850 32853
row 32858 32739 32859 32861
kc 1200 15325
= 21 32799
subst 32782 2144 32799 32819 32858
row 32863 32739 32864 32865
kc 1197 15325
row 32867 32739 32854 32856
kc 1200 15329
= 32799 21
= 7 32781
subst 32871 21 32799 32863 32867
row 32869 32739 32870 32872
kc 1197 15329
row 32874 32739 1097 1195
kc 1200 15332
spec 1096 8 32874
row 32876 32739 10889 32877
kc 1197 15332
spec 10888 7 32876
row 32879 32739 1095 32880
kc 1200 15336
row 32882 32739 32794 32796
kc 1197 15336
subst 32802 811 1067 32879 32882
row 32884 32739 32800 32885
kc 1200 15338
row 32887 32739 1084 1195
kc 1197 15338
spec 1083 8 32887
row 32889 32739 9828 32890
kc 1200 15341
spec 9827 2 32889
row 32892 32739 9835 32893
kc 1197 15341
spec 9834 7 32892
row 32895 32739 1348 32896
kc 1200 15344
= 1346 32799
+ 28 1242
= 32900 7
subst 32901 1347 32799 32884 32895
row 32898 32739 32899 32902
kc 1197 15344
row 32904 32739 1097 1195
kc 1200 15347
spec 1096 7 32904
row 32906 32739 1096 32907
kc 1197 15347
spec 1095 2 32906
row 32909 32739 1455 32910
kc 1200 15350
row 32912 32739 29405 29407
kc 1197 15350
row 32914 32739 29411 29413
kc 1200 15354
subst 29417 15187 7 32912 32914
row 32916 32739 29416 32917
kc 1197 15354
row 32919 32739 29421 29423
kc 1200 15357
subst 29427 29410 922 32916 32919
row 32921 32739 29426 32922
kc 1197 15357
row 32924 32739 29387 29389
kc 1200 15359
subst 29393 1454 922 32921 32924
row 32926 32739 29374 32927
kc 1197 15359
subst 29368 1454 14 32909 32926
row 32929 32739 29436 32930
kc 1200 15362
= 32765 32765
refl 32765
law 32934
row 32932 32739 32933 32935
kc 1197 15362
= 32765 1346
+ 28 20
= 32939 568
subst 32940 922 14 32929 32932
row 32937 32739 32938 32941
kc 1200 15365
= 32765 32799
= 32939 7
subst 32945 1346 32799 32898 32937
row 32943 32739 32944 32946
kc 1197 15365
= 32765 21
subst 32945 32799 21 32869 32943
row 32948 32739 32949 32950
kc 1200 15368
subst 32945 21 23317 32779 32948
row 32952 32739 32766 32953
kc 1197 15368
mp 32766 32764 32952
row 32955 32739 32590 32956
kc 1200 15370
mp 32590 32741 32955
row 32958 32739 16 32959
kc 1197 15370
mp 16 32736 32958
row 32961 32739 16 32962
kc 1200 15373
intro 32961
row 32964 32738 947 32965
kc 1197 15373
gen 32964
row 32967 32734 948 32968
kc 1200 15376
mp 948 32732 32967
row 32970 32734 16 32971
kc 1197 15376
intro 32970
row 32973 32733 18693 32974
kc 1200 15379
dne 32973
row 32976 32733 16 32977
kc 1197 15379
intro 32976
row 32979 1130 950 32980
kc 1200 15382
gen 32979
row 32982 1130 951 32983
kc 1197 15382
mp 951 32728 32982
row 32985 1130 1210 32986
kc 1200 15385
imp 954 1210
intro 32985
row 32988 1129 32989 32990
kc 1197 15385
cc 572 1129
cc 30934 32993
row 32992 32994 572 1195
kc 1200 15388
imp 29345 16
cc 965 1129
cc 32997 32998
cc 569 32999
row 32996 33000 32997 1195
kc 1197 15388
cc 29344 33000
row 33002 33003 29344 1195
kc 1200 15393
spec 29343 7 33002
row 33005 33003 828 33006
kc 1197 15393
row 33008 33003 569 1195
kc 1200 15398
row 33010 33003 23076 23078
kc 1197 15398
subst 23082 568 8 33008 33010
row 33012 33003 23081 33013
kc 1200 15401
row 33015 33003 20790 20792
kc 1197 15401
subst 204 8 568 33012 33015
row 33017 33003 569 33018
kc 1200 15405
row 33020 33003 1084 1195
kc 1197 15405
spec 1083 7 33020
row 33022 33003 1083 33023
kc 1200 15407
spec 1082 2 33022
row 33025 33003 1349 33026
kc 1197 15407
+ 7 3792
+ 2 1066
= 33029 33030
spec 1348 28 33025
row 33028 33003 33031 33032
kc 1200 15410
row 33034 33003 1097 1195
kc 1197 15410
spec 1096 28 33034
row 33036 33003 21421 33037
kc 1200 15413
= 9809 3792
spec 21420 2 33036
row 33039 33003 33040 33041
kc 1197 15413
+ 7 9809
= 33044 33044
refl 33044
law 33046
row 33043 33003 33045 33047
kc 1200 15416
= 33044 33029
+ 8 29228
= 33051 811
subst 33052 9809 3792 33039 33043
row 33049 33003 33050 33053
kc 1197 15416
row 33055 33003 1094 1195
kc 1200 15419
spec 1093 7 33055
row 33057 33003 1093 33058
kc 1197 15419
= 22674 9825
all 33061
spec 1092 28 33057
row 33060 33003 33062 33063
kc 1200 15422
+ 1066 2
= 33066 33044
spec 33061 2 33060
row 33065 33003 33067 33068
kc 1197 15422
= 33066 33029
+ 563 2
= 33072 7
subst 33073 33044 33029 33049 33065
row 33070 33003 33071 33074
kc 1200 15425
= 33066 33030
subst 33073 33029 33030 33028 33070
row 33076 33003 33077 33078
kc 1197 15425
+ 1066 1
= 33081 1066
add0 1066
law 33083
row 33080 33003 33082 33084
kc 1200 15427
s 33081
= 33087 33087
refl 33087
law 33089
row 33086 33003 33088 33090
kc 1197 15427
s 1066
= 33087 33093
+ 563 1
s 33095
= 33096 922
subst 33097 33081 1066 33080 33086
row 33092 33003 33094 33098
kc 1200 15430
= 33066 33087
addS 1066 1
law 33102
row 33100 33003 33101 33103
kc 1197 15430
= 33066 33093
subst 33073 33087 33093 33092 33100
row 33105 33003 33106 33107
kc 1200 15449
= 33066 33066
refl 33066
law 33111
row 33109 33003 33110 33112
kc 1197 15449
= 33093 33066
= 7 33072
subst 33116 33066 33093 33105 33109
row 33114 33003 33115 33117
kc 1200 15458
row 33119 33003 1097 1195
kc 1197 15458
spec 1096 28 33119
row 33121 33003 21421 33122
kc 1200 15464
spec 21420 7 33121
row 33124 33003 10888 33125
kc 1197 15464
s 568
= 33128 33128
refl 33128
law 33130
row 33127 33003 33129 33131
kc 1200 15468
= 33128 33093
s 955
= 33135 922
subst 33136 568 1066 33124 33127
row 33133 33003 33134 33137
kc 1197 15468
= 33128 33066
= 33135 7
subst 33141 33093 33066 33114 33133
row 33139 33003 33140 33142
kc 1200 15470
= 33128 33030
subst 33141 33066 33030 33076 33139
row 33144 33003 33145 33146
kc 1197 15470
row 33148 33003 33129 33131
kc 1200 15473
= 33030 33128
= 7 33135
subst 33152 33128 33030 33144 33148
row 33150 33003 33151 33153
kc 1197 15473
row 33155 33003 1097 1195
kc 1200 15476
spec 1096 28 33155
row 33157 33003 21421 33158
kc 1197 15476
spec 21420 7 33157
row 33160 33003 10888 33161
kc 1200 15479
= 9833 9833
refl 9833
law 33165
row 33163 33003 33164 33166
kc 1197 15479
= 9833 33030
+ 2 955
= 33170 14
subst 33171 568 1066 33160 33163
row 33168 33003 33169 33172
kc 1200 15482
row 33174 33003 1094 1195
kc 1197 15482
spec 1093 2 33174
row 33176 33003 2147 33177
kc 1200 15486
all 32134
spec 2146 28 33176
row 33179 33003 33180 33181
kc 1197 15486
spec 32134 7 33179
row 33183 33003 32812 33184
kc 1200 15489
= 32811 33030
+ 32132 8
= 33188 7
subst 33189 9833 33030 33168 33183
row 33186 33003 33187 33190
kc 1197 15489
row 33192 33003 1097 1195
kc 1200 15492
spec 1096 28 33192
row 33194 33003 21421 33195
kc 1197 15492
spec 21420 2 33194
row 33197 33003 33040 33198
kc 1200 15498
row 33200 33003 20903 20905
kc 1197 15498
= 29287 29287
refl 29287
law 33204
row 33202 33003 33203 33205
kc 1200 15500
= 29287 356
= 32155 922
subst 33209 20902 28 33200 33202
row 33207 33003 33208 33210
kc 1197 15500
= 9809 29287
addS 28 1
law 33214
row 33212 33003 33213 33215
kc 1200 15506
= 9809 356
= 29228 7
subst 33219 29287 356 33207 33212
row 33217 33003 33218 33220
kc 1197 15506
= 9809 9809
refl 9809
law 33224
row 33222 33003 33223 33225
kc 1200 15512
= 356 9809
= 7 29228
subst 33229 9809 356 33217 33222
row 33227 33003 33228 33230
kc 1197 15512
= 356 3792
= 758 7
subst 33234 9809 3792 33197 33227
row 33232 33003 33233 33235
kc 1200 15514
= 357 357
refl 357
law 33239
row 33237 33003 33238 33240
kc 1197 15514
= 357 32811
+ 758 8
= 33244 1067
subst 33245 356 3792 33232 33237
row 33242 33003 33243 33246
kc 1200 15520
= 357 33030
= 33244 7
subst 33250 32811 33030 33186 33242
row 33248 33003 33249 33251
kc 1197 15520
= 357 33128
subst 33250 33030 33128 33150 33248
row 33253 33003 33254 33255
kc 1200 15524
= 33244 922
subst 33258 568 8 33017 33253
row 33257 33003 827 33259
kc 1197 15524
mp 827 33005 33257
row 33261 33003 16 33262
kc 1200 15530
intro 33261
row 33264 33000 29345 33265
kc 1197 15530
mp 29345 32996 33264
row 33267 33000 16 33268
kc 1200 15539
intro 33267
row 33270 32999 570 33271
kc 1197 15539
gen 33270
row 33273 32994 571 33274
kc 1200 15541
mp 571 32992 33273
row 33276 32994 16 33277
kc 1197 15541
intro 33276
row 33279 32993 30956 33280
kc 1200 15544
dne 33279
row 33282 32993 830 33283
kc 1197 15544
intro 33282
row 33285 1129 952 33286
kc 1200 15547
gen 33285
row 33288 1129 953 33289
kc 1197 15547
gen 33288
row 33291 1129 954 33292
kc 1200 15552
mp 954 32988 33291
row 33294 1129 1210 33295
kc 1197 15552
imp 969 1210
intro 33294
row 33297 1128 33298 33299
kc 1200 15559
cc 960 1128
cc 24395 33302
row 33301 33303 960 1195
kc 1197 15559
imp 974 16
= 986 149
imp 33307 16
all 33308
imp 33309 16
cc 33310 1128
cc 33306 33311
cc 957 33312
row 33305 33313 33306 1195
kc 1200 15564
cc 973 33313
row 33315 33316 973 1195
kc 1197 15564
spec 972 7 33315
row 33318 33316 963 33319
kc 1200 15566
row 33321 33316 1078 1195
kc 1197 15566
= 22925 811
= 12346 8
imp 33324 33325
all 33326
all 33327
spec 1077 961 33321
row 33323 33316 33328 33329
kc 1200 15574
= 13043 961
= 13042 137
imp 33332 33333
all 33334
spec 33327 28 33323
row 33331 33316 33335 33336
kc 1197 15574
+ 961 8
= 33339 112
imp 33340 962
spec 33334 8 33331
row 33338 33316 33341 33342
kc 1200 15577
row 33344 33316 957 1195
kc 1197 15577
row 33346 33316 1084 1195
kc 1200 15582
spec 1083 8 33346
row 33348 33316 9828 33349
kc 1197 15582
spec 9827 7 33348
row 33351 33316 1082 33352
kc 1200 15588
+ 8 13224
+ 7 563
= 33355 33356
spec 1081 137 33351
row 33354 33316 33357 33358
kc 1197 15588
row 33360 33316 1097 1195
kc 1200 15590
spec 1096 137 33360
row 33362 33316 13018 33363
kc 1197 15590
spec 13017 7 33362
row 33365 33316 21420 33366
kc 1200 15593
= 9825 9825
refl 9825
law 33370
row 33368 33316 33369 33371
kc 1197 15593
= 9825 33355
+ 28 13042
= 33375 568
subst 33376 961 13224 33365 33368
row 33373 33316 33374 33377
kc 1200 15595
row 33379 33316 1094 1195
kc 1197 15595
spec 1093 8 33379
row 33381 33316 10106 33382
kc 1200 15598
+ 28 970
= 22663 33385
all 33386
spec 10105 137 33381
row 33384 33316 33387 33388
kc 1197 15598
spec 33386 7 33384
row 33390 33316 33061 33391
kc 1200 15600
= 22674 33355
+ 624 8
= 33395 7
subst 33396 9825 33355 33373 33390
row 33393 33316 33394 33397
kc 1197 15600
= 22674 33356
subst 33396 33355 33356 33354 33393
row 33399 33316 33400 33401
kc 1200 15603
row 33403 33316 1097 1195
kc 1197 15603
spec 1096 137 33403
row 33405 33316 13018 33406
kc 1200 15605
spec 13017 8 33405
row 33408 33316 22216 33409
kc 1197 15605
= 956 956
refl 956
law 33413
row 33411 33316 33412 33414
kc 1200 15608
= 956 22674
+ 147 8
= 33418 1067
subst 33419 955 563 33408 33411
row 33416 33316 33417 33420
kc 1197 15608
= 956 33356
= 33418 7
subst 33424 22674 33356 33399 33416
row 33422 33316 33423 33425
kc 1200 15611
row 33427 33316 33412 33414
kc 1197 15611
= 33356 956
= 7 33418
subst 33431 956 33356 33422 33427
row 33429 33316 33430 33432
kc 1200 15613
row 33434 33316 1097 1195
kc 1197 15613
spec 1096 137 33434
row 33436 33316 13018 33437
kc 1200 15616
spec 13017 8 33436
row 33439 33316 22216 33440
kc 1197 15616
+ 7 955
= 33443 33443
refl 33443
law 33445
row 33442 33316 33444 33446
kc 1200 15619
= 33443 33356
+ 8 147
= 33450 811
subst 33451 955 563 33439 33442
row 33448 33316 33449 33452
kc 1197 15619
row 33454 33316 1094 1195
kc 1200 15622
spec 1093 7 33454
row 33456 33316 1093 33457
kc 1197 15622
+ 22402 7
= 33460 12990
all 33461
spec 1092 137 33456
row 33459 33316 33462 33463
kc 1200 15625
+ 13224 8
= 33466 33443
spec 33461 8 33459
row 33465 33316 33467 33468
kc 1197 15625
= 33466 33356
+ 22402 28
= 33472 7
subst 33473 33443 33356 33448 33465
row 33470 33316 33471 33474
kc 1200 15627
row 33476 33316 1097 1195
kc 1197 15627
spec 1096 137 33476
row 33478 33316 13018 33479
kc 1200 15629
spec 13017 7 33478
row 33481 33316 21420 33482
kc 1197 15629
= 33339 33339
refl 33339
law 33486
row 33484 33316 33485 33487
kc 1200 15632
= 33339 33466
+ 13042 28
= 33491 1066
subst 33492 961 13224 33481 33484
row 33489 33316 33490 33493
kc 1197 15632
= 33339 33356
= 33491 7
subst 33497 33466 33356 33470 33489
row 33495 33316 33496 33498
kc 1200 15634
= 33339 956
subst 33497 33356 956 33429 33495
row 33500 33316 33501 33502
kc 1197 15634
subst 33497 956 112 33344 33500
row 33504 33316 33340 33505
kc 1200 15637
mp 33340 33338 33504
row 33507 33316 962 33508
kc 1197 15637
mp 962 33318 33507
row 33510 33316 16 33511
kc 1200 15639
intro 33510
row 33513 33313 974 33514
kc 1197 15639
mp 974 33305 33513
row 33516 33313 16 33517
kc 1200 15642
intro 33516
row 33519 33312 958 33520
kc 1197 15642
gen 33519
row 33522 33303 959 33523
kc 1200 15644
mp 959 33301 33522
row 33525 33303 16 33526
kc 1197 15644
imp 24395 16
intro 33525
row 33528 33302 33529 33530
kc 1200 15647
dne 33528
row 33532 33302 965 33533
kc 1197 15647
intro 33532
row 33535 1128 966 33536
kc 1200 15650
gen 33535
row 33538 1128 967 33539
kc 1197 15650
gen 33538
row 33541 1128 968 33542
kc 1200 15652
gen 33541
row 33544 1128 969 33545
kc 1197 15652
mp 969 33297 33544
row 33547 1128 1210 33548
kc 1200 15656
imp 985 1210
intro 33547
row 33550 1127 33551 33552
kc 1197 15656
imp 979 16
cc 974 1127
cc 572 33556
cc 33555 33557
row 33554 33558 974 1195
kc 1200 15661
+ 284 7
= 33561 286
imp 33562 16
all 33563
imp 33564 16
imp 33565 16
= 13259 133
imp 33567 16
all 33568
imp 33569 16
cc 33570 1127
cc 965 33571
cc 33566 33572
cc 971 33573
row 33560 33574 33566 1195
kc 1197 15661
cc 33566 33574
row 33576 33577 965 1195
kc 1200 15663
+ 16713 7
= 33580 284
imp 33581 16
all 33582
imp 33583 16
imp 33584 16
= 22926 133
= 21310 134
imp 33587 16
all 33588
imp 33589 16
cc 33590 1127
cc 974 33591
cc 33585 33592
cc 33586 33593
cc 33585 33594
cc 962 33595
row 33579 33596 33585 1195
kc 1197 15663
cc 33583 33596
row 33598 33599 33583 1195
kc 1200 15668
+ 15533 540
+ 284 33602
= 33603 286
imp 33604 16
spec 33582 33602 33598
row 33601 33599 33605 33606
kc 1197 15668
row 33608 33599 33586 1195
kc 1200 15670
= 22926 22926
refl 22926
law 33612
row 33610 33599 33611 33613
kc 1197 15670
= 133 22926
= 7 22907
subst 33617 22926 133 33608 33610
row 33615 33599 33616 33618
kc 1200 15675
row 33620 33599 30848 30850
kc 1197 15675
subst 19084 133 22926 33615 33620
row 33622 33599 33586 33623
kc 1200 15681
row 33625 33599 962 1195
kc 1197 15681
= 961 961
refl 961
law 33629
row 33627 33599 33628 33630
kc 1200 15688
= 28 961
= 7 13042
subst 33634 961 28 33625 33627
row 33632 33599 33633 33635
kc 1197 15688
row 33637 33599 25166 25168
kc 1200 15690
subst 363 28 961 33632 33637
row 33639 33599 962 33640
kc 1197 15690
row 33642 33599 1084 1195
kc 1200 15693
+ 16945 811
+ 8 17502
= 33645 33646
all 33647
all 33648
spec 1083 15533 33642
row 33644 33599 33649 33650
kc 1197 15693
+ 302 12998
+ 302 7
+ 12997 33654
= 33653 33655
all 33656
spec 33648 13003 33644
row 33652 33599 33657 33658
kc 1200 15699
+ 13003 16945
+ 15533 33661
+ 15533 16945
+ 13003 33663
= 33662 33664
spec 33656 16945 33652
row 33660 33599 33665 33666
kc 1197 15699
+ 1049 33662
= 33669 33669
refl 33669
law 33671
row 33668 33599 33670 33672
kc 1200 15706
+ 1049 33664
= 33669 33675
+ 12997 16965
+ 302 33677
+ 16029 33678
= 33679 16032
subst 33680 33662 33664 33660 33668
row 33674 33599 33676 33681
kc 1197 15706
row 33683 33599 1094 1195
kc 1200 15711
+ 304 8
+ 33686 7
+ 304 811
= 33687 33688
all 33689
all 33690
spec 1093 1049 33683
row 33685 33599 33691 33692
kc 1197 15711
+ 16029 302
+ 33695 7
+ 16029 33654
= 33696 33697
all 33698
spec 33690 15533 33685
row 33694 33599 33699 33700
kc 1200 15713
+ 1049 15533
+ 33703 33661
= 33704 33669
spec 33698 33661 33694
row 33702 33599 33705 33706
kc 1197 15713
= 33704 33675
+ 33695 33677
= 33710 7
subst 33711 33669 33675 33674 33702
row 33708 33599 33709 33712
kc 1200 15716
row 33714 33599 1052 1195
kc 1197 15716
spec 1051 134 33714
row 33716 33599 13077 33717
kc 1200 15719
= 284 16945
spec 13076 137 33716
row 33719 33599 33720 33721
kc 1197 15719
+ 13003 284
= 33724 33724
refl 33724
law 33726
row 33723 33599 33725 33727
kc 1200 15724
= 33724 33661
+ 12997 16713
= 33731 12998
subst 33732 284 16945 33719 33723
row 33729 33599 33730 33733
kc 1197 15724
row 33735 33599 1052 1195
kc 1200 15730
spec 1051 134 33735
row 33737 33599 13077 33738
kc 1197 15730
spec 13076 7 33737
row 33740 33599 13081 33741
kc 1200 15732
+ 138 284
= 33744 33744
refl 33744
law 33746
row 33743 33599 33745 33747
kc 1197 15732
= 33744 33724
+ 264 16713
+ 7 16713
= 33751 33752
subst 33753 138 13003 33740 33743
row 33749 33599 33750 33754
kc 1200 15734
= 33744 33661
= 33751 7
subst 33758 33724 33661 33729 33749
row 33756 33599 33757 33759
kc 1197 15734
row 33761 33599 1048 1195
kc 1200 15737
spec 1047 134 33761
row 33763 33599 28812 33764
kc 1197 15737
* 263 811
+ 264 266
= 33767 33768
all 33769
spec 28811 7 33763
row 33766 33599 33770 33771
kc 1200 15739
* 134 13224
= 33774 33744
spec 33769 137 33766
row 33773 33599 33775 33776
kc 1197 15739
= 33774 33661
* 263 22402
= 33780 7
subst 33781 33744 33661 33756 33773
row 33778 33599 33779 33782
kc 1200 15742
+ 33703 33774
= 33785 33785
refl 33785
law 33787
row 33784 33599 33786 33788
kc 1197 15742
= 33785 33704
+ 33695 33780
= 33792 33696
subst 33793 33774 33661 33778 33784
row 33790 33599 33791 33794
kc 1200 15744
row 33796 33599 1052 1195
kc 1197 15744
all 15521
spec 1051 8 33796
row 33798 33599 33799 33800
kc 1200 15747
spec 15521 7 33798
row 33802 33599 1050 33803
kc 1197 15747
+ 1025 15533
= 33806 33806
refl 33806
law 33808
row 33805 33599 33807 33809
kc 1200 15752
= 33806 33703
+ 189 302
+ 7 302
= 33813 33814
subst 33815 1025 1049 33802 33805
row 33811 33599 33812 33816
kc 1197 15752
row 33818 33599 1048 1195
kc 1200 15759
spec 1047 8 33818
row 33820 33599 10864 33821
kc 1197 15759
spec 10863 7 33820
row 33823 33599 1046 33824
kc 1200 15764
* 8 13224
= 33827 33806
spec 1045 137 33823
row 33826 33599 33828 33829
kc 1197 15764
= 33827 33703
* 28 22402
= 33833 7
subst 33834 33806 33703 33811 33826
row 33831 33599 33832 33835
kc 1200 15768
+ 33827 33774
= 33838 33838
refl 33838
law 33840
row 33837 33599 33839 33841
kc 1197 15768
= 33838 33785
+ 33833 33780
+ 7 33780
= 33845 33846
subst 33847 33827 33703 33831 33837
row 33843 33599 33844 33848
kc 1200 15771
= 33838 33704
= 33845 7
subst 33852 33785 33704 33790 33843
row 33850 33599 33851 33853
kc 1197 15771
row 33855 33599 1042 1195
kc 1200 15774
spec 1041 8 33855
row 33857 33599 11375 33858
kc 1197 15774
+ 28 263
* 33861 7
+ 347 266
= 33862 33863
all 33864
spec 11374 134 33857
row 33860 33599 33865 33866
kc 1200 15777
* 22390 13224
= 33869 33838
spec 33864 13224 33860
row 33868 33599 33870 33871
kc 1197 15777
= 33869 33704
* 33861 22402
= 33875 7
subst 33876 33838 33704 33850 33868
row 33873 33599 33874 33877
kc 1200 15780
= 33869 33675
subst 33876 33704 33675 33708 33873
row 33879 33599 33880 33881
kc 1197 15780
row 33883 33599 1097 1195
kc 1200 15783
spec 1096 137 33883
row 33885 33599 13018 33886
kc 1197 15783
spec 13017 7 33885
row 33888 33599 21420 33889
kc 1200 15786
* 22390 961
= 33892 33892
refl 33892
law 33894
row 33891 33599 33893 33895
kc 1197 15786
= 33892 33869
* 33861 13042
= 33899 33862
subst 33900 961 13224 33888 33891
row 33897 33599 33898 33901
kc 1200 15789
row 33903 33599 1097 1195
kc 1197 15789
spec 1096 134 33903
row 33905 33599 21612 33906
kc 1200 15792
= 22926 22390
spec 21611 8 33905
row 33908 33599 33909 33910
kc 1197 15792
* 22926 961
= 33913 33913
refl 33913
law 33915
row 33912 33599 33914 33916
kc 1200 15796
= 33913 33892
* 22907 13042
* 7 13042
= 33920 33921
subst 33922 22926 22390 33908 33912
row 33918 33599 33919 33923
kc 1197 15796
= 33913 33869
= 33920 7
subst 33927 33892 33869 33897 33918
row 33925 33599 33926 33928
kc 1200 15799
= 33913 33675
subst 33927 33869 33675 33879 33925
row 33930 33599 33931 33932
kc 1197 15799
row 33934 33599 33914 33916
kc 1200 15803
= 33675 33913
= 7 33920
subst 33938 33913 33675 33930 33934
row 33936 33599 33937 33939
kc 1197 15803
row 33941 33599 1097 1195
kc 1200 15805
+ 16965 7
+ 7 16965
= 33944 33945
all 33946
spec 1096 16945 33941
row 33943 33599 33947 33948
kc 1197 15805
+ 16945 15533
= 33951 33663
spec 33946 15533 33943
row 33950 33599 33952 33953
kc 1200 15807
+ 13003 33951
= 33956 33956
refl 33956
law 33958
row 33955 33599 33957 33959
kc 1197 15807
= 33956 33664
+ 16965 302
+ 12997 33963
= 33964 12998
subst 33965 33951 33663 33950 33955
row 33961 33599 33962 33966
kc 1200 15810
row 33968 33599 1084 1195
kc 1197 15810
* 134 12934
+ 33971 811
+ 33971 7
+ 8 33973
= 33972 33974
all 33975
all 33976
spec 1083 16945 33968
row 33970 33599 33977 33978
kc 1200 15813
+ 16965 12998
+ 12997 33944
= 33981 33982
all 33983
spec 33976 13003 33970
row 33980 33599 33984 33985
kc 1197 15813
+ 13003 15533
+ 16945 33988
= 33989 33956
spec 33983 15533 33980
row 33987 33599 33990 33991
kc 1200 15816
= 33989 33664
+ 12997 302
+ 16965 33995
= 33996 7
subst 33997 33956 33664 33961 33987
row 33993 33599 33994 33998
kc 1197 15816
+ 1049 33989
= 34001 34001
refl 34001
law 34003
row 34000 33599 34002 34004
kc 1200 15819
= 34001 33675
+ 16029 33996
= 34008 16032
subst 34009 33989 33664 33993 34000
row 34006 33599 34007 34010
kc 1197 15819
row 34012 33599 1084 1195
kc 1200 15822
spec 1083 16945 34012
row 34014 33599 33977 34015
kc 1197 15822
+ 16965 16032
+ 16029 33944
= 34018 34019
all 34020
spec 33976 1049 34014
row 34017 33599 34021 34022
kc 1200 15826
+ 1049 33988
+ 16945 34025
= 34026 34001
spec 34020 33988 34017
row 34024 33599 34027 34028
kc 1197 15826
= 34026 33675
+ 16029 33995
+ 16965 34032
= 34033 7
subst 34034 34001 33675 34006 34024
row 34030 33599 34031 34035
kc 1200 15829
row 34037 33599 1097 1195
kc 1197 15829
= 33654 33814
all 34040
spec 1096 15533 34037
row 34039 33599 34041 34042
kc 1200 15833
+ 15533 13003
= 34045 33988
spec 34040 13003 34039
row 34044 33599 34046 34047
kc 1197 15833
+ 1049 34045
= 34050 34050
refl 34050
law 34052
row 34049 33599 34051 34053
kc 1200 15835
= 34050 34025
+ 302 12997
+ 16029 34057
= 34058 16032
subst 34059 34045 33988 34044 34049
row 34055 33599 34056 34060
kc 1197 15835
row 34062 33599 1084 1195
kc 1200 15838
spec 1083 15533 34062
row 34064 33599 33649 34065
kc 1197 15838
+ 302 16032
= 34068 33697
all 34069
spec 33648 1049 34064
row 34067 33599 34070 34071
kc 1200 15841
+ 1049 13003
+ 15533 34074
= 34075 34050
spec 34069 13003 34067
row 34073 33599 34076 34077
kc 1197 15841
= 34075 34025
+ 16029 12997
+ 302 34081
= 34082 7
subst 34083 34050 34025 34055 34073
row 34079 33599 34080 34084
kc 1200 15844
row 34086 33599 1052 1195
kc 1197 15844
spec 1051 134 34086
row 34088 33599 13077 34089
kc 1200 15847
spec 13076 7 34088
row 34091 33599 13081 34092
kc 1197 15847
+ 1049 138
= 34095 34095
refl 34095
law 34097
row 34094 33599 34096 34098
kc 1200 15850
= 34095 34074
+ 16029 264
= 34102 16032
subst 34103 138 13003 34091 34094
row 34100 33599 34101 34104
kc 1197 15850
row 34106 33599 1052 1195
kc 1200 15853
spec 1051 8 34106
row 34108 33599 33799 34109
kc 1197 15853
spec 15521 7 34108
row 34111 33599 1050 34112
kc 1200 15855
+ 1025 138
= 34115 34115
refl 34115
law 34117
row 34114 33599 34116 34118
kc 1197 15855
= 34115 34095
+ 189 264
= 34122 13112
subst 34123 1025 1049 34111 34114
row 34120 33599 34121 34124
kc 1200 15858
= 34115 34074
= 34122 7
subst 34128 34095 34074 34100 34120
row 34126 33599 34127 34129
kc 1197 15858
row 34131 33599 1042 1195
kc 1200 15863
spec 1041 8 34131
row 34133 33599 11375 34134
kc 1197 15863
spec 11374 134 34133
row 34136 33599 33865 34137
kc 1200 15866
* 22390 7
= 34140 34115
spec 33864 7 34136
row 34139 33599 34141 34142
kc 1197 15866
= 34140 34074
* 33861 8
= 34146 7
subst 34147 34115 34074 34126 34139
row 34144 33599 34145 34148
kc 1200 15869
row 34150 33599 1097 1195
kc 1197 15869
spec 1096 134 34150
row 34152 33599 21612 34153
kc 1200 15873
spec 21611 8 34152
row 34155 33599 33909 34156
kc 1197 15873
* 22926 7
= 34159 34159
refl 34159
law 34161
row 34158 33599 34160 34162
kc 1200 15875
= 34159 34140
* 22907 8
= 34166 1049
subst 34167 22926 22390 34155 34158
row 34164 33599 34165 34168
kc 1197 15875
= 34159 34074
= 34166 7
subst 34172 34140 34074 34144 34164
row 34170 33599 34171 34173
kc 1200 15878
+ 15533 34159
= 34176 34176
refl 34176
law 34178
row 34175 33599 34177 34179
kc 1197 15878
= 34176 34075
+ 302 34166
= 34183 33654
subst 34184 34159 34074 34170 34175
row 34181 33599 34182 34185
kc 1200 15881
= 34176 34025
= 34183 7
subst 34189 34075 34025 34079 34181
row 34187 33599 34188 34190
kc 1197 15881
+ 16945 34176
= 34193 34193
refl 34193
law 34195
row 34192 33599 34194 34196
kc 1200 15884
= 34193 34026
+ 16965 34183
= 34200 33944
subst 34201 34176 34025 34187 34192
row 34198 33599 34199 34202
kc 1197 15884
row 34204 33599 1052 1195
kc 1200 15887
spec 1051 134 34204
row 34206 33599 13077 34207
kc 1197 15887
spec 13076 137 34206
row 34209 33599 33720 34210
kc 1200 15890
+ 284 34176
= 34213 34213
refl 34213
law 34215
row 34212 33599 34214 34216
kc 1197 15890
= 34213 34193
+ 16713 34183
+ 7 34183
= 34220 34221
subst 34222 284 16945 34209 34212
row 34218 33599 34219 34223
kc 1200 15893
= 34213 34026
= 34220 7
subst 34227 34193 34026 34198 34218
row 34225 33599 34226 34228
kc 1197 15893
= 34213 33675
subst 34227 34026 33675 34030 34225
row 34230 33599 34231 34232
kc 1200 15896
= 34213 33913
subst 34227 33675 33913 33936 34230
row 34234 33599 34235 34236
kc 1197 15896
* 22926 28
= 34213 34239
* 22907 7
= 34220 34241
subst 34242 961 28 33639 34234
row 34238 33599 34240 34243
kc 1200 15902
+ 302 1049
+ 16713 34246
= 34247 15515
subst 34248 22926 133 33622 34238
row 34245 33599 33604 34249
kc 1197 15902
mp 33604 33601 34245
row 34251 33599 16 34252
kc 1200 15904
intro 34251
row 34254 33596 33584 34255
kc 1197 15904
mp 33584 33579 34254
row 34257 33596 16 34258
kc 1200 15910
intro 34257
row 34260 33595 963 34261
kc 1197 15910
gen 34260
row 34263 33577 964 34264
kc 1200 15916
mp 964 33576 34263
row 34266 33577 16 34267
kc 1197 15916
imp 33566 16
intro 34266
row 34269 33574 34270 34271
kc 1200 15918
dne 34269
row 34273 33574 33565 34274
kc 1197 15918
mp 33565 33560 34273
row 34276 33574 16 34277
kc 1200 15921
intro 34276
row 34279 33573 972 34280
kc 1197 15921
gen 34279
row 34282 33558 973 34283
kc 1200 15928
mp 973 33554 34282
row 34285 33558 16 34286
kc 1197 15928
imp 33555 16
intro 34285
row 34288 33557 34289 34290
kc 1200 15934
dne 34288
row 34292 33557 979 34293
kc 1197 15934
intro 34292
row 34295 33556 980 34296
kc 1200 15936
intro 34295
row 34298 1127 981 34299
kc 1197 15936
gen 34298
row 34301 1127 982 34302
kc 1200 15939
gen 34301
row 34304 1127 983 34305
kc 1197 15939
gen 34304
row 34307 1127 984 34308
kc 1200 15941
gen 34307
row 34310 1127 985 34311
kc 1197 15941
mp 985 33550 34310
row 34313 1127 1210 34314
kc 1200 15944
imp 996 1210
intro 34313
row 34316 1126 34317 34318
kc 1197 15944
imp 990 16
cc 974 1126
cc 572 34322
cc 34321 34323
row 34320 34324 974 1195
kc 1200 15946
+ 12914 7
= 34327 147
imp 34328 16
all 34329
imp 34330 16
imp 34331 16
cc 33570 1126
cc 965 34333
cc 34332 34334
cc 971 34335
row 34326 34336 34332 1195
kc 1197 15946
cc 34332 34336
row 34338 34339 965 1195
kc 1200 15949
+ 12933 7
= 34342 12914
imp 34343 16
all 34344
imp 34345 16
imp 34346 16
cc 33590 1126
cc 974 34348
cc 34347 34349
cc 33586 34350
cc 34347 34351
cc 962 34352
row 34341 34353 34347 1195
kc 1197 15949
cc 34345 34353
row 34355 34356 34345 1195
kc 1200 15951
+ 12914 811
= 34359 147
imp 34360 16
spec 34344 811 34355
row 34358 34356 34361 34362
kc 1197 15951
row 34364 34356 33586 1195
kc 1200 15954
row 34366 34356 33611 33613
kc 1197 15954
subst 33617 22926 133 34364 34366
row 34368 34356 33616 34369
kc 1200 15957
row 34371 34356 30848 30850
kc 1197 15957
subst 19084 133 22926 34368 34371
row 34373 34356 33586 34374
kc 1200 15959
row 34376 34356 962 1195
kc 1197 15959
row 34378 34356 33628 33630
kc 1200 15962
subst 33634 961 28 34376 34378
row 34380 34356 33633 34381
kc 1197 15962
row 34383 34356 25166 25168
kc 1200 15965
subst 363 28 961 34380 34383
row 34385 34356 962 34386
kc 1197 15965
row 34388 34356 1084 1195
kc 1200 15968
spec 1083 8 34388
row 34390 34356 9828 34391
kc 1197 15968
spec 9827 7 34390
row 34393 34356 1082 34394
kc 1200 15971
+ 7 13412
+ 8 34397
+ 8 13412
+ 7 34399
= 34398 34400
spec 1081 13412 34393
row 34396 34356 34401 34402
kc 1197 15971
row 34404 34356 1097 1195
kc 1200 15973
spec 1096 134 34404
row 34406 34356 21612 34407
kc 1197 15973
= 12914 13412
spec 21611 137 34406
row 34409 34356 34410 34411
kc 1200 15975
+ 7 12914
= 34414 34414
refl 34414
law 34416
row 34413 34356 34415 34417
kc 1197 15975
= 34414 34397
+ 8 12933
= 34421 811
subst 34422 12914 13412 34409 34413
row 34419 34356 34420 34423
kc 1200 15978
row 34425 34356 1084 1195
kc 1197 15978
+ 12934 811
+ 8 21957
= 34428 34429
all 34430
all 34431
spec 1083 134 34425
row 34427 34356 34432 34433
kc 1200 15980
spec 34431 7 34427
row 34435 34356 21313 34436
kc 1197 15980
+ 134 13224
= 34439 34414
spec 21312 137 34435
row 34438 34356 34440 34441
kc 1200 15983
= 34439 34397
+ 263 22402
= 34445 7
subst 34446 34414 34397 34419 34438
row 34443 34356 34444 34447
kc 1197 15983
+ 8 34439
= 34450 34450
refl 34450
law 34452
row 34449 34356 34451 34453
kc 1200 15985
= 34450 34398
+ 28 34445
= 34457 568
subst 34458 34439 34397 34443 34449
row 34455 34356 34456 34459
kc 1197 15985
row 34461 34356 1094 1195
kc 1200 15988
spec 1093 8 34461
row 34463 34356 10106 34464
kc 1197 15988
+ 33861 7
+ 28 21310
= 34467 34468
all 34469
spec 10105 134 34463
row 34466 34356 34470 34471
kc 1200 15990
+ 22390 13224
= 34474 34450
spec 34469 13224 34466
row 34473 34356 34475 34476
kc 1197 15990
= 34474 34398
+ 33861 22402
= 34480 7
subst 34481 34450 34398 34455 34473
row 34478 34356 34479 34482
kc 1200 15993
= 34474 34400
subst 34481 34398 34400 34396 34478
row 34484 34356 34485 34486
kc 1197 15993
row 34488 34356 1097 1195
kc 1200 15996
spec 1096 137 34488
row 34490 34356 13018 34491
kc 1197 15996
spec 13017 7 34490
row 34493 34356 21420 34494
kc 1200 15998
+ 22390 961
= 34497 34497
refl 34497
law 34499
row 34496 34356 34498 34500
kc 1197 15998
= 34497 34474
+ 33861 13042
= 34504 34467
subst 34505 961 13224 34493 34496
row 34502 34356 34503 34506
kc 1200 16002
row 34508 34356 1097 1195
kc 1197 16002
spec 1096 134 34508
row 34510 34356 21612 34511
kc 1200 16007
spec 21611 8 34510
row 34513 34356 33909 34514
kc 1197 16007
+ 22926 961
= 34517 34517
refl 34517
law 34519
row 34516 34356 34518 34520
kc 1200 16009
= 34517 34497
+ 22907 13042
+ 7 13042
= 34524 34525
subst 34526 22926 22390 34513 34516
row 34522 34356 34523 34527
kc 1197 16009
= 34517 34474
= 34524 7
subst 34531 34497 34474 34502 34522
row 34529 34356 34530 34532
kc 1200 16014
= 34517 34400
subst 34531 34474 34400 34484 34529
row 34534 34356 34535 34536
kc 1197 16014
row 34538 34356 34518 34520
kc 1200 16016
= 34400 34517
= 7 34524
subst 34542 34517 34400 34534 34538
row 34540 34356 34541 34543
kc 1197 16016
row 34545 34356 1084 1195
kc 1200 16021
spec 1083 137 34545
row 34547 34356 32033 34548
kc 1197 16021
+ 133 568
= 34551 33385
all 34552
spec 32032 8 34547
row 34550 34356 34553 34554
kc 1200 16027
+ 137 22390
= 34557 34399
spec 34552 134 34550
row 34556 34356 34558 34559
kc 1197 16027
+ 7 34557
= 34562 34562
refl 34562
law 34564
row 34561 34356 34563 34565
kc 1200 16036
= 34562 34400
+ 133 33861
+ 8 34569
= 34570 811
subst 34571 34557 34399 34556 34561
row 34567 34356 34568 34572
kc 1197 16036
row 34574 34356 1084 1195
kc 1200 16038
spec 1083 137 34574
row 34576 34356 32033 34577
kc 1197 16038
spec 32032 7 34576
row 34579 34356 12992 34580
kc 1200 16041
+ 7 22390
+ 137 34583
= 34584 34562
spec 12991 22390 34579
row 34582 34356 34585 34586
kc 1197 16041
= 34584 34400
+ 8 33861
+ 133 34590
= 34591 7
subst 34592 34562 34400 34567 34582
row 34588 34356 34589 34593
kc 1200 16047
row 34595 34356 1097 1195
kc 1197 16047
spec 1096 134 34595
row 34597 34356 21612 34598
kc 1200 16054
spec 21611 8 34597
row 34600 34356 33909 34601
kc 1197 16054
+ 7 22926
= 34604 34604
refl 34604
law 34606
row 34603 34356 34605 34607
kc 1200 16059
= 34604 34583
+ 8 22907
= 34611 811
subst 34612 22926 22390 34600 34603
row 34609 34356 34610 34613
kc 1197 16059
row 34615 34356 1084 1195
kc 1200 16061
spec 1083 134 34615
row 34617 34356 34432 34618
kc 1197 16061
spec 34431 7 34617
row 34620 34356 21313 34621
kc 1200 16064
+ 134 1067
= 34624 34604
spec 21312 8 34620
row 34623 34356 34625 34626
kc 1197 16064
= 34624 34583
+ 263 22576
= 34630 7
subst 34631 34604 34583 34609 34623
row 34628 34356 34629 34632
kc 1200 16067
+ 137 34624
= 34635 34635
refl 34635
law 34637
row 34634 34356 34636 34638
kc 1197 16067
= 34635 34584
+ 133 34630
= 34642 970
subst 34643 34624 34583 34628 34634
row 34640 34356 34641 34644
kc 1200 16072
row 34646 34356 1094 1195
kc 1197 16072
= 28303 32029
all 34649
all 34650
spec 1093 137 34646
row 34648 34356 34651 34652
kc 1200 16078
+ 23699 7
+ 133 21310
= 34655 34656
all 34657
spec 34650 134 34648
row 34654 34356 34658 34659
kc 1197 16078
+ 13412 1067
= 34662 34635
spec 34657 1067 34654
row 34661 34356 34663 34664
kc 1200 16080
= 34662 34584
+ 23699 22576
= 34668 7
subst 34669 34635 34584 34640 34661
row 34666 34356 34667 34670
kc 1197 16080
= 34662 34400
subst 34669 34584 34400 34588 34666
row 34672 34356 34673 34674
kc 1200 16082
row 34676 34356 1097 1195
kc 1197 16082
spec 1096 8 34676
row 34678 34356 10889 34679
kc 1200 16085
spec 10888 7 34678
row 34681 34356 1095 34682
kc 1197 16085
+ 13412 811
= 34685 34685
refl 34685
law 34687
row 34684 34356 34686 34688
kc 1200 16087
= 34685 34662
+ 23699 112
= 34692 34655
subst 34693 811 1067 34681 34684
row 34690 34356 34691 34694
kc 1197 16087
row 34696 34356 1097 1195
kc 1200 16090
spec 1096 134 34696
row 34698 34356 21612 34699
kc 1197 16090
spec 21611 137 34698
row 34701 34356 34410 34702
kc 1200 16092
= 34359 34359
refl 34359
law 34706
row 34704 34356 34705 34707
kc 1197 16092
= 34359 34685
+ 12933 112
+ 7 112
= 34711 34712
subst 34713 12914 13412 34701 34704
row 34709 34356 34710 34714
kc 1200 16095
= 34359 34662
= 34711 7
subst 34718 34685 34662 34690 34709
row 34716 34356 34717 34719
kc 1197 16095
= 34359 34400
subst 34718 34662 34400 34672 34716
row 34721 34356 34722 34723
kc 1200 16100
= 34359 34517
subst 34718 34400 34517 34540 34721
row 34725 34356 34726 34727
kc 1197 16100
+ 22926 28
= 34359 34730
= 34711 22908
subst 34732 961 28 34385 34725
row 34729 34356 34731 34733
kc 1200 16107
= 34711 13224
subst 34736 22926 133 34373 34729
row 34735 34356 34360 34737
kc 1197 16107
mp 34360 34358 34735
row 34739 34356 16 34740
kc 1200 16112
intro 34739
row 34742 34353 34346 34743
kc 1197 16112
mp 34346 34341 34742
row 34745 34353 16 34746
kc 1200 16116
intro 34745
row 34748 34352 963 34749
kc 1197 16116
gen 34748
row 34751 34339 964 34752
kc 1200 16119
mp 964 34338 34751
row 34754 34339 16 34755
kc 1197 16119
imp 34332 16
intro 34754
row 34757 34336 34758 34759
kc 1200 16122
dne 34757
row 34761 34336 34331 34762
kc 1197 16122
mp 34331 34326 34761
row 34764 34336 16 34765
kc 1200 16125
intro 34764
row 34767 34335 972 34768
kc 1197 16125
gen 34767
row 34770 34324 973 34771
kc 1200 16128
mp 973 34320 34770
row 34773 34324 16 34774
kc 1197 16128
imp 34321 16
intro 34773
row 34776 34323 34777 34778
kc 1200 16131
dne 34776
row 34780 34323 990 34781
kc 1197 16131
intro 34780
row 34783 34322 991 34784
kc 1200 16134
intro 34783
row 34786 1126 992 34787
kc 1197 16134
gen 34786
row 34789 1126 993 34790
kc 1200 16137
gen 34789
row 34792 1126 994 34793
kc 1197 16137
gen 34792
row 34795 1126 995 34796
kc 1200 16140
gen 34795
row 34798 1126 996 34799
kc 1197 16140
mp 996 34316 34798
row 34801 1126 1210 34802
kc 1200 16143
imp 1005 1210
intro 34801
row 34804 1125 34805 34806
kc 1197 16143
cc 965 1125
cc 572 34809
cc 22736 34810
row 34808 34811 965 1195
kc 1200 16146
imp 22797 16
cc 974 1125
cc 965 34815
cc 34814 34816
cc 962 34817
row 34813 34818 34814 1195
kc 1197 16146
cc 34814 34818
row 34820 34821 965 1195
kc 1200 16149
imp 24670 16
cc 33570 1125
cc 974 34825
cc 34824 34826
cc 33333 34827
cc 34824 34828
cc 962 34829
row 34823 34830 34824 1195
kc 1197 16149
cc 24669 34830
row 34832 34833 24669 1195
kc 1200 16152
= 12989 28
imp 34836 16
spec 24668 811 34832
row 34835 34833 34837 34838
kc 1197 16152
row 34840 34833 962 1195
kc 1200 16155
row 34842 34833 33628 33630
kc 1197 16155
subst 33634 961 28 34840 34842
row 34844 34833 33633 34845
kc 1200 16158
row 34847 34833 25166 25168
kc 1197 16158
subst 363 28 961 34844 34847
row 34849 34833 962 34850
kc 1200 16161
row 34852 34833 33333 1195
kc 1197 16161
= 13042 13042
refl 13042
law 34856
row 34854 34833 34855 34857
kc 1200 16164
= 137 13042
= 7 12346
subst 34861 13042 137 34852 34854
row 34859 34833 34860 34862
kc 1197 16164
= 137 137
refl 137
law 34866
row 34864 34833 34865 34867
kc 1200 16167
subst 14498 137 13042 34859 34864
row 34869 34833 33333 34870
kc 1197 16167
row 34872 34833 1084 1195
kc 1200 16170
spec 1083 8 34872
row 34874 34833 9828 34875
kc 1197 16170
spec 9827 7 34874
row 34877 34833 1082 34878
kc 1200 16173
+ 8 13016
+ 7 22402
= 34881 34882
spec 1081 133 34877
row 34880 34833 34883 34884
kc 1197 16173
row 34886 34833 1097 1195
kc 1200 16176
spec 1096 133 34886
row 34888 34833 13262 34889
kc 1197 16176
spec 13261 7 34888
row 34891 34833 13017 34892
kc 1200 16179
= 12990 12990
refl 12990
law 34896
row 34894 34833 34895 34897
kc 1197 16179
= 12990 34881
+ 28 22926
= 34901 568
subst 34902 970 13016 34891 34894
row 34899 34833 34900 34903
kc 1200 16183
row 34905 34833 1094 1195
kc 1197 16183
spec 1093 8 34905
row 34907 34833 10106 34908
kc 1200 16187
+ 28 13259
= 22692 34911
all 34912
spec 10105 133 34907
row 34910 34833 34913 34914
kc 1197 16187
spec 34912 7 34910
row 34916 34833 33461 34917
kc 1200 16218
= 33460 34881
+ 22691 8
= 34921 7
subst 34922 12990 34881 34899 34916
row 34919 34833 34920 34923
kc 1197 16218
= 33460 34882
subst 34922 34881 34882 34880 34919
row 34925 34833 34926 34927
kc 1200 16247
row 34929 34833 1097 1195
kc 1197 16247
spec 1096 133 34929
row 34931 34833 13262 34932
kc 1200 16260
= 13042 22402
spec 13261 8 34931
row 34934 34833 34935 34936
kc 1197 16260
= 13043 13043
refl 13043
law 34940
row 34938 34833 34939 34941
kc 1200 16262
= 13043 33460
+ 12346 8
= 34945 1067
subst 34946 13042 22402 34934 34938
row 34943 34833 34944 34947
kc 1197 16262
= 13043 34882
= 34945 7
subst 34951 33460 34882 34925 34943
row 34949 34833 34950 34952
kc 1200 16265
row 34954 34833 34939 34941
kc 1197 16265
= 34882 13043
= 7 34945
subst 34958 13043 34882 34949 34954
row 34956 34833 34957 34959
kc 1200 16270
row 34961 34833 1097 1195
kc 1197 16270
spec 1096 133 34961
row 34963 34833 13262 34964
kc 1200 16272
spec 13261 8 34963
row 34966 34833 34935 34967
kc 1197 16272
= 34525 34525
refl 34525
law 34971
row 34969 34833 34970 34972
kc 1200 16297
= 34525 34882
+ 8 12346
= 34976 811
subst 34977 13042 22402 34966 34969
row 34974 34833 34975 34978
kc 1197 16297
row 34980 34833 1084 1195
kc 1200 16322
spec 1083 133 34980
row 34982 34833 21314 34983
kc 1197 16322
spec 21313 7 34982
row 34985 34833 32032 34986
kc 1200 16344
+ 133 1067
= 34989 34525
spec 32031 8 34985
row 34988 34833 34990 34991
kc 1197 16344
= 34989 34882
+ 134 22576
= 34995 7
subst 34996 34525 34882 34974 34988
row 34993 34833 34994 34997
kc 1200 16358
row 34999 34833 1097 1195
kc 1197 16358
spec 1096 8 34999
row 35001 34833 10889 35002
kc 1200 16371
spec 10888 7 35001
row 35004 34833 1095 35005
kc 1197 16371
= 12989 12989
refl 12989
law 35009
row 35007 34833 35008 35010
kc 1200 16374
= 12989 34989
+ 134 112
= 35014 13259
subst 35015 811 1067 35004 35007
row 35012 34833 35013 35016
kc 1197 16374
= 12989 34882
= 35014 7
subst 35020 34989 34882 34993 35012
row 35018 34833 35019 35021
kc 1200 16377
= 12989 13043
subst 35020 34882 13043 34956 35018
row 35023 34833 35024 35025
kc 1197 16377
= 12989 961
= 35014 1067
subst 35029 13042 137 34869 35023
row 35027 34833 35028 35030
kc 1200 16380
subst 35020 961 28 34849 35027
row 35032 34833 34836 35033
kc 1197 16380
mp 34836 34835 35032
row 35035 34833 16 35036
kc 1200 16386
intro 35035
row 35038 34830 24670 35039
kc 1197 16386
mp 24670 34823 35038
row 35041 34830 16 35042
kc 1200 16388
intro 35041
row 35044 34829 963 35045
kc 1197 16388
gen 35044
row 35047 34821 964 35048
kc 1200 16391
mp 964 34820 35047
row 35050 34821 16 35051
kc 1197 16391
imp 34814 16
intro 35050
row 35053 34818 35054 35055
kc 1200 16393
dne 35053
row 35057 34818 22797 35058
kc 1197 16393
mp 22797 34813 35057
row 35060 34818 16 35061
kc 1200 16396
intro 35060
row 35063 34817 963 35064
kc 1197 16396
gen 35063
row 35066 34811 964 35067
kc 1200 16398
mp 964 34808 35066
row 35069 34811 16 35070
kc 1197 16398
imp 22736 16
intro 35069
row 35072 34810 35073 35074
kc 1200 16401
dne 35072
row 35076 34810 1000 35077
kc 1197 16401
intro 35076
row 35079 34809 1001 35080
kc 1200 16404
intro 35079
row 35082 1125 1002 35083
kc 1197 16404
gen 35082
row 35085 1125 1003 35086
kc 1200 16407
gen 35085
row 35088 1125 1004 35089
kc 1197 16407
gen 35088
row 35091 1125 1005 35092
kc 1200 16409
mp 1005 34804 35091
row 35094 1125 1210 35095
kc 1197 16409
imp 1008 1210
intro 35094
row 35097 1124 35098 35099
kc 1200 16412
cc 472 1124
cc 571 35102
row 35101 35103 571 1195
kc 1197 16412
= 23317 7
imp 35106 16
spec 570 1 35101
row 35105 35103 35107 35108
kc 1200 16415
row 35110 35103 472 1195
kc 1197 16415
row 35112 35103 23318 23320
kc 1200 16418
= 20902 7
subst 35115 8 7 35110 35112
row 35114 35103 35106 35116
kc 1197 16418
mp 35106 35105 35114
row 35118 35103 16 35119
kc 1200 16420
intro 35118
row 35121 35102 572 35122
kc 1197 16420
intro 35121
row 35124 1124 1006 35125
kc 1200 16423
gen 35124
row 35127 1124 1007 35128
kc 1197 16423
gen 35127
row 35130 1124 1008 35131
kc 1200 16426
mp 1008 35097 35130
row 35133 1124 1210 35134
kc 1197 16426
imp 1013 1210
intro 35133
row 35136 1123 35137 35138
kc 1200 16429
cc 1011 1123
row 35140 35141 1011 1195
kc 1197 16429
imp 29426 16
spec 1010 2 35140
row 35143 35141 35144 35145
kc 1200 16432
row 35147 35141 1097 1195
kc 1197 16432
spec 1096 7 35147
row 35149 35141 1096 35150
kc 1200 16435
spec 1095 2 35149
row 35152 35141 1455 35153
kc 1197 16435
row 35155 35141 29405 29407
kc 1200 16438
row 35157 35141 29411 29413
kc 1197 16438
subst 29417 15187 7 35155 35157
row 35159 35141 29416 35160
kc 1200 16441
row 35162 35141 29421 29423
kc 1197 16441
subst 29427 29410 922 35159 35162
row 35164 35141 29426 35165
kc 1200 16444
row 35167 35141 29387 29389
kc 1197 16444
subst 29393 1454 922 35164 35167
row 35169 35141 29374 35170
kc 1200 16447
subst 29368 1454 14 35152 35169
row 35172 35141 29436 35173
kc 1197 16447
row 35175 35141 32632 32638
kc 1200 16450
= 14 922
= 7 20
subst 35179 922 14 35172 35175
row 35177 35141 35178 35180
kc 1197 16450
row 35182 35141 1097 1195
kc 1200 16453
spec 1096 7 35182
row 35184 35141 1096 35185
kc 1197 16453
spec 1095 2 35184
row 35187 35141 1455 35188
kc 1200 16456
subst 29427 14 922 35177 35187
row 35190 35141 29426 35191
kc 1197 16456
mp 29426 35143 35190
row 35193 35141 16 35194
kc 1200 16459
intro 35193
row 35196 1123 1012 35197
kc 1197 16459
gen 35196
row 35199 1123 1013 35200
kc 1200 16463
mp 1013 35136 35199
row 35202 1123 1210 35203
kc 1197 16463
imp 1019 1210
intro 35202
row 35205 1122 35206 35207
kc 1200 16465
cc 1017 1122
row 35209 35210 1017 1195
kc 1197 16465
imp 1102 16
spec 1016 7 35209
row 35212 35210 35213 35214
kc 1200 16468
row 35216 35210 1103 1195
kc 1197 16468
spec 1102 7 35216
row 35218 35210 1102 35219
kc 1200 16470
mp 1102 35212 35218
row 35221 35210 16 35222
kc 1197 16470
intro 35221
row 35224 1122 1018 35225
kc 1200 16473
gen 35224
row 35227 1122 1019 35228
kc 1197 16473
mp 1019 35205 35227
row 35230 1122 1210 35231
kc 1200 16475
imp 1024 1210
intro 35230
row 35233 1121 35234 35235
kc 1197 16475
cc 1022 1121
row 35237 35238 1022 1195
kc 1200 16478
imp 29405 16
spec 1021 1 35237
row 35240 35238 35241 35242
kc 1197 16478
row 35244 35238 29405 29407
kc 1200 16481
mp 29405 35240 35244
row 35246 35238 16 35247
kc 1197 16481
intro 35246
row 35249 1121 1023 35250
kc 1200 16484
gen 35249
row 35252 1121 1024 35253
kc 1197 16484
mp 1024 35233 35252
row 35255 1121 1210 35256
kc 1200 16486
imp 1030 1210
intro 35255
row 35258 1120 35259 35260
kc 1197 16486
cc 1028 1120
row 35262 35263 1028 1195
kc 1200 16489
* 7 1
= 35266 1
imp 35267 16
spec 1027 1 35262
row 35265 35263 35268 35269
kc 1197 16489
mul0 7
law 35272
row 35271 35263 35267 35273
kc 1200 16492
mp 35267 35265 35271
row 35275 35263 16 35276
kc 1197 16492
intro 35275
row 35278 1120 1029 35279
kc 1200 16495
gen 35278
row 35281 1120 1030 35282
kc 1197 16495
mp 1030 35258 35281
row 35284 1120 1210 35285
kc 1200 16497
imp 1036 1210
intro 35284
row 35287 1119 35288 35289
kc 1197 16497
* 1025 1
* 8 35266
= 35292 35293
* 189 922
* 8 922
* 28 35296
= 35295 35297
imp 1033 35298
all 35299
imp 35300 1034
imp 35294 35301
ind 1033
row 35291 1119 35302 35303
kc 1200 16500
row 35305 1119 35267 35273
kc 1197 16500
= 35266 35266
refl 35266
law 35309
row 35307 1119 35308 35310
kc 1200 16503
= 1 35266
= 7 19943
subst 35314 35266 1 35305 35307
row 35312 1119 35313 35315
kc 1197 16503
= 19943 19943
refl 19943
law 35319
row 35317 1119 35318 35320
kc 1200 16506
= 19943 35293
= 19967 347
subst 35324 1 35266 35312 35317
row 35322 1119 35323 35325
kc 1197 16506
row 35327 1119 19956 19958
kc 1200 16509
row 35329 1119 35318 35320
kc 1197 16509
= 1 19943
= 7 19967
subst 35333 19943 1 35327 35329
row 35331 1119 35332 35334
kc 1200 16512
= 1 35293
subst 18580 19943 35293 35322 35331
row 35336 1119 35337 35338
kc 1197 16512
= 35292 1
mul0 1025
law 35342
row 35340 1119 35341 35343
kc 1200 16515
* 189 1
= 35346 7
subst 35347 1 35293 35336 35340
row 35345 1119 35294 35348
kc 1197 16515
mp 35294 35291 35345
row 35350 1119 35301 35351
kc 1200 16518
cc 1033 1119
+ 1025 8
= 35296 35355
mulS 8 7
law 35357
row 35353 35354 35356 35358
kc 1197 16518
= 35296 35296
refl 35296
law 35362
row 35360 35354 35361 35363
kc 1200 16521
= 35355 35296
* 28 20
= 7 35367
subst 35368 35296 35355 35353 35360
row 35365 35354 35366 35369
kc 1197 16521
* 28 35355
= 35372 35372
refl 35372
law 35374
row 35371 35354 35373 35375
kc 1200 16524
= 35372 35297
+ 189 28
* 137 35379
= 35380 505
subst 35381 35355 35296 35365 35371
row 35377 35354 35378 35382
kc 1197 16524
row 35384 35354 1048 1195
kc 1200 16527
spec 1047 28 35384
row 35386 35354 15571 35387
kc 1197 16527
* 137 665
* 137 189
+ 35391 505
= 35390 35392
all 35393
spec 15570 1025 35386
row 35389 35354 35394 35395
kc 1200 16537
+ 1032 189
= 35372 35398
spec 35393 8 35389
row 35397 35354 35399 35400
kc 1197 16537
row 35402 35354 35373 35375
kc 1200 16547
= 35398 35372
= 7 35380
subst 35406 35372 35398 35397 35402
row 35404 35354 35405 35407
kc 1197 16547
= 35398 35297
+ 35391 245
= 35411 7
subst 35412 35372 35297 35377 35404
row 35409 35354 35410 35413
kc 1200 16550
row 35415 35354 1033 1195
kc 1197 16550
+ 1031 189
= 35418 35418
refl 35418
law 35420
row 35417 35354 35419 35421
kc 1200 16553
= 35418 35398
* 245 8
+ 35425 245
+ 7 245
= 35426 35427
subst 35428 1031 1032 35415 35417
row 35423 35354 35424 35429
kc 1197 16553
= 35418 35297
= 35426 7
subst 35433 35398 35297 35409 35423
row 35431 35354 35432 35434
kc 1200 16556
= 35295 35418
mulS 189 7
law 35438
row 35436 35354 35437 35439
kc 1197 16556
* 245 20
= 35442 7
subst 35443 35418 35297 35431 35436
row 35441 35354 35298 35444
kc 1200 16558
intro 35441
row 35446 1119 35299 35447
kc 1197 16558
gen 35446
row 35449 1119 35300 35450
kc 1200 16560
mp 35300 35350 35449
row 35452 1119 1034 35453
kc 1197 16560
gen 35452
row 35455 1119 1035 35456
kc 1200 16563
gen 35455
row 35458 1119 1036 35459
kc 1197 16563
mp 1036 35287 35458
row 35461 1119 1210 35462
kc 1200 16565
imp 1042 1210
intro 35461
row 35464 1118 35465 35466
kc 1197 16565
row 35468 1118 1052 1195
kc 1200 16568
spec 1051 7 35468
row 35470 1118 1051 35471
kc 1197 16568
= 1049 1025
spec 1050 8 35470
row 35473 1118 35474 35475
kc 1200 16570
+ 347 1049
= 35478 35478
refl 35478
law 35480
row 35477 1118 35479 35481
kc 1197 16570
= 35478 1038
+ 503 16029
= 35485 24434
subst 35486 1049 1025 35473 35477
row 35483 1118 35484 35487
kc 1200 16573
row 35489 1118 1052 1195
kc 1197 16573
spec 1051 7 35489
row 35491 1118 1051 35492
kc 1200 16575
= 11692 347
spec 1050 28 35491
row 35494 1118 35495 35496
kc 1197 16575
+ 11692 1049
= 35499 35499
refl 35499
law 35501
row 35498 1118 35500 35502
kc 1200 16578
= 35499 35478
+ 15533 16029
+ 7 16029
= 35506 35507
subst 35508 11692 347 35494 35498
row 35504 1118 35505 35509
kc 1197 16578
= 35499 1038
= 35506 7
subst 35513 35478 1038 35483 35504
row 35511 1118 35512 35514
kc 1200 16580
row 35516 1118 1048 1195
kc 1197 16580
spec 1047 7 35516
row 35518 1118 1047 35519
kc 1200 16582
* 8 961
+ 15533 1025
= 35522 35523
all 35524
spec 1046 28 35518
row 35521 1118 35525 35526
kc 1197 16582
* 7 112
= 35529 35499
spec 35524 8 35521
row 35528 1118 35530 35531
kc 1200 16584
= 35529 1038
* 8 149
= 35535 7
subst 35536 35499 1038 35511 35528
row 35533 1118 35534 35537
kc 1197 16584
row 35539 1118 1052 1195
kc 1200 16587
* 149 7
* 7 149
= 35542 35543
all 35544
spec 1051 112 35539
row 35541 1118 35545 35546
kc 1197 16587
= 1037 35529
spec 35544 7 35541
row 35548 1118 35549 35550
kc 1200 16589
* 149 8
= 35553 7
subst 35554 35529 1038 35533 35548
row 35552 1118 1039 35555
kc 1197 16589
gen 35552
row 35557 1118 1040 35558
kc 1200 16592
gen 35557
row 35560 1118 1041 35561
kc 1197 16592
gen 35560
row 35563 1118 1042 35564
kc 1200 16594
mp 1042 35464 35563
row 35566 1118 1210 35567
kc 1197 16594
imp 1048 1210
intro 35566
row 35569 1117 35570 35571
kc 1200 16597
* 8 15187
+ 1025 19943
= 35574 35575
* 28 32765
* 28 922
+ 189 35578
= 35577 35579
imp 1045 35580
all 35581
imp 35582 1046
imp 35576 35583
ind 1045
row 35573 1117 35584 35585
kc 1197 16597
row 35587 1117 19956 19958
kc 1200 16599
row 35589 1117 35318 35320
kc 1197 16599
subst 35333 19943 1 35587 35589
row 35591 1117 35332 35592
kc 1200 16602
+ 1025 1
= 35595 35595
refl 35595
law 35597
row 35594 1117 35596 35598
kc 1197 16602
= 35595 35575
+ 189 1
= 35602 665
subst 35603 1 19943 35591 35594
row 35600 1117 35601 35604
kc 1200 16605
= 35595 1025
add0 1025
law 35608
row 35606 1117 35607 35609
kc 1197 16605
row 35611 1117 35596 35598
kc 1200 16608
= 1025 35595
= 7 35602
subst 35615 35595 1025 35606 35611
row 35613 1117 35614 35616
kc 1197 16608
= 1025 35575
= 189 7
subst 35620 35595 35575 35600 35613
row 35618 1117 35619 35621
kc 1200 16611
row 35623 1117 29405 29407
kc 1197 16611
= 35574 35574
refl 35574
law 35627
row 35625 1117 35626 35628
kc 1200 16614
= 35574 1025
* 28 23317
= 35632 347
subst 35633 15187 7 35623 35625
row 35630 1117 35631 35634
kc 1197 16614
= 35632 7
subst 35637 1025 35575 35618 35630
row 35636 1117 35576 35638
kc 1200 16617
mp 35576 35573 35636
row 35640 1117 35583 35641
kc 1197 16617
cc 1045 1117
+ 347 28
= 35578 35645
mulS 28 7
law 35647
row 35643 35644 35646 35648
kc 1200 16620
= 35578 35578
refl 35578
law 35652
row 35650 35644 35651 35653
kc 1197 16620
= 35645 35578
* 137 20
= 7 35657
subst 35658 35578 35645 35643 35650
row 35655 35644 35656 35659
kc 1200 16623
+ 189 35645
= 35662 35662
refl 35662
law 35664
row 35661 35644 35663 35665
kc 1197 16623
= 35662 35579
+ 503 137
+ 245 35669
= 35670 710
subst 35671 35645 35578 35655 35661
row 35667 35644 35668 35672
kc 1200 16626
row 35674 35644 1094 1195
kc 1197 16626
+ 25923 7
+ 868 811
= 35677 35678
all 35679
all 35680
spec 1093 189 35674
row 35676 35644 35681 35682
kc 1200 16629
+ 245 503
+ 35685 7
+ 245 24434
= 35686 35687
all 35688
spec 35680 347 35676
row 35684 35644 35689 35690
kc 1197 16629
+ 1044 28
= 35693 35662
spec 35688 28 35684
row 35692 35644 35694 35695
kc 1200 16632
= 35693 35579
+ 35685 137
= 35699 7
subst 35700 35662 35579 35667 35692
row 35697 35644 35698 35701
kc 1197 16632
row 35703 35644 1045 1195
kc 1200 16636
+ 1043 28
= 35706 35706
refl 35706
law 35708
row 35705 35644 35707 35709
kc 1197 16636
= 35706 35693
* 137 112
+ 35713 137
= 35714 13224
subst 35715 1043 1044 35703 35705
row 35711 35644 35712 35716
kc 1200 16640
= 35706 35579
= 35714 7
subst 35720 35693 35579 35697 35711
row 35718 35644 35719 35721
kc 1197 16640
* 28 1098
= 35724 35706
mulS 28 811
law 35726
row 35723 35644 35725 35727
kc 1200 16676
= 35724 35579
s 112
* 137 35731
= 35732 7
subst 35733 35706 35579 35718 35723
row 35729 35644 35730 35734
kc 1197 16676
= 32765 1098
addS 8 7
law 35738
row 35736 35644 35737 35739
kc 1200 16712
= 35577 35577
refl 35577
law 35743
row 35741 35644 35742 35744
kc 1197 16712
= 35577 35724
* 137 32939
= 35748 505
subst 35749 32765 1098 35736 35741
row 35746 35644 35747 35750
kc 1200 16744
= 35748 7
subst 35753 35724 35579 35729 35746
row 35752 35644 35580 35754
kc 1197 16744
intro 35752
row 35756 1117 35581 35757
kc 1200 16765
gen 35756
row 35759 1117 35582 35760
kc 1197 16765
mp 35582 35640 35759
row 35762 1117 1046 35763
kc 1200 16767
gen 35762
row 35765 1117 1047 35766
kc 1197 16767
gen 35765
row 35768 1117 1048 35769
kc 1200 16783
mp 1048 35569 35768
row 35771 1117 1210 35772
kc 1197 16783
imp 1052 1210
intro 35771
row 35774 1116 35775 35776
kc 1200 16807
= 35266 487
* 922 8
= 35296 35780
imp 1050 35781
all 35782
imp 35783 1051
imp 35779 35784
ind 1050
row 35778 1116 35785 35786
kc 1197 16807
row 35788 1116 1065 1195
kc 1200 16822
spec 1064 7 35788
row 35790 1116 1064 35791
kc 1197 16822
= 487 487
refl 487
law 35795
row 35793 1116 35794 35796
kc 1200 16826
= 1 487
= 7 485
subst 35800 487 1 35790 35793
row 35798 1116 35799 35801
kc 1197 16826
row 35803 1116 35267 35273
kc 1200 16828
= 19943 7
subst 35806 1 487 35798 35803
row 35805 1116 35779 35807
kc 1197 16828
mp 35779 35778 35805
row 35809 1116 35784 35810
kc 1200 16831
cc 1050 1116
row 35812 35813 1057 1195
kc 1197 16831
spec 1056 7 35812
row 35815 35813 1056 35816
kc 1200 16834
+ 1049 8
= 35780 35819
spec 1055 8 35815
row 35818 35813 35820 35821
kc 1197 16834
= 35780 35780
refl 35780
law 35825
row 35823 35813 35824 35826
kc 1200 16836
= 35819 35780
* 20 28
= 7 35830
subst 35831 35780 35819 35818 35823
row 35828 35813 35829 35832
kc 1197 16836
row 35834 35813 1050 1195
kc 1200 16852
= 35355 35355
refl 35355
law 35838
row 35836 35813 35837 35839
kc 1197 16852
= 35355 35819
= 35379 1066
subst 35843 1025 1049 35834 35836
row 35841 35813 35842 35844
kc 1200 16876
= 35355 35780
= 35379 7
subst 35848 35819 35780 35828 35841
row 35846 35813 35847 35849
kc 1197 16876
row 35851 35813 35356 35358
kc 1200 16899
= 35367 7
subst 35854 35355 35780 35846 35851
row 35853 35813 35781 35855
kc 1197 16899
intro 35853
row 35857 1116 35782 35858
kc 1200 16903
gen 35857
row 35860 1116 35783 35861
kc 1197 16903
mp 35783 35809 35860
row 35863 1116 1051 35864
kc 1200 16905
gen 35863
row 35866 1116 1052 35867
kc 1197 16905
mp 1052 35774 35866
row 35869 1116 1210 35870
kc 1200 16908
imp 1057 1210
intro 35869
row 35872 1115 35873 35874
kc 1197 16908
+ 35266 1
= 27249 35877
* 20 922
+ 35296 922
= 35879 35880
imp 1055 35881
all 35882
imp 35883 1056
imp 35878 35884
ind 1055
row 35876 1115 35885 35886
kc 1200 16911
= 35877 35266
add0 35266
law 35890
row 35888 1115 35889 35891
kc 1197 16911
= 35877 35877
refl 35877
law 35895
row 35893 1115 35894 35896
kc 1200 16914
= 35266 35877
= 7 19944
subst 35900 35877 35266 35888 35893
row 35898 1115 35899 35901
kc 1197 16914
row 35903 1115 35267 35273
kc 1200 16917
row 35905 1115 35308 35310
kc 1197 16917
subst 35314 35266 1 35903 35905
row 35907 1115 35313 35908
kc 1200 16920
= 1 35877
subst 18580 35266 35877 35898 35907
row 35910 1115 35911 35912
kc 1197 16920
row 35914 1115 27256 27258
kc 1200 16923
= 27266 7
subst 35917 1 35877 35910 35914
row 35916 1115 35878 35918
kc 1197 16923
mp 35878 35876 35916
row 35920 1115 35884 35921
kc 1200 16926
cc 1055 1115
row 35923 35924 35356 35358
kc 1197 16926
row 35926 35924 35361 35363
kc 1200 16929
subst 35368 35296 35355 35923 35926
row 35928 35924 35366 35929
kc 1197 16929
+ 35355 922
= 35932 35932
refl 35932
law 35934
row 35931 35924 35933 35935
kc 1200 16932
= 35932 35880
+ 35379 20
= 35939 32757
subst 35940 35355 35296 35928 35931
row 35937 35924 35938 35941
kc 1197 16932
+ 35355 7
s 35944
= 35932 35945
addS 35355 7
law 35947
row 35943 35924 35946 35948
kc 1200 16935
row 35950 35924 35933 35935
kc 1197 16935
= 35945 35932
= 7 35939
subst 35954 35932 35945 35943 35950
row 35952 35924 35953 35955
kc 1200 16939
= 35945 35880
+ 35379 8
s 35959
= 35960 7
subst 35961 35932 35880 35937 35952
row 35957 35924 35958 35962
kc 1197 16939
row 35964 35924 1090 1195
kc 1200 16944
+ 25790 7
+ 710 8
= 35967 35968
all 35969
all 35970
spec 1089 1025 35964
row 35966 35924 35971 35972
kc 1197 16944
+ 189 8
+ 35975 7
+ 665 8
= 35976 35977
all 35978
spec 35970 7 35966
row 35974 35924 35979 35980
kc 1200 16961
+ 1054 8
= 35983 35944
spec 35978 8 35974
row 35982 35924 35984 35985
kc 1197 16961
s 35983
= 35988 35988
refl 35988
law 35990
row 35987 35924 35989 35991
kc 1200 16964
= 35988 35945
+ 35975 28
s 35995
= 35996 922
subst 35997 35983 35944 35982 35987
row 35993 35924 35994 35998
kc 1197 16964
= 35988 35880
= 35996 7
subst 36002 35945 35880 35957 35993
row 36000 35924 36001 36003
kc 1200 16983
+ 1054 20
= 36006 35988
addS 1054 8
law 36008
row 36005 35924 36007 36009
kc 1197 16983
= 36006 35880
+ 35975 356
= 36013 7
subst 36014 35988 35880 36000 36005
row 36011 35924 36012 36015
kc 1200 16986
row 36017 35924 1055 1195
kc 1197 16986
row 36019 35924 27593 27595
kc 1200 16996
= 27592 36006
+ 26870 356
= 36023 32748
subst 36024 1053 1054 36017 36019
row 36021 35924 36022 36025
kc 1197 16996
= 27592 35880
= 36023 7
subst 36029 36006 35880 36011 36021
row 36027 35924 36028 36030
kc 1200 16999
= 35879 27592
mulS 20 7
law 36034
row 36032 35924 36033 36035
kc 1197 16999
* 356 20
= 36038 7
subst 36039 27592 35880 36027 36032
row 36037 35924 35881 36040
kc 1200 17008
intro 36037
row 36042 1115 35882 36043
kc 1197 17008
gen 36042
row 36045 1115 35883 36046
kc 1200 17010
mp 35883 35920 36045
row 36048 1115 1056 36049
kc 1197 17010
gen 36048
row 36051 1115 1057 36052
kc 1200 17017
mp 1057 35872 36051
row 36054 1115 1210 36055
kc 1197 17017
imp 1060 1210
intro 36054
row 36057 1114 36058 36059
kc 1200 17024
* 2 1
= 36062 1
* 2 922
= 36064 922
imp 1059 36065
all 36066
imp 36067 1060
imp 36063 36068
ind 1059
row 36061 1114 36069 36070
kc 1197 17024
mul0 2
law 36073
row 36072 1114 36063 36074
kc 1200 17026
mp 36063 36061 36072
row 36076 1114 36068 36077
kc 1197 17026
cc 1059 1114
row 36079 36080 1059 1195
kc 1200 17029
s 1058
= 36083 36083
refl 36083
law 36085
row 36082 36080 36084 36086
kc 1197 17029
= 36083 922
s 1751
= 36090 922
subst 36091 1058 7 36079 36082
row 36088 36080 36089 36092
kc 1200 17033
+ 1058 1
= 36095 1058
add0 1058
law 36097
row 36094 36080 36096 36098
kc 1197 17033
s 36095
= 36101 36101
refl 36101
law 36103
row 36100 36080 36102 36104
kc 1200 17039
= 36101 36083
+ 1751 1
s 36108
= 36109 922
subst 36110 36095 1058 36094 36100
row 36106 36080 36107 36111
kc 1197 17039
= 36101 922
= 36109 7
subst 36115 36083 922 36088 36106
row 36113 36080 36114 36116
kc 1200 17045
+ 1058 2
= 36119 36101
addS 1058 1
law 36121
row 36118 36080 36120 36122
kc 1197 17045
= 36119 922
+ 1751 2
= 36126 7
subst 36127 36101 922 36113 36118
row 36124 36080 36125 36128
kc 1200 17047
= 36064 36119
mulS 2 7
law 36132
row 36130 36080 36131 36133
kc 1197 17047
* 2 20
= 36136 7
subst 36137 36119 922 36124 36130
row 36135 36080 36065 36138
kc 1200 17050
intro 36135
row 36140 1114 36066 36141
kc 1197 17050
gen 36140
row 36143 1114 36067 36144
kc 1200 17057
mp 36067 36076 36143
row 36146 1114 1060 36147
kc 1197 17057
mp 1060 36057 36146
row 36149 1114 1210 36150
kc 1200 17062
imp 1063 1210
intro 36149
row 36152 1113 36153 36154
kc 1197 17062
row 36156 1113 1103 1195
kc 1200 17064
spec 1102 7 36156
row 36158 1113 1102 36159
kc 1197 17064
row 36161 1113 35267 35273
kc 1200 17067
+ 35266 7
= 36164 36164
refl 36164
law 36166
row 36163 1113 36165 36167
kc 1197 17067
= 36164 1014
+ 19943 8
= 36171 1067
subst 36172 35266 1 36161 36163
row 36169 1113 36170 36173
kc 1200 17070
= 36164 7
= 36171 7
subst 36177 1014 7 36158 36169
row 36175 1113 36176 36178
kc 1197 17070
= 1061 36164
mulS 7 1
law 36182
row 36180 1113 36181 36183
kc 1200 17076
= 10840 7
subst 36186 36164 7 36175 36180
row 36185 1113 1062 36187
kc 1197 17076
gen 36185
row 36189 1113 1063 36190
kc 1200 17082
mp 1063 36152 36189
row 36192 1113 1210 36193
kc 1197 17082
imp 1065 1210
intro 36192
row 36195 1112 36196 36197
kc 1200 17084
* 1 1
= 36200 1
* 1 922
= 36202 1
imp 1064 36203
all 36204
imp 36205 1065
imp 36201 36206
ind 1064
row 36199 1112 36207 36208
kc 1197 17084
mul0 1
law 36211
row 36210 1112 36201 36212
kc 1200 17092
mp 36201 36199 36210
row 36214 1112 36206 36215
kc 1197 17092
cc 1064 1112
row 36217 36218 1064 1195
kc 1200 17099
+ 487 1
= 36221 487
add0 487
law 36223
row 36220 36218 36222 36224
kc 1197 17099
= 36221 1
+ 485 1
= 36228 7
subst 36229 487 1 36217 36220
row 36226 36218 36227 36230
kc 1200 17104
= 36202 36221
mulS 1 7
law 36234
row 36232 36218 36233 36235
kc 1197 17104
* 1 20
= 36238 7
subst 36239 36221 1 36226 36232
row 36237 36218 36203 36240
kc 1200 17106
intro 36237
row 36242 1112 36204 36243
kc 1197 17106
gen 36242
row 36245 1112 36205 36246
kc 1200 17111
mp 36205 36214 36245
row 36248 1112 1065 36249
kc 1197 17111
mp 1065 36195 36248
row 36251 1112 1210 36252
kc 1200 17117
imp 1073 1210
intro 36251
row 36254 1111 36255 36256
kc 1197 17117
cc 1068 1111
row 36258 36259 1078 1195
kc 1200 17121
= 970 811
imp 36262 26081
all 36263
all 36264
spec 1077 28 36258
row 36261 36259 36265 36266
kc 1197 17121
= 961 568
imp 36269 20566
all 36270
spec 36264 8 36261
row 36268 36259 36271 36272
kc 1200 17125
spec 36270 7 36268
row 36274 36259 1075 36275
kc 1197 17125
row 36277 36259 1097 1195
kc 1200 17127
spec 1096 7 36277
row 36279 36259 1096 36280
kc 1197 17127
= 1067 811
spec 1095 8 36279
row 36282 36259 36283 36284
kc 1200 17130
row 36286 36259 1068 1195
kc 1197 17130
= 1066 811
= 563 7
subst 36290 1067 811 36282 36286
row 36288 36259 36289 36291
kc 1200 17133
row 36293 36259 1097 1195
kc 1197 17133
spec 1096 28 36293
row 36295 36259 21421 36296
kc 1200 17138
spec 21420 7 36295
row 36298 36259 10888 36299
kc 1197 17138
subst 23110 1066 811 36288 36298
row 36301 36259 1074 36302
kc 1200 17144
mp 1074 36274 36301
row 36304 36259 1069 36305
kc 1197 17144
intro 36304
row 36307 1111 1070 36308
kc 1200 17149
gen 36307
row 36310 1111 1071 36311
kc 1197 17149
gen 36310
row 36313 1111 1072 36314
kc 1200 17154
gen 36313
row 36316 1111 1073 36317
kc 1197 17154
mp 1073 36254 36316
row 36319 1111 1210 36320
kc 1200 17160
imp 1078 1210
intro 36319
row 36322 1110 36323 36324
kc 1197 17160
= 23317 15187
imp 36327 472
+ 28 922
= 36329 32765
imp 36330 1069
imp 1075 36331
all 36332
imp 36333 1076
imp 36328 36334
ind 1075
row 36326 1110 36335 36336
kc 1200 17165
cc 36327 1110
row 36338 36339 29405 29407
kc 1197 17165
row 36341 36339 36327 1195
kc 1200 17167
subst 35115 15187 7 36338 36341
row 36343 36339 35106 36344
kc 1197 17167
row 36346 36339 23318 23320
kc 1200 17172
row 36348 36339 23323 23325
kc 1197 17172
subst 23329 23317 8 36346 36348
row 36350 36339 23328 36351
kc 1200 17174
subst 880 23317 7 36343 36350
row 36353 36339 472 36354
kc 1197 17174
intro 36353
row 36356 1110 36328 36357
kc 1200 17177
mp 36328 36326 36356
row 36359 1110 36334 36360
kc 1197 17177
cc 1075 1110
cc 36330 36363
row 36362 36364 1075 1195
kc 1200 17184
= 33128 1098
imp 36367 1074
inj 568 811
law 36369
row 36366 36364 36368 36370
kc 1197 17184
row 36372 36364 35737 35739
kc 1200 17189
row 36374 36364 36330 1195
kc 1197 17189
= 36329 1098
+ 137 20
= 36378 7
subst 36379 32765 1098 36372 36374
row 36376 36364 36377 36380
kc 1200 17191
= 36329 33128
addS 28 7
law 36384
row 36382 36364 36383 36385
kc 1197 17191
= 36329 36329
refl 36329
law 36389
row 36387 36364 36388 36390
kc 1200 17194
= 33128 36329
= 7 36378
subst 36394 36329 33128 36382 36387
row 36392 36364 36393 36395
kc 1197 17194
subst 33141 36329 1098 36376 36392
row 36397 36364 36367 36398
kc 1200 17197
mp 36367 36366 36397
row 36400 36364 1074 36401
kc 1197 17197
mp 1074 36362 36400
row 36403 36364 1069 36404
kc 1200 17203
intro 36403
row 36406 36363 36331 36407
kc 1197 17203
intro 36406
row 36409 1110 36332 36410
kc 1200 17209
gen 36409
row 36412 1110 36333 36413
kc 1197 17209
mp 36333 36359 36412
row 36415 1110 1076 36416
kc 1200 17211
gen 36415
row 36418 1110 1077 36419
kc 1197 17211
gen 36418
row 36421 1110 1078 36422
kc 1200 17219
mp 1078 36322 36421
row 36424 1110 1210 36425
kc 1197 17219
imp 1084 1210
intro 36424
row 36427 1109 36428 36429
kc 1200 17226
row 36431 1109 1094 1195
kc 1197 17226
spec 1093 8 36431
row 36433 1109 10106 36434
kc 1200 17231
+ 28 961
= 579 36437
all 36438
spec 10105 28 36433
row 36436 1109 36439 36440
kc 1197 17231
+ 22576 7
= 36443 1080
spec 36438 7 36436
row 36442 1109 36444 36445
kc 1200 17233
row 36447 1109 1097 1195
kc 1197 17233
spec 1096 28 36447
row 36449 1109 21421 36450
kc 1200 17238
spec 21420 8 36449
row 36452 1109 22588 36453
kc 1197 17238
= 1085 1085
refl 1085
law 36457
row 36455 1109 36456 36458
kc 1200 17244
= 1085 36443
+ 149 8
= 36462 1067
subst 36463 112 22576 36452 36455
row 36460 1109 36461 36464
kc 1197 17244
= 1085 1080
= 36462 7
subst 36468 36443 1080 36442 36460
row 36466 1109 36467 36469
kc 1200 17248
row 36471 1109 1094 1195
kc 1197 17248
spec 1093 28 36471
row 36473 1109 13046 36474
kc 1200 17254
+ 149 7
+ 137 568
= 36477 36478
all 36479
spec 13045 8 36473
row 36476 1109 36480 36481
kc 1197 17254
spec 36479 7 36476
row 36483 1109 1091 36484
kc 1200 17260
row 36486 1109 36456 36458
kc 1197 17260
= 1079 1085
= 7 36462
subst 36490 1085 1079 36483 36486
row 36488 1109 36489 36491
kc 1200 17262
+ 137 112
= 36494 7
subst 36495 1085 1080 36466 36488
row 36493 1109 1081 36496
kc 1197 17262
gen 36493
row 36498 1109 1082 36499
kc 1200 17265
gen 36498
row 36501 1109 1083 36502
kc 1197 17265
gen 36501
row 36504 1109 1084 36505
kc 1200 17272
mp 1084 36427 36504
row 36507 1109 1210 36508
kc 1197 17272
imp 1090 1210
intro 36507
row 36510 1108 36511 36512
kc 1200 17277
row 36514 1108 1094 1195
kc 1197 17277
spec 1093 28 36514
row 36516 1108 13046 36517
kc 1200 17283
spec 13045 7 36516
row 36519 1108 10105 36520
kc 1197 17283
+ 28 1067
= 1086 36523
spec 10104 8 36519
row 36522 1108 36524 36525
kc 1200 17285
= 1086 1086
refl 1086
law 36529
row 36527 1108 36528 36530
kc 1197 17285
= 36523 1086
+ 955 28
= 7 36534
subst 36535 1086 36523 36522 36527
row 36532 1108 36533 36536
kc 1200 17288
row 36538 1108 1097 1195
kc 1197 17288
spec 1096 8 36538
row 36540 1108 10889 36541
kc 1200 17291
spec 10888 7 36540
row 36543 1108 1095 36544
kc 1197 17291
= 1079 1079
refl 1079
law 36548
row 36546 1108 36547 36549
kc 1200 17293
= 1079 36523
= 36494 961
subst 36553 811 1067 36543 36546
row 36551 1108 36552 36554
kc 1197 17293
= 1079 1086
subst 36495 36523 1086 36532 36551
row 36556 1108 36557 36558
kc 1200 17296
row 36560 1108 1094 1195
kc 1197 17296
spec 1093 28 36560
row 36562 1108 13046 36563
kc 1200 17299
spec 13045 8 36562
row 36565 1108 36480 36566
kc 1197 17299
spec 36479 7 36565
row 36568 1108 1091 36569
kc 1200 17301
subst 36468 1079 1086 36556 36568
row 36571 1108 1087 36572
kc 1197 17301
gen 36571
row 36574 1108 1088 36575
kc 1200 17304
gen 36574
row 36577 1108 1089 36578
kc 1197 17304
gen 36577
row 36580 1108 1090 36581
kc 1200 17307
mp 1090 36510 36580
row 36583 1108 1210 36584
kc 1197 17307
imp 1094 1210
intro 36583
row 36586 1107 36587 36588
kc 1200 17313
+ 811 1
+ 8 15187
= 36591 36592
+ 112 922
+ 28 32765
= 36594 36595
imp 1091 36596
all 36597
imp 36598 1092
imp 36593 36599
ind 1091
row 36590 1107 36600 36601
kc 1197 17313
row 36603 1107 29405 29407
kc 1200 17319
= 15187 15187
refl 15187
law 36607
row 36605 1107 36606 36608
kc 1197 17319
= 7 15187
= 7 23317
subst 36612 15187 7 36603 36605
row 36610 1107 36611 36613
kc 1200 17324
row 36615 1107 23333 23335
kc 1197 17324
= 811 36592
= 112 568
subst 36619 7 15187 36610 36615
row 36617 1107 36618 36620
kc 1200 17328
= 36591 811
add0 811
law 36624
row 36622 1107 36623 36625
kc 1197 17328
+ 112 1
= 36628 7
subst 36629 811 36592 36617 36622
row 36627 1107 36593 36630
kc 1200 17330
mp 36593 36590 36627
row 36632 1107 36599 36633
kc 1197 17330
cc 1091 1107
row 36635 36636 35737 35739
kc 1200 17336
row 36638 36636 32933 32935
kc 1197 17336
= 1098 32765
= 7 32939
subst 36642 32765 1098 36635 36638
row 36640 36636 36641 36643
kc 1200 17342
+ 28 1098
= 36646 36646
refl 36646
law 36648
row 36645 36636 36647 36649
kc 1197 17342
= 36646 36595
+ 137 35731
= 36653 961
subst 36654 1098 32765 36640 36645
row 36651 36636 36652 36655
kc 1200 17347
s 1079
= 36646 36658
addS 28 811
law 36660
row 36657 36636 36659 36661
kc 1197 17347
row 36663 36636 36647 36649
kc 1200 17349
= 36658 36646
= 7 36653
subst 36667 36646 36658 36657 36663
row 36665 36636 36666 36668
kc 1197 17349
= 36658 36595
s 36494
= 36672 7
subst 36673 36646 36595 36651 36665
row 36670 36636 36671 36674
kc 1200 17353
row 36676 36636 1091 1195
kc 1197 17353
s 1085
= 36679 36679
refl 36679
law 36681
row 36678 36636 36680 36682
kc 1200 17360
= 36679 36658
s 36462
= 36686 922
subst 36687 1085 1079 36676 36678
row 36684 36636 36685 36688
kc 1197 17360
= 36679 36595
= 36686 7
subst 36692 36658 36595 36670 36684
row 36690 36636 36691 36693
kc 1200 17366
= 36594 36679
addS 112 7
law 36697
row 36695 36636 36696 36698
kc 1197 17366
+ 149 20
= 36701 7
subst 36702 36679 36595 36690 36695
row 36700 36636 36596 36703
kc 1200 17368
intro 36700
row 36705 1107 36597 36706
kc 1197 17368
gen 36705
row 36708 1107 36598 36709
kc 1200 17371
mp 36598 36632 36708
row 36711 1107 1092 36712
kc 1197 17371
gen 36711
row 36714 1107 1093 36715
kc 1200 17375
gen 36714
row 36717 1107 1094 36718
kc 1197 17375
mp 1094 36586 36717
row 36720 1107 1210 36721
kc 1200 17381
imp 1097 1210
intro 36720
row 36723 1106 36724 36725
kc 1197 17381
= 15187 1014
+ 922 8
= 32765 36729
imp 1095 36730
all 36731
imp 36732 1096
imp 36728 36733
ind 1095
row 36727 1106 36734 36735
kc 1200 17387
row 36737 1106 1103 1195
kc 1197 17387
spec 1102 7 36737
row 36739 1106 1102 36740
kc 1200 17389
= 1014 1014
refl 1014
law 36744
row 36742 1106 36743 36745
kc 1197 17389
= 7 1014
= 7 28314
subst 36749 1014 7 36739 36742
row 36747 1106 36748 36750
kc 1200 17392
row 36752 1106 29405 29407
kc 1197 17392
subst 35106 7 1014 36747 36752
row 36754 1106 36728 36755
kc 1200 17399
mp 36728 36727 36754
row 36757 1106 36733 36758
kc 1197 17399
cc 1095 1106
row 36760 36761 1101 1195
kc 1200 17404
spec 1100 7 36760
row 36763 36761 1100 36764
kc 1197 17404
s 1067
= 36729 36767
spec 1099 8 36763
row 36766 36761 36768 36769
kc 1200 17406
= 36729 36729
refl 36729
law 36773
row 36771 36761 36772 36774
kc 1197 17406
= 36767 36729
+ 20 28
= 7 36778
subst 36779 36729 36767 36766 36771
row 36776 36761 36777 36780
kc 1200 17411
row 36782 36761 1095 1195
kc 1197 17411
= 1098 1098
refl 1098
law 36786
row 36784 36761 36785 36787
kc 1200 17417
= 1098 36767
= 35731 922
subst 36791 811 1067 36782 36784
row 36789 36761 36790 36792
kc 1197 17417
= 1098 36729
= 35731 7
subst 36796 36767 36729 36776 36789
row 36794 36761 36795 36797
kc 1200 17421
row 36799 36761 35737 35739
kc 1197 17421
subst 32945 1098 36729 36794 36799
row 36801 36761 36730 36802
kc 1200 17427
intro 36801
row 36804 1106 36731 36805
kc 1197 17427
gen 36804
row 36807 1106 36732 36808
kc 1200 17435
mp 36732 36757 36807
row 36810 1106 1096 36811
kc 1197 17435
gen 36810
row 36813 1106 1097 36814
kc 1200 17437
mp 1097 36723 36813
row 36816 1106 1210 36817
kc 1197 17437
imp 1101 1210
intro 36816
row 36819 1105 36820 36821
kc 1200 17440
+ 922 1
= 36824 29410
+ 20 922
s 32765
= 36826 36827
imp 1099 36828
all 36829
imp 36830 1100
imp 36825 36831
ind 1099
row 36823 1105 36832 36833
kc 1197 17440
row 36835 1105 29405 29407
kc 1200 17447
row 36837 1105 36606 36608
kc 1197 17447
subst 36612 15187 7 36835 36837
row 36839 1105 36611 36840
kc 1200 17452
row 36842 1105 32632 32638
kc 1197 17452
= 922 29410
subst 32592 7 15187 36839 36842
row 36844 1105 36845 36846
kc 1200 17458
= 36824 922
add0 922
law 36850
row 36848 1105 36849 36851
kc 1197 17458
+ 20 1
= 36854 7
subst 36855 922 29410 36844 36848
row 36853 1105 36825 36856
kc 1200 17460
mp 36825 36823 36853
row 36858 1105 36831 36859
kc 1197 17460
cc 1099 1105
row 36861 36862 35737 35739
kc 1200 17463
row 36864 36862 32933 32935
kc 1197 17463
subst 36642 32765 1098 36861 36864
row 36866 36862 36641 36867
kc 1200 17466
s 1098
= 36870 36870
refl 36870
law 36872
row 36869 36862 36871 36873
kc 1197 17466
= 36870 36827
s 35731
= 36877 922
subst 36878 1098 32765 36866 36869
row 36875 36862 36876 36879
kc 1200 17468
row 36881 36862 1099 1195
kc 1197 17468
s 21
= 36884 36884
refl 36884
law 36886
row 36883 36862 36885 36887
kc 1200 17471
= 36884 36870
s 32781
= 36891 922
subst 36892 21 1098 36881 36883
row 36889 36862 36890 36893
kc 1197 17471
= 36884 36827
= 36891 7
subst 36897 36870 36827 36875 36889
row 36895 36862 36896 36898
kc 1200 17474
= 36826 36884
addS 20 7
law 36902
row 36900 36862 36901 36903
kc 1197 17474
+ 356 20
= 36906 7
subst 36907 36884 36827 36895 36900
row 36905 36862 36828 36908
kc 1200 17476
intro 36905
row 36910 1105 36829 36911
kc 1197 17476
gen 36910
row 36913 1105 36830 36914
kc 1200 17479
mp 36830 36858 36913
row 36916 1105 1100 36917
kc 1197 17479
gen 36916
row 36919 1105 1101 36920
kc 1200 17482
mp 1101 36819 36919
row 36922 1105 1210 36923
kc 1197 17482
imp 1103 1210
intro 36922
row 36925 1104 36926 36927
kc 1200 17484
+ 1 922
= 36930 922
imp 1102 36931
all 36932
imp 36933 1103
imp 19951 36934
ind 1102
row 36929 1104 36935 36936
kc 1197 17484
row 36938 1104 19951 19953
kc 1200 17488
mp 19951 36929 36938
row 36940 1104 36934 36941
kc 1197 17488
cc 1102 1104
row 36943 36944 1102 1195
kc 1200 17492
s 1014
= 36947 36947
refl 36947
law 36949
row 36946 36944 36948 36950
kc 1197 17492
= 36947 922
s 28314
= 36954 922
subst 36955 1014 7 36943 36946
row 36952 36944 36953 36956
kc 1200 17494
= 36930 36947
addS 1 7
law 36960
row 36958 36944 36959 36961
kc 1197 17494
+ 1 20
= 36964 7
subst 36965 36947 922 36952 36958
row 36963 36944 36931 36966
kc 1200 17499
intro 36963
row 36968 1104 36932 36969
kc 1197 17499
gen 36968
row 36971 1104 36933 36972
kc 1200 17501
mp 36933 36940 36971
row 36974 1104 1103 36975
kc 1197 17501
mp 1103 36925 36974
row 36977 1104 1210 36978
rn
rc 36979 36980
rc 36976 36981
rc 36973 36982
rc 36970 36983
rc 36967 36984
rc 36962 36985
rc 36957 36986
rc 36951 36987
rc 36945 36988
rc 36942 36989
rc 36939 36990
rc 36937 36991
rc 36928 36992
rc 36924 36993
rc 36921 36994
rc 36918 36995
rc 36915 36996
rc 36912 36997
rc 36909 36998
rc 36904 36999
rc 36899 37000
rc 36894 37001
rc 36888 37002
rc 36882 37003
rc 36880 37004
rc 36874 37005
rc 36868 37006
rc 36865 37007
rc 36863 37008
rc 36860 37009
rc 36857 37010
rc 36852 37011
rc 36847 37012
rc 36843 37013
rc 36841 37014
rc 36838 37015
rc 36836 37016
rc 36834 37017
rc 36822 37018
rc 36818 37019
rc 36815 37020
rc 36812 37021
rc 36809 37022
rc 36806 37023
rc 36803 37024
rc 36800 37025
rc 36798 37026
rc 36793 37027
rc 36788 37028
rc 36783 37029
rc 36781 37030
rc 36775 37031
rc 36770 37032
rc 36765 37033
rc 36762 37034
rc 36759 37035
rc 36756 37036
rc 36753 37037
rc 36751 37038
rc 36746 37039
rc 36741 37040
rc 36738 37041
rc 36736 37042
rc 36726 37043
rc 36722 37044
rc 36719 37045
rc 36716 37046
rc 36713 37047
rc 36710 37048
rc 36707 37049
rc 36704 37050
rc 36699 37051
rc 36694 37052
rc 36689 37053
rc 36683 37054
rc 36677 37055
rc 36675 37056
rc 36669 37057
rc 36664 37058
rc 36662 37059
rc 36656 37060
rc 36650 37061
rc 36644 37062
rc 36639 37063
rc 36637 37064
rc 36634 37065
rc 36631 37066
rc 36626 37067
rc 36621 37068
rc 36616 37069
rc 36614 37070
rc 36609 37071
rc 36604 37072
rc 36602 37073
rc 36589 37074
rc 36585 37075
rc 36582 37076
rc 36579 37077
rc 36576 37078
rc 36573 37079
rc 36570 37080
rc 36567 37081
rc 36564 37082
rc 36561 37083
rc 36559 37084
rc 36555 37085
rc 36550 37086
rc 36545 37087
rc 36542 37088
rc 36539 37089
rc 36537 37090
rc 36531 37091
rc 36526 37092
rc 36521 37093
rc 36518 37094
rc 36515 37095
rc 36513 37096
rc 36509 37097
rc 36506 37098
rc 36503 37099
rc 36500 37100
rc 36497 37101
rc 36492 37102
rc 36487 37103
rc 36485 37104
rc 36482 37105
rc 36475 37106
rc 36472 37107
rc 36470 37108
rc 36465 37109
rc 36459 37110
rc 36454 37111
rc 36451 37112
rc 36448 37113
rc 36446 37114
rc 36441 37115
rc 36435 37116
rc 36432 37117
rc 36430 37118
rc 36426 37119
rc 36423 37120
rc 36420 37121
rc 36417 37122
rc 36414 37123
rc 36411 37124
rc 36408 37125
rc 36405 37126
rc 36402 37127
rc 36399 37128
rc 36396 37129
rc 36391 37130
rc 36386 37131
rc 36381 37132
rc 36375 37133
rc 36373 37134
rc 36371 37135
rc 36365 37136
rc 36361 37137
rc 36358 37138
rc 36355 37139
rc 36352 37140
rc 36349 37141
rc 36347 37142
rc 36345 37143
rc 36342 37144
rc 36340 37145
rc 36337 37146
rc 36325 37147
rc 36321 37148
rc 36318 37149
rc 36315 37150
rc 36312 37151
rc 36309 37152
rc 36306 37153
rc 36303 37154
rc 36300 37155
rc 36297 37156
rc 36294 37157
rc 36292 37158
rc 36287 37159
rc 36285 37160
rc 36281 37161
rc 36278 37162
rc 36276 37163
rc 36273 37164
rc 36267 37165
rc 36260 37166
rc 36257 37167
rc 36253 37168
rc 36250 37169
rc 36247 37170
rc 36244 37171
rc 36241 37172
rc 36236 37173
rc 36231 37174
rc 36225 37175
rc 36219 37176
rc 36216 37177
rc 36213 37178
rc 36209 37179
rc 36198 37180
rc 36194 37181
rc 36191 37182
rc 36188 37183
rc 36184 37184
rc 36179 37185
rc 36174 37186
rc 36168 37187
rc 36162 37188
rc 36160 37189
rc 36157 37190
rc 36155 37191
rc 36151 37192
rc 36148 37193
rc 36145 37194
rc 36142 37195
rc 36139 37196
rc 36134 37197
rc 36129 37198
rc 36123 37199
rc 36117 37200
rc 36112 37201
rc 36105 37202
rc 36099 37203
rc 36093 37204
rc 36087 37205
rc 36081 37206
rc 36078 37207
rc 36075 37208
rc 36071 37209
rc 36060 37210
rc 36056 37211
rc 36053 37212
rc 36050 37213
rc 36047 37214
rc 36044 37215
rc 36041 37216
rc 36036 37217
rc 36031 37218
rc 36026 37219
rc 36020 37220
rc 36018 37221
rc 36016 37222
rc 36010 37223
rc 36004 37224
rc 35999 37225
rc 35992 37226
rc 35986 37227
rc 35981 37228
rc 35973 37229
rc 35965 37230
rc 35963 37231
rc 35956 37232
rc 35951 37233
rc 35949 37234
rc 35942 37235
rc 35936 37236
rc 35930 37237
rc 35927 37238
rc 35925 37239
rc 35922 37240
rc 35919 37241
rc 35915 37242
rc 35913 37243
rc 35909 37244
rc 35906 37245
rc 35904 37246
rc 35902 37247
rc 35897 37248
rc 35892 37249
rc 35887 37250
rc 35875 37251
rc 35871 37252
rc 35868 37253
rc 35865 37254
rc 35862 37255
rc 35859 37256
rc 35856 37257
rc 35852 37258
rc 35850 37259
rc 35845 37260
rc 35840 37261
rc 35835 37262
rc 35833 37263
rc 35827 37264
rc 35822 37265
rc 35817 37266
rc 35814 37267
rc 35811 37268
rc 35808 37269
rc 35804 37270
rc 35802 37271
rc 35797 37272
rc 35792 37273
rc 35789 37274
rc 35787 37275
rc 35777 37276
rc 35773 37277
rc 35770 37278
rc 35767 37279
rc 35764 37280
rc 35761 37281
rc 35758 37282
rc 35755 37283
rc 35751 37284
rc 35745 37285
rc 35740 37286
rc 35735 37287
rc 35728 37288
rc 35722 37289
rc 35717 37290
rc 35710 37291
rc 35704 37292
rc 35702 37293
rc 35696 37294
rc 35691 37295
rc 35683 37296
rc 35675 37297
rc 35673 37298
rc 35666 37299
rc 35660 37300
rc 35654 37301
rc 35649 37302
rc 35642 37303
rc 35639 37304
rc 35635 37305
rc 35629 37306
rc 35624 37307
rc 35622 37308
rc 35617 37309
rc 35612 37310
rc 35610 37311
rc 35605 37312
rc 35599 37313
rc 35593 37314
rc 35590 37315
rc 35588 37316
rc 35586 37317
rc 35572 37318
rc 35568 37319
rc 35565 37320
rc 35562 37321
rc 35559 37322
rc 35556 37323
rc 35551 37324
rc 35547 37325
rc 35540 37326
rc 35538 37327
rc 35532 37328
rc 35527 37329
rc 35520 37330
rc 35517 37331
rc 35515 37332
rc 35510 37333
rc 35503 37334
rc 35497 37335
rc 35493 37336
rc 35490 37337
rc 35488 37338
rc 35482 37339
rc 35476 37340
rc 35472 37341
rc 35469 37342
rc 35467 37343
rc 35463 37344
rc 35460 37345
rc 35457 37346
rc 35454 37347
rc 35451 37348
rc 35448 37349
rc 35445 37350
rc 35440 37351
rc 35435 37352
rc 35430 37353
rc 35422 37354
rc 35416 37355
rc 35414 37356
rc 35408 37357
rc 35403 37358
rc 35401 37359
rc 35396 37360
rc 35388 37361
rc 35385 37362
rc 35383 37363
rc 35376 37364
rc 35370 37365
rc 35364 37366
rc 35359 37367
rc 35352 37368
rc 35349 37369
rc 35344 37370
rc 35339 37371
rc 35335 37372
rc 35330 37373
rc 35328 37374
rc 35326 37375
rc 35321 37376
rc 35316 37377
rc 35311 37378
rc 35306 37379
rc 35304 37380
rc 35290 37381
rc 35286 37382
rc 35283 37383
rc 35280 37384
rc 35277 37385
rc 35274 37386
rc 35270 37387
rc 35264 37388
rc 35261 37389
rc 35257 37390
rc 35254 37391
rc 35251 37392
rc 35248 37393
rc 35245 37394
rc 35243 37395
rc 35239 37396
rc 35236 37397
rc 35232 37398
rc 35229 37399
rc 35226 37400
rc 35223 37401
rc 35220 37402
rc 35217 37403
rc 35215 37404
rc 35211 37405
rc 35208 37406
rc 35204 37407
rc 35201 37408
rc 35198 37409
rc 35195 37410
rc 35192 37411
rc 35189 37412
rc 35186 37413
rc 35183 37414
rc 35181 37415
rc 35176 37416
rc 35174 37417
rc 35171 37418
rc 35168 37419
rc 35166 37420
rc 35163 37421
rc 35161 37422
rc 35158 37423
rc 35156 37424
rc 35154 37425
rc 35151 37426
rc 35148 37427
rc 35146 37428
rc 35142 37429
rc 35139 37430
rc 35135 37431
rc 35132 37432
rc 35129 37433
rc 35126 37434
rc 35123 37435
rc 35120 37436
rc 35117 37437
rc 35113 37438
rc 35111 37439
rc 35109 37440
rc 35104 37441
rc 35100 37442
rc 35096 37443
rc 35093 37444
rc 35090 37445
rc 35087 37446
rc 35084 37447
rc 35081 37448
rc 35078 37449
rc 35075 37450
rc 35071 37451
rc 35068 37452
rc 35065 37453
rc 35062 37454
rc 35059 37455
rc 35056 37456
rc 35052 37457
rc 35049 37458
rc 35046 37459
rc 35043 37460
rc 35040 37461
rc 35037 37462
rc 35034 37463
rc 35031 37464
rc 35026 37465
rc 35022 37466
rc 35017 37467
rc 35011 37468
rc 35006 37469
rc 35003 37470
rc 35000 37471
rc 34998 37472
rc 34992 37473
rc 34987 37474
rc 34984 37475
rc 34981 37476
rc 34979 37477
rc 34973 37478
rc 34968 37479
rc 34965 37480
rc 34962 37481
rc 34960 37482
rc 34955 37483
rc 34953 37484
rc 34948 37485
rc 34942 37486
rc 34937 37487
rc 34933 37488
rc 34930 37489
rc 34928 37490
rc 34924 37491
rc 34918 37492
rc 34915 37493
rc 34909 37494
rc 34906 37495
rc 34904 37496
rc 34898 37497
rc 34893 37498
rc 34890 37499
rc 34887 37500
rc 34885 37501
rc 34879 37502
rc 34876 37503
rc 34873 37504
rc 34871 37505
rc 34868 37506
rc 34863 37507
rc 34858 37508
rc 34853 37509
rc 34851 37510
rc 34848 37511
rc 34846 37512
rc 34843 37513
rc 34841 37514
rc 34839 37515
rc 34834 37516
rc 34831 37517
rc 34822 37518
rc 34819 37519
rc 34812 37520
rc 34807 37521
rc 34803 37522
rc 34800 37523
rc 34797 37524
rc 34794 37525
rc 34791 37526
rc 34788 37527
rc 34785 37528
rc 34782 37529
rc 34779 37530
rc 34775 37531
rc 34772 37532
rc 34769 37533
rc 34766 37534
rc 34763 37535
rc 34760 37536
rc 34756 37537
rc 34753 37538
rc 34750 37539
rc 34747 37540
rc 34744 37541
rc 34741 37542
rc 34738 37543
rc 34734 37544
rc 34728 37545
rc 34724 37546
rc 34720 37547
rc 34715 37548
rc 34708 37549
rc 34703 37550
rc 34700 37551
rc 34697 37552
rc 34695 37553
rc 34689 37554
rc 34683 37555
rc 34680 37556
rc 34677 37557
rc 34675 37558
rc 34671 37559
rc 34665 37560
rc 34660 37561
rc 34653 37562
rc 34647 37563
rc 34645 37564
rc 34639 37565
rc 34633 37566
rc 34627 37567
rc 34622 37568
rc 34619 37569
rc 34616 37570
rc 34614 37571
rc 34608 37572
rc 34602 37573
rc 34599 37574
rc 34596 37575
rc 34594 37576
rc 34587 37577
rc 34581 37578
rc 34578 37579
rc 34575 37580
rc 34573 37581
rc 34566 37582
rc 34560 37583
rc 34555 37584
rc 34549 37585
rc 34546 37586
rc 34544 37587
rc 34539 37588
rc 34537 37589
rc 34533 37590
rc 34528 37591
rc 34521 37592
rc 34515 37593
rc 34512 37594
rc 34509 37595
rc 34507 37596
rc 34501 37597
rc 34495 37598
rc 34492 37599
rc 34489 37600
rc 34487 37601
rc 34483 37602
rc 34477 37603
rc 34472 37604
rc 34465 37605
rc 34462 37606
rc 34460 37607
rc 34454 37608
rc 34448 37609
rc 34442 37610
rc 34437 37611
rc 34434 37612
rc 34426 37613
rc 34424 37614
rc 34418 37615
rc 34412 37616
rc 34408 37617
rc 34405 37618
rc 34403 37619
rc 34395 37620
rc 34392 37621
rc 34389 37622
rc 34387 37623
rc 34384 37624
rc 34382 37625
rc 34379 37626
rc 34377 37627
rc 34375 37628
rc 34372 37629
rc 34370 37630
rc 34367 37631
rc 34365 37632
rc 34363 37633
rc 34357 37634
rc 34354 37635
rc 34340 37636
rc 34337 37637
rc 34325 37638
rc 34319 37639
rc 34315 37640
rc 34312 37641
rc 34309 37642
rc 34306 37643
rc 34303 37644
rc 34300 37645
rc 34297 37646
rc 34294 37647
rc 34291 37648
rc 34287 37649
rc 34284 37650
rc 34281 37651
rc 34278 37652
rc 34275 37653
rc 34272 37654
rc 34268 37655
rc 34265 37656
rc 34262 37657
rc 34259 37658
rc 34256 37659
rc 34253 37660
rc 34250 37661
rc 34244 37662
rc 34237 37663
rc 34233 37664
rc 34229 37665
rc 34224 37666
rc 34217 37667
rc 34211 37668
rc 34208 37669
rc 34205 37670
rc 34203 37671
rc 34197 37672
rc 34191 37673
rc 34186 37674
rc 34180 37675
rc 34174 37676
rc 34169 37677
rc 34163 37678
rc 34157 37679
rc 34154 37680
rc 34151 37681
rc 34149 37682
rc 34143 37683
rc 34138 37684
rc 34135 37685
rc 34132 37686
rc 34130 37687
rc 34125 37688
rc 34119 37689
rc 34113 37690
rc 34110 37691
rc 34107 37692
rc 34105 37693
rc 34099 37694
rc 34093 37695
rc 34090 37696
rc 34087 37697
rc 34085 37698
rc 34078 37699
rc 34072 37700
rc 34066 37701
rc 34063 37702
rc 34061 37703
rc 34054 37704
rc 34048 37705
rc 34043 37706
rc 34038 37707
rc 34036 37708
rc 34029 37709
rc 34023 37710
rc 34016 37711
rc 34013 37712
rc 34011 37713
rc 34005 37714
rc 33999 37715
rc 33992 37716
rc 33986 37717
rc 33979 37718
rc 33969 37719
rc 33967 37720
rc 33960 37721
rc 33954 37722
rc 33949 37723
rc 33942 37724
rc 33940 37725
rc 33935 37726
rc 33933 37727
rc 33929 37728
rc 33924 37729
rc 33917 37730
rc 33911 37731
rc 33907 37732
rc 33904 37733
rc 33902 37734
rc 33896 37735
rc 33890 37736
rc 33887 37737
rc 33884 37738
rc 33882 37739
rc 33878 37740
rc 33872 37741
rc 33867 37742
rc 33859 37743
rc 33856 37744
rc 33854 37745
rc 33849 37746
rc 33842 37747
rc 33836 37748
rc 33830 37749
rc 33825 37750
rc 33822 37751
rc 33819 37752
rc 33817 37753
rc 33810 37754
rc 33804 37755
rc 33801 37756
rc 33797 37757
rc 33795 37758
rc 33789 37759
rc 33783 37760
rc 33777 37761
rc 33772 37762
rc 33765 37763
rc 33762 37764
rc 33760 37765
rc 33755 37766
rc 33748 37767
rc 33742 37768
rc 33739 37769
rc 33736 37770
rc 33734 37771
rc 33728 37772
rc 33722 37773
rc 33718 37774
rc 33715 37775
rc 33713 37776
rc 33707 37777
rc 33701 37778
rc 33693 37779
rc 33684 37780
rc 33682 37781
rc 33673 37782
rc 33667 37783
rc 33659 37784
rc 33651 37785
rc 33643 37786
rc 33641 37787
rc 33638 37788
rc 33636 37789
rc 33631 37790
rc 33626 37791
rc 33624 37792
rc 33621 37793
rc 33619 37794
rc 33614 37795
rc 33609 37796
rc 33607 37797
rc 33600 37798
rc 33597 37799
rc 33578 37800
rc 33575 37801
rc 33559 37802
rc 33553 37803
rc 33549 37804
rc 33546 37805
rc 33543 37806
rc 33540 37807
rc 33537 37808
rc 33534 37809
rc 33531 37810
rc 33527 37811
rc 33524 37812
rc 33521 37813
rc 33518 37814
rc 33515 37815
rc 33512 37816
rc 33509 37817
rc 33506 37818
rc 33503 37819
rc 33499 37820
rc 33494 37821
rc 33488 37822
rc 33483 37823
rc 33480 37824
rc 33477 37825
rc 33475 37826
rc 33469 37827
rc 33464 37828
rc 33458 37829
rc 33455 37830
rc 33453 37831
rc 33447 37832
rc 33441 37833
rc 33438 37834
rc 33435 37835
rc 33433 37836
rc 33428 37837
rc 33426 37838
rc 33421 37839
rc 33415 37840
rc 33410 37841
rc 33407 37842
rc 33404 37843
rc 33402 37844
rc 33398 37845
rc 33392 37846
rc 33389 37847
rc 33383 37848
rc 33380 37849
rc 33378 37850
rc 33372 37851
rc 33367 37852
rc 33364 37853
rc 33361 37854
rc 33359 37855
rc 33353 37856
rc 33350 37857
rc 33347 37858
rc 33345 37859
rc 33343 37860
rc 33337 37861
rc 33330 37862
rc 33322 37863
rc 33320 37864
rc 33317 37865
rc 33314 37866
rc 33304 37867
rc 33300 37868
rc 33296 37869
rc 33293 37870
rc 33290 37871
rc 33287 37872
rc 33284 37873
rc 33281 37874
rc 33278 37875
rc 33275 37876
rc 33272 37877
rc 33269 37878
rc 33266 37879
rc 33263 37880
rc 33260 37881
rc 33256 37882
rc 33252 37883
rc 33247 37884
rc 33241 37885
rc 33236 37886
rc 33231 37887
rc 33226 37888
rc 33221 37889
rc 33216 37890
rc 33211 37891
rc 33206 37892
rc 33201 37893
rc 33199 37894
rc 33196 37895
rc 33193 37896
rc 33191 37897
rc 33185 37898
rc 33182 37899
rc 33178 37900
rc 33175 37901
rc 33173 37902
rc 33167 37903
rc 33162 37904
rc 33159 37905
rc 33156 37906
rc 33154 37907
rc 33149 37908
rc 33147 37909
rc 33143 37910
rc 33138 37911
rc 33132 37912
rc 33126 37913
rc 33123 37914
rc 33120 37915
rc 33118 37916
rc 33113 37917
rc 33108 37918
rc 33104 37919
rc 33099 37920
rc 33091 37921
rc 33085 37922
rc 33079 37923
rc 33075 37924
rc 33069 37925
rc 33064 37926
rc 33059 37927
rc 33056 37928
rc 33054 37929
rc 33048 37930
rc 33042 37931
rc 33038 37932
rc 33035 37933
rc 33033 37934
rc 33027 37935
rc 33024 37936
rc 33021 37937
rc 33019 37938
rc 33016 37939
rc 33014 37940
rc 33011 37941
rc 33009 37942
rc 33007 37943
rc 33004 37944
rc 33001 37945
rc 32995 37946
rc 32991 37947
rc 32987 37948
rc 32984 37949
rc 32981 37950
rc 32978 37951
rc 32975 37952
rc 32972 37953
rc 32969 37954
rc 32966 37955
rc 32963 37956
rc 32960 37957
rc 32957 37958
rc 32954 37959
rc 32951 37960
rc 32947 37961
rc 32942 37962
rc 32936 37963
rc 32931 37964
rc 32928 37965
rc 32925 37966
rc 32923 37967
rc 32920 37968
rc 32918 37969
rc 32915 37970
rc 32913 37971
rc 32911 37972
rc 32908 37973
rc 32905 37974
rc 32903 37975
rc 32897 37976
rc 32894 37977
rc 32891 37978
rc 32888 37979
rc 32886 37980
rc 32883 37981
rc 32881 37982
rc 32878 37983
rc 32875 37984
rc 32873 37985
rc 32868 37986
rc 32866 37987
rc 32862 37988
rc 32857 37989
rc 32852 37990
rc 32849 37991
rc 32846 37992
rc 32844 37993
rc 32841 37994
rc 32839 37995
rc 32836 37996
rc 32834 37997
rc 32832 37998
rc 32829 37999
rc 32826 38000
rc 32824 38001
rc 32818 38002
rc 32815 38003
rc 32809 38004
rc 32806 38005
rc 32804 38006
rc 32797 38007
rc 32792 38008
rc 32789 38009
rc 32786 38010
rc 32784 38011
rc 32778 38012
rc 32776 38013
rc 32773 38014
rc 32771 38015
rc 32769 38016
rc 32763 38017
rc 32755 38018
rc 32746 38019
rc 32744 38020
rc 32740 38021
rc 32735 38022
rc 32731 38023
rc 32727 38024
rc 32724 38025
rc 32721 38026
rc 32718 38027
rc 32715 38028
rc 32712 38029
rc 32709 38030
rc 32706 38031
rc 32703 38032
rc 32700 38033
rc 32698 38034
rc 32696 38035
rc 32692 38036
rc 32689 38037
rc 32687 38038
rc 32684 38039
rc 32682 38040
rc 32679 38041
rc 32676 38042
rc 32673 38043
rc 32671 38044
rc 32668 38045
rc 32664 38046
rc 32660 38047
rc 32657 38048
rc 32654 38049
rc 32651 38050
rc 32648 38051
rc 32645 38052
rc 32642 38053
rc 32639 38054
rc 32635 38055
rc 32630 38056
rc 32625 38057
rc 32622 38058
rc 32619 38059
rc 32616 38060
rc 32612 38061
rc 32609 38062
rc 32607 38063
rc 32602 38064
rc 32582 38065
rc 32578 38066
rc 32575 38067
rc 32572 38068
rc 32569 38069
rc 32566 38070
rc 32562 38071
rc 32559 38072
rc 32556 38073
rc 32553 38074
rc 32550 38075
rc 32547 38076
rc 32544 38077
rc 32537 38078
rc 32530 38079
rc 32528 38080
rc 32525 38081
rc 32523 38082
rc 32521 38083
rc 32518 38084
rc 32515 38085
rc 32512 38086
rc 32509 38087
rc 32505 38088
rc 32502 38089
rc 32499 38090
rc 32496 38091
rc 32493 38092
rc 32486 38093
rc 32483 38094
rc 32480 38095
rc 32477 38096
rc 32474 38097
rc 32471 38098
rc 32468 38099
rc 32466 38100
rc 32458 38101
rc 32453 38102
rc 32451 38103
rc 32448 38104
rc 32446 38105
rc 32444 38106
rc 32441 38107
rc 32438 38108
rc 32436 38109
rc 32432 38110
rc 32429 38111
rc 32427 38112
rc 32424 38113
rc 32422 38114
rc 32420 38115
rc 32404 38116
rc 32401 38117
rc 32399 38118
rc 32396 38119
rc 32393 38120
rc 32386 38121
rc 32383 38122
rc 32380 38123
rc 32377 38124
rc 32374 38125
rc 32370 38126
rc 32367 38127
rc 32364 38128
rc 32362 38129
rc 32357 38130
rc 32341 38131
rc 32337 38132
rc 32334 38133
rc 32331 38134
rc 32328 38135
rc 32325 38136
rc 32322 38137
rc 32319 38138
rc 32315 38139
rc 32312 38140
rc 32309 38141
rc 32306 38142
rc 32303 38143
rc 32300 38144
rc 32297 38145
rc 32294 38146
rc 32291 38147
rc 32288 38148
rc 32285 38149
rc 32282 38150
rc 32279 38151
rc 32276 38152
rc 32271 38153
rc 32268 38154
rc 32266 38155
rc 32264 38156
rc 32261 38157
rc 32259 38158
rc 32257 38159
rc 32255 38160
rc 32252 38161
rc 32249 38162
rc 32246 38163
rc 32243 38164
rc 32240 38165
rc 32236 38166
rc 32233 38167
rc 32230 38168
rc 32227 38169
rc 32224 38170
rc 32221 38171
rc 32218 38172
rc 32215 38173
rc 32210 38174
rc 32206 38175
rc 32201 38176
rc 32195 38177
rc 32190 38178
rc 32185 38179
rc 32180 38180
rc 32175 38181
rc 32170 38182
rc 32165 38183
rc 32159 38184
rc 32153 38185
rc 32151 38186
rc 32147 38187
rc 32144 38188
rc 32142 38189
rc 32136 38190
rc 32130 38191
rc 32123 38192
rc 32120 38193
rc 32118 38194
rc 32115 38195
rc 32113 38196
rc 32110 38197
rc 32107 38198
rc 32105 38199
rc 32100 38200
rc 32098 38201
rc 32093 38202
rc 32087 38203
rc 32081 38204
rc 32078 38205
rc 32075 38206
rc 32073 38207
rc 32070 38208
rc 32068 38209
rc 32065 38210
rc 32063 38211
rc 32061 38212
rc 32058 38213
rc 32055 38214
rc 32053 38215
rc 32047 38216
rc 32042 38217
rc 32035 38218
rc 32027 38219
rc 32025 38220
rc 32018 38221
rc 32012 38222
rc 32009 38223
rc 32006 38224
rc 32004 38225
rc 32001 38226
rc 31999 38227
rc 31997 38228
rc 31994 38229
rc 31992 38230
rc 31987 38231
rc 31982 38232
rc 31980 38233
rc 31977 38234
rc 31974 38235
rc 31958 38236
rc 31955 38237
rc 31953 38238
rc 31950 38239
rc 31947 38240
rc 31943 38241
rc 31936 38242
rc 31931 38243
rc 31927 38244
rc 31924 38245
rc 31921 38246
rc 31918 38247
rc 31915 38248
rc 31912 38249
rc 31909 38250
rc 31906 38251
rc 31903 38252
rc 31900 38253
rc 31898 38254
rc 31895 38255
rc 31892 38256
rc 31890 38257
rc 31887 38258
rc 31885 38259
rc 31882 38260
rc 31876 38261
rc 31874 38262
rc 31869 38263
rc 31866 38264
rc 31863 38265
rc 31861 38266
rc 31858 38267
rc 31853 38268
rc 31849 38269
rc 31846 38270
rc 31843 38271
rc 31840 38272
rc 31837 38273
rc 31834 38274
rc 31831 38275
rc 31828 38276
rc 31826 38277
rc 31824 38278
rc 31821 38279
rc 31819 38280
rc 31816 38281
rc 31813 38282
rc 31810 38283
rc 31807 38284
rc 31804 38285
rc 31800 38286
rc 31797 38287
rc 31794 38288
rc 31791 38289
rc 31788 38290
rc 31785 38291
rc 31782 38292
rc 31779 38293
rc 31776 38294
rc 31773 38295
rc 31771 38296
rc 31769 38297
rc 31766 38298
rc 31763 38299
rc 31761 38300
rc 31758 38301
rc 31755 38302
rc 31752 38303
rc 31750 38304
rc 31747 38305
rc 31744 38306
rc 31742 38307
rc 31736 38308
rc 31733 38309
rc 31730 38310
rc 31726 38311
rc 31723 38312
rc 31720 38313
rc 31717 38314
rc 31714 38315
rc 31711 38316
rc 31708 38317
rc 31705 38318
rc 31702 38319
rc 31699 38320
rc 31696 38321
rc 31693 38322
rc 31689 38323
rc 31686 38324
rc 31683 38325
rc 31681 38326
rc 31677 38327
rc 31674 38328
rc 31672 38329
rc 31668 38330
rc 31665 38331
rc 31662 38332
rc 31659 38333
rc 31656 38334
rc 31654 38335
rc 31649 38336
rc 31644 38337
rc 31642 38338
rc 31637 38339
rc 31631 38340
rc 31629 38341
rc 31626 38342
rc 31623 38343
rc 31620 38344
rc 31617 38345
rc 31614 38346
rc 31610 38347
rc 31605 38348
rc 31602 38349
rc 31599 38350
rc 31596 38351
rc 31593 38352
rc 31591 38353
rc 31588 38354
rc 31585 38355
rc 31583 38356
rc 31574 38357
rc 31559 38358
rc 31541 38359
rc 31522 38360
rc 31520 38361
rc 31517 38362
rc 31514 38363
rc 31510 38364
rc 31505 38365
rc 31500 38366
rc 31495 38367
rc 31489 38368
rc 31487 38369
rc 31472 38370
rc 31456 38371
rc 31453 38372
rc 31451 38373
rc 31437 38374
rc 31422 38375
rc 31405 38376
rc 31403 38377
rc 31400 38378
rc 31397 38379
rc 31394 38380
rc 31392 38381
rc 31389 38382
rc 31386 38383
rc 31384 38384
rc 31374 38385
rc 31358 38386
rc 31339 38387
rc 31318 38388
rc 31316 38389
rc 31313 38390
rc 31310 38391
rc 31306 38392
rc 31301 38393
rc 31296 38394
rc 31291 38395
rc 31285 38396
rc 31283 38397
rc 31268 38398
rc 31251 38399
rc 31248 38400
rc 31246 38401
rc 31231 38402
rc 31215 38403
rc 31212 38404
rc 31210 38405
rc 31194 38406
rc 31169 38407
rc 31149 38408
rc 31147 38409
rc 31135 38410
rc 31127 38411
rc 31123 38412
rc 31120 38413
rc 31117 38414
rc 31114 38415
rc 31111 38416
rc 31108 38417
rc 31105 38418
rc 31102 38419
rc 31099 38420
rc 31096 38421
rc 31093 38422
rc 31089 38423
rc 31086 38424
rc 31083 38425
rc 31080 38426
rc 31077 38427
rc 31074 38428
rc 31062 38429
rc 31060 38430
rc 31058 38431
rc 31054 38432
rc 31051 38433
rc 31048 38434
rc 31044 38435
rc 31041 38436
rc 31038 38437
rc 31035 38438
rc 31032 38439
rc 31030 38440
rc 31026 38441
rc 31022 38442
rc 31018 38443
rc 31015 38444
rc 31012 38445
rc 31008 38446
rc 31005 38447
rc 31002 38448
rc 30999 38449
rc 30996 38450
rc 30994 38451
rc 30990 38452
rc 30987 38453
rc 30983 38454
rc 30980 38455
rc 30972 38456
rc 30970 38457
rc 30968 38458
rc 30964 38459
rc 30961 38460
rc 30958 38461
rc 30954 38462
rc 30951 38463
rc 30948 38464
rc 30945 38465
rc 30942 38466
rc 30940 38467
rc 30936 38468
rc 30932 38469
rc 30928 38470
rc 30925 38471
rc 30922 38472
rc 30918 38473
rc 30915 38474
rc 30912 38475
rc 30909 38476
rc 30906 38477
rc 30904 38478
rc 30900 38479
rc 30897 38480
rc 30893 38481
rc 30890 38482
rc 30887 38483
rc 30884 38484
rc 30880 38485
rc 30878 38486
rc 30873 38487
rc 30868 38488
rc 30866 38489
rc 30864 38490
rc 30859 38491
rc 30854 38492
rc 30851 38493
rc 30846 38494
rc 30843 38495
rc 30840 38496
rc 30838 38497
rc 30835 38498
rc 30833 38499
rc 30830 38500
rc 30828 38501
rc 30825 38502
rc 30822 38503
rc 30819 38504
rc 30816 38505
rc 30813 38506
rc 30810 38507
rc 30808 38508
rc 30805 38509
rc 30802 38510
rc 30800 38511
rc 30797 38512
rc 30795 38513
rc 30792 38514
rc 30790 38515
rc 30787 38516
rc 30784 38517
rc 30781 38518
rc 30778 38519
rc 30775 38520
rc 30772 38521
rc 30770 38522
rc 30767 38523
rc 30764 38524
rc 30762 38525
rc 30756 38526
rc 30750 38527
rc 30743 38528
rc 30741 38529
rc 30738 38530
rc 30735 38531
rc 30732 38532
rc 30730 38533
rc 30727 38534
rc 30725 38535
rc 30722 38536
rc 30720 38537
rc 30714 38538
rc 30698 38539
rc 30682 38540
rc 30666 38541
rc 30663 38542
rc 30660 38543
rc 30658 38544
rc 30655 38545
rc 30652 38546
rc 30650 38547
rc 30647 38548
rc 30645 38549
rc 30642 38550
rc 30640 38551
rc 30634 38552
rc 30618 38553
rc 30602 38554
rc 30586 38555
rc 30574 38556
rc 30560 38557
rc 30558 38558
rc 30549 38559
rc 30535 38560
rc 30533 38561
rc 30508 38562
rc 30483 38563
rc 30480 38564
rc 30477 38565
rc 30474 38566
rc 30470 38567
rc 30467 38568
rc 30464 38569
rc 30461 38570
rc 30458 38571
rc 30456 38572
rc 30452 38573
rc 30448 38574
rc 30445 38575
rc 30442 38576
rc 30439 38577
rc 30437 38578
rc 30434 38579
rc 30431 38580
rc 30429 38581
rc 30424 38582
rc 30421 38583
rc 30418 38584
rc 30416 38585
rc 30408 38586
rc 30402 38587
rc 30398 38588
rc 30395 38589
rc 30392 38590
rc 30389 38591
rc 30386 38592
rc 30383 38593
rc 30380 38594
rc 30377 38595
rc 30374 38596
rc 30371 38597
rc 30368 38598
rc 30365 38599
rc 30362 38600
rc 30359 38601
rc 30356 38602
rc 30354 38603
rc 30351 38604
rc 30347 38605
rc 30344 38606
rc 30341 38607
rc 30338 38608
rc 30335 38609
rc 30333 38610
rc 30329 38611
rc 30325 38612
rc 30322 38613
rc 30320 38614
rc 30317 38615
rc 30315 38616
rc 30312 38617
rc 30309 38618
rc 30306 38619
rc 30303 38620
rc 30300 38621
rc 30297 38622
rc 30295 38623
rc 30291 38624
rc 30288 38625
rc 30285 38626
rc 30282 38627
rc 30279 38628
rc 30276 38629
rc 30273 38630
rc 30270 38631
rc 30267 38632
rc 30264 38633
rc 30261 38634
rc 30259 38635
rc 30257 38636
rc 30254 38637
rc 30251 38638
rc 30248 38639
rc 30246 38640
rc 30243 38641
rc 30240 38642
rc 30238 38643
rc 30235 38644
rc 30231 38645
rc 30228 38646
rc 30225 38647
rc 30222 38648
rc 30219 38649
rc 30217 38650
rc 30213 38651
rc 30210 38652
rc 30206 38653
rc 30203 38654
rc 30200 38655
rc 30196 38656
rc 30193 38657
rc 30190 38658
rc 30187 38659
rc 30184 38660
rc 30182 38661
rc 30178 38662
rc 30174 38663
rc 30170 38664
rc 30167 38665
rc 30164 38666
rc 30160 38667
rc 30157 38668
rc 30154 38669
rc 30151 38670
rc 30148 38671
rc 30146 38672
rc 30142 38673
rc 30139 38674
rc 30135 38675
rc 30132 38676
rc 30129 38677
rc 30126 38678
rc 30123 38679
rc 30120 38680
rc 30117 38681
rc 30114 38682
rc 30111 38683
rc 30108 38684
rc 30106 38685
rc 30103 38686
rc 30101 38687
rc 30098 38688
rc 30094 38689
rc 30091 38690
rc 30088 38691
rc 30085 38692
rc 30082 38693
rc 30079 38694
rc 30076 38695
rc 30074 38696
rc 30072 38697
rc 30069 38698
rc 30066 38699
rc 30063 38700
rc 30061 38701
rc 30050 38702
rc 30047 38703
rc 30045 38704
rc 30042 38705
rc 30039 38706
rc 30036 38707
rc 30033 38708
rc 30030 38709
rc 30027 38710
rc 30025 38711
rc 30021 38712
rc 30018 38713
rc 30014 38714
rc 30011 38715
rc 30008 38716
rc 30005 38717
rc 30002 38718
rc 29999 38719
rc 29996 38720
rc 29993 38721
rc 29991 38722
rc 29987 38723
rc 29984 38724
rc 29980 38725
rc 29977 38726
rc 29974 38727
rc 29971 38728
rc 29968 38729
rc 29965 38730
rc 29962 38731
rc 29959 38732
rc 29957 38733
rc 29953 38734
rc 29950 38735
rc 29946 38736
rc 29943 38737
rc 29940 38738
rc 29937 38739
rc 29934 38740
rc 29931 38741
rc 29928 38742
rc 29925 38743
rc 29922 38744
rc 29919 38745
rc 29917 38746
rc 29914 38747
rc 29912 38748
rc 29909 38749
rc 29905 38750
rc 29902 38751
rc 29898 38752
rc 29895 38753
rc 29892 38754
rc 29889 38755
rc 29886 38756
rc 29884 38757
rc 29880 38758
rc 29877 38759
rc 29875 38760
rc 29872 38761
rc 29870 38762
rc 29863 38763
rc 29844 38764
rc 29822 38765
rc 29808 38766
rc 29805 38767
rc 29802 38768
rc 29798 38769
rc 29758 38770
rc 29749 38771
rc 29737 38772
rc 29731 38773
rc 29725 38774
rc 29721 38775
rc 29718 38776
rc 29715 38777
rc 29712 38778
rc 29709 38779
rc 29706 38780
rc 29703 38781
rc 29700 38782
rc 29697 38783
rc 29694 38784
rc 29691 38785
rc 29688 38786
rc 29685 38787
rc 29682 38788
rc 29679 38789
rc 29675 38790
rc 29673 38791
rc 29671 38792
rc 29668 38793
rc 29665 38794
rc 29663 38795
rc 29660 38796
rc 29658 38797
rc 29655 38798
rc 29653 38799
rc 29650 38800
rc 29648 38801
rc 29646 38802
rc 29643 38803
rc 29640 38804
rc 29637 38805
rc 29634 38806
rc 29632 38807
rc 29629 38808
rc 29626 38809
rc 29624 38810
rc 29621 38811
rc 29619 38812
rc 29616 38813
rc 29614 38814
rc 29611 38815
rc 29609 38816
rc 29606 38817
rc 29603 38818
rc 29598 38819
rc 29594 38820
rc 29591 38821
rc 29588 38822
rc 29585 38823
rc 29581 38824
rc 29578 38825
rc 29575 38826
rc 29572 38827
rc 29569 38828
rc 29566 38829
rc 29563 38830
rc 29560 38831
rc 29557 38832
rc 29554 38833
rc 29552 38834
rc 29549 38835
rc 29547 38836
rc 29544 38837
rc 29542 38838
rc 29539 38839
rc 29537 38840
rc 29535 38841
rc 29532 38842
rc 29529 38843
rc 29526 38844
rc 29523 38845
rc 29521 38846
rc 29518 38847
rc 29515 38848
rc 29513 38849
rc 29510 38850
rc 29508 38851
rc 29505 38852
rc 29503 38853
rc 29500 38854
rc 29498 38855
rc 29494 38856
rc 29492 38857
rc 29490 38858
rc 29487 38859
rc 29484 38860
rc 29477 38861
rc 29472 38862
rc 29469 38863
rc 29465 38864
rc 29462 38865
rc 29459 38866
rc 29456 38867
rc 29453 38868
rc 29450 38869
rc 29447 38870
rc 29444 38871
rc 29441 38872
rc 29438 38873
rc 29434 38874
rc 29431 38875
rc 29429 38876
rc 29424 38877
rc 29419 38878
rc 29414 38879
rc 29408 38880
rc 29403 38881
rc 29400 38882
rc 29397 38883
rc 29395 38884
rc 29390 38885
rc 29385 38886
rc 29382 38887
rc 29379 38888
rc 29377 38889
rc 29372 38890
rc 29366 38891
rc 29364 38892
rc 29361 38893
rc 29359 38894
rc 29350 38895
rc 29340 38896
rc 29337 38897
rc 29335 38898
rc 29332 38899
rc 29329 38900
rc 29326 38901
rc 29323 38902
rc 29320 38903
rc 29318 38904
rc 29314 38905
rc 29312 38906
rc 29308 38907
rc 29303 38908
rc 29298 38909
rc 29295 38910
rc 29290 38911
rc 29284 38912
rc 29278 38913
rc 29276 38914
rc 29273 38915
rc 29270 38916
rc 29268 38917
rc 29263 38918
rc 29257 38919
rc 29255 38920
rc 29242 38921
rc 29226 38922
rc 29209 38923
rc 29207 38924
rc 29198 38925
rc 29195 38926
rc 29185 38927
rc 29182 38928
rc 29178 38929
rc 29175 38930
rc 29172 38931
rc 29169 38932
rc 29166 38933
rc 29164 38934
rc 29161 38935
rc 29158 38936
rc 29156 38937
rc 29152 38938
rc 29149 38939
rc 29146 38940
rc 29143 38941
rc 29140 38942
rc 29137 38943
rc 29134 38944
rc 29131 38945
rc 29128 38946
rc 29125 38947
rc 29122 38948
rc 29120 38949
rc 29118 38950
rc 29115 38951
rc 29112 38952
rc 29109 38953
rc 29107 38954
rc 29104 38955
rc 29101 38956
rc 29099 38957
rc 29096 38958
rc 29093 38959
rc 29090 38960
rc 29086 38961
rc 29083 38962
rc 29080 38963
rc 29077 38964
rc 29074 38965
rc 29072 38966
rc 29068 38967
rc 29065 38968
rc 29062 38969
rc 29060 38970
rc 29057 38971
rc 29053 38972
rc 29050 38973
rc 29047 38974
rc 29044 38975
rc 29041 38976
rc 29039 38977
rc 29035 38978
rc 29030 38979
rc 29026 38980
rc 29023 38981
rc 29021 38982
rc 29012 38983
rc 29009 38984
rc 29005 38985
rc 29001 38986
rc 28998 38987
rc 28995 38988
rc 28992 38989
rc 28989 38990
rc 28986 38991
rc 28984 38992
rc 28981 38993
rc 28979 38994
rc 28974 38995
rc 28971 38996
rc 28968 38997
rc 28964 38998
rc 28961 38999
rc 28958 39000
rc 28955 39001
rc 28952 39002
rc 28949 39003
rc 28946 39004
rc 28943 39005
rc 28939 39006
rc 28936 39007
rc 28933 39008
rc 28930 39009
rc 28927 39010
rc 28924 39011
rc 28920 39012
rc 28917 39013
rc 28914 39014
rc 28911 39015
rc 28908 39016
rc 28905 39017
rc 28902 39018
rc 28899 39019
rc 28896 39020
rc 28893 39021
rc 28890 39022
rc 28886 39023
rc 28883 39024
rc 28880 39025
rc 28877 39026
rc 28874 39027
rc 28871 39028
rc 28868 39029
rc 28865 39030
rc 28861 39031
rc 28856 39032
rc 28851 39033
rc 28846 39034
rc 28841 39035
rc 28839 39036
rc 28833 39037
rc 28828 39038
rc 28826 39039
rc 28821 39040
rc 28814 39041
rc 28806 39042
rc 28804 39043
rc 28799 39044
rc 28793 39045
rc 28787 39046
rc 28785 39047
rc 28783 39048
rc 28778 39049
rc 28771 39050
rc 28762 39051
rc 28760 39052
rc 28757 39053
rc 28754 39054
rc 28727 39055
rc 28724 39056
rc 28721 39057
rc 28718 39058
rc 28715 39059
rc 28712 39060
rc 28709 39061
rc 28706 39062
rc 28703 39063
rc 28701 39064
rc 28697 39065
rc 28691 39066
rc 28689 39067
rc 28686 39068
rc 28683 39069
rc 28680 39070
rc 28678 39071
rc 28675 39072
rc 28670 39073
rc 28668 39074
rc 28665 39075
rc 28662 39076
rc 28660 39077
rc 28655 39078
rc 28641 39079
rc 28625 39080
rc 28608 39081
rc 28606 39082
rc 28593 39083
rc 28578 39084
rc 28562 39085
rc 28560 39086
rc 28557 39087
rc 28554 39088
rc 28550 39089
rc 28545 39090
rc 28543 39091
rc 28538 39092
rc 28532 39093
rc 28530 39094
rc 28517 39095
rc 28502 39096
rc 28499 39097
rc 28497 39098
rc 28493 39099
rc 28490 39100
rc 28487 39101
rc 28484 39102
rc 28481 39103
rc 28478 39104
rc 28475 39105
rc 28471 39106
rc 28466 39107
rc 28462 39108
rc 28460 39109
rc 28455 39110
rc 28450 39111
rc 28448 39112
rc 28445 39113
rc 28443 39114
rc 28434 39115
rc 28424 39116
rc 28407 39117
rc 28405 39118
rc 28402 39119
rc 28399 39120
rc 28395 39121
rc 28390 39122
rc 28387 39123
rc 28384 39124
rc 28382 39125
rc 28377 39126
rc 28371 39127
rc 28369 39128
rc 28355 39129
rc 28340 39130
rc 28337 39131
rc 28335 39132
rc 28326 39133
rc 28312 39134
rc 28301 39135
rc 28299 39136
rc 28291 39137
rc 28289 39138
rc 28285 39139
rc 28282 39140
rc 28275 39141
rc 28273 39142
rc 28270 39143
rc 28268 39144
rc 28259 39145
rc 28255 39146
rc 28237 39147
rc 28234 39148
rc 28223 39149
rc 28217 39150
rc 28213 39151
rc 28210 39152
rc 28207 39153
rc 28204 39154
rc 28201 39155
rc 28198 39156
rc 28195 39157
rc 28192 39158
rc 28189 39159
rc 28187 39160
rc 28184 39161
rc 28181 39162
rc 28179 39163
rc 28176 39164
rc 28174 39165
rc 28165 39166
rc 28151 39167
rc 28136 39168
rc 28132 39169
rc 28128 39170
rc 28125 39171
rc 28122 39172
rc 28119 39173
rc 28116 39174
rc 28113 39175
rc 28109 39176
rc 28106 39177
rc 28103 39178
rc 28100 39179
rc 28097 39180
rc 28094 39181
rc 28090 39182
rc 28087 39183
rc 28084 39184
rc 28081 39185
rc 28078 39186
rc 28075 39187
rc 28072 39188
rc 28069 39189
rc 28066 39190
rc 28061 39191
rc 28058 39192
rc 28055 39193
rc 28053 39194
rc 28048 39195
rc 28046 39196
rc 28041 39197
rc 28035 39198
rc 28030 39199
rc 28027 39200
rc 28024 39201
rc 28022 39202
rc 28017 39203
rc 28015 39204
rc 28010 39205
rc 28005 39206
rc 28003 39207
rc 27998 39208
rc 27995 39209
rc 27992 39210
rc 27989 39211
rc 27986 39212
rc 27982 39213
rc 27977 39214
rc 27974 39215
rc 27961 39216
rc 27947 39217
rc 27932 39218
rc 27930 39219
rc 27906 39220
rc 27903 39221
rc 27897 39222
rc 27892 39223
rc 27888 39224
rc 27885 39225
rc 27882 39226
rc 27879 39227
rc 27876 39228
rc 27873 39229
rc 27870 39230
rc 27866 39231
rc 27863 39232
rc 27860 39233
rc 27857 39234
rc 27854 39235
rc 27851 39236
rc 27847 39237
rc 27844 39238
rc 27841 39239
rc 27838 39240
rc 27835 39241
rc 27832 39242
rc 27829 39243
rc 27826 39244
rc 27823 39245
rc 27819 39246
rc 27814 39247
rc 27812 39248
rc 27807 39249
rc 27804 39250
rc 27801 39251
rc 27798 39252
rc 27778 39253
rc 27775 39254
rc 27762 39255
rc 27757 39256
rc 27753 39257
rc 27750 39258
rc 27747 39259
rc 27744 39260
rc 27741 39261
rc 27738 39262
rc 27735 39263
rc 27731 39264
rc 27728 39265
rc 27725 39266
rc 27722 39267
rc 27719 39268
rc 27716 39269
rc 27713 39270
rc 27709 39271
rc 27706 39272
rc 27703 39273
rc 27700 39274
rc 27697 39275
rc 27695 39276
rc 27691 39277
rc 27687 39278
rc 27683 39279
rc 27680 39280
rc 27676 39281
rc 27673 39282
rc 27670 39283
rc 27667 39284
rc 27664 39285
rc 27661 39286
rc 27657 39287
rc 27654 39288
rc 27651 39289
rc 27648 39290
rc 27645 39291
rc 27642 39292
rc 27639 39293
rc 27636 39294
rc 27633 39295
rc 27630 39296
rc 27627 39297
rc 27620 39298
rc 27615 39299
rc 27610 39300
rc 27604 39301
rc 27596 39302
rc 27590 39303
rc 27586 39304
rc 27581 39305
rc 27576 39306
rc 27571 39307
rc 27569 39308
rc 27566 39309
rc 27564 39310
rc 27561 39311
rc 27559 39312
rc 27557 39313
rc 27550 39314
rc 27547 39315
rc 27544 39316
rc 27541 39317
rc 27539 39318
rc 27536 39319
rc 27524 39320
rc 27521 39321
rc 27518 39322
rc 27514 39323
rc 27511 39324
rc 27508 39325
rc 27505 39326
rc 27502 39327
rc 27499 39328
rc 27496 39329
rc 27493 39330
rc 27488 39331
rc 27483 39332
rc 27476 39333
rc 27470 39334
rc 27468 39335
rc 27462 39336
rc 27459 39337
rc 27456 39338
rc 27453 39339
rc 27451 39340
rc 27448 39341
rc 27446 39342
rc 27441 39343
rc 27427 39344
rc 27425 39345
rc 27422 39346
rc 27404 39347
rc 27401 39348
rc 27395 39349
rc 27353 39350
rc 27350 39351
rc 27346 39352
rc 27343 39353
rc 27340 39354
rc 27337 39355
rc 27334 39356
rc 27332 39357
rc 27328 39358
rc 27323 39359
rc 27296 39360
rc 27291 39361
rc 27288 39362
rc 27285 39363
rc 27282 39364
rc 27279 39365
rc 27276 39366
rc 27273 39367
rc 27270 39368
rc 27264 39369
rc 27259 39370
rc 27254 39371
rc 27247 39372
rc 27244 39373
rc 27241 39374
rc 27238 39375
rc 27236 39376
rc 27233 39377
rc 27221 39378
rc 27218 39379
rc 27191 39380
rc 27187 39381
rc 27184 39382
rc 27181 39383
rc 27178 39384
rc 27175 39385
rc 27172 39386
rc 27168 39387
rc 27165 39388
rc 27162 39389
rc 27159 39390
rc 27156 39391
rc 27150 39392
rc 27147 39393
rc 27143 39394
rc 27140 39395
rc 27137 39396
rc 27134 39397
rc 27131 39398
rc 27128 39399
rc 27126 39400
rc 27122 39401
rc 27119 39402
rc 27116 39403
rc 27112 39404
rc 27109 39405
rc 27106 39406
rc 27103 39407
rc 27100 39408
rc 27098 39409
rc 27094 39410
rc 27090 39411
rc 27086 39412
rc 27083 39413
rc 27080 39414
rc 27076 39415
rc 27073 39416
rc 27070 39417
rc 27067 39418
rc 27064 39419
rc 27062 39420
rc 27058 39421
rc 27055 39422
rc 27051 39423
rc 27048 39424
rc 27044 39425
rc 27041 39426
rc 27038 39427
rc 27035 39428
rc 27032 39429
rc 27029 39430
rc 27026 39431
rc 27023 39432
rc 27020 39433
rc 27017 39434
rc 27014 39435
rc 27012 39436
rc 27009 39437
rc 27007 39438
rc 27004 39439
rc 26998 39440
rc 26995 39441
rc 26992 39442
rc 26989 39443
rc 26941 39444
rc 26935 39445
rc 26906 39446
rc 26887 39447
rc 26884 39448
rc 26868 39449
rc 26864 39450
rc 26862 39451
rc 26860 39452
rc 26851 39453
rc 26848 39454
rc 26846 39455
rc 26843 39456
rc 26838 39457
rc 26834 39458
rc 26831 39459
rc 26828 39460
rc 26825 39461
rc 26822 39462
rc 26819 39463
rc 26816 39464
rc 26813 39465
rc 26810 39466
rc 26807 39467
rc 26804 39468
rc 26801 39469
rc 26799 39470
rc 26796 39471
rc 26792 39472
rc 26789 39473
rc 26786 39474
rc 26783 39475
rc 26779 39476
rc 26776 39477
rc 26773 39478
rc 26771 39479
rc 26769 39480
rc 26766 39481
rc 26763 39482
rc 26760 39483
rc 26757 39484
rc 26754 39485
rc 26751 39486
rc 26748 39487
rc 26745 39488
rc 26743 39489
rc 26739 39490
rc 26736 39491
rc 26733 39492
rc 26730 39493
rc 26727 39494
rc 26725 39495
rc 26722 39496
rc 26719 39497
rc 26717 39498
rc 26714 39499
rc 26711 39500
rc 26708 39501
rc 26706 39502
rc 26703 39503
rc 26700 39504
rc 26696 39505
rc 26692 39506
rc 26688 39507
rc 26685 39508
rc 26682 39509
rc 26679 39510
rc 26676 39511
rc 26673 39512
rc 26670 39513
rc 26667 39514
rc 26664 39515
rc 26661 39516
rc 26658 39517
rc 26655 39518
rc 26652 39519
rc 26649 39520
rc 26646 39521
rc 26642 39522
rc 26639 39523
rc 26636 39524
rc 26634 39525
rc 26632 39526
rc 26629 39527
rc 26627 39528
rc 26624 39529
rc 26621 39530
rc 26616 39531
rc 26613 39532
rc 26610 39533
rc 26607 39534
rc 26604 39535
rc 26587 39536
rc 26584 39537
rc 26581 39538
rc 26578 39539
rc 26575 39540
rc 26572 39541
rc 26568 39542
rc 26565 39543
rc 26562 39544
rc 26559 39545
rc 26556 39546
rc 26553 39547
rc 26549 39548
rc 26546 39549
rc 26543 39550
rc 26540 39551
rc 26537 39552
rc 26534 39553
rc 26531 39554
rc 26528 39555
rc 26526 39556
rc 26523 39557
rc 26518 39558
rc 26512 39559
rc 26505 39560
rc 26503 39561
rc 26499 39562
rc 26496 39563
rc 26477 39564
rc 26474 39565
rc 26467 39566
rc 26464 39567
rc 26461 39568
rc 26458 39569
rc 26455 39570
rc 26452 39571
rc 26450 39572
rc 26448 39573
rc 26445 39574
rc 26442 39575
rc 26439 39576
rc 26437 39577
rc 26434 39578
rc 26431 39579
rc 26429 39580
rc 26426 39581
rc 26423 39582
rc 26420 39583
rc 26415 39584
rc 26411 39585
rc 26408 39586
rc 26405 39587
rc 26402 39588
rc 26399 39589
rc 26396 39590
rc 26393 39591
rc 26390 39592
rc 26387 39593
rc 26384 39594
rc 26380 39595
rc 26377 39596
rc 26374 39597
rc 26371 39598
rc 26368 39599
rc 26365 39600
rc 26363 39601
rc 26359 39602
rc 26356 39603
rc 26353 39604
rc 26349 39605
rc 26346 39606
rc 26343 39607
rc 26340 39608
rc 26337 39609
rc 26335 39610
rc 26331 39611
rc 26327 39612
rc 26323 39613
rc 26320 39614
rc 26317 39615
rc 26313 39616
rc 26310 39617
rc 26307 39618
rc 26304 39619
rc 26301 39620
rc 26299 39621
rc 26295 39622
rc 26292 39623
rc 26288 39624
rc 26285 39625
rc 26282 39626
rc 26280 39627
rc 26277 39628
rc 26273 39629
rc 26270 39630
rc 26267 39631
rc 26264 39632
rc 26261 39633
rc 26259 39634
rc 26255 39635
rc 26252 39636
rc 26248 39637
rc 26245 39638
rc 26242 39639
rc 26238 39640
rc 26235 39641
rc 26232 39642
rc 26229 39643
rc 26226 39644
rc 26224 39645
rc 26220 39646
rc 26216 39647
rc 26212 39648
rc 26209 39649
rc 26206 39650
rc 26202 39651
rc 26199 39652
rc 26196 39653
rc 26193 39654
rc 26190 39655
rc 26188 39656
rc 26184 39657
rc 26181 39658
rc 26177 39659
rc 26174 39660
rc 26170 39661
rc 26167 39662
rc 26164 39663
rc 26161 39664
rc 26158 39665
rc 26155 39666
rc 26152 39667
rc 26149 39668
rc 26147 39669
rc 26144 39670
rc 26142 39671
rc 26139 39672
rc 26135 39673
rc 26132 39674
rc 26130 39675
rc 26127 39676
rc 26123 39677
rc 26120 39678
rc 26117 39679
rc 26114 39680
rc 26111 39681
rc 26109 39682
rc 26105 39683
rc 26102 39684
rc 26100 39685
rc 26097 39686
rc 26095 39687
rc 26088 39688
rc 26069 39689
rc 26044 39690
rc 26014 39691
rc 25987 39692
rc 25968 39693
rc 25960 39694
rc 25912 39695
rc 25903 39696
rc 25878 39697
rc 25875 39698
rc 25873 39699
rc 25870 39700
rc 25866 39701
rc 25863 39702
rc 25860 39703
rc 25857 39704
rc 25854 39705
rc 25852 39706
rc 25848 39707
rc 25841 39708
rc 25837 39709
rc 25834 39710
rc 25831 39711
rc 25828 39712
rc 25825 39713
rc 25822 39714
rc 25819 39715
rc 25816 39716
rc 25813 39717
rc 25810 39718
rc 25807 39719
rc 25804 39720
rc 25801 39721
rc 25798 39722
rc 25793 39723
rc 25787 39724
rc 25782 39725
rc 25777 39726
rc 25772 39727
rc 25767 39728
rc 25765 39729
rc 25762 39730
rc 25760 39731
rc 25757 39732
rc 25755 39733
rc 25752 39734
rc 25750 39735
rc 25747 39736
rc 25743 39737
rc 25740 39738
rc 25737 39739
rc 25734 39740
rc 25731 39741
rc 25729 39742
rc 25725 39743
rc 25721 39744
rc 25718 39745
rc 25714 39746
rc 25711 39747
rc 25708 39748
rc 25705 39749
rc 25702 39750
rc 25699 39751
rc 25696 39752
rc 25693 39753
rc 25691 39754
rc 25687 39755
rc 25684 39756
rc 25682 39757
rc 25679 39758
rc 25677 39759
rc 25674 39760
rc 25671 39761
rc 25668 39762
rc 25665 39763
rc 25662 39764
rc 25660 39765
rc 25658 39766
rc 25655 39767
rc 25652 39768
rc 25649 39769
rc 25647 39770
rc 25642 39771
rc 25639 39772
rc 25637 39773
rc 25634 39774
rc 25614 39775
rc 25606 39776
rc 25597 39777
rc 25594 39778
rc 25588 39779
rc 25584 39780
rc 25581 39781
rc 25578 39782
rc 25575 39783
rc 25572 39784
rc 25569 39785
rc 25566 39786
rc 25562 39787
rc 25559 39788
rc 25556 39789
rc 25553 39790
rc 25550 39791
rc 25547 39792
rc 25544 39793
rc 25541 39794
rc 25538 39795
rc 25535 39796
rc 25531 39797
rc 25526 39798
rc 25521 39799
rc 25516 39800
rc 25513 39801
rc 25510 39802
rc 25508 39803
rc 25503 39804
rc 25500 39805
rc 25498 39806
rc 25493 39807
rc 25491 39808
rc 25485 39809
rc 25480 39810
rc 25477 39811
rc 25474 39812
rc 25472 39813
rc 25466 39814
rc 25463 39815
rc 25461 39816
rc 25458 39817
rc 25456 39818
rc 25451 39819
rc 25434 39820
rc 25415 39821
rc 25396 39822
rc 25394 39823
rc 25389 39824
rc 25387 39825
rc 25382 39826
rc 25376 39827
rc 25371 39828
rc 25369 39829
rc 25367 39830
rc 25361 39831
rc 25358 39832
rc 25355 39833
rc 25352 39834
rc 25339 39835
rc 25322 39836
rc 25304 39837
rc 25299 39838
rc 25295 39839
rc 25292 39840
rc 25289 39841
rc 25286 39842
rc 25283 39843
rc 25280 39844
rc 25277 39845
rc 25274 39846
rc 25271 39847
rc 25268 39848
rc 25265 39849
rc 25262 39850
rc 25259 39851
rc 25256 39852
rc 25253 39853
rc 25249 39854
rc 25246 39855
rc 25243 39856
rc 25240 39857
rc 25237 39858
rc 25235 39859
rc 25231 39860
rc 25228 39861
rc 25225 39862
rc 25222 39863
rc 25219 39864
rc 25216 39865
rc 25213 39866
rc 25210 39867
rc 25207 39868
rc 25204 39869
rc 25201 39870
rc 25199 39871
rc 25195 39872
rc 25192 39873
rc 25188 39874
rc 25185 39875
rc 25182 39876
rc 25179 39877
rc 25175 39878
rc 25172 39879
rc 25169 39880
rc 25164 39881
rc 25162 39882
rc 25159 39883
rc 25156 39884
rc 25153 39885
rc 25149 39886
rc 25146 39887
rc 25143 39888
rc 25140 39889
rc 25137 39890
rc 25135 39891
rc 25131 39892
rc 25127 39893
rc 25124 39894
rc 25121 39895
rc 25118 39896
rc 25116 39897
rc 25113 39898
rc 25110 39899
rc 25108 39900
rc 25103 39901
rc 25093 39902
rc 25090 39903
rc 25088 39904
rc 25082 39905
rc 25079 39906
rc 25074 39907
rc 25070 39908
rc 25066 39909
rc 25063 39910
rc 25060 39911
rc 25057 39912
rc 25054 39913
rc 25051 39914
rc 25048 39915
rc 25045 39916
rc 25042 39917
rc 25039 39918
rc 25036 39919
rc 25033 39920
rc 25030 39921
rc 25027 39922
rc 25024 39923
rc 25020 39924
rc 25017 39925
rc 25014 39926
rc 25012 39927
rc 25010 39928
rc 25007 39929
rc 25005 39930
rc 25002 39931
rc 24999 39932
rc 24994 39933
rc 24991 39934
rc 24988 39935
rc 24985 39936
rc 24982 39937
rc 24965 39938
rc 24962 39939
rc 24959 39940
rc 24956 39941
rc 24953 39942
rc 24950 39943
rc 24946 39944
rc 24943 39945
rc 24940 39946
rc 24937 39947
rc 24934 39948
rc 24931 39949
rc 24927 39950
rc 24924 39951
rc 24921 39952
rc 24918 39953
rc 24915 39954
rc 24912 39955
rc 24909 39956
rc 24906 39957
rc 24904 39958
rc 24901 39959
rc 24896 39960
rc 24878 39961
rc 24854 39962
rc 24852 39963
rc 24849 39964
rc 24846 39965
rc 24821 39966
rc 24818 39967
rc 24808 39968
rc 24805 39969
rc 24802 39970
rc 24799 39971
rc 24796 39972
rc 24793 39973
rc 24791 39974
rc 24789 39975
rc 24786 39976
rc 24783 39977
rc 24780 39978
rc 24778 39979
rc 24775 39980
rc 24772 39981
rc 24770 39982
rc 24767 39983
rc 24752 39984
rc 24749 39985
rc 24744 39986
rc 24740 39987
rc 24737 39988
rc 24734 39989
rc 24731 39990
rc 24728 39991
rc 24725 39992
rc 24722 39993
rc 24720 39994
rc 24717 39995
rc 24714 39996
rc 24712 39997
rc 24703 39998
rc 24693 39999
rc 24682 40000
rc 24665 40001
rc 24663 40002
rc 24660 40003
rc 24657 40004
rc 24653 40005
rc 24648 40006
rc 24645 40007
rc 24643 40008
rc 24638 40009
rc 24633 40010
rc 24631 40011
rc 24617 40012
rc 24601 40013
rc 24598 40014
rc 24595 40015
rc 24591 40016
rc 24588 40017
rc 24585 40018
rc 24582 40019
rc 24579 40020
rc 24576 40021
rc 24573 40022
rc 24570 40023
rc 24567 40024
rc 24564 40025
rc 24561 40026
rc 24558 40027
rc 24555 40028
rc 24552 40029
rc 24549 40030
rc 24546 40031
rc 24543 40032
rc 24541 40033
rc 24539 40034
rc 24535 40035
rc 24530 40036
rc 24528 40037
rc 24526 40038
rc 24524 40039
rc 24521 40040
rc 24517 40041
rc 24514 40042
rc 24511 40043
rc 24509 40044
rc 24505 40045
rc 24500 40046
rc 24498 40047
rc 24495 40048
rc 24492 40049
rc 24489 40050
rc 24486 40051
rc 24483 40052
rc 24480 40053
rc 24478 40054
rc 24476 40055
rc 24473 40056
rc 24470 40057
rc 24467 40058
rc 24465 40059
rc 24462 40060
rc 24459 40061
rc 24457 40062
rc 24453 40063
rc 24444 40064
rc 24442 40065
rc 24428 40066
rc 24414 40067
rc 24403 40068
rc 24400 40069
rc 24393 40070
rc 24388 40071
rc 24384 40072
rc 24381 40073
rc 24378 40074
rc 24375 40075
rc 24372 40076
rc 24369 40077
rc 24366 40078
rc 24363 40079
rc 24360 40080
rc 24357 40081
rc 24354 40082
rc 24351 40083
rc 24348 40084
rc 24345 40085
rc 24342 40086
rc 24339 40087
rc 24336 40088
rc 24333 40089
rc 24330 40090
rc 24327 40091
rc 24324 40092
rc 24321 40093
rc 24318 40094
rc 24315 40095
rc 24312 40096
rc 24308 40097
rc 24305 40098
rc 24302 40099
rc 24300 40100
rc 24297 40101
rc 24294 40102
rc 24292 40103
rc 24289 40104
rc 24286 40105
rc 24284 40106
rc 24281 40107
rc 24278 40108
rc 24276 40109
rc 24273 40110
rc 24270 40111
rc 24267 40112
rc 24265 40113
rc 24260 40114
rc 24258 40115
rc 24255 40116
rc 24252 40117
rc 24250 40118
rc 24247 40119
rc 24244 40120
rc 24242 40121
rc 24239 40122
rc 24236 40123
rc 24233 40124
rc 24230 40125
rc 24227 40126
rc 24225 40127
rc 24222 40128
rc 24220 40129
rc 24217 40130
rc 24214 40131
rc 24212 40132
rc 24209 40133
rc 24206 40134
rc 24203 40135
rc 24201 40136
rc 24197 40137
rc 24195 40138
rc 24191 40139
rc 24188 40140
rc 24185 40141
rc 24183 40142
rc 24180 40143
rc 24177 40144
rc 24175 40145
rc 24172 40146
rc 24169 40147
rc 24166 40148
rc 24163 40149
rc 24160 40150
rc 24158 40151
rc 24155 40152
rc 24153 40153
rc 24150 40154
rc 24147 40155
rc 24145 40156
rc 24142 40157
rc 24139 40158
rc 24136 40159
rc 24134 40160
rc 24131 40161
rc 24129 40162
rc 24126 40163
rc 24123 40164
rc 24121 40165
rc 24118 40166
rc 24115 40167
rc 24113 40168
rc 24110 40169
rc 24107 40170
rc 24105 40171
rc 24102 40172
rc 24099 40173
rc 24097 40174
rc 24094 40175
rc 24091 40176
rc 24088 40177
rc 24086 40178
rc 24083 40179
rc 24080 40180
rc 24077 40181
rc 24075 40182
rc 24072 40183
rc 24069 40184
rc 24066 40185
rc 24063 40186
rc 24056 40187
rc 24053 40188
rc 24048 40189
rc 24044 40190
rc 24040 40191
rc 24037 40192
rc 24034 40193
rc 24031 40194
rc 24028 40195
rc 24025 40196
rc 24022 40197
rc 24019 40198
rc 24015 40199
rc 24012 40200
rc 24009 40201
rc 24006 40202
rc 24003 40203
rc 24000 40204
rc 23996 40205
rc 23993 40206
rc 23990 40207
rc 23987 40208
rc 23984 40209
rc 23981 40210
rc 23978 40211
rc 23975 40212
rc 23972 40213
rc 23969 40214
rc 23965 40215
rc 23960 40216
rc 23957 40217
rc 23955 40218
rc 23952 40219
rc 23949 40220
rc 23947 40221
rc 23944 40222
rc 23941 40223
rc 23938 40224
rc 23935 40225
rc 23932 40226
rc 23930 40227
rc 23927 40228
rc 23925 40229
rc 23922 40230
rc 23919 40231
rc 23917 40232
rc 23914 40233
rc 23911 40234
rc 23908 40235
rc 23906 40236
rc 23901 40237
rc 23899 40238
rc 23896 40239
rc 23893 40240
rc 23891 40241
rc 23888 40242
rc 23885 40243
rc 23883 40244
rc 23880 40245
rc 23877 40246
rc 23875 40247
rc 23872 40248
rc 23869 40249
rc 23867 40250
rc 23864 40251
rc 23861 40252
rc 23858 40253
rc 23856 40254
rc 23852 40255
rc 23849 40256
rc 23847 40257
rc 23845 40258
rc 23841 40259
rc 23838 40260
rc 23835 40261
rc 23833 40262
rc 23830 40263
rc 23827 40264
rc 23825 40265
rc 23822 40266
rc 23819 40267
rc 23817 40268
rc 23814 40269
rc 23811 40270
rc 23809 40271
rc 23806 40272
rc 23803 40273
rc 23800 40274
rc 23798 40275
rc 23793 40276
rc 23791 40277
rc 23786 40278
rc 23783 40279
rc 23781 40280
rc 23778 40281
rc 23775 40282
rc 23773 40283
rc 23770 40284
rc 23767 40285
rc 23764 40286
rc 23761 40287
rc 23758 40288
rc 23756 40289
rc 23753 40290
rc 23751 40291
rc 23748 40292
rc 23745 40293
rc 23743 40294
rc 23740 40295
rc 23737 40296
rc 23734 40297
rc 23732 40298
rc 23729 40299
rc 23726 40300
rc 23718 40301
rc 23715 40302
rc 23697 40303
rc 23694 40304
rc 23679 40305
rc 23674 40306
rc 23670 40307
rc 23667 40308
rc 23664 40309
rc 23661 40310
rc 23658 40311
rc 23655 40312
rc 23651 40313
rc 23648 40314
rc 23645 40315
rc 23642 40316
rc 23639 40317
rc 23636 40318
rc 23633 40319
rc 23630 40320
rc 23627 40321
rc 23624 40322
rc 23619 40323
rc 23614 40324
rc 23609 40325
rc 23604 40326
rc 23602 40327
rc 23598 40328
rc 23594 40329
rc 23589 40330
rc 23587 40331
rc 23582 40332
rc 23579 40333
rc 23576 40334
rc 23574 40335
rc 23569 40336
rc 23567 40337
rc 23562 40338
rc 23556 40339
rc 23551 40340
rc 23548 40341
rc 23545 40342
rc 23543 40343
rc 23538 40344
rc 23536 40345
rc 23531 40346
rc 23528 40347
rc 23518 40348
rc 23515 40349
rc 23502 40350
rc 23497 40351
rc 23493 40352
rc 23490 40353
rc 23487 40354
rc 23484 40355
rc 23481 40356
rc 23478 40357
rc 23475 40358
rc 23472 40359
rc 23469 40360
rc 23466 40361
rc 23454 40362
rc 23451 40363
rc 23448 40364
rc 23446 40365
rc 23442 40366
rc 23439 40367
rc 23437 40368
rc 23433 40369
rc 23428 40370
rc 23422 40371
rc 23415 40372
rc 23413 40373
rc 23411 40374
rc 23409 40375
rc 23405 40376
rc 23392 40377
rc 23389 40378
rc 23386 40379
rc 23383 40380
rc 23380 40381
rc 23377 40382
rc 23374 40383
rc 23363 40384
rc 23360 40385
rc 23357 40386
rc 23355 40387
rc 23344 40388
rc 23341 40389
rc 23338 40390
rc 23336 40391
rc 23331 40392
rc 23326 40393
rc 23321 40394
rc 23315 40395
rc 23302 40396
rc 23281 40397
rc 23266 40398
rc 23250 40399
rc 23248 40400
rc 23245 40401
rc 23240 40402
rc 23237 40403
rc 23234 40404
rc 23230 40405
rc 23227 40406
rc 23224 40407
rc 23221 40408
rc 23218 40409
rc 23215 40410
rc 23212 40411
rc 23209 40412
rc 23205 40413
rc 23202 40414
rc 23199 40415
rc 23196 40416
rc 23193 40417
rc 23190 40418
rc 23187 40419
rc 23184 40420
rc 23181 40421
rc 23176 40422
rc 23174 40423
rc 23172 40424
rc 23167 40425
rc 23162 40426
rc 23157 40427
rc 23154 40428
rc 23152 40429
rc 23150 40430
rc 23148 40431
rc 23145 40432
rc 23143 40433
rc 23139 40434
rc 23133 40435
rc 23130 40436
rc 23126 40437
rc 23123 40438
rc 23120 40439
rc 23118 40440
rc 23114 40441
rc 23108 40442
rc 23106 40443
rc 23103 40444
rc 23100 40445
rc 23097 40446
rc 23095 40447
rc 23092 40448
rc 23089 40449
rc 23086 40450
rc 23084 40451
rc 23079 40452
rc 23074 40453
rc 23072 40454
rc 23069 40455
rc 23065 40456
rc 23062 40457
rc 23059 40458
rc 23056 40459
rc 23053 40460
rc 23051 40461
rc 23047 40462
rc 23040 40463
rc 23023 40464
rc 23001 40465
rc 22988 40466
rc 22983 40467
rc 22973 40468
rc 22971 40469
rc 22968 40470
rc 22965 40471
rc 22963 40472
rc 22954 40473
rc 22936 40474
rc 22919 40475
rc 22901 40476
rc 22899 40477
rc 22886 40478
rc 22866 40479
rc 22849 40480
rc 22846 40481
rc 22835 40482
rc 22832 40483
rc 22830 40484
rc 22827 40485
rc 22824 40486
rc 22822 40487
rc 22813 40488
rc 22803 40489
rc 22792 40490
rc 22786 40491
rc 22782 40492
rc 22779 40493
rc 22776 40494
rc 22773 40495
rc 22770 40496
rc 22767 40497
rc 22764 40498
rc 22761 40499
rc 22757 40500
rc 22754 40501
rc 22751 40502
rc 22748 40503
rc 22745 40504
rc 22743 40505
rc 22740 40506
rc 22734 40507
rc 22732 40508
rc 22729 40509
rc 22726 40510
rc 22724 40511
rc 22721 40512
rc 22718 40513
rc 22715 40514
rc 22713 40515
rc 22708 40516
rc 22702 40517
rc 22689 40518
rc 22687 40519
rc 22684 40520
rc 22682 40521
rc 22672 40522
rc 22657 40523
rc 22654 40524
rc 22652 40525
rc 22644 40526
rc 22639 40527
rc 22635 40528
rc 22632 40529
rc 22629 40530
rc 22626 40531
rc 22623 40532
rc 22620 40533
rc 22617 40534
rc 22614 40535
rc 22611 40536
rc 22608 40537
rc 22605 40538
rc 22602 40539
rc 22599 40540
rc 22596 40541
rc 22593 40542
rc 22591 40543
rc 22586 40544
rc 22583 40545
rc 22580 40546
rc 22578 40547
rc 22568 40548
rc 22562 40549
rc 22555 40550
rc 22553 40551
rc 22550 40552
rc 22547 40553
rc 22545 40554
rc 22542 40555
rc 22529 40556
rc 22516 40557
rc 22514 40558
rc 22505 40559
rc 22495 40560
rc 22492 40561
rc 22490 40562
rc 22487 40563
rc 22484 40564
rc 22481 40565
rc 22478 40566
rc 22475 40567
rc 22472 40568
rc 22469 40569
rc 22467 40570
rc 22463 40571
rc 22460 40572
rc 22457 40573
rc 22455 40574
rc 22446 40575
rc 22432 40576
rc 22421 40577
rc 22419 40578
rc 22416 40579
rc 22414 40580
rc 22411 40581
rc 22400 40582
rc 22388 40583
rc 22386 40584
rc 22383 40585
rc 22373 40586
rc 22368 40587
rc 22364 40588
rc 22361 40589
rc 22358 40590
rc 22355 40591
rc 22352 40592
rc 22349 40593
rc 22346 40594
rc 22343 40595
rc 22340 40596
rc 22336 40597
rc 22333 40598
rc 22330 40599
rc 22327 40600
rc 22324 40601
rc 22321 40602
rc 22317 40603
rc 22314 40604
rc 22311 40605
rc 22308 40606
rc 22305 40607
rc 22302 40608
rc 22298 40609
rc 22295 40610
rc 22292 40611
rc 22289 40612
rc 22286 40613
rc 22283 40614
rc 22279 40615
rc 22276 40616
rc 22273 40617
rc 22270 40618
rc 22267 40619
rc 22264 40620
rc 22261 40621
rc 22258 40622
rc 22255 40623
rc 22252 40624
rc 22248 40625
rc 22243 40626
rc 22238 40627
rc 22233 40628
rc 22228 40629
rc 22223 40630
rc 22218 40631
rc 22214 40632
rc 22211 40633
rc 22209 40634
rc 22203 40635
rc 22198 40636
rc 22191 40637
rc 22188 40638
rc 22186 40639
rc 22181 40640
rc 22174 40641
rc 22168 40642
rc 22165 40643
rc 22162 40644
rc 22160 40645
rc 22154 40646
rc 22148 40647
rc 22145 40648
rc 22142 40649
rc 22140 40650
rc 22133 40651
rc 22127 40652
rc 22120 40653
rc 22111 40654
rc 22109 40655
rc 22102 40656
rc 22096 40657
rc 22093 40658
rc 22090 40659
rc 22088 40660
rc 22083 40661
rc 22081 40662
rc 22077 40663
rc 22073 40664
rc 22069 40665
rc 22067 40666
rc 22062 40667
rc 22057 40668
rc 22052 40669
rc 22048 40670
rc 22045 40671
rc 22043 40672
rc 22038 40673
rc 22035 40674
rc 22033 40675
rc 22027 40676
rc 22021 40677
rc 22018 40678
rc 22015 40679
rc 22013 40680
rc 22009 40681
rc 22003 40682
rc 21998 40683
rc 21990 40684
rc 21982 40685
rc 21980 40686
rc 21973 40687
rc 21967 40688
rc 21962 40689
rc 21955 40690
rc 21953 40691
rc 21945 40692
rc 21936 40693
rc 21926 40694
rc 21924 40695
rc 21919 40696
rc 21913 40697
rc 21907 40698
rc 21905 40699
rc 21901 40700
rc 21897 40701
rc 21893 40702
rc 21888 40703
rc 21881 40704
rc 21875 40705
rc 21870 40706
rc 21864 40707
rc 21859 40708
rc 21856 40709
rc 21853 40710
rc 21851 40711
rc 21848 40712
rc 21845 40713
rc 21843 40714
rc 21837 40715
rc 21831 40716
rc 21828 40717
rc 21825 40718
rc 21823 40719
rc 21819 40720
rc 21813 40721
rc 21808 40722
rc 21800 40723
rc 21792 40724
rc 21790 40725
rc 21783 40726
rc 21777 40727
rc 21774 40728
rc 21771 40729
rc 21769 40730
rc 21764 40731
rc 21756 40732
rc 21746 40733
rc 21744 40734
rc 21739 40735
rc 21737 40736
rc 21733 40737
rc 21729 40738
rc 21725 40739
rc 21723 40740
rc 21718 40741
rc 21713 40742
rc 21708 40743
rc 21704 40744
rc 21701 40745
rc 21699 40746
rc 21694 40747
rc 21691 40748
rc 21689 40749
rc 21683 40750
rc 21677 40751
rc 21674 40752
rc 21671 40753
rc 21669 40754
rc 21663 40755
rc 21657 40756
rc 21649 40757
rc 21639 40758
rc 21637 40759
rc 21627 40760
rc 21620 40761
rc 21614 40762
rc 21608 40763
rc 21606 40764
rc 21601 40765
rc 21595 40766
rc 21589 40767
rc 21587 40768
rc 21583 40769
rc 21579 40770
rc 21574 40771
rc 21568 40772
rc 21562 40773
rc 21557 40774
rc 21552 40775
rc 21547 40776
rc 21544 40777
rc 21541 40778
rc 21539 40779
rc 21534 40780
rc 21531 40781
rc 21529 40782
rc 21523 40783
rc 21517 40784
rc 21514 40785
rc 21511 40786
rc 21509 40787
rc 21503 40788
rc 21497 40789
rc 21490 40790
rc 21480 40791
rc 21478 40792
rc 21475 40793
rc 21473 40794
rc 21470 40795
rc 21467 40796
rc 21465 40797
rc 21460 40798
rc 21458 40799
rc 21453 40800
rc 21447 40801
rc 21442 40802
rc 21437 40803
rc 21431 40804
rc 21426 40805
rc 21423 40806
rc 21418 40807
rc 21416 40808
rc 21410 40809
rc 21405 40810
rc 21398 40811
rc 21390 40812
rc 21388 40813
rc 21383 40814
rc 21376 40815
rc 21370 40816
rc 21366 40817
rc 21363 40818
rc 21361 40819
rc 21354 40820
rc 21348 40821
rc 21344 40822
rc 21338 40823
rc 21336 40824
rc 21329 40825
rc 21323 40826
rc 21316 40827
rc 21307 40828
rc 21305 40829
rc 21294 40830
rc 21287 40831
rc 21281 40832
rc 21278 40833
rc 21276 40834
rc 21267 40835
rc 21264 40836
rc 21254 40837
rc 21251 40838
rc 21199 40839
rc 21196 40840
rc 21157 40841
rc 21154 40842
rc 21138 40843
rc 21135 40844
rc 21128 40845
rc 21122 40846
rc 21118 40847
rc 21115 40848
rc 21112 40849
rc 21109 40850
rc 21106 40851
rc 21103 40852
rc 21100 40853
rc 21097 40854
rc 21093 40855
rc 21087 40856
rc 21084 40857
rc 21074 40858
rc 21071 40859
rc 21067 40860
rc 21064 40861
rc 21061 40862
rc 21058 40863
rc 21055 40864
rc 21052 40865
rc 21049 40866
rc 21039 40867
rc 21029 40868
rc 21017 40869
rc 21015 40870
rc 21012 40871
rc 21009 40872
rc 21006 40873
rc 21003 40874
rc 21000 40875
rc 20997 40876
rc 20994 40877
rc 20991 40878
rc 20988 40879
rc 20985 40880
rc 20981 40881
rc 20978 40882
rc 20975 40883
rc 20972 40884
rc 20969 40885
rc 20966 40886
rc 20961 40887
rc 20959 40888
rc 20955 40889
rc 20950 40890
rc 20945 40891
rc 20941 40892
rc 20939 40893
rc 20933 40894
rc 20928 40895
rc 20926 40896
rc 20921 40897
rc 20916 40898
rc 20911 40899
rc 20908 40900
rc 20906 40901
rc 20900 40902
rc 20885 40903
rc 20882 40904
rc 20862 40905
rc 20858 40906
rc 20855 40907
rc 20851 40908
rc 20848 40909
rc 20845 40910
rc 20842 40911
rc 20839 40912
rc 20836 40913
rc 20833 40914
rc 20830 40915
rc 20827 40916
rc 20824 40917
rc 20821 40918
rc 20818 40919
rc 20815 40920
rc 20812 40921
rc 20809 40922
rc 20807 40923
rc 20804 40924
rc 20801 40925
rc 20798 40926
rc 20796 40927
rc 20793 40928
rc 20788 40929
rc 20786 40930
rc 20783 40931
rc 20780 40932
rc 20777 40933
rc 20775 40934
rc 20772 40935
rc 20769 40936
rc 20766 40937
rc 20764 40938
rc 20760 40939
rc 20748 40940
rc 20745 40941
rc 20743 40942
rc 20724 40943
rc 20711 40944
rc 20708 40945
rc 20705 40946
rc 20702 40947
rc 20699 40948
rc 20696 40949
rc 20693 40950
rc 20689 40951
rc 20686 40952
rc 20683 40953
rc 20680 40954
rc 20677 40955
rc 20674 40956
rc 20672 40957
rc 20669 40958
rc 20665 40959
rc 20662 40960
rc 20659 40961
rc 20656 40962
rc 20653 40963
rc 20651 40964
rc 20647 40965
rc 20643 40966
rc 20639 40967
rc 20636 40968
rc 20624 40969
rc 20622 40970
rc 20620 40971
rc 20617 40972
rc 20613 40973
rc 20610 40974
rc 20607 40975
rc 20604 40976
rc 20601 40977
rc 20599 40978
rc 20595 40979
rc 20588 40980
rc 20570 40981
rc 20555 40982
rc 20552 40983
rc 20550 40984
rc 20547 40985
rc 20545 40986
rc 20542 40987
rc 20538 40988
rc 20535 40989
rc 20532 40990
rc 20529 40991
rc 20526 40992
rc 20524 40993
rc 20520 40994
rc 20516 40995
rc 20513 40996
rc 20509 40997
rc 20506 40998
rc 20503 40999
rc 20500 41000
rc 20496 41001
rc 20493 41002
rc 20490 41003
rc 20487 41004
rc 20484 41005
rc 20482 41006
rc 20478 41007
rc 20475 41008
rc 20472 41009
rc 20469 41010
rc 20466 41011
rc 20463 41012
rc 20461 41013
rc 20459 41014
rc 20456 41015
rc 20453 41016
rc 20450 41017
rc 20448 41018
rc 20445 41019
rc 20442 41020
rc 20440 41021
rc 20437 41022
rc 20433 41023
rc 20430 41024
rc 20427 41025
rc 20424 41026
rc 20421 41027
rc 20419 41028
rc 20415 41029
rc 20410 41030
rc 20407 41031
rc 20404 41032
rc 20400 41033
rc 20397 41034
rc 20394 41035
rc 20391 41036
rc 20388 41037
rc 20386 41038
rc 20382 41039
rc 20379 41040
rc 20376 41041
rc 20373 41042
rc 20370 41043
rc 20367 41044
rc 20365 41045
rc 20363 41046
rc 20360 41047
rc 20357 41048
rc 20354 41049
rc 20352 41050
rc 20341 41051
rc 20335 41052
rc 20333 41053
rc 20330 41054
rc 20326 41055
rc 20323 41056
rc 20320 41057
rc 20317 41058
rc 20314 41059
rc 20312 41060
rc 20308 41061
rc 20303 41062
rc 20300 41063
rc 20297 41064
rc 20294 41065
rc 20291 41066
rc 20288 41067
rc 20286 41068
rc 20282 41069
rc 20258 41070
rc 20255 41071
rc 20253 41072
rc 20241 41073
rc 20221 41074
rc 20207 41075
rc 20205 41076
rc 20202 41077
rc 20200 41078
rc 20195 41079
rc 20181 41080
rc 20167 41081
rc 20164 41082
rc 20162 41083
rc 20159 41084
rc 20156 41085
rc 20154 41086
rc 20150 41087
rc 20125 41088
rc 20122 41089
rc 20120 41090
rc 20100 41091
rc 20079 41092
rc 20065 41093
rc 20062 41094
rc 20060 41095
rc 20054 41096
rc 20036 41097
rc 20028 41098
rc 20026 41099
rc 20020 41100
rc 20015 41101
rc 20011 41102
rc 20008 41103
rc 20005 41104
rc 20002 41105
rc 19999 41106
rc 19996 41107
rc 19993 41108
rc 19990 41109
rc 19987 41110
rc 19984 41111
rc 19981 41112
rc 19978 41113
rc 19975 41114
rc 19971 41115
rc 19964 41116
rc 19959 41117
rc 19954 41118
rc 19948 41119
rc 19941 41120
rc 19938 41121
rc 19935 41122
rc 19933 41123
rc 19929 41124
rc 19926 41125
rc 19923 41126
rc 19918 41127
rc 19915 41128
rc 19912 41129
rc 19910 41130
rc 19891 41131
rc 19888 41132
rc 19868 41133
rc 19849 41134
rc 19846 41135
rc 19842 41136
rc 19839 41137
rc 19836 41138
rc 19833 41139
rc 19830 41140
rc 19827 41141
rc 19824 41142
rc 19821 41143
rc 19818 41144
rc 19815 41145
rc 19811 41146
rc 19808 41147
rc 19805 41148
rc 19802 41149
rc 19799 41150
rc 19796 41151
rc 19793 41152
rc 19790 41153
rc 19788 41154
rc 19784 41155
rc 19768 41156
rc 19766 41157
rc 19763 41158
rc 19759 41159
rc 19756 41160
rc 19753 41161
rc 19750 41162
rc 19747 41163
rc 19745 41164
rc 19741 41165
rc 19738 41166
rc 19736 41167
rc 19733 41168
rc 19731 41169
rc 19722 41170
rc 19684 41171
rc 19638 41172
rc 19576 41173
rc 19515 41174
rc 19503 41175
rc 19500 41176
rc 19498 41177
rc 19494 41178
rc 19471 41179
rc 19469 41180
rc 19453 41181
rc 19435 41182
rc 19428 41183
rc 19424 41184
rc 19421 41185
rc 19418 41186
rc 19415 41187
rc 19404 41188
rc 19401 41189
rc 19398 41190
rc 19396 41191
rc 19393 41192
rc 19380 41193
rc 19377 41194
rc 19375 41195
rc 19364 41196
rc 19361 41197
rc 19347 41198
rc 19345 41199
rc 19343 41200
rc 19331 41201
rc 19318 41202
rc 19315 41203
rc 19311 41204
rc 19307 41205
rc 19304 41206
rc 19301 41207
rc 19298 41208
rc 19295 41209
rc 19292 41210
rc 19289 41211
rc 19284 41212
rc 19281 41213
rc 19278 41214
rc 19276 41215
rc 19273 41216
rc 19270 41217
rc 19266 41218
rc 19263 41219
rc 19260 41220
rc 19257 41221
rc 19254 41222
rc 19252 41223
rc 19248 41224
rc 19245 41225
rc 19242 41226
rc 19240 41227
rc 19237 41228
rc 19234 41229
rc 19231 41230
rc 19229 41231
rc 19221 41232
rc 19216 41233
rc 19214 41234
rc 19205 41235
rc 19191 41236
rc 19184 41237
rc 19182 41238
rc 19179 41239
rc 19175 41240
rc 19172 41241
rc 19169 41242
rc 19166 41243
rc 19163 41244
rc 19161 41245
rc 19157 41246
rc 19152 41247
rc 19149 41248
rc 19146 41249
rc 19144 41250
rc 19141 41251
rc 19138 41252
rc 19136 41253
rc 19133 41254
rc 19109 41255
rc 19082 41256
rc 19080 41257
rc 19075 41258
rc 19053 41259
rc 19050 41260
rc 19027 41261
rc 19025 41262
rc 19019 41263
rc 19016 41264
rc 19004 41265
rc 18987 41266
rc 18983 41267
rc 18980 41268
rc 18977 41269
rc 18974 41270
rc 18971 41271
rc 18968 41272
rc 18965 41273
rc 18962 41274
rc 18959 41275
rc 18955 41276
rc 18952 41277
rc 18949 41278
rc 18946 41279
rc 18943 41280
rc 18940 41281
rc 18937 41282
rc 18934 41283
rc 18932 41284
rc 18929 41285
rc 18926 41286
rc 18923 41287
rc 18921 41288
rc 18918 41289
rc 18915 41290
rc 18912 41291
rc 18910 41292
rc 18907 41293
rc 18905 41294
rc 18902 41295
rc 18900 41296
rc 18893 41297
rc 18890 41298
rc 18887 41299
rc 18883 41300
rc 18880 41301
rc 18877 41302
rc 18875 41303
rc 18872 41304
rc 18869 41305
rc 18866 41306
rc 18863 41307
rc 18860 41308
rc 18857 41309
rc 18855 41310
rc 18851 41311
rc 18848 41312
rc 18844 41313
rc 18841 41314
rc 18838 41315
rc 18835 41316
rc 18832 41317
rc 18829 41318
rc 18826 41319
rc 18824 41320
rc 18821 41321
rc 18819 41322
rc 18816 41323
rc 18814 41324
rc 18811 41325
rc 18809 41326
rc 18807 41327
rc 18803 41328
rc 18800 41329
rc 18797 41330
rc 18794 41331
rc 18791 41332
rc 18789 41333
rc 18786 41334
rc 18783 41335
rc 18780 41336
rc 18777 41337
rc 18774 41338
rc 18771 41339
rc 18769 41340
rc 18765 41341
rc 18762 41342
rc 18759 41343
rc 18756 41344
rc 18753 41345
rc 18751 41346
rc 18746 41347
rc 18729 41348
rc 18726 41349
rc 18723 41350
rc 18720 41351
rc 18716 41352
rc 18713 41353
rc 18710 41354
rc 18707 41355
rc 18704 41356
rc 18701 41357
rc 18698 41358
rc 18695 41359
rc 18691 41360
rc 18688 41361
rc 18685 41362
rc 18682 41363
rc 18679 41364
rc 18676 41365
rc 18673 41366
rc 18670 41367
rc 18665 41368
rc 18662 41369
rc 18660 41370
rc 18657 41371
rc 18654 41372
rc 18652 41373
rc 18649 41374
rc 18645 41375
rc 18642 41376
rc 18639 41377
rc 18636 41378
rc 18633 41379
rc 18631 41380
rc 18627 41381
rc 18620 41382
rc 18613 41383
rc 18610 41384
rc 18608 41385
rc 18605 41386
rc 18603 41387
rc 18600 41388
rc 18597 41389
rc 18595 41390
rc 18585 41391
rc 18578 41392
rc 18576 41393
rc 18570 41394
rc 18567 41395
rc 18564 41396
rc 18558 41397
rc 18555 41398
rc 18552 41399
rc 18548 41400
rc 18545 41401
rc 18542 41402
rc 18539 41403
rc 18536 41404
rc 18533 41405
rc 18530 41406
rc 18528 41407
rc 18525 41408
rc 18521 41409
rc 18518 41410
rc 18515 41411
rc 18512 41412
rc 18509 41413
rc 18507 41414
rc 18503 41415
rc 18500 41416
rc 18498 41417
rc 18490 41418
rc 18476 41419
rc 18461 41420
rc 18456 41421
rc 18453 41422
rc 18450 41423
rc 18447 41424
rc 18444 41425
rc 18441 41426
rc 18438 41427
rc 18436 41428
rc 18432 41429
rc 18429 41430
rc 18426 41431
rc 18423 41432
rc 18420 41433
rc 18418 41434
rc 18415 41435
rc 18410 41436
rc 18405 41437
rc 18402 41438
rc 18398 41439
rc 18395 41440
rc 18392 41441
rc 18389 41442
rc 18386 41443
rc 18383 41444
rc 18380 41445
rc 18377 41446
rc 18373 41447
rc 18370 41448
rc 18367 41449
rc 18364 41450
rc 18361 41451
rc 18358 41452
rc 18354 41453
rc 18351 41454
rc 18348 41455
rc 18345 41456
rc 18342 41457
rc 18339 41458
rc 18336 41459
rc 18333 41460
rc 18330 41461
rc 18327 41462
rc 18323 41463
rc 18319 41464
rc 18314 41465
rc 18308 41466
rc 18303 41467
rc 18300 41468
rc 18297 41469
rc 18295 41470
rc 18292 41471
rc 18290 41472
rc 18287 41473
rc 18284 41474
rc 18282 41475
rc 18279 41476
rc 18276 41477
rc 18274 41478
rc 18271 41479
rc 18268 41480
rc 18265 41481
rc 18262 41482
rc 18260 41483
rc 18257 41484
rc 18254 41485
rc 18251 41486
rc 18249 41487
rc 18246 41488
rc 18244 41489
rc 18241 41490
rc 18238 41491
rc 18236 41492
rc 18233 41493
rc 18230 41494
rc 18227 41495
rc 18225 41496
rc 18222 41497
rc 18220 41498
rc 18217 41499
rc 18214 41500
rc 18212 41501
rc 18209 41502
rc 18206 41503
rc 18204 41504
rc 18199 41505
rc 18197 41506
rc 18193 41507
rc 18189 41508
rc 18187 41509
rc 18184 41510
rc 18181 41511
rc 18179 41512
rc 18176 41513
rc 18173 41514
rc 18171 41515
rc 18168 41516
rc 18165 41517
rc 18163 41518
rc 18157 41519
rc 18152 41520
rc 18145 41521
rc 18136 41522
rc 18134 41523
rc 18129 41524
rc 18122 41525
rc 18116 41526
rc 18110 41527
rc 18107 41528
rc 18104 41529
rc 18101 41530
rc 18099 41531
rc 18096 41532
rc 18094 41533
rc 18091 41534
rc 18088 41535
rc 18086 41536
rc 18078 41537
rc 18072 41538
rc 18068 41539
rc 18064 41540
rc 18062 41541
rc 18057 41542
rc 18051 41543
rc 18045 41544
rc 18043 41545
rc 18039 41546
rc 18034 41547
rc 18028 41548
rc 18022 41549
rc 18019 41550
rc 18016 41551
rc 18014 41552
rc 18011 41553
rc 18008 41554
rc 18006 41555
rc 18003 41556
rc 18000 41557
rc 17998 41558
rc 17992 41559
rc 17987 41560
rc 17980 41561
rc 17971 41562
rc 17969 41563
rc 17964 41564
rc 17957 41565
rc 17951 41566
rc 17945 41567
rc 17942 41568
rc 17939 41569
rc 17936 41570
rc 17934 41571
rc 17931 41572
rc 17929 41573
rc 17926 41574
rc 17923 41575
rc 17921 41576
rc 17912 41577
rc 17906 41578
rc 17903 41579
rc 17900 41580
rc 17898 41581
rc 17893 41582
rc 17891 41583
rc 17887 41584
rc 17882 41585
rc 17875 41586
rc 17870 41587
rc 17866 41588
rc 17860 41589
rc 17858 41590
rc 17855 41591
rc 17853 41592
rc 17850 41593
rc 17847 41594
rc 17845 41595
rc 17842 41596
rc 17839 41597
rc 17837 41598
rc 17834 41599
rc 17831 41600
rc 17828 41601
rc 17825 41602
rc 17823 41603
rc 17820 41604
rc 17817 41605
rc 17814 41606
rc 17812 41607
rc 17809 41608
rc 17807 41609
rc 17804 41610
rc 17801 41611
rc 17799 41612
rc 17796 41613
rc 17793 41614
rc 17790 41615
rc 17788 41616
rc 17785 41617
rc 17783 41618
rc 17780 41619
rc 17777 41620
rc 17775 41621
rc 17772 41622
rc 17769 41623
rc 17767 41624
rc 17760 41625
rc 17757 41626
rc 17748 41627
rc 17745 41628
rc 17737 41629
rc 17734 41630
rc 17728 41631
rc 17723 41632
rc 17719 41633
rc 17716 41634
rc 17713 41635
rc 17710 41636
rc 17707 41637
rc 17704 41638
rc 17701 41639
rc 17698 41640
rc 17694 41641
rc 17691 41642
rc 17688 41643
rc 17685 41644
rc 17682 41645
rc 17679 41646
rc 17675 41647
rc 17672 41648
rc 17669 41649
rc 17666 41650
rc 17663 41651
rc 17660 41652
rc 17657 41653
rc 17654 41654
rc 17651 41655
rc 17648 41656
rc 17644 41657
rc 17639 41658
rc 17634 41659
rc 17629 41660
rc 17624 41661
rc 17619 41662
rc 17614 41663
rc 17611 41664
rc 17608 41665
rc 17606 41666
rc 17602 41667
rc 17598 41668
rc 17592 41669
rc 17587 41670
rc 17585 41671
rc 17580 41672
rc 17573 41673
rc 17570 41674
rc 17568 41675
rc 17562 41676
rc 17556 41677
rc 17553 41678
rc 17550 41679
rc 17548 41680
rc 17543 41681
rc 17536 41682
rc 17533 41683
rc 17531 41684
rc 17525 41685
rc 17519 41686
rc 17516 41687
rc 17513 41688
rc 17511 41689
rc 17506 41690
rc 17500 41691
rc 17498 41692
rc 17493 41693
rc 17491 41694
rc 17487 41695
rc 17483 41696
rc 17481 41697
rc 17478 41698
rc 17475 41699
rc 17473 41700
rc 17470 41701
rc 17467 41702
rc 17465 41703
rc 17462 41704
rc 17459 41705
rc 17457 41706
rc 17451 41707
rc 17446 41708
rc 17439 41709
rc 17436 41710
rc 17434 41711
rc 17426 41712
rc 17420 41713
rc 17416 41714
rc 17410 41715
rc 17405 41716
rc 17403 41717
rc 17398 41718
rc 17391 41719
rc 17388 41720
rc 17386 41721
rc 17380 41722
rc 17374 41723
rc 17370 41724
rc 17367 41725
rc 17365 41726
rc 17359 41727
rc 17352 41728
rc 17348 41729
rc 17346 41730
rc 17341 41731
rc 17335 41732
rc 17329 41733
rc 17327 41734
rc 17323 41735
rc 17318 41736
rc 17312 41737
rc 17306 41738
rc 17303 41739
rc 17300 41740
rc 17298 41741
rc 17295 41742
rc 17292 41743
rc 17290 41744
rc 17287 41745
rc 17284 41746
rc 17282 41747
rc 17276 41748
rc 17271 41749
rc 17264 41750
rc 17261 41751
rc 17259 41752
rc 17253 41753
rc 17247 41754
rc 17243 41755
rc 17237 41756
rc 17232 41757
rc 17230 41758
rc 17225 41759
rc 17218 41760
rc 17210 41761
rc 17208 41762
rc 17202 41763
rc 17196 41764
rc 17193 41765
rc 17190 41766
rc 17188 41767
rc 17183 41768
rc 17176 41769
rc 17173 41770
rc 17171 41771
rc 17166 41772
rc 17164 41773
rc 17159 41774
rc 17153 41775
rc 17148 41776
rc 17143 41777
rc 17137 41778
rc 17132 41779
rc 17129 41780
rc 17126 41781
rc 17124 41782
rc 17120 41783
rc 17116 41784
rc 17110 41785
rc 17105 41786
rc 17103 41787
rc 17098 41788
rc 17091 41789
rc 17083 41790
rc 17081 41791
rc 17075 41792
rc 17069 41793
rc 17066 41794
rc 17063 41795
rc 17061 41796
rc 17056 41797
rc 17049 41798
rc 17046 41799
rc 17044 41800
rc 17038 41801
rc 17032 41802
rc 17028 41803
rc 17025 41804
rc 17023 41805
rc 17016 41806
rc 17009 41807
rc 17007 41808
rc 16998 41809
rc 16995 41810
rc 16985 41811
rc 16982 41812
rc 16963 41813
rc 16960 41814
rc 16943 41815
rc 16938 41816
rc 16934 41817
rc 16931 41818
rc 16928 41819
rc 16925 41820
rc 16922 41821
rc 16919 41822
rc 16916 41823
rc 16913 41824
rc 16910 41825
rc 16907 41826
rc 16904 41827
rc 16902 41828
rc 16898 41829
rc 16875 41830
rc 16851 41831
rc 16835 41832
rc 16833 41833
rc 16830 41834
rc 16827 41835
rc 16825 41836
rc 16821 41837
rc 16806 41838
rc 16782 41839
rc 16766 41840
rc 16764 41841
rc 16743 41842
rc 16711 41843
rc 16675 41844
rc 16639 41845
rc 16635 41846
rc 16631 41847
rc 16628 41848
rc 16625 41849
rc 16622 41850
rc 16619 41851
rc 16616 41852
rc 16613 41853
rc 16610 41854
rc 16607 41855
rc 16604 41856
rc 16601 41857
rc 16598 41858
rc 16596 41859
rc 16593 41860
rc 16591 41861
rc 16588 41862
rc 16586 41863
rc 16583 41864
rc 16581 41865
rc 16579 41866
rc 16577 41867
rc 16574 41868
rc 16572 41869
rc 16569 41870
rc 16567 41871
rc 16564 41872
rc 16562 41873
rc 16559 41874
rc 16557 41875
rc 16555 41876
rc 16552 41877
rc 16549 41878
rc 16546 41879
rc 16536 41880
rc 16526 41881
rc 16523 41882
rc 16520 41883
rc 16517 41884
rc 16514 41885
rc 16511 41886
rc 16508 41887
rc 16505 41888
rc 16502 41889
rc 16499 41890
rc 16496 41891
rc 16494 41892
rc 16491 41893
rc 16488 41894
rc 16485 41895
rc 16483 41896
rc 16480 41897
rc 16477 41898
rc 16474 41899
rc 16472 41900
rc 16469 41901
rc 16467 41902
rc 16464 41903
rc 16462 41904
rc 16458 41905
rc 16455 41906
rc 16452 41907
rc 16449 41908
rc 16446 41909
rc 16443 41910
rc 16440 41911
rc 16437 41912
rc 16434 41913
rc 16431 41914
rc 16428 41915
rc 16425 41916
rc 16422 41917
rc 16419 41918
rc 16417 41919
rc 16414 41920
rc 16411 41921
rc 16408 41922
rc 16406 41923
rc 16403 41924
rc 16400 41925
rc 16397 41926
rc 16395 41927
rc 16392 41928
rc 16390 41929
rc 16387 41930
rc 16385 41931
rc 16379 41932
rc 16376 41933
rc 16373 41934
rc 16370 41935
rc 16357 41936
rc 16343 41937
rc 16321 41938
rc 16296 41939
rc 16271 41940
rc 16269 41941
rc 16264 41942
rc 16261 41943
rc 16259 41944
rc 16246 41945
rc 16217 41946
rc 16186 41947
rc 16182 41948
rc 16178 41949
rc 16175 41950
rc 16172 41951
rc 16169 41952
rc 16166 41953
rc 16163 41954
rc 16160 41955
rc 16157 41956
rc 16154 41957
rc 16151 41958
rc 16148 41959
rc 16145 41960
rc 16142 41961
rc 16139 41962
rc 16136 41963
rc 16133 41964
rc 16130 41965
rc 16127 41966
rc 16124 41967
rc 16121 41968
rc 16118 41969
rc 16115 41970
rc 16111 41971
rc 16106 41972
rc 16099 41973
rc 16094 41974
rc 16091 41975
rc 16089 41976
rc 16086 41977
rc 16084 41978
rc 16081 41979
rc 16079 41980
rc 16077 41981
rc 16071 41982
rc 16066 41983
rc 16063 41984
rc 16060 41985
rc 16058 41986
rc 16053 41987
rc 16046 41988
rc 16040 41989
rc 16037 41990
rc 16035 41991
rc 16026 41992
rc 16020 41993
rc 16015 41994
rc 16013 41995
rc 16008 41996
rc 16006 41997
rc 16001 41998
rc 15997 41999
rc 15995 42000
rc 15992 42001
rc 15989 42002
rc 15987 42003
rc 15984 42004
rc 15982 42005
rc 15979 42006
rc 15977 42007
rc 15974 42008
rc 15972 42009
rc 15970 42010
rc 15967 42011
rc 15964 42012
rc 15961 42013
rc 15958 42014
rc 15956 42015
rc 15953 42016
rc 15950 42017
rc 15948 42018
rc 15945 42019
rc 15943 42020
rc 15940 42021
rc 15938 42022
rc 15935 42023
rc 15933 42024
rc 15927 42025
rc 15920 42026
rc 15917 42027
rc 15915 42028
rc 15909 42029
rc 15903 42030
rc 15901 42031
rc 15895 42032
rc 15892 42033
rc 15889 42034
rc 15886 42035
rc 15883 42036
rc 15880 42037
rc 15877 42038
rc 15874 42039
rc 15872 42040
rc 15868 42041
rc 15865 42042
rc 15862 42043
rc 15857 42044
rc 15854 42045
rc 15852 42046
rc 15849 42047
rc 15846 42048
rc 15843 42049
rc 15840 42050
rc 15837 42051
rc 15834 42052
rc 15832 42053
rc 15828 42054
rc 15825 42055
rc 15821 42056
rc 15818 42057
rc 15815 42058
rc 15812 42059
rc 15809 42060
rc 15806 42061
rc 15804 42062
rc 15802 42063
rc 15798 42064
rc 15795 42065
rc 15791 42066
rc 15788 42067
rc 15785 42068
rc 15782 42069
rc 15779 42070
rc 15776 42071
rc 15773 42072
rc 15770 42073
rc 15767 42074
rc 15763 42075
rc 15758 42076
rc 15751 42077
rc 15746 42078
rc 15743 42079
rc 15741 42080
rc 15738 42081
rc 15736 42082
rc 15733 42083
rc 15731 42084
rc 15729 42085
rc 15723 42086
rc 15718 42087
rc 15715 42088
rc 15712 42089
rc 15710 42090
rc 15705 42091
rc 15698 42092
rc 15692 42093
rc 15689 42094
rc 15687 42095
rc 15680 42096
rc 15674 42097
rc 15669 42098
rc 15667 42099
rc 15662 42100
rc 15660 42101
rc 15655 42102
rc 15651 42103
rc 15649 42104
rc 15646 42105
rc 15643 42106
rc 15641 42107
rc 15638 42108
rc 15636 42109
rc 15633 42110
rc 15631 42111
rc 15628 42112
rc 15626 42113
rc 15624 42114
rc 15621 42115
rc 15618 42116
rc 15615 42117
rc 15612 42118
rc 15610 42119
rc 15607 42120
rc 15604 42121
rc 15602 42122
rc 15599 42123
rc 15597 42124
rc 15594 42125
rc 15592 42126
rc 15589 42127
rc 15587 42128
rc 15581 42129
rc 15576 42130
rc 15573 42131
rc 15565 42132
rc 15563 42133
rc 15558 42134
rc 15551 42135
rc 15546 42136
rc 15543 42137
rc 15540 42138
rc 15538 42139
rc 15529 42140
rc 15523 42141
rc 15519 42142
rc 15513 42143
rc 15511 42144
rc 15505 42145
rc 15499 42146
rc 15497 42147
rc 15491 42148
rc 15488 42149
rc 15485 42150
rc 15481 42151
rc 15478 42152
rc 15475 42153
rc 15472 42154
rc 15469 42155
rc 15467 42156
rc 15463 42157
rc 15457 42158
rc 15448 42159
rc 15429 42160
rc 15426 42161
rc 15424 42162
rc 15421 42163
rc 15418 42164
rc 15415 42165
rc 15412 42166
rc 15409 42167
rc 15406 42168
rc 15404 42169
rc 15400 42170
rc 15397 42171
rc 15392 42172
rc 15387 42173
rc 15384 42174
rc 15381 42175
rc 15378 42176
rc 15375 42177
rc 15372 42178
rc 15369 42179
rc 15367 42180
rc 15364 42181
rc 15361 42182
rc 15358 42183
rc 15356 42184
rc 15353 42185
rc 15349 42186
rc 15346 42187
rc 15343 42188
rc 15340 42189
rc 15337 42190
rc 15335 42191
rc 15331 42192
rc 15328 42193
rc 15324 42194
rc 15321 42195
rc 15318 42196
rc 15316 42197
rc 15313 42198
rc 15310 42199
rc 15307 42200
rc 15304 42201
rc 15301 42202
rc 15298 42203
rc 15296 42204
rc 15292 42205
rc 15289 42206
rc 15286 42207
rc 15283 42208
rc 15262 42209
rc 15260 42210
rc 15257 42211
rc 15253 42212
rc 15250 42213
rc 15247 42214
rc 15244 42215
rc 15241 42216
rc 15239 42217
rc 15235 42218
rc 15229 42219
rc 15220 42220
rc 15217 42221
rc 15213 42222
rc 15210 42223
rc 15207 42224
rc 15204 42225
rc 15201 42226
rc 15198 42227
rc 15195 42228
rc 15190 42229
rc 15184 42230
rc 15179 42231
rc 15176 42232
rc 15174 42233
rc 15171 42234
rc 15169 42235
rc 15166 42236
rc 15164 42237
rc 15162 42238
rc 15160 42239
rc 15156 42240
rc 15151 42241
rc 15148 42242
rc 15146 42243
rc 15143 42244
rc 15141 42245
rc 15138 42246
rc 15136 42247
rc 15134 42248
rc 15128 42249
rc 15125 42250
rc 15122 42251
rc 15119 42252
rc 15108 42253
rc 15106 42254
rc 15090 42255
rc 15070 42256
rc 15041 42257
rc 15039 42258
rc 15036 42259
rc 15032 42260
rc 15029 42261
rc 15026 42262
rc 15023 42263
rc 15020 42264
rc 15018 42265
rc 15014 42266
rc 15008 42267
rc 14989 42268
rc 14985 42269
rc 14982 42270
rc 14979 42271
rc 14976 42272
rc 14973 42273
rc 14970 42274
rc 14967 42275
rc 14964 42276
rc 14960 42277
rc 14957 42278
rc 14954 42279
rc 14951 42280
rc 14948 42281
rc 14945 42282
rc 14942 42283
rc 14939 42284
rc 14936 42285
rc 14934 42286
rc 14931 42287
rc 14927 42288
rc 14924 42289
rc 14921 42290
rc 14918 42291
rc 14915 42292
rc 14913 42293
rc 14909 42294
rc 14905 42295
rc 14902 42296
rc 14899 42297
rc 14896 42298
rc 14893 42299
rc 14890 42300
rc 14887 42301
rc 14885 42302
rc 14881 42303
rc 14878 42304
rc 14875 42305
rc 14872 42306
rc 14869 42307
rc 14867 42308
rc 14863 42309
rc 14860 42310
rc 14857 42311
rc 14855 42312
rc 14852 42313
rc 14849 42314
rc 14846 42315
rc 14844 42316
rc 14841 42317
rc 14838 42318
rc 14835 42319
rc 14832 42320
rc 14829 42321
rc 14826 42322
rc 14824 42323
rc 14820 42324
rc 14817 42325
rc 14814 42326
rc 14811 42327
rc 14808 42328
rc 14806 42329
rc 14801 42330
rc 14788 42331
rc 14785 42332
rc 14782 42333
rc 14780 42334
rc 14777 42335
rc 14773 42336
rc 14770 42337
rc 14767 42338
rc 14764 42339
rc 14761 42340
rc 14757 42341
rc 14754 42342
rc 14751 42343
rc 14748 42344
rc 14745 42345
rc 14742 42346
rc 14739 42347
rc 14736 42348
rc 14734 42349
rc 14730 42350
rc 14726 42351
rc 14712 42352
rc 14710 42353
rc 14707 42354
rc 14704 42355
rc 14701 42356
rc 14699 42357
rc 14696 42358
rc 14694 42359
rc 14691 42360
rc 14688 42361
rc 14685 42362
rc 14682 42363
rc 14679 42364
rc 14677 42365
rc 14674 42366
rc 14670 42367
rc 14667 42368
rc 14664 42369
rc 14661 42370
rc 14658 42371
rc 14656 42372
rc 14652 42373
rc 14649 42374
rc 14646 42375
rc 14643 42376
rc 14639 42377
rc 14636 42378
rc 14633 42379
rc 14630 42380
rc 14627 42381
rc 14625 42382
rc 14621 42383
rc 14614 42384
rc 14609 42385
rc 14605 42386
rc 14599 42387
rc 14596 42388
rc 14592 42389
rc 14581 42390
rc 14578 42391
rc 14575 42392
rc 14573 42393
rc 14570 42394
rc 14567 42395
rc 14563 42396
rc 14560 42397
rc 14557 42398
rc 14554 42399
rc 14551 42400
rc 14548 42401
rc 14545 42402
rc 14542 42403
rc 14540 42404
rc 14536 42405
rc 14523 42406
rc 14496 42407
rc 14494 42408
rc 14490 42409
rc 14487 42410
rc 14484 42411
rc 14482 42412
rc 14479 42413
rc 14477 42414
rc 14474 42415
rc 14471 42416
rc 14469 42417
rc 14466 42418
rc 14462 42419
rc 14459 42420
rc 14456 42421
rc 14453 42422
rc 14450 42423
rc 14448 42424
rc 14444 42425
rc 14437 42426
rc 14418 42427
rc 14398 42428
rc 14392 42429
rc 14385 42430
rc 14381 42431
rc 14369 42432
rc 14347 42433
rc 14344 42434
rc 14341 42435
rc 14339 42436
rc 14333 42437
rc 14330 42438
rc 14327 42439
rc 14324 42440
rc 14321 42441
rc 14318 42442
rc 14315 42443
rc 14312 42444
rc 14309 42445
rc 14306 42446
rc 14303 42447
rc 14301 42448
rc 14298 42449
rc 14294 42450
rc 14291 42451
rc 14288 42452
rc 14285 42453
rc 14282 42454
rc 14280 42455
rc 14276 42456
rc 14273 42457
rc 14269 42458
rc 14266 42459
rc 14263 42460
rc 14261 42461
rc 14258 42462
rc 14255 42463
rc 14252 42464
rc 14250 42465
rc 14247 42466
rc 14244 42467
rc 14241 42468
rc 14239 42469
rc 14235 42470
rc 14232 42471
rc 14229 42472
rc 14227 42473
rc 14222 42474
rc 14219 42475
rc 14205 42476
rc 14202 42477
rc 14200 42478
rc 14196 42479
rc 14193 42480
rc 14191 42481
rc 14188 42482
rc 14184 42483
rc 14181 42484
rc 14178 42485
rc 14175 42486
rc 14172 42487
rc 14170 42488
rc 14166 42489
rc 14163 42490
rc 14159 42491
rc 14156 42492
rc 14153 42493
rc 14150 42494
rc 14147 42495
rc 14144 42496
rc 14141 42497
rc 14138 42498
rc 14136 42499
rc 14133 42500
rc 14129 42501
rc 14126 42502
rc 14123 42503
rc 14120 42504
rc 14117 42505
rc 14115 42506
rc 14111 42507
rc 14104 42508
rc 14099 42509
rc 14091 42510
rc 14088 42511
rc 14086 42512
rc 14083 42513
rc 14080 42514
rc 14078 42515
rc 14075 42516
rc 14063 42517
rc 14060 42518
rc 14058 42519
rc 14046 42520
rc 14032 42521
rc 14029 42522
rc 14026 42523
rc 14024 42524
rc 14021 42525
rc 14018 42526
rc 14016 42527
rc 14013 42528
rc 14009 42529
rc 14006 42530
rc 14003 42531
rc 14000 42532
rc 13997 42533
rc 13995 42534
rc 13991 42535
rc 13988 42536
rc 13984 42537
rc 13980 42538
rc 13977 42539
rc 13973 42540
rc 13970 42541
rc 13967 42542
rc 13964 42543
rc 13961 42544
rc 13958 42545
rc 13955 42546
rc 13952 42547
rc 13948 42548
rc 13945 42549
rc 13942 42550
rc 13939 42551
rc 13936 42552
rc 13933 42553
rc 13929 42554
rc 13926 42555
rc 13923 42556
rc 13920 42557
rc 13917 42558
rc 13914 42559
rc 13911 42560
rc 13908 42561
rc 13905 42562
rc 13902 42563
rc 13899 42564
rc 13895 42565
rc 13890 42566
rc 13884 42567
rc 13879 42568
rc 13876 42569
rc 13873 42570
rc 13871 42571
rc 13868 42572
rc 13865 42573
rc 13863 42574
rc 13860 42575
rc 13857 42576
rc 13855 42577
rc 13852 42578
rc 13849 42579
rc 13846 42580
rc 13844 42581
rc 13839 42582
rc 13837 42583
rc 13834 42584
rc 13831 42585
rc 13828 42586
rc 13826 42587
rc 13823 42588
rc 13820 42589
rc 13818 42590
rc 13815 42591
rc 13813 42592
rc 13810 42593
rc 13807 42594
rc 13805 42595
rc 13802 42596
rc 13799 42597
rc 13796 42598
rc 13793 42599
rc 13790 42600
rc 13788 42601
rc 13785 42602
rc 13783 42603
rc 13780 42604
rc 13777 42605
rc 13775 42606
rc 13772 42607
rc 13769 42608
rc 13766 42609
rc 13764 42610
rc 13760 42611
rc 13758 42612
rc 13754 42613
rc 13751 42614
rc 13748 42615
rc 13745 42616
rc 13743 42617
rc 13740 42618
rc 13737 42619
rc 13735 42620
rc 13732 42621
rc 13730 42622
rc 13727 42623
rc 13724 42624
rc 13722 42625
rc 13719 42626
rc 13716 42627
rc 13713 42628
rc 13710 42629
rc 13707 42630
rc 13705 42631
rc 13702 42632
rc 13700 42633
rc 13697 42634
rc 13694 42635
rc 13692 42636
rc 13689 42637
rc 13686 42638
rc 13683 42639
rc 13681 42640
rc 13676 42641
rc 13674 42642
rc 13669 42643
rc 13663 42644
rc 13658 42645
rc 13655 42646
rc 13652 42647
rc 13650 42648
rc 13647 42649
rc 13644 42650
rc 13642 42651
rc 13639 42652
rc 13636 42653
rc 13634 42654
rc 13631 42655
rc 13628 42656
rc 13625 42657
rc 13623 42658
rc 13616 42659
rc 13607 42660
rc 13596 42661
rc 13594 42662
rc 13591 42663
rc 13588 42664
rc 13584 42665
rc 13581 42666
rc 13573 42667
rc 13570 42668
rc 13564 42669
rc 13559 42670
rc 13555 42671
rc 13552 42672
rc 13549 42673
rc 13546 42674
rc 13543 42675
rc 13540 42676
rc 13537 42677
rc 13534 42678
rc 13530 42679
rc 13527 42680
rc 13524 42681
rc 13521 42682
rc 13518 42683
rc 13515 42684
rc 13511 42685
rc 13508 42686
rc 13505 42687
rc 13502 42688
rc 13499 42689
rc 13496 42690
rc 13493 42691
rc 13490 42692
rc 13487 42693
rc 13484 42694
rc 13480 42695
rc 13476 42696
rc 13471 42697
rc 13465 42698
rc 13460 42699
rc 13457 42700
rc 13454 42701
rc 13452 42702
rc 13446 42703
rc 13441 42704
rc 13438 42705
rc 13435 42706
rc 13433 42707
rc 13429 42708
rc 13423 42709
rc 13418 42710
rc 13410 42711
rc 13407 42712
rc 13405 42713
rc 13398 42714
rc 13392 42715
rc 13389 42716
rc 13386 42717
rc 13384 42718
rc 13379 42719
rc 13372 42720
rc 13369 42721
rc 13367 42722
rc 13362 42723
rc 13360 42724
rc 13356 42725
rc 13352 42726
rc 13350 42727
rc 13345 42728
rc 13340 42729
rc 13335 42730
rc 13331 42731
rc 13328 42732
rc 13326 42733
rc 13321 42734
rc 13318 42735
rc 13316 42736
rc 13310 42737
rc 13304 42738
rc 13296 42739
rc 13286 42740
rc 13284 42741
rc 13275 42742
rc 13268 42743
rc 13264 42744
rc 13257 42745
rc 13255 42746
rc 13250 42747
rc 13244 42748
rc 13238 42749
rc 13236 42750
rc 13232 42751
rc 13227 42752
rc 13220 42753
rc 13214 42754
rc 13209 42755
rc 13203 42756
rc 13198 42757
rc 13195 42758
rc 13192 42759
rc 13190 42760
rc 13187 42761
rc 13184 42762
rc 13182 42763
rc 13176 42764
rc 13171 42765
rc 13163 42766
rc 13153 42767
rc 13151 42768
rc 13145 42769
rc 13139 42770
rc 13136 42771
rc 13133 42772
rc 13131 42773
rc 13126 42774
rc 13124 42775
rc 13120 42776
rc 13115 42777
rc 13108 42778
rc 13103 42779
rc 13099 42780
rc 13096 42781
rc 13094 42782
rc 13088 42783
rc 13083 42784
rc 13079 42785
rc 13073 42786
rc 13071 42787
rc 13067 42788
rc 13061 42789
rc 13056 42790
rc 13048 42791
rc 13040 42792
rc 13038 42793
rc 13031 42794
rc 13025 42795
rc 13020 42796
rc 13014 42797
rc 13012 42798
rc 13005 42799
rc 12995 42800
rc 12987 42801
rc 12985 42802
rc 12982 42803
rc 12979 42804
rc 12970 42805
rc 12967 42806
rc 12931 42807
rc 12928 42808
rc 12912 42809
rc 12907 42810
rc 12903 42811
rc 12900 42812
rc 12897 42813
rc 12894 42814
rc 12891 42815
rc 12888 42816
rc 12885 42817
rc 12882 42818
rc 12879 42819
rc 12876 42820
rc 12873 42821
rc 12870 42822
rc 12867 42823
rc 12864 42824
rc 12862 42825
rc 12859 42826
rc 12856 42827
rc 12853 42828
rc 12850 42829
rc 12847 42830
rc 12844 42831
rc 12841 42832
rc 12838 42833
rc 12836 42834
rc 12832 42835
rc 12829 42836
rc 12826 42837
rc 12823 42838
rc 12820 42839
rc 12818 42840
rc 12815 42841
rc 12812 42842
rc 12809 42843
rc 12807 42844
rc 12804 42845
rc 12800 42846
rc 12797 42847
rc 12794 42848
rc 12791 42849
rc 12788 42850
rc 12786 42851
rc 12782 42852
rc 12779 42853
rc 12776 42854
rc 12773 42855
rc 12769 42856
rc 12766 42857
rc 12760 42858
rc 12753 42859
rc 12751 42860
rc 12746 42861
rc 12733 42862
rc 12730 42863
rc 12727 42864
rc 12725 42865
rc 12721 42866
rc 12716 42867
rc 12714 42868
rc 12711 42869
rc 12707 42870
rc 12704 42871
rc 12701 42872
rc 12698 42873
rc 12695 42874
rc 12693 42875
rc 12689 42876
rc 12686 42877
rc 12682 42878
rc 12679 42879
rc 12676 42880
rc 12673 42881
rc 12670 42882
rc 12667 42883
rc 12664 42884
rc 12661 42885
rc 12658 42886
rc 12655 42887
rc 12652 42888
rc 12648 42889
rc 12643 42890
rc 12640 42891
rc 12637 42892
rc 12633 42893
rc 12630 42894
rc 12627 42895
rc 12624 42896
rc 12621 42897
rc 12619 42898
rc 12615 42899
rc 12608 42900
rc 12599 42901
rc 12591 42902
rc 12588 42903
rc 12586 42904
rc 12574 42905
rc 12552 42906
rc 12539 42907
rc 12537 42908
rc 12534 42909
rc 12531 42910
rc 12528 42911
rc 12526 42912
rc 12523 42913
rc 12519 42914
rc 12516 42915
rc 12513 42916
rc 12510 42917
rc 12507 42918
rc 12505 42919
rc 12501 42920
rc 12494 42921
rc 12489 42922
rc 12481 42923
rc 12468 42924
rc 12466 42925
rc 12447 42926
rc 12416 42927
rc 12393 42928
rc 12385 42929
rc 12383 42930
rc 12370 42931
rc 12367 42932
rc 12344 42933
rc 12320 42934
rc 12318 42935
rc 12315 42936
rc 12311 42937
rc 12308 42938
rc 12305 42939
rc 12302 42940
rc 12299 42941
rc 12297 42942
rc 12293 42943
rc 12290 42944
rc 12264 42945
rc 12259 42946
rc 12256 42947
rc 12252 42948
rc 12249 42949
rc 12246 42950
rc 12243 42951
rc 12240 42952
rc 12237 42953
rc 12234 42954
rc 12231 42955
rc 12228 42956
rc 12225 42957
rc 12222 42958
rc 12218 42959
rc 12215 42960
rc 12213 42961
rc 12209 42962
rc 12206 42963
rc 12203 42964
rc 12200 42965
rc 12196 42966
rc 12193 42967
rc 12191 42968
rc 12187 42969
rc 12184 42970
rc 12181 42971
rc 12177 42972
rc 12174 42973
rc 12171 42974
rc 12168 42975
rc 12165 42976
rc 12163 42977
rc 12159 42978
rc 12156 42979
rc 12153 42980
rc 12149 42981
rc 12146 42982
rc 12143 42983
rc 12140 42984
rc 12137 42985
rc 12134 42986
rc 12132 42987
rc 12129 42988
rc 12125 42989
rc 12122 42990
rc 12119 42991
rc 12116 42992
rc 12113 42993
rc 12111 42994
rc 12107 42995
rc 12104 42996
rc 12102 42997
rc 12099 42998
rc 12095 42999
rc 12092 43000
rc 12089 43001
rc 12086 43002
rc 12083 43003
rc 12081 43004
rc 12077 43005
rc 12070 43006
rc 12067 43007
rc 12055 43008
rc 12051 43009
rc 12048 43010
rc 12044 43011
rc 12041 43012
rc 12038 43013
rc 12035 43014
rc 12032 43015
rc 12029 43016
rc 12027 43017
rc 12024 43018
rc 12020 43019
rc 12017 43020
rc 12014 43021
rc 12011 43022
rc 12008 43023
rc 12006 43024
rc 12002 43025
rc 11999 43026
rc 11995 43027
rc 11992 43028
rc 11988 43029
rc 11985 43030
rc 11982 43031
rc 11979 43032
rc 11976 43033
rc 11974 43034
rc 11970 43035
rc 11964 43036
rc 11961 43037
rc 11956 43038
rc 11952 43039
rc 11949 43040
rc 11946 43041
rc 11943 43042
rc 11940 43043
rc 11938 43044
rc 11935 43045
rc 11931 43046
rc 11928 43047
rc 11925 43048
rc 11922 43049
rc 11919 43050
rc 11917 43051
rc 11913 43052
rc 11905 43053
rc 11900 43054
rc 11896 43055
rc 11893 43056
rc 11890 43057
rc 11887 43058
rc 11883 43059
rc 11880 43060
rc 11877 43061
rc 11874 43062
rc 11871 43063
rc 11868 43064
rc 11865 43065
rc 11862 43066
rc 11858 43067
rc 11854 43068
rc 11849 43069
rc 11843 43070
rc 11838 43071
rc 11835 43072
rc 11832 43073
rc 11830 43074
rc 11827 43075
rc 11824 43076
rc 11822 43077
rc 11819 43078
rc 11817 43079
rc 11814 43080
rc 11812 43081
rc 11809 43082
rc 11807 43083
rc 11805 43084
rc 11802 43085
rc 11799 43086
rc 11796 43087
rc 11793 43088
rc 11791 43089
rc 11788 43090
rc 11785 43091
rc 11783 43092
rc 11780 43093
rc 11778 43094
rc 11775 43095
rc 11773 43096
rc 11770 43097
rc 11768 43098
rc 11765 43099
rc 11762 43100
rc 11759 43101
rc 11756 43102
rc 11753 43103
rc 11751 43104
rc 11748 43105
rc 11746 43106
rc 11743 43107
rc 11740 43108
rc 11738 43109
rc 11735 43110
rc 11732 43111
rc 11729 43112
rc 11727 43113
rc 11721 43114
rc 11715 43115
rc 11710 43116
rc 11705 43117
rc 11700 43118
rc 11695 43119
rc 11689 43120
rc 11684 43121
rc 11681 43122
rc 11679 43123
rc 11676 43124
rc 11674 43125
rc 11671 43126
rc 11669 43127
rc 11667 43128
rc 11661 43129
rc 11657 43130
rc 11654 43131
rc 11651 43132
rc 11649 43133
rc 11646 43134
rc 11643 43135
rc 11641 43136
rc 11638 43137
rc 11636 43138
rc 11633 43139
rc 11631 43140
rc 11628 43141
rc 11626 43142
rc 11622 43143
rc 11616 43144
rc 11612 43145
rc 11609 43146
rc 11606 43147
rc 11604 43148
rc 11598 43149
rc 11593 43150
rc 11590 43151
rc 11587 43152
rc 11585 43153
rc 11580 43154
rc 11577 43155
rc 11574 43156
rc 11572 43157
rc 11568 43158
rc 11562 43159
rc 11557 43160
rc 11550 43161
rc 11547 43162
rc 11545 43163
rc 11540 43164
rc 11533 43165
rc 11527 43166
rc 11521 43167
rc 11516 43168
rc 11509 43169
rc 11506 43170
rc 11504 43171
rc 11499 43172
rc 11492 43173
rc 11486 43174
rc 11481 43175
rc 11479 43176
rc 11473 43177
rc 11467 43178
rc 11461 43179
rc 11457 43180
rc 11454 43181
rc 11451 43182
rc 11449 43183
rc 11444 43184
rc 11437 43185
rc 11432 43186
rc 11429 43187
rc 11427 43188
rc 11421 43189
rc 11416 43190
rc 11413 43191
rc 11411 43192
rc 11405 43193
rc 11399 43194
rc 11395 43195
rc 11389 43196
rc 11384 43197
rc 11377 43198
rc 11369 43199
rc 11367 43200
rc 11362 43201
rc 11355 43202
rc 11349 43203
rc 11346 43204
rc 11343 43205
rc 11340 43206
rc 11337 43207
rc 11335 43208
rc 11332 43209
rc 11329 43210
rc 11327 43211
rc 11324 43212
rc 11322 43213
rc 11319 43214
rc 11317 43215
rc 11314 43216
rc 11311 43217
rc 11308 43218
rc 11306 43219
rc 11300 43220
rc 11294 43221
rc 11288 43222
rc 11283 43223
rc 11280 43224
rc 11277 43225
rc 11275 43226
rc 11270 43227
rc 11263 43228
rc 11257 43229
rc 11254 43230
rc 11252 43231
rc 11245 43232
rc 11239 43233
rc 11234 43234
rc 11227 43235
rc 11224 43236
rc 11222 43237
rc 11216 43238
rc 11211 43239
rc 11204 43240
rc 11201 43241
rc 11199 43242
rc 11193 43243
rc 11187 43244
rc 11183 43245
rc 11177 43246
rc 11172 43247
rc 11169 43248
rc 11166 43249
rc 11164 43250
rc 11158 43251
rc 11152 43252
rc 11149 43253
rc 11146 43254
rc 11143 43255
rc 11141 43256
rc 11138 43257
rc 11135 43258
rc 11132 43259
rc 11130 43260
rc 11124 43261
rc 11118 43262
rc 11110 43263
rc 11107 43264
rc 11105 43265
rc 11098 43266
rc 11092 43267
rc 11087 43268
rc 11079 43269
rc 11076 43270
rc 11074 43271
rc 11069 43272
rc 11067 43273
rc 11063 43274
rc 11058 43275
rc 11056 43276
rc 11052 43277
rc 11047 43278
rc 11041 43279
rc 11036 43280
rc 11033 43281
rc 11030 43282
rc 11027 43283
rc 11025 43284
rc 11022 43285
rc 11019 43286
rc 11016 43287
rc 11014 43288
rc 11011 43289
rc 11009 43290
rc 11006 43291
rc 11004 43292
rc 11001 43293
rc 10999 43294
rc 10997 43295
rc 10994 43296
rc 10992 43297
rc 10989 43298
rc 10987 43299
rc 10984 43300
rc 10982 43301
rc 10980 43302
rc 10977 43303
rc 10974 43304
rc 10971 43305
rc 10969 43306
rc 10966 43307
rc 10964 43308
rc 10961 43309
rc 10959 43310
rc 10956 43311
rc 10954 43312
rc 10952 43313
rc 10949 43314
rc 10946 43315
rc 10943 43316
rc 10940 43317
rc 10938 43318
rc 10935 43319
rc 10933 43320
rc 10930 43321
rc 10927 43322
rc 10924 43323
rc 10922 43324
rc 10916 43325
rc 10910 43326
rc 10905 43327
rc 10900 43328
rc 10895 43329
rc 10891 43330
rc 10886 43331
rc 10884 43332
rc 10878 43333
rc 10873 43334
rc 10866 43335
rc 10858 43336
rc 10856 43337
rc 10849 43338
rc 10843 43339
rc 10838 43340
rc 10836 43341
rc 10832 43342
rc 10826 43343
rc 10821 43344
rc 10818 43345
rc 10815 43346
rc 10813 43347
rc 10808 43348
rc 10801 43349
rc 10795 43350
rc 10792 43351
rc 10789 43352
rc 10786 43353
rc 10783 43354
rc 10781 43355
rc 10778 43356
rc 10775 43357
rc 10773 43358
rc 10770 43359
rc 10768 43360
rc 10765 43361
rc 10763 43362
rc 10760 43363
rc 10758 43364
rc 10752 43365
rc 10746 43366
rc 10742 43367
rc 10736 43368
rc 10731 43369
rc 10728 43370
rc 10725 43371
rc 10723 43372
rc 10718 43373
rc 10711 43374
rc 10705 43375
rc 10702 43376
rc 10699 43377
rc 10696 43378
rc 10693 43379
rc 10691 43380
rc 10688 43381
rc 10685 43382
rc 10683 43383
rc 10680 43384
rc 10678 43385
rc 10675 43386
rc 10673 43387
rc 10670 43388
rc 10668 43389
rc 10662 43390
rc 10656 43391
rc 10652 43392
rc 10646 43393
rc 10641 43394
rc 10638 43395
rc 10635 43396
rc 10633 43397
rc 10628 43398
rc 10621 43399
rc 10615 43400
rc 10612 43401
rc 10609 43402
rc 10606 43403
rc 10603 43404
rc 10601 43405
rc 10598 43406
rc 10595 43407
rc 10593 43408
rc 10590 43409
rc 10588 43410
rc 10585 43411
rc 10583 43412
rc 10580 43413
rc 10578 43414
rc 10572 43415
rc 10566 43416
rc 10560 43417
rc 10555 43418
rc 10548 43419
rc 10545 43420
rc 10543 43421
rc 10538 43422
rc 10530 43423
rc 10524 43424
rc 10520 43425
rc 10518 43426
rc 10511 43427
rc 10505 43428
rc 10500 43429
rc 10498 43430
rc 10492 43431
rc 10487 43432
rc 10484 43433
rc 10481 43434
rc 10479 43435
rc 10472 43436
rc 10466 43437
rc 10461 43438
rc 10458 43439
rc 10455 43440
rc 10453 43441
rc 10447 43442
rc 10442 43443
rc 10439 43444
rc 10436 43445
rc 10434 43446
rc 10428 43447
rc 10422 43448
rc 10415 43449
rc 10409 43450
rc 10406 43451
rc 10403 43452
rc 10401 43453
rc 10393 43454
rc 10387 43455
rc 10381 43456
rc 10378 43457
rc 10375 43458
rc 10373 43459
rc 10367 43460
rc 10361 43461
rc 10354 43462
rc 10351 43463
rc 10349 43464
rc 10343 43465
rc 10337 43466
rc 10330 43467
rc 10324 43468
rc 10321 43469
rc 10318 43470
rc 10316 43471
rc 10310 43472
rc 10304 43473
rc 10297 43474
rc 10291 43475
rc 10288 43476
rc 10285 43477
rc 10283 43478
rc 10275 43479
rc 10269 43480
rc 10263 43481
rc 10256 43482
rc 10253 43483
rc 10251 43484
rc 10247 43485
rc 10241 43486
rc 10236 43487
rc 10228 43488
rc 10225 43489
rc 10223 43490
rc 10217 43491
rc 10211 43492
rc 10207 43493
rc 10201 43494
rc 10196 43495
rc 10188 43496
rc 10185 43497
rc 10183 43498
rc 10177 43499
rc 10171 43500
rc 10167 43501
rc 10161 43502
rc 10156 43503
rc 10148 43504
rc 10145 43505
rc 10143 43506
rc 10137 43507
rc 10131 43508
rc 10127 43509
rc 10121 43510
rc 10116 43511
rc 10108 43512
rc 10102 43513
rc 10100 43514
rc 10094 43515
rc 10088 43516
rc 10084 43517
rc 10078 43518
rc 10073 43519
rc 10065 43520
rc 10062 43521
rc 10060 43522
rc 10054 43523
rc 10048 43524
rc 10044 43525
rc 10038 43526
rc 10033 43527
rc 10025 43528
rc 10022 43529
rc 10020 43530
rc 10014 43531
rc 10008 43532
rc 10004 43533
rc 9998 43534
rc 9993 43535
rc 9985 43536
rc 9977 43537
rc 9975 43538
rc 9968 43539
rc 9962 43540
rc 9957 43541
rc 9951 43542
rc 9949 43543
rc 9943 43544
rc 9940 43545
rc 9937 43546
rc 9935 43547
rc 9929 43548
rc 9926 43549
rc 9923 43550
rc 9921 43551
rc 9915 43552
rc 9906 43553
rc 9896 43554
rc 9894 43555
rc 9888 43556
rc 9885 43557
rc 9882 43558
rc 9880 43559
rc 9874 43560
rc 9871 43561
rc 9868 43562
rc 9866 43563
rc 9860 43564
rc 9857 43565
rc 9854 43566
rc 9852 43567
rc 9837 43568
rc 9830 43569
rc 9822 43570
rc 9820 43571
rc 9815 43572
rc 9806 43573
rc 9799 43574
rc 9794 43575
rc 9792 43576
rc 9790 43577
rc 9787 43578
rc 9784 43579
rc 9781 43580
rc 9779 43581
rc 9776 43582
rc 9773 43583
rc 9770 43584
rc 9768 43585
rc 9765 43586
rc 9762 43587
rc 9759 43588
rc 9757 43589
rc 9754 43590
rc 9751 43591
rc 9748 43592
rc 9746 43593
rc 9743 43594
rc 9741 43595
rc 9738 43596
rc 9736 43597
rc 9733 43598
rc 9731 43599
rc 9729 43600
rc 9726 43601
rc 9724 43602
rc 9721 43603
rc 9719 43604
rc 9716 43605
rc 9714 43606
rc 9712 43607
rc 9709 43608
rc 9706 43609
rc 9703 43610
rc 9701 43611
rc 9698 43612
rc 9696 43613
rc 9693 43614
rc 9691 43615
rc 9688 43616
rc 9686 43617
rc 9684 43618
rc 9681 43619
rc 9678 43620
rc 9675 43621
rc 9672 43622
rc 9670 43623
rc 9667 43624
rc 9665 43625
rc 9662 43626
rc 9659 43627
rc 9656 43628
rc 9654 43629
rc 9651 43630
rc 9649 43631
rc 9646 43632
rc 9643 43633
rc 9641 43634
rc 9638 43635
rc 9636 43636
rc 9633 43637
rc 9631 43638
rc 9628 43639
rc 9626 43640
rc 9624 43641
rc 9621 43642
rc 9618 43643
rc 9615 43644
rc 9612 43645
rc 9610 43646
rc 9607 43647
rc 9604 43648
rc 9602 43649
rc 9599 43650
rc 9597 43651
rc 9594 43652
rc 9592 43653
rc 9589 43654
rc 9587 43655
rc 9584 43656
rc 9581 43657
rc 9578 43658
rc 9575 43659
rc 9572 43660
rc 9570 43661
rc 9567 43662
rc 9564 43663
rc 9562 43664
rc 9559 43665
rc 9556 43666
rc 9553 43667
rc 9550 43668
rc 9548 43669
rc 9545 43670
rc 9542 43671
rc 9540 43672
rc 9537 43673
rc 9535 43674
rc 9532 43675
rc 9530 43676
rc 9527 43677
rc 9525 43678
rc 9522 43679
rc 9520 43680
rc 9517 43681
rc 9514 43682
rc 9511 43683
rc 9508 43684
rc 9505 43685
rc 9503 43686
rc 9500 43687
rc 9497 43688
rc 9495 43689
rc 9492 43690
rc 9489 43691
rc 9486 43692
rc 9483 43693
rc 9481 43694
rc 9478 43695
rc 9475 43696
rc 9473 43697
rc 9470 43698
rc 9468 43699
rc 9465 43700
rc 9463 43701
rc 9460 43702
rc 9458 43703
rc 9455 43704
rc 9453 43705
rc 9450 43706
rc 9447 43707
rc 9444 43708
rc 9441 43709
rc 9438 43710
rc 9436 43711
rc 9433 43712
rc 9430 43713
rc 9428 43714
rc 9425 43715
rc 9422 43716
rc 9419 43717
rc 9416 43718
rc 9414 43719
rc 9411 43720
rc 9408 43721
rc 9406 43722
rc 9403 43723
rc 9401 43724
rc 9398 43725
rc 9396 43726
rc 9393 43727
rc 9391 43728
rc 9388 43729
rc 9386 43730
rc 9383 43731
rc 9380 43732
rc 9377 43733
rc 9374 43734
rc 9372 43735
rc 9369 43736
rc 9366 43737
rc 9364 43738
rc 9361 43739
rc 9359 43740
rc 9356 43741
rc 9354 43742
rc 9351 43743
rc 9349 43744
rc 9346 43745
rc 9343 43746
rc 9340 43747
rc 9338 43748
rc 9335 43749
rc 9332 43750
rc 9329 43751
rc 9327 43752
rc 9324 43753
rc 9321 43754
rc 9318 43755
rc 9316 43756
rc 9313 43757
rc 9310 43758
rc 9307 43759
rc 9304 43760
rc 9301 43761
rc 9299 43762
rc 9296 43763
rc 9294 43764
rc 9291 43765
rc 9288 43766
rc 9285 43767
rc 9282 43768
rc 9279 43769
rc 9277 43770
rc 9274 43771
rc 9272 43772
rc 9269 43773
rc 9266 43774
rc 9263 43775
rc 9260 43776
rc 9257 43777
rc 9255 43778
rc 9252 43779
rc 9250 43780
rc 9247 43781
rc 9244 43782
rc 9241 43783
rc 9238 43784
rc 9235 43785
rc 9233 43786
rc 9230 43787
rc 9228 43788
rc 9225 43789
rc 9222 43790
rc 9219 43791
rc 9216 43792
rc 9213 43793
rc 9211 43794
rc 9208 43795
rc 9206 43796
rc 9203 43797
rc 9200 43798
rc 9197 43799
rc 9194 43800
rc 9191 43801
rc 9189 43802
rc 9186 43803
rc 9184 43804
rc 9181 43805
rc 9178 43806
rc 9175 43807
rc 9172 43808
rc 9169 43809
rc 9167 43810
rc 9164 43811
rc 9162 43812
rc 9159 43813
rc 9156 43814
rc 9154 43815
rc 9151 43816
rc 9148 43817
rc 9145 43818
rc 9143 43819
rc 9140 43820
rc 9137 43821
rc 9134 43822
rc 9132 43823
rc 9129 43824
rc 9126 43825
rc 9123 43826
rc 9121 43827
rc 9118 43828
rc 9115 43829
rc 9112 43830
rc 9110 43831
rc 9107 43832
rc 9104 43833
rc 9101 43834
rc 9099 43835
rc 9096 43836
rc 9093 43837
rc 9090 43838
rc 9088 43839
rc 9085 43840
rc 9082 43841
rc 9079 43842
rc 9077 43843
rc 9074 43844
rc 9072 43845
rc 9069 43846
rc 9066 43847
rc 9064 43848
rc 9061 43849
rc 9058 43850
rc 9056 43851
rc 9053 43852
rc 9050 43853
rc 9047 43854
rc 9045 43855
rc 9042 43856
rc 9039 43857
rc 9036 43858
rc 9034 43859
rc 9031 43860
rc 9028 43861
rc 9025 43862
rc 9023 43863
rc 9020 43864
rc 9017 43865
rc 9014 43866
rc 9012 43867
rc 9009 43868
rc 9006 43869
rc 9003 43870
rc 9001 43871
rc 8998 43872
rc 8995 43873
rc 8992 43874
rc 8990 43875
rc 8987 43876
rc 8985 43877
rc 8982 43878
rc 8980 43879
rc 8977 43880
rc 8975 43881
rc 8973 43882
rc 8970 43883
rc 8968 43884
rc 8965 43885
rc 8963 43886
rc 8960 43887
rc 8958 43888
rc 8956 43889
rc 8953 43890
rc 8950 43891
rc 8947 43892
rc 8945 43893
rc 8942 43894
rc 8940 43895
rc 8937 43896
rc 8935 43897
rc 8932 43898
rc 8930 43899
rc 8928 43900
rc 8925 43901
rc 8922 43902
rc 8919 43903
rc 8916 43904
rc 8914 43905
rc 8911 43906
rc 8909 43907
rc 8906 43908
rc 8903 43909
rc 8900 43910
rc 8898 43911
rc 8895 43912
rc 8893 43913
rc 8890 43914
rc 8888 43915
rc 8885 43916
rc 8883 43917
rc 8881 43918
rc 8878 43919
rc 8875 43920
rc 8872 43921
rc 8869 43922
rc 8867 43923
rc 8864 43924
rc 8862 43925
rc 8859 43926
rc 8856 43927
rc 8853 43928
rc 8850 43929
rc 8848 43930
rc 8845 43931
rc 8843 43932
rc 8840 43933
rc 8837 43934
rc 8834 43935
rc 8832 43936
rc 8829 43937
rc 8827 43938
rc 8824 43939
rc 8822 43940
rc 8819 43941
rc 8817 43942
rc 8815 43943
rc 8812 43944
rc 8809 43945
rc 8806 43946
rc 8803 43947
rc 8801 43948
rc 8798 43949
rc 8796 43950
rc 8793 43951
rc 8790 43952
rc 8787 43953
rc 8784 43954
rc 8782 43955
rc 8779 43956
rc 8777 43957
rc 8774 43958
rc 8771 43959
rc 8768 43960
rc 8765 43961
rc 8763 43962
rc 8760 43963
rc 8758 43964
rc 8755 43965
rc 8752 43966
rc 8749 43967
rc 8747 43968
rc 8744 43969
rc 8742 43970
rc 8739 43971
rc 8737 43972
rc 8734 43973
rc 8732 43974
rc 8730 43975
rc 8727 43976
rc 8724 43977
rc 8721 43978
rc 8718 43979
rc 8716 43980
rc 8713 43981
rc 8711 43982
rc 8708 43983
rc 8705 43984
rc 8702 43985
rc 8699 43986
rc 8697 43987
rc 8694 43988
rc 8692 43989
rc 8689 43990
rc 8686 43991
rc 8683 43992
rc 8680 43993
rc 8678 43994
rc 8675 43995
rc 8673 43996
rc 8670 43997
rc 8667 43998
rc 8664 43999
rc 8661 44000
rc 8659 44001
rc 8656 44002
rc 8654 44003
rc 8651 44004
rc 8648 44005
rc 8645 44006
rc 8643 44007
rc 8640 44008
rc 8638 44009
rc 8635 44010
rc 8633 44011
rc 8630 44012
rc 8628 44013
rc 8626 44014
rc 8623 44015
rc 8620 44016
rc 8617 44017
rc 8614 44018
rc 8612 44019
rc 8609 44020
rc 8607 44021
rc 8604 44022
rc 8601 44023
rc 8598 44024
rc 8595 44025
rc 8593 44026
rc 8590 44027
rc 8588 44028
rc 8585 44029
rc 8582 44030
rc 8579 44031
rc 8576 44032
rc 8574 44033
rc 8571 44034
rc 8569 44035
rc 8566 44036
rc 8563 44037
rc 8560 44038
rc 8557 44039
rc 8555 44040
rc 8552 44041
rc 8550 44042
rc 8547 44043
rc 8544 44044
rc 8541 44045
rc 8538 44046
rc 8536 44047
rc 8533 44048
rc 8531 44049
rc 8528 44050
rc 8525 44051
rc 8522 44052
rc 8520 44053
rc 8517 44054
rc 8514 44055
rc 8511 44056
rc 8508 44057
rc 8506 44058
rc 8503 44059
rc 8500 44060
rc 8498 44061
rc 8495 44062
rc 8493 44063
rc 8490 44064
rc 8488 44065
rc 8485 44066
rc 8482 44067
rc 8479 44068
rc 8476 44069
rc 8474 44070
rc 8471 44071
rc 8468 44072
rc 8466 44073
rc 8463 44074
rc 8461 44075
rc 8458 44076
rc 8456 44077
rc 8453 44078
rc 8450 44079
rc 8447 44080
rc 8444 44081
rc 8442 44082
rc 8439 44083
rc 8436 44084
rc 8434 44085
rc 8431 44086
rc 8429 44087
rc 8426 44088
rc 8424 44089
rc 8421 44090
rc 8418 44091
rc 8415 44092
rc 8412 44093
rc 8410 44094
rc 8407 44095
rc 8404 44096
rc 8402 44097
rc 8399 44098
rc 8397 44099
rc 8394 44100
rc 8392 44101
rc 8389 44102
rc 8386 44103
rc 8383 44104
rc 8380 44105
rc 8378 44106
rc 8375 44107
rc 8372 44108
rc 8370 44109
rc 8367 44110
rc 8365 44111
rc 8362 44112
rc 8360 44113
rc 8357 44114
rc 8354 44115
rc 8351 44116
rc 8348 44117
rc 8346 44118
rc 8343 44119
rc 8340 44120
rc 8338 44121
rc 8335 44122
rc 8333 44123
rc 8330 44124
rc 8328 44125
rc 8325 44126
rc 8322 44127
rc 8319 44128
rc 8316 44129
rc 8314 44130
rc 8311 44131
rc 8308 44132
rc 8306 44133
rc 8303 44134
rc 8301 44135
rc 8298 44136
rc 8296 44137
rc 8293 44138
rc 8291 44139
rc 8288 44140
rc 8285 44141
rc 8282 44142
rc 8279 44143
rc 8276 44144
rc 8274 44145
rc 8271 44146
rc 8269 44147
rc 8266 44148
rc 8263 44149
rc 8260 44150
rc 8257 44151
rc 8254 44152
rc 8252 44153
rc 8249 44154
rc 8247 44155
rc 8244 44156
rc 8241 44157
rc 8238 44158
rc 8235 44159
rc 8232 44160
rc 8230 44161
rc 8227 44162
rc 8225 44163
rc 8222 44164
rc 8219 44165
rc 8216 44166
rc 8213 44167
rc 8210 44168
rc 8208 44169
rc 8205 44170
rc 8203 44171
rc 8200 44172
rc 8197 44173
rc 8194 44174
rc 8191 44175
rc 8188 44176
rc 8186 44177
rc 8183 44178
rc 8181 44179
rc 8178 44180
rc 8175 44181
rc 8172 44182
rc 8169 44183
rc 8166 44184
rc 8164 44185
rc 8161 44186
rc 8159 44187
rc 8156 44188
rc 8153 44189
rc 8150 44190
rc 8147 44191
rc 8144 44192
rc 8142 44193
rc 8139 44194
rc 8137 44195
rc 8134 44196
rc 8131 44197
rc 8129 44198
rc 8126 44199
rc 8123 44200
rc 8120 44201
rc 8118 44202
rc 8115 44203
rc 8112 44204
rc 8109 44205
rc 8107 44206
rc 8104 44207
rc 8101 44208
rc 8098 44209
rc 8096 44210
rc 8093 44211
rc 8090 44212
rc 8087 44213
rc 8085 44214
rc 8082 44215
rc 8079 44216
rc 8076 44217
rc 8074 44218
rc 8071 44219
rc 8068 44220
rc 8065 44221
rc 8063 44222
rc 8060 44223
rc 8057 44224
rc 8054 44225
rc 8052 44226
rc 8049 44227
rc 8046 44228
rc 8041 44229
rc 8038 44230
rc 8034 44231
rc 8030 44232
rc 8027 44233
rc 8024 44234
rc 8021 44235
rc 8018 44236
rc 8015 44237
rc 8012 44238
rc 8008 44239
rc 8005 44240
rc 8002 44241
rc 7999 44242
rc 7996 44243
rc 7993 44244
rc 7990 44245
rc 7987 44246
rc 7984 44247
rc 7980 44248
rc 7975 44249
rc 7969 44250
rc 7964 44251
rc 7960 44252
rc 7955 44253
rc 7949 44254
rc 7944 44255
rc 7941 44256
rc 7938 44257
rc 7935 44258
rc 7933 44259
rc 7930 44260
rc 7927 44261
rc 7924 44262
rc 7922 44263
rc 7919 44264
rc 7917 44265
rc 7914 44266
rc 7912 44267
rc 7909 44268
rc 7907 44269
rc 7905 44270
rc 7902 44271
rc 7900 44272
rc 7897 44273
rc 7895 44274
rc 7892 44275
rc 7890 44276
rc 7888 44277
rc 7885 44278
rc 7882 44279
rc 7879 44280
rc 7877 44281
rc 7874 44282
rc 7872 44283
rc 7869 44284
rc 7867 44285
rc 7864 44286
rc 7862 44287
rc 7860 44288
rc 7857 44289
rc 7854 44290
rc 7851 44291
rc 7848 44292
rc 7846 44293
rc 7843 44294
rc 7841 44295
rc 7838 44296
rc 7835 44297
rc 7832 44298
rc 7830 44299
rc 7824 44300
rc 7818 44301
rc 7813 44302
rc 7808 44303
rc 7803 44304
rc 7800 44305
rc 7798 44306
rc 7795 44307
rc 7793 44308
rc 7790 44309
rc 7788 44310
rc 7786 44311
rc 7783 44312
rc 7780 44313
rc 7777 44314
rc 7774 44315
rc 7772 44316
rc 7769 44317
rc 7766 44318
rc 7764 44319
rc 7761 44320
rc 7759 44321
rc 7756 44322
rc 7754 44323
rc 7751 44324
rc 7749 44325
rc 7745 44326
rc 7739 44327
rc 7734 44328
rc 7731 44329
rc 7728 44330
rc 7726 44331
rc 7721 44332
rc 7714 44333
rc 7708 44334
rc 7705 44335
rc 7702 44336
rc 7699 44337
rc 7696 44338
rc 7694 44339
rc 7691 44340
rc 7688 44341
rc 7686 44342
rc 7683 44343
rc 7681 44344
rc 7678 44345
rc 7676 44346
rc 7673 44347
rc 7671 44348
rc 7665 44349
rc 7659 44350
rc 7655 44351
rc 7649 44352
rc 7644 44353
rc 7641 44354
rc 7638 44355
rc 7636 44356
rc 7631 44357
rc 7624 44358
rc 7618 44359
rc 7615 44360
rc 7612 44361
rc 7609 44362
rc 7606 44363
rc 7604 44364
rc 7601 44365
rc 7598 44366
rc 7596 44367
rc 7593 44368
rc 7591 44369
rc 7588 44370
rc 7586 44371
rc 7583 44372
rc 7581 44373
rc 7575 44374
rc 7569 44375
rc 7565 44376
rc 7559 44377
rc 7554 44378
rc 7551 44379
rc 7548 44380
rc 7546 44381
rc 7541 44382
rc 7534 44383
rc 7528 44384
rc 7525 44385
rc 7522 44386
rc 7519 44387
rc 7516 44388
rc 7514 44389
rc 7511 44390
rc 7508 44391
rc 7506 44392
rc 7503 44393
rc 7501 44394
rc 7498 44395
rc 7496 44396
rc 7493 44397
rc 7491 44398
rc 7485 44399
rc 7479 44400
rc 7473 44401
rc 7468 44402
rc 7465 44403
rc 7457 44404
rc 7455 44405
rc 7452 44406
rc 7449 44407
rc 7447 44408
rc 7444 44409
rc 7442 44410
rc 7439 44411
rc 7437 44412
rc 7434 44413
rc 7432 44414
rc 7427 44415
rc 7424 44416
rc 7421 44417
rc 7419 44418
rc 7414 44419
rc 7411 44420
rc 7408 44421
rc 7406 44422
rc 7401 44423
rc 7398 44424
rc 7395 44425
rc 7393 44426
rc 7390 44427
rc 7387 44428
rc 7384 44429
rc 7381 44430
rc 7378 44431
rc 7376 44432
rc 7373 44433
rc 7371 44434
rc 7368 44435
rc 7365 44436
rc 7362 44437
rc 7359 44438
rc 7356 44439
rc 7354 44440
rc 7351 44441
rc 7349 44442
rc 7346 44443
rc 7343 44444
rc 7340 44445
rc 7337 44446
rc 7334 44447
rc 7332 44448
rc 7329 44449
rc 7327 44450
rc 7324 44451
rc 7321 44452
rc 7318 44453
rc 7315 44454
rc 7312 44455
rc 7310 44456
rc 7307 44457
rc 7305 44458
rc 7302 44459
rc 7299 44460
rc 7296 44461
rc 7293 44462
rc 7290 44463
rc 7288 44464
rc 7285 44465
rc 7283 44466
rc 7280 44467
rc 7277 44468
rc 7274 44469
rc 7271 44470
rc 7268 44471
rc 7266 44472
rc 7263 44473
rc 7261 44474
rc 7258 44475
rc 7255 44476
rc 7252 44477
rc 7249 44478
rc 7246 44479
rc 7244 44480
rc 7241 44481
rc 7239 44482
rc 7236 44483
rc 7233 44484
rc 7231 44485
rc 7228 44486
rc 7225 44487
rc 7222 44488
rc 7220 44489
rc 7217 44490
rc 7214 44491
rc 7211 44492
rc 7209 44493
rc 7206 44494
rc 7203 44495
rc 7200 44496
rc 7198 44497
rc 7195 44498
rc 7192 44499
rc 7189 44500
rc 7187 44501
rc 7184 44502
rc 7181 44503
rc 7178 44504
rc 7176 44505
rc 7173 44506
rc 7170 44507
rc 7167 44508
rc 7165 44509
rc 7162 44510
rc 7159 44511
rc 7156 44512
rc 7154 44513
rc 7151 44514
rc 7149 44515
rc 7146 44516
rc 7143 44517
rc 7141 44518
rc 7138 44519
rc 7135 44520
rc 7133 44521
rc 7130 44522
rc 7127 44523
rc 7124 44524
rc 7122 44525
rc 7119 44526
rc 7116 44527
rc 7113 44528
rc 7111 44529
rc 7108 44530
rc 7105 44531
rc 7102 44532
rc 7100 44533
rc 7097 44534
rc 7094 44535
rc 7091 44536
rc 7089 44537
rc 7086 44538
rc 7083 44539
rc 7080 44540
rc 7078 44541
rc 7075 44542
rc 7072 44543
rc 7069 44544
rc 7067 44545
rc 7064 44546
rc 7062 44547
rc 7059 44548
rc 7057 44549
rc 7054 44550
rc 7052 44551
rc 7050 44552
rc 7047 44553
rc 7045 44554
rc 7042 44555
rc 7040 44556
rc 7037 44557
rc 7035 44558
rc 7033 44559
rc 7030 44560
rc 7027 44561
rc 7024 44562
rc 7022 44563
rc 7019 44564
rc 7017 44565
rc 7014 44566
rc 7012 44567
rc 7009 44568
rc 7007 44569
rc 7005 44570
rc 7002 44571
rc 6999 44572
rc 6996 44573
rc 6993 44574
rc 6991 44575
rc 6988 44576
rc 6986 44577
rc 6983 44578
rc 6980 44579
rc 6977 44580
rc 6975 44581
rc 6972 44582
rc 6970 44583
rc 6967 44584
rc 6965 44585
rc 6962 44586
rc 6960 44587
rc 6958 44588
rc 6955 44589
rc 6952 44590
rc 6949 44591
rc 6946 44592
rc 6944 44593
rc 6941 44594
rc 6939 44595
rc 6936 44596
rc 6933 44597
rc 6930 44598
rc 6927 44599
rc 6925 44600
rc 6922 44601
rc 6920 44602
rc 6917 44603
rc 6914 44604
rc 6911 44605
rc 6909 44606
rc 6906 44607
rc 6904 44608
rc 6901 44609
rc 6899 44610
rc 6896 44611
rc 6894 44612
rc 6892 44613
rc 6889 44614
rc 6886 44615
rc 6883 44616
rc 6880 44617
rc 6878 44618
rc 6875 44619
rc 6873 44620
rc 6870 44621
rc 6867 44622
rc 6864 44623
rc 6861 44624
rc 6859 44625
rc 6856 44626
rc 6854 44627
rc 6851 44628
rc 6848 44629
rc 6845 44630
rc 6842 44631
rc 6840 44632
rc 6837 44633
rc 6835 44634
rc 6832 44635
rc 6829 44636
rc 6826 44637
rc 6824 44638
rc 6821 44639
rc 6819 44640
rc 6816 44641
rc 6814 44642
rc 6811 44643
rc 6809 44644
rc 6807 44645
rc 6804 44646
rc 6801 44647
rc 6798 44648
rc 6795 44649
rc 6793 44650
rc 6790 44651
rc 6788 44652
rc 6785 44653
rc 6782 44654
rc 6779 44655
rc 6776 44656
rc 6774 44657
rc 6771 44658
rc 6769 44659
rc 6766 44660
rc 6763 44661
rc 6760 44662
rc 6757 44663
rc 6755 44664
rc 6752 44665
rc 6750 44666
rc 6747 44667
rc 6744 44668
rc 6741 44669
rc 6738 44670
rc 6736 44671
rc 6733 44672
rc 6731 44673
rc 6728 44674
rc 6725 44675
rc 6722 44676
rc 6720 44677
rc 6717 44678
rc 6715 44679
rc 6712 44680
rc 6710 44681
rc 6707 44682
rc 6705 44683
rc 6703 44684
rc 6700 44685
rc 6697 44686
rc 6694 44687
rc 6691 44688
rc 6689 44689
rc 6686 44690
rc 6684 44691
rc 6681 44692
rc 6678 44693
rc 6675 44694
rc 6672 44695
rc 6670 44696
rc 6667 44697
rc 6665 44698
rc 6662 44699
rc 6659 44700
rc 6656 44701
rc 6653 44702
rc 6651 44703
rc 6648 44704
rc 6646 44705
rc 6643 44706
rc 6640 44707
rc 6637 44708
rc 6634 44709
rc 6632 44710
rc 6629 44711
rc 6627 44712
rc 6624 44713
rc 6621 44714
rc 6618 44715
rc 6615 44716
rc 6613 44717
rc 6610 44718
rc 6608 44719
rc 6605 44720
rc 6602 44721
rc 6599 44722
rc 6597 44723
rc 6594 44724
rc 6591 44725
rc 6588 44726
rc 6585 44727
rc 6583 44728
rc 6580 44729
rc 6577 44730
rc 6575 44731
rc 6572 44732
rc 6570 44733
rc 6567 44734
rc 6565 44735
rc 6562 44736
rc 6559 44737
rc 6556 44738
rc 6553 44739
rc 6551 44740
rc 6548 44741
rc 6545 44742
rc 6543 44743
rc 6540 44744
rc 6538 44745
rc 6535 44746
rc 6533 44747
rc 6530 44748
rc 6527 44749
rc 6524 44750
rc 6521 44751
rc 6519 44752
rc 6516 44753
rc 6513 44754
rc 6511 44755
rc 6508 44756
rc 6506 44757
rc 6503 44758
rc 6501 44759
rc 6498 44760
rc 6495 44761
rc 6492 44762
rc 6489 44763
rc 6487 44764
rc 6484 44765
rc 6481 44766
rc 6479 44767
rc 6476 44768
rc 6474 44769
rc 6471 44770
rc 6469 44771
rc 6466 44772
rc 6463 44773
rc 6460 44774
rc 6457 44775
rc 6455 44776
rc 6452 44777
rc 6449 44778
rc 6447 44779
rc 6444 44780
rc 6442 44781
rc 6439 44782
rc 6437 44783
rc 6434 44784
rc 6431 44785
rc 6428 44786
rc 6425 44787
rc 6423 44788
rc 6420 44789
rc 6417 44790
rc 6415 44791
rc 6412 44792
rc 6410 44793
rc 6407 44794
rc 6405 44795
rc 6402 44796
rc 6399 44797
rc 6396 44798
rc 6393 44799
rc 6391 44800
rc 6388 44801
rc 6385 44802
rc 6383 44803
rc 6380 44804
rc 6378 44805
rc 6375 44806
rc 6373 44807
rc 6370 44808
rc 6368 44809
rc 6365 44810
rc 6362 44811
rc 6359 44812
rc 6356 44813
rc 6353 44814
rc 6351 44815
rc 6348 44816
rc 6346 44817
rc 6343 44818
rc 6340 44819
rc 6337 44820
rc 6334 44821
rc 6331 44822
rc 6329 44823
rc 6326 44824
rc 6324 44825
rc 6321 44826
rc 6318 44827
rc 6315 44828
rc 6312 44829
rc 6309 44830
rc 6307 44831
rc 6304 44832
rc 6302 44833
rc 6299 44834
rc 6296 44835
rc 6293 44836
rc 6290 44837
rc 6287 44838
rc 6285 44839
rc 6282 44840
rc 6280 44841
rc 6277 44842
rc 6274 44843
rc 6271 44844
rc 6268 44845
rc 6265 44846
rc 6263 44847
rc 6260 44848
rc 6258 44849
rc 6255 44850
rc 6252 44851
rc 6249 44852
rc 6246 44853
rc 6243 44854
rc 6241 44855
rc 6238 44856
rc 6236 44857
rc 6233 44858
rc 6230 44859
rc 6227 44860
rc 6224 44861
rc 6221 44862
rc 6219 44863
rc 6216 44864
rc 6214 44865
rc 6211 44866
rc 6208 44867
rc 6206 44868
rc 6203 44869
rc 6200 44870
rc 6197 44871
rc 6195 44872
rc 6192 44873
rc 6189 44874
rc 6186 44875
rc 6184 44876
rc 6181 44877
rc 6178 44878
rc 6175 44879
rc 6173 44880
rc 6170 44881
rc 6167 44882
rc 6164 44883
rc 6162 44884
rc 6159 44885
rc 6156 44886
rc 6153 44887
rc 6151 44888
rc 6148 44889
rc 6145 44890
rc 6142 44891
rc 6140 44892
rc 6137 44893
rc 6134 44894
rc 6131 44895
rc 6129 44896
rc 6126 44897
rc 6124 44898
rc 6122 44899
rc 6119 44900
rc 6116 44901
rc 6113 44902
rc 6110 44903
rc 6106 44904
rc 6101 44905
rc 6095 44906
rc 6090 44907
rc 6087 44908
rc 6085 44909
rc 6082 44910
rc 6080 44911
rc 6077 44912
rc 6075 44913
rc 6073 44914
rc 6068 44915
rc 6062 44916
rc 6059 44917
rc 6057 44918
rc 6054 44919
rc 6052 44920
rc 6049 44921
rc 6047 44922
rc 6045 44923
rc 6040 44924
rc 6037 44925
rc 6034 44926
rc 6032 44927
rc 6027 44928
rc 6025 44929
rc 6022 44930
rc 6019 44931
rc 6016 44932
rc 6014 44933
rc 6011 44934
rc 6008 44935
rc 6005 44936
rc 6003 44937
rc 6000 44938
rc 5998 44939
rc 5995 44940
rc 5993 44941
rc 5990 44942
rc 5988 44943
rc 5986 44944
rc 5983 44945
rc 5981 44946
rc 5978 44947
rc 5976 44948
rc 5973 44949
rc 5971 44950
rc 5969 44951
rc 5966 44952
rc 5963 44953
rc 5960 44954
rc 5958 44955
rc 5955 44956
rc 5953 44957
rc 5950 44958
rc 5948 44959
rc 5945 44960
rc 5943 44961
rc 5941 44962
rc 5938 44963
rc 5935 44964
rc 5932 44965
rc 5929 44966
rc 5927 44967
rc 5924 44968
rc 5922 44969
rc 5919 44970
rc 5916 44971
rc 5913 44972
rc 5911 44973
rc 5905 44974
rc 5902 44975
rc 5899 44976
rc 5889 44977
rc 5878 44978
rc 5854 44979
rc 5827 44980
rc 5825 44981
rc 5806 44982
rc 5803 44983
rc 5799 44984
rc 5796 44985
rc 5794 44986
rc 5770 44987
rc 5738 44988
rc 5701 44989
rc 5661 44990
rc 5658 44991
rc 5654 44992
rc 5651 44993
rc 5648 44994
rc 5645 44995
rc 5642 44996
rc 5639 44997
rc 5635 44998
rc 5632 44999
rc 5629 45000
rc 5626 45001
rc 5623 45002
rc 5620 45003
rc 5617 45004
rc 5614 45005
rc 5611 45006
rc 5608 45007
rc 5605 45008
rc 5602 45009
rc 5600 45010
rc 5597 45011
rc 5594 45012
rc 5592 45013
rc 5589 45014
rc 5586 45015
rc 5583 45016
rc 5581 45017
rc 5578 45018
rc 5575 45019
rc 5572 45020
rc 5570 45021
rc 5567 45022
rc 5564 45023
rc 5561 45024
rc 5559 45025
rc 5556 45026
rc 5553 45027
rc 5550 45028
rc 5548 45029
rc 5545 45030
rc 5542 45031
rc 5539 45032
rc 5537 45033
rc 5534 45034
rc 5531 45035
rc 5528 45036
rc 5526 45037
rc 5523 45038
rc 5521 45039
rc 5518 45040
rc 5516 45041
rc 5513 45042
rc 5511 45043
rc 5509 45044
rc 5506 45045
rc 5504 45046
rc 5501 45047
rc 5499 45048
rc 5496 45049
rc 5494 45050
rc 5492 45051
rc 5489 45052
rc 5486 45053
rc 5483 45054
rc 5481 45055
rc 5478 45056
rc 5476 45057
rc 5473 45058
rc 5471 45059
rc 5468 45060
rc 5466 45061
rc 5464 45062
rc 5461 45063
rc 5458 45064
rc 5455 45065
rc 5452 45066
rc 5450 45067
rc 5447 45068
rc 5445 45069
rc 5442 45070
rc 5439 45071
rc 5436 45072
rc 5434 45073
rc 5431 45074
rc 5429 45075
rc 5426 45076
rc 5424 45077
rc 5421 45078
rc 5419 45079
rc 5417 45080
rc 5414 45081
rc 5411 45082
rc 5408 45083
rc 5405 45084
rc 5403 45085
rc 5400 45086
rc 5398 45087
rc 5395 45088
rc 5392 45089
rc 5389 45090
rc 5386 45091
rc 5384 45092
rc 5381 45093
rc 5379 45094
rc 5376 45095
rc 5373 45096
rc 5370 45097
rc 5368 45098
rc 5365 45099
rc 5363 45100
rc 5360 45101
rc 5358 45102
rc 5355 45103
rc 5353 45104
rc 5351 45105
rc 5348 45106
rc 5345 45107
rc 5342 45108
rc 5339 45109
rc 5337 45110
rc 5334 45111
rc 5332 45112
rc 5329 45113
rc 5326 45114
rc 5323 45115
rc 5320 45116
rc 5318 45117
rc 5315 45118
rc 5313 45119
rc 5310 45120
rc 5307 45121
rc 5304 45122
rc 5301 45123
rc 5299 45124
rc 5296 45125
rc 5294 45126
rc 5291 45127
rc 5288 45128
rc 5285 45129
rc 5283 45130
rc 5280 45131
rc 5278 45132
rc 5275 45133
rc 5273 45134
rc 5270 45135
rc 5268 45136
rc 5266 45137
rc 5263 45138
rc 5260 45139
rc 5257 45140
rc 5254 45141
rc 5252 45142
rc 5249 45143
rc 5247 45144
rc 5244 45145
rc 5241 45146
rc 5238 45147
rc 5235 45148
rc 5233 45149
rc 5230 45150
rc 5228 45151
rc 5225 45152
rc 5222 45153
rc 5219 45154
rc 5216 45155
rc 5214 45156
rc 5211 45157
rc 5209 45158
rc 5206 45159
rc 5203 45160
rc 5200 45161
rc 5197 45162
rc 5195 45163
rc 5192 45164
rc 5190 45165
rc 5187 45166
rc 5184 45167
rc 5181 45168
rc 5179 45169
rc 5176 45170
rc 5174 45171
rc 5171 45172
rc 5169 45173
rc 5166 45174
rc 5164 45175
rc 5162 45176
rc 5159 45177
rc 5156 45178
rc 5153 45179
rc 5150 45180
rc 5148 45181
rc 5145 45182
rc 5143 45183
rc 5140 45184
rc 5137 45185
rc 5134 45186
rc 5131 45187
rc 5129 45188
rc 5126 45189
rc 5124 45190
rc 5121 45191
rc 5118 45192
rc 5115 45193
rc 5112 45194
rc 5110 45195
rc 5107 45196
rc 5105 45197
rc 5102 45198
rc 5099 45199
rc 5096 45200
rc 5093 45201
rc 5091 45202
rc 5088 45203
rc 5086 45204
rc 5083 45205
rc 5080 45206
rc 5077 45207
rc 5074 45208
rc 5072 45209
rc 5069 45210
rc 5067 45211
rc 5064 45212
rc 5061 45213
rc 5058 45214
rc 5056 45215
rc 5053 45216
rc 5050 45217
rc 5047 45218
rc 5044 45219
rc 5042 45220
rc 5039 45221
rc 5036 45222
rc 5034 45223
rc 5031 45224
rc 5029 45225
rc 5026 45226
rc 5024 45227
rc 5021 45228
rc 5018 45229
rc 5015 45230
rc 5012 45231
rc 5010 45232
rc 5007 45233
rc 5004 45234
rc 5002 45235
rc 4999 45236
rc 4997 45237
rc 4994 45238
rc 4992 45239
rc 4989 45240
rc 4986 45241
rc 4983 45242
rc 4980 45243
rc 4978 45244
rc 4975 45245
rc 4972 45246
rc 4970 45247
rc 4967 45248
rc 4965 45249
rc 4962 45250
rc 4960 45251
rc 4957 45252
rc 4954 45253
rc 4951 45254
rc 4948 45255
rc 4946 45256
rc 4943 45257
rc 4940 45258
rc 4938 45259
rc 4935 45260
rc 4933 45261
rc 4930 45262
rc 4928 45263
rc 4925 45264
rc 4922 45265
rc 4919 45266
rc 4916 45267
rc 4914 45268
rc 4911 45269
rc 4908 45270
rc 4906 45271
rc 4903 45272
rc 4901 45273
rc 4898 45274
rc 4896 45275
rc 4893 45276
rc 4890 45277
rc 4887 45278
rc 4884 45279
rc 4882 45280
rc 4879 45281
rc 4876 45282
rc 4874 45283
rc 4871 45284
rc 4869 45285
rc 4866 45286
rc 4864 45287
rc 4861 45288
rc 4858 45289
rc 4855 45290
rc 4852 45291
rc 4850 45292
rc 4847 45293
rc 4844 45294
rc 4842 45295
rc 4839 45296
rc 4837 45297
rc 4834 45298
rc 4832 45299
rc 4829 45300
rc 4827 45301
rc 4824 45302
rc 4822 45303
rc 4819 45304
rc 4816 45305
rc 4814 45306
rc 4811 45307
rc 4808 45308
rc 4806 45309
rc 4803 45310
rc 4800 45311
rc 4797 45312
rc 4795 45313
rc 4792 45314
rc 4789 45315
rc 4786 45316
rc 4784 45317
rc 4781 45318
rc 4778 45319
rc 4775 45320
rc 4773 45321
rc 4770 45322
rc 4767 45323
rc 4764 45324
rc 4762 45325
rc 4759 45326
rc 4756 45327
rc 4753 45328
rc 4751 45329
rc 4748 45330
rc 4745 45331
rc 4742 45332
rc 4740 45333
rc 4737 45334
rc 4735 45335
rc 4732 45336
rc 4730 45337
rc 4727 45338
rc 4725 45339
rc 4723 45340
rc 4720 45341
rc 4718 45342
rc 4715 45343
rc 4713 45344
rc 4710 45345
rc 4708 45346
rc 4706 45347
rc 4703 45348
rc 4700 45349
rc 4697 45350
rc 4695 45351
rc 4692 45352
rc 4690 45353
rc 4687 45354
rc 4685 45355
rc 4682 45356
rc 4680 45357
rc 4678 45358
rc 4675 45359
rc 4672 45360
rc 4669 45361
rc 4666 45362
rc 4664 45363
rc 4661 45364
rc 4659 45365
rc 4656 45366
rc 4653 45367
rc 4650 45368
rc 4648 45369
rc 4645 45370
rc 4643 45371
rc 4640 45372
rc 4638 45373
rc 4635 45374
rc 4633 45375
rc 4631 45376
rc 4628 45377
rc 4625 45378
rc 4622 45379
rc 4619 45380
rc 4617 45381
rc 4614 45382
rc 4612 45383
rc 4609 45384
rc 4606 45385
rc 4603 45386
rc 4600 45387
rc 4598 45388
rc 4595 45389
rc 4593 45390
rc 4590 45391
rc 4587 45392
rc 4584 45393
rc 4582 45394
rc 4579 45395
rc 4577 45396
rc 4574 45397
rc 4572 45398
rc 4569 45399
rc 4567 45400
rc 4565 45401
rc 4562 45402
rc 4559 45403
rc 4556 45404
rc 4553 45405
rc 4551 45406
rc 4548 45407
rc 4546 45408
rc 4543 45409
rc 4540 45410
rc 4537 45411
rc 4534 45412
rc 4532 45413
rc 4529 45414
rc 4527 45415
rc 4524 45416
rc 4521 45417
rc 4518 45418
rc 4515 45419
rc 4513 45420
rc 4510 45421
rc 4508 45422
rc 4505 45423
rc 4502 45424
rc 4499 45425
rc 4497 45426
rc 4494 45427
rc 4492 45428
rc 4489 45429
rc 4487 45430
rc 4484 45431
rc 4482 45432
rc 4480 45433
rc 4477 45434
rc 4474 45435
rc 4471 45436
rc 4468 45437
rc 4466 45438
rc 4463 45439
rc 4461 45440
rc 4458 45441
rc 4455 45442
rc 4452 45443
rc 4449 45444
rc 4447 45445
rc 4444 45446
rc 4442 45447
rc 4439 45448
rc 4436 45449
rc 4433 45450
rc 4430 45451
rc 4428 45452
rc 4425 45453
rc 4423 45454
rc 4420 45455
rc 4417 45456
rc 4414 45457
rc 4411 45458
rc 4409 45459
rc 4406 45460
rc 4404 45461
rc 4401 45462
rc 4398 45463
rc 4395 45464
rc 4393 45465
rc 4390 45466
rc 4388 45467
rc 4385 45468
rc 4383 45469
rc 4380 45470
rc 4378 45471
rc 4376 45472
rc 4373 45473
rc 4370 45474
rc 4367 45475
rc 4364 45476
rc 4362 45477
rc 4359 45478
rc 4357 45479
rc 4354 45480
rc 4351 45481
rc 4348 45482
rc 4345 45483
rc 4343 45484
rc 4340 45485
rc 4338 45486
rc 4335 45487
rc 4332 45488
rc 4329 45489
rc 4326 45490
rc 4324 45491
rc 4321 45492
rc 4319 45493
rc 4316 45494
rc 4313 45495
rc 4310 45496
rc 4307 45497
rc 4305 45498
rc 4302 45499
rc 4300 45500
rc 4297 45501
rc 4294 45502
rc 4291 45503
rc 4288 45504
rc 4286 45505
rc 4283 45506
rc 4281 45507
rc 4278 45508
rc 4275 45509
rc 4272 45510
rc 4270 45511
rc 4267 45512
rc 4264 45513
rc 4261 45514
rc 4258 45515
rc 4256 45516
rc 4253 45517
rc 4250 45518
rc 4248 45519
rc 4245 45520
rc 4243 45521
rc 4240 45522
rc 4238 45523
rc 4235 45524
rc 4232 45525
rc 4229 45526
rc 4226 45527
rc 4224 45528
rc 4221 45529
rc 4218 45530
rc 4216 45531
rc 4213 45532
rc 4211 45533
rc 4208 45534
rc 4206 45535
rc 4203 45536
rc 4200 45537
rc 4197 45538
rc 4194 45539
rc 4192 45540
rc 4189 45541
rc 4186 45542
rc 4184 45543
rc 4181 45544
rc 4179 45545
rc 4176 45546
rc 4174 45547
rc 4171 45548
rc 4168 45549
rc 4165 45550
rc 4162 45551
rc 4160 45552
rc 4157 45553
rc 4154 45554
rc 4152 45555
rc 4149 45556
rc 4147 45557
rc 4144 45558
rc 4142 45559
rc 4139 45560
rc 4136 45561
rc 4133 45562
rc 4130 45563
rc 4128 45564
rc 4125 45565
rc 4122 45566
rc 4120 45567
rc 4117 45568
rc 4115 45569
rc 4112 45570
rc 4110 45571
rc 4107 45572
rc 4104 45573
rc 4101 45574
rc 4098 45575
rc 4096 45576
rc 4093 45577
rc 4090 45578
rc 4088 45579
rc 4085 45580
rc 4083 45581
rc 4080 45582
rc 4078 45583
rc 4075 45584
rc 4072 45585
rc 4069 45586
rc 4066 45587
rc 4064 45588
rc 4061 45589
rc 4058 45590
rc 4056 45591
rc 4053 45592
rc 4051 45593
rc 4048 45594
rc 4046 45595
rc 4043 45596
rc 4041 45597
rc 4038 45598
rc 4035 45599
rc 4032 45600
rc 4029 45601
rc 4026 45602
rc 4024 45603
rc 4021 45604
rc 4019 45605
rc 4016 45606
rc 4013 45607
rc 4010 45608
rc 4007 45609
rc 4004 45610
rc 4002 45611
rc 3999 45612
rc 3997 45613
rc 3994 45614
rc 3991 45615
rc 3988 45616
rc 3985 45617
rc 3982 45618
rc 3980 45619
rc 3977 45620
rc 3975 45621
rc 3972 45622
rc 3969 45623
rc 3966 45624
rc 3963 45625
rc 3960 45626
rc 3958 45627
rc 3955 45628
rc 3953 45629
rc 3950 45630
rc 3947 45631
rc 3944 45632
rc 3941 45633
rc 3938 45634
rc 3936 45635
rc 3933 45636
rc 3931 45637
rc 3928 45638
rc 3925 45639
rc 3922 45640
rc 3919 45641
rc 3916 45642
rc 3914 45643
rc 3911 45644
rc 3909 45645
rc 3906 45646
rc 3903 45647
rc 3900 45648
rc 3897 45649
rc 3894 45650
rc 3892 45651
rc 3889 45652
rc 3887 45653
rc 3884 45654
rc 3881 45655
rc 3879 45656
rc 3876 45657
rc 3873 45658
rc 3870 45659
rc 3868 45660
rc 3865 45661
rc 3862 45662
rc 3859 45663
rc 3857 45664
rc 3854 45665
rc 3851 45666
rc 3848 45667
rc 3846 45668
rc 3843 45669
rc 3840 45670
rc 3837 45671
rc 3835 45672
rc 3832 45673
rc 3829 45674
rc 3826 45675
rc 3824 45676
rc 3821 45677
rc 3818 45678
rc 3815 45679
rc 3813 45680
rc 3810 45681
rc 3807 45682
rc 3804 45683
rc 3802 45684
rc 3799 45685
rc 3797 45686
rc 3795 45687
rc 3789 45688
rc 3784 45689
rc 3781 45690
rc 3778 45691
rc 3775 45692
rc 3772 45693
rc 3767 45694
rc 3761 45695
rc 3756 45696
rc 3753 45697
rc 3750 45698
rc 3748 45699
rc 3745 45700
rc 3742 45701
rc 3739 45702
rc 3737 45703
rc 3734 45704
rc 3731 45705
rc 3728 45706
rc 3726 45707
rc 3723 45708
rc 3720 45709
rc 3717 45710
rc 3715 45711
rc 3712 45712
rc 3709 45713
rc 3706 45714
rc 3704 45715
rc 3701 45716
rc 3698 45717
rc 3695 45718
rc 3693 45719
rc 3690 45720
rc 3687 45721
rc 3684 45722
rc 3682 45723
rc 3679 45724
rc 3677 45725
rc 3674 45726
rc 3672 45727
rc 3669 45728
rc 3667 45729
rc 3665 45730
rc 3662 45731
rc 3660 45732
rc 3657 45733
rc 3655 45734
rc 3652 45735
rc 3650 45736
rc 3648 45737
rc 3645 45738
rc 3642 45739
rc 3639 45740
rc 3637 45741
rc 3634 45742
rc 3632 45743
rc 3629 45744
rc 3627 45745
rc 3624 45746
rc 3622 45747
rc 3620 45748
rc 3617 45749
rc 3614 45750
rc 3611 45751
rc 3608 45752
rc 3606 45753
rc 3603 45754
rc 3601 45755
rc 3598 45756
rc 3595 45757
rc 3592 45758
rc 3590 45759
rc 3587 45760
rc 3585 45761
rc 3582 45762
rc 3580 45763
rc 3577 45764
rc 3575 45765
rc 3573 45766
rc 3570 45767
rc 3567 45768
rc 3564 45769
rc 3561 45770
rc 3559 45771
rc 3556 45772
rc 3554 45773
rc 3551 45774
rc 3548 45775
rc 3545 45776
rc 3542 45777
rc 3540 45778
rc 3537 45779
rc 3535 45780
rc 3532 45781
rc 3529 45782
rc 3526 45783
rc 3524 45784
rc 3521 45785
rc 3519 45786
rc 3516 45787
rc 3514 45788
rc 3511 45789
rc 3509 45790
rc 3507 45791
rc 3504 45792
rc 3501 45793
rc 3498 45794
rc 3495 45795
rc 3493 45796
rc 3490 45797
rc 3488 45798
rc 3485 45799
rc 3482 45800
rc 3479 45801
rc 3476 45802
rc 3474 45803
rc 3471 45804
rc 3469 45805
rc 3466 45806
rc 3463 45807
rc 3460 45808
rc 3457 45809
rc 3455 45810
rc 3452 45811
rc 3450 45812
rc 3447 45813
rc 3444 45814
rc 3441 45815
rc 3439 45816
rc 3436 45817
rc 3434 45818
rc 3431 45819
rc 3429 45820
rc 3426 45821
rc 3424 45822
rc 3422 45823
rc 3419 45824
rc 3416 45825
rc 3413 45826
rc 3410 45827
rc 3408 45828
rc 3405 45829
rc 3403 45830
rc 3400 45831
rc 3397 45832
rc 3394 45833
rc 3391 45834
rc 3389 45835
rc 3386 45836
rc 3384 45837
rc 3381 45838
rc 3378 45839
rc 3375 45840
rc 3372 45841
rc 3370 45842
rc 3367 45843
rc 3365 45844
rc 3362 45845
rc 3359 45846
rc 3356 45847
rc 3353 45848
rc 3351 45849
rc 3348 45850
rc 3346 45851
rc 3343 45852
rc 3340 45853
rc 3337 45854
rc 3335 45855
rc 3332 45856
rc 3330 45857
rc 3327 45858
rc 3325 45859
rc 3322 45860
rc 3320 45861
rc 3318 45862
rc 3315 45863
rc 3312 45864
rc 3309 45865
rc 3306 45866
rc 3304 45867
rc 3301 45868
rc 3299 45869
rc 3296 45870
rc 3293 45871
rc 3290 45872
rc 3287 45873
rc 3285 45874
rc 3282 45875
rc 3280 45876
rc 3277 45877
rc 3274 45878
rc 3271 45879
rc 3268 45880
rc 3266 45881
rc 3263 45882
rc 3261 45883
rc 3258 45884
rc 3255 45885
rc 3252 45886
rc 3249 45887
rc 3247 45888
rc 3244 45889
rc 3242 45890
rc 3239 45891
rc 3236 45892
rc 3233 45893
rc 3230 45894
rc 3228 45895
rc 3225 45896
rc 3223 45897
rc 3220 45898
rc 3217 45899
rc 3214 45900
rc 3212 45901
rc 3209 45902
rc 3206 45903
rc 3203 45904
rc 3200 45905
rc 3198 45906
rc 3195 45907
rc 3192 45908
rc 3190 45909
rc 3187 45910
rc 3185 45911
rc 3182 45912
rc 3180 45913
rc 3177 45914
rc 3174 45915
rc 3171 45916
rc 3168 45917
rc 3166 45918
rc 3163 45919
rc 3160 45920
rc 3158 45921
rc 3155 45922
rc 3153 45923
rc 3150 45924
rc 3148 45925
rc 3145 45926
rc 3142 45927
rc 3139 45928
rc 3136 45929
rc 3134 45930
rc 3131 45931
rc 3128 45932
rc 3126 45933
rc 3123 45934
rc 3121 45935
rc 3118 45936
rc 3116 45937
rc 3113 45938
rc 3110 45939
rc 3107 45940
rc 3104 45941
rc 3102 45942
rc 3099 45943
rc 3096 45944
rc 3094 45945
rc 3091 45946
rc 3089 45947
rc 3086 45948
rc 3084 45949
rc 3081 45950
rc 3078 45951
rc 3075 45952
rc 3072 45953
rc 3070 45954
rc 3067 45955
rc 3064 45956
rc 3062 45957
rc 3059 45958
rc 3057 45959
rc 3054 45960
rc 3052 45961
rc 3049 45962
rc 3046 45963
rc 3043 45964
rc 3040 45965
rc 3038 45966
rc 3035 45967
rc 3032 45968
rc 3030 45969
rc 3027 45970
rc 3025 45971
rc 3022 45972
rc 3020 45973
rc 3017 45974
rc 3014 45975
rc 3011 45976
rc 3008 45977
rc 3006 45978
rc 3003 45979
rc 3000 45980
rc 2998 45981
rc 2995 45982
rc 2993 45983
rc 2990 45984
rc 2988 45985
rc 2985 45986
rc 2983 45987
rc 2978 45988
rc 2976 45989
rc 2971 45990
rc 2965 45991
rc 2960 45992
rc 2955 45993
rc 2950 45994
rc 2945 45995
rc 2941 45996
rc 2936 45997
rc 2931 45998
rc 2926 45999
rc 2922 46000
rc 2917 46001
rc 2912 46002
rc 2907 46003
rc 2903 46004
rc 2898 46005
rc 2893 46006
rc 2888 46007
rc 2884 46008
rc 2879 46009
rc 2874 46010
rc 2869 46011
rc 2865 46012
rc 2860 46013
rc 2855 46014
rc 2850 46015
rc 2846 46016
rc 2841 46017
rc 2836 46018
rc 2831 46019
rc 2826 46020
rc 2821 46021
rc 2816 46022
rc 2811 46023
rc 2806 46024
rc 2800 46025
rc 2794 46026
rc 2789 46027
rc 2784 46028
rc 2779 46029
rc 2774 46030
rc 2768 46031
rc 2762 46032
rc 2756 46033
rc 2753 46034
rc 2750 46035
rc 2747 46036
rc 2745 46037
rc 2740 46038
rc 2735 46039
rc 2731 46040
rc 2726 46041
rc 2720 46042
rc 2714 46043
rc 2708 46044
rc 2705 46045
rc 2702 46046
rc 2699 46047
rc 2696 46048
rc 2694 46049
rc 2691 46050
rc 2689 46051
rc 2686 46052
rc 2683 46053
rc 2680 46054
rc 2678 46055
rc 2673 46056
rc 2668 46057
rc 2664 46058
rc 2659 46059
rc 2653 46060
rc 2647 46061
rc 2641 46062
rc 2638 46063
rc 2635 46064
rc 2632 46065
rc 2629 46066
rc 2627 46067
rc 2624 46068
rc 2622 46069
rc 2619 46070
rc 2616 46071
rc 2613 46072
rc 2610 46073
rc 2608 46074
rc 2605 46075
rc 2603 46076
rc 2600 46077
rc 2597 46078
rc 2594 46079
rc 2592 46080
rc 2587 46081
rc 2582 46082
rc 2578 46083
rc 2573 46084
rc 2567 46085
rc 2561 46086
rc 2555 46087
rc 2552 46088
rc 2549 46089
rc 2546 46090
rc 2543 46091
rc 2541 46092
rc 2538 46093
rc 2536 46094
rc 2533 46095
rc 2530 46096
rc 2527 46097
rc 2524 46098
rc 2522 46099
rc 2519 46100
rc 2517 46101
rc 2514 46102
rc 2511 46103
rc 2508 46104
rc 2505 46105
rc 2503 46106
rc 2500 46107
rc 2498 46108
rc 2495 46109
rc 2492 46110
rc 2489 46111
rc 2487 46112
rc 2482 46113
rc 2477 46114
rc 2473 46115
rc 2468 46116
rc 2462 46117
rc 2456 46118
rc 2450 46119
rc 2447 46120
rc 2444 46121
rc 2441 46122
rc 2438 46123
rc 2436 46124
rc 2433 46125
rc 2431 46126
rc 2428 46127
rc 2425 46128
rc 2422 46129
rc 2419 46130
rc 2417 46131
rc 2414 46132
rc 2412 46133
rc 2409 46134
rc 2406 46135
rc 2403 46136
rc 2400 46137
rc 2398 46138
rc 2395 46139
rc 2393 46140
rc 2390 46141
rc 2387 46142
rc 2384 46143
rc 2381 46144
rc 2379 46145
rc 2376 46146
rc 2374 46147
rc 2371 46148
rc 2368 46149
rc 2365 46150
rc 2363 46151
rc 2358 46152
rc 2353 46153
rc 2349 46154
rc 2344 46155
rc 2338 46156
rc 2332 46157
rc 2326 46158
rc 2321 46159
rc 2316 46160
rc 2309 46161
rc 2306 46162
rc 2304 46163
rc 2299 46164
rc 2293 46165
rc 2288 46166
rc 2283 46167
rc 2276 46168
rc 2273 46169
rc 2271 46170
rc 2266 46171
rc 2260 46172
rc 2255 46173
rc 2250 46174
rc 2243 46175
rc 2240 46176
rc 2238 46177
rc 2233 46178
rc 2227 46179
rc 2222 46180
rc 2217 46181
rc 2210 46182
rc 2207 46183
rc 2205 46184
rc 2200 46185
rc 2194 46186
rc 2189 46187
rc 2184 46188
rc 2177 46189
rc 2174 46190
rc 2172 46191
rc 2167 46192
rc 2161 46193
rc 2156 46194
rc 2149 46195
rc 2142 46196
rc 2140 46197
rc 2134 46198
rc 2131 46199
rc 2124 46200
rc 2121 46201
rc 2119 46202
rc 2114 46203
rc 2107 46204
rc 2101 46205
rc 2098 46206
rc 2096 46207
rc 2090 46208
rc 2084 46209
rc 2078 46210
rc 2075 46211
rc 2068 46212
rc 2065 46213
rc 2063 46214
rc 2058 46215
rc 2051 46216
rc 2045 46217
rc 2042 46218
rc 2040 46219
rc 2034 46220
rc 2028 46221
rc 2022 46222
rc 2019 46223
rc 2012 46224
rc 2009 46225
rc 2007 46226
rc 2002 46227
rc 1995 46228
rc 1989 46229
rc 1986 46230
rc 1984 46231
rc 1978 46232
rc 1972 46233
rc 1966 46234
rc 1963 46235
rc 1956 46236
rc 1953 46237
rc 1951 46238
rc 1946 46239
rc 1939 46240
rc 1933 46241
rc 1930 46242
rc 1928 46243
rc 1922 46244
rc 1916 46245
rc 1910 46246
rc 1907 46247
rc 1900 46248
rc 1897 46249
rc 1895 46250
rc 1890 46251
rc 1883 46252
rc 1877 46253
rc 1874 46254
rc 1872 46255
rc 1866 46256
rc 1860 46257
rc 1854 46258
rc 1851 46259
rc 1844 46260
rc 1841 46261
rc 1839 46262
rc 1834 46263
rc 1827 46264
rc 1821 46265
rc 1818 46266
rc 1816 46267
rc 1810 46268
rc 1804 46269
rc 1798 46270
rc 1795 46271
rc 1788 46272
rc 1780 46273
rc 1778 46274
rc 1773 46275
rc 1766 46276
rc 1760 46277
rc 1757 46278
rc 1755 46279
rc 1748 46280
rc 1742 46281
rc 1739 46282
rc 1737 46283
rc 1733 46284
rc 1727 46285
rc 1722 46286
rc 1714 46287
rc 1711 46288
rc 1709 46289
rc 1703 46290
rc 1697 46291
rc 1693 46292
rc 1687 46293
rc 1682 46294
rc 1674 46295
rc 1671 46296
rc 1669 46297
rc 1663 46298
rc 1657 46299
rc 1653 46300
rc 1647 46301
rc 1642 46302
rc 1634 46303
rc 1631 46304
rc 1629 46305
rc 1623 46306
rc 1617 46307
rc 1613 46308
rc 1607 46309
rc 1602 46310
rc 1594 46311
rc 1591 46312
rc 1589 46313
rc 1583 46314
rc 1577 46315
rc 1573 46316
rc 1567 46317
rc 1562 46318
rc 1554 46319
rc 1551 46320
rc 1549 46321
rc 1543 46322
rc 1537 46323
rc 1533 46324
rc 1527 46325
rc 1522 46326
rc 1514 46327
rc 1511 46328
rc 1509 46329
rc 1503 46330
rc 1497 46331
rc 1493 46332
rc 1487 46333
rc 1482 46334
rc 1474 46335
rc 1471 46336
rc 1469 46337
rc 1463 46338
rc 1457 46339
rc 1452 46340
rc 1449 46341
rc 1447 46342
rc 1442 46343
rc 1439 46344
rc 1436 46345
rc 1434 46346
rc 1428 46347
rc 1425 46348
rc 1422 46349
rc 1420 46350
rc 1414 46351
rc 1411 46352
rc 1408 46353
rc 1406 46354
rc 1400 46355
rc 1397 46356
rc 1394 46357
rc 1392 46358
rc 1386 46359
rc 1383 46360
rc 1380 46361
rc 1378 46362
rc 1372 46363
rc 1369 46364
rc 1366 46365
rc 1364 46366
rc 1351 46367
rc 1344 46368
rc 1341 46369
rc 1339 46370
rc 1334 46371
rc 1329 46372
rc 1327 46373
rc 1322 46374
rc 1319 46375
rc 1316 46376
rc 1312 46377
rc 1309 46378
rc 1306 46379
rc 1303 46380
rc 1300 46381
rc 1298 46382
rc 1294 46383
rc 1290 46384
rc 1284 46385
rc 1275 46386
rc 1265 46387
rc 1263 46388
rc 1260 46389
rc 1257 46390
rc 1228 46391
rc 1221 46392
rc 1216 46393
rc 1212 46394
rc 1208 46395
rc 1205 46396
rc 1203 46397
rc 1199 46398
rc 1196 46399"
def root : CompactPA.Key := [true, true, false, true, false, false, true, true, false, false, true, false, false, true]
end CompactHints


namespace Replay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
s 1
s 2
s 3
= 4 0
v n0
v n1
* 2 7
+ 8 1
* 9 9
= 6 10
imp 5 11
+ 1 6
= 13 4
bot
imp 14 15
all 16
imp 17 15
s 7
+ 19 6
= 20 4
imp 21 15
all 22
imp 23 15
* 4 6
+ 25 7
v n2
* 2 27
+ 28 1
* 29 29
= 26 30
imp 31 15
all 32
imp 33 15
imp 34 15
imp 24 35
imp 36 15
imp 18 37
imp 38 15
imp 12 39
imp 40 15
= 6 1
imp 41 42
all 43
all 44
= 13 30
imp 46 15
all 47
imp 48 15
= 13 10
imp 49 50
+ 30 6
= 52 1
imp 53 15
all 54
imp 55 15
= 6 0
imp 56 57
imp 58 15
imp 51 59
imp 60 15
s 4
s 62
s 63
s 64
* 65 6
= 66 7
imp 67 15
all 68
imp 69 15
imp 61 70
all 71
all 72
imp 73 15
imp 45 74
imp 75 15"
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
= 221 5
imp 222 89
all 223
imp 224 89
imp 225 202
all 226
= 7 17
imp 228 89
all 229
imp 230 89
imp 205 231
all 232
all 233
s 132
+ 235 1
v n5
s 237
= 236 238
imp 239 89
all 240
imp 241 89
* 235 5
+ 243 117
= 244 237
* 235 1
+ 246 17
= 247 237
imp 248 209
imp 245 249
imp 242 250
all 251
all 252
all 253
all 254
all 255
all 256
s 117
+ 258 1
= 259 237
imp 260 89
all 261
imp 262 89
* 132 117
+ 264 17
= 265 237
imp 266 89
imp 263 267
imp 268 89
= 7 237
imp 270 89
all 271
imp 272 89
* 132 5
+ 274 1
= 275 237
imp 276 89
imp 273 277
imp 278 89
= 117 5
= 17 1
imp 281 89
imp 280 282
imp 283 89
imp 279 284
imp 269 285
all 286
all 287
all 288
all 289
all 290
all 291
= 17 0
= 5 117
imp 293 294
= 221 117
imp 296 89
all 297
imp 298 89
= 174 117
imp 300 89
all 301
imp 302 89
* 117 1
+ 304 17
= 305 132
imp 306 89
all 307
imp 308 89
imp 309 89
imp 303 310
imp 311 89
imp 299 312
imp 313 89
imp 295 314
imp 315 89
= 1 117
imp 293 317
= 7 117
imp 319 89
all 320
imp 321 89
+ 304 5
= 323 132
imp 324 89
all 325
imp 326 89
imp 327 89
imp 322 328
imp 329 89
imp 299 330
imp 331 89
imp 318 332
imp 333 89
imp 334 109
imp 316 335
all 336
all 337
all 338
all 339
+ 1 1
= 5 341
imp 342 89
all 343
imp 344 89
s 51
* 346 1
= 347 5
imp 348 89
all 349
imp 350 89
imp 345 351
imp 351 345
imp 353 89
imp 352 354
imp 355 89
all 356
imp 178 113
all 358
all 359
= 221 6
imp 361 89
all 362
imp 363 89
all 364
= 346 0
= 1 5
imp 366 367
= 221 346
imp 369 89
all 370
imp 371 89
= 7 346
imp 373 89
all 374
imp 375 89
+ 347 5
= 377 17
imp 378 89
all 379
imp 380 89
imp 381 89
imp 376 382
imp 383 89
imp 372 384
imp 385 89
imp 368 386
imp 387 89
= 1 51
imp 197 389
imp 388 390
all 391
all 392
= 8 0
imp 394 89
all 395
imp 396 89
imp 397 196
all 398
= 304 17
imp 400 89
all 401
imp 402 89
= 304 18
imp 404 89
all 405
imp 406 89
= 304 5
imp 408 89
all 409
imp 410 89
imp 407 411
imp 403 412
all 413
all 414
all 415
imp 407 403
imp 411 417
all 418
all 419
all 420
+ 17 153
+ 0 304
= 422 423
imp 424 89
all 425
imp 426 89
imp 427 89
all 428
imp 429 89
= 70 5
imp 431 89
all 432
imp 433 89
imp 430 434
all 435
all 436
+ 117 274
* 132 1
+ 17 439
= 438 440
imp 441 89
all 442
imp 443 89
imp 444 89
all 445
imp 446 89
+ 17 274
+ 117 439
= 448 449
imp 450 89
all 451
imp 452 89
imp 453 89
all 454
imp 455 89
imp 447 456
all 457
all 458
all 459
= 7 258
imp 461 89
all 462
imp 463 89
* 258 1
+ 465 5
= 466 17
imp 467 89
all 468
imp 469 89
imp 470 89
imp 464 471
imp 472 89
imp 473 89
all 474
imp 475 89
all 476
all 477
+ 69 1
= 479 117
imp 480 89
imp 322 481
imp 482 89
imp 483 89
all 484
imp 485 89
imp 486 89
all 487
imp 488 89
imp 225 489
all 490
all 491
= 5 0
imp 293 493
= 7 132
imp 495 89
all 496
imp 497 89
* 117 17
+ 499 1
= 500 132
imp 501 89
imp 498 502
imp 503 89
imp 504 89
all 505
imp 506 89
imp 299 507
imp 508 89
imp 494 509
imp 510 89
imp 483 511
all 512
all 513
all 514
all 515
imp 493 196
= 221 17
imp 518 89
all 519
imp 520 89
imp 521 486
imp 522 89
imp 517 523
imp 524 89
imp 525 89
all 526
imp 527 89
all 528
all 529
imp 334 483
imp 511 531
imp 299 532
all 533
all 534
all 535
all 536
imp 334 480
imp 511 538
all 539
all 540
all 541
all 542
= 1 17
imp 493 544
+ 70 5
= 546 117
imp 547 89
all 548
imp 549 89
imp 550 89
imp 231 551
imp 552 89
imp 521 553
imp 554 89
imp 545 555
imp 556 89
+ 132 304
= 422 558
imp 559 89
all 560
imp 561 89
imp 562 89
all 563
imp 564 89
imp 557 565
all 566
all 567
all 568
imp 483 334
all 570
all 571
all 572
all 573
imp 557 89
all 575
imp 576 89
all 577
all 578
= 25 69
imp 580 89
all 581
imp 582 89
imp 225 583
all 584
all 585
imp 197 113
imp 434 587
all 588
all 589
+ 17 132
* 237 5
+ 591 592
+ 17 117
* 237 1
+ 594 595
= 593 596
imp 597 89
all 598
imp 599 89
imp 600 89
all 601
imp 602 89
+ 132 592
+ 117 595
= 604 605
imp 606 89
all 607
imp 608 89
imp 609 89
all 610
imp 611 89
imp 603 612
all 613
all 614
all 615
all 616
imp 612 603
all 618
all 619
all 620
all 621
imp 434 430
all 623
all 624
+ 117 17
+ 626 439
= 438 627
imp 628 89
all 629
imp 630 89
imp 631 89
all 632
imp 633 89
imp 634 411
imp 411 634
imp 636 89
imp 635 637
imp 638 89
all 639
all 640
all 641
+ 594 1
= 643 5
imp 644 89
all 645
imp 646 89
imp 191 647
imp 447 648
all 649
all 650
all 651
+ 5 117
= 174 653
imp 654 89
all 655
imp 656 89
imp 657 113
imp 447 658
all 659
all 660
all 661
imp 322 109
imp 303 663
imp 447 664
all 665
all 666
all 667
+ 117 592
+ 17 595
= 669 670
imp 671 89
all 672
imp 673 89
imp 674 89
all 675
imp 676 89
= 604 670
imp 678 89
all 679
imp 680 89
imp 681 89
all 682
imp 683 89
imp 677 684
imp 612 685
all 686
all 687
all 688
all 689
+ 17 304
= 422 691
imp 692 89
all 693
imp 694 89
imp 695 89
all 696
imp 697 89
all 698
all 699
* 0 5
+ 117 701
+ 17 48
= 702 703
imp 704 89
all 705
imp 706 89
imp 707 89
all 708
imp 709 89
imp 710 109
imp 109 710
imp 712 89
imp 711 713
imp 714 89
all 715
all 716
= 132 0
imp 718 294
= 221 237
imp 720 89
all 721
imp 722 89
= 174 237
imp 724 89
all 725
imp 726 89
+ 595 17
= 728 132
imp 729 89
all 730
imp 731 89
imp 732 89
imp 727 733
imp 734 89
imp 723 735
imp 736 89
imp 719 737
imp 738 89
imp 718 544
+ 595 5
= 741 117
imp 742 89
all 743
imp 744 89
imp 745 89
imp 273 746
imp 747 89
imp 723 748
imp 749 89
imp 740 750
imp 751 89
v n6
* 753 5
+ 237 754
* 753 1
+ 132 756
= 755 757
imp 758 89
all 759
imp 760 89
imp 761 89
all 762
imp 763 89
imp 764 109
imp 109 764
imp 766 89
imp 765 767
imp 768 89
imp 752 769
imp 739 770
all 771
all 772
all 773
all 774
all 775
= 546 0
imp 777 89
all 778
imp 779 89
imp 780 89
imp 231 781
imp 782 89
imp 521 783
imp 784 89
imp 517 785
imp 786 89
imp 787 196
all 788
all 789
= 70 117
imp 791 89
all 792
imp 793 89
imp 196 794
imp 794 196
imp 796 89
imp 795 797
imp 798 89
imp 557 799
all 800
all 801
all 802
+ 132 69
+ 117 70
= 804 805
imp 806 89
all 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 493 317
= 546 132
imp 814 89
all 815
imp 816 89
imp 817 89
imp 231 818
imp 819 89
imp 521 820
imp 821 89
imp 813 822
imp 823 89
imp 824 544
all 825
imp 191 826
imp 812 827
all 828
all 829
all 830
imp 388 196
all 832
imp 345 833
imp 833 345
imp 835 89
imp 834 836
imp 837 89
all 838
imp 345 89
imp 388 389
all 841
imp 840 842
imp 842 840
imp 844 89
imp 843 845
imp 846 89
all 847
+ 151 592
+ 499 595
= 849 850
imp 851 89
all 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 612 857
all 858
all 859
all 860
all 861
* 17 132
+ 863 592
* 17 117
+ 865 595
= 864 866
imp 867 89
all 868
imp 869 89
imp 870 89
all 871
imp 872 89
imp 612 873
all 874
all 875
all 876
all 877
+ 117 754
+ 17 756
= 879 880
imp 881 89
all 882
imp 883 89
imp 884 89
all 885
imp 886 89
* 237 117
+ 888 754
+ 151 756
= 889 890
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
imp 887 897
imp 764 898
all 899
all 900
all 901
all 902
all 903
imp 366 544
= 377 117
imp 906 89
all 907
imp 908 89
imp 909 89
imp 376 910
imp 911 89
imp 372 912
imp 913 89
imp 905 914
imp 915 89
imp 916 389
all 917
= 1 69
imp 366 919
= 377 499
imp 921 89
all 922
imp 923 89
imp 924 89
imp 376 925
imp 926 89
imp 372 927
imp 928 89
imp 920 929
imp 930 89
imp 931 389
all 932
imp 842 933
imp 918 934
all 935
all 936
= 69 341
imp 938 89
all 939
imp 940 89
= 17 341
imp 942 89
all 943
imp 944 89
imp 945 89
imp 946 345
imp 941 947
imp 947 941
imp 949 89
imp 948 950
imp 951 89
all 952
all 953
= 51 341
imp 955 89
all 956
imp 957 89
imp 958 89
* 346 5
+ 117 960
+ 17 347
= 961 962
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 945 345
imp 345 945
imp 971 89
imp 970 972
imp 973 89
imp 969 974
imp 974 969
imp 976 89
imp 975 977
imp 978 89
all 979
all 980
+ 138 592
+ 626 595
= 982 983
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 990 612
all 991
all 992
all 993
all 994
imp 612 990
all 996
all 997
all 998
all 999
= 18 341
imp 1001 89
all 1002
imp 1003 89
imp 1004 974
imp 974 1004
imp 1006 89
imp 1005 1007
imp 1008 89
all 1009
all 1010
+ 5 51
= 1012 341
imp 1013 89
all 1014
imp 1015 89
imp 1016 840
imp 840 1016
imp 1018 89
imp 1017 1019
imp 1020 89
all 1021
* 5 1012
= 1023 341
imp 1024 89
all 1025
imp 1026 89
all 1027
= 347 1023
imp 1029 89
all 1030
imp 1031 89
all 1032
+ 960 51
* 1034 1034
s 346
s 1036
s 1037
s 1038
s 1039
s 1040
* 1041 1
+ 1042 51
= 1035 1043
imp 1044 89
all 1045
imp 1046 89
all 1047
= 1037 0
= 1 1035
imp 1049 1050
= 221 1037
imp 1052 89
all 1053
imp 1054 89
= 7 1037
imp 1056 89
all 1057
imp 1058 89
* 1037 1
+ 1060 5
* 346 17
+ 1062 51
* 1063 1063
= 1061 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1059 1069
imp 1070 89
imp 1055 1071
imp 1072 89
imp 1051 1073
imp 1074 89
imp 1075 389
all 1076
all 1077
= 221 1064
imp 1079 89
all 1080
imp 1081 89
= 221 1035
imp 1082 1083
+ 1064 1
= 1085 51
imp 1086 89
all 1087
imp 1088 89
imp 1089 196
imp 1090 89
imp 1084 1091
imp 1092 89
= 1042 5
imp 1094 89
all 1095
imp 1096 89
imp 1093 1097
all 1098
all 1099
hyp
mp 1078 1101 1101
mp 1100 1102 1101
intro 1103
intro 1104
= 1064 1043
imp 1106 89
all 1107
spec 1047 5 1101
= 1042 17
imp 1110 89
all 1111
imp 1112 89
spec 1111 1 1101
+ 51 1042
+ 51 5
= 1115 1116
* 1041 5
+ 1 1118
= 1119 42
= 1118 17
imp 1120 1121
* 1041 17
+ 1 1123
= 1124 13
= 1123 5
imp 1125 1126
all 1127
spec 46 1042 1101
spec 1128 5 1129
spec 1122 51 1130
+ 51 1118
= 1132 1
+ 51 17
= 1 1134
* 346 117
+ 1136 51
* 1137 1137
= 221 1138
imp 1139 89
all 1140
imp 1141 89
= 1116 1064
imp 1142 1143
+ 1138 1
= 1145 51
imp 1146 89
all 1147
imp 1148 89
imp 1149 493
imp 1150 89
imp 1144 1151
mp 1144 1101 1101
intro 1153
intro 1154
mp 1152 1101 1155
intro 1156
dne 1157
= 1115 1064
spec 1140 1042 1101
= 1 1138
refl 1064
law 1162
subst 1161 1064 1043 1101 1163
+ 1 341
+ 1 1165
+ 1 1166
+ 1 1167
+ 1 1168
+ 1 1169
+ 51 1170
+ 1118 51
= 1 1172
= 1172 1
+ 1170 51
+ 5 5
+ 5 1176
+ 5 1177
+ 5 1178
+ 5 1179
+ 5 1180
+ 5 1181
+ 1182 51
= 1183 1
+ 51 1169
+ 1 1185
+ 5 221
+ 51 8
= 1187 1188
spec 34 1 1101
spec 33 51 1190
spec 1189 1169 1191
+ 1169 51
+ 1 1193
+ 1181 51
+ 5 1195
= 1196 8
= 1195 1
+ 51 1168
+ 1 1199
spec 1189 1168 1191
+ 1168 51
+ 1 1202
+ 1180 51
+ 5 1204
= 1205 8
= 1204 1
+ 51 1167
+ 1 1208
spec 1189 1167 1191
+ 1167 51
+ 1 1211
+ 1179 51
+ 5 1213
= 1214 8
= 1213 1
+ 51 1166
+ 1 1217
spec 1189 1166 1191
+ 1166 51
+ 1 1220
+ 1178 51
+ 5 1222
= 1223 8
= 1222 1
+ 51 1165
+ 1 1226
spec 1189 1165 1191
+ 1165 51
+ 1 1229
+ 1177 51
+ 5 1231
= 1232 8
= 1231 1
+ 51 341
+ 1 1235
spec 1189 341 1191
+ 341 51
+ 1 1238
+ 1176 51
+ 5 1240
= 1241 8
= 1240 1
+ 1 221
spec 1189 1 1191
+ 1 51
+ 1 1246
+ 5 1012
= 1248 8
spec 15 1 1101
spec 14 51 1250
refl 1247
law 1252
subst 1249 1246 221 1251 1253
+ 1176 1
+ 5 8
= 1255 1256
spec 23 1 1101
spec 22 1 1258
spec 1257 51 1259
subst 1243 1247 1244 1254 1260
subst 1243 1244 1235 1245 1261
refl 1239
law 1263
subst 1242 1238 1235 1262 1264
+ 1177 1
+ 5 1255
= 1266 1267
spec 22 341 1258
spec 1268 51 1269
subst 1234 1239 1236 1265 1270
subst 1234 1236 1226 1237 1271
refl 1230
law 1273
subst 1233 1229 1226 1272 1274
+ 1178 1
+ 5 1266
= 1276 1277
spec 22 1165 1258
spec 1278 51 1279
subst 1225 1230 1227 1275 1280
subst 1225 1227 1217 1228 1281
refl 1221
law 1283
subst 1224 1220 1217 1282 1284
+ 1179 1
+ 5 1276
= 1286 1287
spec 22 1166 1258
spec 1288 51 1289
subst 1216 1221 1218 1285 1290
subst 1216 1218 1208 1219 1291
refl 1212
law 1293
subst 1215 1211 1208 1292 1294
+ 1180 1
+ 5 1286
= 1296 1297
spec 22 1167 1258
spec 1298 51 1299
subst 1207 1212 1209 1295 1300
subst 1207 1209 1199 1210 1301
refl 1203
law 1303
subst 1206 1202 1199 1302 1304
+ 1181 1
+ 5 1296
= 1306 1307
spec 22 1168 1258
spec 1308 51 1309
subst 1198 1203 1200 1305 1310
subst 1198 1200 1185 1201 1311
refl 1194
law 1313
subst 1197 1193 1185 1312 1314
+ 1182 1
+ 5 1306
= 1316 1317
spec 22 1169 1258
spec 1318 51 1319
subst 1184 1194 1186 1315 1320
subst 1184 1186 1171 1192 1321
= 1172 1246
= 1118 1
+ 51 51
+ 51 1325
+ 51 1326
+ 51 1327
+ 51 1328
+ 51 1329
+ 51 1330
* 1331 1
* 1331 5
= 1333 1
* 1330 1
+ 55 1335
* 51 5
* 1330 5
+ 1337 1338
= 1339 1
+ 1 1335
+ 5 1338
= 1342 8
= 1338 1
* 1329 1
+ 55 1345
* 1329 5
+ 1337 1347
= 1348 1
+ 1 1345
+ 5 1347
= 1351 8
= 1347 1
* 1328 1
+ 55 1354
* 1328 5
+ 1337 1356
= 1357 1
+ 1 1354
+ 5 1356
= 1360 8
= 1356 1
* 1327 1
+ 55 1363
* 1327 5
+ 1337 1365
= 1366 1
+ 1 1363
+ 5 1365
= 1369 8
= 1365 1
* 1326 1
+ 55 1372
* 1326 5
+ 1337 1374
= 1375 1
+ 1 1372
+ 5 1374
= 1378 8
= 1374 1
* 1325 1
+ 55 1381
* 1325 5
+ 1337 1383
= 1384 1
+ 1 1381
+ 5 1383
= 1387 8
= 1383 1
+ 55 55
+ 1337 1337
= 1391 1
+ 1 55
+ 5 1337
= 1394 8
spec 56 1 1101
refl 1393
law 1397
subst 1395 55 1 1396 1398
+ 1 1337
= 1391 1400
refl 1390
law 1402
subst 1401 55 1 1396 1403
subst 1392 1393 341 1399 1404
= 1381 1390
* 1116 1
+ 55 59
= 1407 1408
all 1409
spec 80 51 1101
spec 1410 51 1411
spec 1406 1 1412
subst 1389 1390 341 1405 1413
refl 1386
law 1415
subst 1388 1381 341 1414 1416
+ 1 1383
= 1384 1418
refl 1382
law 1420
subst 1419 55 1 1396 1421
subst 1385 1386 1165 1417 1422
= 1372 1382
spec 1410 1325 1411
spec 1424 1 1425
subst 1380 1382 1165 1423 1426
refl 1377
law 1428
subst 1379 1372 1165 1427 1429
+ 1 1374
= 1375 1431
refl 1373
law 1433
subst 1432 55 1 1396 1434
subst 1376 1377 1166 1430 1435
= 1363 1373
spec 1410 1326 1411
spec 1437 1 1438
subst 1371 1373 1166 1436 1439
refl 1368
law 1441
subst 1370 1363 1166 1440 1442
+ 1 1365
= 1366 1444
refl 1364
law 1446
subst 1445 55 1 1396 1447
subst 1367 1368 1167 1443 1448
= 1354 1364
spec 1410 1327 1411
spec 1450 1 1451
subst 1362 1364 1167 1449 1452
refl 1359
law 1454
subst 1361 1354 1167 1453 1455
+ 1 1356
= 1357 1457
refl 1355
law 1459
subst 1458 55 1 1396 1460
subst 1358 1359 1168 1456 1461
= 1345 1355
spec 1410 1328 1411
spec 1463 1 1464
subst 1353 1355 1168 1462 1465
refl 1350
law 1467
subst 1352 1345 1168 1466 1468
+ 1 1347
= 1348 1470
refl 1346
law 1472
subst 1471 55 1 1396 1473
subst 1349 1350 1169 1469 1474
= 1335 1346
spec 1410 1329 1411
spec 1476 1 1477
subst 1344 1346 1169 1475 1478
refl 1341
law 1480
subst 1343 1335 1169 1479 1481
+ 1 1338
= 1339 1483
refl 1336
law 1485
subst 1484 55 1 1396 1486
subst 1340 1341 1170 1482 1487
= 1332 1336
spec 1410 1330 1411
spec 1489 1 1490
subst 1334 1336 1170 1488 1491
= 1118 64
= 1041 1
+ 1330 51
= 1495 1
+ 1329 51
+ 51 1497
= 1498 221
= 1497 1
+ 1328 51
+ 51 1501
= 1502 221
= 1501 1
+ 1327 51
+ 51 1505
= 1506 221
= 1505 1
+ 1326 51
+ 51 1509
= 1510 221
= 1509 1
+ 1325 51
+ 51 1513
= 1514 221
+ 1325 1
+ 51 221
= 1516 1517
+ 1116 1
= 1519 1188
all 1520
spec 23 51 1101
spec 1521 51 1522
spec 1518 51 1523
refl 1514
law 1525
subst 1515 1513 1326 1524 1526
+ 1326 1
+ 51 1516
= 1528 1529
spec 1521 1325 1522
spec 1530 51 1531
subst 1512 1514 1327 1527 1532
refl 1510
law 1534
subst 1511 1509 1327 1533 1535
+ 1327 1
+ 51 1528
= 1537 1538
spec 1521 1326 1522
spec 1539 51 1540
subst 1508 1510 1328 1536 1541
refl 1506
law 1543
subst 1507 1505 1328 1542 1544
+ 1328 1
+ 51 1537
= 1546 1547
spec 1521 1327 1522
spec 1548 51 1549
subst 1504 1506 1329 1545 1550
refl 1502
law 1552
subst 1503 1501 1329 1551 1553
+ 1329 1
+ 51 1546
= 1555 1556
spec 1521 1328 1522
spec 1557 51 1558
subst 1500 1502 1330 1554 1559
refl 1498
law 1561
subst 1499 1497 1330 1560 1562
+ 1330 1
+ 51 1555
= 1564 1565
spec 1521 1329 1522
spec 1566 51 1567
subst 1496 1498 1331 1563 1568
s 1330
= 1 1495
+ 1330 0
s 1572
= 1573 198
add0 1330
law 1575
refl 1573
law 1577
subst 1574 1572 1330 1576 1578
addS 1330 0
law 1580
subst 1496 1573 1570 1579 1581
refl 1495
law 1583
subst 1571 1495 1570 1582 1584
= 1041 198
= 1040 1
s 1329
= 1 1497
+ 1329 0
s 1590
= 1591 198
add0 1329
law 1593
refl 1591
law 1595
subst 1592 1590 1329 1594 1596
addS 1329 0
law 1598
subst 1500 1591 1588 1597 1599
refl 1497
law 1601
subst 1589 1497 1588 1600 1602
= 1040 198
= 1039 1
s 1328
= 1 1501
+ 1328 0
s 1608
= 1609 198
add0 1328
law 1611
refl 1609
law 1613
subst 1610 1608 1328 1612 1614
addS 1328 0
law 1616
subst 1504 1609 1606 1615 1617
refl 1501
law 1619
subst 1607 1501 1606 1618 1620
= 1039 198
= 1038 1
s 1327
= 1 1505
+ 1327 0
s 1626
= 1627 198
add0 1327
law 1629
refl 1627
law 1631
subst 1628 1626 1327 1630 1632
addS 1327 0
law 1634
subst 1508 1627 1624 1633 1635
refl 1505
law 1637
subst 1625 1505 1624 1636 1638
= 1038 198
= 1037 1
s 1326
= 1 1509
+ 1326 0
s 1644
= 1645 198
add0 1326
law 1647
refl 1645
law 1649
subst 1646 1644 1326 1648 1650
addS 1326 0
law 1652
subst 1512 1645 1642 1651 1653
refl 1509
law 1655
subst 1643 1509 1642 1654 1656
= 1037 198
= 1036 1
s 1325
= 1 1513
= 1513 1
+ 1325 0
s 1663
= 1664 198
add0 1325
law 1666
refl 1664
law 1668
subst 1665 1663 1325 1667 1669
addS 1325 0
law 1671
subst 1662 1664 1660 1670 1672
refl 1513
law 1674
subst 1661 1513 1660 1673 1675
= 1036 198
= 1 1325
= 1325 1
+ 51 0
s 1680
= 1681 198
add0 51
law 1683
refl 1681
law 1685
subst 1682 1680 51 1684 1686
addS 51 0
law 1688
subst 1679 1681 346 1687 1689
refl 1325
law 1691
subst 1678 1325 346 1690 1692
refl 1036
law 1694
subst 1677 346 1325 1693 1695
subst 1659 1660 1513 1676 1696
subst 1659 1513 1326 1524 1697
refl 1037
law 1699
subst 1658 1036 1326 1698 1700
subst 1641 1642 1509 1657 1701
subst 1641 1509 1327 1533 1702
refl 1038
law 1704
subst 1640 1037 1327 1703 1705
subst 1623 1624 1505 1639 1706
subst 1623 1505 1328 1542 1707
refl 1039
law 1709
subst 1622 1038 1328 1708 1710
subst 1605 1606 1501 1621 1711
subst 1605 1501 1329 1551 1712
refl 1040
law 1714
subst 1604 1039 1329 1713 1715
subst 1587 1588 1497 1603 1716
subst 1587 1497 1330 1560 1717
refl 1041
law 1719
subst 1586 1040 1330 1718 1720
subst 1494 1570 1495 1585 1721
subst 1494 1495 1331 1569 1722
refl 1042
law 1724
subst 1493 1041 1331 1723 1725
subst 1324 1332 1170 1492 1726
refl 1043
law 1728
subst 1323 1042 1170 1727 1729
subst 1174 1175 1171 1322 1730
subst 1173 1043 1171 1731 1729
= 1132 221
refl 1115
law 1734
subst 1733 1042 1170 1727 1735
subst 1133 1171 1043 1732 1736
subst 1133 1043 1064 1164 1737
mp 1159 1160 1738
intro 1739
mp 1142 1158 1740
refl 1116
law 1742
subst 1135 1116 1064 1741 1743
subst 1133 1064 1116 1744 1738
mp 1117 1131 1745
mp 1094 1114 1746
intro 1747
mp 1113 1101 1748
intro 1749
gen 1750
mp 1108 1109 1751
intro 1752
dne 1753
intro 1754
gen 1755
gen 1756
mp 1100 1105 1757
intro 1758
= 51 1035
imp 1049 1760
+ 346 1
= 1762 1037
imp 1763 89
all 1764
imp 1765 89
+ 1060 51
= 1767 1064
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
imp 1766 1772
imp 1773 89
imp 1055 1774
imp 1775 89
imp 1761 1776
imp 1777 89
= 5 1064
imp 1049 1779
= 174 1037
imp 1781 89
all 1782
imp 1783 89
+ 1060 17
= 1785 1138
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
imp 1784 1790
imp 1791 89
imp 1055 1792
imp 1793 89
imp 1780 1794
imp 1795 89
= 1 1064
imp 1049 1797
= 1061 1138
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
imp 1059 1803
imp 1804 89
imp 1055 1805
imp 1806 89
imp 1798 1807
imp 1808 89
imp 1809 109
imp 1796 1810
= 5 1138
imp 1049 1812
* 346 132
+ 1814 51
* 1815 1815
= 1785 1816
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
imp 1784 1821
imp 1822 89
imp 1055 1823
imp 1824 89
imp 1813 1825
imp 1826 89
imp 1049 1161
= 1061 1816
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
imp 1059 1833
imp 1834 89
imp 1055 1835
imp 1836 89
imp 1828 1837
imp 1838 89
imp 1839 109
imp 1827 1840
all 1841
= 5 1816
imp 293 1843
* 346 237
+ 1845 51
* 1846 1846
= 305 1847
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
imp 303 1852
imp 1853 89
imp 299 1854
imp 1855 89
imp 1844 1856
imp 1857 89
= 1 1816
imp 293 1859
= 323 1847
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
imp 322 1865
imp 1866 89
imp 299 1867
imp 1868 89
imp 1860 1869
imp 1870 89
imp 1871 109
imp 1858 1872
all 1873
all 1874
spec 339 1035 1101
spec 1875 1037 1876
spec 1842 1 1877
spec 1811 51 1878
mp 1075 1879 1101
= 51 1064
imp 1049 1881
= 1767 1138
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
imp 1766 1887
imp 1888 89
imp 1055 1889
imp 1890 89
imp 1882 1891
imp 1892 89
* 1037 347
+ 1894 51
= 1895 1064
imp 1896 89
imp 1766 1897
imp 1898 89
* 1037 960
+ 1900 1
= 1901 1138
imp 1902 89
imp 1059 1903
imp 1904 89
imp 1905 1839
* 1037 5
+ 1907 1
= 1908 1816
imp 1909 89
imp 1059 1910
imp 1911 89
imp 1049 1859
= 1061 1847
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 1059 1918
imp 1919 89
imp 1055 1920
imp 1921 89
imp 1913 1922
imp 1923 89
imp 1912 1924
all 1925
= 479 1847
imp 1927 89
imp 322 1928
imp 1929 89
= 1 1847
imp 293 1931
* 346 753
+ 1933 51
* 1934 1934
= 323 1935
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
imp 322 1940
imp 1941 89
imp 299 1942
imp 1943 89
imp 1932 1944
imp 1945 89
imp 1930 1946
all 1947
all 1948
spec 573 1064 1101
spec 1949 1037 1950
spec 1926 347 1951
spec 1906 51 1952
+ 346 346
= 1954 1037
spec 1764 346 1101
= 1954 1
= 1 1037
subst 1958 1037 1327 1703 1700
+ 1325 1325
spec 1518 1325 1523
+ 1325 346
= 1962 1516
refl 1962
law 1964
subst 1963 346 1325 1693 1965
+ 1 346
= 1954 1967
refl 1954
law 1969
subst 1968 346 1325 1693 1970
subst 1957 1962 1960 1966 1971
subst 1957 1960 1327 1961 1972
subst 1957 1327 1037 1959 1973
mp 1955 1956 1974
intro 1975
mp 1766 1101 1976
+ 1900 51
= 1978 1
= 1978 1246
= 1900 1
* 1327 341
* 1327 1176
= 1983 1
+ 341 1168
spec 1257 1168 1259
* 51 341
* 1326 341
+ 1987 1988
* 51 1176
* 1326 1176
+ 1990 1991
= 1992 1
+ 341 1988
+ 1176 1991
= 1995 1255
= 1991 1
+ 341 1166
spec 1257 1166 1259
* 1325 341
+ 1987 2000
* 1325 1176
+ 1990 2002
= 2003 1
+ 341 2000
+ 1176 2002
= 2006 1255
= 2002 1
+ 341 341
spec 1257 341 1259
+ 1987 1987
+ 1990 1990
= 2012 1
+ 341 1987
+ 1176 1990
= 2015 1255
= 1990 1
* 51 8
+ 1337 55
= 2018 2019
all 2020
spec 74 51 1101
spec 2021 1 2022
spec 2020 1 2023
subst 2017 1390 341 1405 2024
refl 2014
law 2026
subst 2016 1987 341 2025 2027
+ 1 1990
= 2012 2029
refl 2011
law 2031
subst 2030 1987 341 2025 2032
subst 2013 2014 2009 2028 2033
spec 1406 341 1412
subst 2008 2011 2009 2034 2035
subst 2008 2009 1166 2010 2036
refl 2005
law 2038
subst 2007 2000 1166 2037 2039
+ 1 2002
= 2003 2041
refl 2001
law 2043
subst 2042 1987 341 2025 2044
subst 2004 2005 1998 2040 2045
spec 1424 341 1425
subst 1997 2001 1998 2046 2047
subst 1997 1998 1168 1999 2048
refl 1994
law 2050
subst 1996 1988 1168 2049 2051
+ 1 1991
= 1992 2053
refl 1989
law 2055
subst 2054 1987 341 2025 2056
subst 1993 1994 1985 2052 2057
spec 1437 341 1438
subst 1984 1989 1985 2058 2059
subst 1984 1985 1170 1986 2060
* 1327 347
* 1327 960
= 2063 1363
= 960 1
= 960 64
refl 347
law 2067
subst 2066 346 1325 1693 2068
subst 2065 1381 341 1414 2069
refl 2062
law 2071
subst 2064 347 341 2070 2072
* 1 960
= 1900 2074
refl 1894
law 2076
subst 2075 1037 1327 1703 2077
subst 1981 2062 1982 2073 2078
subst 1981 1982 1170 2061 2079
refl 1895
law 2081
subst 1980 1894 1170 2080 2082
subst 1979 1175 1171 1322 2083
subst 1979 1171 1043 1732 2084
subst 1979 1043 1064 1164 2085
mp 1896 1977 2086
intro 2087
mp 1899 1953 2088
mp 1893 1101 2089
intro 2090
gen 2091
mp 1108 1109 2092
intro 2093
dne 2094
mp 1778 1880 2095
intro 2096
gen 2097
gen 2098
mp 1078 1759 2099
intro 2100
spec 1032 1 1101
imp 1108 89
spec 1107 1 1101
= 1064 1
* 1037 1023
+ 2106 51
+ 17 51
* 17 2108
* 1037 2109
+ 2110 51
= 2111 1
= 2111 1767
= 1 960
subst 2114 347 1023 1101 2068
refl 2107
law 2116
subst 2113 1023 347 2115 2117
subst 2112 1895 1043 2085 2118
* 5 5
+ 2120 2120
+ 2120 2121
+ 2120 2122
+ 5 2123
+ 5 2124
+ 5 2125
+ 5 2126
+ 51 2127
= 1 2111
+ 2127 51
* 17 17
+ 2131 2131
+ 2131 2132
+ 2131 2133
+ 17 2134
+ 17 2135
+ 17 2136
+ 17 2137
+ 2138 51
= 2139 1
+ 51 2126
+ 5 2141
+ 17 221
+ 51 25
= 2143 2144
+ 117 8
+ 5 118
= 2146 2147
all 2148
spec 34 5 1101
spec 2149 51 2150
spec 2145 2126 2151
+ 2126 51
+ 5 2153
+ 2137 51
+ 17 2155
= 2156 25
= 2155 1
+ 51 2125
+ 5 2159
spec 2145 2125 2151
+ 2125 51
+ 5 2162
+ 2136 51
+ 17 2164
= 2165 25
= 2164 1
+ 51 2124
+ 5 2168
spec 2145 2124 2151
+ 2124 51
+ 5 2171
+ 2135 51
+ 17 2173
= 2174 25
= 2173 1
+ 51 2123
+ 5 2177
spec 2145 2123 2151
+ 2123 51
+ 5 2180
+ 2134 51
+ 17 2182
= 2183 25
= 2182 1
+ 51 2122
+ 2120 2186
+ 2131 221
+ 2131 1
+ 51 2189
= 2188 2190
* 117 117
+ 2192 8
+ 2192 1
+ 5 2194
= 2193 2195
all 2196
spec 34 2120 1101
spec 2197 51 2198
spec 2191 2122 2199
+ 2122 51
+ 2120 2201
+ 2133 51
+ 2131 2203
= 2204 2189
= 2203 1
+ 51 2121
+ 2120 2207
spec 2191 2121 2199
+ 2121 51
+ 2120 2210
+ 2132 51
+ 2131 2212
= 2213 2189
= 2212 1
+ 51 2120
+ 2120 2216
spec 2191 2120 2199
+ 2120 51
+ 2120 2219
+ 2131 51
+ 2131 2221
= 2222 2189
+ 1 2131
= 2189 2224
spec 15 2120 1101
spec 2225 51 2226
refl 2220
law 2228
subst 2223 2219 2216 2227 2229
+ 2132 1
+ 2131 2189
= 2231 2232
+ 2192 5
+ 2234 1
= 2235 2193
all 2236
spec 23 2120 1101
spec 2237 2120 2238
spec 2233 51 2239
subst 2215 2220 2217 2230 2240
subst 2215 2217 2207 2218 2241
refl 2211
law 2243
subst 2214 2210 2207 2242 2244
+ 2133 1
+ 2131 2231
= 2246 2247
spec 2237 2121 2238
spec 2248 51 2249
subst 2206 2211 2208 2245 2250
subst 2206 2208 2186 2209 2251
refl 2202
law 2253
subst 2205 2201 2186 2252 2254
+ 2134 1
+ 2131 2246
= 2256 2257
spec 2237 2122 2238
spec 2258 51 2259
subst 2185 2202 2187 2255 2260
subst 2185 2187 2177 2200 2261
refl 2181
law 2263
subst 2184 2180 2177 2262 2264
+ 2135 1
+ 17 2256
= 2266 2267
= 164 2146
all 2269
spec 23 5 1101
spec 2270 2123 2271
spec 2268 51 2272
subst 2176 2181 2178 2265 2273
subst 2176 2178 2168 2179 2274
refl 2172
law 2276
subst 2175 2171 2168 2275 2277
+ 2136 1
+ 17 2266
= 2279 2280
spec 2270 2124 2271
spec 2281 51 2282
subst 2167 2172 2169 2278 2283
subst 2167 2169 2159 2170 2284
refl 2163
law 2286
subst 2166 2162 2159 2285 2287
+ 2137 1
+ 17 2279
= 2289 2290
spec 2270 2125 2271
spec 2291 51 2292
subst 2158 2163 2160 2288 2293
subst 2158 2160 2141 2161 2294
refl 2154
law 2296
subst 2157 2153 2141 2295 2297
+ 2138 1
+ 17 2289
= 2299 2300
spec 2270 2126 2271
spec 2301 51 2302
subst 2140 2154 2142 2298 2303
subst 2140 2142 2128 2152 2304
= 2111 1246
= 2110 1
+ 5 2120
* 1327 2308
+ 17 2131
* 1327 2310
= 2311 1
+ 5 2122
+ 5 2313
+ 5 2314
+ 2308 2315
+ 17 2133
+ 17 2317
+ 17 2318
+ 2310 2319
= 2320 1
+ 2120 2315
+ 5 2322
+ 2131 2319
+ 17 2324
= 2325 25
= 2324 1
+ 2120 2314
+ 5 2328
+ 2131 2318
+ 17 2330
= 2331 25
= 2330 1
+ 2120 2313
+ 5 2334
+ 2131 2317
+ 17 2336
= 2337 25
+ 2131 25
+ 17 2189
= 2339 2340
spec 2197 5 2198
spec 2341 2122 2342
refl 2335
law 2344
subst 2338 2334 2124 2343 2345
spec 2341 2313 2342
subst 2333 2335 2125 2346 2347
refl 2329
law 2349
subst 2332 2328 2125 2348 2350
spec 2341 2314 2342
subst 2327 2329 2126 2351 2352
refl 2323
law 2354
subst 2326 2322 2126 2353 2355
+ 2310 1
= 2357 2340
spec 2270 2120 2271
spec 2358 2315 2359
subst 2321 2323 2127 2356 2360
* 51 2308
* 1326 2308
+ 2362 2363
* 51 2310
* 1326 2310
+ 2365 2366
= 2367 1
+ 2308 2363
+ 2310 2366
= 2370 2357
= 2366 1
+ 5 2121
+ 5 2373
+ 2308 2374
+ 17 2132
+ 17 2376
+ 2310 2377
= 2378 1
+ 2120 2374
+ 5 2380
+ 2131 2377
+ 17 2382
= 2383 25
= 2382 1
+ 2120 2373
+ 5 2386
+ 2131 2376
+ 17 2388
= 2389 25
spec 2341 2121 2342
refl 2387
law 2392
subst 2390 2386 2313 2391 2393
spec 2341 2373 2342
subst 2385 2387 2314 2394 2395
refl 2381
law 2397
subst 2384 2380 2314 2396 2398
spec 2358 2374 2359
subst 2379 2381 2315 2399 2400
* 1325 2308
+ 2362 2402
* 1325 2310
+ 2365 2404
= 2405 1
+ 2308 2402
+ 2310 2404
= 2408 2357
= 2404 1
+ 2308 2308
+ 2310 2310
= 2412 1
+ 2120 2308
+ 5 2414
+ 2131 2310
+ 17 2416
= 2417 25
spec 2341 2120 2342
refl 2415
law 2420
subst 2418 2414 2373 2419 2421
spec 2358 2308 2359
subst 2413 2415 2374 2422 2423
+ 2362 2362
+ 2365 2365
= 2426 1
+ 2308 2362
+ 2310 2365
= 2429 2357
= 2365 1
* 51 2120
+ 1337 2432
* 51 17
* 51 2131
+ 2434 2435
= 2436 1
+ 5 2432
+ 17 2435
= 2439 25
spec 56 2120 1101
refl 2438
law 2442
subst 2440 2432 2120 2441 2443
+ 1 2435
= 2436 2445
spec 56 5 1101
refl 2433
law 2448
subst 2446 1337 5 2447 2449
subst 2437 2438 2308 2444 2450
* 51 25
+ 2434 55
= 2452 2453
spec 2021 5 2022
spec 2454 2120 2455
subst 2431 2433 2308 2451 2456
refl 2428
law 2458
subst 2430 2362 2308 2457 2459
+ 1 2365
= 2426 2461
refl 2425
law 2463
subst 2462 2362 2308 2457 2464
subst 2427 2428 2411 2460 2465
spec 1406 2308 1412
subst 2410 2425 2411 2466 2467
subst 2410 2411 2374 2424 2468
refl 2407
law 2470
subst 2409 2402 2374 2469 2471
+ 1 2404
= 2405 2473
refl 2403
law 2475
subst 2474 2362 2308 2457 2476
subst 2406 2407 2375 2472 2477
spec 1424 2308 1425
subst 2372 2403 2375 2478 2479
subst 2372 2375 2315 2401 2480
refl 2369
law 2482
subst 2371 2363 2315 2481 2483
+ 1 2366
= 2367 2485
refl 2364
law 2487
subst 2486 2362 2308 2457 2488
subst 2368 2369 2316 2484 2489
spec 1437 2308 1438
subst 2312 2364 2316 2490 2491
subst 2312 2316 2127 2361 2492
* 1327 1023
* 1327 2109
= 2495 1363
= 2109 1
* 5 1116
* 17 1134
= 2499 1
* 5 51
+ 2501 2120
* 17 51
+ 2503 2131
= 2504 2224
spec 53 5 1101
refl 2502
law 2507
subst 2505 2501 5 2506 2508
* 17 221
+ 2503 70
= 2510 2511
* 117 8
+ 153 304
= 2513 2514
all 2515
spec 74 5 1101
spec 2516 51 2517
spec 2512 5 2518
subst 2500 2502 2308 2509 2519
= 2109 70
= 25 42
spec 15 5 1101
spec 2522 51 2523
refl 1023
law 2525
subst 2521 1012 1116 2524 2526
subst 2497 2498 2308 2520 2527
refl 2494
law 2529
subst 2496 1023 2308 2528 2530
* 1 2109
= 2110 2532
refl 2106
law 2534
subst 2533 1037 1327 1703 2535
subst 2307 2494 2309 2531 2536
subst 2307 2309 2127 2493 2537
subst 2306 2106 2127 2538 2117
subst 2112 2130 2128 2305 2539
subst 2129 2107 2128 2540 2117
+ 51 1176
* 2542 2542
+ 17 17
+ 51 2544
* 2545 2545
= 2546 1
+ 2542 2125
+ 2545 2136
= 2549 1
+ 1176 2125
+ 51 2551
+ 2544 2136
+ 51 2553
= 2554 221
+ 2544 1
+ 17 25
= 2556 2557
spec 2270 5 2271
spec 2558 2125 2559
refl 2552
law 2561
subst 2555 2551 2127 2560 2562
+ 2545 1
+ 51 2556
= 2564 2565
spec 1521 1176 1522
spec 2566 2125 2567
subst 2550 2552 2128 2563 2568
* 51 2542
* 1176 2542
+ 2570 2571
* 51 2545
* 2544 2545
+ 2573 2574
= 2575 1
+ 2542 2571
+ 2545 2574
= 2578 2564
= 2574 1
+ 2373 2373
+ 2376 2376
= 2582 1
+ 2121 2373
+ 5 2584
+ 2132 2376
+ 17 2586
= 2587 25
= 2586 1
+ 2120 2386
+ 2131 2388
= 2591 2189
refl 2590
law 2593
subst 2592 2386 2313 2391 2594
spec 2233 2373 2239
subst 2589 2590 2334 2595 2596
subst 2589 2334 2124 2343 2597
refl 2585
law 2599
subst 2588 2584 2124 2598 2600
+ 2376 1
+ 17 2231
= 2602 2603
spec 2270 2121 2271
spec 2604 2373 2605
subst 2583 2585 2125 2601 2606
* 5 2542
+ 2608 2608
* 17 2545
+ 2610 2610
= 2611 1
+ 2373 2608
+ 2376 2610
= 2614 2602
= 2610 1
* 5 1176
+ 2501 2617
* 17 2544
+ 2503 2619
= 2620 1
+ 5 2617
+ 17 2619
= 2623 25
* 17 25
+ 2131 70
= 2625 2626
spec 2516 5 2517
spec 2627 5 2628
refl 2622
law 2630
subst 2624 2617 2121 2629 2631
+ 1 2619
= 2620 2633
refl 2618
law 2635
subst 2634 2501 5 2506 2636
subst 2621 2622 2373 2632 2637
spec 2512 1176 2518
subst 2616 2618 2373 2638 2639
refl 2613
law 2641
subst 2615 2608 2373 2640 2642
+ 1 2610
= 2611 2644
refl 2609
law 2646
subst 2645 2608 2373 2640 2647
subst 2612 2613 2581 2643 2648
* 2544 1
+ 70 70
= 2650 2651
* 140 1
+ 304 59
= 2653 2654
all 2655
spec 80 5 1101
spec 2656 5 2657
spec 2652 2542 2658
subst 2580 2609 2581 2649 2659
subst 2580 2581 2125 2607 2660
refl 2577
law 2662
subst 2579 2571 2125 2661 2663
+ 1 2574
= 2575 2665
= 2573 1
* 51 51
+ 2668 1990
* 51 2544
+ 2668 2670
= 2671 1
+ 51 1990
+ 51 2670
= 2674 221
= 2670 1
+ 2434 2434
= 2677 1
+ 17 2434
= 2679 25
refl 1394
law 2681
subst 2680 1337 5 2447 2682
+ 1 2434
= 2677 2684
refl 1391
law 2686
subst 2685 1337 5 2447 2687
subst 2678 1394 1176 2683 2688
spec 2454 5 2455
subst 2676 1391 1176 2689 2690
refl 2673
law 2692
subst 2675 1990 1176 2691 2693
+ 1 2670
= 2671 2695
spec 56 51 1101
refl 2669
law 2698
subst 2696 2668 51 2697 2699
subst 2672 2673 2542 2694 2700
* 51 221
+ 2668 55
= 2702 2703
spec 2021 51 2022
spec 2704 1176 2705
subst 2667 2669 2542 2701 2706
refl 2572
law 2708
subst 2666 2570 2542 2707 2709
subst 2576 2577 2548 2664 2710
* 2545 1
+ 55 2650
= 2712 2713
spec 1410 1176 1411
spec 2714 2542 2715
subst 2547 2572 2548 2711 2716
subst 2547 2548 2128 2569 2717
* 2542 1034
* 2545 1063
= 2720 2712
= 1063 1
+ 2544 51
= 2723 1
+ 5 1116
spec 2145 5 2151
+ 17 2108
= 2727 25
refl 1248
law 2729
subst 2728 1012 1116 2524 2730
spec 2558 51 2559
subst 2724 1248 2725 2731 2732
subst 2724 2725 2542 2726 2733
= 1063 1246
= 1062 1
* 1325 17
= 2737 1
spec 1406 5 1412
subst 2738 1391 1176 2689 2739
* 1 17
= 1062 2741
refl 960
law 2743
subst 2742 346 1325 1693 2744
subst 2736 1383 1176 2740 2745
refl 1034
law 2747
subst 2735 960 1176 2746 2748
subst 2722 1240 2542 2734 2749
refl 2719
law 2751
subst 2721 1034 2542 2750 2752
* 1 1063
= 1064 2754
refl 1035
law 2756
subst 2755 1034 2542 2750 2757
subst 2105 2719 2543 2753 2758
subst 2105 2543 2128 2718 2759
subst 2105 2128 2107 2541 2760
subst 2105 2107 1043 2119 2761
mp 1044 2104 2762
intro 2763
mp 2103 1101 2764
intro 2765
gen 2766
mp 1031 2102 2767
intro 2768
dne 2769
gen 2770
mp 1048 2101 2771
intro 2772
imp 1027 1032
imp 1032 1027
imp 2775 89
imp 2774 2776
* 1 1246
spec 356 2778 1101
mp 2774 1101 1101
intro 2780
intro 2781
mp 2777 2779 2782
intro 2783
dne 2784
spec 1027 1 1101
mp 1027 2785 2786
gen 2787
mp 1033 2773 2788
intro 2789
imp 1027 1018
imp 1018 1027
imp 2792 89
imp 2791 2793
spec 953 1 1101
spec 952 1246 2795
mp 2792 1101 1101
intro 2797
intro 2798
mp 2794 2796 2799
intro 2800
dne 2801
spec 1021 1 1101
mp 1018 1101 1101
intro 2804
intro 2805
mp 1020 2803 2806
intro 2807
dne 2808
mp 840 2809 1101
intro 2810
mp 1018 2802 2811
gen 2812
mp 1028 2790 2813
intro 2814
imp 345 958
imp 958 345
imp 2817 89
imp 2816 2818
imp 2819 89
imp 1016 2820
imp 2820 1016
imp 2822 89
imp 2821 2823
spec 1010 1 1101
spec 1009 51 2825
mp 2821 1101 1101
intro 2827
intro 2828
mp 2824 2826 2829
intro 2830
dne 2831
mp 1016 2832 1101
mp 2816 1101 1101
intro 2834
intro 2835
mp 2819 2833 2836
intro 2837
dne 2838
mp 345 2839 1101
mp 958 1101 2840
intro 2841
intro 2842
mp 1017 1101 2843
mp 2822 1101 1101
intro 2845
intro 2846
mp 2824 2826 2847
intro 2848
dne 2849
mp 345 1101 1101
intro 2851
dne 2852
intro 2853
mp 2816 1101 2854
mp 958 1101 1101
intro 2856
dne 2857
intro 2858
mp 2817 2855 2859
intro 2860
mp 2820 2850 2861
intro 2862
mp 1018 2844 2863
intro 2864
gen 2865
mp 1022 2815 2866
intro 2867
+ 132 960
= 2869 962
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
= 117 341
imp 2877 89
all 2878
imp 2879 89
imp 2880 345
imp 345 2880
imp 2882 89
imp 2881 2883
imp 2884 89
imp 2876 2885
imp 2885 2876
imp 2887 89
imp 2886 2888
imp 2889 89
spec 980 5 1101
spec 2890 1 2891
mp 975 1101 1101
intro 2893
intro 2894
mp 978 2892 2895
intro 2896
dne 2897
+ 626 960
+ 2544 347
= 2899 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
+ 138 960
+ 626 347
= 2908 2909
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
+ 117 347
= 2869 2917
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2916 2924
+ 237 17
+ 2926 960
= 2927 2909
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
+ 237 960
= 2935 2917
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2934 2942
all 2943
all 2925
all 2945
spec 994 346 1101
spec 2946 5 2947
spec 2944 1 2948
spec 2925 1 2949
+ 0 960
= 2951 2900
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
+ 0 347
= 2899 2959
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
+ 132 117
+ 2967 960
= 2968 2959
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
= 2951 962
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
= 2968 962
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2982 2989
imp 2975 2990
+ 237 132
+ 2992 960
= 2993 2917
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
= 2993 962
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 969 3007
imp 3000 3008
all 3009
imp 969 2876
imp 2924 3011
all 3012
all 3013
spec 689 346 1101
spec 3014 8 3015
spec 3010 0 3016
spec 2991 341 3017
= 347 18
imp 3019 89
all 3020
imp 3021 89
+ 17 960
= 3023 2959
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 351 3030
spec 624 346 1101
spec 3031 8 3032
imp 1004 3022
imp 3022 1004
imp 3035 89
imp 3034 3036
spec 356 8 1101
mp 3034 1101 1101
intro 3039
intro 3040
mp 3037 3038 3041
intro 3042
dne 3043
mp 1004 3044 1101
mp 3022 3033 3045
mp 2966 3018 3046
+ 2544 960
= 3048 2959
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
+ 117 117
+ 3056 960
= 3057 962
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
+ 3056 347
= 3023 3065
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 3064 3072
= 3023 2917
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 969 3080
all 3081
spec 459 346 1101
spec 3082 341 3083
spec 3073 0 3084
= 347 1176
imp 3086 89
all 3087
imp 3088 89
spec 3031 341 3032
= 1176 341
imp 3091 89
all 3092
imp 3093 89
imp 3094 3089
imp 3089 3094
imp 3096 89
imp 3095 3097
spec 356 341 1101
mp 3095 1101 1101
intro 3100
intro 3101
mp 3098 3099 3102
intro 3103
dne 3104
= 341 341
spec 3092 1 1101
refl 341
law 3108
mp 3106 3107 3109
intro 3110
mp 3094 3105 3111
mp 3089 3090 3112
mp 3055 3085 3113
mp 2958 3047 3114
mp 2907 2950 3115
mp 969 2898 3116
intro 3117
mp 1005 1101 3118
mp 3035 1101 1101
intro 3120
intro 3121
mp 3037 3038 3122
intro 3123
dne 3124
imp 3030 351
spec 436 346 1101
spec 3126 8 3127
= 2968 3065
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3064 2989
imp 3135 3136
spec 3010 341 3016
spec 3137 0 3138
imp 2924 2916
imp 2942 2934
all 3141
all 3140
all 3143
spec 999 346 1101
spec 3144 5 3145
spec 3142 1 3146
spec 3140 1 3147
mp 976 1101 1101
intro 3149
intro 3150
mp 978 2892 3151
intro 3152
dne 3153
mp 974 3154 1101
mp 969 3148 3155
mp 2907 3139 3156
mp 3055 3157 3113
mp 2966 3128 3158
mp 3022 3125 3159
intro 3160
mp 1006 3119 3161
intro 3162
gen 3163
gen 3164
mp 1011 2868 3165
intro 3166
+ 237 117
+ 3168 754
+ 2967 756
= 3169 3170
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
+ 753 132
v n7
* 3179 5
+ 3178 3180
* 3179 1
+ 2992 3182
= 3181 3183
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
* 753 17
+ 3168 3191
= 3192 3170
imp 3193 89
all 3194
imp 3195 89
spec 3188 5 1101
spec 3194 1 1101
= 3192 1
+ 604 17
+ 237 3191
+ 3201 117
= 3202 1
+ 605 17
+ 132 754
+ 3205 117
= 3206 1
* 1 237
+ 3208 594
+ 2967 754
= 1 3210
= 3210 1
+ 594 3208
+ 117 132
* 5 753
+ 3214 3215
= 3216 1
+ 3208 117
+ 17 3218
+ 3215 1
+ 117 3220
+ 3215 118
= 3221 3222
+ 132 8
+ 5 133
= 3224 3225
all 3226
spec 34 17 1101
spec 3227 3208 3228
spec 3223 117 3229
+ 117 3208
+ 17 3231
+ 132 3215
+ 117 3233
= 3234 118
+ 1 132
= 133 3236
spec 15 117 1101
spec 3237 3208 3238
refl 3232
law 3240
subst 3235 3231 3218 3239 3241
+ 3214 1
+ 117 133
= 3243 3244
+ 132 5
+ 3246 1
= 3247 3224
all 3248
spec 23 17 1101
spec 3249 117 3250
spec 3245 3208 3251
subst 3217 3232 3219 3242 3252
subst 3217 3219 3209 3230 3253
+ 3214 754
= 3255 3243
* 1 753
= 756 3257
spec 66 237 1101
spec 3258 1 3259
refl 596
law 3261
subst 3256 595 3208 3260 3262
+ 1 754
= 3210 3264
spec 3237 17 3238
refl 983
law 3267
subst 3265 626 594 3266 3268
subst 3212 596 3213 3263 3269
subst 3212 3213 3209 3254 3270
subst 3211 983 3209 3271 3268
+ 3218 17
+ 3215 132
+ 3274 117
= 3275 1
+ 3208 626
+ 3215 2967
= 3278 3220
refl 3277
law 3280
subst 3279 626 594 3266 3281
+ 3274 1
+ 3215 133
= 3283 3284
* 17 3179
+ 3286 5
+ 3287 1
+ 3286 8
= 3288 3289
all 3290
spec 23 3208 1101
spec 3291 117 3292
spec 3285 17 3293
subst 3276 3277 3209 3282 3294
+ 1 117
= 3206 3296
= 3205 1
= 3205 133
refl 605
law 3300
subst 3299 595 3208 3260 3301
subst 3298 3231 3218 3239 3302
refl 3204
law 3304
subst 3297 605 3218 3303 3305
subst 3207 3273 3209 3295 3306
subst 3207 3209 983 3272 3307
= 3202 3296
refl 3200
law 3310
subst 3309 604 605 1101 3311
subst 3203 3204 983 3308 3312
* 5 237
+ 3314 591
= 1 3202
+ 3314 132
+ 3317 17
* 17 753
+ 3319 237
+ 3320 117
= 3321 1
+ 3314 138
+ 3319 3168
+ 3319 1
= 3324 3325
+ 237 1
+ 1 237
= 3327 3328
spec 15 132 1101
spec 3329 17 3330
refl 3323
law 3332
subst 3326 138 591 3331 3333
+ 3320 1
+ 3319 3327
= 3335 3336
* 117 3179
+ 3338 5
+ 3339 1
+ 3338 8
= 3340 3341
all 3342
spec 23 3314 1101
spec 3343 132 3344
spec 3337 17 3345
subst 3322 3323 3315 3334 3346
= 3201 1
+ 132 3314
spec 3329 3314 3330
= 3201 3327
spec 3258 5 3259
refl 604
law 3353
subst 3351 592 3314 3352 3354
subst 3348 3349 3317 3350 3355
subst 3309 604 3317 3356 3311
subst 3203 3318 3315 3347 3357
subst 3316 3200 3315 3358 3311
+ 591 3314
+ 117 237
+ 3361 3319
= 3362 1
+ 17 3317
+ 117 3325
+ 3319 118
= 3365 3366
spec 3227 3314 3228
spec 3367 132 3368
+ 17 3349
+ 237 3319
+ 117 3371
= 3372 118
refl 3370
law 3374
subst 3373 3349 3317 3350 3375
+ 3361 1
+ 117 3327
= 3377 3378
spec 3249 132 3250
spec 3379 3314 3380
subst 3363 3370 3364 3376 3381
subst 3363 3364 3315 3369 3382
+ 3361 3191
= 3384 3377
refl 593
law 3386
subst 3385 592 3314 3352 3387
+ 1 3191
= 3192 3389
refl 982
law 3391
subst 3390 138 591 3331 3392
subst 3199 593 3360 3388 3393
subst 3199 3360 3315 3383 3394
subst 3199 3315 3200 3359 3395
subst 3199 3200 983 3313 3396
mp 984 3198 3397
intro 3398
mp 3196 3197 3399
intro 3400
mp 3190 1101 3401
intro 3402
gen 3403
mp 608 1101 3404
intro 3405
dne 3406
mp 3177 1101 3407
intro 3408
gen 3409
mp 611 1101 3410
intro 3411
dne 3412
intro 3413
gen 3414
gen 3415
gen 3416
gen 3417
mp 1000 3167 3418
intro 3419
+ 753 3180
+ 237 3182
= 3421 3422
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
= 3201 757
imp 3430 89
all 3431
imp 3432 89
spec 3427 5 1101
spec 3431 1 1101
+ 17 604
+ 17 605
= 3436 3437
+ 1 3201
+ 1 3205
= 3439 3440
= 3201 3205
imp 3441 3442
* 3179 117
+ 753 3444
+ 1 3445
= 3446 13
= 3445 5
imp 3447 3448
all 3449
spec 46 604 1101
spec 3450 605 3451
spec 3443 17 3452
+ 117 3201
= 3454 1
+ 117 3205
= 1 3456
= 3456 1
= 3456 118
refl 3437
law 3460
subst 3459 605 3218 3303 3461
subst 3458 3219 3209 3230 3462
subst 3457 3437 3209 3463 3461
subst 3212 3209 3437 3464 3271
subst 3199 983 3437 3465 1101
= 1 3192
subst 3467 982 3315 3395 3392
= 3454 118
refl 3436
law 3470
subst 3469 604 3317 3356 3471
subst 3455 3364 3315 3369 3472
subst 3455 3315 982 3468 3473
subst 3455 982 3437 3466 3474
mp 3438 3453 3475
mp 606 3435 3476
intro 3477
mp 3433 3434 3478
intro 3479
mp 3429 1101 3480
intro 3481
gen 3482
mp 986 1101 3483
intro 3484
dne 3485
mp 764 1101 3486
intro 3487
gen 3488
mp 989 1101 3489
intro 3490
dne 3491
intro 3492
gen 3493
gen 3494
gen 3495
gen 3496
mp 995 3420 3497
intro 3498
spec 356 1 1101
mp 353 1101 1101
intro 3501
intro 3502
mp 355 3500 3503
intro 3504
dne 3505
spec 3126 1 3127
= 961 2959
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
+ 132 347
= 961 3515
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 2876 969
imp 3522 3523
spec 3014 1 3015
spec 3013 5 3525
spec 3524 0 3526
= 3023 3515
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 2876 3534
spec 3082 5 3083
spec 3535 1 3536
mp 969 3537 1101
mp 3080 3527 3538
= 347 17
imp 3540 89
all 3541
imp 3542 89
spec 3031 5 3032
imp 945 3543
imp 3543 945
imp 3546 89
imp 3545 3547
spec 356 5 1101
mp 3545 1101 1101
intro 3550
intro 3551
mp 3548 3549 3552
intro 3553
dne 3554
mp 945 3555 1101
mp 3543 3544 3556
mp 3514 3539 3557
mp 3030 3507 3558
mp 351 3506 3559
intro 3560
mp 970 1101 3561
mp 3546 1101 1101
intro 3563
intro 3564
mp 3548 3549 3565
intro 3566
dne 3567
spec 3126 5 3127
= 2935 962
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 969 3576
imp 2942 3577
all 3578
spec 3014 5 3015
spec 3579 1 3580
spec 3012 0 3581
spec 3082 1 3083
spec 3081 5 3583
mp 3080 3584 3538
mp 969 3582 3585
spec 3031 1 3032
mp 352 1101 1101
intro 3588
intro 3589
mp 355 3500 3590
intro 3591
dne 3592
mp 345 3593 1101
mp 351 3587 3594
mp 3030 3586 3595
mp 3514 3569 3596
mp 3543 3568 3597
intro 3598
mp 971 3562 3599
intro 3600
intro 3601
mp 975 1101 3602
+ 51 960
= 3604 962
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
+ 51 347
= 961 3612
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
= 2869 3612
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3611 2876
imp 3626 3627
spec 3579 51 3580
spec 3628 1 3629
imp 916 89
all 3631
imp 824 89
all 3633
imp 3634 89
spec 578 5 1101
spec 3635 346 3636
imp 366 317
= 377 132
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 376 3643
imp 3644 89
imp 372 3645
imp 3646 89
imp 3638 3647
imp 3648 89
imp 3649 389
imp 2880 89
all 3650
imp 3651 3652
imp 3652 3651
imp 3654 89
imp 3653 3655
spec 847 17 1101
mp 3653 1101 1101
intro 3658
intro 3659
mp 3656 3657 3660
intro 3661
dne 3662
mp 3651 3663 1101
spec 3650 1 3664
mp 916 3665 1101
spec 3081 17 3583
+ 237 347
= 3023 3668
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3649 3675
= 1 132
imp 493 3677
= 546 237
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
imp 231 3683
imp 3684 89
imp 521 3685
imp 3686 89
imp 3678 3687
imp 3688 89
+ 753 304
= 422 3690
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3689 3697
all 3698
spec 568 17 1101
spec 3699 346 3700
spec 3676 1 3701
mp 916 3702 1101
mp 3534 3667 3703
subst 3576 1 51 3666 3704
mp 3626 1101 3705
intro 3706
gen 3707
mp 3632 3637 3708
intro 3709
dne 3710
mp 3619 3630 3711
= 3023 3612
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
spec 3081 51 3583
imp 388 89
all 3721
spec 578 1 1101
spec 577 346 3723
imp 946 918
imp 918 946
imp 3726 89
imp 3725 3727
spec 847 5 1101
mp 3725 1101 1101
intro 3730
intro 3731
mp 3728 3729 3732
intro 3733
dne 3734
imp 2880 945
imp 945 2880
imp 3737 89
imp 3736 3738
mp 3737 1101 1101
intro 3740
intro 3741
mp 3739 1101 3742
intro 3743
dne 3744
mp 945 3745 1101
mp 2880 1101 3746
intro 3747
mp 946 3735 3748
spec 917 1 3749
mp 388 3750 1101
imp 916 3534
+ 237 304
= 422 3753
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 824 3760
all 3761
spec 568 5 1101
spec 3762 346 3763
spec 3752 1 3764
mp 388 3765 1101
mp 3080 3584 3766
subst 2876 1 51 3751 3767
mp 3619 1101 3768
intro 3769
gen 3770
mp 3722 3724 3771
intro 3772
dne 3773
mp 3719 3720 3774
mp 3611 3712 3775
mp 969 1101 3776
intro 3777
= 2869 2959
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 2982 2876
imp 3785 3786
spec 3579 0 3580
spec 3787 1 3788
mp 3514 3789 3557
spec 3081 0 3583
mp 970 1101 1101
intro 3792
intro 3793
mp 973 1101 3794
intro 3795
dne 3796
mp 945 3797 1101
mp 345 3593 3798
mp 351 3587 3799
mp 3030 3791 3800
mp 2982 3790 3801
mp 969 1101 3802
intro 3803
mp 946 3778 3804
intro 3805
dne 3806
intro 3807
mp 976 3603 3808
intro 3809
gen 3810
gen 3811
mp 981 3499 3812
intro 3813
imp 366 389
= 377 51
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 376 3820
imp 3821 89
imp 372 3822
imp 3823 89
imp 3815 3824
imp 3825 89
imp 3826 389
all 3827
imp 959 3828
imp 3828 959
imp 3830 89
imp 3829 3831
spec 847 51 1101
mp 3830 1101 1101
intro 3834
intro 3835
mp 3832 3833 3836
intro 3837
dne 3838
= 1762 346
imp 3840 89
all 3841
imp 3842 89
= 3604 3612
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
+ 51 69
+ 51 70
= 3851 3852
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
= 1762 5
imp 3860 89
all 3861
imp 3862 89
imp 493 389
= 546 51
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
imp 231 3869
imp 3870 89
imp 521 3871
imp 3872 89
imp 3864 3873
imp 3874 89
imp 3875 389
all 3876
imp 3863 3877
imp 3859 3878
= 3851 805
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3875 544
all 3887
imp 191 3888
imp 3886 3889
all 3890
spec 830 51 1101
spec 3891 51 3892
spec 3879 346 3893
= 3023 962
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
spec 699 346 1101
spec 3901 51 3902
mp 3850 3894 3903
+ 346 0
= 3905 346
spec 3841 0 1101
= 3905 1
= 1 346
refl 346
law 3910
subst 3909 346 1325 1693 3911
+ 1 0
= 3905 3913
refl 3905
law 3915
subst 3914 346 1325 1693 3916
subst 3908 1663 1325 1667 3917
subst 3908 1325 346 3912 3918
mp 3906 3907 3919
intro 3920
mp 3843 3904 3921
mp 3828 3839 3922
mp 959 3814 3923
intro 3924
imp 941 89
imp 3926 933
imp 933 3926
imp 3928 89
imp 3927 3929
spec 847 59 1101
mp 3928 1101 1101
intro 3932
intro 3933
mp 3930 3931 3934
intro 3935
dne 3936
= 1 153
imp 366 3938
= 377 151
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 376 3944
imp 3945 89
imp 372 3946
imp 3947 89
imp 3939 3948
imp 3949 89
imp 3950 389
all 3951
imp 842 3952
imp 3652 3953
spec 936 5 1101
spec 3954 1 3955
mp 946 3735 1101
mp 918 3956 3957
spec 847 1 1101
mp 843 1101 1101
intro 3960
intro 3961
mp 846 3959 3962
intro 3963
dne 3964
mp 840 3965 1101
mp 842 3958 3966
mp 933 3937 3967
mp 941 3968 1101
intro 3969
dne 3970
intro 3971
intro 3972
mp 948 1101 3973
= 499 341
imp 3975 89
all 3976
imp 3977 89
= 347 499
imp 3979 89
all 3980
imp 3981 89
imp 3978 3982
imp 3982 3978
imp 3984 89
imp 3983 3985
spec 356 69 1101
mp 3984 1101 1101
intro 3988
intro 3989
mp 3986 3987 3990
intro 3991
dne 3992
* 346 2741
= 3994 69
spec 3980 2741 1101
* 5 117
* 346 3997
= 3998 1
* 17 347
* 117 960
= 4001 304
refl 4000
law 4003
subst 4002 347 5 1101 4004
+ 2741 2741
= 1 4001
= 4001 1
* 17 341
* 117 1176
= 4010 1
+ 153 153
= 4012 1
+ 2741 70
+ 3997 153
+ 3997 1
= 4015 4016
* 1 117
= 304 4018
spec 66 17 1101
spec 4019 1 4020
refl 4014
law 4022
subst 4017 70 2741 4021 4023
+ 1 153
= 4012 4025
refl 2651
law 4027
subst 4026 70 2741 4021 4028
subst 4013 4014 4006 4024 4029
* 132 8
+ 274 439
= 4031 4032
all 4033
spec 74 17 1101
spec 4034 1 4035
spec 2515 1 4036
subst 4011 2651 4006 4030 4037
subst 4002 347 341 2070 4004
subst 4008 4009 4006 4038 4039
subst 4007 4000 4006 4040 4004
* 1325 2741
* 1325 3997
= 4043 1
* 51 2741
+ 4045 4045
* 51 3997
+ 4047 4047
= 4048 1
+ 2741 4045
+ 3997 4047
= 4051 4016
spec 56 2741 1101
refl 4050
law 4054
subst 4052 4045 2741 4053 4055
+ 1 4047
= 4048 4057
refl 4046
law 4059
subst 4058 4045 2741 4053 4060
subst 4049 4050 4006 4056 4061
spec 1406 2741 1412
subst 4044 4046 4006 4062 4063
* 1 3997
= 3998 4065
refl 3994
law 4067
subst 4066 346 1325 1693 4068
subst 3999 4042 4006 4064 4069
subst 3999 4006 4000 4041 4070
subst 3999 4000 69 4005 4071
mp 3995 3996 4072
intro 4073
mp 3982 3993 4074
mp 3978 1101 4075
intro 4076
gen 4077
mp 350 3594 4078
intro 4079
dne 4080
intro 4081
mp 946 1101 1101
mp 345 4082 4083
mp 941 1101 4084
intro 4085
* 346 64
= 4087 69
spec 3980 64 1101
* 5 17
* 346 4090
= 4091 1
* 347 5
* 960 17
= 4094 2741
refl 4093
law 4096
subst 4095 347 17 1101 4097
+ 64 64
= 1 4094
= 4094 1
* 341 5
* 1176 1
+ 59 59
= 4103 4104
spec 80 1 1101
spec 79 1 4106
spec 4105 5 4107
subst 4095 347 341 2070 4097
subst 4101 4102 4099 4108 4109
subst 4100 4093 4099 4110 4097
* 1325 64
* 1325 4090
= 4113 1
* 51 64
+ 4115 4115
* 51 4090
+ 4117 4117
= 4118 1
+ 64 4115
+ 4090 4117
+ 4090 1
= 4121 4122
spec 56 64 1101
refl 4120
law 4125
subst 4123 4115 64 4124 4126
+ 1 4117
= 4118 4128
refl 4116
law 4130
subst 4129 4115 64 4124 4131
subst 4119 4120 4099 4127 4132
spec 1406 64 1412
subst 4114 4116 4099 4133 4134
* 1 4090
= 4091 4136
refl 4087
law 4138
subst 4137 346 1325 1693 4139
subst 4092 4112 4099 4135 4140
subst 4092 4099 4093 4111 4141
subst 4092 4093 69 4098 4142
mp 4088 4089 4143
intro 4144
mp 3982 3993 4145
mp 3978 1101 4146
intro 4147
gen 4148
mp 3542 3556 4149
intro 4150
dne 4151
mp 941 1101 4152
intro 4153
mp 946 4086 4154
intro 4155
dne 4156
intro 4157
mp 949 3974 4158
intro 4159
gen 4160
gen 4161
mp 954 3925 4162
intro 4163
+ 499 960
= 4165 3612
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
+ 264 69
= 4173 3852
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
= 1 499
imp 493 4181
= 546 264
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
imp 231 4187
imp 4188 89
imp 521 4189
imp 4190 89
imp 4182 4191
imp 4192 89
imp 4193 389
all 4194
imp 3863 4195
imp 4180 4196
* 237 132
+ 4198 69
= 4199 805
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
= 1 264
imp 493 4207
= 546 4198
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
imp 231 4213
imp 4214 89
imp 521 4215
imp 4216 89
imp 4208 4217
imp 4218 89
imp 4219 544
all 4220
imp 191 4221
imp 4206 4222
all 4223
spec 830 59 1101
spec 4224 51 4225
spec 4197 346 4226
+ 264 960
= 4228 962
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
+ 2668 347
= 3023 4236
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
refl 59
law 4244
+ 2434 347
= 4228 4246
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 969 4253
imp 3626 4254
= 2935 3612
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
+ 888 960
= 4263 4246
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 969 4270
imp 4262 4271
all 4272
+ 753 960
= 4274 3515
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
* 753 117
+ 4282 960
+ 151 347
= 4283 4284
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 969 4291
imp 4281 4292
all 4293
all 4294
= 2935 3515
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
= 4263 4284
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 969 4309
imp 4302 4310
all 4311
all 4312
all 4313
spec 903 346 1101
spec 4314 5 4315
spec 4295 51 4316
spec 4273 1 4317
spec 4255 51 4318
spec 3650 1 1101
mp 916 4320 1101
subst 3576 1 51 4321 3704
mp 3626 1101 4322
intro 4323
gen 4324
mp 3632 3637 4325
intro 4326
dne 4327
mp 3619 4319 4328
spec 917 1 1101
mp 388 4330 1101
subst 2876 1 51 4331 3767
mp 3619 1101 4332
intro 4333
gen 4334
mp 3722 3724 4335
intro 4336
dne 4337
mp 3719 4329 4338
subst 4243 59 59 4245 4339
subst 4235 2668 51 2697 4340
mp 4172 4227 4341
mp 3843 4342 3921
intro 4343
intro 4344
gen 4345
gen 4346
mp 937 4164 4347
intro 4348
+ 264 754
= 4350 890
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
+ 264 756
= 889 4358
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
* 753 132
+ 4366 3180
+ 4198 3182
= 4367 4368
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
+ 4198 3180
+ 17 3182
= 4376 4377
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
= 4367 4377
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 4384 4391
imp 4375 4392
* 3179 237
v n8
* 4395 5
+ 4394 4396
* 4395 1
+ 117 4398
= 4397 4399
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
+ 117 4396
+ 17 4398
= 4407 4408
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
= 4397 4408
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4415 4422
imp 4406 4423
all 4424
v n9
* 4426 5
+ 132 4427
* 4426 1
+ 117 4429
= 4428 4430
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
+ 117 4427
+ 17 4429
= 4438 4439
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
= 4428 4439
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4446 4453
imp 4437 4454
all 4455
all 4456
spec 689 132 1101
spec 4457 153 4458
spec 4425 69 4459
spec 4393 70 4460
+ 3191 3180
* 237 17
+ 4463 3182
= 4462 4464
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 3429 4471
+ 3179 4396
= 4473 4399
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
* 3179 17
+ 4481 4396
+ 499 4398
= 4482 4483
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4480 4490
all 4491
+ 151 4427
+ 499 4429
= 4493 4494
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4437 4501
all 4502
all 4503
spec 861 132 1101
spec 4504 117 4505
spec 4492 17 4506
spec 4472 5 4507
mp 764 4508 1101
mp 4365 4461 4509
+ 132 3180
+ 117 3182
= 4511 4512
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
+ 863 3180
+ 865 3182
= 4520 4521
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4519 4528
+ 237 4396
= 4530 4399
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
* 17 237
+ 4538 4396
+ 865 4398
= 4539 4540
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4537 4547
all 4548
+ 863 4427
+ 865 4429
= 4550 4551
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4437 4558
all 4559
all 4560
spec 877 132 1101
spec 4561 5 4562
spec 4549 1 4563
spec 4529 17 4564
mp 887 4565 1101
mp 4357 4510 4566
intro 4567
intro 4568
gen 4569
gen 4570
gen 4571
gen 4572
gen 4573
mp 904 4349 4574
intro 4575
* 117 237
+ 4577 754
* 117 132
+ 4579 756
= 4578 4580
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
* 132 753
+ 4588 3180
* 132 237
+ 4590 3182
= 4589 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
* 753 499
+ 4577 4599
= 4600 4580
imp 4601 89
all 4602
imp 4603 89
spec 4596 69 1101
* 237 69
+ 863 4606
* 237 70
+ 865 4608
= 4607 4609
spec 4602 70 1101
= 4600 1
* 17 604
* 117 3201
= 4614 1
* 17 605
* 117 3205
= 4617 1
* 1 4538
+ 4619 865
* 753 153
+ 4579 4621
= 1 4622
= 4622 1
+ 865 4619
+ 4579 1
+ 1 4579
= 4626 4627
spec 15 865 1101
spec 4628 4619 4629
= 4622 4626
= 4621 1
* 237 2741
* 753 3997
= 4634 1
* 1 4463
* 5 4282
= 4637 59
spec 3258 17 3259
refl 4636
law 4640
subst 4638 4463 4538 4639 4641
* 3208 17
* 3215 1
* 5 756
= 4644 4645
spec 86 1 1101
spec 85 237 4647
spec 4646 17 4648
* 595 17
* 754 117
= 4651 4018
refl 4650
law 4653
subst 4652 595 3208 3260 4654
= 1 4651
* 754 1
* 753 59
= 4657 4658
* 3180 1
* 3179 59
= 4660 4661
all 4662
spec 86 237 1101
spec 4663 1 4664
spec 4659 17 4665
subst 4656 4650 4633 4666 4654
subst 4635 4650 4643 4655 4667
subst 4635 4643 4636 4649 4668
subst 4635 4636 4619 4642 4669
= 4621 756
refl 4608
law 4672
subst 4671 70 2741 4021 4673
subst 4632 4633 4619 4670 4674
refl 4609
law 4676
subst 4631 4608 4619 4675 4677
subst 4624 4625 4620 4630 4678
subst 4623 4609 4620 4679 4677
* 17 3218
* 117 3274
= 4682 1
* 17 3208
+ 4684 865
* 117 3215
+ 4686 4579
= 4687 4627
= 4686 1
* 2741 237
* 3997 1
* 5 304
= 4691 4692
spec 85 17 4647
spec 4693 237 4694
* 70 237
* 153 753
= 4697 3257
refl 4696
law 4699
subst 4698 70 2741 4021 4700
= 1 4697
* 153 1
* 117 59
= 4703 4704
* 274 1
* 132 59
= 4706 4707
all 4708
spec 86 17 1101
spec 4709 1 4710
spec 4705 237 4711
subst 4702 4696 4684 4712 4700
subst 4689 4696 4690 4701 4713
subst 4689 4690 4619 4695 4714
refl 4685
law 4716
subst 4688 4684 4619 4715 4717
* 117 3220
+ 4686 304
= 4719 4720
spec 4034 3208 4035
spec 4721 117 4722
subst 4683 4685 4620 4718 4723
= 4617 304
refl 4616
law 4726
subst 4725 605 3218 3303 4727
subst 4618 4681 4620 4724 4728
subst 4618 4620 4609 4680 4729
= 4614 304
refl 4613
law 4732
subst 4731 604 605 1101 4733
subst 4615 4616 4609 4730 4734
* 5 4538
+ 4736 863
= 1 4614
* 17 3317
* 117 3320
= 4740 1
* 17 3314
+ 4742 863
* 117 3319
+ 4744 4577
+ 1 4577
= 4745 4746
= 4744 1
* 4090 237
* 865 1
* 17 304
= 4750 4751
all 4705
spec 86 5 1101
spec 4753 17 4754
spec 4752 237 4755
* 69 237
* 499 753
= 4758 3257
spec 4019 5 4020
refl 4757
law 4761
subst 4759 69 4090 4760 4762
= 1 4758
* 499 1
* 117 70
= 4765 4766
spec 4709 5 4710
spec 4767 237 4768
subst 4764 4757 4742 4769 4762
subst 4748 4757 4749 4763 4770
subst 4748 4749 4736 4756 4771
refl 4743
law 4773
subst 4747 4742 4736 4772 4774
* 117 3325
+ 4744 304
= 4776 4777
spec 4034 3314 4035
spec 4778 132 4779
subst 4741 4743 4737 4775 4780
subst 4731 604 3317 3356 4733
subst 4615 4739 4737 4781 4782
subst 4738 4613 4737 4783 4733
+ 863 4736
+ 4577 1
= 4786 4746
spec 15 863 1101
spec 4787 4736 4788
= 4600 4786
= 4599 1
* 237 4090
* 753 865
= 4793 1
* 5 4463
* 17 4282
= 4796 70
refl 4795
law 4798
subst 4797 4463 4538 4639 4799
* 3314 17
* 3319 1
* 17 756
= 4802 4803
spec 4753 237 4754
spec 4804 17 4805
* 592 17
* 3191 117
= 4808 4018
refl 4807
law 4810
subst 4809 592 3314 3352 4811
= 1 4808
* 3191 1
* 753 70
= 4814 4815
spec 4663 5 4664
spec 4816 17 4817
subst 4813 4807 4792 4818 4811
subst 4794 4807 4801 4812 4819
subst 4794 4801 4795 4806 4820
subst 4794 4795 4736 4800 4821
= 4599 756
refl 4606
law 4824
subst 4823 69 4090 4760 4825
subst 4791 4792 4736 4822 4826
refl 4607
law 4828
subst 4790 4606 4736 4827 4829
subst 4612 4785 4737 4789 4830
subst 4612 4737 4613 4784 4831
subst 4612 4613 4609 4735 4832
mp 4610 4611 4833
intro 4834
mp 4604 4605 4835
intro 4836
mp 4598 1101 4837
intro 4838
gen 4839
mp 608 1101 4840
intro 4841
dne 4842
mp 4587 1101 4843
intro 4844
gen 4845
mp 611 1101 4846
intro 4847
dne 4848
intro 4849
gen 4850
gen 4851
gen 4852
gen 4853
mp 878 4576 4854
intro 4855
+ 888 4599
= 4857 4358
imp 4858 89
all 4859
imp 4860 89
spec 4373 69 1101
+ 151 4606
+ 499 4608
= 4863 4864
spec 4859 70 1101
= 4857 1
* 604 17
* 3201 117
= 4869 1
* 605 17
* 3205 117
= 4872 1
+ 264 4621
= 1 4874
= 4874 1
+ 1 4621
= 4874 4877
* 1 132
= 439 4879
spec 66 117 1101
spec 4880 17 4881
refl 4864
law 4883
subst 4878 499 865 4882 4884
subst 4876 4609 4625 4678 4885
subst 4876 4625 4620 4630 4886
subst 4875 4864 4620 4887 4884
* 3218 17
* 3274 117
= 4890 1
+ 4643 499
* 3215 117
+ 4893 264
= 4894 1
+ 4619 499
* 117 753
* 5 4897
+ 4898 264
+ 4898 1
= 4899 4900
refl 4896
law 4902
subst 4901 499 865 4882 4903
+ 1 264
= 4894 4905
= 4893 1
subst 4907 4636 4619 4642 4649
refl 4892
law 4909
subst 4906 4643 4619 4908 4910
subst 4895 4896 4620 4904 4911
* 3274 1
+ 4644 439
= 4913 4914
* 3287 1
* 3286 1
+ 4917 59
= 4916 4918
all 4919
spec 80 3208 1101
spec 4920 117 4921
spec 4915 17 4922
subst 4891 4892 4620 4912 4923
= 4872 4018
refl 4871
law 4926
subst 4925 605 3218 3303 4927
subst 4873 4889 4620 4924 4928
subst 4873 4620 4864 4888 4929
= 4869 4018
refl 4868
law 4932
subst 4931 604 605 1101 4933
subst 4870 4871 4864 4930 4934
= 1 4869
* 3317 17
* 3320 117
= 4938 1
+ 4801 151
* 3319 117
+ 4941 888
= 4942 1
+ 4736 151
* 17 4897
+ 4945 888
+ 4945 1
= 4946 4947
= 595 3208
spec 66 132 1101
spec 4949 17 4950
refl 4944
law 4952
subst 4948 151 863 4951 4953
+ 1 888
= 4942 4955
= 4941 1
subst 4957 4795 4736 4800 4806
refl 4940
law 4959
subst 4956 4801 4736 4958 4960
subst 4943 4944 4737 4954 4961
* 3320 1
+ 4802 595
= 4963 4964
* 3339 1
* 3338 1
+ 4967 59
= 4966 4968
all 4969
spec 80 3314 1101
spec 4970 132 4971
spec 4965 17 4972
subst 4939 4940 4737 4962 4973
subst 4931 604 3317 3356 4933
subst 4870 4937 4737 4974 4975
subst 4936 4868 4737 4976 4933
+ 1 4599
= 4857 4978
refl 4863
law 4980
subst 4979 151 863 4951 4981
subst 4867 4607 4785 4830 4982
subst 4867 4785 4737 4789 4983
subst 4867 4737 4868 4977 4984
subst 4867 4868 4864 4935 4985
mp 4865 4866 4986
intro 4987
mp 4861 4862 4988
intro 4989
mp 4375 1101 4990
intro 4991
gen 4992
mp 608 1101 4993
intro 4994
dne 4995
mp 4365 1101 4996
intro 4997
gen 4998
mp 611 1101 4999
intro 5000
dne 5001
intro 5002
gen 5003
gen 5004
gen 5005
gen 5006
mp 862 4856 5007
intro 5008
imp 916 390
spec 392 5 1101
spec 5010 1 5011
mp 388 5012 1101
imp 196 3543
imp 3543 196
imp 5015 89
imp 5014 5016
= 347 117
imp 5018 89
all 5019
imp 5020 89
imp 196 5021
imp 5021 196
imp 5023 89
imp 5022 5024
imp 5025 89
imp 916 5026
= 70 132
imp 5028 89
all 5029
imp 5030 89
imp 196 5031
imp 5031 196
imp 5033 89
imp 5032 5034
imp 5035 89
imp 824 5036
all 5037
spec 802 5 1101
spec 5038 346 5039
spec 5027 1 5040
mp 388 5041 1101
mp 5014 1101 1101
intro 5043
intro 5044
mp 5017 5042 5045
intro 5046
dne 5047
mp 196 5048 1101
mp 3543 3568 5049
mp 945 1101 5050
intro 5051
mp 197 5013 5052
intro 5053
gen 5054
intro 5055
mp 843 1101 5056
= 0 51
= 221 51
imp 5059 89
all 5060
imp 5061 89
= 0 1
imp 5063 89
imp 225 5064
spec 194 0 1101
spec 5065 51 5066
spec 364 0 1101
mp 5062 5067 5068
imp 916 196
all 5070
imp 945 5071
imp 5071 945
imp 5073 89
imp 5072 5074
spec 838 5 1101
mp 5072 1101 1101
intro 5077
intro 5078
mp 5075 5076 5079
intro 5080
dne 5081
mp 945 5082 1101
spec 5070 1 5083
mp 388 5084 1101
refl 1
law 5086
subst 367 1 0 5085 5087
subst 5063 1 51 4331 5088
mp 5058 5069 5089
mp 89 1101 5090
intro 5091
gen 5092
mp 3722 3724 5093
intro 5094
dne 5095
intro 5096
intro 5097
mp 844 5057 5098
intro 5099
gen 5100
mp 848 5009 5101
intro 5102
+ 117 69
+ 0 70
= 5104 5105
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 557 196
all 5113
imp 225 5114
imp 5112 5115
spec 830 1 1101
spec 829 0 5117
spec 5116 346 5118
mp 3030 5119 3595
= 1325 346
spec 370 51 1101
mp 5121 5122 3912
intro 5123
mp 372 5120 5124
intro 5125
mp 834 1101 5126
spec 5070 1 1101
mp 388 5128 1101
subst 2876 1 0 5129 3767
mp 3514 1101 5130
intro 5131
gen 5132
mp 3722 3724 5133
intro 5134
dne 5135
mp 3030 3507 5136
mp 351 3506 5137
intro 5138
mp 835 5127 5139
intro 5140
gen 5141
mp 839 5103 5142
intro 5143
= 259 17
imp 5145 89
all 5146
imp 5147 89
= 174 132
imp 5149 89
all 5150
imp 5151 89
imp 498 109
imp 5152 5153
imp 677 5154
all 5155
spec 667 5 1101
spec 5156 1 5157
spec 665 17 5158
+ 237 153
= 5160 558
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
+ 753 439
= 438 5168
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
+ 753 274
= 5176 440
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5183 447
imp 5175 5184
+ 117 756
= 3205 5186
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
= 3205 880
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 887 5200
imp 5193 5201
all 5202
all 5203
spec 689 5 1101
spec 5204 1 5205
spec 687 117 5206
spec 5185 17 5207
imp 293 3677
= 323 237
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
imp 322 5214
imp 5215 89
imp 299 5216
imp 5217 89
imp 5209 5218
imp 5219 89
= 448 5168
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5220 5227
= 1 237
imp 493 5229
= 546 753
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
imp 231 5235
imp 5236 89
imp 521 5237
imp 5238 89
imp 5230 5239
imp 5240 89
+ 3179 304
= 422 5242
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5241 5249
all 5250
spec 568 117 1101
spec 5251 5 5252
spec 5228 1 5253
mp 824 5254 1101
mp 3760 5208 5255
mp 5167 5256 1101
mp 565 5159 5257
mp 821 1101 1101
intro 5259
intro 5260
mp 823 1101 5261
intro 5262
dne 5263
= 221 258
imp 5265 89
all 5266
imp 5267 89
= 221 235
imp 5269 89
all 5270
imp 5271 89
= 236 5
imp 5273 89
all 5274
imp 5275 89
imp 5276 225
imp 5272 5277
imp 113 225
imp 521 5279
all 5280
spec 130 51 1101
spec 5281 173 5282
spec 5278 5 5283
= 2 117
imp 5285 89
all 5286
imp 5287 89
imp 102 364
spec 180 0 1101
spec 5289 17 5290
spec 102 17 1101
mp 5288 5291 5292
mp 5268 5284 5293
mp 5148 5294 1101
mp 521 5264 5295
mp 231 1101 1101
intro 5297
intro 5298
mp 819 5296 5299
intro 5300
dne 5301
mp 231 5258 5302
mp 5148 5303 1101
intro 5304
gen 5305
intro 5306
intro 5307
gen 5308
gen 5309
gen 5310
mp 831 5144 5311
intro 5312
+ 132 153
= 5314 423
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
+ 0 439
= 448 5322
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 5329 411
spec 436 5 1101
spec 5330 17 5331
+ 237 274
= 5333 440
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
+ 17 592
= 5341 605
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 677 5348
all 5349
spec 459 5 1101
spec 5350 1 5351
spec 457 17 5352
+ 237 439
= 448 5354
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 334 5361
spec 3699 5 3700
spec 5362 1 5363
mp 557 5364 1101
mp 565 5353 5365
subst 5340 1 0 1101 5366
mp 5321 5332 5367
intro 5368
mp 795 1101 5369
imp 293 196
= 323 0
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
imp 322 5376
imp 5377 89
imp 299 5378
imp 5379 89
imp 5371 5380
imp 5381 89
imp 5382 89
all 5383
imp 787 89
all 5385
imp 5386 89
spec 578 0 1101
spec 5387 5 5388
= 117 0
imp 5390 196
= 221 132
imp 5392 89
all 5393
imp 5394 89
+ 439 5
= 5396 0
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
imp 498 5401
imp 5402 89
imp 5395 5403
imp 5404 89
imp 5391 5405
imp 5406 89
imp 5407 196
spec 789 17 1101
spec 5408 1 5409
mp 5382 5410 1101
= 5333 5322
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5418 109
imp 109 5418
imp 5420 89
imp 5419 5421
= 17 132
imp 5390 5423
= 259 132
imp 5425 89
all 5426
imp 5427 89
+ 439 117
= 5429 237
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
imp 5428 5434
imp 5435 89
imp 5395 5436
imp 5437 89
imp 5424 5438
imp 5439 89
+ 753 592
+ 0 595
= 5441 5442
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5449 281
imp 281 5449
imp 5451 89
imp 5450 5452
imp 5453 89
imp 5407 5454
imp 5440 5455
= 5 237
imp 718 5457
= 728 753
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
imp 727 5463
imp 5464 89
imp 723 5465
imp 5466 89
imp 5458 5467
imp 5468 89
imp 718 196
= 741 0
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
imp 273 5475
imp 5476 89
imp 723 5477
imp 5478 89
imp 5470 5479
imp 5480 89
+ 3179 754
+ 0 756
= 5482 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 5490 109
imp 109 5490
imp 5492 89
imp 5491 5493
imp 5494 89
imp 5481 5495
imp 5469 5496
all 5497
= 237 0
= 5 753
imp 5499 5500
= 221 753
imp 5502 89
all 5503
imp 5504 89
= 174 753
imp 5506 89
all 5507
imp 5508 89
+ 756 17
= 5510 3179
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
imp 5509 5515
imp 5516 89
imp 5505 5517
imp 5518 89
imp 5501 5519
imp 5520 89
imp 5499 544
= 7 753
imp 5523 89
all 5524
imp 5525 89
+ 756 5
= 5527 117
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
imp 5526 5532
imp 5533 89
imp 5505 5534
imp 5535 89
imp 5522 5536
imp 5537 89
+ 4395 3180
+ 132 3182
= 5539 5540
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5547 109
imp 109 5547
imp 5549 89
imp 5548 5550
imp 5551 89
imp 5538 5552
imp 5521 5553
all 5554
all 5555
= 753 0
imp 5557 294
= 221 3179
imp 5559 89
all 5560
imp 5561 89
= 174 3179
imp 5563 89
all 5564
imp 5565 89
+ 3182 17
= 5567 132
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
imp 5566 5572
imp 5573 89
imp 5562 5574
imp 5575 89
imp 5558 5576
imp 5577 89
imp 5557 544
= 7 3179
imp 5580 89
all 5581
imp 5582 89
+ 3182 5
= 5584 117
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
imp 5583 5589
imp 5590 89
imp 5562 5591
imp 5592 89
imp 5579 5593
imp 5594 89
+ 132 4398
= 4530 5596
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 5603 109
imp 109 5603
imp 5605 89
imp 5604 5606
imp 5607 89
imp 5595 5608
imp 5578 5609
all 5610
all 5611
all 5612
spec 775 17 1101
spec 5613 117 5614
spec 5556 0 5615
spec 5498 5 5616
spec 5456 1 5617
mp 316 5618 1101
mp 5382 5619 1101
mp 5419 1101 1101
intro 5621
intro 5622
mp 5422 5620 5623
intro 5624
dne 5625
= 304 132
imp 5627 89
all 5628
imp 5629 89
= 439 5
imp 5631 89
all 5632
imp 5633 89
= 5341 5442
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 5634 5641
spec 624 17 1101
spec 5642 117 5643
mp 5630 5644 1101
mp 5418 5626 5645
subst 281 1 0 5411 5646
mp 493 1101 5647
intro 5648
gen 5649
mp 5384 5389 5650
intro 5651
dne 5652
intro 5653
mp 796 5370 5654
intro 5655
intro 5656
gen 5657
gen 5658
gen 5659
mp 803 5313 5660
intro 5661
= 0 0
imp 493 5663
+ 70 0
= 5665 0
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
imp 521 5670
imp 5671 89
imp 521 5672
imp 5673 89
imp 5664 5674
imp 5675 89
= 305 0
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
imp 303 5681
imp 5682 89
imp 299 5683
imp 5684 89
imp 494 5685
imp 5686 89
imp 5382 109
imp 5687 5688
imp 5390 493
+ 439 17
= 5691 0
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
imp 5152 5696
imp 5697 89
imp 5395 5698
imp 5699 89
imp 5690 5700
imp 5701 89
imp 5407 109
imp 5702 5703
all 5704
all 5689
all 5706
spec 339 0 1101
spec 5707 5 5708
spec 5705 1 5709
spec 5689 0 5710
mp 787 5711 1101
refl 0
law 5713
intro 5714
mp 5664 1101 5715
mp 521 1101 1101
* 5 0
+ 5718 0
= 5719 0
spec 5667 0 1101
* 17 0
+ 5722 0
= 5723 1
+ 0 0
add0 0
law 5726
= 5723 3913
mul0 5
law 5729
refl 5719
law 5731
subst 5728 5718 0 5730 5732
subst 5724 5725 0 5727 5733
mp 5720 5721 5734
intro 5735
mp 5669 5717 5736
intro 5737
intro 5738
mp 5673 5716 5739
intro 5740
mp 5676 5712 5741
intro 5742
gen 5743
gen 5744
mp 790 5662 5745
intro 5746
imp 718 89
= 4511 4377
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
= 259 753
imp 5756 89
all 5757
imp 5758 89
imp 5526 281
imp 5759 5760
imp 5755 5761
imp 5583 109
imp 5566 5763
imp 4415 5764
all 5765
spec 667 132 1101
spec 5766 5 5767
spec 5762 1 5768
= 755 880
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
+ 237 756
= 879 5777
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
+ 753 3182
= 4511 5785
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
= 3421 4377
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5799 5755
imp 5792 5800
= 4530 4408
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 4415 5808
imp 4537 5809
all 5810
spec 4457 5 4458
spec 5811 117 5812
spec 5801 1 5813
imp 5499 3677
= 5527 237
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
imp 5526 5820
imp 5821 89
imp 5505 5822
imp 5823 89
imp 5815 5824
imp 5825 89
+ 17 3180
= 5827 5785
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 5826 5834
spec 5251 132 5252
spec 5835 5 5836
mp 739 5837 1101
mp 5784 5814 5838
+ 237 3180
= 5840 4377
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 5847 5799
imp 3429 5848
= 4473 4408
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 4415 5856
imp 4480 5857
all 5858
spec 4457 117 4458
spec 5859 17 5860
spec 5849 1 5861
mp 764 5862 1101
+ 17 754
= 5864 757
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
+ 117 3180
= 5872 4377
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
= 5827 4512
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 5879 5886
+ 17 4396
= 5888 4399
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 4415 5895
all 5896
spec 459 132 1101
spec 5897 1 5898
spec 5887 17 5899
imp 5499 317
= 5527 132
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
imp 5526 5906
imp 5907 89
imp 5505 5908
imp 5909 89
imp 5901 5910
imp 5911 89
= 5827 3422
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 5912 5919
spec 3699 132 3700
spec 5920 1 5921
mp 752 5922 1101
mp 5871 5900 5923
mp 5200 5863 5924
mp 5776 5839 5925
mp 887 5769 5926
mp 736 1101 1101
intro 5928
intro 5929
mp 738 1101 5930
intro 5931
dne 5932
= 0 132
imp 5934 89
= 2 237
imp 5936 89
all 5937
imp 5938 89
imp 5064 225
imp 102 5940
spec 215 0 1101
spec 5941 132 5942
spec 102 132 1101
mp 5939 5943 5944
subst 196 0 132 1101 5714
mp 718 1101 5946
intro 5947
mp 5935 5945 5948
mp 723 5933 5949
mp 727 1101 1101
intro 5951
intro 5952
mp 734 5950 5953
intro 5954
dne 5955
mp 727 5927 5956
mp 749 1101 1101
intro 5958
intro 5959
mp 751 1101 5960
intro 5961
dne 5962
mp 723 5963 5949
mp 273 1101 1101
intro 5965
intro 5966
mp 747 5964 5967
intro 5968
dne 5969
mp 273 5957 5970
mp 109 1101 5971
intro 5972
= 132 1
mp 740 1101 1101
intro 5975
intro 5976
mp 751 1101 5977
intro 5978
dne 5979
mp 718 5980 1101
subst 367 1 17 5981 5087
+ 237 701
+ 132 48
= 5983 5984
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
= 117 17
imp 5991 5992
imp 5992 5991
imp 5994 89
imp 5993 5995
+ 753 701
= 5997 703
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 6004 5974
imp 5974 6004
imp 6006 89
imp 6005 6007
imp 6008 89
spec 716 117 1101
spec 6009 17 6010
mp 5993 1101 1101
intro 6012
intro 6013
mp 5996 6011 6014
intro 6015
dne 6016
+ 753 69
+ 237 70
= 6018 6019
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
subst 6026 132 0 1101 1101
mp 5991 6017 6027
subst 5974 17 1 5982 6028
mp 719 1101 1101
intro 6030
intro 6031
mp 738 1101 6032
intro 6033
dne 6034
mp 718 6035 1101
subst 281 117 1 6029 6036
mp 109 1101 6037
intro 6038
mp 5748 5973 6039
intro 6040
dne 6041
intro 6042
mp 765 1101 6043
= 879 757
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
= 755 5186
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
= 3421 5540
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 5755 5799
imp 6065 6066
spec 5859 5 5860
spec 6067 17 6068
= 5827 5540
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
imp 5755 6076
spec 5897 5 5898
spec 6077 117 6078
mp 5784 6079 5838
mp 6058 6069 6080
refl 5
law 6082
subst 544 5 1 1101 6083
subst 5919 1 5 6084 5923
mp 6051 6081 6085
intro 6086
mp 766 6044 6087
intro 6088
intro 6089
intro 6090
gen 6091
gen 6092
gen 6093
gen 6094
gen 6095
mp 776 5747 6096
intro 6097
* 0 17
+ 132 6099
= 6100 1
= 702 1
+ 17 0
add0 17
law 6104
= 702 118
spec 49 1 1101
refl 703
law 6108
subst 6106 48 0 6107 6109
subst 6102 6103 17 6105 6110
subst 6101 703 17 6111 1101
= 1 6100
+ 117 0
add0 117
law 6115
= 6100 133
spec 49 5 1101
refl 702
law 6119
subst 6117 701 0 6118 6120
subst 6101 6114 117 6116 6121
subst 6113 702 117 6122 6120
subst 5974 702 17 6112 6123
mp 5992 1101 6124
intro 6125
gen 6126
mp 706 1101 6127
intro 6128
dne 6129
mp 37 1101 6130
intro 6131
gen 6132
mp 709 1101 6133
intro 6134
dne 6135
intro 6136
mp 711 1101 6137
+ 132 701
= 6139 703
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
+ 17 701
= 6147 703
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
spec 699 0 1101
spec 6154 5 6155
subst 6146 5 1 1101 6156
intro 6157
mp 712 6138 6158
intro 6159
gen 6160
gen 6161
mp 717 6098 6162
intro 6163
+ 5 5722
+ 5 70
= 6165 6166
imp 6167 89
all 6168
imp 6169 89
spec 696 0 1101
+ 1 5718
= 6172 6172
spec 6168 0 1101
refl 6172
law 6175
mp 6173 6174 6176
intro 6177
mp 6170 6171 6178
intro 6179
gen 6180
gen 6181
mp 700 6164 6182
intro 6183
= 5840 5540
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
all 6189
+ 237 4398
= 4473 6191
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
+ 4395 4427
+ 753 4429
= 6199 6200
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
* 4395 138
+ 3179 6208
= 6209 6191
imp 6210 89
all 6211
imp 6212 89
spec 6205 140 1101
* 3179 140
+ 753 6215
* 3179 25
+ 132 6217
= 6216 6218
spec 6211 25 1101
= 6209 1
+ 3445 3180
* 4395 132
+ 3179 6223
* 4395 17
+ 6224 6225
= 6226 1
+ 237 4481
+ 6228 3180
* 4395 117
+ 753 6230
+ 6231 6225
= 6232 1
+ 5840 4481
+ 753 6225
+ 6235 6230
= 6236 1
+ 5540 4481
+ 4530 6230
= 6239 1
* 1 3179
+ 3286 132
+ 6241 6242
* 4395 140
+ 237 6244
= 1 6245
= 6245 1
+ 6241 3286
+ 132 6248
* 5 4395
* 117 4395
+ 6250 6251
+ 237 6252
= 6253 1
+ 132 3286
+ 6241 6255
+ 237 6251
+ 6250 6257
+ 6250 1
= 6258 6259
spec 3329 3286 3330
refl 6256
law 6262
subst 6260 6255 6242 6261 6263
+ 237 6259
+ 6250 3327
= 6265 6266
+ 753 8
+ 753 1
+ 5 6269
= 6268 6270
all 6271
spec 34 132 1101
spec 6272 6241 6273
spec 6267 3286 6274
subst 6254 6256 6243 6264 6275
= 6245 3327
= 6244 1
* 3179 42
* 4395 653
= 6280 1
+ 3182 4481
+ 4396 6230
= 6283 1
+ 6241 4481
+ 6250 6230
= 6286 6259
* 1 4395
= 4398 6288
spec 66 3179 1101
spec 6289 17 6290
refl 6285
law 6292
subst 6287 4481 3286 6291 6293
+ 1 6230
= 6283 6295
spec 6289 1 6290
refl 6282
law 6298
subst 6296 3182 6241 6297 6299
subst 6284 6285 6248 6294 6300
* 4395 8
+ 4396 4398
= 6302 6303
* 4426 8
+ 4427 4429
= 6305 6306
all 6307
spec 74 3179 1101
spec 6308 1 6309
spec 6304 17 6310
subst 6281 6282 6248 6301 6311
= 6244 4398
= 118 3296
spec 15 17 1101
spec 6314 1 6315
refl 6217
law 6317
subst 6313 25 42 6316 6318
subst 6278 6279 6248 6312 6319
refl 6218
law 6321
subst 6277 6217 6248 6320 6322
subst 6247 6249 6243 6276 6323
subst 6246 6218 6243 6324 6322
+ 6241 132
+ 6326 3286
+ 6250 237
+ 6328 6251
= 6329 1
+ 6328 1
= 6331 6266
* 17 4426
+ 6333 5
+ 6334 1
+ 6333 8
= 6335 6336
all 6337
spec 23 6241 1101
spec 6338 132 6339
spec 6332 3286 6340
subst 6330 6256 6243 6264 6341
+ 6326 4481
+ 6328 6230
= 6344 6331
refl 6343
law 6346
subst 6345 4481 3286 6291 6347
= 6239 6295
= 4530 1
+ 132 6241
spec 3329 6241 3330
= 4530 3327
refl 5540
law 6354
subst 6353 3182 6241 6297 6355
subst 6350 6351 6326 6352 6356
refl 6238
law 6358
subst 6349 5540 6326 6357 6359
subst 6240 6343 6327 6348 6360
subst 6240 6327 6243 6342 6361
subst 6240 6243 6218 6325 6362
= 6236 6295
refl 6234
law 6365
subst 6364 5840 5540 1101 6366
subst 6237 6238 6218 6363 6367
* 5 3179
+ 3286 237
+ 6369 6370
= 1 6236
+ 6369 237
+ 6373 3286
* 17 4395
+ 6375 753
+ 6376 6251
= 6377 1
+ 237 3286
+ 6369 6379
+ 753 6251
+ 6375 6381
+ 6375 1
= 6382 6383
+ 1 753
= 6269 6385
spec 15 237 1101
spec 6386 3286 6387
refl 6380
law 6389
subst 6384 6379 6370 6388 6390
+ 6376 1
+ 6375 6269
= 6392 6393
* 117 4426
+ 6395 5
+ 6396 1
+ 6395 8
= 6397 6398
all 6399
spec 23 6369 1101
spec 6400 237 6401
spec 6394 3286 6402
subst 6378 6380 6371 6391 6403
+ 6373 4481
+ 6376 6230
= 6406 6392
refl 6405
law 6408
subst 6407 4481 3286 6291 6409
= 6235 1
+ 237 6369
spec 6386 6369 6387
= 6235 6269
spec 6289 5 6290
refl 5840
law 6416
subst 6414 3180 6369 6415 6417
subst 6411 6412 6373 6413 6418
subst 6364 5840 6373 6419 6366
subst 6237 6405 6374 6410 6420
subst 6237 6374 6371 6404 6421
subst 6372 6234 6371 6422 6366
+ 6370 6369
+ 6251 753
+ 6425 6375
= 6426 1
+ 3286 6373
+ 6251 6383
+ 6251 1
+ 6375 6430
= 6429 6431
* 132 4426
+ 6433 8
+ 6433 1
+ 5 6435
= 6434 6436
all 6437
spec 34 3286 1101
spec 6438 6369 6439
spec 6432 237 6440
+ 3286 6412
+ 753 6375
+ 6251 6443
= 6444 6430
refl 6442
law 6446
subst 6445 6412 6373 6413 6447
+ 6425 1
+ 6251 6269
= 6449 6450
+ 6433 5
+ 6452 1
= 6453 6434
all 6454
spec 23 3286 1101
spec 6455 237 6456
spec 6451 6369 6457
subst 6427 6442 6428 6448 6458
subst 6427 6428 6371 6441 6459
+ 6370 3180
+ 6425 6225
= 6462 6449
refl 6461
law 6464
subst 6463 3180 6369 6415 6465
+ 1 6225
= 6232 6467
= 6231 1
= 6231 6269
refl 6228
law 6471
subst 6470 4481 3286 6291 6472
subst 6469 6379 6370 6388 6473
refl 6229
law 6475
subst 6468 6228 6370 6474 6476
subst 6233 6461 6424 6466 6477
subst 6233 6424 6371 6460 6478
subst 6233 6371 6234 6423 6479
subst 6233 6234 6218 6368 6480
= 6226 6467
refl 6222
law 6483
subst 6482 3445 6228 1101 6484
subst 6227 6229 6218 6481 6485
+ 3338 753
+ 6369 6487
= 1 6226
+ 6487 6369
* 132 4395
+ 6491 3179
+ 6492 6375
= 6493 1
+ 6369 753
+ 3338 6495
+ 6491 6383
+ 6491 1
+ 6375 6498
= 6497 6499
* 237 4426
+ 6501 8
+ 6501 1
+ 5 6503
= 6502 6504
all 6505
spec 34 3338 1101
spec 6506 6369 6507
spec 6500 753 6508
+ 753 6369
+ 3338 6510
+ 3179 6375
+ 6491 6512
= 6513 6498
+ 3179 1
+ 1 3179
= 6515 6516
spec 15 753 1101
spec 6517 6369 6518
refl 6511
law 6520
subst 6514 6510 6495 6519 6521
+ 6492 1
+ 6491 6515
= 6523 6524
+ 6501 5
+ 6526 1
= 6527 6502
all 6528
spec 23 3338 1101
spec 6529 753 6530
spec 6525 6369 6531
subst 6494 6511 6496 6522 6532
subst 6494 6496 6488 6509 6533
+ 6487 3180
+ 6492 6225
= 6536 6523
refl 6535
law 6538
subst 6537 3180 6369 6415 6539
= 6224 1
+ 753 3338
spec 6517 3338 6518
= 6224 6515
spec 6289 117 6290
refl 3445
law 6546
subst 6544 3444 3338 6545 6547
subst 6541 6542 6487 6543 6548
subst 6482 3445 6487 6549 6484
subst 6227 6535 6490 6540 6550
subst 6227 6490 6488 6534 6551
subst 6489 6222 6488 6552 6484
+ 6369 3338
+ 753 6554
+ 6375 6491
+ 3179 6556
= 6557 1
+ 6369 6542
+ 3179 6491
+ 6375 6560
= 6561 6383
refl 6559
law 6563
subst 6562 6542 6487 6543 6564
+ 3179 6383
+ 6375 6515
= 6566 6567
+ 4395 8
+ 4395 1
+ 5 6570
= 6569 6571
all 6572
spec 34 753 1101
spec 6573 6369 6574
spec 6568 3338 6575
subst 6558 6559 6488 6565 6576
= 6209 6515
= 6208 1
* 3179 653
* 4395 591
= 6581 1
+ 3180 3444
+ 6225 6223
= 6584 1
+ 6369 3444
+ 6375 6223
= 6587 6383
refl 6586
law 6589
subst 6588 3444 3338 6545 6590
+ 1 6223
= 6584 6592
refl 6583
law 6594
subst 6593 3180 6369 6415 6595
subst 6585 6586 6554 6591 6596
* 4395 25
+ 6225 4398
= 6598 6599
spec 6308 5 6309
spec 6600 117 6601
subst 6582 6583 6554 6597 6602
= 6208 4398
spec 3237 5 3238
refl 6215
law 6606
subst 6604 140 653 6605 6607
subst 6579 6580 6554 6603 6608
refl 6216
law 6610
subst 6578 6215 6554 6609 6611
subst 6221 6555 6488 6577 6612
subst 6221 6488 6222 6553 6613
subst 6221 6222 6218 6486 6614
mp 6219 6220 6615
intro 6616
mp 6213 6214 6617
intro 6618
mp 6207 1101 6619
intro 6620
gen 6621
mp 6187 1101 6622
intro 6623
dne 6624
mp 6198 1101 6625
intro 6626
gen 6627
mp 6190 1101 6628
intro 6629
dne 6630
mp 6065 1101 6631
intro 6632
gen 6633
mp 608 1101 6634
intro 6635
dne 6636
mp 6058 1101 6637
intro 6638
gen 6639
mp 611 1101 6640
intro 6641
dne 6642
intro 6643
intro 6644
gen 6645
gen 6646
gen 6647
gen 6648
mp 690 6184 6649
intro 6650
= 8 117
imp 6652 89
all 6653
imp 6654 89
imp 6655 281
imp 126 6656
spec 219 5 1101
spec 6657 1 6658
+ 5 132
= 259 6660
imp 6661 89
all 6662
imp 6663 89
imp 6664 126
imp 684 6665
+ 5 237
= 174 6667
imp 6668 89
all 6669
imp 6670 89
imp 6671 113
imp 887 6672
all 6673
spec 661 17 1101
spec 6674 5 6675
spec 6666 1 6676
mp 447 6677 1101
= 118 653
imp 6679 89
all 6680
imp 6681 89
= 133 5
imp 6683 89
all 6684
imp 6685 89
= 259 5
imp 6687 89
all 6688
imp 6689 89
imp 6686 6690
imp 5428 6691
= 236 17
imp 6693 89
all 6694
imp 6695 89
imp 113 5276
imp 6696 6697
all 6698
spec 130 6 1101
spec 6699 17 6700
spec 6692 42 6701
mp 303 6702 1101
spec 6680 1 1101
mp 2522 6704 6316
intro 6705
mp 6682 6703 6706
mp 657 6678 6707
mp 113 6659 6708
= 7 594
imp 6710 89
all 6711
imp 6712 89
= 174 6660
imp 6714 89
all 6715
imp 6716 89
imp 6717 113
imp 677 6718
spec 6674 1 6675
spec 6719 5 6720
+ 132 595
= 5341 6722
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
imp 684 6729
= 5864 5186
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 887 6737
all 6738
spec 459 17 1101
spec 6739 5 6740
spec 6730 1 6741
mp 447 6742 1101
mp 456 6721 6743
= 118 594
imp 6745 89
all 6746
imp 6747 89
imp 6686 191
imp 5152 6749
+ 5 17
imp 113 6690
imp 5148 6752
all 6753
spec 130 198 1101
spec 6754 17 6755
spec 6750 6751 6756
mp 322 6757 1101
= 18 6751
spec 6746 5 1101
spec 6314 5 6315
mp 6759 6760 6761
intro 6762
mp 6748 6758 6763
mp 6713 6744 6764
mp 209 6709 6765
intro 6766
intro 6767
intro 6768
gen 6769
gen 6770
gen 6771
mp 668 6651 6772
intro 6773
= 174 17
imp 6775 89
all 6776
imp 6777 89
spec 186 5 1101
+ 653 1
= 6780 17
imp 6781 89
all 6782
imp 6783 89
= 259 591
imp 6785 89
all 6786
imp 6787 89
+ 591 1
= 6789 5
imp 6790 89
all 6791
imp 6792 89
imp 6793 6690
imp 6788 6794
spec 6699 42 6700
spec 6795 5 6796
mp 657 6797 1101
imp 191 6793
imp 677 6799
+ 17 237
+ 6801 1
= 6802 5
imp 6803 89
all 6804
imp 6805 89
imp 191 6806
imp 887 6807
all 6808
spec 651 17 1101
spec 6809 1 6810
spec 6800 5 6811
mp 456 6812 6743
imp 126 89
imp 6814 322
spec 233 5 1101
spec 6815 1 6816
mp 205 6817 1101
mp 231 6813 6818
mp 6784 6798 6819
mp 6778 6779 6820
intro 6821
dne 6822
intro 6823
intro 6824
gen 6825
gen 6826
gen 6827
mp 662 6774 6828
intro 6829
= 25 173
imp 6831 89
all 6832
imp 6833 89
= 118 258
imp 6835 89
all 6836
imp 6837 89
imp 6690 126
imp 6838 6839
= 133 17
imp 6841 89
all 6842
imp 6843 89
imp 113 6686
imp 6844 6845
all 6846
spec 130 5 1101
spec 6847 6 6848
spec 6840 1 6849
spec 107 5 1101
mp 6834 6850 6851
mp 191 6852 1101
= 3243 17
imp 6854 89
all 6855
imp 6856 89
= 164 17
imp 6858 89
all 6859
imp 6860 89
= 3243 140
imp 6862 89
all 6863
imp 6864 89
+ 132 237
+ 6866 1
= 6867 138
imp 6868 89
all 6869
imp 6870 89
= 139 5
imp 6872 89
all 6873
imp 6874 89
= 6867 5
imp 6876 89
all 6877
imp 6878 89
imp 6875 6879
imp 6871 6880
+ 237 753
+ 6882 1
= 6883 17
imp 6884 89
all 6885
imp 6886 89
= 6883 5
imp 6888 89
all 6889
imp 6890 89
imp 113 6891
imp 6887 6892
all 6893
spec 130 594 1101
spec 6894 25 6895
spec 6881 5 6896
= 118 117
imp 6898 89
all 6899
imp 6900 89
= 133 132
imp 6902 89
all 6903
imp 6904 89
= 3327 5
imp 6906 89
all 6907
imp 6908 89
= 6867 3246
imp 6910 89
all 6911
imp 6912 89
imp 6909 6913
imp 6905 6914
= 3327 237
imp 6916 89
all 6917
imp 6918 89
+ 2926 1
+ 237 5
= 6920 6921
imp 6922 89
all 6923
imp 6924 89
imp 113 6925
imp 6919 6926
all 6927
= 6269 117
imp 6929 89
all 6930
imp 6931 89
+ 753 17
+ 6933 1
= 6934 140
imp 6935 89
all 6936
imp 6937 89
imp 113 6938
imp 6932 6939
all 6940
all 6941
spec 149 17 1101
spec 6942 17 6943
spec 6928 117 6944
spec 6915 1 6945
spec 97 17 1101
mp 6901 6946 6947
= 595 5
imp 6949 89
all 6950
imp 6951 89
imp 197 6909
imp 6952 6953
spec 589 117 1101
spec 6954 1 6955
+ 138 595
= 604 6957
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 6964 5634
imp 5634 6964
imp 6966 89
imp 6965 6967
+ 2926 756
= 755 6969
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6976 6952
imp 6952 6976
imp 6978 89
imp 6977 6979
imp 6980 89
+ 626 3182
= 5872 6982
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
= 756 5
imp 6990 89
all 6991
imp 6992 89
imp 6989 6993
imp 6993 6989
imp 6995 89
imp 6994 6996
imp 6997 89
all 6998
spec 641 117 1101
spec 6999 17 7000
spec 6981 1 7001
mp 6965 1101 1101
intro 7003
intro 7004
mp 6968 7002 7005
intro 7006
dne 7007
= 1 140
refl 25
law 7010
subst 7009 25 5 1101 7011
subst 5776 5 25 7012 1101
mp 6964 7008 7013
mp 5634 6956 7014
mp 197 7015 1101
mp 6686 6948 7016
mp 6865 6897 7017
= 140 1
imp 7019 6875
spec 115 25 1101
spec 7020 5 7021
mp 110 7022 1101
mp 6861 7018 7023
intro 7024
= 117 1
imp 7026 89
imp 5276 7027
spec 194 17 1101
spec 7028 5 7029
mp 5148 7030 1101
= 6114 1
= 6114 118
subst 367 1 0 1101 5087
refl 6103
law 7035
subst 7033 0 1 7034 7036
subst 7032 25 5 1101 7037
= 1 6114
subst 7039 6103 17 6105 7036
subst 7026 6103 5 7038 7040
mp 37 7031 7041
intro 7042
mp 197 7025 7043
mp 6857 1101 7044
intro 7045
gen 7046
mp 112 6853 7047
intro 7048
dne 7049
intro 7050
intro 7051
gen 7052
gen 7053
gen 7054
mp 652 6830 7055
intro 7056
imp 5641 5634
spec 436 17 1101
spec 7058 1 7059
+ 626 274
+ 6114 439
= 7061 7062
imp 7063 89
all 7064
imp 7065 89
imp 7066 89
all 7067
imp 7068 89
+ 594 592
+ 6103 595
= 7070 7071
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
= 669 5442
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
imp 7078 7085
+ 591 754
+ 594 756
= 7087 7088
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7095 5193
all 7096
+ 591 3180
+ 594 3182
= 7098 7099
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
imp 7106 4519
all 7107
all 7108
spec 616 17 1101
spec 7109 1 7110
spec 7097 0 7111
spec 7086 5 7112
+ 2967 592
= 7114 670
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
all 7119
imp 7120 89
+ 5 0
= 1 6103
add0 5
law 7124
refl 7122
law 7126
subst 7123 7122 5 7125 7127
refl 8
law 7129
spec 6730 8 6741
mp 634 7131 1101
subst 6729 8 8 7130 7132
subst 7121 5 7122 7128 7133
mp 7069 7113 7134
mp 5329 7060 7135
intro 7136
mp 635 1101 7137
= 7061 449
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
+ 2967 595
= 5341 7146
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 7121 7153
spec 6739 8 6740
spec 7154 5 7155
+ 132 0
+ 7157 595
= 5341 7158
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
all 7163
imp 7164 89
imp 7085 7078
imp 5193 7095
all 7167
imp 4519 7106
all 7169
all 7170
spec 621 17 1101
spec 7171 1 7172
spec 7168 0 7173
spec 7166 5 7174
spec 5642 1 5643
mp 411 7176 1101
mp 5329 7175 7177
subst 7165 8 8 7130 7178
subst 7121 7122 5 7125 7179
mp 7145 7156 7180
intro 7181
mp 636 7138 7182
intro 7183
gen 7184
gen 7185
gen 7186
mp 642 7057 7187
intro 7188
= 438 5322
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
* 117 0
+ 17 7197
= 7198 423
imp 7199 89
all 7200
imp 7201 89
spec 7194 0 1101
= 6165 5105
spec 7200 1 1101
= 7198 1
= 153 1
+ 0 153
= 1 7208
= 7208 1
+ 0 2741
spec 3 2741 1101
= 7208 2
refl 5105
law 7214
subst 7213 70 2741 4021 7215
subst 7210 7211 2741 7212 7216
subst 7209 5105 2741 7217 7215
subst 7207 2741 5105 7218 4021
refl 70
law 7220
subst 3938 70 5 1101 7221
subst 281 70 5105 7219 7222
= 7198 25
mul0 17
law 7225
refl 6165
law 7227
subst 7224 5722 0 7226 7228
subst 7206 7122 5 7125 7229
subst 7206 5 5105 7223 7230
mp 7204 7205 7231
intro 7232
mp 7202 7203 7233
intro 7234
mp 7196 1101 7235
intro 7236
gen 7237
mp 433 1101 7238
intro 7239
dne 7240
intro 7241
gen 7242
gen 7243
mp 625 7189 7244
intro 7245
+ 3361 754
+ 3214 756
= 7247 7248
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
all 7253
imp 7254 89
+ 132 753
+ 7256 3180
+ 6866 3182
= 7257 7258
imp 7259 89
all 7260
imp 7261 89
imp 7262 89
all 7263
imp 7264 89
= 3384 7248
imp 7266 89
all 7267
imp 7268 89
spec 7263 5 1101
spec 7267 1 1101
= 3384 1
= 1 3255
= 3255 1
subst 7274 3213 3209 3254 3263
subst 7273 596 3209 7275 3262
subst 3458 3209 596 7276 3463
subst 3469 604 605 1101 3471
subst 3455 3437 596 7277 7278
= 1 3454
subst 7280 3436 3315 3473 3471
subst 7272 3360 3315 3383 3388
subst 7272 3315 3436 7281 7282
subst 7272 3436 596 7279 7283
mp 597 7271 7284
intro 7285
mp 7269 7270 7286
intro 7287
mp 7265 1101 7288
intro 7289
gen 7290
mp 608 1101 7291
intro 7292
dne 7293
mp 7255 1101 7294
intro 7295
gen 7296
mp 611 1101 7297
intro 7298
dne 7299
intro 7300
gen 7301
gen 7302
gen 7303
gen 7304
mp 622 7246 7305
intro 7306
subst 7274 3209 3437 3464 7275
subst 7272 596 3437 7308 1101
= 1 3384
subst 7310 593 3315 7282 3387
subst 3455 3315 593 7311 3473
subst 3455 593 3437 7309 7312
mp 3438 3453 7313
mp 606 3435 7314
intro 7315
mp 3433 3434 7316
intro 7317
mp 3429 1101 7318
intro 7319
gen 7320
mp 599 1101 7321
intro 7322
dne 7323
mp 764 1101 7324
intro 7325
gen 7326
mp 602 1101 7327
intro 7328
dne 7329
intro 7330
gen 7331
gen 7332
gen 7333
gen 7334
mp 617 7307 7335
intro 7336
+ 153 1
= 7338 17
imp 7339 89
all 7340
imp 7341 89
= 118 153
imp 7343 89
all 7344
imp 7345 89
= 133 151
imp 7347 89
all 7348
imp 7349 89
= 152 5
imp 7351 89
all 7352
imp 7353 89
imp 7354 6686
imp 7350 7355
= 3327 17
imp 7357 89
all 7358
imp 7359 89
imp 113 6909
imp 7360 7361
all 7362
spec 130 17 1101
spec 7363 70 7364
spec 7356 5 7365
= 133 274
imp 7367 89
all 7368
imp 7369 89
imp 225 7370
spec 585 17 1101
spec 7371 1 7372
spec 5941 1 5942
spec 102 1 1101
mp 102 7374 7375
subst 196 0 1 1101 5714
mp 196 1101 7377
intro 7378
mp 5064 7376 7379
mp 225 7373 7380
mp 7346 7366 7381
imp 7207 7354
spec 115 70 1101
spec 7383 5 7384
mp 431 7385 1101
mp 7342 7382 7386
intro 7387
= 153 304
subst 7389 1 0 1101 7221
subst 7207 5722 0 7226 7390
subst 281 70 0 7391 7222
mp 493 1101 7392
intro 7393
mp 197 7388 7394
mp 122 1101 7395
intro 7396
gen 7397
mp 433 1101 7398
intro 7399
dne 7400
intro 7401
intro 7402
gen 7403
gen 7404
mp 590 7337 7405
intro 7406
+ 2503 1
= 7408 69
imp 7409 89
all 7410
imp 7411 89
= 25 2503
imp 7413 89
all 7414
imp 7415 89
* 117 51
= 118 7417
imp 7418 89
all 7419
imp 7420 89
+ 7417 1
= 7422 5
imp 7423 89
all 7424
imp 7425 89
imp 7426 126
imp 7421 7427
spec 6847 2501 6848
spec 7428 59 7429
= 5 2501
imp 281 126
spec 115 5 1101
spec 7432 2501 7433
= 1 2503
refl 2501
law 7436
subst 7435 2501 5 2506 7437
mp 7431 7434 7438
mp 7416 7430 7439
= 25 17
imp 7441 89
all 7442
imp 7443 89
= 7422 153
imp 7445 89
all 7446
imp 7447 89
imp 225 7448
imp 6901 7449
= 152 274
imp 7451 89
all 7452
imp 7453 89
imp 113 7454
imp 6905 7455
all 7456
= 3327 117
imp 7458 89
all 7459
imp 7460 89
+ 4463 1
= 7462 153
imp 7463 89
all 7464
imp 7465 89
imp 113 7466
imp 7461 7467
all 7468
all 7469
spec 162 5 1101
spec 7470 5 7471
spec 7457 51 7472
spec 7450 1 7473
spec 97 5 1101
mp 7444 7474 7475
mp 225 7476 1101
mp 7412 7440 7477
intro 7478
gen 7479
gen 7480
mp 586 7407 7481
intro 7482
= 479 132
imp 7484 89
imp 322 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 225 7493
spec 491 5 1101
spec 7494 1 7495
mp 225 7496 7380
imp 334 89
all 7498
imp 7499 89
imp 5390 3677
= 5396 237
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
imp 498 7506
imp 7507 89
imp 5395 7508
imp 7509 89
imp 7501 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
spec 7513 1 1101
imp 504 7512
imp 718 5229
= 741 753
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 273 7523
imp 7524 89
imp 723 7525
imp 7526 89
imp 7518 7527
imp 7528 89
imp 279 7529
all 7530
= 479 753
imp 7532 89
imp 322 7533
imp 7534 89
= 1 753
imp 293 7536
= 323 3179
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
imp 322 7542
imp 7543 89
imp 299 7544
imp 7545 89
imp 7537 7546
imp 7547 89
imp 7535 7548
all 7549
all 7550
spec 573 117 1101
spec 7551 17 7552
spec 7531 5 7553
spec 7517 1 7554
mp 483 7555 1101
mp 334 7516 7556
intro 7557
mp 7515 1101 7558
intro 7559
gen 7560
mp 485 1101 7561
intro 7562
dne 7563
mp 7500 1101 7564
intro 7565
gen 7566
mp 488 7497 7567
intro 7568
dne 7569
mp 577 1101 7570
intro 7571
= 5 5
imp 196 7573
+ 59 17
= 7575 17
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
imp 191 7580
imp 7581 89
imp 225 7582
imp 7583 89
imp 7574 7584
imp 7585 89
spec 575 5 1101
intro 6083
mp 7574 1101 7588
spec 5065 1 5066
mp 225 7590 1101
mp 5063 7591 7034
intro 7592
dne 7593
intro 7594
mp 7583 7589 7595
intro 7596
mp 7586 7587 7597
intro 7598
mp 577 1101 7599
intro 7600
mp 197 7572 7601
intro 7602
dne 7603
gen 7604
gen 7605
mp 579 7483 7606
intro 7607
= 0 17
spec 5065 17 5066
= 221 173
imp 7611 89
all 7612
imp 7613 89
imp 191 225
imp 7614 7615
spec 5281 198 5282
spec 7616 17 7617
spec 5289 1 5290
mp 102 7619 7375
mp 364 7618 7620
mp 322 1101 1101
intro 7622
intro 7623
mp 482 1101 7624
intro 7625
dne 7626
mp 322 7621 7627
mp 299 7610 7628
refl 17
law 7630
subst 317 17 0 1101 7631
mp 7609 7629 7632
intro 7633
dne 7634
intro 7635
mp 318 1101 7636
mp 322 1101 7627
spec 325 5 1101
mp 480 1101 1101
intro 7640
intro 7641
mp 482 1101 7642
intro 7643
dne 7644
mp 480 7639 7645
intro 7646
mp 327 7638 7647
intro 7648
intro 7649
mp 331 7637 7650
intro 7651
intro 7652
gen 7653
gen 7654
gen 7655
gen 7656
mp 574 7608 7657
intro 7658
= 7338 132
imp 7660 89
imp 498 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 299 7666
imp 7667 89
imp 5371 7668
imp 7669 89
imp 7670 89
all 7671
= 479 237
imp 7673 89
imp 322 7674
imp 7675 89
imp 7676 89
all 7677
imp 7678 89
imp 521 7679
imp 7680 89
imp 517 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
spec 529 17 1101
spec 7686 5 7687
= 438 5354
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
spec 7693 1 1101
+ 117 5722
= 6166 7697
spec 560 0 1101
= 422 1
+ 153 17
= 7701 1
+ 132 7197
= 1 7703
= 7703 1
= 7703 133
refl 7697
law 7707
subst 7706 5722 0 7226 7708
subst 7705 6114 117 6116 7709
subst 7704 7697 117 7710 7708
= 152 237
imp 7712 89
imp 273 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
imp 5395 7718
imp 7719 89
imp 5690 7720
imp 7721 89
imp 7512 7660
imp 7722 7723
imp 718 493
= 7462 753
imp 7726 89
imp 5526 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
imp 723 7732
imp 7733 89
imp 7725 7734
imp 7735 89
imp 7529 276
imp 7736 7737
all 7738
= 500 3179
imp 7740 89
imp 498 7741
imp 7742 89
imp 7743 89
all 7744
imp 7745 89
imp 299 7746
imp 7747 89
imp 494 7748
imp 7749 89
imp 7548 7532
imp 7750 7751
all 7752
all 7753
spec 542 117 1101
spec 7754 17 7755
spec 7739 1 7756
spec 7724 5 7757
mp 7670 7758 1101
mp 316 7759 1101
subst 7702 117 7697 7711 7760
+ 2741 5
= 1 7701
= 7701 42
refl 546
law 7765
subst 7764 70 2741 4021 7766
subst 7763 546 7762 7767 7766
+ 5 2741
spec 2522 2741 2523
= 422 25
refl 6166
law 7772
subst 7771 70 2741 4021 7773
subst 7700 7769 7762 7770 7774
subst 7700 7762 546 7768 7775
subst 7700 546 7697 7761 7776
mp 7698 7699 7777
intro 7778
mp 562 7696 7779
intro 7780
mp 7695 1101 7781
intro 7782
gen 7783
mp 7672 7688 7784
intro 7785
dne 7786
intro 7787
gen 7788
gen 7789
gen 7790
mp 569 7659 7791
intro 7792
imp 293 89
imp 5390 293
+ 264 1
= 7796 237
imp 7797 89
imp 273 7798
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
imp 5395 7803
imp 7804 89
imp 7795 7805
imp 7806 89
imp 7512 504
imp 7807 7808
imp 5395 7809
imp 7529 279
imp 7736 7811
imp 723 7812
all 7813
imp 7548 7535
imp 7750 7815
imp 299 7816
all 7817
all 7818
spec 536 117 1101
spec 7819 17 7820
spec 7814 5 7821
spec 7810 1 7822
imp 7609 89
spec 5941 17 5942
mp 5288 7825 5292
subst 196 0 17 1101 5714
mp 293 1101 7827
intro 7828
mp 7824 7826 7829
mp 299 7823 7830
mp 511 7831 1101
mp 334 7832 1101
mp 482 7833 7642
intro 7834
dne 7835
mp 480 1101 7836
intro 7837
+ 499 5
= 7839 1
mp 318 1101 1101
intro 7841
intro 7842
mp 333 1101 7843
intro 7844
dne 7845
mp 293 7846 1101
spec 3 1 1101
= 7839 13
= 499 1
= 499 2741
refl 69
law 7852
subst 7851 17 0 1101 7853
subst 7850 701 0 6118 7854
refl 479
law 7856
subst 7849 69 0 7855 7857
subst 7840 2 1 7848 7858
subst 7840 1 117 7847 7859
mp 480 1101 7860
intro 7861
mp 7794 7838 7862
intro 7863
dne 7864
intro 7865
intro 7866
gen 7867
gen 7868
gen 7869
gen 7870
mp 543 7793 7871
intro 7872
mp 508 1101 1101
intro 7874
intro 7875
mp 510 1101 7876
intro 7877
dne 7878
mp 299 7879 1101
= 7839 132
imp 7881 89
imp 5152 7882
imp 7883 89
= 5691 237
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
imp 5152 7889
imp 7890 89
imp 263 7886
imp 7892 89
+ 4198 1
= 7894 753
imp 7895 89
imp 5526 7896
imp 7897 89
= 5 17
imp 7899 89
imp 7026 7900
+ 264 5
= 7902 237
imp 7903 89
imp 727 7904
imp 7905 89
+ 4198 17
= 7907 753
imp 7908 89
imp 5759 7909
imp 7910 89
+ 592 1
= 7912 753
imp 7913 89
imp 5526 7914
imp 7915 89
= 132 5
imp 7917 282
imp 7918 89
imp 7916 7919
imp 7911 7920
= 236 3179
imp 7922 89
all 7923
imp 7924 89
* 753 237
+ 7926 117
= 7927 3179
imp 7928 89
imp 7925 7929
imp 7930 89
+ 754 1
= 7932 3179
imp 7933 89
imp 5583 7934
imp 7935 89
= 237 5
imp 7937 7027
imp 7938 89
imp 7936 7939
imp 7931 7940
all 7941
= 259 4395
imp 7943 89
all 7944
imp 7945 89
* 3179 753
+ 7947 17
= 7948 4395
imp 7949 89
imp 7946 7950
imp 7951 89
= 7 4395
imp 7953 89
all 7954
imp 7955 89
+ 3180 1
= 7957 4395
imp 7958 89
imp 7956 7959
imp 7960 89
= 753 5
imp 7962 282
imp 7963 89
imp 7961 7964
imp 7952 7965
all 7966
all 7967
= 259 4426
imp 7969 89
all 7970
imp 7971 89
+ 6230 17
= 7973 4426
imp 7974 89
imp 7972 7975
imp 7976 89
= 7 4426
imp 7978 89
all 7979
imp 7980 89
+ 4396 1
= 7982 4426
imp 7983 89
imp 7981 7984
imp 7985 89
imp 7986 284
imp 7977 7987
all 7988
all 7989
all 7990
v n10
= 265 7992
imp 7993 89
imp 263 7994
imp 7995 89
= 275 7992
imp 7997 89
imp 273 7998
imp 7999 89
imp 8000 284
imp 7996 8001
all 8002
all 8003
all 8004
all 8005
spec 291 237 1101
spec 8006 132 8007
spec 7991 117 8008
spec 7968 5 8009
spec 7942 1 8010
spec 7921 17 8011
mp 7906 8012 1101
mp 7893 8013 1101
mp 7899 1101 1101
intro 8015
intro 8016
mp 7901 8014 8017
intro 8018
dne 8019
subst 7898 5 17 8020 1101
intro 8021
mp 263 1101 1101
mp 7885 8023 1101
intro 8024
mp 7893 8022 8025
mp 269 1101 8026
intro 8027
gen 8028
mp 7887 1101 8029
intro 8030
dne 8031
intro 8032
mp 7888 1101 1101
intro 8034
intro 8035
mp 7890 1101 8036
intro 8037
dne 8038
mp 7888 8033 8039
intro 8040
mp 5152 1101 1101
intro 8042
intro 8043
mp 7890 1101 8044
intro 8045
dne 8046
mp 5152 8041 8047
intro 8048
= 5 132
imp 5390 8050
imp 5395 7891
imp 8052 89
imp 8051 8053
mp 8052 1101 1101
intro 8055
intro 8056
mp 8054 1101 8057
intro 8058
dne 8059
mp 5395 8060 1101
mp 7891 8049 8061
intro 8062
mp 501 1101 1101
intro 8064
intro 8065
mp 503 1101 8066
intro 8067
dne 8068
mp 501 8063 8069
intro 8070
mp 498 1101 1101
intro 8072
intro 8073
mp 503 1101 8074
intro 8075
dne 8076
mp 498 8071 8077
intro 8078
mp 504 8079 1101
mp 7884 1101 8080
intro 8081
gen 8082
mp 506 7880 8083
intro 8084
dne 8085
intro 8086
intro 8087
intro 8088
gen 8089
gen 8090
gen 8091
gen 8092
mp 537 7873 8093
intro 8094
imp 7672 89
imp 279 89
all 8097
imp 8098 89
imp 5395 8099
imp 8100 89
imp 5391 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
spec 8104 5 1101
imp 504 7807
imp 279 7736
all 8109
imp 7535 7750
all 8111
all 8112
spec 515 117 1101
spec 8113 17 8114
spec 8110 5 8115
spec 8108 1 8116
mp 483 8117 1101
mp 511 8107 8118
intro 8119
mp 8106 1101 8120
intro 8121
gen 8122
mp 485 1101 8123
intro 8124
dne 8125
mp 8096 1101 8126
intro 8127
gen 8128
mp 488 7497 8129
intro 8130
dne 8131
mp 528 1101 8132
intro 8133
imp 196 5663
+ 5718 1
= 8136 17
imp 8137 89
imp 231 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
imp 225 8143
imp 8144 89
imp 8135 8145
imp 8146 89
spec 526 0 1101
mp 8135 1101 5715
mp 8144 8149 7595
intro 8150
mp 8147 8148 8151
intro 8152
mp 528 1101 8153
intro 8154
mp 197 8134 8155
intro 8156
dne 8157
gen 8158
gen 8159
mp 530 8095 8160
intro 8161
mp 494 1101 7636
spec 505 1 1101
mp 483 8164 1101
intro 8165
intro 8166
mp 508 8163 8167
intro 8168
intro 8169
gen 8170
gen 8171
gen 8172
gen 8173
mp 516 8162 8174
intro 8175
spec 226 1 1101
mp 225 8177 1101
imp 7666 89
all 8179
imp 8180 89
imp 7679 89
all 8182
imp 8183 89
subst 544 5 198 1101 6083
= 7 173
imp 8186 89
all 8187
imp 8188 89
* 173 1
+ 8190 5
= 8191 132
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
imp 8189 8196
imp 8197 89
imp 8198 89
all 8199
spec 477 1 1101
spec 476 17 8201
= 7 235
imp 8203 89
all 8204
imp 8205 89
* 258 5
+ 8207 1
= 8208 237
imp 8209 89
imp 8206 8210
imp 8211 89
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
= 7 238
imp 8219 89
all 8220
imp 8221 89
+ 243 1
= 8223 753
imp 8224 89
imp 8222 8225
imp 8226 89
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
spec 8231 1 1101
= 174 258
imp 8235 89
all 8236
imp 8237 89
imp 8238 8193
imp 8239 89
spec 8213 5 1101
mp 8238 1101 1101
mp 8192 8242 1101
intro 8243
mp 8240 8241 8244
intro 8245
mp 8215 8234 8246
intro 8247
mp 8233 1101 8248
intro 8249
gen 8250
mp 8194 1101 8251
intro 8252
dne 8253
intro 8254
mp 8195 1101 1101
intro 8256
intro 8257
mp 8197 1101 8258
intro 8259
dne 8260
mp 8195 8255 8261
intro 8262
mp 8189 1101 1101
intro 8264
intro 8265
mp 8197 1101 8266
intro 8267
dne 8268
mp 8189 8263 8269
intro 8270
mp 8198 8271 1101
mp 8218 1101 8272
intro 8273
gen 8274
mp 8200 8202 8275
intro 8276
dne 8277
subst 8184 198 5 8185 8278
mp 8181 1101 8279
intro 8280
gen 8281
mp 201 8178 8282
intro 8283
dne 8284
intro 8285
gen 8286
gen 8287
mp 492 8176 8288
intro 8289
= 466 173
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
imp 464 8295
imp 8296 89
imp 8297 89
all 8298
imp 8299 89
imp 476 8300
all 8301
= 8191 0
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
imp 8189 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
ind 476
+ 58 0
= 8314 0
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
imp 364 8319
imp 8320 89
spec 8310 0 1101
spec 364 1 1101
mp 364 1101 8323
* 198 0
+ 8325 0
= 8326 0
spec 8316 0 1101
* 6 0
+ 8329 0
= 8330 1
mul0 198
law 8332
add0 8325
law 8334
subst 8331 8325 0 8333 8335
mp 8327 8328 8336
intro 8337
mp 8318 8324 8338
intro 8339
mp 8321 8322 8340
intro 8341
mp 8312 8313 8342
+ 246 5
= 8344 258
imp 8345 89
all 8346
imp 8347 89
imp 8348 89
imp 8206 8349
imp 8350 89
imp 8351 89
all 8352
imp 8353 89
mp 470 1101 1101
intro 8355
intro 8356
mp 472 1101 8357
intro 8358
dne 8359
* 238 1
+ 8361 5
= 8362 235
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
imp 8222 8367
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
= 6 258
imp 8373 89
s 173
+ 8375 1
= 8376 235
imp 8377 89
all 8378
imp 8379 89
+ 246 173
= 8381 258
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
imp 8380 8386
imp 8387 89
spec 8370 6 1101
= 174 235
imp 8390 89
all 8391
imp 8392 89
= 173 1
imp 8394 89
s 258
+ 8396 1
= 8397 5
imp 8398 89
all 8399
imp 8400 89
imp 8395 8401
imp 6690 8402
spec 215 6 1101
spec 8403 258 8404
mp 8393 8405 1101
mp 8374 8406 1101
mp 8380 1101 8407
+ 465 6
= 8409 173
spec 8383 1 1101
+ 243 173
= 8412 1
s 466
+ 243 17
s 8415
= 8416 198
refl 8414
law 8418
subst 8417 466 17 1101 8419
addS 465 5
law 8421
subst 8413 8414 173 8420 8422
mp 8410 8411 8423
intro 8424
mp 8385 8408 8425
intro 8426
mp 8388 8389 8427
intro 8428
mp 8372 1101 8429
intro 8430
+ 246 0
= 8432 258
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
imp 5272 8437
imp 8438 89
spec 8370 0 1101
spec 364 117 1101
mp 5272 1101 8441
* 258 198
+ 8443 0
= 8444 173
spec 8434 198 1101
* 235 6
+ 8447 0
= 8448 1
+ 465 258
+ 243 235
= 8451 1
+ 64 1
+ 64 173
= 8453 8454
= 1 235
= 1 173
refl 6
law 8458
subst 8457 6 258 1101 8459
refl 258
law 8461
subst 8456 258 6 8460 8462
+ 58 6
refl 8464
law 8465
subst 8455 6 258 8463 8466
subst 8452 8409 173 8423 8467
mulS 258 1
law 8469
add0 8443
law 8471
subst 8449 8443 8450 8470 8472
subst 8449 8450 173 8468 8473
mp 8445 8446 8474
intro 8475
mp 8436 8442 8476
intro 8477
mp 8439 8440 8478
intro 8479
mp 8372 1101 8480
intro 8481
mp 8374 8431 8482
intro 8483
dne 8484
mp 8372 1101 8485
intro 8486
gen 8487
mp 469 8360 8488
intro 8489
dne 8490
intro 8491
mp 464 1101 1101
intro 8493
intro 8494
mp 472 1101 8495
intro 8496
dne 8497
mp 464 8492 8498
mp 8354 1101 8499
intro 8500
gen 8501
mp 475 1101 8502
intro 8503
dne 8504
intro 8505
gen 8506
mp 8302 8343 8507
gen 8508
mp 478 8290 8509
intro 8510
= 669 6722
imp 8512 89
all 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
= 3205 5777
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
all 8523
imp 8524 89
spec 8523 1 1101
= 440 438
spec 8513 5 1101
+ 132 4463
= 1 8529
refl 438
law 8531
subst 8530 438 440 1101 8532
mp 8527 8528 8533
intro 8534
mp 8515 8526 8535
intro 8536
mp 8525 1101 8537
intro 8538
gen 8539
mp 443 1101 8540
intro 8541
dne 8542
mp 8518 1101 8543
intro 8544
gen 8545
mp 446 1101 8546
intro 8547
dne 8548
intro 8549
gen 8550
gen 8551
gen 8552
mp 460 8511 8553
intro 8554
= 439 117
imp 8556 89
all 8557
imp 8558 89
+ 117 151
= 439 8560
imp 8561 89
all 8562
imp 8563 89
= 439 151
imp 8565 89
all 8566
imp 8567 89
= 595 3246
imp 8569 89
all 8570
imp 8571 89
= 595 132
imp 8573 89
all 8574
imp 8575 89
imp 8572 8576
imp 6952 8577
= 756 18
imp 8579 89
all 8580
imp 8581 89
= 756 17
imp 8583 89
all 8584
imp 8585 89
imp 8582 8586
imp 6993 8587
all 8588
spec 420 117 1101
spec 8589 17 8590
spec 8578 153 8591
= 153 153
spec 8566 5 1101
refl 153
law 8595
mp 8593 8594 8596
intro 8597
mp 8568 8592 8598
= 304 422
spec 8562 1 1101
= 274 1
= 1 8560
refl 422
law 8604
subst 8603 422 423 1101 8605
+ 0 274
= 1 8607
= 8607 1
+ 0 4018
spec 3 4018 1101
= 8607 2
spec 4880 1 4881
refl 423
law 8614
subst 8612 304 4018 8613 8615
subst 8609 8610 4018 8611 8616
subst 8608 423 4018 8617 8615
subst 8602 4018 423 8618 8613
subst 8602 423 422 8606 8619
mp 8600 8601 8620
intro 8621
mp 8564 8599 8622
mp 8559 1101 8623
intro 8624
gen 8625
mp 426 1101 8626
intro 8627
dne 8628
mp 403 1101 8629
intro 8630
gen 8631
mp 429 1101 8632
intro 8633
dne 8634
intro 8635
gen 8636
gen 8637
mp 437 8555 8638
intro 8639
= 304 6751
imp 8641 89
all 8642
imp 8643 89
= 439 17
imp 8645 89
all 8646
imp 8647 89
= 439 18
imp 8649 89
all 8650
imp 8651 89
imp 8652 5634
imp 8648 8653
= 595 17
imp 8655 89
all 8656
imp 8657 89
= 595 18
imp 8659 89
all 8660
imp 8661 89
imp 8662 6952
imp 8658 8663
all 8664
spec 415 17 1101
spec 8665 1 8666
spec 8654 5 8667
mp 411 8668 1101
spec 2522 1 2523
subst 5634 8 13 8670 1101
mp 8644 8669 8671
intro 8672
intro 8673
gen 8674
gen 8675
gen 8676
mp 421 8640 8677
intro 8678
= 439 626
imp 8680 89
all 8681
= 595 117
imp 8683 89
all 8684
imp 8685 89
+ 2967 1
= 8687 132
imp 8688 89
all 8689
imp 8690 89
spec 92 132 1101
subst 6993 0 17 7632 8692
intro 8693
= 118 0
imp 8695 89
all 8696
imp 8697 89
spec 398 17 1101
+ 0 132
= 3243 8700
imp 8701 89
all 8702
imp 8703 89
+ 0 5
= 3247 8705
imp 8706 89
all 8707
imp 8708 89
= 133 0
imp 8710 89
all 8711
imp 8712 89
imp 8709 8713
+ 6921 1
= 8715 18
imp 8716 89
all 8717
imp 8718 89
imp 8719 7360
all 8720
spec 171 17 1101
spec 8721 0 8722
spec 8714 117 8723
= 8687 8700
imp 8725 89
all 8726
imp 8727 89
= 3243 2967
imp 8729 89
all 8730
imp 8731 89
= 6867 2992
imp 8733 89
all 8734
imp 8735 89
+ 2992 1
= 8737 5
imp 8738 89
all 8739
imp 8740 89
imp 8741 6879
imp 8736 8742
+ 0 117
spec 6894 626 6895
spec 8743 8744 8745
= 594 626
= 3214 1
imp 8748 6879
spec 115 594 1101
spec 8749 626 8750
= 1 2967
refl 626
law 8753
subst 8752 626 594 3266 8754
mp 8747 8751 8755
mp 8732 8746 8756
= 133 8700
imp 8758 89
all 8759
imp 8760 89
= 8737 237
imp 8762 89
all 8763
imp 8764 89
imp 6909 8741
imp 8765 8766
+ 753 237
+ 8768 1
= 8769 17
imp 8770 89
all 8771
imp 8772 89
= 8769 5
imp 8774 89
all 8775
imp 8776 89
imp 113 8777
imp 8773 8778
all 8779
spec 130 626 1101
spec 8780 117 8781
spec 8767 8744 8782
mp 8691 8783 1101
= 117 8744
imp 5974 6909
spec 115 117 1101
spec 8786 8744 8787
= 1 8700
spec 3 117 1101
refl 8744
law 8791
subst 8789 8744 117 8790 8792
mp 8785 8788 8793
mp 8761 8784 8794
mp 8728 8757 8795
mp 8704 8724 8796
mp 8698 8699 8797
mp 293 8694 8798
intro 8799
= 7912 132
imp 8801 89
all 8802
imp 8803 89
= 8687 592
imp 8805 89
all 8806
imp 8807 89
= 8737 3191
imp 8809 89
all 8810
imp 8811 89
+ 3191 1
= 8813 5
imp 8814 89
all 8815
imp 8816 89
imp 8817 8741
imp 8812 8818
spec 8780 439 8781
spec 8819 117 8820
= 626 439
= 2967 1
imp 8823 8741
spec 115 626 1101
spec 8824 439 8825
= 1 592
refl 439
law 8828
subst 8827 439 626 1101 8829
mp 8822 8826 8830
mp 8808 8821 8831
= 7462 132
imp 8833 89
all 8834
imp 8835 89
= 7912 4463
imp 8837 89
all 8838
imp 8839 89
= 8813 4282
imp 8841 89
all 8842
imp 8843 89
+ 4282 1
= 8845 5
imp 8846 89
all 8847
imp 8848 89
imp 8849 8817
imp 8844 8850
+ 3444 1
= 8852 17
imp 8853 89
all 8854
imp 8855 89
= 8852 5
imp 8857 89
all 8858
imp 8859 89
imp 113 8860
imp 8856 8861
all 8862
spec 130 439 1101
spec 8863 274 8864
spec 8851 117 8865
= 6269 753
imp 8867 89
all 8868
imp 8869 89
= 8813 754
imp 8871 89
all 8872
imp 8873 89
imp 113 8874
imp 8870 8875
= 6515 3179
imp 8877 89
all 8878
imp 8879 89
+ 4481 1
= 8881 3180
imp 8882 89
all 8883
imp 8884 89
imp 113 8885
imp 8880 8886
all 8887
= 6570 117
imp 8889 89
all 8890
imp 8891 89
+ 6225 1
= 8893 153
imp 8894 89
all 8895
imp 8896 89
imp 113 8897
imp 8892 8898
all 8899
all 8900
spec 162 132 1101
spec 8901 132 8902
spec 8888 1 8903
spec 8876 5 8904
spec 97 132 1101
mp 6919 8905 8906
imp 6814 6655
spec 211 5 1101
spec 8908 1 8909
mp 205 8910 1101
mp 209 8907 8911
mp 8840 8866 8912
= 274 117
= 4463 1
imp 8915 8849
spec 115 274 1101
spec 8916 117 8917
mp 8914 8918 1101
mp 8836 8913 8919
mp 8804 8832 8920
mp 8691 8800 8921
mp 8686 1101 8922
intro 8923
= 756 132
imp 8925 89
all 8926
imp 8927 89
spec 8926 1 1101
= 6722 2967
= 3264 3236
= 754 132
imp 8931 8932
+ 1 4481
= 8934 13
= 4481 5
imp 8935 8936
all 8937
spec 46 595 1101
spec 8938 117 8939
spec 8933 132 8940
= 755 1
+ 4463 595
+ 4282 754
= 8944 1
* 237 25
* 753 140
= 8947 1
= 8947 756
refl 8946
law 8950
subst 8949 25 5 1101 8951
subst 8948 592 2967 1101 8952
= 1 8947
* 753 118
+ 4282 756
= 8955 8956
* 3179 8
+ 3180 3182
= 8958 8959
all 8960
spec 74 237 1101
spec 8961 17 8962
spec 8957 1 8963
subst 8954 8946 8943 8964 8951
subst 8945 8946 2967 8953 8965
= 755 3264
= 1 4282
refl 4463
law 8969
subst 8968 4463 132 1101 8970
refl 6722
law 8972
subst 8967 132 4463 8971 8973
subst 8942 8943 2967 8966 8974
mp 8930 8941 8975
mp 8683 8929 8976
intro 8977
mp 8928 1101 8978
intro 8979
gen 8980
mp 112 1101 8981
intro 8982
dne 8983
mp 8686 1101 8984
intro 8985
mp 205 8924 8986
intro 8987
dne 8988
mp 8686 1101 8989
intro 8990
gen 8991
mp 8682 1101 8992
intro 8993
dne 8994
mp 8648 1101 8995
intro 8996
gen 8997
mp 402 1101 8998
intro 8999
dne 9000
intro 9001
intro 9002
gen 9003
gen 9004
gen 9005
mp 416 8679 9006
intro 9007
spec 219 1 1101
spec 218 0 9009
mp 397 9010 1101
mp 102 9011 7375
intro 9012
gen 9013
mp 399 9008 9014
intro 9015
= 8 51
imp 9017 89
all 9018
imp 9019 89
spec 218 51 9009
spec 359 1 1101
spec 358 51 9022
mp 385 1101 1101
intro 9024
intro 9025
mp 387 1101 9026
intro 9027
dne 9028
spec 364 51 1101
mp 372 9029 9030
mp 376 1101 1101
intro 9032
intro 9033
mp 383 9031 9034
intro 9035
dne 9036
mp 376 9023 9037
mp 9020 9021 9038
mp 225 9039 7380
intro 9040
intro 9041
gen 9042
gen 9043
mp 393 9016 9044
intro 9045
gen 7620
mp 365 9046 9047
intro 9048
+ 2108 1
= 9050 1012
imp 9051 89
all 9052
imp 9053 89
= 3247 18
imp 9055 89
all 9056
imp 9057 89
imp 9058 6844
all 9059
spec 171 5 1101
spec 9060 1 9061
spec 169 51 9062
= 174 1012
imp 9064 89
all 9065
imp 9066 89
= 9050 173
imp 9068 89
all 9069
imp 9070 89
+ 117 51
+ 9072 1
= 9073 258
imp 9074 89
all 9075
imp 9076 89
= 9073 5
imp 9078 89
all 9079
imp 9080 89
imp 6690 9081
imp 9077 9082
+ 132 51
+ 9084 1
= 9085 17
imp 9086 89
all 9087
imp 9088 89
= 9085 5
imp 9090 89
all 9091
imp 9092 89
imp 113 9093
imp 9089 9094
all 9095
spec 130 1012 1101
spec 9096 6 9097
spec 9083 1246 9098
= 1012 6
= 2108 1
imp 9101 9081
spec 115 1012 1101
spec 9102 6 9103
= 1 2108
s 7122
s 6103
= 9107 198
refl 9106
law 9109
subst 9108 7122 5 7125 9110
addS 5 0
law 9112
subst 9101 9106 6 9111 9113
refl 1012
law 9115
subst 9105 1012 6 9114 9116
subst 8394 1012 1116 2524 9117
subst 8457 6 1116 9118 8459
subst 9101 1116 6 9119 2524
mp 9100 9104 9120
mp 9071 9099 9121
= 7 1012
imp 9123 89
all 9124
imp 9125 89
= 259 173
imp 9127 89
all 9128
imp 9129 89
imp 191 6690
imp 9130 9131
spec 6699 198 6700
spec 9132 1246 9133
mp 178 9134 1101
= 198 1246
= 6 1
imp 9137 191
spec 115 198 1101
spec 9138 1246 9139
= 1 1012
refl 1246
law 9142
subst 9141 1246 221 1251 9143
= 1012 1
s 3913
= 9106 198
add0 1
law 9148
refl 9146
law 9150
subst 9147 3913 1 9149 9151
addS 1 0
law 9153
subst 9145 9146 198 9152 9154
subst 9141 1246 198 9155 9143
subst 9137 1246 221 1251 9156
subst 9137 221 1246 9144 9157
mp 9136 9140 9158
mp 9126 9135 9159
mp 9067 9122 9160
mp 9054 9063 9161
intro 9162
gen 9163
gen 9164
mp 360 9049 9165
intro 9166
spec 3541 1 1101
subst 544 5 341 1101 6083
subst 2065 341 5 9169 2070
mp 348 9168 9170
intro 9171
mp 3543 1101 9172
intro 9173
gen 9174
mp 344 1101 9175
intro 9176
dne 9177
intro 9178
mp 352 1101 9179
spec 943 1 1101
subst 2114 347 5 1101 2068
subst 281 347 341 2070 9182
mp 342 9181 9183
intro 9184
mp 945 1101 9185
intro 9186
gen 9187
mp 350 1101 9188
intro 9189
dne 9190
intro 9191
mp 353 9180 9192
intro 9193
gen 9194
mp 357 9167 9195
intro 9196
imp 5428 307
imp 9198 89
imp 5992 89
imp 109 9200
= 236 237
imp 9202 89
all 9203
imp 9204 89
+ 274 117
= 9206 237
imp 9207 89
imp 9205 9208
imp 9209 89
+ 238 1
= 9211 753
imp 9212 89
all 9213
imp 9214 89
+ 4463 132
= 9216 753
imp 9217 89
imp 9215 9218
imp 9219 89
imp 5974 89
imp 37 9221
imp 9222 89
imp 7916 9223
imp 9220 9224
s 753
+ 9226 1
= 9227 3179
imp 9228 89
all 9229
imp 9230 89
+ 4282 237
= 9232 3179
imp 9233 89
imp 9231 9234
imp 9235 89
= 237 1
imp 9237 89
imp 280 9238
imp 9239 89
imp 7936 9240
imp 9236 9241
all 9242
* 3179 132
+ 9244 17
= 9245 4395
imp 9246 89
imp 7946 9247
imp 9248 89
imp 7961 7919
imp 9249 9250
all 9251
all 9252
spec 7991 5 8008
spec 9253 117 9254
spec 9243 1 9255
spec 9225 17 9256
mp 9210 9257 1101
mp 7893 9258 1101
mp 5992 1101 1101
intro 9260
intro 9261
mp 9201 9259 9262
intro 9263
dne 9264
intro 9265
mp 7893 9266 8025
mp 5992 1101 9267
intro 9268
gen 9269
mp 7887 1101 9270
intro 9271
dne 9272
intro 9273
mp 7888 9274 8039
intro 9275
mp 5152 9276 8047
intro 9277
= 0 117
imp 9279 89
= 2 132
imp 9281 89
all 9282
imp 9283 89
spec 5941 117 5942
spec 102 117 1101
mp 9284 9285 9286
subst 196 0 117 1101 5714
mp 5390 1101 9288
intro 9289
mp 9280 9287 9290
mp 5395 8060 9291
mp 7891 9278 9292
intro 9293
mp 5428 1101 1101
mp 306 9295 1101
intro 9296
mp 9199 9294 9297
mp 37 1101 9298
intro 9299
gen 9300
mp 308 1101 9301
intro 9302
dne 9303
intro 9304
mp 309 1101 1101
intro 9306
intro 9307
mp 311 1101 9308
intro 9309
dne 9310
mp 309 9305 9311
intro 9312
mp 303 1101 1101
intro 9314
intro 9315
mp 311 1101 9316
intro 9317
dne 9318
mp 303 9313 9319
intro 9320
mp 313 1101 1101
intro 9322
intro 9323
mp 315 1101 9324
intro 9325
dne 9326
mp 299 9327 7830
mp 312 9321 9328
mp 109 1101 9329
intro 9330
subst 367 1 117 7847 5087
mp 295 1101 1101
intro 9333
intro 9334
mp 315 1101 9335
intro 9336
dne 9337
mp 293 9338 1101
subst 281 117 1 9332 9339
mp 109 1101 9340
intro 9341
mp 7794 9331 9342
intro 9343
dne 9344
intro 9345
intro 9346
gen 9347
gen 9348
gen 9349
gen 9350
mp 340 9197 9351
intro 9352
= 237 198
imp 9354 89
all 9355
spec 226 132 1101
spec 5278 132 5283
mp 5268 9358 5293
intro 8023
intro 9360
mp 268 1101 9361
intro 9362
dne 9363
mp 263 9359 9364
mp 723 9357 9365
= 132 17
imp 280 89
imp 9367 9368
imp 9369 89
= 236 6
imp 9371 89
all 9372
imp 9373 89
* 198 132
+ 9375 117
= 9376 753
imp 9377 89
imp 9374 9378
imp 9379 89
* 198 17
+ 9381 5
= 9382 753
imp 9383 89
imp 178 9384
imp 9385 89
= 118 237
imp 9387 89
all 9388
imp 9389 89
= 6269 5
imp 9391 89
all 9392
imp 9393 89
= 8 753
imp 9395 89
all 9396
imp 9397 89
imp 9398 9237
imp 9394 9399
spec 219 132 1101
spec 9400 17 9401
* 6 117
+ 9403 17
= 9404 3179
+ 58 132
= 9406 3179
= 8 132
imp 9408 89
all 9409
imp 9410 89
imp 9407 9411
imp 9405 9412
imp 9130 9413
= 236 258
imp 9415 89
all 9416
imp 9417 89
* 173 5
+ 9419 117
= 9420 4395
+ 8190 237
= 9422 4395
imp 9423 209
imp 9421 9424
imp 9418 9425
all 9426
= 9211 235
imp 9428 89
all 9429
imp 9430 89
+ 8207 132
= 9432 4426
+ 465 17
= 9434 4426
imp 9435 209
imp 9433 9436
imp 9431 9437
all 9438
all 9439
= 244 7992
= 247 7992
imp 9442 209
imp 9441 9443
imp 242 9444
all 9445
all 9446
all 9447
v n11
= 244 9449
= 247 9449
imp 9451 209
imp 9450 9452
imp 242 9453
all 9454
all 9455
all 9456
all 9457
spec 256 753 1101
spec 9458 1 9459
spec 9448 5 9460
spec 9440 117 9461
spec 9427 17 9462
spec 9414 132 9463
mp 178 9464 1101
mp 9383 9465 1101
mp 9377 9466 1101
mp 7461 9402 9467
= 9211 173
imp 9469 89
all 9470
imp 9471 89
* 6 237
+ 9473 132
= 9474 3179
+ 58 17
= 9476 3179
imp 9477 9398
imp 9475 9478
imp 9472 9479
= 9227 258
imp 9481 89
all 9482
imp 9483 89
+ 9419 237
= 9485 4395
+ 8190 117
= 9487 4395
imp 9488 209
imp 9486 9489
imp 9484 9490
all 9491
s 3179
+ 9493 1
= 9494 235
imp 9495 89
all 9496
imp 9497 89
+ 8207 753
= 9499 4426
imp 9500 9436
imp 9498 9501
all 9502
all 9503
spec 9448 117 9460
spec 9504 5 9505
spec 9492 132 9506
spec 9480 17 9507
mp 9374 9508 1101
mp 9377 9509 1101
mp 9383 9510 1101
mp 9390 9468 9511
mp 9367 1101 9512
+ 9375 5
= 9376 9514
= 3236 42
imp 9516 9367
= 3328 13
imp 9518 7937
all 9519
spec 46 117 1101
spec 9520 5 9521
spec 9517 9375 9522
= 9474 1
= 3179 1
= 9404 9476
refl 132
law 9527
subst 5229 132 17 9512 9528
refl 9382
law 9530
subst 9526 17 132 9529 9531
= 1 9404
subst 9533 9382 753 1101 9531
subst 9525 9382 9514 9532 9534
subst 9524 753 9514 9535 1101
mp 9515 9523 9536
mp 280 9513 9537
intro 9538
intro 9539
mp 9383 1101 1101
intro 9541
intro 9542
mp 9385 1101 9543
intro 9544
dne 9545
mp 9383 9540 9546
intro 9547
mp 178 1101 1101
intro 9549
intro 9550
mp 9385 1101 9551
intro 9552
dne 9553
mp 178 9548 9554
intro 9555
+ 4018 17
= 9557 3179
imp 9558 89
imp 6690 9559
imp 9560 89
subst 9561 237 198 1101 1101
mp 9386 9556 9562
intro 9563
mp 9377 1101 1101
intro 9565
intro 9566
mp 9379 1101 9567
intro 9568
dne 9569
mp 9377 9564 9570
intro 9571
mp 9374 1101 1101
intro 9573
intro 9574
mp 9379 1101 9575
intro 9576
dne 9577
mp 9374 9572 9578
intro 9579
= 9211 5
imp 9581 89
all 9582
imp 9583 89
+ 3208 132
= 9585 3179
imp 9586 89
imp 9584 9587
imp 9588 89
subst 9589 237 198 1101 1101
mp 9380 9580 9590
mp 9370 1101 9591
intro 9592
gen 9593
mp 9356 9366 9594
intro 9595
dne 9596
intro 9597
intro 9598
gen 9599
gen 9600
gen 9601
gen 9602
gen 9603
gen 9604
mp 292 9353 9605
intro 9606
* 238 17
+ 9608 132
s 9609
+ 9610 1
= 9611 9609
imp 9612 89
all 9613
imp 9614 89
spec 186 244 1101
* 238 5
+ 9617 117
+ 9618 1
= 9619 9609
imp 9620 89
all 9621
imp 9622 89
= 9611 9618
imp 9624 89
all 9625
imp 9626 89
* 9226 117
+ 9628 237
s 9629
+ 9630 1
* 9226 17
+ 9632 132
= 9631 9633
imp 9634 89
all 9635
imp 9636 89
+ 9633 1
= 9638 5
imp 9639 89
all 9640
imp 9641 89
= 9631 5
imp 9643 89
all 9644
imp 9645 89
imp 9642 9646
imp 9637 9647
* 9493 132
+ 9649 753
s 9650
+ 9651 1
= 9652 17
imp 9653 89
all 9654
imp 9655 89
= 9652 5
imp 9657 89
all 9658
imp 9659 89
imp 113 9660
imp 9656 9661
all 9662
s 244
spec 130 9664 1101
spec 9663 247 9665
spec 9648 244 9666
+ 9608 238
+ 9668 1
= 9669 9618
imp 9670 89
all 9671
imp 9672 89
= 9611 9668
imp 9674 89
all 9675
imp 9676 89
+ 9628 9226
= 9631 9678
imp 9679 89
all 9680
imp 9681 89
+ 9678 1
= 9683 5
imp 9684 89
all 9685
imp 9686 89
imp 9687 9646
imp 9682 9688
spec 9663 8451 9665
spec 9689 247 9690
+ 9608 235
+ 9692 1
= 9693 9668
imp 9694 89
all 9695
imp 9696 89
= 9611 9692
imp 9698 89
all 9699
imp 9700 89
+ 9628 238
= 9631 9702
imp 9703 89
all 9704
imp 9705 89
+ 9702 1
= 9707 5
imp 9708 89
all 9709
imp 9710 89
imp 9711 9646
imp 9706 9712
+ 243 258
spec 9663 9714 9665
spec 9713 8451 9715
= 9664 9714
= 9610 1
imp 9718 9646
spec 115 9664 1101
spec 9719 9714 9720
= 1 9692
addS 243 117
law 9723
refl 9714
law 9725
subst 9722 9714 9664 9724 9726
mp 9717 9721 9727
mp 9701 9716 9728
+ 9608 1
= 9730 9608
imp 9731 89
all 9732
imp 9733 89
+ 9628 1
= 9735 9628
imp 9736 89
all 9737
imp 9738 89
+ 9628 5
= 9707 9740
imp 9741 89
all 9742
imp 9743 89
imp 9584 9744
imp 9739 9745
+ 9649 1
= 9747 9649
imp 9748 89
all 9749
imp 9750 89
+ 9649 17
+ 9752 1
+ 9649 5
= 9753 9754
imp 9755 89
all 9756
imp 9757 89
imp 113 9758
imp 9751 9759
all 9760
s 4395
* 9762 237
+ 9763 1
= 9764 117
imp 9765 89
all 9766
imp 9767 89
+ 9763 17
+ 9769 1
= 9770 140
imp 9771 89
all 9772
imp 9773 89
imp 113 9774
imp 9768 9775
all 9776
all 9777
spec 149 243 1101
spec 9778 243 9779
spec 9761 258 9780
spec 9746 235 9781
spec 97 243 1101
mp 9734 9782 9783
mp 242 9784 1101
mp 9697 9729 9785
mp 9677 9691 9786
+ 9617 1
= 9788 9618
imp 9789 89
all 9790
imp 9791 89
= 9669 9617
imp 9793 89
all 9794
imp 9795 89
= 9683 9632
imp 9797 89
all 9798
imp 9799 89
+ 9632 1
= 9801 5
imp 9802 89
all 9803
imp 9804 89
imp 9805 9687
imp 9800 9806
+ 9649 9493
+ 9808 1
= 9809 17
imp 9810 89
all 9811
imp 9812 89
= 9809 5
imp 9814 89
all 9815
imp 9816 89
imp 113 9817
imp 9813 9818
all 9819
spec 130 8451 1101
spec 9820 246 9821
spec 9807 247 9822
* 238 173
+ 9824 1
= 9825 9617
imp 9826 89
all 9827
imp 9828 89
= 9669 9824
imp 9830 89
all 9831
imp 9832 89
* 9226 258
= 9683 9834
imp 9835 89
all 9836
imp 9837 89
+ 9834 1
= 9839 5
imp 9840 89
all 9841
imp 9842 89
imp 9843 9687
imp 9838 9844
spec 9820 8447 9821
spec 9845 246 9846
= 8451 8447
= 9668 1
imp 9849 9687
spec 115 8451 1101
spec 9850 8447 9851
= 1 9824
mulS 235 5
law 9854
refl 8447
law 9856
subst 9853 8447 8451 9855 9857
mp 9848 9852 9858
mp 9833 9847 9859
= 9211 238
imp 9861 89
all 9862
imp 9863 89
= 9227 9226
imp 9865 89
all 9866
imp 9867 89
* 9226 5
= 9839 9869
imp 9870 89
all 9871
imp 9872 89
imp 6690 9873
imp 9868 9874
= 9494 9493
imp 9876 89
all 9877
imp 9878 89
* 9493 17
+ 9880 1
* 9493 5
= 9881 9882
imp 9883 89
all 9884
imp 9885 89
imp 113 9886
imp 9879 9887
all 9888
+ 9762 1
= 9890 117
imp 9891 89
all 9892
imp 9893 89
* 9762 17
+ 9895 1
= 9896 153
imp 9897 89
all 9898
imp 9899 89
imp 113 9900
imp 9894 9901
all 9902
all 9903
spec 162 235 1101
spec 9904 235 9905
spec 9889 6 9906
spec 9875 1 9907
spec 97 235 1101
mp 9864 9908 9909
mp 191 9910 1101
mp 9829 9860 9911
mp 9796 9823 9912
= 247 247
spec 9790 17 1101
refl 247
law 9916
mp 9914 9915 9917
intro 9918
mp 9792 9913 9919
mp 9673 9787 9920
mp 9627 9667 9921
= 247 244
= 9618 1
imp 9924 9642
spec 115 247 1101
spec 9925 244 9926
= 1 9609
refl 244
law 9929
subst 9928 244 237 1101 9930
subst 9924 237 244 9931 1101
mp 9923 9927 9932
mp 9623 9922 9933
mp 9615 9616 9934
intro 9935
imp 209 89
spec 233 1 1101
spec 232 5 9938
mp 9937 9939 1101
mp 191 9936 9940
intro 9941
dne 9942
intro 9943
intro 9944
intro 9945
gen 9946
gen 9947
gen 9948
gen 9949
gen 9950
gen 9951
mp 257 9607 9952
intro 9953
imp 367 89
spec 215 1 1101
spec 214 5 9956
mp 209 9957 8911
spec 7432 1 7433
subst 367 1 5 1101 5087
mp 109 9959 9960
mp 113 1101 9961
intro 9962
mp 9955 9958 9963
intro 9964
gen 9965
gen 9966
mp 234 9954 9967
intro 9968
spec 203 1 1101
mp 197 9970 7593
intro 9971
gen 9972
mp 227 9969 9973
intro 9974
spec 6699 1 6700
spec 6753 5 9976
imp 282 6690
imp 126 9978
spec 215 5 1101
spec 9979 1 9980
mp 113 9981 1101
mp 192 9982 1101
mp 191 9977 9983
mp 209 9984 1101
mp 6778 6779 9985
intro 9986
dne 9987
intro 9988
intro 9989
gen 9990
gen 9991
mp 220 9975 9992
intro 9993
mp 197 9970 1101
= 236 117
imp 9996 89
all 9997
imp 9998 89
spec 9997 1 1101
+ 235 5
= 10001 1
= 1 138
refl 140
law 10004
subst 10003 140 17 1101 10005
subst 317 17 140 10006 7631
= 10001 133
+ 51 3296
+ 117 198
+ 132 6
= 1 10011
= 10011 1
+ 117 221
+ 132 1116
= 10015 1
+ 51 118
+ 51 3246
= 10018 221
spec 3237 1 3238
refl 10017
law 10021
subst 10019 118 3296 10020 10022
+ 132 221
+ 51 133
= 10024 10025
+ 237 8
+ 5 3327
= 10027 10028
all 10029
spec 34 117 1101
spec 10030 51 10031
spec 10026 1 10032
subst 10016 10017 10009 10023 10033
= 10011 133
refl 10010
law 10036
subst 10035 198 221 9157 10037
subst 10013 10014 10009 10034 10038
subst 10012 10010 10009 10039 10037
+ 51 117
+ 10041 1
+ 51 132
+ 10043 5
= 10044 1
+ 10043 1
= 10046 10025
spec 1521 117 1522
spec 10047 1 10048
subst 10045 10017 10009 10023 10049
= 10001 13
= 235 1
spec 3237 51 3238
= 1 9084
= 9084 1
s 6114
s 7157
= 10057 198
refl 10056
law 10059
subst 10058 6114 117 6116 10060
addS 117 0
law 10062
subst 10055 10056 258 10061 10063
refl 9072
law 10065
subst 10054 9072 258 10064 10066
subst 10052 9072 10041 10053 10067
refl 259
law 10069
subst 10051 258 10041 10068 10070
subst 10002 10042 10009 10050 10071
subst 10002 10009 10010 10040 10072
subst 10008 198 5 8185 10073
subst 10002 140 17 10007 10074
mp 5145 10000 10075
intro 10076
mp 9999 1101 10077
intro 10078
gen 10079
mp 201 9995 10080
intro 10081
dne 10082
mp 5148 1101 10083
intro 10084
= 117 118
subst 10086 0 1 7034 7040
subst 7026 25 5 1101 10087
mp 37 1101 10088
intro 10089
dne 10090
mp 5148 1101 10091
intro 10092
mp 197 10085 10093
intro 10094
dne 10095
mp 5148 1101 10096
intro 10097
gen 10098
mp 112 1101 10099
intro 10100
dne 10101
intro 10102
intro 10103
gen 10104
gen 10105
mp 216 9994 10106
intro 10107
imp 191 89
= 8 173
imp 10110 89
all 10111
imp 10112 89
imp 10109 10113
all 10114
imp 211 10115
all 10116
imp 102 89
imp 10118 397
all 10119
ind 211
mp 102 1101 7375
intro 10122
dne 10123
intro 10124
gen 10125
mp 10120 10121 10126
= 25 258
imp 10128 89
all 10129
imp 10130 89
= 8 235
imp 10132 89
all 10133
imp 10134 89
spec 180 1 1101
spec 179 17 10136
imp 6686 89
imp 10138 9411
spec 10139 1 1101
imp 6686 9374
spec 180 17 1101
spec 10141 1 10142
mp 126 10143 1101
subst 5276 198 5 8185 10144
mp 5148 1101 10145
intro 10146
mp 6814 10140 10147
mp 6655 10137 10148
subst 10135 198 5 8185 10149
mp 10131 1101 10150
intro 10151
gen 10152
mp 201 9995 10153
intro 10154
dne 10155
mp 10113 1101 10156
intro 10157
= 8 258
imp 10159 89
all 10160
imp 10161 89
spec 102 6 1101
subst 10162 0 1 7034 10163
mp 10113 1101 10164
intro 10165
mp 197 10158 10166
intro 10167
dne 10168
intro 10169
gen 10170
intro 10171
gen 10172
mp 10117 10127 10173
mp 212 10108 10174
intro 10175
= 198 0
imp 10177 89
= 6 198
imp 10179 89
all 10180
imp 10181 89
imp 10178 10182
imp 203 10183
all 10184
imp 5663 89
= 0 198
imp 10187 89
all 10188
imp 10189 89
imp 10186 10190
ind 203
mp 5663 1101 5714
intro 10193
dne 10194
intro 10195
mp 10191 10192 10196
= 198 198
spec 10180 1 1101
refl 198
law 10200
mp 10198 10199 10201
intro 10202
intro 10203
intro 10204
gen 10205
mp 10185 10197 10206
mp 204 10176 10207
intro 10208
mp 191 9977 1101
spec 115 1 1101
spec 114 5 10211
mp 367 10212 6084
mp 209 10210 10213
mp 6778 6779 10214
intro 10215
intro 10216
gen 10217
gen 10218
mp 195 10209 10219
intro 10220
nz 1
law 10222
+ 5 198
= 10224 7122
+ 1 6
= 10226 3913
= 6 0
imp 10227 10228
+ 1 173
= 10230 13
= 173 5
imp 10231 10232
all 10233
spec 46 198 1101
spec 10234 0 10235
spec 10229 5 10236
+ 17 6
= 10238 1
+ 173 5
= 10240 1
subst 10241 5 7122 7128 1101
+ 51 13
= 1 10240
+ 1134 5
= 10245 1
+ 51 18
= 10247 221
refl 1188
law 10249
subst 10248 8 13 8670 10250
+ 1134 1
= 10252 2144
spec 1521 5 1522
spec 10253 1 10254
subst 10246 1188 10243 10251 10255
= 10240 13
refl 7
law 10258
subst 10257 6 1116 9118 10259
subst 10241 1519 10243 10256 10260
subst 10244 7 10243 10261 10259
+ 17 1116
= 10263 1
spec 2145 1 2151
subst 10264 1188 10243 10251 10265
= 10238 25
refl 10224
law 10268
subst 10267 198 221 9157 10269
subst 10239 1187 10243 10266 10270
subst 10239 10243 7 10262 10271
subst 10239 7 7122 10242 10272
mp 10225 10237 10273
mp 10177 10223 10274
mp 89 1101 10275
intro 10276
gen 10277
mp 184 1101 10278
intro 10279
dne 10280
intro 10281
gen 10282
mp 187 10221 10283
intro 10284
spec 9128 1 1101
+ 258 5
= 10287 198
subst 544 5 25 7012 6083
= 10287 1
+ 51 42
s 25
s 140
= 1 10293
= 10293 1
+ 42 51
+ 653 51
= 10297 1
+ 1 1134
spec 1189 17 1191
+ 1 2108
+ 5 9072
= 10302 8
spec 6314 51 6315
refl 10301
law 10305
subst 10303 2108 1134 10304 10306
= 6780 2147
spec 22 17 1258
spec 10308 51 10309
subst 10298 10301 10299 10307 10310
subst 10298 10299 10291 10300 10311
s 42
= 1 10297
+ 42 0
s 10315
+ 653 0
s 10317
= 10318 198
add0 42
law 10320
refl 10316
law 10322
subst 10319 10315 42 10321 10323
addS 42 0
law 10325
subst 10298 10316 10313 10324 10326
refl 10296
law 10328
subst 10314 10296 10313 10327 10329
= 10293 198
refl 10292
law 10332
subst 10331 25 42 6316 10333
subst 10295 10313 10296 10330 10334
subst 10295 10296 10291 10312 10335
subst 10294 10292 10291 10336 10333
+ 10041 5
= 10338 1
+ 51 140
= 10340 221
refl 2144
law 10342
subst 10341 25 42 6316 10343
= 10042 10017
spec 1521 17 1522
spec 10345 1 10346
subst 10339 2144 10291 10344 10347
= 10287 13
= 258 1
= 1 9072
= 9072 1
= 10056 198
refl 9107
law 10354
subst 10353 6103 17 6105 10355
addS 17 0
law 10357
subst 10352 9107 173 10356 10358
refl 2108
law 10360
subst 10351 2108 173 10359 10361
subst 10350 2108 1134 10304 10362
refl 174
law 10364
subst 10349 173 1134 10363 10365
subst 10290 10252 10291 10348 10366
subst 10290 10291 10292 10337 10367
subst 10288 25 5 10289 10368
mp 175 10286 10369
intro 10370
mp 9130 1101 10371
intro 10372
gen 10373
mp 112 1101 10374
intro 10375
dne 10376
intro 10377
gen 10378
gen 10379
mp 181 10285 10380
intro 10381
spec 135 1 1101
+ 118 5
= 10384 18
= 3247 118
= 3246 117
imp 10386 10387
= 6920 8
= 2926 5
imp 10389 10390
all 10391
spec 40 118 1101
spec 10392 17 10393
spec 10388 5 10394
+ 3246 17
= 10396 1
+ 1 653
+ 138 5
= 1 10399
= 10399 1
+ 591 5
= 10402 1
+ 5 3296
spec 2149 1 2150
spec 32 117 10405
+ 17 3246
= 10407 25
refl 2147
law 10409
subst 10408 118 3296 10020 10410
+ 17 133
= 6789 10412
spec 2270 117 2271
spec 10413 1 10414
subst 10403 2147 10404 10411 10415
subst 10403 10404 10398 10406 10416
= 10399 13
refl 164
law 10419
subst 10418 140 653 6605 10420
subst 10401 6780 10398 10417 10421
subst 10400 164 10398 10422 10420
+ 3296 5
+ 6660 17
= 10425 1
+ 1 140
+ 5 138
= 10428 8
refl 10427
law 10430
subst 10429 140 653 6605 10431
+ 6660 1
= 10433 3225
spec 22 117 1258
spec 10434 5 10435
subst 10426 10427 10398 10432 10436
= 10396 42
refl 10384
law 10439
subst 10438 118 3296 10020 10440
subst 10397 10424 10398 10437 10441
subst 10397 10398 164 10423 10442
subst 10397 164 18 1101 10443
mp 10385 10395 10444
mp 119 10383 10445
intro 10446
mp 137 1101 10447
intro 10448
gen 10449
mp 167 1101 10450
intro 10451
dne 10452
intro 10453
gen 10454
gen 10455
gen 10456
mp 172 10382 10457
intro 10458
+ 888 1
= 10460 151
imp 10461 89
all 10462
imp 10463 89
+ 4366 1
= 10465 888
imp 10466 89
all 10467
imp 10468 89
+ 3997 439
+ 888 10470
= 10471 151
spec 10467 10470 1101
+ 863 64
+ 4366 10474
= 10475 4018
= 1 6933
refl 6921
law 10478
subst 10477 6921 132 1101 10479
subst 5229 132 6921 10480 9528
* 6933 5
+ 863 10482
+ 4366 10483
* 6933 1
= 10484 10485
= 1 3246
refl 118
law 10488
subst 10487 118 17 1101 10489
subst 317 17 118 10490 7631
= 10484 1
+ 3997 4577
+ 3208 10493
+ 64 10494
* 6921 118
* 6933 3246
= 1 10497
= 10497 1
* 6667 3296
+ 17 753
* 10501 6660
= 10502 1
+ 64 3997
+ 3208 4577
+ 10504 10505
+ 4090 863
+ 3215 4588
+ 10507 10508
= 10509 1
+ 3997 10505
+ 64 10511
+ 863 10508
+ 4090 10513
= 10514 4122
+ 863 3220
+ 863 1
+ 3215 10517
= 10516 10518
+ 4577 8
+ 5 4786
= 10520 10521
all 10522
spec 34 3997 1101
spec 10523 3208 10524
spec 10519 4577 10525
refl 10512
law 10527
subst 10515 10511 10494 10526 10528
+ 10507 1
+ 4090 10517
= 10530 10531
+ 865 5
+ 10533 1
+ 865 8
= 10534 10535
all 10536
spec 23 64 1101
spec 10537 3997 10538
spec 10532 10505 10539
subst 10510 10512 10495 10529 10540
* 5 3296
* 237 3296
+ 10542 10543
* 17 6660
* 753 6660
+ 10545 10546
= 10547 1
+ 10504 10543
+ 10507 10546
= 10550 10530
= 10546 1
+ 595 888
+ 754 4366
= 10554 1
+ 3208 888
+ 3215 4366
= 10557 3220
spec 3258 117 3259
refl 10556
law 10560
subst 10558 888 4577 10559 10561
+ 1 4366
= 10554 10563
refl 10553
law 10565
subst 10564 595 3208 3260 10566
subst 10555 10556 10505 10562 10567
* 753 8
+ 754 756
= 10569 10570
spec 8961 1 8962
spec 10571 117 10572
subst 10552 10553 10505 10568 10573
refl 10549
law 10575
subst 10551 10543 10505 10574 10576
+ 1 10546
= 10547 10578
= 10545 1
+ 59 3997
+ 69 863
+ 1 863
= 10582 10583
= 70 2741
spec 66 5 1101
spec 10585 1 10586
refl 10581
law 10588
subst 10584 59 64 10587 10589
spec 2516 1 2517
spec 72 117 10591
subst 10580 10581 10504 10590 10592
refl 10544
law 10594
subst 10579 10542 10504 10593 10595
subst 10548 10549 10506 10577 10596
* 10501 1
+ 70 756
= 10598 10599
spec 2656 237 2657
spec 10600 3296 10601
subst 10503 10544 10506 10597 10602
subst 10503 10506 10495 10541 10603
* 6667 118
* 10501 3246
= 10606 10598
refl 10605
law 10608
subst 10607 118 3296 10020 10609
* 1 3246
= 10497 10611
spec 6386 5 6387
refl 10496
law 10614
subst 10612 6921 6667 10613 10615
subst 10499 10605 10500 10610 10616
subst 10499 10500 10495 10604 10617
subst 10498 10496 10495 10618 10615
+ 3208 3997
+ 64 10620
+ 4577 10621
+ 3215 863
+ 4090 10623
+ 4588 10624
= 10625 1
+ 4577 10620
+ 64 10627
+ 4588 10623
+ 4090 10629
= 10630 4122
= 10629 1
+ 4577 3997
+ 3208 10633
+ 4588 863
+ 3215 10635
= 10636 3220
+ 4588 1
+ 1 4588
= 10638 10639
spec 15 4577 1101
spec 10640 3997 10641
refl 10634
law 10643
subst 10637 10633 10493 10642 10644
+ 4588 3220
+ 3215 10638
= 10646 10647
* 237 3179
+ 10649 8
+ 10649 1
+ 5 10651
= 10650 10652
all 10653
spec 34 4577 1101
spec 10654 3208 10655
spec 10648 3997 10656
subst 10632 10634 10494 10645 10657
refl 10628
law 10659
subst 10631 10627 10494 10658 10660
+ 4588 4122
+ 4090 10638
= 10662 10663
spec 10654 64 10655
spec 10664 10620 10665
subst 10626 10628 10495 10661 10666
* 6921 1
+ 3997 10668
+ 4577 10669
+ 4588 10483
= 10671 10638
= 10483 1
+ 64 3208
+ 3997 10674
+ 4090 3215
+ 863 10676
= 10677 1
+ 3997 3208
+ 64 10679
+ 863 3215
+ 4090 10681
= 10682 4122
= 10517 10583
spec 15 3997 1101
spec 10684 3208 10685
refl 10680
law 10687
subst 10683 10679 10620 10686 10688
+ 863 4122
= 10690 10531
spec 10523 64 10524
spec 10691 3208 10692
subst 10678 10680 10621 10689 10693
= 10483 10517
= 10482 1
* 6667 1
* 10501 5
= 10698 1
+ 59 595
+ 69 754
= 10701 1
+ 64 595
+ 4090 754
= 10704 4122
refl 10703
law 10706
subst 10705 595 3208 3260 10707
= 10701 3264
refl 10700
law 10710
subst 10709 59 64 10587 10711
subst 10702 10703 10674 10708 10712
spec 10600 1 10601
subst 10699 10700 10674 10713 10714
= 10482 64
refl 10668
law 10717
subst 10716 6921 6667 10613 10718
subst 10696 10697 10674 10715 10719
refl 10669
law 10721
subst 10695 10668 10674 10720 10722
subst 10673 10675 10621 10694 10723
refl 10670
law 10725
subst 10672 10669 10621 10724 10726
+ 1 10483
= 10484 10728
+ 888 10669
refl 10730
law 10731
subst 10729 888 4577 10559 10732
subst 10492 10670 10622 10727 10733
subst 10492 10622 10495 10667 10734
subst 10492 10495 10496 10619 10735
subst 10486 118 17 10491 10736
subst 10476 6921 132 10481 10737
mp 10472 10473 10738
intro 10739
mp 10469 1101 10740
intro 10741
gen 10742
mp 121 1101 10743
intro 10744
dne 10745
mp 10464 1101 10746
intro 10747
gen 10748
mp 136 1101 10749
intro 10750
dne 10751
intro 10752
intro 10753
gen 10754
gen 10755
gen 10756
gen 10757
mp 163 10459 10758
intro 10759
+ 3168 1
= 10761 138
imp 10762 89
all 10763
imp 10764 89
+ 3178 1
= 10766 3168
imp 10767 89
all 10768
imp 10769 89
+ 3168 8
= 10771 138
spec 10768 8 1101
+ 3178 18
= 10774 3296
= 10774 6934
= 10774 1
+ 5 3361
+ 1 10778
+ 6921 118
+ 6933 3246
= 1 10781
= 10781 1
+ 6667 3296
+ 10501 6660
= 10785 1
+ 1 3361
+ 5 10787
spec 32 3361 10405
+ 237 3296
+ 5 10790
+ 753 6660
+ 17 10792
= 10793 25
= 10792 1
+ 1 3168
+ 5 3178
= 10797 8
spec 6386 117 6387
refl 10796
law 10800
subst 10798 3168 3361 10799 10801
+ 3179 8
+ 5 6515
= 10803 10804
all 10805
spec 34 237 1101
spec 10806 1 10807
spec 6271 117 10808
subst 10795 10796 10787 10802 10809
refl 10791
law 10811
subst 10794 10790 10787 10810 10812
+ 10501 1
+ 17 6269
= 10814 10815
spec 2270 237 2271
spec 10816 3296 10817
subst 10786 10791 10788 10813 10818
subst 10786 10788 10779 10789 10819
+ 6667 118
+ 10501 3246
= 10822 10814
refl 10821
law 10824
subst 10823 118 3296 10020 10825
+ 1 3246
= 10781 10827
refl 10780
law 10829
subst 10828 6921 6667 10613 10830
subst 10783 10821 10784 10826 10831
subst 10783 10784 10779 10820 10832
subst 10782 10780 10779 10833 10830
+ 3361 13
+ 7256 6751
= 10836 1
+ 1 6667
+ 117 10838
+ 5 10501
+ 132 10840
= 10841 1
+ 117 6667
+ 1 10843
+ 132 10501
+ 5 10845
= 10846 8
+ 132 25
= 10848 10412
spec 10030 5 10031
spec 10849 237 10850
refl 10844
law 10852
subst 10847 10843 10778 10851 10853
spec 10030 1 10031
spec 3226 6667 10855
subst 10842 10844 10779 10854 10856
+ 237 13
+ 117 10858
+ 753 6751
+ 132 10860
= 10861 133
= 10860 1
+ 1 6921
+ 5 6933
= 10865 8
refl 10864
law 10867
subst 10866 6921 6667 10613 10868
spec 6271 5 10808
subst 10863 10864 10838 10869 10870
refl 10859
law 10872
subst 10862 10858 10838 10871 10873
+ 7256 1
+ 132 6269
= 10875 10876
= 8715 10027
all 10878
spec 23 117 1101
spec 10879 237 10880
spec 10877 13 10881
subst 10837 10859 10839 10874 10882
subst 10837 10839 10779 10857 10883
+ 3361 8
+ 7256 18
= 10886 10875
refl 10885
law 10888
subst 10887 8 13 8670 10889
+ 1 18
= 10774 10891
refl 10771
law 10893
subst 10892 3168 3361 10799 10894
subst 10777 10885 10835 10890 10895
subst 10777 10835 10779 10884 10896
subst 10777 10779 10780 10834 10897
subst 10776 118 17 10491 10898
subst 10775 6921 132 10481 10899
mp 10772 10773 10900
intro 10901
mp 10770 1101 10902
intro 10903
gen 10904
mp 121 1101 10905
intro 10906
dne 10907
mp 10765 1101 10908
intro 10909
gen 10910
mp 136 1101 10911
intro 10912
dne 10913
intro 10914
intro 10915
gen 10916
gen 10917
gen 10918
gen 10919
mp 150 10760 10920
intro 10921
= 3224 17
spec 7459 8 1101
+ 237 18
= 10925 1
= 10925 13
= 1 2926
refl 3246
law 10929
subst 10928 3246 117 1101 10930
refl 117
law 10932
subst 3677 117 3246 10931 10933
+ 1 6660
+ 2926 5
= 1 10936
= 10936 1
+ 6801 5
= 10939 1
+ 5 3236
spec 32 132 10405
+ 17 6921
= 10943 25
spec 3329 1 3330
refl 3225
law 10946
subst 10944 133 3236 10945 10947
+ 17 3327
= 6802 10949
spec 2270 132 2271
spec 10950 1 10951
subst 10940 3225 10941 10948 10952
subst 10940 10941 10935 10942 10953
= 10936 13
spec 3329 5 3330
refl 3247
law 10957
subst 10955 3246 6660 10956 10958
subst 10938 10433 10935 10954 10959
subst 10937 3247 10935 10960 10958
+ 132 13
+ 237 6751
= 10963 1
+ 5 2926
= 10965 8
refl 10827
law 10967
subst 10966 3246 6660 10956 10968
spec 6272 1 6273
spec 10029 5 10970
subst 10964 10827 10935 10969 10971
= 10925 3327
refl 3224
law 10974
subst 10973 8 13 8670 10975
subst 10926 10962 10935 10972 10976
subst 10926 10935 3247 10961 10977
subst 10927 3246 117 10934 10978
subst 10926 118 17 10491 10979
mp 10923 10924 10980
intro 10981
mp 7461 1101 10982
intro 10983
gen 10984
mp 121 1101 10985
intro 10986
dne 10987
mp 6844 1101 10988
intro 10989
gen 10990
mp 121 1101 10991
intro 10992
dne 10993
intro 10994
intro 10995
gen 10996
gen 10997
gen 10998
mp 131 10922 10999
intro 11000
= 7122 1
spec 111 0 1101
= 6103 1
subst 11004 5 1 1101 7125
mp 11002 11003 11005
intro 11006
intro 11007
gen 11008
gen 11009
mp 116 11001 11010
intro 11011
= 1246 198
spec 105 51 1101
= 1 6
subst 11015 198 221 9157 10201
subst 9145 221 198 11016 1251
mp 11013 11014 11017
intro 11018
gen 11019
mp 108 11012 11020
intro 11021
spec 100 1 1101
mp 3 11023 7848
intro 11024
gen 11025
mp 103 11022 11026
intro 11027
= 3913 1
spec 95 0 1101
mp 11029 11030 9149
intro 11031
gen 11032
mp 98 11028 11033
intro 11034
* 1 0
= 11036 0
spec 90 0 1101
mul0 1
law 11039
mp 11037 11038 11040
intro 11041
gen 11042
mp 93 11035 11043
intro 11044
* 69 198
* 5 198
* 17 11047
= 11046 11048
imp 84 11049
all 11050
* 59 0
* 5 11036
= 11052 11053
ind 84
* 69 0
= 11056 1
= 5722 70
= 1 5718
refl 11036
law 11060
subst 11059 11036 0 11040 11061
refl 5718
law 11063
subst 11058 0 11036 11062 11064
= 1 5722
subst 11066 5718 0 5730 11064
subst 5063 5718 11053 11065 11067
mul0 59
law 11069
subst 11057 0 11053 11068 11070
mp 11054 11055 11071
* 499 6
= 11073 1
+ 82 69
* 499 5
+ 11076 499
= 11077 1
+ 83 69
* 117 69
+ 11080 499
= 11081 1
+ 59 5
* 17 11083
+ 69 17
* 117 11085
= 11086 304
* 17 6
= 1 11088
mulS 5 1
law 11090
refl 11047
law 11092
subst 11089 11047 11083 11091 11093
refl 11084
law 11095
subst 11087 11083 11047 11094 11096
= 1 11086
* 117 479
+ 11080 304
= 11099 11100
spec 4034 59 4035
spec 11101 5 11102
subst 11098 11084 11079 11103 11096
subst 11082 11084 11048 11097 11104
+ 1 499
= 11077 11106
refl 11075
law 11108
subst 11107 82 83 1101 11109
subst 11078 11079 11048 11105 11110
mulS 69 1
law 11112
subst 11074 11075 11048 11111 11113
intro 11114
gen 11115
mp 11051 11072 11116
gen 11117
gen 11118
mp 87 11045 11119
intro 11120
* 626 5
= 11122 1
* 1 18
* 5 626
= 11125 1
+ 2741 64
+ 3997 4090
= 11128 1
+ 70 64
+ 153 4090
= 11131 7338
spec 66 1 1101
spec 65 5 11133
refl 11130
law 11135
subst 11132 64 59 11134 11136
+ 1 4090
= 11128 11138
spec 65 17 11133
refl 11127
law 11141
subst 11139 2741 70 11140 11142
subst 11129 11130 77 11137 11143
* 5 118
+ 3997 59
= 11145 11146
spec 74 1 1101
spec 73 17 11148
spec 11147 5 11149
subst 11126 11127 77 11144 11150
* 626 1
* 1 626
= 11152 11153
spec 66 18 1101
spec 11154 1 11155
subst 11123 11124 77 11151 11156
gen 11157
gen 11158
gen 11159
mp 81 11121 11160
intro 11161
* 17 10224
* 17 198
+ 69 11164
= 11163 11165
imp 72 11166
all 11167
* 5 3913
+ 59 5718
= 11169 11170
ind 72
* 17 7122
= 11173 1
= 69 1
+ 59 0
+ 69 0
= 11177 479
refl 11176
law 11179
subst 11178 0 5718 11067 11180
= 1 11177
add0 59
law 11183
subst 11182 11176 59 11184 11180
subst 11175 11176 11170 11181 11185
= 11173 70
refl 11169
law 11188
subst 11187 3913 1 9149 11189
subst 11174 59 11170 11186 11190
mp 11171 11172 11191
* 117 10238
= 11193 1
* 17 9
s 18
* 117 11196
= 11197 1
+ 68 17
* 117 18
+ 11200 117
= 11201 1
+ 71 17
+ 499 153
+ 11204 117
= 11205 1
+ 70 17
+ 69 11207
+ 153 117
+ 499 11209
= 11210 500
* 117 6
= 1 11212
mulS 17 1
law 11214
refl 11164
law 11216
subst 11213 11164 11207 11215 11217
refl 11208
law 11219
subst 11211 11207 11164 11218 11220
+ 11204 1
+ 499 7338
= 11222 11223
+ 7902 1
+ 264 8
= 11225 11226
all 11227
spec 23 69 1101
spec 11228 70 11229
spec 11224 17 11230
subst 11206 11208 11165 11221 11231
= 11201 3296
refl 11199
law 11234
subst 11233 68 71 1101 11235
subst 11202 11203 11165 11232 11236
mulS 17 8
law 11238
subst 11198 11199 11165 11237 11239
= 11193 304
addS 5 1
law 11242
refl 11163
law 11244
subst 11241 10224 9 11243 11245
subst 11194 11195 11165 11240 11246
intro 11247
gen 11248
mp 11168 11192 11249
gen 11250
gen 11251
mp 75 11162 11252
intro 11253
* 198 5
= 11047 11255
imp 65 11256
all 11257
= 11036 48
ind 65
= 5718 1
= 1 701
refl 48
law 11263
subst 11262 48 0 6107 11264
subst 11261 0 48 11265 11040
mp 11259 11260 11266
= 11088 1
= 11085 1
+ 64 5
* 6 17
= 1 11271
spec 62 1 1101
spec 61 5 11273
refl 11255
law 11275
subst 11272 11255 11270 11274 11276
= 11085 42
refl 11083
law 11279
subst 11278 59 64 1101 11280
subst 11269 11270 11255 11277 11281
subst 11268 11083 11255 11282 11091
intro 11283
gen 11284
mp 11258 11267 11285
gen 11286
mp 67 11254 11287
intro 11288
* 6 198
+ 11047 198
= 11290 11291
imp 61 11292
all 11293
+ 11036 0
= 8325 11295
ind 61
= 8329 1
= 1 5719
add0 11036
law 11300
refl 11295
law 11302
subst 11299 11295 11036 11301 11303
subst 5063 11036 11295 11304 11062
subst 11298 0 11295 11305 8333
mp 11296 11297 11306
* 173 6
= 11308 1
+ 9419 173
= 11310 1
+ 60 6
+ 69 5
+ 11313 173
= 11314 1
+ 60 5
s 11316
+ 11313 17
s 11318
= 11319 1
+ 11083 1
s 11321
+ 11085 5
s 11323
= 11324 1
+ 11083 198
+ 11085 6
= 11327 10226
refl 11326
law 11329
subst 11328 11083 11047 11094 11330
= 1 11327
addS 11083 1
law 11333
subst 11332 11326 11322 11334 11330
subst 11325 11326 11291 11331 11335
= 11319 198
+ 11313 1
+ 479 5
= 11338 11339
+ 7839 1
+ 500 5
= 11341 11342
all 11343
spec 29 59 1101
spec 11344 1 11345
spec 11340 5 11346
refl 11317
law 11348
subst 11337 11316 11321 11347 11349
subst 11320 11322 11291 11336 11350
addS 60 5
law 11352
subst 11315 11317 11291 11351 11353
= 11310 10230
subst 11355 58 60 1101 8466
subst 11311 11312 11291 11354 11356
mulS 6 1
law 11358
subst 11309 8464 11291 11357 11359
intro 11360
gen 11361
mp 11294 11307 11362
gen 11363
mp 63 11289 11364
intro 11365
* 51 198
= 11367 198
imp 56 11368
all 11369
* 51 0
= 11371 0
ind 56
mul0 51
law 11374
mp 11372 11373 11375
* 51 6
= 11377 1
+ 55 51
+ 1337 51
= 11380 1
+ 55 0
s 11382
+ 1337 0
s 11384
= 11385 1
s 55
s 1337
= 11388 198
refl 11387
law 11390
subst 11389 55 1 1101 11391
= 11385 198
add0 55
law 11394
refl 11383
law 11396
subst 11393 11382 55 11395 11397
subst 11386 11387 198 11392 11398
addS 55 0
law 11400
subst 11381 11383 198 11399 11401
mulS 51 1
law 11403
subst 11378 11379 198 11402 11404
intro 11405
gen 11406
mp 11370 11376 11407
mp 57 11366 11408
intro 11409
= 2501 1
+ 11036 1
+ 5718 5
= 11413 1
= 11413 13
refl 11412
law 11416
subst 11415 11036 0 11040 11417
subst 11414 2 1 7848 11418
mulS 1 0
law 11420
subst 11411 11412 1 11419 11421
gen 11422
mp 54 11410 11423
intro 11424
* 0 198
= 11426 0
imp 49 11427
all 11428
* 0 0
= 11430 0
ind 49
mul0 0
law 11433
mp 11431 11432 11434
* 0 6
= 11436 1
+ 48 0
+ 701 0
= 11439 1
add0 48
law 11441
subst 11440 48 0 1101 11442
mulS 0 1
law 11444
subst 11437 11438 0 11443 11445
intro 11446
gen 11447
mp 11429 11435 11448
mp 50 11425 11449
intro 11450
= 118 25
imp 11452 5992
= 133 8
imp 11454 7917
all 11455
spec 40 17 1101
spec 11456 5 11457
spec 11453 1 11458
= 653 1
spec 14 5 1250
subst 11460 13 8 11461 1101
subst 7019 42 8 11462 6316
mp 36 11459 11463
intro 11464
gen 11465
gen 11466
gen 11467
mp 47 11451 11468
intro 11469
+ 17 198
= 11471 10224
imp 11472 37
imp 38 11473
all 11474
= 7122 3913
imp 11476 109
ind 38
subst 11004 3913 1 9149 1101
subst 281 7122 1 11479 7128
intro 11480
mp 11477 11478 11481
= 10292 9
inj 25 8
law 11484
+ 117 6
= 11486 1
subst 11487 10224 9 11243 1101
= 1 11486
addS 17 1
law 11490
refl 11471
law 11492
subst 11489 11471 10292 11491 11493
subst 10295 11471 9 11488 11494
mp 11483 11485 11495
mp 36 1101 11496
intro 11497
intro 11498
gen 11499
mp 11475 11482 11500
gen 11501
gen 11502
mp 41 11470 11503
intro 11504
+ 117 18
= 11506 1
+ 626 5
= 11508 1
+ 6751 1
+ 17 118
= 643 11511
spec 2270 17 2271
spec 11512 1 11513
= 11508 13
refl 19
law 11516
subst 11515 18 6751 6761 11517
subst 11509 11510 31 11514 11518
= 1 11508
+ 626 1
+ 117 25
= 11521 11522
spec 3249 5 3250
spec 11523 1 11524
subst 11520 19 20 11525 11517
subst 11507 19 31 11519 11526
gen 11527
gen 11528
gen 11529
mp 35 11505 11530
intro 11531
+ 17 13
+ 140 17
= 1 11534
spec 3249 1 3250
spec 2269 5 11536
refl 26
law 11538
subst 11535 26 11533 11537 11539
= 11506 118
refl 20
law 11542
subst 11541 8 13 8670 11543
subst 11507 11533 26 11540 11544
subst 11509 20 26 11545 11525
gen 11546
gen 11547
gen 11548
mp 30 11532 11549
intro 11550
+ 18 198
+ 17 10224
= 11552 11553
imp 21 11554
all 11555
+ 8 0
+ 5 3913
= 11557 11558
ind 21
+ 18 0
= 11561 1
= 18 25
= 1 7122
refl 3913
law 11565
subst 11564 3913 1 9149 11566
subst 11563 1 3913 11567 7130
add0 8
law 11569
subst 11562 8 11558 11568 11570
mp 11559 11560 11571
+ 626 6
= 11573 1
s 19
s 11508
= 11576 1
s 20
s 11506
= 11579 1
+ 17 9
+ 117 11196
= 11582 118
= 1 10238
subst 11584 10224 9 11243 10269
refl 11581
law 11586
subst 11583 9 10224 11585 11587
= 1 11582
addS 17 8
law 11590
subst 11589 11581 11578 11591 11587
subst 11580 11581 11553 11588 11592
= 11576 198
refl 11575
law 11595
subst 11594 19 20 1101 11596
subst 11577 11578 11553 11593 11597
addS 18 1
law 11599
subst 11574 11575 11553 11598 11600
intro 11601
gen 11602
mp 11556 11572 11603
gen 11604
gen 11605
mp 24 11551 11606
intro 11607
+ 198 5
= 10224 11609
imp 14 11610
all 11611
= 3913 2
ind 14
= 1 8705
refl 2
law 11616
subst 11615 2 1 7848 11617
subst 11002 1 2 11618 9149
mp 11613 11614 11619
= 11196 1
s 13
+ 6 17
= 1 11623
spec 11 1 1101
spec 10 5 11625
refl 11609
law 11627
subst 11624 11609 11622 11626 11628
= 11196 198
refl 9
law 11631
subst 11630 8 13 1101 11632
subst 11621 11622 11609 11629 11633
subst 10239 9 11609 11634 11243
intro 11635
gen 11636
mp 11612 11620 11637
gen 11638
mp 16 11608 11639
intro 11640
+ 6 198
s 10224
= 11642 11643
imp 10 11644
all 11645
+ 198 0
= 11647 9146
ind 10
+ 6 0
= 11650 1
subst 10179 1 3913 11567 10201
add0 198
law 11653
subst 11651 198 9146 11652 11654
mp 11648 11649 11655
+ 173 6
= 11657 1
s 7
s 10240
= 11660 1
s 9
s 11196
= 11663 198
refl 11662
law 11665
subst 11664 9 10224 11585 11666
= 11660 198
refl 11659
law 11669
subst 11668 7 9 1101 11670
subst 11661 11662 11643 11667 11671
addS 6 1
law 11673
subst 11658 11659 11643 11672 11674
intro 11675
gen 11676
mp 11646 11656 11677
gen 11678
mp 12 11641 11679
intro 11680
+ 0 198
= 11682 198
imp 3 11683
all 11684
= 5725 0
ind 3
mp 11686 11687 5727
+ 0 6
= 11689 1
s 2
s 8705
= 11692 198
refl 11691
law 11694
subst 11693 2 1 1101 11695
addS 0 1
law 11697
subst 11690 11691 198 11696 11698
intro 11699
gen 11700
mp 11685 11688 11701
mp 4 11681 11702"
set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
theorem compactCertificateExact : CompactPA.verified target CompactHints.rows CompactHints.root = some certificate := by rfl
theorem verified : Peanis.accept .pa target certificate = true := CompactPA.verify_sound compactCertificateExact
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → (n1 = ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))))) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + n1) = ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)))) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)))) → False)) → False) → (((Nat.succ 0) + n1) = ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))))) → ((((∀ n2 : Nat, (((((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) + n2) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) = n1) → False)) → False)))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → (n1 = ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + n1) = ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)))))))) → (n1 = (Nat.succ 0))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ 0) + n2) = ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))))) → (((Nat.succ 0) + n1) = ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))))) ∧ ((∃ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) + n2) = (Nat.succ 0))) → (n1 = 0))) → (∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) = n1)))))) :=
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
