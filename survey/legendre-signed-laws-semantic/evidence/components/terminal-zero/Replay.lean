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
v n11
= 85 348
imp 349 10
all 350
imp 351 10
v n12
= 90 353
imp 354 10
all 355
imp 356 10
= 2 348
imp 96 358
imp 357 359
all 360
imp 361 10
imp 352 362
imp 363 10
* 353 6
+ 348 365
v n10
+ 367 33
* 353 2
+ 368 369
= 366 370
imp 371 10
all 372
imp 373 10
imp 374 10
all 375
imp 376 10
+ 282 365
+ 40 26
+ 379 369
= 378 380
imp 381 10
all 382
imp 383 10
imp 384 10
all 385
imp 386 10
* 348 282
* 367 40
+ 388 389
+ 390 365
* 348 40
* 367 282
+ 392 393
+ 394 104
+ 395 369
= 391 396
imp 397 10
all 398
imp 399 10
imp 400 10
all 401
imp 402 10
* 348 2
= 404 26
imp 405 10
all 406
imp 407 10
imp 408 266
imp 408 10
v n13
* 411 6
+ 192 412
* 411 2
+ 40 414
= 413 415
imp 416 10
all 417
imp 418 10
imp 419 10
all 420
imp 421 10
imp 422 10
all 423
imp 424 10
= 14 83
imp 425 426
imp 425 10
= 14 84
imp 428 429
imp 430 10
imp 427 431
imp 432 10
imp 410 433
imp 434 10
imp 409 435
imp 436 10
= 404 104
imp 438 10
all 439
imp 440 10
imp 441 118
imp 441 10
+ 33 414
= 413 444
imp 445 10
all 446
imp 447 10
imp 448 10
all 449
imp 450 10
imp 451 10
all 452
imp 453 10
= 6 83
imp 454 455
imp 454 10
= 6 84
imp 457 458
imp 459 10
imp 456 460
imp 461 10
imp 443 462
imp 463 10
imp 442 464
imp 465 10
= 404 4
imp 467 10
all 468
imp 469 10
= 2 82
imp 470 471
imp 470 10
+ 26 414
= 413 474
imp 475 10
all 476
imp 477 10
imp 478 10
all 479
imp 480 10
imp 481 10
all 482
imp 483 10
imp 484 95
imp 484 10
= 2 84
imp 486 487
imp 488 10
imp 485 489
imp 490 10
imp 473 491
imp 492 10
imp 472 493
imp 494 10
s 84
* 496 6
+ 14 497
* 4 0
* 496 2
+ 499 500
= 498 501
imp 502 10
all 503
imp 504 10
imp 505 10
all 506
imp 507 10
imp 495 508
imp 466 509
imp 437 510
imp 403 511
imp 387 512
imp 377 513
imp 364 514
all 515
all 516
all 517
all 518
all 519
all 520
all 521
all 522
all 523
all 524
all 525
* 0 2
= 527 14
imp 528 10
all 529
imp 530 10
imp 531 471
imp 531 10
= 194 314
imp 534 10
all 535
imp 536 10
imp 537 10
all 538
imp 539 10
imp 540 10
all 541
imp 542 10
imp 543 95
imp 543 10
imp 545 487
imp 546 10
imp 544 547
imp 548 10
imp 533 549
imp 550 10
imp 532 551
imp 552 10
imp 471 531
imp 532 10
imp 554 555
imp 556 10
imp 553 557
all 558
all 559
all 560
* 26 6
+ 104 562
* 26 2
+ 4 564
= 563 565
imp 566 10
all 567
imp 568 10
imp 569 10
all 570
imp 571 10
= 195 4
imp 573 10
all 574
imp 575 10
imp 576 118
imp 576 10
* 33 6
+ 192 579
* 33 2
+ 26 581
= 580 582
imp 583 10
all 584
imp 585 10
imp 586 10
all 587
imp 588 10
imp 589 10
all 590
imp 591 10
imp 592 455
imp 592 10
imp 594 458
imp 595 10
imp 593 596
imp 597 10
imp 578 598
imp 599 10
imp 577 600
imp 601 10
= 195 0
imp 603 10
all 604
imp 605 10
imp 606 471
imp 606 10
+ 104 581
= 580 609
imp 610 10
all 611
imp 612 10
imp 613 10
all 614
imp 615 10
imp 616 10
all 617
imp 618 10
imp 619 95
imp 619 10
imp 621 487
imp 622 10
imp 620 623
imp 624 10
imp 608 625
imp 626 10
imp 607 627
imp 628 10
= 6 2
imp 629 630
imp 602 631
imp 572 632
all 633
all 634
all 635
all 636
all 637
imp 638 10
imp 561 639
imp 640 10
imp 641 10
imp 526 642
imp 643 10
imp 347 644"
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
* 127 1
= 246 17
imp 247 89
all 248
imp 249 89
imp 250 206
imp 250 89
* 17 17
v n5
* 254 5
+ 253 255
* 254 1
+ 142 257
= 256 258
imp 259 89
all 260
imp 261 89
imp 262 89
all 263
imp 264 89
imp 265 89
all 266
imp 267 89
= 1 51
imp 268 269
imp 268 89
s 51
= 1 272
imp 271 273
imp 274 89
imp 270 275
imp 276 89
imp 252 277
imp 278 89
imp 251 279
imp 280 89
imp 281 89
all 282
imp 283 89
all 284
all 285
imp 231 89
all 287
imp 288 89
imp 289 206
all 290
= 246 18
imp 292 89
all 293
imp 294 89
= 246 5
imp 296 89
all 297
imp 298 89
imp 295 299
imp 250 300
all 301
all 302
all 303
imp 295 250
imp 299 305
all 306
all 307
all 308
+ 17 163
+ 0 246
= 310 311
imp 312 89
all 313
imp 314 89
imp 315 89
all 316
imp 317 89
= 70 5
imp 319 89
all 320
imp 321 89
imp 318 322
all 323
all 324
+ 142 255
+ 127 257
= 326 327
imp 328 89
all 329
imp 330 89
imp 331 89
all 332
imp 333 89
+ 127 255
+ 17 257
= 335 336
imp 337 89
all 338
imp 339 89
imp 340 89
all 341
imp 342 89
= 326 336
imp 344 89
all 345
imp 346 89
imp 347 89
all 348
imp 349 89
imp 343 350
imp 334 351
all 352
all 353
all 354
all 355
* 142 5
+ 127 357
* 142 1
+ 17 359
= 358 360
imp 361 89
all 362
imp 363 89
imp 364 89
all 365
imp 366 89
+ 17 357
+ 127 359
= 368 369
imp 370 89
all 371
imp 372 89
imp 373 89
all 374
imp 375 89
imp 367 376
all 377
all 378
all 379
imp 322 318
all 381
all 382
imp 250 299
imp 299 250
imp 385 89
imp 384 386
imp 387 89
imp 367 388
all 389
all 390
all 391
= 256 327
imp 393 89
all 394
imp 395 89
imp 396 89
all 397
imp 398 89
imp 399 89
all 400
imp 401 89
imp 268 402
imp 402 268
imp 404 89
imp 403 405
imp 406 89
imp 367 407
all 408
all 409
all 410
v n6
* 412 5
+ 254 413
* 412 1
+ 142 415
= 414 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
= 257 142
imp 424 89
all 425
imp 426 89
= 5 0
imp 427 428
imp 427 89
v n7
* 431 5
+ 253 432
* 431 1
+ 412 434
= 433 435
imp 436 89
all 437
imp 438 89
imp 439 89
all 440
imp 441 89
imp 442 89
all 443
imp 444 89
= 5 51
imp 445 446
imp 445 89
= 5 272
imp 448 449
imp 450 89
imp 447 451
imp 452 89
imp 430 453
imp 454 89
imp 429 455
imp 456 89
= 257 127
imp 458 89
all 459
imp 460 89
imp 461 206
imp 461 89
+ 254 434
= 433 464
imp 465 89
all 466
imp 467 89
imp 468 89
all 469
imp 470 89
imp 471 89
all 472
imp 473 89
imp 474 269
imp 474 89
imp 476 273
imp 477 89
imp 475 478
imp 479 89
imp 463 480
imp 481 89
imp 462 482
imp 483 89
imp 484 119
imp 457 485
imp 423 486
all 487
all 488
all 489
all 490
all 491
+ 17 142
+ 493 255
+ 17 127
+ 495 257
= 494 496
imp 497 89
all 498
imp 499 89
imp 500 89
all 501
imp 502 89
imp 503 334
all 504
all 505
all 506
all 507
+ 148 255
+ 127 17
+ 510 257
= 509 511
imp 512 89
all 513
imp 514 89
imp 515 89
all 516
imp 517 89
imp 334 518
all 519
all 520
all 521
all 522
imp 334 503
all 524
all 525
all 526
all 527
+ 127 413
+ 17 415
= 529 530
imp 531 89
all 532
imp 533 89
imp 534 89
all 535
imp 536 89
+ 254 127
+ 538 413
+ 148 415
= 539 540
imp 541 89
all 542
imp 543 89
imp 544 89
all 545
imp 546 89
imp 537 547
imp 423 548
all 549
all 550
all 551
all 552
all 553
+ 161 255
* 127 17
+ 556 257
= 555 557
imp 558 89
all 559
imp 560 89
imp 561 89
all 562
imp 563 89
imp 334 564
all 565
all 566
all 567
all 568
* 17 142
+ 570 255
* 17 127
+ 572 257
= 571 573
imp 574 89
all 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 334 580
all 581
all 582
all 583
all 584
* 254 127
+ 586 413
+ 161 415
= 587 588
imp 589 89
all 590
imp 591 89
imp 592 89
all 593
imp 594 89
imp 537 595
imp 423 596
all 597
all 598
all 599
all 600
all 601
v n8
v n9
* 604 5
+ 603 605
+ 431 142
* 604 1
+ 607 608
= 606 609
imp 610 89
all 611
imp 612 89
imp 613 89
all 614
imp 615 89
+ 412 605
+ 538 608
= 617 618
imp 619 89
all 620
imp 621 89
imp 622 89
all 623
imp 624 89
* 603 412
* 431 254
+ 626 627
+ 628 605
* 603 254
* 431 412
+ 630 631
+ 632 17
+ 633 608
= 629 634
imp 635 89
all 636
imp 637 89
imp 638 89
all 639
imp 640 89
+ 17 605
* 142 127
+ 643 608
= 642 644
imp 645 89
all 646
imp 647 89
imp 648 89
all 649
imp 650 89
imp 641 651
imp 625 652
imp 616 653
all 654
all 655
all 656
all 657
all 658
all 659
all 660
all 661
= 59 17
imp 663 89
all 664
imp 665 89
imp 666 666
imp 102 667
all 668
imp 669 89
imp 92 670
imp 671 89
imp 672 89
imp 102 673
imp 674 89
all 675
+ 51 1
= 677 5
imp 678 89
all 679
imp 680 89
imp 681 212
all 682
= 677 6
imp 684 89
all 685
imp 686 89
all 687
s 127
= 7 689
imp 690 89
all 691
imp 692 89
* 689 1
+ 694 5
= 695 17
imp 696 89
all 697
imp 698 89
imp 699 89
imp 693 700
imp 701 89
imp 702 89
all 703
imp 704 89
all 705
all 706
= 7 127
imp 708 89
all 709
imp 710 89
+ 69 1
= 712 127
imp 713 89
imp 711 714
imp 715 89
imp 716 89
all 717
imp 718 89
imp 719 89
all 720
imp 721 89
imp 681 722
all 723
all 724
= 17 0
= 1 127
imp 726 727
= 677 127
imp 729 89
all 730
imp 731 89
+ 246 5
= 733 142
imp 734 89
all 735
imp 736 89
imp 737 89
imp 711 738
imp 739 89
imp 732 740
imp 741 89
imp 728 742
imp 743 89
imp 716 744
all 745
all 746
all 747
all 748
= 1 17
imp 428 750
= 677 17
imp 752 89
all 753
imp 754 89
= 7 17
imp 756 89
all 757
imp 758 89
+ 70 5
= 760 127
imp 761 89
all 762
imp 763 89
imp 764 89
imp 759 765
imp 766 89
imp 755 767
imp 768 89
imp 751 769
imp 770 89
imp 771 89
all 772
imp 773 89
all 774
all 775
imp 188 123
all 777
all 778
= 59 127
imp 780 89
all 781
imp 782 89
= 59 142
imp 784 89
all 785
imp 786 89
imp 783 666
imp 787 788
all 789
imp 790 89
imp 666 791
imp 792 89
imp 793 89
imp 783 794
imp 795 89
imp 787 666
imp 783 797
all 798
imp 799 89
imp 783 800
imp 801 89
imp 802 89
imp 666 803
imp 804 89
imp 796 805
all 806
all 807
all 808
= 359 127
imp 810 89
all 811
imp 812 89
imp 367 343
imp 813 814
all 815
all 816
all 817
all 818
= 59 254
imp 820 89
all 821
imp 822 89
imp 823 666
imp 787 824
all 825
imp 826 89
imp 787 827
imp 828 89
imp 829 89
imp 783 830
imp 831 89
imp 783 824
all 833
imp 834 89
imp 787 835
imp 836 89
imp 837 89
imp 666 838
imp 839 89
imp 832 840
imp 334 841
all 842
all 843
all 844
all 845
imp 726 428
= 7 142
imp 848 89
all 849
imp 850 89
+ 556 1
= 852 142
imp 853 89
imp 851 854
imp 855 89
imp 856 89
all 857
imp 858 89
imp 732 859
imp 860 89
imp 847 861
imp 862 89
imp 716 863
all 864
all 865
all 866
all 867
imp 428 206
imp 755 719
imp 870 89
imp 869 871
imp 872 89
imp 873 89
all 874
imp 875 89
all 876
all 877
imp 215 759
all 879
all 880
s 142
+ 882 1
s 254
= 883 884
imp 885 89
all 886
imp 887 89
* 882 5
+ 889 127
= 890 254
* 882 1
+ 892 17
= 893 254
imp 894 219
imp 891 895
imp 888 896
all 897
all 898
all 899
all 900
all 901
all 902
+ 689 1
= 904 254
imp 905 89
all 906
imp 907 89
+ 643 17
= 909 254
imp 910 89
imp 908 911
imp 912 89
= 7 254
imp 914 89
all 915
imp 916 89
+ 357 1
= 918 254
imp 919 89
imp 917 920
imp 921 89
= 127 5
= 17 1
imp 924 89
imp 923 925
imp 926 89
imp 922 927
imp 913 928
all 929
all 930
all 931
all 932
all 933
all 934
imp 744 716
imp 863 936
imp 732 937
all 938
all 939
all 940
all 941
imp 744 713
imp 863 943
all 944
all 945
all 946
all 947
+ 142 246
= 310 949
imp 950 89
all 951
imp 952 89
imp 953 89
all 954
imp 955 89
imp 771 956
all 957
all 958
all 959
= 127 0
= 5 17
imp 961 962
= 677 142
imp 964 89
all 965
imp 966 89
= 184 142
imp 968 89
all 969
imp 970 89
+ 359 17
= 972 127
imp 973 89
all 974
imp 975 89
imp 976 89
imp 971 977
imp 978 89
imp 967 979
imp 980 89
imp 963 981
imp 982 89
imp 823 797
all 984
imp 985 89
imp 783 986
imp 987 89
imp 988 89
imp 787 989
imp 990 89
imp 840 991
imp 983 992
all 993
all 994
all 995
all 996
= 25 127
imp 998 89
all 999
imp 1000 89
imp 796 89
all 1002
imp 1003 89
imp 1001 1004
all 1005
all 1006
all 1007
all 1004
all 1009
imp 322 299
imp 250 1011
all 1012
all 1013
all 1014
* 556 1
= 1016 163
imp 1017 89
all 1018
imp 1019 89
imp 322 1020
all 1021
all 1022
all 1023
imp 726 89
imp 1020 322
imp 1025 1026
all 1027
all 1028
all 1029
= 246 254
imp 1031 89
all 1032
imp 1033 89
= 246 142
imp 1035 89
all 1036
imp 1037 89
= 59 412
imp 1039 89
all 1040
imp 1041 89
imp 823 787
imp 1042 1043
all 1044
imp 1045 89
imp 1038 1046
imp 1047 89
imp 1048 89
imp 1034 1049
imp 1050 89
* 17 254
= 59 1052
imp 1053 89
all 1054
imp 1055 89
= 59 570
imp 1057 89
all 1058
imp 1059 89
= 59 572
imp 1061 89
all 1062
imp 1063 89
imp 1060 1064
imp 1056 1065
imp 1051 1066
all 1067
all 1068
all 1069
all 1070
all 1071
imp 119 322
all 1073
all 1074
imp 666 269
imp 783 1076
all 1077
= 55 17
imp 1079 89
all 1080
imp 1081 89
= 59 51
imp 1083 89
all 1084
imp 1085 89
imp 666 1086
imp 783 1087
all 1088
imp 1089 89
imp 97 1090
imp 1091 89
imp 1092 89
imp 1082 1093
imp 1094 89
imp 1078 1095
all 1096
all 1097
= 246 69
imp 1099 89
all 1100
imp 1101 89
imp 250 1102
all 1103
all 1104
all 1105
imp 783 269
imp 666 1107
all 1108
= 59 556
imp 1110 89
all 1111
imp 1112 89
imp 1113 783
imp 783 1113
imp 1115 89
imp 1114 1116
imp 1117 89
imp 1109 1118
all 1119
all 1120
all 1121
imp 787 269
imp 666 1123
all 1124
imp 1113 666
imp 666 1113
imp 1127 89
imp 1126 1128
imp 1129 89
imp 1125 1130
all 1131
all 1132
all 1133
+ 272 1
= 1135 127
imp 1136 89
all 1137
imp 1138 89
imp 269 89
imp 1140 727
imp 787 1141
all 1142
imp 1143 89
imp 1139 1144
imp 1145 89
imp 299 89
imp 1102 89
imp 1147 1148
imp 252 1149
imp 1146 1150
all 1151
all 1152
all 1153
= 1135 5
imp 1155 89
all 1156
imp 1157 89
= 1 5
imp 1140 1159
imp 666 1160
all 1161
imp 1162 89
imp 1158 1163
imp 1164 89
imp 1165 1158
all 1166
* 51 5
s 1168
= 1135 1169
imp 1170 89
all 1171
imp 1172 89
* 1 1169
+ 1174 51
= 17 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1173 1180
imp 1181 89
= 184 0
imp 1183 89
all 1184
imp 1185 89
* 183 127
s 1187
= 7 1188
imp 1189 89
all 1190
imp 1191 89
* 1 1188
+ 1193 5
= 142 1194
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
imp 1192 1199
imp 1200 89
* 5 254
s 1202
+ 1203 1
s 183
* 1205 127
s 1206
= 1204 1207
imp 1208 89
all 1209
imp 1210 89
* 1 1207
+ 1212 1202
= 142 1213
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
imp 1211 1218
imp 1219 89
imp 1201 1220
imp 1186 1221
all 1222
all 1223
imp 1182 89
imp 1224 1225
imp 1226 89
imp 1227 89
imp 1182 1228
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
all 1234
imp 1235 89
all 1236
= 677 69
imp 1238 89
all 1239
imp 1240 89
imp 681 1241
imp 755 1242
all 1243
all 1244
= 25 69
imp 1246 89
all 1247
imp 1248 89
imp 681 1249
all 1250
all 1251
= 8 127
imp 1253 89
all 1254
imp 1255 89
imp 1256 666
imp 681 1257
all 1258
imp 136 89
imp 1259 1260
imp 1261 89
imp 1262 89
imp 681 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
all 1268
all 1269
* 1188 1
+ 1271 5
= 1272 142
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 1192 1277
imp 1278 89
imp 1279 1201
all 1280
all 1281
all 1282
all 1283
imp 1201 89
all 1285
imp 1286 89
all 1287
all 1288
all 1289
* 5 5
* 5 1291
s 1292
= 58 1293
imp 1294 89
all 1295
imp 1296 89
imp 681 1297
all 1298
* 556 59
* 163 70
= 1300 1301
all 1302
all 1303
all 1304
all 1305
= 8 142
imp 1307 89
all 1308
imp 1309 89
imp 1310 823
imp 681 1311
all 1312
* 183 254
s 1314
* 1315 5
* 689 254
s 1317
* 1318 1
s 1319
= 1316 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 759 1327
imp 1001 1328
imp 1313 1329
imp 967 1330
all 1331
all 1332
all 1333
all 1334
s 70
* 5 1336
+ 1337 1
* 17 1338
s 1339
s 69
* 1341 1336
= 1340 1342
all 1343
all 1344
all 1345
imp 219 783
imp 681 1347
all 1348
* 6 142
s 1350
* 1351 1
* 689 142
s 1353
* 1354 17
s 1355
= 1352 1356
imp 1357 89
all 1358
imp 1359 89
imp 711 1360
all 1361
imp 1362 89
all 1363
imp 1364 89
imp 1349 1365
imp 755 1366
all 1367
all 1368
s 694
+ 556 5
* 1370 1371
+ 17 1372
* 1 1371
+ 1374 17
* 1375 689
+ 1376 5
= 1373 1377
all 1378
all 1379
all 1380
all 1381
= 184 1354
imp 1383 89
all 1384
imp 1385 89
* 1 1354
+ 1387 17
= 254 1388
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
imp 1386 1393
imp 1394 89
* 1354 1
= 1396 5
imp 1397 89
all 1398
imp 1399 89
+ 254 5
= 1401 1388
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
imp 1386 1406
imp 1407 89
imp 1400 1408
imp 1395 1409
all 1410
all 1411
all 1412
all 1413
all 1414
imp 1256 787
imp 681 1416
all 1417
= 5 1388
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1386 1423
imp 1424 89
= 184 254
imp 1426 89
all 1427
imp 1428 89
* 183 412
s 1430
= 7 1431
imp 1432 89
all 1433
imp 1434 89
* 1 1431
+ 1436 5
= 431 1437
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
imp 1435 1442
imp 1443 89
= 127 1437
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
imp 1435 1449
imp 1450 89
imp 1444 1451
imp 1429 1452
all 1453
all 1454
imp 1455 89
imp 1425 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1256 1461
imp 1418 1462
imp 732 1463
all 1464
all 1465
all 1466
all 1467
imp 1201 1310
all 1469
all 1470
all 1471
all 1472
= 184 689
imp 1474 89
all 1475
imp 1476 89
+ 694 17
= 1478 142
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
imp 1477 1483
imp 1484 89
= 695 142
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
imp 693 1490
imp 1491 89
imp 1492 119
imp 1485 1493
all 1494
all 1495
all 1496
all 1497
imp 1201 1279
all 1499
all 1500
all 1501
all 1502
= 7 1354
imp 1504 89
all 1505
imp 1506 89
+ 1387 5
= 254 1508
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
imp 1507 1513
imp 1514 89
imp 1515 119
imp 1395 1516
all 1517
all 1518
all 1519
all 1520
all 1521
= 143 5
imp 1523 89
all 1524
imp 1525 89
* 183 142
s 1527
= 7 1528
imp 1529 89
all 1530
imp 1531 89
* 1 1528
+ 1533 5
= 127 1534
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
imp 1532 1539
imp 1540 89
imp 1444 1541
imp 1429 1542
all 1543
all 1544
imp 1545 89
all 1546
imp 1547 89
imp 1526 1548
imp 1259 1549
imp 681 1550
all 1551
all 1552
all 1553
all 1554
s 889
= 904 1556
imp 1557 89
all 1558
imp 1559 89
* 1 1556
+ 1561 127
= 17 1562
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1560 1567
imp 1568 89
= 184 412
imp 1570 89
all 1571
imp 1572 89
* 183 431
s 1574
= 7 1575
imp 1576 89
all 1577
imp 1578 89
* 1 1575
+ 1580 5
= 603 1581
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
imp 1579 1586
imp 1587 89
imp 1588 1201
imp 1573 1589
all 1590
all 1591
imp 1592 89
imp 1569 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
all 1601
all 1602
all 1603
all 1604
* 183 603
s 1606
= 7 1607
imp 1608 89
all 1609
imp 1610 89
* 1 1607
+ 1612 5
= 604 1613
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
imp 1611 1618
imp 1619 89
imp 1620 1444
imp 1429 1621
all 1622
all 1623
= 184 127
imp 1625 89
all 1626
imp 1627 89
= 254 1534
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 1532 1633
imp 1634 89
imp 1635 1444
imp 1628 1636
imp 1624 1637
all 1638
all 1639
all 1640
all 1641
all 1642
all 1643
all 1644
* 5 431
s 1646
+ 1647 1
= 1648 1207
imp 1649 89
all 1650
imp 1651 89
+ 1212 1646
= 142 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1652 1658
imp 1659 89
imp 1201 1660
imp 1573 1661
all 1662
all 1663
imp 1569 89
imp 1664 1665
imp 1666 89
imp 1667 89
imp 1182 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
s 412
= 184 1677
imp 1678 89
all 1679
imp 1680 89
imp 1681 1661
all 1682
all 1683
* 127 254
s 1685
+ 1686 1
s 882
* 1688 5
s 1689
= 1687 1690
imp 1691 89
all 1692
imp 1693 89
* 1 1690
+ 1695 1685
= 17 1696
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
imp 1694 1701
imp 1702 89
imp 1703 89
imp 1684 1704
imp 1705 89
imp 1706 89
imp 1182 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1676 1715
all 1716
all 1717
all 1718
imp 1676 89
all 1720
imp 1721 89
all 1722
all 1723
* 5 412
s 1725
+ 1726 1
= 1727 1207
imp 1728 89
all 1729
imp 1730 89
+ 1212 1725
= 142 1732
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
imp 1731 1737
imp 1738 89
imp 1201 1739
imp 1186 1740
all 1741
all 1742
= 904 1169
imp 1744 89
all 1745
imp 1746 89
+ 1174 127
= 17 1748
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 1747 1753
imp 1754 89
imp 1755 89
imp 1743 1756
imp 1757 89
imp 1758 89
imp 1182 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1767 269
all 1768
all 1769
= 904 1690
imp 1771 89
all 1772
imp 1773 89
+ 1695 127
= 17 1775
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
imp 1774 1780
imp 1781 89
imp 1782 89
imp 1684 1783
imp 1784 89
imp 1785 89
imp 1182 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
= 184 431
imp 1795 89
all 1796
imp 1797 89
* 5 603
s 1799
+ 1800 1
= 1801 1207
imp 1802 89
all 1803
imp 1804 89
+ 1212 1799
= 142 1806
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
imp 1805 1811
imp 1812 89
imp 1201 1813
imp 1798 1814
all 1815
all 1816
* 884 5
s 1818
= 904 1819
imp 1820 89
all 1821
imp 1822 89
* 1 1819
+ 1824 127
= 17 1825
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
imp 1823 1830
imp 1831 89
imp 1832 89
imp 1817 1833
imp 1834 89
imp 1835 89
imp 1182 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
* 1 127
= 5 1845
imp 1846 89
imp 1844 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1794 1852
all 1853
all 1854
all 1855
* 5 604
s 1857
+ 1858 1
= 1859 1207
imp 1860 89
all 1861
imp 1862 89
+ 1212 1857
= 142 1864
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
imp 1863 1869
imp 1870 89
imp 1201 1871
imp 1798 1872
all 1873
all 1874
= 883 1819
imp 1876 89
all 1877
imp 1878 89
+ 1824 142
= 17 1880
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
imp 1879 1885
imp 1886 89
imp 1887 89
imp 1875 1888
imp 1889 89
imp 1890 89
imp 1182 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
* 604 603
* 5 1900
s 1901
+ 1902 1
= 1903 1207
imp 1904 89
all 1905
imp 1906 89
+ 1212 1901
= 142 1908
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
imp 1907 1913
imp 1914 89
imp 1201 1915
imp 1798 1916
all 1917
all 1918
s 643
+ 1920 1
= 1921 1819
imp 1922 89
all 1923
imp 1924 89
+ 1824 643
= 17 1926
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
imp 1925 1931
imp 1932 89
imp 1933 89
imp 1919 1934
imp 1935 89
imp 1936 89
imp 1182 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1844 1945
imp 1899 1946
all 1947
all 1948
all 1949
all 1950
all 1951
+ 253 163
+ 51 246
= 1953 1954
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 681 1961
imp 209 1962
all 1963
all 1964
imp 1165 1140
all 1966
imp 207 123
imp 322 1968
all 1969
all 1970
+ 510 359
= 358 1972
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1979 299
imp 299 1979
imp 1981 89
imp 1980 1982
imp 1983 89
all 1984
all 1985
all 1986
+ 495 1
= 1988 5
imp 1989 89
all 1990
imp 1991 89
imp 201 1992
imp 367 1993
all 1994
all 1995
all 1996
+ 5 127
= 184 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 123
imp 367 2003
all 2004
all 2005
all 2006
imp 711 119
imp 1628 2008
imp 367 2009
all 2010
all 2011
all 2012
+ 254 357
+ 0 359
= 2014 2015
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
= 272 0
imp 2024 428
= 677 272
imp 2026 89
all 2027
imp 2028 89
= 7 272
imp 2030 89
all 2031
imp 2032 89
* 272 17
+ 2034 1
= 2035 127
imp 2036 89
imp 2033 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2029 2042
imp 2043 89
imp 2025 2044
imp 2045 89
imp 1573 1814
all 2047
all 2048
imp 2049 1665
imp 2050 89
imp 2051 89
imp 1182 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
+ 412 257
= 256 2061
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
+ 51 359
= 368 2072
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2071 2079
imp 2079 2071
imp 2081 89
imp 2080 2082
imp 2083 89
imp 2060 2084
imp 2046 2085
imp 2023 2086
imp 1146 2087
all 2088
all 2089
all 2090
all 2091
= 1135 142
imp 2093 89
all 2094
imp 2095 89
= 1 142
imp 1140 2097
imp 823 2098
all 2099
imp 2100 89
imp 2096 2101
imp 2102 89
+ 412 255
+ 0 257
= 2104 2105
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
+ 51 17
= 2114 127
imp 967 2115
= 143 51
imp 2117 89
all 2118
imp 2119 89
imp 2120 726
imp 2121 89
imp 2116 2122
imp 2123 89
= 2035 142
imp 2125 89
imp 2033 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2029 2131
imp 2132 89
imp 2025 2133
imp 2134 89
imp 1573 1872
all 2136
all 2137
imp 2138 1665
imp 2139 89
imp 2140 89
imp 1182 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
+ 17 255
= 2150 258
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
+ 51 257
= 2150 2159
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2158 2166
imp 2149 2167
imp 2135 2168
imp 2124 2169
imp 2113 2170
imp 2103 2171
all 2172
all 2173
all 2174
all 2175
all 2176
imp 2177 89
imp 2092 2178
imp 2179 89
imp 2180 89
imp 1605 2181
imp 2182 89
= 1135 431
imp 2184 89
all 2185
imp 2186 89
= 59 603
imp 2188 89
all 2189
imp 2190 89
= 1 431
imp 1140 2192
imp 2191 2193
all 2194
imp 2195 89
imp 2187 2196
imp 2197 89
= 412 272
imp 2199 89
= 434 412
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
= 434 254
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 2024 961
* 272 142
+ 2212 1
= 2213 431
imp 2214 89
imp 2033 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2029 2220
imp 2221 89
imp 2211 2222
imp 2223 89
= 412 183
= 184 603
imp 2226 89
all 2227
imp 2228 89
v n10
* 5 2230
s 2231
+ 2232 1
= 2233 1207
imp 2234 89
all 2235
imp 2236 89
+ 1212 2231
= 142 2238
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
imp 2237 2243
imp 2244 89
imp 1201 2245
imp 2229 2246
all 2247
all 2248
* 1677 5
s 2250
= 883 2251
imp 2252 89
all 2253
imp 2254 89
* 1 2251
+ 2256 142
= 17 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
imp 2255 2262
imp 2263 89
imp 2264 89
imp 2249 2265
imp 2266 89
imp 2267 89
imp 1182 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2229 1872
all 2277
all 2278
= 904 2251
imp 2280 89
all 2281
imp 2282 89
+ 2256 127
= 17 2284
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
imp 2283 2289
imp 2290 89
imp 2291 89
imp 2279 2292
imp 2293 89
imp 2294 89
imp 1182 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
+ 253 605
* 603 431
+ 2305 608
= 2304 2306
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
+ 603 608
= 2304 2317
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
+ 431 608
= 2304 2328
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2327 2338
imp 2338 2327
imp 2340 89
imp 2339 2341
imp 2342 89
imp 2316 2343
imp 2343 2316
imp 2345 89
imp 2344 2346
imp 2347 89
imp 2303 2348
imp 2276 2349
imp 2225 2350
imp 2224 2351
imp 2210 2352
imp 2205 2353
imp 2200 2354
imp 2198 2355
imp 2183 2356
all 2357
all 2358
all 2359
all 2360
all 2361
all 2362
all 2363
= 17 272
imp 2365 89
+ 643 257
= 256 2367
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2377 407
imp 407 2377
imp 2379 89
imp 2378 2380
imp 2381 89
imp 1147 2382
imp 252 2383
imp 2366 2384
imp 1146 2385
imp 2183 2386
all 2387
all 2388
all 2389
imp 252 299
imp 1102 2391
imp 2391 1102
imp 2393 89
imp 2392 2394
imp 2395 89
imp 1146 2396
all 2397
all 2398
all 2399
= 1135 412
imp 2401 89
all 2402
imp 2403 89
= 59 431
imp 2405 89
all 2406
imp 2407 89
= 1 412
imp 1140 2409
imp 2408 2410
all 2411
imp 2412 89
imp 2404 2413
imp 2414 89
= 254 272
imp 2416 89
= 415 254
imp 2418 89
all 2419
imp 2420 89
imp 2421 726
imp 2421 89
* 603 5
+ 253 2424
* 603 1
+ 431 2426
= 2425 2427
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
= 17 51
imp 2437 2438
imp 2437 89
imp 2440 2365
imp 2441 89
imp 2439 2442
imp 2443 89
imp 2423 2444
imp 2445 89
imp 2422 2446
imp 2447 89
= 415 142
imp 2449 89
all 2450
imp 2451 89
imp 2452 428
imp 2452 89
+ 412 2426
= 2425 2455
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2465 446
imp 2465 89
imp 2467 449
imp 2468 89
imp 2466 2469
imp 2470 89
imp 2454 2471
imp 2472 89
imp 2453 2473
imp 2474 89
* 254 142
= 415 2476
imp 2477 89
all 2478
imp 2479 89
imp 2480 206
imp 2480 89
+ 631 2426
= 2425 2483
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 269
imp 2493 89
imp 2495 273
imp 2496 89
imp 2494 2497
imp 2498 89
imp 2482 2499
imp 2500 89
imp 2481 2501
imp 2502 89
s 272
* 2504 5
+ 17 2505
* 2504 1
+ 643 2507
= 2506 2508
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2503 2515
imp 2475 2516
imp 2448 2517
imp 2417 2518
imp 2415 2519
imp 2183 2520
all 2521
all 2522
all 2523
all 2524
all 2525
all 2526
* 0 0
+ 2528 1
= 2529 0
imp 2530 89
all 2531
imp 2532 89
* 51 51
= 677 2534
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
imp 2533 2539
imp 2540 89
imp 201 89
imp 2542 219
all 2543
all 2544
s 1291
+ 2546 1
* 6 6
= 2547 2548
imp 2549 89
all 2550
imp 2551 89
all 2552
+ 1291 1
= 2554 1291
imp 2555 89
all 2556
imp 2557 89
imp 2552 89
imp 2558 2559
imp 2560 89
all 2561
= 2554 17
imp 2563 89
all 2564
imp 2565 89
= 184 2548
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 2566 2571
imp 2572 89
= 2554 689
imp 2574 89
all 2575
imp 2576 89
s 689
+ 2578 1
= 2579 2548
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 2577 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2573 2589
all 2590
all 2591
imp 2573 89
all 2593
imp 2594 89
all 2595
imp 446 89
imp 1165 89
imp 202 2598
imp 2597 2599
imp 322 2600
all 2601
all 2602
= 1135 17
imp 2604 89
all 2605
imp 2606 89
imp 201 2598
imp 2607 2608
imp 322 2609
all 2610
all 2611
= 883 127
imp 2613 89
all 2614
imp 2615 89
s 161
+ 2617 1
= 2618 163
imp 2619 89
all 2620
imp 2621 89
imp 123 2622
imp 755 2623
imp 2616 2624
all 2625
all 2626
all 2627
all 2628
= 7 1291
imp 2630 89
all 2631
imp 2632 89
imp 1158 2633
all 2634
imp 2573 759
imp 2607 2636
all 2637
all 2638
all 2636
imp 1158 2640
all 2641
imp 1159 89
imp 2643 89
imp 1140 2644
imp 2645 89
imp 2646 89
imp 666 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2598 2652
imp 1158 2653
all 2654
= 48 5
imp 2656 89
all 2657
imp 2658 89
imp 2659 206
all 2660
imp 428 89
imp 207 2662
imp 322 2663
all 2664
all 2665
imp 759 89
imp 1158 2667
imp 2668 89
imp 2669 89
imp 666 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2598 2675
imp 1158 2676
all 2677
+ 253 1
= 2679 127
imp 2680 89
all 2681
imp 2682 89
= 2554 127
imp 2684 89
all 2685
imp 2686 89
= 904 2548
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
imp 2687 2692
imp 2693 89
imp 2694 123
imp 2683 2695
all 2696
all 2697
all 2698
all 2695
imp 666 89
imp 2700 2701
imp 1158 2702
all 2703
imp 2704 89
imp 1158 2705
imp 2706 89
imp 1165 2707
imp 2707 1165
imp 2709 89
imp 2708 2710
imp 2711 89
all 2712
imp 783 89
imp 219 2714
imp 1158 2715
all 2716
imp 1140 750
imp 783 2718
all 2719
imp 2720 89
imp 2607 2721
imp 2722 89
imp 2717 2723
imp 2570 2724
imp 2607 2725
all 2726
all 2727
= 1135 272
imp 2729 89
all 2730
imp 2731 89
= 59 272
imp 2733 89
all 2734
imp 2735 89
imp 1140 273
imp 2736 2737
all 2738
imp 2739 89
imp 2732 2740
imp 2741 89
imp 2024 1159
* 272 1
+ 2744 5
= 2745 17
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
imp 2033 2750
imp 2751 89
imp 2029 2752
imp 2753 89
imp 2743 2754
imp 2755 89
imp 207 269
imp 2756 2757
all 2758
all 2759
+ 1 1
= 5 2761
imp 2762 89
all 2763
imp 2764 89
= 2744 5
imp 2766 89
all 2767
imp 2768 89
imp 2765 2769
imp 2769 2765
imp 2771 89
imp 2770 2772
imp 2773 89
all 2774
+ 17 246
= 310 2776
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
all 2783
all 2784
* 0 5
+ 127 2786
+ 17 48
= 2787 2788
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 119
imp 119 2795
imp 2797 89
imp 2796 2798
imp 2799 89
all 2800
all 2801
= 142 0
= 5 127
imp 2803 2804
= 677 254
imp 2806 89
all 2807
imp 2808 89
+ 257 17
= 2810 142
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
imp 1429 2815
imp 2816 89
imp 2809 2817
imp 2818 89
imp 2805 2819
imp 2820 89
imp 2803 750
+ 257 5
= 2823 127
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 917 2828
imp 2829 89
imp 2809 2830
imp 2831 89
imp 2822 2832
imp 2833 89
imp 423 119
imp 119 423
imp 2836 89
imp 2835 2837
imp 2838 89
imp 2834 2839
imp 2821 2840
all 2841
all 2842
all 2843
all 2844
all 2845
imp 726 2804
+ 246 17
= 2848 142
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
imp 1628 2853
imp 2854 89
imp 732 2855
imp 2856 89
imp 2847 2857
imp 2858 89
imp 744 119
imp 2859 2860
all 2861
all 2862
all 2863
all 2864
= 760 0
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
imp 759 2870
imp 2871 89
imp 755 2872
imp 2873 89
imp 869 2874
imp 2875 89
imp 2876 206
all 2877
all 2878
= 70 127
imp 2880 89
all 2881
imp 2882 89
imp 206 2883
imp 2883 206
imp 2885 89
imp 2884 2886
imp 2887 89
imp 771 2888
all 2889
all 2890
all 2891
+ 142 69
+ 127 70
= 2893 2894
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 428 727
= 760 142
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
imp 759 2907
imp 2908 89
imp 755 2909
imp 2910 89
imp 2902 2911
imp 2912 89
imp 2913 750
all 2914
imp 201 2915
imp 2901 2916
all 2917
all 2918
all 2919
imp 2756 206
all 2921
imp 2765 2922
imp 2922 2765
imp 2924 89
imp 2923 2925
imp 2926 89
all 2927
imp 2765 89
imp 2756 269
all 2930
imp 2929 2931
imp 2931 2929
imp 2933 89
imp 2932 2934
imp 2935 89
all 2936
imp 2769 89
* 272 5
+ 253 2939
+ 127 2744
= 2940 2941
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2938 2951
all 2952
= 2744 254
imp 2954 89
all 2955
imp 2956 89
imp 2957 726
imp 2957 89
+ 431 2744
= 2940 2960
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 2438
imp 2970 89
imp 2972 2365
imp 2973 89
imp 2971 2974
imp 2975 89
imp 2959 2976
imp 2977 89
imp 2958 2978
imp 2979 89
= 2744 142
imp 2981 89
all 2982
imp 2983 89
imp 2984 428
imp 2984 89
+ 412 2744
= 2940 2987
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 446
imp 2997 89
imp 2999 449
imp 3000 89
imp 2998 3001
imp 3002 89
imp 2986 3003
imp 3004 89
imp 2985 3005
imp 3006 89
= 2744 2476
imp 3008 89
all 3009
imp 3010 89
imp 3011 206
imp 3011 89
+ 631 2744
= 2940 3014
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3024 269
imp 3024 89
imp 3026 273
imp 3027 89
imp 3025 3028
imp 3029 89
imp 3013 3030
imp 3031 89
imp 3012 3032
imp 3033 89
imp 3034 2515
imp 3007 3035
imp 2980 3036
all 3037
all 3038
all 3039
all 3040
all 3041
imp 2415 2518
imp 2183 3043
all 3044
all 3045
all 3046
all 3047
all 3048
all 3049
v n11
= 1135 3051
imp 3052 89
all 3053
imp 3054 89
v n12
= 59 3056
imp 3057 89
all 3058
imp 3059 89
= 1 3051
imp 1140 3061
imp 3060 3062
all 3063
imp 3064 89
imp 3055 3065
imp 3066 89
* 3056 5
+ 3051 3068
+ 2230 431
* 3056 1
+ 3070 3071
= 3069 3072
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
+ 604 3068
+ 603 412
+ 3081 3071
= 3080 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
* 3051 604
* 2230 603
+ 3090 3091
+ 3092 3068
* 3051 603
* 2230 604
+ 3094 3095
+ 3096 254
+ 3097 3071
= 3093 3098
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
* 3051 1
= 3106 412
imp 3107 89
all 3108
imp 3109 89
imp 3110 726
imp 3110 89
v n13
* 3113 5
+ 253 3114
* 3113 1
+ 603 3116
= 3115 3117
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 2438
imp 3127 89
imp 3129 2365
imp 3130 89
imp 3128 3131
imp 3132 89
imp 3112 3133
imp 3134 89
imp 3111 3135
imp 3136 89
= 3106 254
imp 3138 89
all 3139
imp 3140 89
imp 3141 428
imp 3141 89
+ 431 3116
= 3115 3144
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 446
imp 3154 89
imp 3156 449
imp 3157 89
imp 3155 3158
imp 3159 89
imp 3143 3160
imp 3161 89
imp 3142 3162
imp 3163 89
= 3106 142
imp 3165 89
all 3166
imp 3167 89
imp 3168 206
imp 3168 89
+ 412 3116
= 3115 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 269
imp 3181 89
imp 3183 273
imp 3184 89
imp 3182 3185
imp 3186 89
imp 3170 3187
imp 3188 89
imp 3169 3189
imp 3190 89
imp 3191 2515
imp 3164 3192
imp 3137 3193
imp 3105 3194
imp 3089 3195
imp 3079 3196
imp 3067 3197
imp 2183 3198
all 3199
all 3200
all 3201
all 3202
all 3203
all 3204
all 3205
all 3206
all 3207
all 3208
all 3209
imp 206 250
imp 251 89
imp 3211 3212
imp 3213 89
imp 281 3214
all 3215
all 3216
all 3217
imp 492 89
imp 3218 3219
imp 3220 89
all 3198
all 3222
all 3223
all 3224
all 3225
all 3226
all 3227
all 3228
all 3229
all 3230
all 3231
hyp
= 1135 3056
imp 3234 89
all 3235
imp 3236 89
= 59 3113
imp 3238 89
all 3239
imp 3240 89
= 1 3056
imp 1140 3242
imp 3241 3243
all 3244
imp 3245 89
imp 3237 3246
imp 3247 89
+ 3056 3114
+ 3051 603
+ 3250 3116
= 3249 3251
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
+ 2230 3114
+ 604 431
+ 3260 3116
= 3259 3261
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
* 3056 2230
+ 3269 3090
+ 3270 3114
* 3056 604
* 3051 2230
+ 3272 3273
+ 3274 412
+ 3275 3116
= 3271 3276
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
= 3071 431
imp 3284 89
all 3285
imp 3286 89
imp 3287 961
imp 3287 89
v n14
* 3290 5
+ 253 3291
* 3290 1
+ 604 3293
= 3292 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
= 127 51
imp 3304 3305
imp 3304 89
= 127 272
imp 3307 3308
imp 3309 89
imp 3306 3310
imp 3311 89
imp 3289 3312
imp 3313 89
imp 3288 3314
imp 3315 89
= 3071 412
imp 3317 89
all 3318
imp 3319 89
imp 3320 726
imp 3320 89
+ 603 3293
= 3292 3323
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 2438
imp 3333 89
imp 3335 2365
imp 3336 89
imp 3334 3337
imp 3338 89
imp 3322 3339
imp 3340 89
imp 3321 3341
imp 3342 89
= 3071 254
imp 3344 89
all 3345
imp 3346 89
imp 3347 206
imp 3347 89
+ 431 3293
= 3292 3350
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 3360 269
imp 3360 89
imp 3362 273
imp 3363 89
imp 3361 3364
imp 3365 89
imp 3349 3366
imp 3367 89
imp 3348 3368
imp 3369 89
+ 2476 2507
= 2506 3371
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3370 3378
imp 3343 3379
imp 3316 3380
imp 3283 3381
imp 3268 3382
imp 3258 3383
imp 3248 3384
imp 2183 3385
= 1135 3113
imp 3387 89
all 3388
imp 3389 89
= 59 3290
imp 3391 89
all 3392
imp 3393 89
= 1 3113
imp 1140 3395
imp 3394 3396
all 3397
imp 3398 89
imp 3390 3399
imp 3400 89
+ 3113 3291
+ 3056 604
+ 3403 3293
= 3402 3404
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
+ 3051 3291
+ 2230 603
+ 3413 3293
= 3412 3414
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
* 3113 3051
+ 3422 3269
+ 3423 3291
* 3113 2230
* 3056 3051
+ 3425 3426
+ 3427 431
+ 3428 3293
= 3424 3429
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
= 3116 603
imp 3437 89
all 3438
imp 3439 89
imp 3440 2803
imp 3440 89
v n15
* 3443 5
+ 253 3444
* 3443 1
+ 2230 3446
= 3445 3447
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
= 142 51
imp 3457 3458
imp 3457 89
= 142 272
imp 3460 3461
imp 3462 89
imp 3459 3463
imp 3464 89
imp 3442 3465
imp 3466 89
imp 3441 3467
imp 3468 89
= 3116 431
imp 3470 89
all 3471
imp 3472 89
imp 3473 428
imp 3473 89
+ 604 3446
= 3445 3476
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 446
imp 3486 89
imp 3488 449
imp 3489 89
imp 3487 3490
imp 3491 89
imp 3475 3492
imp 3493 89
imp 3474 3494
imp 3495 89
= 3116 412
imp 3497 89
all 3498
imp 3499 89
imp 3500 206
imp 3500 89
+ 603 3446
= 3445 3503
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 269
imp 3513 89
imp 3515 273
imp 3516 89
imp 3514 3517
imp 3518 89
imp 3502 3519
imp 3520 89
imp 3501 3521
imp 3522 89
* 412 127
+ 3524 2507
= 2506 3525
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3523 3532
imp 3496 3533
imp 3469 3534
imp 3436 3535
imp 3421 3536
imp 3411 3537
imp 3401 3538
imp 2183 3539
all 3540
= 1135 3290
imp 3542 89
all 3543
imp 3544 89
= 59 3443
imp 3546 89
all 3547
imp 3548 89
= 1 3290
imp 1140 3550
imp 3549 3551
all 3552
imp 3553 89
imp 3545 3554
imp 3555 89
+ 3290 3444
+ 3113 2230
+ 3558 3446
= 3557 3559
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
+ 3056 3444
+ 3051 604
+ 3568 3446
= 3567 3569
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
* 3290 3056
+ 3577 3422
+ 3578 3444
* 3290 3051
* 3113 3056
+ 3580 3581
+ 3582 603
+ 3583 3446
= 3579 3584
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
= 3293 604
imp 3592 89
all 3593
imp 3594 89
imp 3595 726
imp 3595 89
v n16
* 3598 5
+ 253 3599
* 3598 1
+ 3051 3601
= 3600 3602
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
imp 3612 2438
imp 3612 89
imp 3614 2365
imp 3615 89
imp 3613 3616
imp 3617 89
imp 3597 3618
imp 3619 89
imp 3596 3620
imp 3621 89
= 3293 603
imp 3623 89
all 3624
imp 3625 89
imp 3626 428
imp 3626 89
+ 2230 3601
= 3600 3629
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 446
imp 3639 89
imp 3641 449
imp 3642 89
imp 3640 3643
imp 3644 89
imp 3628 3645
imp 3646 89
imp 3627 3647
imp 3648 89
= 3293 431
imp 3650 89
all 3651
imp 3652 89
imp 3653 206
imp 3653 89
+ 604 3601
= 3600 3656
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 269
imp 3666 89
imp 3668 273
imp 3669 89
imp 3667 3670
imp 3671 89
imp 3655 3672
imp 3673 89
imp 3654 3674
imp 3675 89
imp 3676 2515
imp 3649 3677
imp 3622 3678
imp 3591 3679
imp 3576 3680
imp 3566 3681
imp 3556 3682
imp 2183 3683
all 3684
all 3685
= 1135 3443
imp 3687 89
all 3688
imp 3689 89
= 59 3598
imp 3691 89
all 3692
imp 3693 89
= 1 3443
imp 1140 3695
imp 3694 3696
all 3697
imp 3698 89
imp 3690 3699
imp 3700 89
+ 3443 3599
+ 3290 3051
+ 3703 3601
= 3702 3704
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
+ 3113 3599
+ 3056 2230
+ 3713 3601
= 3712 3714
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
* 3443 3113
+ 3722 3577
+ 3723 3599
* 3443 3056
* 3290 3113
+ 3725 3726
+ 3727 254
+ 3728 3601
= 3724 3729
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
= 3446 2230
imp 3737 89
all 3738
imp 3739 89
imp 3740 726
imp 3740 89
v n17
* 3743 5
+ 253 3744
* 3743 1
+ 3056 3746
= 3745 3747
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 2438
imp 3757 89
imp 3759 2365
imp 3760 89
imp 3758 3761
imp 3762 89
imp 3742 3763
imp 3764 89
imp 3741 3765
imp 3766 89
= 3446 604
imp 3768 89
all 3769
imp 3770 89
imp 3771 428
imp 3771 89
+ 3051 3746
= 3745 3774
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 446
imp 3784 89
imp 3786 449
imp 3787 89
imp 3785 3788
imp 3789 89
imp 3773 3790
imp 3791 89
imp 3772 3792
imp 3793 89
= 3446 142
imp 3795 89
all 3796
imp 3797 89
imp 3798 206
imp 3798 89
+ 412 3746
= 3745 3801
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3811 269
imp 3811 89
imp 3813 273
imp 3814 89
imp 3812 3815
imp 3816 89
imp 3800 3817
imp 3818 89
imp 3799 3819
imp 3820 89
imp 3821 2515
imp 3794 3822
imp 3767 3823
imp 3736 3824
imp 3721 3825
imp 3711 3826
imp 3701 3827
imp 2183 3828
all 3829
all 3830
all 3831
= 1135 3598
imp 3833 89
all 3834
imp 3835 89
= 59 3743
imp 3837 89
all 3838
imp 3839 89
= 1 3598
imp 1140 3841
imp 3840 3842
all 3843
imp 3844 89
imp 3836 3845
imp 3846 89
+ 3598 3744
+ 3443 3056
+ 3849 3746
= 3848 3850
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
+ 3290 3744
+ 3113 412
+ 3859 3746
= 3858 3860
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
* 3598 3290
+ 3868 3722
+ 3869 3744
* 3598 3113
* 3443 3290
+ 3871 3872
+ 3873 254
+ 3874 3746
= 3870 3875
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
= 3601 3051
imp 3883 89
all 3884
imp 3885 89
imp 3886 726
imp 3886 89
v n18
* 3889 5
+ 253 3890
* 3889 1
+ 3113 3892
= 3891 3893
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 2438
imp 3903 89
imp 3905 2365
imp 3906 89
imp 3904 3907
imp 3908 89
imp 3888 3909
imp 3910 89
imp 3887 3911
imp 3912 89
= 3601 254
imp 3914 89
all 3915
imp 3916 89
imp 3917 428
imp 3917 89
+ 431 3892
= 3891 3920
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 446
imp 3930 89
imp 3932 449
imp 3933 89
imp 3931 3934
imp 3935 89
imp 3919 3936
imp 3937 89
imp 3918 3938
imp 3939 89
= 3601 142
imp 3941 89
all 3942
imp 3943 89
imp 3944 206
imp 3944 89
+ 412 3892
= 3891 3947
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 269
imp 3957 89
imp 3959 273
imp 3960 89
imp 3958 3961
imp 3962 89
imp 3946 3963
imp 3964 89
imp 3945 3965
imp 3966 89
imp 3967 2515
imp 3940 3968
imp 3913 3969
imp 3882 3970
imp 3867 3971
imp 3857 3972
imp 3847 3973
imp 2183 3974
all 3975
all 3976
all 3977
all 3978
= 1135 3743
imp 3980 89
all 3981
imp 3982 89
= 59 3889
imp 3984 89
all 3985
imp 3986 89
= 1 3743
imp 1140 3988
imp 3987 3989
all 3990
imp 3991 89
imp 3983 3992
imp 3993 89
+ 3743 3890
+ 3598 431
+ 3996 3892
= 3995 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
+ 3443 3890
+ 3290 412
+ 4006 3892
= 4005 4007
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
* 3743 3443
+ 4015 3868
+ 4016 3890
* 3743 3290
* 3598 3443
+ 4018 4019
+ 4020 254
+ 4021 3892
= 4017 4022
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
= 3746 412
imp 4030 89
all 4031
imp 4032 89
imp 4033 726
imp 4033 89
v n19
* 4036 5
+ 253 4037
* 4036 1
+ 603 4039
= 4038 4040
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 4050 2438
imp 4050 89
imp 4052 2365
imp 4053 89
imp 4051 4054
imp 4055 89
imp 4035 4056
imp 4057 89
imp 4034 4058
imp 4059 89
= 3746 254
imp 4061 89
all 4062
imp 4063 89
imp 4064 428
imp 4064 89
+ 431 4039
= 4038 4067
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 446
imp 4077 89
imp 4079 449
imp 4080 89
imp 4078 4081
imp 4082 89
imp 4066 4083
imp 4084 89
imp 4065 4085
imp 4086 89
= 3746 142
imp 4088 89
all 4089
imp 4090 89
imp 4091 206
imp 4091 89
+ 412 4039
= 4038 4094
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 269
imp 4104 89
imp 4106 273
imp 4107 89
imp 4105 4108
imp 4109 89
imp 4093 4110
imp 4111 89
imp 4092 4112
imp 4113 89
imp 4114 2515
imp 4087 4115
imp 4060 4116
imp 4029 4117
imp 4014 4118
imp 4004 4119
imp 3994 4120
imp 2183 4121
all 4122
all 4123
all 4124
all 4125
all 4126
= 1135 3889
imp 4128 89
all 4129
imp 4130 89
= 59 4036
imp 4132 89
all 4133
imp 4134 89
= 1 3889
imp 1140 4136
imp 4135 4137
all 4138
imp 4139 89
imp 4131 4140
imp 4141 89
+ 3889 4037
+ 3743 431
+ 4144 4039
= 4143 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
+ 3598 4037
+ 3081 4039
= 4153 4154
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
* 3889 3598
* 3743 603
+ 4162 4163
+ 4164 4037
* 3889 603
* 3743 3598
+ 4166 4167
+ 4168 254
+ 4169 4039
= 4165 4170
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
= 3892 412
imp 4178 89
all 4179
imp 4180 89
imp 4181 726
imp 4181 89
v n20
* 4184 5
+ 253 4185
* 4184 1
+ 603 4187
= 4186 4188
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 2438
imp 4198 89
imp 4200 2365
imp 4201 89
imp 4199 4202
imp 4203 89
imp 4183 4204
imp 4205 89
imp 4182 4206
imp 4207 89
= 3892 254
imp 4209 89
all 4210
imp 4211 89
imp 4212 428
imp 4212 89
+ 431 4187
= 4186 4215
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 446
imp 4225 89
imp 4227 449
imp 4228 89
imp 4226 4229
imp 4230 89
imp 4214 4231
imp 4232 89
imp 4213 4233
imp 4234 89
= 3892 142
imp 4236 89
all 4237
imp 4238 89
imp 4239 206
imp 4239 89
+ 412 4187
= 4186 4242
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 269
imp 4252 89
imp 4254 273
imp 4255 89
imp 4253 4256
imp 4257 89
imp 4241 4258
imp 4259 89
imp 4240 4260
imp 4261 89
imp 4262 2515
imp 4235 4263
imp 4208 4264
imp 4177 4265
imp 4161 4266
imp 4152 4267
imp 4142 4268
imp 2183 4269
all 4270
all 4271
all 4272
all 4273
all 4274
all 4275
= 1135 4036
imp 4277 89
all 4278
imp 4279 89
= 59 4184
imp 4281 89
all 4282
imp 4283 89
= 1 4036
imp 1140 4285
imp 4284 4286
all 4287
imp 4288 89
imp 4280 4289
imp 4290 89
+ 4036 4185
+ 3889 431
+ 4293 4187
= 4292 4294
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
+ 604 4185
+ 3081 4187
= 4302 4303
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
* 4036 604
+ 4311 4166
+ 4312 4185
* 4036 603
* 3889 604
+ 4314 4315
+ 4316 254
+ 4317 4187
= 4313 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
= 4039 412
imp 4326 89
all 4327
imp 4328 89
imp 4329 726
imp 4329 89
v n21
* 4332 5
+ 253 4333
* 4332 1
+ 603 4335
= 4334 4336
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 2438
imp 4346 89
imp 4348 2365
imp 4349 89
imp 4347 4350
imp 4351 89
imp 4331 4352
imp 4353 89
imp 4330 4354
imp 4355 89
= 4039 254
imp 4357 89
all 4358
imp 4359 89
imp 4360 428
imp 4360 89
+ 431 4335
= 4334 4363
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4373 446
imp 4373 89
imp 4375 449
imp 4376 89
imp 4374 4377
imp 4378 89
imp 4362 4379
imp 4380 89
imp 4361 4381
imp 4382 89
= 4039 142
imp 4384 89
all 4385
imp 4386 89
imp 4387 206
imp 4387 89
+ 412 4335
= 4334 4390
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4400 269
imp 4400 89
imp 4402 273
imp 4403 89
imp 4401 4404
imp 4405 89
imp 4389 4406
imp 4407 89
imp 4388 4408
imp 4409 89
imp 4410 2515
imp 4383 4411
imp 4356 4412
imp 4325 4413
imp 4310 4414
imp 4301 4415
imp 4291 4416
imp 2183 4417
all 4418
all 4419
all 4420
all 4421
all 4422
all 4423
all 4424
= 1135 4184
imp 4426 89
all 4427
imp 4428 89
= 59 4332
imp 4430 89
all 4431
imp 4432 89
= 1 4184
imp 1140 4434
imp 4433 4435
all 4436
imp 4437 89
imp 4429 4438
imp 4439 89
+ 4184 4333
+ 3070 4335
= 4441 4442
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
+ 604 4333
+ 3081 4335
= 4450 4451
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
* 4184 604
+ 4459 3091
+ 4460 4333
* 4184 603
+ 4462 3095
+ 4463 254
+ 4464 4335
= 4461 4465
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
= 4187 412
imp 4473 89
all 4474
imp 4475 89
imp 4476 726
imp 4476 89
v n22
* 4479 5
+ 253 4480
* 4479 1
+ 603 4482
= 4481 4483
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 2438
imp 4493 89
imp 4495 2365
imp 4496 89
imp 4494 4497
imp 4498 89
imp 4478 4499
imp 4500 89
imp 4477 4501
imp 4502 89
= 4187 254
imp 4504 89
all 4505
imp 4506 89
imp 4507 428
imp 4507 89
+ 431 4482
= 4481 4510
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 446
imp 4520 89
imp 4522 449
imp 4523 89
imp 4521 4524
imp 4525 89
imp 4509 4526
imp 4527 89
imp 4508 4528
imp 4529 89
= 4187 142
imp 4531 89
all 4532
imp 4533 89
imp 4534 206
imp 4534 89
+ 412 4482
= 4481 4537
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4547 269
imp 4547 89
imp 4549 273
imp 4550 89
imp 4548 4551
imp 4552 89
imp 4536 4553
imp 4554 89
imp 4535 4555
imp 4556 89
imp 4557 2515
imp 4530 4558
imp 4503 4559
imp 4472 4560
imp 4458 4561
imp 4449 4562
imp 4440 4563
imp 2183 4564
all 4565
all 4566
all 4567
all 4568
all 4569
all 4570
all 4571
all 4572
= 1135 4332
imp 4574 89
all 4575
imp 4576 89
= 59 4479
imp 4578 89
all 4579
imp 4580 89
= 1 4332
imp 1140 4582
imp 4581 4583
all 4584
imp 4585 89
imp 4577 4586
imp 4587 89
+ 3051 4480
+ 3070 4482
= 4589 4590
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
+ 604 4480
+ 3081 4482
= 4598 4599
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
+ 3092 4480
+ 3097 4482
= 4607 4608
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
= 4335 412
imp 4616 89
all 4617
imp 4618 89
imp 4619 726
imp 4619 89
v n23
* 4622 5
+ 253 4623
* 4622 1
+ 603 4625
= 4624 4626
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 2438
imp 4636 89
imp 4638 2365
imp 4639 89
imp 4637 4640
imp 4641 89
imp 4621 4642
imp 4643 89
imp 4620 4644
imp 4645 89
= 4335 254
imp 4647 89
all 4648
imp 4649 89
imp 4650 428
imp 4650 89
+ 431 4625
= 4624 4653
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4663 446
imp 4663 89
imp 4665 449
imp 4666 89
imp 4664 4667
imp 4668 89
imp 4652 4669
imp 4670 89
imp 4651 4671
imp 4672 89
= 4335 142
imp 4674 89
all 4675
imp 4676 89
imp 4677 206
imp 4677 89
+ 412 4625
= 4624 4680
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 269
imp 4690 89
imp 4692 273
imp 4693 89
imp 4691 4694
imp 4695 89
imp 4679 4696
imp 4697 89
imp 4678 4698
imp 4699 89
imp 4700 2515
imp 4673 4701
imp 4646 4702
imp 4615 4703
imp 4606 4704
imp 4597 4705
imp 4588 4706
imp 2183 4707
all 4708
all 4709
all 4710
all 4711
all 4712
all 4713
all 4714
all 4715
all 4716
spec 3209 2230 3233
spec 4717 604 4718
spec 4573 603 4719
spec 4425 431 4720
spec 4276 412 4721
spec 4127 254 4722
spec 3979 142 4723
spec 3832 127 4724
spec 3686 17 4725
spec 3541 5 4726
spec 3386 1 4727
mp 2183 4728 3233
mp 3067 4729 3233
mp 3079 4730 3233
mp 3089 4731 3233
mp 3105 4732 3233
mp 3137 4733 3233
mp 3164 4734 3233
mp 3191 4735 3233
intro 4736
intro 4737
intro 4738
intro 4739
intro 4740
intro 4741
intro 4742
gen 4743
gen 4744
gen 4745
gen 4746
gen 4747
gen 4748
gen 4749
gen 4750
gen 4751
gen 4752
gen 4753
mp 3232 3233 4754
imp 813 206
imp 813 89
+ 253 413
+ 254 415
= 4758 4759
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4769 269
imp 4769 89
imp 4771 273
imp 4772 89
imp 4770 4773
imp 4774 89
imp 4757 4775
imp 4776 89
imp 4756 4777
imp 4778 89
imp 206 813
imp 4756 89
imp 4780 4781
imp 4782 89
imp 4779 4783
= 257 17
imp 4785 89
all 4786
imp 4787 89
imp 4788 206
imp 4788 89
+ 142 434
= 433 4791
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 269
imp 4801 89
imp 4803 273
imp 4804 89
imp 4802 4805
imp 4806 89
imp 4790 4807
imp 4808 89
imp 4789 4809
imp 4810 89
imp 206 4788
imp 4789 89
imp 4812 4813
imp 4814 89
imp 4811 4815
all 4816
spec 3217 17 3233
spec 4817 5 4818
spec 4784 1 4819
mp 281 4820 3233
intro 4821
gen 4822
gen 4823
gen 4824
mp 3218 3233 4825
+ 412 432
= 4827 464
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 2452 206
imp 2465 269
imp 2467 273
imp 4837 89
imp 4836 4838
imp 4839 89
imp 2454 4840
imp 4841 89
imp 4835 4842
imp 4843 89
imp 4844 924
imp 2448 4845
imp 4834 4846
+ 431 2424
= 4848 2455
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 2204 428
imp 2327 446
imp 2327 89
imp 4858 449
imp 4859 89
imp 4857 4860
imp 4861 89
imp 2205 4862
imp 4863 89
imp 4856 4864
imp 4865 89
imp 2209 206
imp 2338 269
imp 2338 89
imp 4869 273
imp 4870 89
imp 4868 4871
imp 4872 89
imp 2210 4873
imp 4874 89
imp 4867 4875
imp 4876 89
imp 4877 119
imp 4866 4878
imp 4855 4879
all 4880
+ 142 608
= 606 4882
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
= 2426 431
imp 4890 89
all 4891
imp 4892 89
imp 4893 428
imp 4893 89
* 2230 5
+ 253 4896
* 2230 1
+ 604 4898
= 4897 4899
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4909 446
imp 4909 89
imp 4911 449
imp 4912 89
imp 4910 4913
imp 4914 89
imp 4895 4915
imp 4916 89
imp 4894 4917
imp 4918 89
= 2426 127
imp 4920 89
all 4921
imp 4922 89
imp 4923 206
imp 4923 89
+ 254 4898
= 4897 4926
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4936 269
imp 4936 89
imp 4938 273
imp 4939 89
imp 4937 4940
imp 4941 89
imp 4925 4942
imp 4943 89
imp 4924 4944
imp 4945 89
imp 4946 119
imp 4919 4947
imp 4889 4948
all 4949
all 4950
+ 254 4896
+ 142 4898
= 4952 4953
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
= 608 142
imp 4961 89
all 4962
imp 4963 89
imp 4964 428
imp 4964 89
* 3051 5
+ 253 4967
+ 412 3106
= 4968 4969
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 446
imp 4979 89
imp 4981 449
imp 4982 89
imp 4980 4983
imp 4984 89
imp 4966 4985
imp 4986 89
imp 4965 4987
imp 4988 89
= 608 127
imp 4990 89
all 4991
imp 4992 89
imp 4993 206
imp 4993 89
+ 254 3106
= 4968 4996
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 5006 269
imp 5006 89
imp 5008 273
imp 5009 89
imp 5007 5010
imp 5011 89
imp 4995 5012
imp 5013 89
imp 4994 5014
imp 5015 89
imp 5016 119
imp 4989 5017
imp 4960 5018
all 5019
all 5020
all 5021
spec 491 142 3233
spec 5022 127 5023
spec 4951 17 5024
spec 4881 5 5025
spec 4847 1 5026
mp 423 5027 3233
mp 457 5028 3233
mp 484 5029 3233
intro 5030
intro 5031
intro 5032
gen 5033
gen 5034
gen 5035
gen 5036
gen 5037
mp 492 4826 5038
intro 5039
mp 3221 4755 5040
intro 5041
intro 5042
intro 5043
= 0 272
= 0 1
imp 5046 89
imp 681 5047
spec 204 0 3233
spec 5048 272 5049
+ 51 51
= 5051 272
spec 2027 51 3233
= 1 5051
= 5051 1
+ 51 0
s 5056
= 5057 208
add0 51
law 5059
refl 5057
law 5061
subst 5058 5056 51 5060 5062
addS 51 0
law 5064
subst 5055 5057 272 5063 5065
refl 5051
law 5067
subst 5054 5051 272 5066 5068
refl 272
law 5070
subst 273 272 5051 5069 5071
mp 5052 5053 5072
intro 5073
mp 2029 5050 5074
mp 278 3233 3233
intro 5076
intro 5077
mp 280 3233 5078
intro 5079
dne 5080
mp 252 5081 3233
mp 274 3233 3233
intro 5083
intro 5084
mp 276 5082 5085
intro 5086
dne 5087
mp 271 5088 3233
refl 1
law 5090
subst 1159 1 0 3233 5091
subst 5046 1 272 5089 5092
mp 5045 5075 5093
mp 89 3233 5094
intro 5095
= 0 51
= 677 51
imp 5098 89
all 5099
imp 5100 89
spec 5048 51 5049
= 5056 51
spec 5099 0 3233
mp 5103 5104 5060
intro 5105
mp 5101 5102 5106
mp 270 3233 3233
intro 5108
intro 5109
mp 276 5082 5110
intro 5111
dne 5112
mp 268 5113 3233
subst 5046 1 51 5114 5092
mp 5097 5107 5115
mp 89 3233 5116
intro 5117
mp 271 5096 5118
intro 5119
dne 5120
intro 5121
dne 5122
intro 5123
mp 3211 3233 5124
mp 251 3233 3233
intro 5126
intro 5127
mp 280 3233 5128
intro 5129
dne 5130
mp 250 5131 3233
intro 5132
mp 251 5125 5133
intro 5134
intro 5135
gen 5136
gen 5137
gen 5138
mp 3218 5044 5139
intro 5140
= 3071 631
imp 5142 89
all 5143
imp 5144 89
imp 5145 206
imp 5145 89
+ 1900 3293
= 3292 5148
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 269
imp 5158 89
imp 5160 273
imp 5161 89
imp 5159 5162
imp 5163 89
imp 5147 5164
imp 5165 89
imp 5146 5166
imp 5167 89
imp 5168 89
all 5169
= 3116 17
imp 5171 89
all 5172
imp 5173 89
imp 5174 206
imp 5174 89
+ 142 3446
= 3445 5177
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5187 269
imp 5187 89
imp 5189 273
imp 5190 89
imp 5188 5191
imp 5192 89
imp 5176 5193
imp 5194 89
imp 5175 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
spec 285 2230 3233
spec 5200 2476 5201
+ 127 2505
= 5203 3371
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
* 412 254
+ 5211 2507
= 2506 5212
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
refl 5
law 5220
subst 750 5 1 3233 5221
imp 3473 961
imp 3486 3305
imp 3488 3308
imp 5225 89
imp 5224 5226
imp 5227 89
imp 3475 5228
imp 5229 89
imp 5223 5230
imp 5231 89
= 3116 2305
imp 5233 89
all 5234
imp 5235 89
imp 5236 206
imp 5236 89
+ 3095 3446
= 3445 5239
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5249 269
imp 5249 89
imp 5251 273
imp 5252 89
imp 5250 5253
imp 5254 89
imp 5238 5255
imp 5256 89
imp 5237 5257
imp 5258 89
imp 5259 5219
imp 5232 5260
imp 3469 5261
imp 3401 5262
imp 2183 5263
= 254 0
imp 3595 5265
= 254 51
imp 3612 5267
imp 3614 2416
imp 5269 89
imp 5268 5270
imp 5271 89
imp 3597 5272
imp 5273 89
imp 5266 5274
imp 5275 89
= 3293 1900
imp 5277 89
all 5278
imp 5279 89
imp 5280 206
imp 5280 89
+ 3273 3601
= 3600 5283
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 269
imp 5293 89
imp 5295 273
imp 5296 89
imp 5294 5297
imp 5298 89
imp 5282 5299
imp 5300 89
imp 5281 5301
imp 5302 89
* 431 127
+ 5304 2507
= 2506 5305
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
imp 5303 5312
imp 3649 5313
imp 5276 5314
imp 3556 5315
imp 2183 5316
all 5317
= 3446 3095
imp 5319 89
all 5320
imp 5321 89
imp 5322 206
imp 5322 89
+ 3426 3746
= 3745 5325
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 5335 269
imp 5335 89
imp 5337 273
imp 5338 89
imp 5336 5339
imp 5340 89
imp 5324 5341
imp 5342 89
imp 5323 5343
imp 5344 89
imp 5345 2515
imp 3794 5346
imp 3767 5347
imp 3701 5348
imp 2183 5349
all 5350
all 5351
imp 3944 428
imp 3957 446
imp 3959 449
imp 5355 89
imp 5354 5356
imp 5357 89
imp 3946 5358
imp 5359 89
imp 5353 5360
imp 5361 89
* 3051 142
= 3601 5363
imp 5364 89
all 5365
imp 5366 89
imp 5367 206
imp 5367 89
* 3113 412
+ 5370 3892
= 3891 5371
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 269
imp 5381 89
imp 5383 273
imp 5384 89
imp 5382 5385
imp 5386 89
imp 5369 5387
imp 5388 89
imp 5368 5389
imp 5390 89
imp 5391 2515
imp 5362 5392
imp 3913 5393
imp 3847 5394
imp 2183 5395
all 5396
all 5397
all 5398
imp 4064 726
imp 4077 2438
imp 4079 2365
imp 5402 89
imp 5401 5403
imp 5404 89
imp 4066 5405
imp 5406 89
imp 5400 5407
imp 5408 89
imp 4091 428
imp 4104 446
imp 4106 449
imp 5412 89
imp 5411 5413
imp 5414 89
imp 4093 5415
imp 5416 89
imp 5410 5417
imp 5418 89
= 3746 2476
imp 5420 89
all 5421
imp 5422 89
imp 5423 206
imp 5423 89
+ 631 4039
= 4038 5426
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
imp 5436 269
imp 5436 89
imp 5438 273
imp 5439 89
imp 5437 5440
imp 5441 89
imp 5425 5442
imp 5443 89
imp 5424 5444
imp 5445 89
imp 5446 2515
imp 5419 5447
imp 5409 5448
imp 3994 5449
imp 2183 5450
all 5451
all 5452
all 5453
all 5454
spec 3049 3051 3233
spec 5455 412 5456
spec 5399 254 5457
spec 5352 127 5458
spec 5318 17 5459
spec 5264 1 5460
mp 2183 5461 3233
mp 3248 5462 3233
mp 3316 5463 3233
mp 3343 5464 3233
mp 5168 5465 3233
subst 5219 1 5 5222 5466
intro 5467
imp 3347 428
imp 3360 446
imp 3362 449
imp 5471 89
imp 5470 5472
imp 5473 89
imp 3349 5474
imp 5475 89
imp 5469 5476
imp 5477 89
+ 412 3114
+ 2305 3116
= 5479 5480
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
+ 431 3291
= 5488 5148
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 3500 726
imp 3513 2438
imp 3515 2365
imp 5498 89
imp 5497 5499
imp 5500 89
imp 3502 5501
imp 5502 89
imp 5496 5503
imp 5504 89
imp 5259 924
imp 5505 5506
imp 5495 5507
+ 603 3444
= 5509 5239
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 3653 428
imp 3666 446
imp 3668 449
imp 5519 89
imp 5518 5520
imp 5521 89
imp 3655 5522
imp 5523 89
imp 5517 5524
imp 5525 89
imp 5303 119
imp 5526 5527
imp 5516 5528
all 5529
+ 604 3599
+ 142 3601
= 5531 5532
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
= 3446 603
imp 5540 89
all 5541
imp 5542 89
imp 5543 428
imp 5543 89
+ 2230 3746
= 3745 5546
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5556 446
imp 5556 89
imp 5558 449
imp 5559 89
imp 5557 5560
imp 5561 89
imp 5545 5562
imp 5563 89
imp 5544 5564
imp 5565 89
= 3446 127
imp 5567 89
all 5568
imp 5569 89
imp 5570 206
imp 5570 89
+ 254 3746
= 3745 5573
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5583 269
imp 5583 89
imp 5585 273
imp 5586 89
imp 5584 5587
imp 5588 89
imp 5572 5589
imp 5590 89
imp 5571 5591
imp 5592 89
imp 5593 119
imp 5566 5594
imp 5539 5595
all 5596
all 5597
+ 254 3744
+ 142 3746
= 5599 5600
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
= 3601 127
imp 5608 89
all 5609
imp 5610 89
imp 5611 206
imp 5611 89
+ 254 3892
= 3891 5614
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 5624 269
imp 5624 89
imp 5626 273
imp 5627 89
imp 5625 5628
imp 5629 89
imp 5613 5630
imp 5631 89
imp 5612 5632
imp 5633 89
imp 5634 119
imp 5362 5635
imp 5607 5636
all 5637
all 5638
all 5639
spec 491 3051 3233
spec 5640 142 5641
spec 5598 5211 5642
spec 5530 5 5643
spec 5508 1 5644
+ 3427 17
+ 5646 3293
= 3424 5647
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
+ 17 3291
= 5655 5148
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 5654 5662
imp 3421 5663
imp 3411 5664
+ 3051 127
+ 5666 3446
= 3567 5667
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
+ 3582 17
+ 5675 3446
= 3579 5676
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
+ 17 3444
* 2230 127
+ 5685 3446
= 5684 5686
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
imp 5683 5693
imp 5674 5694
imp 3566 5695
all 5696
+ 3290 142
+ 5698 3601
= 3702 5699
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
+ 3056 127
+ 5707 3601
= 3712 5708
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
+ 3727 17
+ 5716 3601
= 3724 5717
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
+ 17 3599
+ 643 3601
= 5725 5726
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 5724 5733
imp 5715 5734
imp 5706 5735
all 5736
all 5737
+ 3443 142
+ 5739 3746
= 3848 5740
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
+ 538 3746
= 3858 5748
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
* 3443 254
+ 3868 5756
+ 5757 3744
* 3598 254
+ 5759 3872
+ 5760 17
+ 5761 3746
= 5758 5762
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
+ 17 3744
+ 643 3746
= 5770 5771
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
imp 5769 5778
imp 5755 5779
imp 5747 5780
all 5781
all 5782
all 5783
+ 3598 142
+ 5785 3892
= 3995 5786
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
+ 412 3890
+ 538 3892
= 5794 5795
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
* 3743 412
+ 5803 5759
+ 5804 3890
* 3743 254
* 3598 412
+ 5806 5807
+ 5808 17
+ 5809 3892
= 5805 5810
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
+ 17 3890
+ 643 3892
= 5818 5819
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 5817 5826
imp 5802 5827
imp 5793 5828
all 5829
all 5830
all 5831
all 5832
+ 607 4039
= 4143 5834
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
+ 412 4037
+ 538 4039
= 5842 5843
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
* 3889 412
+ 5851 627
+ 5852 4037
* 3889 254
+ 5854 631
+ 5855 17
+ 5856 4039
= 5853 5857
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
+ 17 4037
+ 643 4039
= 5865 5866
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 5864 5873
imp 5850 5874
imp 5841 5875
all 5876
all 5877
all 5878
all 5879
all 5880
+ 603 4185
+ 607 4187
= 5882 5883
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
+ 412 4185
+ 538 4187
= 5891 5892
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
+ 628 4185
+ 633 4187
= 5900 5901
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
+ 17 4185
+ 643 4187
= 5909 5910
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 5908 5917
imp 5899 5918
imp 5890 5919
all 5920
all 5921
all 5922
all 5923
all 5924
all 5925
spec 661 3051 3233
spec 5926 2230 5927
spec 5881 604 5928
spec 5833 603 5929
spec 5784 431 5930
spec 5738 412 5931
spec 5697 254 5932
spec 5665 142 5933
mp 3258 5934 3233
mp 3268 5935 3233
mp 3283 5936 3233
mp 5487 5645 5937
mp 5478 5938 3233
mp 5168 5939 3233
mp 119 5468 5940
mp 5210 3233 5941
intro 5942
gen 5943
mp 5170 5202 5944
intro 5945
dne 5946
intro 5947
intro 5948
intro 5949
intro 5950
intro 5951
intro 5952
intro 5953
intro 5954
gen 5955
gen 5956
gen 5957
gen 5958
gen 5959
gen 5960
gen 5961
gen 5962
gen 5963
gen 5964
gen 5965
mp 3210 5141 5966
intro 5967
imp 2204 961
imp 2327 3305
imp 4858 3308
imp 5971 89
imp 5970 5972
imp 5973 89
imp 2205 5974
imp 5975 89
imp 5969 5976
imp 5977 89
imp 2209 726
imp 2338 2438
imp 4869 2365
imp 5981 89
imp 5980 5982
imp 5983 89
imp 2210 5984
imp 5985 89
imp 5979 5986
imp 5987 89
= 434 5211
imp 5989 89
all 5990
imp 5991 89
imp 5992 206
imp 5992 89
imp 2316 269
imp 2316 89
imp 5996 273
imp 5997 89
imp 5995 5998
imp 5999 89
imp 5994 6000
imp 6001 89
imp 5993 6002
imp 6003 89
imp 6004 3378
imp 5988 6005
imp 5978 6006
imp 2200 6007
imp 2198 6008
imp 2183 6009
= 1135 603
imp 6011 89
all 6012
imp 6013 89
= 59 604
imp 6015 89
all 6016
imp 6017 89
= 1 603
imp 1140 6019
imp 6018 6020
all 6021
imp 6022 89
imp 6014 6023
imp 6024 89
= 431 272
imp 6026 89
imp 4893 2803
imp 4909 3458
imp 4911 3461
imp 6030 89
imp 6029 6031
imp 6032 89
imp 4895 6033
imp 6034 89
imp 6028 6035
imp 6036 89
= 2426 412
imp 6038 89
all 6039
imp 6040 89
imp 6041 428
imp 6041 89
+ 603 4898
= 4897 6044
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 6054 446
imp 6054 89
imp 6056 449
imp 6057 89
imp 6055 6058
imp 6059 89
imp 6043 6060
imp 6061 89
imp 6042 6062
imp 6063 89
= 2426 631
imp 6065 89
all 6066
imp 6067 89
imp 6068 206
imp 6068 89
+ 1900 4898
= 4897 6071
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
all 6079
imp 6080 89
imp 6081 269
imp 6081 89
imp 6083 273
imp 6084 89
imp 6082 6085
imp 6086 89
imp 6070 6087
imp 6088 89
imp 6069 6089
imp 6090 89
imp 6091 3532
imp 6064 6092
imp 6037 6093
imp 6027 6094
imp 6025 6095
imp 2183 6096
all 6097
= 1135 604
imp 6099 89
all 6100
imp 6101 89
= 59 2230
imp 6103 89
all 6104
imp 6105 89
= 1 604
imp 1140 6107
imp 6106 6108
all 6109
imp 6110 89
imp 6102 6111
imp 6112 89
= 603 272
imp 6114 89
= 608 603
imp 6116 89
all 6117
imp 6118 89
imp 6119 726
imp 6119 89
+ 2230 3106
= 4968 6122
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6132 2438
imp 6132 89
imp 6134 2365
imp 6135 89
imp 6133 6136
imp 6137 89
imp 6121 6138
imp 6139 89
imp 6120 6140
imp 6141 89
= 608 431
imp 6143 89
all 6144
imp 6145 89
imp 6146 428
imp 6146 89
+ 604 3106
= 4968 6149
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
imp 6159 446
imp 6159 89
imp 6161 449
imp 6162 89
imp 6160 6163
imp 6164 89
imp 6148 6165
imp 6166 89
imp 6147 6167
imp 6168 89
= 608 2305
imp 6170 89
all 6171
imp 6172 89
imp 6173 206
imp 6173 89
+ 3095 3106
= 4968 6176
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
imp 6186 269
imp 6186 89
imp 6188 273
imp 6189 89
imp 6187 6190
imp 6191 89
imp 6175 6192
imp 6193 89
imp 6174 6194
imp 6195 89
imp 6196 2515
imp 6169 6197
imp 6142 6198
imp 6115 6199
imp 6113 6200
imp 2183 6201
all 6202
all 6203
= 1135 2230
imp 6205 89
all 6206
imp 6207 89
= 59 3051
imp 6209 89
all 6210
imp 6211 89
= 1 2230
imp 1140 6213
imp 6212 6214
all 6215
imp 6216 89
imp 6208 6217
imp 6218 89
= 604 272
imp 6220 89
= 4898 604
imp 6222 89
all 6223
imp 6224 89
imp 6225 726
imp 6225 89
+ 253 3068
+ 3051 3071
= 6228 6229
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 6239 2438
imp 6239 89
imp 6241 2365
imp 6242 89
imp 6240 6243
imp 6244 89
imp 6227 6245
imp 6246 89
imp 6226 6247
imp 6248 89
= 4898 142
imp 6250 89
all 6251
imp 6252 89
imp 6253 428
imp 6253 89
+ 412 3071
= 6228 6256
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6266 446
imp 6266 89
imp 6268 449
imp 6269 89
imp 6267 6270
imp 6271 89
imp 6255 6272
imp 6273 89
imp 6254 6274
imp 6275 89
* 604 142
= 4898 6277
imp 6278 89
all 6279
imp 6280 89
imp 6281 206
imp 6281 89
* 3051 412
+ 6284 3071
= 6228 6285
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 6295 269
imp 6295 89
imp 6297 273
imp 6298 89
imp 6296 6299
imp 6300 89
imp 6283 6301
imp 6302 89
imp 6282 6303
imp 6304 89
imp 6305 2515
imp 6276 6306
imp 6249 6307
imp 6221 6308
imp 6219 6309
imp 2183 6310
all 6311
all 6312
all 6313
= 2230 272
imp 6315 89
imp 3141 726
imp 3154 2438
imp 3156 2365
imp 6319 89
imp 6318 6320
imp 6321 89
imp 3143 6322
imp 6323 89
imp 6317 6324
imp 6325 89
imp 3168 428
imp 3181 446
imp 3183 449
imp 6329 89
imp 6328 6330
imp 6331 89
imp 3170 6332
imp 6333 89
imp 6327 6334
imp 6335 89
= 3106 2476
imp 6337 89
all 6338
imp 6339 89
imp 6340 206
imp 6340 89
+ 631 3116
= 3115 6343
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 6353 269
imp 6353 89
imp 6355 273
imp 6356 89
imp 6354 6357
imp 6358 89
imp 6342 6359
imp 6360 89
imp 6341 6361
imp 6362 89
imp 6363 2515
imp 6336 6364
imp 6326 6365
imp 6316 6366
imp 3067 6367
imp 2183 6368
all 6369
all 6370
all 6371
all 6372
spec 2526 254 3233
spec 6373 142 6374
spec 6314 127 6375
spec 6204 17 6376
spec 6098 5 6377
spec 6010 1 6378
mp 2183 6379 3233
mp 2415 6380 3233
mp 2417 6381 3233
mp 2448 6382 3233
mp 2475 6383 3233
mp 2503 6384 3233
mp 2515 3233 6385
intro 6386
= 2744 412
imp 6388 89
all 6389
imp 6390 89
imp 6391 961
imp 6391 89
+ 603 2744
= 2940 6394
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
imp 6404 3305
imp 6404 89
imp 6406 3308
imp 6407 89
imp 6405 6408
imp 6409 89
imp 6393 6410
imp 6411 89
imp 6392 6412
imp 6413 89
= 2744 5211
imp 6415 89
all 6416
imp 6417 89
imp 6418 206
imp 6418 89
+ 2305 2744
= 2940 6421
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
imp 6431 269
imp 6431 89
imp 6433 273
imp 6434 89
imp 6432 6435
imp 6436 89
imp 6420 6437
imp 6438 89
imp 6419 6439
imp 6440 89
imp 6441 3378
imp 2980 6442
imp 6414 6443
= 2744 431
imp 6445 89
all 6446
imp 6447 89
imp 6448 2803
imp 6448 89
+ 604 2744
= 2940 6451
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 6461 3458
imp 6461 89
imp 6463 3461
imp 6464 89
imp 6462 6465
imp 6466 89
imp 6450 6467
imp 6468 89
imp 6449 6469
imp 6470 89
imp 6391 428
imp 6404 446
imp 6406 449
imp 6474 89
imp 6473 6475
imp 6476 89
imp 6393 6477
imp 6478 89
imp 6472 6479
imp 6480 89
= 2744 631
imp 6482 89
all 6483
imp 6484 89
imp 6485 206
imp 6485 89
+ 1900 2744
= 2940 6488
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 6498 269
imp 6498 89
imp 6500 273
imp 6501 89
imp 6499 6502
imp 6503 89
imp 6487 6504
imp 6505 89
imp 6486 6506
imp 6507 89
imp 6508 3532
imp 6481 6509
imp 6471 6510
all 6511
= 2744 603
imp 6513 89
all 6514
imp 6515 89
imp 6516 726
imp 6516 89
+ 2230 2744
= 2940 6519
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
all 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 6529 2438
imp 6529 89
imp 6531 2365
imp 6532 89
imp 6530 6533
imp 6534 89
imp 6518 6535
imp 6536 89
imp 6517 6537
imp 6538 89
imp 6448 428
imp 6461 446
imp 6463 449
imp 6542 89
imp 6541 6543
imp 6544 89
imp 6450 6545
imp 6546 89
imp 6540 6547
imp 6548 89
= 2744 2305
imp 6550 89
all 6551
imp 6552 89
imp 6553 206
imp 6553 89
+ 3095 2744
= 2940 6556
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6566 269
imp 6566 89
imp 6568 273
imp 6569 89
imp 6567 6570
imp 6571 89
imp 6555 6572
imp 6573 89
imp 6554 6574
imp 6575 89
imp 6576 2515
imp 6549 6577
imp 6539 6578
all 6579
all 6580
= 2744 604
imp 6582 89
all 6583
imp 6584 89
imp 6585 726
imp 6585 89
+ 3051 2744
= 2940 6588
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 6598 2438
imp 6598 89
imp 6600 2365
imp 6601 89
imp 6599 6602
imp 6603 89
imp 6587 6604
imp 6605 89
imp 6586 6606
imp 6607 89
= 2744 6277
imp 6609 89
all 6610
imp 6611 89
imp 6612 206
imp 6612 89
+ 6284 2744
= 2940 6615
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
imp 6625 269
imp 6625 89
imp 6627 273
imp 6628 89
imp 6626 6629
imp 6630 89
imp 6614 6631
imp 6632 89
imp 6613 6633
imp 6634 89
imp 6635 2515
imp 3007 6636
imp 6608 6637
all 6638
all 6639
all 6640
spec 3041 142 3233
spec 6641 127 6642
spec 6581 17 6643
spec 6512 5 6644
spec 6444 1 6645
imp 1042 961
imp 1042 89
+ 603 246
= 1953 6649
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 6659 3305
imp 6659 89
imp 6661 3308
imp 6662 89
imp 6660 6663
imp 6664 89
imp 6648 6665
imp 6666 89
imp 6647 6667
imp 6668 89
subst 6669 254 272 3233 3233
mp 2980 6646 6670
imp 823 726
imp 823 89
+ 431 246
= 1953 6674
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
imp 6684 2438
imp 6684 89
imp 6686 2365
imp 6687 89
imp 6685 6688
imp 6689 89
imp 6673 6690
imp 6691 89
imp 6672 6692
imp 6693 89
subst 6694 254 272 3233 3233
mp 3007 6671 6695
= 59 5211
imp 6697 89
all 6698
imp 6699 89
imp 6700 428
imp 6700 89
+ 2305 246
= 1953 6703
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6713 446
imp 6713 89
imp 6715 449
imp 6716 89
imp 6714 6717
imp 6718 89
imp 6702 6719
imp 6720 89
imp 6701 6721
imp 6722 89
subst 6723 254 272 3233 3233
mp 3034 6696 6724
mp 2515 3233 6725
intro 6726
mp 2417 6387 6727
intro 6728
dne 6729
intro 6730
intro 6731
intro 6732
intro 6733
intro 6734
gen 6735
gen 6736
gen 6737
gen 6738
gen 6739
gen 6740
mp 3050 5968 6741
intro 6742
+ 570 2507
= 5203 6744
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
mp 2977 3233 3233
intro 6752
intro 6753
mp 2979 3233 6754
intro 6755
dne 6756
mp 2959 6757 3233
mp 2971 3233 3233
intro 6759
intro 6760
mp 2975 6758 6761
intro 6762
dne 6763
mp 2970 6764 3233
refl 17
law 6766
subst 727 17 51 6765 6767
* 51 17
+ 6769 2507
= 5203 6770
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
mp 3004 3233 3233
intro 6778
intro 6779
mp 3006 3233 6780
intro 6781
dne 6782
mp 2986 6783 3233
mp 2998 3233 3233
intro 6785
intro 6786
mp 3002 6784 6787
intro 6788
dne 6789
mp 2997 6790 3233
subst 750 5 51 6791 5221
+ 2534 2507
= 2506 6793
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
mp 3031 3233 3233
intro 6801
intro 6802
mp 3033 3233 6803
intro 6804
dne 6805
mp 3013 6806 3233
mp 3025 3233 3233
intro 6808
intro 6809
mp 3029 6807 6810
intro 6811
dne 6812
mp 3024 6813 3233
subst 1159 1 51 6814 5091
* 2504 0
+ 51 6816
= 6817 6793
imp 6818 89
all 6819
imp 6820 89
+ 51 2505
= 6822 6793
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
spec 6827 0 3233
+ 2534 6816
= 6817 6829
spec 6819 0 3233
= 6817 1
= 1 6829
= 6829 1
= 6817 677
= 6816 1
+ 51 5051
* 6837 0
mul0 6837
law 6839
* 1 0
= 6816 6841
= 2504 1
+ 5051 51
+ 5051 1
+ 51 677
= 6845 6846
+ 51 5
+ 6848 1
+ 51 8
= 6849 6850
all 6851
spec 23 51 3233
spec 6852 51 6853
spec 6847 51 6854
s 5051
= 1 6844
= 6844 1
+ 5051 0
s 6859
= 6860 208
add0 5051
law 6862
refl 6860
law 6864
subst 6861 6859 5051 6863 6865
addS 5051 0
law 6867
subst 6858 6860 6856 6866 6868
refl 6844
law 6870
subst 6857 6844 6856 6869 6871
= 2504 208
refl 2504
law 6874
subst 6873 272 5051 5069 6875
subst 6843 6856 6844 6872 6876
subst 6843 6844 6837 6855 6877
refl 6816
law 6879
subst 6842 2504 6837 6878 6880
subst 6836 6838 0 6840 6881
refl 6817
law 6883
subst 6835 6816 0 6882 6884
+ 1 6816
= 6829 6886
spec 56 51 3233
refl 6829
law 6889
subst 6887 2534 51 6888 6890
subst 6834 6817 5056 6885 6891
subst 6834 5056 51 5060 6892
subst 6833 6829 51 6893 6890
subst 6832 5056 51 5060 6885
subst 6832 51 6829 6894 6895
mp 6830 6831 6896
intro 6897
mp 6821 6828 6898
intro 6899
subst 6800 51 1 6815 6900
subst 6777 51 5 6792 6901
subst 6751 51 17 6768 6902
intro 6903
spec 2952 643 3233
mp 3013 6905 3233
mp 3024 6904 6906
intro 6907
spec 2952 127 3233
mp 2986 6909 3233
mp 2997 6908 6910
intro 6911
spec 2952 142 3233
mp 2959 6913 3233
mp 2970 6912 6914
intro 6915
= 2744 413
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
imp 2938 6921
imp 6393 6922
imp 2742 6923
= 2744 17
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
= 2744 69
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
imp 2938 6934
imp 6929 6935
imp 2742 6936
all 6937
spec 1153 272 3233
spec 6938 142 6939
spec 6924 127 6940
mp 2742 6941 3233
mp 2959 6942 3233
mp 2986 6943 3233
mp 3013 6916 6944
mp 2515 3233 6945
intro 6946
mp 3012 3233 3233
intro 6948
intro 6949
mp 3033 3233 6950
intro 6951
dne 6952
mp 3011 6953 3233
subst 1159 1 0 6954 5091
+ 0 2505
* 254 17
+ 6957 2507
= 6956 6958
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
mp 2985 3233 3233
intro 6966
intro 6967
mp 3006 3233 6968
intro 6969
dne 6970
mp 2984 6971 3233
subst 750 5 0 6972 5221
+ 0 6816
* 127 0
+ 6975 2507
= 6974 6976
imp 6977 89
all 6978
imp 6979 89
* 142 0
+ 6981 2507
= 6956 6982
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
spec 6987 0 3233
* 17 0
+ 6989 6816
= 6974 6990
spec 6978 0 3233
= 6974 1
+ 6975 6816
= 1 6994
= 6994 1
+ 0 0
add0 0
law 6998
= 6974 2
refl 6974
law 7001
subst 7000 6816 0 6882 7002
= 6994 6886
mul0 17
law 7005
refl 6990
law 7007
subst 7004 6989 0 7006 7008
subst 6996 6974 6997 7003 7009
subst 6996 6997 0 6999 7010
subst 6995 6990 0 7011 7008
subst 6993 6997 0 6999 7003
subst 6993 0 6990 7012 7013
mp 6991 6992 7014
intro 7015
mp 6980 6988 7016
intro 7017
subst 6965 0 5 6973 7018
subst 3378 0 1 6955 7019
intro 7020
imp 2959 2984
imp 3011 7022
imp 7022 3011
imp 7024 89
imp 7023 7025
imp 6393 2769
imp 6920 7027
imp 7027 6920
imp 7029 89
imp 7028 7030
imp 7031 89
imp 2742 7032
imp 6929 2769
imp 6933 7034
imp 7034 6933
imp 7036 89
imp 7035 7037
imp 7038 89
imp 2742 7039
all 7040
spec 2399 272 3233
spec 7041 142 7042
spec 7033 127 7043
mp 2742 7044 3233
mp 7024 3233 3233
intro 7046
intro 7047
mp 7026 7045 7048
intro 7049
dne 7050
intro 3233
mp 7022 7051 7052
mp 3011 7021 7053
mp 2515 3233 7054
intro 7055
mp 2986 6947 7056
intro 7057
dne 7058
mp 2515 3233 7059
intro 7060
= 6956 6744
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
mp 2958 3233 3233
intro 7069
intro 7070
mp 2979 3233 7071
intro 7072
dne 7073
mp 2957 7074 3233
subst 727 17 0 7075 6767
* 0 17
+ 7077 2507
= 6974 7078
imp 7079 89
all 7080
imp 7081 89
* 0 127
+ 7083 2507
= 6956 7084
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
spec 7089 0 3233
+ 2786 6816
= 6974 7091
spec 7080 0 3233
+ 7077 6816
= 1 7094
= 7094 1
= 7094 6886
spec 49 5 3233
refl 7091
law 7099
subst 7097 2786 0 7098 7100
subst 7096 6974 6997 7003 7101
subst 7096 6997 0 6999 7102
subst 7095 7091 0 7103 7100
subst 6993 0 7091 7104 7013
mp 7092 7093 7105
intro 7106
mp 7082 7090 7107
intro 7108
subst 7068 0 17 7076 7109
subst 3378 0 1 6955 7110
intro 7111
mp 2957 3233 3233
intro 7113
dne 7114
intro 7115
mp 7022 7051 7116
mp 3011 7112 7117
mp 2515 3233 7118
intro 7119
mp 2959 7061 7120
intro 7121
dne 7122
intro 7123
intro 7124
intro 7125
gen 7126
gen 7127
gen 7128
gen 7129
gen 7130
mp 3042 6743 7131
intro 7132
+ 2534 2939
+ 17 2744
= 7134 7135
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
spec 2949 51 3233
+ 17 2939
= 7144 2941
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
= 1 2534
refl 2534
law 7153
subst 7152 2534 51 6888 7154
+ 51 2744
= 7144 7156
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
+ 127 2939
= 7164 7135
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
imp 7171 7151
all 7172
spec 379 272 3233
spec 7173 1 7174
spec 7172 51 7175
imp 2756 89
all 7177
spec 775 1 3233
spec 774 272 7179
= 7164 7156
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
+ 142 2939
= 7188 7135
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 2024 750
= 2745 127
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
imp 2033 7201
imp 7202 89
imp 2029 7203
imp 7204 89
imp 7196 7205
imp 7206 89
imp 7207 269
= 17 2761
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
all 7208
imp 7213 7214
imp 7214 7213
imp 7216 89
imp 7215 7217
spec 2936 5 3233
mp 7215 3233 3233
intro 7220
intro 7221
mp 7218 7219 7222
intro 7223
dne 7224
imp 7212 6928
imp 6928 7212
imp 7227 89
imp 7226 7228
spec 2774 5 3233
mp 7226 3233 3233
intro 7231
intro 7232
mp 7229 7230 7233
intro 7234
dne 7235
mp 7212 7236 3233
mp 6928 3233 7237
intro 7238
mp 7213 7225 7239
spec 7208 1 7240
mp 2756 7241 3233
spec 7172 5 7175
+ 142 2744
= 7144 7244
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
imp 7207 7251
+ 254 246
= 310 7253
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
imp 2913 7260
all 7261
spec 959 5 3233
spec 7262 272 7263
spec 7252 1 7264
mp 2756 7265 3233
mp 7151 7243 7266
subst 7195 1 51 7242 7267
mp 7187 3233 7268
intro 7269
gen 7270
mp 7178 7180 7271
intro 7272
dne 7273
mp 7163 7176 7274
subst 7151 51 2534 7155 7275
subst 7142 1 1 5091 7276
mp 7142 7143 7277
intro 7278
intro 7279
gen 7280
mp 2953 7133 7281
intro 7282
imp 7207 2757
spec 2759 5 3233
spec 7284 1 7285
mp 2756 7286 3233
mp 7227 3233 3233
intro 7288
intro 7289
mp 7229 7230 7290
intro 7291
dne 7292
imp 206 6928
imp 6928 206
imp 7295 89
imp 7294 7296
= 2744 127
imp 7298 89
all 7299
imp 7300 89
imp 206 7301
imp 7301 206
imp 7303 89
imp 7302 7304
imp 7305 89
imp 7207 7306
= 70 142
imp 7308 89
all 7309
imp 7310 89
imp 206 7311
imp 7311 206
imp 7313 89
imp 7312 7314
imp 7315 89
imp 2913 7316
all 7317
spec 2891 5 3233
spec 7318 272 7319
spec 7307 1 7320
mp 2756 7321 3233
mp 7294 3233 3233
intro 7323
intro 7324
mp 7297 7322 7325
intro 7326
dne 7327
mp 206 7328 3233
mp 6928 7293 7329
mp 7212 3233 7330
intro 7331
mp 207 7287 7332
intro 7333
gen 7334
intro 7335
mp 2932 3233 7336
spec 687 0 3233
mp 5101 5102 7338
spec 7208 1 3233
mp 2756 7340 3233
imp 7207 206
all 7342
imp 7212 7343
imp 7343 7212
imp 7345 89
imp 7344 7346
spec 2927 5 3233
mp 7344 3233 3233
intro 7349
intro 7350
mp 7347 7348 7351
intro 7352
dne 7353
mp 7212 7354 3233
spec 7342 1 7355
mp 2756 7356 3233
subst 1159 1 0 7357 5091
subst 5046 1 51 7341 7358
mp 5097 7339 7359
mp 89 3233 7360
intro 7361
gen 7362
mp 7178 7180 7363
intro 7364
dne 7365
intro 7366
intro 7367
mp 2933 7337 7368
intro 7369
gen 7370
mp 2937 7283 7371
intro 7372
+ 0 2744
= 7144 7374
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
+ 127 69
+ 0 70
= 7382 7383
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
imp 771 206
all 7391
imp 681 7392
imp 7390 7393
spec 2919 1 3233
spec 2918 0 7395
spec 7394 272 7396
imp 2769 7381
spec 382 272 3233
spec 7398 1 7399
spec 2774 1 3233
mp 2770 3233 3233
intro 7402
intro 7403
mp 2773 7401 7404
intro 7405
dne 7406
mp 2765 7407 3233
mp 2769 7400 7408
mp 7381 7397 7409
mp 2029 7410 5074
intro 7411
mp 2923 3233 7412
mp 2771 3233 3233
intro 7414
intro 7415
mp 2773 7401 7416
intro 7417
dne 7418
imp 7381 2769
spec 324 272 3233
spec 7420 1 7421
= 7164 7374
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
spec 7342 1 3233
mp 2756 7430 3233
subst 7195 1 0 7431 7267
mp 7429 3233 7432
intro 7433
gen 7434
mp 7178 7180 7435
intro 7436
dne 7437
mp 7381 7422 7438
mp 2769 7419 7439
intro 7440
mp 2924 7413 7441
intro 7442
gen 7443
mp 2928 7373 7444
intro 7445
= 904 17
imp 7447 89
all 7448
imp 7449 89
imp 851 119
imp 971 7451
imp 343 7452
all 7453
spec 2012 5 3233
spec 7454 1 7455
spec 2010 17 7456
+ 254 163
= 7458 949
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
+ 412 359
= 358 7466
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
+ 412 357
= 7474 360
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 7481 367
imp 7473 7482
+ 142 413
+ 127 415
= 7484 7485
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
= 7484 530
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
imp 537 7499
imp 7492 7500
all 7501
all 7502
spec 355 5 3233
spec 7503 1 7504
spec 353 127 7505
spec 7483 17 7506
imp 726 2097
= 733 254
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
imp 711 7513
imp 7514 89
imp 732 7515
imp 7516 89
imp 7508 7517
imp 7518 89
= 368 7466
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 7519 7526
= 1 254
imp 428 7528
= 760 412
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
imp 759 7534
imp 7535 89
imp 755 7536
imp 7537 89
imp 7529 7538
imp 7539 89
= 310 6674
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
all 7545
imp 7546 89
imp 7540 7547
all 7548
spec 959 127 3233
spec 7549 5 7550
spec 7527 1 7551
mp 2913 7552 3233
mp 7260 7507 7553
mp 7465 7554 3233
mp 956 7457 7555
mp 2910 3233 3233
intro 7557
intro 7558
mp 2912 3233 7559
intro 7560
dne 7561
= 677 689
imp 7563 89
all 7564
imp 7565 89
= 677 882
imp 7567 89
all 7568
imp 7569 89
= 883 5
imp 7571 89
all 7572
imp 7573 89
imp 7574 681
imp 7570 7575
imp 123 681
imp 755 7577
all 7578
spec 140 51 3233
spec 7579 183 7580
spec 7576 5 7581
= 2 127
imp 7583 89
all 7584
imp 7585 89
imp 112 687
spec 190 0 3233
spec 7587 17 7588
spec 112 17 3233
mp 7586 7589 7590
mp 7566 7582 7591
mp 7450 7592 3233
mp 755 7562 7593
mp 759 3233 3233
intro 7595
intro 7596
mp 2908 7594 7597
intro 7598
dne 7599
mp 759 7556 7600
mp 7450 7601 3233
intro 7602
gen 7603
intro 7604
intro 7605
gen 7606
gen 7607
gen 7608
mp 2920 7446 7609
intro 7610
+ 142 163
= 7612 311
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
= 368 2015
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
imp 7626 299
spec 324 5 3233
spec 7627 17 7628
= 2014 360
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
= 2150 327
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
imp 343 7643
all 7644
spec 379 5 3233
spec 7645 1 7646
spec 377 17 7647
+ 254 359
= 368 7649
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 744 7656
imp 428 2097
= 760 254
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
imp 759 7663
imp 7664 89
imp 755 7665
imp 7666 89
imp 7658 7667
imp 7668 89
+ 412 246
= 310 7670
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
imp 7669 7677
all 7678
spec 959 17 3233
spec 7679 5 7680
spec 7657 1 7681
mp 771 7682 3233
mp 956 7648 7683
subst 7636 1 0 3233 7684
mp 7619 7629 7685
intro 7686
mp 2884 3233 7687
imp 726 206
= 733 0
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
imp 711 7694
imp 7695 89
imp 732 7696
imp 7697 89
imp 7689 7698
imp 7699 89
imp 7700 89
all 7701
imp 2876 89
all 7703
imp 7704 89
spec 775 0 3233
spec 7705 5 7706
imp 961 206
+ 359 5
= 7709 0
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
imp 851 7714
imp 7715 89
imp 967 7716
imp 7717 89
imp 7708 7718
imp 7719 89
imp 7720 206
spec 2878 17 3233
spec 7721 1 7722
mp 7700 7723 3233
imp 2022 119
imp 119 2022
imp 7726 89
imp 7725 7727
= 17 142
imp 961 7729
= 904 142
imp 7731 89
all 7732
imp 7733 89
+ 359 127
= 7735 254
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
imp 7734 7740
imp 7741 89
imp 967 7742
imp 7743 89
imp 7730 7744
imp 7745 89
imp 2112 924
imp 924 2112
imp 7748 89
imp 7747 7749
imp 7750 89
imp 7720 7751
imp 7746 7752
= 5 254
imp 2803 7754
= 2810 412
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
imp 1429 7760
imp 7761 89
imp 2809 7762
imp 7763 89
imp 7755 7764
imp 7765 89
imp 2803 206
= 2823 0
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
imp 917 7772
imp 7773 89
imp 2809 7774
imp 7775 89
imp 7767 7776
imp 7777 89
+ 431 413
+ 0 415
= 7779 7780
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
imp 7787 119
imp 119 7787
imp 7789 89
imp 7788 7790
imp 7791 89
imp 7778 7792
imp 7766 7793
all 7794
= 5 412
imp 5265 7796
= 677 412
imp 7798 89
all 7799
imp 7800 89
+ 415 17
= 7802 431
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
imp 1573 7807
imp 7808 89
imp 7801 7809
imp 7810 89
imp 7797 7811
imp 7812 89
imp 5265 750
= 7 412
imp 7815 89
all 7816
imp 7817 89
+ 415 5
= 7819 127
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
imp 7818 7824
imp 7825 89
imp 7801 7826
imp 7827 89
imp 7814 7828
imp 7829 89
+ 603 432
= 7831 4791
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
imp 7838 119
imp 119 7838
imp 7840 89
imp 7839 7841
imp 7842 89
imp 7830 7843
imp 7813 7844
all 7845
all 7846
= 412 0
imp 7848 2804
= 677 431
imp 7850 89
all 7851
imp 7852 89
+ 434 17
= 7854 142
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
imp 1798 7859
imp 7860 89
imp 7853 7861
imp 7862 89
imp 7849 7863
imp 7864 89
imp 7848 750
= 7 431
imp 7867 89
all 7868
imp 7869 89
+ 434 5
= 7871 127
imp 7872 89
all 7873
imp 7874 89
imp 7875 89
imp 7870 7876
imp 7877 89
imp 7853 7878
imp 7879 89
imp 7866 7880
imp 7881 89
+ 254 2424
+ 142 2426
= 7883 7884
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
imp 7891 119
imp 119 7891
imp 7893 89
imp 7892 7894
imp 7895 89
imp 7882 7896
imp 7865 7897
all 7898
all 7899
all 7900
spec 2845 17 3233
spec 7901 127 7902
spec 7847 0 7903
spec 7795 5 7904
spec 7753 1 7905
mp 2859 7906 3233
mp 7700 7907 3233
mp 7725 3233 3233
intro 7909
intro 7910
mp 7728 7908 7911
intro 7912
dne 7913
= 359 5
imp 7915 89
all 7916
imp 7917 89
= 2150 2105
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
imp 7918 7925
spec 382 17 3233
spec 7926 127 7927
mp 1038 7928 3233
mp 2022 7914 7929
subst 924 1 0 7724 7930
mp 428 3233 7931
intro 7932
gen 7933
mp 7702 7707 7934
intro 7935
dne 7936
intro 7937
mp 2885 7688 7938
intro 7939
intro 7940
gen 7941
gen 7942
gen 7943
mp 2892 7611 7944
intro 7945
= 0 0
imp 428 7947
+ 70 0
= 7949 0
imp 7950 89
all 7951
imp 7952 89
imp 7953 89
imp 755 7954
imp 7955 89
imp 755 7956
imp 7957 89
imp 7948 7958
imp 7959 89
= 2848 0
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
imp 1628 7965
imp 7966 89
imp 732 7967
imp 7968 89
imp 847 7969
imp 7970 89
imp 7700 119
imp 7971 7972
imp 961 428
= 972 0
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
imp 971 7979
imp 7980 89
imp 967 7981
imp 7982 89
imp 7974 7983
imp 7984 89
imp 7720 119
imp 7985 7986
all 7987
all 7973
all 7989
spec 2864 0 3233
spec 7990 5 7991
spec 7988 1 7992
spec 7973 0 7993
mp 2876 7994 3233
refl 0
law 7996
intro 7997
mp 7948 3233 7998
mp 755 3233 3233
* 5 0
+ 8001 0
= 8002 0
spec 7951 0 3233
+ 6989 0
= 8005 1
+ 1 0
= 8005 8007
mul0 5
law 8009
refl 8002
law 8011
subst 8008 8001 0 8010 8012
subst 8006 6997 0 6999 8013
mp 8003 8004 8014
intro 8015
mp 7953 8000 8016
intro 8017
intro 8018
mp 7957 7999 8019
intro 8020
mp 7960 7995 8021
intro 8022
gen 8023
gen 8024
mp 2879 7946 8025
intro 8026
imp 7734 2850
imp 8028 89
= 972 254
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
imp 971 8034
imp 8035 89
= 127 17
imp 908 8031
imp 8038 89
imp 8037 89
imp 119 8040
= 883 254
imp 8042 89
all 8043
imp 8044 89
+ 357 127
= 8046 254
imp 8047 89
imp 8045 8048
imp 8049 89
+ 884 1
= 8051 412
imp 8052 89
all 8053
imp 8054 89
+ 6957 142
= 8056 412
imp 8057 89
imp 8055 8058
imp 8059 89
+ 255 1
= 8061 412
imp 8062 89
imp 7818 8063
imp 8064 89
= 142 1
imp 8066 89
imp 37 8067
imp 8068 89
imp 8065 8069
imp 8060 8070
+ 1677 1
= 8072 431
imp 8073 89
all 8074
imp 8075 89
+ 3524 254
= 8077 431
imp 8078 89
imp 8076 8079
imp 8080 89
+ 413 1
= 8082 431
imp 8083 89
imp 7870 8084
imp 8085 89
= 254 1
imp 8087 89
imp 923 8088
imp 8089 89
imp 8086 8090
imp 8081 8091
all 8092
= 904 603
imp 8094 89
all 8095
imp 8096 89
* 431 142
+ 8098 17
= 8099 603
imp 8100 89
imp 8097 8101
imp 8102 89
= 7 603
imp 8104 89
all 8105
imp 8106 89
+ 432 1
= 8108 603
imp 8109 89
imp 8107 8110
imp 8111 89
= 142 5
imp 8113 925
imp 8114 89
imp 8112 8115
imp 8103 8116
all 8117
all 8118
= 904 604
imp 8120 89
all 8121
imp 8122 89
* 603 127
+ 8124 17
= 8125 604
imp 8126 89
imp 8123 8127
imp 8128 89
= 7 604
imp 8130 89
all 8131
imp 8132 89
+ 2424 1
= 8134 604
imp 8135 89
imp 8133 8136
imp 8137 89
imp 8138 927
imp 8129 8139
all 8140
all 8141
all 8142
= 909 2230
imp 8144 89
imp 908 8145
imp 8146 89
= 918 2230
imp 8148 89
imp 917 8149
imp 8150 89
imp 8151 927
imp 8147 8152
all 8153
all 8154
all 8155
all 8156
spec 934 254 3233
spec 8157 142 8158
spec 8143 5 8159
spec 8119 127 8160
spec 8093 1 8161
spec 8071 17 8162
mp 8050 8163 3233
mp 8039 8164 3233
mp 8037 3233 3233
intro 8166
intro 8167
mp 8041 8165 8168
intro 8169
dne 8170
intro 8171
mp 908 3233 3233
mp 8030 8173 3233
intro 8174
mp 8039 8172 8175
mp 8037 3233 8176
intro 8177
gen 8178
mp 8032 3233 8179
intro 8180
dne 8181
intro 8182
mp 8033 3233 3233
intro 8184
intro 8185
mp 8035 3233 8186
intro 8187
dne 8188
mp 8033 8183 8189
intro 8190
mp 971 3233 3233
intro 8192
intro 8193
mp 8035 3233 8194
intro 8195
dne 8196
mp 971 8191 8197
intro 8198
= 5 142
imp 961 8200
imp 967 8036
imp 8202 89
imp 8201 8203
mp 8202 3233 3233
intro 8205
intro 8206
mp 8204 3233 8207
intro 8208
dne 8209
= 0 127
imp 8211 89
= 2 142
imp 8213 89
all 8214
imp 8215 89
imp 5047 681
imp 112 8217
spec 225 0 3233
spec 8218 127 8219
spec 112 127 3233
mp 8216 8220 8221
subst 206 0 127 3233 7997
mp 961 3233 8223
intro 8224
mp 8212 8222 8225
mp 967 8210 8226
mp 8036 8199 8227
intro 8228
mp 7734 3233 3233
mp 2849 8230 3233
intro 8231
mp 8029 8229 8232
mp 37 3233 8233
intro 8234
gen 8235
mp 2851 3233 8236
intro 8237
dne 8238
intro 8239
mp 2852 3233 3233
intro 8241
intro 8242
mp 2854 3233 8243
intro 8244
dne 8245
mp 2852 8240 8246
intro 8247
mp 1628 3233 3233
intro 8249
intro 8250
mp 2854 3233 8251
intro 8252
dne 8253
mp 1628 8248 8254
intro 8255
mp 2856 3233 3233
intro 8257
intro 8258
mp 2858 3233 8259
intro 8260
dne 8261
= 0 17
imp 8263 89
spec 8218 17 8219
mp 7586 8265 7590
subst 206 0 17 3233 7997
mp 726 3233 8267
intro 8268
mp 8264 8266 8269
mp 732 8262 8270
mp 2855 8256 8271
mp 119 3233 8272
intro 8273
mp 728 3233 3233
intro 8275
intro 8276
mp 743 3233 8277
intro 8278
dne 8279
mp 726 8280 3233
subst 1159 1 127 8281 5091
mp 2847 3233 3233
intro 8283
intro 8284
mp 2858 3233 8285
intro 8286
dne 8287
mp 726 8288 3233
subst 924 127 1 8282 8289
mp 119 3233 8290
intro 8291
mp 1025 8274 8292
intro 8293
dne 8294
intro 8295
intro 8296
gen 8297
gen 8298
gen 8299
gen 8300
mp 2865 8027 8301
intro 8302
imp 2803 89
+ 142 432
+ 17 434
= 8305 8306
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
all 8311
imp 8312 89
= 904 412
imp 8314 89
all 8315
imp 8316 89
imp 7818 924
imp 8317 8318
imp 8313 8319
+ 127 2424
+ 17 2426
= 8321 8322
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
all 8327
imp 8328 89
imp 7870 119
imp 1798 8330
imp 8329 8331
all 8332
spec 2012 142 3233
spec 8333 5 8334
spec 8320 1 8335
= 414 530
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
all 8341
imp 8342 89
= 529 4759
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
= 8305 435
imp 8351 89
all 8352
imp 8353 89
imp 8354 89
all 8355
imp 8356 89
= 4827 8306
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
imp 8364 8313
imp 8357 8365
+ 127 2426
= 7883 8367
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
all 8372
imp 8373 89
= 7883 8322
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
all 8379
imp 8380 89
imp 8329 8381
imp 8374 8382
all 8383
+ 142 605
+ 127 608
= 8385 8386
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
all 8391
imp 8392 89
+ 127 605
+ 17 608
= 8394 8395
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
all 8400
imp 8401 89
= 8385 8395
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
all 8407
imp 8408 89
imp 8402 8409
imp 8393 8410
all 8411
all 8412
spec 355 142 3233
spec 8413 5 8414
spec 8384 127 8415
spec 8366 1 8416
imp 5265 2097
= 7819 254
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
imp 7818 8423
imp 8424 89
imp 7801 8425
imp 8426 89
imp 8418 8427
imp 8428 89
+ 17 432
= 8430 435
imp 8431 89
all 8432
imp 8433 89
imp 8434 89
all 8435
imp 8436 89
imp 8429 8437
spec 7549 142 7550
spec 8438 5 8439
mp 2821 8440 3233
mp 8350 8417 8441
+ 254 432
= 8443 8306
imp 8444 89
all 8445
imp 8446 89
imp 8447 89
all 8448
imp 8449 89
imp 8450 8364
imp 4834 8451
= 4848 8367
imp 8453 89
all 8454
imp 8455 89
imp 8456 89
all 8457
imp 8458 89
= 4848 8322
imp 8460 89
all 8461
imp 8462 89
imp 8463 89
all 8464
imp 8465 89
imp 8329 8466
imp 8459 8467
all 8468
spec 8413 127 8414
spec 8469 17 8470
spec 8452 1 8471
mp 423 8472 3233
+ 17 413
= 8474 416
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
all 8479
imp 8480 89
+ 127 432
= 8482 8306
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
all 8487
imp 8488 89
+ 127 434
= 8430 8490
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
all 8495
imp 8496 89
imp 8489 8497
+ 17 2424
= 8499 8367
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
imp 8329 8506
all 8507
spec 379 142 3233
spec 8508 1 8509
spec 8498 17 8510
imp 5265 727
= 7819 142
imp 8513 89
all 8514
imp 8515 89
imp 8516 89
imp 7818 8517
imp 8518 89
imp 7801 8519
imp 8520 89
imp 8512 8521
imp 8522 89
= 8430 464
imp 8524 89
all 8525
imp 8526 89
imp 8527 89
all 8528
imp 8529 89
imp 8523 8530
spec 7679 142 7680
spec 8531 1 8532
mp 2834 8533 3233
mp 8481 8511 8534
mp 7499 8473 8535
mp 8343 8442 8536
mp 537 8336 8537
mp 2818 3233 3233
intro 8539
intro 8540
mp 2820 3233 8541
intro 8542
dne 8543
= 0 142
imp 8545 89
= 2 254
imp 8547 89
all 8548
imp 8549 89
spec 8218 142 8219
spec 112 142 3233
mp 8550 8551 8552
subst 206 0 142 3233 7997
mp 2803 3233 8554
intro 8555
mp 8546 8553 8556
mp 2809 8544 8557
mp 1429 3233 3233
intro 8559
intro 8560
mp 2816 8558 8561
intro 8562
dne 8563
mp 1429 8538 8564
mp 2831 3233 3233
intro 8566
intro 8567
mp 2833 3233 8568
intro 8569
dne 8570
mp 2809 8571 8557
mp 917 3233 3233
intro 8573
intro 8574
mp 2829 8572 8575
intro 8576
dne 8577
mp 917 8565 8578
mp 119 3233 8579
intro 8580
mp 2822 3233 3233
intro 8582
intro 8583
mp 2833 3233 8584
intro 8585
dne 8586
mp 2803 8587 3233
subst 1159 1 17 8588 5091
+ 254 2786
+ 142 48
= 8590 8591
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
all 8596
imp 8597 89
imp 8598 8037
imp 8037 8598
imp 8600 89
imp 8599 8601
+ 412 2786
= 8603 2788
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
imp 8610 8066
imp 8066 8610
imp 8612 89
imp 8611 8613
imp 8614 89
spec 2801 127 3233
spec 8615 17 8616
mp 8599 3233 3233
intro 8618
intro 8619
mp 8602 8617 8620
intro 8621
dne 8622
+ 412 69
+ 254 70
= 8624 8625
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
all 8630
imp 8631 89
subst 8632 142 0 3233 3233
mp 8598 8623 8633
subst 8066 17 1 8589 8634
mp 2805 3233 3233
intro 8636
intro 8637
mp 2820 3233 8638
intro 8639
dne 8640
mp 2803 8641 3233
subst 924 127 1 8635 8642
mp 119 3233 8643
intro 8644
mp 8304 8581 8645
intro 8646
dne 8647
intro 8648
mp 2835 3233 8649
= 529 416
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
all 8655
imp 8656 89
= 414 7485
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
all 8662
imp 8663 89
= 4827 4791
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
imp 8313 8364
imp 8671 8672
spec 8469 5 8470
spec 8673 17 8674
= 8430 4791
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
imp 8313 8682
spec 8508 5 8509
spec 8683 127 8684
mp 8350 8685 8441
mp 8664 8675 8686
subst 8530 1 5 5222 8534
mp 8657 8687 8688
intro 8689
mp 2836 8650 8690
intro 8691
intro 8692
intro 8693
gen 8694
gen 8695
gen 8696
gen 8697
gen 8698
mp 2846 8303 8699
intro 8700
+ 142 7077
= 8702 1
= 2787 1
+ 17 0
add0 17
law 8706
= 2787 128
spec 49 1 3233
refl 2788
law 8710
subst 8708 48 0 8709 8711
subst 8704 8705 17 8707 8712
subst 8703 2788 17 8713 3233
= 1 8702
+ 127 0
add0 127
law 8717
= 8702 143
refl 2787
law 8720
subst 8719 2786 0 7098 8721
subst 8703 8716 127 8718 8722
subst 8715 2787 127 8723 8721
subst 8066 2787 17 8714 8724
mp 8037 3233 8725
intro 8726
gen 8727
mp 2791 3233 8728
intro 8729
dne 8730
mp 37 3233 8731
intro 8732
gen 8733
mp 2794 3233 8734
intro 8735
dne 8736
intro 8737
mp 2796 3233 8738
+ 142 2786
= 8740 2788
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
all 8745
imp 8746 89
+ 17 2786
= 8748 2788
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
spec 2784 0 3233
spec 8755 5 8756
subst 8747 5 1 3233 8757
intro 8758
mp 2797 8739 8759
intro 8760
gen 8761
gen 8762
mp 2802 8701 8763
intro 8764
+ 5 6989
+ 5 70
= 8766 8767
imp 8768 89
all 8769
imp 8770 89
spec 2781 0 3233
+ 1 8001
= 8773 8773
spec 8769 0 3233
refl 8773
law 8776
mp 8774 8775 8777
intro 8778
mp 8771 8772 8779
intro 8780
gen 8781
gen 8782
mp 2785 8765 8783
intro 8784
spec 6926 1 3233
= 2939 1
subst 750 5 2761 3233 5221
* 5051 1
* 5051 5
= 8790 1
+ 55 55
+ 1168 1168
= 8793 1
+ 1 55
+ 5 1168
= 8796 8
spec 56 1 3233
refl 8795
law 8799
subst 8797 55 1 8798 8800
+ 1 1168
= 8793 8802
refl 8792
law 8804
subst 8803 55 1 8798 8805
subst 8794 8795 2761 8801 8806
= 8789 8792
* 6848 1
+ 55 59
= 8809 8810
all 8811
spec 80 51 3233
spec 8812 51 8813
spec 8808 1 8814
subst 8791 8792 2761 8807 8815
= 2939 64
refl 2744
law 8818
subst 8817 272 5051 5069 8819
subst 8787 8789 2761 8816 8820
subst 8787 2761 5 8788 8821
mp 2766 8786 8822
intro 8823
mp 6928 3233 8824
intro 8825
gen 8826
mp 2764 3233 8827
intro 8828
dne 8829
intro 8830
mp 2770 3233 8831
spec 7210 1 3233
= 1 2939
subst 8834 2744 5 3233 8819
subst 924 2744 2761 8821 8835
mp 2762 8833 8836
intro 8837
mp 7212 3233 8838
intro 8839
gen 8840
mp 2768 3233 8841
intro 8842
dne 8843
intro 8844
mp 2771 8832 8845
intro 8846
gen 8847
mp 2775 8785 8848
intro 8849
= 8 51
imp 8851 89
all 8852
imp 8853 89
spec 229 1 3233
spec 228 51 8855
spec 778 1 3233
spec 777 51 8857
mp 2753 3233 3233
intro 8859
intro 8860
mp 2755 3233 8861
intro 8862
dne 8863
spec 687 51 3233
mp 2029 8864 8865
mp 2033 3233 3233
intro 8867
intro 8868
mp 2751 8866 8869
intro 8870
dne 8871
mp 2033 8858 8872
mp 8854 8856 8873
spec 8218 1 8219
spec 112 1 3233
mp 112 8875 8876
subst 206 0 1 3233 7997
mp 206 3233 8878
intro 8879
mp 5047 8877 8880
mp 681 8874 8881
intro 8882
intro 8883
gen 8884
gen 8885
mp 2760 8850 8886
intro 8887
imp 2736 89
imp 8854 8889
imp 1158 8890
all 8891
+ 2504 1
* 272 272
= 8893 8894
imp 8895 89
all 8896
imp 8897 89
= 8893 2548
imp 8899 89
all 8900
imp 8901 89
imp 219 8889
imp 1158 8903
all 8904
imp 8905 2742
imp 8902 8906
imp 2732 8907
spec 2727 272 3233
spec 8908 51 8909
+ 272 0
= 8911 272
spec 2730 0 3233
= 8911 1
= 8911 8007
refl 8911
law 8916
subst 8915 272 5051 5069 8917
subst 8914 6859 5051 6863 8918
subst 8914 5051 272 5072 8919
mp 8912 8913 8920
intro 8921
mp 2732 8910 8922
+ 2504 51
= 8924 8894
spec 8896 51 3233
= 8924 1
+ 51 6837
= 1 8894
= 8894 1
* 5051 5051
= 8931 1
+ 5051 5051
spec 6847 5051 6854
* 51 5051
+ 8935 8935
= 8936 1
+ 5051 8935
= 8938 6845
= 8935 1
+ 2534 2534
= 8941 1
+ 51 2534
= 8943 677
refl 8943
law 8945
subst 8944 2534 51 6888 8946
+ 1 2534
= 8941 8948
refl 8941
law 8950
subst 8949 2534 51 6888 8951
subst 8942 8943 5051 8947 8952
* 51 677
+ 2534 55
= 8954 8955
* 51 8
+ 1168 55
= 8957 8958
all 8959
spec 74 51 3233
spec 8960 51 8961
spec 8956 51 8962
subst 8940 8941 5051 8953 8963
refl 8938
law 8965
subst 8939 8935 5051 8964 8966
+ 1 8935
= 8936 8968
refl 8936
law 8970
subst 8969 8935 5051 8964 8971
subst 8937 8938 8933 8967 8972
spec 8808 5051 8814
subst 8932 8936 8933 8973 8974
subst 8932 8933 8928 8934 8975
* 5051 272
= 8977 8789
refl 8977
law 8979
subst 8978 272 5051 5069 8980
* 1 272
= 8894 8982
refl 8894
law 8984
subst 8983 272 5051 5069 8985
subst 8930 8977 8931 8981 8986
subst 8930 8931 8928 8976 8987
subst 8929 8894 8928 8988 8985
+ 6837 51
= 8990 1
+ 51 6844
= 8992 677
refl 8992
law 8994
subst 8993 6844 6837 6855 8995
+ 6837 1
+ 51 6845
= 8997 8998
spec 6852 5051 6853
spec 8999 51 9000
subst 8991 8992 8928 8996 9001
+ 1 51
= 8924 9003
refl 8924
law 9005
subst 9004 2504 6837 6878 9006
subst 8927 8990 8928 9002 9007
subst 8927 8928 8894 8989 9008
mp 8925 8926 9009
intro 9010
mp 8898 8923 9011
= 1135 51
imp 9013 89
all 9014
imp 9015 89
spec 196 51 3233
imp 123 1158
imp 2607 9018
all 9019
spec 140 272 3233
spec 9020 1 9021
spec 9019 51 9022
mp 1158 9023 3233
mp 8854 9024 3233
mp 9016 9017 9025
intro 9026
intro 9027
intro 9028
gen 9029
mp 8892 9012 9030
mp 2742 8888 9031
intro 9032
= 2554 142
imp 9034 89
all 9035
imp 9036 89
= 883 2548
imp 9038 89
all 9039
imp 9040 89
imp 9041 89
imp 9037 9042
imp 9043 89
imp 9044 123
all 9045
imp 9046 2714
imp 1158 9047
all 9048
imp 9049 89
imp 2607 9050
imp 9051 89
imp 2723 9052
imp 9052 2723
imp 9054 89
imp 9053 9055
spec 2712 5 3233
mp 9054 3233 3233
intro 9058
intro 9059
mp 9056 9057 9060
intro 9061
dne 9062
mp 2607 3233 3233
imp 787 89
imp 1256 9065
imp 1158 9066
spec 9067 1 3233
mp 1158 9068 3233
= 904 5
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
imp 9074 1256
spec 2544 5 3233
spec 9075 1 9076
imp 9044 89
all 9078
spec 2595 17 3233
= 883 142
imp 9081 89
all 9082
imp 9083 89
spec 196 127 3233
* 689 689
+ 9086 1
= 9087 142
imp 9088 89
all 9089
imp 9090 89
= 883 9086
imp 9092 89
all 9093
imp 9094 89
* 882 882
= 8051 9096
imp 9097 89
all 9098
imp 9099 89
+ 9096 1
= 9101 5
imp 9102 89
all 9103
imp 9104 89
= 8051 5
imp 9106 89
all 9107
imp 9108 89
imp 9105 9109
imp 9100 9110
= 8072 17
imp 9112 89
all 9113
imp 9114 89
= 8072 5
imp 9116 89
all 9117
imp 9118 89
imp 123 9119
imp 9115 9120
all 9121
* 183 183
spec 140 689 3233
spec 9122 9123 9124
spec 9111 127 9125
mp 9095 9126 3233
= 9087 1291
imp 9128 89
all 9129
imp 9130 89
= 9101 253
imp 9132 89
all 9133
imp 9134 89
= 2679 5
imp 9136 89
all 9137
imp 9138 89
imp 9139 9105
imp 9135 9140
* 884 884
+ 9142 1
= 9143 17
imp 9144 89
all 9145
imp 9146 89
= 9143 5
imp 9148 89
all 9149
imp 9150 89
imp 123 9151
imp 9147 9152
all 9153
* 1 1
spec 140 9123 3233
spec 9154 9155 9156
spec 9141 127 9157
= 883 17
imp 9159 89
all 9160
imp 9161 89
= 9101 69
imp 9163 89
all 9164
imp 9165 89
imp 7574 9166
imp 9162 9167
= 8051 127
imp 9169 89
all 9170
imp 9171 89
* 884 17
+ 9173 1
= 9174 163
imp 9175 89
all 9176
imp 9177 89
imp 123 9178
imp 9172 9179
all 9180
= 8072 127
imp 9182 89
all 9183
imp 9184 89
* 1677 17
+ 9186 1
= 9187 163
imp 9188 89
all 9189
imp 9190 89
imp 123 9191
imp 9185 9192
all 9193
all 9194
spec 172 183 3233
spec 9195 1 9196
spec 9181 183 9197
spec 9168 1 9198
imp 136 7574
imp 2616 9200
= 8051 17
imp 9202 89
all 9203
imp 9204 89
imp 123 9109
imp 9205 9206
all 9207
spec 140 183 3233
spec 9208 5 9209
spec 9201 1 9210
mp 7450 9211 3233
= 2554 254
imp 9213 89
all 9214
imp 9215 89
= 8051 2548
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
imp 9216 9221
imp 9222 89
imp 9223 136
spec 9224 1 3233
mp 9044 9225 3233
mp 123 9212 9226
mp 9073 9199 9227
mp 9073 9228 9227
mp 9131 9158 9229
mp 9037 3233 3233
intro 9231
intro 9232
mp 9043 3233 9233
intro 9234
dne 9235
mp 9037 9230 9236
mp 9091 9127 9237
mp 9084 9085 9238
mp 89 3233 9239
intro 9240
gen 9241
mp 9079 9080 9242
intro 9243
dne 9244
intro 9245
mp 2542 9077 9246
mp 219 9069 9247
mp 783 9248 3233
intro 9249
intro 9250
intro 9251
gen 9252
mp 9049 9064 9253
intro 9254
mp 9052 9063 9255
intro 9256
intro 9257
intro 9258
gen 9259
gen 9260
mp 2728 9033 9261
intro 9262
mp 1158 3233 3233
intro 9264
intro 9265
mp 1164 3233 9266
intro 9267
dne 9268
mp 1158 3233 9269
imp 2694 89
all 9271
spec 2595 5 3233
imp 9073 2598
imp 1139 9274
imp 299 9275
spec 2611 5 3233
spec 9276 17 9277
mp 2883 9278 3233
mp 2607 9279 3233
= 904 183
imp 9281 89
all 9282
imp 9283 89
imp 201 9073
imp 9284 9285
imp 123 7574
imp 9162 9287
all 9288
spec 140 6 3233
spec 9289 208 9290
spec 9286 17 9291
= 904 6
imp 9293 89
all 9294
imp 9295 89
imp 136 9296
spec 190 5 3233
spec 9297 1 9298
imp 9044 136
spec 9300 1 3233
mp 2694 9301 3233
mp 123 9299 9302
mp 188 9292 9303
imp 9044 851
spec 2641 17 3233
mp 1139 3233 3233
intro 9307
intro 9308
mp 1145 3233 9309
intro 9310
dne 9311
mp 1139 9306 9312
spec 9305 1 9313
mp 2694 9314 3233
mp 711 9304 9315
mp 1628 9280 9316
mp 1146 9317 3233
mp 89 3233 9318
intro 9319
gen 9320
mp 9272 9273 9321
intro 9322
dne 9323
intro 9324
intro 9325
intro 9326
gen 9327
mp 2704 9270 9328
intro 9329
intro 9330
mp 2708 3233 9331
spec 2677 1 3233
mp 1158 9333 3233
mp 2598 9334 3233
imp 9223 123
all 9336
imp 9337 9065
imp 1158 9338
spec 9339 1 3233
= 51 1
imp 9341 89
imp 9342 1158
imp 681 9343
spec 225 51 3233
spec 9344 1 9345
spec 2665 1 3233
spec 2664 17 9347
= 64 17
spec 781 5 3233
* 5 17
= 9351 1
= 1 69
* 1 17
= 70 9354
spec 66 5 3233
spec 9355 1 9356
refl 59
law 9358
subst 9353 59 64 9357 9359
subst 9352 59 17 3233 9360
mp 9349 9350 9361
intro 9362
mp 783 9348 9363
spec 5048 17 5049
imp 1158 681
imp 2029 9366
spec 7579 272 7580
spec 9367 17 9368
spec 117 51 3233
mp 2029 9369 9370
mp 1139 9371 3233
mp 732 9365 9372
subst 727 17 0 3233 6767
mp 8263 9373 9374
intro 9375
mp 1025 9364 9376
mp 206 9377 8878
intro 9378
mp 5047 8877 9379
mp 681 9346 9380
imp 9073 925
spec 204 5 3233
spec 9382 17 9383
mp 1628 9384 3233
= 70 17
subst 1159 1 51 3233 5091
spec 53 5 3233
subst 9386 51 1 9387 9388
subst 9353 59 5 9389 9359
subst 924 59 17 3233 9390
mp 962 9385 9391
intro 9392
refl 51
law 9394
subst 269 51 1 3233 9395
mp 269 9393 9396
intro 9397
mp 9342 9381 9398
mp 1158 9340 9399
= 2679 142
imp 9401 89
all 9402
imp 9403 89
* 127 127
+ 9405 1
= 9406 254
imp 9407 89
all 9408
imp 9409 89
imp 9410 9224
= 2679 412
imp 9412 89
all 9413
imp 9414 89
= 2554 412
imp 9416 89
all 9417
imp 9418 89
= 8072 2548
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
imp 9419 9424
imp 9425 89
imp 9426 123
imp 9415 9427
all 9428
spec 2698 127 3233
spec 9429 5 9430
spec 9411 1 9431
all 854
imp 9433 89
= 2679 556
imp 9435 89
all 9436
imp 9437 89
= 9406 643
imp 9439 89
all 9440
imp 9441 89
+ 643 1
= 9443 5
imp 9444 89
all 9445
imp 9446 89
= 9406 5
imp 9448 89
all 9449
imp 9450 89
imp 9447 9451
imp 9442 9452
* 142 142
+ 9454 1
= 9455 17
imp 9456 89
all 9457
imp 9458 89
= 9455 5
imp 9460 89
all 9461
imp 9462 89
imp 123 9463
imp 9459 9464
all 9465
spec 140 1291 3233
spec 9466 69 9467
spec 9453 127 9468
= 25 17
imp 9470 89
all 9471
imp 9472 89
= 128 142
imp 9474 89
all 9475
imp 9476 89
= 9406 357
imp 9478 89
all 9479
imp 9480 89
imp 136 9481
imp 9477 9482
= 143 254
imp 9484 89
all 9485
imp 9486 89
= 162 255
imp 9488 89
all 9489
imp 9490 89
imp 123 9491
imp 9487 9492
all 9493
+ 254 1
= 9495 127
imp 9496 89
all 9497
imp 9498 89
+ 6957 1
= 9500 163
imp 9501 89
all 9502
imp 9503 89
imp 123 9504
imp 9499 9505
all 9506
all 9507
spec 172 5 3233
spec 9508 17 9509
spec 9494 5 9510
spec 9483 5 9511
imp 132 89
imp 1526 89
imp 9514 1310
spec 221 17 3233
spec 9515 5 9516
mp 9513 9517 3233
mp 1001 9512 9518
spec 107 5 3233
mp 9473 9519 9520
mp 9438 9469 9521
= 69 127
= 556 1
imp 9524 9447
spec 125 69 3233
spec 9525 127 9526
mp 9523 9527 3233
mp 9434 9522 9528
mp 9404 9432 9529
mp 9044 9530 3233
intro 9531
gen 9532
mp 9046 9400 9533
mp 783 9534 9363
mp 89 3233 9535
intro 9536
all 9300
spec 9339 5 3233
mp 2607 9539 3233
= 9406 142
imp 9541 89
all 9542
imp 9543 89
= 9455 254
imp 9545 89
all 9546
imp 9547 89
imp 9223 1526
imp 9548 9549
spec 9429 17 9430
spec 9550 1 9551
= 9406 556
imp 9553 89
all 9554
imp 9555 89
= 9455 643
imp 9557 89
all 9558
imp 9559 89
imp 9447 9463
imp 9560 9561
* 254 254
+ 9563 1
= 9564 17
imp 9565 89
all 9566
imp 9567 89
= 9564 5
imp 9569 89
all 9570
imp 9571 89
imp 123 9572
imp 9568 9573
all 9574
spec 140 253 3233
spec 9575 69 9576
spec 9562 127 9577
= 128 127
imp 9579 89
all 9580
imp 9581 89
= 143 142
imp 9583 89
all 9584
imp 9585 89
= 9455 357
imp 9587 89
all 9588
imp 9589 89
imp 1526 9590
imp 9586 9591
= 9495 254
imp 9593 89
all 9594
imp 9595 89
= 9500 255
imp 9597 89
all 9598
imp 9599 89
imp 123 9600
imp 9596 9601
all 9602
+ 412 1
= 9604 127
imp 9605 89
all 9606
imp 9607 89
* 412 17
+ 9609 1
= 9610 163
imp 9611 89
all 9612
imp 9613 89
imp 123 9614
imp 9608 9615
all 9616
all 9617
spec 172 17 3233
spec 9618 17 9619
spec 9603 17 9620
spec 9592 5 9621
spec 107 17 3233
mp 9582 9622 9623
mp 132 9624 3233
mp 9556 9578 9625
mp 9434 9626 9528
mp 9544 9552 9627
mp 9044 9628 3233
intro 9629
gen 9630
mp 9538 9540 9631
mp 2883 9632 3233
mp 89 3233 9633
intro 9634
mp 215 9537 9635
intro 9636
dne 9637
mp 89 3233 9638
intro 9639
gen 9640
mp 665 3233 9641
intro 9642
dne 9643
intro 9644
mp 2668 3233 7597
intro 9646
dne 9647
mp 759 9645 9648
intro 9649
mp 2668 3233 9266
intro 9651
dne 9652
mp 1158 9650 9653
intro 9654
mp 2669 3233 3233
intro 9656
intro 9657
mp 2671 3233 9658
intro 9659
dne 9660
mp 2669 9655 9661
intro 9662
mp 666 3233 3233
intro 9664
intro 9665
mp 2671 3233 9666
intro 9667
dne 9668
mp 666 9663 9669
intro 9670
mp 2672 9671 3233
mp 89 3233 9672
intro 9673
gen 9674
mp 2674 9335 9675
intro 9676
dne 9677
intro 9678
dne 9679
intro 9680
mp 2704 3233 3233
intro 9682
intro 9683
mp 2706 3233 9684
intro 9685
dne 9686
mp 2704 9681 9687
intro 9688
mp 2706 3233 9266
intro 9690
dne 9691
mp 1158 9689 9692
intro 9693
mp 2707 9694 3233
intro 9695
mp 2709 9332 9696
intro 9697
gen 9698
mp 2713 9263 9699
intro 9700
spec 2544 1 3233
spec 2543 5 9702
= 904 127
imp 9704 89
all 9705
imp 9706 89
spec 196 17 3233
+ 2548 1
= 9709 127
imp 9710 89
all 9711
imp 9712 89
= 883 9123
imp 9714 89
all 9715
imp 9716 89
+ 9123 1
= 9718 5
imp 9719 89
all 9720
imp 9721 89
imp 9722 7574
imp 9717 9723
* 208 208
spec 9208 9725 9209
spec 9724 17 9726
mp 2691 3233 3233
intro 9728
intro 9729
mp 2693 3233 9730
intro 9731
dne 9732
mp 2691 9727 9733
= 9709 253
imp 9735 89
all 9736
imp 9737 89
= 9718 9405
imp 9739 89
all 9740
imp 9741 89
imp 9451 9722
imp 9742 9743
= 9087 17
imp 9745 89
all 9746
imp 9747 89
= 9087 5
imp 9749 89
all 9750
imp 9751 89
imp 123 9752
imp 9748 9753
all 9754
spec 140 9725 3233
spec 9755 1291 9756
spec 9744 17 9757
= 9718 163
imp 9759 89
all 9760
imp 9761 89
imp 201 9762
imp 1628 9763
* 689 17
+ 9765 1
= 9766 357
imp 9767 89
all 9768
imp 9769 89
imp 123 9770
imp 7734 9771
all 9772
* 882 17
+ 9774 1
= 9775 163
imp 9776 89
all 9777
imp 9778 89
imp 123 9779
imp 2616 9780
all 9781
all 9782
spec 172 208 3233
spec 9783 5 9784
spec 9773 208 9785
spec 9764 5 9786
mp 759 9787 3233
mp 759 9788 3233
mp 9738 9758 9789
mp 2683 9790 3233
mp 9713 9734 9791
mp 9707 9708 9792
intro 9793
mp 2667 9703 9794
intro 9795
intro 9796
gen 9797
gen 9798
gen 9799
mp 2699 9701 9800
intro 9801
spec 2654 1 3233
mp 1158 9803 3233
mp 2598 9804 3233
imp 711 89
imp 1158 9806
imp 9807 89
imp 9808 89
imp 783 9809
imp 9810 89
imp 9811 89
all 9812
imp 9813 89
spec 9812 1 3233
spec 2664 5 9347
mp 666 9816 3233
= 0 5
spec 5048 5 5049
spec 9367 5 9368
mp 2029 9820 9370
mp 2607 9821 3233
mp 755 9819 9822
subst 750 5 0 3233 5221
mp 9818 9823 9824
intro 9825
mp 2662 9817 9826
mp 206 9827 8878
intro 9828
mp 5047 8877 9829
mp 681 9346 9830
mp 269 3233 9396
intro 9832
mp 9342 9831 9833
mp 1158 3233 9834
spec 225 1 3233
spec 224 5 9836
spec 1970 1 3233
spec 1969 5 9838
mp 666 9839 3233
mp 2662 9840 9826
mp 219 9837 9841
mp 2643 9842 3233
mp 759 9835 9843
intro 9844
mp 2669 9664 9845
intro 9846
mp 2672 9815 9847
intro 9848
intro 9849
mp 2643 3233 3233
intro 9851
intro 9852
mp 2645 3233 9853
intro 9854
dne 9855
mp 2643 9850 9856
intro 9857
mp 1140 3233 3233
intro 9859
intro 9860
mp 2645 3233 9861
intro 9862
dne 9863
mp 1140 9858 9864
intro 9865
mp 2646 3233 3233
intro 9867
intro 9868
mp 2648 3233 9869
intro 9870
dne 9871
mp 2646 9866 9872
intro 9873
mp 2648 3233 9666
intro 9875
dne 9876
mp 666 9874 9877
intro 9878
mp 2649 9879 3233
mp 9814 3233 9880
intro 9881
gen 9882
mp 2651 9805 9883
intro 9884
dne 9885
intro 9886
intro 9887
gen 9888
mp 2678 9802 9889
intro 9890
spec 2660 1 3233
subst 666 5 0 3233 3233
mp 2659 9892 9893
mp 206 3233 9894
intro 9895
intro 9896
intro 9897
gen 9898
gen 9899
mp 2666 9891 9900
intro 9901
= 1 2786
refl 48
law 9904
subst 9903 48 5 3233 9905
subst 924 48 0 8709 9906
mp 428 3233 9907
intro 9908
gen 9909
mp 2658 3233 9910
intro 9911
dne 9912
intro 9913
gen 9914
mp 2661 9902 9915
intro 9916
imp 750 89
imp 9918 89
imp 1140 9919
imp 9920 89
imp 9921 89
imp 783 9922
imp 9923 89
imp 9924 89
all 9925
imp 9926 89
spec 9925 1 3233
mp 2643 9859 3233
intro 9929
mp 2646 9664 9930
intro 9931
mp 2649 9928 9932
intro 9933
mp 9927 3233 9934
intro 9935
dne 9936
intro 9937
intro 9938
gen 9939
mp 1162 9264 9940
intro 9941
mp 1165 3233 9942
intro 9943
dne 9944
intro 9945
intro 9946
gen 9947
mp 2655 9917 9948
intro 9949
imp 2694 711
imp 1139 9951
spec 2638 5 3233
spec 9952 1 9953
mp 2607 9954 3233
mp 2573 9955 3233
intro 9956
gen 9957
intro 9958
gen 9959
mp 2642 9950 9960
intro 9961
imp 1260 711
spec 880 5 3233
spec 9963 1 9964
= 184 17
imp 9966 89
all 9967
imp 9968 89
spec 196 5 3233
= 2679 17
imp 9971 89
all 9972
imp 9973 89
= 184 253
imp 9975 89
all 9976
imp 9977 89
= 904 9405
imp 9979 89
all 9980
imp 9981 89
imp 9451 9073
imp 9982 9983
spec 9289 1291 9290
spec 9984 5 9985
spec 2634 5 3233
mp 2607 9987 3233
mp 9978 9986 9988
= 2679 1291
imp 9990 89
all 9991
imp 9992 89
= 9406 253
imp 9994 89
all 9995
imp 9996 89
imp 9139 9451
imp 9997 9998
spec 9466 9155 9467
spec 9999 5 10000
= 9406 69
imp 10002 89
all 10003
imp 10004 89
imp 136 10005
imp 132 10006
spec 9508 1 9509
spec 170 5 10008
spec 10007 1 10009
mp 123 10010 3233
mp 123 10011 3233
mp 9993 10001 10012
mp 2566 3233 3233
intro 10014
intro 10015
mp 2572 3233 10016
intro 10017
dne 10018
mp 2566 10013 10019
mp 9974 9989 10020
mp 9969 9970 10021
intro 10022
mp 215 9965 10023
intro 10024
intro 10025
gen 10026
gen 10027
mp 2639 9962 10028
intro 10029
+ 1169 1
= 10031 1291
imp 10032 89
all 10033
imp 10034 89
= 7 1169
imp 10036 89
all 10037
imp 10038 89
s 6769
= 184 10040
imp 10041 89
all 10042
imp 10043 89
+ 10040 1
= 10045 5
imp 10046 89
all 10047
imp 10048 89
imp 10049 201
imp 10044 10050
imp 123 9073
imp 7450 10052
all 10053
s 55
spec 140 208 3233
spec 10054 10055 10056
spec 10051 9155 10057
= 208 10055
= 6 1
imp 10060 201
spec 125 208 3233
spec 10061 10055 10062
= 1 1169
= 1169 1
spec 15 1 3233
spec 14 51 10066
+ 5 51
= 1 10068
= 10068 1
s 8007
+ 5 0
s 10072
= 10073 208
add0 1
law 10075
refl 10071
law 10077
subst 10074 8007 1 10076 10078
addS 1 0
law 10080
subst 10070 10071 208 10079 10081
refl 9003
law 10083
subst 10069 9003 208 10082 10084
= 1169 208
refl 10055
law 10087
subst 10086 55 1 8798 10088
subst 10065 208 9003 10085 10089
subst 10065 9003 677 10067 10090
subst 10064 10055 677 10091 10088
subst 10060 9003 677 10067 10085
subst 10060 677 10055 10092 10093
mp 10059 10063 10094
mp 10039 10058 10095
= 10045 253
imp 10097 89
all 10098
imp 10099 89
imp 9139 10049
imp 10100 10101
* 51 127
s 10103
+ 10104 1
= 10105 17
imp 10106 89
all 10107
imp 10108 89
= 10105 5
imp 10110 89
all 10111
imp 10112 89
imp 123 10113
imp 10109 10114
all 10115
spec 140 10055 3233
spec 10116 9155 10117
spec 10102 9155 10118
= 10045 69
imp 10120 89
all 10121
imp 10122 89
imp 123 10123
imp 755 10124
imp 2607 10125
= 10045 163
imp 10127 89
all 10128
imp 10129 89
imp 123 10130
imp 755 10131
imp 1139 10132
all 10133
all 10134
spec 2628 51 3233
spec 10135 1 10136
spec 10134 1 10137
spec 10126 1 10138
mp 1158 10139 3233
spec 9367 1 9368
mp 2029 10141 9370
mp 1158 10142 3233
mp 681 10140 10143
spec 107 1 3233
mp 107 10144 10145
mp 10035 10119 10146
= 9155 9155
= 1291 1
imp 10149 9139
spec 125 9155 3233
spec 10150 9155 10151
refl 9155
law 10153
mp 10148 10152 10154
mp 2558 10147 10155
mp 10035 10096 10156
intro 10157
gen 10158
mp 2635 10030 10159
intro 10160
= 2618 9774
imp 10162 89
all 10163
imp 10164 89
s 586
+ 10166 1
* 884 127
= 10167 10168
imp 10169 89
all 10170
imp 10171 89
+ 10168 1
= 10173 5
imp 10174 89
all 10175
imp 10176 89
= 10167 5
imp 10178 89
all 10179
imp 10180 89
imp 10177 10181
imp 10172 10182
* 412 142
s 10184
+ 10185 1
= 10186 17
imp 10187 89
all 10188
imp 10189 89
= 10186 5
imp 10191 89
all 10192
imp 10193 89
imp 123 10194
imp 10190 10195
all 10196
* 689 5
s 163
spec 140 10199 3233
spec 10197 10198 10200
spec 10183 70 10201
+ 161 51
+ 10203 1
= 10204 9774
imp 10205 89
all 10206
imp 10207 89
= 2618 10203
imp 10209 89
all 10210
imp 10211 89
+ 586 51
= 10167 10213
imp 10214 89
all 10215
imp 10216 89
+ 10213 1
= 10218 5
imp 10219 89
all 10220
imp 10221 89
imp 10222 10181
imp 10217 10223
+ 163 51
spec 10197 10225 10200
spec 10224 10198 10226
= 10199 10225
= 2617 1
imp 10229 10181
spec 125 10199 3233
spec 10230 10225 10231
* 5 127
+ 51 10233
= 1 10203
= 10203 1
+ 10233 51
+ 570 1
+ 1 570
= 10238 10239
spec 15 10233 3233
spec 10240 51 10241
= 10203 9003
* 1 142
= 359 10244
spec 66 127 3233
spec 10245 5 10246
refl 10225
law 10248
subst 10243 163 10233 10247 10249
subst 10236 10237 10234 10242 10250
subst 10235 10225 10234 10251 10249
s 10233
+ 570 51
= 1 10254
= 10254 1
+ 10233 0
s 10257
+ 570 0
s 10259
= 10260 208
add0 10233
law 10262
refl 10258
law 10264
subst 10261 10257 10233 10263 10265
addS 10233 0
law 10267
subst 10256 10258 10253 10266 10268
refl 10237
law 10270
subst 10255 10237 10253 10269 10271
= 2617 208
refl 10199
law 10274
subst 10273 163 10233 10247 10275
subst 10229 10253 10237 10272 10276
subst 10229 10237 10234 10242 10277
subst 10229 10234 10225 10252 10278
mp 10228 10232 10279
mp 10212 10227 10280
+ 161 17
+ 10282 1
= 10283 9774
imp 10284 89
all 10285
imp 10286 89
= 10204 10282
imp 10288 89
all 10289
imp 10290 89
+ 586 127
= 10218 10292
imp 10293 89
all 10294
imp 10295 89
+ 10292 1
= 10297 5
imp 10298 89
all 10299
imp 10300 89
imp 10301 10222
imp 10296 10302
+ 10184 51
+ 10304 1
= 10305 17
imp 10306 89
all 10307
imp 10308 89
= 10305 5
imp 10310 89
all 10311
imp 10312 89
imp 123 10313
imp 10309 10314
all 10315
+ 163 5
spec 140 10225 3233
spec 10316 10317 10318
spec 10303 10198 10319
= 162 161
imp 10321 89
all 10322
imp 10323 89
+ 586 1
= 10325 586
imp 10326 89
all 10327
imp 10328 89
+ 586 5
= 10218 10330
imp 10331 89
all 10332
imp 10333 89
imp 681 10334
imp 10329 10335
+ 10184 1
= 10337 10184
imp 10338 89
all 10339
imp 10340 89
+ 10184 17
+ 10342 1
+ 10184 5
= 10343 10344
imp 10345 89
all 10346
imp 10347 89
imp 123 10348
imp 10341 10349
all 10350
+ 627 1
= 10352 127
imp 10353 89
all 10354
imp 10355 89
+ 627 17
+ 10357 1
= 10358 150
imp 10359 89
all 10360
imp 10361 89
imp 123 10362
imp 10356 10363
all 10364
all 10365
spec 159 163 3233
spec 10366 163 10367
spec 10351 51 10368
spec 10336 5 10369
spec 107 163 3233
mp 10324 10370 10371
mp 755 10372 3233
mp 10291 10320 10373
= 10317 10198
= 10282 1
imp 10376 10301
spec 125 10317 3233
spec 10377 10198 10378
+ 5 10233
= 1 9774
= 9774 1
+ 51 127
* 10383 5
+ 51 142
* 10385 17
= 10386 1
+ 1168 163
+ 6769 161
= 10389 1
+ 5 163
+ 17 161
= 10392 25
refl 10391
law 10394
subst 10393 163 10233 10247 10395
+ 1 161
= 10389 10397
spec 56 5 3233
refl 10388
law 10400
subst 10398 1168 5 10399 10401
subst 10390 10391 10380 10396 10402
* 10385 1
+ 55 359
= 10404 10405
spec 8812 127 8813
spec 10406 5 10407
subst 10387 10388 10380 10403 10408
= 9774 9354
= 882 1
+ 127 51
+ 1 142
= 143 10413
spec 15 127 3233
spec 10414 51 10415
+ 142 51
= 1 10417
= 10417 1
s 8716
+ 142 0
s 10421
= 10422 208
refl 10420
law 10424
subst 10423 8716 127 8718 10425
addS 127 0
law 10427
subst 10419 10420 689 10426 10428
refl 10412
law 10430
subst 10418 10412 689 10429 10431
subst 10411 10412 10383 10416 10432
refl 10198
law 10434
subst 10410 689 10383 10433 10435
subst 10382 10384 10380 10409 10436
subst 10381 10198 10380 10437 10435
+ 10233 5
spec 10240 5 10241
= 10282 42
refl 10317
law 10442
subst 10441 163 10233 10247 10443
subst 10376 10439 10380 10440 10444
subst 10376 10380 10198 10438 10445
mp 10375 10379 10446
mp 10287 10374 10447
mp 10208 10281 10448
mp 10165 10202 10449
= 8051 142
imp 10451 89
all 10452
imp 10453 89
= 10173 357
imp 10455 89
all 10456
imp 10457 89
imp 136 10458
imp 10454 10459
= 8072 254
imp 10461 89
all 10462
imp 10463 89
= 9187 255
imp 10465 89
all 10466
imp 10467 89
imp 123 10468
imp 10464 10469
all 10470
s 431
+ 10472 1
= 10473 127
imp 10474 89
all 10475
imp 10476 89
* 10472 17
+ 10478 1
= 10479 163
imp 10480 89
all 10481
imp 10482 89
imp 123 10483
imp 10477 10484
all 10485
all 10486
spec 172 689 3233
spec 10487 17 10488
spec 10471 5 10489
spec 10460 1 10490
mp 2616 10491 3233
mp 123 10492 3233
mp 9779 10450 10493
intro 10494
intro 10495
intro 10496
gen 10497
gen 10498
gen 10499
gen 10500
mp 2629 10161 10501
intro 10502
imp 2438 89
imp 925 2598
imp 10504 10505
imp 299 10506
spec 2602 5 3233
spec 10507 1 10508
mp 322 10509 3233
= 51 5
imp 1158 9342
spec 204 51 3233
spec 10512 5 10513
mp 2607 10514 3233
subst 750 5 51 3233 5221
mp 10511 10515 10516
intro 10517
mp 2597 10510 10518
spec 9382 1 9383
mp 201 10520 3233
mp 202 10519 10521
intro 10522
intro 10523
intro 10524
gen 10525
gen 10526
mp 2612 10503 10527
intro 10528
mp 1162 3233 3233
intro 10530
intro 10531
mp 1164 3233 10532
intro 10533
dne 10534
spec 1161 5 10535
mp 322 10536 3233
mp 2597 10537 3233
mp 119 3233 10538
intro 10539
intro 10540
intro 10541
intro 10542
gen 10543
gen 10544
mp 2603 10529 10545
intro 10546
= 2554 183
imp 10548 89
all 10549
imp 10550 89
+ 1205 1
= 10552 2548
imp 10553 89
all 10554
imp 10555 89
imp 10556 89
imp 10551 10557
imp 10558 89
imp 10559 89
all 10560
imp 10561 89
imp 2595 10562
all 10563
= 2554 0
imp 10565 89
all 10566
imp 10567 89
= 677 2548
imp 10569 89
all 10570
imp 10571 89
imp 10572 89
imp 10568 10573
imp 10574 89
imp 10575 89
all 10576
imp 10577 89
ind 2595
spec 10576 0 3233
mp 2541 10580 3233
intro 10581
mp 10578 10579 10582
= 2554 882
imp 10584 89
all 10585
imp 10586 89
+ 1688 1
= 10588 2548
imp 10589 89
all 10590
imp 10591 89
imp 10592 89
imp 10587 10593
imp 10594 89
imp 10595 89
all 10596
imp 10597 89
imp 2694 10598
spec 2591 5 3233
spec 10599 1 10600
mp 2573 10601 3233
mp 2589 3233 10602
intro 10603
gen 10604
mp 2594 3233 10605
intro 10606
dne 10607
intro 10608
gen 10609
mp 10564 10583 10610
mp 2596 10547 10611
intro 10612
= 9709 183
imp 10614 89
all 10615
imp 10616 89
s 6
* 10618 10618
= 10552 10619
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
imp 10617 10624
imp 10625 89
spec 2587 208 3233
* 1205 1205
= 7 10628
imp 10629 89
all 10630
imp 10631 89
imp 10632 89
imp 9722 10633
imp 10634 89
= 8 9123
imp 10636 89
all 10637
imp 10638 89
= 2548 1
imp 10639 10640
imp 9722 10641
spec 229 9725 3233
spec 10642 6 10643
= 2579 5
imp 10645 89
all 10646
imp 10647 89
imp 10648 89
= 8 689
imp 10650 89
all 10651
imp 10652 89
imp 10649 10653
spec 2544 6 3233
spec 10654 9725 10655
mp 10557 10656 3233
mp 10617 10644 10657
mp 2570 3233 3233
intro 10659
intro 10660
mp 2572 3233 10661
intro 10662
dne 10663
mp 2570 10658 10664
spec 2561 208 3233
subst 10635 9725 6 10665 10666
mp 10626 10627 10667
intro 10668
mp 2589 3233 10669
intro 10670
spec 2587 1 3233
= 25 183
imp 10673 89
all 10674
imp 10675 89
imp 136 9139
imp 2683 10677
= 9406 17
imp 10679 89
all 10680
imp 10681 89
imp 123 9451
imp 10682 10683
all 10684
spec 140 9155 3233
spec 10685 5 10686
spec 10678 6 10687
mp 2566 10688 10019
spec 117 5 3233
mp 10676 10689 10690
mp 10551 3233 10691
mp 10556 10692 3233
intro 10693
mp 10559 10672 10694
intro 10695
mp 2589 3233 10696
intro 10697
mp 10557 10671 10698
intro 10699
dne 10700
intro 10701
gen 10702
gen 10703
mp 2592 10613 10704
intro 10705
spec 107 9155 3233
mp 2558 3233 10707
spec 2552 1 3233
mp 2552 10708 10709
intro 10710
gen 10711
mp 2562 10706 10712
intro 10713
s 9155
+ 10715 2761
= 10716 9725
spec 2550 2761 3233
+ 5 5
+ 2546 10719
= 10720 1
+ 1 9155
+ 1 10722
+ 51 10723
= 1 2548
* 677 677
* 6848 6848
= 10727 1
+ 677 10722
spec 6852 1 6853
spec 6851 10722 10730
* 1 677
+ 8954 10732
* 51 6848
* 5 6848
+ 10734 10735
= 10736 1
+ 677 10732
+ 6848 10735
= 10739 6849
= 10735 1
+ 52 9155
* 5 51
+ 10743 1291
+ 1 1291
= 10744 10745
spec 53 1 3233
refl 10742
law 10748
subst 10746 52 1 10747 10749
* 5 677
+ 10743 59
= 10751 10752
spec 74 1 3233
spec 73 51 10754
spec 10753 1 10755
subst 10741 10742 10722 10750 10756
refl 10738
law 10758
subst 10740 10732 10722 10757 10759
+ 1 10735
= 10736 10761
= 10734 1
+ 2534 1168
= 10764 1
+ 51 55
+ 51 1168
= 10767 677
refl 10766
law 10769
subst 10768 55 1 8798 10770
= 10764 8802
refl 8955
law 10773
subst 10772 2534 51 6888 10774
subst 10765 10766 677 10771 10775
spec 8956 1 8962
subst 10763 8955 677 10776 10777
refl 10733
law 10779
subst 10762 8954 677 10778 10780
subst 10737 10738 10729 10760 10781
spec 8812 1 8813
spec 8811 677 10783
subst 10728 10733 10729 10782 10784
subst 10728 10729 10724 10731 10785
* 677 208
* 6848 6
= 10788 8809
refl 10787
law 10790
subst 10789 208 677 10093 10791
* 1 6
= 2548 10793
refl 9725
law 10795
subst 10794 208 677 10093 10796
subst 10640 10787 10726 10792 10797
subst 10640 10726 10724 10786 10798
subst 10725 9725 10724 10799 10796
+ 51 9155
+ 10801 2761
+ 51 1291
+ 10803 10719
= 10804 1
+ 9155 2761
+ 51 10806
+ 1291 10719
+ 51 10808
= 10809 677
= 10808 1
+ 9155 1
+ 1 10812
+ 1291 5
+ 5 10814
= 10815 8
= 2554 10745
spec 15 9155 3233
spec 10817 1 10818
refl 10813
law 10820
subst 10816 10812 10722 10819 10821
+ 1291 8
+ 5 2554
= 10823 10824
+ 253 8
+ 5 2679
= 10826 10827
all 10828
spec 34 9155 3233
spec 10829 1 10830
spec 10825 1 10831
subst 10811 10813 10723 10822 10832
refl 10807
law 10834
subst 10810 10806 10723 10833 10835
+ 10803 1
+ 51 2554
= 10837 10838
spec 6852 9155 6853
spec 10839 2761 10840
subst 10805 10807 10724 10836 10841
+ 1 10719
= 10720 10843
= 2546 1
+ 9155 51
spec 10817 51 10818
+ 1291 51
= 1 10848
= 10848 1
+ 9155 0
s 10851
+ 1291 0
s 10853
= 10854 208
add0 9155
law 10856
refl 10852
law 10858
subst 10855 10851 9155 10857 10859
addS 9155 0
law 10861
subst 10850 10852 10715 10860 10862
refl 10846
law 10864
subst 10849 10846 10715 10863 10865
subst 10845 10846 10801 10847 10866
refl 10716
law 10868
subst 10844 10715 10801 10867 10869
subst 10721 10802 10724 10842 10870
subst 10721 10724 9725 10800 10871
mp 10717 10718 10872
intro 10873
gen 10874
mp 2553 10714 10875
intro 10876
imp 219 89
spec 880 1 3233
spec 879 5 10879
mp 10878 10880 3233
mp 201 3233 10881
intro 10882
dne 10883
intro 10884
gen 10885
gen 10886
mp 2545 10877 10887
intro 10888
+ 2528 0
= 10890 0
spec 2531 0 3233
= 10890 1
= 10890 8007
mul0 0
law 10895
refl 10890
law 10897
subst 10894 2528 0 10896 10898
subst 10893 6997 0 6999 10899
mp 10891 10892 10900
intro 10901
mp 2533 3233 10902
= 5056 2534
spec 2536 0 3233
= 5056 1
subst 10906 51 2534 7155 5060
mp 10904 10905 10907
intro 10908
mp 2538 10903 10909
intro 10910
mp 2541 10889 10911
intro 10912
mp 2500 3233 3233
intro 10914
intro 10915
mp 2502 3233 10916
intro 10917
dne 10918
mp 2482 10919 3233
mp 2494 3233 3233
intro 10921
intro 10922
mp 2498 10920 10923
intro 10924
dne 10925
mp 2493 10926 3233
subst 1159 1 51 10927 5091
= 6822 6744
imp 10929 89
all 10930
imp 10931 89
imp 10932 89
all 10933
imp 10934 89
mp 2445 3233 3233
intro 10936
intro 10937
mp 2447 3233 10938
intro 10939
dne 10940
mp 2423 10941 3233
mp 2441 3233 3233
intro 10943
intro 10944
mp 2443 10942 10945
intro 10946
dne 10947
mp 2440 10948 3233
subst 727 17 272 10949 6767
+ 2034 2507
= 6822 10951
imp 10952 89
all 10953
imp 10954 89
imp 10955 89
all 10956
imp 10957 89
mp 2472 3233 3233
intro 10959
intro 10960
mp 2474 3233 10961
intro 10962
dne 10963
mp 2454 10964 3233
mp 2468 3233 3233
intro 10966
intro 10967
mp 2470 10965 10968
intro 10969
dne 10970
mp 2467 10971 3233
subst 750 5 272 10972 5221
* 2504 51
+ 51 10974
+ 8894 2507
= 10975 10976
imp 10977 89
all 10978
imp 10979 89
= 6822 10976
imp 10981 89
all 10982
imp 10983 89
imp 10984 89
spec 10985 51 3233
+ 8894 6816
= 10975 10987
spec 10978 0 3233
= 10975 1
= 1 10987
= 10987 1
+ 8928 0
add0 8928
law 10994
+ 8928 6816
+ 8928 1
= 10996 10997
refl 10996
law 10999
subst 10998 6816 0 6882 11000
= 10987 6886
refl 10987
law 11003
subst 11002 8894 8928 8988 11004
subst 10992 10996 10993 11001 11005
subst 10992 10993 8928 10995 11006
subst 10991 10987 8928 11007 11004
= 10975 677
= 10974 1
* 6837 51
= 11011 1
* 5051 51
+ 2534 11013
= 11014 1
+ 51 11013
= 11016 677
= 11013 1
spec 8808 51 8814
subst 11018 8941 5051 8953 11019
refl 11016
law 11021
subst 11017 11013 5051 11020 11022
+ 1 11013
= 11014 11024
refl 11014
law 11026
subst 11025 2534 51 6888 11027
subst 11015 11016 6837 11023 11028
* 6837 1
+ 55 8789
= 11030 11031
spec 8812 5051 8813
spec 11032 51 11033
subst 11012 11014 6837 11029 11034
= 10974 52
refl 10974
law 11037
subst 11036 2504 6837 6878 11038
subst 11010 11011 6837 11035 11039
refl 10975
law 11041
subst 11009 10974 6837 11040 11042
subst 10990 8928 10987 11008 11043
mp 10988 10989 11044
intro 11045
mp 10980 10986 11046
intro 11047
subst 10958 272 5 10973 11048
subst 10935 272 17 10950 11049
subst 3378 51 1 10928 11050
intro 11051
imp 2437 2465
imp 2465 2437
imp 11054 89
imp 11053 11055
imp 11056 89
imp 2493 11057
imp 11057 2493
imp 11059 89
imp 11058 11060
= 434 5
imp 11062 89
all 11063
imp 11064 89
imp 11065 89
+ 8124 608
= 2304 11067
imp 11068 89
all 11069
imp 11070 89
imp 11071 89
all 11072
imp 11073 89
imp 11074 89
all 11075
imp 11076 89
= 2304 8386
imp 11078 89
all 11079
imp 11080 89
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
all 11085
imp 11086 89
imp 2327 11087
imp 11087 2327
imp 11089 89
imp 11088 11090
imp 11091 89
imp 11077 11092
imp 11092 11077
imp 11094 89
imp 11093 11095
imp 11096 89
imp 11066 11097
imp 2205 11098
imp 2200 11099
imp 2198 11100
imp 2183 11101
= 2426 17
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
= 2426 5
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
+ 643 4898
= 4897 11113
imp 11114 89
all 11115
imp 11116 89
imp 11117 89
all 11118
imp 11119 89
imp 11120 89
all 11121
imp 11122 89
= 4897 4953
imp 11124 89
all 11125
imp 11126 89
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
all 11131
imp 11132 89
+ 127 4898
= 4897 11134
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
all 11139
imp 11140 89
imp 11141 89
all 11142
imp 11143 89
imp 11133 11144
imp 11144 11133
imp 11146 89
imp 11145 11147
imp 11148 89
imp 11123 11149
imp 11149 11123
imp 11151 89
imp 11150 11152
imp 11153 89
imp 11112 11154
imp 11107 11155
imp 6027 11156
imp 6025 11157
imp 2183 11158
all 11159
spec 2389 254 3233
spec 11160 142 11161
spec 11102 127 11162
mp 2183 11163 3233
mp 2415 11164 3233
mp 2417 11165 3233
mp 2423 11166 3233
mp 2454 11167 3233
mp 11059 3233 3233
intro 11169
intro 11170
mp 11061 11168 11171
intro 11172
dne 11173
mp 2437 3233 3233
intro 11175
dne 11176
intro 11177
mp 11053 3233 11178
mp 2465 3233 3233
intro 11180
dne 11181
intro 11182
mp 11054 11179 11183
intro 11184
mp 11057 11174 11185
mp 2493 11052 11186
mp 2515 3233 11187
intro 11188
mp 2496 3233 3233
intro 11190
intro 11191
mp 2498 10920 11192
intro 11193
dne 11194
mp 2495 11195 3233
subst 1159 1 272 11196 5091
+ 272 2505
= 11198 6744
imp 11199 89
all 11200
imp 11201 89
imp 11202 89
all 11203
imp 11204 89
= 11198 10951
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
all 11210
imp 11211 89
mp 2466 3233 3233
intro 11213
intro 11214
mp 2470 10965 11215
intro 11216
dne 11217
mp 2465 11218 3233
subst 750 5 51 11219 5221
+ 272 6816
* 272 51
+ 11222 2507
= 11221 11223
imp 11224 89
all 11225
imp 11226 89
= 11198 11223
imp 11228 89
all 11229
imp 11230 89
imp 11231 89
spec 11232 0 3233
+ 11222 6816
= 11221 11234
spec 11225 0 3233
= 11221 1
= 1 11234
= 11234 1
+ 5051 6816
= 11240 6845
refl 11240
law 11242
subst 11241 6816 0 6882 11243
= 11234 6886
= 11222 1
= 11222 52
refl 11222
law 11248
subst 11247 272 5051 5069 11249
subst 11246 11013 5051 11020 11250
refl 11234
law 11252
subst 11245 11222 5051 11251 11253
subst 11239 11240 6859 11244 11254
subst 11239 6859 5051 6863 11255
subst 11238 11234 5051 11256 11253
= 11221 6886
refl 11221
law 11259
subst 11258 272 5051 5069 11260
subst 11237 11240 6859 11244 11261
subst 11237 6859 5051 6863 11262
subst 11237 5051 11234 11257 11263
mp 11235 11236 11264
intro 11265
mp 11227 11233 11266
intro 11267
subst 11212 51 5 11220 11268
subst 11205 272 17 10950 11269
subst 3378 272 1 11197 11270
intro 11271
mp 11054 3233 3233
intro 11273
intro 11274
mp 11056 3233 11275
intro 11276
dne 11277
mp 2465 11278 3233
mp 2437 3233 11279
intro 11280
mp 11058 3233 3233
intro 11282
intro 11283
mp 11061 11168 11284
intro 11285
dne 11286
mp 2493 11287 3233
mp 11057 11281 11288
intro 11289
mp 2495 11272 11290
mp 2515 3233 11291
intro 11292
mp 2467 11189 11293
intro 11294
dne 11295
mp 2515 3233 11296
intro 11297
mp 2439 3233 3233
intro 11299
intro 11300
mp 2443 10942 11301
intro 11302
dne 11303
mp 2437 11304 3233
subst 727 17 51 11305 6767
= 11198 6770
imp 11307 89
all 11308
imp 11309 89
imp 11310 89
all 11311
imp 11312 89
* 51 272
+ 11314 2507
= 11221 11315
imp 11316 89
all 11317
imp 11318 89
= 11198 11315
imp 11320 89
all 11321
imp 11322 89
imp 11323 89
spec 11324 0 3233
+ 11314 6816
= 11221 11326
spec 11317 0 3233
= 1 11326
= 11326 1
= 11326 6886
= 11314 1
= 11314 55
refl 11314
law 11334
subst 11333 272 5051 5069 11335
subst 11332 8935 5051 8964 11336
refl 11326
law 11338
subst 11331 11314 5051 11337 11339
subst 11330 11240 6859 11244 11340
subst 11330 6859 5051 6863 11341
subst 11329 11326 5051 11342 11339
subst 11237 5051 11326 11343 11263
mp 11327 11328 11344
intro 11345
mp 11319 11325 11346
intro 11347
subst 11313 272 5 10973 11348
subst 11205 51 17 11306 11349
subst 3378 272 1 11197 11350
intro 11351
mp 11053 3233 3233
intro 11353
intro 11354
mp 11056 3233 11355
intro 11356
dne 11357
mp 2437 11358 3233
mp 2465 3233 11359
intro 11360
mp 11057 11361 11288
intro 11362
mp 2495 11352 11363
mp 2515 3233 11364
intro 11365
= 6822 6770
imp 11367 89
all 11368
imp 11369 89
imp 11370 89
all 11371
imp 11372 89
subst 11373 51 5 11220 6900
subst 10935 51 17 11306 11374
subst 3378 51 1 10928 11375
intro 11376
mp 11053 3233 7052
mp 11054 11378 7052
intro 11379
mp 11057 11174 11380
mp 2493 11377 11381
mp 2515 3233 11382
intro 11383
mp 2467 11366 11384
intro 11385
dne 11386
mp 2515 3233 11387
intro 11388
mp 2440 11298 11389
intro 11390
dne 11391
intro 11392
= 434 413
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
imp 11066 11398
imp 2205 11399
imp 2198 11400
= 2426 69
imp 11402 89
all 11403
imp 11404 89
imp 11405 89
imp 11112 11406
imp 11107 11407
imp 6025 11408
all 11409
spec 1153 254 3233
spec 11410 142 11411
spec 11401 127 11412
mp 2415 11413 3233
mp 2423 11414 3233
mp 2454 11415 3233
mp 2482 11393 11416
mp 2515 3233 11417
intro 11418
mp 2481 3233 3233
intro 11420
intro 11421
mp 2502 3233 11422
intro 11423
dne 11424
mp 2480 11425 3233
subst 1159 1 0 11426 5091
mp 2453 3233 3233
intro 11428
intro 11429
mp 2474 3233 11430
intro 11431
dne 11432
mp 2452 11433 3233
subst 750 5 0 11434 5221
subst 6965 0 5 11435 7018
subst 3378 0 1 11427 11436
intro 11437
imp 2423 2452
imp 2480 11439
imp 11439 2480
imp 11441 89
imp 11440 11442
imp 2205 11065
imp 11397 11444
imp 11444 11397
imp 11446 89
imp 11445 11447
imp 11448 89
imp 2198 11449
imp 11107 11111
imp 11405 11451
imp 11451 11405
imp 11453 89
imp 11452 11454
imp 11455 89
imp 6025 11456
all 11457
spec 2399 254 3233
spec 11458 142 11459
spec 11450 127 11460
mp 2415 11461 3233
mp 11441 3233 3233
intro 11463
intro 11464
mp 11443 11462 11465
intro 11466
dne 11467
mp 11439 11468 7052
mp 2480 11438 11469
mp 2515 3233 11470
intro 11471
mp 2454 11419 11472
intro 11473
dne 11474
mp 2515 3233 11475
intro 11476
mp 2422 3233 3233
intro 11478
intro 11479
mp 2447 3233 11480
intro 11481
dne 11482
mp 2421 11483 3233
subst 727 17 0 11484 6767
subst 7068 0 17 11485 7109
subst 3378 0 1 11427 11486
intro 11487
mp 2421 3233 3233
intro 11489
dne 11490
intro 11491
mp 11439 11468 11492
mp 2480 11488 11493
mp 2515 3233 11494
intro 11495
mp 2423 11477 11496
intro 11497
dne 11498
intro 11499
intro 11500
intro 11501
intro 11502
intro 11503
intro 11504
gen 11505
gen 11506
gen 11507
gen 11508
gen 11509
gen 11510
mp 2527 10913 11511
intro 11512
imp 1102 299
imp 299 1102
imp 11515 89
imp 11514 11516
imp 787 1107
all 11518
imp 823 269
imp 666 11520
all 11521
= 59 161
imp 11523 89
all 11524
imp 11525 89
imp 11526 666
imp 666 11526
imp 11528 89
imp 11527 11529
imp 11530 89
imp 11522 11531
all 11532
spec 1133 5 3233
spec 11533 1 11534
spec 1131 17 11535
mp 2100 3233 3233
intro 11537
intro 11538
mp 2102 3233 11539
intro 11540
dne 11541
spec 2099 1 11542
mp 787 11543 3233
mp 1140 11544 3233
subst 787 1 127 11545 3233
mp 813 3233 11546
intro 11547
dne 11548
intro 11549
intro 11550
gen 11551
mp 11519 11536 11552
mp 11514 3233 3233
intro 11554
intro 11555
mp 11517 11553 11556
intro 11557
dne 11558
mp 1102 11559 3233
intro 11560
intro 11561
mp 2392 3233 11562
= 359 17
imp 11564 89
all 11565
imp 11566 89
= 359 69
imp 11568 89
all 11569
imp 11570 89
imp 11567 11571
= 257 69
imp 11573 89
all 11574
imp 11575 89
imp 4788 11576
all 11577
spec 1105 17 3233
spec 11578 1 11579
spec 11572 5 11580
mp 252 3233 3233
mp 299 11581 11582
subst 7918 64 59 9360 11583
mp 1102 3233 11584
intro 11585
= 359 163
imp 11587 89
all 11588
imp 11589 89
imp 813 11590
spec 11578 5 11579
spec 11591 1 11592
mp 250 11593 3233
mp 1102 3233 11594
intro 11595
mp 252 11586 11596
intro 11597
dne 11598
intro 11599
mp 2393 11563 11600
intro 11601
intro 11602
gen 11603
gen 11604
gen 11605
mp 2400 11513 11606
intro 11607
imp 2024 206
+ 2939 1
= 11610 142
imp 11611 89
imp 2033 11612
imp 11613 89
imp 11614 89
all 11615
imp 11616 89
imp 2029 11617
imp 11618 89
imp 11609 11619
imp 11620 89
imp 11621 89
all 11622
= 712 254
imp 11624 89
imp 711 11625
imp 11626 89
imp 11627 89
all 11628
imp 11629 89
imp 755 11630
imp 11631 89
imp 869 11632
imp 11633 89
imp 11634 89
all 11635
imp 11636 89
spec 877 17 3233
spec 11637 272 11638
+ 2476 415
= 4758 11640
imp 11641 89
all 11642
imp 11643 89
imp 11644 89
all 11645
imp 11646 89
imp 11647 89
all 11648
imp 11649 89
= 4758 416
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
all 11658
imp 11659 89
imp 4769 11660
imp 11660 4769
imp 11662 89
imp 11661 11663
imp 11664 89
imp 11650 11665
imp 11665 11650
imp 11667 89
imp 11666 11668
imp 11669 89
= 142 208
imp 11671 89
all 11672
spec 682 127 3233
imp 681 681
imp 5101 11675
spec 7579 51 7580
spec 11676 127 11677
mp 5101 11678 7338
spec 9367 127 9368
mp 2029 11680 9370
spec 1166 127 3233
mp 2103 11682 3233
mp 2096 11681 11683
mp 967 11679 11684
mp 967 11674 11685
+ 5211 434
= 433 11687
imp 11688 89
all 11689
imp 11690 89
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
imp 445 474
imp 474 445
imp 11699 89
imp 11698 11700
imp 11701 89
imp 11697 11702
imp 11702 11697
imp 11704 89
imp 11703 11705
imp 11706 89
imp 1875 1833
imp 11708 89
imp 11709 89
imp 1182 11710
imp 11711 89
imp 11712 89
all 11713
imp 11714 89
imp 11715 89
all 11716
imp 11717 89
imp 11718 89
all 11719
imp 1573 2246
all 11721
all 11722
imp 11723 1665
imp 11724 89
imp 11725 89
imp 1182 11726
imp 11727 89
imp 11728 89
all 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
imp 11734 89
all 11735
imp 11736 89
spec 1723 127 3233
spec 11737 5 11738
imp 11061 89
imp 2303 89
all 11741
spec 11737 17 11738
imp 2024 2803
* 272 254
+ 11745 1
= 11746 603
imp 11747 89
imp 2033 11748
imp 11749 89
imp 11750 89
all 11751
imp 11752 89
imp 2029 11753
imp 11754 89
imp 11744 11755
imp 11756 89
= 431 689
= 184 604
imp 11759 89
all 11760
imp 11761 89
* 5 3051
s 11763
+ 11764 1
= 11765 1207
imp 11766 89
all 11767
imp 11768 89
+ 1212 11763
= 142 11770
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
imp 11769 11775
imp 11776 89
imp 1201 11777
imp 11762 11778
all 11779
all 11780
* 10472 5
s 11782
= 8051 11783
imp 11784 89
all 11785
imp 11786 89
* 1 11783
+ 11788 254
= 17 11789
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
imp 11787 11794
imp 11795 89
imp 11796 89
imp 11781 11797
imp 11798 89
imp 11799 89
imp 1182 11800
imp 11801 89
imp 11802 89
all 11803
imp 11804 89
imp 11805 89
all 11806
imp 11807 89
imp 11762 2246
all 11809
all 11810
= 904 11783
imp 11812 89
all 11813
imp 11814 89
+ 11788 127
= 17 11816
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
imp 11815 11821
imp 11822 89
imp 11823 89
imp 11811 11824
imp 11825 89
imp 11826 89
imp 1182 11827
imp 11828 89
imp 11829 89
all 11830
imp 11831 89
imp 11832 89
all 11833
imp 11834 89
imp 4909 6054
imp 6054 4909
imp 11837 89
imp 11836 11838
imp 11839 89
imp 6081 11840
imp 11840 6081
imp 11842 89
imp 11841 11843
imp 11844 89
imp 11835 11845
imp 11808 11846
imp 11758 11847
imp 11757 11848
imp 6043 11849
imp 4895 11850
imp 6027 11851
imp 6025 11852
imp 2183 11853
imp 2024 5265
* 272 412
+ 11856 1
= 11857 604
imp 11858 89
imp 2033 11859
imp 11860 89
imp 11861 89
all 11862
imp 11863 89
imp 2029 11864
imp 11865 89
imp 11855 11866
imp 11867 89
= 603 882
= 184 2230
imp 11870 89
all 11871
imp 11872 89
* 5 3056
s 11874
+ 11875 1
= 11876 1207
imp 11877 89
all 11878
imp 11879 89
+ 1212 11874
= 142 11881
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
imp 11880 11886
imp 11887 89
imp 1201 11888
imp 11873 11889
all 11890
all 11891
s 603
* 11893 5
s 11894
= 883 11895
imp 11896 89
all 11897
imp 11898 89
* 1 11895
+ 11900 142
= 17 11901
imp 11902 89
all 11903
imp 11904 89
imp 11905 89
imp 11899 11906
imp 11907 89
imp 11908 89
imp 11892 11909
imp 11910 89
imp 11911 89
imp 1182 11912
imp 11913 89
imp 11914 89
all 11915
imp 11916 89
imp 11917 89
all 11918
imp 11919 89
imp 11873 11778
all 11921
all 11922
= 904 11895
imp 11924 89
all 11925
imp 11926 89
+ 11900 127
= 17 11928
imp 11929 89
all 11930
imp 11931 89
imp 11932 89
imp 11927 11933
imp 11934 89
imp 11935 89
imp 11923 11936
imp 11937 89
imp 11938 89
imp 1182 11939
imp 11940 89
imp 11941 89
all 11942
imp 11943 89
imp 11944 89
all 11945
imp 11946 89
imp 6132 6159
imp 6159 6132
imp 11949 89
imp 11948 11950
imp 11951 89
imp 6186 11952
imp 11952 6186
imp 11954 89
imp 11953 11955
imp 11956 89
imp 11947 11957
imp 11920 11958
imp 11869 11959
imp 11868 11960
imp 6148 11961
imp 6121 11962
imp 6115 11963
imp 6113 11964
imp 2183 11965
all 11966
= 4898 603
imp 11968 89
all 11969
imp 11970 89
imp 11971 89
imp 2024 7848
* 272 431
+ 11974 1
= 11975 2230
imp 11976 89
imp 2033 11977
imp 11978 89
imp 11979 89
all 11980
imp 11981 89
imp 2029 11982
imp 11983 89
imp 11973 11984
imp 11985 89
= 604 183
= 184 3051
imp 11988 89
all 11989
imp 11990 89
* 5 3113
s 11992
+ 11993 1
= 11994 1207
imp 11995 89
all 11996
imp 11997 89
+ 1212 11992
= 142 11999
imp 12000 89
all 12001
imp 12002 89
imp 12003 89
imp 11998 12004
imp 12005 89
imp 1201 12006
imp 11991 12007
all 12008
all 12009
s 604
* 12011 5
s 12012
= 883 12013
imp 12014 89
all 12015
imp 12016 89
* 1 12013
+ 12018 142
= 17 12019
imp 12020 89
all 12021
imp 12022 89
imp 12023 89
imp 12017 12024
imp 12025 89
imp 12026 89
imp 12010 12027
imp 12028 89
imp 12029 89
imp 1182 12030
imp 12031 89
imp 12032 89
all 12033
imp 12034 89
imp 12035 89
all 12036
imp 12037 89
imp 11991 11889
all 12039
all 12040
= 904 12013
imp 12042 89
all 12043
imp 12044 89
+ 12018 127
= 17 12046
imp 12047 89
all 12048
imp 12049 89
imp 12050 89
imp 12045 12051
imp 12052 89
imp 12053 89
imp 12041 12054
imp 12055 89
imp 12056 89
imp 1182 12057
imp 12058 89
imp 12059 89
all 12060
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
+ 3273 3071
= 6228 12066
imp 12067 89
all 12068
imp 12069 89
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
+ 2230 3071
= 6228 12077
imp 12078 89
all 12079
imp 12080 89
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
all 12085
imp 12086 89
imp 6239 12087
imp 12087 6239
imp 12089 89
imp 12088 12090
imp 12091 89
imp 12076 12092
imp 12092 12076
imp 12094 89
imp 12093 12095
imp 12096 89
imp 12065 12097
imp 12038 12098
imp 11987 12099
imp 11986 12100
imp 11972 12101
imp 6227 12102
imp 6221 12103
imp 6219 12104
imp 2183 12105
all 12106
all 12107
= 3106 2230
imp 12109 89
all 12110
imp 12111 89
imp 12112 89
= 3106 604
imp 12114 89
all 12115
imp 12116 89
imp 12117 89
= 2213 3051
imp 12119 89
imp 2033 12120
imp 12121 89
imp 12122 89
all 12123
imp 12124 89
imp 2029 12125
imp 12126 89
imp 2211 12127
imp 12128 89
= 2230 183
* 5 3290
s 12131
+ 12132 1
= 12133 1207
imp 12134 89
all 12135
imp 12136 89
+ 1212 12131
= 142 12138
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
imp 12137 12143
imp 12144 89
imp 1201 12145
imp 2229 12146
all 12147
all 12148
imp 12149 2265
imp 12150 89
imp 12151 89
imp 1182 12152
imp 12153 89
imp 12154 89
all 12155
imp 12156 89
imp 12157 89
all 12158
imp 12159 89
imp 2229 12007
all 12161
all 12162
imp 12163 2292
imp 12164 89
imp 12165 89
imp 1182 12166
imp 12167 89
imp 12168 89
all 12169
imp 12170 89
imp 12171 89
all 12172
imp 12173 89
+ 3426 3116
= 3115 12175
imp 12176 89
all 12177
imp 12178 89
imp 12179 89
all 12180
imp 12181 89
imp 12182 89
all 12183
imp 12184 89
+ 3056 3116
= 3115 12186
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
imp 12193 89
all 12194
imp 12195 89
+ 3051 3116
= 3115 12197
imp 12198 89
all 12199
imp 12200 89
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
all 12205
imp 12206 89
imp 12196 12207
imp 12207 12196
imp 12209 89
imp 12208 12210
imp 12211 89
imp 12185 12212
imp 12212 12185
imp 12214 89
imp 12213 12215
imp 12216 89
imp 12174 12217
imp 12160 12218
imp 12130 12219
imp 12129 12220
imp 12118 12221
imp 12113 12222
imp 6316 12223
imp 3067 12224
imp 2183 12225
all 12226
all 12227
all 12228
= 3051 272
imp 12230 89
= 3071 3051
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
= 2213 3056
imp 12237 89
imp 2033 12238
imp 12239 89
imp 12240 89
all 12241
imp 12242 89
imp 2029 12243
imp 12244 89
imp 2211 12245
imp 12246 89
= 3051 183
* 5 3443
s 12249
+ 12250 1
= 12251 1207
imp 12252 89
all 12253
imp 12254 89
+ 1212 12249
= 142 12256
imp 12257 89
all 12258
imp 12259 89
imp 12260 89
imp 12255 12261
imp 12262 89
imp 1201 12263
imp 2229 12264
all 12265
all 12266
imp 12267 2265
imp 12268 89
imp 12269 89
imp 1182 12270
imp 12271 89
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
all 12276
imp 12277 89
* 3113 431
+ 12279 3293
= 3292 12280
imp 12281 89
all 12282
imp 12283 89
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
all 12288
imp 12289 89
+ 3113 3293
= 3292 12291
imp 12292 89
all 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
all 12299
imp 12300 89
imp 12301 3360
imp 3360 12301
imp 12303 89
imp 12302 12304
imp 12305 89
imp 12290 12306
imp 12306 12290
imp 12308 89
imp 12307 12309
imp 12310 89
imp 2303 12311
imp 12278 12312
imp 12248 12313
imp 12247 12314
imp 3349 12315
imp 12236 12316
imp 12231 12317
imp 3248 12318
imp 2183 12319
all 12320
all 12321
all 12322
all 12323
= 3056 272
imp 12325 89
= 3116 254
imp 12327 89
all 12328
imp 12329 89
imp 12330 89
= 2213 3113
imp 12332 89
imp 2033 12333
imp 12334 89
imp 12335 89
all 12336
imp 12337 89
imp 2029 12338
imp 12339 89
imp 2211 12340
imp 12341 89
= 3056 183
+ 2305 3446
= 3445 12344
imp 12345 89
all 12346
imp 12347 89
imp 12348 89
all 12349
imp 12350 89
imp 12351 89
all 12352
imp 12353 89
+ 431 3446
= 3445 12355
imp 12356 89
all 12357
imp 12358 89
imp 12359 89
all 12360
imp 12361 89
imp 12362 89
all 12363
imp 12364 89
imp 3513 12365
imp 12365 3513
imp 12367 89
imp 12366 12368
imp 12369 89
imp 12354 12370
imp 12370 12354
imp 12372 89
imp 12371 12373
imp 12374 89
imp 2303 12375
imp 2276 12376
imp 12343 12377
imp 12342 12378
imp 12331 12379
imp 3502 12380
imp 12326 12381
imp 3401 12382
imp 2183 12383
all 12384
all 12385
all 12386
all 12387
all 12388
spec 2363 412 3233
spec 12389 254 12390
spec 12324 142 12391
spec 12229 127 12392
spec 12108 17 12393
spec 11967 5 12394
spec 11854 1 12395
mp 2183 12396 3233
mp 2198 12397 3233
mp 2200 12398 3233
mp 2205 12399 3233
mp 2210 12400 3233
mp 2224 12401 3233
mp 2225 12402 3233
mp 2276 12403 3233
mp 2303 12404 3233
mp 2348 3233 12405
intro 12406
gen 12407
mp 11742 11743 12408
intro 12409
dne 12410
mp 11740 3233 12411
intro 12412
gen 12413
mp 11720 11739 12414
intro 12415
dne 12416
mp 11707 3233 12417
intro 12418
gen 12419
mp 11673 11686 12420
intro 12421
dne 12422
mp 11670 3233 12423
intro 12424
gen 12425
mp 11623 11639 12426
intro 12427
dne 12428
intro 12429
intro 12430
intro 12431
intro 12432
intro 12433
gen 12434
gen 12435
gen 12436
mp 2390 11608 12437
intro 12438
* 5 3095
s 12440
+ 12441 1
= 12442 1207
imp 12443 89
all 12444
imp 12445 89
+ 1212 12440
= 142 12447
imp 12448 89
all 12449
imp 12450 89
imp 12451 89
imp 12446 12452
imp 12453 89
imp 1201 12454
imp 2229 12455
all 12456
all 12457
= 1921 2251
imp 12459 89
all 12460
imp 12461 89
+ 2256 643
= 17 12463
imp 12464 89
all 12465
imp 12466 89
imp 12467 89
imp 12462 12468
imp 12469 89
imp 12470 89
imp 12458 12471
imp 12472 89
imp 12473 89
imp 1182 12474
imp 12475 89
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
all 12480
imp 12481 89
mp 2327 3233 3233
intro 12483
dne 12484
intro 12485
mp 2339 3233 12486
mp 2338 3233 3233
intro 12488
dne 12489
intro 12490
mp 2340 12487 12491
intro 12492
intro 12493
mp 2344 3233 12494
+ 556 2424
+ 51 2426
= 12496 12497
imp 12498 89
all 12499
imp 12500 89
imp 12501 89
all 12502
imp 12503 89
imp 2316 12504
imp 12504 2316
imp 12506 89
imp 12505 12507
+ 631 2424
+ 0 2426
= 12509 12510
imp 12511 89
all 12512
imp 12513 89
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
+ 2305 605
+ 0 608
= 12519 12520
imp 12521 89
all 12522
imp 12523 89
imp 12524 89
all 12525
imp 12526 89
imp 12527 89
* 5 3273
s 12529
+ 12530 1
= 12531 1207
imp 12532 89
all 12533
imp 12534 89
+ 1212 12529
= 142 12536
imp 12537 89
all 12538
imp 12539 89
imp 12540 89
imp 12535 12541
imp 12542 89
imp 1201 12543
imp 11762 12544
all 12545
all 12546
imp 12547 11824
imp 12548 89
imp 12549 89
imp 1182 12550
imp 12551 89
imp 12552 89
all 12553
imp 12554 89
imp 12555 89
all 12556
imp 12557 89
+ 51 608
= 642 12559
imp 12560 89
all 12561
imp 12562 89
imp 12563 89
all 12564
imp 12565 89
imp 6081 12566
imp 12566 6081
imp 12568 89
imp 12567 12569
imp 12570 89
imp 12558 12571
imp 11757 12572
imp 12528 12573
imp 6025 12574
+ 1900 4896
+ 0 4898
= 12576 12577
imp 12578 89
all 12579
imp 12580 89
imp 12581 89
all 12582
imp 12583 89
imp 12584 89
= 2035 604
imp 12586 89
imp 2033 12587
imp 12588 89
imp 12589 89
all 12590
imp 12591 89
imp 2029 12592
imp 12593 89
imp 2025 12594
imp 12595 89
* 5 3426
s 12597
+ 12598 1
= 12599 1207
imp 12600 89
all 12601
imp 12602 89
+ 1212 12597
= 142 12604
imp 12605 89
all 12606
imp 12607 89
imp 12608 89
imp 12603 12609
imp 12610 89
imp 1201 12611
imp 1573 12612
all 12613
all 12614
imp 12615 1665
imp 12616 89
imp 12617 89
imp 1182 12618
imp 12619 89
imp 12620 89
all 12621
imp 12622 89
imp 12623 89
all 12624
imp 12625 89
+ 17 4896
+ 51 4898
= 12627 12628
imp 12629 89
all 12630
imp 12631 89
imp 12632 89
all 12633
imp 12634 89
imp 6186 12635
imp 12635 6186
imp 12637 89
imp 12636 12638
imp 12639 89
imp 12626 12640
imp 12596 12641
imp 12585 12642
imp 6113 12643
all 12644
+ 3095 357
= 12646 2015
imp 12647 89
all 12648
imp 12649 89
imp 12650 89
all 12651
imp 12652 89
imp 12653 89
* 5 3581
s 12655
+ 12656 1
= 12657 1207
imp 12658 89
all 12659
imp 12660 89
+ 1212 12655
= 142 12662
imp 12663 89
all 12664
imp 12665 89
imp 12666 89
imp 12661 12667
imp 12668 89
imp 1201 12669
imp 1573 12670
all 12671
all 12672
imp 12673 1665
imp 12674 89
imp 12675 89
imp 1182 12676
imp 12677 89
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
all 12682
imp 12683 89
+ 3273 257
= 256 12685
imp 12686 89
all 12687
imp 12688 89
imp 12689 89
all 12690
imp 12691 89
imp 12692 89
all 12693
imp 12694 89
imp 12695 2079
imp 2079 12695
imp 12697 89
imp 12696 12698
imp 12699 89
imp 12684 12700
imp 2046 12701
imp 12654 12702
imp 1146 12703
all 12704
all 12705
mp 2180 3233 3233
intro 12707
intro 12708
mp 2182 3233 12709
intro 12710
dne 12711
mp 2092 3233 3233
intro 12713
intro 12714
mp 2179 12712 12715
intro 12716
dne 12717
spec 2091 2476 12718
spec 12706 412 12719
spec 12645 127 12720
spec 12575 59 12721
mp 2198 12722 3233
= 642 12520
imp 12724 89
all 12725
imp 12726 89
imp 12727 89
all 12728
imp 12729 89
imp 12730 11111
spec 324 412 3233
spec 12731 2476 12732
mp 12517 12733 3233
mp 5992 3233 12734
intro 12735
mp 12518 12723 12736
mp 2224 12737 3233
mp 12482 12738 3233
mp 12506 3233 3233
intro 12740
intro 12741
mp 12508 12739 12742
intro 12743
dne 12744
+ 9454 2424
= 12746 12497
imp 12747 89
all 12748
imp 12749 89
imp 12750 89
all 12751
imp 12752 89
+ 9454 2426
= 12496 12754
imp 12755 89
all 12756
imp 12757 89
imp 12758 89
all 12759
imp 12760 89
+ 643 605
+ 9563 608
= 12762 12763
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
all 12768
imp 12769 89
+ 9563 605
= 12771 8395
imp 12772 89
all 12773
imp 12774 89
imp 12775 89
all 12776
imp 12777 89
= 12762 8395
imp 12779 89
all 12780
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
imp 12778 12785
imp 12770 12786
+ 2476 4896
= 12788 11134
imp 12789 89
all 12790
imp 12791 89
imp 12792 89
all 12793
imp 12794 89
+ 127 4896
+ 17 4898
= 12796 12797
imp 12798 89
all 12799
imp 12800 89
imp 12801 89
all 12802
imp 12803 89
= 12788 12797
imp 12805 89
all 12806
imp 12807 89
imp 12808 89
all 12809
imp 12810 89
imp 12804 12811
imp 12795 12812
all 12813
+ 142 4967
+ 127 3106
= 12815 12816
imp 12817 89
all 12818
imp 12819 89
imp 12820 89
all 12821
imp 12822 89
+ 127 4967
+ 17 3106
= 12824 12825
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
all 12830
imp 12831 89
= 12815 12825
imp 12833 89
all 12834
imp 12835 89
imp 12836 89
all 12837
imp 12838 89
imp 12832 12839
imp 12823 12840
all 12841
all 12842
spec 355 412 3233
spec 12843 59 12844
spec 12814 253 12845
spec 12787 51 12846
= 8499 7884
imp 12848 89
all 12849
imp 12850 89
imp 12851 89
all 12852
imp 12853 89
= 8321 7884
imp 12855 89
all 12856
imp 12857 89
imp 12858 89
all 12859
imp 12860 89
+ 254 608
= 8385 12862
imp 12863 89
all 12864
imp 12865 89
imp 12866 89
all 12867
imp 12868 89
+ 6957 608
= 12762 12870
imp 12871 89
all 12872
imp 12873 89
imp 12874 89
all 12875
imp 12876 89
imp 8402 12877
imp 12869 12878
+ 412 4898
= 4952 12880
imp 12881 89
all 12882
imp 12883 89
imp 12884 89
all 12885
imp 12886 89
+ 586 4896
+ 9609 4898
= 12888 12889
imp 12890 89
all 12891
imp 12892 89
imp 12893 89
all 12894
imp 12895 89
imp 12804 12896
imp 12887 12897
all 12898
+ 412 4967
+ 142 3106
= 12900 12901
imp 12902 89
all 12903
imp 12904 89
imp 12905 89
all 12906
imp 12907 89
+ 3524 4967
+ 161 3106
= 12909 12910
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
all 12915
imp 12916 89
imp 12832 12917
imp 12908 12918
all 12919
all 12920
+ 254 3068
+ 142 3071
= 12922 12923
imp 12924 89
all 12925
imp 12926 89
imp 12927 89
all 12928
imp 12929 89
+ 127 3068
+ 17 3071
= 12931 12932
imp 12933 89
all 12934
imp 12935 89
imp 12936 89
all 12937
imp 12938 89
+ 586 3068
+ 161 3071
= 12940 12941
imp 12942 89
all 12943
imp 12944 89
imp 12945 89
all 12946
imp 12947 89
imp 12939 12948
imp 12930 12949
all 12950
all 12951
all 12952
spec 601 412 3233
spec 12953 5 12954
spec 12921 17 12955
spec 12899 1 12956
spec 12879 17 12957
= 8321 12497
imp 12959 89
all 12960
imp 12961 89
imp 12962 89
all 12963
imp 12964 89
imp 2327 12965
imp 12965 2327
imp 12967 89
imp 12966 12968
= 4848 12510
imp 12970 89
all 12971
imp 12972 89
imp 12973 89
all 12974
imp 12975 89
imp 12976 89
= 606 12520
imp 12978 89
all 12979
imp 12980 89
imp 12981 89
all 12982
imp 12983 89
imp 12984 89
imp 11781 11824
imp 12986 89
imp 12987 89
imp 1182 12988
imp 12989 89
imp 12990 89
all 12991
imp 12992 89
imp 12993 89
all 12994
imp 12995 89
imp 4909 12566
imp 12566 4909
imp 12998 89
imp 12997 12999
imp 13000 89
imp 12996 13001
imp 11757 13002
imp 12985 13003
imp 6025 13004
+ 604 4896
= 13006 12577
imp 13007 89
all 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
imp 13013 89
imp 1573 11889
all 13015
all 13016
imp 13017 1665
imp 13018 89
imp 13019 89
imp 1182 13020
imp 13021 89
imp 13022 89
all 13023
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
imp 6132 12635
imp 12635 6132
imp 13030 89
imp 13029 13031
imp 13032 89
imp 13028 13033
imp 12596 13034
imp 13014 13035
imp 6113 13036
all 13037
+ 2230 357
= 13039 2015
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
all 13044
imp 13045 89
imp 13046 89
imp 1573 12007
all 13048
all 13049
imp 13050 1665
imp 13051 89
imp 13052 89
imp 1182 13053
imp 13054 89
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
+ 3051 257
= 256 13062
imp 13063 89
all 13064
imp 13065 89
imp 13066 89
all 13067
imp 13068 89
imp 13069 89
all 13070
imp 13071 89
imp 13072 2079
imp 2079 13072
imp 13074 89
imp 13073 13075
imp 13076 89
imp 13061 13077
imp 2046 13078
imp 13047 13079
imp 1146 13080
all 13081
all 13082
spec 2091 254 12718
spec 13083 412 13084
spec 13038 127 13085
spec 13005 5 13086
mp 2198 13087 3233
spec 12731 254 12732
mp 12976 13089 3233
mp 2204 3233 13090
intro 13091
mp 12977 13088 13092
mp 2224 13093 3233
mp 2276 13094 3233
mp 12967 3233 3233
intro 13096
intro 13097
mp 12969 13095 13098
intro 13099
dne 13100
imp 12861 89
= 2114 412
imp 7853 13103
+ 431 1
= 13105 51
imp 13106 89
all 13107
imp 13108 89
imp 13109 726
imp 13110 89
imp 13104 13111
imp 13112 89
= 677 603
imp 13114 89
all 13115
imp 13116 89
= 10383 431
imp 13117 13118
+ 603 1
= 13120 51
imp 13121 89
all 13122
imp 13123 89
imp 13124 961
imp 13125 89
imp 13119 13126
imp 13127 89
= 642 12862
imp 13129 89
all 13130
imp 13131 89
imp 13132 89
all 13133
imp 13134 89
imp 13135 89
imp 13136 12566
imp 12996 13137
imp 11757 13138
imp 13128 13139
imp 12985 13140
imp 6025 13141
= 677 604
imp 13143 89
all 13144
imp 13145 89
= 10385 603
imp 13146 13147
+ 604 1
= 13149 51
imp 13150 89
all 13151
imp 13152 89
imp 13153 2803
imp 13154 89
imp 13148 13155
imp 13156 89
= 12627 12880
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
all 13162
imp 13163 89
imp 13164 89
imp 13165 12635
imp 13028 13166
imp 12596 13167
imp 13157 13168
imp 13014 13169
imp 6113 13170
all 13171
+ 2230 4967
+ 0 3106
= 13173 13174
imp 13175 89
all 13176
imp 13177 89
imp 13178 89
all 13179
imp 13180 89
imp 13181 89
= 677 2230
imp 13183 89
all 13184
imp 13185 89
= 2114 604
imp 13186 13187
+ 2230 1
= 13189 51
imp 13190 89
all 13191
imp 13192 89
imp 13193 726
imp 13194 89
imp 13188 13195
imp 13196 89
= 2035 2230
imp 13198 89
imp 2033 13199
imp 13200 89
imp 13201 89
all 13202
imp 13203 89
imp 2029 13204
imp 13205 89
imp 2025 13206
imp 13207 89
+ 17 4967
= 13209 12901
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
all 13214
imp 13215 89
imp 13216 89
+ 51 3106
= 13209 13218
imp 13219 89
all 13220
imp 13221 89
imp 13222 89
all 13223
imp 13224 89
imp 13217 13225
imp 13061 13226
imp 13208 13227
imp 13197 13228
imp 13182 13229
imp 6219 13230
all 13231
all 13232
+ 3051 255
= 13234 2105
imp 13235 89
all 13236
imp 13237 89
imp 13238 89
all 13239
imp 13240 89
imp 13241 89
imp 1573 12146
all 13243
all 13244
imp 13245 1665
imp 13246 89
imp 13247 89
imp 1182 13248
imp 13249 89
imp 13250 89
all 13251
imp 13252 89
imp 13253 89
all 13254
imp 13255 89
imp 13256 2167
imp 2135 13257
imp 2124 13258
imp 13242 13259
imp 2103 13260
all 13261
all 13262
all 13263
mp 2177 3233 3233
intro 13265
intro 13266
mp 2179 12712 13267
intro 13268
dne 13269
spec 2176 254 13270
spec 13264 412 13271
spec 13233 17 13272
spec 13172 127 13273
spec 13142 5 13274
mp 2198 13275 3233
mp 12977 13276 13092
= 10383 1
refl 412
law 13279
subst 2192 412 183 3233 13280
= 1 689
= 689 1
+ 17 51
+ 1 127
= 128 13285
spec 15 17 3233
spec 13286 51 13287
= 1 10412
= 10412 1
s 8705
= 10420 208
refl 13291
law 13293
subst 13292 8705 17 8707 13294
addS 17 0
law 13296
subst 13290 13291 183 13295 13297
refl 13284
law 13299
subst 13289 13284 183 13298 13300
subst 13283 13284 2114 13288 13301
refl 183
law 13303
subst 13282 183 2114 13302 13304
subst 13278 183 412 13281 13305
intro 13306
mp 13104 3233 13307
= 13120 5
imp 13309 89
all 13310
imp 13311 89
imp 13312 1158
imp 6014 13313
spec 9020 412 9021
spec 13314 51 13315
spec 1166 412 3233
mp 2198 13317 3233
mp 2187 13316 13318
mp 13109 13319 3233
mp 9016 9017 13320
intro 13321
dne 13322
intro 13323
mp 13110 13308 13324
intro 13325
mp 13113 13277 13326
mp 2224 13327 3233
mp 2276 13328 3233
mp 13102 13329 3233
mp 12965 13101 13330
mp 2327 3233 13331
intro 13332
dne 13333
mp 12861 12958 13334
= 8499 12497
imp 13336 89
all 13337
imp 13338 89
imp 13339 89
all 13340
imp 13341 89
imp 2338 13342
imp 13342 2338
imp 13344 89
imp 13343 13345
+ 412 2424
= 13347 12510
imp 13348 89
all 13349
imp 13350 89
imp 13351 89
all 13352
imp 13353 89
imp 13354 89
+ 431 605
= 13356 12520
imp 13357 89
all 13358
imp 13359 89
imp 13360 89
all 13361
imp 13362 89
imp 13363 89
imp 6054 12566
imp 12566 6054
imp 13366 89
imp 13365 13367
imp 13368 89
imp 11835 13369
imp 11757 13370
imp 13364 13371
imp 6025 13372
+ 603 4896
= 13374 12577
imp 13375 89
all 13376
imp 13377 89
imp 13378 89
all 13379
imp 13380 89
imp 13381 89
imp 1573 11778
all 13383
all 13384
imp 13385 1665
imp 13386 89
imp 13387 89
imp 1182 13388
imp 13389 89
imp 13390 89
all 13391
imp 13392 89
imp 13393 89
all 13394
imp 13395 89
imp 6159 12635
imp 12635 6159
imp 13398 89
imp 13397 13399
imp 13400 89
imp 13396 13401
imp 12596 13402
imp 13382 13403
imp 6113 13404
all 13405
+ 604 357
= 13407 2015
imp 13408 89
all 13409
imp 13410 89
imp 13411 89
all 13412
imp 13413 89
imp 13414 89
+ 2230 257
= 256 13416
imp 13417 89
all 13418
imp 13419 89
imp 13420 89
all 13421
imp 13422 89
imp 13423 89
all 13424
imp 13425 89
imp 13426 2079
imp 2079 13426
imp 13428 89
imp 13427 13429
imp 13430 89
imp 13028 13431
imp 2046 13432
imp 13415 13433
imp 1146 13434
all 13435
all 13436
spec 2091 142 12718
spec 13437 412 13438
spec 13406 127 13439
spec 13373 1 13440
mp 2198 13441 3233
spec 12731 142 12732
mp 13354 13443 3233
mp 2209 3233 13444
intro 13445
mp 13355 13442 13446
mp 2224 13447 3233
mp 2303 13448 3233
mp 13344 3233 3233
intro 13450
intro 13451
mp 13346 13449 13452
intro 13453
dne 13454
imp 12854 89
imp 11835 13137
imp 11757 13457
imp 13128 13458
imp 13364 13459
imp 6025 13460
imp 13396 13166
imp 12596 13462
imp 13157 13463
imp 13382 13464
imp 6113 13465
all 13466
+ 604 4967
= 13468 13174
imp 13469 89
all 13470
imp 13471 89
imp 13472 89
all 13473
imp 13474 89
imp 13475 89
imp 13028 13226
imp 13208 13477
imp 13197 13478
imp 13476 13479
imp 6219 13480
all 13481
all 13482
+ 2230 255
= 13484 2105
imp 13485 89
all 13486
imp 13487 89
imp 13488 89
all 13489
imp 13490 89
imp 13491 89
imp 13061 2167
imp 2135 13493
imp 2124 13494
imp 13492 13495
imp 2103 13496
all 13497
all 13498
all 13499
spec 2176 142 13270
spec 13500 412 13501
spec 13483 17 13502
spec 13467 127 13503
spec 13461 1 13504
mp 2198 13505 3233
mp 13355 13506 13446
mp 13113 13507 13326
mp 2224 13508 3233
mp 2303 13509 3233
mp 13456 13510 3233
mp 13342 13455 13511
mp 2338 3233 13512
intro 13513
dne 13514
mp 12854 13335 13515
mp 12761 12847 13516
= 431 208
= 2304 12559
imp 13519 89
all 13520
imp 13521 89
imp 13522 89
all 13523
imp 13524 89
imp 681 13525
imp 13518 13526
spec 1964 412 3233
spec 13527 17 13528
mp 2225 13529 3233
= 412 51
spec 1966 412 3233
mp 2198 13532 3233
= 431 1
= 208 51
subst 13535 0 17 9374 9395
subst 13534 183 51 13536 3233
mp 13531 13533 13537
intro 13538
mp 726 13539 8267
intro 13540
mp 8264 8266 13541
mp 732 13530 13542
mp 12753 13517 13543
mp 12504 12745 13544
intro 13545
mp 2345 12495 13546
intro 13547
mp 2348 3233 13548
intro 13549
+ 142 2424
= 13551 12497
imp 13552 89
all 13553
imp 13554 89
imp 13555 89
all 13556
imp 13557 89
= 208 272
subst 727 17 51 3233 6767
subst 13559 51 17 13560 5071
subst 13534 183 272 13561 3233
mp 2199 3233 13562
intro 13563
= 904 431
imp 13565 89
all 13566
imp 13567 89
+ 254 605
= 13569 8395
imp 13570 89
all 13571
imp 13572 89
imp 13573 89
all 13574
imp 13575 89
= 883 603
imp 13577 89
all 13578
imp 13579 89
= 127 1
imp 8107 13581
imp 13580 13582
imp 13576 13583
imp 8133 119
imp 11762 13585
imp 12804 13586
all 13587
spec 2012 412 3233
spec 13588 17 13589
spec 13584 51 13590
mp 13558 13591 3233
= 183 412
imp 13283 7574
spec 125 183 3233
spec 13594 412 13595
mp 13593 13596 13281
mp 13568 13592 13597
mp 2187 13598 13318
mp 2438 13564 13599
intro 13600
+ 556 2426
= 13551 13602
imp 13603 89
all 13604
imp 13605 89
imp 13606 89
all 13607
imp 13608 89
= 13569 644
imp 13610 89
all 13611
imp 13612 89
imp 13613 89
all 13614
imp 13615 89
imp 12785 13576
imp 13616 13617
+ 412 4896
= 13619 11134
imp 13620 89
all 13621
imp 13622 89
imp 13623 89
all 13624
imp 13625 89
= 13619 12797
imp 13627 89
all 13628
imp 13629 89
imp 13630 89
all 13631
imp 13632 89
imp 12804 13633
imp 13626 13634
all 13635
spec 12843 17 12844
spec 13636 59 13637
spec 13618 51 13638
= 12496 7884
imp 13640 89
all 13641
imp 13642 89
imp 13643 89
all 13644
imp 13645 89
imp 12785 651
= 12627 11134
imp 13648 89
all 13649
imp 13650 89
imp 13651 89
all 13652
imp 13653 89
imp 12804 13654
all 13655
spec 379 412 3233
spec 13656 59 13657
spec 13647 17 13658
* 17 51
spec 53 17 3233
* 254 51
+ 13662 608
= 642 13663
imp 13664 89
all 13665
imp 13666 89
imp 13667 89
all 13668
imp 13669 89
spec 12879 51 12957
mp 12861 13671 13334
mp 13343 3233 3233
intro 13673
intro 13674
mp 13346 13449 13675
intro 13676
dne 13677
mp 2338 13678 3233
mp 13342 13672 13679
subst 13670 59 59 9359 13680
subst 12785 13660 17 13661 13681
mp 13646 13659 13682
mp 13609 13639 13683
mp 12505 3233 3233
intro 13685
intro 13686
mp 12508 12739 13687
intro 13688
dne 13689
mp 2316 13690 3233
mp 12504 13684 13691
mp 13558 13601 13692
intro 13693
mp 2316 13694 3233
intro 13695
dne 13696
intro 13697
mp 2344 3233 13698
mp 2340 3233 3233
intro 13700
intro 13701
mp 2342 3233 13702
intro 13703
dne 13704
mp 2338 13705 3233
mp 2327 3233 13706
intro 13707
mp 2343 13708 3233
intro 13709
dne 13710
intro 13711
mp 2345 13699 13712
intro 13713
mp 2348 3233 13714
intro 13715
mp 4869 13550 13716
intro 13717
dne 13718
mp 2348 3233 13719
intro 13720
spec 56 17 3233
* 51 254
+ 13723 608
= 642 13724
imp 13725 89
all 13726
imp 13727 89
imp 13728 89
all 13729
imp 13730 89
= 8385 12559
imp 13732 89
all 13733
imp 13734 89
imp 13735 89
all 13736
imp 13737 89
+ 6769 608
= 12762 13739
imp 13740 89
all 13741
imp 13742 89
imp 13743 89
all 13744
imp 13745 89
imp 8402 13746
imp 13738 13747
= 4952 12628
imp 13749 89
all 13750
imp 13751 89
imp 13752 89
all 13753
imp 13754 89
+ 6769 4898
= 12888 13756
imp 13757 89
all 13758
imp 13759 89
imp 13760 89
all 13761
imp 13762 89
imp 12804 13763
imp 13755 13764
all 13765
spec 12921 51 12955
spec 13766 1 13767
spec 13748 17 13768
mp 12966 3233 3233
intro 13770
intro 13771
mp 12969 13095 13772
intro 13773
dne 13774
mp 2327 13775 3233
mp 12965 13769 13776
mp 12854 13777 13515
subst 13731 59 59 9359 13778
subst 12785 6769 17 13722 13779
mp 13646 13659 13780
mp 13609 13639 13781
mp 12504 13782 13691
mp 13558 13601 13783
intro 13784
mp 2316 13785 3233
intro 13786
dne 13787
intro 13788
mp 2344 3233 13789
mp 2339 3233 3233
intro 13791
intro 13792
mp 2342 3233 13793
intro 13794
dne 13795
mp 2327 13796 3233
mp 2338 3233 13797
intro 13798
mp 2343 13799 3233
intro 13800
dne 13801
intro 13802
mp 2345 13790 13803
intro 13804
mp 2348 3233 13805
intro 13806
mp 2339 3233 7052
mp 2340 13808 7052
intro 13809
intro 13810
mp 2344 3233 13811
+ 2534 608
= 642 13813
imp 13814 89
all 13815
imp 13816 89
imp 13817 89
all 13818
imp 13819 89
spec 13748 51 13768
mp 12965 13821 13776
mp 13342 13822 13679
subst 13820 59 59 9359 13823
subst 12785 2534 51 6888 13824
mp 12504 12745 13825
intro 13826
mp 2345 13812 13827
intro 13828
mp 2348 3233 13829
intro 13830
mp 4869 13807 13831
intro 13832
dne 13833
mp 2348 3233 13834
intro 13835
mp 4858 13721 13836
intro 13837
dne 13838
intro 13839
= 10167 11783
imp 13841 89
all 13842
imp 13843 89
+ 11788 586
= 17 13845
imp 13846 89
all 13847
imp 13848 89
imp 13849 89
imp 13844 13850
imp 13851 89
imp 13852 89
imp 12547 13853
imp 13854 89
imp 13855 89
imp 1182 13856
imp 13857 89
imp 13858 89
all 13859
imp 13860 89
imp 13861 89
all 13862
imp 13863 89
imp 11835 13864
imp 11808 13865
imp 11873 12612
all 13867
all 13868
= 1921 11895
imp 13870 89
all 13871
imp 13872 89
+ 11900 643
= 17 13874
imp 13875 89
all 13876
imp 13877 89
imp 13878 89
imp 13873 13879
imp 13880 89
imp 13881 89
imp 13869 13882
imp 13883 89
imp 13884 89
imp 1182 13885
imp 13886 89
imp 13887 89
all 13888
imp 13889 89
imp 13890 89
all 13891
imp 13892 89
imp 11947 13893
imp 11920 13894
all 13895
imp 1798 12007
all 13897
all 13898
imp 13899 1888
imp 13900 89
imp 13901 89
imp 1182 13902
imp 13903 89
imp 13904 89
all 13905
imp 13906 89
imp 13907 89
all 13908
imp 13909 89
imp 1798 11889
all 13911
all 13912
imp 13913 1833
imp 13914 89
imp 13915 89
imp 1182 13916
imp 13917 89
imp 13918 89
all 13919
imp 13920 89
imp 13921 89
all 13922
imp 13923 89
imp 1798 12670
all 13925
all 13926
imp 13927 1934
imp 13928 89
imp 13929 89
imp 1182 13930
imp 13931 89
imp 13932 89
all 13933
imp 13934 89
imp 13935 89
all 13936
imp 13937 89
imp 13924 13938
imp 13910 13939
all 13940
all 13941
imp 1798 12146
all 13943
all 13944
imp 13945 1888
imp 13946 89
imp 13947 89
imp 1182 13948
imp 13949 89
imp 13950 89
all 13951
imp 13952 89
imp 13953 89
all 13954
imp 13955 89
* 3290 603
* 5 13957
s 13958
+ 13959 1
= 13960 1207
imp 13961 89
all 13962
imp 13963 89
+ 1212 13958
= 142 13965
imp 13966 89
all 13967
imp 13968 89
imp 13969 89
imp 13964 13970
imp 13971 89
imp 1201 13972
imp 1798 13973
all 13974
all 13975
imp 13976 1934
imp 13977 89
imp 13978 89
imp 1182 13979
imp 13980 89
imp 13981 89
all 13982
imp 13983 89
imp 13984 89
all 13985
imp 13986 89
imp 1844 13987
imp 13956 13988
all 13989
all 13990
all 13991
spec 1951 254 3233
spec 13992 142 13993
spec 13942 127 13994
spec 13896 5 13995
spec 13866 1 13996
mp 2276 13997 3233
mp 2303 13998 3233
mp 12482 13840 13999
intro 14000
= 2426 432
imp 14002 89
all 14003
imp 14004 89
imp 14005 89
imp 11112 14006
imp 4895 14007
imp 6025 14008
= 608 17
imp 14010 89
all 14011
imp 14012 89
imp 14013 89
= 608 5
imp 14015 89
all 14016
imp 14017 89
imp 14018 89
= 608 69
imp 14020 89
all 14021
imp 14022 89
imp 14023 89
imp 14019 14024
imp 14014 14025
imp 6113 14026
all 14027
spec 1153 412 3233
spec 14028 254 14029
spec 14009 142 14030
mp 2198 14031 3233
mp 2205 14032 3233
mp 2210 14033 3233
mp 5994 14001 14034
intro 14035
intro 14036
intro 14037
intro 14038
intro 14039
intro 14040
intro 14041
intro 14042
intro 14043
gen 14044
gen 14045
gen 14046
gen 14047
gen 14048
gen 14049
gen 14050
mp 2364 12439 14051
intro 14052
imp 1256 924
imp 136 14054
spec 229 5 3233
spec 14055 1 14056
+ 5 142
= 904 14058
imp 14059 89
all 14060
imp 14061 89
imp 14062 136
imp 350 14063
+ 5 254
= 184 14065
imp 14066 89
all 14067
imp 14068 89
imp 14069 123
imp 537 14070
all 14071
spec 2006 17 3233
spec 14072 5 14073
spec 14064 1 14074
mp 367 14075 3233
= 128 1998
imp 14077 89
all 14078
imp 14079 89
imp 1526 9073
imp 7734 14081
spec 9289 17 9290
spec 14082 42 14083
mp 1628 14084 3233
= 25 42
spec 14078 1 3233
spec 13286 1 13287
mp 14086 14087 14088
intro 14089
mp 14080 14085 14090
mp 2002 14076 14091
mp 123 14057 14092
= 7 495
imp 14094 89
all 14095
imp 14096 89
= 184 14058
imp 14098 89
all 14099
imp 14100 89
imp 14101 123
imp 343 14102
spec 14072 1 14073
spec 14103 5 14104
imp 350 2157
= 8474 7485
imp 14107 89
all 14108
imp 14109 89
imp 14110 89
all 14111
imp 14112 89
imp 537 14113
all 14114
spec 379 17 3233
spec 14115 5 14116
spec 14106 1 14117
mp 367 14118 3233
mp 376 14105 14119
= 128 495
imp 14121 89
all 14122
imp 14123 89
imp 1526 201
imp 971 14125
+ 5 17
spec 10054 17 10056
spec 14126 14127 14128
mp 711 14129 3233
= 18 14127
spec 14122 5 3233
spec 13286 5 13287
mp 14131 14132 14133
intro 14134
mp 14124 14130 14135
mp 14097 14120 14136
mp 219 14093 14137
intro 14138
intro 14139
intro 14140
gen 14141
gen 14142
gen 14143
mp 2013 14053 14144
intro 14145
+ 1998 1
= 14147 17
imp 14148 89
all 14149
imp 14150 89
= 904 493
imp 14152 89
all 14153
imp 14154 89
+ 493 1
= 14156 5
imp 14157 89
all 14158
imp 14159 89
imp 14160 9073
imp 14155 14161
spec 9289 42 9290
spec 14162 5 14163
mp 2002 14164 3233
imp 201 14160
imp 343 14166
+ 17 254
+ 14168 1
= 14169 5
imp 14170 89
all 14171
imp 14172 89
imp 201 14173
imp 537 14174
all 14175
spec 1996 17 3233
spec 14176 1 14177
spec 14167 5 14178
mp 376 14179 14119
mp 215 9965 3233
mp 759 14180 14181
mp 14151 14165 14182
mp 9969 9970 14183
intro 14184
dne 14185
intro 14186
intro 14187
gen 14188
gen 14189
gen 14190
mp 2007 14146 14191
intro 14192
= 128 689
imp 14194 89
all 14195
imp 14196 89
imp 9073 136
imp 14197 14198
= 143 17
imp 14200 89
all 14201
imp 14202 89
imp 123 1526
imp 14203 14204
all 14205
spec 140 5 3233
spec 14206 6 14207
spec 14199 1 14208
mp 10676 14209 10690
mp 201 14210 3233
+ 127 142
+ 14212 1
= 14213 17
imp 14214 89
all 14215
imp 14216 89
= 174 17
imp 14218 89
all 14219
imp 14220 89
= 14213 150
imp 14222 89
all 14223
imp 14224 89
+ 142 254
+ 14226 1
= 14227 148
imp 14228 89
all 14229
imp 14230 89
= 149 5
imp 14232 89
all 14233
imp 14234 89
= 14227 5
imp 14236 89
all 14237
imp 14238 89
imp 14235 14239
imp 14231 14240
+ 254 412
+ 14242 1
= 14243 17
imp 14244 89
all 14245
imp 14246 89
= 14243 5
imp 14248 89
all 14249
imp 14250 89
imp 123 14251
imp 14247 14252
all 14253
spec 140 495 3233
spec 14254 25 14255
spec 14241 5 14256
= 9495 5
imp 14258 89
all 14259
imp 14260 89
+ 142 5
= 14227 14262
imp 14263 89
all 14264
imp 14265 89
imp 14261 14266
imp 9586 14267
+ 254 17
+ 14269 1
= 14270 1401
imp 14271 89
all 14272
imp 14273 89
imp 123 14274
imp 9596 14275
all 14276
+ 412 17
+ 14278 1
= 14279 150
imp 14280 89
all 14281
imp 14282 89
imp 123 14283
imp 9608 14284
all 14285
all 14286
spec 159 17 3233
spec 14287 17 14288
spec 14277 127 14289
spec 14268 1 14290
mp 9582 14291 9623
= 257 5
imp 14293 89
all 14294
imp 14295 89
imp 207 14261
imp 14296 14297
spec 1970 127 3233
spec 14298 1 14299
+ 148 257
= 326 14301
imp 14302 89
all 14303
imp 14304 89
imp 14305 89
all 14306
imp 14307 89
imp 14308 7918
imp 7918 14308
imp 14310 89
imp 14309 14311
+ 14269 415
= 414 14313
imp 14314 89
all 14315
imp 14316 89
imp 14317 89
all 14318
imp 14319 89
imp 14320 14296
imp 14296 14320
imp 14322 89
imp 14321 14323
imp 14324 89
+ 510 434
= 8482 14326
imp 14327 89
all 14328
imp 14329 89
imp 14330 89
all 14331
imp 14332 89
= 415 5
imp 14334 89
all 14335
imp 14336 89
imp 14333 14337
imp 14337 14333
imp 14339 89
imp 14338 14340
imp 14341 89
all 14342
spec 1986 127 3233
spec 14343 17 14344
spec 14325 1 14345
mp 14309 3233 3233
intro 14347
intro 14348
mp 14312 14346 14349
intro 14350
dne 14351
= 1 150
refl 25
law 14354
subst 14353 25 5 3233 14355
subst 8343 5 25 14356 3233
mp 14308 14352 14357
mp 7918 14300 14358
mp 207 14359 3233
mp 1526 14292 14360
mp 14225 14257 14361
= 150 1
imp 14363 14235
spec 125 25 3233
spec 14364 5 14365
mp 120 14366 3233
mp 14221 14362 14367
intro 14368
imp 13581 89
imp 7574 14370
spec 204 17 3233
spec 14371 5 14372
mp 7450 14373 3233
= 8716 1
= 8716 128
refl 8705
law 14377
subst 14376 0 1 5092 14378
subst 14375 25 5 3233 14379
= 1 8716
subst 14381 8705 17 8707 14378
subst 13581 8705 5 14380 14382
mp 37 14374 14383
intro 14384
mp 207 14369 14385
mp 14217 3233 14386
intro 14387
gen 14388
mp 122 14211 14389
intro 14390
dne 14391
intro 14392
intro 14393
gen 14394
gen 14395
gen 14396
mp 1997 14193 14397
intro 14398
imp 7925 7918
spec 324 17 3233
spec 14400 1 14401
+ 510 357
+ 8716 359
= 14403 14404
imp 14405 89
all 14406
imp 14407 89
imp 14408 89
all 14409
imp 14410 89
+ 495 255
+ 8705 257
= 14412 14413
imp 14414 89
all 14415
imp 14416 89
imp 14417 89
all 14418
imp 14419 89
= 335 2105
imp 14421 89
all 14422
imp 14423 89
imp 14424 89
all 14425
imp 14426 89
imp 14420 14427
+ 493 413
+ 495 415
= 14429 14430
imp 14431 89
all 14432
imp 14433 89
imp 14434 89
all 14435
imp 14436 89
imp 14437 7492
all 14438
+ 493 432
+ 495 434
= 14440 14441
imp 14442 89
all 14443
imp 14444 89
imp 14445 89
all 14446
imp 14447 89
= 8305 8490
imp 14449 89
all 14450
imp 14451 89
imp 14452 89
all 14453
imp 14454 89
imp 14448 14455
all 14456
all 14457
spec 507 17 3233
spec 14458 1 14459
spec 14439 0 14460
spec 14428 5 14461
+ 142 127
+ 14463 255
= 14464 336
imp 14465 89
all 14466
imp 14467 89
imp 14468 89
all 14469
imp 14470 89
= 1 8705
add0 5
law 14473
refl 10072
law 14475
subst 14472 10072 5 14474 14476
refl 8
law 14478
spec 14106 8 14117
mp 1979 14480 3233
subst 2157 8 8 14479 14481
subst 14471 5 10072 14477 14482
mp 14411 14462 14483
mp 7626 14402 14484
intro 14485
mp 1980 3233 14486
= 14403 369
imp 14488 89
all 14489
imp 14490 89
imp 14491 89
all 14492
imp 14493 89
+ 14463 257
= 2150 14495
imp 14496 89
all 14497
imp 14498 89
imp 14499 89
all 14500
imp 14501 89
imp 14471 14502
spec 14115 8 14116
spec 14503 5 14504
+ 10421 257
= 2150 14506
imp 14507 89
all 14508
imp 14509 89
imp 14510 89
all 14511
imp 14512 89
imp 14427 14420
imp 7492 14437
all 14515
imp 14455 14448
all 14517
all 14518
spec 527 17 3233
spec 14519 1 14520
spec 14516 0 14521
spec 14514 5 14522
spec 7926 1 7927
mp 299 14524 3233
mp 7626 14523 14525
subst 14513 8 8 14479 14526
subst 14471 10072 5 14474 14527
mp 14494 14505 14528
intro 14529
mp 1981 14487 14530
intro 14531
gen 14532
gen 14533
gen 14534
mp 1987 14399 14535
intro 14536
+ 163 1
= 14538 17
imp 14539 89
all 14540
imp 14541 89
= 128 163
imp 14543 89
all 14544
imp 14545 89
= 143 161
imp 14547 89
all 14548
imp 14549 89
= 162 5
imp 14551 89
all 14552
imp 14553 89
imp 14554 1526
imp 14550 14555
= 9495 17
imp 14557 89
all 14558
imp 14559 89
imp 123 14261
imp 14560 14561
all 14562
spec 140 17 3233
spec 14563 70 14564
spec 14556 5 14565
= 143 357
imp 14567 89
all 14568
imp 14569 89
imp 681 14570
spec 1251 17 3233
spec 14571 1 14572
mp 681 14573 8881
mp 14546 14566 14574
= 163 1
imp 14576 14554
spec 125 70 3233
spec 14577 5 14578
mp 319 14579 3233
mp 14542 14575 14580
intro 14581
= 163 246
refl 70
law 14584
subst 14583 1 0 3233 14585
subst 14576 6989 0 7006 14586
= 1 163
subst 14588 70 5 3233 14585
subst 924 70 0 14587 14589
mp 428 3233 14590
intro 14591
mp 207 14582 14592
mp 132 3233 14593
intro 14594
gen 14595
mp 321 3233 14596
intro 14597
dne 14598
intro 14599
intro 14600
gen 14601
gen 14602
mp 1971 14537 14603
intro 14604
spec 10512 1 10513
mp 1158 14606 9269
mp 9341 14607 9387
intro 14608
intro 14609
gen 14610
mp 1967 14605 14611
intro 14612
spec 682 1 3233
mp 681 14614 3233
+ 9405 357
= 14616 2072
imp 14617 89
all 14618
imp 14619 89
imp 14620 89
all 14621
imp 14622 89
+ 253 6975
= 14624 1954
imp 14625 89
all 14626
imp 14627 89
spec 14621 0 3233
+ 1291 6989
+ 51 70
= 14630 14631
spec 14626 1 3233
+ 253 6841
+ 51 64
= 14634 14635
subst 727 17 6 3233 6767
* 208 0
+ 9155 14638
* 208 5
+ 51 14640
= 14639 14641
subst 750 5 208 3233 5221
* 10618 0
+ 2548 14644
= 14645 1
s 208
* 14647 1
+ 51 14648
* 10618 5
+ 51 14650
= 1 14651
= 14651 677
= 14650 1
* 6846 1
+ 51 6848
* 14656 5
= 14657 1
* 677 1
+ 55 14659
* 6848 5
+ 1168 14661
= 14662 1
+ 1 14659
+ 5 14661
= 14665 8
= 14661 1
+ 55 9155
+ 1168 1291
= 14669 10745
refl 14668
law 14671
subst 14670 55 1 8798 14672
spec 8811 1 10783
subst 14667 14668 10722 14673 14674
refl 14664
law 14676
subst 14666 14659 10722 14675 14677
+ 1 14661
= 14662 14679
refl 14660
law 14681
subst 14680 55 1 8798 14682
subst 14663 14664 10723 14678 14683
* 14656 1
+ 55 8809
= 14685 14686
spec 8812 677 8813
spec 14687 1 14688
subst 14658 14660 10723 14684 14689
= 14650 64
= 10618 1
+ 677 51
+ 6848 51
= 14694 1
+ 51 9003
+ 51 10068
= 14697 677
refl 14696
law 14699
subst 14698 9003 677 10067 14700
spec 6851 51 10730
subst 14695 14696 6846 14701 14702
s 677
= 1 14694
+ 677 0
s 14706
+ 6848 0
s 14708
= 14709 208
add0 677
law 14711
refl 14707
law 14713
subst 14710 14706 677 14712 14714
addS 677 0
law 14716
subst 14695 14707 14704 14715 14717
refl 14693
law 14719
subst 14705 14693 14704 14718 14720
= 10618 208
refl 14647
law 14723
subst 14722 208 677 10093 14724
subst 14692 14704 14693 14721 14725
subst 14692 14693 6846 14703 14726
refl 14648
law 14728
subst 14691 14647 6846 14727 14729
subst 14654 14655 10723 14690 14730
refl 14649
law 14732
subst 14653 14648 10723 14731 14733
subst 14652 14649 10724 14734 14733
+ 10724 0
add0 10724
law 14737
* 14647 0
+ 10724 14739
+ 5 1291
+ 5 14741
+ 51 14742
+ 14743 14644
+ 14743 1
= 14744 14745
= 14644 1
* 6846 0
mul0 6846
law 14749
= 14644 6841
refl 14739
law 14752
subst 14751 14647 6846 14727 14753
subst 14747 14748 0 14750 14754
refl 14740
law 14756
subst 14746 14739 0 14755 14757
+ 1 14644
= 14645 14759
+ 9725 14739
refl 14761
law 14762
subst 14760 9725 10724 10799 14763
subst 14646 14740 14736 14758 14764
subst 14646 14736 10724 14738 14765
subst 14646 10724 14649 14735 14766
subst 14642 208 5 14643 14767
subst 14636 6 17 14637 14768
mp 14632 14633 14769
intro 14770
mp 14628 14629 14771
intro 14772
mp 14623 3233 14773
intro 14774
gen 14775
mp 211 14615 14776
intro 14777
dne 14778
intro 14779
intro 14780
gen 14781
gen 14782
mp 1965 14613 14783
intro 14784
= 184 10472
imp 14786 89
all 14787
imp 14788 89
imp 14789 1872
all 14790
all 14791
s 884
* 14793 5
s 14794
= 883 14795
imp 14796 89
all 14797
imp 14798 89
* 1 14795
+ 14800 142
= 17 14801
imp 14802 89
all 14803
imp 14804 89
imp 14805 89
imp 14799 14806
imp 14807 89
imp 14808 89
imp 14792 14809
imp 14810 89
imp 14811 89
imp 1182 14812
imp 14813 89
imp 14814 89
all 14815
imp 14816 89
imp 14817 89
all 14818
imp 14819 89
imp 14789 1814
all 14821
all 14822
= 904 14795
imp 14824 89
all 14825
imp 14826 89
+ 14800 127
= 17 14828
imp 14829 89
all 14830
imp 14831 89
imp 14832 89
imp 14827 14833
imp 14834 89
imp 14835 89
imp 14823 14836
imp 14837 89
imp 14838 89
imp 1182 14839
imp 14840 89
imp 14841 89
all 14842
imp 14843 89
imp 14844 89
all 14845
imp 14846 89
imp 14789 1916
all 14848
all 14849
= 1921 14795
imp 14851 89
all 14852
imp 14853 89
+ 14800 643
= 17 14855
imp 14856 89
all 14857
imp 14858 89
imp 14859 89
imp 14854 14860
imp 14861 89
imp 14862 89
imp 14850 14863
imp 14864 89
imp 14865 89
imp 1182 14866
imp 14867 89
imp 14868 89
all 14869
imp 14870 89
imp 14871 89
all 14872
imp 14873 89
imp 14847 14874
imp 14820 14875
all 14876
all 14877
imp 1949 14878
all 14879
imp 1186 1814
all 14881
all 14882
= 883 1169
imp 14884 89
all 14885
imp 14886 89
+ 1174 142
= 17 14888
imp 14889 89
all 14890
imp 14891 89
imp 14892 89
imp 14887 14893
imp 14894 89
imp 14895 89
imp 14883 14896
imp 14897 89
imp 14898 89
imp 1182 14899
imp 14900 89
imp 14901 89
all 14902
imp 14903 89
imp 14904 89
all 14905
imp 14906 89
imp 1186 1661
all 14908
all 14909
imp 14910 1756
imp 14911 89
imp 14912 89
imp 1182 14913
imp 14914 89
imp 14915 89
all 14916
imp 14917 89
imp 14918 89
all 14919
imp 14920 89
* 5 2305
s 14922
+ 14923 1
= 14924 1207
imp 14925 89
all 14926
imp 14927 89
+ 1212 14922
= 142 14929
imp 14930 89
all 14931
imp 14932 89
imp 14933 89
imp 14928 14934
imp 14935 89
imp 1201 14936
imp 1186 14937
all 14938
all 14939
= 1921 1169
imp 14941 89
all 14942
imp 14943 89
+ 1174 643
= 17 14945
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
imp 14944 14950
imp 14951 89
imp 14952 89
imp 14940 14953
imp 14954 89
imp 14955 89
imp 1182 14956
imp 14957 89
imp 14958 89
all 14959
imp 14960 89
imp 14961 89
all 14962
imp 14963 89
imp 14921 14964
imp 14907 14965
all 14966
all 14967
ind 1949
imp 1186 1916
all 14970
all 14971
imp 14972 1756
imp 14973 89
imp 14974 89
imp 1182 14975
imp 14976 89
imp 14977 89
all 14978
imp 14979 89
imp 14980 89
all 14981
imp 14982 89
= 64 51
imp 1186 1872
all 14985
all 14986
imp 14987 1756
imp 14988 89
imp 14989 89
imp 1182 14990
imp 14991 89
imp 14992 89
all 14993
imp 14994 89
imp 14995 89
all 14996
imp 14997 89
imp 14998 269
spec 1769 127 3233
spec 14999 5 15000
mp 14907 15001 3233
subst 750 5 51 15002 5221
= 55 51
imp 14883 1756
imp 15005 89
imp 15006 89
imp 1182 15007
imp 15008 89
imp 15009 89
all 15010
imp 15011 89
imp 15012 89
all 15013
imp 15014 89
imp 15015 269
spec 1769 17 3233
spec 15016 1 15017
mp 14921 15018 3233
subst 1159 1 51 15019 5091
subst 15004 51 1 15020 6888
subst 14984 51 5 15003 15021
subst 9353 59 51 15022 9359
spec 1236 556 3233
subst 14983 51 59 15023 15024
intro 15025
intro 15026
gen 15027
gen 15028
mp 14968 14969 15029
imp 2249 2292
imp 15031 89
imp 15032 89
imp 1182 15033
imp 15034 89
imp 15035 89
all 15036
imp 15037 89
imp 15038 89
all 15039
imp 15040 89
* 1 254
= 17 15042
imp 15043 89
imp 15041 15044
imp 15045 89
imp 15046 89
all 15047
= 184 11893
imp 15049 89
all 15050
imp 15051 89
imp 15052 2246
all 15053
all 15054
s 1677
* 15056 5
s 15057
= 904 15058
imp 15059 89
all 15060
imp 15061 89
* 1 15058
+ 15063 127
= 17 15064
imp 15065 89
all 15066
imp 15067 89
imp 15068 89
imp 15062 15069
imp 15070 89
imp 15071 89
imp 15055 15072
imp 15073 89
imp 15074 89
imp 1182 15075
imp 15076 89
imp 15077 89
all 15078
imp 15079 89
imp 15080 89
all 15081
imp 15082 89
* 1 412
= 5 15084
imp 15085 89
imp 12996 15086
imp 15087 89
imp 15088 89
all 15089
imp 15090 89
imp 15083 15091
imp 1681 11778
all 15093
all 15094
imp 15095 1783
imp 15096 89
imp 15097 89
imp 1182 15098
imp 15099 89
imp 15100 89
all 15101
imp 15102 89
imp 15103 89
all 15104
imp 15105 89
* 1 431
= 5 15107
imp 15108 89
imp 13924 15109
imp 15110 89
imp 15111 89
all 15112
imp 15113 89
imp 15106 15114
all 15115
spec 1855 142 3233
spec 15116 17 15117
spec 15092 5 15118
mp 14820 15119 3233
imp 15052 12455
all 15121
all 15122
s 2476
+ 15124 1
= 15125 15058
imp 15126 89
all 15127
imp 15128 89
+ 15063 2476
= 17 15130
imp 15131 89
all 15132
imp 15133 89
imp 15134 89
imp 15129 15135
imp 15136 89
imp 15137 89
imp 15123 15138
imp 15139 89
imp 15140 89
imp 1182 15141
imp 15142 89
imp 15143 89
all 15144
imp 15145 89
imp 15146 89
all 15147
imp 15148 89
imp 11835 15044
imp 15150 89
imp 15151 89
all 15152
imp 15052 1872
all 15154
all 15155
= 883 15058
imp 15157 89
all 15158
imp 15159 89
+ 15063 142
= 17 15161
imp 15162 89
all 15163
imp 15164 89
imp 15165 89
imp 15160 15166
imp 15167 89
imp 15168 89
imp 15156 15169
imp 15170 89
imp 15171 89
imp 1182 15172
imp 15173 89
imp 15174 89
all 15175
imp 15176 89
imp 15177 89
all 15178
imp 15179 89
= 184 12011
imp 15181 89
all 15182
imp 15183 89
imp 15184 2246
all 15185
all 15186
s 10472
* 15188 5
s 15189
= 904 15190
imp 15191 89
all 15192
imp 15193 89
* 1 15190
+ 15195 127
= 17 15196
imp 15197 89
all 15198
imp 15199 89
imp 15200 89
imp 15194 15201
imp 15202 89
imp 15203 89
imp 15187 15204
imp 15205 89
imp 15206 89
imp 1182 15207
imp 15208 89
imp 15209 89
all 15210
imp 15211 89
imp 15212 89
all 15213
imp 15214 89
imp 11947 15086
imp 15216 89
imp 15217 89
all 15218
imp 15219 89
imp 15215 15220
spec 15116 127 15117
spec 15221 5 15222
mp 15180 15223 3233
imp 15184 12544
all 15225
all 15226
s 5211
+ 15228 1
= 15229 15190
imp 15230 89
all 15231
imp 15232 89
+ 15195 5211
= 17 15234
imp 15235 89
all 15236
imp 15237 89
imp 15238 89
imp 15233 15239
imp 15240 89
imp 15241 89
imp 15227 15242
imp 15243 89
imp 15244 89
imp 1182 15245
imp 15246 89
imp 15247 89
all 15248
imp 15249 89
imp 15250 89
all 15251
imp 15252 89
s 2230
= 184 15254
imp 15255 89
all 15256
imp 15257 89
imp 15258 12612
all 15259
all 15260
s 11893
* 15262 5
s 15263
= 904 15264
imp 15265 89
all 15266
imp 15267 89
* 1 15264
+ 15269 127
= 17 15270
imp 15271 89
all 15272
imp 15273 89
imp 15274 89
imp 15268 15275
imp 15276 89
imp 15277 89
imp 15261 15278
imp 15279 89
imp 15280 89
imp 1182 15281
imp 15282 89
imp 15283 89
all 15284
imp 15285 89
imp 15286 89
all 15287
imp 15288 89
* 59 5211
= 1 643
* 69 631
= 1845 15292
refl 127
law 15294
subst 2097 127 1725 3233 15295
* 17 431
* 15297 1
= 15298 15292
subst 727 17 15042 3233 6767
* 15297 1725
= 15301 1
* 254 412
* 5 15303
* 1 15304
= 1 15292
= 15292 1
* 64 15303
* 9351 1
* 5 70
= 15309 15310
spec 86 1 3233
spec 85 5 15312
spec 15311 15303 15313
* 64 5211
* 9351 631
= 15316 15309
= 434 15107
spec 66 412 3233
spec 15318 254 15319
refl 15315
law 15321
subst 15317 5211 15303 15320 15322
* 1 631
= 15292 15324
refl 15290
law 15326
subst 15325 59 64 9357 15327
subst 15307 15315 15308 15323 15328
subst 15307 15308 15305 15314 15329
subst 15306 15290 15305 15330 15327
* 1 15303
* 5 15332
* 412 431
* 5 15334
* 17 15335
= 15336 1
* 59 15303
* 69 15334
* 1 15334
= 15339 15340
refl 15338
law 15342
subst 15341 59 64 9357 15343
= 1 15339
* 163 1
* 127 59
= 15346 15347
all 15348
spec 86 5 3233
spec 15349 1 15350
spec 84 15303 15351
subst 15345 15338 15333 15352 15343
subst 15337 15338 15308 15344 15353
subst 15337 15308 15305 15314 15354
* 412 15042
* 5 15356
* 431 1725
* 17 15358
= 15359 70
= 15358 1
* 1 5211
* 5 631
= 15363 59
refl 15362
law 15365
subst 15364 5211 15303 15320 15366
* 15084 254
* 1646 1
* 5 434
= 15369 15370
spec 85 412 15312
spec 15371 254 15372
* 415 254
* 432 412
= 15375 15084
spec 15318 1 15319
refl 15374
law 15378
subst 15376 415 15084 15377 15379
= 1 15375
* 432 1
* 431 59
= 15382 15383
* 2424 1
* 603 59
= 15385 15386
all 15387
spec 86 412 3233
spec 15388 1 15389
spec 15384 254 15390
subst 15381 15374 15356 15391 15379
subst 15361 15374 15368 15380 15392
subst 15361 15368 15362 15373 15393
subst 15361 15362 15332 15367 15394
refl 15357
law 15396
subst 15360 15356 15332 15395 15397
* 17 434
= 15298 15399
spec 15349 412 15350
spec 15400 15042 15401
subst 15302 15357 15333 15398 15402
subst 15302 15333 15305 15355 15403
subst 15302 15305 15290 15331 15404
subst 15299 15042 17 15300 15405
subst 15293 1725 127 15296 15406
refl 556
law 15408
subst 15291 556 15290 15407 15409
= 1921 11783
imp 15411 89
all 15412
imp 15413 89
+ 11788 643
= 17 15415
imp 15416 89
all 15417
imp 15418 89
imp 15419 89
imp 15414 15420
imp 15421 89
imp 15422 89
imp 12547 15423
imp 15424 89
imp 15425 89
imp 1182 15426
imp 15427 89
imp 15428 89
all 15429
imp 15430 89
imp 15431 89
all 15432
imp 15433 89
imp 13869 11936
imp 15435 89
imp 15436 89
imp 1182 15437
imp 15438 89
imp 15439 89
all 15440
imp 15441 89
imp 15442 89
all 15443
imp 15444 89
* 127 3095
s 15446
+ 15447 1
= 15448 15264
imp 15449 89
all 15450
imp 15451 89
+ 15269 15446
= 17 15453
imp 15454 89
all 15455
imp 15456 89
imp 15457 89
imp 15452 15458
imp 15459 89
imp 15460 89
imp 15261 15461
imp 15462 89
imp 15463 89
imp 1182 15464
imp 15465 89
imp 15466 89
all 15467
imp 15468 89
imp 15469 89
all 15470
imp 15471 89
imp 15445 15472
imp 1681 12670
all 15474
all 15475
* 127 3273
s 15477
+ 15478 1
= 15479 1690
imp 15480 89
all 15481
imp 15482 89
+ 1695 15477
= 17 15484
imp 15485 89
all 15486
imp 15487 89
imp 15488 89
imp 15483 15489
imp 15490 89
imp 15491 89
imp 15476 15492
imp 15493 89
imp 15494 89
imp 1182 15495
imp 15496 89
imp 15497 89
all 15498
imp 15499 89
imp 15500 89
all 15501
imp 15502 89
imp 12684 15503
all 15504
spec 1718 5211 3233
spec 15505 142 15506
spec 15473 59 15507
= 883 11783
imp 15509 89
all 15510
imp 15511 89
+ 11788 142
= 17 15513
imp 15514 89
all 15515
imp 15516 89
imp 15517 89
imp 15512 15518
imp 15519 89
imp 15520 89
imp 11781 15521
imp 15522 89
imp 15523 89
imp 1182 15524
imp 15525 89
imp 15526 89
all 15527
imp 15528 89
imp 15529 89
all 15530
imp 15531 89
= 8051 11895
imp 15533 89
all 15534
imp 15535 89
+ 11900 254
= 17 15537
imp 15538 89
all 15539
imp 15540 89
imp 15541 89
imp 15536 15542
imp 15543 89
imp 15544 89
imp 11892 15545
imp 15546 89
imp 15547 89
imp 1182 15548
imp 15549 89
imp 15550 89
all 15551
imp 15552 89
imp 15553 89
all 15554
imp 15555 89
= 10167 11895
imp 15557 89
all 15558
imp 15559 89
+ 11900 586
= 17 15561
imp 15562 89
all 15563
imp 15564 89
imp 15565 89
imp 15560 15566
imp 15567 89
imp 15568 89
imp 13869 15569
imp 15570 89
imp 15571 89
imp 1182 15572
imp 15573 89
imp 15574 89
all 15575
imp 15576 89
imp 15577 89
all 15578
imp 15579 89
imp 11947 15580
imp 15556 15581
imp 11991 12670
all 15583
all 15584
= 1921 12013
imp 15586 89
all 15587
imp 15588 89
+ 12018 643
= 17 15590
imp 15591 89
all 15592
imp 15593 89
imp 15594 89
imp 15589 15595
imp 15596 89
imp 15597 89
imp 15585 15598
imp 15599 89
imp 15600 89
imp 1182 15601
imp 15602 89
imp 15603 89
all 15604
imp 15605 89
imp 15606 89
all 15607
imp 15608 89
imp 12065 15609
imp 12038 15610
all 15611
spec 15612 5 3233
spec 15582 1 15613
mp 15532 15614 3233
mp 11835 15615 3233
mp 15434 15508 15616
subst 15289 15290 556 15410 15617
intro 15618
mp 15043 3233 3233
intro 15620
intro 15621
mp 15150 3233 15622
intro 15623
dne 15624
mp 15043 15619 15625
intro 15626
mp 11835 3233 3233
intro 15628
intro 15629
mp 15150 3233 15630
intro 15631
dne 15632
mp 11835 15627 15633
intro 15634
mp 15151 15635 3233
mp 15253 3233 15636
intro 15637
gen 15638
mp 15153 15224 15639
intro 15640
dne 15641
intro 15642
mp 15045 3233 15622
intro 15644
dne 15645
mp 15043 15643 15646
intro 15647
mp 15041 3233 3233
intro 15649
intro 15650
mp 15045 3233 15651
intro 15652
dne 15653
mp 15041 15648 15654
intro 15655
mp 15046 15656 3233
mp 15149 3233 15657
intro 15658
gen 15659
mp 15048 15120 15660
intro 15661
dne 15662
intro 15663
intro 15664
gen 15665
gen 15666
intro 15667
gen 15668
mp 14880 15030 15669
gen 15670
gen 15671
mp 1952 14785 15672
intro 15673
= 17 10244
imp 15675 89
imp 2303 15676
imp 15677 89
imp 15678 89
all 15679
imp 15680 89
= 127 15042
imp 15682 89
imp 11835 15683
imp 15684 89
imp 15685 89
all 15686
imp 15687 89
s 9173
= 7 15689
imp 15690 89
all 15691
imp 15692 89
* 1 15689
+ 15694 5
= 127 15695
imp 15696 89
all 15697
imp 15698 89
imp 15699 89
imp 15693 15700
imp 15701 89
imp 15702 89
all 15703
= 254 1194
imp 15705 89
all 15706
imp 15707 89
imp 15708 89
imp 1192 15709
imp 15710 89
imp 15711 89
all 15712
imp 15713 89
all 15714
spec 1289 5 3233
spec 15715 1 15716
spec 1287 127 15717
= 142 15084
imp 15719 89
imp 11947 15720
imp 15721 89
imp 15722 89
all 15723
imp 15724 89
spec 15723 1 3233
= 142 1175
imp 15727 89
all 15728
imp 15729 89
imp 15730 89
imp 1173 15731
imp 15732 89
= 412 1194
imp 15734 89
all 15735
imp 15736 89
imp 15737 89
imp 1192 15738
imp 15739 89
= 412 1864
imp 15741 89
all 15742
imp 15743 89
imp 15744 89
imp 1863 15745
imp 15746 89
imp 15740 15747
imp 2229 15748
all 15749
all 15750
= 184 2251
imp 15752 89
all 15753
imp 15754 89
+ 2256 17
= 142 15756
imp 15757 89
all 15758
imp 15759 89
imp 15760 89
imp 15755 15761
imp 15762 89
imp 15763 89
imp 15751 15764
imp 15765 89
imp 15766 89
imp 15733 15767
imp 15768 89
imp 15769 89
all 15770
imp 15771 89
spec 11833 17 3233
= 1135 10040
imp 15774 89
all 15775
imp 15776 89
* 1 10040
+ 15778 51
= 127 15779
imp 15780 89
all 15781
imp 15782 89
imp 15783 89
imp 15777 15784
imp 15785 89
* 1205 142
s 15787
= 1801 15788
imp 15789 89
all 15790
imp 15791 89
* 1 15788
+ 15793 1799
= 254 15794
imp 15795 89
all 15796
imp 15797 89
imp 15798 89
imp 15792 15799
imp 15800 89
imp 1635 15801
imp 1798 15802
all 15803
all 15804
imp 15805 15703
imp 15806 89
imp 15807 89
imp 15786 15808
imp 15809 89
spec 15770 5 3233
mp 15786 3233 3233
= 904 11893
imp 15813 89
all 15814
imp 15815 89
= 7 1318
imp 15817 89
all 15818
imp 15819 89
* 1 1318
+ 15821 5
= 412 15822
imp 15823 89
all 15824
imp 15825 89
imp 15826 89
imp 15820 15827
imp 15828 89
* 2578 254
s 15830
= 1859 15831
imp 15832 89
all 15833
imp 15834 89
* 1 15831
+ 15836 1857
= 412 15837
imp 15838 89
all 15839
imp 15840 89
imp 15841 89
imp 15835 15842
imp 15843 89
imp 15829 15844
imp 15816 15845
* 1205 412
s 15847
= 2233 15848
imp 15849 89
all 15850
imp 15851 89
* 1 15848
+ 15853 2231
= 431 15854
imp 15855 89
all 15856
imp 15857 89
imp 15858 89
imp 15852 15859
imp 15860 89
imp 1444 15861
imp 15184 15862
all 15863
spec 15864 5 3233
spec 15846 1 15865
= 13105 10472
imp 15867 89
all 15868
imp 15869 89
imp 13312 9073
imp 8097 15871
spec 9289 412 9290
spec 15872 1677 15873
mp 1798 15874 3233
spec 117 412 3233
mp 15870 15875 15876
mp 14789 15866 15877
mp 1635 15878 3233
intro 15879
intro 15880
gen 15881
gen 15882
mp 15805 3233 15883
mp 15702 15884 3233
intro 15885
mp 15807 15812 15886
intro 15887
mp 15810 15811 15888
intro 15889
mp 15772 15773 15890
intro 15891
mp 11835 3233 15892
* 14793 17
s 15894
= 1727 15895
imp 15896 89
all 15897
imp 15898 89
* 1 15895
+ 15900 1725
= 127 15901
imp 15902 89
all 15903
imp 15904 89
imp 15905 89
imp 15899 15906
imp 15907 89
= 883 15895
imp 15909 89
all 15910
imp 15911 89
+ 15900 142
= 127 15913
imp 15914 89
all 15915
imp 15916 89
imp 15917 89
imp 15912 15918
imp 15919 89
* 15056 127
s 15921
= 8051 15922
imp 15923 89
all 15924
imp 15925 89
* 1 15922
+ 15927 254
= 142 15928
imp 15929 89
all 15930
imp 15931 89
imp 15932 89
imp 15926 15933
imp 15934 89
= 7 15922
imp 15936 89
all 15937
imp 15938 89
+ 15927 5
= 142 15940
imp 15941 89
all 15942
imp 15943 89
imp 15944 89
imp 15939 15945
imp 15946 89
imp 15947 8066
imp 15935 15948
* 15188 142
s 15950
= 184 15951
imp 15952 89
all 15953
imp 15954 89
* 1 15951
+ 15956 17
= 254 15957
imp 15958 89
all 15959
imp 15960 89
imp 15961 89
imp 15955 15962
imp 15963 89
= 7 15951
imp 15965 89
all 15966
imp 15967 89
+ 15956 5
= 254 15969
imp 15970 89
all 15971
imp 15972 89
imp 15973 89
imp 15968 15974
imp 15975 89
imp 15976 119
imp 15964 15977
all 15978
= 184 1318
imp 15980 89
all 15981
imp 15982 89
+ 15821 17
= 412 15984
imp 15985 89
all 15986
imp 15987 89
imp 15988 89
imp 15983 15989
imp 15990 89
imp 15829 119
imp 15991 15992
all 15993
all 15994
= 431 1388
imp 15996 89
all 15997
imp 15998 89
imp 15999 89
imp 1386 16000
imp 16001 89
= 431 1508
imp 16003 89
all 16004
imp 16005 89
imp 16006 89
imp 1507 16007
imp 16008 89
imp 16009 119
imp 16002 16010
all 16011
all 16012
all 16013
spec 1521 17 3233
spec 16014 5 16015
spec 15995 882 16016
spec 15979 127 16017
spec 15949 15042 16018
mp 15920 16019 3233
= 8051 884
imp 16021 89
all 16022
imp 16023 89
= 8072 1677
imp 16025 89
all 16026
imp 16027 89
* 1677 127
s 16029
= 7 16030
imp 16031 89
all 16032
imp 16033 89
* 1 16030
+ 16035 5
= 142 16036
imp 16037 89
all 16038
imp 16039 89
imp 16040 89
imp 16034 16041
imp 16042 89
= 1648 15922
imp 16044 89
all 16045
imp 16046 89
+ 15927 1646
= 142 16048
imp 16049 89
all 16050
imp 16051 89
imp 16052 89
imp 16047 16053
imp 16054 89
imp 16043 16055
imp 16028 16056
imp 14789 15802
all 16058
spec 16059 142 3233
spec 16057 1 16060
spec 107 882 3233
mp 16024 16061 16062
mp 15702 16063 3233
mp 15908 16020 16064
mp 15682 15893 16065
intro 16066
mp 15685 15726 16067
intro 16068
mp 15725 3233 16069
intro 16070
gen 16071
mp 15704 15718 16072
intro 16073
dne 16074
intro 16075
mp 1782 3233 3233
intro 16077
intro 16078
mp 1784 3233 16079
intro 16080
dne 16081
mp 1782 16076 16082
intro 16083
mp 1684 3233 3233
intro 16085
intro 16086
mp 1784 3233 16087
intro 16088
dne 16089
mp 1684 16084 16090
intro 16091
mp 1785 3233 3233
intro 16093
intro 16094
mp 1787 3233 16095
intro 16096
dne 16097
mp 1785 16092 16098
intro 16099
mp 1182 3233 3233
intro 16101
intro 16102
mp 1787 3233 16103
intro 16104
dne 16105
mp 1182 16100 16106
intro 16107
mp 1788 16108 3233
mp 15688 3233 16109
intro 16110
gen 16111
mp 1790 3233 16112
intro 16113
dne 16114
mp 15681 3233 16115
intro 16116
gen 16117
mp 1793 3233 16118
intro 16119
dne 16120
intro 16121
gen 16122
gen 16123
gen 16124
mp 1856 15674 16125
intro 16126
= 883 10040
imp 16128 89
all 16129
imp 16130 89
+ 15778 142
= 127 16132
imp 16133 89
all 16134
imp 16135 89
imp 16136 89
imp 16131 16137
imp 16138 89
= 7 10040
imp 16140 89
all 16141
imp 16142 89
+ 15778 5
= 127 16144
imp 16145 89
all 16146
imp 16147 89
imp 16148 89
imp 16143 16149
imp 16150 89
imp 16151 13581
imp 16139 16152
= 184 10104
imp 16154 89
all 16155
imp 16156 89
* 1 10104
+ 16158 17
= 142 16159
imp 16160 89
all 16161
imp 16162 89
imp 16163 89
imp 16157 16164
imp 16165 89
= 7 10104
imp 16167 89
all 16168
imp 16169 89
+ 16158 5
= 142 16171
imp 16172 89
all 16173
imp 16174 89
imp 16175 89
imp 16170 16176
imp 16177 89
imp 16178 119
imp 16166 16179
all 16180
= 412 1388
imp 16182 89
all 16183
imp 16184 89
imp 16185 89
imp 1386 16186
imp 16187 89
= 412 1508
imp 16189 89
all 16190
imp 16191 89
imp 16192 89
imp 1507 16193
imp 16194 89
imp 16195 119
imp 16188 16196
all 16197
all 16198
all 16199
spec 1521 5 3233
spec 16200 1 16201
spec 1519 0 16202
spec 16181 17 16203
spec 16153 51 16204
mp 1755 16205 3233
mp 1182 16206 3233
intro 16207
mp 1755 3233 3233
intro 16209
intro 16210
mp 1757 3233 16211
intro 16212
dne 16213
mp 1755 16208 16214
intro 16215
mp 1743 3233 3233
intro 16217
intro 16218
mp 1757 3233 16219
intro 16220
dne 16221
mp 1743 16216 16222
intro 16223
mp 1758 3233 3233
intro 16225
intro 16226
mp 1760 3233 16227
intro 16228
dne 16229
mp 1758 16224 16230
intro 16231
mp 1760 3233 16103
intro 16233
dne 16234
mp 1182 16232 16235
intro 16236
mp 1761 16237 3233
mp 2438 3233 16238
intro 16239
gen 16240
mp 1763 3233 16241
intro 16242
dne 16243
mp 446 3233 16244
intro 16245
gen 16246
mp 1766 3233 16247
intro 16248
dne 16249
intro 16250
gen 16251
gen 16252
mp 1770 16127 16253
intro 16254
imp 1794 89
all 16256
imp 16257 89
imp 1722 16258
all 16259
imp 1767 89
all 16261
imp 16262 89
ind 1722
spec 16261 51 3233
spec 1236 1 3233
mp 1236 16265 16266
intro 16267
mp 16263 16264 16268
imp 14847 89
all 16270
imp 16271 89
spec 16270 9354 3233
* 127 412
s 16274
+ 16275 1
= 16276 14795
imp 16277 89
all 16278
imp 16279 89
+ 14800 16274
= 17 16281
imp 16282 89
all 16283
imp 16284 89
imp 16285 89
imp 16280 16286
imp 16287 89
imp 16288 89
imp 14823 16289
imp 16290 89
imp 16291 89
imp 1182 16292
imp 16293 89
imp 16294 89
all 16295
imp 16296 89
imp 16297 89
all 16298
imp 16299 89
imp 1844 16300
imp 1681 1872
all 16302
all 16303
* 127 431
s 16305
+ 16306 1
= 16307 1690
imp 16308 89
all 16309
imp 16310 89
+ 1695 16305
= 17 16312
imp 16313 89
all 16314
imp 16315 89
imp 16316 89
imp 16311 16317
imp 16318 89
imp 16319 89
imp 16304 16320
imp 16321 89
imp 16322 89
imp 1182 16323
imp 16324 89
imp 16325 89
all 16326
imp 16327 89
imp 16328 89
all 16329
imp 16330 89
imp 2149 16331
all 16332
spec 1718 17 3233
spec 16333 5 16334
spec 16301 1 16335
mp 1676 16336 3233
mp 1715 16273 16337
intro 16338
mp 16272 3233 16339
intro 16340
gen 16341
mp 1721 3233 16342
intro 16343
dne 16344
intro 16345
gen 16346
mp 16260 16269 16347
gen 16348
mp 1724 16255 16349
intro 16350
* 142 412
s 16352
+ 16353 1
= 16354 14795
imp 16355 89
all 16356
imp 16357 89
+ 14800 16352
= 17 16359
imp 16360 89
all 16361
imp 16362 89
imp 16363 89
imp 16358 16364
imp 16365 89
imp 16366 89
imp 14823 16367
imp 16368 89
imp 16369 89
imp 1182 16370
imp 16371 89
imp 16372 89
all 16373
imp 16374 89
imp 16375 89
all 16376
imp 16377 89
* 254 431
s 16379
+ 16380 1
= 16381 15058
imp 16382 89
all 16383
imp 16384 89
+ 15063 16379
= 17 16386
imp 16387 89
all 16388
imp 16389 89
imp 16390 89
imp 16385 16391
imp 16392 89
imp 16393 89
imp 15156 16394
imp 16395 89
imp 16396 89
imp 1182 16397
imp 16398 89
imp 16399 89
all 16400
imp 16401 89
imp 16402 89
all 16403
imp 16404 89
= 7 1315
imp 16406 89
all 16407
imp 16408 89
* 1 1315
+ 16410 5
= 412 16411
imp 16412 89
all 16413
imp 16414 89
imp 16415 89
imp 16409 16416
imp 16417 89
imp 16418 1201
imp 15052 16419
all 16420
all 16421
imp 16422 89
imp 16393 16423
imp 16424 89
imp 16425 89
all 16426
imp 16427 89
imp 16428 89
all 16429
imp 1444 1201
imp 15184 16431
all 16432
all 16433
imp 16434 89
imp 15203 16435
imp 16436 89
imp 16437 89
all 16438
imp 16439 89
imp 16440 89
all 16441
imp 16442 89
= 604 1581
imp 16444 89
all 16445
imp 16446 89
imp 16447 89
imp 1579 16448
imp 16449 89
imp 16450 1201
imp 1573 16451
all 16452
all 16453
imp 16454 89
imp 1569 16455
imp 16456 89
imp 16457 89
all 16458
imp 16459 89
imp 16460 89
all 16461
imp 16462 89
all 16463
all 16464
spec 1604 5 3233
spec 16465 1 16466
spec 1602 689 16467
spec 16443 570 16468
* 412 603
s 16470
+ 16471 1
= 16472 15190
imp 16473 89
all 16474
imp 16475 89
+ 15195 16470
= 17 16477
imp 16478 89
all 16479
imp 16480 89
imp 16481 89
imp 16476 16482
imp 16483 89
imp 16484 89
imp 15187 16485
imp 16486 89
imp 16487 89
imp 1182 16488
imp 16489 89
imp 16490 89
all 16491
imp 16492 89
imp 16493 89
all 16494
imp 16495 89
imp 15258 11778
all 16497
all 16498
* 431 604
s 16500
+ 16501 1
= 16502 15264
imp 16503 89
all 16504
imp 16505 89
+ 15269 16500
= 17 16507
imp 16508 89
all 16509
imp 16510 89
imp 16511 89
imp 16506 16512
imp 16513 89
imp 16514 89
imp 16499 16515
imp 16516 89
imp 16517 89
imp 1182 16518
imp 16519 89
imp 16520 89
all 16521
imp 16522 89
imp 16523 89
all 16524
imp 16525 89
= 127 1175
imp 16527 89
all 16528
imp 16529 89
imp 16530 89
imp 1173 16531
imp 16532 89
= 254 2238
imp 16534 89
all 16535
imp 16536 89
imp 16537 89
imp 2237 16538
imp 16539 89
imp 15711 16540
imp 15184 16541
all 16542
all 16543
= 127 16477
imp 16545 89
all 16546
imp 16547 89
imp 16548 89
imp 16476 16549
imp 16550 89
imp 16551 89
imp 16544 16552
imp 16553 89
imp 16554 89
imp 16533 16555
imp 16556 89
imp 16557 89
all 16558
imp 16559 89
spec 16524 5 3233
spec 16558 1 3233
= 1135 10104
imp 16563 89
all 16564
imp 16565 89
+ 16158 51
= 142 16567
imp 16568 89
all 16569
imp 16570 89
imp 16571 89
imp 16566 16572
imp 16573 89
= 677 1677
imp 16575 89
all 16576
imp 16577 89
= 677 10472
imp 16579 89
all 16580
imp 16581 89
* 51 142
s 16583
= 7 16584
imp 16585 89
all 16586
imp 16587 89
* 1 16584
+ 16589 5
= 254 16590
imp 16591 89
all 16592
imp 16593 89
imp 16594 89
imp 16588 16595
imp 16596 89
imp 16597 16151
imp 16582 16598
spec 16421 0 3233
spec 16599 51 16600
spec 687 254 3233
mp 16578 16601 16602
mp 16574 16603 3233
mp 1182 3233 16604
= 5 431
imp 16606 89
* 1205 254
s 16608
= 1859 16609
imp 16610 89
all 16611
imp 16612 89
* 1 16609
+ 16614 1857
= 412 16615
imp 16616 89
all 16617
imp 16618 89
imp 16619 89
imp 16613 16620
imp 16621 89
= 10552 11893
imp 16623 89
all 16624
imp 16625 89
= 2579 12011
imp 16627 89
all 16628
imp 16629 89
* 2578 412
s 16631
= 7 16632
imp 16633 89
all 16634
imp 16635 89
* 1 16632
+ 16637 5
= 431 16638
imp 16639 89
all 16640
imp 16641 89
imp 16642 89
imp 16636 16643
imp 16644 89
* 2578 142
s 16646
= 7 16647
imp 16648 89
all 16649
imp 16650 89
* 1 16647
+ 16652 5
= 254 16653
imp 16654 89
all 16655
imp 16656 89
imp 16657 89
imp 16651 16658
imp 16659 89
imp 16645 16660
imp 16630 16661
* 1 603
imp 1588 16418
imp 15258 16664
all 16665
spec 16666 6 3233
spec 16662 16663 16667
= 2579 6
imp 16669 89
all 16670
imp 16671 89
imp 9073 16672
spec 190 6 3233
spec 16673 431 16674
mp 2229 16675 3233
mp 16626 16668 16676
* 689 412
s 16678
= 7 16679
imp 16680 89
all 16681
imp 16682 89
* 1 16679
+ 16684 5
= 431 16685
imp 16686 89
all 16687
imp 16688 89
imp 16689 89
imp 16683 16690
imp 16691 89
= 2233 16632
imp 16693 89
all 16694
imp 16695 89
+ 16637 2231
= 431 16697
imp 16698 89
all 16699
imp 16700 89
imp 16701 89
imp 16696 16702
imp 16703 89
imp 16692 16704
imp 8123 16705
* 1205 431
s 16707
= 11765 16708
imp 16709 89
all 16710
imp 16711 89
* 1 16708
+ 16713 11763
= 603 16714
imp 16715 89
all 16716
imp 16717 89
imp 16718 89
imp 16712 16719
imp 16720 89
imp 1588 16721
imp 11873 16722
all 16723
spec 16724 5 3233
spec 16706 1 16725
mp 2229 16726 3233
all 16666
s 3051
= 184 16729
imp 16730 89
all 16731
imp 16732 89
imp 16733 1621
all 16734
all 16735
= 904 12011
imp 16737 89
all 16738
imp 16739 89
imp 1515 16692
imp 16740 16741
imp 16736 16742
s 3056
= 184 16744
imp 16745 89
all 16746
imp 16747 89
* 183 604
s 16749
= 7 16750
imp 16751 89
all 16752
imp 16753 89
* 1 16750
+ 16755 5
= 2230 16756
imp 16757 89
all 16758
imp 16759 89
imp 16760 89
imp 16754 16761
imp 16762 89
imp 16763 1588
imp 16748 16764
all 16765
all 16766
imp 16418 1588
imp 15258 16768
imp 16767 16769
all 16770
* 183 2230
s 16772
= 7 16773
imp 16774 89
all 16775
imp 16776 89
* 1 16773
+ 16778 5
= 3051 16779
imp 16780 89
all 16781
imp 16782 89
imp 16783 89
imp 16777 16784
imp 16785 89
imp 16786 1620
imp 1429 16787
all 16788
all 16789
imp 1444 1620
imp 1628 16791
imp 16790 16792
all 16793
all 16794
* 183 3051
s 16796
= 7 16797
imp 16798 89
all 16799
imp 16800 89
* 1 16797
+ 16802 5
= 3056 16803
imp 16804 89
all 16805
imp 16806 89
imp 16807 89
imp 16801 16808
imp 16809 89
= 2230 1437
imp 16811 89
all 16812
imp 16813 89
imp 16814 89
imp 1435 16815
imp 16816 89
imp 16810 16817
imp 1429 16818
all 16819
all 16820
= 603 1534
imp 16822 89
all 16823
imp 16824 89
imp 16825 89
imp 1532 16826
imp 16827 89
imp 16828 16763
imp 1628 16829
imp 16821 16830
all 16831
all 16832
all 16833
* 183 3056
s 16835
= 7 16836
imp 16837 89
all 16838
imp 16839 89
* 1 16836
+ 16841 5
= 3113 16842
imp 16843 89
all 16844
imp 16845 89
imp 16846 89
imp 16840 16847
imp 16848 89
imp 16849 1444
imp 1429 16850
all 16851
all 16852
imp 1635 16786
imp 1628 16854
imp 16853 16855
all 16856
all 16857
all 16858
all 16859
= 3290 1613
imp 16861 89
all 16862
imp 16863 89
imp 16864 89
imp 1611 16865
imp 16866 89
imp 16867 1444
imp 1429 16868
all 16869
all 16870
= 3056 1437
imp 16872 89
all 16873
imp 16874 89
imp 16875 89
imp 1435 16876
imp 16877 89
imp 1635 16878
imp 1628 16879
imp 16871 16880
all 16881
all 16882
all 16883
all 16884
all 16885
spec 1644 254 3233
spec 16886 142 16887
spec 16860 127 16888
spec 16834 17 16889
spec 16795 10472 16890
spec 16771 5 16891
spec 16743 1 16892
mp 16728 16893 3233
mp 15052 16894 3233
mp 1201 16895 3233
mp 16418 16727 16896
mp 16622 16677 16897
intro 16898
= 25 603
imp 16900 89
all 16901
imp 16902 89
imp 925 9073
imp 136 16904
spec 225 5 3233
spec 16905 431 16906
imp 9296 136
spec 778 5 3233
spec 16908 431 16909
mp 15052 16910 3233
mp 16903 16907 16911
mp 16607 16912 3233
mp 2229 16899 16913
mp 1871 3233 16914
intro 16915
* 17 2230
s 16917
+ 16918 1
* 10618 142
s 16920
= 16919 16921
imp 16922 89
all 16923
imp 16924 89
* 1 16921
+ 16926 16917
= 254 16927
imp 16928 89
all 16929
imp 16930 89
imp 16931 89
imp 16925 16932
imp 16933 89
subst 750 5 431 3233 5221
s 12011
* 16936 142
s 16937
= 2233 16938
imp 16939 89
all 16940
imp 16941 89
* 1 16938
+ 16943 2231
= 254 16944
imp 16945 89
all 16946
imp 16947 89
imp 16948 89
imp 16942 16949
imp 16950 89
* 11893 127
s 16952
= 7 16953
imp 16954 89
all 16955
imp 16956 89
* 1 16953
+ 16958 5
= 142 16959
imp 16960 89
all 16961
imp 16962 89
imp 16963 89
imp 16957 16964
imp 16965 89
= 10473 16953
imp 16967 89
all 16968
imp 16969 89
+ 16958 431
= 142 16971
imp 16972 89
all 16973
imp 16974 89
imp 16975 89
imp 16970 16976
imp 16977 89
+ 11893 1
* 12011 142
s 16980
= 16979 16981
imp 16982 89
all 16983
imp 16984 89
* 1 16981
+ 16986 603
= 254 16987
imp 16988 89
all 16989
imp 16990 89
imp 16991 89
imp 16985 16992
imp 16993 89
= 7 16981
imp 16995 89
all 16996
imp 16997 89
+ 16986 5
= 254 16999
imp 17000 89
all 17001
imp 17002 89
imp 17003 89
imp 16998 17004
imp 17005 89
imp 17006 13534
imp 16994 17007
* 15254 254
s 17009
= 184 17010
imp 17011 89
all 17012
imp 17013 89
* 1 17010
+ 17015 17
= 412 17016
imp 17017 89
all 17018
imp 17019 89
imp 17020 89
imp 17014 17021
imp 17022 89
= 7 17010
imp 17024 89
all 17025
imp 17026 89
+ 17015 5
= 412 17028
imp 17029 89
all 17030
imp 17031 89
imp 17032 89
imp 17027 17033
imp 17034 89
imp 17035 119
imp 17023 17036
all 17037
= 184 16679
imp 17039 89
all 17040
imp 17041 89
+ 16684 17
= 431 17043
imp 17044 89
all 17045
imp 17046 89
imp 17047 89
imp 17042 17048
imp 17049 89
imp 16692 119
imp 17050 17051
all 17052
all 17053
= 603 1388
imp 17055 89
all 17056
imp 17057 89
imp 17058 89
imp 1386 17059
imp 17060 89
= 603 1508
imp 17062 89
all 17063
imp 17064 89
imp 17065 89
imp 1507 17066
imp 17067 89
imp 17068 119
imp 17061 17069
all 17070
all 17071
all 17072
spec 1521 127 3233
spec 17073 17 17074
spec 17054 431 17075
spec 17038 412 17076
spec 17008 1 17077
* 11893 254
s 17079
= 10473 17080
imp 17081 89
all 17082
imp 17083 89
* 1 17080
+ 17085 431
= 412 17086
imp 17087 89
all 17088
imp 17089 89
imp 17090 89
imp 17084 17091
imp 17092 89
= 16979 11893
imp 17094 89
all 17095
imp 17096 89
+ 12011 1
= 17098 12011
imp 17099 89
all 17100
imp 17101 89
* 12011 412
s 17103
= 7 17104
imp 17105 89
all 17106
imp 17107 89
* 1 17104
+ 17109 5
= 431 17110
imp 17111 89
all 17112
imp 17113 89
imp 17114 89
imp 17108 17115
imp 17116 89
imp 17117 17006
imp 17102 17118
spec 16666 431 3233
spec 17119 412 17120
spec 107 10472 3233
mp 17097 17121 17122
mp 17093 17123 3233
mp 16978 17078 17124
= 184 1351
imp 17126 89
all 17127
imp 17128 89
* 1 1351
+ 17130 17
= 254 17131
imp 17132 89
all 17133
imp 17134 89
imp 17135 89
imp 17129 17136
imp 17137 89
subst 17138 5 431 3233 3233
mp 16966 17125 17139
subst 16951 412 1 17140 3233
subst 16934 431 5 16935 17141
mp 1871 3233 17142
intro 17143
mp 16607 16916 17144
intro 17145
dne 17146
intro 17147
intro 17148
gen 17149
gen 17150
mp 15156 3233 17151
mp 16393 17152 3233
intro 17153
mp 16396 16605 17154
intro 17155
mp 16399 16562 17156
intro 17157
mp 16560 16561 17158
intro 17159
intro 17160
mp 16422 3233 3233
intro 17162
intro 17163
mp 16424 3233 17164
intro 17165
dne 17166
mp 16422 17161 17167
intro 17168
mp 16393 3233 3233
intro 17170
intro 17171
mp 16424 3233 17172
intro 17173
dne 17174
mp 16393 17169 17175
intro 17176
mp 16425 17177 3233
mp 16526 3233 17178
intro 17179
gen 17180
mp 16427 3233 17181
intro 17182
dne 17183
mp 16496 3233 17184
intro 17185
gen 17186
mp 16430 16469 17187
intro 17188
dne 17189
intro 17190
mp 1569 3233 3233
intro 17192
intro 17193
mp 1666 3233 17194
intro 17195
dne 17196
mp 1569 17191 17197
intro 17198
mp 1664 3233 3233
intro 17200
intro 17201
mp 1666 3233 17202
intro 17203
dne 17204
mp 1664 17199 17205
intro 17206
mp 1667 3233 3233
intro 17208
intro 17209
mp 1669 3233 17210
intro 17211
dne 17212
mp 1667 17207 17213
intro 17214
mp 1669 3233 16103
intro 17216
dne 17217
mp 1182 17215 17218
intro 17219
mp 1670 17220 3233
mp 16405 3233 17221
intro 17222
gen 17223
mp 1672 3233 17224
intro 17225
dne 17226
mp 16378 3233 17227
intro 17228
gen 17229
mp 1675 3233 17230
intro 17231
dne 17232
intro 17233
gen 17234
gen 17235
gen 17236
mp 1719 16351 17237
intro 17238
* 689 431
s 17240
= 7 17241
imp 17242 89
all 17243
imp 17244 89
* 1 17241
+ 17246 5
= 603 17247
imp 17248 89
all 17249
imp 17250 89
imp 17251 89
imp 17245 17252
imp 17253 89
imp 17254 89
all 17255
imp 1620 89
all 17257
imp 17258 89
= 2230 1194
imp 17260 89
all 17261
imp 17262 89
imp 17263 89
imp 1192 17264
imp 17265 89
imp 17266 89
all 17267
imp 17268 89
all 17269
spec 1289 412 3233
spec 17270 254 17271
spec 17259 5 17272
= 184 17241
imp 17274 89
all 17275
imp 17276 89
+ 17246 17
= 603 17278
imp 17279 89
all 17280
imp 17281 89
imp 17282 89
imp 17277 17283
imp 17284 89
* 882 603
s 17286
= 7 17287
imp 17288 89
all 17289
imp 17290 89
* 1 17287
+ 17292 5
= 604 17293
imp 17294 89
all 17295
imp 17296 89
imp 17297 89
imp 17291 17298
imp 17299 89
* 882 412
s 17301
= 184 17302
imp 17303 89
all 17304
imp 17305 89
* 1 17302
+ 17307 17
= 431 17308
imp 17309 89
all 17310
imp 17311 89
imp 17312 89
imp 17306 17313
imp 17314 89
= 7 17302
imp 17316 89
all 17317
imp 17318 89
+ 17307 5
= 431 17320
imp 17321 89
all 17322
imp 17323 89
imp 17324 89
imp 17319 17325
imp 17326 89
imp 17327 119
imp 17315 17328
* 884 431
s 17330
= 184 17331
imp 17332 89
all 17333
imp 17334 89
* 1 17331
+ 17336 17
= 603 17337
imp 17338 89
all 17339
imp 17340 89
imp 17341 89
imp 17335 17342
imp 17343 89
= 7 17331
imp 17345 89
all 17346
imp 17347 89
+ 17336 5
= 603 17349
imp 17350 89
all 17351
imp 17352 89
imp 17353 89
imp 17348 17354
imp 17355 89
imp 17356 119
imp 17344 17357
all 17358
* 689 603
s 17360
= 184 17361
imp 17362 89
all 17363
imp 17364 89
* 1 17361
+ 17366 17
= 604 17367
imp 17368 89
all 17369
imp 17370 89
imp 17371 89
imp 17365 17372
imp 17373 89
= 7 17361
imp 17375 89
all 17376
imp 17377 89
+ 17366 5
= 604 17379
imp 17380 89
all 17381
imp 17382 89
imp 17383 89
imp 17378 17384
imp 17385 89
imp 17386 119
imp 17374 17387
all 17388
all 17389
= 2230 1388
imp 17391 89
all 17392
imp 17393 89
imp 17394 89
imp 1386 17395
imp 17396 89
= 2230 1508
imp 17398 89
all 17399
imp 17400 89
imp 17401 89
imp 1507 17402
imp 17403 89
imp 17404 119
imp 17397 17405
all 17406
all 17407
all 17408
spec 1521 254 3233
spec 17409 142 17410
spec 17390 17 17411
spec 17359 1 17412
spec 17329 5 17413
imp 17300 17327
imp 8045 17415
imp 1573 16764
all 17417
spec 17418 17 3233
spec 17416 1 17419
mp 7734 17420 3233
mp 17254 17421 3233
mp 15829 17414 17422
mp 15991 17423 3233
subst 17300 1 5 17424 3233
mp 17285 3233 17425
intro 17426
gen 17427
mp 17256 17273 17428
intro 17429
dne 17430
intro 17431
intro 17432
intro 17433
gen 17434
gen 17435
gen 17436
gen 17437
gen 17438
gen 17439
gen 17440
mp 1645 17239 17441
intro 17442
imp 1310 666
imp 681 17444
all 17445
= 14270 5
imp 17447 89
all 17448
imp 17449 89
imp 17450 89
imp 17446 17451
imp 17452 89
imp 17453 89
imp 681 17454
imp 17455 89
imp 17456 89
all 17457
+ 412 127
+ 17459 1
= 17460 5
imp 17461 89
all 17462
imp 17463 89
imp 17464 89
imp 1259 17465
imp 17466 89
imp 17467 89
imp 681 17468
imp 17469 89
imp 17470 89
all 17471
imp 17472 89
spec 1269 128 3233
spec 17473 5 17474
imp 1620 1201
imp 1798 17476
all 17477
all 17478
imp 17479 89
imp 1887 17480
imp 17481 89
imp 17482 89
all 17483
imp 17484 89
imp 17485 89
all 17486
imp 17487 89
imp 1588 1541
imp 1573 17489
all 17490
all 17491
imp 17492 89
all 17493
= 8 254
imp 17495 89
all 17496
imp 17497 89
imp 17498 666
imp 681 17499
all 17500
= 9604 5
imp 17502 89
all 17503
imp 17504 89
imp 1620 1541
imp 1798 17506
all 17507
all 17508
imp 17509 89
all 17510
imp 17511 89
imp 17505 17512
imp 17501 17513
imp 681 17514
= 13105 5
imp 17516 89
all 17517
imp 17518 89
imp 16763 1541
imp 1429 17520
all 17521
all 17522
imp 17523 89
all 17524
imp 17525 89
imp 17519 17526
imp 1259 17527
imp 681 17528
all 17529
= 3051 1437
imp 17531 89
all 17532
imp 17533 89
imp 17534 89
imp 1435 17535
imp 17536 89
imp 17537 1541
imp 1429 17538
all 17539
all 17540
imp 17541 89
all 17542
imp 17543 89
imp 13312 17544
imp 1259 17545
imp 681 17546
all 17547
all 17548
spec 1554 142 3233
spec 17549 127 17550
spec 17530 17 17551
spec 17515 1 17552
mp 681 17553 3233
mp 17446 17554 3233
= 9495 14269
imp 17556 89
all 17557
imp 17558 89
= 9604 17459
imp 17560 89
all 17561
imp 17562 89
imp 17464 17505
imp 17563 17564
= 13105 17
imp 17566 89
all 17567
imp 17568 89
imp 123 17519
imp 17569 17570
all 17571
spec 140 142 3233
spec 17572 14262 17573
spec 17565 1 17574
= 14262 14262
spec 17557 5 3233
refl 14262
law 17578
mp 17576 17577 17579
intro 17580
mp 17559 17575 17581
mp 17450 17582 3233
mp 14261 17555 17583
= 8051 2251
imp 17585 89
all 17586
imp 17587 89
+ 2256 254
= 17 17589
imp 17590 89
all 17591
imp 17592 89
imp 17593 89
imp 17588 17594
imp 17595 89
imp 16763 1201
imp 2229 17597
all 17598
all 17599
imp 17600 89
imp 17596 17601
imp 17602 89
imp 17603 89
all 17604
imp 17605 89
imp 17606 89
all 17607
imp 17608 89
s 10168
= 883 17610
imp 17611 89
all 17612
imp 17613 89
* 1 17610
+ 17615 142
= 5 17616
imp 17617 89
all 17618
imp 17619 89
imp 17620 89
imp 17614 17621
imp 17622 89
= 142 16411
imp 17624 89
all 17625
imp 17626 89
imp 17627 89
imp 16409 17628
imp 17629 89
= 127 16411
imp 17631 89
all 17632
imp 17633 89
imp 17634 89
imp 16409 17635
imp 17636 89
imp 17630 17637
imp 1798 17638
all 17639
all 17640
imp 17641 89
imp 17623 17642
imp 17643 89
imp 17644 89
all 17645
imp 17498 783
imp 681 17647
all 17648
= 8 412
imp 17650 89
all 17651
imp 17652 89
imp 17653 787
imp 681 17654
all 17655
* 1677 142
s 17657
= 184 17658
imp 17659 89
all 17660
imp 17661 89
* 1 17658
+ 17663 17
= 5 17664
imp 17665 89
all 17666
imp 17667 89
imp 17668 89
imp 17662 17669
imp 17670 89
= 254 1437
imp 17672 89
all 17673
imp 17674 89
imp 17675 89
imp 1435 17676
imp 17677 89
imp 17678 1451
imp 2229 17679
all 17680
all 17681
imp 17682 89
imp 17671 17683
imp 17684 89
imp 17685 89
all 17686
imp 17687 89
imp 1256 17688
imp 17656 17689
imp 732 17690
imp 1256 823
imp 681 17692
all 17693
= 5 15984
imp 17695 89
all 17696
imp 17697 89
imp 17698 89
imp 15983 17699
imp 17700 89
= 412 1581
imp 17702 89
all 17703
imp 17704 89
imp 17705 89
imp 1579 17706
imp 17707 89
= 127 1581
imp 17709 89
all 17710
imp 17711 89
imp 17712 89
imp 1579 17713
imp 17714 89
imp 17708 17715
imp 1429 17716
all 17717
all 17718
imp 17719 89
imp 17701 17720
imp 17721 89
imp 17722 89
all 17723
imp 17724 89
imp 1310 17725
imp 17694 17726
imp 967 17727
all 17728
spec 1467 1 3233
spec 1466 5 17730
spec 17729 127 17731
spec 17691 17 17732
mp 755 17733 3233
mp 17649 17734 3233
= 17460 17
imp 17736 89
all 17737
imp 17738 89
= 128 17459
imp 17740 89
all 17741
imp 17742 89
= 143 607
imp 17744 89
all 17745
imp 17746 89
+ 607 1
= 17748 5
imp 17749 89
all 17750
imp 17751 89
imp 17752 1526
imp 17747 17753
spec 14563 14269 14564
spec 17754 5 17755
= 14168 14269
spec 17741 254 3233
spec 13286 254 13287
mp 17757 17758 17759
intro 17760
mp 17743 17756 17761
mp 17739 17762 3233
mp 132 17735 17763
= 8072 11783
imp 17765 89
all 17766
imp 17767 89
+ 11788 412
= 17 17769
imp 17770 89
all 17771
imp 17772 89
imp 17773 89
imp 17768 17774
imp 17775 89
imp 16786 1201
imp 11762 17777
all 17778
all 17779
imp 17780 89
imp 17776 17781
imp 17782 89
imp 17783 89
all 17784
imp 17785 89
imp 17786 89
all 17787
imp 17788 89
spec 17787 1 3233
imp 1620 17637
imp 1798 17791
all 17792
all 17793
imp 17794 89
imp 17623 17795
imp 17796 89
spec 17604 17 3233
mp 17623 3233 3233
= 254 16685
imp 17800 89
all 17801
imp 17802 89
imp 17803 89
imp 16683 17804
imp 17805 89
= 142 16685
imp 17807 89
all 17808
imp 17809 89
imp 17810 89
imp 16683 17811
imp 17812 89
imp 17806 17813
imp 8097 17814
= 254 1581
imp 17816 89
all 17817
imp 17818 89
imp 17819 89
imp 1579 17820
imp 17821 89
imp 17708 17822
imp 11762 17823
all 17824
spec 17825 5 3233
spec 17815 1 17826
mp 1798 17827 3233
* 689 604
s 17829
= 7 17830
imp 17831 89
all 17832
imp 17833 89
* 1 17830
+ 17835 5
= 2230 17836
imp 17837 89
all 17838
imp 17839 89
imp 17840 89
imp 17834 17841
imp 17842 89
imp 17843 17806
imp 8097 17844
imp 16786 17708
imp 11762 17846
all 17847
spec 17848 5 3233
spec 17845 1 17849
mp 1798 17850 3233
mp 1620 17851 3233
mp 17630 17828 17852
intro 17853
intro 17854
gen 17855
gen 17856
mp 17794 17799 17857
intro 17858
mp 17797 17798 17859
intro 17860
mp 17606 17790 17861
intro 17862
intro 17863
mp 17641 3233 3233
intro 17865
intro 17866
mp 17643 3233 17867
intro 17868
dne 17869
mp 17641 17864 17870
intro 17871
intro 17799
intro 17873
mp 17643 3233 17874
intro 17875
dne 17876
mp 17623 17872 17877
intro 17878
mp 17644 17879 3233
mp 17789 3233 17880
intro 17881
gen 17882
mp 17646 17764 17883
intro 17884
dne 17885
mp 17609 3233 17886
intro 17887
gen 17888
mp 17494 17584 17889
intro 17890
dne 17891
intro 17892
mp 17450 3233 3233
intro 17894
intro 17895
mp 17452 3233 17896
intro 17897
dne 17898
mp 17450 17893 17899
intro 17900
mp 17446 3233 3233
intro 17902
intro 17903
mp 17452 3233 17904
intro 17905
dne 17906
mp 17446 17901 17907
intro 17908
mp 17453 3233 3233
intro 17910
intro 17911
mp 17455 3233 17912
intro 17913
dne 17914
mp 17453 17909 17915
intro 17916
mp 681 3233 3233
intro 17918
intro 17919
mp 17455 3233 17920
intro 17921
dne 17922
mp 681 17917 17923
intro 17924
mp 17456 17925 3233
mp 17488 3233 17926
intro 17927
gen 17928
mp 17458 17475 17929
intro 17930
dne 17931
gen 17932
gen 17933
gen 17934
gen 17935
mp 1605 17443 17936
intro 17937
imp 1588 17637
imp 971 17939
all 17940
all 17941
imp 17942 89
all 17943
imp 17944 89
imp 1256 17945
all 17946
spec 17946 5 3233
mp 9473 17948 9520
intro 17949
= 184 882
imp 17951 89
all 17952
imp 17953 89
imp 17954 17939
all 17955
all 17956
imp 17957 89
all 17958
imp 17959 89
imp 711 17960
imp 17946 17961
all 17962
= 2 17
imp 17964 89
all 17965
imp 17966 89
imp 1186 1542
all 17968
all 17969
imp 17970 89
all 17971
imp 17972 89
imp 17967 17973
ind 17946
= 0 1194
imp 17976 89
all 17977
imp 17978 89
imp 17979 89
imp 1192 17980
imp 17981 89
imp 16418 17982
imp 1186 17983
all 17984
all 17985
spec 17971 0 3233
= 904 0
imp 17988 89
all 17989
imp 17990 89
imp 112 9073
imp 17991 17992
spec 9289 0 9290
spec 17993 5 17994
mp 1186 17995 3233
spec 112 5 3233
mp 17967 17996 17997
mp 9969 9970 17998
intro 17999
dne 18000
intro 18001
intro 18002
gen 18003
gen 18004
mp 17986 17987 18005
intro 18006
intro 18007
mp 17974 17975 18008
mp 1256 3233 3233
= 184 884
imp 18011 89
all 18012
imp 18013 89
imp 1620 1451
imp 18014 18015
all 18016
all 18017
imp 18018 89
all 18019
imp 18020 89
imp 16692 89
all 18022
imp 1588 89
all 18024
imp 18025 89
= 604 1194
imp 18027 89
all 18028
imp 18029 89
imp 18030 89
imp 1192 18031
imp 18032 89
imp 18033 89
all 18034
imp 18035 89
all 18036
spec 1289 254 3233
spec 18037 142 18038
spec 18026 5 18039
imp 16763 17715
imp 1681 18041
all 18042
all 18043
imp 18044 89
all 18045
imp 18046 89
* 882 254
s 18048
= 184 18049
imp 18050 89
all 18051
imp 18052 89
* 1 18049
+ 18054 17
= 5 18055
imp 18056 89
all 18057
imp 18058 89
imp 18059 89
imp 18053 18060
imp 18061 89
imp 17822 17715
imp 1573 18063
all 18064
all 18065
imp 18066 89
imp 18062 18067
imp 18068 89
imp 18069 89
all 18070
imp 17498 1042
imp 681 18072
all 18073
* 884 412
s 18075
= 184 18076
imp 18077 89
all 18078
imp 18079 89
* 1 18076
+ 18081 17
= 5 18082
imp 18083 89
all 18084
imp 18085 89
imp 18086 89
imp 18080 18087
imp 18088 89
= 412 1613
imp 18090 89
all 18091
imp 18092 89
imp 18093 89
imp 1611 18094
imp 18095 89
= 127 1613
imp 18097 89
all 18098
imp 18099 89
imp 18100 89
imp 1611 18101
imp 18102 89
imp 18096 18103
imp 1798 18104
all 18105
all 18106
imp 18107 89
imp 18089 18108
imp 18109 89
imp 18110 89
all 18111
imp 18112 89
imp 17498 18113
imp 18074 18114
imp 2809 18115
imp 1256 2408
imp 681 18117
all 18118
= 5 17278
imp 18120 89
all 18121
imp 18122 89
imp 18123 89
imp 17277 18124
imp 18125 89
= 431 16756
imp 18127 89
all 18128
imp 18129 89
imp 18130 89
imp 16754 18131
imp 18132 89
= 127 16756
imp 18134 89
all 18135
imp 18136 89
imp 18137 89
imp 16754 18138
imp 18139 89
imp 18133 18140
imp 1429 18141
all 18142
all 18143
imp 18144 89
imp 18126 18145
imp 18146 89
imp 18147 89
all 18148
imp 18149 89
imp 17653 18150
imp 18119 18151
imp 7801 18152
all 18153
= 603 1437
imp 18155 89
all 18156
imp 18157 89
imp 18158 89
imp 1435 18159
imp 18160 89
imp 18161 1451
imp 1429 18162
all 18163
all 18164
imp 18165 89
imp 1425 18166
imp 18167 89
imp 18168 89
all 18169
imp 18170 89
imp 1256 18171
imp 1418 18172
imp 732 18173
all 18174
all 18175
spec 1467 5 3233
spec 18176 127 18177
spec 18154 17 18178
spec 18116 1 18179
mp 967 18180 3233
= 8 431
imp 18182 89
all 18183
imp 18184 89
imp 18185 1042
imp 681 18186
spec 18187 1 3233
mp 681 18188 3233
= 143 412
imp 18190 89
all 18191
imp 18192 89
= 25 254
imp 18194 89
all 18195
imp 18196 89
imp 14261 123
imp 18197 18198
spec 140 1 3233
spec 139 127 18200
spec 18199 254 18201
mp 1310 18202 3233
mp 18193 18203 3233
mp 17653 18189 18204
intro 18205
intro 18206
gen 18207
mp 1313 18181 18208
= 13105 142
imp 18210 89
all 18211
imp 18212 89
imp 13312 123
imp 16903 18214
spec 139 412 18200
spec 18215 127 18216
* 882 431
s 18218
= 7 18219
imp 18220 89
all 18221
imp 18222 89
* 1 18219
+ 18224 5
= 603 18225
imp 18226 89
all 18227
imp 18228 89
imp 18229 89
imp 18223 18230
imp 18231 89
= 8 603
imp 18233 89
all 18234
imp 18235 89
imp 18232 18236
= 8 604
imp 18238 89
all 18239
imp 18240 89
imp 1620 18241
all 18242
= 8 2230
imp 18244 89
all 18245
imp 18246 89
imp 17266 18247
all 18248
all 18249
spec 1472 412 3233
spec 18250 254 18251
spec 18243 17 18252
spec 18237 1 18253
mp 16692 18254 3233
mp 18185 18217 18255
mp 18213 18256 3233
mp 1310 18209 18257
imp 16786 18103
imp 14789 18259
all 18260
all 18261
imp 18262 89
all 18263
imp 18264 89
spec 18263 1 3233
imp 7754 89
= 412 17379
imp 18268 89
all 18269
imp 18270 89
imp 18271 89
imp 17378 18272
imp 18273 89
= 142 17379
imp 18275 89
all 18276
imp 18277 89
imp 18278 89
imp 17378 18279
imp 18280 89
imp 18274 18281
imp 13568 18282
= 254 16756
imp 18284 89
all 18285
imp 18286 89
imp 18287 89
imp 16754 18288
imp 18289 89
imp 18133 18290
imp 2229 18291
all 18292
spec 18293 5 3233
spec 18283 1 18294
mp 1573 18295 3233
* 689 2230
s 18297
= 7 18298
imp 18299 89
all 18300
imp 18301 89
* 1 18298
+ 18303 5
= 3051 18304
imp 18305 89
all 18306
imp 18307 89
imp 18308 89
imp 18302 18309
imp 18310 89
imp 18311 18274
imp 13568 18312
imp 16810 18133
imp 2229 18314
all 18315
spec 18316 5 3233
spec 18313 1 18317
mp 1573 18318 3233
mp 16763 18319 3233
mp 17822 18296 18320
intro 18321
= 25 412
imp 18323 89
all 18324
imp 18325 89
spec 16905 254 16906
spec 16908 254 16909
mp 1681 18328 3233
mp 18326 18327 18329
mp 18267 18330 3233
mp 1573 18322 18331
mp 17715 3233 18332
intro 18333
* 6 603
s 18335
= 184 18336
imp 18337 89
all 18338
imp 18339 89
* 1 18336
+ 18341 17
= 142 18342
imp 18343 89
all 18344
imp 18345 89
imp 18346 89
imp 18340 18347
imp 18348 89
subst 750 5 254 3233 5221
* 1677 604
s 18351
= 7 18352
imp 18353 89
all 18354
imp 18355 89
* 1 18352
+ 18357 5
= 2230 18358
imp 18359 89
all 18360
imp 18361 89
imp 18362 89
imp 18356 18363
imp 18364 89
* 10472 603
s 18366
= 7 18367
imp 18368 89
all 18369
imp 18370 89
* 1 18367
+ 18372 5
= 142 18373
imp 18374 89
all 18375
imp 18376 89
imp 18377 89
imp 18371 18378
imp 18379 89
= 883 18352
imp 18381 89
all 18382
imp 18383 89
+ 18357 142
= 2230 18385
imp 18386 89
all 18387
imp 18388 89
imp 18389 89
imp 18384 18390
imp 18391 89
* 10472 2230
s 18393
= 8051 18394
imp 18395 89
all 18396
imp 18397 89
* 1 18394
+ 18399 254
= 3051 18400
imp 18401 89
all 18402
imp 18403 89
imp 18404 89
imp 18398 18405
imp 18406 89
= 7 18394
imp 18408 89
all 18409
imp 18410 89
+ 18399 5
= 3051 18412
imp 18413 89
all 18414
imp 18415 89
imp 18416 89
imp 18411 18417
imp 18418 89
imp 18419 8066
imp 18407 18420
* 11893 3051
s 18422
= 184 18423
imp 18424 89
all 18425
imp 18426 89
* 1 18423
+ 18428 17
= 3056 18429
imp 18430 89
all 18431
imp 18432 89
imp 18433 89
imp 18427 18434
imp 18435 89
= 7 18423
imp 18437 89
all 18438
imp 18439 89
+ 18428 5
= 3056 18441
imp 18442 89
all 18443
imp 18444 89
imp 18445 89
imp 18440 18446
imp 18447 89
imp 18448 119
imp 18436 18449
all 18450
* 689 3056
s 18452
= 184 18453
imp 18454 89
all 18455
imp 18456 89
* 1 18453
+ 18458 17
= 3113 18459
imp 18460 89
all 18461
imp 18462 89
imp 18463 89
imp 18457 18464
imp 18465 89
= 7 18453
imp 18467 89
all 18468
imp 18469 89
+ 18458 5
= 3113 18471
imp 18472 89
all 18473
imp 18474 89
imp 18475 89
imp 18470 18476
imp 18477 89
imp 18478 119
imp 18466 18479
all 18480
all 18481
= 3290 1388
imp 18483 89
all 18484
imp 18485 89
imp 18486 89
imp 1386 18487
imp 18488 89
= 3290 1508
imp 18490 89
all 18491
imp 18492 89
imp 18493 89
imp 1507 18494
imp 18495 89
imp 18496 119
imp 18489 18497
all 18498
all 18499
all 18500
spec 1521 604 3233
spec 18501 603 18502
spec 18482 254 18503
spec 18451 127 18504
spec 18421 1 18505
mp 18392 18506 3233
mp 18365 18507 3233
subst 18380 127 1 18508 3233
intro 18509
* 6 2230
s 18511
= 184 18512
imp 18513 89
all 18514
imp 18515 89
* 1 18512
+ 18517 17
= 3051 18518
imp 18519 89
all 18520
imp 18521 89
imp 18522 89
imp 18516 18523
imp 18524 89
refl 254
law 18526
subst 2409 254 5 18350 18527
subst 18525 5 254 18528 3233
mp 18365 18510 18529
subst 18349 254 5 18350 18530
mp 17715 3233 18531
intro 18532
mp 18267 18334 18533
intro 18534
dne 18535
intro 18536
intro 18537
gen 18538
gen 18539
mp 18044 18266 18540
intro 18541
intro 18542
mp 18066 3233 3233
intro 18544
intro 18545
mp 18068 3233 18546
intro 18547
dne 18548
mp 18066 18543 18549
intro 18550
mp 18062 3233 3233
intro 18552
intro 18553
mp 18068 3233 18554
intro 18555
dne 18556
mp 18062 18551 18557
intro 18558
mp 18069 18559 3233
mp 18265 3233 18560
intro 18561
gen 18562
mp 18071 18258 18563
intro 18564
dne 18565
mp 18047 3233 18566
intro 18567
gen 18568
mp 18023 18040 18569
intro 18570
dne 18571
mp 18021 3233 18572
intro 18573
gen 18574
mp 17944 18010 18575
intro 18576
dne 18577
intro 18578
imp 201 123
imp 10676 18580
spec 139 208 18200
spec 18581 17 18582
spec 117 1 3233
mp 117 18583 18584
mp 711 18585 3233
mp 1256 18579 18586
intro 18587
intro 18588
gen 18589
mp 17963 18009 18590
mp 17947 17950 18591
intro 18592
intro 18593
intro 18594
gen 18595
gen 18596
gen 18597
gen 18598
mp 1555 17938 18599
intro 18600
+ 1396 5
= 18602 254
imp 18603 89
all 18604
imp 18605 89
imp 18606 89
imp 1507 18607
imp 18608 89
+ 1396 17
= 18610 254
imp 18611 89
all 18612
imp 18613 89
imp 18614 89
imp 1386 18615
imp 18616 89
= 904 18049
imp 18618 89
all 18619
imp 18620 89
* 18049 1
+ 18622 127
= 18623 412
imp 18624 89
all 18625
imp 18626 89
imp 18627 89
imp 18621 18628
imp 18629 89
= 7 18049
imp 18631 89
all 18632
imp 18633 89
+ 18622 5
= 18635 412
imp 18636 89
all 18637
imp 18638 89
imp 18639 89
imp 18634 18640
imp 18641 89
imp 18642 924
imp 18630 18643
* 18076 1
+ 18645 17
= 18646 431
imp 18647 89
all 18648
imp 18649 89
imp 18650 89
imp 18080 18651
imp 18652 89
= 7 18076
imp 18654 89
all 18655
imp 18656 89
+ 18645 5
= 18658 431
imp 18659 89
all 18660
imp 18661 89
imp 18662 89
imp 18657 18663
imp 18664 89
imp 18665 119
imp 18653 18666
all 18667
= 1478 603
imp 18669 89
all 18670
imp 18671 89
imp 18672 89
imp 1477 18673
imp 18674 89
= 695 603
imp 18676 89
all 18677
imp 18678 89
imp 18679 89
imp 693 18680
imp 18681 89
imp 18682 119
imp 18675 18683
all 18684
all 18685
spec 1497 142 3233
spec 18686 1187 18687
spec 18668 5 18688
spec 18644 1 18689
+ 18054 5
= 412 18691
imp 18692 89
all 18693
imp 18694 89
imp 18695 89
imp 18634 18696
imp 18697 89
imp 18698 18642
* 1431 1
+ 18700 5
= 18701 431
imp 18702 89
all 18703
imp 18704 89
imp 18705 89
imp 1435 18706
imp 18707 89
imp 1444 18708
all 18709
= 603 1194
imp 18711 89
all 18712
imp 18713 89
imp 18714 89
imp 1192 18715
imp 18716 89
= 1272 603
imp 18718 89
all 18719
imp 18720 89
imp 18721 89
imp 1192 18722
imp 18723 89
imp 18717 18724
all 18725
all 18726
spec 1502 142 3233
spec 18727 127 18728
spec 18710 17 18729
spec 18699 5 18730
mp 1395 18731 3233
mp 18617 18690 18732
spec 18699 1 18730
mp 1515 18734 3233
mp 18609 18733 18735
intro 18736
intro 18737
gen 18738
gen 18739
gen 18740
gen 18741
gen 18742
mp 1522 18601 18743
intro 18744
mp 1192 3233 3233
intro 18746
intro 18747
mp 1200 3233 18748
intro 18749
dne 18750
mp 1192 3233 18751
mp 1198 3233 3233
intro 18753
intro 18754
mp 1200 3233 18755
intro 18756
dne 18757
spec 18612 1 3233
* 1354 5
+ 18760 17
= 18761 1
refl 142
law 18763
subst 7528 142 1194 3233 18764
= 18761 42
= 1396 1387
spec 66 1188 3233
spec 18767 1 18768
refl 1272
law 18770
subst 18766 1271 1193 18769 18771
subst 18762 1194 142 18765 18772
mp 1273 18759 18773
intro 18774
mp 18614 3233 18775
intro 18776
gen 18777
mp 1197 18758 18778
intro 18779
dne 18780
mp 1276 18752 18781
intro 18782
intro 18783
gen 18784
gen 18785
gen 18786
gen 18787
mp 1503 18745 18788
intro 18789
imp 894 89
all 18791
+ 889 17
= 890 18793
= 10413 13285
= 142 127
imp 18795 18796
+ 1 254
= 18798 13
= 254 5
imp 18799 18800
all 18801
spec 46 127 3233
spec 18802 17 18803
spec 18797 889 18804
+ 9173 142
= 18806 1
= 412 1
* 884 1
+ 18809 127
+ 9173 127
= 18810 18811
= 904 884
imp 18813 89
all 18814
imp 18815 89
= 883 1677
imp 18817 89
all 18818
imp 18819 89
+ 1818 127
= 18821 412
+ 18809 142
= 18823 412
imp 18824 219
imp 18822 18825
imp 18820 18826
= 8051 10472
imp 18828 89
all 18829
imp 18830 89
+ 2250 142
= 18832 431
* 1677 1
+ 18834 254
= 18835 431
imp 18836 219
imp 18833 18837
imp 18831 18838
all 18839
= 8072 11893
imp 18841 89
all 18842
imp 18843 89
+ 11782 254
= 18845 603
* 10472 1
+ 18847 17
= 18848 603
imp 18849 219
imp 18846 18850
imp 18844 18851
all 18852
all 18853
= 883 12011
imp 18855 89
all 18856
imp 18857 89
+ 11894 127
= 18859 604
* 11893 1
+ 18861 17
= 18862 604
imp 18863 219
imp 18860 18864
imp 18858 18865
all 18866
all 18867
all 18868
= 890 2230
= 893 2230
imp 18871 219
imp 18870 18872
imp 888 18873
all 18874
all 18875
all 18876
all 18877
spec 902 254 3233
spec 18878 142 18879
spec 18869 17 18880
spec 18854 127 18881
spec 18840 1 18882
spec 18827 5 18883
mp 18816 18884 3233
mp 894 18885 3233
mp 891 18886 3233
mp 123 14057 18887
= 8051 1677
imp 18889 89
all 18890
imp 18891 89
= 18806 412
= 18810 412
imp 18894 1256
imp 18893 18895
imp 18892 18896
= 8072 10472
imp 18898 89
all 18899
imp 18900 89
+ 2250 254
= 18902 431
+ 18834 142
= 18904 431
imp 18905 219
imp 18903 18906
imp 18901 18907
all 18908
= 10473 11893
imp 18910 89
all 18911
imp 18912 89
+ 11782 412
= 18914 603
imp 18915 18850
imp 18913 18916
all 18917
all 18918
spec 18869 127 18880
spec 18919 17 18920
spec 18909 5 18921
spec 18897 1 18922
mp 888 18923 3233
mp 891 18924 3233
mp 894 18925 3233
mp 219 18888 18926
subst 750 5 1 18927 5221
subst 1159 1 5 18928 5091
refl 18793
law 18930
subst 18812 5 1 18929 18931
= 1 18821
refl 893
law 18934
subst 18933 893 254 3233 18935
subst 18808 893 18793 18932 18936
subst 18807 254 18793 18937 3233
mp 18794 18805 18938
mp 8037 3233 18939
intro 18940
gen 18941
mp 18792 3233 18942
intro 18943
dne 18944
mp 37 3233 18945
intro 18946
gen 18947
mp 1481 3233 18948
intro 18949
dne 18950
intro 18951
mp 1489 3233 3233
intro 18953
intro 18954
mp 1491 3233 18955
intro 18956
dne 18957
mp 1489 18952 18958
intro 18959
mp 693 3233 3233
intro 18961
intro 18962
mp 1491 3233 18963
intro 18964
dne 18965
mp 693 18960 18966
intro 18967
mp 1492 18968 3233
intro 18969
mp 1482 3233 3233
intro 18971
intro 18972
mp 1484 3233 18973
intro 18974
dne 18975
mp 1482 18970 18976
intro 18977
mp 1477 3233 3233
intro 18979
intro 18980
mp 1484 3233 18981
intro 18982
dne 18983
mp 1477 18978 18984
intro 18985
mp 1485 18986 3233
intro 18987
intro 18988
gen 18989
gen 18990
gen 18991
gen 18992
mp 1498 18790 18993
intro 18994
+ 5 1193
= 18996 142
spec 18195 1193 3233
* 5 1354
+ 17 18999
= 19000 1
spec 15 5 3233
spec 14086 1193 19002
subst 19001 1194 142 18765 19003
mp 18997 18998 19004
intro 19005
mp 18197 3233 19006
intro 19007
gen 19008
mp 1197 18758 19009
intro 19010
dne 19011
intro 19012
gen 19013
gen 19014
gen 19015
gen 19016
mp 1473 18995 19017
intro 19018
* 6 254
s 19020
* 19021 1
* 18049 17
s 19023
= 19022 19024
imp 19025 89
all 19026
imp 19027 89
imp 851 19028
all 19029
imp 19030 89
all 19031
imp 219 823
imp 681 19033
all 19034
* 6 412
s 19036
* 19037 1
* 16679 17
s 19039
= 19038 19040
imp 19041 89
all 19042
imp 19043 89
imp 711 19044
all 19045
imp 19046 89
all 19047
imp 19048 89
imp 19035 19049
imp 967 19050
spec 1368 17 3233
spec 19051 5 19052
mp 732 19053 3233
mp 1418 19054 3233
+ 18054 127
= 5 19056
imp 19057 89
all 19058
imp 19059 89
imp 19060 89
imp 18621 19061
imp 19062 89
imp 1588 17715
imp 1573 19064
all 19065
all 19066
imp 19067 89
imp 19063 19068
imp 19069 89
imp 19070 89
all 19071
imp 19072 89
s 18760
* 1353 254
+ 19075 17
* 19074 19076
+ 254 19077
= 19078 1388
imp 19079 89
all 19080
imp 19081 89
imp 19082 89
imp 1386 19083
imp 19084 89
* 18076 127
s 19086
* 18075 431
+ 19088 142
* 19087 19089
+ 431 19090
= 19091 1437
imp 19092 89
all 19093
imp 19094 89
imp 19095 89
imp 1435 19096
imp 19097 89
imp 1444 19098
imp 1429 19099
all 19100
all 19101
imp 19102 89
imp 19085 19103
imp 19104 89
s 1271
* 1187 142
+ 19107 5
* 19106 19108
+ 142 19109
spec 19071 19110 3233
= 25 1353
imp 19112 89
all 19113
imp 19114 89
spec 9297 1187 9298
= 143 1353
imp 19117 89
all 19118
imp 19119 89
= 25 142
imp 19121 89
all 19122
imp 19123 89
= 128 254
imp 19125 89
all 19126
imp 19127 89
imp 14261 136
imp 19128 19129
spec 14206 127 14207
spec 19130 1187 19131
mp 19124 19132 3233
+ 16583 1
= 19134 1353
imp 19135 89
all 19136
imp 19137 89
= 143 16583
imp 19139 89
all 19140
imp 19141 89
= 9495 13723
imp 19143 89
all 19144
imp 19145 89
+ 13723 1
= 19147 5
imp 19148 89
all 19149
imp 19150 89
imp 19151 14261
imp 19146 19152
= 9604 17
imp 19154 89
all 19155
imp 19156 89
imp 123 17505
imp 19157 19158
all 19159
spec 140 127 3233
spec 19160 10103 19161
spec 19153 1187 19162
= 127 10103
imp 8066 14261
spec 125 127 3233
spec 19165 10103 19166
= 1 16583
spec 56 127 3233
refl 10103
law 19170
subst 19168 10103 127 19169 19171
mp 19164 19167 19172
mp 19142 19163 19173
= 19147 889
imp 19175 89
all 19176
imp 19177 89
imp 14261 19178
imp 7570 19179
= 677 884
imp 19181 89
all 19182
imp 19183 89
+ 6769 1
= 19185 1818
imp 19186 89
all 19187
imp 19188 89
imp 123 19189
imp 19184 19190
all 19191
= 19185 163
imp 19193 89
all 19194
imp 19195 89
imp 123 19196
imp 732 19197
all 19198
all 19199
spec 172 51 3233
spec 19200 183 19201
spec 19192 127 19202
spec 19180 127 19203
spec 687 17 3233
mp 7566 19204 19205
spec 107 127 3233
mp 9586 19206 19207
mp 19138 19174 19208
mp 19120 19133 19209
mp 19115 19116 19210
mp 1386 3233 19211
* 1 19108
+ 19213 142
* 19214 1188
+ 19215 5
= 19110 19216
spec 19080 19214 3233
s 1396
* 19219 19076
+ 254 19220
* 1 19076
+ 19222 254
* 19223 1354
+ 19224 17
= 19221 19225
s 18622
* 18048 412
+ 19228 5
* 19227 19229
+ 412 19230
* 1 19229
+ 19232 412
* 19233 18049
+ 19234 5
= 19231 19235
all 19236
s 18645
* 18075 17
+ 19239 5
* 19238 19240
+ 17 19241
* 1 19240
+ 19243 17
* 19244 18076
+ 19245 5
= 19242 19246
all 19247
all 19248
spec 1381 1187 3233
spec 19249 142 19250
spec 19237 5 19251
spec 19226 1 19252
mp 19217 19218 19253
intro 19254
mp 19082 19212 19255
intro 19256
mp 19085 3233 19257
= 18700 19090
imp 19259 89
all 19260
imp 19261 89
* 17241 1
= 19263 5
imp 19264 89
all 19265
imp 19266 89
+ 603 5
= 19268 17278
imp 19269 89
all 19270
imp 19271 89
imp 19272 89
imp 17277 19273
imp 19274 89
imp 19267 19275
imp 17285 19276
+ 19228 127
* 19024 19278
= 184 17287
imp 19280 89
all 19281
imp 19282 89
+ 17292 17
= 604 19284
imp 19285 89
all 19286
imp 19287 89
imp 19288 89
imp 19283 19289
imp 19290 89
* 17287 1
= 19292 5
imp 19293 89
all 19294
imp 19295 89
+ 604 5
= 19297 19284
imp 19298 89
all 19299
imp 19300 89
imp 19301 89
imp 19283 19302
imp 19303 89
imp 19296 19304
imp 19291 19305
all 19306
= 184 17830
imp 19308 89
all 19309
imp 19310 89
+ 17835 17
= 2230 19312
imp 19313 89
all 19314
imp 19315 89
imp 19316 89
imp 19311 19317
imp 19318 89
* 17830 1
= 19320 5
imp 19321 89
all 19322
imp 19323 89
+ 2230 5
= 19325 19312
imp 19326 89
all 19327
imp 19328 89
imp 19329 89
imp 19311 19330
imp 19331 89
imp 19324 19332
imp 19319 19333
all 19334
all 19335
= 3051 1388
imp 19337 89
all 19338
imp 19339 89
imp 19340 89
imp 1386 19341
imp 19342 89
+ 3051 5
= 19344 1388
imp 19345 89
all 19346
imp 19347 89
imp 19348 89
imp 1386 19349
imp 19350 89
imp 1400 19351
imp 19343 19352
all 19353
all 19354
all 19355
spec 1414 412 3233
spec 19356 254 19357
spec 19336 5 19358
spec 19307 1 19359
spec 19277 19279 19360
mp 1444 19361 3233
= 18700 19087
imp 19363 89
all 19364
imp 19365 89
* 1677 431
s 19367
* 19368 142
s 19369
= 19263 19370
imp 19371 89
all 19372
imp 19373 89
* 19370 5
= 19263 19375
imp 19376 89
all 19377
imp 19378 89
imp 19374 19379
= 19292 17
imp 19381 89
all 19382
imp 19383 89
= 19292 69
imp 19385 89
all 19386
imp 19387 89
imp 19384 19388
all 19389
spec 1105 19021 3233
spec 19390 19024 19391
spec 19380 19278 19392
* 6 431
s 19394
* 19395 1
= 19396 19370
imp 19397 89
all 19398
imp 19399 89
imp 7818 19400
spec 19401 5 3233
mp 1429 19402 3233
mp 19366 19393 19403
mp 19262 19362 19404
intro 19405
intro 19406
gen 19407
gen 19408
mp 19102 19258 19409
intro 19410
mp 19105 19111 19411
intro 19412
mp 19073 3233 19413
intro 19414
gen 19415
mp 19032 19055 19416
intro 19417
dne 19418
intro 19419
intro 19420
intro 19421
gen 19422
gen 19423
gen 19424
gen 19425
mp 1468 19019 19426
intro 19427
mp 1386 3233 3233
intro 19429
intro 19430
mp 1394 3233 19431
intro 19432
dne 19433
mp 1386 3233 19434
mp 1392 3233 3233
intro 19436
intro 19437
mp 1394 3233 19438
intro 19439
dne 19440
= 14278 19056
imp 19442 89
all 19443
imp 19444 89
= 18622 17
imp 19446 89
all 19447
+ 431 127
+ 18081 142
= 19449 19450
imp 19451 89
all 19452
imp 19453 89
* 8 18049
+ 19455 127
= 14278 19456
spec 19452 8 3233
* 18 18076
+ 19459 142
= 13285 19460
* 5 18049
+ 19462 127
subst 2192 412 19463 3233 13280
* 17 18076
+ 19465 142
+ 19466 1
= 19467 19460
* 18076 5
= 1 19469
refl 18622
law 19471
subst 19470 18622 17 3233 19472
subst 727 17 18622 19473 6767
+ 19466 19469
= 19475 1
* 142 254
* 1 19477
* 5 19477
+ 1202 127
+ 19479 19480
+ 5 19481
+ 15042 19482
+ 19478 19483
+ 1 19484
= 1 19460
= 19460 1
+ 19479 1202
+ 5 19488
+ 15042 19489
+ 19478 19490
+ 1 19491
+ 19492 127
* 17 15303
* 17 412
+ 19494 19495
+ 17 19496
+ 1725 19497
+ 15304 19498
+ 5 19499
+ 19500 142
= 19501 1
+ 19491 127
+ 1 19503
+ 19499 142
+ 5 19505
= 19506 8
= 19505 1
+ 19490 127
+ 19478 19509
+ 19498 142
+ 15304 19511
+ 15304 1
= 19512 19513
= 19511 1
+ 19489 127
+ 15042 19516
+ 19497 142
+ 1725 19518
+ 1725 1
= 19519 19520
= 19518 1
+ 19488 127
+ 5 19523
+ 19496 142
+ 17 19525
= 19526 25
+ 19496 1
+ 19495 1
+ 19494 19529
= 19528 19530
* 127 15334
+ 19532 5
+ 19533 1
+ 19532 8
= 19534 19535
all 19536
spec 23 19479 3233
spec 19537 1202 19538
spec 19531 127 19539
refl 19524
law 19541
subst 19527 19523 19481 19540 19542
+ 19497 1
+ 17 19528
= 19544 19545
+ 127 8
= 174 19547
all 19548
spec 23 5 3233
spec 19549 19488 19550
spec 19546 127 19551
subst 19522 19524 19482 19543 19552
refl 19517
law 19554
subst 19521 19516 19482 19553 19555
+ 19498 1
+ 1725 19544
= 19557 19558
+ 15297 5
+ 19560 1
+ 15297 8
= 19561 19562
all 19563
spec 23 15042 3233
spec 19564 19489 19565
spec 19559 127 19566
subst 19515 19517 19483 19556 19567
refl 19510
law 19569
subst 19514 19509 19483 19568 19570
+ 19499 1
+ 15304 19557
= 19572 19573
* 17 15334
+ 19575 5
+ 19576 1
+ 19575 8
= 19577 19578
all 19579
spec 23 19478 3233
spec 19580 19490 19581
spec 19574 127 19582
subst 19508 19510 19484 19571 19583
refl 19504
law 19585
subst 19507 19503 19484 19584 19586
+ 19500 1
+ 5 19572
= 19588 19589
spec 23 1 3233
spec 22 19491 19591
spec 19590 127 19592
subst 19502 19504 19485 19587 19593
= 19460 10413
= 19459 1
+ 19477 254
+ 51 19597
* 13 19598
+ 15303 412
+ 51 19600
* 14127 19601
= 19602 1
+ 19478 15042
+ 1 19604
+ 19605 19489
+ 15304 1725
+ 5 19607
+ 19608 19497
= 19609 1
+ 19604 19489
+ 1 19611
+ 19607 19497
+ 5 19613
= 19614 8
+ 19607 1
+ 15304 19520
= 19616 19617
spec 19580 15042 19581
spec 19618 19489 19619
refl 19612
law 19621
subst 19615 19611 19491 19620 19622
+ 19608 1
+ 5 19616
= 19624 19625
spec 22 19604 19591
spec 19626 19489 19627
subst 19610 19612 19492 19623 19628
* 1 19598
* 5 19598
+ 19630 19631
* 5 19601
* 17 19601
+ 19633 19634
= 19635 1
+ 19605 19631
+ 19608 19634
= 19638 19624
= 19634 1
* 5 19597
+ 10743 19641
* 17 19600
+ 13660 19643
= 19644 1
+ 5 19641
+ 17 19643
= 19647 25
+ 15303 1
* 17 19649
+ 19494 70
= 19650 19651
* 127 8
+ 163 246
= 19653 19654
all 19655
spec 74 5 3233
spec 19656 19477 19657
spec 19652 254 19658
refl 19646
law 19660
subst 19648 19641 19488 19659 19661
+ 1 19643
= 19644 19663
refl 19642
law 19665
subst 19664 10743 5 9388 19666
subst 19645 19646 19489 19662 19667
* 17 677
+ 13660 70
= 19669 19670
spec 19656 51 19657
spec 19671 19597 19672
subst 19640 19642 19489 19668 19673
refl 19637
law 19675
subst 19639 19631 19489 19674 19676
+ 1 19634
= 19635 19678
= 19633 1
* 1 19597
+ 52 19681
* 5 19600
+ 10743 19683
= 19684 1
+ 1 19681
+ 5 19683
= 19687 8
* 5 19649
+ 15304 59
= 19689 19690
spec 73 19477 10754
spec 19691 254 19692
refl 19686
law 19694
subst 19688 19681 19604 19693 19695
+ 1 19683
= 19684 19697
refl 19682
law 19699
subst 19698 52 1 10747 19700
subst 19685 19686 19605 19696 19701
spec 10753 19597 10755
subst 19680 19682 19605 19702 19703
refl 19632
law 19705
subst 19679 19630 19605 19704 19706
subst 19636 19637 19606 19677 19707
* 14127 1
+ 59 70
= 19709 19710
spec 80 1 3233
spec 79 5 19712
spec 19711 19598 19713
subst 19603 19632 19606 19708 19714
subst 19603 19606 19492 19629 19715
* 13 18049
* 14127 18076
= 19718 19709
= 18076 1
+ 19597 51
+ 19600 51
= 19722 1
+ 51 254
+ 19477 19724
+ 15303 677
+ 51 19649
= 19726 19727
+ 15334 8
+ 15334 1
+ 5 19730
= 19729 19731
all 19732
spec 34 19477 3233
spec 19733 51 19734
spec 19728 254 19735
+ 254 51
+ 19477 19737
+ 412 51
+ 15303 19739
= 19740 19649
+ 1 412
= 9604 19742
spec 15 254 3233
spec 19743 51 19744
refl 19738
law 19746
subst 19741 19737 19724 19745 19747
+ 19600 1
+ 15303 9604
= 19749 19750
+ 15334 5
+ 19752 1
= 19753 19729
all 19754
spec 23 19477 3233
spec 19755 254 19756
spec 19751 51 19757
subst 19723 19738 19725 19748 19758
subst 19723 19725 19598 19736 19759
s 19597
= 1 19722
+ 19597 0
s 19763
+ 19600 0
s 19765
= 19766 208
add0 19597
law 19768
refl 19764
law 19770
subst 19767 19763 19597 19769 19771
addS 19597 0
law 19773
subst 19723 19764 19761 19772 19774
refl 19721
law 19776
subst 19762 19721 19761 19775 19777
= 18076 208
= 18075 1
* 10385 254
* 19724 412
= 19782 1
+ 254 19477
spec 19743 19477 19744
+ 13723 19477
* 51 412
+ 19787 15303
+ 1 15303
= 19788 19789
spec 56 254 3233
refl 19786
law 19792
subst 19790 13723 254 19791 19793
* 19724 1
+ 55 257
= 19795 19796
spec 8812 142 8813
spec 19797 254 19798
subst 19783 19786 19784 19794 19799
subst 19783 19784 19597 19785 19800
= 18075 15084
= 884 1
= 9495 18798
spec 15 142 3233
spec 19804 51 19805
= 1 19737
= 19737 1
+ 254 0
s 19809
= 19810 208
add0 142
law 19812
refl 10422
law 19814
subst 19811 10421 142 19813 19815
addS 142 0
law 19817
subst 19808 10422 882 19816 19818
refl 10417
law 19820
subst 19807 10417 882 19819 19821
subst 19803 10417 10385 19806 19822
refl 18048
law 19824
subst 19802 882 10385 19823 19825
subst 19780 19781 19597 19801 19826
refl 18049
law 19828
subst 19779 18048 19597 19827 19829
subst 19720 19761 19721 19778 19830
subst 19720 19721 19598 19760 19831
refl 19717
law 19833
subst 19719 18049 19598 19832 19834
= 19459 18081
spec 14086 1 19002
refl 19455
law 19838
subst 19836 8 13 19837 19839
subst 19596 19717 19599 19835 19840
subst 19596 19599 19492 19716 19841
refl 19456
law 19843
subst 19595 19455 19492 19842 19844
subst 19487 19493 19485 19594 19845
subst 19486 19456 19485 19846 19844
+ 19482 19605
+ 19495 142
+ 19494 19849
+ 17 19850
+ 19851 19608
= 19852 1
+ 15042 19481
+ 19478 19854
+ 1 19855
+ 5 19856
+ 1725 19850
+ 15304 19858
+ 5 19859
+ 17 19860
= 19861 1
+ 5 19855
+ 1 19863
+ 17 19859
+ 5 19865
= 19866 8
= 19865 1
+ 5 19854
+ 19478 19869
+ 17 19858
+ 15304 19871
= 19872 19513
+ 17 19520
+ 1725 25
= 19874 19875
+ 5 128
= 19547 19877
all 19878
spec 34 5 3233
spec 19879 15042 19880
spec 19876 19481 19881
refl 19870
law 19883
subst 19873 19869 19483 19882 19884
+ 17 19513
+ 15304 25
= 19886 19887
spec 19879 19478 19880
spec 19888 19854 19889
subst 19868 19870 19484 19885 19890
refl 19864
law 19892
subst 19867 19863 19484 19891 19893
spec 19879 1 19880
spec 32 19855 19895
subst 19862 19864 19485 19894 19896
+ 19481 19605
+ 5 19898
+ 19850 19608
+ 17 19900
= 19901 25
= 19900 1
+ 15042 19480
+ 19478 19904
+ 1 19905
+ 19479 19906
+ 1725 19849
+ 15304 19908
+ 5 19909
+ 19494 19910
= 19911 1
+ 19479 19905
+ 1 19913
+ 19494 19909
+ 5 19915
= 19916 8
= 19915 1
+ 19479 19904
+ 19478 19919
+ 19494 19908
+ 15304 19921
= 19922 19513
+ 19494 19520
+ 19494 1
+ 1725 19925
= 19924 19926
+ 19532 1
+ 5 19928
= 19535 19929
all 19930
spec 34 19479 3233
spec 19931 15042 19932
spec 19927 19480 19933
refl 19920
law 19935
subst 19923 19919 19854 19934 19936
+ 19494 19513
+ 15304 19925
= 19938 19939
spec 19931 19478 19932
spec 19940 19904 19941
subst 19918 19920 19855 19937 19942
refl 19914
law 19944
subst 19917 19913 19855 19943 19945
+ 19494 8
+ 5 19925
= 19947 19948
spec 19931 1 19932
spec 19949 19905 19950
subst 19912 19914 19856 19946 19951
+ 19480 19605
+ 19479 19953
+ 19849 19608
+ 19494 19955
= 19956 19925
= 19955 1
+ 15042 127
+ 19478 19959
+ 1 19960
+ 1202 19961
+ 1725 142
+ 15304 19963
+ 5 19964
+ 19495 19965
= 19966 1
+ 1202 19960
+ 1 19968
+ 19495 19964
+ 5 19970
= 19971 8
= 19970 1
+ 1202 19959
+ 19478 19974
+ 19495 19963
+ 15304 19976
= 19977 19513
+ 19495 19520
+ 1725 19529
= 19979 19980
+ 16305 8
+ 16305 1
+ 5 19983
= 19982 19984
all 19985
spec 34 1202 3233
spec 19986 15042 19987
spec 19981 127 19988
refl 19975
law 19990
subst 19978 19974 19904 19989 19991
+ 19495 19513
+ 15304 19529
= 19993 19994
spec 19986 19478 19987
spec 19995 19959 19996
subst 19973 19975 19905 19992 19997
refl 19969
law 19999
subst 19972 19968 19905 19998 20000
+ 19495 8
+ 5 19529
= 20002 20003
spec 19986 1 19987
spec 20004 19960 20005
subst 19967 19969 19906 20001 20006
+ 127 19605
+ 1202 20008
+ 142 19608
+ 19495 20010
= 20011 19529
= 20010 1
+ 127 19604
+ 1 20014
+ 142 19607
+ 5 20016
= 20017 8
= 20016 1
+ 127 15042
+ 19478 20020
+ 142 1725
+ 15304 20022
= 20023 19513
spec 10414 15042 10415
refl 20021
law 20026
subst 20024 20020 19959 20025 20027
+ 142 19513
+ 15304 143
= 20029 20030
+ 254 8
+ 5 9495
= 20032 20033
all 20034
spec 34 127 3233
spec 20035 19478 20036
spec 20031 15042 20037
subst 20019 20021 19960 20028 20038
refl 20015
law 20040
subst 20018 20014 19960 20039 20041
+ 142 8
+ 5 143
= 20043 20044
spec 20035 1 20036
spec 20045 19604 20046
subst 20013 20015 19961 20042 20047
refl 20009
law 20049
subst 20012 20008 19961 20048 20050
+ 19849 1
+ 19495 143
= 20052 20053
+ 16305 5
+ 20055 1
= 20056 19982
all 20057
spec 23 1202 3233
spec 20058 127 20059
spec 20054 19605 20060
subst 19958 20009 19962 20051 20061
subst 19958 19962 19906 20007 20062
refl 19954
law 20064
subst 19957 19953 19906 20063 20065
+ 19850 1
+ 19494 20052
= 20067 20068
spec 19537 19480 19538
spec 20069 19605 20070
subst 19903 19954 19907 20066 20071
subst 19903 19907 19856 19952 20072
refl 19899
law 20074
subst 19902 19898 19856 20073 20075
+ 19851 1
+ 17 20067
= 20077 20078
spec 19549 19481 19550
spec 20079 19605 20080
subst 19853 19899 19857 20076 20081
subst 19853 19857 19485 19897 20082
+ 19482 18622
+ 19851 19469
= 20085 20077
= 19469 1
* 19598 1
* 19601 5
= 20089 1
* 19597 1
+ 55 20091
* 19600 5
+ 1168 20093
= 20094 1
+ 1 20091
+ 5 20093
= 20097 8
= 20093 1
* 19477 1
+ 20100 257
* 15303 5
+ 20102 413
= 20103 1
+ 19478 257
+ 15304 413
= 20106 19513
= 415 15084
spec 66 254 3233
spec 20108 1 20109
refl 20105
law 20111
subst 20107 257 15042 20110 20112
+ 1 413
= 20103 20114
= 20102 1
* 142 15042
* 254 1725
= 20118 1
* 10244 254
* 1202 1
* 5 257
= 20121 20122
spec 85 142 15312
spec 20123 254 20124
* 359 254
* 255 412
= 20127 15084
= 257 15042
spec 66 142 3233
spec 20129 1 20130
refl 20126
law 20132
subst 20128 359 10244 20131 20133
= 1 20127
* 255 1
* 254 59
= 20136 20137
* 413 1
* 412 59
= 20139 20140
all 20141
spec 86 142 3233
spec 20142 1 20143
spec 20138 254 20144
subst 20135 20126 20117 20145 20133
subst 20119 20126 20120 20134 20146
subst 20119 20120 19478 20125 20147
* 142 257
* 254 413
= 20150 257
refl 20149
law 20152
subst 20151 257 15042 20110 20153
* 15303 1
* 254 415
= 20155 20156
spec 20142 254 20143
spec 20157 1 20158
subst 20116 20149 20117 20154 20159
subst 20116 20117 19478 20148 20160
refl 20101
law 20162
subst 20115 20100 19478 20161 20163
subst 20104 20105 19604 20113 20164
* 19600 1
+ 20155 415
= 20166 20167
* 19752 1
* 15334 1
+ 20170 59
= 20169 20171
all 20172
spec 80 19477 3233
spec 20173 254 20174
spec 20168 1 20175
subst 20099 20101 19604 20165 20176
refl 20096
law 20178
subst 20098 20091 19604 20177 20179
+ 1 20093
= 20094 20181
refl 20092
law 20183
subst 20182 55 1 8798 20184
subst 20095 20096 19605 20180 20185
* 19601 1
+ 55 20166
= 20187 20188
spec 8812 19597 8813
spec 20189 1 20190
subst 20090 20092 19605 20186 20191
= 19469 64
subst 20193 18049 19598 19832 19472
subst 20087 20088 19605 20192 20194
refl 20084
law 20196
subst 20086 18622 19605 20195 20197
+ 1 19469
= 19475 20199
= 19466 1
= 19466 10413
= 19465 1
= 19465 70
refl 19462
law 20205
subst 20204 18049 19598 19832 20206
subst 20203 19631 19489 19674 20207
refl 19463
law 20209
subst 20202 19462 19489 20208 20210
subst 20201 19516 19482 19553 20211
+ 19463 18622
refl 20213
law 20214
subst 20200 19463 19482 20212 20215
subst 19476 20084 19848 20198 20216
subst 19476 19848 19485 20083 20217
subst 19476 19485 19456 19847 20218
subst 19468 18622 17 19474 20219
subst 19461 19463 412 19464 20220
mp 19457 19458 20221
intro 20222
mp 19454 3233 20223
intro 20224
gen 20225
mp 19448 3233 20226
intro 20227
dne 20228
mp 19445 3233 20229
intro 20230
gen 20231
mp 1391 19441 20232
intro 20233
dne 20234
mp 1405 19435 20235
intro 20236
intro 20237
intro 20238
gen 20239
gen 20240
gen 20241
gen 20242
gen 20243
mp 1415 19428 20244
intro 20245
* 1556 909
+ 127 20247
= 20248 1
* 1 10233
* 1 572
* 17 9405
* 1 20252
+ 17 572
+ 5 20254
+ 20253 20255
+ 20251 20256
+ 20250 20257
+ 64 20258
* 5 909
+ 20260 127
* 20261 882
+ 20262 17
= 1 20263
= 20263 1
+ 20253 20254
+ 20251 20266
+ 20250 20267
+ 64 20268
+ 20269 5
* 5 570
* 127 142
* 5 20272
* 127 9454
* 5 20274
+ 127 20272
+ 20275 20276
+ 20273 20277
+ 20271 20278
+ 9351 20279
+ 20280 17
= 20281 1
+ 20268 5
+ 64 20283
+ 20279 17
+ 9351 20285
+ 9351 1
= 20286 20287
= 20285 1
+ 20267 5
+ 20250 20290
+ 20278 17
+ 20271 20292
+ 20271 1
= 20293 20294
= 20292 1
+ 20266 5
+ 20251 20297
+ 20277 17
+ 20273 20299
+ 20273 1
= 20300 20301
= 20299 1
+ 20254 5
+ 20253 20304
+ 20276 17
+ 20275 20306
+ 20275 1
= 20307 20308
= 20306 1
+ 5 572
+ 17 20311
+ 127 25
+ 17 128
= 20313 20314
all 20045
spec 34 17 3233
spec 20316 5 20317
spec 20315 572 20318
+ 572 5
+ 17 20320
+ 20272 17
+ 127 20322
= 20323 128
+ 20272 1
+ 1 20272
= 20325 20326
spec 15 572 3233
spec 20327 5 20328
refl 20321
law 20330
subst 20324 20320 20311 20329 20331
+ 20276 1
+ 127 20325
= 20333 20334
+ 14262 1
= 20336 20043
all 20337
spec 23 17 3233
spec 20338 572 20339
spec 20335 5 20340
subst 20310 20321 20312 20332 20341
subst 20310 20312 20255 20319 20342
refl 20305
law 20344
subst 20309 20304 20255 20343 20345
+ 20277 1
+ 20275 20333
= 20347 20348
* 142 9563
* 17 20350
+ 20351 5
+ 20352 1
+ 20351 8
= 20353 20354
all 20355
spec 23 20253 3233
spec 20356 20254 20357
spec 20349 5 20358
subst 20303 20305 20256 20346 20359
refl 20298
law 20361
subst 20302 20297 20256 20360 20362
+ 20278 1
+ 20273 20347
= 20364 20365
* 17 19477
+ 20367 5
+ 20368 1
+ 20367 8
= 20369 20370
all 20371
spec 23 20251 3233
spec 20372 20266 20373
spec 20366 5 20374
subst 20296 20298 20257 20363 20375
refl 20291
law 20377
subst 20295 20290 20257 20376 20378
+ 20279 1
+ 20271 20364
= 20380 20381
* 17 1685
+ 20383 5
+ 20384 1
+ 20383 8
= 20385 20386
all 20387
spec 23 20250 3233
spec 20388 20267 20389
spec 20382 5 20390
subst 20289 20291 20258 20379 20391
refl 20284
law 20393
subst 20288 20283 20258 20392 20394
+ 20280 1
+ 9351 20380
= 20396 20397
+ 20320 1
+ 572 8
= 20399 20400
all 20401
spec 23 64 3233
spec 20402 20268 20403
spec 20398 5 20404
subst 20282 20284 20259 20395 20405
= 20263 42
= 20262 1
+ 20251 17
+ 64 20409
* 20410 10383
+ 20273 127
+ 9351 20412
* 20413 10385
= 20414 1
+ 64 20250
+ 20416 20267
+ 9351 20271
+ 20418 1
+ 9351 20294
= 20419 20420
spec 20402 20250 20403
spec 20421 20267 20422
* 64 10383
* 20409 10383
+ 20424 20425
* 9351 10385
* 20412 10385
+ 20427 20428
= 20429 1
+ 20416 20425
+ 20418 20428
= 20432 20419
= 20428 1
+ 20251 20253
+ 20435 20254
+ 20273 20275
+ 20437 1
+ 20273 20308
= 20438 20439
spec 20372 20253 20373
spec 20440 20254 20441
* 20251 10383
* 17 10383
+ 20443 20444
* 20273 10385
* 127 10385
+ 20446 20447
= 20448 1
+ 20435 20444
+ 20437 20447
= 20451 20438
= 20447 1
+ 13660 572
* 127 51
+ 20455 20272
= 20456 20326
refl 20454
law 20458
subst 20457 13660 17 13661 20459
* 127 677
+ 20455 246
= 20461 20462
* 142 8
+ 357 359
= 20464 20465
all 20466
spec 74 17 3233
spec 20467 51 20468
spec 20463 127 20469
subst 20453 20454 20254 20460 20470
refl 20450
law 20472
subst 20452 20444 20254 20471 20473
+ 1 20447
= 20448 20475
= 20446 1
* 20251 51
* 20251 127
+ 20478 20479
* 20273 51
* 20273 142
+ 20481 20482
= 20483 1
+ 20251 20479
+ 20273 20482
= 20486 20301
= 20482 1
* 572 127
* 1 20489
* 20272 142
* 5 20491
= 20492 59
* 20272 1
* 127 359
= 20494 20495
* 357 1
* 142 59
= 20497 20498
all 20499
spec 86 17 3233
spec 20500 127 20501
spec 20496 127 20502
refl 20490
law 20504
subst 20493 20489 20252 20503 20505
* 20273 1
* 5 20494
= 20507 20508
spec 85 572 15312
spec 20509 127 20510
subst 20488 20490 20253 20506 20511
refl 20485
law 20513
subst 20487 20479 20253 20512 20514
+ 1 20482
= 20483 20516
spec 53 20251 3233
refl 20480
law 20519
subst 20517 20478 20251 20518 20520
subst 20484 20485 20435 20515 20521
* 20273 677
+ 20481 20507
= 20523 20524
* 20367 8
* 20367 5
* 20367 1
+ 20527 20528
= 20526 20529
all 20530
spec 74 20251 3233
spec 20531 51 20532
spec 20525 127 20533
subst 20477 20480 20435 20522 20534
refl 20445
law 20536
subst 20476 20443 20435 20535 20537
subst 20449 20450 20436 20474 20538
* 20412 1
+ 20507 246
= 20540 20541
* 20368 1
+ 20528 59
= 20543 20544
all 20545
spec 80 20251 3233
spec 20546 17 20547
spec 20542 10383 20548
subst 20434 20445 20436 20539 20549
subst 20434 20436 20267 20442 20550
refl 20431
law 20552
subst 20433 20425 20267 20551 20553
+ 1 20428
= 20429 20555
= 20427 1
* 64 51
* 64 127
+ 20558 20559
* 9351 51
* 9351 142
+ 20561 20562
= 20563 1
+ 64 20559
+ 9351 20562
= 20566 20287
spec 15311 127 15313
refl 20565
law 20569
subst 20567 20559 20250 20568 20570
+ 1 20562
= 20563 20572
spec 53 64 3233
refl 20560
law 20575
subst 20573 20558 64 20574 20576
subst 20564 20565 20416 20571 20577
* 9351 677
+ 20561 15309
= 20579 20580
* 572 8
* 572 5
* 572 1
+ 20583 20584
= 20582 20585
all 20586
spec 74 64 3233
spec 20587 51 20588
spec 20581 127 20589
subst 20557 20560 20416 20578 20590
refl 20426
law 20592
subst 20556 20424 20416 20591 20593
subst 20430 20431 20417 20554 20594
* 20413 1
+ 15309 20540
= 20596 20597
* 20320 1
+ 20584 59
= 20599 20600
all 20601
spec 80 64 3233
spec 20602 20409 20603
spec 20598 10383 20604
subst 20415 20426 20417 20595 20605
subst 20415 20417 20269 20423 20606
* 20410 689
* 20413 882
= 20609 20596
refl 20608
law 20611
subst 20610 689 10383 10433 20612
* 1 882
= 20262 20614
= 20261 1
+ 64 20251
+ 20617 17
+ 9351 20273
+ 20619 1
+ 9351 20301
= 20620 20621
spec 20402 20251 20403
spec 20622 17 20623
= 20261 13285
= 20260 1
* 1 20311
* 5 25
+ 9351 59
= 20628 20629
spec 73 5 10754
spec 20630 572 20631
= 20260 59
= 909 1
= 909 42
spec 10245 17 10246
refl 1371
law 20637
subst 20635 556 572 20636 20638
subst 20634 20320 20311 20329 20639
refl 1374
law 20641
subst 20633 1371 20311 20640 20642
subst 20626 20627 20617 20632 20643
refl 1375
law 20645
subst 20625 1374 20617 20644 20646
subst 20616 20618 20410 20624 20647
refl 1376
law 20649
subst 20615 1375 20410 20648 20650
subst 20408 20608 20411 20613 20651
subst 20408 20411 20269 20607 20652
refl 1377
law 20654
subst 20407 1376 20269 20653 20655
subst 20265 20270 20259 20406 20656
subst 20264 1377 20259 20657 20655
+ 20253 20311
+ 20251 20659
+ 20250 20660
+ 64 20661
+ 17 20662
+ 17 20272
+ 20275 20664
+ 20273 20665
+ 20271 20666
+ 9351 20667
+ 127 20668
= 20669 1
+ 17 20661
+ 64 20671
+ 127 20667
+ 9351 20673
= 20674 20287
= 20673 1
+ 17 20660
+ 20250 20677
+ 127 20666
+ 20271 20679
= 20680 20294
= 20679 1
+ 17 20659
+ 20251 20683
+ 127 20665
+ 20273 20685
= 20686 20301
= 20685 1
+ 20253 20312
+ 127 20664
+ 20275 20690
= 20691 20308
refl 20689
law 20693
subst 20692 20312 20255 20319 20694
+ 127 20308
+ 20275 128
= 20696 20697
spec 20316 20253 20317
spec 20698 20311 20699
subst 20688 20689 20256 20695 20700
refl 20684
law 20702
subst 20687 20683 20256 20701 20703
+ 127 20301
+ 20273 128
= 20705 20706
spec 20316 20251 20317
spec 20707 20659 20708
subst 20682 20684 20257 20704 20709
refl 20678
law 20711
subst 20681 20677 20257 20710 20712
+ 127 20294
+ 20271 128
= 20714 20715
spec 20316 20250 20317
spec 20716 20660 20717
subst 20676 20678 20258 20713 20718
refl 20672
law 20720
subst 20675 20671 20258 20719 20721
+ 127 20287
+ 9351 128
= 20723 20724
spec 20316 64 20317
spec 20725 20661 20726
subst 20670 20672 20259 20722 20727
= 20248 128
= 20247 1
+ 1 1845
+ 51 20731
* 20732 20311
* 5 142
+ 5 20734
+ 51 20735
* 20736 20664
= 20737 1
+ 20250 20435
+ 64 20739
+ 20311 20740
+ 20271 20437
+ 9351 20742
+ 20664 20743
= 20744 1
+ 20253 572
+ 20251 20746
+ 20250 20747
+ 64 20748
+ 5 20749
+ 20275 20272
+ 20273 20751
+ 20271 20752
+ 9351 20753
+ 17 20754
= 20755 1
+ 5 20748
+ 64 20757
+ 17 20753
+ 9351 20759
= 20760 20287
= 20759 1
+ 5 20747
+ 20250 20763
+ 17 20752
+ 20271 20765
= 20766 20294
= 20765 1
+ 5 20746
+ 20251 20769
+ 17 20751
+ 20273 20771
= 20772 20301
+ 17 20308
+ 20275 25
= 20774 20775
spec 19879 20253 19880
spec 20776 572 20777
refl 20770
law 20779
subst 20773 20769 20659 20778 20780
+ 17 20301
+ 20273 25
= 20782 20783
spec 19879 20251 19880
spec 20784 20746 20785
subst 20768 20770 20660 20781 20786
refl 20764
law 20788
subst 20767 20763 20660 20787 20789
+ 17 20294
+ 20271 25
= 20791 20792
spec 19879 20250 19880
spec 20793 20747 20794
subst 20762 20764 20661 20790 20795
refl 20758
law 20797
subst 20761 20757 20661 20796 20798
+ 17 20287
+ 9351 25
= 20800 20801
spec 19879 64 19880
spec 20802 20748 20803
subst 20756 20758 20662 20799 20804
+ 572 20740
+ 5 20806
+ 20272 20743
+ 17 20808
= 20809 25
= 20808 1
+ 572 20739
+ 64 20812
+ 20272 20742
+ 9351 20814
= 20815 20287
= 20814 1
+ 572 20435
+ 20250 20818
+ 20272 20437
+ 20271 20820
= 20821 20294
= 20820 1
+ 572 20253
+ 20251 20824
+ 20272 20275
+ 20273 20826
= 20827 20301
spec 20327 20253 20328
refl 20825
law 20830
subst 20828 20824 20746 20829 20831
+ 20272 20301
+ 20273 20325
= 20833 20834
+ 19477 8
+ 19477 1
+ 5 20837
= 20836 20838
all 20839
spec 34 572 3233
spec 20840 20251 20841
spec 20835 20253 20842
subst 20823 20825 20747 20832 20843
refl 20819
law 20845
subst 20822 20818 20747 20844 20846
+ 20272 20294
+ 20271 20325
= 20848 20849
spec 20840 20250 20841
spec 20850 20435 20851
subst 20817 20819 20748 20847 20852
refl 20813
law 20854
subst 20816 20812 20748 20853 20855
+ 20272 20287
+ 9351 20325
= 20857 20858
spec 20840 64 20841
spec 20859 20739 20860
subst 20811 20813 20749 20856 20861
refl 20807
law 20863
subst 20810 20806 20749 20862 20864
+ 20664 1
+ 17 20325
= 20866 20867
spec 19549 572 19550
spec 20868 20740 20869
subst 20745 20807 20750 20865 20870
subst 20745 20750 20662 20805 20871
* 51 20311
* 20731 20311
+ 20873 20874
* 51 20664
* 20735 20664
+ 20876 20877
= 20878 1
+ 20311 20874
+ 20664 20877
= 20881 20866
= 20877 1
+ 20250 20253
+ 20617 20884
+ 20271 20275
+ 20619 20886
= 20887 1
+ 20251 20884
+ 64 20889
+ 20273 20886
+ 9351 20891
= 20892 20287
+ 20273 20294
+ 20271 20301
= 20894 20895
+ 20367 1
+ 5 20897
= 20370 20898
all 20899
spec 34 20251 3233
spec 20900 20250 20901
spec 20896 20253 20902
refl 20890
law 20904
subst 20893 20889 20739 20903 20905
spec 20622 20884 20623
subst 20888 20890 20740 20906 20907
* 1845 20311
+ 20627 20909
* 5 20664
* 20734 20664
+ 20911 20912
= 20913 1
+ 20617 20909
+ 20619 20912
= 20916 20620
= 20912 1
* 1845 5
* 1845 572
+ 20919 20920
* 20734 17
* 20734 20272
+ 20922 20923
= 20924 1
+ 20250 20920
+ 20271 20923
= 20927 20294
= 20923 1
* 127 572
* 1 20930
* 142 20272
* 5 20932
= 20933 59
= 20932 1
* 556 127
* 643 142
= 20937 10244
refl 20936
law 20939
subst 20938 556 572 20636 20940
= 1 20937
* 643 1
* 142 246
= 20943 20944
all 20138
spec 86 127 3233
spec 20946 17 20947
spec 20945 127 20948
subst 20942 20936 20930 20949 20940
subst 20935 20936 20489 20941 20950
subst 20935 20489 20252 20503 20951
refl 20931
law 20953
subst 20934 20930 20252 20952 20954
* 20734 1
* 5 359
= 20956 20957
spec 85 127 15312
spec 20958 572 20959
subst 20929 20931 20253 20955 20960
refl 20926
law 20962
subst 20928 20920 20253 20961 20963
+ 1 20923
= 20924 20965
= 20922 1
* 1 163
* 5 161
= 20969 59
refl 20968
law 20971
subst 20970 163 10233 10247 20972
spec 20958 5 20959
subst 20967 20968 20250 20973 20974
refl 20921
law 20976
subst 20966 20919 20250 20975 20977
subst 20925 20926 20884 20964 20978
* 20734 25
+ 20922 20956
= 20980 20981
* 1052 8
* 1052 5
* 1052 1
+ 20984 20985
= 20983 20986
all 20987
spec 74 1845 3233
spec 20988 5 20989
spec 20982 572 20990
subst 20918 20921 20884 20979 20991
refl 20915
law 20993
subst 20917 20909 20884 20992 20994
+ 1 20912
= 20913 20996
refl 20910
law 20998
subst 20997 20627 20617 20632 20999
subst 20914 20915 20885 20995 21000
* 20735 1
+ 59 20956
= 21002 21003
spec 79 1845 19712
spec 21004 20311 21005
subst 20883 20910 20885 21001 21006
subst 20883 20885 20740 20908 21007
refl 20880
law 21009
subst 20882 20874 20740 21008 21010
+ 1 20877
= 20878 21012
= 20876 1
* 51 572
+ 1168 21015
* 51 20272
+ 6769 21017
= 21018 1
+ 5 21015
+ 17 21017
= 21021 25
spec 56 572 3233
refl 21020
law 21024
subst 21022 21015 572 21023 21025
+ 1 21017
= 21018 21027
refl 21016
law 21029
subst 21028 1168 5 10399 21030
subst 21019 21020 20311 21026 21031
* 51 25
+ 6769 55
= 21033 21034
spec 8960 5 8961
spec 21035 572 21036
subst 21014 21016 20311 21032 21037
refl 20875
law 21039
subst 21013 20873 20311 21038 21040
subst 20879 20880 20741 21011 21041
* 20736 1
+ 55 21002
= 21043 21044
spec 8812 20731 8813
spec 21045 20311 21046
subst 20738 20875 20741 21042 21047
subst 20738 20741 20662 20872 21048
* 20732 1371
* 20736 909
= 21051 21043
refl 21050
law 21053
subst 21052 1371 20311 20640 21054
* 1 909
= 20247 21056
= 1556 1
+ 20731 51
+ 20735 51
= 21060 1
+ 51 1845
+ 1 21062
+ 5 677
= 21064 6850
spec 34 1 3233
spec 33 51 21066
spec 21065 1845 21067
+ 1845 51
+ 1 21069
+ 20734 51
+ 5 21071
= 21072 8
+ 20734 1
+ 1 20734
= 21074 21075
spec 15 1845 3233
spec 21076 51 21077
refl 21070
law 21079
subst 21073 21069 21062 21078 21080
+ 20735 1
+ 5 21074
= 21082 21083
spec 22 1845 19591
spec 21084 51 21085
subst 21061 21070 21063 21081 21086
subst 21061 21063 20732 21068 21087
s 20731
= 1 21060
+ 20731 0
s 21091
+ 20735 0
s 21093
= 21094 208
add0 20731
law 21096
refl 21092
law 21098
subst 21095 21091 20731 21097 21099
addS 20731 0
law 21101
subst 21061 21092 21089 21100 21102
refl 21059
law 21104
subst 21090 21059 21089 21103 21105
= 1556 208
= 889 1
* 10383 1
* 10385 5
= 21110 1
+ 55 246
+ 1168 357
= 21113 1
+ 1 246
+ 5 357
= 21116 8
spec 10245 1 10246
refl 21115
law 21119
subst 21117 246 1845 21118 21120
+ 1 357
= 21113 21122
refl 21112
law 21124
subst 21123 55 1 8798 21125
subst 21114 21115 20731 21121 21126
spec 10406 1 10407
subst 21111 21112 20731 21127 21128
= 889 64
refl 694
law 21131
subst 21130 689 10383 10433 21132
subst 21108 21109 20731 21129 21133
refl 1370
law 21135
subst 21107 694 20731 21134 21136
subst 21058 21089 21059 21106 21137
subst 21058 21059 20732 21088 21138
refl 1372
law 21140
subst 21057 1370 20732 21139 21141
subst 20730 21050 20733 21055 21142
subst 20730 20733 20662 21049 21143
refl 1373
law 21145
subst 20729 1372 20662 21144 21146
subst 20249 20663 20259 20728 21147
subst 20249 20259 1377 20658 21148
gen 21149
gen 21150
gen 21151
gen 21152
mp 1382 20246 21153
intro 21154
imp 711 19028
all 21156
imp 21157 89
all 21158
imp 21159 89
imp 219 21160
all 21161
spec 21161 1 3233
mp 107 21163 10145
intro 21164
imp 693 19028
all 21166
imp 21167 89
all 21168
imp 21169 89
imp 759 21170
imp 21161 21171
all 21172
= 7 0
imp 21174 89
all 21175
imp 21176 89
imp 21177 1360
all 21178
imp 21179 89
all 21180
imp 21181 89
imp 112 21182
ind 21161
* 6 127
s 21185
* 21186 1
* 1188 0
s 21188
= 21187 21189
imp 21190 89
all 21191
imp 21192 89
imp 21177 21193
all 21194
spec 21180 0 3233
spec 196 1 3233
imp 112 201
imp 1186 21198
spec 10054 0 10056
spec 21199 1 21200
mp 21177 21201 3233
mp 112 21202 8876
mp 195 21197 21203
intro 21204
dne 21205
intro 21206
gen 21207
mp 21195 21196 21208
intro 21209
intro 21210
mp 21183 21184 21211
spec 18581 5 18582
mp 117 21213 18584
mp 759 21214 3233
mp 219 3233 21215
= 7 882
imp 21217 89
all 21218
imp 21219 89
* 18076 17
s 21221
= 19038 21222
imp 21223 89
all 21224
imp 21225 89
imp 21220 21226
all 21227
imp 21228 89
all 21229
imp 21230 89
* 1318 5
= 21232 19227
imp 21233 89
all 21234
imp 21235 89
imp 21236 89
all 21237
* 1431 5
= 21239 19238
imp 21240 89
all 21241
imp 21242 89
imp 21243 89
all 21244
imp 21245 89
imp 851 21246
imp 9586 21247
imp 18074 21248
imp 2809 21249
imp 17653 2408
imp 681 21251
all 21252
* 1575 5
s 19263
= 21254 21255
imp 21256 89
all 21257
imp 21258 89
imp 21259 89
all 21260
imp 21261 89
imp 759 21262
imp 18197 21263
imp 21253 21264
imp 7801 21265
all 21266
imp 1310 2191
imp 681 21268
all 21269
* 1607 5
* 17361 1
s 21272
= 21271 21273
imp 21274 89
all 21275
imp 21276 89
imp 21277 89
all 21278
imp 21279 89
imp 759 21280
imp 1001 21281
imp 21270 21282
imp 7853 21283
all 21284
all 21285
spec 1334 127 3233
spec 21286 17 21287
spec 21267 17 21288
spec 21250 5 21289
mp 967 21290 3233
mp 1313 21291 3233
mp 9582 21292 9623
mp 1628 21293 3233
= 7 884
imp 21295 89
all 21296
imp 21297 89
* 19368 17
s 21299
= 19396 21300
imp 21301 89
all 21302
imp 21303 89
imp 21298 21304
all 21305
imp 21306 89
all 21307
imp 21308 89
= 7 1677
imp 21310 89
all 21311
imp 21312 89
* 18336 1
* 18367 17
s 21315
= 21314 21316
imp 21317 89
all 21318
imp 21319 89
imp 21313 21320
all 21321
imp 21322 89
all 21323
imp 21324 89
* 142 21300
+ 21326 17
* 19368 21327
s 21328
= 19396 21329
imp 21330 89
all 21331
imp 21332 89
imp 21298 21333
all 21334
* 17 19227
+ 21336 1
spec 21323 21337 3233
* 1607 1
= 21339 5
imp 21340 89
all 21341
imp 21342 89
s 19469
* 19087 21344
* 127 21344
+ 21346 5
* 18076 21347
s 21348
= 1 21329
* 19368 1
s 21351
* 142 21352
+ 21353 1
* 19368 21354
s 21355
* 19370 21352
= 21356 21357
* 18367 1
s 21359
* 5 21360
+ 21361 1
* 18367 21362
s 21363
* 18367 5
s 21365
* 21366 21360
= 21364 21367
all 21368
spec 1345 18076 3233
spec 21369 127 21370
spec 21358 5 21371
refl 21349
law 21373
subst 21350 21349 21345 21372 21374
imp 2097 89
* 19370 21300
= 19396 21377
imp 21378 89
all 21379
imp 21380 89
* 18367 254
s 21382
= 21339 21383
imp 21384 89
all 21385
imp 21386 89
* 21383 5
= 21339 21388
imp 21389 89
all 21390
imp 21391 89
imp 21387 21392
= 19320 17
imp 21394 89
all 21395
imp 21396 89
= 19320 69
imp 21398 89
all 21399
imp 21400 89
imp 21397 21401
all 21402
* 208 412
s 21404
spec 1105 21405 3233
spec 21403 19087 21406
spec 21393 21344 21407
= 21314 21383
imp 21409 89
all 21410
imp 21411 89
imp 7818 21412
spec 21413 1 3233
spec 224 142 9836
spec 777 142 8857
mp 21298 21416 3233
mp 17498 21415 21417
mp 21376 21418 3233
mp 917 21414 21419
mp 19400 21408 21420
mp 21381 3233 21421
intro 21422
* 18367 127
s 21424
* 21383 21425
= 21314 21426
imp 21427 89
all 21428
imp 21429 89
subst 1159 1 142 3233 5091
* 1677 603
s 21432
* 21433 1
= 21434 5
imp 21435 89
all 21436
imp 21437 89
* 21344 19087
= 1 21377
* 19370 1
* 1 19370
= 21441 21442
spec 66 19087 3233
spec 21443 21344 21444
refl 21345
law 21446
subst 21440 21345 21439 21445 21447
* 17331 1
= 21449 21300
imp 21450 89
all 21451
imp 21452 89
= 21434 21425
imp 21454 89
all 21455
imp 21456 89
* 21425 5
= 21434 21458
imp 21459 89
all 21460
imp 21461 89
imp 21457 21462
* 10472 604
s 21464
* 21465 1
= 21466 17
imp 21467 89
all 21468
imp 21469 89
= 21466 69
imp 21471 89
all 21472
imp 21473 89
imp 21470 21474
all 21475
spec 1105 17302 3233
spec 21476 21344 21477
spec 21463 19087 21478
* 17302 17
= 21480 21344
spec 21451 17 3233
mp 21481 21482 3233
intro 21483
mp 21453 21479 21484
subst 21438 21439 21345 21448 21485
subst 21430 142 1 21431 21486
mp 21381 3233 21487
intro 21488
mp 21376 21423 21489
intro 21490
dne 21491
subst 21343 21345 21349 21375 21492
intro 21493
gen 21494
mp 21335 21338 21495
intro 21496
mp 21325 3233 21497
intro 21498
gen 21499
mp 21235 3233 21500
intro 21501
dne 21502
mp 21309 3233 21503
intro 21504
gen 21505
mp 21238 21294 21506
intro 21507
dne 21508
mp 21231 3233 21509
intro 21510
gen 21511
mp 21159 21216 21512
intro 21513
dne 21514
intro 21515
intro 21516
gen 21517
mp 21173 21212 21518
mp 21162 21165 21519
intro 21520
intro 21521
gen 21522
gen 21523
mp 1369 21155 21524
intro 21525
* 17 10199
+ 21527 5
* 127 21528
s 21529
= 21530 1
* 5 253
* 1 21532
+ 9354 9351
+ 21533 21534
+ 51 21535
s 556
* 21537 10199
= 1 21538
= 21538 1
+ 51 9351
+ 51 9354
* 21541 21542
+ 51 572
* 21544 10234
= 21545 1
+ 21533 9351
+ 21542 21547
* 5 20252
+ 21549 572
+ 10234 21550
= 21551 1
+ 9354 21547
+ 51 21553
+ 10233 21550
+ 51 21555
= 21556 677
+ 21549 1
+ 10233 21558
+ 10233 1
+ 21549 21560
= 21559 21561
+ 570 8
+ 5 10238
= 21563 21564
all 21565
spec 34 9354 3233
spec 21566 21533 21567
spec 21562 9351 21568
refl 21554
law 21570
subst 21557 21553 21535 21569 21571
+ 10234 1
+ 51 21560
= 21573 21574
spec 6852 9354 6853
spec 21575 21547 21576
subst 21552 21554 21536 21572 21577
* 51 21542
* 9351 21542
+ 21579 21580
* 51 10234
* 572 10234
+ 21582 21583
= 21584 1
+ 21542 21580
+ 10234 21583
= 21587 21573
= 21583 1
+ 9351 21533
+ 572 1
+ 1 572
= 21591 21592
spec 15 9351 3233
spec 21593 21533 21594
* 9351 9354
+ 20561 21596
* 572 51
* 572 10233
+ 21598 21599
= 21600 1
+ 9351 21596
+ 572 21599
= 21603 21591
= 21599 1
* 1 253
* 5 21606
* 5 9405
* 17 21608
= 21609 1
* 64 253
spec 15311 253 15313
* 59 253
* 69 9405
* 1 9405
= 21614 21615
refl 21613
law 21617
subst 21616 59 64 9357 21618
= 1 21614
spec 84 253 15351
subst 21620 21613 21607 21621 21618
subst 21610 21613 21611 21619 21622
subst 21610 21611 21533 21612 21623
* 17 9354
* 5 21625
* 127 10233
* 17 21627
= 21628 70
= 21627 1
* 9354 17
* 10233 1
* 5 246
= 21632 21633
spec 85 17 15312
spec 21634 17 21635
* 70 17
* 163 127
= 21638 1845
= 246 1845
spec 66 17 3233
spec 21640 1 21641
refl 21637
law 21643
subst 21639 70 9354 21642 21644
= 1 21638
spec 20500 1 20501
spec 15348 17 21647
subst 21646 21637 21625 21648 21644
subst 21630 21637 21631 21645 21649
subst 21630 21631 21606 21636 21650
refl 21626
law 21652
subst 21629 21625 21606 21651 21653
* 17 246
= 20584 21655
spec 15349 17 15350
spec 21656 9354 21657
subst 21605 21626 21607 21654 21658
subst 21605 21607 21533 21624 21659
refl 21602
law 21661
subst 21604 21596 21533 21660 21662
+ 1 21599
= 21600 21664
spec 53 9351 3233
refl 21597
law 21667
subst 21665 20561 9351 21666 21668
subst 21601 21602 21590 21663 21669
* 572 677
+ 21598 20584
= 21671 21672
* 20272 8
* 20272 5
+ 21675 20494
= 21674 21676
all 21677
spec 74 9351 3233
spec 21678 51 21679
spec 21673 9354 21680
subst 21589 21597 21590 21670 21681
subst 21589 21590 21547 21595 21682
refl 21586
law 21684
subst 21588 21580 21547 21683 21685
+ 1 21583
= 21584 21687
= 21582 1
* 51 9354
+ 2534 21690
* 51 10233
+ 2534 21692
= 21693 1
+ 51 21690
+ 51 21692
= 21696 677
spec 56 9354 3233
refl 21695
law 21699
subst 21697 21690 9354 21698 21700
+ 1 21692
= 21693 21702
refl 21691
law 21704
subst 21703 2534 51 6888 21705
subst 21694 21695 21542 21701 21706
spec 8956 9354 8962
subst 21689 21691 21542 21707 21708
refl 21581
law 21710
subst 21688 21579 21542 21709 21711
subst 21585 21586 21548 21686 21712
* 21544 1
+ 55 20584
= 21714 21715
spec 8812 9351 8813
spec 21716 21542 21717
subst 21546 21581 21548 21713 21718
subst 21546 21548 21536 21578 21719
* 21541 1336
* 21544 10199
= 21722 21714
= 10199 1
+ 9354 51
+ 1 10233
= 21560 21726
spec 15 9354 3233
spec 21727 51 21728
s 9354
= 1 10237
= 10237 1
+ 9354 0
s 21733
= 10258 208
add0 9354
law 21736
refl 21734
law 21738
subst 21735 21733 9354 21737 21739
addS 9354 0
law 21741
subst 21732 21734 21730 21740 21742
refl 21725
law 21744
subst 21731 21725 21730 21743 21745
= 10199 208
refl 1336
law 21748
subst 21747 70 9354 21642 21749
subst 21724 21730 21725 21746 21750
subst 21724 21725 21542 21729 21751
refl 21721
law 21753
subst 21723 1336 21542 21752 21754
* 1 10199
= 21538 21756
= 21537 1
+ 9351 51
spec 21593 51 21594
s 9351
+ 572 51
= 1 21762
= 21762 1
+ 9351 0
s 21765
+ 572 0
s 21767
= 21768 208
add0 9351
law 21770
refl 21766
law 21772
subst 21769 21765 9351 21771 21773
addS 9351 0
law 21775
subst 21764 21766 21761 21774 21776
refl 21759
law 21778
subst 21763 21759 21761 21777 21779
= 21537 208
spec 21640 5 21641
refl 1341
law 21783
subst 21781 69 9351 21782 21784
subst 21758 21761 21759 21780 21785
subst 21758 21759 21541 21760 21786
refl 1342
law 21788
subst 21757 1341 21541 21787 21789
subst 21540 21721 21543 21755 21790
subst 21540 21543 21536 21720 21791
subst 21539 1342 21536 21792 21789
+ 21535 51
+ 10233 572
+ 21549 21795
+ 21796 51
= 21797 1
+ 51 21534
+ 21533 21799
+ 21549 677
+ 51 21558
= 21801 21802
* 17 20274
+ 21804 8
+ 21804 1
+ 5 21806
= 21805 21807
all 21808
spec 34 21533 3233
spec 21809 51 21810
spec 21803 21534 21811
+ 21534 51
+ 21533 21813
+ 21795 51
+ 21549 21815
= 21816 21558
= 21815 1
+ 9354 21541
+ 10233 677
= 21820 21574
spec 21566 51 21567
spec 21821 9351 21822
+ 9354 21759
+ 10233 21762
= 21825 21560
refl 21824
law 21827
subst 21826 21759 21541 21760 21828
+ 21795 1
+ 10233 21591
= 21830 21831
+ 570 5
+ 21833 1
= 21834 21563
all 21835
spec 23 9354 3233
spec 21836 9351 21837
spec 21832 51 21838
subst 21818 21824 21819 21829 21839
subst 21818 21819 21799 21823 21840
refl 21814
law 21842
subst 21817 21813 21799 21841 21843
+ 21796 1
+ 21549 21830
= 21845 21846
+ 21804 5
+ 21848 1
= 21849 21805
all 21850
spec 23 21533 3233
spec 21851 21534 21852
spec 21847 51 21853
subst 21798 21814 21800 21844 21854
subst 21798 21800 21536 21812 21855
s 21535
= 1 21797
+ 21535 0
s 21859
+ 21796 0
s 21861
= 21862 208
add0 21535
law 21864
refl 21860
law 21866
subst 21863 21859 21535 21865 21867
addS 21535 0
law 21869
subst 21798 21860 21857 21868 21870
refl 21794
law 21872
subst 21858 21794 21857 21871 21873
= 21530 208
= 21529 1
* 1 9351
+ 21877 5
+ 1 21878
* 17 21879
* 5 572
+ 21881 17
+ 5 21882
* 127 21883
= 21884 1
* 17 21878
+ 70 21886
* 127 21882
+ 163 21888
= 21889 1
+ 9354 21886
+ 10233 21888
= 21892 21560
= 21888 1
* 17 21877
+ 21895 69
* 127 21881
+ 21897 556
= 21898 1
+ 21533 69
+ 21549 556
= 21901 21558
refl 21900
law 21903
subst 21902 69 9351 21782 21904
+ 1 556
= 21898 21906
= 21897 1
* 17 9351
* 1 21909
* 5 20930
= 21911 59
= 20930 1
* 9351 17
spec 21656 17 21657
* 69 17
= 20936 1845
refl 21916
law 21918
subst 21917 69 9351 21782 21919
= 1 20936
* 127 70
= 1016 21922
spec 20500 5 20501
spec 21923 17 21924
subst 21921 21916 21909 21925 21919
subst 21913 21916 21914 21920 21926
subst 21913 21914 21532 21915 21927
refl 21910
law 21929
subst 21912 21909 21532 21928 21930
* 9354 9351
spec 21634 9351 21635
* 70 9351
* 163 572
= 21935 20251
refl 21934
law 21937
subst 21936 70 9354 21642 21938
= 1 21935
spec 15348 9351 21647
subst 21940 21934 21895 21941 21938
subst 21908 21934 21932 21939 21942
subst 21908 21932 21910 21933 21943
subst 21908 21910 21533 21931 21944
refl 21896
law 21946
subst 21907 21895 21533 21945 21947
subst 21899 21900 21547 21905 21948
+ 21881 1
* 127 21950
+ 21897 246
= 21951 21952
spec 20467 21877 20468
spec 21953 5 21954
subst 21894 21896 21547 21949 21955
refl 21891
law 21957
subst 21893 21886 21547 21956 21958
+ 1 21888
= 21889 21960
refl 21887
law 21962
subst 21961 70 9354 21642 21963
subst 21890 21891 21553 21959 21964
spec 20467 1 20468
spec 19655 21878 21966
subst 21885 21887 21553 21965 21967
subst 21885 21553 21535 21569 21968
= 21529 246
= 21528 1
+ 21878 1
+ 21882 5
= 21973 1
+ 21877 13
+ 21881 8
+ 5 21950
= 21976 21977
* 17 20272
+ 21979 8
+ 21979 1
+ 5 21981
= 21980 21982
all 21983
spec 34 21877 3233
spec 21984 1 21985
spec 21978 5 21986
+ 21877 8
+ 21881 18
= 21989 21950
refl 21988
law 21991
subst 21990 8 13 19837 21992
+ 21882 1
+ 21881 25
= 21994 21995
+ 21979 5
+ 21997 1
= 21998 21980
all 21999
spec 23 21877 3233
spec 22000 5 22001
spec 21996 1 22002
subst 21974 21988 21975 21993 22003
subst 21974 21975 21879 21987 22004
= 21528 13
= 21527 1
* 5 21542
* 17 10234
= 22009 1
+ 5 21877
spec 14086 21877 19002
* 5 9354
+ 10743 22013
* 17 10233
+ 13660 22015
= 22016 1
+ 5 22013
+ 17 22015
= 22019 25
= 22015 1
* 64 17
spec 15311 17 15313
* 59 17
* 69 127
= 22025 1845
refl 22024
law 22027
subst 22026 59 64 9357 22028
= 1 22025
spec 84 17 15351
subst 22030 22024 22013 22031 22028
subst 22021 22024 22022 22029 22032
subst 22021 22022 21877 22023 22033
refl 22018
law 22035
subst 22020 22013 21877 22034 22036
+ 1 22015
= 22016 22038
refl 22014
law 22040
subst 22039 10743 5 9388 22041
subst 22017 22018 22011 22037 22042
spec 19671 9354 19672
subst 22010 22014 22011 22043 22044
subst 22010 22011 21878 22012 22045
= 21527 70
refl 1337
law 22048
subst 22047 1336 21542 21752 22049
subst 22007 22008 21878 22046 22050
refl 1338
law 22052
subst 22006 1337 21878 22051 22053
subst 21971 21972 21879 22005 22054
refl 1339
law 22056
subst 21970 1338 21879 22055 22057
subst 21876 21880 21535 21969 22058
refl 1340
law 22060
subst 21875 1339 21535 22059 22061
subst 21531 21857 21794 21874 22062
subst 21531 21794 21536 21856 22063
subst 21531 21536 1342 21793 22064
gen 22065
gen 22066
gen 22067
mp 1346 21526 22068
intro 22069
* 16679 5
* 17302 1
s 22072
= 22071 22073
imp 22074 89
all 22075
imp 22076 89
imp 22077 89
all 22078
imp 22079 89
= 58 254
imp 22081 89
all 22082
spec 18073 208 3233
spec 687 1 3233
mp 687 22084 22085
spec 14126 127 14128
+ 208 5
= 22088 17
spec 709 5 3233
+ 6 17
= 22091 1
+ 51 13
+ 183 5
= 1 22094
= 22094 1
+ 2114 5
= 22097 1
+ 51 18
= 22099 677
refl 6850
law 22101
subst 22100 8 13 19837 22102
+ 2114 1
+ 51 25
= 22104 22105
spec 6852 5 6853
spec 22106 1 22107
subst 22098 6850 22093 22103 22108
= 22094 13
= 183 1
spec 14086 51 19002
= 1 13284
= 13284 1
= 13291 208
refl 10073
law 22116
subst 22115 10072 5 14474 22117
addS 5 0
law 22119
subst 22114 10073 6 22118 22120
refl 10068
law 22122
subst 22113 10068 6 22121 22123
subst 22111 10068 6848 22112 22124
refl 7
law 22126
subst 22110 6 6848 22125 22127
subst 22096 6849 22093 22109 22128
subst 22095 7 22093 22129 22127
+ 677 5
spec 6851 5 10730
= 22091 42
refl 22088
law 22134
subst 22133 208 677 10093 22135
subst 22092 22131 22093 22132 22136
subst 22092 22093 7 22130 22137
subst 22092 7 17 3233 22138
mp 22089 22090 22139
intro 22140
mp 711 22087 22141
mp 9477 22142 3233
mp 851 22086 22143
* 18219 5
s 21449
= 22145 22146
imp 22147 89
all 22148
imp 22149 89
imp 22150 89
all 22151
imp 22152 89
* 16679 1
* 16678 16678
* 16678 22155
s 22156
= 22154 22157
imp 22158 89
all 22159
= 677 16678
imp 22161 89
all 22162
imp 22163 89
spec 1298 1314 3233
= 677 889
imp 22166 89
all 22167
imp 22168 89
imp 681 22169
imp 7570 22170
spec 1244 183 3233
spec 22171 254 22172
mp 7566 22173 19205
mp 7801 22174 3233
mp 22164 22165 22175
* 884 603
s 22177
* 22178 5
s 21434
= 22179 22180
imp 22181 89
all 22182
imp 22183 89
imp 22184 89
all 22185
imp 22186 89
* 882 18218
* 9774 22188
+ 22189 5
* 18219 22190
= 22191 22146
imp 22192 89
all 22193
imp 22194 89
* 689 16678
* 10198 22196
+ 22197 1
spec 22185 22198 3233
* 16679 22198
* 17302 22197
s 22201
= 22200 22202
spec 22193 22197 3233
= 22191 1
* 16679 22197
+ 22206 22154
* 18219 22189
+ 22208 22145
= 22209 1
+ 22206 22157
* 18218 18218
* 18218 22212
s 22213
+ 22208 22214
= 22215 1
* 1430 22197
s 22217
+ 22206 22218
* 17240 22189
s 22220
+ 22208 22221
= 22222 1
+ 16679 1430
* 22224 22197
s 22225
+ 18219 17240
* 22227 22189
s 22228
* 1 22189
s 22230
= 22229 22231
= 1 17331
= 17331 1
+ 689 183
* 22235 412
s 22236
+ 882 689
* 22238 431
s 22239
= 22240 1
+ 16678 1430
s 22242
= 1 22227
+ 18219 1
+ 18218 1
s 22246
= 22245 22247
spec 11 16678 3233
spec 22248 1430 22249
refl 22224
law 22251
subst 22244 22224 22243 22250 22252
= 22240 208
* 22238 1
+ 892 694
= 22255 22256
+ 884 5
* 22258 1
+ 18809 59
= 22259 22260
all 22261
spec 80 689 3233
spec 22262 183 22263
spec 22257 412 22264
refl 22237
law 22266
subst 22254 22236 22242 22265 22267
subst 22241 22243 22224 22253 22268
s 15107
= 17331 22270
+ 689 17
s 22272
= 1 22238
addS 689 17
law 22275
refl 22235
law 22277
subst 22274 22235 22273 22276 22278
= 884 208
+ 882 127
= 1 22281
refl 22272
law 22283
subst 22282 22272 142 3233 22284
refl 882
law 22286
subst 22280 142 22272 22285 22287
subst 19803 22273 22235 22279 22288
refl 17302
law 22290
subst 22271 882 22235 22289 22291
subst 22234 22237 22224 22269 22292
subst 22233 17302 22224 22293 22291
refl 22226
law 22295
subst 22232 22224 17302 22294 22296
+ 22206 22217
s 22298
+ 22208 22220
s 22300
= 22301 208
= 1 22228
* 22227 1
* 18219 1
* 17240 1
+ 22305 22306
= 22304 22307
+ 22178 5
* 22309 1
* 22178 1
+ 22311 59
= 22310 22312
all 22313
spec 80 16679 3233
spec 22314 1430 22315
spec 22308 22197 22316
refl 22225
law 22318
subst 22303 22225 22298 22317 22319
refl 22299
law 22321
subst 22302 22298 22225 22320 22322
addS 22206 22217
law 22324
subst 22223 22299 22226 22323 22325
subst 22223 22226 22202 22297 22326
+ 22208 208
= 22215 22328
= 1 22220
= 22220 1
* 183 10198
* 412 22196
* 22332 22333
* 431 22188
* 1 22335
= 22336 22213
* 689 9774
= 1 22338
= 22338 1
* 183 5
* 689 22341
* 882 9765
= 22343 892
refl 22342
law 22345
subst 22344 22341 412 3233 22346
+ 21881 10233
+ 9351 22348
+ 5 22349
= 1 22343
= 22343 1
+ 5 9351
* 10383 22353
* 10385 20254
= 22355 1
+ 22353 22348
+ 20254 1
+ 17 21591
= 22358 22359
spec 19549 9351 19550
spec 22360 22348 22361
* 51 22353
* 127 22353
+ 22363 22364
* 51 20254
* 142 20254
+ 22366 22367
= 22368 1
+ 22353 22364
+ 20254 22367
= 22371 22358
= 22367 1
+ 10233 21881
spec 10240 21881 10241
* 127 9351
+ 163 22376
* 142 572
+ 161 22378
= 22379 1
+ 10233 22376
+ 570 22378
= 22382 10238
= 22378 1
* 5 556
* 17 643
= 22386 70
refl 22385
law 22388
subst 22387 556 572 20636 22389
* 10233 17
* 570 1
* 17 359
= 22392 22393
spec 15349 127 15350
spec 22394 17 22395
* 163 17
* 161 127
= 22398 1845
refl 22397
law 22400
subst 22399 163 10233 10247 22401
= 1 22398
* 161 1
* 142 70
= 22404 22405
spec 20946 5 20947
spec 22406 17 22407
subst 22403 22397 22376 22408 22401
subst 22384 22397 22391 22402 22409
subst 22384 22391 22385 22396 22410
subst 22384 22385 21881 22390 22411
refl 22381
law 22413
subst 22383 22376 21881 22412 22414
+ 1 22378
= 22379 22416
refl 22377
law 22418
subst 22417 163 10233 10247 22419
subst 22380 22381 22374 22415 22420
* 142 25
+ 161 359
= 22422 22423
* 254 8
+ 255 257
= 22425 22426
all 22427
spec 74 127 3233
spec 22428 5 22429
spec 22424 9351 22430
subst 22373 22377 22374 22421 22431
subst 22373 22374 22348 22375 22432
refl 22370
law 22434
subst 22372 22364 22348 22433 22435
+ 1 22367
= 22368 22437
= 22366 1
* 51 9351
+ 1168 22440
+ 6769 21015
= 22442 1
+ 5 22440
+ 17 21015
= 22445 25
spec 56 9351 3233
refl 22444
law 22448
subst 22446 22440 9351 22447 22449
+ 1 21015
= 22442 22451
refl 22441
law 22453
subst 22452 1168 5 10399 22454
subst 22443 22444 22353 22450 22455
spec 21035 9351 21036
subst 22439 22441 22353 22456 22457
refl 22365
law 22459
subst 22438 22363 22353 22458 22460
subst 22369 22370 22357 22436 22461
spec 10406 22353 10407
subst 22356 22365 22357 22462 22463
subst 22356 22357 22350 22362 22464
* 10383 22341
* 10385 9765
= 22467 10404
= 9765 1
* 2114 5
* 10383 17
= 22471 1
+ 1168 69
+ 6769 556
= 22474 1
+ 5 69
+ 17 556
= 22477 25
refl 22476
law 22479
subst 22478 69 9351 21782 22480
= 22474 21906
refl 22473
law 22483
subst 22482 1168 5 10399 22484
subst 22475 22476 22353 22481 22485
= 21109 21112
spec 8812 17 8813
spec 22487 5 22488
subst 22472 22473 22353 22486 22489
= 9765 9354
refl 22341
law 22492
subst 22491 183 2114 13302 22493
subst 22469 22470 22353 22490 22494
refl 22466
law 22496
subst 22468 22341 22353 22495 22497
* 1 9765
= 22343 22499
subst 22500 689 10383 10433 22346
subst 22352 22466 22354 22498 22501
subst 22352 22354 22350 22465 22502
subst 22351 22342 22350 22503 22346
* 2114 10380
+ 17 570
* 10383 22506
= 22507 1
+ 9351 21881
+ 10380 22509
+ 572 21979
+ 22506 22511
= 22512 1
+ 10233 22509
+ 5 22514
+ 570 22511
+ 17 22516
= 22517 25
= 22516 1
+ 9351 22374
+ 570 21979
+ 572 22521
= 22522 21591
refl 22520
law 22524
subst 22523 22374 22348 22375 22525
+ 570 21591
+ 572 10238
= 22527 22528
+ 1685 8
+ 1685 1
+ 5 22531
= 22530 22532
all 22533
spec 34 10233 3233
spec 22534 9351 22535
spec 22529 21881 22536
subst 22519 22520 22349 22526 22537
refl 22515
law 22539
subst 22518 22514 22349 22538 22540
+ 22506 1
+ 17 10238
= 22542 22543
spec 19549 10233 19550
spec 22544 22509 22545
subst 22513 22515 22350 22541 22546
* 51 10380
* 17 10380
+ 22548 22549
* 51 22506
* 127 22506
+ 22551 22552
= 22553 1
+ 10380 22549
+ 22506 22552
= 22556 22542
= 22552 1
+ 69 22015
* 127 570
+ 556 22560
= 22561 1
+ 9351 22015
+ 572 22560
= 22564 21591
= 22560 1
* 9351 127
spec 21656 127 21657
* 556 142
= 22569 10244
refl 22025
law 22571
subst 22570 69 9351 21782 22572
= 1 22569
spec 21923 127 21924
subst 22574 22025 22015 22575 22572
subst 22566 22025 22567 22573 22576
subst 22566 22567 21881 22568 22577
refl 22563
law 22579
subst 22565 22015 21881 22578 22580
+ 1 22560
= 22561 22582
refl 22559
law 22584
subst 22583 69 9351 21782 22585
subst 22562 22563 22509 22581 22586
* 127 25
+ 556 246
= 22588 22589
spec 20467 5 20468
spec 22590 10233 22591
subst 22558 22559 22509 22587 22592
refl 22555
law 22594
subst 22557 22549 22509 22593 22595
+ 1 22552
= 22553 22597
= 22551 1
+ 1168 21692
* 51 570
+ 6769 22601
= 22602 1
+ 5 21692
+ 17 22601
= 22605 25
spec 56 10233 3233
refl 22604
law 22608
subst 22606 21692 10233 22607 22609
+ 1 22601
= 22602 22611
refl 22600
law 22613
subst 22612 1168 5 10399 22614
subst 22603 22604 10380 22610 22615
spec 21035 10233 21036
subst 22599 22600 10380 22616 22617
refl 22550
law 22619
subst 22598 22548 10380 22618 22620
subst 22554 22555 22510 22596 22621
spec 22487 10380 22488
subst 22508 22550 22510 22622 22623
subst 22508 22510 22350 22547 22624
* 2114 10198
* 10383 9774
= 22627 21109
refl 22626
law 22629
subst 22628 10198 10380 10437 22630
* 1 9774
= 22338 22632
refl 22332
law 22634
subst 22633 183 2114 13302 22635
subst 22340 22626 22505 22631 22636
subst 22340 22505 22350 22625 22637
subst 22340 22350 22342 22504 22638
subst 22340 22342 16678 22347 22639
subst 22339 22332 16678 22640 22635
* 18218 1
= 22642 22213
= 1 22335
= 22335 1
* 412 689
* 22646 16678
* 431 882
* 22648 18218
* 1 18218
= 22649 22650
spec 15318 689 15319
refl 22647
law 22653
subst 22651 22646 16678 22652 22654
= 1 22649
* 22648 1
* 431 892
= 22657 22658
spec 15388 689 15389
spec 22659 16678 22660
subst 22656 22647 22333 22661 22654
subst 22645 22647 22155 22655 22662
refl 22333
law 22664
subst 22644 22333 22155 22663 22665
refl 22156
law 22667
subst 22643 22155 22333 22666 22668
subst 22337 16678 22332 22641 22669
* 9774 1
* 17240 22671
* 22338 434
= 22672 22673
* 17286 59
* 889 2426
= 22675 22676
all 22677
* 9173 59
* 1818 70
= 22679 22680
all 22681
all 22682
spec 1305 183 3233
spec 22683 412 22684
spec 22678 10198 22685
spec 22674 22196 22686
subst 22331 22334 22156 22670 22687
refl 22217
law 22689
subst 22330 22217 22156 22688 22690
refl 22211
law 22692
subst 22329 22156 22217 22691 22693
subst 22216 22219 22202 22327 22694
+ 22208 1
= 22209 22696
refl 22207
law 22698
subst 22697 22154 22157 3233 22699
subst 22210 22211 22202 22695 22700
+ 22189 1
* 18219 22702
+ 22208 22305
= 22703 22704
* 22178 8
+ 22179 22311
= 22706 22707
all 22708
spec 74 16679 3233
spec 22709 22197 22710
spec 22705 1 22711
subst 22205 22207 22202 22701 22712
mp 22203 22204 22713
intro 22714
mp 22195 22199 22715
intro 22716
mp 22187 3233 22717
intro 22718
gen 22719
mp 22160 22176 22720
intro 22721
dne 22722
mp 22153 3233 22723
intro 22724
gen 22725
mp 22083 22144 22726
intro 22727
dne 22728
mp 22080 3233 22729
intro 22730
gen 22731
mp 758 3233 22732
intro 22733
dne 22734
intro 22735
intro 22736
intro 22737
intro 22738
gen 22739
gen 22740
gen 22741
gen 22742
mp 1335 22070 22743
intro 22744
* 643 69
= 22746 1
* 127 83
* 127 69
* 142 22749
= 22750 1
* 127 15310
* 161 163
= 1 22753
spec 22406 70 22407
refl 1301
law 22756
subst 22754 1301 22752 22755 22757
= 22750 359
= 22749 1
* 17 163
= 1 22761
= 22761 1
= 22761 70
refl 15310
law 22765
subst 22764 70 9354 21642 22766
subst 22763 22013 21877 22034 22767
subst 22762 15310 21877 22768 22766
* 17 64
= 22376 1
* 1 69
= 22385 59
refl 22772
law 22774
subst 22773 69 9351 21782 22775
* 9354 5
spec 21634 5 21635
* 70 5
= 22397 9354
refl 22779
law 22781
subst 22780 70 9354 21642 22782
= 1 22397
spec 15348 5 21647
subst 22784 22779 22770 22785 22782
subst 22771 22779 22777 22783 22786
subst 22771 22777 22772 22778 22787
subst 22771 22772 21877 22776 22788
= 22749 246
refl 83
law 22791
subst 22790 59 64 9357 22792
subst 22760 22770 21877 22789 22793
subst 22760 21877 15310 22769 22794
refl 22748
law 22796
subst 22759 83 15310 22795 22797
subst 22751 22752 1301 22758 22798
spec 20945 59 20948
subst 22747 22748 1301 22799 22800
gen 22801
gen 22802
gen 22803
gen 22804
mp 1306 22745 22805
intro 22806
* 183 1
* 17 253
s 22809
= 22808 22810
imp 22811 89
all 22812
imp 22813 89
s 59
* 6 22815
= 22816 1293
spec 22812 22815 3233
s 64
* 208 22819
* 1 9155
s 22821
= 22820 22822
* 6 5
s 22824
* 10618 22825
= 22826 1
+ 9155 22821
+ 9155 22828
+ 9155 22829
+ 1 22830
+ 1 22831
+ 1 22832
+ 51 22833
+ 51 22834
* 208 9725
s 22836
* 6 2548
s 22838
= 1 22839
= 22839 1
+ 22834 51
+ 1291 1292
+ 1291 22843
+ 1291 22844
+ 5 22845
+ 5 22846
+ 5 22847
+ 51 22848
+ 22849 51
= 22850 1
+ 22833 51
+ 51 22852
+ 22848 51
+ 51 22854
= 22855 677
= 22854 1
+ 51 22832
+ 1 22858
spec 21065 22832 21067
+ 22832 51
+ 1 22861
+ 22847 51
+ 5 22863
= 22864 8
= 22863 1
+ 51 22831
+ 1 22867
spec 21065 22831 21067
+ 22831 51
+ 1 22870
+ 22846 51
+ 5 22872
= 22873 8
= 22872 1
+ 51 22830
+ 1 22876
spec 21065 22830 21067
+ 22830 51
+ 1 22879
+ 22845 51
+ 5 22881
= 22882 8
= 22881 1
+ 51 22829
+ 9155 22885
+ 1291 677
= 22887 10838
spec 10829 51 10830
spec 22888 22829 22889
+ 22829 51
+ 9155 22891
+ 22844 51
+ 1291 22893
= 22894 2554
= 22893 1
+ 51 22828
+ 9155 22897
spec 22888 22828 22889
+ 22828 51
+ 9155 22900
+ 22843 51
+ 1291 22902
= 22903 2554
= 22902 1
+ 51 22821
+ 9155 22906
spec 22888 22821 22889
+ 22821 51
+ 9155 22909
+ 1292 51
+ 1291 22911
= 22912 2554
+ 1292 1
+ 1 1292
= 22914 22915
spec 15 22821 3233
spec 22916 51 22917
refl 22910
law 22919
subst 22913 22909 22906 22918 22920
+ 22843 1
+ 1291 22914
= 22922 22923
+ 253 5
+ 22925 1
= 22926 10826
all 22927
spec 23 9155 3233
spec 22928 22821 22929
spec 22924 51 22930
subst 22905 22910 22907 22921 22931
subst 22905 22907 22897 22908 22932
refl 22901
law 22934
subst 22904 22900 22897 22933 22935
+ 22844 1
+ 1291 22922
= 22937 22938
spec 22928 22828 22929
spec 22939 51 22940
subst 22896 22901 22898 22936 22941
subst 22896 22898 22885 22899 22942
refl 22892
law 22944
subst 22895 22891 22885 22943 22945
+ 22845 1
+ 1291 22937
= 22947 22948
spec 22928 22829 22929
spec 22949 51 22950
subst 22884 22892 22886 22946 22951
subst 22884 22886 22876 22890 22952
refl 22880
law 22954
subst 22883 22879 22876 22953 22955
+ 22846 1
+ 5 22947
= 22957 22958
spec 22 22830 19591
spec 22959 51 22960
subst 22875 22880 22877 22956 22961
subst 22875 22877 22867 22878 22962
refl 22871
law 22964
subst 22874 22870 22867 22963 22965
+ 22847 1
+ 5 22957
= 22967 22968
spec 22 22831 19591
spec 22969 51 22970
subst 22866 22871 22868 22966 22971
subst 22866 22868 22858 22869 22972
refl 22862
law 22974
subst 22865 22861 22858 22973 22975
+ 22848 1
+ 5 22967
= 22977 22978
spec 22 22832 19591
spec 22979 51 22980
subst 22857 22862 22859 22976 22981
subst 22857 22859 22834 22860 22982
refl 22853
law 22984
subst 22856 22852 22834 22983 22985
+ 22849 1
+ 51 22977
= 22987 22988
spec 6852 22833 6853
spec 22989 51 22990
subst 22851 22853 22835 22986 22991
s 22834
= 1 22850
+ 22834 0
s 22995
+ 22849 0
s 22997
= 22998 208
add0 22834
law 23000
refl 22996
law 23002
subst 22999 22995 22834 23001 23003
addS 22834 0
law 23005
subst 22851 22996 22993 23004 23006
refl 22842
law 23008
subst 22994 22842 22993 23007 23009
= 22839 208
= 22838 1
* 677 10724
* 6848 14743
= 23014 1
+ 1 22829
+ 10724 23016
+ 5 22844
+ 14743 23018
= 23019 1
+ 10723 23016
+ 51 23021
+ 14742 23018
+ 51 23023
= 23024 677
= 23023 1
+ 10722 23016
+ 1 23027
+ 14741 23018
+ 5 23029
= 23030 8
= 23029 1
+ 9155 23016
+ 1 23033
+ 1291 23018
+ 5 23035
= 23036 8
spec 10825 22829 10831
refl 23034
law 23039
subst 23037 23033 22831 23038 23040
+ 14741 1
= 23042 10824
spec 22 9155 19591
spec 23043 23016 23044
subst 23032 23034 22832 23041 23045
refl 23028
law 23047
subst 23031 23027 22832 23046 23048
+ 14742 1
+ 5 23042
= 23050 23051
spec 22 10722 19591
spec 23052 23016 23053
subst 23026 23028 22833 23049 23054
refl 23022
law 23056
subst 23025 23021 22833 23055 23057
+ 51 23050
= 14745 23059
spec 6852 10723 6853
spec 23060 23016 23061
subst 23020 23022 22834 23058 23062
* 51 10724
* 1 10724
+ 23064 23065
* 51 14743
* 5 14743
+ 23067 23068
= 23069 1
+ 10724 23065
+ 14743 23068
= 23072 14745
= 23068 1
* 1 10723
+ 52 23075
* 5 14742
+ 10743 23077
= 23078 1
+ 1 23075
+ 5 23077
= 23081 8
= 23077 1
* 1 10722
+ 9155 23084
* 5 14741
+ 1291 23086
= 23087 2554
* 5 8
+ 1291 59
= 23089 23090
spec 73 1 10754
spec 23091 9155 23092
refl 23085
law 23094
subst 23088 23084 22828 23093 23095
spec 23091 10722 23092
subst 23083 23085 22829 23096 23097
refl 23080
law 23099
subst 23082 23075 22829 23098 23100
+ 1 23077
= 23078 23102
refl 23076
law 23104
subst 23103 52 1 10747 23105
subst 23079 23080 23016 23101 23106
spec 10753 10723 10755
subst 23074 23076 23016 23107 23108
refl 23071
law 23110
subst 23073 23065 23016 23109 23111
+ 1 23068
= 23069 23113
= 23067 1
* 51 10723
+ 2534 23116
* 51 14742
+ 2534 23118
= 23119 1
+ 51 23116
+ 51 23118
= 23122 677
= 23118 1
* 51 10722
+ 55 23125
* 51 14741
+ 1168 23127
= 23128 1
+ 1 23125
+ 5 23127
= 23131 8
= 23127 1
* 51 9155
+ 55 23134
* 51 1291
+ 1168 23136
= 23137 1
+ 1 23134
+ 5 23136
= 23140 8
spec 56 9155 3233
refl 23139
law 23143
subst 23141 23134 9155 23142 23144
+ 1 23136
= 23137 23146
refl 23135
law 23148
subst 23147 55 1 8798 23149
subst 23138 23139 10722 23145 23150
spec 8960 1 8961
spec 8959 9155 23152
subst 23133 23135 10722 23151 23153
refl 23130
law 23155
subst 23132 23125 10722 23154 23156
+ 1 23127
= 23128 23158
refl 23126
law 23160
subst 23159 55 1 8798 23161
subst 23129 23130 10723 23157 23162
spec 8959 10722 23152
subst 23124 23126 10723 23163 23164
refl 23121
law 23166
subst 23123 23116 10723 23165 23167
+ 1 23118
= 23119 23169
refl 23117
law 23171
subst 23170 2534 51 6888 23172
subst 23120 23121 10724 23168 23173
spec 8956 10723 8962
subst 23115 23117 10724 23174 23175
refl 23066
law 23177
subst 23114 23064 10724 23176 23178
subst 23070 23071 23017 23112 23179
spec 8811 10724 10783
subst 23015 23066 23017 23180 23181
subst 23015 23017 22834 23063 23182
* 677 9725
* 6848 2548
= 23185 8809
refl 23184
law 23187
subst 23186 9725 10724 10799 23188
* 1 2548
= 22838 23190
refl 22836
law 23192
subst 23191 208 677 10093 23193
subst 23012 23184 23013 23189 23194
subst 23012 23013 22834 23183 23195
refl 22837
law 23197
subst 23011 22836 22834 23196 23198
subst 22841 22993 22842 23010 23199
subst 22841 22842 22835 22992 23200
subst 22840 22837 22835 23201 23198
+ 51 10722
* 6846 23203
+ 51 14741
* 14656 23205
= 23206 1
+ 1 23016
+ 51 23208
+ 23203 23209
+ 5 23018
+ 51 23211
+ 23205 23212
= 23213 1
+ 10722 23209
+ 51 23215
+ 14741 23212
+ 51 23217
= 23218 677
= 23217 1
+ 9155 23209
+ 1 23221
+ 1291 23212
+ 5 23223
= 23224 8
= 23223 1
+ 9155 23208
+ 51 23227
+ 1291 23211
+ 51 23229
= 23230 677
= 23229 1
spec 10825 23016 10831
subst 23232 23034 22832 23041 23233
refl 23228
law 23235
subst 23231 23227 22832 23234 23236
spec 22888 23208 22889
subst 23226 23228 22858 23237 23238
refl 23222
law 23240
subst 23225 23221 22858 23239 23241
spec 23043 23209 23044
subst 23220 23222 22859 23242 23243
subst 23220 22859 22834 22860 23244
refl 23216
law 23246
subst 23219 23215 22834 23245 23247
+ 23205 1
+ 51 23042
= 23249 23250
spec 6852 10722 6853
spec 23251 23209 23252
subst 23214 23216 22835 23248 23253
* 51 23203
* 677 23203
+ 23255 23256
* 51 23205
* 6848 23205
+ 23258 23259
= 23260 1
+ 23203 23256
+ 23205 23259
= 23263 23249
= 23259 1
+ 1 22828
+ 23203 23266
+ 5 22843
+ 23205 23268
= 23269 1
+ 10722 23266
+ 51 23271
+ 14741 23268
+ 51 23273
= 23274 677
= 23273 1
+ 9155 23266
+ 1 23277
+ 1291 23268
+ 5 23279
= 23280 8
spec 10825 22828 10831
refl 23278
law 23283
subst 23281 23277 23016 23282 23284
spec 23043 23266 23044
subst 23276 23278 23208 23285 23286
refl 23272
law 23288
subst 23275 23271 23208 23287 23289
spec 23251 23266 23252
subst 23270 23272 23209 23290 23291
* 1 23203
+ 23255 23293
* 5 23205
+ 23258 23295
= 23296 1
+ 23203 23293
+ 23205 23295
= 23299 23249
= 23295 1
+ 52 23084
+ 10743 23086
= 23303 1
+ 1 23084
+ 5 23086
= 23306 8
refl 23305
law 23308
subst 23307 23084 22828 23093 23309
+ 1 23086
= 23303 23311
refl 23302
law 23313
subst 23312 52 1 10747 23314
subst 23304 23305 23266 23310 23315
spec 10753 10722 10755
subst 23301 23302 23266 23316 23317
refl 23298
law 23319
subst 23300 23293 23266 23318 23320
+ 1 23295
= 23296 23322
= 23258 1
+ 2534 23125
+ 2534 23127
= 23326 1
+ 51 23125
+ 51 23127
= 23329 677
refl 23328
law 23331
subst 23330 23125 10722 23154 23332
= 23326 23158
refl 23325
law 23335
subst 23334 2534 51 6888 23336
subst 23327 23328 23203 23333 23337
spec 8956 10722 8962
subst 23324 23325 23203 23338 23339
refl 23294
law 23341
subst 23323 23255 23203 23340 23342
subst 23297 23298 23267 23321 23343
spec 8811 23203 10783
subst 23265 23294 23267 23344 23345
subst 23265 23267 23209 23292 23346
refl 23262
law 23348
subst 23264 23256 23209 23347 23349
+ 1 23259
= 23260 23351
refl 23257
law 23353
subst 23352 23255 23203 23340 23354
subst 23261 23262 23210 23350 23355
spec 14687 23203 14688
subst 23207 23257 23210 23356 23357
subst 23207 23210 22835 23254 23358
* 208 1
s 23360
* 6846 23361
* 14656 22825
= 23363 14685
= 22825 1
+ 10722 51
+ 14741 51
= 23367 1
+ 1 10801
spec 21065 9155 21067
+ 1 10846
+ 5 10848
= 23372 8
refl 23371
law 23374
subst 23373 10846 10801 10847 23375
spec 23043 51 23044
subst 23368 23371 23369 23376 23377
subst 23368 23369 23203 23370 23378
s 10722
= 1 23367
+ 10722 0
s 23382
+ 14741 0
s 23384
= 23385 208
add0 10722
law 23387
refl 23383
law 23389
subst 23386 23382 10722 23388 23390
addS 10722 0
law 23392
subst 23368 23383 23380 23391 23393
refl 23366
law 23395
subst 23381 23366 23380 23394 23396
= 22825 208
= 22824 1
= 22824 64
refl 23360
law 23401
subst 23400 208 677 10093 23402
subst 23399 14659 10722 14675 23403
refl 23361
law 23405
subst 23398 23360 10722 23404 23406
subst 23365 23380 23366 23397 23407
subst 23365 23366 23203 23379 23408
refl 23362
law 23410
subst 23364 23361 23203 23409 23411
* 1 22825
= 22826 23413
* 14647 23361
refl 23415
law 23416
subst 23414 14647 6846 14727 23417
subst 22827 23362 23204 23412 23418
subst 22827 23204 22835 23359 23419
subst 22827 22835 22837 23202 23420
subst 22823 208 5 14643 23421
mp 22817 22818 23422
intro 23423
mp 22814 3233 23424
intro 23425
gen 23426
mp 211 14615 23427
intro 23428
dne 23429
intro 23430
gen 23431
mp 1299 22807 23432
intro 23433
imp 1279 89
all 23435
= 18602 17
imp 23437 89
all 23438
imp 23439 89
imp 23440 89
imp 1507 23441
imp 23442 89
imp 23443 89
all 23444
imp 23445 89
spec 706 14640 3233
spec 23446 17 23447
imp 1515 89
all 23449
imp 23450 89
spec 23449 1 3233
imp 18609 1515
* 1315 1
+ 23454 5
= 23455 412
imp 23456 89
all 23457
imp 23458 89
imp 23459 89
imp 16409 23460
imp 23461 89
imp 23462 16418
all 23463
= 1272 431
imp 23465 89
all 23466
imp 23467 89
imp 23468 89
imp 1192 23469
imp 23470 89
= 431 1194
imp 23472 89
all 23473
imp 23474 89
imp 23475 89
imp 1192 23476
imp 23477 89
imp 23471 23478
all 23479
all 23480
spec 1283 127 3233
spec 23481 17 23482
spec 23464 5 23483
spec 23453 1 23484
mp 1279 23485 3233
mp 1201 23452 23486
intro 23487
mp 23451 3233 23488
intro 23489
gen 23490
mp 23436 23448 23491
intro 23492
dne 23493
gen 23494
gen 23495
gen 23496
mp 1290 23434 23497
intro 23498
mp 1278 3233 18748
intro 23500
dne 23501
mp 1192 3233 23502
mp 1276 3233 3233
intro 23504
intro 23505
mp 1278 3233 23506
intro 23507
dne 23508
spec 1390 1 3233
= 1 18761
subst 23511 1272 142 3233 18771
subst 8087 1272 1194 18772 23512
mp 1195 23510 23513
intro 23514
mp 1392 3233 23515
intro 23516
gen 23517
mp 1275 23509 23518
intro 23519
dne 23520
mp 1198 23503 23521
intro 23522
intro 23523
gen 23524
gen 23525
gen 23526
gen 23527
mp 1284 23499 23528
intro 23529
imp 10653 666
imp 681 23531
all 23532
imp 23533 1260
imp 23534 89
imp 23535 89
imp 681 23536
imp 23537 89
imp 23538 89
all 23539
imp 23540 89
imp 1268 23541
all 23542
imp 289 666
imp 681 23544
all 23545
imp 23546 215
imp 23547 89
imp 23548 89
imp 681 23549
imp 23550 89
imp 23551 89
all 23552
imp 23553 89
ind 1268
= 59 183
imp 23556 89
all 23557
imp 23558 89
imp 289 23559
imp 681 23560
all 23561
imp 117 89
imp 23562 23563
imp 23564 89
imp 23565 89
imp 687 23566
imp 23567 89
spec 23552 208 3233
mp 687 3233 22085
= 677 0
imp 23571 89
all 23572
imp 23573 89
spec 196 0 3233
spec 7579 1 7580
spec 7578 0 23576
mp 681 23577 3233
mp 289 23578 3233
mp 23574 23575 23579
intro 23580
dne 23581
intro 23582
intro 23583
gen 23584
mp 23562 3233 23585
mp 117 23586 18584
intro 23587
mp 23565 23570 23588
intro 23589
mp 23568 23569 23590
intro 23591
mp 23554 23555 23592
= 8 882
imp 23594 89
all 23595
imp 23596 89
imp 23597 666
imp 681 23598
all 23599
imp 23600 9514
imp 23601 89
imp 23602 89
imp 681 23603
imp 23604 89
imp 23605 89
all 23606
imp 23607 89
* 5 183
= 677 23609
imp 23610 89
all 23611
imp 23612 89
* 17 689
= 59 23614
imp 23615 89
all 23616
imp 23617 89
imp 10653 23618
imp 681 23619
all 23620
= 128 23609
imp 23622 89
all 23623
imp 23624 89
imp 23625 89
imp 23621 23626
imp 23627 89
imp 23628 89
imp 23613 23629
imp 23630 89
spec 23606 10793 3233
= 677 183
imp 23633 89
all 23634
imp 23635 89
spec 1244 1 3233
spec 1243 6 23637
mp 681 23638 3233
spec 687 5 3233
mp 23636 23639 23640
mp 23613 3233 23641
= 1 183
imp 23643 89
= 70 163
imp 23645 89
all 23646
imp 23647 89
imp 2883 23648
spec 1105 1 3233
spec 1104 5 23650
spec 23649 183 23651
imp 1310 783
imp 681 23653
spec 23654 1 3233
mp 681 23655 3233
spec 777 17 8857
spec 224 183 9836
mp 10653 23658 3233
mp 23644 23659 3233
mp 693 23657 23660
mp 1256 23656 23661
mp 666 23652 23662
mp 23618 3233 23663
intro 23664
= 64 23609
spec 23616 5 3233
= 9354 23614
subst 1159 1 183 3233 5091
* 1 689
= 694 23670
spec 66 183 3233
spec 23671 5 23672
subst 23668 183 1 23669 23673
mp 23666 23667 23674
intro 23675
mp 23618 3233 23676
intro 23677
mp 23644 23665 23678
intro 23679
dne 23680
intro 23681
intro 23682
gen 23683
mp 23621 3233 23684
= 8 23609
imp 23686 89
all 23687
imp 23688 89
spec 14563 1 14564
spec 14205 10793 23690
mp 136 23691 3233
spec 1251 1 3233
spec 1250 6 23693
mp 23636 23694 23640
mp 23689 23692 23695
mp 23625 23685 23696
intro 23697
mp 23628 23642 23698
intro 23699
mp 23631 23632 23700
intro 23701
intro 23702
mp 136 3233 3233
intro 23704
intro 23705
mp 1261 3233 23706
intro 23707
dne 23708
mp 136 23703 23709
intro 23710
mp 1259 3233 3233
intro 23712
intro 23713
mp 1261 3233 23714
intro 23715
dne 23716
mp 1259 23711 23717
intro 23718
mp 1262 3233 3233
intro 23720
intro 23721
mp 1264 3233 23722
intro 23723
dne 23724
mp 1262 23719 23725
intro 23726
mp 1264 3233 17920
intro 23728
dne 23729
mp 681 23727 23730
intro 23731
mp 1265 23732 3233
mp 23608 3233 23733
intro 23734
gen 23735
mp 1267 3233 23736
intro 23737
dne 23738
intro 23739
gen 23740
mp 23543 23593 23741
gen 23742
mp 1270 23530 23743
intro 23744
+ 13660 1
= 23746 69
imp 23747 89
all 23748
imp 23749 89
= 25 13660
imp 23751 89
all 23752
imp 23753 89
= 128 20455
imp 23755 89
all 23756
imp 23757 89
+ 20455 1
= 23759 5
imp 23760 89
all 23761
imp 23762 89
imp 23763 136
imp 23758 23764
spec 14206 10743 14207
spec 23765 59 23766
= 5 10743
imp 924 136
spec 125 5 3233
spec 23769 10743 23770
= 1 13660
refl 10743
law 23773
subst 23772 10743 5 9388 23774
mp 23768 23771 23775
mp 23754 23767 23776
= 23759 163
imp 23778 89
all 23779
imp 23780 89
imp 681 23781
imp 9582 23782
= 162 357
imp 23784 89
all 23785
imp 23786 89
imp 123 23787
imp 9586 23788
all 23789
spec 9508 5 9509
spec 23790 51 23791
spec 23783 1 23792
mp 9473 23793 9520
mp 681 23794 3233
mp 23750 23777 23795
intro 23796
gen 23797
gen 23798
mp 1252 23745 23799
intro 23800
+ 2534 1
= 23802 69
imp 23803 89
all 23804
imp 23805 89
= 23802 5
imp 23807 89
all 23808
imp 23809 89
imp 23810 681
imp 2538 23811
spec 7579 2534 7580
spec 23812 59 23813
= 51 2534
imp 9341 681
spec 125 51 3233
spec 23816 2534 23817
mp 23815 23818 7155
mp 2538 23814 23819
= 23802 163
imp 23821 89
all 23822
imp 23823 89
imp 681 23824
imp 732 23825
= 19185 357
imp 23827 89
all 23828
imp 23829 89
imp 123 23830
imp 967 23831
all 23832
spec 19200 5 19201
spec 23833 51 23834
spec 23826 1 23835
mp 755 23836 3233
mp 681 23837 3233
mp 23806 23820 23838
intro 23839
intro 23840
gen 23841
gen 23842
mp 1245 23801 23843
intro 23844
= 51 1175
imp 23846 89
all 23847
imp 23848 89
imp 23849 89
imp 1173 23850
imp 23851 89
= 51 1194
imp 23853 89
all 23854
imp 23855 89
imp 23856 89
imp 1192 23857
imp 23858 89
s 20734
+ 23860 1
= 23861 1207
imp 23862 89
all 23863
imp 23864 89
+ 1212 20734
= 51 23866
imp 23867 89
all 23868
imp 23869 89
imp 23870 89
imp 23865 23871
imp 23872 89
imp 23859 23873
imp 1186 23874
all 23875
all 23876
imp 23852 89
imp 23877 23878
imp 23879 89
imp 23880 89
imp 23852 23881
imp 23882 89
imp 23883 89
all 23884
imp 23885 89
spec 1234 51 3233
s 2534
= 1135 23888
imp 23889 89
all 23890
imp 23891 89
* 1 23888
+ 23893 51
= 51 23894
imp 23895 89
all 23896
imp 23897 89
imp 23898 89
imp 23892 23899
imp 23900 89
* 183 51
s 23902
= 7 23903
imp 23904 89
all 23905
imp 23906 89
* 1 23903
+ 23908 5
= 51 23909
imp 23910 89
all 23911
imp 23912 89
imp 23913 89
imp 23907 23914
imp 23915 89
+ 10253 1
* 1205 51
s 23918
= 23917 23919
imp 23920 89
all 23921
imp 23922 89
* 1 23919
+ 23924 10233
= 51 23925
imp 23926 89
all 23927
imp 23928 89
imp 23929 89
imp 23923 23930
imp 23931 89
imp 23916 23932
imp 1186 23933
all 23934
all 23935
imp 23901 89
imp 23936 23937
imp 23938 89
imp 23939 89
imp 23901 23940
imp 23941 89
spec 23884 51 3233
= 8911 23888
spec 23890 0 3233
= 1 23888
= 23888 1
= 23888 208
refl 23888
law 23949
subst 23948 2534 51 6888 23950
subst 23947 272 5051 5069 23951
subst 23946 23888 5051 23952 23950
subst 8914 5051 23888 23953 8919
mp 23944 23945 23954
intro 23955
mp 23892 3233 23956
* 0 23888
+ 23958 51
= 51 23959
spec 23896 0 3233
= 1 23959
= 23959 1
+ 0 51
spec 3 51 3233
= 23959 9003
= 23958 1
* 0 5051
spec 49 5051 3233
= 23958 48
refl 23958
law 23971
subst 23970 23888 5051 23952 23972
subst 23967 23968 0 23969 23973
refl 23959
law 23975
subst 23966 23958 0 23974 23976
subst 23963 23964 51 23965 23977
subst 23962 23959 51 23978 23976
mp 23960 23961 23979
intro 23980
mp 23898 23957 23981
intro 23982
mp 23901 3233 23983
mp 23936 3233 18005
mp 23901 23985 23983
intro 23986
mp 23939 23984 23987
intro 23988
mp 23942 23943 23989
intro 23990
mp 23886 23887 23991
intro 23992
gen 23993
mp 1237 23845 23994
intro 23995
intro 9269
gen 23997
mp 1167 23996 23998
intro 23999
mp 299 3233 11560
intro 24001
intro 24002
intro 24003
intro 24004
gen 24005
gen 24006
gen 24007
mp 1154 24000 24008
intro 24009
imp 1064 666
imp 666 1064
imp 24012 89
imp 24011 24013
= 59 20272
imp 24015 89
all 24016
imp 24017 89
imp 24018 783
imp 783 24018
imp 24020 89
imp 24019 24021
imp 24022 89
imp 11522 24023
imp 11526 787
imp 787 11526
imp 24026 89
imp 24025 24027
imp 24028 89
imp 1109 24029
all 24030
spec 1121 5 3233
spec 24031 17 24032
spec 24024 1 24033
mp 1125 24034 3233
mp 24011 3233 3233
intro 24036
intro 24037
mp 24014 24035 24038
intro 24039
dne 24040
subst 322 69 9351 21782 3233
mp 1064 24041 24042
intro 24043
mp 1126 3233 24044
= 1 556
refl 69
law 24047
subst 24046 69 9351 21782 24048
spec 23649 17 23651
mp 666 24050 3233
subst 322 9351 69 24049 24051
intro 24052
mp 1127 24045 24053
intro 24054
intro 24055
gen 24056
gen 24057
gen 24058
mp 1134 24010 24059
intro 24060
= 59 163
imp 24062 89
all 24063
imp 24064 89
imp 783 1086
imp 666 24066
all 24067
imp 24068 89
imp 1082 24069
imp 24070 89
imp 24071 89
imp 97 24072
imp 24073 89
= 55 127
imp 24075 89
all 24076
imp 24077 89
imp 787 1086
imp 783 24079
all 24080
imp 24081 89
imp 24078 24082
imp 24083 89
imp 24084 89
imp 1082 24085
imp 24086 89
= 59 643
imp 24088 89
all 24089
imp 24090 89
* 142 51
= 59 24092
imp 24093 89
all 24094
imp 24095 89
imp 24091 24096
imp 11526 24097
imp 24087 24098
= 55 142
imp 24100 89
all 24101
imp 24102 89
imp 823 1086
imp 787 24104
all 24105
imp 24106 89
imp 24103 24107
imp 24108 89
imp 24109 89
imp 24078 24110
imp 24111 89
= 59 13660
imp 24113 89
all 24114
imp 24115 89
imp 1060 24116
imp 1064 24117
imp 24112 24118
all 24119
imp 1042 787
imp 823 24121
all 24122
imp 24123 89
imp 1034 24124
imp 24125 89
imp 24126 89
imp 1038 24127
imp 24128 89
imp 1056 1064
imp 1060 24130
imp 24129 24131
all 24132
all 24133
spec 1071 1 3233
spec 1070 5 24135
spec 24134 51 24136
spec 24120 17 24137
spec 24099 1 24138
spec 1097 1 3233
spec 1096 5 24140
mp 1109 24141 3233
mp 24074 24139 24142
= 9354 70
spec 24063 17 3233
subst 14588 70 9354 21642 14585
mp 24144 24145 24146
intro 24147
mp 24065 24143 24148
mp 1113 24149 3233
subst 322 13660 17 13661 24150
intro 24151
mp 1114 3233 24152
= 70 357
imp 24154 89
all 24155
imp 24156 89
imp 7311 24157
spec 1104 17 23650
spec 24158 5 24159
mp 783 24160 3233
intro 24161
mp 1115 24153 24162
intro 24163
intro 24164
gen 24165
gen 24166
gen 24167
mp 1122 24061 24168
intro 24169
= 359 556
imp 24171 89
all 24172
imp 24173 89
* 127 64
= 24175 69
spec 24172 64 3233
* 142 9351
= 24178 1
* 246 5
* 357 17
= 24181 9354
refl 24180
law 24183
subst 24182 246 17 3233 24184
= 1 24181
spec 20946 1 20947
spec 20499 5 24187
subst 24186 24180 24175 24188 24184
subst 24179 24180 69 24185 24189
mp 24176 24177 24190
intro 24191
mp 24174 3233 24192
intro 24193
gen 24194
mp 249 3233 24195
intro 24196
dne 24197
intro 24198
gen 24199
gen 24200
gen 24201
mp 1106 24170 24202
intro 24203
spec 97 5 3233
mp 1082 3233 24205
spec 97 1 3233
mp 97 3233 24207
spec 1074 1 3233
spec 1073 51 24209
spec 11518 1 3233
mp 783 24211 3233
mp 666 24212 3233
mp 269 24210 24213
intro 24214
intro 24215
gen 24216
mp 1089 24208 24217
intro 24218
mp 1092 24206 24219
intro 24220
intro 24221
gen 24222
gen 24223
mp 1098 24204 24224
intro 24225
spec 92 5 3233
subst 299 5 1 3233 24227
intro 24228
gen 24229
gen 24230
mp 1075 24226 24231
intro 24232
= 59 16274
imp 24234 89
all 24235
imp 24236 89
= 59 1685
imp 24238 89
all 24239
imp 24240 89
* 142 431
= 59 24242
imp 24243 89
all 24244
imp 24245 89
= 59 16352
imp 24247 89
all 24248
imp 24249 89
imp 24250 666
imp 24246 24251
all 24252
imp 24253 89
imp 24241 24254
imp 24255 89
imp 24256 89
imp 24237 24257
imp 24258 89
imp 24259 89
all 24260
* 254 603
= 59 24262
imp 24263 89
all 24264
imp 24265 89
imp 24266 788
all 24267
imp 24268 89
imp 666 24269
imp 24270 89
imp 24271 89
imp 24246 24272
imp 24273 89
imp 24274 89
all 24275
imp 24276 89
spec 1009 20734 3233
spec 24277 10233 24278
= 70 20272
imp 24280 89
all 24281
imp 24282 89
= 246 1685
imp 24284 89
all 24285
imp 24286 89
= 246 16274
imp 24288 89
all 24289
imp 24290 89
mp 24256 3233 3233
intro 24292
intro 24293
mp 24258 3233 24294
intro 24295
dne 24296
mp 24253 3233 3233
intro 24298
intro 24299
mp 24255 24297 24300
intro 24301
dne 24302
spec 24252 17 24303
= 1052 1052
spec 24289 254 3233
refl 1052
law 24307
mp 24305 24306 24308
intro 24309
mp 24291 24304 24310
= 570 570
spec 24285 142 3233
refl 570
law 24314
mp 24312 24313 24315
intro 24316
mp 24287 24311 24317
= 246 19477
imp 24319 89
all 24320
imp 24321 89
= 70 19477
imp 24323 89
all 24324
imp 24325 89
imp 299 7918
imp 813 24327
imp 322 14296
imp 4788 24329
all 24330
spec 1014 17 3233
spec 24331 5 24332
spec 24328 20272 24333
= 246 16352
imp 24335 89
all 24336
imp 24337 89
= 246 24242
imp 24339 89
all 24340
imp 24341 89
= 59 16379
imp 24343 89
all 24344
imp 24345 89
imp 24346 783
imp 24266 24347
= 70 16352
imp 24349 89
all 24350
imp 24351 89
all 24348
imp 24353 89
imp 24352 24354
= 70 24242
imp 24356 89
all 24357
imp 24358 89
imp 24355 89
imp 24360 89
imp 24359 24361
mp 24360 3233 3233
intro 24363
intro 24364
mp 24362 3233 24365
intro 24366
dne 24367
mp 24353 3233 3233
intro 24369
intro 24370
mp 24355 24368 24371
intro 24372
dne 24373
spec 24348 17 24374
mp 24342 24375 3233
mp 24338 24376 3233
mp 250 24334 24377
= 59 15303
imp 24379 89
all 24380
imp 24381 89
* 6957 1
= 24383 255
imp 24384 89
all 24385
imp 24386 89
imp 322 24387
* 9609 1
= 24389 413
imp 24390 89
all 24391
imp 24392 89
imp 322 24393
all 24394
spec 1023 127 3233
spec 24395 1 24396
spec 24388 142 24397
imp 2408 1042
imp 2191 24399
= 257 412
imp 24401 89
all 24402
imp 24403 89
all 24400
imp 24405 89
imp 24404 24406
= 257 431
imp 24408 89
all 24409
imp 24410 89
imp 24407 89
imp 24412 89
imp 24411 24413
mp 24412 3233 3233
intro 24415
intro 24416
mp 24414 3233 24417
intro 24418
dne 24419
mp 24405 3233 3233
intro 24421
intro 24422
mp 24407 24420 24423
intro 24424
dne 24425
spec 24400 1 24426
= 20497 24242
imp 24428 89
all 24429
imp 24430 89
imp 961 89
imp 24387 322
imp 8304 24433
imp 5265 89
imp 24393 322
imp 24435 24436
all 24437
spec 1029 127 3233
spec 24438 1 24439
spec 24434 412 24440
mp 24432 24441 3233
= 1 357
refl 246
law 24444
subst 24443 246 5 3233 24445
mp 24359 3233 3233
intro 24447
intro 24448
mp 24362 3233 24449
intro 24450
dne 24451
subst 24266 5 246 24446 24452
mp 24431 24442 24453
mp 2408 24427 24454
= 20497 16352
imp 24456 89
all 24457
imp 24458 89
spec 24434 254 24440
mp 24432 24460 3233
mp 24352 3233 3233
intro 24462
intro 24463
mp 24355 24368 24464
intro 24465
dne 24466
subst 24346 5 246 24446 24467
mp 24459 24461 24468
mp 1042 24455 24469
mp 823 24398 24470
subst 24382 246 5 3233 24471
mp 24326 24378 24472
mp 24322 3233 24473
intro 24474
gen 24475
mp 298 24318 24476
intro 24477
dne 24478
mp 24283 3233 24479
intro 24480
gen 24481
mp 24261 24279 24482
intro 24483
dne 24484
mp 1064 3233 24485
intro 24486
= 1 572
= 1845 0
spec 49 17 3233
subst 24489 0 5 9824 24490
refl 9351
law 24492
subst 24488 9351 0 24491 24493
spec 102 1 3233
subst 322 0 9351 24494 24495
mp 1064 3233 24496
intro 24497
mp 2662 24487 24498
intro 24499
dne 24500
intro 24501
intro 24502
intro 24503
gen 24504
gen 24505
gen 24506
gen 24507
gen 24508
mp 1072 24233 24509
intro 24510
spec 248 1 3233
spec 213 127 3233
mp 24432 24513 3233
= 163 17
* 163 208
= 24516 235
* 161 208
* 127 208
= 24518 24519
= 161 127
imp 24520 24521
* 586 208
= 24523 236
= 586 5
imp 24524 24525
all 24526
spec 244 163 3233
spec 24527 17 24528
spec 24522 1 24529
= 22404 246
* 161 254
= 24532 1
* 643 5
* 2476 17
= 24535 1
spec 20129 17 20130
subst 24536 161 570 24537 3233
= 1 24535
* 19477 17
= 24540 1
* 127 20734
* 142 1052
= 24543 1
* 10233 142
spec 22394 142 22395
* 163 142
= 24532 15042
refl 24547
law 24549
subst 24548 163 10233 10247 24550
= 1 24532
spec 22406 142 22407
subst 24552 24547 24542 24553 24550
subst 24544 24547 24545 24551 24554
subst 24544 24545 20273 24546 24555
* 127 357
* 142 6957
= 24558 359
spec 20129 5 20130
refl 24557
law 24561
subst 24559 357 20734 24560 24562
= 20100 20149
spec 20946 142 20947
spec 24564 5 24565
subst 24541 24557 24542 24563 24566
subst 24541 24542 20273 24556 24567
= 24535 9354
spec 20129 127 20130
refl 24534
law 24571
subst 24569 643 20272 24570 24572
subst 24536 21675 20273 24568 24573
subst 24539 24534 20273 24574 24572
subst 24533 24545 20273 24546 24551
subst 24533 20273 24534 24575 24576
subst 24533 24534 570 24538 24577
subst 24531 142 208 3233 24578
mp 24517 24530 24579
mp 24515 3233 24580
intro 24581
gen 24582
mp 11673 24514 24583
intro 24584
dne 24585
mp 319 24512 24586
intro 24587
mp 250 3233 24588
intro 24589
gen 24590
mp 1019 3233 24591
intro 24592
dne 24593
intro 24594
intro 24595
gen 24596
gen 24597
gen 24598
mp 1030 24511 24599
intro 24600
= 20943 161
imp 24602 89
all 24603
imp 24604 89
spec 24603 1 3233
= 24534 1
* 142 163
= 24608 359
refl 21922
law 24610
subst 24609 70 5 3233 24611
= 1 24608
= 24608 1
* 127 9354
* 142 10233
= 24616 1
* 1 556
* 5 643
= 24619 59
refl 24618
law 24621
subst 24620 556 572 20636 24622
* 1845 17
spec 20958 17 20959
* 246 17
* 357 127
= 24627 1845
refl 24626
law 24629
subst 24628 246 1845 21118 24630
= 1 24627
spec 20499 17 24187
subst 24632 24626 24615 24633 24630
subst 24617 24626 24624 24631 24634
subst 24617 24624 24618 24625 24635
subst 24617 24618 20251 24623 24636
subst 24609 70 9354 21642 24611
subst 24614 24615 20251 24637 24638
subst 24613 21922 20251 24639 24611
= 21675 1
* 17 1845
= 24542 1
* 9354 127
spec 21634 127 21635
* 70 127
= 24547 10244
refl 24646
law 24648
subst 24647 70 9354 21642 24649
= 1 24547
spec 15348 127 21647
subst 24651 24646 24642 24652 24649
subst 24643 24646 24644 24650 24653
subst 24643 24644 20251 24645 24654
= 24557 246
refl 21655
law 24657
subst 24656 246 1845 21118 24658
spec 20496 1 20502
subst 24641 21655 24642 24659 24660
subst 24641 24642 20251 24655 24661
= 24534 64
refl 1016
law 24664
subst 24663 556 572 20636 24665
subst 24607 20584 20251 24662 24666
subst 24607 20251 21922 24640 24667
subst 24607 21922 163 24612 24668
mp 1017 24606 24669
intro 24670
mp 24605 3233 24671
intro 24672
gen 24673
mp 321 3233 24674
intro 24675
dne 24676
intro 24677
gen 24678
gen 24679
gen 24680
mp 1024 24601 24681
intro 24682
= 20498 17
spec 459 59 3233
* 254 69
= 24686 1
* 6957 5
= 24688 1
= 24688 64
refl 20497
law 24691
subst 24690 357 127 3233 24692
subst 24689 246 17 3233 24693
= 1 24688
* 254 70
= 24383 24696
spec 20142 5 20143
spec 24697 1 24698
subst 24695 20497 20498 24699 24692
subst 24687 20497 17 24694 24700
mp 24684 24685 24701
intro 24702
mp 461 3233 24703
intro 24704
gen 24705
mp 249 3233 24706
intro 24707
dne 24708
mp 11567 3233 24709
intro 24710
gen 24711
mp 249 3233 24712
intro 24713
dne 24714
intro 24715
intro 24716
gen 24717
gen 24718
gen 24719
mp 1015 24683 24720
intro 24721
imp 823 788
all 24723
imp 24724 89
imp 666 24725
imp 24726 89
imp 24727 89
imp 787 24728
imp 24729 89
imp 24730 89
all 24731
imp 24732 89
imp 9582 24733
imp 19124 1004
all 24735
spec 1007 5 3233
spec 24736 5 24737
spec 24734 1 24738
mp 9473 24739 9520
gen 24740
gen 24741
mp 1010 24722 24742
intro 24743
= 25 689
imp 24745 89
all 24746
imp 24747 89
imp 24748 1004
all 24749
all 24750
imp 1007 24751
all 24752
= 25 0
imp 24754 89
all 24755
imp 24756 89
imp 24757 1004
all 24758
all 24759
ind 1007
imp 783 667
all 24762
imp 24763 89
imp 92 24764
imp 24765 89
imp 24766 89
imp 666 24767
imp 24768 89
spec 1002 1 3233
imp 9386 89
all 24771
imp 24772 89
imp 783 783
imp 666 24774
all 24775
imp 24776 89
imp 24773 24777
imp 24778 89
imp 24779 89
imp 322 24780
imp 24781 89
spec 290 5 3233
mp 24757 24783 3233
subst 750 5 0 24784 5221
spec 675 1 3233
subst 24782 0 5 24785 24786
mp 24769 24770 24787
intro 24788
intro 24789
gen 24790
gen 24791
mp 24760 24761 24792
imp 726 1159
= 733 17
imp 24795 89
all 24796
imp 24797 89
imp 24798 89
imp 711 24799
imp 24800 89
imp 732 24801
imp 24802 89
imp 24794 24803
imp 24804 89
imp 24805 89
all 24806
spec 774 5 7179
imp 991 89
all 24809
imp 24810 89
imp 840 89
all 24812
imp 18197 1004
imp 18326 1004
all 24815
spec 24816 1 3233
spec 24814 17 24817
spec 777 127 8857
= 128 882
imp 24820 89
all 24821
imp 24822 89
spec 14126 689 14128
mp 24802 3233 3233
intro 24825
intro 24826
mp 24804 3233 24827
intro 24828
dne 24829
mp 732 24830 8270
mp 711 3233 3233
intro 24832
intro 24833
mp 24800 24831 24834
intro 24835
dne 24836
mp 711 24824 24837
mp 24823 24838 3233
mp 21220 24819 24839
mp 1310 24818 24840
imp 1042 824
all 24842
imp 24843 89
imp 787 24844
imp 24845 89
imp 24846 89
imp 823 24847
imp 24848 89
imp 24849 89
all 24850
imp 24851 89
spec 24850 1 3233
= 17 127
imp 2803 24854
+ 257 127
= 24856 142
imp 24857 89
all 24858
imp 24859 89
imp 24860 89
imp 908 24861
imp 24862 89
imp 2809 24863
imp 24864 89
imp 24855 24865
imp 24866 89
imp 1042 666
imp 787 24868
all 24869
imp 24870 89
imp 823 24871
imp 24872 89
imp 24873 89
imp 783 24874
imp 24875 89
imp 24876 24849
imp 24867 24877
imp 5265 8200
= 7802 254
imp 24880 89
all 24881
imp 24882 89
imp 24883 89
imp 1573 24884
imp 24885 89
imp 7801 24886
imp 24887 89
imp 24879 24888
imp 24889 89
imp 2408 666
imp 783 24891
all 24892
imp 24893 89
imp 1042 24894
imp 24895 89
imp 24896 89
imp 666 24897
imp 24898 89
imp 2408 24868
all 24900
imp 24901 89
imp 823 24902
imp 24903 89
imp 24904 89
imp 1042 24905
imp 24906 89
imp 24899 24907
imp 24890 24908
all 24909
imp 7848 962
= 7854 127
imp 24912 89
all 24913
imp 24914 89
imp 24915 89
imp 1798 24916
imp 24917 89
imp 7853 24918
imp 24919 89
imp 24911 24920
imp 24921 89
imp 2191 666
imp 783 24923
all 24924
imp 24925 89
imp 2408 24926
imp 24927 89
imp 24928 89
imp 666 24929
imp 24930 89
imp 2191 797
all 24932
imp 24933 89
imp 783 24934
imp 24935 89
imp 24936 89
imp 2408 24937
imp 24938 89
imp 24931 24939
imp 24922 24940
all 24941
all 24942
spec 996 127 3233
spec 24943 17 24944
spec 24910 5 24945
spec 24878 1 24946
mp 983 24947 3233
mp 840 24948 3233
mp 991 24853 24949
intro 24950
mp 24852 3233 24951
intro 24952
gen 24953
mp 24813 24841 24954
intro 24955
dne 24956
mp 24811 3233 24957
intro 24958
gen 24959
mp 24807 24808 24960
intro 24961
dne 24962
mp 1004 3233 24963
intro 24964
subst 24782 0 5 9824 24786
mp 24769 24770 24966
intro 24967
mp 1004 3233 24968
intro 24969
mp 2662 24965 24970
intro 24971
dne 24972
intro 24973
gen 24974
gen 24975
intro 24976
gen 24977
mp 24753 24793 24978
mp 1008 24744 24979
intro 24980
imp 823 24868
all 24982
imp 24983 89
imp 823 24984
imp 24985 89
imp 24986 89
imp 787 24987
imp 24988 89
imp 24989 24849
imp 1042 788
all 24991
imp 24992 89
imp 666 24993
imp 24994 89
imp 24995 89
imp 823 24996
imp 24997 89
imp 783 24868
all 24999
imp 25000 89
imp 823 25001
imp 25002 89
imp 25003 89
imp 666 25004
imp 25005 89
imp 24998 25006
all 25007
spec 808 17 3233
spec 25008 127 25009
spec 24990 1 25010
= 335 258
imp 25012 89
all 25013
imp 25014 89
imp 25015 89
all 25016
imp 25017 89
= 7484 4759
imp 25019 89
all 25020
imp 25021 89
imp 25022 89
all 25023
imp 25024 89
imp 24876 24989
imp 25025 25026
= 8443 8490
imp 25028 89
all 25029
imp 25030 89
imp 25031 89
all 25032
imp 25033 89
imp 823 24891
all 25035
imp 25036 89
imp 1042 25037
imp 25038 89
imp 25039 89
imp 787 25040
imp 25041 89
imp 25042 24899
imp 25034 25043
all 25044
= 13551 8367
imp 25046 89
all 25047
imp 25048 89
imp 25049 89
all 25050
imp 25051 89
imp 787 24923
all 25053
imp 25054 89
imp 2408 25055
imp 25056 89
imp 25057 89
imp 783 25058
imp 25059 89
imp 25060 24931
imp 25052 25061
all 25062
all 25063
spec 845 127 3233
spec 25064 5 25065
spec 25045 17 25066
spec 25027 1 25067
imp 2803 727
= 2823 142
imp 25070 89
all 25071
imp 25072 89
imp 25073 89
imp 917 25074
imp 25075 89
imp 2809 25076
imp 25077 89
imp 25069 25078
imp 25079 89
= 8474 4759
imp 25081 89
all 25082
imp 25083 89
imp 25084 89
all 25085
imp 25086 89
imp 25080 25087
spec 7679 127 7680
spec 25088 5 25089
mp 983 25090 3233
mp 25018 25068 25091
mp 840 25092 3233
mp 832 25011 25093
intro 25094
intro 25095
gen 25096
gen 25097
gen 25098
gen 25099
mp 997 24981 25100
intro 25101
= 14538 142
imp 25103 89
imp 851 25104
imp 25105 89
imp 25106 89
all 25107
imp 25108 89
imp 732 25109
imp 25110 89
imp 7689 25111
imp 25112 89
imp 25113 89
all 25114
spec 11637 5 11638
= 358 7649
imp 25117 89
all 25118
imp 25119 89
imp 25120 89
all 25121
imp 25122 89
spec 25121 1 3233
+ 127 6989
= 8767 25125
spec 951 0 3233
= 310 1
+ 163 17
= 25129 1
+ 142 6975
= 1 25131
= 25131 1
= 25131 143
refl 25125
law 25135
subst 25134 6989 0 7006 25136
subst 25133 8716 127 8718 25137
subst 25132 25125 127 25138 25136
= 162 254
imp 25140 89
imp 917 25141
imp 25142 89
imp 25143 89
all 25144
imp 25145 89
imp 967 25146
imp 25147 89
imp 7974 25148
imp 25149 89
imp 961 2097
= 7709 254
imp 25152 89
all 25153
imp 25154 89
imp 25155 89
imp 851 25156
imp 25157 89
imp 967 25158
imp 25159 89
imp 25151 25160
imp 25161 89
imp 25162 25103
imp 25150 25163
imp 2803 428
= 9500 412
imp 25166 89
imp 7818 25167
imp 25168 89
imp 25169 89
all 25170
imp 25171 89
imp 2809 25172
imp 25173 89
imp 25165 25174
imp 25175 89
imp 2803 7528
= 2823 412
imp 25178 89
all 25179
imp 25180 89
imp 25181 89
imp 917 25182
imp 25183 89
imp 2809 25184
imp 25185 89
imp 25177 25186
imp 25187 89
imp 25188 919
imp 25176 25189
all 25190
= 852 431
imp 25192 89
imp 851 25193
imp 25194 89
imp 25195 89
all 25196
imp 25197 89
imp 732 25198
imp 25199 89
imp 847 25200
imp 25201 89
imp 726 2409
= 733 431
imp 25204 89
all 25205
imp 25206 89
imp 25207 89
imp 711 25208
imp 25209 89
imp 732 25210
imp 25211 89
imp 25203 25212
imp 25213 89
= 712 412
imp 25214 25215
imp 25202 25216
all 25217
all 25218
spec 947 127 3233
spec 25219 17 25220
spec 25191 1 25221
spec 25164 5 25222
mp 25113 25223 3233
mp 2859 25224 3233
subst 25130 127 25125 25139 25225
+ 9354 5
= 1 25129
= 25129 42
refl 760
law 25230
subst 25229 70 9354 21642 25231
subst 25228 760 25227 25232 25231
+ 5 9354
spec 14086 9354 19002
= 310 25
refl 8767
law 25237
subst 25236 70 9354 21642 25238
subst 25128 25234 25227 25235 25239
subst 25128 25227 760 25233 25240
subst 25128 760 25125 25226 25241
mp 25126 25127 25242
intro 25243
mp 953 25124 25244
intro 25245
mp 25123 3233 25246
intro 25247
gen 25248
mp 25115 25116 25249
intro 25250
dne 25251
intro 25252
gen 25253
gen 25254
gen 25255
mp 960 25102 25256
intro 25257
imp 961 726
= 9443 254
imp 25260 89
imp 917 25261
imp 25262 89
imp 25263 89
all 25264
imp 25265 89
imp 967 25266
imp 25267 89
imp 25259 25268
imp 25269 89
imp 25162 856
imp 25270 25271
imp 967 25272
imp 25188 922
imp 25176 25274
imp 2809 25275
all 25276
imp 25215 89
imp 711 25278
imp 25279 89
imp 25214 25280
imp 25202 25281
imp 732 25282
all 25283
all 25284
spec 941 127 3233
spec 25285 17 25286
spec 25277 5 25287
spec 25273 1 25288
mp 732 25289 8270
mp 863 25290 3233
mp 744 25291 3233
mp 713 3233 3233
intro 25293
intro 25294
mp 715 25292 25295
intro 25296
dne 25297
mp 713 3233 25298
intro 25299
= 1371 1
spec 3 1 3233
= 1371 13
= 556 9354
subst 25304 17 0 3233 24048
subst 9524 2786 0 7098 25305
refl 712
law 25307
subst 25303 69 0 25306 25308
subst 25301 2 1 25302 25309
subst 25301 1 127 8281 25310
mp 713 3233 25311
intro 25312
mp 1025 25300 25313
intro 25314
dne 25315
intro 25316
intro 25317
gen 25318
gen 25319
gen 25320
gen 25321
mp 948 25258 25322
intro 25323
mp 860 3233 3233
intro 25325
intro 25326
mp 862 3233 25327
intro 25328
dne 25329
mp 732 25330 3233
= 1371 142
imp 25332 89
imp 971 25333
imp 25334 89
+ 2476 1
= 25336 412
imp 25337 89
imp 7818 25338
imp 25339 89
imp 962 89
imp 13581 25341
+ 643 5
= 25343 254
imp 25344 89
imp 1429 25345
imp 25346 89
+ 2476 17
= 25348 412
imp 25349 89
imp 8317 25350
imp 25351 89
imp 8065 8115
imp 25352 25353
= 883 431
imp 25355 89
all 25356
imp 25357 89
+ 5211 127
= 25359 431
imp 25360 89
imp 25358 25361
imp 25362 89
imp 18800 14370
imp 25364 89
imp 8086 25365
imp 25363 25366
all 25367
+ 631 17
= 25369 603
imp 25370 89
imp 8097 25371
imp 25372 89
= 412 5
imp 25374 925
imp 25375 89
imp 8112 25376
imp 25373 25377
all 25378
all 25379
spec 8143 127 8159
spec 25380 5 25381
spec 25368 1 25382
spec 25354 17 25383
mp 25347 25384 3233
mp 8039 25385 3233
mp 962 3233 3233
intro 25387
intro 25388
mp 25342 25386 25389
intro 25390
dne 25391
subst 25340 5 17 25392 3233
intro 25393
mp 8039 25394 8175
mp 913 3233 25395
intro 25396
gen 25397
mp 8032 3233 25398
intro 25399
dne 25400
intro 25401
mp 8033 25402 8189
intro 25403
mp 971 25404 8197
intro 25405
mp 967 8210 3233
mp 8036 25406 25407
intro 25408
mp 853 3233 3233
intro 25410
intro 25411
mp 855 3233 25412
intro 25413
dne 25414
mp 853 25409 25415
intro 25416
mp 851 3233 3233
intro 25418
intro 25419
mp 855 3233 25420
intro 25421
dne 25422
mp 851 25417 25423
intro 25424
mp 856 25425 3233
mp 25335 3233 25426
intro 25427
gen 25428
mp 858 25331 25429
intro 25430
dne 25431
intro 25432
intro 25433
intro 25434
gen 25435
gen 25436
gen 25437
gen 25438
mp 942 25324 25439
intro 25440
= 254 208
imp 25442 89
all 25443
spec 682 142 3233
spec 7576 142 7581
mp 7566 25446 7591
intro 8173
intro 25448
mp 912 3233 25449
intro 25450
dne 25451
mp 908 25447 25452
mp 2809 25445 25453
= 142 17
imp 923 89
imp 25455 25456
imp 25457 89
= 883 6
imp 25459 89
all 25460
imp 25461 89
* 208 142
+ 25463 127
= 25464 412
imp 25465 89
imp 25462 25466
imp 25467 89
* 208 17
+ 25469 5
= 25470 412
imp 25471 89
imp 188 25472
imp 25473 89
imp 17653 8087
imp 17505 25475
spec 229 142 3233
spec 25476 17 25477
+ 21185 17
= 25479 431
+ 58 142
= 25481 431
imp 25482 1310
imp 25480 25483
imp 9284 25484
= 883 689
imp 25486 89
all 25487
imp 25488 89
+ 22341 127
= 25490 603
+ 22808 254
= 25492 603
imp 25493 219
imp 25491 25494
imp 25489 25495
all 25496
= 8051 882
imp 25498 89
all 25499
imp 25500 89
+ 10198 142
= 25502 604
= 1478 604
imp 25504 219
imp 25503 25505
imp 25501 25506
all 25507
all 25508
= 890 3051
= 893 3051
imp 25511 219
imp 25510 25512
imp 888 25513
all 25514
all 25515
all 25516
all 25517
spec 902 412 3233
spec 25518 1 25519
spec 18877 5 25520
spec 25509 127 25521
spec 25497 17 25522
spec 25485 142 25523
mp 188 25524 3233
mp 25471 25525 3233
mp 25465 25526 3233
mp 9499 25478 25527
= 8051 183
imp 25529 89
all 25530
imp 25531 89
+ 19020 142
= 25533 431
+ 58 17
= 25535 431
imp 25536 17653
imp 25534 25537
imp 25532 25538
= 8072 689
imp 25540 89
all 25541
imp 25542 89
+ 22341 254
= 25544 603
+ 22808 127
= 25546 603
imp 25547 219
imp 25545 25548
imp 25543 25549
all 25550
= 10473 882
imp 25552 89
all 25553
imp 25554 89
+ 10198 412
= 25556 604
imp 25557 25505
imp 25555 25558
all 25559
all 25560
spec 18877 127 25520
spec 25561 5 25562
spec 25551 142 25563
spec 25539 17 25564
mp 25462 25565 3233
mp 25465 25566 3233
mp 25471 25567 3233
mp 19128 25528 25568
mp 25455 3233 25569
+ 25463 5
= 25464 25571
= 10413 42
imp 25573 25455
spec 18802 5 18803
spec 25574 25463 25575
= 25533 1
= 25479 25535
subst 7528 142 17 25569 18764
refl 25470
law 25580
subst 25578 17 142 25579 25581
= 1 25479
subst 25583 25470 412 3233 25581
subst 13534 25470 25571 25582 25584
subst 25577 412 25571 25585 3233
mp 25572 25576 25586
mp 923 25570 25587
intro 25588
intro 25589
mp 25471 3233 3233
intro 25591
intro 25592
mp 25473 3233 25593
intro 25594
dne 25595
mp 25471 25590 25596
intro 25597
mp 188 3233 3233
intro 25599
intro 25600
mp 25473 3233 25601
intro 25602
dne 25603
mp 188 25598 25604
intro 25605
+ 1845 17
= 25607 431
imp 25608 89
imp 9073 25609
imp 25610 89
subst 25611 254 208 3233 3233
mp 25474 25606 25612
intro 25613
mp 25465 3233 3233
intro 25615
intro 25616
mp 25467 3233 25617
intro 25618
dne 25619
mp 25465 25614 25620
intro 25621
mp 25462 3233 3233
intro 25623
intro 25624
mp 25467 3233 25625
intro 25626
dne 25627
mp 25462 25622 25628
intro 25629
+ 15042 142
= 25631 431
imp 25632 89
imp 9109 25633
imp 25634 89
subst 25635 254 208 3233 3233
mp 25468 25630 25636
mp 25458 3233 25637
intro 25638
gen 25639
mp 25444 25454 25640
intro 25641
dne 25642
intro 25643
intro 25644
gen 25645
gen 25646
gen 25647
gen 25648
gen 25649
gen 25650
mp 935 25441 25651
intro 25652
s 18806
+ 25654 1
= 25655 18806
imp 25656 89
all 25657
imp 25658 89
spec 196 890 3233
+ 18821 1
= 25661 18806
imp 25662 89
all 25663
imp 25664 89
= 25655 18821
imp 25666 89
all 25667
imp 25668 89
+ 16029 254
s 25670
+ 25671 1
+ 9186 142
= 25672 25673
imp 25674 89
all 25675
imp 25676 89
+ 25673 1
= 25678 5
imp 25679 89
all 25680
imp 25681 89
= 25672 5
imp 25683 89
all 25684
imp 25685 89
imp 25682 25686
imp 25677 25687
* 10472 142
+ 25689 412
s 25690
+ 25691 1
= 25692 17
imp 25693 89
all 25694
imp 25695 89
= 25692 5
imp 25697 89
all 25698
imp 25699 89
imp 123 25700
imp 25696 25701
all 25702
s 890
spec 140 25704 3233
spec 25703 893 25705
spec 25688 890 25706
+ 9173 884
+ 25708 1
= 25709 18821
imp 25710 89
all 25711
imp 25712 89
= 25655 25708
imp 25714 89
all 25715
imp 25716 89
+ 16029 1677
= 25672 25718
imp 25719 89
all 25720
imp 25721 89
+ 25718 1
= 25723 5
imp 25724 89
all 25725
imp 25726 89
imp 25727 25686
imp 25722 25728
+ 889 882
spec 25703 25730 25705
spec 25729 893 25731
+ 9173 882
+ 25733 1
= 25734 25708
imp 25735 89
all 25736
imp 25737 89
= 25655 25733
imp 25739 89
all 25740
imp 25741 89
+ 16029 884
= 25672 25743
imp 25744 89
all 25745
imp 25746 89
+ 25743 1
= 25748 5
imp 25749 89
all 25750
imp 25751 89
imp 25752 25686
imp 25747 25753
+ 889 689
spec 25703 25755 25705
spec 25754 25730 25756
= 25704 25755
= 25654 1
imp 25759 25686
spec 125 25704 3233
spec 25760 25755 25761
= 1 25733
addS 889 127
law 25764
refl 25755
law 25766
subst 25763 25755 25704 25765 25767
mp 25758 25762 25768
mp 25742 25757 25769
= 9174 9173
imp 25771 89
all 25772
imp 25773 89
+ 16029 1
= 25775 16029
imp 25776 89
all 25777
imp 25778 89
+ 16029 5
= 25748 25780
imp 25781 89
all 25782
imp 25783 89
imp 9109 25784
imp 25779 25785
+ 25689 1
= 25787 25689
imp 25788 89
all 25789
imp 25790 89
+ 25689 17
+ 25792 1
+ 25689 5
= 25793 25794
imp 25795 89
all 25796
imp 25797 89
imp 123 25798
imp 25791 25799
all 25800
+ 17079 1
= 25802 127
imp 25803 89
all 25804
imp 25805 89
+ 17079 17
+ 25807 1
= 25808 150
imp 25809 89
all 25810
imp 25811 89
imp 123 25812
imp 25806 25813
all 25814
all 25815
spec 159 889 3233
spec 25816 889 25817
spec 25801 689 25818
spec 25786 882 25819
spec 107 889 3233
mp 25774 25820 25821
mp 888 25822 3233
mp 25738 25770 25823
mp 25717 25732 25824
+ 1818 1
= 25826 18821
imp 25827 89
all 25828
imp 25829 89
= 25709 1818
imp 25831 89
all 25832
imp 25833 89
= 25723 9186
imp 25835 89
all 25836
imp 25837 89
= 9187 5
imp 25839 89
all 25840
imp 25841 89
imp 25842 25727
imp 25838 25843
+ 25689 10472
+ 25845 1
= 25846 17
imp 25847 89
all 25848
imp 25849 89
= 25846 5
imp 25851 89
all 25852
imp 25853 89
imp 123 25854
imp 25850 25855
all 25856
spec 140 25730 3233
spec 25857 892 25858
spec 25844 893 25859
* 884 183
+ 25861 1
= 25862 1818
imp 25863 89
all 25864
imp 25865 89
= 25709 25861
imp 25867 89
all 25868
imp 25869 89
* 1677 689
= 25723 25871
imp 25872 89
all 25873
imp 25874 89
+ 25871 1
= 25876 5
imp 25877 89
all 25878
imp 25879 89
imp 25880 25727
imp 25875 25881
* 882 6
spec 25857 25883 25858
spec 25882 892 25884
= 25730 25883
= 25708 1
imp 25887 25727
spec 125 25730 3233
spec 25888 25883 25889
= 1 25861
mulS 882 5
law 25892
refl 25883
law 25894
subst 25891 25883 25730 25893 25895
mp 25886 25890 25896
mp 25870 25885 25897
= 25876 2250
imp 25899 89
all 25900
imp 25901 89
imp 9073 25902
imp 16028 25903
= 10473 10472
imp 25905 89
all 25906
imp 25907 89
= 10479 11782
imp 25909 89
all 25910
imp 25911 89
imp 123 25912
imp 25908 25913
all 25914
= 16979 127
imp 25916 89
all 25917
imp 25918 89
* 11893 17
+ 25920 1
= 25921 163
imp 25922 89
all 25923
imp 25924 89
imp 123 25925
imp 25919 25926
all 25927
all 25928
spec 172 882 3233
spec 25929 882 25930
spec 25915 6 25931
spec 25904 1 25932
mp 16024 25933 16062
mp 201 25934 3233
mp 25866 25898 25935
mp 25834 25860 25936
= 893 893
spec 25828 17 3233
mp 25938 25939 18935
intro 25940
mp 25830 25937 25941
mp 25713 25825 25942
mp 25669 25707 25943
= 893 890
= 18821 1
imp 25946 25682
spec 125 893 3233
spec 25947 890 25948
= 1 18806
refl 890
law 25951
subst 25950 890 254 3233 25952
subst 25946 254 890 25953 3233
mp 25945 25949 25954
mp 25665 25944 25955
mp 25659 25660 25956
intro 25957
mp 201 25958 10881
intro 25959
dne 25960
intro 25961
intro 25962
intro 25963
gen 25964
gen 25965
gen 25966
gen 25967
gen 25968
gen 25969
mp 903 25653 25970
intro 25971
imp 1260 1256
spec 221 5 3233
spec 25973 1 25974
mp 215 25975 3233
mp 219 9837 25976
spec 23769 1 23770
subst 1159 1 5 3233 5091
mp 119 25978 25979
mp 123 3233 25980
intro 25981
mp 2643 25977 25982
intro 25983
gen 25984
gen 25985
mp 881 25972 25986
intro 25987
= 712 142
imp 25989 89
imp 711 25990
imp 25991 89
imp 25992 89
all 25993
imp 25994 89
imp 25995 89
all 25996
imp 25997 89
imp 681 25998
spec 724 5 3233
spec 25999 1 26000
mp 681 26001 8881
imp 25115 89
imp 922 89
all 26004
imp 26005 89
imp 967 26006
imp 26007 89
imp 7708 26008
imp 26009 89
imp 26010 89
all 26011
imp 26012 89
spec 26011 5 3233
imp 856 25270
imp 922 25176
all 26016
imp 25280 25202
all 26018
all 26019
spec 867 127 3233
spec 26020 17 26021
spec 26017 5 26022
spec 26015 1 26023
mp 716 26024 3233
mp 863 26014 26025
intro 26026
mp 26013 3233 26027
intro 26028
gen 26029
mp 718 3233 26030
intro 26031
dne 26032
mp 26003 3233 26033
intro 26034
gen 26035
mp 721 26002 26036
intro 26037
dne 26038
mp 876 3233 26039
intro 26040
imp 206 7947
+ 8001 1
= 26043 17
imp 26044 89
imp 759 26045
imp 26046 89
imp 26047 89
all 26048
imp 26049 89
imp 681 26050
imp 26051 89
imp 26042 26052
imp 26053 89
spec 874 0 3233
mp 26042 3233 7998
spec 5048 1 5049
mp 681 26057 3233
mp 5046 26058 5092
intro 26059
dne 26060
intro 26061
mp 26051 26056 26062
intro 26063
mp 26054 26055 26064
intro 26065
mp 876 3233 26066
intro 26067
mp 207 26041 26068
intro 26069
dne 26070
gen 26071
gen 26072
mp 878 25988 26073
intro 26074
imp 201 681
imp 23636 26076
spec 7579 208 7580
spec 26077 17 26078
spec 7587 1 7588
mp 112 26080 8876
mp 687 26079 26081
mp 715 3233 24834
intro 26083
dne 26084
mp 711 26082 26085
mp 732 9365 26086
mp 8263 26087 9374
intro 26088
dne 26089
intro 26090
mp 847 3233 26091
spec 857 1 3233
mp 716 26093 3233
intro 26094
intro 26095
mp 860 26092 26096
intro 26097
intro 26098
gen 26099
gen 26100
gen 26101
gen 26102
mp 868 26075 26103
intro 26104
spec 324 1 3233
spec 323 5 26106
= 2893 7383
imp 26108 89
all 26109
imp 26110 89
imp 26111 89
all 26112
imp 26113 89
+ 142 70
= 7382 26115
imp 26116 89
all 26117
imp 26118 89
imp 26119 89
all 26120
imp 26121 89
= 7612 7253
imp 26123 89
all 26124
imp 26125 89
imp 26126 89
all 26127
imp 26128 89
= 7458 2776
imp 26130 89
all 26131
imp 26132 89
imp 26133 89
all 26134
imp 26135 89
= 7612 2776
imp 26137 89
all 26138
imp 26139 89
imp 26140 89
all 26141
imp 26142 89
imp 26136 26143
imp 26129 26144
= 2014 369
imp 26146 89
all 26147
imp 26148 89
imp 26149 89
all 26150
imp 26151 89
imp 367 7636
imp 26152 26153
all 26154
spec 355 1 3233
spec 354 5 26156
spec 26155 17 26157
spec 26145 0 26158
imp 26136 7260
spec 379 1 3233
spec 378 17 26161
spec 26160 5 26162
= 70 254
imp 26164 89
all 26165
imp 26166 89
imp 8343 26136
imp 26167 26168
= 246 412
imp 26170 89
all 26171
imp 26172 89
imp 8489 367
imp 26173 26174
all 26175
spec 818 1 3233
spec 817 127 26177
spec 26176 17 26178
spec 26169 5 26179
mp 829 3233 3233
intro 26181
intro 26182
mp 831 3233 26183
intro 26184
dne 26185
mp 787 3233 3233
intro 26187
intro 26188
mp 828 26186 26189
intro 26190
dne 26191
mp 787 26180 26192
mp 334 26193 3233
mp 2901 26163 26194
mp 26122 26159 26195
spec 382 1 3233
spec 381 17 26197
mp 783 3233 3233
intro 26199
intro 26200
mp 831 3233 26201
intro 26202
dne 26203
mp 783 26198 26204
mp 26114 26196 26205
mp 7390 26107 26206
mp 666 3233 26207
mp 787 3233 26192
imp 1042 783
imp 823 26210
all 26211
imp 26212 89
imp 26167 26213
imp 26214 89
imp 26215 89
imp 7311 26216
mp 26215 3233 3233
intro 26218
intro 26219
mp 26217 3233 26220
intro 26221
dne 26222
mp 26212 3233 3233
intro 26224
intro 26225
mp 26214 26223 26226
intro 26227
dne 26228
spec 26211 1 26229
+ 254 69
= 26231 7383
imp 26232 89
all 26233
imp 26234 89
imp 26235 89
all 26236
imp 26237 89
spec 323 127 26106
= 26231 26115
imp 26240 89
all 26241
imp 26242 89
imp 26243 89
all 26244
imp 26245 89
+ 412 163
= 26247 7253
imp 26248 89
all 26249
imp 26250 89
imp 26251 89
all 26252
imp 26253 89
= 26247 2776
imp 26255 89
all 26256
imp 26257 89
imp 26258 89
all 26259
imp 26260 89
imp 26136 26261
imp 26254 26262
+ 431 357
= 26264 369
imp 26265 89
all 26266
imp 26267 89
imp 26268 89
all 26269
imp 26270 89
= 26264 360
imp 26272 89
all 26273
imp 26274 89
imp 26275 89
all 26276
imp 26277 89
imp 367 26278
imp 26271 26279
all 26280
spec 354 127 26156
spec 26281 17 26282
spec 26263 0 26283
= 2893 8625
imp 26285 89
all 26286
imp 26287 89
imp 26288 89
all 26289
imp 26290 89
spec 26160 127 26162
= 70 412
imp 26293 89
all 26294
imp 26295 89
imp 8450 26136
imp 26296 26297
= 246 431
imp 26299 89
all 26300
imp 26301 89
imp 8329 367
imp 26302 26303
all 26304
spec 817 142 26177
spec 26305 17 26306
spec 26298 127 26307
mp 823 26308 3233
imp 8364 8437
spec 8508 127 8509
spec 26310 17 26311
mp 423 26312 3233
mp 25025 26309 26313
mp 26291 26292 26314
mp 26246 26284 26315
mp 783 26198 3233
mp 26114 26316 26317
mp 26238 26239 26318
mp 787 26230 26319
mp 823 26320 3233
intro 26321
intro 26322
gen 26323
mp 834 26209 26324
intro 26325
mp 837 26208 26326
intro 26327
intro 26328
intro 26329
gen 26330
gen 26331
gen 26332
gen 26333
mp 846 26105 26334
intro 26335
= 8443 4791
imp 26337 89
all 26338
imp 26339 89
imp 26340 89
all 26341
imp 26342 89
+ 254 2426
= 13347 26344
imp 26345 89
all 26346
imp 26347 89
imp 26348 89
all 26349
imp 26350 89
* 431 556
+ 254 26352
= 26353 4791
imp 26354 89
all 26355
imp 26356 89
spec 26349 69 3233
* 412 69
+ 142 26359
* 412 70
+ 127 26361
= 26360 26362
spec 26355 70 3233
= 26353 1
* 9609 5
+ 142 26366
* 5304 17
+ 254 26368
= 26369 1
+ 254 9609
= 26371 1
= 7484 1
+ 127 24389
* 5304 5
+ 142 26375
= 26376 1
* 1 19495
+ 26378 127
* 431 163
+ 142 26380
= 1 26381
= 26381 1
+ 127 26378
spec 10414 26378 10415
= 26381 143
= 26380 1
* 412 9354
* 431 10233
= 26389 1
* 1 9609
* 5 5304
= 26392 59
spec 15318 17 15319
refl 26391
law 26395
subst 26393 9609 19495 26394 26396
* 15084 17
spec 15371 17 15372
* 415 17
* 432 127
= 26401 1845
refl 26400
law 26403
subst 26402 415 15084 15377 26404
= 1 26401
spec 15384 17 15390
subst 26406 26400 26388 26407 26404
subst 26390 26400 26398 26405 26408
subst 26390 26398 26391 26399 26409
subst 26390 26391 26378 26397 26410
= 26380 434
refl 26361
law 26413
subst 26412 70 9354 21642 26414
subst 26387 26388 26378 26411 26415
refl 26362
law 26417
subst 26386 26361 26378 26416 26418
subst 26383 26384 26379 26385 26419
subst 26382 26362 26379 26420 26418
= 26376 143
= 26375 1
* 19495 1
* 16305 5
= 26425 1
* 17 15084
* 127 1646
= 26428 1
* 9354 412
spec 21634 412 21635
* 70 412
* 163 431
= 26433 15107
refl 26432
law 26435
subst 26434 70 9354 21642 26436
= 1 26433
spec 15348 412 21647
subst 26438 26432 26427 26439 26436
subst 26429 26432 26430 26437 26440
subst 26429 26430 26378 26431 26441
* 17 415
* 127 432
= 26444 246
refl 26443
law 26446
subst 26445 415 15084 15377 26447
* 16305 1
* 127 434
= 26449 26450
spec 20500 412 20501
spec 26451 1 26452
subst 26426 26443 26427 26448 26453
subst 26426 26427 26378 26442 26454
= 26375 64
refl 24389
law 26457
subst 26456 9609 19495 26394 26458
subst 26423 26424 26378 26455 26459
refl 26374
law 26461
subst 26422 24389 26378 26460 26462
subst 26377 26384 26379 26385 26463
subst 26377 26379 26362 26421 26464
+ 142 64
= 7484 26466
= 1 5304
refl 9609
law 26469
subst 26468 9609 254 3233 26470
refl 327
law 26472
subst 26467 254 9609 26471 26473
subst 26373 26374 26362 26465 26474
subst 26372 327 26362 26475 3233
+ 254 9354
= 26369 26477
refl 26367
law 26479
subst 26478 9609 254 3233 26480
subst 26370 326 26362 26476 26481
* 5 19495
+ 26483 142
= 1 26369
+ 142 26483
spec 19804 26483 19805
= 26369 9495
= 26368 1
* 19495 5
* 16305 17
= 26491 1
* 17 1725
* 127 15297
= 26494 1
* 9351 412
spec 21656 412 21657
* 69 412
* 556 431
= 26499 15107
refl 26498
law 26501
subst 26500 69 9351 21782 26502
= 1 26499
spec 21923 412 21924
subst 26504 26498 26493 26505 26502
subst 26495 26498 26496 26503 26506
subst 26495 26496 26483 26497 26507
* 17 413
* 431 17
* 127 26510
= 26511 246
spec 15318 5 15319
refl 26509
law 26514
subst 26512 413 1725 26513 26515
spec 26451 5 26452
subst 26492 26509 26493 26516 26517
subst 26492 26493 26483 26508 26518
= 26368 9354
refl 26366
law 26521
subst 26520 9609 19495 26394 26522
subst 26489 26490 26483 26519 26523
subst 26488 26366 26483 26524 26480
subst 26370 26486 26484 26487 26525
subst 26485 26367 26484 26526 26480
= 26353 9495
= 26352 1
* 412 9351
* 431 572
= 26531 1
* 5 9609
* 17 5304
= 26534 70
refl 26533
law 26536
subst 26535 9609 19495 26394 26537
* 1725 17
spec 15400 17 15401
* 413 17
* 26510 127
= 26542 1845
refl 26541
law 26544
subst 26543 413 1725 26513 26545
= 1 26542
* 26510 1
* 431 70
= 26548 26549
spec 15388 5 15389
spec 26550 17 26551
subst 26547 26541 26530 26552 26545
subst 26532 26541 26539 26546 26553
subst 26532 26539 26533 26540 26554
subst 26532 26533 26483 26538 26555
= 26352 434
refl 26359
law 26558
subst 26557 69 9351 21782 26559
subst 26529 26530 26483 26556 26560
refl 26360
law 26562
subst 26528 26359 26483 26561 26563
subst 26365 26486 26484 26487 26564
subst 26365 26484 26367 26527 26565
subst 26365 26367 26362 26482 26566
mp 26363 26364 26567
intro 26568
mp 26357 26358 26569
intro 26570
mp 26351 3233 26571
intro 26572
gen 26573
mp 330 3233 26574
intro 26575
dne 26576
mp 26343 3233 26577
intro 26578
gen 26579
mp 333 3233 26580
intro 26581
dne 26582
mp 7492 3233 26583
intro 26584
gen 26585
mp 812 3233 26586
intro 26587
dne 26588
intro 26589
intro 26590
gen 26591
gen 26592
gen 26593
gen 26594
mp 819 26336 26595
intro 26596
mp 793 3233 3233
intro 26598
intro 26599
mp 795 3233 26600
intro 26601
dne 26602
mp 792 26603 9666
intro 26604
dne 26605
mp 666 3233 26606
mp 795 3233 26201
intro 26608
dne 26609
mp 783 3233 26610
imp 787 783
imp 823 26612
all 26613
imp 26614 89
imp 2883 26615
imp 26616 89
imp 26617 89
imp 7311 26618
mp 26617 3233 3233
intro 26620
intro 26621
mp 26619 3233 26622
intro 26623
dne 26624
mp 26614 3233 3233
intro 26626
intro 26627
mp 26616 26625 26628
intro 26629
dne 26630
spec 26613 1 26631
mp 787 26632 3233
mp 783 26633 3233
intro 26634
intro 26635
gen 26636
mp 799 26611 26637
intro 26638
mp 802 26607 26639
intro 26640
intro 26641
gen 26642
gen 26643
gen 26644
mp 809 26597 26645
intro 26646
+ 13284 1
= 26648 10068
imp 26649 89
all 26650
imp 26651 89
= 20336 18
imp 26653 89
all 26654
imp 26655 89
imp 26656 14203
all 26657
spec 181 5 3233
spec 26658 1 26659
spec 179 51 26660
= 184 10068
imp 26662 89
all 26663
imp 26664 89
= 26648 183
imp 26666 89
all 26667
imp 26668 89
+ 10412 1
= 26670 689
imp 26671 89
all 26672
imp 26673 89
= 26670 5
imp 26675 89
all 26676
imp 26677 89
imp 9073 26678
imp 26674 26679
+ 10417 1
= 26681 17
imp 26682 89
all 26683
imp 26684 89
= 26681 5
imp 26686 89
all 26687
imp 26688 89
imp 123 26689
imp 26685 26690
all 26691
spec 140 10068 3233
spec 26692 6 26693
spec 26680 9003 26694
= 10068 6
imp 22114 26678
spec 125 10068 3233
spec 26697 6 26698
refl 6
law 26700
subst 23643 6 6848 22125 26701
subst 22114 6848 6 26702 22112
mp 26696 26699 26703
mp 26669 26695 26704
= 7 10068
imp 26706 89
all 26707
imp 26708 89
spec 9286 9003 9291
mp 188 26710 3233
= 208 9003
spec 10061 9003 10062
subst 10069 9003 677 10067 10084
subst 10060 677 9003 26714 10093
mp 26712 26713 26715
mp 26709 26711 26716
mp 26665 26705 26717
mp 26652 26661 26718
intro 26719
gen 26720
gen 26721
mp 779 26647 26722
intro 26723
imp 744 89
all 26725
imp 26726 89
imp 25162 89
all 26728
imp 26729 89
spec 26728 1 3233
imp 856 25162
imp 922 25188
all 26733
imp 25280 25214
all 26735
all 26736
spec 748 127 3233
spec 26737 17 26738
spec 26734 5 26739
spec 26732 1 26740
mp 716 26741 3233
mp 744 26731 26742
intro 26743
mp 26730 3233 26744
intro 26745
gen 26746
mp 718 3233 26747
intro 26748
dne 26749
mp 26727 3233 26750
intro 26751
gen 26752
mp 721 26002 26753
intro 26754
dne 26755
mp 774 3233 26756
intro 26757
= 5 5
imp 206 26759
+ 59 17
= 26761 17
imp 26762 89
all 26763
imp 26764 89
imp 26765 89
imp 201 26766
imp 26767 89
imp 681 26768
imp 26769 89
imp 26760 26770
imp 26771 89
spec 772 5 3233
intro 5221
mp 26760 3233 26774
mp 26769 26775 26062
intro 26776
mp 26772 26773 26777
intro 26778
mp 774 3233 26779
intro 26780
mp 207 26758 26781
intro 26782
dne 26783
gen 26784
gen 26785
mp 776 26724 26786
intro 26787
mp 728 3233 26091
mp 711 3233 26085
spec 735 5 3233
mp 715 3233 25295
intro 26792
dne 26793
mp 713 26791 26794
intro 26795
mp 737 26790 26796
intro 26797
intro 26798
mp 741 26789 26799
intro 26800
intro 26801
gen 26802
gen 26803
gen 26804
gen 26805
mp 749 26788 26806
intro 26807
imp 25109 89
all 26809
imp 26810 89
imp 11630 89
all 26812
imp 26813 89
= 7 183
imp 26815 89
all 26816
imp 26817 89
+ 22808 5
= 26819 142
imp 26820 89
all 26821
imp 26822 89
imp 26823 89
imp 26818 26824
imp 26825 89
imp 26826 89
all 26827
spec 706 1 3233
spec 705 17 26829
+ 10198 1
= 26831 254
imp 26832 89
imp 21220 26833
imp 26834 89
imp 26835 89
all 26836
imp 26837 89
imp 26838 89
all 26839
imp 26840 89
+ 889 1
= 26842 412
imp 26843 89
imp 21298 26844
imp 26845 89
imp 26846 89
all 26847
imp 26848 89
imp 26849 89
all 26850
imp 26851 89
spec 26850 1 3233
imp 1477 26821
imp 26854 89
spec 26836 5 3233
mp 26820 18979 3233
intro 26857
mp 26855 26856 26858
intro 26859
mp 26838 26853 26860
intro 26861
mp 26852 3233 26862
intro 26863
gen 26864
mp 26822 3233 26865
intro 26866
dne 26867
intro 26868
mp 26823 3233 3233
intro 26870
intro 26871
mp 26825 3233 26872
intro 26873
dne 26874
mp 26823 26869 26875
intro 26876
mp 26818 3233 3233
intro 26878
intro 26879
mp 26825 3233 26880
intro 26881
dne 26882
mp 26818 26877 26883
intro 26884
mp 26826 26885 3233
mp 26841 3233 26886
intro 26887
gen 26888
mp 26828 26830 26889
intro 26890
dne 26891
subst 26814 208 5 14643 26892
mp 26811 3233 26893
intro 26894
gen 26895
mp 211 14615 26896
intro 26897
dne 26898
intro 26899
gen 26900
gen 26901
mp 725 26808 26902
intro 26903
= 695 183
imp 26905 89
all 26906
imp 26907 89
imp 26908 89
imp 693 26909
imp 26910 89
imp 26911 89
all 26912
imp 26913 89
imp 705 26914
all 26915
= 26819 0
imp 26917 89
all 26918
imp 26919 89
imp 26920 89
imp 26818 26921
imp 26922 89
imp 26923 89
all 26924
imp 26925 89
ind 705
+ 58 0
= 26928 0
imp 26929 89
all 26930
imp 26931 89
imp 26932 89
imp 687 26933
imp 26934 89
spec 26924 0 3233
+ 14638 0
= 26937 0
spec 26930 0 3233
* 6 0
+ 26940 0
= 26941 1
mul0 208
law 26943
add0 14638
law 26945
subst 26942 14638 0 26944 26946
mp 26938 26939 26947
intro 26948
mp 26932 23570 26949
intro 26950
mp 26935 26936 26951
intro 26952
mp 26926 26927 26953
+ 892 5
= 26955 689
imp 26956 89
all 26957
imp 26958 89
imp 26959 89
imp 21220 26960
imp 26961 89
imp 26962 89
all 26963
imp 26964 89
mp 699 3233 3233
intro 26966
intro 26967
mp 701 3233 26968
intro 26969
dne 26970
+ 18809 5
= 26972 882
imp 26973 89
all 26974
imp 26975 89
imp 26976 89
imp 21298 26977
imp 26978 89
imp 26979 89
all 26980
imp 26981 89
= 6 689
imp 26983 89
= 10552 882
imp 26985 89
all 26986
imp 26987 89
+ 892 183
= 26989 689
imp 26990 89
all 26991
imp 26992 89
imp 26993 89
imp 26988 26994
imp 26995 89
spec 26980 6 3233
imp 22111 89
imp 26998 10648
imp 9073 26999
spec 225 6 3233
spec 27000 689 27001
mp 17954 27002 3233
mp 26984 27003 3233
mp 26988 3233 27004
+ 694 6
= 27006 183
spec 26991 1 3233
+ 889 183
= 27009 1
s 695
s 18793
= 27012 208
refl 27011
law 27014
subst 27013 695 17 3233 27015
addS 694 5
law 27017
subst 27010 27011 183 27016 27018
mp 27007 27008 27019
intro 27020
mp 26993 27005 27021
intro 27022
mp 26996 26997 27023
intro 27024
mp 26982 3233 27025
intro 27026
+ 892 0
= 27028 689
imp 27029 89
all 27030
imp 27031 89
imp 27032 89
imp 7570 27033
imp 27034 89
spec 26980 0 3233
spec 687 127 3233
mp 7570 3233 27037
* 689 208
+ 27039 0
= 27040 183
spec 27030 208 3233
+ 25883 0
= 27043 1
+ 694 689
= 25730 1
+ 64 1
+ 64 183
= 27047 27048
= 1 882
subst 23643 6 689 3233 26701
refl 689
law 27052
subst 27050 689 6 27051 27053
+ 58 6
refl 27055
law 27056
subst 27049 6 689 27054 27057
subst 27046 27006 183 27019 27058
mulS 689 1
law 27060
add0 27039
law 27062
subst 27044 27039 27045 27061 27063
subst 27044 27045 183 27059 27064
mp 27041 27042 27065
intro 27066
mp 27032 27038 27067
intro 27068
mp 27035 27036 27069
intro 27070
mp 26982 3233 27071
intro 27072
mp 26984 27027 27073
intro 27074
dne 27075
mp 26982 3233 27076
intro 27077
gen 27078
mp 698 26971 27079
intro 27080
dne 27081
intro 27082
mp 701 3233 18963
intro 27084
dne 27085
mp 693 27083 27086
mp 26965 3233 27087
intro 27088
gen 27089
mp 704 3233 27090
intro 27091
dne 27092
intro 27093
gen 27094
mp 26916 26954 27095
gen 27096
mp 707 26904 27097
intro 27098
gen 26081
mp 688 27099 27100
intro 27101
spec 213 1 3233
mp 207 27103 26060
intro 27104
gen 27105
mp 683 27102 27106
intro 27107
mp 102 3233 24495
spec 92 1 3233
mp 92 3233 27110
intro 7052
gen 27112
mp 669 27111 27113
intro 27114
mp 672 27109 27115
intro 27116
gen 27117
mp 676 27108 27118
intro 27119
+ 19477 5304
+ 627 27121
+ 627 27122
+ 27123 17
+ 27124 605
+ 27123 643
+ 27126 608
= 27125 27127
imp 27128 89
all 27129
imp 27130 89
imp 27131 89
all 27132
imp 27133 89
+ 495 4896
+ 17 2476
+ 27136 4898
= 27135 27137
imp 27138 89
all 27139
imp 27140 89
imp 27141 89
all 27142
imp 27143 89
+ 2476 4898
= 12796 27145
imp 27146 89
all 27147
imp 27148 89
imp 27149 89
all 27150
imp 27151 89
imp 27144 27152
+ 572 255
+ 586 27154
+ 586 27155
+ 493 4967
+ 495 3106
= 27157 27158
imp 27159 89
all 27160
imp 27161 89
imp 27162 89
all 27163
imp 27164 89
imp 27165 12823
all 27166
+ 493 3068
+ 495 3071
= 27168 27169
imp 27170 89
all 27171
imp 27172 89
imp 27173 89
all 27174
imp 27175 89
+ 142 3068
+ 127 3071
= 27177 27178
imp 27179 89
all 27180
imp 27181 89
imp 27182 89
all 27183
imp 27184 89
imp 27176 27185
all 27186
all 27187
spec 507 431 3233
spec 27188 1 27189
spec 27167 69 27190
spec 27153 27156 27191
+ 633 605
= 27193 27127
imp 27194 89
all 27195
imp 27196 89
imp 27197 89
all 27198
imp 27199 89
= 27125 634
imp 27201 89
all 27202
imp 27203 89
imp 27204 89
all 27205
imp 27206 89
* 603 142
+ 15303 27208
+ 626 27209
+ 626 27210
+ 27211 127
+ 27212 4896
* 604 412
+ 27214 2305
+ 27215 127
+ 27216 4898
= 27213 27217
imp 27218 89
all 27219
imp 27220 89
imp 27221 89
all 27222
imp 27223 89
+ 27216 4896
= 27225 12797
imp 27226 89
all 27227
imp 27228 89
imp 27229 89
all 27230
imp 27231 89
= 27213 12797
imp 27233 89
all 27234
imp 27235 89
imp 27236 89
all 27237
imp 27238 89
imp 27232 27239
imp 27224 27240
+ 27156 69
* 604 431
* 604 254
+ 15334 27244
+ 27243 27245
+ 27243 27246
+ 27247 142
+ 27248 4967
= 27249 12816
imp 27250 89
all 27251
imp 27252 89
imp 27253 89
all 27254
imp 27255 89
= 27249 12825
imp 27257 89
all 27258
imp 27259 89
imp 27260 89
all 27261
imp 27262 89
imp 12832 27263
imp 27256 27264
all 27265
+ 3524 2476
+ 27267 1
= 27177 12932
imp 27269 89
all 27270
imp 27271 89
imp 27272 89
all 27273
imp 27274 89
imp 12939 27275
imp 27185 27276
all 27277
all 27278
+ 27156 1
spec 355 431 3233
spec 27279 27280 27281
spec 27266 27268 27282
spec 27241 27242 27283
+ 27124 608
= 27193 27285
imp 27286 89
all 27287
imp 27288 89
imp 27289 89
all 27290
imp 27291 89
= 12627 27217
imp 27293 89
all 27294
imp 27295 89
imp 27296 89
all 27297
imp 27298 89
imp 27232 27299
= 13209 12816
imp 27301 89
all 27302
imp 27303 89
imp 27304 89
all 27305
imp 27306 89
imp 12832 27307
all 27308
spec 379 431 3233
spec 27309 27268 27310
spec 27300 27280 27311
* 14269 127
* 254 150
+ 27313 27314
+ 27315 1
* 17459 142
* 412 148
+ 27317 27318
+ 27319 5
= 27320 1
+ 1685 1685
+ 572 27322
+ 1202 27323
+ 1 27324
+ 20272 9609
+ 10184 27326
+ 10184 27327
+ 27328 5
= 1 27329
= 27329 1
+ 27324 1
+ 16352 16352
+ 20272 27333
+ 19495 27334
+ 27335 5
= 27336 1
+ 1 27323
+ 1202 27338
spec 20004 27323 20005
+ 27323 1
+ 1202 27341
+ 27334 5
+ 19495 27343
= 27344 19529
= 27343 1
+ 1 27322
+ 572 27347
+ 20272 8
+ 5 20325
= 27349 27350
spec 20840 1 20841
spec 27351 27322 27352
+ 27322 1
+ 572 27354
+ 27333 5
+ 20272 27356
= 27357 20325
= 27356 1
+ 1 1685
+ 1685 27360
+ 16352 8
+ 16352 1
+ 5 27363
= 27362 27364
+ 16379 8
+ 16379 1
+ 5 27367
= 27366 27368
all 27369
spec 34 1685 3233
spec 27370 1 27371
spec 27365 1685 27372
+ 1685 22531
+ 16352 5
+ 16352 27375
= 27376 27363
+ 1 16352
= 27363 27378
spec 15 1685 3233
spec 27379 1 27380
refl 27374
law 27382
subst 27377 22531 27360 27381 27383
+ 27333 1
+ 16352 27363
= 27385 27386
+ 16379 5
+ 27388 1
= 27389 27366
all 27390
spec 23 1685 3233
spec 27391 1685 27392
spec 27387 1 27393
subst 27359 27374 27361 27384 27394
subst 27359 27361 27347 27373 27395
refl 27355
law 27397
subst 27358 27354 27347 27396 27398
+ 27334 1
+ 20272 27385
= 27400 27401
+ 19477 5
+ 27403 1
= 27404 20836
all 27405
spec 23 572 3233
spec 27406 27322 27407
spec 27402 1 27408
subst 27346 27355 27348 27399 27409
subst 27346 27348 27338 27353 27410
refl 27342
law 27412
subst 27345 27341 27338 27411 27413
+ 27335 1
+ 19495 27400
= 27415 27416
spec 20058 27323 20059
spec 27417 1 27418
subst 27337 27342 27339 27414 27419
subst 27337 27339 27325 27340 27420
= 27329 13
= 27328 1
+ 572 1685
+ 1202 27424
+ 1685 27425
+ 20272 16352
+ 19495 27427
+ 16352 27428
= 27429 1
+ 1685 27424
+ 1202 27431
+ 16352 27427
+ 19495 27433
= 27434 19529
+ 16352 20325
+ 20272 27363
= 27436 27437
spec 27370 572 27371
spec 27438 1685 27439
refl 27432
law 27441
subst 27435 27431 27323 27440 27442
+ 16352 19529
+ 19495 27363
= 27444 27445
spec 27370 1202 27371
spec 27446 27424 27447
subst 27430 27432 27324 27443 27448
+ 1685 27155
+ 16352 27327
= 27451 27363
= 27327 1
+ 1202 572
+ 1685 27454
+ 19495 20272
+ 16352 27456
= 27457 1
+ 1685 572
+ 1202 27459
+ 16352 20272
+ 19495 27461
= 27462 19529
spec 27379 572 27380
refl 27460
law 27465
subst 27463 27459 27424 27464 27466
spec 27446 572 27447
subst 27458 27460 27425 27467 27468
+ 1685 27154
+ 16352 27326
= 27471 27363
= 27326 1
+ 572 1202
spec 20327 1202 20328
= 27326 20325
spec 20108 5 20109
refl 27154
law 27478
subst 27476 255 1202 27477 27479
subst 27473 27474 27454 27475 27480
refl 27470
law 27482
subst 27472 27154 27454 27481 27483
+ 1 27326
= 27327 27485
spec 20108 127 20109
refl 27155
law 27488
subst 27486 586 1685 27487 27489
subst 27453 27470 27455 27484 27490
subst 27453 27455 27425 27469 27491
refl 27450
law 27493
subst 27452 27155 27425 27492 27494
+ 1 27327
= 27328 27496
refl 27156
law 27498
subst 27497 586 1685 27487 27499
subst 27423 27450 27426 27495 27500
subst 27423 27426 27324 27449 27501
refl 27280
law 27503
subst 27422 27156 27324 27502 27504
subst 27331 27332 27325 27421 27505
subst 27330 27280 27325 27506 27504
= 27320 13
= 27319 1
+ 1202 1685
+ 27424 27510
+ 19495 16352
+ 27427 27512
= 27513 1
+ 1202 27322
+ 572 27515
+ 20272 19529
+ 19495 20325
= 27517 27518
spec 20840 1202 20841
spec 27519 27322 27520
+ 1685 27510
+ 572 27522
+ 16352 27512
+ 20272 27524
= 27525 20325
spec 27446 1685 27447
refl 27523
law 27528
subst 27526 27522 27515 27527 27529
+ 27427 1
= 27531 27437
spec 27406 1685 27407
spec 27532 27510 27533
subst 27514 27523 27516 27530 27534
subst 27514 27516 27324 27521 27535
+ 27424 27314
+ 27427 27318
= 27538 27531
= 27318 1
* 254 1998
* 412 493
= 27542 1
+ 255 586
+ 9609 10184
= 27545 1
+ 1202 586
+ 19495 10184
= 27548 19529
refl 27547
law 27550
subst 27549 586 1685 27487 27551
+ 1 10184
= 27545 27553
refl 27544
law 27555
subst 27554 255 1202 27477 27556
subst 27546 27547 27510 27552 27557
* 412 25
+ 9609 415
= 27559 27560
* 431 8
+ 432 434
= 27562 27563
all 27564
spec 74 254 3233
spec 27565 5 27566
spec 27561 127 27567
subst 27543 27544 27510 27558 27568
= 27318 415
spec 10414 5 10415
refl 27314
law 27572
subst 27570 150 1998 27571 27573
subst 27540 27541 27510 27569 27574
refl 27537
law 27576
subst 27539 27314 27510 27575 27577
+ 1 27318
= 27319 27579
= 27317 1
* 14168 127
+ 127 412
* 27583 142
= 27584 1
+ 572 586
+ 20272 10184
= 27587 20325
refl 27586
law 27589
subst 27588 586 1685 27487 27590
* 27583 1
+ 246 415
= 27592 27593
* 14262 1
+ 359 59
= 27595 27596
all 27597
spec 80 17 3233
spec 27598 254 27599
spec 27594 127 27600
subst 27585 27586 27424 27591 27601
= 27317 10244
spec 19743 17 19744
refl 27313
law 27605
subst 27603 14269 14168 27604 27606
subst 27581 27582 27424 27602 27607
refl 27315
law 27609
subst 27580 27313 27424 27608 27610
subst 27509 27537 27511 27578 27611
subst 27509 27511 27324 27536 27612
refl 27316
law 27614
subst 27508 27315 27324 27613 27615
subst 27321 27332 27325 27421 27616
subst 27321 27325 27280 27507 27617
+ 603 254
* 27619 412
+ 412 142
* 603 27621
+ 27620 27622
+ 27623 127
+ 27624 4898
= 12627 27625
imp 27626 89
all 27627
imp 27628 89
imp 27629 89
all 27630
imp 27631 89
refl 27268
law 27633
+ 632 605
* 607 254
* 431 538
+ 27636 27637
+ 27638 608
= 27635 27639
imp 27640 89
all 27641
imp 27642 89
imp 27643 89
all 27644
imp 27645 89
+ 27215 4896
+ 27623 4898
= 27647 27648
imp 27649 89
all 27650
imp 27651 89
imp 27652 89
all 27653
imp 27654 89
+ 27215 17
+ 27656 4896
+ 27623 17
+ 27658 4898
= 27657 27659
imp 27660 89
all 27661
imp 27662 89
imp 27663 89
all 27664
imp 27665 89
imp 27655 27666
* 2230 431
+ 27668 1900
+ 27669 4967
= 27670 12816
imp 27671 89
all 27672
imp 27673 89
imp 27674 89
all 27675
imp 27676 89
+ 27669 17
+ 27678 4967
+ 510 3106
= 27679 27680
imp 27681 89
all 27682
imp 27683 89
imp 27684 89
all 27685
imp 27686 89
imp 27677 27687
all 27688
+ 148 3068
+ 510 3071
= 27690 27691
imp 27692 89
all 27693
imp 27694 89
imp 27695 89
all 27696
imp 27697 89
imp 27185 27698
all 27699
all 27700
spec 522 431 3233
spec 27701 27267 27702
spec 27689 27315 27703
spec 27667 1 27704
+ 631 605
+ 27637 608
= 27706 27707
imp 27708 89
all 27709
imp 27710 89
imp 27711 89
all 27712
imp 27713 89
+ 630 605
+ 27636 608
= 27715 27716
imp 27717 89
all 27718
imp 27719 89
imp 27720 89
all 27721
imp 27722 89
+ 27214 4896
+ 27620 4898
= 27724 27725
imp 27726 89
all 27727
imp 27728 89
imp 27729 89
all 27730
imp 27731 89
+ 2305 4896
= 27733 12797
imp 27734 89
all 27735
imp 27736 89
imp 27737 89
all 27738
imp 27739 89
+ 27620 17
+ 27741 4898
= 27647 27742
imp 27743 89
all 27744
imp 27745 89
imp 27746 89
all 27747
imp 27748 89
imp 27740 27749
imp 27732 27750
+ 27668 4967
+ 604 412
* 27753 431
+ 27754 3106
= 27752 27755
imp 27756 89
all 27757
imp 27758 89
imp 27759 89
all 27760
imp 27761 89
+ 27668 127
+ 27763 4967
+ 27754 17
+ 27765 3106
= 27764 27766
imp 27767 89
all 27768
imp 27769 89
imp 27770 89
all 27771
imp 27772 89
imp 12832 27773
imp 27762 27774
all 27775
+ 3094 3068
= 27777 12923
imp 27778 89
all 27779
imp 27780 89
imp 27781 89
all 27782
imp 27783 89
+ 3094 127
+ 27785 3068
+ 148 3071
= 27786 27787
imp 27788 89
all 27789
imp 27790 89
imp 27791 89
all 27792
imp 27793 89
imp 12939 27794
imp 27784 27795
all 27796
all 27797
+ 254 3114
+ 142 3116
= 27799 27800
imp 27801 89
all 27802
imp 27803 89
imp 27804 89
all 27805
imp 27806 89
+ 127 3114
+ 17 3116
= 27808 27809
imp 27810 89
all 27811
imp 27812 89
imp 27813 89
all 27814
imp 27815 89
+ 538 3114
+ 148 3116
= 27817 27818
imp 27819 89
all 27820
imp 27821 89
imp 27822 89
all 27823
imp 27824 89
imp 27816 27825
imp 27807 27826
all 27827
all 27828
all 27829
spec 553 431 3233
spec 27830 3524 27831
spec 27798 27313 27832
spec 27776 2476 27833
spec 27751 27314 27834
+ 27619 4898
= 13006 27836
imp 27837 89
all 27838
imp 27839 89
imp 27840 89
all 27841
imp 27842 89
* 604 17
+ 27844 4896
* 27619 17
+ 27846 4898
= 27845 27847
imp 27848 89
all 27849
imp 27850 89
imp 27851 89
all 27852
imp 27853 89
imp 27843 27854
= 13173 12816
imp 27856 89
all 27857
imp 27858 89
imp 27859 89
all 27860
imp 27861 89
* 2230 17
+ 27863 4967
+ 556 3106
= 27864 27865
imp 27866 89
all 27867
imp 27868 89
imp 27869 89
all 27870
imp 27871 89
imp 27862 27872
all 27873
+ 161 3068
+ 556 3071
= 27875 27876
imp 27877 89
all 27878
imp 27879 89
imp 27880 89
all 27881
imp 27882 89
imp 27185 27883
all 27884
all 27885
spec 568 431 3233
spec 27886 412 27887
spec 27874 14269 27888
spec 27855 127 27889
mp 616 27890 3233
mp 27723 27835 27891
+ 431 4896
+ 27621 4898
= 27893 27894
imp 27895 89
all 27896
imp 27897 89
imp 27898 89
all 27899
imp 27900 89
+ 15297 4896
* 17 27621
+ 27903 4898
= 27902 27904
imp 27905 89
all 27906
imp 27907 89
imp 27908 89
all 27909
imp 27910 89
imp 27901 27911
+ 603 4967
= 27913 12816
imp 27914 89
all 27915
imp 27916 89
imp 27917 89
all 27918
imp 27919 89
* 17 603
+ 27921 4967
+ 572 3106
= 27922 27923
imp 27924 89
all 27925
imp 27926 89
imp 27927 89
all 27928
imp 27929 89
imp 27920 27930
all 27931
+ 570 3068
+ 572 3071
= 27933 27934
imp 27935 89
all 27936
imp 27937 89
imp 27938 89
all 27939
imp 27940 89
imp 27185 27941
all 27942
all 27943
spec 584 431 3233
spec 27944 142 27945
spec 27932 150 27946
spec 27912 254 27947
mp 625 27948 3233
mp 27714 27892 27949
mp 27646 27705 27950
subst 27632 27268 27268 27634 27951
subst 27232 27316 27280 27618 27952
mp 27292 27312 27953
mp 27207 27284 27954
= 629 27127
imp 27956 89
all 27957
imp 27958 89
imp 27959 89
all 27960
imp 27961 89
+ 628 608
= 27193 27963
imp 27964 89
all 27965
imp 27966 89
imp 27967 89
all 27968
imp 27969 89
+ 27243 626
+ 27971 4898
= 27225 27972
imp 27973 89
all 27974
imp 27975 89
imp 27976 89
all 27977
imp 27978 89
+ 27971 4896
= 27980 12797
imp 27981 89
all 27982
imp 27983 89
imp 27984 89
all 27985
imp 27986 89
imp 27987 27232
imp 27979 27988
+ 27669 142
+ 27990 4967
= 27991 12816
imp 27992 89
all 27993
imp 27994 89
imp 27995 89
all 27996
imp 27997 89
= 27991 12825
imp 27999 89
all 28000
imp 28001 89
imp 28002 89
all 28003
imp 28004 89
imp 12832 28005
imp 27998 28006
all 28007
+ 10184 586
spec 27279 27268 27281
spec 28008 28009 28010
spec 27989 27242 28011
= 12627 27972
imp 28013 89
all 28014
imp 28015 89
imp 28016 89
all 28017
imp 28018 89
imp 27987 28019
spec 27309 28009 27310
spec 28020 27268 28021
mp 641 28022 3233
mp 27970 28012 28023
* 14269 150
+ 28025 586
* 17459 148
+ 28027 10184
= 28028 1
+ 9351 27324
+ 27328 556
= 1 28031
= 28031 1
+ 27324 9351
+ 27335 572
= 28035 1
+ 9351 27323
+ 1202 28037
+ 19495 21591
+ 572 19529
= 28039 28040
spec 19986 9351 19987
spec 28041 27323 28042
+ 27323 9351
+ 1202 28044
+ 27334 572
+ 19495 28046
= 28047 19529
= 28046 1
+ 9351 27322
+ 572 28050
+ 20272 21591
+ 572 20325
= 28052 28053
spec 20840 9351 20841
spec 28054 27322 28055
+ 27322 9351
+ 572 28057
+ 27333 572
+ 20272 28059
= 28060 20325
= 28059 1
+ 9351 1685
+ 1685 28063
+ 16352 21591
+ 572 27363
= 28065 28066
spec 27370 9351 27371
spec 28067 1685 28068
+ 1685 9351
+ 1685 28070
+ 16352 572
+ 16352 28072
= 28073 27363
spec 27379 9351 27380
refl 28071
law 28076
subst 28074 28070 28063 28075 28077
spec 27387 9351 27393
subst 28062 28071 28064 28078 28079
subst 28062 28064 28050 28069 28080
refl 28058
law 28082
subst 28061 28057 28050 28081 28083
spec 27402 9351 27408
subst 28049 28058 28051 28084 28085
subst 28049 28051 28037 28056 28086
refl 28045
law 28088
subst 28048 28044 28037 28087 28089
spec 27417 9351 27418
subst 28036 28045 28038 28090 28091
subst 28036 28038 28030 28043 28092
+ 27324 69
+ 27335 556
= 28095 27415
refl 28094
law 28097
subst 28096 69 9351 21782 28098
= 28031 21906
refl 27242
law 28101
subst 28100 27156 27324 27502 28102
subst 28033 28094 28034 28099 28103
subst 28033 28034 28030 28093 28104
subst 28032 27242 28030 28105 28102
+ 9351 27425
+ 28107 1685
+ 572 27428
+ 28109 16352
= 28110 1
+ 27425 1685
+ 9351 28112
+ 27428 16352
+ 572 28114
= 28115 21591
= 28114 1
+ 27424 1685
+ 1202 28118
+ 27427 16352
+ 19495 28120
= 28121 19529
spec 27532 1685 27533
refl 28119
law 28124
subst 28122 28118 27323 28123 28125
+ 27428 1
+ 19495 27531
= 28127 28128
spec 20058 27424 20059
spec 28129 1685 28130
subst 28117 28119 27324 28126 28131
refl 28113
law 28133
subst 28116 28112 27324 28132 28134
+ 28109 1
+ 572 28127
= 28136 28137
+ 20272 5
+ 28139 1
= 28140 27349
all 28141
spec 23 9351 3233
spec 28142 27425 28143
spec 28138 1685 28144
subst 28111 28113 28030 28135 28145
+ 28107 586
+ 28109 10184
= 28148 28136
refl 28147
law 28150
subst 28149 586 1685 27487 28151
= 28028 27553
= 28027 1
* 14168 1998
* 27583 493
= 28156 1
+ 9351 572
+ 28158 27510
+ 572 20272
+ 28160 27512
= 28161 1
+ 572 27510
+ 9351 28163
+ 20272 27512
+ 572 28165
= 28166 21591
spec 27519 1685 27520
refl 28164
law 28169
subst 28167 28163 27425 28168 28170
+ 28160 1
= 28172 28053
spec 28142 572 28143
spec 28173 27510 28174
subst 28162 28164 28107 28171 28175
* 17 1998
+ 28177 27541
* 127 493
+ 28179 27542
= 28180 1
+ 28158 27541
+ 28160 27542
= 28183 28172
refl 28182
law 28185
subst 28184 27541 27510 27569 28186
+ 1 27542
= 28180 28188
= 28179 1
+ 69 572
+ 556 20272
= 28192 20326
refl 28191
law 28194
subst 28193 69 9351 21782 28195
spec 22590 127 22591
subst 28190 28191 28158 28196 28197
refl 28178
law 28199
subst 28189 28177 28158 28198 28200
subst 28181 28182 28159 28187 28201
spec 27594 1998 27600
subst 28157 28178 28159 28202 28203
subst 28157 28159 28107 28176 28204
* 14168 150
* 27583 148
= 28207 27592
refl 28206
law 28209
subst 28208 150 1998 27571 28210
* 1 148
= 28027 28212
refl 28025
law 28214
subst 28213 14269 14168 27604 28215
subst 28154 28206 28155 28211 28216
subst 28154 28155 28107 28205 28217
refl 28026
law 28219
subst 28153 28025 28107 28218 28220
subst 28029 28147 28108 28152 28221
subst 28029 28108 28030 28146 28222
subst 28029 28030 27242 28106 28223
* 27619 27621
+ 28225 626
+ 28226 4898
= 12627 28227
imp 28228 89
all 28229
imp 28230 89
imp 28231 89
all 28232
imp 28233 89
refl 28009
law 28235
+ 626 605
* 607 538
+ 28238 608
= 28237 28239
imp 28240 89
all 28241
imp 28242 89
imp 28243 89
all 28244
imp 28245 89
+ 27243 4896
+ 28225 4898
= 28247 28248
imp 28249 89
all 28250
imp 28251 89
imp 28252 89
all 28253
imp 28254 89
+ 27243 17
+ 28256 4896
+ 28225 17
+ 28258 4898
= 28257 28259
imp 28260 89
all 28261
imp 28262 89
imp 28263 89
all 28264
imp 28265 89
imp 28255 28266
+ 3091 4967
= 28268 12816
imp 28269 89
all 28270
imp 28271 89
imp 28272 89
all 28273
imp 28274 89
+ 3091 17
+ 28276 4967
= 28277 27680
imp 28278 89
all 28279
imp 28280 89
imp 28281 89
all 28282
imp 28283 89
imp 28275 28284
all 28285
spec 27701 10184 27702
spec 28286 28025 28287
spec 28267 586 28288
= 27893 12797
imp 28290 89
all 28291
imp 28292 89
imp 28293 89
all 28294
imp 28295 89
= 28247 27847
imp 28297 89
all 28298
imp 28299 89
imp 28300 89
all 28301
imp 28302 89
imp 28296 28303
imp 27843 28304
+ 27753 3106
= 13173 28306
imp 28307 89
all 28308
imp 28309 89
imp 28310 89
all 28311
imp 28312 89
+ 5685 4967
* 27753 17
+ 28315 3106
= 28314 28316
imp 28317 89
all 28318
imp 28319 89
imp 28320 89
all 28321
imp 28322 89
imp 12832 28323
imp 28313 28324
all 28325
= 3069 12923
imp 28327 89
all 28328
imp 28329 89
imp 28330 89
all 28331
imp 28332 89
* 3051 127
+ 28334 3068
= 28335 12941
imp 28336 89
all 28337
imp 28338 89
imp 28339 89
all 28340
imp 28341 89
imp 12939 28342
imp 28333 28343
all 28344
all 28345
+ 586 3114
+ 161 3116
= 28347 28348
imp 28349 89
all 28350
imp 28351 89
imp 28352 89
all 28353
imp 28354 89
imp 27816 28355
imp 27807 28356
all 28357
all 28358
all 28359
spec 601 431 3233
spec 28360 412 28361
spec 28346 14269 28362
spec 28326 142 28363
spec 28305 150 28364
mp 616 28365 3233
mp 625 28366 3233
mp 28246 28289 28367
subst 28234 28009 28009 28236 28368
subst 27987 28026 27242 28224 28369
mp 27962 28024 28370
mp 27200 27955 28371
mp 27134 27192 28372
intro 28373
intro 28374
intro 28375
gen 28376
gen 28377
gen 28378
gen 28379
gen 28380
gen 28381
gen 28382
gen 28383
mp 662 27120 28384
intro 28385
+ 643 413
= 28387 588
imp 28388 89
all 28389
imp 28390 89
imp 28391 89
all 28392
imp 28393 89
+ 643 415
= 587 28395
imp 28396 89
all 28397
imp 28398 89
imp 28399 89
all 28400
imp 28401 89
+ 10184 432
+ 2476 434
= 28403 28404
imp 28405 89
all 28406
imp 28407 89
imp 28408 89
all 28409
imp 28410 89
+ 2476 432
= 28412 8306
imp 28413 89
all 28414
imp 28415 89
imp 28416 89
all 28417
imp 28418 89
= 28403 8306
imp 28420 89
all 28421
imp 28422 89
imp 28423 89
all 28424
imp 28425 89
imp 28419 28426
imp 28411 28427
+ 627 2424
= 28429 8367
imp 28430 89
all 28431
imp 28432 89
imp 28433 89
all 28434
imp 28435 89
= 28429 8322
imp 28437 89
all 28438
imp 28439 89
imp 28440 89
all 28441
imp 28442 89
imp 8329 28443
imp 28436 28444
all 28445
spec 8413 163 8414
spec 28446 69 28447
spec 28428 70 28448
+ 9609 432
+ 6957 434
= 28450 28451
imp 28452 89
all 28453
imp 28454 89
imp 28455 89
all 28456
imp 28457 89
imp 4834 28458
+ 26510 2424
= 28460 13602
imp 28461 89
all 28462
imp 28463 89
imp 28464 89
all 28465
imp 28466 89
imp 8459 28467
all 28468
+ 161 605
+ 556 608
= 28470 28471
imp 28472 89
all 28473
imp 28474 89
imp 28475 89
all 28476
imp 28477 89
imp 8393 28478
all 28479
all 28480
spec 568 142 3233
spec 28481 127 28482
spec 28469 17 28483
spec 28459 5 28484
mp 423 28485 3233
mp 28402 28449 28486
+ 570 432
+ 572 434
= 28488 28489
imp 28490 89
all 28491
imp 28492 89
imp 28493 89
all 28494
imp 28495 89
imp 14455 28496
+ 1052 2424
+ 572 2426
= 28498 28499
imp 28500 89
all 28501
imp 28502 89
imp 28503 89
all 28504
imp 28505 89
imp 8374 28506
all 28507
+ 570 605
+ 572 608
= 28509 28510
imp 28511 89
all 28512
imp 28513 89
imp 28514 89
all 28515
imp 28516 89
imp 8393 28517
all 28518
all 28519
spec 584 142 3233
spec 28520 5 28521
spec 28508 1 28522
spec 28497 17 28523
mp 537 28524 3233
mp 28394 28487 28525
intro 28526
intro 28527
gen 28528
gen 28529
gen 28530
gen 28531
gen 28532
mp 602 28386 28533
intro 28534
+ 1685 413
+ 20272 415
= 28536 28537
imp 28538 89
all 28539
imp 28540 89
imp 28541 89
all 28542
imp 28543 89
+ 16352 432
+ 19477 434
= 28545 28546
imp 28547 89
all 28548
imp 28549 89
imp 28550 89
all 28551
imp 28552 89
* 412 556
+ 1685 28554
= 28555 28537
imp 28556 89
all 28557
imp 28558 89
spec 28551 69 3233
+ 570 24686
+ 572 24696
= 28561 28562
spec 28557 70 3233
= 28555 1
* 17 326
* 127 26371
= 28567 1
* 17 327
* 127 7484
= 28570 1
* 1 1052
+ 28572 572
* 412 163
+ 20272 28574
= 1 28575
= 28575 1
+ 572 28572
spec 20327 28572 20328
= 28575 20325
= 28574 1
* 254 9354
* 412 10233
= 28583 1
* 1 6957
* 5 3524
= 28586 59
spec 20108 17 20109
refl 28585
law 28589
subst 28587 6957 1052 28588 28590
* 15042 17
* 1725 1
* 5 415
= 28593 28594
spec 85 254 15312
spec 28595 17 28596
* 257 17
* 413 127
= 28599 1845
refl 28598
law 28601
subst 28600 257 15042 20110 28602
= 1 28599
all 15384
spec 86 254 3233
spec 28605 1 28606
spec 20141 17 28607
subst 28604 28598 28582 28608 28602
subst 28584 28598 28592 28603 28609
subst 28584 28592 28585 28597 28610
subst 28584 28585 28572 28591 28611
= 28574 415
refl 24696
law 28614
subst 28613 70 9354 21642 28615
subst 28581 28582 28572 28612 28616
refl 28562
law 28618
subst 28580 24696 28572 28617 28619
subst 28577 28578 28573 28579 28620
subst 28576 28562 28573 28621 28619
* 17 19959
* 127 19963
= 28624 1
* 17 15042
+ 28626 572
* 127 1725
+ 28628 20272
= 28629 20326
= 28628 1
* 9354 254
spec 21634 254 21635
* 70 254
* 163 412
= 28635 15084
refl 28634
law 28637
subst 28636 70 9354 21642 28638
= 1 28635
spec 15348 254 21647
subst 28640 28634 28626 28641 28638
subst 28631 28634 28632 28639 28642
subst 28631 28632 28572 28633 28643
refl 28627
law 28645
subst 28630 28626 28572 28644 28646
* 127 19520
+ 28628 246
= 28648 28649
spec 20467 15042 20468
spec 28650 127 28651
subst 28625 28627 28573 28647 28652
= 28570 246
= 7484 143
subst 28655 257 15042 20110 26473
subst 26373 20020 19959 20025 28656
refl 28569
law 28658
subst 28654 327 19959 28657 28659
subst 28571 28623 28573 28653 28660
subst 28571 28573 28562 28622 28661
= 28567 246
refl 28566
law 28664
subst 28663 326 327 3233 28665
subst 28568 28569 28562 28662 28666
* 5 1052
+ 28668 570
= 1 28567
+ 1202 142
* 17 28671
+ 19495 254
* 127 28673
= 28674 1
* 17 1202
+ 28676 570
* 127 19495
+ 28678 1685
= 28679 27360
= 28678 1
* 9351 254
spec 21656 254 21657
* 69 254
* 556 412
= 28685 15084
refl 28684
law 28687
subst 28686 69 9351 21782 28688
= 1 28685
spec 21923 254 21924
subst 28690 28684 28676 28691 28688
subst 28681 28684 28682 28689 28692
subst 28681 28682 28668 28683 28693
refl 28677
law 28695
subst 28680 28676 28668 28694 28696
* 127 19529
+ 28678 246
= 28698 28699
spec 20467 1202 20468
spec 28700 142 28701
subst 28675 28677 28669 28697 28702
+ 142 1202
spec 19804 1202 19805
= 26371 9495
refl 326
law 28707
subst 28706 255 1202 27477 28708
subst 26372 28704 28671 28705 28709
subst 28663 326 28671 28710 28665
subst 28568 28672 28669 28703 28711
subst 28670 28566 28669 28712 28665
+ 570 28668
= 22531 27360
spec 15 570 3233
spec 28715 28668 28716
= 28555 22531
= 28554 1
* 254 9351
* 412 572
= 28721 1
* 5 6957
* 17 3524
= 28724 70
refl 28723
law 28726
subst 28725 6957 1052 28588 28727
* 1202 17
= 26424 26443
spec 15349 254 15350
spec 28730 17 28731
* 255 17
* 9609 127
= 28734 1845
refl 28733
law 28736
subst 28735 255 1202 27477 28737
= 1 28734
= 24389 26361
spec 28605 5 28606
spec 28740 17 28741
subst 28739 28733 28720 28742 28737
subst 28722 28733 28729 28738 28743
subst 28722 28729 28723 28732 28744
subst 28722 28723 28668 28728 28745
= 28554 415
refl 24686
law 28748
subst 28747 69 9351 21782 28749
subst 28719 28720 28668 28746 28750
refl 28561
law 28752
subst 28718 24686 28668 28751 28753
subst 28565 28714 28669 28717 28754
subst 28565 28669 28566 28713 28755
subst 28565 28566 28562 28667 28756
mp 28563 28564 28757
intro 28758
mp 28559 28560 28759
intro 28760
mp 28553 3233 28761
intro 28762
gen 28763
mp 330 3233 28764
intro 28765
dne 28766
mp 28544 3233 28767
intro 28768
gen 28769
mp 333 3233 28770
intro 28771
dne 28772
intro 28773
gen 28774
gen 28775
gen 28776
gen 28777
mp 585 28535 28778
intro 28779
+ 586 28554
= 28781 28395
imp 28782 89
all 28783
imp 28784 89
spec 28409 69 3233
+ 161 24686
+ 556 24696
= 28787 28788
spec 28783 70 3233
= 28781 1
* 326 17
* 26371 127
= 28793 1
* 327 17
* 7484 127
= 28796 1
+ 643 28574
= 1 28798
= 28798 1
+ 1 28574
= 28798 28801
refl 28788
law 28803
subst 28802 556 572 20636 28804
subst 28800 28562 28578 28620 28805
subst 28800 28578 28573 28579 28806
subst 28799 28788 28573 28807 28804
* 19959 17
* 19963 127
= 28810 1
+ 28592 556
* 1725 127
+ 28813 643
= 28814 1
+ 28572 556
* 5 16274
+ 28817 643
+ 28817 1
= 28818 28819
refl 28816
law 28821
subst 28820 556 572 20636 28822
+ 1 643
= 28814 28824
= 28813 1
subst 28826 28585 28572 28591 28597
refl 28812
law 28828
subst 28825 28592 28572 28827 28829
subst 28815 28816 28573 28823 28830
* 19963 1
+ 28593 359
= 28832 28833
* 19560 1
+ 15298 59
= 28835 28836
all 28837
spec 80 15042 3233
spec 28838 127 28839
spec 28834 17 28840
subst 28811 28812 28573 28831 28841
= 28796 1845
refl 28795
law 28844
subst 28843 327 19959 28657 28845
subst 28797 28809 28573 28842 28846
subst 28797 28573 28788 28808 28847
= 28793 1845
refl 28792
law 28850
subst 28849 326 327 3233 28851
subst 28794 28795 28788 28848 28852
= 1 28793
* 28671 17
* 28673 127
= 28856 1
+ 28729 161
* 19495 127
+ 28859 586
= 28860 1
+ 28668 161
* 17 16274
+ 28863 586
+ 28863 1
= 28864 28865
refl 28862
law 28867
subst 28866 161 570 24537 28868
+ 1 586
= 28860 28870
= 28859 1
subst 28872 28723 28668 28728 28732
refl 28858
law 28874
subst 28871 28729 28668 28873 28875
subst 28861 28862 28669 28869 28876
* 28673 1
+ 26424 257
= 28878 28879
* 20055 1
+ 26449 59
= 28881 28882
all 28883
spec 80 1202 3233
spec 28884 142 28885
spec 28880 17 28886
subst 28857 28858 28669 28877 28887
subst 28849 326 28671 28710 28851
subst 28794 28855 28669 28888 28889
subst 28854 28792 28669 28890 28851
+ 1 28554
= 28781 28892
refl 28787
law 28894
subst 28893 161 570 24537 28895
subst 28791 28561 28714 28754 28896
subst 28791 28714 28669 28717 28897
subst 28791 28669 28792 28891 28898
subst 28791 28792 28788 28853 28899
mp 28789 28790 28900
intro 28901
mp 28785 28786 28902
intro 28903
mp 28411 3233 28904
intro 28905
gen 28906
mp 330 3233 28907
intro 28908
dne 28909
mp 28402 3233 28910
intro 28911
gen 28912
mp 333 3233 28913
intro 28914
dne 28915
intro 28916
gen 28917
gen 28918
gen 28919
gen 28920
mp 569 28780 28921
intro 28922
+ 14463 413
= 28924 540
imp 28925 89
all 28926
imp 28927 89
imp 28928 89
all 28929
imp 28930 89
+ 14463 415
= 539 28932
imp 28933 89
all 28934
imp 28935 89
imp 28936 89
all 28937
imp 28938 89
+ 27621 432
+ 254 142
+ 28941 434
= 28940 28942
imp 28943 89
all 28944
imp 28945 89
imp 28946 89
all 28947
imp 28948 89
+ 28941 432
= 28950 8306
imp 28951 89
all 28952
imp 28953 89
imp 28954 89
all 28955
imp 28956 89
= 28940 8306
imp 28958 89
all 28959
imp 28960 89
imp 28961 89
all 28962
imp 28963 89
imp 28957 28964
imp 28949 28965
+ 431 254
+ 28967 2424
= 28968 8367
imp 28969 89
all 28970
imp 28971 89
imp 28972 89
all 28973
imp 28974 89
= 28968 8322
imp 28976 89
all 28977
imp 28978 89
imp 28979 89
all 28980
imp 28981 89
imp 8329 28982
imp 28975 28983
all 28984
spec 8413 150 8414
spec 28985 18 28986
spec 28966 25 28987
+ 14278 432
+ 14269 434
= 28989 28990
imp 28991 89
all 28992
imp 28993 89
imp 28994 89
all 28995
imp 28996 89
imp 4834 28997
+ 431 17
+ 28999 2424
+ 510 2426
= 29000 29001
imp 29002 89
all 29003
imp 29004 89
imp 29005 89
all 29006
imp 29007 89
imp 8459 29008
all 29009
+ 148 605
+ 510 608
= 29011 29012
imp 29013 89
all 29014
imp 29015 89
imp 29016 89
all 29017
imp 29018 89
imp 8393 29019
all 29020
all 29021
spec 522 142 3233
spec 29022 127 29023
spec 29010 17 29024
spec 28998 5 29025
mp 423 29026 3233
mp 28939 28988 29027
+ 14168 2424
+ 495 2426
= 29029 29030
imp 29031 89
all 29032
imp 29033 89
imp 29034 89
all 29035
imp 29036 89
imp 8374 29037
all 29038
+ 493 605
+ 495 608
= 29040 29041
imp 29042 89
all 29043
imp 29044 89
imp 29045 89
all 29046
imp 29047 89
imp 8393 29048
all 29049
all 29050
spec 527 142 3233
spec 29051 5 29052
spec 29039 1 29053
spec 14517 17 29054
mp 537 29055 3233
mp 28931 29028 29056
intro 29057
intro 29058
gen 29059
gen 29060
gen 29061
gen 29062
gen 29063
mp 554 28923 29064
intro 29065
+ 127 254
+ 29067 413
+ 14212 415
= 29068 29069
imp 29070 89
all 29071
imp 29072 89
imp 29073 89
all 29074
imp 29075 89
+ 142 412
+ 29077 432
+ 14226 434
= 29078 29079
imp 29080 89
all 29081
imp 29082 89
imp 29083 89
all 29084
imp 29085 89
+ 29067 9609
= 29087 29069
imp 29088 89
all 29089
imp 29090 89
spec 29084 5 3233
spec 29089 1 3233
= 29087 1
+ 17 326
+ 127 26371
= 29096 1
+ 17 327
+ 127 7484
= 29099 1
+ 15042 495
+ 14212 413
= 1 29102
= 29102 1
+ 495 15042
+ 14212 1725
= 29106 1
+ 17 19959
+ 127 19520
+ 1725 128
= 29109 29110
spec 20316 15042 20317
spec 29111 127 29112
+ 17 20020
+ 127 20022
= 29115 128
refl 29114
law 29117
subst 29116 20020 19959 20025 29118
+ 127 143
= 14213 29120
spec 20338 127 20339
spec 29121 15042 29122
subst 29107 29114 29108 29119 29123
subst 29107 29108 29101 29113 29124
= 29102 14213
refl 496
law 29127
subst 29126 257 15042 20110 29128
subst 29104 29105 29101 29125 29129
subst 29103 496 29101 29130 29128
= 29099 128
refl 29098
law 29133
subst 29132 327 19959 28657 29134
subst 29100 29108 29101 29113 29135
subst 29100 29101 496 29131 29136
= 29096 128
refl 29095
law 29139
subst 29138 326 327 3233 29140
subst 29097 29098 496 29137 29141
+ 1202 493
= 1 29096
+ 17 28671
+ 127 19529
+ 19495 128
= 29146 29147
spec 20316 1202 20317
spec 29148 142 29149
subst 29138 326 28671 28710 29140
subst 29097 29145 29143 29150 29151
subst 29144 29095 29143 29152 29140
+ 493 1202
+ 29067 19495
= 29155 1
+ 17 28704
+ 254 19495
+ 127 29158
= 29159 128
refl 29157
law 29161
subst 29160 28704 28671 28705 29162
+ 29067 1
+ 127 9495
= 29164 29165
spec 20338 142 20339
spec 29166 1202 29167
subst 29156 29157 29145 29163 29168
subst 29156 29145 29143 29150 29169
= 29087 29164
refl 494
law 29172
subst 29171 255 1202 27477 29173
subst 29094 29154 29143 29170 29174
subst 29094 29143 29095 29153 29175
subst 29094 29095 496 29142 29176
mp 497 29093 29177
intro 29178
mp 29091 29092 29179
intro 29180
mp 29086 3233 29181
intro 29182
gen 29183
mp 330 3233 29184
intro 29185
dne 29186
mp 29076 3233 29187
intro 29188
gen 29189
mp 333 3233 29190
intro 29191
dne 29192
intro 29193
gen 29194
gen 29195
gen 29196
gen 29197
mp 528 29066 29198
intro 29199
+ 538 9609
= 29201 28932
imp 29202 89
all 29203
imp 29204 89
spec 28947 5 3233
spec 29203 1 3233
= 29201 1
+ 326 17
+ 26371 127
= 29210 1
+ 327 17
+ 7484 127
= 29213 1
= 1 28924
= 28924 1
= 28924 20114
spec 10414 17 10415
refl 511
law 29219
subst 29217 510 495 29218 29220
subst 29216 496 29105 29129 29221
subst 29216 29105 29101 29125 29222
subst 29215 511 29101 29223 29220
+ 19959 17
+ 19963 127
= 29226 1
+ 15042 510
+ 1725 14463
= 29229 19520
refl 29228
law 29231
subst 29230 510 495 29218 29232
+ 19963 1
+ 1725 143
= 29234 29235
spec 19564 127 19565
spec 29236 17 29237
subst 29227 29228 29101 29233 29238
= 29213 13285
refl 29212
law 29241
subst 29240 327 19959 28657 29242
subst 29214 29225 29101 29239 29243
subst 29214 29101 511 29224 29244
= 29210 13285
refl 29209
law 29247
subst 29246 326 327 3233 29248
subst 29211 29212 511 29245 29249
= 1 29210
+ 28671 17
+ 28673 127
= 29253 1
+ 1202 148
+ 19495 538
= 29256 19529
spec 19804 17 19805
refl 29255
law 29259
subst 29257 148 493 29258 29260
+ 28673 1
+ 19495 9495
= 29262 29263
spec 20058 142 20059
spec 29264 17 29265
subst 29254 29255 29143 29261 29266
subst 29246 326 28671 28710 29248
subst 29211 29252 29143 29267 29268
subst 29251 29209 29143 29269 29248
+ 1 9609
= 29201 29271
refl 509
law 29273
subst 29272 148 493 29258 29274
subst 29208 494 29154 29174 29275
subst 29208 29154 29143 29170 29276
subst 29208 29143 29209 29270 29277
subst 29208 29209 511 29250 29278
mp 512 29207 29279
intro 29280
mp 29205 29206 29281
intro 29282
mp 28949 3233 29283
intro 29284
gen 29285
mp 330 3233 29286
intro 29287
dne 29288
mp 28939 3233 29289
intro 29290
gen 29291
mp 333 3233 29292
intro 29293
dne 29294
intro 29295
gen 29296
gen 29297
gen 29298
gen 29299
mp 523 29200 29300
intro 29301
= 26371 416
imp 29303 89
all 29304
imp 29305 89
spec 4832 5 3233
spec 29304 1 3233
= 29095 29098
+ 1 26371
+ 1 7484
= 29310 29311
= 26371 7484
imp 29312 29313
+ 412 5304
+ 1 29315
= 29316 13
= 29315 5
imp 29317 29318
all 29319
spec 46 326 3233
spec 29320 327 29321
spec 29314 17 29322
= 1 29099
subst 29324 29098 29101 29136 29134
subst 29104 29101 29098 29325 29130
subst 29094 496 29098 29326 3233
= 1 29087
subst 29328 494 29143 29175 29173
subst 29097 29143 494 29329 29152
subst 29097 494 29098 29327 29330
mp 29309 29323 29331
mp 328 29308 29332
intro 29333
mp 29306 29307 29334
intro 29335
mp 4834 3233 29336
intro 29337
gen 29338
mp 499 3233 29339
intro 29340
dne 29341
mp 423 3233 29342
intro 29343
gen 29344
mp 502 3233 29345
intro 29346
dne 29347
intro 29348
gen 29349
gen 29350
gen 29351
gen 29352
mp 508 29302 29353
intro 29354
mp 481 3233 3233
intro 29356
intro 29357
mp 483 3233 29358
intro 29359
dne 29360
mp 463 29361 3233
mp 477 3233 3233
intro 29363
intro 29364
mp 479 29362 29365
intro 29366
dne 29367
mp 476 29368 3233
subst 1159 1 272 29369 5091
mp 454 3233 3233
intro 29371
intro 29372
mp 456 3233 29373
intro 29374
dne 29375
mp 430 29376 3233
mp 450 3233 3233
intro 29378
intro 29379
mp 452 29377 29380
intro 29381
dne 29382
mp 448 29383 3233
subst 924 272 1 29370 29384
intro 29385
= 2425 8367
imp 29387 89
all 29388
imp 29389 89
imp 29390 89
all 29391
imp 29392 89
imp 29393 89
all 29394
imp 29395 89
imp 2437 29396
imp 29396 2437
imp 29398 89
imp 29397 29399
imp 29400 89
imp 8364 29401
= 2304 4882
imp 29403 89
all 29404
imp 29405 89
imp 29406 89
all 29407
imp 29408 89
imp 29409 89
all 29410
imp 29411 89
imp 29412 11087
imp 11087 29412
imp 29414 89
imp 29413 29415
imp 29416 89
imp 8329 29417
all 29418
spec 410 142 3233
spec 29419 127 29420
spec 29402 17 29421
mp 423 29422 3233
mp 11699 3233 3233
intro 29424
intro 29425
mp 11701 29423 29426
intro 29427
dne 29428
mp 474 29429 3233
mp 445 3233 29430
intro 29431
mp 476 29386 29432
mp 119 3233 29433
intro 29434
mp 475 3233 3233
intro 29436
intro 29437
mp 479 29362 29438
intro 29439
dne 29440
mp 474 29441 3233
subst 1159 1 51 29442 5091
mp 447 3233 3233
intro 29444
intro 29445
mp 452 29377 29446
intro 29447
dne 29448
mp 445 29449 3233
subst 924 51 1 29443 29450
intro 29451
mp 11698 3233 3233
intro 29453
intro 29454
mp 11701 29423 29455
intro 29456
dne 29457
mp 445 29458 3233
mp 474 29452 29459
mp 119 3233 29460
intro 29461
mp 448 29435 29462
intro 29463
dne 29464
intro 29465
imp 427 461
imp 461 427
imp 29468 89
imp 29467 29469
imp 2421 14337
imp 14337 2421
imp 29472 89
imp 29471 29473
imp 29474 89
imp 8364 29475
= 434 17
imp 29477 89
all 29478
imp 29479 89
imp 29480 11065
imp 11065 29480
imp 29482 89
imp 29481 29483
imp 29484 89
imp 8329 29485
all 29486
spec 391 142 3233
spec 29487 127 29488
spec 29476 17 29489
mp 423 29490 3233
mp 29468 3233 3233
intro 29492
intro 29493
mp 29470 29491 29494
intro 29495
dne 29496
mp 461 29497 3233
mp 427 3233 29498
intro 29499
mp 463 29466 29500
mp 119 3233 29501
intro 29502
mp 462 3233 3233
intro 29504
intro 29505
mp 483 3233 29506
intro 29507
dne 29508
mp 461 29509 3233
subst 1159 1 0 29510 5091
mp 429 3233 3233
intro 29512
intro 29513
mp 456 3233 29514
intro 29515
dne 29516
mp 427 29517 3233
subst 924 0 1 29511 29518
intro 29519
mp 29467 3233 3233
intro 29521
intro 29522
mp 29470 29491 29523
intro 29524
dne 29525
mp 427 29526 3233
mp 461 29520 29527
mp 119 3233 29528
intro 29529
mp 430 29503 29530
intro 29531
dne 29532
intro 29533
intro 29534
intro 29535
gen 29536
gen 29537
gen 29538
gen 29539
gen 29540
mp 492 29355 29541
intro 29542
spec 11658 1 3233
+ 9405 413
= 29545 4759
imp 29546 89
all 29547
imp 29548 89
imp 29549 89
all 29550
imp 29551 89
= 29545 530
imp 29553 89
all 29554
imp 29555 89
imp 29556 89
all 29557
imp 29558 89
imp 8343 29559
imp 29552 29560
+ 9454 432
= 29562 8490
imp 29563 89
all 29564
imp 29565 89
imp 29566 89
all 29567
imp 29568 89
= 29562 8306
imp 29570 89
all 29571
imp 29572 89
imp 29573 89
all 29574
imp 29575 89
imp 8489 29576
imp 29569 29577
all 29578
= 13551 8322
imp 29580 89
all 29581
imp 29582 89
imp 29583 89
all 29584
imp 29585 89
imp 8329 29586
imp 25052 29587
all 29588
all 29589
spec 355 127 3233
spec 29590 9155 29591
spec 29579 17 29592
spec 29561 5 29593
mp 265 29594 3233
mp 334 29595 3233
mp 399 29544 29596
intro 29597
mp 11660 3233 29598
intro 29599
gen 29600
mp 267 3233 29601
intro 29602
dne 29603
intro 29604
mp 403 3233 29605
spec 4767 1 3233
= 29545 416
imp 29608 89
all 29609
imp 29610 89
imp 29611 89
all 29612
imp 29613 89
imp 7499 29559
imp 29614 29615
spec 29579 5 29592
spec 29616 17 29617
mp 399 29618 3233
imp 8343 25087
all 8498
spec 379 127 3233
spec 29621 17 29622
spec 29620 5 29623
mp 334 29624 3233
mp 25018 29619 29625
mp 265 29607 29626
intro 29627
mp 4769 3233 29628
intro 29629
gen 29630
mp 401 3233 29631
intro 29632
dne 29633
intro 29634
mp 404 29606 29635
intro 29636
intro 29637
gen 29638
gen 29639
gen 29640
mp 411 29543 29641
intro 29642
= 358 2015
imp 29644 89
all 29645
imp 29646 89
imp 29647 89
all 29648
imp 29649 89
imp 350 343
imp 25018 29651
imp 8489 8313
imp 14455 29653
all 29654
all 29655
spec 355 17 3233
spec 29656 1 29657
spec 7502 5 29658
spec 29652 0 29659
mp 376 29660 14119
spec 7926 5 7927
mp 250 29662 3233
mp 29650 29661 29663
mp 7626 14402 29664
intro 29665
mp 384 3233 29666
spec 14400 5 14401
imp 537 8343
imp 8664 29669
all 29670
spec 29656 5 29657
spec 29671 1 29672
spec 352 0 29673
spec 14115 1 14116
spec 7644 5 29675
mp 376 29676 14119
mp 367 29674 29677
mp 7626 29678 14525
mp 29650 29668 29679
intro 29680
mp 385 29667 29681
intro 29682
intro 29683
gen 29684
gen 29685
gen 29686
mp 392 29643 29687
intro 29688
+ 17 6975
= 29690 311
imp 29691 89
all 29692
imp 29693 89
spec 29648 0 3233
= 8766 7383
spec 29692 1 3233
= 29690 1
+ 0 163
= 1 29699
= 29699 1
+ 0 9354
spec 3 9354 3233
= 29699 2
refl 7383
law 29705
subst 29704 70 9354 21642 29706
subst 29701 29702 9354 29703 29707
subst 29700 7383 9354 29708 29706
subst 14576 9354 7383 29709 21642
subst 924 70 7383 29710 14589
= 29690 25
refl 8766
law 29713
subst 29712 6989 0 7006 29714
subst 29698 10072 5 14474 29715
subst 29698 5 7383 29711 29716
mp 29696 29697 29717
intro 29718
mp 29694 29695 29719
intro 29720
mp 29650 3233 29721
intro 29722
gen 29723
mp 321 3233 29724
intro 29725
dne 29726
intro 29727
gen 29728
gen 29729
mp 383 29689 29730
intro 29731
spec 25023 1 3233
= 360 358
spec 25013 5 3233
+ 142 6957
= 1 29736
refl 358
law 29738
subst 29737 358 360 3233 29739
mp 29734 29735 29740
intro 29741
mp 25015 29733 29742
intro 29743
mp 25025 3233 29744
intro 29745
gen 29746
mp 363 3233 29747
intro 29748
dne 29749
mp 25018 3233 29750
intro 29751
gen 29752
mp 366 3233 29753
intro 29754
dne 29755
intro 29756
gen 29757
gen 29758
gen 29759
mp 380 29732 29760
intro 29761
= 4848 26344
imp 29763 89
all 29764
imp 29765 89
imp 29766 89
all 29767
imp 29768 89
+ 412 608
= 606 29770
imp 29771 89
all 29772
imp 29773 89
imp 29774 89
all 29775
imp 29776 89
* 603 148
+ 431 29778
= 29779 26344
imp 29780 89
all 29781
imp 29782 89
spec 29775 150 3233
* 431 150
+ 412 29785
* 431 25
+ 142 29787
= 29786 29788
spec 29781 25 3233
= 29779 1
+ 29315 432
+ 431 27208
* 603 17
+ 29793 29794
= 29795 1
+ 254 26510
+ 29797 432
+ 412 8124
+ 29799 29794
= 29800 1
+ 8443 26510
+ 412 29794
+ 29803 8124
= 29804 1
+ 4791 26510
+ 7883 8124
= 29807 1
+ 15297 142
+ 15107 29809
* 603 150
+ 254 29811
= 1 29812
= 29812 1
+ 15107 15297
+ 142 29815
* 127 603
+ 1799 29817
+ 254 29818
= 29819 1
+ 142 15297
+ 15107 29821
+ 254 29817
+ 1799 29823
+ 1799 1
= 29824 29825
spec 19804 15297 19805
refl 29822
law 29828
subst 29826 29821 29809 29827 29829
+ 254 29825
+ 1799 9495
= 29831 29832
+ 412 8
+ 5 9604
= 29834 29835
all 29836
spec 34 142 3233
spec 29837 15107 29838
spec 29833 15297 29839
subst 29820 29822 29810 29830 29840
= 29812 9495
= 29811 1
* 431 42
* 603 1998
= 29845 1
+ 434 26510
+ 2424 8124
= 29848 1
+ 15107 26510
+ 1799 8124
= 29851 29825
= 2426 16663
spec 66 431 3233
spec 29853 17 29854
refl 29850
law 29856
subst 29852 26510 15297 29855 29857
+ 1 8124
= 29848 29859
spec 29853 1 29854
refl 29847
law 29862
subst 29860 434 15107 29861 29863
subst 29849 29850 29815 29858 29864
* 603 8
+ 2424 2426
= 29866 29867
* 604 8
+ 605 608
= 29869 29870
all 29871
spec 74 431 3233
spec 29872 1 29873
spec 29868 17 29874
subst 29846 29847 29815 29865 29875
= 29811 2426
refl 29787
law 29878
subst 29877 25 42 14088 29879
subst 29843 29844 29815 29876 29880
refl 29788
law 29882
subst 29842 29787 29815 29881 29883
subst 29814 29816 29810 29841 29884
subst 29813 29788 29810 29885 29883
+ 15107 142
+ 29887 15297
+ 1799 254
+ 29889 29817
= 29890 1
+ 29889 1
= 29892 29832
* 17 604
+ 29894 5
+ 29895 1
+ 29894 8
= 29896 29897
all 29898
spec 23 15107 3233
spec 29899 142 29900
spec 29893 15297 29901
subst 29891 29822 29810 29830 29902
+ 29887 26510
+ 29889 8124
= 29905 29892
refl 29904
law 29907
subst 29906 26510 15297 29855 29908
= 29807 29859
= 7883 1
+ 142 15107
spec 19804 15107 19805
= 7883 9495
refl 4791
law 29915
subst 29914 434 15107 29861 29916
subst 29911 29912 29887 29913 29917
refl 29806
law 29919
subst 29910 4791 29887 29918 29920
subst 29808 29904 29888 29909 29921
subst 29808 29888 29810 29903 29922
subst 29808 29810 29788 29886 29923
= 29804 29859
refl 29802
law 29926
subst 29925 8443 4791 3233 29927
subst 29805 29806 29788 29924 29928
+ 15297 254
+ 1646 29930
= 1 29804
+ 1646 254
+ 29933 15297
+ 27921 412
+ 29935 29817
= 29936 1
+ 254 15297
+ 1646 29938
+ 412 29817
+ 27921 29940
+ 27921 1
= 29941 29942
spec 19743 15297 19744
refl 29939
law 29945
subst 29943 29938 29930 29944 29946
+ 29935 1
+ 27921 9604
= 29948 29949
* 127 604
+ 29951 5
+ 29952 1
+ 29951 8
= 29953 29954
all 29955
spec 23 1646 3233
spec 29956 254 29957
spec 29950 15297 29958
subst 29937 29939 29931 29947 29959
+ 29933 26510
+ 29935 8124
= 29962 29948
refl 29961
law 29964
subst 29963 26510 15297 29855 29965
= 29803 1
+ 254 1646
spec 19743 1646 19744
= 29803 9604
spec 29853 5 29854
refl 8443
law 29972
subst 29970 432 1646 29971 29973
subst 29967 29968 29933 29969 29974
subst 29925 8443 29933 29975 29927
subst 29805 29961 29934 29966 29976
subst 29805 29934 29931 29960 29977
subst 29932 29802 29931 29978 29927
+ 29930 1646
+ 29817 412
+ 29981 27921
= 29982 1
+ 15297 29933
+ 29817 29942
+ 29817 1
+ 27921 29986
= 29985 29987
* 142 604
+ 29989 8
+ 29989 1
+ 5 29991
= 29990 29992
all 29993
spec 34 15297 3233
spec 29994 1646 29995
spec 29988 254 29996
+ 15297 29968
+ 412 27921
+ 29817 29999
= 30000 29986
refl 29998
law 30002
subst 30001 29968 29933 29969 30003
+ 29981 1
+ 29817 9604
= 30005 30006
+ 29989 5
+ 30008 1
= 30009 29990
all 30010
spec 23 15297 3233
spec 30011 254 30012
spec 30007 1646 30013
subst 29983 29998 29984 30004 30014
subst 29983 29984 29931 29997 30015
+ 29930 432
+ 29981 29794
= 30018 30005
refl 30017
law 30020
subst 30019 432 1646 29971 30021
+ 1 29794
= 29800 30023
= 29799 1
= 29799 9604
refl 29797
law 30027
subst 30026 26510 15297 29855 30028
subst 30025 29938 29930 29944 30029
refl 29798
law 30031
subst 30024 29797 29930 30030 30032
subst 29801 30017 29980 30022 30033
subst 29801 29980 29931 30016 30034
subst 29801 29931 29802 29979 30035
subst 29801 29802 29788 29929 30036
= 29795 30023
refl 29792
law 30039
subst 30038 29315 29797 3233 30040
subst 29796 29798 29788 30037 30041
+ 16305 412
+ 1646 30043
= 1 29795
+ 30043 1646
* 142 603
+ 30047 431
+ 30048 27921
= 30049 1
+ 1646 412
+ 16305 30051
+ 30047 29942
+ 30047 1
+ 27921 30054
= 30053 30055
* 254 604
+ 30057 8
+ 30057 1
+ 5 30059
= 30058 30060
all 30061
spec 34 16305 3233
spec 30062 1646 30063
spec 30056 412 30064
+ 412 1646
+ 16305 30066
+ 431 27921
+ 30047 30068
= 30069 30054
+ 1 431
= 13105 30071
spec 15 412 3233
spec 30072 1646 30073
refl 30067
law 30075
subst 30070 30066 30051 30074 30076
+ 30048 1
+ 30047 13105
= 30078 30079
+ 30057 5
+ 30081 1
= 30082 30058
all 30083
spec 23 16305 3233
spec 30084 412 30085
spec 30080 1646 30086
subst 30050 30067 30052 30077 30087
subst 30050 30052 30044 30065 30088
+ 30043 432
+ 30048 29794
= 30091 30078
refl 30090
law 30093
subst 30092 432 1646 29971 30094
= 29793 1
+ 412 16305
spec 30072 16305 30073
= 29793 13105
spec 29853 127 29854
refl 29315
law 30101
subst 30099 5304 16305 30100 30102
subst 30096 30097 30043 30098 30103
subst 30038 29315 30043 30104 30040
subst 29796 30090 30046 30095 30105
subst 29796 30046 30044 30089 30106
subst 30045 29792 30044 30107 30040
+ 1646 16305
+ 412 30109
+ 27921 30047
+ 431 30111
= 30112 1
+ 1646 30097
+ 431 30047
+ 27921 30115
= 30116 29942
refl 30114
law 30118
subst 30117 30097 30043 30098 30119
+ 431 29942
+ 27921 13105
= 30121 30122
+ 603 8
+ 5 13120
= 30124 30125
all 30126
spec 34 412 3233
spec 30127 1646 30128
spec 30123 16305 30129
subst 30113 30114 30044 30120 30130
= 29779 13105
= 29778 1
* 431 1998
* 603 493
= 30135 1
+ 432 5304
+ 29794 27208
= 30138 1
+ 1646 5304
+ 27921 27208
= 30141 29942
refl 30140
law 30143
subst 30142 5304 16305 30100 30144
+ 1 27208
= 30138 30146
refl 30137
law 30148
subst 30147 432 1646 29971 30149
subst 30139 30140 30109 30145 30150
* 603 25
+ 29794 2426
= 30152 30153
spec 29872 5 29873
spec 30154 127 30155
subst 30136 30137 30109 30151 30156
= 29778 2426
refl 29785
law 30159
subst 30158 150 1998 27571 30160
subst 30133 30134 30109 30157 30161
refl 29786
law 30163
subst 30132 29785 30109 30162 30164
subst 29791 30110 30044 30131 30165
subst 29791 30044 29792 30108 30166
subst 29791 29792 29788 30042 30167
mp 29789 29790 30168
intro 30169
mp 29783 29784 30170
intro 30171
mp 29777 3233 30172
intro 30173
gen 30174
mp 26339 3233 30175
intro 30176
dne 30177
mp 29769 3233 30178
intro 30179
gen 30180
mp 26342 3233 30181
intro 30182
dne 30183
mp 8671 3233 30184
intro 30185
gen 30186
mp 330 3233 30187
intro 30188
dne 30189
mp 8664 3233 30190
intro 30191
gen 30192
mp 333 3233 30193
intro 30194
dne 30195
intro 30196
intro 30197
gen 30198
gen 30199
gen 30200
gen 30201
mp 356 29762 30202
intro 30203
+ 127 161
= 359 30205
imp 30206 89
all 30207
imp 30208 89
= 359 161
imp 30210 89
all 30211
imp 30212 89
= 257 14262
imp 30214 89
all 30215
imp 30216 89
imp 30217 427
imp 14296 30218
= 415 18
imp 30220 89
all 30221
imp 30222 89
= 415 17
imp 30224 89
all 30225
imp 30226 89
imp 30223 30227
imp 14337 30228
all 30229
spec 308 127 3233
spec 30230 17 30231
spec 30219 163 30232
= 163 163
spec 30211 5 3233
refl 163
law 30236
mp 30234 30235 30237
intro 30238
mp 30213 30233 30239
= 246 310
spec 30207 1 3233
= 357 1
= 1 30205
refl 310
law 30245
subst 30244 310 311 3233 30246
+ 0 357
= 1 30248
= 30248 1
+ 0 1845
spec 3 1845 3233
= 30248 2
refl 311
law 30254
subst 30253 246 1845 21118 30255
subst 30250 30251 1845 30252 30256
subst 30249 311 1845 30257 30255
subst 30243 1845 311 30258 21118
subst 30243 311 310 30247 30259
mp 30241 30242 30260
intro 30261
mp 30209 30240 30262
mp 813 3233 30263
intro 30264
gen 30265
mp 314 3233 30266
intro 30267
dne 30268
mp 250 3233 30269
intro 30270
gen 30271
mp 317 3233 30272
intro 30273
dne 30274
intro 30275
gen 30276
gen 30277
mp 325 30204 30278
intro 30279
= 246 14127
imp 30281 89
all 30282
imp 30283 89
= 359 18
imp 30285 89
all 30286
imp 30287 89
imp 30288 7918
imp 11567 30289
= 257 18
imp 30291 89
all 30292
imp 30293 89
imp 30294 14296
imp 4788 30295
all 30296
spec 303 17 3233
spec 30297 1 30298
spec 30290 5 30299
mp 299 30300 3233
subst 7918 8 13 19837 3233
mp 30284 30301 30302
intro 30303
intro 30304
gen 30305
gen 30306
gen 30307
mp 309 30280 30308
intro 30309
= 359 510
imp 30311 89
all 30312
+ 14463 1
= 30314 142
imp 30315 89
all 30316
imp 30317 89
spec 102 142 3233
subst 14337 0 17 9374 30319
intro 30320
= 128 0
imp 30322 89
all 30323
imp 30324 89
spec 290 17 3233
+ 0 142
= 14213 30327
imp 30328 89
all 30329
imp 30330 89
+ 0 5
= 20336 30332
imp 30333 89
all 30334
imp 30335 89
= 143 0
imp 30337 89
all 30338
imp 30339 89
imp 30336 30340
+ 1401 1
= 30342 18
imp 30343 89
all 30344
imp 30345 89
imp 30346 14560
all 30347
spec 181 17 3233
spec 30348 0 30349
spec 30341 127 30350
= 30314 30327
imp 30352 89
all 30353
imp 30354 89
= 14213 14463
imp 30356 89
all 30357
imp 30358 89
= 14227 28941
imp 30360 89
all 30361
imp 30362 89
+ 28941 1
= 30364 5
imp 30365 89
all 30366
imp 30367 89
imp 30368 14239
imp 30363 30369
+ 0 127
spec 14254 510 14255
spec 30370 30371 30372
= 495 510
= 14212 1
imp 30375 14239
spec 125 495 3233
spec 30376 510 30377
= 1 14463
refl 510
law 30380
subst 30379 510 495 29218 30381
mp 30374 30378 30382
mp 30359 30373 30383
= 143 30327
imp 30385 89
all 30386
imp 30387 89
= 30364 254
imp 30389 89
all 30390
imp 30391 89
imp 14261 30368
imp 30392 30393
+ 412 254
+ 30395 1
= 30396 17
imp 30397 89
all 30398
imp 30399 89
= 30396 5
imp 30401 89
all 30402
imp 30403 89
imp 123 30404
imp 30400 30405
all 30406
spec 140 510 3233
spec 30407 127 30408
spec 30394 30371 30409
mp 30318 30410 3233
= 127 30371
spec 19165 30371 19166
= 1 30327
spec 3 127 3233
refl 30371
law 30416
subst 30414 30371 127 30415 30417
mp 30412 30413 30418
mp 30388 30411 30419
mp 30355 30384 30420
mp 30331 30351 30421
mp 30325 30326 30422
mp 726 30321 30423
intro 30424
= 8061 142
imp 30426 89
all 30427
imp 30428 89
= 30314 255
imp 30430 89
all 30431
imp 30432 89
= 30364 9609
imp 30434 89
all 30435
imp 30436 89
= 9610 5
imp 30438 89
all 30439
imp 30440 89
imp 30441 30368
imp 30437 30442
spec 30407 359 30408
spec 30443 127 30444
= 510 359
= 14463 1
imp 30447 30368
spec 125 510 3233
spec 30448 359 30449
= 1 255
refl 359
law 30452
subst 30451 359 510 3233 30453
mp 30446 30450 30454
mp 30433 30445 30455
= 9500 142
imp 30457 89
all 30458
imp 30459 89
= 8061 6957
imp 30461 89
all 30462
imp 30463 89
= 9610 3524
imp 30465 89
all 30466
imp 30467 89
+ 3524 1
= 30469 5
imp 30470 89
all 30471
imp 30472 89
imp 30473 30441
imp 30468 30474
+ 5304 1
= 30476 17
imp 30477 89
all 30478
imp 30479 89
= 30476 5
imp 30481 89
all 30482
imp 30483 89
imp 123 30484
imp 30480 30485
all 30486
spec 140 359 3233
spec 30487 357 30488
spec 30475 127 30489
= 9604 412
imp 30491 89
all 30492
imp 30493 89
= 9610 413
imp 30495 89
all 30496
imp 30497 89
imp 123 30498
imp 30494 30499
= 13105 431
imp 30501 89
all 30502
imp 30503 89
+ 26510 1
= 30505 432
imp 30506 89
all 30507
imp 30508 89
imp 123 30509
imp 30504 30510
all 30511
= 13120 127
imp 30513 89
all 30514
imp 30515 89
+ 29794 1
= 30517 163
imp 30518 89
all 30519
imp 30520 89
imp 123 30521
imp 30516 30522
all 30523
all 30524
spec 172 142 3233
spec 30525 142 30526
spec 30512 1 30527
spec 30500 5 30528
spec 107 142 3233
mp 9596 30529 30530
mp 219 30531 25976
mp 30464 30490 30532
= 357 127
= 6957 1
imp 30535 30473
spec 125 357 3233
spec 30536 127 30537
mp 30534 30538 3233
mp 30460 30533 30539
mp 30429 30456 30540
mp 30318 30425 30541
mp 461 3233 30542
intro 30543
spec 2450 1 3233
= 258 14463
= 20114 10413
= 413 142
imp 30547 30548
+ 1 26510
= 30550 13
= 26510 5
imp 30551 30552
all 30553
spec 46 257 3233
spec 30554 127 30555
spec 30549 142 30556
= 414 1
+ 6957 257
+ 3524 413
= 30560 1
* 254 25
* 412 150
= 30563 1
= 30563 415
refl 30562
law 30566
subst 30565 25 5 3233 30567
subst 30564 255 14463 3233 30568
= 1 30563
* 412 128
+ 3524 415
= 30571 30572
spec 27565 17 27566
spec 30573 1 30574
subst 30570 30562 30559 30575 30567
subst 30561 30562 14463 30569 30576
= 414 20114
= 1 3524
refl 6957
law 30580
subst 30579 6957 142 3233 30581
refl 258
law 30583
subst 30578 142 6957 30582 30584
subst 30558 30559 14463 30577 30585
mp 30546 30557 30586
mp 458 30545 30587
intro 30588
mp 2452 3233 30589
intro 30590
gen 30591
mp 122 3233 30592
intro 30593
dne 30594
mp 461 3233 30595
intro 30596
mp 215 30544 30597
intro 30598
dne 30599
mp 461 3233 30600
intro 30601
gen 30602
mp 30313 3233 30603
intro 30604
dne 30605
mp 11567 3233 30606
intro 30607
gen 30608
mp 249 3233 30609
intro 30610
dne 30611
intro 30612
intro 30613
gen 30614
gen 30615
gen 30616
mp 304 30310 30617
intro 30618
spec 228 0 8855
mp 289 30620 3233
mp 112 30621 8876
intro 30622
gen 30623
mp 291 30619 30624
intro 30625
imp 322 89
+ 253 357
= 30628 369
imp 30629 89
all 30630
imp 30631 89
imp 30632 89
all 30633
imp 30634 89
imp 30635 89
all 30636
imp 30637 89
imp 30638 89
imp 322 2024
= 272 51
imp 30638 30641
= 272 272
imp 30639 30643
imp 30644 89
imp 30642 30645
imp 30646 89
imp 30627 30647
imp 30648 89
imp 30640 30649
imp 30650 89
spec 282 272 3233
mp 322 3233 3233
intro 30653
dne 30654
intro 30655
mp 30640 3233 30656
mp 30638 3233 3233
intro 30658
dne 30659
intro 30660
mp 30642 3233 30661
intro 5071
mp 30644 30662 30663
intro 30664
intro 30665
mp 30648 30657 30666
intro 30667
mp 30651 30652 30668
intro 30669
mp 284 3233 30670
intro 30671
= 51 0
imp 322 30673
= 51 51
imp 30638 30675
= 51 272
imp 30639 30677
imp 30678 89
imp 30676 30679
imp 30680 89
imp 30627 30681
imp 30682 89
imp 30674 30683
imp 30684 89
spec 282 51 3233
mp 30674 3233 30656
intro 9395
mp 30676 3233 30688
mp 30678 30689 30661
intro 30690
intro 30691
mp 30682 30687 30692
intro 30693
mp 30685 30686 30694
intro 30695
mp 284 3233 30696
intro 30697
mp 30639 30672 30698
intro 30699
dne 30700
mp 284 3233 30701
intro 30702
imp 322 7947
imp 30638 5097
imp 30639 5045
imp 30706 89
imp 30705 30707
imp 30708 89
imp 30627 30709
imp 30710 89
imp 30704 30711
imp 30712 89
spec 282 0 3233
mp 30704 3233 7998
mp 30710 30715 30656
intro 30716
mp 30713 30714 30717
intro 30718
mp 284 3233 30719
intro 30720
mp 30627 30703 30721
intro 30722
dne 30723
gen 30724
gen 30725
mp 286 30626 30726
intro 30727
= 236 235
= 235 24519
imp 30730 24854
imp 9477 30731
= 24519 236
imp 30733 923
imp 14203 30734
all 30735
spec 241 5 3233
spec 30736 17 30737
spec 30732 1 30738
mp 1001 30739 9518
* 127 6
= 1 30741
refl 235
law 30743
subst 30742 235 236 3233 30744
mp 30729 30740 30745
subst 750 5 17 30746 5221
mp 37 3233 30747
intro 30748
= 24519 235
imp 30750 8037
imp 147 30751
* 142 208
= 30753 236
imp 30754 8113
imp 14560 30755
all 30756
spec 241 17 3233
spec 30757 5 30758
spec 30752 1 30759
mp 132 30760 3233
mp 237 30761 3233
mp 37 3233 30762
intro 30763
mp 9513 30749 30764
intro 30765
dne 30766
intro 30767
gen 30768
gen 30769
gen 30770
mp 245 30728 30771
intro 30772
= 10793 0
= 142 143
= 1 10421
refl 8716
law 30777
subst 30776 8716 127 8718 30778
subst 30775 0 1 5092 30779
subst 8066 128 17 3233 30780
intro 30781
= 27047 0
= 20287 0
imp 30784 206
spec 233 64 3233
spec 30785 1 30786
+ 9351 5
= 30788 1
= 1 23609
mulS 1 5
law 30791
refl 10793
law 30793
subst 30790 10793 27047 30792 30794
subst 30789 10793 0 3233 30795
mp 30783 30787 30796
mp 206 30782 30797
intro 30798
+ 30741 10793
+ 30741 0
= 30800 30801
+ 1 23609
= 30803 8007
= 23609 0
imp 30804 30805
+ 1 23614
= 30807 13
= 23614 5
imp 30808 30809
all 30810
spec 46 10793 3233
spec 30811 0 30812
spec 30806 30741 30813
* 142 183
+ 30815 23609
= 30816 1
* 128 6
* 14262 183
= 30819 1
* 17 6
* 127 183
= 30822 1
+ 30815 0
= 1 30824
add0 30741
law 30826
refl 30801
law 30828
subst 30825 30801 30741 30827 30829
= 1 30815
refl 30741
law 30832
subst 30831 30741 30821 3233 30833
subst 30823 30741 30801 30830 30834
* 1 183
= 30819 30836
refl 30818
law 30838
subst 30837 128 17 3233 30839
subst 30820 30821 30801 30835 30840
+ 10233 127
+ 64 30842
+ 1 30843
= 1 30819
* 13285 6848
* 14058 2114
= 30847 1
+ 1 64
+ 30849 30842
+ 22353 1
+ 5 20287
= 30851 30852
spec 22 64 19591
spec 30853 30842 30854
* 1 6848
* 127 6848
+ 30856 30857
* 5 2114
* 142 2114
+ 30859 30860
= 30861 1
+ 30849 30857
+ 22353 30860
= 30864 30851
= 30860 1
+ 127 10233
spec 10414 10233 10415
+ 20455 163
+ 24092 161
= 30870 1
+ 127 163
+ 142 161
= 30873 143
refl 30872
law 30875
subst 30874 163 10233 10247 30876
= 30870 10397
spec 53 127 3233
refl 30869
law 30880
subst 30878 20455 127 30879 30881
subst 30871 30872 30867 30877 30882
* 142 677
+ 24092 359
= 30884 30885
spec 22428 51 22429
spec 30886 5 30887
subst 30866 30869 30867 30883 30888
subst 30866 30867 30842 30868 30889
refl 30863
law 30891
subst 30865 30857 30842 30890 30892
+ 1 30860
= 30861 30894
= 30859 1
+ 52 64
+ 10743 9351
+ 1 9351
= 30898 30899
refl 30897
law 30901
subst 30900 52 1 10747 30902
spec 10753 5 10755
subst 30896 30897 30849 30903 30904
refl 30858
law 30906
subst 30895 30856 30849 30905 30907
subst 30862 30863 30850 30893 30908
* 14058 1
+ 59 359
= 30910 30911
spec 79 127 19712
spec 30912 6848 30913
subst 30848 30858 30850 30909 30914
subst 30848 30850 30844 30855 30915
* 13285 6
* 14058 183
= 30918 30910
refl 30917
law 30920
subst 30919 6 6848 22125 30921
spec 10414 1 10415
subst 30837 128 13285 30923 30839
subst 30820 30917 30846 30922 30924
subst 30820 30846 30844 30916 30925
subst 30845 30818 30844 30926 30839
+ 30842 30849
+ 570 142
+ 30929 22353
= 30930 1
+ 64 127
+ 1 30932
+ 10233 30933
+ 9351 142
+ 5 30935
+ 570 30936
= 30937 1
+ 10233 30932
+ 1 30939
+ 570 30935
+ 5 30941
= 30942 8
+ 570 20287
+ 9351 10238
= 30944 30945
spec 22534 64 22535
spec 30946 127 30947
refl 30940
law 30949
subst 30943 30939 30843 30948 30950
spec 22534 1 22535
spec 21565 30932 30952
subst 30938 30940 30844 30951 30953
+ 127 30849
+ 10233 30955
+ 142 22353
+ 570 30957
= 30958 10238
= 30957 1
+ 127 64
+ 1 30961
+ 142 9351
+ 5 30963
= 30964 8
spec 10414 64 10415
refl 30962
law 30967
subst 30965 30961 30932 30966 30968
spec 20045 64 20046
subst 30960 30962 30933 30969 30970
refl 30956
law 30972
subst 30959 30955 30933 30971 30973
+ 30929 1
+ 570 143
= 30975 30976
+ 1685 5
+ 30978 1
= 30979 22530
all 30980
spec 23 10233 3233
spec 30981 127 30982
spec 30977 30849 30983
subst 30931 30956 30934 30974 30984
subst 30931 30934 30844 30954 30985
+ 30842 10793
+ 30929 23609
= 30988 30975
= 23609 1
= 23609 59
subst 30991 6 6848 22125 30794
subst 30990 30856 30849 30905 30992
refl 30987
law 30994
subst 30989 10793 30849 30993 30995
= 30816 30803
= 30815 1
= 30815 359
subst 30999 6 6848 22125 30833
subst 30998 30857 30842 30890 31000
refl 30800
law 31002
subst 30997 30741 30842 31001 31003
subst 30817 30987 30928 30996 31004
subst 30817 30928 30844 30986 31005
subst 30817 30844 30818 30927 31006
subst 30817 30818 30801 30841 31007
mp 30802 30814 31008
mp 30774 30799 31009
mp 8037 3233 31010
intro 31011
gen 31012
mp 131 3233 31013
intro 31014
dne 31015
intro 31016
intro 31017
gen 31018
gen 31019
gen 31020
mp 242 30773 31021
intro 31022
+ 5 208
= 31024 0
= 208 0
imp 31025 31026
imp 232 31027
all 31028
= 8007 0
imp 31030 7947
ind 232
mp 31031 31032 7998
= 9 0
nz 8
law 31035
s 18
= 31037 1
+ 17 6
= 1 31039
addS 5 1
law 31041
refl 31024
law 31043
subst 31040 31024 9 31042 31044
subst 31038 31024 0 3233 31045
mp 31034 31036 31046
intro 31047
dne 31048
intro 31049
intro 31050
gen 31051
mp 31029 31033 31052
gen 31053
mp 234 31023 31054
intro 31055
spec 9289 1 9290
spec 10053 5 31057
spec 16905 1 16906
mp 123 31059 3233
mp 202 31060 3233
mp 201 31058 31061
mp 219 31062 3233
mp 9969 9970 31063
intro 31064
dne 31065
intro 31066
intro 31067
gen 31068
gen 31069
mp 230 31056 31070
intro 31071
mp 207 27103 3233
spec 2614 1 3233
+ 882 5
= 31075 1
= 1 148
refl 150
law 31078
subst 31077 150 17 3233 31079
subst 727 17 150 31080 6767
= 31075 143
+ 51 13285
+ 127 208
+ 142 6
= 1 31085
= 31085 1
+ 127 677
+ 142 6848
= 31089 1
+ 51 128
+ 51 14262
= 31092 677
refl 31091
law 31094
subst 31093 128 13285 30923 31095
+ 142 677
+ 51 143
= 31097 31098
spec 20035 51 20036
spec 31099 1 31100
subst 31090 31091 31083 31096 31101
= 31085 143
refl 31084
law 31104
subst 31103 208 677 10093 31105
subst 31087 31088 31083 31102 31106
subst 31086 31084 31083 31107 31105
+ 10383 1
+ 10385 5
= 31110 1
+ 10385 1
= 31112 31098
spec 6852 127 6853
spec 31113 1 31114
subst 31111 31091 31083 31096 31115
= 31075 13
refl 904
law 31118
subst 31117 689 10383 10433 31119
subst 31076 31109 31083 31116 31120
subst 31076 31083 31084 31108 31121
subst 31082 208 5 14643 31122
subst 31076 150 17 31081 31123
mp 7447 31074 31124
intro 31125
mp 2616 3233 31126
intro 31127
gen 31128
mp 211 31073 31129
intro 31130
dne 31131
mp 7450 3233 31132
intro 31133
= 127 128
subst 31135 0 1 5092 14382
subst 13581 25 5 3233 31136
mp 37 3233 31137
intro 31138
dne 31139
mp 7450 3233 31140
intro 31141
mp 207 31134 31142
intro 31143
dne 31144
mp 7450 3233 31145
intro 31146
gen 31147
mp 122 3233 31148
intro 31149
dne 31150
intro 31151
intro 31152
gen 31153
gen 31154
mp 226 31072 31155
intro 31156
= 8 183
imp 31158 89
all 31159
imp 31160 89
imp 2542 31161
all 31162
imp 221 31163
all 31164
imp 112 89
imp 31166 289
all 31167
ind 221
mp 112 3233 8876
intro 31170
dne 31171
intro 31172
gen 31173
mp 31168 31169 31174
spec 190 1 3233
spec 189 17 31176
spec 9515 1 3233
imp 1526 25462
spec 190 17 3233
spec 31179 1 31180
mp 136 31181 3233
subst 7574 208 5 14643 31182
mp 7450 3233 31183
intro 31184
mp 1260 31178 31185
mp 1256 31177 31186
subst 23597 208 5 14643 31187
mp 24748 3233 31188
intro 31189
gen 31190
mp 211 31073 31191
intro 31192
dne 31193
mp 31161 3233 31194
intro 31195
spec 112 6 3233
subst 10653 0 1 5092 31197
mp 31161 3233 31198
intro 31199
mp 207 31196 31200
intro 31201
dne 31202
intro 31203
gen 31204
intro 31205
gen 31206
mp 31165 31175 31207
mp 222 31157 31208
intro 31209
imp 31026 89
= 6 208
imp 31212 89
all 31213
imp 31214 89
imp 31211 31215
imp 213 31216
all 31217
imp 7947 89
= 0 208
imp 31220 89
all 31221
imp 31222 89
imp 31219 31223
ind 213
mp 7947 3233 7997
intro 31226
dne 31227
intro 31228
mp 31224 31225 31229
= 208 208
spec 31213 1 3233
refl 208
law 31233
mp 31231 31232 31234
intro 31235
intro 31236
intro 31237
gen 31238
mp 31218 31230 31239
mp 214 31210 31240
intro 31241
mp 201 31058 3233
spec 125 1 3233
spec 124 5 31244
mp 1159 31245 5222
mp 219 31243 31246
mp 9969 9970 31247
intro 31248
intro 31249
gen 31250
gen 31251
mp 205 31242 31252
intro 31253
nz 1
law 31255
= 31024 10072
+ 1 6
= 31258 8007
= 6 0
imp 31259 31260
+ 1 183
= 31262 13
= 183 5
imp 31263 31264
all 31265
spec 46 208 3233
spec 31266 0 31267
spec 31261 5 31268
= 31039 1
subst 22096 5 10072 14477 3233
+ 17 6848
= 31272 1
+ 17 677
= 31274 22105
spec 19879 51 19880
spec 31275 1 31276
subst 31273 6850 22093 22103 31277
= 31039 25
subst 31279 208 677 10093 31044
subst 31270 21064 22093 31278 31280
subst 31270 22093 7 22130 31281
subst 31270 7 10072 31271 31282
mp 31257 31269 31283
mp 31026 31256 31284
mp 89 3233 31285
intro 31286
gen 31287
mp 194 3233 31288
intro 31289
dne 31290
intro 31291
gen 31292
mp 197 31254 31293
intro 31294
spec 9282 1 3233
+ 689 5
= 31297 208
subst 750 5 25 14356 5221
= 31297 1
+ 51 42
s 25
s 150
= 1 31303
= 31303 1
+ 42 51
+ 1998 51
= 31307 1
+ 1 2114
spec 21065 17 21067
+ 1 13284
+ 5 10412
= 31312 8
refl 31311
law 31314
subst 31313 13284 2114 13288 31315
= 14147 19877
spec 22 17 19591
spec 31317 51 31318
subst 31308 31311 31309 31316 31319
subst 31308 31309 31301 31310 31320
s 42
= 1 31307
+ 42 0
s 31324
+ 1998 0
s 31326
= 31327 208
add0 42
law 31329
refl 31325
law 31331
subst 31328 31324 42 31330 31332
addS 42 0
law 31334
subst 31308 31325 31322 31333 31335
refl 31306
law 31337
subst 31323 31306 31322 31336 31338
= 31303 208
refl 31302
law 31341
subst 31340 25 42 14088 31342
subst 31305 31322 31306 31339 31343
subst 31305 31306 31301 31321 31344
subst 31304 31302 31301 31345 31342
+ 10383 5
= 31347 1
+ 51 150
= 31349 677
refl 22105
law 31351
subst 31350 25 42 14088 31352
= 31109 31091
spec 6852 17 6853
spec 31354 1 31355
subst 31348 22105 31301 31353 31356
= 31297 13
refl 184
law 31359
subst 31358 183 2114 13302 31360
subst 31300 22104 31301 31357 31361
subst 31300 31301 31302 31346 31362
subst 31298 25 5 31299 31363
mp 185 31296 31364
intro 31365
mp 9284 3233 31366
intro 31367
gen 31368
mp 122 3233 31369
intro 31370
dne 31371
intro 31372
gen 31373
gen 31374
mp 191 31295 31375
intro 31376
spec 145 1 3233
+ 128 5
= 31379 18
= 20336 128
= 14262 127
imp 31381 31382
= 14270 8
= 14269 5
imp 31384 31385
all 31386
spec 40 128 3233
spec 31387 17 31388
spec 31383 5 31389
+ 14262 17
= 31391 1
+ 1 1998
+ 148 5
= 1 31394
= 31394 1
+ 493 5
= 31397 1
+ 5 13285
spec 32 127 19895
+ 17 14262
= 31401 25
refl 19877
law 31403
subst 31402 128 13285 30923 31404
+ 17 143
= 14156 31406
spec 19549 127 19550
spec 31407 1 31408
subst 31398 19877 31399 31405 31409
subst 31398 31399 31393 31400 31410
= 31394 13
refl 174
law 31413
subst 31412 150 1998 27571 31414
subst 31396 14147 31393 31411 31415
subst 31395 174 31393 31416 31414
+ 13285 5
+ 14058 17
= 31419 1
+ 1 150
+ 5 148
= 31422 8
refl 31421
law 31424
subst 31423 150 1998 27571 31425
+ 14058 1
= 31427 20044
spec 22 127 19591
spec 31428 5 31429
subst 31420 31421 31393 31426 31430
= 31391 42
refl 31379
law 31433
subst 31432 128 13285 30923 31434
subst 31392 31418 31393 31431 31435
subst 31392 31393 174 31417 31436
subst 31392 174 18 3233 31437
mp 31380 31390 31438
mp 129 31378 31439
intro 31440
mp 147 3233 31441
intro 31442
gen 31443
mp 177 3233 31444
intro 31445
dne 31446
intro 31447
gen 31448
gen 31449
gen 31450
mp 182 31377 31451
intro 31452
= 10325 161
imp 31454 89
all 31455
imp 31456 89
= 10337 586
imp 31458 89
all 31459
imp 31460 89
+ 10233 359
+ 586 31462
= 31463 161
spec 31459 31462 3233
+ 570 64
+ 10184 31466
= 31467 1845
= 1 14278
refl 1401
law 31470
subst 31469 1401 142 3233 31471
subst 7528 142 1401 31472 18764
* 14278 5
+ 570 31474
+ 10184 31475
* 14278 1
= 31476 31477
= 1 14262
refl 128
law 31480
subst 31479 128 17 3233 31481
subst 727 17 128 31482 6767
= 31476 1
+ 10233 1685
+ 15042 31485
+ 64 31486
* 1401 128
* 14278 14262
= 1 31489
= 31489 1
* 14065 13285
+ 17 412
* 31493 14058
= 31494 1
+ 64 10233
+ 15042 1685
+ 31496 31497
+ 9351 570
+ 1725 16352
+ 31499 31500
= 31501 1
+ 10233 31497
+ 64 31503
+ 570 31500
+ 9351 31505
= 31506 20287
+ 570 19520
+ 1725 10238
= 31508 31509
spec 22534 15042 22535
spec 31510 1685 31511
refl 31504
law 31513
subst 31507 31503 31486 31512 31514
+ 31499 1
= 31516 30945
spec 20402 10233 20403
spec 31517 31497 31518
subst 31502 31504 31487 31515 31519
* 5 13285
* 254 13285
+ 31521 31522
* 17 14058
* 412 14058
+ 31524 31525
= 31526 1
+ 31496 31522
+ 31499 31525
= 31529 31516
= 31525 1
+ 257 586
+ 413 10184
= 31533 1
+ 15042 586
+ 1725 10184
= 31536 19520
refl 31535
law 31538
subst 31537 586 1685 27487 31539
= 31533 27553
refl 31532
law 31542
subst 31541 257 15042 20110 31543
subst 31534 31535 31497 31540 31544
* 412 8
+ 413 415
= 31546 31547
spec 27565 1 27566
spec 31548 127 31549
subst 31531 31532 31497 31545 31550
refl 31528
law 31552
subst 31530 31522 31497 31551 31553
+ 1 31525
= 31526 31555
= 31524 1
+ 59 10233
+ 69 570
= 31559 10239
refl 31558
law 31561
subst 31560 59 64 9357 31562
spec 19656 1 19657
spec 72 127 31564
subst 31557 31558 31496 31563 31565
refl 31523
law 31567
subst 31556 31521 31496 31566 31568
subst 31527 31528 31498 31554 31569
* 31493 1
+ 70 415
= 31571 31572
* 150 1
+ 246 59
= 31574 31575
all 31576
spec 80 5 3233
spec 31577 254 31578
spec 31573 13285 31579
subst 31495 31523 31498 31570 31580
subst 31495 31498 31487 31520 31581
* 14065 128
* 31493 14262
= 31584 31571
refl 31583
law 31586
subst 31585 128 13285 30923 31587
* 1 14262
= 31489 31589
spec 19743 5 19744
refl 31488
law 31592
subst 31590 1401 14065 31591 31593
subst 31491 31583 31492 31588 31594
subst 31491 31492 31487 31582 31595
subst 31490 31488 31487 31596 31593
+ 15042 10233
+ 64 31598
+ 1685 31599
+ 1725 570
+ 9351 31601
+ 16352 31602
= 31603 1
+ 1685 31598
+ 64 31605
+ 16352 31601
+ 9351 31607
= 31608 20287
= 31607 1
+ 1685 10233
+ 15042 31611
+ 16352 570
+ 1725 31613
= 31614 19520
spec 27379 10233 27380
refl 31612
law 31617
subst 31615 31611 31485 31616 31618
+ 16352 19520
+ 1725 27363
= 31620 31621
spec 27370 15042 27371
spec 31622 10233 31623
subst 31610 31612 31486 31619 31624
refl 31606
law 31626
subst 31609 31605 31486 31625 31627
+ 16352 20287
+ 9351 27363
= 31629 31630
spec 27370 64 27371
spec 31631 31598 31632
subst 31604 31606 31487 31628 31633
* 1401 1
+ 10233 31635
+ 1685 31636
+ 16352 31475
= 31638 27363
= 31475 1
+ 64 15042
+ 10233 31641
+ 9351 1725
+ 570 31643
= 31644 1
+ 10233 15042
+ 64 31646
+ 570 1725
+ 9351 31648
= 31649 20287
spec 10240 15042 10241
refl 31647
law 31652
subst 31650 31646 31598 31651 31653
spec 30946 15042 30947
subst 31645 31647 31599 31654 31655
= 31475 10238
= 31474 1
* 14065 1
* 31493 5
= 31660 1
+ 59 257
+ 69 413
= 31663 1
+ 64 257
+ 9351 413
= 31666 20287
refl 31665
law 31668
subst 31667 257 15042 20110 31669
= 31663 20114
refl 31662
law 31672
subst 31671 59 64 9357 31673
subst 31664 31665 31641 31670 31674
spec 31573 1 31579
subst 31661 31662 31641 31675 31676
= 31474 64
refl 31635
law 31679
subst 31678 1401 14065 31591 31680
subst 31658 31659 31641 31677 31681
refl 31636
law 31683
subst 31657 31635 31641 31682 31684
subst 31640 31642 31599 31656 31685
refl 31637
law 31687
subst 31639 31636 31599 31686 31688
+ 1 31475
= 31476 31690
+ 586 31636
refl 31692
law 31693
subst 31691 586 1685 27487 31694
subst 31484 31637 31600 31689 31695
subst 31484 31600 31487 31634 31696
subst 31484 31487 31488 31597 31697
subst 31478 128 17 31483 31698
subst 31468 1401 142 31473 31699
mp 31464 31465 31700
intro 31701
mp 31461 3233 31702
intro 31703
gen 31704
mp 131 3233 31705
intro 31706
dne 31707
mp 31457 3233 31708
intro 31709
gen 31710
mp 146 3233 31711
intro 31712
dne 31713
intro 31714
intro 31715
gen 31716
gen 31717
gen 31718
gen 31719
mp 173 31453 31720
intro 31721
+ 538 1
= 31723 148
imp 31724 89
all 31725
imp 31726 89
+ 27621 1
= 31728 538
imp 31729 89
all 31730
imp 31731 89
+ 538 8
= 31733 148
spec 31730 8 3233
+ 27621 18
= 31736 13285
= 31736 14279
= 31736 1
+ 5 29067
+ 1 31740
+ 1401 128
+ 14278 14262
= 1 31743
= 31743 1
+ 14065 13285
+ 31493 14058
= 31747 1
+ 1 29067
+ 5 31749
spec 32 29067 19895
+ 254 13285
+ 5 31752
+ 412 14058
+ 17 31754
= 31755 25
= 31754 1
+ 1 538
+ 5 27621
= 31759 8
spec 19743 127 19744
refl 31758
law 31762
subst 31760 538 29067 31761 31763
+ 431 8
+ 5 13105
= 31765 31766
all 31767
spec 34 254 3233
spec 31768 1 31769
spec 29836 127 31770
subst 31757 31758 31749 31764 31771
refl 31753
law 31773
subst 31756 31752 31749 31772 31774
+ 31493 1
+ 17 9604
= 31776 31777
spec 19549 254 19550
spec 31778 13285 31779
subst 31748 31753 31750 31775 31780
subst 31748 31750 31741 31751 31781
+ 14065 128
+ 31493 14262
= 31784 31776
refl 31783
law 31786
subst 31785 128 13285 30923 31787
+ 1 14262
= 31743 31789
refl 31742
law 31791
subst 31790 1401 14065 31591 31792
subst 31745 31783 31746 31788 31793
subst 31745 31746 31741 31782 31794
subst 31744 31742 31741 31795 31792
+ 29067 13
+ 29077 14127
= 31798 1
+ 1 14065
+ 127 31800
+ 5 31493
+ 142 31802
= 31803 1
+ 127 14065
+ 1 31805
+ 142 31493
+ 5 31807
= 31808 8
+ 142 25
= 31810 31406
spec 20035 5 20036
spec 31811 254 31812
refl 31806
law 31814
subst 31809 31805 31740 31813 31815
spec 20045 14065 20046
subst 31804 31806 31741 31816 31817
+ 254 13
+ 127 31819
+ 412 14127
+ 142 31821
= 31822 143
= 31821 1
+ 1 1401
+ 5 14278
= 31826 8
refl 31825
law 31828
subst 31827 1401 14065 31591 31829
spec 29836 5 31770
subst 31824 31825 31800 31830 31831
refl 31820
law 31833
subst 31823 31819 31800 31832 31834
+ 29077 1
+ 142 9604
= 31836 31837
= 30342 20032
all 31839
spec 23 127 3233
spec 31840 254 31841
spec 31838 13 31842
subst 31799 31820 31801 31835 31843
subst 31799 31801 31741 31818 31844
+ 29067 8
+ 29077 18
= 31847 31836
refl 31846
law 31849
subst 31848 8 13 19837 31850
+ 1 18
= 31736 31852
refl 31733
law 31854
subst 31853 538 29067 31761 31855
subst 31739 31846 31797 31851 31856
subst 31739 31797 31741 31845 31857
subst 31739 31741 31742 31796 31858
subst 31738 128 17 31483 31859
subst 31737 1401 142 31473 31860
mp 31734 31735 31861
intro 31862
mp 31732 3233 31863
intro 31864
gen 31865
mp 131 3233 31866
intro 31867
dne 31868
mp 31727 3233 31869
intro 31870
gen 31871
mp 146 3233 31872
intro 31873
dne 31874
intro 31875
intro 31876
gen 31877
gen 31878
gen 31879
gen 31880
mp 160 31722 31881
intro 31882
= 20043 17
spec 9497 8 3233
+ 254 18
= 31886 1
= 31886 13
= 1 14269
subst 31889 14262 127 3233 17579
subst 2097 127 14262 31890 15295
+ 1 14058
+ 14269 5
= 1 31893
= 31893 1
+ 14168 5
= 31896 1
+ 5 10413
spec 32 142 19895
+ 17 1401
= 31900 25
spec 19804 1 19805
refl 20044
law 31903
subst 31901 143 10413 31902 31904
+ 17 9495
= 14169 31906
spec 19549 142 19550
spec 31907 1 31908
subst 31897 20044 31898 31905 31909
subst 31897 31898 31892 31899 31910
= 31893 13
spec 19804 5 19805
refl 20336
law 31914
subst 31912 14262 14058 31913 31915
subst 31895 31427 31892 31911 31916
subst 31894 20336 31892 31917 31915
+ 142 13
+ 254 14127
= 31920 1
+ 5 14269
= 31922 8
refl 31789
law 31924
subst 31923 14262 14058 31913 31925
spec 29837 1 29838
spec 20034 5 31927
subst 31921 31789 31892 31926 31928
= 31886 9495
refl 20043
law 31931
subst 31930 8 13 19837 31932
subst 31887 31919 31892 31929 31933
subst 31887 31892 20336 31918 31934
subst 31888 14262 127 31891 31935
subst 31887 128 17 31483 31936
mp 31884 31885 31937
intro 31938
mp 9499 3233 31939
intro 31940
gen 31941
mp 131 3233 31942
intro 31943
dne 31944
mp 14203 3233 31945
intro 31946
gen 31947
mp 131 3233 31948
intro 31949
dne 31950
intro 31951
intro 31952
gen 31953
gen 31954
gen 31955
mp 141 31883 31956
intro 31957
= 10072 1
spec 121 0 3233
= 8705 1
subst 31961 5 1 3233 14474
mp 31959 31960 31962
intro 31963
intro 31964
gen 31965
gen 31966
mp 126 31958 31967
intro 31968
= 9003 208
spec 115 51 3233
= 1 6
subst 31972 208 677 10093 31234
subst 10070 677 208 31973 10067
mp 31970 31971 31974
intro 31975
gen 31976
mp 118 31969 31977
intro 31978
spec 110 1 3233
mp 3 31980 25302
intro 31981
gen 31982
mp 113 31979 31983
intro 31984
= 8007 1
spec 105 0 3233
mp 31986 31987 10076
intro 31988
gen 31989
mp 108 31985 31990
intro 31991
= 6841 0
spec 100 0 3233
mul0 1
law 31995
mp 31993 31994 31996
intro 31997
gen 31998
mp 103 31992 31999
intro 32000
spec 95 1 3233
mp 56 32002 8798
intro 32003
gen 32004
mp 98 32001 32005
intro 32006
spec 90 51 3233
mp 53 32008 10747
intro 32009
gen 32010
mp 93 32007 32011
intro 32012
* 69 208
* 17 236
= 32014 32015
imp 84 32016
all 32017
* 59 0
* 5 6841
= 32019 32020
ind 84
* 69 0
= 32023 1
= 6989 70
= 1 8001
refl 6841
law 32027
subst 32026 6841 0 31996 32028
refl 8001
law 32030
subst 32025 0 6841 32029 32031
= 1 6989
subst 32033 8001 0 8010 32031
subst 5046 8001 32020 32032 32034
mul0 59
law 32036
subst 32024 0 32020 32035 32037
mp 32021 32022 32038
* 556 6
= 32040 1
+ 82 69
* 556 5
+ 32043 556
= 32044 1
+ 83 69
+ 22749 556
= 32047 1
+ 59 5
* 17 32049
+ 69 17
* 127 32051
= 32052 246
= 1 30821
mulS 5 1
law 32055
refl 236
law 32057
subst 32054 236 32049 32056 32058
refl 32050
law 32060
subst 32053 32049 236 32059 32061
= 1 32052
* 127 712
+ 22749 246
= 32064 32065
spec 20467 59 20468
spec 32066 5 32067
subst 32063 32050 32046 32068 32061
subst 32048 32050 32015 32062 32069
= 32044 21906
refl 32042
law 32072
subst 32071 82 83 3233 32073
subst 32045 32046 32015 32070 32074
mulS 69 1
law 32076
subst 32041 32042 32015 32075 32077
intro 32078
gen 32079
mp 32018 32039 32080
gen 32081
gen 32082
mp 87 32013 32083
intro 32084
* 510 5
= 32086 1
* 1 18
* 5 510
= 32089 1
+ 9354 64
+ 10233 9351
= 32092 1
+ 70 64
+ 163 9351
= 32095 14538
spec 66 1 3233
spec 65 5 32097
refl 32094
law 32099
subst 32096 64 59 32098 32100
= 32092 30899
spec 65 17 32097
refl 32091
law 32104
subst 32102 9354 70 32103 32105
subst 32093 32094 77 32101 32106
* 5 128
+ 10233 59
= 32108 32109
spec 73 17 10754
spec 32110 5 32111
subst 32090 32091 77 32107 32112
* 510 1
* 1 510
= 32114 32115
spec 66 18 3233
spec 32116 1 32117
subst 32087 32088 77 32113 32118
gen 32119
gen 32120
gen 32121
mp 81 32085 32122
intro 32123
* 17 31024
+ 69 235
= 32125 32126
imp 72 32127
all 32128
* 5 8007
+ 59 8001
= 32130 32131
ind 72
* 17 10072
= 32134 1
= 69 1
+ 59 0
+ 69 0
= 32138 712
refl 32137
law 32140
subst 32139 0 8001 32034 32141
= 1 32138
add0 59
law 32144
subst 32143 32137 59 32145 32141
subst 32136 32137 32131 32142 32146
= 32134 70
refl 32130
law 32149
subst 32148 8007 1 10076 32150
subst 32135 59 32131 32147 32151
mp 32132 32133 32152
* 127 31039
= 32154 1
* 17 9
* 127 31037
= 32157 1
+ 68 17
* 127 18
+ 32160 127
= 32161 1
+ 71 17
+ 556 163
+ 32164 127
= 32165 1
+ 70 17
+ 69 32167
+ 163 127
+ 556 32169
= 32170 852
mulS 17 1
law 32172
subst 30742 235 32167 32173 30744
refl 32168
law 32175
subst 32171 32167 235 32174 32176
+ 32164 1
+ 556 14538
= 32178 32179
+ 25343 1
+ 643 8
= 32181 32182
all 32183
spec 23 69 3233
spec 32184 70 32185
spec 32180 17 32186
subst 32166 32168 32126 32177 32187
= 32161 13285
refl 32159
law 32190
subst 32189 68 71 3233 32191
subst 32162 32163 32126 32188 32192
mulS 17 8
law 32194
subst 32158 32159 32126 32193 32195
= 32154 246
refl 32125
law 32198
subst 32197 31024 9 31042 32199
subst 32155 32156 32126 32196 32200
intro 32201
gen 32202
mp 32129 32153 32203
gen 32204
gen 32205
mp 75 32124 32206
intro 32207
= 236 14640
imp 65 32209
all 32210
= 6841 48
ind 65
= 8001 1
subst 9903 48 0 8709 9905
subst 32214 0 48 32215 31996
mp 32212 32213 32216
= 30821 1
= 32051 1
+ 64 5
* 6 17
= 1 32221
spec 62 1 3233
spec 61 5 32223
refl 14640
law 32225
subst 32222 14640 32220 32224 32226
= 32051 42
refl 32049
law 32229
subst 32228 59 64 3233 32230
subst 32219 32220 14640 32227 32231
subst 32218 32049 14640 32232 32056
intro 32233
gen 32234
mp 32211 32217 32235
gen 32236
mp 67 32208 32237
intro 32238
* 6 208
+ 236 208
= 32240 32241
imp 61 32242
all 32243
+ 6841 0
= 14638 32245
ind 61
= 26940 1
= 1 8002
add0 6841
law 32250
refl 32245
law 32252
subst 32249 32245 6841 32251 32253
subst 5046 6841 32245 32254 32029
subst 32248 0 32245 32255 26944
mp 32246 32247 32256
* 183 6
= 32258 1
+ 22341 183
= 32260 1
+ 60 6
+ 69 5
+ 32263 183
= 32264 1
+ 60 5
s 32266
+ 32263 17
s 32268
= 32269 1
+ 32049 1
s 32271
+ 32051 5
s 32273
= 32274 1
+ 32049 208
+ 32051 6
= 32277 31258
refl 32276
law 32279
subst 32278 32049 236 32059 32280
= 1 32277
addS 32049 1
law 32283
subst 32282 32276 32272 32284 32280
subst 32275 32276 32241 32281 32285
= 32269 208
+ 32263 1
+ 712 5
= 32288 32289
+ 1371 1
+ 852 5
= 32291 32292
all 32293
spec 29 59 3233
spec 32294 1 32295
spec 32290 5 32296
refl 32267
law 32298
subst 32287 32266 32271 32297 32299
subst 32270 32272 32241 32286 32300
addS 60 5
law 32302
subst 32265 32267 32241 32301 32303
= 32260 31262
subst 32305 58 60 3233 27057
subst 32261 32262 32241 32304 32306
mulS 6 1
law 32308
subst 32259 27055 32241 32307 32309
intro 32310
gen 32311
mp 32244 32257 32312
gen 32313
mp 63 32239 32314
intro 32315
* 51 208
= 32317 208
imp 56 32318
all 32319
* 51 0
= 32321 0
ind 56
mul0 51
law 32324
mp 32322 32323 32325
* 51 6
= 32327 1
+ 55 51
+ 1168 51
= 32330 1
+ 55 0
s 32332
+ 1168 0
s 32334
= 32335 1
subst 10086 55 1 3233 10088
= 32335 208
add0 55
law 32339
refl 32333
law 32341
subst 32338 32332 55 32340 32342
subst 32336 10055 208 32337 32343
addS 55 0
law 32345
subst 32331 32333 208 32344 32346
mulS 51 1
law 32348
subst 32328 32329 208 32347 32349
intro 32350
gen 32351
mp 32320 32326 32352
mp 57 32316 32353
intro 32354
= 10743 1
+ 6841 1
+ 8001 5
= 32358 1
= 32358 13
refl 32357
law 32361
subst 32360 6841 0 31996 32362
subst 32359 2 1 25302 32363
mulS 1 0
law 32365
subst 32356 32357 1 32364 32366
gen 32367
mp 54 32355 32368
intro 32369
* 0 208
= 32371 0
imp 49 32372
all 32373
= 2528 0
ind 49
mp 32375 32376 10896
* 0 6
= 32378 1
+ 48 0
+ 2786 0
= 32381 1
add0 48
law 32383
subst 32382 48 0 3233 32384
mulS 0 1
law 32386
subst 32379 32380 0 32385 32387
intro 32388
gen 32389
mp 32374 32377 32390
mp 50 32370 32391
intro 32392
= 128 25
imp 32394 8037
= 143 8
imp 32396 8113
all 32397
spec 40 17 3233
spec 32398 5 32399
spec 32395 1 32400
= 1998 1
spec 14 5 10066
subst 32402 13 8 32403 3233
subst 14363 42 8 32404 14088
mp 36 32401 32405
intro 32406
gen 32407
gen 32408
gen 32409
mp 47 32393 32410
intro 32411
+ 17 208
= 32413 31024
imp 32414 37
imp 38 32415
all 32416
= 10072 8007
imp 32418 119
ind 38
subst 31961 8007 1 10076 3233
subst 924 10072 1 32421 14477
intro 32422
mp 32419 32420 32423
= 31302 9
inj 25 8
law 32426
+ 127 6
= 32428 1
subst 32429 31024 9 31042 3233
= 1 32428
addS 17 1
law 32432
refl 32413
law 32434
subst 32431 32413 31302 32433 32435
subst 31305 32413 9 32430 32436
mp 32425 32427 32437
mp 36 3233 32438
intro 32439
intro 32440
gen 32441
mp 32417 32424 32442
gen 32443
gen 32444
mp 41 32412 32445
intro 32446
+ 127 18
= 32448 1
+ 510 5
= 32450 1
+ 14127 1
= 1988 20314
spec 19549 17 19550
spec 32453 1 32454
= 32450 13
refl 19
law 32457
subst 32456 18 14127 14133 32458
subst 32451 32452 31 32455 32459
= 1 32450
+ 510 1
= 32462 20313
spec 20338 5 20339
spec 32463 1 32464
subst 32461 19 20 32465 32458
subst 32449 19 31 32460 32466
gen 32467
gen 32468
gen 32469
mp 35 32447 32470
intro 32471
+ 17 13
+ 150 17
= 1 32474
spec 20338 1 20339
spec 19548 5 32476
refl 26
law 32478
subst 32475 26 32473 32477 32479
= 32448 128
refl 20
law 32482
subst 32481 8 13 19837 32483
subst 32449 32473 26 32480 32484
subst 32451 20 26 32485 32465
gen 32486
gen 32487
gen 32488
mp 30 32472 32489
intro 32490
+ 18 208
+ 17 31024
= 32492 32493
imp 21 32494
all 32495
+ 8 0
+ 5 8007
= 32497 32498
ind 21
+ 18 0
= 32501 1
= 18 25
= 1 10072
refl 8007
law 32505
subst 32504 8007 1 10076 32506
subst 32503 1 8007 32507 14479
add0 8
law 32509
subst 32502 8 32498 32508 32510
mp 32499 32500 32511
+ 510 6
= 32513 1
s 19
s 32450
= 32516 1
s 20
s 32448
= 32519 1
+ 17 9
+ 127 31037
= 32522 128
refl 32521
law 32524
subst 32523 9 31024 31045 32525
= 1 32522
addS 17 8
law 32528
subst 32527 32521 32518 32529 32525
subst 32520 32521 32493 32526 32530
= 32516 208
refl 32515
law 32533
subst 32532 19 20 3233 32534
subst 32517 32518 32493 32531 32535
addS 18 1
law 32537
subst 32514 32515 32493 32536 32538
intro 32539
gen 32540
mp 32496 32512 32541
gen 32542
gen 32543
mp 24 32491 32544
intro 32545
= 31024 22088
imp 14 32547
all 32548
= 8007 2
ind 14
= 1 30332
refl 2
law 32553
subst 32552 2 1 25302 32554
subst 31959 1 2 32555 10076
mp 32550 32551 32556
s 13
= 1 22091
spec 11 1 3233
spec 10 5 32560
subst 32559 22088 32558 32561 22135
= 31037 208
refl 9
law 32564
subst 32563 8 13 3233 32565
subst 31038 32558 22088 32562 32566
subst 31270 9 22088 32567 31042
intro 32568
gen 32569
mp 32549 32557 32570
gen 32571
mp 16 32546 32572
intro 32573
+ 6 208
s 31024
= 32575 32576
imp 10 32577
all 32578
+ 208 0
= 32580 10071
ind 10
+ 6 0
= 32583 1
subst 31212 1 8007 32507 31234
add0 208
law 32586
subst 32584 208 10071 32585 32587
mp 32581 32582 32588
+ 183 6
= 32590 1
s 7
s 22094
= 32593 1
s 9
s 31037
= 32596 208
refl 32595
law 32598
subst 32597 9 31024 31045 32599
= 32593 208
refl 32592
law 32602
subst 32601 7 9 3233 32603
subst 32594 32595 32576 32600 32604
addS 6 1
law 32606
subst 32591 32592 32576 32605 32607
intro 32608
gen 32609
mp 32579 32589 32610
gen 32611
mp 12 32574 32612
intro 32613
+ 0 208
= 32615 208
imp 3 32616
all 32617
= 6997 0
ind 3
mp 32619 32620 6999
+ 0 6
= 32622 1
s 2
s 30332
= 32625 208
refl 32624
law 32627
subst 32626 2 1 3233 32628
addS 0 1
law 32630
subst 32623 32624 208 32629 32631
intro 32632
gen 32633
mp 32618 32621 32634
mp 4 32614 32635"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n1 * n4)) = (0 + (n1 * n5))) → False)) → False) → False)) → False) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n0 + (n1 * n5)) = (0 + (n1 * n6))) → False)) → False) → False)) → False) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((Nat.succ 0) + n2) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n1 * n5)) = (n2 + (n1 * n6))) → False)) → False) → False)) → False) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n1 * n5)) = ((Nat.succ 0) + (n1 * n6))) → False)) → False) → False)) → False)))))))))))) → False)) → False) → False)) → False) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n0) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n0) → False)) → False) → (((n11 = (Nat.succ 0)) → False) → (n11 = n0)))) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((n1 + (n0 * n11)) = ((n2 + n5) + (n0 * n12))) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((n3 + (n0 * n11)) = ((n4 + n6) + (n0 * n12))) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n1 * n3) + (n2 * n4)) + (n0 * n11)) = ((((n1 * n4) + (n2 * n3)) + n7) + (n0 * n12))) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, (((n0 * n11) = n5) → False)) → False) → (n8 = 0)) → (((((∀ n11 : Nat, (((n0 * n11) = n5) → False)) → False) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n11 * n11) + (n0 * n12)) = (n5 + (n0 * n13))) → False)) → False) → False)) → False) → False)) → False) → (n8 = (Nat.succ 0))) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n11 * n11) + (n0 * n12)) = (n5 + (n0 * n13))) → False)) → False) → False)) → False) → False)) → False) → False) → (n8 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → ((((((∀ n11 : Nat, (((n0 * n11) = n6) → False)) → False) → (n9 = 0)) → (((((∀ n11 : Nat, (((n0 * n11) = n6) → False)) → False) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n11 * n11) + (n0 * n12)) = (n6 + (n0 * n13))) → False)) → False) → False)) → False) → False)) → False) → (n9 = (Nat.succ 0))) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n11 * n11) + (n0 * n12)) = (n6 + (n0 * n13))) → False)) → False) → False)) → False) → False)) → False) → False) → (n9 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → ((((((∀ n11 : Nat, (((n0 * n11) = n7) → False)) → False) → (n10 = 0)) → (((((∀ n11 : Nat, (((n0 * n11) = n7) → False)) → False) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n11 * n11) + (n0 * n12)) = (n7 + (n0 * n13))) → False)) → False) → False)) → False) → False)) → False) → (n10 = (Nat.succ 0))) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n11 * n11) + (n0 * n12)) = (n7 + (n0 * n13))) → False)) → False) → False)) → False) → False)) → False) → False) → (n10 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((n10 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) = ((n8 * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12))) → False)) → False) → False)) → False))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (n2 = 0)) → (((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False) → (((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n3 * n3) + (n0 * n4)) = (n1 + (n0 * n5))) → False)) → False) → False)) → False) → False)) → False) → (n2 = (Nat.succ 0))) → (((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n3 * n3) + (n0 * n4)) = (n1 + (n0 * n5))) → False)) → False) → False)) → False) → False)) → False) → False) → (n2 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → ((((n2 = 0) → ((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False)) → ((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + (n0 * n5)) = (n2 + (n0 * n6))) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, (((n0 * n5) = n1) → False)) → False) → (n3 = 0)) → (((((∀ n5 : Nat, (((n0 * n5) = n1) → False)) → False) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((n5 * n5) + (n0 * n6)) = (n1 + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → (n3 = (Nat.succ 0))) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((n5 * n5) + (n0 * n6)) = (n1 + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False) → (n3 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, (((n0 * n5) = n2) → False)) → False) → (n4 = 0)) → (((((∀ n5 : Nat, (((n0 * n5) = n2) → False)) → False) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((n5 * n5) + (n0 * n6)) = (n2 + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → (n4 = (Nat.succ 0))) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((n5 * n5) + (n0 * n6)) = (n2 + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False) → (n4 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → (n3 = n4))))))))) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (((∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n1 * n4)) = (0 + (n1 * n5))))) → False) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5)))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n0 + (n1 * n5)) = (0 + (n1 * n6))))) → False) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n2 = 0))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n1 * n5)) = (n2 + (n1 * n6))))) → False) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n1 * n5)) = ((Nat.succ 0) + (n1 * n6)))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n0)) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = n0)) → (((n11 = (Nat.succ 0)) → False) → (n11 = n0))))) → ((∃ n11 : Nat, (∃ n12 : Nat, ((n1 + (n0 * n11)) = ((n2 + n5) + (n0 * n12))))) → ((∃ n11 : Nat, (∃ n12 : Nat, ((n3 + (n0 * n11)) = ((n4 + n6) + (n0 * n12))))) → ((∃ n11 : Nat, (∃ n12 : Nat, ((((n1 * n3) + (n2 * n4)) + (n0 * n11)) = ((((n1 * n4) + (n2 * n3)) + n7) + (n0 * n12))))) → ((((∃ n11 : Nat, ((n0 * n11) = n5)) → (n8 = 0)) ∧ (((∃ n11 : Nat, ((n0 * n11) = n5)) → False) → (((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n11 * n11) + (n0 * n12)) = (n5 + (n0 * n13)))))) → (n8 = (Nat.succ 0))) ∧ (((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n11 * n11) + (n0 * n12)) = (n5 + (n0 * n13)))))) → False) → (n8 = (Nat.succ (Nat.succ 0))))))) → ((((∃ n11 : Nat, ((n0 * n11) = n6)) → (n9 = 0)) ∧ (((∃ n11 : Nat, ((n0 * n11) = n6)) → False) → (((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n11 * n11) + (n0 * n12)) = (n6 + (n0 * n13)))))) → (n9 = (Nat.succ 0))) ∧ (((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n11 * n11) + (n0 * n12)) = (n6 + (n0 * n13)))))) → False) → (n9 = (Nat.succ (Nat.succ 0))))))) → ((((∃ n11 : Nat, ((n0 * n11) = n7)) → (n10 = 0)) ∧ (((∃ n11 : Nat, ((n0 * n11) = n7)) → False) → (((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n11 * n11) + (n0 * n12)) = (n7 + (n0 * n13)))))) → (n10 = (Nat.succ 0))) ∧ (((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n11 * n11) + (n0 * n12)) = (n7 + (n0 * n13)))))) → False) → (n10 = (Nat.succ (Nat.succ 0))))))) → (∃ n11 : Nat, (∃ n12 : Nat, ((n10 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) = ((n8 * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 * n3) = n1)) → (n2 = 0)) ∧ (((∃ n3 : Nat, ((n0 * n3) = n1)) → False) → (((∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((n3 * n3) + (n0 * n4)) = (n1 + (n0 * n5)))))) → (n2 = (Nat.succ 0))) ∧ (((∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((n3 * n3) + (n0 * n4)) = (n1 + (n0 * n5)))))) → False) → (n2 = (Nat.succ (Nat.succ 0))))))) → (((n2 = 0) → (∃ n3 : Nat, ((n0 * n3) = n1))) ∧ ((∃ n3 : Nat, ((n0 * n3) = n1)) → (n2 = 0))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, ((n1 + (n0 * n5)) = (n2 + (n0 * n6))))) → ((((∃ n5 : Nat, ((n0 * n5) = n1)) → (n3 = 0)) ∧ (((∃ n5 : Nat, ((n0 * n5) = n1)) → False) → (((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n5 * n5) + (n0 * n6)) = (n1 + (n0 * n7)))))) → (n3 = (Nat.succ 0))) ∧ (((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n5 * n5) + (n0 * n6)) = (n1 + (n0 * n7)))))) → False) → (n3 = (Nat.succ (Nat.succ 0))))))) → ((((∃ n5 : Nat, ((n0 * n5) = n2)) → (n4 = 0)) ∧ (((∃ n5 : Nat, ((n0 * n5) = n2)) → False) → (((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n5 * n5) + (n0 * n6)) = (n2 + (n0 * n7)))))) → (n4 = (Nat.succ 0))) ∧ (((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n5 * n5) + (n0 * n6)) = (n2 + (n0 * n7)))))) → False) → (n4 = (Nat.succ (Nat.succ 0))))))) → (n3 = n4)))))))))))) :=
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
