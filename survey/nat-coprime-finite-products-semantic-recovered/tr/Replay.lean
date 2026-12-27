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
  peanis_table% "v n1
s 0
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
v n8
* 11 12
s 13
= 3 14
imp 15 6
all 16
imp 17 6
v n9
* 2 14
+ 20 0
= 19 21
imp 22 6
all 23
imp 24 6
imp 25 6
imp 18 26
imp 27 6
imp 28 6
all 29
imp 30 6
imp 9 31
all 32
+ 0 2
= 34 4
imp 35 6
all 36
imp 37 6
v n6
* 11 39
s 40
= 3 41
imp 42 6
all 43
imp 44 6
v n7
* 2 41
+ 47 0
= 46 48
imp 49 6
all 50
imp 51 6
imp 52 6
imp 45 53
imp 54 6
imp 55 6
all 56
imp 57 6
imp 38 58
all 59
z
s 61
s 62
+ 63 2
* 62 4
s 65
= 64 66
imp 67 6
all 68
imp 69 6
v n5
* 2 66
+ 72 62
= 71 73
imp 74 6
all 75
imp 76 6
imp 77 6
imp 70 78
imp 79 6
v n3
s 81
+ 82 2
= 83 39
imp 84 6
all 85
imp 86 6
+ 11 2
* 82 46
s 89
= 88 90
imp 91 6
all 92
imp 93 6
* 2 90
+ 95 10
= 12 96
imp 97 6
all 98
imp 99 6
imp 100 6
imp 94 101
imp 102 6
* 82 19
s 104
= 3 105
imp 106 6
all 107
imp 108 6
v n10
* 2 105
+ 111 0
= 110 112
imp 113 6
all 114
imp 115 6
imp 116 6
imp 109 117
imp 118 6
* 10 0
s 120
+ 121 2
s 82
* 123 46
s 124
= 122 125
imp 126 6
all 127
imp 128 6
* 2 125
+ 130 120
= 12 131
imp 132 6
all 133
imp 134 6
imp 135 6
imp 129 136
imp 137 6
imp 119 138
imp 103 139
imp 87 140
all 141
all 142
all 143
* 82 4
s 145
= 3 146
imp 147 6
all 148
imp 149 6
* 2 146
+ 151 0
= 71 152
imp 153 6
all 154
imp 155 6
imp 156 6
imp 150 157
imp 158 6
= 88 71
imp 160 6
all 161
imp 162 6
* 0 2
= 164 10
imp 165 6
all 166
imp 167 6
= 164 71
imp 169 6
all 170
imp 171 6
= 2 62
imp 172 173
imp 168 174
all 175
imp 28 176
imp 163 177
all 178
all 179
= 164 81
imp 181 6
all 182
imp 183 6
imp 184 173
imp 168 185
all 186
imp 180 187
imp 187 180
imp 189 6
imp 188 190
imp 191 6
imp 159 192
imp 144 193
imp 80 194
imp 60 195
imp 33 196
all 197
all 198
all 199
all 200
all 201
all 202
all 203"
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
+ 51 1
= 371 5
imp 372 89
all 373
imp 374 89
= 25 69
imp 376 89
all 377
imp 378 89
imp 375 379
all 380
all 381
= 70 5
imp 383 89
all 384
imp 385 89
imp 207 123
imp 386 387
all 388
all 389
= 48 5
imp 391 89
all 392
imp 393 89
imp 394 206
all 395
= 59 17
imp 397 89
all 398
imp 399 89
imp 400 119
imp 386 401
all 402
all 403
= 59 51
imp 405 89
all 406
imp 407 89
= 1 51
imp 408 409
all 410
imp 400 409
imp 408 412
all 413
imp 89 89
imp 414 415
imp 415 414
imp 417 89
imp 416 418
imp 419 89
all 420
imp 231 89
all 422
imp 423 89
imp 424 206
all 425
imp 400 400
imp 102 427
all 428
imp 429 89
imp 92 430
imp 431 89
imp 432 89
imp 102 433
imp 434 89
all 435
imp 375 212
all 437
= 371 6
imp 439 89
all 440
imp 441 89
all 442
= 294 17
imp 444 89
all 445
imp 446 89
imp 447 89
imp 293 448
imp 449 89
imp 450 89
all 451
imp 452 89
all 453
all 454
= 7 127
imp 456 89
all 457
imp 458 89
+ 69 1
= 460 127
imp 461 89
imp 459 462
imp 463 89
imp 464 89
all 465
imp 466 89
imp 467 89
all 468
imp 469 89
imp 375 470
all 471
all 472
= 17 0
= 1 127
imp 474 475
= 371 127
imp 477 89
all 478
imp 479 89
* 127 1
+ 481 5
= 482 142
imp 483 89
all 484
imp 485 89
imp 486 89
imp 459 487
imp 488 89
imp 480 489
imp 490 89
imp 476 491
imp 492 89
imp 464 493
all 494
all 495
all 496
all 497
= 5 0
= 1 17
imp 499 500
= 371 17
imp 502 89
all 503
imp 504 89
+ 70 5
= 506 127
imp 507 89
all 508
imp 509 89
imp 510 89
imp 249 511
imp 512 89
imp 505 513
imp 514 89
imp 501 515
imp 516 89
imp 517 89
all 518
imp 519 89
all 520
all 521
imp 188 123
all 523
all 524
= 59 127
imp 526 89
all 527
imp 528 89
= 59 142
imp 530 89
all 531
imp 532 89
imp 529 400
imp 533 534
all 535
imp 536 89
imp 400 537
imp 538 89
imp 539 89
imp 529 540
imp 541 89
imp 533 400
imp 529 543
all 544
imp 545 89
imp 529 546
imp 547 89
imp 548 89
imp 400 549
imp 550 89
imp 542 551
all 552
all 553
all 554
= 481 17
imp 556 89
all 557
imp 558 89
= 481 18
imp 560 89
all 561
imp 562 89
= 481 5
imp 564 89
all 565
imp 566 89
imp 563 567
imp 559 568
all 569
all 570
all 571
imp 563 559
imp 567 573
all 574
all 575
all 576
+ 17 163
+ 0 481
= 578 579
imp 580 89
all 581
imp 582 89
imp 583 89
all 584
imp 585 89
imp 586 386
all 587
all 588
* 255 5
+ 142 590
* 255 1
+ 127 592
= 591 593
imp 594 89
all 595
imp 596 89
imp 597 89
all 598
imp 599 89
+ 127 590
+ 17 592
= 601 602
imp 603 89
all 604
imp 605 89
imp 606 89
all 607
imp 608 89
= 591 602
imp 610 89
all 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 609 616
imp 600 617
all 618
all 619
all 620
all 621
* 142 5
+ 127 623
* 142 1
+ 17 625
= 624 626
imp 627 89
all 628
imp 629 89
imp 630 89
all 631
imp 632 89
+ 17 623
+ 127 625
= 634 635
imp 636 89
all 637
imp 638 89
imp 639 89
all 640
imp 641 89
imp 633 642
all 643
all 644
all 645
= 625 127
imp 647 89
all 648
imp 649 89
imp 633 609
imp 650 651
all 652
all 653
all 654
all 655
imp 386 586
all 657
all 658
= 59 255
imp 660 89
all 661
imp 662 89
imp 663 400
imp 533 664
all 665
imp 666 89
imp 533 667
imp 668 89
imp 669 89
imp 529 670
imp 671 89
imp 529 664
all 673
imp 674 89
imp 533 675
imp 676 89
imp 677 89
imp 400 678
imp 679 89
imp 672 680
imp 600 681
all 682
all 683
all 684
all 685
imp 474 499
= 7 142
imp 688 89
all 689
imp 690 89
* 127 17
+ 692 1
= 693 142
imp 694 89
imp 691 695
imp 696 89
imp 697 89
all 698
imp 699 89
imp 480 700
imp 701 89
imp 687 702
imp 703 89
imp 464 704
all 705
all 706
all 707
all 708
imp 499 206
imp 505 467
imp 711 89
imp 710 712
imp 713 89
imp 714 89
all 715
imp 716 89
all 717
all 718
+ 276 1
= 720 255
imp 721 89
all 722
imp 723 89
* 142 127
+ 725 17
= 726 255
imp 727 89
imp 724 728
imp 729 89
= 7 255
imp 731 89
all 732
imp 733 89
+ 623 1
= 735 255
imp 736 89
imp 734 737
imp 738 89
= 127 5
= 17 1
imp 741 89
imp 740 742
imp 743 89
imp 739 744
imp 730 745
all 746
all 747
all 748
all 749
all 750
all 751
imp 493 464
imp 704 753
imp 480 754
all 755
all 756
all 757
all 758
imp 493 461
imp 704 760
all 761
all 762
all 763
all 764
+ 142 481
= 578 766
imp 767 89
all 768
imp 769 89
imp 770 89
all 771
imp 772 89
imp 517 773
all 774
all 775
all 776
= 127 0
= 5 17
imp 778 779
= 371 142
imp 781 89
all 782
imp 783 89
= 184 142
imp 785 89
all 786
imp 787 89
+ 625 17
= 789 127
imp 790 89
all 791
imp 792 89
imp 793 89
imp 788 794
imp 795 89
imp 784 796
imp 797 89
imp 780 798
imp 799 89
imp 663 543
all 801
imp 802 89
imp 529 803
imp 804 89
imp 805 89
imp 533 806
imp 807 89
imp 680 808
imp 800 809
all 810
all 811
all 812
all 813
= 25 127
imp 815 89
all 816
imp 817 89
imp 542 89
all 819
imp 820 89
imp 818 821
all 822
all 823
all 824
all 821
all 826
imp 386 567
imp 559 828
all 829
all 830
all 831
* 692 1
= 833 163
imp 834 89
all 835
imp 836 89
imp 386 837
all 838
all 839
all 840
imp 474 89
imp 837 386
imp 842 843
all 844
all 845
all 846
= 481 255
imp 848 89
all 849
imp 850 89
= 481 142
imp 852 89
all 853
imp 854 89
v n6
= 59 856
imp 857 89
all 858
imp 859 89
imp 663 533
imp 860 861
all 862
imp 863 89
imp 855 864
imp 865 89
imp 866 89
imp 851 867
imp 868 89
* 17 255
= 59 870
imp 871 89
all 872
imp 873 89
* 17 142
= 59 875
imp 876 89
all 877
imp 878 89
* 17 127
= 59 880
imp 881 89
all 882
imp 883 89
imp 879 884
imp 874 885
imp 869 886
all 887
all 888
all 889
all 890
all 891
imp 119 386
all 893
all 894
imp 529 412
all 896
= 55 17
imp 898 89
all 899
imp 900 89
imp 400 408
imp 529 902
all 903
imp 904 89
imp 97 905
imp 906 89
imp 907 89
imp 901 908
imp 909 89
imp 897 910
all 911
all 912
= 481 69
imp 914 89
all 915
imp 916 89
imp 559 917
all 918
all 919
all 920
imp 529 409
imp 400 922
all 923
= 59 692
imp 925 89
all 926
imp 927 89
imp 928 529
imp 529 928
imp 930 89
imp 929 931
imp 932 89
imp 924 933
all 934
all 935
all 936
imp 533 409
imp 400 938
all 939
imp 928 400
imp 400 928
imp 942 89
imp 941 943
imp 944 89
imp 940 945
all 946
all 947
all 948
imp 533 412
all 950
imp 897 951
imp 559 952
all 953
all 954
all 955
imp 897 924
all 957
all 958
= 59 725
imp 960 89
all 961
imp 962 89
imp 963 412
all 964
imp 897 965
imp 951 966
all 967
all 968
all 969
v n7
* 183 971
s 972
= 7 973
imp 974 89
all 975
imp 976 89
v n8
* 1 973
+ 979 5
= 978 980
imp 981 89
all 982
imp 983 89
imp 984 89
imp 977 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 459 990
all 991
= 8 127
imp 993 89
all 994
imp 995 89
* 183 255
s 997
= 7 998
imp 999 89
all 1000
imp 1001 89
* 1 998
+ 1003 5
= 856 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1002 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 996 1014
all 1015
s 51
+ 1017 1
* 51 127
s 1019
= 1018 1020
imp 1021 89
all 1022
imp 1023 89
* 1 1020
+ 1025 51
= 142 1026
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 1024 1031
imp 1032 89
* 276 856
s 1034
= 184 1035
imp 1036 89
all 1037
imp 1038 89
* 1 1035
+ 1040 17
= 971 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
imp 1039 1046
imp 1047 89
* 276 978
s 1049
= 7 1050
imp 1051 89
all 1052
imp 1053 89
v n9
* 1 1050
+ 1056 5
= 1055 1057
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
imp 1054 1062
imp 1063 89
s 69
+ 1065 1
s 276
* 1067 856
s 1068
= 1066 1069
imp 1070 89
all 1071
imp 1072 89
* 1 1069
+ 1074 69
= 971 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1073 1080
imp 1081 89
imp 1064 1082
imp 1048 1083
imp 724 1084
all 1085
all 1086
all 1087
= 25 142
imp 1089 89
all 1090
imp 1091 89
* 183 1055
s 1093
= 7 1094
imp 1095 89
all 1096
imp 1097 89
v n10
* 1 1094
+ 1100 5
= 1099 1101
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
imp 1098 1106
imp 1107 89
imp 860 409
imp 400 1109
all 1110
imp 1108 1111
imp 788 1112
all 1113
all 1114
imp 1115 940
imp 940 1115
imp 1117 89
imp 1116 1118
imp 1119 89
imp 1011 1120
imp 1092 1121
all 1122
all 1123
imp 1088 1124
imp 1033 1125
imp 1016 1126
imp 992 1127
all 1128
all 1129
all 1130
all 1131
all 1132
all 1133
= 128 127
imp 1135 89
all 1136
imp 1137 89
= 143 142
imp 1139 89
all 1140
imp 1141 89
* 253 255
s 1143
= 7 1144
imp 1145 89
all 1146
imp 1147 89
* 1 1144
+ 1149 5
= 856 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1148 1155
imp 1156 89
= 184 856
imp 1158 89
all 1159
imp 1160 89
imp 1161 1112
all 1162
all 1163
imp 1164 940
imp 940 1164
imp 1166 89
imp 1165 1167
imp 1168 89
imp 1157 1169
imp 1142 1170
= 25 255
imp 1172 89
all 1173
imp 1174 89
* 183 856
s 1176
= 7 1177
imp 1178 89
all 1179
imp 1180 89
* 1 1177
+ 1182 5
= 971 1183
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
imp 1181 1188
imp 1189 89
* 183 1099
s 1191
= 7 1192
imp 1193 89
all 1194
imp 1195 89
v n11
* 1 1192
+ 1198 5
= 1197 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
imp 1196 1204
imp 1205 89
= 59 971
imp 1207 89
all 1208
imp 1209 89
imp 1210 409
imp 400 1211
all 1212
imp 1206 1213
imp 788 1214
all 1215
all 1216
imp 663 409
imp 400 1218
all 1219
imp 1217 1220
imp 1220 1217
imp 1222 89
imp 1221 1223
imp 1224 89
imp 1190 1225
imp 1175 1226
all 1227
= 720 856
imp 1229 89
all 1230
imp 1231 89
* 276 971
s 1233
= 184 1234
imp 1235 89
all 1236
imp 1237 89
* 1 1234
+ 1239 17
= 978 1240
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
imp 1238 1245
imp 1246 89
* 276 1055
s 1248
= 7 1249
imp 1250 89
all 1251
imp 1252 89
* 1 1249
+ 1254 5
= 1099 1255
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
imp 1253 1260
imp 1261 89
* 1067 971
s 1263
= 1066 1264
imp 1265 89
all 1266
imp 1267 89
* 1 1264
+ 1269 69
= 978 1270
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
imp 1268 1275
imp 1276 89
imp 1262 1277
imp 1247 1278
imp 1232 1279
all 1280
all 1281
all 1282
* 51 142
s 1284
= 1018 1285
imp 1286 89
all 1287
imp 1288 89
* 1 1285
+ 1290 51
= 255 1291
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
imp 1289 1296
imp 1297 89
= 8 142
imp 1299 89
all 1300
imp 1301 89
imp 1190 89
all 1303
imp 1304 89
imp 1302 1305
all 1306
* 183 978
s 1308
= 7 1309
imp 1310 89
all 1311
imp 1312 89
* 1 1309
+ 1314 5
= 1055 1315
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
imp 1313 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
imp 691 1325
all 1326
imp 1108 89
all 1328
imp 1329 89
imp 734 1330
all 1331
= 8 255
imp 1333 89
all 1334
imp 1335 89
imp 1336 990
all 1337
* 51 255
s 1339
= 1018 1340
imp 1341 89
all 1342
imp 1343 89
* 1 1340
+ 1345 51
= 856 1346
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
imp 1344 1351
imp 1352 89
= 720 971
imp 1354 89
all 1355
imp 1356 89
= 184 1050
imp 1358 89
all 1359
imp 1360 89
+ 1056 17
= 1055 1362
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
imp 1361 1367
imp 1368 89
* 276 1099
s 1370
= 7 1371
imp 1372 89
all 1373
imp 1374 89
* 1 1371
+ 1376 5
= 1197 1377
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
imp 1375 1382
imp 1383 89
* 1067 978
s 1385
= 1066 1386
imp 1387 89
all 1388
imp 1389 89
* 1 1386
+ 1391 69
= 1055 1392
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
imp 1390 1397
imp 1398 89
imp 1384 1399
imp 1369 1400
imp 1357 1401
all 1402
all 1403
all 1404
= 25 856
imp 1406 89
all 1407
imp 1408 89
* 183 1197
s 1410
= 7 1411
imp 1412 89
all 1413
imp 1414 89
v n12
* 1 1411
+ 1417 5
= 1416 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1415 1423
imp 1424 89
imp 1425 1111
imp 788 1426
all 1427
all 1428
imp 1429 940
imp 940 1429
imp 1431 89
imp 1430 1432
imp 1433 89
imp 987 1434
imp 1409 1435
all 1436
all 1437
imp 1405 1438
imp 1353 1439
imp 1338 1440
imp 1332 1441
imp 1206 89
all 1443
imp 1444 89
imp 459 1445
all 1446
imp 996 1325
all 1448
* 51 856
s 1450
= 1018 1451
imp 1452 89
all 1453
imp 1454 89
* 1 1451
+ 1456 51
= 971 1457
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
imp 1455 1462
imp 1463 89
= 184 1249
imp 1465 89
all 1466
imp 1467 89
+ 1254 17
= 1099 1469
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
imp 1468 1474
imp 1475 89
* 276 1197
s 1477
= 7 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 5
= 1416 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
* 1067 1055
s 1492
= 1066 1493
imp 1494 89
all 1495
imp 1496 89
* 1 1493
+ 1498 69
= 1099 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1497 1504
imp 1505 89
imp 1491 1506
imp 1476 1507
imp 724 1508
all 1509
all 1510
all 1511
* 183 1416
s 1513
= 7 1514
imp 1515 89
all 1516
imp 1517 89
v n13
* 1 1514
+ 1520 5
= 1519 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 1518 1526
imp 1527 89
imp 1528 1111
imp 788 1529
all 1530
all 1531
imp 1532 940
imp 940 1532
imp 1534 89
imp 1533 1535
imp 1536 89
imp 1322 1537
imp 1092 1538
all 1539
all 1540
imp 1512 1541
imp 1464 1542
imp 1449 1543
imp 1447 1544
all 1545
imp 1425 89
all 1547
imp 1548 89
imp 459 1549
all 1550
= 1099 1004
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 1002 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 996 1561
all 1562
= 978 1026
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
imp 1024 1568
imp 1569 89
= 1197 1041
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
imp 1039 1575
imp 1576 89
* 276 1416
s 1578
= 7 1579
imp 1580 89
all 1581
imp 1582 89
* 1 1579
+ 1584 5
= 1519 1585
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
imp 1583 1590
imp 1591 89
= 1197 1075
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
imp 1073 1597
imp 1598 89
imp 1592 1599
imp 1577 1600
imp 724 1601
all 1602
all 1603
all 1604
* 183 1519
s 1606
= 7 1607
imp 1608 89
all 1609
imp 1610 89
v n14
* 1 1607
+ 1613 5
= 1612 1614
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
imp 1611 1619
imp 1620 89
imp 1621 1111
imp 788 1622
all 1623
all 1624
imp 1625 940
imp 940 1625
imp 1627 89
imp 1626 1628
imp 1629 89
imp 1558 1630
imp 1092 1631
all 1632
all 1633
imp 1605 1634
imp 1570 1635
imp 1563 1636
imp 1551 1637
all 1638
all 1639
imp 1528 89
all 1641
imp 1642 89
imp 459 1643
all 1644
* 276 1519
s 1646
= 7 1647
imp 1648 89
all 1649
imp 1650 89
* 1 1647
+ 1652 5
= 1612 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1651 1658
imp 1659 89
imp 1660 1082
imp 1048 1661
imp 724 1662
all 1663
all 1664
all 1665
* 183 1612
s 1667
= 7 1668
imp 1669 89
all 1670
imp 1671 89
v n15
* 1 1668
+ 1674 5
= 1673 1675
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
imp 1672 1680
imp 1681 89
imp 1682 1111
imp 788 1683
all 1684
all 1685
imp 1686 940
imp 940 1686
imp 1688 89
imp 1687 1689
imp 1690 89
imp 1011 1691
imp 1092 1692
all 1693
all 1694
imp 1666 1695
imp 1033 1696
imp 1016 1697
imp 1645 1698
all 1699
all 1700
all 1701
= 1612 980
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 977 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 459 1712
all 1713
= 1673 1057
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
imp 1054 1719
imp 1720 89
imp 1721 1082
imp 1048 1722
imp 724 1723
all 1724
all 1725
all 1726
v n16
= 1728 1101
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
imp 1098 1733
imp 1734 89
imp 1735 1111
imp 788 1736
all 1737
all 1738
imp 1739 940
imp 940 1739
imp 1741 89
imp 1740 1742
imp 1743 89
imp 1011 1744
imp 1092 1745
all 1746
all 1747
imp 1727 1748
imp 1033 1749
imp 1016 1750
imp 1714 1751
all 1752
all 1753
all 1754
all 1755
hyp
spec 1133 856 1757
spec 1756 255 1758
spec 1702 142 1759
spec 1640 127 1760
spec 1546 17 1761
spec 1442 5 1762
mp 1327 1763 1757
mp 1307 1764 1757
mp 1298 1765 1757
mp 1283 1766 1757
spec 1228 17 1767
spec 1171 1 1768
spec 107 17 1757
mp 1138 1769 1770
mp 363 1771 1757
intro 1772
intro 1773
intro 1774
intro 1775
intro 1776
gen 1777
gen 1778
gen 1779
gen 1780
gen 1781
gen 1782
gen 1783
intro 1784
s 183
* 1786 255
s 1787
= 7 1788
imp 1789 89
all 1790
imp 1791 89
* 1 1788
+ 1793 5
= 856 1794
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
imp 1792 1799
imp 1800 89
= 184 253
imp 1802 89
all 1803
imp 1804 89
imp 1805 1112
all 1806
all 1807
imp 1808 940
imp 940 1808
imp 1810 89
imp 1809 1811
imp 1812 89
imp 1801 1813
imp 788 1814
all 1815
imp 1123 1816
all 1817
= 2 127
imp 1819 89
all 1820
imp 1821 89
= 7 1285
imp 1823 89
all 1824
imp 1825 89
+ 1290 5
= 255 1827
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
imp 1826 1832
imp 1833 89
= 184 0
imp 1835 89
all 1836
imp 1837 89
imp 1322 1220
imp 1838 1839
all 1840
all 1841
imp 1842 924
imp 924 1842
imp 1844 89
imp 1843 1845
imp 1846 89
imp 1834 1847
imp 1822 1848
all 1849
ind 1123
= 1 5
= 184 1340
imp 1853 89
all 1854
imp 1855 89
+ 1345 17
= 856 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 1856 1862
imp 1863 89
= 7 1340
imp 1865 89
all 1866
imp 1867 89
+ 1345 5
= 856 1869
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
imp 1868 1874
imp 1875 89
imp 1876 119
imp 1864 1877
= 184 1451
imp 1879 89
all 1880
imp 1881 89
+ 1456 17
= 971 1883
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
imp 1882 1888
imp 1889 89
= 7 1451
imp 1891 89
all 1892
imp 1893 89
+ 1456 5
= 971 1895
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
imp 1894 1900
imp 1901 89
imp 1902 119
imp 1890 1903
all 1904
= 7 1234
imp 1906 89
all 1907
imp 1908 89
+ 1239 5
= 978 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
imp 1909 1915
imp 1916 89
imp 1917 119
imp 1247 1918
all 1919
all 1920
= 1055 344
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
imp 342 1926
imp 1927 89
= 1055 356
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 355 1933
imp 1934 89
imp 1935 119
imp 1928 1936
all 1937
all 1938
all 1939
spec 369 142 1757
spec 1940 127 1941
spec 1921 0 1942
spec 1905 1 1943
spec 1878 51 1944
mp 1834 1945 1757
mp 1298 1946 1757
refl 1
law 1948
subst 1852 1 51 1947 1949
imp 408 922
all 1951
imp 1952 415
imp 415 1952
imp 1954 89
imp 1953 1955
spec 420 5 1757
mp 1954 1757 1757
intro 1958
intro 1959
mp 1956 1957 1960
intro 1961
dne 1962
intro 1757
mp 415 1963 1964
subst 940 51 1 1950 1965
intro 1966
mp 1843 1757 1967
= 184 17
imp 1969 89
all 1970
imp 1971 89
spec 196 5 1757
= 2 17
imp 1974 89
all 1975
imp 1976 89
= 720 0
imp 1978 89
all 1979
imp 1980 89
= 720 5
imp 1982 89
all 1983
imp 1984 89
imp 112 1985
imp 1981 1986
= 254 17
imp 1988 89
all 1989
imp 1990 89
= 254 5
imp 1992 89
all 1993
imp 1994 89
imp 123 1995
imp 1991 1996
all 1997
spec 140 6 1757
spec 1998 0 1999
spec 1987 5 2000
mp 1838 2001 1757
spec 112 5 1757
mp 1977 2002 2003
mp 1972 1973 2004
intro 2005
dne 2006
intro 2007
intro 2008
gen 2009
gen 2010
intro 2011
mp 1844 1968 2012
intro 2013
intro 2014
intro 2015
gen 2016
mp 1850 1851 2017
= 7 1035
imp 2019 89
all 2020
imp 2021 89
+ 1040 5
= 971 2023
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 2022 2028
imp 2029 89
imp 2030 89
all 2031
spec 1337 5 1757
= 25 183
imp 2034 89
all 2035
imp 2036 89
= 128 276
imp 2038 89
all 2039
imp 2040 89
imp 1985 136
imp 2041 2042
= 143 17
imp 2044 89
all 2045
imp 2046 89
= 143 5
imp 2048 89
all 2049
imp 2050 89
imp 123 2051
imp 2047 2052
all 2053
spec 140 5 1757
spec 2054 6 2055
spec 2043 127 2056
spec 117 5 1757
mp 2037 2057 2058
mp 788 2059 1757
mp 1092 2033 2060
= 184 256
imp 2062 89
all 2063
imp 2064 89
imp 2065 1214
all 2066
all 2067
imp 529 1218
all 2069
imp 2068 2070
imp 2070 2068
imp 2072 89
imp 2071 2073
imp 2074 89
* 253 1055
s 2076
= 7 2077
imp 2078 89
all 2079
imp 2080 89
* 1 2077
+ 2082 5
= 1099 2083
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
imp 2081 2088
imp 2089 89
imp 2090 89
all 2091
= 7 856
imp 2093 89
all 2094
imp 2095 89
imp 2096 1445
spec 2097 17 1757
mp 724 2098 1757
s 856
= 184 2100
imp 2101 89
all 2102
imp 2103 89
= 59 978
imp 2105 89
all 2106
imp 2107 89
imp 2108 409
imp 400 2109
all 2110
imp 1425 2111
imp 2104 2112
all 2113
all 2114
imp 533 1109
all 2116
imp 2115 2117
imp 2117 2115
imp 2119 89
imp 2118 2120
imp 2121 89
s 253
* 2123 971
s 2124
= 1066 2125
imp 2126 89
all 2127
imp 2128 89
* 1 2125
+ 2130 69
= 978 2131
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
imp 2129 2136
imp 2137 89
= 720 2125
imp 2139 89
all 2140
imp 2141 89
+ 2130 127
= 978 2143
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
imp 2142 2148
imp 2149 89
s 256
* 2151 978
s 2152
= 254 2153
imp 2154 89
all 2155
imp 2156 89
* 1 2153
+ 2158 142
= 1055 2159
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
imp 2157 2164
imp 2165 89
= 7 2153
imp 2167 89
all 2168
imp 2169 89
+ 2158 5
= 1055 2171
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
imp 2170 2176
imp 2177 89
= 127 1
imp 2178 2179
imp 2166 2180
s 2100
* 2182 1055
s 2183
= 184 2184
imp 2185 89
all 2186
imp 2187 89
* 1 2184
+ 2189 17
= 1099 2190
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
imp 2188 2195
imp 2196 89
= 7 2184
imp 2198 89
all 2199
imp 2200 89
+ 2189 5
= 1099 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
imp 2201 2207
imp 2208 89
imp 2209 119
imp 2197 2210
all 2211
= 184 1371
imp 2213 89
all 2214
imp 2215 89
+ 1376 17
= 1197 2217
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
imp 2216 2222
imp 2223 89
imp 1384 119
imp 2224 2225
all 2226
all 2227
= 1416 344
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
imp 342 2233
imp 2234 89
= 1416 356
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 355 2240
imp 2241 89
imp 2242 119
imp 2235 2243
all 2244
all 2245
all 2246
spec 369 971 1757
spec 2247 856 2248
spec 2228 276 2249
spec 2212 17 2250
spec 2181 59 2251
mp 2150 2252 1757
* 253 971
s 2254
= 184 2255
imp 2256 89
all 2257
imp 2258 89
* 1 2255
+ 2260 17
= 978 2261
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
imp 2259 2266
imp 2267 89
= 254 856
imp 2269 89
all 2270
imp 2271 89
+ 256 1
= 2273 971
imp 2274 89
all 2275
imp 2276 89
* 256 978
s 2278
= 720 2279
imp 2280 89
all 2281
imp 2282 89
* 1 2279
+ 2284 127
= 1055 2285
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
imp 2283 2290
imp 2291 89
* 256 1099
s 2293
= 7 2294
imp 2295 89
all 2296
imp 2297 89
* 1 2294
+ 2299 5
= 1197 2300
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
imp 2298 2305
imp 2306 89
s 163
+ 2308 1
= 2309 2153
imp 2310 89
all 2311
imp 2312 89
+ 2158 163
= 1055 2314
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
imp 2313 2319
imp 2320 89
imp 2307 2321
imp 2292 2322
imp 2277 2323
+ 2100 1
= 2325 978
imp 2326 89
all 2327
imp 2328 89
* 2100 1055
s 2330
= 184 2331
imp 2332 89
all 2333
imp 2334 89
* 1 2331
+ 2336 17
= 1099 2337
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
imp 2335 2342
imp 2343 89
* 2100 1197
s 2345
= 7 2346
imp 2347 89
all 2348
imp 2349 89
* 1 2346
+ 2351 5
= 1416 2352
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 2350 2357
imp 2358 89
= 1066 2184
imp 2360 89
all 2361
imp 2362 89
+ 2189 69
= 1099 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 2363 2369
imp 2370 89
imp 2359 2371
imp 2344 2372
imp 2329 2373
all 2374
= 720 1055
imp 2376 89
all 2377
imp 2378 89
* 1067 1099
s 2380
= 1066 2381
imp 2382 89
all 2383
imp 2384 89
* 1 2381
+ 2386 69
= 1197 2387
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
imp 2385 2392
imp 2393 89
imp 1592 2394
imp 2224 2395
imp 2379 2396
all 2397
all 2398
spec 2399 127 1757
spec 2375 5 2400
spec 2324 1 2401
mp 2272 2402 1757
mp 2268 2403 1757
mp 2090 2404 1757
mp 2138 2253 2405
refl 17
law 2407
subst 475 17 59 2406 2408
imp 529 1109
all 2410
imp 663 412
all 2412
* 255 127
= 59 2414
imp 2415 89
all 2416
imp 2417 89
imp 2418 412
all 2419
imp 897 2420
imp 2413 2421
all 2422
spec 969 5 1757
spec 2423 1 2424
spec 967 142 2425
imp 1161 2112
all 2427
all 2428
imp 2429 2411
imp 2411 2429
imp 2431 89
imp 2430 2432
= 143 856
imp 2434 89
all 2435
imp 2436 89
+ 255 1
= 2438 971
imp 2439 89
all 2440
imp 2441 89
= 7 2279
imp 2443 89
all 2444
imp 2445 89
+ 2284 5
= 1055 2447
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
imp 2446 2452
imp 2453 89
= 184 971
imp 2455 89
all 2456
imp 2457 89
= 59 1055
imp 2459 89
all 2460
imp 2461 89
imp 2462 409
imp 400 2463
all 2464
imp 1528 2465
imp 2458 2466
all 2467
all 2468
imp 2469 1213
imp 1213 2469
imp 2471 89
imp 2470 2472
imp 2473 89
imp 2454 2474
imp 2442 2475
spec 2476 5 1757
= 143 253
imp 2478 89
all 2479
imp 2480 89
= 2438 256
imp 2482 89
all 2483
imp 2484 89
= 2273 5
imp 2486 89
all 2487
imp 2488 89
= 2438 5
imp 2490 89
all 2491
imp 2492 89
imp 2489 2493
imp 2485 2494
+ 856 1
= 2496 17
imp 2497 89
all 2498
imp 2499 89
= 2496 5
imp 2501 89
all 2502
imp 2503 89
imp 123 2504
imp 2500 2505
all 2506
spec 140 127 1757
spec 2507 276 2508
spec 2495 255 2509
spec 117 127 1757
mp 2481 2510 2511
mp 2272 2512 1757
mp 2437 2477 2513
mp 2268 2514 1757
mp 2430 1757 1757
intro 2516
intro 2517
mp 2433 2515 2518
intro 2519
dne 2520
s 971
= 720 2522
imp 2523 89
all 2524
imp 2525 89
imp 1592 2465
imp 2526 2527
s 978
= 184 2529
imp 2530 89
all 2531
imp 2532 89
= 59 1099
imp 2534 89
all 2535
imp 2536 89
imp 2537 409
imp 400 2538
all 2539
imp 1621 2540
imp 2533 2541
all 2542
spec 2543 5 1757
spec 2528 1 2544
= 2496 2100
imp 2546 89
all 2547
imp 2548 89
+ 971 1
= 2550 5
imp 2551 89
all 2552
imp 2553 89
imp 2554 1985
imp 1357 2555
spec 1998 255 1999
spec 2556 256 2557
mp 1161 2558 1757
spec 117 255 1757
mp 2549 2559 2560
mp 2104 2545 2561
mp 1425 2562 1757
intro 2563
intro 2564
gen 2565
gen 2566
mp 2429 2521 2567
mp 2411 2426 2568
= 254 253
imp 2570 89
all 2571
imp 2572 89
= 2273 256
imp 2574 89
all 2575
imp 2576 89
imp 2307 1213
imp 2577 2578
spec 2114 127 1757
spec 2579 1 2580
spec 107 276 1757
mp 2573 2581 2582
mp 2090 2583 1757
mp 1111 2569 2584
subst 1213 59 17 2409 2585
intro 2586
mp 2118 1757 2587
= 5 255
imp 2589 89
imp 1357 2527
= 184 978
imp 2592 89
all 2593
imp 2594 89
imp 2595 2541
all 2596
imp 663 2109
all 2598
all 2597
imp 2600 2599
imp 2599 2600
imp 2602 89
imp 2601 2603
= 254 2331
imp 2605 89
all 2606
imp 2607 89
+ 2336 142
= 1099 2609
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
imp 2608 2614
imp 2615 89
= 2496 978
imp 2617 89
all 2618
imp 2619 89
= 2550 1055
imp 2621 89
all 2622
imp 2623 89
* 2522 1099
s 2625
= 7 2626
imp 2627 89
all 2628
imp 2629 89
* 1 2626
+ 2631 5
= 1197 2632
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
imp 2630 2637
imp 2638 89
= 184 1055
imp 2640 89
all 2641
imp 2642 89
= 59 1197
imp 2644 89
all 2645
imp 2646 89
imp 2647 409
imp 400 2648
all 2649
imp 1682 2650
imp 2643 2651
all 2652
all 2653
imp 2654 2465
imp 2465 2654
imp 2656 89
imp 2655 2657
imp 2658 89
imp 2639 2659
imp 2624 2660
spec 2661 127 1757
= 2550 2522
imp 2663 89
all 2664
imp 2665 89
+ 2522 1
= 2667 5
imp 2668 89
all 2669
imp 2670 89
imp 2671 2554
imp 2666 2672
+ 978 1
= 2674 17
imp 2675 89
all 2676
imp 2677 89
= 2674 5
imp 2679 89
all 2680
imp 2681 89
imp 123 2682
imp 2678 2683
all 2684
spec 140 255 1757
spec 2685 256 2686
spec 2673 971 2687
mp 2549 2688 2560
mp 2329 2689 1757
mp 2620 2662 2690
mp 2616 2691 1757
mp 2602 1757 1757
intro 2693
intro 2694
mp 2604 2692 2695
intro 2696
dne 2697
* 255 142
= 59 2699
imp 2700 89
all 2701
imp 2702 89
imp 2703 2109
all 2704
= 625 725
imp 2706 89
all 2707
imp 2708 89
= 592 2699
imp 2710 89
all 2711
imp 2712 89
* 856 255
= 59 2714
imp 2715 89
all 2716
imp 2717 89
imp 2718 412
all 2719
imp 860 412
all 2721
imp 2720 2722
imp 2713 2723
* 856 1
= 2725 17
imp 2726 89
all 2727
imp 2728 89
imp 1210 412
all 2730
imp 897 2731
imp 2729 2732
all 2733
spec 955 127 1757
spec 2734 692 2735
spec 2724 856 2736
= 692 692
spec 2707 17 1757
refl 692
law 2740
mp 2738 2739 2741
intro 2742
mp 2709 2737 2743
s 725
+ 2745 1
= 2746 2184
imp 2747 89
all 2748
imp 2749 89
+ 2189 725
= 1099 2751
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
imp 2750 2756
imp 2757 89
= 2273 2184
imp 2759 89
all 2760
imp 2761 89
+ 2189 255
= 1099 2763
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
imp 2762 2768
imp 2769 89
s 2522
* 2771 1099
s 2772
= 2325 2773
imp 2774 89
all 2775
imp 2776 89
* 1 2773
+ 2778 856
= 1197 2779
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
imp 2777 2784
imp 2785 89
= 7 2773
imp 2787 89
all 2788
imp 2789 89
+ 2778 5
= 1197 2791
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
imp 2790 2796
imp 2797 89
= 255 1
imp 2798 2799
imp 2786 2800
s 2529
* 2802 1197
s 2803
= 184 2804
imp 2805 89
all 2806
imp 2807 89
* 1 2804
+ 2809 17
= 1416 2810
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
imp 2808 2815
imp 2816 89
= 7 2804
imp 2818 89
all 2819
imp 2820 89
+ 2809 5
= 1416 2822
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
imp 2821 2827
imp 2828 89
imp 2829 119
imp 2817 2830
all 2831
= 184 1579
imp 2833 89
all 2834
imp 2835 89
+ 1584 17
= 1519 2837
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
imp 2836 2842
imp 2843 89
imp 1592 119
imp 2844 2845
all 2846
all 2847
= 1612 344
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
imp 342 2853
imp 2854 89
= 1612 356
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
imp 355 2860
imp 2861 89
imp 2862 119
imp 2855 2863
all 2864
all 2865
all 2866
spec 369 1055 1757
spec 2867 978 2868
spec 2848 256 2869
spec 2832 142 2870
spec 2801 692 2871
mp 2770 2872 1757
= 720 2346
imp 2874 89
all 2875
imp 2876 89
+ 2351 127
= 1416 2878
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 2877 2883
imp 2884 89
= 2667 1055
imp 2886 89
all 2887
imp 2888 89
= 2273 2626
imp 2890 89
all 2891
imp 2892 89
+ 2631 255
= 1197 2894
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
imp 2893 2899
imp 2900 89
* 2522 1416
s 2902
= 7 2903
imp 2904 89
all 2905
imp 2906 89
* 1 2903
+ 2908 5
= 1519 2909
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
imp 2907 2914
imp 2915 89
s 590
+ 2917 1
= 2918 2773
imp 2919 89
all 2920
imp 2921 89
+ 2778 590
= 1197 2923
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
imp 2922 2928
imp 2929 89
imp 2916 2930
imp 2901 2931
imp 2889 2932
+ 2529 1
= 2934 1099
imp 2935 89
all 2936
imp 2937 89
* 2529 1197
s 2939
= 184 2940
imp 2941 89
all 2942
imp 2943 89
* 1 2940
+ 2945 17
= 1416 2946
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
imp 2944 2951
imp 2952 89
* 2529 1519
s 2954
= 7 2955
imp 2956 89
all 2957
imp 2958 89
* 1 2955
+ 2960 5
= 1612 2961
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
imp 2959 2966
imp 2967 89
= 1066 2804
imp 2969 89
all 2970
imp 2971 89
+ 2809 69
= 1416 2973
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
imp 2972 2978
imp 2979 89
imp 2968 2980
imp 2953 2981
imp 2938 2982
all 2983
= 720 1197
imp 2985 89
all 2986
imp 2987 89
* 276 1612
s 2989
= 7 2990
imp 2991 89
all 2992
imp 2993 89
* 1 2990
+ 2995 5
= 1673 2996
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
imp 2994 3001
imp 3002 89
* 1067 1416
s 3004
= 1066 3005
imp 3006 89
all 3007
imp 3008 89
* 1 3005
+ 3010 69
= 1519 3011
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
imp 3009 3016
imp 3017 89
imp 3003 3018
imp 2844 3019
imp 2988 3020
all 3021
all 3022
spec 3023 255 1757
spec 2984 127 3024
spec 2933 17 3025
mp 2329 3026 1757
mp 2616 3027 1757
mp 2885 3028 1757
mp 2758 2873 3029
subst 2465 142 692 3030 1757
mp 2705 2744 3031
mp 2599 2698 3032
spec 2597 5 3033
spec 2591 1 3034
imp 742 1985
imp 136 3036
spec 225 5 1757
spec 3037 255 3038
= 720 6
imp 3040 89
all 3041
imp 3042 89
imp 3043 136
spec 524 5 1757
spec 3044 255 3045
mp 2104 3046 1757
mp 1409 3039 3047
mp 2590 3048 1757
mp 1161 3035 3049
mp 1425 3050 1757
mp 2111 1757 3051
intro 3052
= 254 2903
imp 3054 89
all 3055
imp 3056 89
+ 2908 142
= 1519 3058
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
imp 3057 3063
imp 3064 89
imp 2916 2179
imp 3065 3066
= 184 2955
imp 3068 89
all 3069
imp 3070 89
+ 2960 17
= 1612 3072
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
imp 3071 3077
imp 3078 89
imp 2968 119
imp 3079 3080
all 3081
= 184 2990
imp 3083 89
all 3084
imp 3085 89
+ 2995 17
= 1673 3087
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
imp 3086 3092
imp 3093 89
imp 3003 119
imp 3094 3095
all 3096
all 3097
= 1728 344
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
imp 342 3103
imp 3104 89
= 1728 356
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
imp 355 3110
imp 3111 89
imp 3112 119
imp 3105 3113
all 3114
all 3115
all 3116
spec 369 1197 1757
spec 3117 1099 3118
spec 3098 255 3119
spec 3082 17 3120
spec 3067 1 3121
mp 2885 3122 1757
* 6 1416
s 3124
= 184 3125
imp 3126 89
all 3127
imp 3128 89
* 1 3125
+ 3130 17
= 1519 3131
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
imp 3129 3136
imp 3137 89
subst 3138 5 255 1757 1757
mp 2359 3123 3139
= 481 725
imp 3141 89
all 3142
imp 3143 89
= 625 2699
imp 3145 89
all 3146
imp 3147 89
imp 2720 2413
imp 3148 3149
= 592 17
imp 3151 89
all 3152
imp 3153 89
imp 897 2722
imp 3154 3155
all 3156
spec 955 17 1757
spec 3157 692 3158
spec 3150 856 3159
= 880 692
spec 3142 127 1757
= 1 725
* 1 142
= 625 3164
spec 66 127 1757
spec 3165 17 3166
subst 3163 692 880 3167 2741
mp 3161 3162 3168
intro 3169
mp 3144 3160 3170
mp 2705 3171 3031
subst 2465 17 1 3140 3172
mp 2111 1757 3173
intro 3174
mp 2590 3053 3175
intro 3176
dne 3177
intro 3178
intro 3179
gen 3180
gen 3181
intro 3182
mp 2119 2588 3183
intro 3184
mp 2122 1757 3185
intro 3186
gen 3187
mp 2092 2099 3188
intro 3189
dne 3190
mp 2075 1757 3191
intro 3192
gen 3193
mp 2032 2061 3194
intro 3195
dne 3196
intro 3197
intro 3198
gen 3199
intro 3200
gen 3201
mp 1818 2018 3202
intro 3203
intro 3204
intro 3205
intro 3206
gen 3207
gen 3208
gen 3209
gen 3210
gen 3211
gen 3212
mp 1134 1785 3213
intro 3214
imp 533 922
spec 3216 1 1757
imp 963 529
imp 529 963
imp 3219 89
imp 3218 3220
imp 2703 533
imp 533 2703
imp 3223 89
imp 3222 3224
imp 3225 89
imp 1111 3226
* 856 17
= 59 3228
imp 3229 89
all 3230
imp 3231 89
imp 3232 400
imp 400 3232
imp 3234 89
imp 3233 3235
imp 3236 89
imp 1213 3237
all 3238
spec 948 127 1757
spec 3239 17 3240
spec 3227 1 3241
= 70 127
imp 3243 89
all 3244
imp 3245 89
imp 951 897
imp 3246 3247
spec 955 1 1757
spec 954 5 3249
spec 3248 127 3250
mp 400 3251 1757
imp 663 922
all 3253
imp 2722 1111
spec 958 127 1757
spec 3255 5 3256
mp 3254 3257 1757
mp 2070 3252 3258
mp 1220 3242 3259
mp 3218 1757 1757
intro 3261
intro 3262
mp 3221 3260 3263
intro 3264
dne 3265
mp 963 3266 1757
mp 529 3217 3267
mp 400 3268 1757
intro 3269
intro 3270
gen 3271
intro 3272
intro 3273
gen 3274
gen 3275
gen 3276
mp 970 3215 3277
intro 3278
mp 529 3217 1757
mp 400 3280 1757
intro 3281
intro 3282
gen 3283
intro 3284
gen 3285
gen 3286
mp 959 3279 3287
intro 3288
= 70 255
imp 3290 89
all 3291
imp 3292 89
= 592 5
imp 3294 89
all 3295
imp 3296 89
imp 3297 386
imp 3293 3298
spec 831 1 1757
spec 830 127 3300
spec 3299 17 3301
mp 533 3302 1757
mp 650 3303 1757
mp 529 3217 3304
mp 400 3305 1757
intro 3306
intro 3307
gen 3308
intro 3309
intro 3310
gen 3311
gen 3312
gen 3313
mp 956 3289 3314
intro 3315
imp 884 400
imp 400 884
imp 3318 89
imp 3317 3319
* 127 142
= 59 3321
imp 3322 89
all 3323
imp 3324 89
imp 3325 529
imp 529 3325
imp 3327 89
imp 3326 3328
imp 3329 89
imp 1220 3330
= 59 161
imp 3332 89
all 3333
imp 3334 89
imp 3335 533
imp 533 3335
imp 3337 89
imp 3336 3338
imp 3339 89
imp 924 3340
all 3341
spec 936 5 1757
spec 3342 17 3343
spec 3331 1 3344
mp 940 3345 1757
mp 3317 1757 1757
intro 3347
intro 3348
mp 3320 3346 3349
intro 3350
dne 3351
* 5 17
* 1 127
= 481 3354
spec 66 17 1757
spec 3355 5 3356
subst 386 69 3353 3357 1757
mp 884 3352 3358
intro 3359
mp 941 1757 3360
= 1 692
refl 69
law 3363
subst 3362 69 3353 3357 3364
= 70 163
imp 3366 89
all 3367
imp 3368 89
imp 3246 3369
spec 920 1 1757
spec 919 5 3371
spec 3370 17 3372
mp 400 3373 1757
subst 386 3353 69 3365 3374
intro 3375
mp 942 3361 3376
intro 3377
intro 3378
gen 3379
gen 3380
gen 3381
mp 949 3316 3382
intro 3383
* 17 51
spec 53 17 1757
= 59 163
imp 3387 89
all 3388
imp 3389 89
imp 529 408
imp 400 3391
all 3392
imp 3393 89
imp 901 3394
imp 3395 89
imp 3396 89
imp 97 3397
imp 3398 89
= 55 127
imp 3400 89
all 3401
imp 3402 89
imp 533 408
imp 529 3404
all 3405
imp 3406 89
imp 3403 3407
imp 3408 89
imp 3409 89
imp 901 3410
imp 3411 89
* 142 51
= 59 3413
imp 3414 89
all 3415
imp 3416 89
imp 963 3417
imp 3335 3418
imp 3412 3419
= 55 142
imp 3421 89
all 3422
imp 3423 89
imp 663 408
imp 533 3425
all 3426
imp 3427 89
imp 3424 3428
imp 3429 89
imp 3430 89
imp 3403 3431
imp 3432 89
= 59 3385
imp 3434 89
all 3435
imp 3436 89
imp 879 3437
imp 884 3438
imp 3433 3439
all 3440
imp 860 533
imp 663 3442
all 3443
imp 3444 89
imp 851 3445
imp 3446 89
imp 3447 89
imp 855 3448
imp 3449 89
imp 874 884
imp 879 3451
imp 3450 3452
all 3453
all 3454
spec 891 1 1757
spec 890 5 3456
spec 3455 51 3457
spec 3441 17 3458
spec 3420 1 3459
spec 912 1 1757
spec 911 5 3461
mp 924 3462 1757
mp 3399 3460 3463
* 1 17
= 3465 70
spec 3388 17 1757
= 1 163
spec 3355 1 3356
refl 70
law 3470
subst 3468 70 3465 3469 3471
mp 3466 3467 3472
intro 3473
mp 3390 3464 3474
mp 928 3475 1757
subst 386 3385 17 3386 3476
intro 3477
mp 929 1757 3478
= 70 142
imp 3480 89
all 3481
imp 3482 89
= 70 623
imp 3484 89
all 3485
imp 3486 89
imp 3483 3487
spec 919 17 3371
spec 3488 5 3489
mp 529 3490 1757
intro 3491
mp 930 3479 3492
intro 3493
intro 3494
gen 3495
gen 3496
gen 3497
mp 937 3384 3498
intro 3499
= 625 692
imp 3501 89
all 3502
imp 3503 89
* 127 64
= 3505 69
spec 3502 64 1757
* 142 3353
= 3508 1
* 481 5
* 623 17
= 3511 3465
refl 3510
law 3513
subst 3512 481 17 1757 3514
= 1 3511
* 623 1
* 142 59
= 3517 3518
* 590 1
* 255 59
= 3520 3521
all 3522
spec 86 127 1757
spec 3523 1 3524
spec 3519 5 3525
subst 3516 3510 3505 3526 3514
subst 3509 3510 69 3515 3527
mp 3506 3507 3528
intro 3529
mp 3504 1757 3530
intro 3531
gen 3532
mp 558 1757 3533
intro 3534
dne 3535
intro 3536
gen 3537
gen 3538
gen 3539
mp 921 3500 3540
intro 3541
spec 97 5 1757
mp 901 1757 3543
spec 97 1 1757
mp 97 1757 3545
spec 894 1 1757
spec 893 51 3547
mp 409 3548 3281
intro 3549
intro 3550
gen 3551
mp 904 3546 3552
intro 3553
mp 907 3544 3554
intro 3555
intro 3556
gen 3557
gen 3558
mp 913 3542 3559
intro 3560
spec 92 5 1757
subst 567 5 1 1757 3562
intro 3563
gen 3564
gen 3565
mp 895 3561 3566
intro 3567
imp 499 89
* 127 856
= 59 3570
imp 3571 89
all 3572
imp 3573 89
* 127 255
= 59 3575
imp 3576 89
all 3577
imp 3578 89
* 142 971
= 59 3580
imp 3581 89
all 3582
imp 3583 89
* 142 856
= 59 3585
imp 3586 89
all 3587
imp 3588 89
imp 3589 400
imp 3584 3590
all 3591
imp 3592 89
imp 3579 3593
imp 3594 89
imp 3595 89
imp 3574 3596
imp 3597 89
imp 3598 89
all 3599
* 255 978
= 59 3601
imp 3602 89
all 3603
imp 3604 89
imp 3605 534
all 3606
imp 3607 89
imp 400 3608
imp 3609 89
imp 3610 89
imp 3584 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
* 5 127
* 5 142
spec 826 3618 1757
spec 3616 3617 3619
= 70 3321
imp 3621 89
all 3622
imp 3623 89
= 481 3575
imp 3625 89
all 3626
imp 3627 89
= 481 3570
imp 3629 89
all 3630
imp 3631 89
mp 3595 1757 1757
intro 3633
intro 3634
mp 3597 1757 3635
intro 3636
dne 3637
mp 3592 1757 1757
intro 3639
intro 3640
mp 3594 3638 3641
intro 3642
dne 3643
spec 3591 17 3644
= 870 870
spec 3630 255 1757
refl 870
law 3648
mp 3646 3647 3649
intro 3650
mp 3632 3645 3651
= 875 875
spec 3626 142 1757
refl 875
law 3655
mp 3653 3654 3656
intro 3657
mp 3628 3652 3658
* 142 255
= 481 3660
imp 3661 89
all 3662
imp 3663 89
= 70 3660
imp 3665 89
all 3666
imp 3667 89
= 625 5
imp 3669 89
all 3670
imp 3671 89
imp 567 3672
imp 650 3673
imp 386 3297
imp 3154 3675
all 3676
spec 831 17 1757
spec 3677 5 3678
spec 3674 3321 3679
= 481 3585
imp 3681 89
all 3682
imp 3683 89
= 481 3580
imp 3685 89
all 3686
imp 3687 89
* 255 971
= 59 3689
imp 3690 89
all 3691
imp 3692 89
imp 3693 529
imp 3605 3694
= 70 3585
imp 3696 89
all 3697
imp 3698 89
all 3695
imp 3700 89
imp 3699 3701
= 70 3580
imp 3703 89
all 3704
imp 3705 89
imp 3702 89
imp 3707 89
imp 3706 3708
mp 3707 1757 1757
intro 3710
intro 3711
mp 3709 1757 3712
intro 3713
dne 3714
mp 3700 1757 1757
intro 3716
intro 3717
mp 3702 3715 3718
intro 3719
dne 3720
spec 3695 17 3721
mp 3688 3722 1757
mp 3684 3723 1757
mp 559 3680 3724
* 255 856
= 59 3726
imp 3727 89
all 3728
imp 3729 89
* 255 17
* 3731 1
= 3732 590
imp 3733 89
all 3734
imp 3735 89
imp 386 3736
* 3228 1
* 856 5
= 3738 3739
imp 3740 89
all 3741
imp 3742 89
imp 386 3743
all 3744
spec 840 127 1757
spec 3745 1 3746
spec 3737 142 3747
imp 1210 860
imp 2108 3749
= 592 856
imp 3751 89
all 3752
imp 3753 89
all 3750
imp 3755 89
imp 3754 3756
= 592 971
imp 3758 89
all 3759
imp 3760 89
imp 3757 89
imp 3762 89
imp 3761 3763
mp 3762 1757 1757
intro 3765
intro 3766
mp 3764 1757 3767
intro 3768
dne 3769
mp 3755 1757 1757
intro 3771
intro 3772
mp 3757 3770 3773
intro 3774
dne 3775
spec 3750 1 3776
= 3517 3580
imp 3778 89
all 3779
imp 3780 89
imp 778 89
= 142 0
imp 3783 89
imp 3736 386
imp 3784 3785
= 255 0
imp 3787 89
imp 3743 386
imp 3788 3789
all 3790
spec 846 127 1757
spec 3791 1 3792
spec 3786 856 3793
mp 3782 3794 1757
= 1 623
refl 481
law 3797
subst 3796 481 5 1757 3798
mp 3706 1757 1757
intro 3800
intro 3801
mp 3709 1757 3802
intro 3803
dne 3804
subst 3605 5 481 3799 3805
mp 3781 3795 3806
mp 1210 3777 3807
= 3517 3585
imp 3809 89
all 3810
imp 3811 89
spec 3786 255 3793
mp 3782 3813 1757
mp 3699 1757 1757
intro 3815
intro 3816
mp 3702 3715 3817
intro 3818
dne 3819
subst 3693 5 481 3799 3820
mp 3812 3814 3821
mp 860 3808 3822
mp 663 3748 3823
subst 3730 481 5 1757 3824
mp 3668 3725 3825
mp 3664 1757 3826
intro 3827
gen 3828
mp 566 3659 3829
intro 3830
dne 3831
mp 3624 1757 3832
intro 3833
gen 3834
mp 3600 3620 3835
intro 3836
dne 3837
mp 884 1757 3838
intro 3839
= 1 880
= 3354 0
refl 5
law 3843
subst 500 5 0 1757 3844
spec 49 17 1757
subst 3842 0 5 3845 3846
refl 3353
law 3848
subst 3841 3353 0 3847 3849
spec 102 1 1757
subst 386 0 3353 3850 3851
mp 884 1757 3852
intro 3853
mp 3569 3840 3854
intro 3855
dne 3856
intro 3857
intro 3858
intro 3859
gen 3860
gen 3861
gen 3862
gen 3863
gen 3864
mp 892 3568 3865
intro 3866
spec 557 1 1757
= 142 208
imp 3869 89
all 3870
spec 213 127 1757
mp 3782 3872 1757
= 163 17
* 163 208
= 3875 235
* 161 208
* 127 208
= 3877 3878
= 161 127
imp 3879 3880
* 2414 208
= 3882 236
= 2414 5
imp 3883 3884
all 3885
spec 244 163 1757
spec 3886 17 3887
spec 3881 1 3888
* 161 1
= 3890 481
* 161 255
= 3892 1
* 725 5
* 2699 17
= 3895 1
* 1 255
= 592 3897
spec 66 142 1757
spec 3898 17 3899
subst 3896 161 875 3900 1757
* 5 3321
= 1 3895
* 3321 5
* 3660 17
= 3905 1
* 127 3618
* 142 870
= 3908 1
* 3617 142
* 875 1
* 17 625
= 3911 3912
* 163 1
* 127 59
= 3914 3915
all 3916
spec 86 5 1757
spec 3917 127 3918
spec 3913 142 3919
* 163 142
= 3892 3897
spec 3165 5 3166
refl 3921
law 3924
subst 3922 163 3617 3923 3925
= 1 3892
* 142 70
= 3890 3928
spec 3523 5 3524
spec 3929 142 3930
subst 3927 3921 3907 3931 3925
subst 3909 3921 3910 3926 3932
subst 3909 3910 3902 3920 3933
* 127 623
* 142 3731
= 3936 625
spec 3898 5 3899
refl 3935
law 3939
subst 3937 623 3618 3938 3940
* 3660 1
* 142 592
= 3942 3943
spec 3523 142 3524
spec 3944 5 3945
subst 3906 3935 3907 3941 3946
subst 3906 3907 3902 3934 3947
= 3895 3465
spec 3898 127 3899
refl 3894
law 3951
subst 3949 725 3321 3950 3952
subst 3896 3904 3902 3948 3953
subst 3903 3894 3902 3954 3952
subst 3893 3910 3902 3920 3926
subst 3893 3902 3894 3955 3956
subst 3893 3894 875 3901 3957
subst 3891 142 208 1757 3958
mp 3876 3889 3959
mp 3874 1757 3960
intro 3961
gen 3962
mp 3871 3873 3963
intro 3964
dne 3965
mp 383 3868 3966
intro 3967
mp 559 1757 3968
intro 3969
gen 3970
mp 836 1757 3971
intro 3972
dne 3973
intro 3974
intro 3975
gen 3976
gen 3977
gen 3978
mp 847 3867 3979
intro 3980
* 725 1
= 3982 161
imp 3983 89
all 3984
imp 3985 89
spec 3984 1 1757
= 3894 1
* 127 70
* 142 163
= 3990 625
refl 3989
law 3992
subst 3991 70 5 1757 3993
* 1 880
= 1 3990
= 3990 1
* 127 3465
* 142 3617
= 3999 1
* 1 692
* 5 725
= 4002 59
refl 4001
law 4004
subst 4003 692 880 3167 4005
* 3354 17
* 3618 1
* 5 625
= 4008 4009
spec 86 1 1757
spec 85 127 4011
spec 4010 17 4012
* 481 17
* 623 127
= 4015 3354
spec 3165 1 3166
refl 4014
law 4018
subst 4016 481 3354 4017 4019
= 1 4015
spec 3519 17 3525
subst 4021 4014 3998 4022 4019
subst 4000 4014 4007 4020 4023
subst 4000 4007 4001 4013 4024
subst 4000 4001 3995 4006 4025
subst 3991 70 3465 3469 3993
subst 3997 3998 3995 4026 4027
subst 3996 3989 3995 4028 3993
* 880 1
= 3904 1
* 17 3354
= 3907 1
* 3465 127
* 3617 1
* 5 481
= 4035 4036
spec 85 17 4011
spec 4037 127 4038
* 70 127
= 3921 3164
refl 4040
law 4042
subst 4041 70 3465 3469 4043
= 1 3921
all 3519
spec 86 17 1757
spec 4046 1 4047
spec 3916 127 4048
subst 4045 4040 4032 4049 4043
subst 4033 4040 4034 4044 4050
subst 4033 4034 3995 4039 4051
* 17 481
= 3935 481
refl 4053
law 4055
subst 4054 481 3354 4017 4056
* 3321 1
* 127 625
= 4058 4059
spec 4046 127 4047
spec 4060 1 4061
subst 4031 4053 4032 4057 4062
subst 4031 4032 3995 4052 4063
= 3894 64
refl 833
law 4066
subst 4065 692 880 3167 4067
subst 3988 4030 3995 4064 4068
subst 3988 3995 3989 4029 4069
subst 3988 3989 163 3994 4070
mp 834 3987 4071
intro 4072
mp 3986 1757 4073
intro 4074
gen 4075
mp 385 1757 4076
intro 4077
dne 4078
intro 4079
gen 4080
gen 4081
gen 4082
mp 841 3981 4083
intro 4084
= 625 17
imp 4086 89
all 4087
imp 4088 89
= 592 127
imp 4090 89
all 4091
imp 4092 89
= 3518 17
spec 4091 59 1757
* 255 69
= 4096 1
* 3731 5
= 4098 1
= 4098 64
refl 3517
law 4101
subst 4100 623 127 1757 4102
subst 4099 481 17 1757 4103
= 1 4098
* 255 70
= 3732 4106
* 3739 1
* 856 59
= 4108 4109
all 4110
spec 86 142 1757
spec 4111 5 4112
spec 4107 1 4113
subst 4105 3517 3518 4114 4102
subst 4097 3517 17 4104 4115
mp 4094 4095 4116
intro 4117
mp 4093 1757 4118
intro 4119
gen 4120
mp 558 1757 4121
intro 4122
dne 4123
mp 4089 1757 4124
intro 4125
gen 4126
mp 558 1757 4127
intro 4128
dne 4129
intro 4130
intro 4131
gen 4132
gen 4133
gen 4134
mp 832 4085 4135
intro 4136
= 25 17
imp 4138 89
all 4139
imp 4140 89
imp 663 534
all 4142
imp 4143 89
imp 400 4144
imp 4145 89
imp 4146 89
imp 533 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 1138 4152
imp 1092 821
all 4154
spec 824 5 1757
spec 4155 5 4156
spec 4153 1 4157
spec 107 5 1757
mp 4141 4158 4159
gen 4160
gen 4161
mp 827 4137 4162
intro 4163
= 25 276
imp 4165 89
all 4166
imp 4167 89
imp 4168 821
all 4169
all 4170
imp 824 4171
all 4172
= 25 0
imp 4174 89
all 4175
imp 4176 89
imp 4177 821
all 4178
all 4179
ind 824
imp 529 427
all 4182
imp 4183 89
imp 92 4184
imp 4185 89
imp 4186 89
imp 400 4187
imp 4188 89
spec 819 1 1757
= 70 17
imp 4191 89
all 4192
imp 4193 89
imp 529 529
imp 400 4195
all 4196
imp 4197 89
imp 4194 4198
imp 4199 89
imp 4200 89
imp 386 4201
imp 4202 89
spec 425 5 1757
mp 4177 4204 1757
subst 500 5 0 4205 3844
spec 435 1 1757
subst 4203 0 5 4206 4207
mp 4189 4190 4208
intro 4209
intro 4210
gen 4211
gen 4212
mp 4180 4181 4213
imp 474 1852
= 482 17
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
imp 459 4220
imp 4221 89
imp 480 4222
imp 4223 89
imp 4215 4224
imp 4225 89
imp 4226 89
all 4227
spec 521 1 1757
spec 520 5 4229
imp 808 89
all 4231
imp 4232 89
imp 680 89
all 4234
imp 1175 821
imp 1409 821
all 4237
spec 4238 1 1757
spec 4236 17 4239
= 7 253
imp 4241 89
all 4242
imp 4243 89
spec 524 1 1757
spec 523 127 4245
= 128 253
imp 4247 89
all 4248
imp 4249 89
imp 2051 201
imp 788 4251
= 720 17
imp 4253 89
all 4254
imp 4255 89
imp 123 1985
imp 4256 4257
all 4258
spec 140 208 1757
spec 4259 17 4260
spec 4252 276 4261
mp 4223 1757 1757
intro 4263
intro 4264
mp 4225 1757 4265
intro 4266
dne 4267
= 0 17
imp 4269 89
= 0 1
imp 4271 89
imp 4272 375
imp 112 4273
spec 225 0 1757
spec 4274 17 4275
spec 112 17 1757
mp 1822 4276 4277
refl 0
law 4279
subst 206 0 17 1757 4280
mp 474 1757 4281
intro 4282
mp 4270 4278 4283
mp 480 4268 4284
mp 459 1757 1757
intro 4286
intro 4287
mp 4221 4285 4288
intro 4289
dne 4290
mp 459 4262 4291
mp 4250 4292 1757
mp 4244 4246 4293
mp 1302 4240 4294
imp 860 664
all 4296
imp 4297 89
imp 533 4298
imp 4299 89
imp 4300 89
imp 663 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
spec 4304 1 1757
= 17 127
imp 3783 4308
= 371 255
imp 4310 89
all 4311
imp 4312 89
+ 592 127
= 4314 142
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
imp 724 4319
imp 4320 89
imp 4313 4321
imp 4322 89
imp 4309 4323
imp 4324 89
imp 860 400
imp 533 4326
all 4327
imp 4328 89
imp 663 4329
imp 4330 89
imp 4331 89
imp 529 4332
imp 4333 89
imp 4334 4303
imp 4325 4335
= 5 142
imp 3787 4337
= 371 856
imp 4339 89
all 4340
imp 4341 89
+ 2725 17
= 4343 255
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
imp 1161 4348
imp 4349 89
imp 4342 4350
imp 4351 89
imp 4338 4352
imp 4353 89
imp 1210 400
imp 529 4355
all 4356
imp 4357 89
imp 860 4358
imp 4359 89
imp 4360 89
imp 400 4361
imp 4362 89
imp 1210 4326
all 4364
imp 4365 89
imp 663 4366
imp 4367 89
imp 4368 89
imp 860 4369
imp 4370 89
imp 4363 4371
imp 4354 4372
all 4373
= 856 0
imp 4375 779
= 371 971
imp 4377 89
all 4378
imp 4379 89
* 971 1
+ 4381 17
= 4382 127
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
imp 2458 4387
imp 4388 89
imp 4380 4389
imp 4390 89
imp 4376 4391
imp 4392 89
imp 2108 400
imp 529 4394
all 4395
imp 4396 89
imp 1210 4397
imp 4398 89
imp 4399 89
imp 400 4400
imp 4401 89
imp 2108 543
all 4403
imp 4404 89
imp 529 4405
imp 4406 89
imp 4407 89
imp 1210 4408
imp 4409 89
imp 4402 4410
imp 4393 4411
all 4412
all 4413
spec 813 127 1757
spec 4414 17 4415
spec 4374 5 4416
spec 4336 1 4417
mp 800 4418 1757
mp 680 4419 1757
mp 808 4307 4420
intro 4421
mp 4306 1757 4422
intro 4423
gen 4424
mp 4235 4295 4425
intro 4426
dne 4427
mp 4233 1757 4428
intro 4429
gen 4430
mp 4228 4230 4431
intro 4432
dne 4433
mp 821 1757 4434
intro 4435
subst 4203 0 5 3845 4207
mp 4189 4190 4437
intro 4438
mp 821 1757 4439
intro 4440
mp 3569 4436 4441
intro 4442
dne 4443
intro 4444
gen 4445
gen 4446
intro 4447
gen 4448
mp 4173 4214 4449
mp 825 4164 4450
intro 4451
imp 663 4326
all 4453
imp 4454 89
imp 663 4455
imp 4456 89
imp 4457 89
imp 533 4458
imp 4459 89
imp 4460 4303
imp 860 534
all 4462
imp 4463 89
imp 400 4464
imp 4465 89
imp 4466 89
imp 663 4467
imp 4468 89
imp 529 4326
all 4470
imp 4471 89
imp 663 4472
imp 4473 89
imp 4474 89
imp 400 4475
imp 4476 89
imp 4469 4477
all 4478
spec 554 17 1757
spec 4479 127 4480
spec 4461 1 4481
+ 142 592
= 601 4483
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
+ 142 3739
+ 255 2725
= 4491 4492
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
imp 4334 4460
imp 4499 4500
* 971 5
+ 255 4502
+ 127 4381
= 4503 4504
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 663 4355
all 4512
imp 4513 89
imp 860 4514
imp 4515 89
imp 4516 89
imp 533 4517
imp 4518 89
imp 4519 4363
imp 4511 4520
all 4521
* 978 5
+ 142 4523
* 978 1
+ 127 4525
= 4524 4526
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 533 4394
all 4534
imp 4535 89
imp 1210 4536
imp 4537 89
imp 4538 89
imp 529 4539
imp 4540 89
imp 4541 4402
imp 4533 4542
all 4543
all 4544
spec 685 127 1757
spec 4545 5 4546
spec 4522 17 4547
spec 4501 1 4548
imp 3783 475
+ 592 5
= 4551 142
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
imp 734 4556
imp 4557 89
imp 4313 4558
imp 4559 89
imp 4550 4560
imp 4561 89
+ 17 3739
= 4563 4492
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4562 4570
= 1 142
imp 499 4572
= 506 255
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 249 4578
imp 4579 89
imp 505 4580
imp 4581 89
imp 4573 4582
imp 4583 89
+ 856 481
= 578 4585
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4584 4592
all 4593
spec 776 17 1757
spec 4594 127 4595
spec 4571 5 4596
mp 800 4597 1757
mp 4490 4549 4598
mp 680 4599 1757
mp 672 4482 4600
intro 4601
intro 4602
gen 4603
gen 4604
gen 4605
gen 4606
mp 814 4452 4607
intro 4608
imp 474 206
+ 163 1
= 4611 142
imp 4612 89
imp 691 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 480 4618
imp 4619 89
imp 4610 4620
imp 4621 89
imp 4622 89
all 4623
= 460 255
imp 4625 89
imp 459 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
imp 505 4631
imp 4632 89
imp 710 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
spec 718 17 1757
spec 4638 5 4639
+ 255 625
= 624 4641
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
spec 4646 1 1757
+ 5 70
* 17 0
+ 127 4651
= 4650 4652
spec 768 0 1757
= 578 1
+ 163 17
= 4656 1
* 127 0
+ 142 4658
= 1 4659
= 4659 1
+ 127 0
add0 127
law 4663
= 4659 143
mul0 17
law 4666
refl 4652
law 4668
subst 4665 4651 0 4667 4669
subst 4661 4662 127 4664 4670
subst 4660 4652 127 4671 4669
= 5 127
imp 474 4673
= 184 127
imp 4675 89
all 4676
imp 4677 89
+ 481 17
= 4679 142
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
imp 4678 4684
imp 4685 89
imp 480 4686
imp 4687 89
imp 4674 4688
imp 4689 89
imp 778 499
= 162 255
imp 4692 89
imp 734 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 784 4698
imp 4699 89
imp 4691 4700
imp 4701 89
imp 778 4572
+ 625 5
= 4704 255
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
imp 691 4709
imp 4710 89
imp 784 4711
imp 4712 89
imp 4703 4713
imp 4714 89
imp 4715 4612
imp 4702 4716
imp 3783 499
+ 3731 1
= 4719 856
imp 4720 89
imp 2096 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4313 4726
imp 4727 89
imp 4718 4728
imp 4729 89
= 1 255
imp 3783 4731
= 4551 856
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 734 4737
imp 4738 89
imp 4313 4739
imp 4740 89
imp 4732 4741
imp 4742 89
imp 4743 736
imp 4730 4744
all 4745
= 693 971
imp 4747 89
imp 691 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 480 4753
imp 4754 89
imp 687 4755
imp 4756 89
= 1 856
imp 474 4758
= 482 971
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 459 4764
imp 4765 89
imp 480 4766
imp 4767 89
imp 4759 4768
imp 4769 89
= 460 856
imp 4770 4771
imp 4757 4772
all 4773
all 4774
spec 764 127 1757
spec 4775 17 4776
spec 4746 1 4777
spec 4717 5 4778
mp 4622 4779 1757
mp 4690 4780 1757
subst 4657 127 4652 4672 4781
+ 3465 5
= 1 4656
= 4656 42
refl 506
law 4786
subst 4785 70 3465 3469 4787
subst 4784 506 4783 4788 4787
+ 5 3465
= 25 42
spec 15 5 1757
spec 4791 3465 4792
= 578 25
refl 4650
law 4795
subst 4794 70 3465 3469 4796
subst 4655 4790 4783 4793 4797
subst 4655 4783 506 4789 4798
subst 4655 506 4652 4782 4799
mp 4653 4654 4800
intro 4801
mp 770 4649 4802
intro 4803
mp 4648 1757 4804
intro 4805
gen 4806
mp 4624 4640 4807
intro 4808
dne 4809
intro 4810
gen 4811
gen 4812
gen 4813
mp 777 4609 4814
intro 4815
imp 778 474
+ 725 1
= 4818 255
imp 4819 89
imp 734 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 784 4825
imp 4826 89
imp 4817 4827
imp 4828 89
imp 4715 697
imp 4829 4830
imp 784 4831
imp 4743 739
imp 4730 4833
imp 4313 4834
all 4835
imp 4771 89
imp 459 4837
imp 4838 89
imp 4770 4839
imp 4757 4840
imp 480 4841
all 4842
all 4843
spec 758 127 1757
spec 4844 17 4845
spec 4836 5 4846
spec 4832 1 4847
mp 480 4848 4284
mp 704 4849 1757
mp 493 4850 1757
mp 461 1757 1757
intro 4852
intro 4853
mp 463 4851 4854
intro 4855
dne 4856
mp 461 1757 4857
intro 4858
+ 692 5
= 4860 1
mp 476 1757 1757
intro 4862
intro 4863
mp 492 1757 4864
intro 4865
dne 4866
mp 474 4867 1757
spec 3 1 1757
= 4860 13
= 692 1
* 0 5
spec 49 5 1757
= 692 3465
subst 4874 17 0 1757 3364
subst 4871 4872 0 4873 4875
refl 460
law 4877
subst 4870 69 0 4876 4878
subst 4861 2 1 4869 4879
subst 4861 1 127 4868 4880
mp 461 1757 4881
intro 4882
mp 842 4859 4883
intro 4884
dne 4885
intro 4886
intro 4887
gen 4888
gen 4889
gen 4890
gen 4891
mp 765 4816 4892
intro 4893
mp 701 1757 1757
intro 4895
intro 4896
mp 703 1757 4897
intro 4898
dne 4899
mp 480 4900 1757
= 4860 142
imp 4902 89
imp 788 4903
imp 4904 89
= 789 255
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
imp 788 4910
imp 4911 89
imp 724 4907
imp 4913 89
+ 2699 1
= 4915 856
imp 4916 89
imp 2096 4917
imp 4918 89
imp 779 89
imp 2179 4920
= 184 255
imp 4922 89
all 4923
imp 4924 89
+ 725 5
= 4926 255
imp 4927 89
imp 4925 4928
imp 4929 89
+ 2699 17
= 4931 856
imp 4932 89
imp 1232 4933
imp 4934 89
+ 590 1
= 4936 856
imp 4937 89
imp 2096 4938
imp 4939 89
= 142 5
imp 4941 742
imp 4942 89
imp 4940 4943
imp 4935 4944
= 254 971
imp 4946 89
all 4947
imp 4948 89
+ 2714 127
= 4950 971
imp 4951 89
imp 4949 4952
imp 4953 89
= 7 971
imp 4955 89
all 4956
imp 4957 89
+ 3739 1
= 4959 971
imp 4960 89
imp 4958 4961
imp 4962 89
= 255 5
imp 2179 89
imp 4964 4965
imp 4966 89
imp 4963 4967
imp 4954 4968
all 4969
= 720 978
imp 4971 89
all 4972
imp 4973 89
* 971 856
+ 4975 17
= 4976 978
imp 4977 89
imp 4974 4978
imp 4979 89
= 7 978
imp 4981 89
all 4982
imp 4983 89
+ 4502 1
= 4985 978
imp 4986 89
imp 4984 4987
imp 4988 89
= 856 5
imp 4990 742
imp 4991 89
imp 4989 4992
imp 4980 4993
all 4994
all 4995
* 978 127
+ 4997 17
= 4998 1055
imp 4999 89
imp 2379 5000
imp 5001 89
= 7 1055
imp 5003 89
all 5004
imp 5005 89
+ 4523 1
= 5007 1055
imp 5008 89
imp 5006 5009
imp 5010 89
imp 5011 744
imp 5002 5012
all 5013
all 5014
all 5015
= 726 1099
imp 5017 89
imp 724 5018
imp 5019 89
= 735 1099
imp 5021 89
imp 734 5022
imp 5023 89
imp 5024 744
imp 5020 5025
all 5026
all 5027
all 5028
all 5029
spec 751 255 1757
spec 5030 142 5031
spec 5016 127 5032
spec 4996 5 5033
spec 4970 1 5034
spec 4945 17 5035
mp 4930 5036 1757
mp 4914 5037 1757
mp 779 1757 1757
intro 5039
intro 5040
mp 4921 5038 5041
intro 5042
dne 5043
subst 4919 5 17 5044 1757
intro 5045
mp 724 1757 1757
mp 4906 5047 1757
intro 5048
mp 4914 5046 5049
mp 730 1757 5050
intro 5051
gen 5052
mp 4908 1757 5053
intro 5054
dne 5055
intro 5056
mp 4909 1757 1757
intro 5058
intro 5059
mp 4911 1757 5060
intro 5061
dne 5062
mp 4909 5057 5063
intro 5064
mp 788 1757 1757
intro 5066
intro 5067
mp 4911 1757 5068
intro 5069
dne 5070
mp 788 5065 5071
intro 5072
imp 778 4337
imp 784 4912
imp 5075 89
imp 5074 5076
mp 5075 1757 1757
intro 5078
intro 5079
mp 5077 1757 5080
intro 5081
dne 5082
mp 784 5083 1757
mp 4912 5073 5084
intro 5085
mp 694 1757 1757
intro 5087
intro 5088
mp 696 1757 5089
intro 5090
dne 5091
mp 694 5086 5092
intro 5093
mp 691 1757 1757
intro 5095
intro 5096
mp 696 1757 5097
intro 5098
dne 5099
mp 691 5094 5100
intro 5101
mp 697 5102 1757
mp 4905 1757 5103
intro 5104
gen 5105
mp 699 4901 5106
intro 5107
dne 5108
intro 5109
intro 5110
intro 5111
gen 5112
gen 5113
gen 5114
gen 5115
mp 759 4894 5116
intro 5117
= 255 208
imp 5119 89
all 5120
spec 437 142 1757
= 371 276
imp 5123 89
all 5124
imp 5125 89
= 371 253
imp 5127 89
all 5128
imp 5129 89
imp 1995 375
imp 5130 5131
imp 123 375
imp 505 5133
all 5134
spec 140 51 1757
spec 5135 183 5136
spec 5132 142 5137
imp 112 442
spec 190 0 1757
spec 5139 17 5140
mp 1822 5141 4277
mp 5126 5138 5142
intro 5047
intro 5144
mp 729 1757 5145
intro 5146
dne 5147
mp 724 5143 5148
mp 4313 5122 5149
= 142 17
imp 740 89
imp 5151 5152
imp 5153 89
= 254 6
imp 5155 89
all 5156
imp 5157 89
* 208 142
+ 5159 127
= 5160 856
imp 5161 89
imp 5158 5162
imp 5163 89
* 208 17
+ 5165 5
= 5166 856
imp 5167 89
imp 188 5168
imp 5169 89
= 128 255
imp 5171 89
all 5172
imp 5173 89
= 2438 127
imp 5175 89
all 5176
imp 5177 89
= 8 856
imp 5179 89
all 5180
imp 5181 89
imp 5182 2799
imp 2504 5183
spec 229 142 1757
spec 5184 17 5185
= 720 183
imp 5187 89
all 5188
imp 5189 89
* 6 127
+ 5191 17
= 5192 971
+ 58 142
= 5194 971
imp 5195 1302
imp 5193 5196
imp 5190 5197
= 254 276
imp 5199 89
all 5200
imp 5201 89
* 183 5
+ 5203 127
= 5204 978
* 183 1
+ 5206 255
= 5207 978
imp 5208 219
imp 5205 5209
imp 5202 5210
all 5211
= 2273 253
imp 5213 89
all 5214
imp 5215 89
* 276 5
+ 5217 142
= 5218 1055
= 282 1055
imp 5220 219
imp 5219 5221
imp 5216 5222
all 5223
all 5224
= 262 1099
= 265 1099
imp 5227 219
imp 5226 5228
imp 260 5229
all 5230
all 5231
all 5232
= 262 1197
= 265 1197
imp 5235 219
imp 5234 5236
imp 260 5237
all 5238
all 5239
all 5240
all 5241
spec 274 856 1757
spec 5242 1 5243
spec 5233 5 5244
spec 5225 127 5245
spec 5212 17 5246
spec 5198 142 5247
mp 188 5248 1757
mp 5167 5249 1757
mp 5161 5250 1757
mp 5178 5186 5251
= 2273 183
imp 5253 89
all 5254
imp 5255 89
* 6 255
+ 5257 142
= 5258 971
+ 58 17
= 5260 971
imp 5261 5182
imp 5259 5262
imp 5256 5263
= 2325 276
imp 5265 89
all 5266
imp 5267 89
+ 5203 255
= 5269 978
+ 5206 127
= 5271 978
imp 5272 219
imp 5270 5273
imp 5268 5274
all 5275
= 2667 253
imp 5277 89
all 5278
imp 5279 89
+ 5217 856
= 5281 1055
imp 5282 5221
imp 5280 5283
all 5284
all 5285
spec 5233 127 5244
spec 5286 5 5287
spec 5276 142 5288
spec 5264 17 5289
mp 5158 5290 1757
mp 5161 5291 1757
mp 5167 5292 1757
mp 5174 5252 5293
mp 5151 1757 5294
+ 5159 5
= 5160 5296
+ 1 142
= 5298 42
imp 5299 5151
+ 1 255
= 5301 13
imp 5302 4964
all 5303
spec 46 127 1757
spec 5304 5 5305
spec 5300 5159 5306
= 5258 1
= 971 1
= 5192 5260
refl 142
law 5311
subst 4731 142 17 5294 5312
refl 5166
law 5314
subst 5310 17 142 5313 5315
= 1 5192
subst 5317 5166 856 1757 5315
subst 5309 5166 5296 5316 5318
subst 5308 856 5296 5319 1757
mp 5297 5307 5320
mp 740 5295 5321
intro 5322
intro 5323
mp 5167 1757 1757
intro 5325
intro 5326
mp 5169 1757 5327
intro 5328
dne 5329
mp 5167 5324 5330
intro 5331
mp 188 1757 1757
intro 5333
intro 5334
mp 5169 1757 5335
intro 5336
dne 5337
mp 188 5332 5338
intro 5339
+ 3354 17
= 5341 971
imp 5342 89
imp 1985 5343
imp 5344 89
subst 5345 255 208 1757 1757
mp 5170 5340 5346
intro 5347
mp 5161 1757 1757
intro 5349
intro 5350
mp 5163 1757 5351
intro 5352
dne 5353
mp 5161 5348 5354
intro 5355
mp 5158 1757 1757
intro 5357
intro 5358
mp 5163 1757 5359
intro 5360
dne 5361
mp 5158 5356 5362
intro 5363
+ 3897 142
= 5365 971
imp 5366 89
imp 2489 5367
imp 5368 89
subst 5369 255 208 1757 1757
mp 5164 5364 5370
mp 5154 1757 5371
intro 5372
gen 5373
mp 5121 5150 5374
intro 5375
dne 5376
intro 5377
intro 5378
gen 5379
gen 5380
gen 5381
gen 5382
gen 5383
gen 5384
mp 752 5118 5385
intro 5386
= 460 142
imp 5388 89
imp 459 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 375 5397
spec 472 5 1757
spec 5398 1 5399
spec 4274 1 4275
spec 112 1 1757
mp 112 5401 5402
subst 206 0 1 1757 4280
mp 206 1757 5404
intro 5405
mp 4272 5403 5406
mp 375 5400 5407
imp 4624 89
imp 778 206
imp 739 89
all 5411
imp 5412 89
imp 784 5413
imp 5414 89
imp 5410 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
spec 5418 5 1757
imp 697 4829
imp 739 4730
all 5423
imp 4839 4757
all 5425
all 5426
spec 708 127 1757
spec 5427 17 5428
spec 5424 5 5429
spec 5422 1 5430
mp 464 5431 1757
mp 704 5421 5432
intro 5433
mp 5420 1757 5434
intro 5435
gen 5436
mp 466 1757 5437
intro 5438
dne 5439
mp 5409 1757 5440
intro 5441
gen 5442
mp 469 5408 5443
intro 5444
dne 5445
mp 717 1757 5446
intro 5447
= 0 0
imp 206 5449
* 5 0
+ 5451 1
= 5452 17
imp 5453 89
imp 249 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 375 5459
imp 5460 89
imp 5450 5461
imp 5462 89
spec 715 0 1757
intro 4280
mp 5450 1757 5465
imp 375 4272
spec 204 0 1757
spec 5467 1 5468
mp 375 5469 1757
subst 1852 1 0 1757 1949
mp 4271 5470 5471
intro 5472
dne 5473
intro 5474
mp 5460 5466 5475
intro 5476
mp 5463 5464 5477
intro 5478
mp 717 1757 5479
intro 5480
mp 207 5448 5481
intro 5482
dne 5483
gen 5484
gen 5485
mp 719 5387 5486
intro 5487
spec 5467 17 5468
= 371 183
imp 5490 89
all 5491
imp 5492 89
imp 201 375
imp 5493 5494
spec 5135 208 5136
spec 5495 17 5496
spec 5139 1 5140
mp 112 5498 5402
mp 442 5497 5499
mp 463 1757 4288
intro 5501
dne 5502
mp 459 5500 5503
mp 480 5489 5504
subst 475 17 0 1757 2408
mp 4269 5505 5506
intro 5507
dne 5508
intro 5509
mp 687 1757 5510
spec 698 1 1757
mp 464 5512 1757
intro 5513
intro 5514
mp 701 5511 5515
intro 5516
intro 5517
gen 5518
gen 5519
gen 5520
gen 5521
mp 709 5488 5522
intro 5523
+ 127 69
+ 0 70
= 5525 5526
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
spec 588 1 1757
spec 587 5 5534
+ 142 69
= 5536 5526
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
+ 142 70
= 5525 5544
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
+ 142 163
+ 255 481
= 5552 5553
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
+ 255 163
+ 17 481
= 5561 5562
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
= 5552 5562
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5569 5576
imp 5560 5577
+ 255 623
= 5579 635
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
= 5579 626
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 633 5593
imp 5586 5594
all 5595
spec 621 1 1757
spec 620 5 5597
spec 5596 17 5598
spec 5578 0 5599
+ 127 70
= 5536 5601
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
= 578 5553
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5569 5615
spec 645 1 1757
spec 644 17 5617
spec 5616 5 5618
+ 255 3739
+ 17 2725
= 5620 5621
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5628 5569
imp 3293 5629
= 481 856
imp 5631 89
all 5632
imp 5633 89
+ 127 4502
+ 17 4381
= 5635 5636
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 5643 633
imp 5634 5644
all 5645
spec 655 1 1757
spec 654 127 5647
spec 5646 17 5648
spec 5630 5 5649
mp 669 1757 1757
intro 5651
intro 5652
mp 671 1757 5653
intro 5654
dne 5655
mp 533 1757 1757
intro 5657
intro 5658
mp 668 5656 5659
intro 5660
dne 5661
mp 533 5650 5662
mp 600 5663 1757
mp 5608 5619 5664
mp 5551 5600 5665
spec 658 1 1757
spec 657 17 5667
mp 529 1757 1757
intro 5669
intro 5670
mp 671 1757 5671
intro 5672
dne 5673
mp 529 5668 5674
mp 5543 5666 5675
mp 5533 5535 5676
mp 400 1757 5677
mp 533 1757 5662
imp 860 529
imp 663 5680
all 5681
imp 5682 89
imp 3293 5683
imp 5684 89
imp 5685 89
imp 3483 5686
mp 5685 1757 1757
intro 5688
intro 5689
mp 5687 1757 5690
intro 5691
dne 5692
mp 5682 1757 1757
intro 5694
intro 5695
mp 5684 5693 5696
intro 5697
dne 5698
spec 5681 1 5699
+ 255 69
= 5701 5526
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
spec 587 127 5534
= 5701 5544
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
+ 856 163
= 5717 5553
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
= 5717 5562
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 5569 5731
imp 5724 5732
+ 971 623
= 5734 635
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
= 5734 626
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
imp 633 5748
imp 5741 5749
all 5750
spec 620 127 5597
spec 5751 17 5752
spec 5733 0 5753
+ 255 70
= 5536 5755
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
spec 5616 127 5618
= 70 856
imp 5764 89
all 5765
imp 5766 89
= 4503 5636
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 5569
imp 5767 5775
= 481 971
imp 5777 89
all 5778
imp 5779 89
+ 127 4523
+ 17 4525
= 5781 5782
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5789 633
imp 5780 5790
all 5791
spec 654 142 5647
spec 5792 17 5793
spec 5776 127 5794
mp 663 5795 1757
+ 142 2725
= 5620 5797
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
+ 856 4502
= 5805 5636
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
+ 17 4502
+ 856 4381
= 5813 5814
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
imp 5812 5821
+ 17 4523
= 5823 4526
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5789 5830
all 5831
spec 645 142 1757
spec 5832 127 5833
spec 5822 17 5834
mp 5804 5835 1757
mp 4499 5796 5836
mp 5762 5763 5837
mp 5716 5754 5838
mp 529 5668 1757
mp 5543 5839 5840
mp 5708 5709 5841
mp 533 5700 5842
mp 663 5843 1757
intro 5844
intro 5845
gen 5846
mp 674 5679 5847
intro 5848
mp 677 5678 5849
intro 5850
intro 5851
intro 5852
gen 5853
gen 5854
gen 5855
gen 5856
mp 686 5524 5857
intro 5858
+ 0 625
= 624 5860
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
+ 17 4658
= 5868 579
imp 5869 89
all 5870
imp 5871 89
spec 5865 0 1757
+ 5 4651
= 5874 5526
spec 5870 1 1757
= 5868 1
= 163 1
+ 0 163
= 1 5879
= 5879 1
+ 0 3465
spec 3 3465 1757
= 5879 2
refl 5526
law 5885
subst 5884 70 3465 3469 5886
subst 5881 5882 3465 5883 5887
subst 5880 5526 3465 5888 5886
subst 5878 3465 5526 5889 3469
subst 3468 70 5 1757 3471
subst 741 70 5526 5890 5891
+ 5 0
add0 5
law 5894
= 5868 25
refl 5874
law 5897
subst 5896 4651 0 4667 5898
subst 5877 5893 5 5895 5899
subst 5877 5 5526 5892 5900
mp 5875 5876 5901
intro 5902
mp 5872 5873 5903
intro 5904
mp 5867 1757 5905
intro 5906
gen 5907
mp 385 1757 5908
intro 5909
dne 5910
intro 5911
gen 5912
gen 5913
mp 659 5859 5914
intro 5915
+ 127 2725
= 4491 5917
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
+ 142 4381
= 4503 5925
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
+ 856 4523
+ 255 4525
= 5933 5934
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
* 971 692
+ 255 5942
= 5943 5925
imp 5944 89
all 5945
imp 5946 89
spec 5939 69 1757
* 856 69
+ 142 5949
* 856 70
+ 127 5951
= 5950 5952
spec 5945 70 1757
= 5943 1
* 3228 5
+ 142 5956
* 971 127
* 5958 17
+ 255 5959
= 5960 1
+ 255 3228
= 5962 1
= 4491 1
+ 127 3738
* 5958 5
+ 142 5966
= 5967 1
* 17 856
* 1 5969
+ 5970 127
* 971 163
+ 142 5972
= 1 5973
= 5973 1
+ 127 5970
= 143 5298
spec 15 127 1757
spec 5977 5970 5978
= 5973 143
= 5972 1
* 856 3465
* 971 3617
= 5983 1
* 1 3228
* 5 5958
= 5986 59
* 1 971
= 4381 5988
spec 66 856 1757
spec 5989 17 5990
refl 5985
law 5992
subst 5987 3228 5969 5991 5993
* 1 856
* 5995 17
* 5 971
* 5997 1
* 5 4381
= 5998 5999
spec 85 856 4011
spec 6000 17 6001
* 2725 17
* 4502 127
= 6004 3354
spec 5989 1 5990
refl 6003
law 6007
subst 6005 2725 5995 6006 6008
= 1 6004
* 4502 1
* 971 59
= 6011 6012
* 4523 1
* 978 59
= 6014 6015
all 6016
spec 86 856 1757
spec 6017 1 6018
spec 6013 17 6019
subst 6010 6003 5982 6020 6008
subst 5984 6003 5996 6009 6021
subst 5984 5996 5985 6002 6022
subst 5984 5985 5970 5994 6023
= 5972 4381
refl 5951
law 6026
subst 6025 70 3465 3469 6027
subst 5981 5982 5970 6024 6028
refl 5952
law 6030
subst 5980 5951 5970 6029 6031
subst 5975 5976 5971 5979 6032
subst 5974 5952 5971 6033 6031
= 5967 143
= 5966 1
* 5969 1
* 127 971
* 6038 5
= 6039 1
* 17 5995
* 127 5997
= 6042 1
* 3465 856
spec 4037 856 4038
* 70 856
* 163 971
= 6047 5988
refl 6046
law 6049
subst 6048 70 3465 3469 6050
= 1 6047
spec 3916 856 4048
subst 6052 6046 6041 6053 6050
subst 6043 6046 6044 6051 6054
subst 6043 6044 5970 6045 6055
* 17 2725
* 127 4502
= 6058 481
refl 6057
law 6060
subst 6059 2725 5995 6006 6061
* 6038 1
* 127 4381
= 6063 6064
spec 4046 856 4047
spec 6065 1 6066
subst 6040 6057 6041 6062 6067
subst 6040 6041 5970 6056 6068
= 5966 64
refl 3738
law 6071
subst 6070 3228 5969 5991 6072
subst 6036 6037 5970 6069 6073
refl 5965
law 6075
subst 6035 3738 5970 6074 6076
subst 5968 5976 5971 5979 6077
subst 5968 5971 5952 6034 6078
+ 142 64
= 4491 6080
= 1 5958
refl 3228
law 6083
subst 6082 3228 255 1757 6084
refl 593
law 6086
subst 6081 255 3228 6085 6087
subst 5964 5965 5952 6079 6088
subst 5963 593 5952 6089 1757
+ 255 3465
= 5960 6091
refl 5957
law 6093
subst 6092 3228 255 1757 6094
subst 5961 591 5952 6090 6095
* 5 5969
+ 6097 142
= 1 5960
+ 142 6097
= 2438 5301
spec 15 142 1757
spec 6101 6097 6102
= 5960 2438
= 5959 1
* 5969 5
* 6038 17
= 6107 1
* 5 856
* 17 6109
* 17 971
* 127 6111
= 6112 1
* 3353 856
= 4030 4053
spec 3917 17 3918
spec 6115 856 6116
* 69 856
* 692 971
= 6119 5988
refl 6118
law 6121
subst 6120 69 3353 3357 6122
= 1 6119
= 833 3989
spec 4046 5 4047
spec 6125 856 6126
subst 6124 6118 6110 6127 6122
subst 6113 6118 6114 6123 6128
subst 6113 6114 6097 6117 6129
* 17 3739
* 971 17
* 127 6132
= 6133 481
spec 5989 5 5990
refl 6131
law 6136
subst 6134 3739 6109 6135 6137
spec 6065 5 6066
subst 6108 6131 6110 6138 6139
subst 6108 6110 6097 6130 6140
= 5959 3465
refl 5956
law 6143
subst 6142 3228 5969 5991 6144
subst 6105 6106 6097 6141 6145
subst 6104 5956 6097 6146 6094
subst 5961 6100 6098 6103 6147
subst 6099 5957 6098 6148 6094
= 5943 2438
= 5942 1
* 856 3353
* 971 880
= 6153 1
* 5 3228
* 17 5958
= 6156 70
refl 6155
law 6158
subst 6157 3228 5969 5991 6159
* 6109 17
* 6111 1
* 17 4381
= 6162 6163
spec 3917 856 3918
spec 6164 17 6165
* 3739 17
* 6132 127
= 6168 3354
refl 6167
law 6170
subst 6169 3739 6109 6135 6171
= 1 6168
* 6132 1
* 971 70
= 6174 6175
spec 6017 5 6018
spec 6176 17 6177
subst 6173 6167 6152 6178 6171
subst 6154 6167 6161 6172 6179
subst 6154 6161 6155 6166 6180
subst 6154 6155 6097 6160 6181
= 5942 4381
refl 5949
law 6184
subst 6183 69 3353 3357 6185
subst 6151 6152 6097 6182 6186
refl 5950
law 6188
subst 6150 5949 6097 6187 6189
subst 5955 6100 6098 6103 6190
subst 5955 6098 5957 6149 6191
subst 5955 5957 5952 6096 6192
mp 5953 5954 6193
intro 6194
mp 5947 5948 6195
intro 6196
mp 5941 1757 6197
intro 6198
gen 6199
mp 596 1757 6200
intro 6201
dne 6202
mp 5932 1757 6203
intro 6204
gen 6205
mp 599 1757 6206
intro 6207
dne 6208
mp 5924 1757 6209
intro 6210
gen 6211
mp 649 1757 6212
intro 6213
dne 6214
intro 6215
intro 6216
gen 6217
gen 6218
gen 6219
gen 6220
mp 656 5916 6221
intro 6222
spec 4497 1 1757
= 626 624
spec 4485 5 1757
+ 142 3731
= 1 6227
refl 624
law 6229
subst 6228 624 626 1757 6230
mp 6225 6226 6231
intro 6232
mp 4487 6224 6233
intro 6234
mp 4499 1757 6235
intro 6236
gen 6237
mp 629 1757 6238
intro 6239
dne 6240
mp 4490 1757 6241
intro 6242
gen 6243
mp 632 1757 6244
intro 6245
dne 6246
intro 6247
gen 6248
gen 6249
gen 6250
mp 646 6223 6251
intro 6252
= 5620 5917
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
= 5805 5925
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
+ 971 4523
= 6268 5934
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
* 1055 5
+ 978 6276
* 1055 1
+ 856 6278
= 6277 6279
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
* 978 148
+ 971 6287
= 6288 5934
imp 6289 89
all 6290
imp 6291 89
spec 6284 150 1757
* 971 150
+ 856 6294
* 971 25
+ 142 6296
= 6295 6297
spec 6290 25 1757
= 6288 1
+ 856 5958
+ 6301 4502
* 978 142
+ 971 6303
* 978 17
+ 6304 6305
= 6306 1
+ 255 6132
+ 6308 4502
+ 856 4997
+ 6310 6305
= 6311 1
+ 4503 6132
+ 856 6305
+ 6314 4997
= 6315 1
+ 5925 6132
+ 255 4523
+ 6318 4997
= 6319 1
+ 6111 142
+ 5988 6321
* 978 150
+ 255 6323
= 1 6324
= 6324 1
+ 5988 6111
+ 142 6327
* 5 978
* 127 978
+ 6329 6330
+ 255 6331
= 6332 1
+ 142 6111
+ 5988 6334
+ 255 6330
+ 6329 6336
+ 6329 1
= 6337 6338
spec 6101 6111 6102
refl 6335
law 6341
subst 6339 6334 6321 6340 6342
+ 255 6338
+ 6329 2438
= 6344 6345
+ 856 8
+ 5 2496
= 6347 6348
all 6349
spec 34 142 1757
spec 6350 5988 6351
spec 6346 6111 6352
subst 6333 6335 6322 6343 6353
= 6324 2438
= 6323 1
* 971 42
+ 5 127
* 978 6358
= 6359 1
+ 4381 6132
+ 4523 4997
= 6362 1
+ 5988 6132
+ 6329 4997
= 6365 6338
* 1 978
= 4525 6367
spec 66 971 1757
spec 6368 17 6369
refl 6364
law 6371
subst 6366 6132 6111 6370 6372
+ 1 4997
= 6362 6374
spec 6368 1 6369
refl 6361
law 6377
subst 6375 4381 5988 6376 6378
subst 6363 6364 6327 6373 6379
* 978 8
+ 4523 4525
= 6381 6382
* 1055 8
+ 6276 6278
= 6384 6385
all 6386
spec 74 971 1757
spec 6387 1 6388
spec 6383 17 6389
subst 6360 6361 6327 6380 6390
= 6323 4525
+ 1 127
= 128 6393
spec 15 17 1757
spec 6394 1 6395
refl 6296
law 6397
subst 6392 25 42 6396 6398
subst 6356 6357 6327 6391 6399
refl 6297
law 6401
subst 6355 6296 6327 6400 6402
subst 6326 6328 6322 6354 6403
subst 6325 6297 6322 6404 6402
+ 5988 142
+ 6406 6111
+ 6329 255
+ 6408 6330
= 6409 1
+ 6408 1
= 6411 6345
* 17 1055
+ 6413 5
+ 6414 1
+ 6413 8
= 6415 6416
all 6417
spec 23 5988 1757
spec 6418 142 6419
spec 6412 6111 6420
subst 6410 6335 6322 6343 6421
+ 6406 6132
+ 6408 4997
= 6424 6411
refl 6423
law 6426
subst 6425 6132 6111 6370 6427
= 6319 6374
= 6318 1
+ 142 5988
spec 6101 5988 6102
= 6318 2438
refl 5925
law 6434
subst 6433 4381 5988 6376 6435
subst 6430 6431 6406 6432 6436
refl 6317
law 6438
subst 6429 5925 6406 6437 6439
subst 6320 6423 6407 6428 6440
subst 6320 6407 6322 6422 6441
subst 6320 6322 6297 6405 6442
= 6315 6374
refl 6313
law 6445
subst 6444 4503 5925 1757 6446
subst 6316 6317 6297 6443 6447
+ 6111 255
+ 5997 6449
= 1 6315
+ 5997 255
+ 6452 6111
* 17 978
+ 6454 856
+ 6455 6330
= 6456 1
+ 255 6111
+ 5997 6458
+ 856 6330
+ 6454 6460
+ 6454 1
= 6461 6462
+ 1 856
= 2496 6464
spec 15 255 1757
spec 6465 6111 6466
refl 6459
law 6468
subst 6463 6458 6449 6467 6469
+ 6455 1
+ 6454 2496
= 6471 6472
* 127 1055
+ 6474 5
+ 6475 1
+ 6474 8
= 6476 6477
all 6478
spec 23 5997 1757
spec 6479 255 6480
spec 6473 6111 6481
subst 6457 6459 6450 6470 6482
+ 6452 6132
+ 6455 4997
= 6485 6471
refl 6484
law 6487
subst 6486 6132 6111 6370 6488
= 6314 1
+ 255 5997
spec 6465 5997 6466
= 6314 2496
spec 6368 5 6369
refl 4503
law 6495
subst 6493 4502 5997 6494 6496
subst 6490 6491 6452 6492 6497
subst 6444 4503 6452 6498 6446
subst 6316 6484 6453 6489 6499
subst 6316 6453 6450 6483 6500
subst 6451 6313 6450 6501 6446
+ 6449 5997
+ 6330 856
+ 6504 6454
= 6505 1
+ 6111 6452
+ 6330 6462
+ 6330 1
+ 6454 6509
= 6508 6510
* 142 1055
+ 6512 8
+ 6512 1
+ 5 6514
= 6513 6515
all 6516
spec 34 6111 1757
spec 6517 5997 6518
spec 6511 255 6519
+ 6111 6491
+ 856 6454
+ 6330 6522
= 6523 6509
refl 6521
law 6525
subst 6524 6491 6452 6492 6526
+ 6504 1
+ 6330 2496
= 6528 6529
+ 6512 5
+ 6531 1
= 6532 6513
all 6533
spec 23 6111 1757
spec 6534 255 6535
spec 6530 5997 6536
subst 6506 6521 6507 6527 6537
subst 6506 6507 6450 6520 6538
+ 6449 4502
+ 6504 6305
= 6541 6528
refl 6540
law 6543
subst 6542 4502 5997 6494 6544
+ 1 6305
= 6311 6546
= 6310 1
= 6310 2496
refl 6308
law 6550
subst 6549 6132 6111 6370 6551
subst 6548 6458 6449 6467 6552
refl 6309
law 6554
subst 6547 6308 6449 6553 6555
subst 6312 6540 6503 6545 6556
subst 6312 6503 6450 6539 6557
subst 6312 6450 6313 6502 6558
subst 6312 6313 6297 6448 6559
= 6306 6546
refl 6302
law 6562
subst 6561 6301 6308 1757 6563
subst 6307 6309 6297 6560 6564
+ 6038 856
+ 5997 6566
= 1 6306
+ 6566 5997
* 142 978
+ 6570 971
+ 6571 6454
= 6572 1
+ 5997 856
+ 6038 6574
+ 6570 6462
+ 6570 1
+ 6454 6577
= 6576 6578
* 255 1055
+ 6580 8
+ 6580 1
+ 5 6582
= 6581 6583
all 6584
spec 34 6038 1757
spec 6585 5997 6586
spec 6579 856 6587
+ 856 5997
+ 6038 6589
+ 971 6454
+ 6570 6591
= 6592 6577
+ 1 971
= 2550 6594
spec 15 856 1757
spec 6595 5997 6596
refl 6590
law 6598
subst 6593 6589 6574 6597 6599
+ 6571 1
+ 6570 2550
= 6601 6602
+ 6580 5
+ 6604 1
= 6605 6581
all 6606
spec 23 6038 1757
spec 6607 856 6608
spec 6603 5997 6609
subst 6573 6590 6575 6600 6610
subst 6573 6575 6567 6588 6611
+ 6566 4502
+ 6571 6305
= 6614 6601
refl 6613
law 6616
subst 6615 4502 5997 6494 6617
= 6304 1
+ 856 6038
spec 6595 6038 6596
= 6304 2550
spec 6368 127 6369
refl 6301
law 6624
subst 6622 5958 6038 6623 6625
subst 6619 6620 6566 6621 6626
subst 6561 6301 6566 6627 6563
subst 6307 6613 6569 6618 6628
subst 6307 6569 6567 6612 6629
subst 6568 6302 6567 6630 6563
+ 5997 6038
+ 856 6632
+ 6454 6570
+ 971 6634
= 6635 1
+ 5997 6620
+ 971 6570
+ 6454 6638
= 6639 6462
refl 6637
law 6641
subst 6640 6620 6566 6621 6642
+ 971 6462
+ 6454 2550
= 6644 6645
+ 978 8
+ 5 2674
= 6647 6648
all 6649
spec 34 856 1757
spec 6650 5997 6651
spec 6646 6038 6652
subst 6636 6637 6567 6643 6653
= 6288 2550
= 6287 1
* 971 6358
+ 17 142
* 978 6658
= 6659 1
+ 4502 5958
+ 6305 6303
= 6662 1
+ 5997 5958
+ 6454 6303
= 6665 6462
refl 6664
law 6667
subst 6666 5958 6038 6623 6668
+ 1 6303
= 6662 6670
refl 6661
law 6672
subst 6671 4502 5997 6494 6673
subst 6663 6664 6632 6669 6674
* 978 25
+ 6305 4525
= 6676 6677
spec 6387 5 6388
spec 6678 127 6679
subst 6660 6661 6632 6675 6680
= 6287 4525
spec 5977 5 5978
refl 6294
law 6684
subst 6682 150 6358 6683 6685
subst 6656 6657 6632 6681 6686
refl 6295
law 6688
subst 6655 6294 6632 6687 6689
subst 6300 6633 6567 6654 6690
subst 6300 6567 6302 6631 6691
subst 6300 6302 6297 6565 6692
mp 6298 6299 6693
intro 6694
mp 6292 6293 6695
intro 6696
mp 6286 1757 6697
intro 6698
gen 6699
mp 5928 1757 6700
intro 6701
dne 6702
mp 6275 1757 6703
intro 6704
gen 6705
mp 5931 1757 6706
intro 6707
dne 6708
mp 6267 1757 6709
intro 6710
gen 6711
mp 596 1757 6712
intro 6713
dne 6714
mp 6260 1757 6715
intro 6716
gen 6717
mp 599 1757 6718
intro 6719
dne 6720
intro 6721
intro 6722
gen 6723
gen 6724
gen 6725
gen 6726
mp 622 6253 6727
intro 6728
+ 127 161
= 625 6730
imp 6731 89
all 6732
imp 6733 89
= 625 161
imp 6735 89
all 6736
imp 6737 89
+ 142 5
= 592 6739
imp 6740 89
all 6741
imp 6742 89
= 592 142
imp 6744 89
all 6745
imp 6746 89
imp 6743 6747
imp 3297 6748
= 2725 5
imp 6750 89
all 6751
imp 6752 89
= 2725 18
imp 6754 89
all 6755
imp 6756 89
imp 6757 2729
imp 6753 6758
all 6759
spec 576 127 1757
spec 6760 17 6761
spec 6749 163 6762
= 163 163
spec 6736 5 1757
refl 163
law 6766
mp 6764 6765 6767
intro 6768
mp 6738 6763 6769
= 481 578
spec 6732 1 1757
= 623 1
= 1 6730
refl 578
law 6775
subst 6774 578 579 1757 6776
+ 0 623
= 1 6778
= 6778 1
+ 0 3354
spec 3 3354 1757
= 6778 2
refl 579
law 6784
subst 6783 481 3354 4017 6785
subst 6780 6781 3354 6782 6786
subst 6779 579 3354 6787 6785
subst 6773 3354 579 6788 4017
subst 6773 579 578 6777 6789
mp 6771 6772 6790
intro 6791
mp 6734 6770 6792
mp 650 1757 6793
intro 6794
gen 6795
mp 582 1757 6796
intro 6797
dne 6798
mp 559 1757 6799
intro 6800
gen 6801
mp 585 1757 6802
intro 6803
dne 6804
intro 6805
gen 6806
gen 6807
mp 589 6729 6808
intro 6809
+ 5 17
= 481 6811
imp 6812 89
all 6813
imp 6814 89
= 625 18
imp 6816 89
all 6817
imp 6818 89
imp 6819 3672
imp 4089 6820
= 592 18
imp 6822 89
all 6823
imp 6824 89
imp 6825 3297
imp 3154 6826
all 6827
spec 571 17 1757
spec 6828 1 6829
spec 6821 5 6830
mp 567 6831 1757
spec 4791 1 4792
subst 3672 8 13 6833 1757
mp 6815 6832 6834
intro 6835
intro 6836
gen 6837
gen 6838
gen 6839
mp 577 6810 6840
intro 6841
+ 127 17
= 625 6843
imp 6844 89
all 6845
+ 142 127
+ 6847 1
= 6848 142
imp 6849 89
all 6850
imp 6851 89
spec 102 142 1757
subst 6753 0 17 5506 6853
intro 6854
= 128 0
imp 6856 89
all 6857
imp 6858 89
spec 425 17 1757
+ 127 142
+ 6861 1
+ 0 142
= 6862 6863
imp 6864 89
all 6865
imp 6866 89
+ 6739 1
+ 0 5
= 6868 6869
imp 6870 89
all 6871
imp 6872 89
= 143 0
imp 6874 89
all 6875
imp 6876 89
imp 6873 6877
+ 255 5
+ 6879 1
= 6880 18
imp 6881 89
all 6882
imp 6883 89
= 2438 17
imp 6885 89
all 6886
imp 6887 89
imp 6884 6888
all 6889
spec 181 17 1757
spec 6890 0 6891
spec 6878 127 6892
= 6848 6863
imp 6894 89
all 6895
imp 6896 89
= 6862 6847
imp 6898 89
all 6899
imp 6900 89
+ 142 255
+ 6902 1
+ 255 142
= 6903 6904
imp 6905 89
all 6906
imp 6907 89
+ 6904 1
= 6909 5
imp 6910 89
all 6911
imp 6912 89
= 6903 5
imp 6914 89
all 6915
imp 6916 89
imp 6913 6917
imp 6908 6918
+ 0 127
+ 255 856
+ 6921 1
= 6922 17
imp 6923 89
all 6924
imp 6925 89
= 6922 5
imp 6927 89
all 6928
imp 6929 89
imp 123 6930
imp 6926 6931
all 6932
+ 17 127
spec 140 6934 1757
spec 6933 6843 6935
spec 6919 6920 6936
= 6934 6843
= 6861 1
imp 6939 6917
spec 125 6934 1757
spec 6940 6843 6941
= 1 6847
spec 5977 17 5978
refl 6843
law 6945
subst 6943 6843 6934 6944 6946
mp 6938 6942 6947
mp 6901 6937 6948
= 143 6863
imp 6950 89
all 6951
imp 6952 89
= 6909 255
imp 6954 89
all 6955
imp 6956 89
imp 2493 6913
imp 6957 6958
+ 856 255
+ 6960 1
= 6961 17
imp 6962 89
all 6963
imp 6964 89
= 6961 5
imp 6966 89
all 6967
imp 6968 89
imp 123 6969
imp 6965 6970
all 6971
spec 140 6843 1757
spec 6972 127 6973
spec 6959 6920 6974
mp 6852 6975 1757
= 127 6920
= 142 1
imp 6978 2493
spec 125 127 1757
spec 6979 6920 6980
= 1 6863
spec 3 127 1757
refl 6920
law 6984
subst 6982 6920 127 6983 6985
mp 6977 6981 6986
mp 6953 6976 6987
mp 6897 6949 6988
mp 6867 6893 6989
mp 6859 6860 6990
mp 474 6855 6991
intro 6992
= 4936 142
imp 6994 89
all 6995
imp 6996 89
= 6848 590
imp 6998 89
all 6999
imp 7000 89
= 6909 3228
imp 7002 89
all 7003
imp 7004 89
+ 3228 1
= 7006 5
imp 7007 89
all 7008
imp 7009 89
imp 7010 6913
imp 7005 7011
spec 6972 625 6973
spec 7012 127 7013
= 6843 625
= 6847 1
imp 7016 6913
spec 125 6843 1757
spec 7017 625 7018
= 1 590
refl 625
law 7021
subst 7020 625 6843 1757 7022
mp 7015 7019 7023
mp 7001 7014 7024
= 4719 142
imp 7026 89
all 7027
imp 7028 89
= 4936 3731
imp 7030 89
all 7031
imp 7032 89
* 856 127
= 7006 7034
imp 7035 89
all 7036
imp 7037 89
+ 7034 1
= 7039 5
imp 7040 89
all 7041
imp 7042 89
imp 7043 7010
imp 7038 7044
+ 5958 1
= 7046 17
imp 7047 89
all 7048
imp 7049 89
= 7046 5
imp 7051 89
all 7052
imp 7053 89
imp 123 7054
imp 7050 7055
all 7056
spec 140 625 1757
spec 7057 623 7058
spec 7045 127 7059
= 2438 255
imp 7061 89
all 7062
imp 7063 89
= 2496 856
imp 7065 89
all 7066
imp 7067 89
= 7006 3739
imp 7069 89
all 7070
imp 7071 89
imp 123 7072
imp 7068 7073
= 2550 971
imp 7075 89
all 7076
imp 7077 89
+ 6132 1
= 7079 4502
imp 7080 89
all 7081
imp 7082 89
imp 123 7083
imp 7078 7084
all 7085
= 2674 127
imp 7087 89
all 7088
imp 7089 89
+ 6305 1
= 7091 163
imp 7092 89
all 7093
imp 7094 89
imp 123 7095
imp 7090 7096
all 7097
all 7098
spec 172 142 1757
spec 7099 142 7100
spec 7086 1 7101
spec 7074 5 7102
spec 107 142 1757
mp 7064 7103 7104
imp 136 89
imp 7106 996
spec 221 5 1757
spec 7107 1 7108
mp 215 7109 1757
mp 219 7105 7110
mp 7033 7060 7111
= 623 127
= 3731 1
imp 7114 7043
spec 125 623 1757
spec 7115 127 7116
mp 7113 7117 1757
mp 7029 7112 7118
mp 6997 7025 7119
mp 6852 6993 7120
mp 4093 1757 7121
intro 7122
= 2725 142
imp 7124 89
all 7125
imp 7126 89
spec 7125 1 1757
= 4483 6847
+ 1 3739
= 7130 5298
= 3739 142
imp 7131 7132
+ 1 6132
= 7134 13
= 6132 5
imp 7135 7136
all 7137
spec 46 592 1757
spec 7138 127 7139
spec 7133 142 7140
= 5620 1
+ 3731 592
+ 7034 3739
= 7144 1
* 255 25
* 856 150
= 7147 1
= 7147 2725
refl 7146
law 7150
subst 7149 25 5 1757 7151
subst 7148 590 6847 1757 7152
= 1 7147
* 856 128
+ 7034 2725
= 7155 7156
* 971 8
+ 4502 4381
= 7158 7159
all 7160
spec 74 255 1757
spec 7161 17 7162
spec 7157 1 7163
subst 7154 7146 7143 7164 7151
subst 7145 7146 6847 7153 7165
= 5620 7130
= 1 7034
refl 3731
law 7169
subst 7168 3731 142 1757 7170
refl 4483
law 7172
subst 7167 142 3731 7171 7173
subst 7142 7143 6847 7166 7174
mp 7129 7141 7175
mp 4090 7128 7176
intro 7177
mp 7127 1757 7178
intro 7179
gen 7180
mp 122 1757 7181
intro 7182
dne 7183
mp 4093 1757 7184
intro 7185
mp 215 7123 7186
intro 7187
dne 7188
mp 4093 1757 7189
intro 7190
gen 7191
mp 6846 1757 7192
intro 7193
dne 7194
mp 4089 1757 7195
intro 7196
gen 7197
mp 558 1757 7198
intro 7199
dne 7200
intro 7201
intro 7202
gen 7203
gen 7204
gen 7205
mp 572 6842 7206
intro 7207
mp 539 1757 1757
intro 7209
intro 7210
mp 541 1757 7211
intro 7212
dne 7213
mp 400 1757 1757
intro 7215
intro 7216
mp 538 7214 7217
intro 7218
dne 7219
mp 400 1757 7220
mp 541 1757 5671
intro 7222
dne 7223
mp 529 1757 7224
imp 533 529
imp 663 7226
all 7227
imp 7228 89
imp 3246 7229
imp 7230 89
imp 7231 89
imp 3483 7232
mp 7231 1757 1757
intro 7234
intro 7235
mp 7233 1757 7236
intro 7237
dne 7238
mp 7228 1757 1757
intro 7240
intro 7241
mp 7230 7239 7242
intro 7243
dne 7244
spec 7227 1 7245
mp 533 7246 1757
mp 529 7247 1757
intro 7248
intro 7249
gen 7250
mp 545 7225 7251
intro 7252
mp 548 7221 7253
intro 7254
intro 7255
gen 7256
gen 7257
gen 7258
mp 555 7208 7259
intro 7260
+ 17 51
+ 7262 1
+ 5 51
= 7263 7264
imp 7265 89
all 7266
imp 7267 89
= 6868 18
imp 7269 89
all 7270
imp 7271 89
imp 7272 2047
all 7273
spec 181 5 1757
spec 7274 1 7275
spec 179 51 7276
= 184 7264
imp 7278 89
all 7279
imp 7280 89
= 7263 183
imp 7282 89
all 7283
imp 7284 89
+ 127 51
+ 7286 1
= 7287 276
imp 7288 89
all 7289
imp 7290 89
= 7287 5
imp 7292 89
all 7293
imp 7294 89
imp 1985 7295
imp 7291 7296
+ 1 51
+ 142 51
+ 7299 1
= 7300 17
imp 7301 89
all 7302
imp 7303 89
= 7300 5
imp 7305 89
all 7306
imp 7307 89
imp 123 7308
imp 7304 7309
all 7310
spec 140 7264 1757
spec 7311 6 7312
spec 7297 7298 7313
= 7264 6
= 7262 1
imp 7316 7295
spec 125 7264 1757
spec 7317 6 7318
+ 51 5
= 1 183
= 183 1
spec 4791 51 4792
= 1 7262
s 5893
+ 17 0
s 7326
= 7327 208
refl 7325
law 7329
subst 7328 5893 5 5895 7330
addS 5 0
law 7332
subst 7316 7325 6 7331 7333
refl 7264
law 7335
subst 7324 7264 6 7334 7336
subst 7322 7264 7320 7323 7337
refl 6
law 7339
subst 7321 6 7320 7338 7340
subst 7316 7320 6 7341 7323
mp 7315 7319 7342
mp 7285 7314 7343
= 7 7264
imp 7345 89
all 7346
imp 7347 89
imp 201 1985
imp 5190 7349
spec 1998 208 1999
spec 7350 7298 7351
mp 188 7352 1757
= 208 7298
= 6 1
imp 7355 201
spec 125 208 1757
spec 7356 7298 7357
= 1 7264
spec 15 1 1757
spec 14 51 7360
refl 7298
law 7362
subst 7359 7298 371 7361 7363
= 7264 1
+ 1 0
s 7366
= 7325 208
add0 1
law 7369
refl 7367
law 7371
subst 7368 7366 1 7370 7372
addS 1 0
law 7374
subst 7365 7367 208 7373 7375
subst 7359 7298 208 7376 7363
subst 7355 7298 371 7361 7377
subst 7355 371 7298 7364 7378
mp 7354 7358 7379
mp 7348 7353 7380
mp 7281 7344 7381
mp 7268 7277 7382
intro 7383
gen 7384
gen 7385
mp 525 7261 7386
intro 7387
imp 493 89
all 7389
imp 7390 89
imp 4715 89
all 7392
imp 7393 89
spec 7392 1 1757
imp 697 4715
imp 739 4743
all 7397
imp 4839 4770
all 7399
all 7400
spec 497 127 1757
spec 7401 17 7402
spec 7398 5 7403
spec 7396 1 7404
mp 464 7405 1757
mp 493 7395 7406
intro 7407
mp 7394 1757 7408
intro 7409
gen 7410
mp 466 1757 7411
intro 7412
dne 7413
mp 7391 1757 7414
intro 7415
gen 7416
mp 469 5408 7417
intro 7418
dne 7419
mp 520 1757 7420
intro 7421
= 5 5
imp 206 7423
+ 59 17
= 7425 17
imp 7426 89
all 7427
imp 7428 89
imp 7429 89
imp 201 7430
imp 7431 89
imp 375 7432
imp 7433 89
imp 7424 7434
imp 7435 89
spec 518 5 1757
intro 3844
mp 7424 1757 7438
mp 7433 7439 5475
intro 7440
mp 7436 7437 7441
intro 7442
mp 520 1757 7443
intro 7444
mp 207 7422 7445
intro 7446
dne 7447
gen 7448
gen 7449
mp 522 7388 7450
intro 7451
mp 476 1757 5510
mp 459 1757 5503
spec 484 5 1757
mp 463 1757 4854
intro 7456
dne 7457
mp 461 7455 7458
intro 7459
mp 486 7454 7460
intro 7461
intro 7462
mp 490 7453 7463
intro 7464
intro 7465
gen 7466
gen 7467
gen 7468
gen 7469
mp 498 7452 7470
intro 7471
spec 437 1 1757
mp 375 7473 1757
imp 4618 89
all 7475
imp 7476 89
imp 4631 89
all 7478
imp 7479 89
subst 500 5 208 1757 3844
= 7 183
imp 7482 89
all 7483
imp 7484 89
+ 5206 5
= 7486 142
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
imp 7485 7491
imp 7492 89
imp 7493 89
all 7494
spec 454 1 1757
spec 453 17 7496
+ 5217 1
= 7498 255
imp 7499 89
imp 4244 7500
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
= 7 256
imp 7509 89
all 7510
imp 7511 89
+ 261 1
= 7513 856
imp 7514 89
imp 7512 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
spec 7521 1 1757
imp 280 7488
imp 7525 89
spec 7503 5 1757
mp 280 1757 1757
mp 7487 7528 1757
intro 7529
mp 7526 7527 7530
intro 7531
mp 7505 7524 7532
intro 7533
mp 7523 1757 7534
intro 7535
gen 7536
mp 7489 1757 7537
intro 7538
dne 7539
intro 7540
mp 7490 1757 1757
intro 7542
intro 7543
mp 7492 1757 7544
intro 7545
dne 7546
mp 7490 7541 7547
intro 7548
mp 7485 1757 1757
intro 7550
intro 7551
mp 7492 1757 7552
intro 7553
dne 7554
mp 7485 7549 7555
intro 7556
mp 7493 7557 1757
mp 7508 1757 7558
intro 7559
gen 7560
mp 7495 7497 7561
intro 7562
dne 7563
subst 7480 208 5 7481 7564
mp 7477 1757 7565
intro 7566
gen 7567
mp 211 7474 7568
intro 7569
dne 7570
intro 7571
gen 7572
gen 7573
mp 473 7472 7574
intro 7575
= 294 183
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
imp 293 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
imp 453 7586
all 7587
= 7486 0
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
imp 7485 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
ind 453
+ 58 0
= 7600 0
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 442 7605
imp 7606 89
spec 7596 0 1757
spec 442 1 1757
mp 442 1757 7609
* 208 0
+ 7611 0
= 7612 0
spec 7602 0 1757
* 6 0
+ 7615 0
= 7616 1
mul0 208
law 7618
add0 7611
law 7620
subst 7617 7611 0 7619 7621
mp 7613 7614 7622
intro 7623
mp 7604 7610 7624
intro 7625
mp 7607 7608 7626
intro 7627
mp 7598 7599 7628
+ 264 5
= 7630 276
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
imp 4244 7635
imp 7636 89
imp 7637 89
all 7638
imp 7639 89
mp 447 1757 1757
intro 7641
intro 7642
mp 449 1757 7643
intro 7644
dne 7645
* 256 1
+ 7647 5
= 7648 253
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
imp 7512 7653
imp 7654 89
imp 7655 89
all 7656
imp 7657 89
= 6 276
imp 7659 89
+ 1786 1
= 7661 253
imp 7662 89
all 7663
imp 7664 89
+ 264 183
= 7666 276
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
imp 7665 7671
imp 7672 89
spec 7656 6 1757
imp 7322 89
+ 1067 1
= 7676 5
imp 7677 89
all 7678
imp 7679 89
imp 7675 7680
imp 1985 7681
spec 225 6 1757
spec 7682 276 7683
mp 1805 7684 1757
mp 7660 7685 1757
mp 7665 1757 7686
+ 281 6
= 7688 183
spec 7668 1 1757
+ 261 183
= 7691 1
s 294
+ 261 17
s 7694
= 7695 208
refl 7693
law 7697
subst 7696 294 17 1757 7698
addS 281 5
law 7700
subst 7692 7693 183 7699 7701
mp 7689 7690 7702
intro 7703
mp 7670 7687 7704
intro 7705
mp 7673 7674 7706
intro 7707
mp 7658 1757 7708
intro 7709
+ 264 0
= 7711 276
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
imp 5130 7716
imp 7717 89
spec 7656 0 1757
spec 442 127 1757
mp 5130 1757 7720
* 276 208
+ 7722 0
= 7723 183
spec 7713 208 1757
* 253 6
+ 7726 0
= 7727 1
+ 281 276
+ 261 253
= 7730 1
+ 64 1
+ 64 183
= 7732 7733
= 1 253
subst 7321 6 276 1757 7340
refl 276
law 7737
subst 7735 276 6 7736 7738
+ 58 6
refl 7740
law 7741
subst 7734 6 276 7739 7742
subst 7731 7688 183 7702 7743
mulS 276 1
law 7745
add0 7722
law 7747
subst 7728 7722 7729 7746 7748
subst 7728 7729 183 7744 7749
mp 7724 7725 7750
intro 7751
mp 7715 7721 7752
intro 7753
mp 7718 7719 7754
intro 7755
mp 7658 1757 7756
intro 7757
mp 7660 7710 7758
intro 7759
dne 7760
mp 7658 1757 7761
intro 7762
gen 7763
mp 446 7646 7764
intro 7765
dne 7766
intro 7767
mp 293 1757 1757
intro 7769
intro 7770
mp 449 1757 7771
intro 7772
dne 7773
mp 293 7768 7774
mp 7640 1757 7775
intro 7776
gen 7777
mp 452 1757 7778
intro 7779
dne 7780
intro 7781
gen 7782
mp 7588 7629 7783
gen 7784
mp 455 7576 7785
intro 7786
gen 5499
mp 443 7787 7788
intro 7789
spec 213 1 1757
mp 207 7791 5473
intro 7792
gen 7793
mp 438 7790 7794
intro 7795
mp 102 1757 3851
spec 92 1 1757
mp 92 1757 7798
intro 1964
gen 7800
mp 429 7799 7801
intro 7802
mp 432 7797 7803
intro 7804
gen 7805
mp 436 7796 7806
intro 7807
spec 229 1 1757
spec 228 0 7809
mp 424 7810 1757
mp 112 7811 5402
intro 7812
gen 7813
mp 426 7808 7814
intro 7815
mp 416 1757 7800
spec 410 1 1757
mp 408 7818 1757
intro 7819
intro 7820
gen 7821
intro 7822
mp 417 7817 7823
intro 7824
gen 7825
mp 421 7816 7826
intro 7827
spec 403 1 1757
spec 402 51 7829
mp 408 7830 1757
mp 97 7831 3545
intro 7832
gen 7833
mp 411 7828 7834
intro 7835
imp 996 741
imp 136 7837
spec 229 5 1757
spec 7838 1 7839
imp 207 136
imp 567 7841
spec 389 5 1757
spec 7842 1 7843
mp 386 7844 1757
mp 207 7845 1757
mp 123 7840 7846
spec 389 1 1757
spec 388 5 7848
mp 400 7849 1757
mp 3569 7850 1757
mp 219 7847 7851
mp 119 1757 7852
intro 7853
subst 119 0 5 3845 1757
intro 7855
= 48 17
imp 7857 89
all 7858
imp 7859 89
spec 395 5 1757
subst 529 1 0 1757 1757
mp 7860 7861 7862
mp 499 7856 7863
subst 1852 1 5 7864 1949
mp 119 1757 7865
intro 7866
mp 207 7854 7867
intro 7868
dne 7869
mp 119 1757 7870
intro 7871
subst 741 0 1 5471 1757
intro 7873
spec 395 1 1757
subst 400 5 0 1757 1757
mp 394 7875 7876
mp 206 7874 7877
mp 119 1757 7878
intro 7879
mp 3569 7872 7880
intro 7881
dne 7882
intro 7883
intro 7884
gen 7885
gen 7886
mp 404 7836 7887
intro 7888
spec 49 1 1757
= 1 4872
refl 48
law 7892
subst 7891 48 5 1757 7893
subst 741 48 0 7890 7894
mp 499 1757 7895
intro 7896
gen 7897
mp 393 1757 7898
intro 7899
dne 7900
intro 7901
gen 7902
mp 396 7889 7903
intro 7904
= 4611 17
imp 7906 89
all 7907
imp 7908 89
= 128 163
imp 7910 89
all 7911
imp 7912 89
= 143 161
imp 7914 89
all 7915
imp 7916 89
= 162 5
imp 7918 89
all 7919
imp 7920 89
imp 7921 2051
imp 7917 7922
imp 123 2493
imp 6888 7924
all 7925
spec 140 17 1757
spec 7926 70 7927
spec 7923 5 7928
= 143 623
imp 7930 89
all 7931
imp 7932 89
imp 375 7933
spec 381 17 1757
spec 7934 1 7935
mp 375 7936 5407
mp 7913 7929 7937
imp 5878 7921
spec 125 70 1757
spec 7939 5 7940
mp 383 7941 1757
mp 7909 7938 7942
intro 7943
= 163 481
subst 7945 1 0 1757 3471
subst 5878 4651 0 4667 7946
subst 741 70 0 7947 5891
mp 499 1757 7948
intro 7949
mp 207 7944 7950
mp 132 1757 7951
intro 7952
gen 7953
mp 385 1757 7954
intro 7955
dne 7956
intro 7957
intro 7958
gen 7959
gen 7960
mp 390 7905 7961
intro 7962
+ 3385 1
= 7964 69
imp 7965 89
all 7966
imp 7967 89
= 25 3385
imp 7969 89
all 7970
imp 7971 89
* 127 51
= 128 7973
imp 7974 89
all 7975
imp 7976 89
+ 7973 1
= 7978 5
imp 7979 89
all 7980
imp 7981 89
imp 7982 136
imp 7977 7983
* 5 51
spec 2054 7985 2055
spec 7984 59 7986
= 5 7985
imp 741 136
spec 125 5 1757
spec 7989 7985 7990
= 1 3385
spec 53 5 1757
refl 7985
law 7994
subst 7992 7985 5 7993 7995
mp 7988 7991 7996
mp 7972 7987 7997
= 7978 163
imp 7999 89
all 8000
imp 8001 89
imp 375 8002
imp 1138 8003
= 162 623
imp 8005 89
all 8006
imp 8007 89
imp 123 8008
imp 1142 8009
all 8010
= 4719 163
imp 8012 89
all 8013
imp 8014 89
imp 123 8015
imp 5178 8016
all 8017
all 8018
spec 172 5 1757
spec 8019 5 8020
spec 8011 51 8021
spec 8004 1 8022
mp 4141 8023 4159
mp 375 8024 1757
mp 7968 7998 8025
intro 8026
gen 8027
gen 8028
mp 382 7963 8029
intro 8030
* 338 1
+ 8032 5
= 8033 255
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
imp 355 8038
imp 8039 89
+ 8032 17
= 8041 255
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
imp 342 8046
imp 8047 89
= 720 1144
imp 8049 89
all 8050
imp 8051 89
* 1144 1
+ 8053 127
= 8054 856
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
imp 8052 8059
imp 8060 89
+ 8053 5
= 8062 856
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
imp 1148 8067
imp 8068 89
imp 8069 741
imp 8061 8070
* 256 856
s 8072
= 184 8073
imp 8074 89
all 8075
imp 8076 89
* 8073 1
+ 8078 17
= 8079 971
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
imp 8077 8084
imp 8085 89
= 7 8073
imp 8087 89
all 8088
imp 8089 89
+ 8078 5
= 8091 971
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
imp 8090 8096
imp 8097 89
imp 8098 119
imp 8086 8099
all 8100
= 282 978
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
imp 280 8106
imp 8107 89
= 294 978
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
imp 293 8113
imp 8114 89
imp 8115 119
imp 8108 8116
all 8117
all 8118
spec 306 142 1757
spec 8119 308 8120
spec 8101 5 8121
spec 8071 1 8122
imp 1157 8069
* 1177 1
+ 8125 5
= 8126 971
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
imp 1181 8131
imp 8132 89
imp 1190 8133
all 8134
= 978 315
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
imp 313 8140
imp 8141 89
= 324 978
imp 8143 89
all 8144
imp 8145 89
imp 8146 89
imp 313 8147
imp 8148 89
imp 8142 8149
all 8150
all 8151
spec 335 142 1757
spec 8152 127 8153
spec 8135 17 8154
spec 8124 5 8155
mp 351 8156 1757
mp 8048 8123 8157
spec 8124 1 8155
mp 363 8159 1757
mp 8040 8158 8160
intro 8161
intro 8162
gen 8163
gen 8164
gen 8165
gen 8166
gen 8167
mp 370 8031 8168
intro 8169
mp 313 1757 1757
intro 8171
intro 8172
mp 321 1757 8173
intro 8174
dne 8175
mp 313 1757 8176
mp 319 1757 1757
intro 8178
intro 8179
mp 321 1757 8180
intro 8181
dne 8182
spec 8043 1 1757
* 338 5
+ 8185 17
= 8186 1
subst 4731 142 315 1757 5312
= 8186 42
= 8032 343
spec 66 309 1757
spec 8190 1 8191
refl 324
law 8193
subst 8189 323 314 8192 8194
subst 8187 315 142 8188 8195
mp 325 8184 8196
intro 8197
mp 8045 1757 8198
intro 8199
gen 8200
mp 318 8183 8201
intro 8202
dne 8203
mp 328 8177 8204
intro 8205
intro 8206
gen 8207
gen 8208
gen 8209
gen 8210
mp 336 8170 8211
intro 8212
imp 266 89
all 8214
= 127 17
= 262 7694
= 5298 6393
= 142 127
imp 8218 8219
spec 5304 17 5305
spec 8220 261 8221
* 256 17
+ 8223 142
= 8224 1
= 856 1
+ 7647 127
+ 8223 127
= 8227 8228
= 720 256
imp 8230 89
all 8231
imp 8232 89
= 254 2100
imp 8234 89
all 8235
imp 8236 89
* 256 5
+ 8238 127
= 8239 856
+ 7647 142
= 8241 856
imp 8242 219
imp 8240 8243
imp 8237 8244
= 2273 2522
imp 8246 89
all 8247
imp 8248 89
* 2100 5
+ 8250 142
= 8251 971
* 2100 1
+ 8253 255
= 8254 971
imp 8255 219
imp 8252 8256
imp 8249 8257
all 8258
= 2325 2529
imp 8260 89
all 8261
imp 8262 89
* 2522 5
+ 8264 255
= 8265 978
* 2522 1
+ 8267 17
= 8268 978
imp 8269 219
imp 8266 8270
imp 8263 8271
all 8272
all 8273
s 1055
= 254 8275
imp 8276 89
all 8277
imp 8278 89
* 2529 5
+ 8280 127
= 8281 1055
* 2529 1
+ 8283 17
= 8284 1055
imp 8285 219
imp 8282 8286
imp 8279 8287
all 8288
all 8289
all 8290
all 5233
spec 274 255 1757
spec 8292 142 8293
spec 8291 17 8294
spec 8274 127 8295
spec 8259 1 8296
spec 8245 5 8297
mp 8233 8298 1757
mp 266 8299 1757
mp 263 8300 1757
mp 123 7840 8301
= 2273 2100
imp 8303 89
all 8304
imp 8305 89
= 8224 856
= 8227 856
imp 8308 996
imp 8307 8309
imp 8306 8310
= 2325 2522
imp 8312 89
all 8313
imp 8314 89
+ 8250 255
= 8316 971
+ 8253 142
= 8318 971
imp 8319 219
imp 8317 8320
imp 8315 8321
all 8322
= 2667 2529
imp 8324 89
all 8325
imp 8326 89
+ 8264 856
= 8328 978
imp 8329 8270
imp 8327 8330
all 8331
all 8332
spec 8291 127 8294
spec 8333 17 8334
spec 8323 5 8335
spec 8311 1 8336
mp 260 8337 1757
mp 263 8338 1757
mp 266 8339 1757
mp 219 8302 8340
subst 500 5 1 8341 3844
subst 1852 1 5 8342 1949
refl 7694
law 8344
subst 8229 5 1 8343 8345
= 1 8239
refl 265
law 8348
subst 8347 265 255 1757 8349
subst 8226 265 7694 8346 8350
subst 8225 255 7694 8351 1757
mp 8217 8222 8352
mp 8216 1757 8353
intro 8354
gen 8355
mp 8215 1757 8356
intro 8357
dne 8358
mp 37 1757 8359
intro 8360
gen 8361
mp 285 1757 8362
intro 8363
dne 8364
intro 8365
mp 298 1757 1757
intro 8367
intro 8368
mp 300 1757 8369
intro 8370
dne 8371
mp 298 8366 8372
intro 8373
mp 300 1757 7771
intro 8375
dne 8376
mp 293 8374 8377
intro 8378
mp 301 8379 1757
intro 8380
mp 286 1757 1757
intro 8382
intro 8383
mp 288 1757 8384
intro 8385
dne 8386
mp 286 8381 8387
intro 8388
intro 7528
intro 8390
mp 288 1757 8391
intro 8392
dne 8393
mp 280 8389 8394
intro 8395
mp 289 8396 1757
intro 8397
intro 8398
gen 8399
gen 8400
gen 8401
gen 8402
mp 307 8213 8403
intro 8404
s 8224
+ 8406 1
= 8407 8224
imp 8408 89
all 8409
imp 8410 89
spec 196 262 1757
+ 8239 1
= 8413 8224
imp 8414 89
all 8415
imp 8416 89
= 8407 8239
imp 8418 89
all 8419
imp 8420 89
* 2100 127
+ 8422 255
s 8423
+ 8424 1
* 2100 17
+ 8426 142
= 8425 8427
imp 8428 89
all 8429
imp 8430 89
+ 8427 1
= 8432 5
imp 8433 89
all 8434
imp 8435 89
= 8425 5
imp 8437 89
all 8438
imp 8439 89
imp 8436 8440
imp 8431 8441
* 2522 142
+ 8443 856
s 8444
+ 8445 1
= 8446 17
imp 8447 89
all 8448
imp 8449 89
= 8446 5
imp 8451 89
all 8452
imp 8453 89
imp 123 8454
imp 8450 8455
all 8456
s 262
spec 140 8458 1757
spec 8457 265 8459
spec 8442 262 8460
+ 8223 256
+ 8462 1
= 8463 8239
imp 8464 89
all 8465
imp 8466 89
= 8407 8462
imp 8468 89
all 8469
imp 8470 89
+ 8422 2100
= 8425 8472
imp 8473 89
all 8474
imp 8475 89
+ 8472 1
= 8477 5
imp 8478 89
all 8479
imp 8480 89
imp 8481 8440
imp 8476 8482
spec 8457 7730 8459
spec 8483 265 8484
+ 8223 253
+ 8486 1
= 8487 8462
imp 8488 89
all 8489
imp 8490 89
= 8407 8486
imp 8492 89
all 8493
imp 8494 89
+ 8422 256
= 8425 8496
imp 8497 89
all 8498
imp 8499 89
+ 8496 1
= 8501 5
imp 8502 89
all 8503
imp 8504 89
imp 8505 8440
imp 8500 8506
+ 261 276
spec 8457 8508 8459
spec 8507 7730 8509
= 8458 8508
= 8406 1
imp 8512 8440
spec 125 8458 1757
spec 8513 8508 8514
= 1 8486
addS 261 127
law 8517
refl 8508
law 8519
subst 8516 8508 8458 8518 8520
mp 8511 8515 8521
mp 8495 8510 8522
+ 8223 1
= 8524 8223
imp 8525 89
all 8526
imp 8527 89
+ 8422 1
= 8529 8422
imp 8530 89
all 8531
imp 8532 89
+ 8422 5
= 8501 8534
imp 8535 89
all 8536
imp 8537 89
imp 2489 8538
imp 8533 8539
+ 8443 1
= 8541 8443
imp 8542 89
all 8543
imp 8544 89
+ 8443 17
+ 8546 1
+ 8443 5
= 8547 8548
imp 8549 89
all 8550
imp 8551 89
imp 123 8552
imp 8545 8553
all 8554
* 2529 255
+ 8556 1
= 8557 127
imp 8558 89
all 8559
imp 8560 89
+ 8556 17
+ 8562 1
= 8563 150
imp 8564 89
all 8565
imp 8566 89
imp 123 8567
imp 8561 8568
all 8569
all 8570
spec 159 261 1757
spec 8571 261 8572
spec 8555 276 8573
spec 8540 253 8574
spec 107 261 1757
mp 8528 8575 8576
mp 260 8577 1757
mp 8491 8523 8578
mp 8471 8485 8579
+ 8238 1
= 8581 8239
imp 8582 89
all 8583
imp 8584 89
= 8463 8238
imp 8586 89
all 8587
imp 8588 89
= 8477 8426
imp 8590 89
all 8591
imp 8592 89
+ 8426 1
= 8594 5
imp 8595 89
all 8596
imp 8597 89
imp 8598 8481
imp 8593 8599
+ 8443 2522
+ 8601 1
= 8602 17
imp 8603 89
all 8604
imp 8605 89
= 8602 5
imp 8607 89
all 8608
imp 8609 89
imp 123 8610
imp 8606 8611
all 8612
spec 140 7730 1757
spec 8613 264 8614
spec 8600 265 8615
* 256 183
+ 8617 1
= 8618 8238
imp 8619 89
all 8620
imp 8621 89
= 8463 8617
imp 8623 89
all 8624
imp 8625 89
* 2100 276
= 8477 8627
imp 8628 89
all 8629
imp 8630 89
+ 8627 1
= 8632 5
imp 8633 89
all 8634
imp 8635 89
imp 8636 8481
imp 8631 8637
spec 8613 7726 8614
spec 8638 264 8639
= 7730 7726
= 8462 1
imp 8642 8481
spec 125 7730 1757
spec 8643 7726 8644
= 1 8617
mulS 253 5
law 8647
refl 7726
law 8649
subst 8646 7726 7730 8648 8650
mp 8641 8645 8651
mp 8626 8640 8652
= 2325 2100
imp 8654 89
all 8655
imp 8656 89
= 8632 8250
imp 8658 89
all 8659
imp 8660 89
imp 1985 8661
imp 8657 8662
= 2667 2522
imp 8664 89
all 8665
imp 8666 89
* 2522 17
+ 8668 1
= 8669 8264
imp 8670 89
all 8671
imp 8672 89
imp 123 8673
imp 8667 8674
all 8675
= 2934 127
imp 8677 89
all 8678
imp 8679 89
* 2529 17
+ 8681 1
= 8682 163
imp 8683 89
all 8684
imp 8685 89
imp 123 8686
imp 8680 8687
all 8688
all 8689
spec 172 253 1757
spec 8690 253 8691
spec 8676 6 8692
spec 8663 1 8693
spec 107 253 1757
mp 2577 8694 8695
mp 201 8696 1757
mp 8622 8653 8697
mp 8589 8616 8698
= 265 265
spec 8583 17 1757
mp 8700 8701 8349
intro 8702
mp 8585 8699 8703
mp 8467 8580 8704
mp 8421 8461 8705
= 265 262
= 8239 1
imp 8708 8436
spec 125 265 1757
spec 8709 262 8710
= 1 8224
refl 262
law 8713
subst 8712 262 255 1757 8714
subst 8708 255 262 8715 1757
mp 8707 8711 8716
mp 8417 8706 8717
mp 8411 8412 8718
intro 8719
imp 219 89
spec 251 1 1757
spec 250 5 8722
mp 8721 8723 1757
mp 201 8720 8724
intro 8725
dne 8726
intro 8727
intro 8728
intro 8729
gen 8730
gen 8731
gen 8732
gen 8733
gen 8734
gen 8735
mp 275 8405 8736
intro 8737
imp 1852 89
spec 225 1 1757
spec 224 5 8740
mp 219 8741 7110
spec 7989 1 7990
subst 1852 1 5 1757 1949
mp 119 8743 8744
mp 123 1757 8745
intro 8746
mp 8739 8742 8747
intro 8748
gen 8749
gen 8750
mp 252 8738 8751
intro 8752
imp 132 89
= 236 235
= 128 142
imp 8756 89
all 8757
imp 8758 89
= 235 3878
imp 8760 4308
imp 8759 8761
= 3878 236
imp 8763 740
imp 2047 8764
all 8765
spec 241 5 1757
spec 8766 17 8767
spec 8762 1 8768
imp 2051 89
imp 8770 1302
spec 221 17 1757
spec 8771 5 8772
mp 8754 8773 1757
mp 818 8769 8774
* 127 6
= 1 8776
refl 235
law 8778
subst 8777 235 236 1757 8779
mp 8755 8775 8780
subst 500 5 17 8781 3844
mp 37 1757 8782
intro 8783
= 3878 235
imp 8785 8216
imp 147 8786
* 142 208
= 8788 236
imp 8789 4941
imp 6888 8790
all 8791
spec 241 17 1757
spec 8792 5 8793
spec 8787 1 8794
mp 132 8795 1757
mp 237 8796 1757
mp 37 1757 8797
intro 8798
mp 8754 8784 8799
intro 8800
dne 8801
intro 8802
gen 8803
gen 8804
gen 8805
mp 245 8753 8806
intro 8807
* 1 6
= 8809 0
= 142 143
+ 142 0
= 1 8812
refl 4662
law 8814
subst 8813 4662 127 4664 8815
subst 8811 0 1 5471 8816
subst 6978 128 17 1757 8817
intro 8818
= 7732 0
+ 3353 1
= 8821 0
imp 8822 206
spec 233 64 1757
spec 8823 1 8824
+ 3353 5
= 8826 1
* 5 183
= 1 8828
mulS 1 5
law 8830
refl 8809
law 8832
subst 8829 8809 7732 8831 8833
subst 8827 8809 0 1757 8834
mp 8820 8825 8835
mp 206 8819 8836
intro 8837
+ 8776 8809
+ 8776 0
= 8839 8840
+ 1 8828
= 8842 7366
= 8828 0
imp 8843 8844
* 17 276
+ 1 8846
= 8847 13
= 8846 5
imp 8848 8849
all 8850
spec 46 8809 1757
spec 8851 0 8852
spec 8845 8776 8853
* 142 183
+ 8855 8828
= 8856 1
* 128 6
* 6739 183
= 8859 1
* 17 6
* 127 183
= 8862 1
+ 8855 0
= 1 8864
add0 8776
law 8866
refl 8840
law 8868
subst 8865 8840 8776 8867 8869
= 1 8855
refl 8776
law 8872
subst 8871 8776 8861 1757 8873
subst 8863 8776 8840 8870 8874
* 1 183
= 8859 8876
refl 8858
law 8878
subst 8877 128 17 1757 8879
subst 8860 8861 8840 8875 8880
+ 3617 127
+ 64 8882
+ 1 8883
= 1 8859
* 6393 7320
+ 5 142
+ 51 17
* 8887 8888
= 8889 1
+ 1 64
+ 8891 8882
+ 5 3353
+ 8893 1
+ 5 8821
= 8894 8895
spec 23 1 1757
spec 22 64 8897
spec 8896 8882 8898
* 1 7320
* 127 7320
+ 8900 8901
* 5 8888
* 142 8888
+ 8903 8904
= 8905 1
+ 8891 8901
+ 8893 8904
= 8908 8894
= 8904 1
+ 127 3617
spec 5977 3617 5978
+ 7973 163
+ 3413 161
= 8914 1
+ 127 163
+ 142 161
= 8917 143
refl 8916
law 8919
subst 8918 163 3617 3923 8920
+ 1 161
= 8914 8922
spec 53 127 1757
refl 8913
law 8925
subst 8923 7973 127 8924 8926
subst 8915 8916 8911 8921 8927
* 142 371
+ 3413 625
= 8929 8930
* 255 8
+ 590 592
= 8932 8933
all 8934
spec 74 127 1757
spec 8935 51 8936
spec 8931 5 8937
subst 8910 8913 8911 8928 8938
subst 8910 8911 8882 8912 8939
refl 8907
law 8941
subst 8909 8901 8882 8940 8942
+ 1 8904
= 8905 8944
= 8903 1
+ 52 64
+ 7985 3353
+ 1 3353
= 8948 8949
spec 53 1 1757
refl 8947
law 8952
subst 8950 52 1 8951 8953
* 5 371
+ 7985 59
= 8955 8956
spec 74 1 1757
spec 73 51 8958
spec 8957 5 8959
subst 8946 8947 8891 8954 8960
refl 8902
law 8962
subst 8945 8900 8891 8961 8963
subst 8906 8907 8892 8943 8964
* 8887 1
+ 59 625
= 8966 8967
spec 80 1 1757
spec 79 127 8969
spec 8968 7320 8970
subst 8890 8902 8892 8965 8971
subst 8890 8892 8884 8899 8972
* 6393 6
* 8887 183
= 8975 8966
refl 8974
law 8977
subst 8976 6 7320 7338 8978
spec 5977 1 5978
subst 8877 128 6393 8980 8879
subst 8860 8974 8886 8979 8981
subst 8860 8886 8884 8973 8982
subst 8885 8858 8884 8983 8879
+ 8882 8891
+ 875 142
+ 8986 8893
= 8987 1
+ 64 127
+ 1 8989
+ 3617 8990
+ 3353 142
+ 5 8992
+ 875 8993
= 8994 1
+ 3617 8989
+ 1 8996
+ 875 8992
+ 5 8998
= 8999 8
+ 875 8821
+ 875 1
+ 3353 9002
= 9001 9003
+ 3575 8
+ 3575 1
+ 5 9006
= 9005 9007
all 9008
spec 34 3617 1757
spec 9009 64 9010
spec 9004 127 9011
refl 8997
law 9013
subst 9000 8996 8883 9012 9014
+ 875 8
+ 5 9002
= 9016 9017
spec 9009 1 9010
spec 9018 8989 9019
subst 8995 8997 8884 9015 9020
+ 127 8891
+ 3617 9022
+ 142 8893
+ 875 9024
= 9025 9002
= 9024 1
+ 127 64
+ 1 9028
+ 142 3353
+ 5 9030
= 9031 8
spec 5977 64 5978
refl 9029
law 9034
subst 9032 9028 8989 9033 9035
+ 142 8
+ 5 143
= 9037 9038
+ 255 8
+ 5 2438
= 9040 9041
all 9042
spec 34 127 1757
spec 9043 1 9044
spec 9039 64 9045
subst 9027 9029 8990 9036 9046
refl 9023
law 9048
subst 9026 9022 8990 9047 9049
+ 8986 1
+ 875 143
= 9051 9052
+ 3575 5
+ 9054 1
= 9055 9005
all 9056
spec 23 3617 1757
spec 9057 127 9058
spec 9053 8891 9059
subst 8988 9023 8991 9050 9060
subst 8988 8991 8884 9021 9061
+ 8882 8809
+ 8986 8828
= 9064 9051
= 8828 1
= 8828 59
subst 9067 6 7320 7338 8833
subst 9066 8900 8891 8961 9068
refl 9063
law 9070
subst 9065 8809 8891 9069 9071
= 8856 8842
= 8855 1
= 8855 625
subst 9075 6 7320 7338 8873
subst 9074 8901 8882 8940 9076
refl 8839
law 9078
subst 9073 8776 8882 9077 9079
subst 8857 9063 8985 9072 9080
subst 8857 8985 8884 9062 9081
subst 8857 8884 8858 8984 9082
subst 8857 8858 8840 8881 9083
mp 8841 8854 9084
mp 8810 8838 9085
mp 8216 1757 9086
intro 9087
gen 9088
mp 131 1757 9089
intro 9090
dne 9091
intro 9092
intro 9093
gen 9094
gen 9095
gen 9096
mp 242 8808 9097
intro 9098
+ 5 208
= 9100 0
= 208 0
imp 9101 9102
imp 232 9103
all 9104
= 7366 0
imp 9106 5449
ind 232
mp 9107 9108 5465
= 9 0
nz 8
law 9111
s 18
= 9113 1
+ 17 6
= 1 9115
addS 5 1
law 9117
refl 9100
law 9119
subst 9116 9100 9 9118 9120
subst 9114 9100 0 1757 9121
mp 9110 9112 9122
intro 9123
dne 9124
intro 9125
intro 9126
gen 9127
mp 9105 9109 9128
gen 9129
mp 234 9099 9130
intro 9131
spec 1998 1 1999
spec 4258 5 9133
spec 3037 1 3038
mp 123 9135 1757
mp 202 9136 1757
mp 201 9134 9137
mp 219 9138 1757
mp 1972 1973 9139
intro 9140
dne 9141
intro 9142
intro 9143
gen 9144
gen 9145
mp 230 9132 9146
intro 9147
mp 207 7791 1757
= 254 127
imp 9150 89
all 9151
imp 9152 89
spec 9151 1 1757
+ 253 5
= 9155 1
= 1 148
refl 150
law 9158
subst 9157 150 17 1757 9159
subst 475 17 150 9160 2408
= 9155 143
+ 51 6393
+ 127 208
+ 142 6
= 1 9165
= 9165 1
+ 127 371
+ 142 7320
= 9169 1
+ 51 128
+ 51 6739
= 9172 371
refl 9171
law 9174
subst 9173 128 6393 8980 9175
+ 142 371
+ 51 143
= 9177 9178
spec 9043 51 9044
spec 9179 1 9180
subst 9170 9171 9163 9176 9181
= 9165 143
refl 9164
law 9184
subst 9183 208 371 7378 9185
subst 9167 9168 9163 9182 9186
subst 9166 9164 9163 9187 9185
+ 51 127
+ 9189 1
+ 51 142
+ 9191 5
= 9192 1
+ 9191 1
= 9194 9178
+ 7320 1
+ 51 8
= 9196 9197
all 9198
spec 23 51 1757
spec 9199 127 9200
spec 9195 1 9201
subst 9193 9171 9163 9176 9202
= 9155 13
= 253 1
spec 5977 51 5978
= 1 7299
= 7299 1
s 4662
s 8812
= 9210 208
refl 9209
law 9212
subst 9211 4662 127 4664 9213
addS 127 0
law 9215
subst 9208 9209 276 9214 9216
refl 7286
law 9218
subst 9207 7286 276 9217 9219
subst 9205 7286 9189 9206 9220
refl 720
law 9222
subst 9204 276 9189 9221 9223
subst 9156 9190 9163 9203 9224
subst 9156 9163 9164 9188 9225
subst 9162 208 5 7481 9226
subst 9156 150 17 9161 9227
mp 4253 9154 9228
intro 9229
mp 9153 1757 9230
intro 9231
gen 9232
mp 211 9149 9233
intro 9234
dne 9235
mp 4256 1757 9236
intro 9237
= 127 128
= 1 4662
add0 17
law 9241
refl 7326
law 9243
subst 9240 7326 17 9242 9244
subst 9239 0 1 5471 9245
subst 2179 25 5 1757 9246
mp 37 1757 9247
intro 9248
dne 9249
mp 4256 1757 9250
intro 9251
mp 207 9238 9252
intro 9253
dne 9254
mp 4256 1757 9255
intro 9256
gen 9257
mp 122 1757 9258
intro 9259
dne 9260
intro 9261
intro 9262
gen 9263
gen 9264
mp 226 9148 9265
intro 9266
imp 201 89
= 8 183
imp 9269 89
all 9270
imp 9271 89
imp 9268 9272
all 9273
imp 221 9274
all 9275
imp 112 89
imp 9277 424
all 9278
ind 221
mp 112 1757 5402
intro 9281
dne 9282
intro 9283
gen 9284
mp 9279 9280 9285
= 8 253
imp 9287 89
all 9288
imp 9289 89
spec 190 1 1757
spec 189 17 9291
spec 8771 1 1757
imp 2051 5158
spec 190 17 1757
spec 9294 1 9295
mp 136 9296 1757
subst 1995 208 5 7481 9297
mp 4256 1757 9298
intro 9299
mp 7106 9293 9300
mp 996 9292 9301
subst 9290 208 5 7481 9302
mp 4168 1757 9303
intro 9304
gen 9305
mp 211 9149 9306
intro 9307
dne 9308
mp 9272 1757 9309
intro 9310
= 8 276
imp 9312 89
all 9313
imp 9314 89
spec 112 6 1757
subst 9315 0 1 5471 9316
mp 9272 1757 9317
intro 9318
mp 207 9311 9319
intro 9320
dne 9321
intro 9322
gen 9323
intro 9324
gen 9325
mp 9276 9286 9326
mp 222 9267 9327
intro 9328
imp 9102 89
= 6 208
imp 9331 89
all 9332
imp 9333 89
imp 9330 9334
imp 213 9335
all 9336
imp 5449 89
= 0 208
imp 9339 89
all 9340
imp 9341 89
imp 9338 9342
ind 213
mp 5449 1757 4280
intro 9345
dne 9346
intro 9347
mp 9343 9344 9348
= 208 208
spec 9332 1 1757
refl 208
law 9352
mp 9350 9351 9353
intro 9354
intro 9355
intro 9356
gen 9357
mp 9337 9349 9358
mp 214 9329 9359
intro 9360
mp 201 9134 1757
spec 125 1 1757
spec 124 5 9363
subst 500 5 1 1757 3844
mp 1852 9364 9365
mp 219 9362 9366
mp 1972 1973 9367
intro 9368
intro 9369
gen 9370
gen 9371
mp 205 9361 9372
intro 9373
nz 1
law 9375
= 9100 5893
+ 1 6
= 9378 7366
= 6 0
imp 9379 9380
+ 1 183
= 9382 13
= 183 5
imp 9383 9384
all 9385
spec 46 208 1757
spec 9386 0 9387
spec 9381 5 9388
= 9115 1
+ 183 5
= 9391 1
= 1 7326
refl 5893
law 9394
subst 9393 5893 5 5895 9395
subst 9392 5 5893 9396 1757
+ 51 13
= 1 9391
+ 8888 5
= 9400 1
+ 51 18
= 9402 371
refl 9197
law 9404
subst 9403 8 13 6833 9405
+ 8888 1
+ 51 25
= 9407 9408
spec 9199 5 9200
spec 9409 1 9410
subst 9401 9197 9398 9406 9411
= 9391 13
refl 7
law 9414
subst 9413 6 7320 7338 9415
subst 9392 9196 9398 9412 9416
subst 9399 7 9398 9417 9415
+ 5 371
+ 17 7320
= 9420 1
+ 17 371
= 9422 9408
+ 127 8
+ 5 128
= 9424 9425
all 9426
spec 34 5 1757
spec 9427 51 9428
spec 9423 1 9429
subst 9421 9197 9398 9406 9430
= 9115 25
subst 9432 208 371 7378 9120
subst 9390 9419 9398 9431 9433
subst 9390 9398 7 9418 9434
subst 9390 7 5893 9397 9435
mp 9377 9389 9436
mp 9102 9376 9437
mp 89 1757 9438
intro 9439
gen 9440
mp 194 1757 9441
intro 9442
dne 9443
intro 9444
gen 9445
mp 197 9374 9446
intro 9447
spec 5188 1 1757
+ 276 5
= 9450 208
= 1 150
refl 25
law 9453
subst 9452 25 5 1757 9454
subst 500 5 25 9455 3844
= 9450 1
+ 51 42
s 25
s 150
= 1 9460
= 9460 1
+ 42 51
+ 6358 51
= 9464 1
+ 1 8888
= 9419 9197
spec 34 1 1757
spec 33 51 9468
spec 9467 17 9469
+ 1 7262
+ 5 7286
= 9472 8
spec 6394 51 6395
refl 9471
law 9475
subst 9473 7262 8888 9474 9476
+ 6358 1
= 9478 9425
spec 22 17 8897
spec 9479 51 9480
subst 9465 9471 9466 9477 9481
subst 9465 9466 9458 9470 9482
s 42
= 1 9464
+ 42 0
s 9486
+ 6358 0
s 9488
= 9489 208
add0 42
law 9491
refl 9487
law 9493
subst 9490 9486 42 9492 9494
addS 42 0
law 9496
subst 9465 9487 9484 9495 9497
refl 9463
law 9499
subst 9485 9463 9484 9498 9500
= 9460 208
refl 9459
law 9503
subst 9502 25 42 6396 9504
subst 9462 9484 9463 9501 9505
subst 9462 9463 9458 9483 9506
subst 9461 9459 9458 9507 9504
+ 9189 5
= 9509 1
+ 51 150
= 9511 371
refl 9408
law 9513
subst 9512 25 42 6396 9514
= 9190 9171
spec 9199 17 9200
spec 9516 1 9517
subst 9510 9408 9458 9515 9518
= 9450 13
= 276 1
= 1 7286
= 7286 1
= 9209 208
refl 7327
law 9525
subst 9524 7326 17 9242 9526
addS 17 0
law 9528
subst 9523 7327 183 9527 9529
refl 7262
law 9531
subst 9522 7262 183 9530 9532
subst 9521 7262 8888 9474 9533
refl 184
law 9535
subst 9520 183 8888 9534 9536
subst 9457 9407 9458 9519 9537
subst 9457 9458 9459 9508 9538
subst 9451 25 5 9456 9539
mp 185 9449 9540
intro 9541
mp 5190 1757 9542
intro 9543
gen 9544
mp 122 1757 9545
intro 9546
dne 9547
intro 9548
gen 9549
gen 9550
mp 191 9448 9551
intro 9552
spec 145 1 1757
+ 128 5
= 9555 18
= 6868 128
= 6739 127
imp 9557 9558
+ 255 17
+ 9560 1
= 9561 8
= 9560 5
imp 9562 9563
all 9564
spec 40 128 1757
spec 9565 17 9566
spec 9559 5 9567
+ 6739 17
= 9569 1
+ 1 6358
+ 148 5
= 1 9572
= 9572 1
+ 6658 5
= 9575 1
+ 5 6393
spec 9427 1 9428
spec 32 127 9578
+ 17 6739
= 9580 25
refl 9425
law 9582
subst 9581 128 6393 8980 9583
+ 6658 1
+ 17 143
= 9585 9586
= 174 9424
all 9588
spec 23 5 1757
spec 9589 127 9590
spec 9587 1 9591
subst 9576 9425 9577 9584 9592
subst 9576 9577 9571 9579 9593
= 9572 13
refl 174
law 9596
subst 9595 150 6358 6683 9597
subst 9574 9478 9571 9594 9598
subst 9573 174 9571 9599 9597
+ 6393 5
+ 8887 17
= 9602 1
+ 1 150
+ 5 148
= 9605 8
refl 9604
law 9607
subst 9606 150 6358 6683 9608
+ 8887 1
= 9610 9038
spec 22 127 8897
spec 9611 5 9612
subst 9603 9604 9571 9609 9613
= 9569 42
refl 9555
law 9616
subst 9615 128 6393 8980 9617
subst 9570 9601 9571 9614 9618
subst 9570 9571 174 9600 9619
subst 9570 174 18 1757 9620
mp 9556 9568 9621
mp 129 9554 9622
intro 9623
mp 147 1757 9624
intro 9625
gen 9626
mp 177 1757 9627
intro 9628
dne 9629
intro 9630
gen 9631
gen 9632
gen 9633
mp 182 9553 9634
intro 9635
+ 2414 1
= 9637 161
imp 9638 89
all 9639
imp 9640 89
* 856 142
+ 9642 1
= 9643 2414
imp 9644 89
all 9645
imp 9646 89
+ 3617 625
+ 2414 9648
= 9649 161
spec 9645 9648 1757
+ 875 64
+ 9642 9652
= 9653 3354
+ 856 17
= 1 9655
refl 6879
law 9657
subst 9656 6879 142 1757 9658
subst 4731 142 6879 9659 5312
* 9655 5
+ 875 9661
+ 9642 9662
* 9655 1
= 9663 9664
= 1 6739
refl 128
law 9667
subst 9666 128 17 1757 9668
subst 475 17 128 9669 2408
= 9663 1
+ 3617 3575
+ 3897 9672
+ 64 9673
* 6879 128
* 9655 6739
= 1 9676
= 9676 1
+ 5 255
* 9679 6393
+ 17 856
* 9681 8887
= 9682 1
+ 64 3617
+ 3897 3575
+ 9684 9685
+ 3353 875
+ 6109 3585
+ 9687 9688
= 9689 1
+ 3617 9685
+ 64 9691
+ 875 9688
+ 3353 9693
= 9694 8821
+ 6109 1
+ 875 9696
+ 6109 9002
= 9697 9698
spec 9009 3897 9010
spec 9699 3575 9700
refl 9692
law 9702
subst 9695 9691 9673 9701 9703
+ 9687 1
= 9705 9003
+ 880 5
+ 9707 1
+ 880 8
= 9708 9709
all 9710
spec 23 64 1757
spec 9711 3617 9712
spec 9706 9685 9713
subst 9690 9692 9674 9704 9714
* 5 6393
* 255 6393
+ 9716 9717
* 17 8887
* 856 8887
+ 9719 9720
= 9721 1
+ 9684 9717
+ 9687 9720
= 9724 9705
= 9720 1
+ 592 2414
+ 3739 9642
= 9728 1
+ 3897 2414
+ 6109 9642
= 9731 9696
= 2725 5995
spec 66 255 1757
spec 9733 127 9734
refl 9730
law 9736
subst 9732 2414 3575 9735 9737
+ 1 9642
= 9728 9739
spec 9733 1 9734
refl 9727
law 9742
subst 9740 592 3897 9741 9743
subst 9729 9730 9685 9738 9744
* 856 8
+ 3739 2725
= 9746 9747
spec 7161 1 7162
spec 9748 127 9749
subst 9726 9727 9685 9745 9750
refl 9723
law 9752
subst 9725 9717 9685 9751 9753
+ 1 9720
= 9721 9755
= 9719 1
+ 59 3617
+ 69 875
+ 1 875
= 9759 9760
= 70 3465
spec 66 5 1757
spec 9762 1 9763
refl 9758
law 9765
subst 9761 59 64 9764 9766
* 127 8
+ 163 481
= 9768 9769
all 9770
spec 74 5 1757
spec 9771 1 9772
spec 72 127 9773
subst 9757 9758 9684 9767 9774
refl 9718
law 9776
subst 9756 9716 9684 9775 9777
subst 9722 9723 9686 9754 9778
* 9681 1
+ 70 2725
= 9780 9781
* 150 1
+ 481 59
= 9783 9784
all 9785
spec 80 5 1757
spec 9786 255 9787
spec 9782 6393 9788
subst 9683 9718 9686 9779 9789
subst 9683 9686 9674 9715 9790
* 9679 128
* 9681 6739
= 9793 9780
refl 9792
law 9795
subst 9794 128 6393 8980 9796
* 1 6739
= 9676 9798
spec 6465 5 6466
refl 9675
law 9801
subst 9799 6879 9679 9800 9802
subst 9678 9792 9680 9797 9803
subst 9678 9680 9674 9791 9804
subst 9677 9675 9674 9805 9802
+ 3897 3617
+ 64 9807
+ 3575 9808
+ 6109 875
+ 3353 9810
+ 3585 9811
= 9812 1
+ 3575 9807
+ 64 9814
+ 3585 9810
+ 3353 9816
= 9817 8821
= 9816 1
+ 3575 3617
+ 3897 9820
+ 3585 875
+ 6109 9822
= 9823 9696
+ 3585 1
+ 1 3585
= 9825 9826
spec 15 3575 1757
spec 9827 3617 9828
refl 9821
law 9830
subst 9824 9820 9672 9829 9831
+ 3585 9696
+ 6109 9825
= 9833 9834
+ 3689 8
+ 3689 1
+ 5 9837
= 9836 9838
all 9839
spec 34 3575 1757
spec 9840 3897 9841
spec 9835 3617 9842
subst 9819 9821 9673 9832 9843
refl 9815
law 9845
subst 9818 9814 9673 9844 9846
+ 3585 8821
+ 3353 9825
= 9848 9849
spec 9840 64 9841
spec 9850 9807 9851
subst 9813 9815 9674 9847 9852
* 6879 1
+ 3617 9854
+ 3575 9855
+ 3585 9662
= 9857 9825
= 9662 1
+ 64 3897
+ 3617 9860
+ 3353 6109
+ 875 9862
= 9863 1
+ 3617 3897
+ 64 9865
+ 875 6109
+ 3353 9867
= 9868 8821
= 9002 9760
spec 15 3617 1757
spec 9870 3897 9871
refl 9866
law 9873
subst 9869 9865 9807 9872 9874
spec 9004 3897 9011
subst 9864 9866 9808 9875 9876
= 9662 9002
= 9661 1
* 9679 1
* 9681 5
= 9881 1
+ 59 592
+ 69 3739
= 9884 1
+ 64 592
+ 3353 3739
= 9887 8821
refl 9886
law 9889
subst 9888 592 3897 9741 9890
= 9884 7130
refl 9883
law 9893
subst 9892 59 64 9764 9894
subst 9885 9886 9860 9891 9895
spec 9782 1 9788
subst 9882 9883 9860 9896 9897
= 9661 64
refl 9854
law 9900
subst 9899 6879 9679 9800 9901
subst 9879 9880 9860 9898 9902
refl 9855
law 9904
subst 9878 9854 9860 9903 9905
subst 9859 9861 9808 9877 9906
refl 9856
law 9908
subst 9858 9855 9808 9907 9909
+ 1 9662
= 9663 9911
+ 2414 9855
refl 9913
law 9914
subst 9912 2414 3575 9735 9915
subst 9671 9856 9809 9910 9916
subst 9671 9809 9674 9853 9917
subst 9671 9674 9675 9806 9918
subst 9665 128 17 9670 9919
subst 9654 6879 142 9660 9920
mp 9650 9651 9921
intro 9922
mp 9647 1757 9923
intro 9924
gen 9925
mp 131 1757 9926
intro 9927
dne 9928
mp 9641 1757 9929
intro 9930
gen 9931
mp 146 1757 9932
intro 9933
dne 9934
intro 9935
intro 9936
gen 9937
gen 9938
gen 9939
gen 9940
mp 173 9636 9941
intro 9942
+ 255 127
+ 9944 1
= 9945 148
imp 9946 89
all 9947
imp 9948 89
+ 856 142
+ 9950 1
= 9951 9944
imp 9952 89
all 9953
imp 9954 89
+ 9944 8
= 9956 148
spec 9953 8 1757
+ 9950 18
= 9959 6393
+ 9655 1
= 9959 9961
= 9959 1
+ 127 255
+ 5 9964
+ 1 9965
+ 6879 128
+ 9655 6739
= 1 9968
= 9968 1
+ 9679 6393
+ 9681 8887
= 9972 1
+ 1 9964
+ 5 9974
spec 32 9964 9578
+ 255 6393
+ 5 9977
+ 856 8887
+ 17 9979
= 9980 25
= 9979 1
+ 1 9944
+ 5 9950
= 9984 8
spec 6465 127 6466
refl 9983
law 9987
subst 9985 9944 9964 9986 9988
+ 971 8
+ 5 2550
= 9990 9991
all 9992
spec 34 255 1757
spec 9993 1 9994
spec 6349 127 9995
subst 9982 9983 9974 9989 9996
refl 9978
law 9998
subst 9981 9977 9974 9997 9999
+ 9681 1
+ 17 2496
= 10001 10002
spec 9589 255 9590
spec 10003 6393 10004
subst 9973 9978 9975 10000 10005
subst 9973 9975 9966 9976 10006
+ 9679 128
+ 9681 6739
= 10009 10001
refl 10008
law 10011
subst 10010 128 6393 8980 10012
+ 1 6739
= 9968 10014
refl 9967
law 10016
subst 10015 6879 9679 9800 10017
subst 9970 10008 9971 10013 10018
subst 9970 9971 9966 10007 10019
subst 9969 9967 9966 10020 10017
+ 9964 13
+ 142 856
+ 10023 6811
= 10024 1
+ 1 9679
+ 127 10026
+ 5 9681
+ 142 10028
= 10029 1
+ 127 9679
+ 1 10031
+ 142 9681
+ 5 10033
= 10034 8
+ 142 25
= 10036 9586
spec 9043 5 9044
spec 10037 255 10038
refl 10032
law 10040
subst 10035 10031 9965 10039 10041
spec 9039 9679 9045
subst 10030 10032 9966 10042 10043
+ 255 13
+ 127 10045
+ 856 6811
+ 142 10047
= 10048 143
= 10047 1
+ 1 6879
+ 5 9655
= 10052 8
refl 10051
law 10054
subst 10053 6879 9679 9800 10055
spec 6349 5 9995
subst 10050 10051 10026 10056 10057
refl 10046
law 10059
subst 10049 10045 10026 10058 10060
+ 10023 1
+ 142 2496
= 10062 10063
= 6880 9040
all 10065
spec 23 127 1757
spec 10066 255 10067
spec 10064 13 10068
subst 10025 10046 10027 10061 10069
subst 10025 10027 9966 10044 10070
+ 9964 8
+ 10023 18
= 10073 10062
refl 10072
law 10075
subst 10074 8 13 6833 10076
+ 1 18
= 9959 10078
refl 9956
law 10080
subst 10079 9944 9964 9986 10081
subst 9963 10072 10022 10077 10082
subst 9963 10022 9966 10071 10083
subst 9963 9966 9967 10021 10084
subst 9962 128 17 9670 10085
subst 9960 6879 142 9660 10086
mp 9957 9958 10087
intro 10088
mp 9955 1757 10089
intro 10090
gen 10091
mp 131 1757 10092
intro 10093
dne 10094
mp 9949 1757 10095
intro 10096
gen 10097
mp 146 1757 10098
intro 10099
dne 10100
intro 10101
intro 10102
gen 10103
gen 10104
gen 10105
gen 10106
mp 160 9943 10107
intro 10108
= 9037 17
spec 5176 8 1757
+ 255 18
= 10112 1
= 10112 13
= 1 9560
refl 6739
law 10116
subst 10115 6739 127 1757 10117
refl 127
law 10119
subst 4572 127 6739 10118 10120
+ 1 8887
+ 9560 5
= 1 10123
= 10123 1
+ 17 255
+ 10126 5
= 10127 1
+ 5 5298
spec 32 142 9578
+ 17 6879
= 10131 25
spec 6101 1 6102
refl 9038
law 10134
subst 10132 143 5298 10133 10135
+ 10126 1
+ 17 2438
= 10137 10138
spec 9589 142 9590
spec 10139 1 10140
subst 10128 9038 10129 10136 10141
subst 10128 10129 10122 10130 10142
= 10123 13
spec 6101 5 6102
refl 6868
law 10146
subst 10144 6739 8887 10145 10147
subst 10125 9610 10122 10143 10148
subst 10124 6868 10122 10149 10147
+ 142 13
+ 255 6811
= 10152 1
+ 5 9560
= 10154 8
refl 10014
law 10156
subst 10155 6739 8887 10145 10157
spec 6350 1 6351
spec 9042 5 10159
subst 10153 10014 10122 10158 10160
= 10112 2438
refl 9037
law 10163
subst 10162 8 13 6833 10164
subst 10113 10151 10122 10161 10165
subst 10113 10122 6868 10150 10166
subst 10114 6739 127 10121 10167
subst 10113 128 17 9670 10168
mp 10110 10111 10169
intro 10170
mp 5178 1757 10171
intro 10172
gen 10173
mp 131 1757 10174
intro 10175
dne 10176
mp 2047 1757 10177
intro 10178
gen 10179
mp 131 1757 10180
intro 10181
dne 10182
intro 10183
intro 10184
gen 10185
gen 10186
gen 10187
mp 141 10109 10188
intro 10189
= 5893 1
spec 121 0 1757
= 7326 1
subst 10193 5 1 1757 5895
mp 10191 10192 10194
intro 10195
intro 10196
gen 10197
gen 10198
mp 126 10190 10199
intro 10200
= 7298 208
spec 115 51 1757
= 1 6
subst 10204 208 371 7378 9353
subst 7365 371 208 10205 7361
mp 10202 10203 10206
intro 10207
gen 10208
mp 118 10201 10209
intro 10210
spec 110 1 1757
mp 3 10212 4869
intro 10213
gen 10214
mp 113 10211 10215
intro 10216
= 7366 1
spec 105 0 1757
mp 10218 10219 7370
intro 10220
gen 10221
mp 108 10217 10222
intro 10223
* 1 0
= 10225 0
spec 100 0 1757
mul0 1
law 10228
mp 10226 10227 10229
intro 10230
gen 10231
mp 103 10224 10232
intro 10233
spec 95 1 1757
spec 56 1 1757
mp 56 10235 10236
intro 10237
gen 10238
mp 98 10234 10239
intro 10240
spec 90 51 1757
mp 53 10242 8951
intro 10243
gen 10244
mp 93 10241 10245
intro 10246
* 69 208
* 17 236
= 10248 10249
imp 84 10250
all 10251
* 59 0
* 5 10225
= 10253 10254
ind 84
* 69 0
= 10257 1
= 4651 70
= 1 5451
refl 10225
law 10261
subst 10260 10225 0 10229 10262
refl 5451
law 10264
subst 10259 0 10225 10263 10265
= 1 4651
mul0 5
law 10268
subst 10267 5451 0 10269 10265
subst 4271 5451 10254 10266 10270
mul0 59
law 10272
subst 10258 0 10254 10271 10273
mp 10255 10256 10274
* 692 6
= 10276 1
+ 82 69
* 692 5
+ 10279 692
= 10280 1
+ 83 69
* 127 69
+ 10283 692
= 10284 1
+ 59 5
* 17 10286
+ 69 17
* 127 10288
= 10289 481
= 1 8861
mulS 5 1
law 10292
refl 236
law 10294
subst 10291 236 10286 10293 10295
refl 10287
law 10297
subst 10290 10286 236 10296 10298
= 1 10289
* 127 460
+ 10283 481
= 10301 10302
* 142 8
+ 623 625
= 10304 10305
all 10306
spec 74 17 1757
spec 10307 59 10308
spec 10303 5 10309
subst 10300 10287 10282 10310 10298
subst 10285 10287 10249 10299 10311
+ 1 692
= 10280 10313
refl 10278
law 10315
subst 10314 82 83 1757 10316
subst 10281 10282 10249 10312 10317
mulS 69 1
law 10319
subst 10277 10278 10249 10318 10320
intro 10321
gen 10322
mp 10252 10275 10323
gen 10324
gen 10325
mp 87 10247 10326
intro 10327
* 6843 5
= 10329 1
* 1 18
* 5 6843
= 10332 1
+ 3465 64
+ 3617 3353
= 10335 1
+ 70 64
+ 163 3353
= 10338 4611
spec 66 1 1757
spec 65 5 10340
refl 10337
law 10342
subst 10339 64 59 10341 10343
= 10335 8949
spec 65 17 10340
refl 10334
law 10347
subst 10345 3465 70 10346 10348
subst 10336 10337 77 10344 10349
* 5 128
+ 3617 59
= 10351 10352
spec 73 17 8958
spec 10353 5 10354
subst 10333 10334 77 10350 10355
* 6843 1
* 1 6843
= 10357 10358
spec 66 18 1757
spec 10359 1 10360
subst 10330 10331 77 10356 10361
gen 10362
gen 10363
gen 10364
mp 81 10328 10365
intro 10366
* 17 9100
+ 69 235
= 10368 10369
imp 72 10370
all 10371
* 5 7366
+ 59 5451
= 10373 10374
ind 72
* 17 5893
= 10377 1
= 69 1
+ 59 0
+ 69 0
= 10381 460
refl 10380
law 10383
subst 10382 0 5451 10270 10384
= 1 10381
add0 59
law 10387
subst 10386 10380 59 10388 10384
subst 10379 10380 10374 10385 10389
= 10377 70
refl 10373
law 10392
subst 10391 7366 1 7370 10393
subst 10378 59 10374 10390 10394
mp 10375 10376 10395
* 127 9115
= 10397 1
* 17 9
* 127 9113
= 10400 1
+ 68 17
* 127 18
+ 10403 127
= 10404 1
+ 71 17
+ 692 163
+ 10407 127
= 10408 1
+ 70 17
+ 69 10410
+ 163 127
+ 692 10412
= 10413 693
mulS 17 1
law 10415
subst 8777 235 10410 10416 8779
refl 10411
law 10418
subst 10414 10410 235 10417 10419
+ 10407 1
+ 692 4611
= 10421 10422
+ 4926 1
+ 725 8
= 10424 10425
all 10426
spec 23 69 1757
spec 10427 70 10428
spec 10423 17 10429
subst 10409 10411 10369 10420 10430
= 10404 6393
refl 10402
law 10433
subst 10432 68 71 1757 10434
subst 10405 10406 10369 10431 10435
mulS 17 8
law 10437
subst 10401 10402 10369 10436 10438
= 10397 481
refl 10368
law 10441
subst 10440 9100 9 9118 10442
subst 10398 10399 10369 10439 10443
intro 10444
gen 10445
mp 10372 10396 10446
gen 10447
gen 10448
mp 75 10367 10449
intro 10450
* 208 5
= 236 10452
imp 65 10453
all 10454
= 10225 48
ind 65
= 5451 1
subst 7891 48 0 7890 7893
subst 10458 0 48 10459 10229
mp 10456 10457 10460
= 8861 1
= 10288 1
+ 64 5
* 6 17
= 1 10465
spec 62 1 1757
spec 61 5 10467
refl 10452
law 10469
subst 10466 10452 10464 10468 10470
= 10288 42
refl 10286
law 10473
subst 10472 59 64 1757 10474
subst 10463 10464 10452 10471 10475
subst 10462 10286 10452 10476 10293
intro 10477
gen 10478
mp 10455 10461 10479
gen 10480
mp 67 10451 10481
intro 10482
* 6 208
+ 236 208
= 10484 10485
imp 61 10486
all 10487
+ 10225 0
= 7611 10489
ind 61
= 7615 1
+ 5451 0
= 1 10493
add0 10225
law 10495
refl 10489
law 10497
subst 10494 10489 10225 10496 10498
subst 4271 10225 10489 10499 10263
subst 10492 0 10489 10500 7619
mp 10490 10491 10501
* 183 6
= 10503 1
+ 5203 183
= 10505 1
+ 60 6
+ 69 5
+ 10508 183
= 10509 1
+ 60 5
s 10511
+ 10508 17
s 10513
= 10514 1
+ 10286 1
s 10516
+ 10288 5
s 10518
= 10519 1
+ 10286 208
+ 10288 6
= 10522 9378
refl 10521
law 10524
subst 10523 10286 236 10296 10525
= 1 10522
addS 10286 1
law 10528
subst 10527 10521 10517 10529 10525
subst 10520 10521 10485 10526 10530
= 10514 208
+ 10508 1
+ 460 5
= 10533 10534
+ 4860 1
+ 693 5
= 10536 10537
all 10538
spec 29 59 1757
spec 10539 1 10540
spec 10535 5 10541
refl 10512
law 10543
subst 10532 10511 10516 10542 10544
subst 10515 10517 10485 10531 10545
addS 60 5
law 10547
subst 10510 10512 10485 10546 10548
= 10505 9382
subst 10550 58 60 1757 7742
subst 10506 10507 10485 10549 10551
mulS 6 1
law 10553
subst 10504 7740 10485 10552 10554
intro 10555
gen 10556
mp 10488 10502 10557
gen 10558
mp 63 10483 10559
intro 10560
* 51 208
= 10562 208
imp 56 10563
all 10564
* 51 0
= 10566 0
ind 56
mul0 51
law 10569
mp 10567 10568 10570
* 51 6
= 10572 1
+ 55 51
* 51 5
+ 10575 51
= 10576 1
+ 55 0
s 10578
+ 10575 0
s 10580
= 10581 1
s 55
s 10575
= 10584 208
refl 10583
law 10586
subst 10585 55 1 1757 10587
= 10581 208
add0 55
law 10590
refl 10579
law 10592
subst 10589 10578 55 10591 10593
subst 10582 10583 208 10588 10594
addS 55 0
law 10596
subst 10577 10579 208 10595 10597
mulS 51 1
law 10599
subst 10573 10574 208 10598 10600
intro 10601
gen 10602
mp 10565 10571 10603
mp 57 10561 10604
intro 10605
= 7985 1
+ 10225 1
+ 5451 5
= 10609 1
= 10609 13
refl 10608
law 10612
subst 10611 10225 0 10229 10613
subst 10610 2 1 4869 10614
mulS 1 0
law 10616
subst 10607 10608 1 10615 10617
gen 10618
mp 54 10606 10619
intro 10620
* 0 208
= 10622 0
imp 49 10623
all 10624
* 0 0
= 10626 0
ind 49
mul0 0
law 10629
mp 10627 10628 10630
* 0 6
= 10632 1
+ 48 0
+ 4872 0
= 10635 1
add0 48
law 10637
subst 10636 48 0 1757 10638
mulS 0 1
law 10640
subst 10633 10634 0 10639 10641
intro 10642
gen 10643
mp 10625 10631 10644
mp 50 10621 10645
intro 10646
= 128 25
imp 10648 8216
= 143 8
imp 10650 4941
all 10651
spec 40 17 1757
spec 10652 5 10653
spec 10649 1 10654
= 150 1
= 6358 1
spec 14 5 7360
subst 10657 13 8 10658 1757
subst 10656 42 8 10659 6396
mp 36 10655 10660
intro 10661
gen 10662
gen 10663
gen 10664
mp 47 10647 10665
intro 10666
+ 17 208
= 10668 9100
imp 10669 37
imp 38 10670
all 10671
= 5893 7366
imp 10673 119
ind 38
subst 10193 7366 1 7370 1757
subst 741 5893 1 10676 9396
intro 10677
mp 10674 10675 10678
= 9459 9
inj 25 8
law 10681
+ 127 6
= 10683 1
subst 10684 9100 9 9118 1757
= 1 10683
addS 17 1
law 10687
refl 10668
law 10689
subst 10686 10668 9459 10688 10690
subst 9462 10668 9 10685 10691
mp 10680 10682 10692
mp 36 1757 10693
intro 10694
intro 10695
gen 10696
mp 10672 10679 10697
gen 10698
gen 10699
mp 41 10667 10700
intro 10701
+ 127 18
= 10703 1
+ 6843 5
= 10705 1
+ 6811 1
+ 6934 1
+ 17 128
= 10708 10709
spec 9589 17 9590
spec 10710 1 10711
= 10705 13
spec 6394 5 6395
refl 19
law 10715
subst 10713 18 6811 10714 10716
subst 10706 10707 31 10712 10717
= 1 10705
+ 6843 1
+ 127 25
= 10720 10721
= 6868 9037
all 10723
spec 23 17 1757
spec 10724 5 10725
spec 10722 1 10726
subst 10719 19 20 10727 10716
subst 10704 19 31 10718 10728
gen 10729
gen 10730
gen 10731
mp 35 10702 10732
intro 10733
+ 17 13
+ 150 17
= 1 10736
spec 10724 1 10725
spec 9588 5 10738
refl 26
law 10740
subst 10737 26 10735 10739 10741
= 10703 128
refl 20
law 10744
subst 10743 8 13 6833 10745
subst 10704 10735 26 10742 10746
subst 10706 20 26 10747 10727
gen 10748
gen 10749
gen 10750
mp 30 10734 10751
intro 10752
+ 18 208
+ 17 9100
= 10754 10755
imp 21 10756
all 10757
+ 8 0
+ 5 7366
= 10759 10760
ind 21
+ 18 0
= 10763 1
= 18 25
= 1 5893
refl 7366
law 10767
subst 10766 7366 1 7370 10768
refl 8
law 10770
subst 10765 1 7366 10769 10771
add0 8
law 10773
subst 10764 8 10760 10772 10774
mp 10761 10762 10775
+ 6843 6
= 10777 1
s 19
s 10705
= 10780 1
s 20
s 10703
= 10783 1
+ 17 9
+ 127 9113
= 10786 128
refl 10785
law 10788
subst 10787 9 9100 9121 10789
= 1 10786
addS 17 8
law 10792
subst 10791 10785 10782 10793 10789
subst 10784 10785 10755 10790 10794
= 10780 208
refl 10779
law 10797
subst 10796 19 20 1757 10798
subst 10781 10782 10755 10795 10799
addS 18 1
law 10801
subst 10778 10779 10755 10800 10802
intro 10803
gen 10804
mp 10758 10776 10805
gen 10806
gen 10807
mp 24 10753 10808
intro 10809
+ 208 5
= 9100 10811
imp 14 10812
all 10813
= 7366 2
ind 14
= 1 6869
refl 2
law 10818
subst 10817 2 1 4869 10819
subst 10191 1 2 10820 7370
mp 10815 10816 10821
s 13
+ 6 17
= 1 10824
spec 11 1 1757
spec 10 5 10826
refl 10811
law 10828
subst 10825 10811 10823 10827 10829
= 9113 208
refl 9
law 10832
subst 10831 8 13 1757 10833
subst 9114 10823 10811 10830 10834
subst 9390 9 10811 10835 9118
intro 10836
gen 10837
mp 10814 10822 10838
gen 10839
mp 16 10810 10840
intro 10841
+ 6 208
s 9100
= 10843 10844
imp 10 10845
all 10846
+ 208 0
= 10848 7367
ind 10
+ 6 0
= 10851 1
subst 9331 1 7366 10769 9353
add0 208
law 10854
subst 10852 208 7367 10853 10855
mp 10849 10850 10856
+ 183 6
= 10858 1
s 7
s 9391
= 10861 1
s 9
s 9113
= 10864 208
refl 10863
law 10866
subst 10865 9 9100 9121 10867
= 10861 208
refl 10860
law 10870
subst 10869 7 9 1757 10871
subst 10862 10863 10844 10868 10872
addS 6 1
law 10874
subst 10859 10860 10844 10873 10875
intro 10876
gen 10877
mp 10847 10857 10878
gen 10879
mp 12 10842 10880
intro 10881
+ 0 208
= 10883 208
imp 3 10884
all 10885
+ 0 0
= 10887 0
ind 3
add0 0
law 10890
mp 10888 10889 10891
+ 0 6
= 10893 1
s 2
s 6869
= 10896 208
refl 10895
law 10898
subst 10897 2 1 1757 10899
addS 0 1
law 10901
subst 10894 10895 208 10900 10902
intro 10903
gen 10904
mp 10886 10892 10905
mp 4 10882 10906"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 + n8) = n4) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → False)) → False))) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + (n8 * n9))) → False)) → False) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n5) → False)) → False) → (n9 = (Nat.succ 0))))))))) → (∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0)))))) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n5) → False)) → False) → (n9 = (Nat.succ 0)))))))))) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8))))))) → ((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 + n8) = n4)) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8))))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + (n8 * n9))))))))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → (((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n8)) → ((∃ n10 : Nat, ((n9 * n10) = n5)) → (n9 = (Nat.succ 0))))))))) → (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n6)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0)))))) ∧ ((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n6)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n8)) → ((∃ n10 : Nat, ((n9 * n10) = n5)) → (n9 = (Nat.succ 0))))))))))))))))))))))) :=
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
