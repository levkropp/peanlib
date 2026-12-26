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
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n3
= 10 0
v n2
= 12 0
imp 11 13
v n1
s 15
+ 16 2
v n5
= 17 18
imp 19 6
all 20
imp 21 6
* 4 10
+ 23 2
= 24 18
imp 25 6
imp 22 26
imp 27 6
imp 28 6
all 29
imp 30 6
imp 9 31
imp 32 6
imp 14 33
imp 34 6
+ 4 10
= 16 36
= 2 0
imp 11 38
* 4 15
+ 40 2
= 41 12
imp 42 6
imp 22 43
imp 44 6
imp 45 6
all 46
imp 47 6
imp 9 48
imp 49 6
imp 39 50
imp 51 6
+ 15 2
= 53 4
imp 54 6
all 55
imp 56 6
* 18 15
+ 58 2
v n6
= 59 60
imp 61 6
all 62
imp 63 6
imp 57 64
imp 64 57
imp 66 6
imp 65 67
imp 68 6
+ 12 2
= 70 15
imp 71 6
all 72
imp 73 6
+ 60 2
= 75 58
imp 76 6
all 77
imp 78 6
imp 74 79
imp 79 74
imp 81 6
imp 80 82
imp 83 6
imp 84 6
imp 69 85
imp 86 6
all 87
imp 52 88
imp 37 89
imp 35 90
imp 9 91
all 92
all 93
all 94
all 95
all 96"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 5 1
= 25 5
imp 91 80
all 92
imp 93 80
imp 90 94
all 95
all 96
v n3
+ 98 1
= 99 17
imp 100 80
all 101
imp 102 80
= 99 5
imp 104 80
all 105
imp 106 80
imp 94 107
imp 103 108
all 109
all 110
all 111
v n4
+ 113 1
= 114 98
imp 115 80
all 116
imp 117 80
+ 113 17
+ 119 1
+ 98 5
= 120 121
imp 122 80
all 123
imp 124 80
imp 94 125
imp 118 126
all 127
all 128
all 129
all 130
* 113 17
+ 132 1
* 98 5
= 133 134
imp 135 80
all 136
imp 137 80
imp 94 138
imp 118 139
all 140
all 141
all 142
all 143
+ 121 1
= 145 18
imp 146 80
all 147
imp 148 80
imp 149 103
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 80
all 157
imp 158 80
imp 94 159
all 160
all 161
= 7 5
imp 163 80
all 164
imp 165 80
imp 166 80
all 167
= 155 5
imp 169 80
all 170
imp 171 80
imp 90 80
imp 172 173
all 174
all 175
= 1 0
imp 177 80
s 1
= 5 179
imp 180 80
all 181
imp 182 80
imp 178 183
all 184
imp 94 80
= 8 17
imp 187 80
all 188
imp 189 80
imp 186 190
all 191
all 192
imp 173 172
imp 94 194
all 195
all 196
imp 190 90
imp 94 198
all 199
all 200
+ 51 1
= 202 5
imp 203 80
all 204
imp 205 80
imp 206 183
all 207
= 202 6
imp 209 80
all 210
imp 211 80
all 212
s 98
= 7 214
imp 215 80
all 216
imp 217 80
* 214 1
+ 219 5
= 220 17
imp 221 80
all 222
imp 223 80
imp 224 80
imp 218 225
imp 226 80
imp 227 80
all 228
imp 229 80
all 230
all 231
= 7 98
imp 233 80
all 234
imp 235 80
+ 66 1
= 237 98
imp 238 80
imp 236 239
imp 240 80
imp 241 80
all 242
imp 243 80
imp 244 80
all 245
imp 246 80
imp 206 247
all 248
all 249
= 17 0
= 1 98
imp 251 252
= 202 98
imp 254 80
all 255
imp 256 80
* 98 1
+ 258 5
= 259 113
imp 260 80
all 261
imp 262 80
imp 263 80
imp 236 264
imp 265 80
imp 257 266
imp 267 80
imp 253 268
imp 269 80
imp 241 270
all 271
all 272
all 273
all 274
= 5 0
= 1 17
imp 276 277
= 202 17
imp 279 80
all 280
imp 281 80
= 7 17
imp 283 80
all 284
imp 285 80
+ 67 5
= 287 98
imp 288 80
all 289
imp 290 80
imp 291 80
imp 286 292
imp 293 80
imp 282 294
imp 295 80
imp 278 296
imp 297 80
imp 298 80
all 299
imp 300 80
all 301
all 302
imp 186 286
all 304
all 305
s 113
+ 307 1
v n5
s 309
= 308 310
imp 311 80
all 312
imp 313 80
* 307 5
+ 315 98
= 316 309
* 307 1
+ 318 17
= 319 309
imp 320 190
imp 317 321
imp 314 322
all 323
all 324
all 325
all 326
all 327
all 328
+ 214 1
= 330 309
imp 331 80
all 332
imp 333 80
* 113 98
+ 335 17
= 336 309
imp 337 80
imp 334 338
imp 339 80
= 7 309
imp 341 80
all 342
imp 343 80
* 113 5
+ 345 1
= 346 309
imp 347 80
imp 344 348
imp 349 80
= 98 5
= 17 1
imp 352 80
imp 351 353
imp 354 80
imp 350 355
imp 340 356
all 357
all 358
all 359
all 360
all 361
all 362
imp 251 276
= 7 113
imp 365 80
all 366
imp 367 80
* 98 17
+ 369 1
= 370 113
imp 371 80
imp 368 372
imp 373 80
imp 374 80
all 375
imp 376 80
imp 257 377
imp 378 80
imp 364 379
imp 380 80
imp 270 241
imp 381 382
imp 257 383
all 384
all 385
all 386
all 387
imp 270 238
imp 381 389
all 390
all 391
all 392
all 393
imp 276 177
imp 282 244
imp 396 80
imp 395 397
imp 398 80
all 239
imp 400 80
imp 399 401
all 402
all 403
all 404
= 308 98
imp 406 80
all 407
imp 408 80
s 119
+ 410 1
= 411 121
imp 412 80
all 413
imp 414 80
imp 94 415
imp 409 416
all 417
all 418
all 419
all 420
* 17 6
= 330 422
imp 423 80
all 424
imp 425 80
imp 399 426
imp 282 427
all 428
all 429
all 430
+ 134 1
= 432 113
imp 433 80
all 434
imp 435 80
imp 190 436
imp 436 190
imp 438 80
imp 437 439
imp 440 80
imp 381 441
imp 257 442
all 443
all 444
all 445
all 446
+ 98 17
= 6 448
imp 251 177
= 432 17
imp 451 80
imp 368 452
imp 453 80
imp 454 80
all 455
imp 456 80
imp 257 457
imp 458 80
imp 450 459
imp 460 80
= 114 134
imp 462 80
all 463
imp 464 80
imp 461 465
imp 449 466
imp 257 467
all 468
all 469
all 470
all 471
imp 172 80
imp 473 190
all 474
all 475
= 202 113
imp 477 80
all 478
imp 479 80
+ 113 98
= 154 481
= 98 0
imp 483 276
= 133 98
imp 485 80
imp 344 486
imp 487 80
imp 488 80
all 489
imp 490 80
imp 480 491
imp 492 80
imp 484 493
imp 494 80
+ 309 1
= 496 345
imp 497 80
all 498
imp 499 80
imp 500 94
imp 495 501
imp 482 502
imp 480 503
all 504
all 505
all 506
all 507
all 508
v n6
+ 510 1
* 309 5
= 511 512
imp 513 80
all 514
imp 515 80
imp 94 516
imp 516 94
imp 518 80
imp 517 519
imp 520 80
= 8 113
imp 522 80
all 523
imp 524 80
+ 512 1
= 526 510
imp 527 80
all 528
imp 529 80
imp 525 530
imp 530 525
imp 532 80
imp 531 533
imp 534 80
hyp
= 113 0
imp 537 483
= 202 309
imp 539 80
all 540
imp 541 80
= 7 510
imp 543 80
all 544
imp 545 80
* 309 113
+ 547 1
= 548 510
imp 549 80
imp 546 550
imp 551 80
imp 552 80
all 553
imp 554 80
imp 542 555
imp 556 80
imp 538 557
imp 558 80
= 202 510
imp 560 80
all 561
imp 562 80
= 309 0
imp 564 537
v n7
= 7 566
imp 567 80
all 568
imp 569 80
* 510 309
+ 571 1
= 572 566
imp 573 80
imp 570 574
imp 575 80
imp 576 80
all 577
imp 578 80
imp 563 579
imp 580 80
imp 565 581
imp 582 80
= 8 309
imp 584 80
all 585
imp 586 80
* 510 5
+ 588 1
= 589 566
imp 590 80
all 591
imp 592 80
imp 587 593
imp 593 587
imp 595 80
imp 594 596
imp 597 80
imp 583 598
imp 563 599
= 202 566
imp 601 80
all 602
imp 603 80
= 510 0
imp 605 276
v n8
= 7 607
imp 608 80
all 609
imp 610 80
* 566 17
+ 612 1
= 613 607
imp 614 80
imp 611 615
imp 616 80
imp 617 80
all 618
imp 619 80
imp 604 620
imp 621 80
imp 606 622
imp 623 80
* 566 5
+ 625 1
= 626 607
imp 627 80
all 628
imp 629 80
imp 190 630
imp 630 190
imp 632 80
imp 631 633
imp 634 80
imp 624 635
imp 604 636
all 637
v n9
= 370 639
imp 640 80
imp 368 641
imp 642 80
imp 643 80
all 644
imp 645 80
imp 257 646
imp 647 80
imp 364 648
imp 649 80
= 432 639
imp 651 80
all 652
imp 653 80
imp 190 654
imp 654 190
imp 656 80
imp 655 657
imp 658 80
imp 650 659
imp 257 660
all 661
all 662
spec 446 309 536
spec 663 113 664
spec 638 98 665
spec 600 1 666
mp 542 667 536
mp 559 668 536
mp 535 536 669
* 309 17
+ 671 1
= 672 512
imp 673 80
all 674
imp 675 80
= 511 671
imp 677 80
all 678
imp 679 80
+ 566 1
* 510 98
= 681 682
imp 683 80
all 684
imp 685 80
+ 682 1
= 687 5
imp 688 80
all 689
imp 690 80
= 681 5
imp 692 80
all 693
imp 694 80
imp 691 695
imp 686 696
* 113 1
+ 607 1
= 699 17
imp 700 80
all 701
imp 702 80
= 699 5
imp 704 80
all 705
imp 706 80
imp 94 707
imp 703 708
all 709
spec 111 309 536
spec 710 345 711
spec 697 698 712
imp 537 276
= 672 98
imp 715 80
imp 546 716
imp 717 80
imp 718 80
all 719
imp 720 80
imp 542 721
imp 722 80
imp 714 723
imp 724 80
+ 309 113
= 154 726
+ 510 309
= 214 728
imp 564 177
= 589 113
imp 731 80
imp 570 732
imp 733 80
imp 734 80
all 735
imp 736 80
imp 563 737
imp 738 80
imp 730 739
imp 740 80
= 681 588
imp 742 80
all 743
imp 744 80
imp 741 745
imp 729 746
imp 563 747
+ 566 510
= 6 749
imp 605 177
= 626 17
imp 752 80
imp 611 753
imp 754 80
imp 755 80
all 756
imp 757 80
imp 604 758
imp 759 80
imp 751 760
imp 761 80
= 699 625
imp 763 80
all 764
imp 765 80
imp 762 766
imp 750 767
imp 604 768
all 769
+ 607 17
= 6 771
+ 639 1
= 773 134
imp 774 80
all 775
imp 776 80
imp 461 777
imp 772 778
imp 257 779
all 780
all 781
spec 471 309 536
spec 782 113 783
spec 770 17 784
spec 748 5 785
mp 542 786 536
mp 727 787 536
mp 725 788 536
mp 680 713 789
= 496 309
imp 791 80
all 792
imp 793 80
= 511 510
imp 795 80
all 796
imp 797 80
= 687 588
imp 799 80
all 800
imp 801 80
imp 107 802
imp 798 803
= 681 566
imp 805 80
all 806
imp 807 80
= 613 625
imp 809 80
all 810
imp 811 80
imp 94 812
imp 808 813
all 814
= 699 98
imp 816 80
all 817
imp 818 80
* 607 17
+ 820 1
= 821 134
imp 822 80
all 823
imp 824 80
imp 94 825
imp 819 826
all 827
all 828
spec 143 113 536
spec 829 113 830
spec 815 5 831
spec 804 1 832
spec 83 113 536
mp 794 833 834
mp 94 835 536
mp 676 790 836
intro 837
mp 517 536 838
imp 564 251
= 687 113
imp 841 80
imp 570 842
imp 843 80
imp 844 80
all 845
imp 846 80
imp 563 847
imp 848 80
imp 840 849
imp 850 80
imp 745 107
imp 851 852
imp 729 853
imp 563 854
= 307 749
= 613 309
imp 857 80
imp 611 858
imp 859 80
imp 860 80
all 861
imp 862 80
imp 604 863
imp 864 80
imp 606 865
imp 866 80
imp 766 94
imp 867 868
imp 856 869
imp 604 870
all 871
= 202 607
imp 873 80
all 874
imp 875 80
+ 607 566
= 154 877
= 566 0
imp 879 276
= 7 639
imp 881 80
all 882
imp 883 80
= 821 98
imp 885 80
imp 884 886
imp 887 80
imp 888 80
all 889
imp 890 80
imp 876 891
imp 892 80
imp 880 893
imp 894 80
* 607 5
= 773 896
imp 897 80
all 898
imp 899 80
imp 900 94
imp 895 901
imp 878 902
imp 876 903
all 904
all 905
+ 639 98
= 154 907
v n10
+ 909 1
= 910 345
imp 911 80
all 912
imp 913 80
imp 914 94
imp 495 915
imp 908 916
imp 480 917
all 918
all 919
all 920
spec 508 309 536
spec 921 113 922
spec 906 17 923
spec 872 5 924
spec 855 1 925
mp 542 926 536
mp 727 927 536
mp 725 928 536
mp 516 929 536
intro 930
mp 518 839 931
intro 932
mp 521 670 933
intro 934
gen 935
intro 936
intro 937
intro 938
intro 939
gen 940
gen 941
gen 942
gen 943
gen 944
intro 945
imp 286 80
spec 475 1 536
spec 474 5 948
= 330 98
imp 950 80
all 951
imp 952 80
spec 167 17 536
* 113 6
+ 955 1
= 956 98
imp 957 80
all 958
imp 959 80
= 330 955
imp 961 80
all 962
imp 963 80
* 309 154
= 308 965
imp 966 80
all 967
imp 968 80
+ 965 1
= 970 5
imp 971 80
all 972
imp 973 80
= 308 5
imp 975 80
all 976
imp 977 80
imp 974 978
imp 969 979
+ 310 1
= 981 17
imp 982 80
all 983
imp 984 80
= 981 5
imp 986 80
all 987
imp 988 80
imp 94 989
imp 985 990
all 991
* 98 179
spec 111 154 536
spec 992 993 994
spec 980 17 995
+ 726 1
= 997 955
imp 998 80
all 999
imp 1000 80
= 330 726
imp 1002 80
all 1003
imp 1004 80
= 308 728
imp 1006 80
all 1007
imp 1008 80
+ 728 1
= 1010 5
imp 1011 80
all 1012
imp 1013 80
imp 1014 978
imp 1009 1015
spec 992 481 994
spec 1016 993 1017
= 214 1
imp 1019 978
spec 96 154 536
spec 1020 481 1021
mp 482 1022 536
mp 1005 1018 1023
+ 345 113
+ 1025 1
= 1026 955
imp 1027 80
all 1028
imp 1029 80
= 997 1025
imp 1031 80
all 1032
imp 1033 80
+ 671 309
= 1010 1035
imp 1036 80
all 1037
imp 1038 80
+ 1035 1
= 1040 5
imp 1041 80
all 1042
imp 1043 80
imp 1044 1014
imp 1039 1045
+ 749 1
= 1047 17
imp 1048 80
all 1049
imp 1050 80
= 1047 5
imp 1052 80
all 1053
imp 1054 80
imp 94 1055
imp 1051 1056
all 1057
+ 258 98
spec 111 481 536
spec 1058 1059 1060
spec 1046 993 1061
= 114 113
imp 1063 80
all 1064
imp 1065 80
= 496 5
imp 1067 80
all 1068
imp 1069 80
+ 671 5
= 1010 1071
imp 1072 80
all 1073
imp 1074 80
imp 1070 1075
imp 680 1076
+ 566 17
+ 1078 1
+ 682 5
= 1079 1080
imp 1081 80
all 1082
imp 1083 80
imp 94 1084
imp 686 1085
all 1086
+ 771 1
= 1088 121
imp 1089 80
all 1090
imp 1091 80
imp 94 1092
imp 819 1093
all 1094
all 1095
spec 130 113 536
spec 1096 258 1097
spec 1087 98 1098
spec 1077 98 1099
mp 500 1100 536
spec 83 98 536
mp 1066 1101 1102
mp 1034 1062 1103
= 1059 993
= 1025 1
imp 1106 1044
spec 96 1059 536
spec 1107 993 1108
* 1 98
+ 1110 98
= 1 955
= 955 1
* 98 202
+ 51 5
* 113 1115
= 1116 1
+ 98 1110
+ 1 113
= 114 1119
spec 15 98 536
spec 1120 1110 1121
* 98 51
+ 1123 258
* 113 51
+ 1125 345
= 1126 1
+ 98 258
+ 113 345
= 1129 114
* 1 113
= 698 1131
spec 63 98 536
spec 1132 1 1133
refl 1128
law 1135
subst 1130 258 1110 1134 1136
+ 1 345
= 1126 1138
spec 53 98 536
refl 1124
law 1141
subst 1139 1123 98 1140 1142
subst 1127 1128 1118 1137 1143
* 113 202
+ 1125 698
= 1145 1146
* 309 8
* 309 1
+ 512 1149
= 1148 1150
all 1151
spec 71 98 536
spec 1152 51 1153
spec 1147 1 1154
subst 1117 1124 1118 1144 1155
subst 1117 1118 1111 1122 1156
= 955 698
= 6 1
+ 1 51
spec 15 1 536
spec 14 51 1161
+ 5 51
= 1 1163
= 1163 1
+ 1 0
s 1166
+ 5 0
s 1168
= 1169 179
add0 1
law 1171
refl 1167
law 1173
subst 1170 1166 1 1172 1174
addS 1 0
law 1176
subst 1165 1167 179 1175 1177
refl 1160
law 1179
subst 1164 1160 179 1178 1180
subst 1159 1160 202 1162 1181
refl 993
law 1183
subst 1158 179 202 1182 1184
subst 1113 1114 1111 1157 1185
subst 1112 993 1111 1186 1184
= 1025 1119
refl 1059
law 1189
subst 1188 258 1110 1134 1190
subst 1106 1111 993 1187 1191
mp 1105 1109 1192
mp 1030 1104 1193
mp 1001 1024 1194
mp 964 996 1195
all 486
imp 1197 80
= 956 132
imp 1199 80
all 1200
imp 1201 80
* 309 98
= 970 1203
imp 1204 80
all 1205
imp 1206 80
+ 1203 1
= 1208 5
imp 1209 80
all 1210
imp 1211 80
imp 1212 974
imp 1207 1213
* 510 214
+ 1215 1
= 1216 17
imp 1217 80
all 1218
imp 1219 80
= 1216 5
imp 1221 80
all 1222
imp 1223 80
imp 94 1224
imp 1220 1225
all 1226
spec 111 993 536
spec 1227 134 1228
spec 1214 17 1229
= 970 512
imp 1231 80
all 1232
imp 1233 80
imp 172 1234
imp 794 1235
* 510 17
+ 1237 1
= 1238 588
imp 1239 80
all 1240
imp 1241 80
imp 94 1242
imp 798 1243
all 1244
= 681 98
imp 1246 80
all 1247
imp 1248 80
= 613 134
imp 1250 80
all 1251
imp 1252 80
imp 94 1253
imp 1249 1254
all 1255
all 1256
spec 143 98 536
spec 1257 98 1258
spec 1245 179 1259
spec 1236 5 1260
mp 1066 1261 1102
mp 286 1262 536
mp 1202 1230 1263
imp 537 177
= 526 113
imp 1266 80
imp 546 1267
imp 1268 80
imp 1269 80
all 1270
imp 1271 80
imp 542 1272
imp 1273 80
imp 1265 1274
imp 1275 80
all 1267
imp 1277 80
imp 1276 1278
= 237 309
imp 1280 80
imp 236 1281
imp 1282 80
imp 1283 80
all 1284
imp 1285 80
imp 282 1286
imp 1287 80
imp 395 1288
imp 1289 80
all 1281
imp 1291 80
imp 1290 1292
all 1293
spec 404 17 536
spec 1294 98 1295
spec 1279 5 1296
mp 495 1297 536
mp 1198 1264 1298
mp 960 1196 1299
mp 953 954 1300
intro 1301
mp 947 949 1302
intro 1303
intro 1304
intro 1305
intro 1306
gen 1307
gen 1308
gen 1309
gen 1310
gen 1311
mp 509 946 1312
intro 1313
imp 190 80
spec 305 1 536
spec 304 5 1316
mp 1315 1317 536
mp 172 536 1318
intro 1319
dne 1320
intro 1321
gen 1322
gen 1323
mp 476 1314 1324
intro 1325
+ 481 1
+ 134 98
= 1327 1328
imp 1329 80
all 1330
imp 1331 80
+ 309 5
+ 1333 1
+ 132 5
= 1334 1335
imp 1336 80
all 1337
imp 1338 80
= 496 132
imp 1340 80
all 1341
imp 1342 80
imp 1339 1343
+ 510 5
+ 1345 1
= 1346 18
imp 1347 80
all 1348
imp 1349 80
= 511 17
imp 1351 80
all 1352
imp 1353 80
imp 1350 1354
all 1355
spec 152 98 536
spec 1356 67 1357
spec 1344 17 1358
= 155 1328
imp 1360 80
all 1361
imp 1362 80
= 1327 154
imp 1364 80
all 1365
imp 1366 80
= 997 214
imp 1368 80
all 1369
imp 1370 80
= 330 5
imp 1372 80
all 1373
imp 1374 80
= 997 5
imp 1376 80
all 1377
imp 1378 80
imp 1375 1379
imp 1371 1380
+ 67 17
= 1010 17
imp 1383 80
all 1384
imp 1385 80
imp 94 1014
imp 1386 1387
all 1388
spec 111 448 536
spec 1389 6 1390
spec 1381 1382 1391
= 448 6
= 481 1
imp 1394 1379
spec 96 448 536
spec 1395 6 1396
= 1 154
refl 6
law 1399
subst 1398 6 448 536 1400
mp 1393 1397 1401
mp 1367 1392 1402
* 98 6
+ 1404 1
= 1405 1328
imp 1406 80
all 1407
imp 1408 80
= 155 1404
imp 1410 80
all 1411
imp 1412 80
* 113 154
= 330 1414
imp 1415 80
all 1416
imp 1417 80
+ 1414 1
= 1419 5
imp 1420 80
all 1421
imp 1422 80
imp 1423 1375
imp 1418 1424
= 308 17
imp 1426 80
all 1427
imp 1428 80
imp 94 978
imp 1429 1430
all 1431
* 17 179
spec 111 6 536
spec 1432 1433 1434
spec 1425 1382 1435
imp 483 177
= 346 98
imp 1438 80
imp 344 1439
imp 1440 80
imp 1441 80
all 1442
imp 1443 80
imp 480 1444
imp 1445 80
imp 1437 1446
imp 1447 80
imp 1448 964
imp 480 1449
= 237 113
imp 1451 80
imp 236 1452
imp 1453 80
imp 1454 80
all 1455
imp 1456 80
imp 282 1457
imp 1458 80
imp 395 1459
imp 1460 80
= 308 422
imp 1462 80
all 1463
imp 1464 80
imp 1461 1465
imp 282 1466
all 1467
spec 430 5 536
spec 1468 17 1469
spec 1450 1 1470
mp 257 1471 536
mp 461 1472 536
mp 1413 1436 1473
= 1433 1382
= 1404 1
imp 1476 1423
spec 96 1433 536
spec 1477 1382 1478
* 1 17
+ 1480 17
= 1 1328
+ 1 98
= 1328 1483
= 258 1110
spec 63 17 536
spec 1485 1 1486
refl 1382
law 1488
subst 1484 67 1480 1487 1489
subst 1482 1382 1481 1490 1489
* 17 202
* 98 1115
= 1493 1
+ 17 1480
= 99 1483
spec 15 17 536
spec 1496 1480 1497
* 17 51
+ 1499 67
+ 1123 134
= 1501 1
+ 17 67
+ 98 134
= 1504 99
refl 1503
law 1506
subst 1505 67 1480 1487 1507
+ 1 134
= 1501 1509
spec 53 17 536
refl 1500
law 1512
subst 1510 1499 17 1511 1513
subst 1502 1503 1495 1508 1514
= 1114 1124
* 113 8
+ 345 698
= 1517 1518
all 1519
spec 71 17 536
spec 1520 51 1521
spec 1516 1 1522
subst 1494 1500 1495 1515 1523
subst 1494 1495 1481 1498 1524
= 1404 258
refl 1433
law 1527
subst 1526 179 202 1182 1528
subst 1476 1492 1481 1525 1529
subst 1476 1481 1382 1491 1530
mp 1475 1479 1531
mp 1409 1474 1532
mp 1363 1403 1533
mp 1332 1359 1534
intro 1535
intro 1536
intro 1537
gen 1538
gen 1539
gen 1540
gen 1541
mp 472 1326 1542
intro 1543
all 372
imp 1545 80
= 432 369
imp 1547 80
all 1548
imp 1549 80
= 133 335
imp 1551 80
all 1552
imp 1553 80
+ 335 1
= 1555 5
imp 1556 80
all 1557
imp 1558 80
= 133 5
imp 1560 80
all 1561
imp 1562 80
imp 1559 1563
imp 1554 1564
= 1208 17
imp 1566 80
all 1567
imp 1568 80
imp 94 1212
imp 1569 1570
all 1571
spec 111 67 536
spec 1572 66 1573
spec 1565 98 1574
= 99 98
imp 1576 80
all 1577
imp 1578 80
= 133 345
imp 1580 80
all 1581
imp 1582 80
imp 94 1583
imp 1066 1584
imp 94 676
imp 794 1586
all 1587
= 511 98
imp 1589 80
all 1590
imp 1591 80
= 1238 134
imp 1593 80
all 1594
imp 1595 80
imp 94 1596
imp 1592 1597
all 1598
all 1599
spec 143 17 536
spec 1600 17 1601
spec 1588 1 1602
spec 1585 5 1603
spec 83 17 536
mp 1579 1604 1605
mp 190 1606 536
mp 1550 1575 1607
imp 350 80
all 1609
imp 1610 80
imp 480 1611
imp 1612 80
imp 1437 1613
imp 1614 80
all 348
imp 1616 80
imp 1615 1617
= 237 510
imp 1619 80
imp 236 1620
imp 1621 80
imp 1622 80
all 1623
imp 1624 80
imp 282 1625
imp 1626 80
imp 395 1627
imp 1628 80
all 1620
imp 1630 80
imp 1629 1631
all 1632
spec 404 98 536
spec 1633 17 1634
spec 1618 5 1635
mp 381 1636 536
mp 1546 1608 1637
intro 1638
mp 437 536 1639
= 308 113
imp 1641 80
all 1642
imp 1643 80
spec 167 98 536
= 308 134
imp 1646 80
all 1647
imp 1648 80
= 981 132
imp 1650 80
all 1651
imp 1652 80
imp 1563 989
imp 1653 1654
s 510
+ 1656 1
= 1657 17
imp 1658 80
all 1659
imp 1660 80
= 1657 5
imp 1662 80
all 1663
imp 1664 80
imp 94 1665
imp 1661 1666
all 1667
spec 111 214 536
spec 1668 67 1669
spec 1655 98 1670
* 98 154
+ 1672 1
= 1673 134
imp 1674 80
all 1675
imp 1676 80
= 308 1672
imp 1678 80
all 1679
imp 1680 80
* 113 214
= 981 1682
imp 1683 80
all 1684
imp 1685 80
+ 1682 1
= 1687 5
imp 1688 80
all 1689
imp 1690 80
imp 1691 989
imp 1686 1692
spec 1668 422 1669
spec 1693 67 1694
= 981 955
imp 1696 80
all 1697
imp 1698 80
imp 1615 1699
imp 480 1700
= 1657 422
imp 1702 80
all 1703
imp 1704 80
imp 1629 1705
imp 282 1706
all 1707
spec 430 98 536
spec 1708 17 1709
spec 1701 5 1710
mp 257 1711 536
mp 381 1712 536
mp 1681 1695 1713
= 1687 345
imp 1715 80
all 1716
imp 1717 80
imp 1375 1718
imp 1066 1719
spec 1588 6 1602
spec 1720 1 1721
mp 1579 1722 1605
mp 172 1723 1318
mp 1677 1714 1724
mp 1649 1671 1725
mp 436 1726 536
mp 1644 1645 1727
intro 1728
dne 1729
intro 1730
mp 438 1640 1731
intro 1732
intro 1733
intro 1734
gen 1735
gen 1736
gen 1737
gen 1738
mp 447 1544 1739
intro 1740
mp 396 536 536
intro 1742
intro 1743
mp 398 536 1744
intro 1745
dne 1746
mp 282 1747 536
+ 5 369
s 1749
+ 1750 1
= 1751 1672
imp 1752 80
all 1753
imp 1754 80
= 308 1750
imp 1756 80
all 1757
imp 1758 80
+ 17 335
s 1760
= 981 1761
imp 1762 80
all 1763
imp 1764 80
+ 1761 1
= 1766 5
imp 1767 80
all 1768
imp 1769 80
imp 1770 989
imp 1765 1771
+ 1 66
s 1773
spec 1668 1774 1669
spec 1772 422 1775
= 214 1774
= 307 1
imp 1778 989
spec 96 214 536
spec 1779 1774 1780
= 307 179
= 113 1
+ 369 5
= 1784 1
* 5 17
+ 1 1786
= 1 1749
= 1749 8
spec 1485 5 1486
refl 1773
law 1791
subst 1789 66 1786 1790 1792
subst 1788 1773 1787 1793 1792
+ 1786 1
* 17 98
+ 1796 1
+ 1 1796
= 1797 1798
spec 15 1786 536
spec 1799 1 1800
= 1784 13
refl 237
law 1803
subst 1802 66 1786 1790 1804
subst 1785 1795 1787 1801 1805
subst 1785 1787 1773 1794 1806
= 1 1784
subst 1808 237 98 536 1804
subst 1783 237 1773 1807 1809
refl 214
law 1811
subst 1782 98 1773 1810 1812
mp 1777 1781 1813
mp 1759 1776 1814
+ 98 369
+ 1816 1
= 1817 1672
imp 1818 80
all 1819
imp 1820 80
= 1751 1816
imp 1822 80
all 1823
imp 1824 80
+ 113 335
= 1766 1826
imp 1827 80
all 1828
imp 1829 80
+ 1826 1
= 1831 5
imp 1832 80
all 1833
imp 1834 80
imp 1835 1770
imp 1830 1836
+ 98 547
s 1838
+ 1839 1
= 1840 17
imp 1841 80
all 1842
imp 1843 80
= 1840 5
imp 1845 80
all 1846
imp 1847 80
imp 94 1848
imp 1844 1849
all 1850
+ 17 66
spec 111 1774 536
spec 1851 1852 1853
spec 1837 422 1854
= 370 369
imp 1856 80
all 1857
imp 1858 80
= 155 113
imp 1860 80
all 1861
imp 1862 80
+ 113 5
= 1766 1864
imp 1865 80
all 1866
imp 1867 80
imp 1559 1868
imp 1863 1869
s 448
+ 1871 1
= 1872 1333
imp 1873 80
all 1874
imp 1875 80
imp 94 1876
imp 334 1877
all 1878
spec 420 1 536
spec 419 17 1880
spec 1879 66 1881
spec 1870 66 1882
mp 236 1883 536
spec 83 66 536
mp 1859 1884 1885
mp 1825 1855 1886
= 1852 422
= 1816 1
imp 1889 1835
spec 96 1852 536
spec 1890 422 1891
+ 1786 17
= 1 1672
= 1672 1
* 17 1115
+ 51 17
* 98 1897
= 1898 1
+ 17 1786
spec 1496 1786 1497
+ 1499 66
+ 1123 369
= 1903 1
= 1816 99
refl 1852
law 1906
subst 1905 66 1786 1790 1907
+ 1 369
= 1903 1909
refl 1902
law 1911
subst 1910 1499 17 1511 1912
subst 1904 1852 1900 1908 1913
spec 1516 5 1522
subst 1899 1902 1900 1914 1915
subst 1899 1900 1893 1901 1916
= 1672 258
= 154 1
= 25 42
spec 15 5 536
spec 1920 51 1921
+ 17 51
= 1 1923
= 1923 1
+ 17 0
s 1926
= 1927 179
add0 5
law 1929
refl 1169
law 1931
subst 1928 1168 5 1930 1932
addS 5 0
law 1934
subst 1925 1169 6 1933 1935
refl 1163
law 1937
subst 1924 1163 6 1936 1938
subst 1919 1163 1115 1922 1939
refl 422
law 1941
subst 1918 6 1115 1940 1942
subst 1895 1896 1893 1917 1943
subst 1894 422 1893 1944 1942
subst 1889 1900 1893 1901 1908
subst 1889 1893 422 1945 1946
mp 1888 1892 1947
mp 1821 1887 1948
mp 1755 1815 1949
intro 1950
mp 238 536 536
intro 1952
intro 1953
mp 240 536 1954
intro 1955
dne 1956
mp 238 1951 1957
intro 1958
mp 236 536 536
intro 1960
intro 1961
mp 240 536 1962
intro 1963
dne 1964
mp 236 1959 1965
intro 1966
mp 241 1967 536
mp 1681 536 1968
intro 1969
gen 1970
mp 243 1748 1971
intro 1972
dne 1973
intro 1974
intro 1975
gen 1976
gen 1977
gen 1978
mp 431 1741 1979
intro 1980
+ 307 17
+ 1982 1
= 1983 121
imp 1984 80
all 1985
imp 1986 80
= 411 1982
imp 1988 80
all 1989
imp 1990 80
+ 309 98
s 1992
+ 1993 1
+ 310 98
= 1994 1995
imp 1996 80
all 1997
imp 1998 80
+ 1995 1
= 2000 5
imp 2001 80
all 2002
imp 2003 80
= 1994 5
imp 2005 80
all 2006
imp 2007 80
imp 2004 2008
imp 1999 2009
+ 510 113
s 2011
+ 2012 1
= 2013 17
imp 2014 80
all 2015
imp 2016 80
= 2013 5
imp 2018 80
all 2019
imp 2020 80
imp 94 2021
imp 2017 2022
all 2023
+ 214 5
s 121
spec 111 2026 536
spec 2024 2025 2027
spec 2010 25 2028
= 2026 2025
= 410 1
imp 2031 2008
spec 96 2026 536
spec 2032 2025 2033
= 1 1982
s 114
= 308 2036
spec 11 98 536
spec 2037 5 2038
refl 2025
law 2040
subst 2035 2025 2026 2039 2041
mp 2030 2034 2042
mp 1991 2029 2043
= 981 113
imp 2045 80
all 2046
imp 2047 80
= 2000 1864
imp 2049 80
all 2050
imp 2051 80
imp 107 2052
imp 2048 2053
= 1657 309
imp 2055 80
all 2056
imp 2057 80
+ 1656 17
+ 2059 1
= 2060 1333
imp 2061 80
all 2062
imp 2063 80
imp 94 2064
imp 2058 2065
all 2066
s 566
+ 2068 1
= 2069 98
imp 2070 80
all 2071
imp 2072 80
+ 2068 17
+ 2074 1
= 2075 121
imp 2076 80
all 2077
imp 2078 80
imp 94 2079
imp 2073 2080
all 2081
all 2082
spec 130 214 536
spec 2083 17 2084
spec 2067 5 2085
spec 2054 1 2086
mp 409 2087 536
mp 94 2088 536
mp 1987 2044 2089
intro 2090
intro 2091
gen 2092
gen 2093
gen 2094
gen 2095
mp 421 1981 2096
intro 2097
imp 270 80
all 2099
= 1 113
imp 276 2101
= 287 309
imp 2103 80
all 2104
imp 2105 80
imp 2106 80
imp 286 2107
imp 2108 80
imp 282 2109
imp 2110 80
imp 2102 2111
imp 2112 80
imp 2113 80
all 2114
imp 2115 80
spec 302 17 536
spec 2116 5 2117
spec 372 1 536
imp 483 251
= 1555 309
imp 2121 80
imp 344 2122
imp 2123 80
imp 2124 80
all 2125
imp 2126 80
imp 480 2127
imp 2128 80
imp 2120 2129
imp 2130 80
imp 483 2101
+ 698 5
= 2133 309
imp 2134 80
all 2135
imp 2136 80
imp 2137 80
imp 368 2138
imp 2139 80
imp 480 2140
imp 2141 80
imp 2132 2142
imp 2143 80
imp 2144 371
imp 2131 2145
= 672 510
imp 2147 80
imp 546 2148
imp 2149 80
imp 2150 80
all 2151
imp 2152 80
imp 542 2153
imp 2154 80
imp 714 2155
imp 2156 80
= 1 309
imp 537 2158
+ 1149 5
= 2160 510
imp 2161 80
all 2162
imp 2163 80
imp 2164 80
imp 344 2165
imp 2166 80
imp 542 2167
imp 2168 80
imp 2159 2169
imp 2170 80
imp 2171 347
imp 2157 2172
all 2173
= 370 566
imp 2175 80
imp 368 2176
imp 2177 80
imp 2178 80
all 2179
imp 2180 80
imp 257 2181
imp 2182 80
imp 364 2183
imp 2184 80
= 1 510
imp 251 2186
= 259 566
imp 2188 80
all 2189
imp 2190 80
imp 2191 80
imp 236 2192
imp 2193 80
imp 257 2194
imp 2195 80
imp 2187 2196
imp 2197 80
imp 2198 1619
imp 2185 2199
all 2200
all 2201
spec 393 98 536
spec 2202 17 2203
spec 2174 5 2204
spec 2146 1 2205
mp 381 2206 536
mp 270 2207 536
mp 238 2119 2208
intro 2209
mp 1546 536 2210
intro 2211
gen 2212
mp 2100 2118 2213
intro 2214
dne 2215
intro 2216
gen 2217
gen 2218
gen 2219
mp 405 2098 2220
intro 2221
imp 251 80
imp 2144 374
imp 2131 2224
imp 480 2225
imp 2171 350
imp 2157 2227
imp 542 2228
all 2229
imp 2198 1622
imp 2185 2231
imp 257 2232
all 2233
all 2234
spec 387 98 536
spec 2235 17 2236
spec 2230 5 2237
spec 2226 1 2238
= 0 17
imp 2240 80
= 2 98
imp 2242 80
all 2243
imp 2244 80
= 0 1
imp 2246 80
imp 2247 206
imp 88 2248
spec 196 0 536
spec 2249 17 2250
spec 88 17 536
mp 2245 2251 2252
refl 0
law 2254
subst 177 0 17 536 2255
mp 251 536 2256
intro 2257
mp 2241 2253 2258
mp 257 2239 2259
mp 381 2260 536
mp 270 2261 536
mp 240 2262 1954
intro 2263
dne 2264
mp 238 536 2265
intro 2266
mp 253 536 536
intro 2268
intro 2269
mp 269 536 2270
intro 2271
dne 2272
mp 251 2273 536
spec 3 1 536
= 369 1
* 0 5
spec 49 5 536
= 369 1480
refl 66
law 2280
subst 2279 17 0 536 2281
subst 2276 2277 0 2278 2282
subst 1802 66 0 2283 1804
subst 1785 2 1 2275 2284
subst 1785 1 98 2274 2285
mp 238 536 2286
intro 2287
mp 2223 2267 2288
intro 2289
dne 2290
intro 2291
intro 2292
gen 2293
gen 2294
gen 2295
gen 2296
mp 394 2222 2297
intro 2298
mp 378 536 536
intro 2300
intro 2301
mp 380 536 2302
intro 2303
dne 2304
mp 257 2305 536
= 1784 113
imp 2307 80
imp 1863 2308
imp 2309 80
+ 698 17
= 2311 309
imp 2312 80
all 2313
imp 2314 80
imp 2315 80
imp 1863 2316
imp 2317 80
imp 334 2313
imp 2319 80
= 98 1
= 5 17
imp 2322 80
imp 2321 2323
= 155 309
imp 2325 80
all 2326
imp 2327 80
+ 335 5
= 2329 309
imp 2330 80
imp 2328 2331
imp 2332 80
= 330 510
imp 2334 80
all 2335
imp 2336 80
+ 547 17
= 2338 510
imp 2339 80
imp 2337 2340
imp 2341 80
imp 546 528
imp 2343 80
= 113 5
imp 2345 353
imp 2346 80
imp 2344 2347
imp 2342 2348
= 308 566
imp 2350 80
all 2351
imp 2352 80
+ 571 98
= 2354 566
imp 2355 80
imp 2353 2356
imp 2357 80
imp 570 591
imp 2359 80
= 309 5
imp 2321 80
imp 2361 2362
imp 2363 80
imp 2360 2364
imp 2358 2365
all 2366
= 330 607
imp 2368 80
all 2369
imp 2370 80
* 566 510
+ 2372 17
= 2373 607
imp 2374 80
imp 2371 2375
imp 2376 80
imp 611 628
imp 2378 80
= 510 5
imp 2380 353
imp 2381 80
imp 2379 2382
imp 2377 2383
all 2384
all 2385
= 330 639
imp 2387 80
all 2388
imp 2389 80
* 607 98
+ 2391 17
= 2392 639
imp 2393 80
imp 2390 2394
imp 2395 80
+ 896 1
= 2397 639
imp 2398 80
imp 884 2399
imp 2400 80
imp 2401 355
imp 2396 2402
all 2403
all 2404
all 2405
= 336 909
imp 2407 80
imp 334 2408
imp 2409 80
= 346 909
imp 2411 80
imp 344 2412
imp 2413 80
imp 2414 355
imp 2410 2415
all 2416
all 2417
all 2418
all 2419
spec 362 309 536
spec 2420 113 2421
spec 2406 98 2422
spec 2386 5 2423
spec 2367 1 2424
spec 2349 17 2425
mp 2333 2426 536
mp 2320 2427 536
mp 2322 536 536
intro 2429
intro 2430
mp 2324 2428 2431
intro 2432
dne 2433
subst 552 5 17 2434 536
intro 2435
mp 334 536 536
mp 2312 2437 536
intro 2438
mp 2320 2436 2439
mp 340 536 2440
intro 2441
gen 2442
mp 2314 536 2443
intro 2444
dne 2445
intro 2446
mp 2315 536 536
intro 2448
intro 2449
mp 2317 536 2450
intro 2451
dne 2452
mp 2315 2447 2453
intro 2454
mp 1863 536 536
intro 2456
intro 2457
mp 2317 536 2458
intro 2459
dne 2460
mp 1863 2455 2461
intro 2462
= 5 113
imp 483 2464
imp 480 2318
imp 2466 80
imp 2465 2467
mp 2466 536 536
intro 2469
intro 2470
mp 2468 536 2471
intro 2472
dne 2473
mp 480 2474 536
mp 2318 2463 2475
intro 2476
mp 371 536 536
intro 2478
intro 2479
mp 373 536 2480
intro 2481
dne 2482
mp 371 2477 2483
intro 2484
mp 368 536 536
intro 2486
intro 2487
mp 373 536 2488
intro 2489
dne 2490
mp 368 2485 2491
intro 2492
mp 374 2493 536
mp 2310 536 2494
intro 2495
gen 2496
mp 376 2306 2497
intro 2498
dne 2499
intro 2500
intro 2501
intro 2502
gen 2503
gen 2504
gen 2505
gen 2506
mp 388 2299 2507
intro 2508
= 309 179
imp 2510 80
all 2511
spec 207 113 536
= 202 214
imp 2514 80
all 2515
imp 2516 80
= 202 307
imp 2518 80
all 2519
imp 2520 80
imp 978 206
imp 2521 2522
imp 94 206
imp 282 2524
all 2525
spec 111 51 536
spec 2526 154 2527
spec 2523 113 2528
imp 88 212
spec 161 0 536
spec 2530 17 2531
mp 2245 2532 2252
mp 2517 2529 2533
intro 2437
intro 2535
mp 339 536 2536
intro 2537
dne 2538
mp 334 2534 2539
mp 542 2513 2540
= 113 17
imp 351 80
imp 2542 2543
imp 2544 80
= 308 6
imp 2546 80
all 2547
imp 2548 80
* 179 113
+ 2550 98
= 2551 510
imp 2552 80
imp 2549 2553
imp 2554 80
* 179 17
+ 2556 5
= 2557 510
imp 2558 80
imp 159 2559
imp 2560 80
= 99 309
imp 2562 80
all 2563
imp 2564 80
= 496 98
imp 2566 80
all 2567
imp 2568 80
= 511 5
imp 2570 80
all 2571
imp 2572 80
= 8 510
imp 2574 80
all 2575
imp 2576 80
= 309 1
imp 2577 2578
imp 2573 2579
spec 200 113 536
spec 2580 17 2581
= 330 154
imp 2583 80
all 2584
imp 2585 80
* 6 98
+ 2587 17
= 2588 566
+ 55 113
= 2590 566
imp 2591 525
imp 2589 2592
imp 2586 2593
= 308 214
imp 2595 80
all 2596
imp 2597 80
* 154 5
+ 2599 98
= 2600 607
* 154 1
+ 2602 309
= 2603 607
imp 2604 190
imp 2601 2605
imp 2598 2606
all 2607
= 981 307
imp 2609 80
all 2610
imp 2611 80
* 214 5
+ 2613 113
= 2614 639
+ 219 17
= 2616 639
imp 2617 190
imp 2615 2618
imp 2612 2619
all 2620
all 2621
= 316 909
= 319 909
imp 2624 190
imp 2623 2625
imp 314 2626
all 2627
all 2628
all 2629
v n11
= 316 2631
= 319 2631
imp 2633 190
imp 2632 2634
imp 314 2635
all 2636
all 2637
all 2638
all 2639
spec 328 510 536
spec 2640 1 2641
spec 2630 5 2642
spec 2622 98 2643
spec 2608 17 2644
spec 2594 113 2645
mp 159 2646 536
mp 2558 2647 536
mp 2552 2648 536
mp 2569 2582 2649
= 981 154
imp 2651 80
all 2652
imp 2653 80
* 6 309
+ 2655 113
= 2656 566
+ 55 17
= 2658 566
imp 2659 2577
imp 2657 2660
imp 2654 2661
= 1657 214
imp 2663 80
all 2664
imp 2665 80
+ 2599 309
= 2667 607
+ 2602 98
= 2669 607
imp 2670 190
imp 2668 2671
imp 2666 2672
all 2673
= 2069 307
imp 2675 80
all 2676
imp 2677 80
+ 2613 510
= 2679 639
imp 2680 2618
imp 2678 2681
all 2682
all 2683
spec 2630 98 2642
spec 2684 5 2685
spec 2674 113 2686
spec 2662 17 2687
mp 2549 2688 536
mp 2552 2689 536
mp 2558 2690 536
mp 2565 2650 2691
mp 2542 536 2692
+ 2550 5
= 2551 2694
= 1119 42
imp 2696 2542
+ 1 309
= 2698 13
imp 2699 2361
all 2700
spec 46 98 536
spec 2701 5 2702
spec 2697 2550 2703
= 2656 1
= 566 1
= 2588 2658
refl 113
law 2708
subst 2158 113 17 2692 2709
refl 2557
law 2711
subst 2707 17 113 2710 2712
= 1 2588
subst 2714 2557 510 536 2712
subst 2706 2557 2694 2713 2715
subst 2705 510 2694 2716 536
mp 2695 2704 2717
mp 351 2693 2718
intro 2719
intro 2720
mp 2558 536 536
intro 2722
intro 2723
mp 2560 536 2724
intro 2725
dne 2726
mp 2558 2721 2727
intro 2728
mp 159 536 536
intro 2730
intro 2731
mp 2560 536 2732
intro 2733
dne 2734
mp 159 2729 2735
intro 2736
+ 1110 17
= 2738 566
imp 2739 80
imp 1375 2740
imp 2741 80
subst 2742 309 179 536 536
mp 2561 2737 2743
intro 2744
mp 2552 536 536
intro 2746
intro 2747
mp 2554 536 2748
intro 2749
dne 2750
mp 2552 2745 2751
intro 2752
mp 2549 536 536
intro 2754
intro 2755
mp 2554 536 2756
intro 2757
dne 2758
mp 2549 2753 2759
intro 2760
* 1 309
+ 2762 113
= 2763 566
imp 2764 80
imp 989 2765
imp 2766 80
subst 2767 309 179 536 536
mp 2555 2761 2768
mp 2545 536 2769
intro 2770
gen 2771
mp 2512 2541 2772
intro 2773
dne 2774
intro 2775
intro 2776
gen 2777
gen 2778
gen 2779
gen 2780
gen 2781
gen 2782
mp 363 2509 2783
intro 2784
* 310 17
+ 2786 113
s 2787
+ 2788 1
= 2789 2787
imp 2790 80
all 2791
imp 2792 80
spec 167 316 536
* 310 5
+ 2795 98
+ 2796 1
= 2797 2787
imp 2798 80
all 2799
imp 2800 80
= 2789 2796
imp 2802 80
all 2803
imp 2804 80
* 1656 98
+ 2806 309
s 2807
+ 2808 1
* 1656 17
+ 2810 113
= 2809 2811
imp 2812 80
all 2813
imp 2814 80
+ 2811 1
= 2816 5
imp 2817 80
all 2818
imp 2819 80
= 2809 5
imp 2821 80
all 2822
imp 2823 80
imp 2820 2824
imp 2815 2825
* 2068 113
+ 2827 510
s 2828
+ 2829 1
= 2830 17
imp 2831 80
all 2832
imp 2833 80
= 2830 5
imp 2835 80
all 2836
imp 2837 80
imp 94 2838
imp 2834 2839
all 2840
s 316
spec 111 2842 536
spec 2841 319 2843
spec 2826 316 2844
+ 2786 310
+ 2846 1
= 2847 2796
imp 2848 80
all 2849
imp 2850 80
= 2789 2846
imp 2852 80
all 2853
imp 2854 80
+ 2806 1656
= 2809 2856
imp 2857 80
all 2858
imp 2859 80
+ 2856 1
= 2861 5
imp 2862 80
all 2863
imp 2864 80
imp 2865 2824
imp 2860 2866
+ 315 307
spec 2841 2868 2843
spec 2867 319 2869
+ 2786 307
+ 2871 1
= 2872 2846
imp 2873 80
all 2874
imp 2875 80
= 2789 2871
imp 2877 80
all 2878
imp 2879 80
+ 2806 310
= 2809 2881
imp 2882 80
all 2883
imp 2884 80
+ 2881 1
= 2886 5
imp 2887 80
all 2888
imp 2889 80
imp 2890 2824
imp 2885 2891
+ 315 214
spec 2841 2893 2843
spec 2892 2868 2894
= 2842 2893
= 2788 1
imp 2897 2824
spec 96 2842 536
spec 2898 2893 2899
= 1 2871
addS 315 98
law 2902
refl 2893
law 2904
subst 2901 2893 2842 2903 2905
mp 2896 2900 2906
mp 2880 2895 2907
+ 2786 1
= 2909 2786
imp 2910 80
all 2911
imp 2912 80
+ 2806 1
= 2914 2806
imp 2915 80
all 2916
imp 2917 80
+ 2806 5
= 2886 2919
imp 2920 80
all 2921
imp 2922 80
imp 989 2923
imp 2918 2924
+ 2827 1
= 2926 2827
imp 2927 80
all 2928
imp 2929 80
+ 2827 17
+ 2931 1
+ 2827 5
= 2932 2933
imp 2934 80
all 2935
imp 2936 80
imp 94 2937
imp 2930 2938
all 2939
s 607
* 2941 309
+ 2942 1
= 2943 98
imp 2944 80
all 2945
imp 2946 80
+ 2942 17
+ 2948 1
= 2949 121
imp 2950 80
all 2951
imp 2952 80
imp 94 2953
imp 2947 2954
all 2955
all 2956
spec 130 315 536
spec 2957 315 2958
spec 2940 214 2959
spec 2925 307 2960
spec 83 315 536
mp 2913 2961 2962
mp 314 2963 536
mp 2876 2908 2964
mp 2855 2870 2965
+ 2795 1
= 2967 2796
imp 2968 80
all 2969
imp 2970 80
= 2847 2795
imp 2972 80
all 2973
imp 2974 80
= 2861 2810
imp 2976 80
all 2977
imp 2978 80
+ 2810 1
= 2980 5
imp 2981 80
all 2982
imp 2983 80
imp 2984 2865
imp 2979 2985
+ 2827 2068
+ 2987 1
= 2988 17
imp 2989 80
all 2990
imp 2991 80
= 2988 5
imp 2993 80
all 2994
imp 2995 80
imp 94 2996
imp 2992 2997
all 2998
spec 111 2868 536
spec 2999 318 3000
spec 2986 319 3001
* 310 154
+ 3003 1
= 3004 2795
imp 3005 80
all 3006
imp 3007 80
= 2847 3003
imp 3009 80
all 3010
imp 3011 80
* 1656 214
= 2861 3013
imp 3014 80
all 3015
imp 3016 80
+ 3013 1
= 3018 5
imp 3019 80
all 3020
imp 3021 80
imp 3022 2865
imp 3017 3023
* 307 6
spec 2999 3025 3000
spec 3024 318 3026
= 2868 3025
= 2846 1
imp 3029 2865
spec 96 2868 536
spec 3030 3025 3031
= 1 3003
mulS 307 5
law 3034
refl 3025
law 3036
subst 3033 3025 2868 3035 3037
mp 3028 3032 3038
mp 3012 3027 3039
= 981 310
imp 3041 80
all 3042
imp 3043 80
= 1657 1656
imp 3045 80
all 3046
imp 3047 80
* 1656 5
= 3018 3049
imp 3050 80
all 3051
imp 3052 80
imp 1375 3053
imp 3048 3054
= 2069 2068
imp 3056 80
all 3057
imp 3058 80
* 2068 17
+ 3060 1
* 2068 5
= 3061 3062
imp 3063 80
all 3064
imp 3065 80
imp 94 3066
imp 3059 3067
all 3068
+ 2941 1
= 3070 98
imp 3071 80
all 3072
imp 3073 80
* 2941 17
+ 3075 1
= 3076 134
imp 3077 80
all 3078
imp 3079 80
imp 94 3080
imp 3074 3081
all 3082
all 3083
spec 143 307 536
spec 3084 307 3085
spec 3069 6 3086
spec 3055 1 3087
spec 83 307 536
mp 3044 3088 3089
mp 172 3090 536
mp 3008 3040 3091
mp 2975 3002 3092
= 319 319
spec 2969 17 536
refl 319
law 3096
mp 3094 3095 3097
intro 3098
mp 2971 3093 3099
mp 2851 2966 3100
mp 2805 2845 3101
= 319 316
= 2796 1
imp 3104 2820
spec 96 319 536
spec 3105 316 3106
= 1 2787
refl 316
law 3109
subst 3108 316 309 536 3110
subst 3104 309 316 3111 536
mp 3103 3107 3112
mp 2801 3102 3113
mp 2793 2794 3114
intro 3115
mp 172 3116 1318
intro 3117
dne 3118
intro 3119
intro 3120
intro 3121
gen 3122
gen 3123
gen 3124
gen 3125
gen 3126
gen 3127
mp 329 2785 3128
intro 3129
= 1 5
imp 3131 80
spec 196 1 536
spec 195 5 3133
imp 107 80
= 8 98
imp 3136 80
all 3137
imp 3138 80
imp 3135 3139
spec 192 5 536
spec 3140 1 3141
mp 186 3142 536
mp 190 3134 3143
imp 352 107
spec 96 5 536
spec 3145 1 3146
refl 1
law 3148
subst 3131 1 5 536 3149
mp 90 3147 3150
mp 94 536 3151
intro 3152
mp 3132 3144 3153
intro 3154
gen 3155
gen 3156
mp 306 3130 3157
intro 3158
imp 1457 80
all 3160
imp 3161 80
imp 206 3162
spec 249 5 536
spec 3163 1 3164
spec 2249 1 2250
spec 88 1 536
mp 88 3166 3167
subst 177 0 1 536 2255
mp 177 536 3169
intro 3170
mp 2247 3168 3171
mp 206 3165 3172
imp 2100 80
imp 2144 80
all 3175
imp 3176 80
spec 3175 1 536
imp 374 2144
imp 350 2171
all 3180
imp 1622 2198
all 3182
all 3183
spec 274 98 536
spec 3184 17 3185
spec 3181 5 3186
spec 3179 1 3187
mp 241 3188 536
mp 270 3178 3189
intro 3190
mp 3177 536 3191
intro 3192
gen 3193
mp 243 536 3194
intro 3195
dne 3196
mp 3174 536 3197
intro 3198
gen 3199
mp 246 3173 3200
intro 3201
dne 3202
mp 301 536 3203
intro 3204
= 5 5
imp 177 3206
+ 56 17
= 3208 17
imp 3209 80
all 3210
imp 3211 80
imp 3212 80
imp 172 3213
imp 3214 80
imp 206 3215
imp 3216 80
imp 3207 3217
imp 3218 80
spec 299 5 536
refl 5
law 3221
intro 3222
mp 3207 536 3223
imp 206 2247
spec 175 0 536
spec 3225 1 3226
mp 206 3227 536
subst 3131 1 0 536 3149
mp 2246 3228 3229
intro 3230
dne 3231
intro 3232
mp 3216 3224 3233
intro 3234
mp 3219 3220 3235
intro 3236
mp 301 536 3237
intro 3238
mp 178 3205 3239
intro 3240
dne 3241
gen 3242
gen 3243
mp 303 3159 3244
intro 3245
spec 3225 17 3226
= 202 154
imp 3248 80
all 3249
imp 3250 80
imp 172 206
imp 3251 3252
spec 2526 179 2527
spec 3253 17 3254
spec 2530 1 2531
mp 88 3256 3167
mp 212 3255 3257
mp 236 3258 1965
mp 257 3247 3259
refl 17
law 3261
subst 252 17 0 536 3262
mp 2240 3260 3263
intro 3264
dne 3265
intro 3266
mp 253 536 3267
mp 236 536 1965
spec 261 5 536
mp 238 3270 1957
intro 3271
mp 263 3269 3272
intro 3273
intro 3274
mp 267 3268 3275
intro 3276
intro 3277
gen 3278
gen 3279
gen 3280
gen 3281
mp 275 3246 3282
intro 3283
spec 207 1 536
mp 206 3285 536
imp 368 434
imp 3287 80
imp 3288 80
all 3289
imp 3290 80
imp 3291 80
all 3292
imp 3293 80
imp 1286 80
all 3295
imp 3296 80
subst 277 5 179 536 3222
= 7 154
imp 3299 80
all 3300
imp 3301 80
+ 2602 5
= 3303 113
imp 3304 80
all 3305
imp 3306 80
imp 3307 80
imp 3302 3308
imp 3309 80
imp 3310 80
all 3311
spec 231 1 536
spec 230 17 3313
= 7 307
imp 3315 80
all 3316
imp 3317 80
+ 2613 1
= 3319 309
imp 3320 80
imp 3318 3321
imp 3322 80
imp 3323 80
all 3324
imp 3325 80
imp 3326 80
all 3327
imp 3328 80
= 7 310
imp 3330 80
all 3331
imp 3332 80
+ 315 1
= 3334 510
imp 3335 80
imp 3333 3336
imp 3337 80
imp 3338 80
all 3339
imp 3340 80
imp 3341 80
all 3342
imp 3343 80
spec 3342 1 536
= 155 214
imp 3346 80
all 3347
imp 3348 80
imp 3349 3305
imp 3350 80
spec 3324 5 536
mp 3349 536 536
mp 3304 3353 536
intro 3354
mp 3351 3352 3355
intro 3356
mp 3326 3345 3357
intro 3358
mp 3344 536 3359
intro 3360
gen 3361
mp 3306 536 3362
intro 3363
dne 3364
intro 3365
mp 3307 536 536
intro 3367
intro 3368
mp 3309 536 3369
intro 3370
dne 3371
mp 3307 3366 3372
intro 3373
mp 3302 536 536
intro 3375
intro 3376
mp 3309 536 3377
intro 3378
dne 3379
mp 3302 3374 3380
intro 3381
mp 3310 3382 536
mp 3329 536 3383
intro 3384
gen 3385
mp 3312 3314 3386
intro 3387
dne 3388
subst 3297 179 5 3298 3389
mp 3294 536 3390
intro 3391
gen 3392
mp 182 3286 3393
intro 3394
dne 3395
intro 3396
gen 3397
gen 3398
mp 250 3284 3399
intro 3400
= 220 154
imp 3402 80
all 3403
imp 3404 80
imp 3405 80
imp 218 3406
imp 3407 80
imp 3408 80
all 3409
imp 3410 80
imp 230 3411
all 3412
= 3303 0
imp 3414 80
all 3415
imp 3416 80
imp 3417 80
imp 3302 3418
imp 3419 80
imp 3420 80
all 3421
imp 3422 80
ind 230
+ 55 0
= 3425 0
imp 3426 80
all 3427
imp 3428 80
imp 3429 80
imp 212 3430
imp 3431 80
spec 3421 0 536
spec 212 1 536
mp 212 536 3434
* 179 0
+ 3436 0
= 3437 0
spec 3427 0 536
* 6 0
+ 3440 0
= 3441 1
mul0 179
law 3443
add0 3436
law 3445
subst 3442 3436 0 3444 3446
mp 3438 3439 3447
intro 3448
mp 3429 3435 3449
intro 3450
mp 3432 3433 3451
intro 3452
mp 3423 3424 3453
+ 318 5
= 3455 214
imp 3456 80
all 3457
imp 3458 80
imp 3459 80
imp 3318 3460
imp 3461 80
imp 3462 80
all 3463
imp 3464 80
mp 224 536 536
intro 3466
intro 3467
mp 226 536 3468
intro 3469
dne 3470
* 310 1
+ 3472 5
= 3473 307
imp 3474 80
all 3475
imp 3476 80
imp 3477 80
imp 3333 3478
imp 3479 80
imp 3480 80
all 3481
imp 3482 80
= 6 214
imp 3484 80
s 154
+ 3486 1
= 3487 307
imp 3488 80
all 3489
imp 3490 80
+ 318 154
= 3492 214
imp 3493 80
all 3494
imp 3495 80
imp 3496 80
imp 3491 3497
imp 3498 80
spec 3481 6 536
= 155 307
imp 3501 80
all 3502
imp 3503 80
imp 1919 80
s 214
+ 3506 1
= 3507 5
imp 3508 80
all 3509
imp 3510 80
imp 3505 3511
imp 1375 3512
spec 196 6 536
spec 3513 214 3514
mp 3504 3515 536
mp 3485 3516 536
mp 3491 536 3517
+ 219 6
= 3519 154
spec 3494 1 536
+ 315 154
= 3522 1
s 220
+ 315 17
s 3525
= 3526 179
refl 3524
law 3528
subst 3527 220 17 536 3529
addS 219 5
law 3531
subst 3523 3524 154 3530 3532
mp 3520 3521 3533
intro 3534
mp 3496 3518 3535
intro 3536
mp 3499 3500 3537
intro 3538
mp 3483 536 3539
intro 3540
+ 318 0
= 3542 214
imp 3543 80
all 3544
imp 3545 80
imp 3546 80
imp 2521 3547
imp 3548 80
spec 3481 0 536
spec 212 98 536
mp 2521 536 3551
* 214 179
+ 3553 0
= 3554 154
spec 3544 179 536
+ 3025 0
= 3557 1
+ 219 214
= 2868 1
+ 61 1
+ 61 154
= 3561 3562
= 1 307
subst 1398 6 214 536 1400
subst 3564 214 6 3565 1812
+ 55 6
refl 3567
law 3568
subst 3563 6 214 3566 3569
subst 3560 3519 154 3533 3570
mulS 214 1
law 3572
add0 3553
law 3574
subst 3558 3553 3559 3573 3575
subst 3558 3559 154 3571 3576
mp 3555 3556 3577
intro 3578
mp 3546 3552 3579
intro 3580
mp 3549 3550 3581
intro 3582
mp 3483 536 3583
intro 3584
mp 3485 3541 3585
intro 3586
dne 3587
mp 3483 536 3588
intro 3589
gen 3590
mp 223 3471 3591
intro 3592
dne 3593
intro 3594
mp 218 536 536
intro 3596
intro 3597
mp 226 536 3598
intro 3599
dne 3600
mp 218 3595 3601
mp 3465 536 3602
intro 3603
gen 3604
mp 229 536 3605
intro 3606
dne 3607
intro 3608
gen 3609
mp 3413 3454 3610
gen 3611
mp 232 3401 3612
intro 3613
gen 3257
mp 213 3614 3615
intro 3616
spec 184 1 536
mp 178 3618 3231
intro 3619
gen 3620
mp 208 3617 3621
intro 3622
= 155 17
imp 3624 80
all 3625
imp 3626 80
spec 167 5 536
= 330 17
imp 3629 80
all 3630
imp 3631 80
imp 94 1375
imp 3632 3633
spec 1432 1 1434
spec 3634 5 3635
imp 353 1375
imp 107 3637
spec 196 5 536
spec 3638 1 3639
mp 94 3640 536
mp 173 3641 536
mp 172 3636 3642
mp 190 3643 536
mp 3627 3628 3644
intro 3645
dne 3646
intro 3647
intro 3648
gen 3649
gen 3650
mp 201 3623 3651
intro 3652
mp 178 3618 536
spec 407 1 536
+ 307 5
= 3656 1
= 1 119
refl 121
law 3659
subst 3658 121 17 536 3660
subst 252 17 121 3661 3262
= 3656 114
+ 51 1483
+ 98 179
+ 113 6
= 1 3666
= 3666 1
+ 98 202
+ 113 1115
= 3670 1
+ 51 99
+ 51 1864
= 3673 202
spec 1120 1 1121
refl 3672
law 3676
subst 3674 99 1483 3675 3677
+ 113 202
+ 51 114
= 3679 3680
+ 309 8
+ 5 496
= 3682 3683
all 3684
spec 34 98 536
spec 3685 51 3686
spec 3681 1 3687
subst 3671 3672 3664 3678 3688
= 3666 114
refl 3665
law 3691
subst 3690 179 202 1182 3692
subst 3668 3669 3664 3689 3693
subst 3667 3665 3664 3694 3692
+ 51 98
+ 3696 1
+ 51 113
+ 3698 5
= 3699 1
+ 3698 1
= 3701 3680
+ 1115 1
+ 51 8
= 3703 3704
all 3705
spec 23 51 536
spec 3706 98 3707
spec 3702 1 3708
subst 3700 3672 3664 3678 3709
= 3656 13
+ 98 51
spec 1120 51 1121
+ 113 51
= 1 3714
= 3714 1
+ 98 0
s 3717
+ 113 0
s 3719
= 3720 179
add0 98
law 3722
refl 3718
law 3724
subst 3721 3717 98 3723 3725
addS 98 0
law 3727
subst 3716 3718 214 3726 3728
refl 3712
law 3730
subst 3715 3712 214 3729 3731
subst 1778 3712 3696 3713 3732
refl 330
law 3734
subst 3711 214 3696 3733 3735
subst 3657 3697 3664 3710 3736
subst 3657 3664 3665 3695 3737
subst 3663 179 5 3298 3738
subst 3657 121 17 3662 3739
mp 3629 3655 3740
intro 3741
mp 409 536 3742
intro 3743
gen 3744
mp 182 3654 3745
intro 3746
dne 3747
mp 3632 536 3748
intro 3749
= 98 99
= 1 3717
add0 17
law 3753
refl 1926
law 3755
subst 3752 1926 17 3754 3756
subst 3751 0 1 3229 3757
subst 2321 25 5 536 3758
mp 37 536 3759
intro 3760
dne 3761
mp 3632 536 3762
intro 3763
mp 178 3750 3764
intro 3765
dne 3766
mp 3632 536 3767
intro 3768
gen 3769
mp 93 536 3770
intro 3771
dne 3772
intro 3773
intro 3774
gen 3775
gen 3776
mp 197 3653 3777
intro 3778
= 8 154
imp 3780 80
all 3781
imp 3782 80
imp 473 3783
all 3784
imp 192 3785
all 3786
imp 88 80
= 8 0
imp 3789 80
all 3790
imp 3791 80
imp 3788 3792
all 3793
ind 192
mp 88 536 3167
intro 3796
dne 3797
intro 3798
gen 3799
mp 3794 3795 3800
= 25 214
imp 3802 80
all 3803
imp 3804 80
= 8 307
imp 3806 80
all 3807
imp 3808 80
spec 161 1 536
spec 160 17 3810
= 114 5
imp 3812 80
all 3813
imp 3814 80
imp 3815 80
imp 3816 525
spec 3817 1 536
imp 3815 2549
spec 161 17 536
spec 3819 1 3820
mp 107 3821 536
subst 978 179 5 3298 3822
mp 3632 536 3823
intro 3824
mp 3135 3818 3825
mp 3139 3811 3826
subst 3809 179 5 3298 3827
mp 3805 536 3828
intro 3829
gen 3830
mp 182 3654 3831
intro 3832
dne 3833
mp 3783 536 3834
intro 3835
= 8 214
imp 3837 80
all 3838
imp 3839 80
spec 88 6 536
subst 3840 0 1 3229 3841
mp 3783 536 3842
intro 3843
mp 178 3836 3844
intro 3845
dne 3846
intro 3847
gen 3848
intro 3849
gen 3850
mp 3787 3801 3851
mp 193 3779 3852
intro 3853
= 179 0
imp 3855 80
= 6 179
imp 3857 80
all 3858
imp 3859 80
imp 3856 3860
imp 184 3861
all 3862
= 0 0
imp 3864 80
= 0 179
imp 3866 80
all 3867
imp 3868 80
imp 3865 3869
ind 184
mp 3864 536 2255
intro 3872
dne 3873
intro 3874
mp 3870 3871 3875
= 179 179
spec 3858 1 536
refl 179
law 3879
mp 3877 3878 3880
intro 3881
intro 3882
intro 3883
gen 3884
mp 3863 3876 3885
mp 185 3854 3886
intro 3887
mp 172 3636 536
spec 96 1 536
spec 95 5 3890
subst 277 5 1 536 3222
mp 3131 3891 3892
mp 190 3889 3893
mp 3627 3628 3894
intro 3895
intro 3896
gen 3897
gen 3898
mp 176 3888 3899
intro 3900
nz 1
law 3902
+ 5 179
= 3904 1168
+ 1 6
= 3906 1166
= 6 0
imp 3907 3908
+ 1 154
= 3910 13
= 154 5
imp 3911 3912
all 3913
spec 46 179 536
spec 3914 0 3915
spec 3909 5 3916
+ 17 6
= 3918 1
+ 154 5
= 3920 1
= 1 1926
refl 1168
law 3923
subst 3922 1168 5 1930 3924
subst 3921 5 1168 3925 536
+ 51 13
= 1 3920
+ 1897 5
= 3929 1
+ 51 18
= 3931 202
spec 1920 1 1921
refl 3704
law 3934
subst 3932 8 13 3933 3935
+ 1897 1
+ 51 25
= 3937 3938
spec 3706 5 3707
spec 3939 1 3940
subst 3930 3704 3927 3936 3941
= 3920 13
refl 7
law 3944
subst 3943 6 1115 1940 3945
subst 3921 3703 3927 3942 3946
subst 3928 7 3927 3947 3945
+ 5 202
+ 17 1115
= 3950 1
+ 17 202
= 3952 3938
+ 98 8
+ 5 99
= 3954 3955
all 3956
spec 34 5 536
spec 3957 51 3958
spec 3953 1 3959
subst 3951 3704 3927 3936 3960
= 3918 25
refl 3904
law 3963
subst 3962 179 202 1182 3964
subst 3919 3949 3927 3961 3965
subst 3919 3927 7 3948 3966
subst 3919 7 1168 3926 3967
mp 3905 3917 3968
mp 3855 3903 3969
mp 80 536 3970
intro 3971
gen 3972
mp 165 536 3973
intro 3974
dne 3975
intro 3976
gen 3977
mp 168 3901 3978
intro 3979
spec 2584 1 536
= 2025 179
= 1 121
refl 25
law 3984
subst 3983 25 5 536 3985
subst 277 5 25 3986 3222
= 2025 1
+ 51 42
s 25
= 1 2026
= 2026 1
+ 42 51
+ 5 98
+ 3994 51
= 3995 1
+ 1 1897
= 3949 3704
spec 34 1 536
spec 33 51 3999
spec 3998 17 4000
+ 1 1923
+ 5 3712
= 4003 8
spec 1496 51 1497
refl 4002
law 4006
subst 4004 1923 1897 4005 4007
+ 3994 1
= 4009 3955
spec 23 1 536
spec 22 17 4011
spec 4010 51 4012
subst 3996 4002 3997 4008 4013
subst 3996 3997 3989 4001 4014
s 42
= 1 3995
+ 42 0
s 4018
+ 3994 0
s 4020
= 4021 179
add0 42
law 4023
refl 4019
law 4025
subst 4022 4018 42 4024 4026
addS 42 0
law 4028
subst 3996 4019 4016 4027 4029
refl 3993
law 4031
subst 4017 3993 4016 4030 4032
= 2026 179
spec 1496 1 1497
refl 3990
law 4036
subst 4034 25 42 4035 4037
subst 3992 4016 3993 4033 4038
subst 3992 3993 3989 4015 4039
subst 3991 3990 3989 4040 4037
+ 3696 5
= 4042 1
+ 51 121
= 4044 202
refl 3938
law 4046
subst 4045 25 42 4035 4047
= 3697 3672
spec 3706 17 3707
spec 4049 1 4050
subst 4043 3938 3989 4048 4051
= 2025 13
= 1 3712
= 3712 1
= 3718 179
refl 1927
law 4057
subst 4056 1926 17 3754 4058
addS 17 0
law 4060
subst 4055 1927 154 4059 4061
refl 1923
law 4063
subst 4054 1923 154 4062 4064
subst 1019 1923 1897 4005 4065
refl 155
law 4067
subst 4053 154 1897 4066 4068
subst 3988 3937 3989 4052 4069
subst 3988 3989 3990 4041 4070
subst 3982 25 5 3987 4071
mp 156 3981 4072
intro 4073
mp 2586 536 4074
intro 4075
gen 4076
mp 93 536 4077
intro 4078
dne 4079
intro 4080
gen 4081
gen 4082
mp 162 3980 4083
intro 4084
spec 116 1 536
+ 99 5
= 4087 18
+ 1864 1
= 4089 99
= 1864 98
imp 4090 4091
+ 309 17
+ 4093 1
= 4094 8
= 4093 5
imp 4095 4096
all 4097
spec 40 99 536
spec 4098 17 4099
spec 4092 5 4100
+ 1864 17
= 4102 1
+ 1 3994
+ 119 5
= 1 4105
= 4105 1
+ 17 113
+ 4108 5
= 4109 1
+ 5 1483
spec 3957 1 3958
spec 32 98 4112
+ 17 1864
= 4114 25
refl 3955
law 4116
subst 4115 99 1483 3675 4117
+ 4108 1
+ 17 114
= 4119 4120
= 145 3954
all 4122
spec 23 5 536
spec 4123 98 4124
spec 4121 1 4125
subst 4110 3955 4111 4118 4126
subst 4110 4111 4104 4113 4127
= 4105 13
spec 1120 5 1121
refl 145
law 4131
subst 4129 121 3994 4130 4132
subst 4107 4009 4104 4128 4133
subst 4106 145 4104 4134 4132
+ 1483 5
+ 5 113
+ 4137 17
= 4138 1
+ 1 121
+ 5 119
= 4141 8
refl 4140
law 4143
subst 4142 121 3994 4130 4144
+ 4137 1
+ 5 114
= 4146 4147
spec 22 98 4011
spec 4148 5 4149
subst 4139 4140 4104 4145 4150
= 4102 42
refl 4087
law 4153
subst 4152 99 1483 3675 4154
subst 4103 4136 4104 4151 4155
subst 4103 4104 145 4135 4156
subst 4103 145 18 536 4157
mp 4088 4101 4158
mp 100 4086 4159
intro 4160
mp 118 536 4161
intro 4162
gen 4163
mp 148 536 4164
intro 4165
dne 4166
intro 4167
gen 4168
gen 4169
gen 4170
mp 153 4085 4171
intro 4172
= 1208 132
imp 4174 80
all 4175
imp 4176 80
* 510 113
+ 4178 1
= 4179 1203
imp 4180 80
all 4181
imp 4182 80
* 5 98
+ 4184 698
+ 1203 4185
= 4186 132
spec 4181 4185 536
* 17 113
+ 4189 61
+ 4178 4190
= 4191 1110
+ 510 17
= 1 4193
refl 1333
law 4195
subst 4194 1333 113 536 4196
subst 2158 113 1333 4197 2709
* 4193 5
+ 4189 4199
+ 4178 4200
* 4193 1
= 4201 4202
= 1 1864
refl 99
law 4205
subst 4204 99 17 536 4206
subst 252 17 99 4207 3262
= 4201 1
* 98 309
+ 4184 4210
+ 2762 4211
+ 61 4212
* 1333 99
* 4193 1864
= 1 4215
= 4215 1
+ 5 309
* 4218 1483
+ 17 510
* 4220 4137
= 4221 1
+ 61 4184
+ 2762 4210
+ 4223 4224
+ 1786 4189
* 5 510
* 113 510
+ 4227 4228
+ 4226 4229
= 4230 1
+ 4184 4224
+ 61 4232
+ 4189 4229
+ 1786 4234
= 4235 1795
+ 4227 1
+ 4189 4237
+ 4189 1
+ 4227 4239
= 4238 4240
+ 4210 8
+ 4210 1
+ 5 4243
= 4242 4244
all 4245
spec 34 4184 536
spec 4246 2762 4247
spec 4241 4210 4248
refl 4233
law 4250
subst 4236 4232 4212 4249 4251
+ 4226 1
+ 1786 4239
= 4253 4254
+ 1796 5
+ 4256 1
+ 1796 8
= 4257 4258
all 4259
spec 23 61 536
spec 4260 4184 4261
spec 4255 4224 4262
subst 4231 4233 4213 4252 4263
* 5 1483
* 309 1483
+ 4265 4266
* 17 4137
* 510 4137
+ 4268 4269
= 4270 1
+ 4223 4266
+ 4226 4269
= 4273 4253
= 4269 1
+ 1149 1203
+ 588 4178
= 4277 1
+ 2762 1203
+ 4227 4178
= 4280 4237
* 510 1
* 1 510
= 4282 4283
spec 63 309 536
spec 4284 98 4285
refl 4279
law 4287
subst 4281 1203 4210 4286 4288
+ 1 4178
= 4277 4290
spec 4284 1 4285
refl 4276
law 4293
subst 4291 1149 2762 4292 4294
subst 4278 4279 4224 4289 4295
* 510 8
+ 588 4282
= 4297 4298
* 566 8
* 566 1
+ 625 4301
= 4300 4302
all 4303
spec 71 309 536
spec 4304 1 4305
spec 4299 98 4306
subst 4275 4276 4224 4296 4307
refl 4272
law 4309
subst 4274 4266 4224 4308 4310
+ 1 4269
= 4270 4312
= 4268 1
+ 56 4184
+ 66 4189
+ 1 4189
= 4316 4317
= 67 1480
spec 63 5 536
spec 4319 1 4320
refl 4315
law 4322
subst 4318 56 61 4321 4323
* 98 8
+ 134 258
= 4325 4326
all 4327
spec 71 5 536
spec 4328 1 4329
spec 69 98 4330
subst 4314 4315 4223 4324 4331
refl 4267
law 4333
subst 4313 4265 4223 4332 4334
subst 4271 4272 4225 4311 4335
* 4220 1
+ 67 4282
= 4337 4338
* 121 1
+ 258 56
= 4340 4341
all 4342
spec 77 5 536
spec 4343 309 4344
spec 4339 1483 4345
subst 4222 4267 4225 4336 4346
subst 4222 4225 4213 4264 4347
* 4218 99
* 4220 1864
= 4350 4337
refl 4349
law 4352
subst 4351 99 1483 3675 4353
* 1 1864
= 4215 4355
+ 1 510
= 511 4357
spec 15 309 536
spec 4358 5 4359
refl 4214
law 4361
subst 4356 1333 4218 4360 4362
subst 4217 4349 4219 4354 4363
subst 4217 4219 4213 4348 4364
subst 4216 4214 4213 4365 4362
+ 2762 4184
+ 61 4367
+ 4210 4368
+ 4227 4189
+ 1786 4370
+ 4228 4371
= 4372 1
+ 4210 4367
+ 61 4374
+ 4228 4370
+ 1786 4376
= 4377 1795
= 4376 1
+ 4210 4184
+ 2762 4380
+ 4228 4189
+ 4227 4382
= 4383 4237
+ 4228 1
+ 1 4228
= 4385 4386
spec 15 4210 536
spec 4387 4184 4388
refl 4381
law 4390
subst 4384 4380 4211 4389 4391
+ 4228 4237
+ 4227 4385
= 4393 4394
* 309 566
+ 4396 8
+ 4396 1
+ 5 4398
= 4397 4399
all 4400
spec 34 4210 536
spec 4401 2762 4402
spec 4395 4184 4403
subst 4379 4381 4212 4392 4404
refl 4375
law 4406
subst 4378 4374 4212 4405 4407
+ 4228 1795
+ 1786 4385
= 4409 4410
spec 4401 61 4402
spec 4411 4367 4412
subst 4373 4375 4213 4408 4413
* 1333 1
+ 4184 4415
+ 4210 4416
+ 4228 4200
= 4418 4385
= 4200 1
+ 61 2762
+ 4184 4421
+ 1786 4227
+ 4189 4423
= 4424 1
+ 4184 2762
+ 61 4426
+ 4189 4227
+ 1786 4428
= 4429 1795
= 4239 4317
spec 15 4184 536
spec 4431 2762 4432
refl 4427
law 4434
subst 4430 4426 4367 4433 4435
+ 4189 1795
= 4437 4254
spec 4246 61 4247
spec 4438 2762 4439
subst 4425 4427 4368 4436 4440
= 4200 4239
= 4199 1
* 4218 1
* 4220 5
= 4445 1
+ 56 1149
+ 66 588
= 4448 1
+ 61 1149
+ 1786 588
= 4451 1795
refl 4450
law 4453
subst 4452 1149 2762 4292 4454
+ 1 588
= 4448 4456
refl 4447
law 4458
subst 4457 56 61 4321 4459
subst 4449 4450 4421 4455 4460
spec 4339 1 4345
subst 4446 4447 4421 4461 4462
= 4199 61
refl 4415
law 4465
subst 4464 1333 4218 4360 4466
subst 4443 4444 4421 4463 4467
refl 4416
law 4469
subst 4442 4415 4421 4468 4470
subst 4420 4422 4368 4441 4471
refl 4417
law 4473
subst 4419 4416 4368 4472 4474
+ 1 4200
= 4201 4476
+ 1203 4416
refl 4478
law 4479
subst 4477 1203 4210 4286 4480
subst 4209 4417 4369 4475 4481
subst 4209 4369 4213 4414 4482
subst 4209 4213 4214 4366 4483
subst 4203 99 17 4208 4484
subst 4192 1333 113 4198 4485
mp 4187 4188 4486
intro 4487
mp 4183 536 4488
intro 4489
gen 4490
mp 102 536 4491
intro 4492
dne 4493
mp 4177 536 4494
intro 4495
gen 4496
mp 117 536 4497
intro 4498
dne 4499
intro 4500
intro 4501
gen 4502
gen 4503
gen 4504
gen 4505
mp 144 4173 4506
intro 4507
+ 1992 1
= 4509 119
imp 4510 80
all 4511
imp 4512 80
+ 2011 1
= 4514 1992
imp 4515 80
all 4516
imp 4517 80
+ 1992 8
= 4519 119
spec 4516 8 536
+ 2011 18
= 4522 1483
+ 4193 1
= 4522 4524
= 4522 1
+ 98 309
+ 5 4527
+ 1 4528
+ 1333 99
+ 4193 1864
= 1 4531
= 4531 1
+ 4218 1483
+ 4220 4137
= 4535 1
+ 1 4527
+ 5 4537
spec 32 4527 4112
+ 309 1483
+ 5 4540
+ 510 4137
+ 17 4542
= 4543 25
= 4542 1
+ 1 1992
+ 5 2011
= 4547 8
spec 4358 98 4359
refl 4546
law 4550
subst 4548 1992 4527 4549 4551
+ 510 8
+ 5 511
= 4553 4554
+ 566 8
+ 5 681
= 4556 4557
all 4558
spec 34 309 536
spec 4559 1 4560
spec 4555 98 4561
subst 4545 4546 4537 4552 4562
refl 4541
law 4564
subst 4544 4540 4537 4563 4565
+ 4220 1
+ 17 511
= 4567 4568
spec 4123 309 4124
spec 4569 1483 4570
subst 4536 4541 4538 4566 4571
subst 4536 4538 4529 4539 4572
+ 4218 99
+ 4220 1864
= 4575 4567
refl 4574
law 4577
subst 4576 99 1483 3675 4578
+ 1 1864
= 4531 4580
refl 4530
law 4582
subst 4581 1333 4218 4360 4583
subst 4533 4574 4534 4579 4584
subst 4533 4534 4529 4573 4585
subst 4532 4530 4529 4586 4583
+ 4527 13
+ 113 510
+ 5 17
+ 4589 4590
= 4591 1
+ 1 4218
+ 98 4593
+ 5 4220
+ 113 4595
= 4596 1
+ 98 4218
+ 1 4598
+ 113 4220
+ 5 4600
= 4601 8
+ 113 25
= 4603 4120
spec 3685 5 3686
spec 4604 309 4605
refl 4599
law 4607
subst 4602 4598 4528 4606 4608
+ 113 8
= 4610 4147
spec 3685 1 3686
spec 4611 4218 4612
subst 4597 4599 4529 4609 4613
+ 309 13
+ 98 4615
+ 510 4590
+ 113 4617
= 4618 114
= 4617 1
+ 1 1333
+ 5 4193
= 4622 8
refl 4621
law 4624
subst 4623 1333 4218 4360 4625
spec 4555 5 4561
subst 4620 4621 4593 4626 4627
refl 4616
law 4629
subst 4619 4615 4593 4628 4630
+ 4589 1
+ 113 511
= 4632 4633
= 1334 3682
all 4635
spec 23 98 536
spec 4636 309 4637
spec 4634 13 4638
subst 4592 4616 4594 4631 4639
subst 4592 4594 4529 4614 4640
+ 4527 8
+ 4589 18
= 4643 4632
refl 4642
law 4645
subst 4644 8 13 3933 4646
+ 1 18
= 4522 4648
refl 4519
law 4650
subst 4649 1992 4527 4549 4651
subst 4526 4642 4588 4647 4652
subst 4526 4588 4529 4641 4653
subst 4526 4529 4530 4587 4654
subst 4525 99 17 4208 4655
subst 4523 1333 113 4198 4656
mp 4520 4521 4657
intro 4658
mp 4518 536 4659
intro 4660
gen 4661
mp 102 536 4662
intro 4663
dne 4664
mp 4513 536 4665
intro 4666
gen 4667
mp 117 536 4668
intro 4669
dne 4670
intro 4671
intro 4672
gen 4673
gen 4674
gen 4675
gen 4676
mp 131 4508 4677
intro 4678
= 114 17
imp 4680 80
all 4681
imp 4682 80
= 4610 17
spec 2567 8 536
+ 309 18
= 4686 1
= 4686 13
= 1 4093
refl 1864
law 4690
subst 4689 1864 98 536 4691
refl 98
law 4693
subst 2101 98 1864 4692 4694
+ 1 4137
+ 4093 5
= 1 4697
= 4697 1
+ 17 309
+ 4700 5
= 4701 1
+ 5 1119
spec 32 113 4112
+ 17 1333
= 4705 25
= 496 2698
spec 15 113 536
spec 4707 1 4708
refl 4147
law 4710
subst 4706 114 1119 4709 4711
+ 4700 1
+ 17 496
= 4713 4714
spec 4123 113 4124
spec 4715 1 4716
subst 4702 4147 4703 4712 4717
subst 4702 4703 4696 4704 4718
= 4697 13
spec 4707 5 4708
refl 4089
law 4722
subst 4720 1864 4137 4721 4723
subst 4699 4146 4696 4719 4724
subst 4698 4089 4696 4725 4723
+ 113 13
+ 309 4590
= 4728 1
+ 5 4093
= 4730 8
refl 4580
law 4732
subst 4731 1864 4137 4721 4733
all 4555
spec 34 113 536
spec 4735 1 4736
spec 3684 5 4737
subst 4729 4580 4696 4734 4738
= 4686 496
refl 4610
law 4741
subst 4740 8 13 3933 4742
subst 4687 4727 4696 4739 4743
subst 4687 4696 4089 4726 4744
subst 4688 1864 98 4695 4745
subst 4687 99 17 4208 4746
mp 4684 4685 4747
intro 4748
mp 2569 536 4749
intro 4750
gen 4751
mp 102 536 4752
intro 4753
dne 4754
mp 4683 536 4755
intro 4756
gen 4757
mp 102 536 4758
intro 4759
dne 4760
intro 4761
intro 4762
gen 4763
gen 4764
gen 4765
mp 112 4679 4766
intro 4767
= 1168 1
spec 92 0 536
= 1926 1
subst 4771 5 1 536 1930
mp 4769 4770 4772
intro 4773
intro 4774
gen 4775
gen 4776
mp 97 4768 4777
intro 4778
spec 86 1 536
mp 3 4780 2275
intro 4781
gen 4782
mp 89 4779 4783
intro 4784
= 1166 1
spec 81 0 536
mp 4786 4787 1172
intro 4788
gen 4789
mp 84 4785 4790
intro 4791
* 448 5
= 4793 1
* 1 18
* 5 448
= 4796 1
+ 1480 61
+ 4184 1786
= 4799 1
+ 67 61
+ 134 1786
= 4802 432
spec 63 1 536
spec 62 5 4804
refl 4801
law 4806
subst 4803 61 56 4805 4807
= 4799 1787
spec 62 17 4804
refl 4798
law 4811
subst 4809 1480 67 4810 4812
subst 4800 4801 74 4808 4813
* 5 99
+ 4184 56
= 4815 4816
spec 71 1 536
spec 70 17 4818
spec 4817 5 4819
subst 4797 4798 74 4814 4820
* 448 1
* 1 448
= 4822 4823
spec 63 18 536
spec 4824 1 4825
subst 4794 4795 74 4821 4826
gen 4827
gen 4828
gen 4829
mp 78 4792 4830
intro 4831
* 17 3904
+ 66 1433
= 4833 4834
imp 69 4835
all 4836
* 5 1166
* 5 0
+ 56 4839
= 4838 4840
ind 69
* 17 1168
= 4843 1
= 66 1
+ 56 0
+ 66 0
= 4847 237
* 17 0
= 1 4849
mul0 5
law 4851
refl 4839
law 4853
subst 4850 4839 0 4852 4854
refl 4846
law 4856
subst 4848 0 4839 4855 4857
= 1 4847
add0 56
law 4860
subst 4859 4846 56 4861 4857
subst 4845 4846 4840 4858 4862
= 4843 67
refl 4838
law 4865
subst 4864 1166 1 1172 4866
subst 4844 56 4840 4863 4867
mp 4841 4842 4868
* 98 3918
= 4870 1
* 17 9
s 18
* 98 4873
= 4874 1
+ 65 17
* 98 18
+ 4877 98
= 4878 1
+ 68 17
+ 369 134
+ 4881 98
= 4882 1
+ 66 1382
+ 369 1328
= 4885 370
= 1 1404
mulS 17 1
law 4888
subst 4887 1433 1382 4889 1528
refl 4884
law 4891
subst 4886 1382 1433 4890 4892
+ 4881 1
+ 369 432
= 4894 4895
+ 2329 1
+ 335 8
= 4897 4898
all 4899
spec 23 66 536
spec 4900 67 4901
spec 4896 17 4902
subst 4883 4884 4834 4893 4903
= 4878 1483
refl 4876
law 4906
subst 4905 65 68 536 4907
subst 4879 4880 4834 4904 4908
mulS 17 8
law 4910
subst 4875 4876 4834 4909 4911
= 4870 258
addS 5 1
law 4914
refl 4833
law 4916
subst 4913 3904 9 4915 4917
subst 4871 4872 4834 4912 4918
intro 4919
gen 4920
mp 4837 4869 4921
gen 4922
gen 4923
mp 72 4832 4924
intro 4925
* 5 179
* 179 5
= 4927 4928
imp 62 4929
all 4930
* 1 0
= 4932 48
ind 62
= 4839 1
= 1 2277
spec 49 1 536
refl 48
law 4938
subst 4936 48 0 4937 4939
mul0 1
law 4941
subst 4935 0 48 4940 4942
mp 4933 4934 4943
= 422 1
+ 56 5
+ 66 17
= 4947 1
+ 61 5
* 6 17
= 1 4950
spec 59 1 536
spec 58 5 4952
refl 4928
law 4954
subst 4951 4928 4949 4953 4955
= 4947 42
refl 4946
law 4958
subst 4957 56 61 536 4959
subst 4948 4949 4928 4956 4960
mulS 5 1
law 4962
subst 4945 4946 4928 4961 4963
intro 4964
gen 4965
mp 4931 4944 4966
gen 4967
mp 64 4926 4968
intro 4969
* 6 179
+ 4927 179
= 4971 4972
imp 58 4973
all 4974
+ 4932 0
= 3436 4976
ind 58
= 3440 1
+ 4839 0
= 1 4980
add0 4932
law 4982
refl 4976
law 4984
subst 4981 4976 4932 4983 4985
= 1 4839
refl 4932
law 4988
subst 4987 4932 0 4942 4989
subst 2246 4932 4976 4986 4990
subst 4979 0 4976 4991 3444
mp 4977 4978 4992
* 154 6
= 4994 1
+ 2599 154
= 4996 1
+ 57 6
+ 66 5
+ 4999 154
= 5000 1
+ 57 5
s 5002
+ 4999 17
s 5004
= 5005 1
+ 4946 1
s 5007
+ 4947 5
s 5009
= 5010 1
+ 4946 179
+ 4947 6
= 5013 3906
= 1 422
refl 4927
law 5016
subst 5015 4927 4946 4963 5017
refl 5012
law 5019
subst 5014 4946 4927 5018 5020
= 1 5013
addS 4946 1
law 5023
subst 5022 5012 5008 5024 5020
subst 5011 5012 4972 5021 5025
= 5005 179
+ 4999 1
+ 237 5
= 5028 5029
+ 1784 1
+ 370 5
= 5031 5032
all 5033
spec 29 56 536
spec 5034 1 5035
spec 5030 5 5036
refl 5003
law 5038
subst 5027 5002 5007 5037 5039
subst 5006 5008 4972 5026 5040
addS 57 5
law 5042
subst 5001 5003 4972 5041 5043
= 4996 3910
subst 5045 55 57 536 3569
subst 4997 4998 4972 5044 5046
mulS 6 1
law 5048
subst 4995 3567 4972 5047 5049
intro 5050
gen 5051
mp 4975 4993 5052
gen 5053
mp 60 4970 5054
intro 5055
* 5 51
= 5057 1
+ 4932 1
+ 4839 5
= 5060 1
= 5060 13
refl 5059
law 5063
subst 5062 4932 0 4942 5064
subst 5061 2 1 2275 5065
mulS 1 0
law 5067
subst 5058 5059 1 5066 5068
gen 5069
mp 54 5056 5070
intro 5071
* 0 179
= 5073 0
imp 49 5074
all 5075
* 0 0
= 5077 0
ind 49
mul0 0
law 5080
mp 5078 5079 5081
* 0 6
= 5083 1
+ 48 0
+ 2277 0
= 5086 1
add0 48
law 5088
subst 5087 48 0 536 5089
mulS 0 1
law 5091
subst 5084 5085 0 5090 5092
intro 5093
gen 5094
mp 5076 5082 5095
mp 50 5072 5096
intro 5097
= 99 25
= 98 17
imp 5099 5100
= 114 8
imp 5102 2345
all 5103
spec 40 17 536
spec 5104 5 5105
spec 5101 1 5106
= 121 1
= 3994 1
spec 14 5 1161
subst 5109 13 8 5110 536
subst 5108 42 8 5111 4035
mp 36 5107 5112
intro 5113
gen 5114
gen 5115
gen 5116
mp 47 5098 5117
intro 5118
+ 17 179
= 5120 3904
imp 5121 37
imp 38 5122
all 5123
= 1168 1166
imp 5125 90
ind 38
subst 4771 1166 1 1172 536
subst 352 1168 1 5128 3925
intro 5129
mp 5126 5127 5130
= 3990 9
inj 25 8
law 5133
+ 98 6
= 5135 1
subst 5136 3904 9 4915 536
= 1 5135
addS 17 1
law 5139
refl 5120
law 5141
subst 5138 5120 3990 5140 5142
subst 3992 5120 9 5137 5143
mp 5132 5134 5144
mp 36 536 5145
intro 5146
intro 5147
gen 5148
mp 5124 5131 5149
gen 5150
gen 5151
mp 41 5119 5152
intro 5153
+ 98 18
= 5155 1
+ 448 5
= 5157 1
+ 4590 1
+ 17 98
+ 5160 1
+ 17 99
= 5161 5162
spec 4123 17 4124
spec 5163 1 5164
= 5157 13
spec 1496 5 1497
refl 19
law 5168
subst 5166 18 4590 5167 5169
subst 5158 5159 31 5165 5170
= 1 5157
+ 448 1
+ 98 25
= 5173 5174
= 4089 4610
all 5176
spec 23 17 536
spec 5177 5 5178
spec 5175 1 5179
subst 5172 19 20 5180 5169
subst 5156 19 31 5171 5181
gen 5182
gen 5183
gen 5184
mp 35 5154 5185
intro 5186
+ 17 13
+ 121 17
= 1 5189
spec 5177 1 5178
spec 4122 5 5191
refl 26
law 5193
subst 5190 26 5188 5192 5194
= 5155 99
refl 20
law 5197
subst 5196 8 13 3933 5198
subst 5156 5188 26 5195 5199
subst 5158 20 26 5200 5180
gen 5201
gen 5202
gen 5203
mp 30 5187 5204
intro 5205
+ 18 179
+ 17 3904
= 5207 5208
imp 21 5209
all 5210
+ 8 0
+ 5 1166
= 5212 5213
ind 21
+ 18 0
= 5216 1
= 18 25
= 1 1168
refl 1166
law 5220
subst 5219 1166 1 1172 5221
refl 8
law 5223
subst 5218 1 1166 5222 5224
add0 8
law 5226
subst 5217 8 5213 5225 5227
mp 5214 5215 5228
+ 448 6
= 5230 1
s 19
s 5157
= 5233 1
s 20
s 5155
= 5236 1
+ 17 9
+ 98 4873
= 5239 99
= 1 3918
subst 5241 3904 9 4915 3964
refl 5238
law 5243
subst 5240 9 3904 5242 5244
= 1 5239
addS 17 8
law 5247
subst 5246 5238 5235 5248 5244
subst 5237 5238 5208 5245 5249
= 5233 179
refl 5232
law 5252
subst 5251 19 20 536 5253
subst 5234 5235 5208 5250 5254
addS 18 1
law 5256
subst 5231 5232 5208 5255 5257
intro 5258
gen 5259
mp 5211 5229 5260
gen 5261
gen 5262
mp 24 5206 5263
intro 5264
+ 179 5
= 3904 5266
imp 14 5267
all 5268
= 1166 2
ind 14
+ 0 5
= 1 5272
refl 2
law 5274
subst 5273 2 1 2275 5275
subst 4769 1 2 5276 1172
mp 5270 5271 5277
= 4873 1
s 13
+ 6 17
= 1 5281
spec 11 1 536
spec 10 5 5283
refl 5266
law 5285
subst 5282 5266 5280 5284 5286
= 4873 179
refl 9
law 5289
subst 5288 8 13 536 5290
subst 5279 5280 5266 5287 5291
subst 3919 9 5266 5292 4915
intro 5293
gen 5294
mp 5269 5278 5295
gen 5296
mp 16 5265 5297
intro 5298
+ 6 179
s 3904
= 5300 5301
imp 10 5302
all 5303
+ 179 0
= 5305 1167
ind 10
+ 6 0
= 5308 1
subst 3857 1 1166 5222 3880
add0 179
law 5311
subst 5309 179 1167 5310 5312
mp 5306 5307 5313
+ 154 6
= 5315 1
s 7
s 3920
= 5318 1
s 9
s 4873
= 5321 179
refl 5320
law 5323
subst 5322 9 3904 5242 5324
= 5318 179
refl 5317
law 5327
subst 5326 7 9 536 5328
subst 5319 5320 5301 5325 5329
addS 6 1
law 5331
subst 5316 5317 5301 5330 5332
intro 5333
gen 5334
mp 5304 5314 5335
gen 5336
mp 12 5299 5337
intro 5338
+ 0 179
= 5340 179
imp 3 5341
all 5342
+ 0 0
= 5344 0
ind 3
add0 0
law 5347
mp 5345 5346 5348
+ 0 6
= 5350 1
s 2
s 5272
= 5353 179
refl 5352
law 5355
subst 5354 2 1 536 5356
addS 0 1
law 5358
subst 5351 5352 179 5357 5359
intro 5360
gen 5361
mp 5343 5349 5362
mp 4 5339 5363"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → ((((n1 * n2) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((Nat.succ n3) = (n0 + n1)) → (((((n1 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → ((((n1 * n4) + n5) = n3) → False)) → False) → False)) → False)) → False)) → False) → (∀ n5 : Nat, (((((((∀ n6 : Nat, (((n5 + n6) = n2) → False)) → False) → ((∀ n6 : Nat, ((((n1 * n5) + n6) = n0) → False)) → False)) → ((((∀ n6 : Nat, ((((n1 * n5) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((n5 + n6) = n2) → False)) → False)) → False)) → False) → ((((((∀ n6 : Nat, (((n4 + n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((n0 + n6) = (n1 * n5)) → False)) → False)) → ((((∀ n6 : Nat, (((n0 + n6) = (n1 * n5)) → False)) → False) → ((∀ n6 : Nat, (((n4 + n6) = n5) → False)) → False)) → False)) → False) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (((n1 * n2) + n5) = n0))))) → (((Nat.succ n3) = (n0 + n1)) → ((((n1 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (((n1 * n4) + n5) = n3))))) → (∀ n5 : Nat, ((((∃ n6 : Nat, ((n5 + n6) = n2)) → (∃ n6 : Nat, (((n1 * n5) + n6) = n0))) ∧ ((∃ n6 : Nat, (((n1 * n5) + n6) = n0)) → (∃ n6 : Nat, ((n5 + n6) = n2)))) ∧ (((∃ n6 : Nat, ((n4 + n6) = n5)) → (∃ n6 : Nat, ((n0 + n6) = (n1 * n5)))) ∧ ((∃ n6 : Nat, ((n0 + n6) = (n1 * n5))) → (∃ n6 : Nat, ((n4 + n6) = n5))))))))))))))) :=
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
