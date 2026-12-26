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
z
= 0 1
bot
imp 2 3
v n0
* 0 5
v n2
= 6 7
imp 8 3
all 9
imp 10 3
imp 11 3
imp 4 12
imp 13 3
s 1
+ 15 5
= 16 0
imp 17 3
all 18
imp 19 3
+ 0 5
= 21 7
imp 22 3
all 23
imp 24 3
imp 25 12
imp 26 3
imp 27 3
imp 20 28
imp 29 3
imp 14 30
all 31
all 32
imp 30 14
all 34
all 35
= 16 7
imp 37 3
all 38
imp 39 3
+ 7 5
v n3
= 41 42
imp 43 3
all 44
imp 45 3
* 7 5
= 47 42
imp 48 3
all 49
imp 50 3
imp 51 3
imp 46 52
imp 53 3
imp 54 3
imp 40 55
imp 56 3
= 5 1
imp 2 58
s 0
+ 60 5
= 61 42
imp 62 3
all 63
imp 64 3
* 7 0
+ 66 5
= 67 42
imp 68 3
imp 65 69
imp 70 3
imp 71 3
all 72
imp 73 3
imp 40 74
imp 75 3
imp 59 76
imp 77 3
imp 78 3
imp 57 79
imp 80 3
= 7 1
imp 82 3
imp 83 9
imp 84 3
imp 81 85
imp 85 81
imp 87 3
imp 86 88
imp 89 3
all 90
all 91
all 92
= 21 42
imp 94 3
all 95
imp 96 3
= 6 42
imp 98 3
all 99
imp 100 3
imp 101 3
imp 97 102
imp 103 3
imp 104 3
imp 20 105
imp 106 3
imp 58 2
= 61 7
imp 109 3
all 110
imp 111 3
* 0 7
+ 113 5
= 114 42
imp 115 3
imp 112 116
imp 117 3
imp 118 3
all 119
imp 120 3
imp 20 121
imp 122 3
imp 108 123
imp 124 3
imp 125 3
imp 107 126
imp 127 3
imp 128 85
imp 85 128
imp 130 3
imp 129 131
imp 132 3
all 133
all 134
all 135
imp 85 3
all 137
imp 138 3
imp 139 30
imp 30 139
imp 141 3
imp 140 142
imp 143 3
all 144
all 145
* 5 0
= 147 7
imp 148 3
imp 83 149
imp 150 3
imp 151 3
all 152
imp 153 3
imp 154 30
imp 30 154
imp 156 3
imp 155 157
imp 158 3
all 159
all 160
imp 85 151
imp 151 85
imp 163 3
imp 162 164
imp 165 3
all 166
all 167
all 168
imp 128 3
all 170
imp 171 3
imp 172 30
imp 30 172
imp 174 3
imp 173 175
imp 176 3
all 177
all 178
imp 179 3
imp 169 180
imp 181 3
imp 182 3
imp 161 183
imp 184 3
imp 185 3
imp 146 186
imp 187 3
imp 188 3
imp 136 189
imp 190 3
imp 191 3
imp 93 192
imp 193 3
imp 194 3
imp 36 195
imp 196 3
imp 197 3
imp 33 198
imp 199 3"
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
s 17
+ 145 1
= 146 6
imp 147 80
all 148
imp 149 80
imp 94 150
all 151
all 152
= 7 5
imp 154 80
all 155
imp 156 80
imp 157 80
all 158
= 146 5
imp 160 80
all 161
imp 162 80
imp 90 80
imp 163 164
all 165
all 166
= 1 0
imp 168 80
s 1
= 5 170
imp 171 80
all 172
imp 173 80
imp 169 174
all 175
imp 94 80
= 8 17
imp 178 80
all 179
imp 180 80
imp 177 181
all 182
all 183
imp 164 163
imp 94 185
all 186
all 187
imp 181 90
imp 94 189
all 190
all 191
= 48 5
imp 193 80
all 194
imp 195 80
imp 196 168
all 197
+ 51 1
= 199 5
imp 200 80
all 201
imp 202 80
= 25 66
imp 204 80
all 205
imp 206 80
imp 203 207
all 208
all 209
= 67 5
imp 211 80
all 212
imp 213 80
imp 169 94
imp 214 215
all 216
all 217
= 5 0
imp 219 80
= 56 17
imp 221 80
all 222
imp 223 80
imp 224 80
imp 220 225
imp 226 80
imp 181 225
imp 228 80
imp 229 80
imp 203 230
imp 231 80
imp 227 232
all 233
all 234
imp 232 227
all 236
all 237
imp 203 174
all 239
= 7 17
imp 241 80
all 242
imp 243 80
imp 177 244
all 245
all 246
s 113
+ 248 1
v n5
s 250
= 249 251
imp 252 80
all 253
imp 254 80
* 248 5
+ 256 98
= 257 250
* 248 1
+ 259 17
= 260 250
imp 261 181
imp 258 262
imp 255 263
all 264
all 265
all 266
all 267
all 268
all 269
s 98
+ 271 1
= 272 250
imp 273 80
all 274
imp 275 80
* 113 98
+ 277 17
= 278 250
imp 279 80
imp 276 280
imp 281 80
= 7 250
imp 283 80
all 284
imp 285 80
* 113 5
+ 287 1
= 288 250
imp 289 80
imp 286 290
imp 291 80
= 98 5
= 17 1
imp 294 80
imp 293 295
imp 296 80
imp 292 297
imp 282 298
all 299
all 300
all 301
all 302
all 303
all 304
= 17 0
imp 306 219
= 199 98
imp 308 80
all 309
imp 310 80
= 7 113
imp 312 80
all 313
imp 314 80
* 98 17
+ 316 1
= 317 113
imp 318 80
imp 315 319
imp 320 80
imp 321 80
all 322
imp 323 80
imp 311 324
imp 325 80
imp 307 326
imp 327 80
imp 306 168
+ 134 1
= 330 113
imp 331 80
imp 315 332
imp 333 80
imp 334 80
all 335
imp 336 80
imp 311 337
imp 338 80
imp 329 339
imp 340 80
imp 341 90
imp 328 342
all 343
all 344
all 345
all 346
= 7 98
imp 348 80
all 349
imp 350 80
+ 66 1
= 352 98
imp 353 80
imp 351 354
imp 355 80
imp 356 328
all 357
all 358
all 359
all 360
* 98 1
= 362 17
imp 363 80
all 364
imp 365 80
= 330 17
imp 367 80
imp 315 368
imp 369 80
imp 370 80
all 371
imp 372 80
imp 311 373
imp 374 80
imp 329 375
imp 376 80
imp 377 211
imp 366 378
all 379
all 380
all 381
= 199 17
imp 383 80
all 384
imp 385 80
= 25 98
imp 387 80
all 388
imp 389 80
= 67 98
imp 391 80
all 392
imp 393 80
imp 394 80
imp 390 395
imp 396 80
imp 397 80
imp 386 398
imp 399 80
imp 219 168
imp 356 80
all 402
imp 403 80
imp 386 404
imp 405 80
imp 401 406
imp 407 80
imp 408 80
imp 400 409
imp 410 80
imp 306 80
imp 412 222
imp 413 80
imp 411 414
all 415
all 416
all 417
imp 414 411
all 419
all 420
all 421
imp 419 80
imp 415 423
imp 424 80
all 425
all 426
all 427
= 61 17
imp 429 80
imp 412 430
imp 431 80
imp 414 432
all 433
all 434
all 435
= 8 98
imp 437 80
all 438
imp 439 80
= 56 98
imp 441 80
all 442
imp 443 80
imp 444 80
imp 440 445
imp 446 80
imp 447 80
imp 203 448
imp 449 80
imp 168 219
* 5 17
+ 452 1
= 453 98
imp 454 80
imp 244 455
imp 456 80
imp 457 80
all 458
imp 459 80
imp 203 460
imp 461 80
imp 451 462
imp 463 80
imp 464 80
imp 450 465
imp 466 80
imp 467 414
imp 414 467
imp 469 80
imp 468 470
imp 471 80
all 472
all 473
all 474
imp 414 80
all 476
imp 477 80
imp 478 232
imp 232 478
imp 480 80
imp 479 481
imp 482 80
all 483
all 484
imp 432 80
all 486
imp 487 80
imp 488 232
imp 232 488
imp 490 80
imp 489 491
imp 492 80
all 493
all 494
imp 432 414
imp 496 80
imp 433 497
imp 498 80
all 499
all 500
all 501
imp 467 80
all 503
imp 504 80
imp 505 232
imp 232 505
imp 507 80
imp 506 508
imp 509 80
all 510
all 511
imp 512 80
imp 502 513
imp 514 80
imp 515 80
imp 495 516
imp 517 80
imp 518 80
imp 485 519
imp 520 80
imp 521 80
imp 475 522
imp 523 80
imp 524 80
imp 428 525
imp 526 80
imp 527 80
imp 238 528
imp 529 80
hyp
mp 235 531 531
mp 238 531 531
mp 428 531 531
mp 475 531 531
mp 485 531 531
mp 495 531 531
mp 502 531 531
mp 512 538 531
intro 539
mp 515 537 540
intro 541
mp 518 536 542
intro 543
mp 521 535 544
intro 545
mp 524 534 546
intro 547
mp 527 533 548
intro 549
mp 530 532 550
intro 551
intro 552
= 98 0
imp 554 80
* 1 17
= 556 98
imp 557 80
imp 555 558
imp 559 80
imp 560 80
all 561
imp 562 80
imp 563 400
imp 400 563
imp 565 80
imp 564 566
= 113 0
imp 568 80
= 61 113
imp 570 80
imp 569 571
imp 572 80
imp 573 80
all 574
imp 575 80
= 8 113
imp 577 80
all 578
imp 579 80
= 56 113
imp 581 80
all 582
imp 583 80
imp 584 80
imp 580 585
imp 586 80
imp 587 80
imp 203 588
imp 589 80
imp 576 590
imp 590 576
imp 592 80
imp 591 593
imp 594 80
spec 494 17 531
spec 595 5 596
mp 564 531 531
intro 598
intro 599
mp 567 597 600
intro 601
dne 602
spec 561 1 531
= 25 113
imp 605 80
all 606
imp 607 80
= 67 113
imp 609 80
all 610
imp 611 80
imp 612 80
imp 608 613
imp 614 80
imp 615 80
imp 386 616
imp 617 80
= 352 113
imp 619 80
imp 351 620
imp 621 80
imp 622 80
all 623
imp 624 80
imp 386 625
imp 626 80
imp 401 627
imp 628 80
imp 629 80
imp 618 630
imp 631 80
imp 555 442
imp 633 80
imp 632 634
= 25 250
imp 636 80
all 637
imp 638 80
= 67 250
imp 640 80
all 641
imp 642 80
imp 643 80
imp 639 644
imp 645 80
imp 646 80
imp 386 647
imp 648 80
= 352 250
imp 650 80
imp 351 651
imp 652 80
imp 653 80
all 654
imp 655 80
imp 386 656
imp 657 80
imp 401 658
imp 659 80
imp 660 80
imp 649 661
imp 662 80
imp 569 582
imp 664 80
imp 663 665
all 666
spec 417 17 531
spec 667 1 668
spec 635 5 669
mp 467 670 531
mp 432 604 671
intro 672
mp 563 603 673
mp 400 531 674
intro 675
gen 676
mp 504 531 677
intro 678
dne 679
intro 680
mp 506 531 681
= 61 98
imp 683 80
imp 555 684
imp 685 80
imp 686 80
all 687
imp 688 80
imp 689 450
imp 450 689
imp 691 80
imp 690 692
imp 693 80
spec 494 5 531
spec 694 1 695
mp 490 531 531
intro 697
intro 698
mp 492 696 699
intro 700
dne 701
mp 232 702 531
imp 168 306
* 5 98
+ 705 1
= 706 113
imp 707 80
imp 244 708
imp 709 80
imp 710 80
all 711
imp 712 80
imp 203 713
imp 714 80
imp 704 715
imp 716 80
imp 717 80
imp 590 718
imp 719 80
imp 720 80
all 721
imp 722 80
spec 721 1 531
imp 634 632
imp 665 663
all 726
spec 421 17 531
spec 727 1 728
spec 725 5 729
mp 432 730 531
mp 467 724 731
intro 732
mp 723 531 733
intro 734
gen 735
mp 487 703 736
intro 737
dne 738
intro 739
mp 507 682 740
intro 741
gen 742
gen 743
mp 512 553 744
intro 745
imp 555 392
imp 747 80
imp 748 560
imp 665 573
all 750
spec 435 17 531
spec 751 5 752
spec 749 1 753
mp 414 754 531
intro 755
mp 433 531 756
imp 634 686
spec 751 1 752
spec 758 5 759
mp 432 760 531
intro 761
mp 496 757 762
intro 763
gen 764
gen 765
gen 766
mp 502 746 767
intro 768
imp 748 80
all 770
imp 771 80
imp 772 400
imp 400 772
imp 774 80
imp 773 775
imp 665 80
all 777
imp 778 80
imp 779 590
imp 590 779
imp 781 80
imp 780 782
imp 783 80
spec 484 17 531
spec 784 5 785
mp 773 531 531
intro 787
intro 788
mp 776 786 789
intro 790
dne 791
spec 770 1 531
mp 414 793 761
intro 794
mp 772 792 795
mp 400 531 796
intro 797
gen 798
mp 487 531 799
intro 800
dne 801
intro 802
mp 489 531 803
imp 634 80
all 805
imp 806 80
imp 807 450
imp 450 807
imp 809 80
imp 808 810
imp 811 80
spec 484 5 531
spec 812 1 813
mp 480 531 531
intro 815
intro 816
mp 482 814 817
intro 818
dne 819
mp 232 820 531
mp 432 604 755
intro 822
mp 563 531 823
intro 824
gen 825
mp 477 821 826
intro 827
dne 828
intro 829
mp 490 804 830
intro 831
gen 832
gen 833
mp 495 769 834
intro 835
= 99 113
imp 837 80
all 838
imp 839 80
= 362 113
imp 841 80
all 842
imp 843 80
imp 844 80
imp 840 845
imp 846 80
imp 847 80
imp 311 848
imp 849 80
imp 341 80
imp 850 851
imp 852 80
imp 748 853
spec 727 5 728
spec 854 1 855
mp 414 856 531
mp 400 531 531
intro 858
intro 859
mp 410 857 860
intro 861
dne 862
mp 400 531 863
intro 864
gen 865
mp 477 531 866
intro 867
dne 868
intro 869
mp 479 531 870
mp 224 531 531
intro 872
intro 873
mp 226 531 874
intro 875
dne 876
imp 412 395
mp 412 531 531
intro 879
intro 880
mp 878 531 881
intro 882
dne 883
mp 412 531 884
mp 221 885 531
intro 886
mp 414 793 887
intro 888
mp 772 531 889
intro 890
gen 891
mp 223 877 892
intro 893
dne 894
intro 895
imp 412 445
imp 897 80
imp 450 898
spec 237 5 531
spec 899 1 900
mp 232 901 531
mp 227 896 902
intro 903
mp 480 871 904
intro 905
gen 906
gen 907
mp 485 836 908
intro 909
mp 432 760 671
intro 911
mp 468 531 912
mp 432 730 755
intro 914
mp 469 913 915
intro 916
gen 917
gen 918
gen 919
mp 475 910 920
intro 921
mp 413 531 881
intro 923
dne 924
mp 412 531 925
= 452 1
mp 221 531 531
intro 928
intro 929
mp 413 531 930
intro 931
dne 932
= 1 66
= 67 556
spec 63 5 531
spec 935 1 936
refl 56
law 938
subst 934 56 61 937 939
subst 927 56 17 933 940
mp 429 926 941
intro 942
intro 943
gen 944
gen 945
gen 946
mp 436 922 947
intro 948
imp 853 748
spec 667 5 668
spec 950 1 951
mp 411 952 531
intro 953
mp 415 531 954
intro 857
mp 419 955 956
intro 957
gen 958
gen 959
gen 960
mp 428 949 961
intro 962
+ 56 0
= 964 17
imp 965 80
imp 386 966
imp 967 80
imp 554 219
= 199 113
imp 970 80
all 971
imp 972 80
= 133 250
imp 974 80
imp 286 975
imp 976 80
imp 977 80
all 978
imp 979 80
imp 973 980
imp 981 80
imp 969 982
imp 983 80
imp 334 984
all 985
v n6
= 317 987
imp 988 80
imp 315 989
imp 990 80
imp 991 80
all 992
imp 993 80
imp 311 994
imp 995 80
imp 307 996
imp 997 80
imp 653 998
all 999
all 1000
spec 360 17 531
spec 1001 5 1002
spec 986 1 1003
spec 357 0 1004
mp 386 531 531
intro 1006
intro 1007
mp 399 531 1008
intro 1009
dne 1010
mp 386 531 1011
+ 66 0
= 1013 1
+ 61 0
add0 61
law 1016
+ 1 0
= 1013 1018
refl 964
law 1020
subst 1019 56 61 937 1021
subst 1014 1015 61 1017 1022
subst 1014 61 56 940 1023
subst 1014 56 17 531 1024
mp 965 1012 1025
intro 1026
mp 968 1005 1027
mp 408 858 1028
intro 1029
intro 1030
imp 878 80
imp 555 585
imp 1033 80
imp 1034 590
spec 234 17 531
spec 1035 5 1036
spec 392 1 531
mp 221 1038 531
intro 1039
mp 394 879 1040
intro 1041
mp 1032 1037 1042
mp 400 1031 1043
intro 1044
mp 221 1045 933
intro 1046
mp 412 1047 925
intro 1048
gen 1049
gen 1050
gen 1051
mp 422 963 1052
intro 1053
imp 341 391
imp 844 1055
* 113 1
= 1057 17
imp 1058 80
all 1059
imp 1060 80
imp 554 168
= 288 17
imp 1063 80
imp 286 1064
imp 1065 80
imp 1066 80
all 1067
imp 1068 80
imp 973 1069
imp 1070 80
imp 1062 1071
imp 1072 80
= 362 5
imp 1073 1074
imp 1061 1075
all 1076
spec 381 5 531
spec 1077 17 1078
spec 1056 1 1079
mp 394 531 531
intro 1081
intro 1082
mp 878 531 1083
intro 1084
dne 1085
mp 394 1080 1086
mp 408 531 531
intro 1088
intro 1089
mp 410 531 1090
intro 1091
dne 1092
mp 408 1087 1093
mp 221 885 1094
intro 1095
intro 1096
imp 590 1034
spec 237 17 531
spec 1098 5 1099
mp 400 1100 531
mp 1032 1097 1101
intro 1102
mp 410 531 860
intro 1104
dne 1105
mp 400 1103 1106
intro 1107
gen 1108
gen 1109
gen 1110
mp 418 1054 1111
intro 1112
= 134 17
= 132 1
= 132 1057
= 288 98
imp 1117 80
imp 286 1118
imp 1119 80
imp 1120 80
all 1121
imp 1122 80
imp 973 1123
imp 1124 80
imp 1062 1125
imp 1126 80
= 133 98
imp 1128 80
imp 286 1129
imp 1130 80
imp 1131 80
all 1132
imp 1133 80
imp 973 1134
imp 1135 80
imp 969 1136
imp 1137 80
imp 568 306
= 199 250
imp 1140 80
all 1141
imp 1142 80
= 7 987
imp 1144 80
all 1145
imp 1146 80
* 250 98
+ 1148 1
= 1149 113
imp 1150 80
imp 1147 1151
imp 1152 80
imp 1153 80
all 1154
imp 1155 80
imp 1143 1156
imp 1157 80
imp 1139 1158
imp 1159 80
imp 568 168
* 250 5
+ 1162 1
= 1163 113
imp 1164 80
imp 1147 1165
imp 1166 80
imp 1167 80
all 1168
imp 1169 80
imp 1143 1170
imp 1171 80
imp 1161 1172
imp 1173 80
imp 1174 294
imp 1160 1175
= 250 0
imp 1177 219
= 199 987
imp 1179 80
all 1180
imp 1181 80
v n7
= 7 1183
imp 1184 80
all 1185
imp 1186 80
* 987 17
+ 1188 1
= 1189 250
imp 1190 80
imp 1187 1191
imp 1192 80
imp 1193 80
all 1194
imp 1195 80
imp 1182 1196
imp 1197 80
imp 1178 1198
imp 1199 80
imp 1177 168
* 987 5
+ 1202 1
= 1203 250
imp 1204 80
imp 1187 1205
imp 1206 80
imp 1207 80
all 1208
imp 1209 80
imp 1182 1210
imp 1211 80
imp 1201 1212
imp 1213 80
imp 1214 90
imp 1200 1215
all 1216
= 330 987
imp 1218 80
imp 315 1219
imp 1220 80
imp 1221 80
all 1222
imp 1223 80
imp 311 1224
imp 1225 80
imp 329 1226
imp 1227 80
imp 1228 90
imp 998 1229
all 1230
all 1231
spec 346 17 531
spec 1232 98 1233
spec 1217 5 1234
spec 1176 1 1235
mp 1138 1236 531
+ 362 0
= 1238 17
imp 1239 80
imp 973 1240
imp 1241 80
imp 568 219
* 250 17
+ 1244 1
= 1245 113
imp 1246 80
imp 1147 1247
imp 1248 80
imp 1249 80
all 1250
imp 1251 80
imp 1143 1252
imp 1253 80
imp 1243 1254
imp 1255 80
imp 1120 1256
imp 1167 1200
all 1258
spec 1001 98 1002
spec 1259 1 1260
spec 1257 0 1261
= 0 98
imp 1263 80
= 2 113
imp 1265 80
all 1266
imp 1267 80
= 0 1
imp 1269 80
imp 1270 203
imp 88 1271
spec 187 0 531
spec 1272 98 1273
spec 88 98 531
mp 1268 1274 1275
refl 0
law 1277
subst 168 0 98 531 1278
mp 554 531 1279
intro 1280
mp 1264 1276 1281
mp 973 531 1282
+ 287 0
= 1284 1
* 1 98
= 1 287
* 1 113
= 1057 1288
spec 63 98 531
spec 1289 1 1290
refl 362
law 1292
subst 1287 362 1286 1291 1293
+ 1286 0
add0 1286
law 1296
= 1284 1018
refl 1238
law 1299
subst 1298 362 1286 1291 1300
subst 1285 1295 1286 1297 1301
subst 1285 1286 362 1294 1302
subst 1285 362 17 531 1303
mp 1239 1283 1304
intro 1305
mp 1242 1262 1306
mp 1127 1237 1307
refl 134
law 1309
subst 1116 5 1 1308 1310
subst 1115 362 17 531 1311
mp 1114 531 1312
intro 1313
* 0 5
* 0 17
= 1316 1
= 1315 1
= 1315 61
= 1 113
refl 98
law 1321
subst 1320 98 0 531 1322
refl 48
law 1324
subst 1319 0 98 1323 1325
subst 1318 362 17 531 1326
= 1 1315
spec 49 1 531
subst 1328 48 0 1329 1325
spec 49 5 531
subst 1317 0 48 1330 1331
subst 1317 48 17 1327 1332
= 132 556
subst 1334 98 0 531 1310
subst 1115 1315 17 1333 1335
mp 1114 531 1336
intro 1337
mp 555 1314 1338
intro 1339
dne 1340
mp 1114 531 1341
intro 1342
gen 1343
mp 365 531 1344
intro 1345
dne 1346
intro 1347
intro 1348
gen 1349
gen 1350
gen 1351
mp 382 1113 1352
intro 1353
= 0 17
imp 203 1270
spec 166 0 531
spec 1356 17 1357
= 199 6
imp 1359 80
all 1360
imp 1361 80
= 199 145
imp 1363 80
all 1364
imp 1365 80
imp 163 203
imp 1366 1367
imp 94 203
imp 386 1369
all 1370
spec 111 51 531
spec 1371 170 1372
spec 1368 17 1373
imp 88 1362
spec 152 0 531
spec 1375 1 1376
spec 88 1 531
mp 88 1377 1378
mp 1362 1374 1379
mp 351 531 531
intro 1381
intro 1382
mp 355 531 1383
intro 1384
dne 1385
mp 351 1380 1386
mp 311 1358 1387
= 1 98
refl 17
law 1390
subst 1389 17 0 531 1391
mp 1355 1388 1392
intro 1393
dne 1394
intro 1395
mp 307 531 1396
spec 322 1 531
mp 356 1398 531
intro 1399
intro 1400
mp 325 1397 1401
intro 1402
intro 1403
gen 1404
gen 1405
gen 1406
gen 1407
mp 361 1354 1408
intro 1409
mp 325 531 531
intro 1411
intro 1412
mp 327 531 1413
intro 1414
dne 1415
imp 1355 80
= 2 98
imp 1418 80
all 1419
imp 1420 80
spec 1272 17 1273
spec 88 17 531
mp 1421 1422 1423
subst 168 0 17 531 1278
mp 306 531 1425
intro 1426
mp 1417 1424 1427
mp 311 1416 1428
mp 981 531 531
intro 1430
intro 1431
mp 983 531 1432
intro 1433
dne 1434
mp 973 1435 1282
= 98 17
imp 1437 164
= 146 250
imp 1439 80
all 1440
imp 1441 80
+ 277 5
= 1443 250
imp 1444 80
imp 1442 1445
imp 1446 80
= 272 987
imp 1448 80
all 1449
imp 1450 80
* 250 113
+ 1452 17
= 1453 987
imp 1454 80
imp 1451 1455
imp 1456 80
= 1149 987
imp 1458 80
imp 1147 1459
imp 1460 80
= 113 98
imp 1462 295
imp 1463 80
imp 1461 1464
imp 1457 1465
= 249 1183
imp 1467 80
all 1468
imp 1469 80
* 987 250
+ 1471 98
= 1472 1183
imp 1473 80
imp 1470 1474
imp 1475 80
= 1203 1183
imp 1477 80
imp 1187 1478
imp 1479 80
= 250 5
= 98 1
imp 1482 80
imp 1481 1483
imp 1484 80
imp 1480 1485
imp 1476 1486
all 1487
v n8
= 272 1489
imp 1490 80
all 1491
imp 1492 80
* 1183 987
+ 1494 17
= 1495 1489
imp 1496 80
imp 1493 1497
imp 1498 80
= 7 1489
imp 1500 80
all 1501
imp 1502 80
* 1183 5
+ 1504 1
= 1505 1489
imp 1506 80
imp 1503 1507
imp 1508 80
= 987 5
imp 1510 295
imp 1511 80
imp 1509 1512
imp 1499 1513
all 1514
all 1515
v n9
= 272 1517
imp 1518 80
all 1519
imp 1520 80
* 1489 98
+ 1522 17
= 1523 1517
imp 1524 80
imp 1521 1525
imp 1526 80
= 7 1517
imp 1528 80
all 1529
imp 1530 80
* 1489 5
+ 1532 1
= 1533 1517
imp 1534 80
imp 1531 1535
imp 1536 80
imp 1537 297
imp 1527 1538
all 1539
all 1540
all 1541
v n10
= 278 1543
imp 1544 80
imp 276 1545
imp 1546 80
= 288 1543
imp 1548 80
imp 286 1549
imp 1550 80
imp 1551 297
imp 1547 1552
all 1553
all 1554
all 1555
all 1556
spec 304 250 531
spec 1557 113 1558
spec 1542 98 1559
spec 1516 5 1560
spec 1488 17 1561
spec 1466 1 1562
mp 1447 1563 531
mp 977 1564 531
mp 1437 531 531
intro 1566
intro 1567
mp 1438 1565 1568
intro 1569
dne 1570
intro 1571
mp 974 531 531
intro 1573
intro 1574
mp 976 531 1575
intro 1576
dne 1577
mp 974 1572 1578
intro 1579
mp 286 531 531
intro 1581
intro 1582
mp 976 531 1583
intro 1584
dne 1585
mp 286 1580 1586
intro 1587
mp 977 1588 531
mp 1437 531 1589
intro 1590
gen 1591
mp 979 1436 1592
intro 1593
dne 1594
intro 1595
mp 318 531 531
intro 1597
intro 1598
mp 320 531 1599
intro 1600
dne 1601
mp 318 1596 1602
intro 1603
mp 315 531 531
intro 1605
intro 1606
mp 320 531 1607
intro 1608
dne 1609
mp 315 1604 1610
intro 1611
mp 321 1612 531
mp 37 531 1613
intro 1614
gen 1615
mp 323 1429 1616
intro 1617
dne 1618
mp 90 531 1619
intro 1620
= 1 5
mp 329 531 531
intro 1623
intro 1624
mp 340 531 1625
intro 1626
dne 1627
mp 306 1628 531
refl 1
law 1630
subst 1622 1 0 1629 1631
mp 307 531 531
intro 1633
intro 1634
mp 327 531 1635
intro 1636
dne 1637
mp 306 1638 531
subst 294 0 1 1632 1639
mp 90 531 1640
intro 1641
mp 412 1621 1642
intro 1643
dne 1644
intro 1645
intro 1646
gen 1647
gen 1648
gen 1649
gen 1650
mp 347 1410 1651
intro 1652
= 250 170
imp 1654 80
all 1655
spec 239 113 531
= 199 271
imp 1658 80
all 1659
imp 1660 80
= 199 248
imp 1662 80
all 1663
imp 1664 80
= 249 5
imp 1666 80
all 1667
imp 1668 80
imp 1669 203
imp 1665 1670
spec 1371 145 1372
spec 1671 113 1672
spec 1375 17 1376
mp 1421 1674 1423
mp 1661 1673 1675
mp 276 531 531
intro 1677
intro 1678
mp 281 531 1679
intro 1680
dne 1681
mp 276 1676 1682
mp 1143 1657 1683
= 113 17
imp 293 80
imp 1685 1686
imp 1687 80
= 249 6
imp 1689 80
all 1690
imp 1691 80
* 170 113
+ 1693 98
= 1694 987
imp 1695 80
imp 1692 1696
imp 1697 80
* 170 17
+ 1699 5
= 1700 987
imp 1701 80
imp 150 1702
imp 1703 80
= 99 250
imp 1705 80
all 1706
imp 1707 80
+ 250 1
= 1709 98
imp 1710 80
all 1711
imp 1712 80
+ 987 1
= 1714 5
imp 1715 80
all 1716
imp 1717 80
= 8 987
imp 1719 80
all 1720
imp 1721 80
= 250 1
imp 1722 1723
imp 1718 1724
spec 191 113 531
spec 1725 17 1726
= 272 145
imp 1728 80
all 1729
imp 1730 80
* 6 98
+ 1732 17
= 1733 1183
+ 55 113
= 1735 1183
imp 1736 580
imp 1734 1737
imp 1731 1738
= 249 271
imp 1740 80
all 1741
imp 1742 80
* 145 5
+ 1744 98
= 1745 1489
* 145 1
+ 1747 250
= 1748 1489
imp 1749 181
imp 1746 1750
imp 1743 1751
all 1752
+ 251 1
= 1754 248
imp 1755 80
all 1756
imp 1757 80
* 271 5
+ 1759 113
= 1760 1517
* 271 1
+ 1762 17
= 1763 1517
imp 1764 181
imp 1761 1765
imp 1758 1766
all 1767
all 1768
= 257 1543
= 260 1543
imp 1771 181
imp 1770 1772
imp 255 1773
all 1774
all 1775
all 1776
v n11
= 257 1778
= 260 1778
imp 1780 181
imp 1779 1781
imp 255 1782
all 1783
all 1784
all 1785
all 1786
spec 269 987 531
spec 1787 1 1788
spec 1777 5 1789
spec 1769 98 1790
spec 1753 17 1791
spec 1739 113 1792
mp 150 1793 531
mp 1701 1794 531
mp 1695 1795 531
mp 1713 1727 1796
= 1754 145
imp 1798 80
all 1799
imp 1800 80
* 6 250
+ 1802 113
= 1803 1183
+ 55 17
= 1805 1183
imp 1806 1722
imp 1804 1807
imp 1801 1808
s 987
+ 1810 1
= 1811 271
imp 1812 80
all 1813
imp 1814 80
+ 1744 250
= 1816 1489
+ 1747 98
= 1818 1489
imp 1819 181
imp 1817 1820
imp 1815 1821
all 1822
s 1183
+ 1824 1
= 1825 248
imp 1826 80
all 1827
imp 1828 80
+ 1759 987
= 1830 1517
imp 1831 1765
imp 1829 1832
all 1833
all 1834
spec 1777 98 1789
spec 1835 5 1836
spec 1823 113 1837
spec 1809 17 1838
mp 1692 1839 531
mp 1695 1840 531
mp 1701 1841 531
mp 1708 1797 1842
mp 1685 531 1843
+ 1693 5
= 1694 1845
+ 1 113
= 1847 42
imp 1848 1685
+ 1 250
= 1850 13
imp 1851 1481
all 1852
spec 46 98 531
spec 1853 5 1854
spec 1849 1693 1855
= 1803 1
= 1183 1
= 1733 1805
= 1 250
refl 113
law 1861
subst 1860 113 17 1843 1862
refl 1700
law 1864
subst 1859 17 113 1863 1865
= 1 1733
subst 1867 1700 987 531 1865
subst 1858 1700 1845 1866 1868
subst 1857 987 1845 1869 531
mp 1846 1856 1870
mp 293 1844 1871
intro 1872
intro 1873
mp 1701 531 531
intro 1875
intro 1876
mp 1703 531 1877
intro 1878
dne 1879
mp 1701 1874 1880
intro 1881
mp 150 531 531
intro 1883
intro 1884
mp 1703 531 1885
intro 1886
dne 1887
mp 150 1882 1888
intro 1889
= 272 5
imp 1891 80
all 1892
imp 1893 80
+ 1286 17
= 1895 1183
imp 1896 80
imp 1894 1897
imp 1898 80
subst 1899 250 170 531 531
mp 1704 1890 1900
intro 1901
mp 1695 531 531
intro 1903
intro 1904
mp 1697 531 1905
intro 1906
dne 1907
mp 1695 1902 1908
intro 1909
mp 1692 531 531
intro 1911
intro 1912
mp 1697 531 1913
intro 1914
dne 1915
mp 1692 1910 1916
intro 1917
= 1754 5
imp 1919 80
all 1920
imp 1921 80
* 1 250
+ 1923 113
= 1924 1183
imp 1925 80
imp 1922 1926
imp 1927 80
subst 1928 250 170 531 531
mp 1698 1918 1929
mp 1688 531 1930
intro 1931
gen 1932
mp 1656 1684 1933
intro 1934
dne 1935
intro 1936
intro 1937
gen 1938
gen 1939
gen 1940
gen 1941
gen 1942
gen 1943
mp 305 1653 1944
intro 1945
* 251 17
+ 1947 113
s 1948
+ 1949 1
= 1950 1948
imp 1951 80
all 1952
imp 1953 80
spec 158 257 531
* 251 5
+ 1956 98
+ 1957 1
= 1958 1948
imp 1959 80
all 1960
imp 1961 80
= 1950 1957
imp 1963 80
all 1964
imp 1965 80
* 1810 98
+ 1967 250
s 1968
+ 1969 1
* 1810 17
+ 1971 113
= 1970 1972
imp 1973 80
all 1974
imp 1975 80
+ 1972 1
= 1977 5
imp 1978 80
all 1979
imp 1980 80
= 1970 5
imp 1982 80
all 1983
imp 1984 80
imp 1981 1985
imp 1976 1986
* 1824 113
+ 1988 987
s 1989
+ 1990 1
= 1991 17
imp 1992 80
all 1993
imp 1994 80
= 1991 5
imp 1996 80
all 1997
imp 1998 80
imp 94 1999
imp 1995 2000
all 2001
s 257
spec 111 2003 531
spec 2002 260 2004
spec 1987 257 2005
+ 1947 251
+ 2007 1
= 2008 1957
imp 2009 80
all 2010
imp 2011 80
= 1950 2007
imp 2013 80
all 2014
imp 2015 80
+ 1967 1810
= 1970 2017
imp 2018 80
all 2019
imp 2020 80
+ 2017 1
= 2022 5
imp 2023 80
all 2024
imp 2025 80
imp 2026 1985
imp 2021 2027
+ 256 248
spec 2002 2029 2004
spec 2028 260 2030
+ 1947 248
+ 2032 1
= 2033 2007
imp 2034 80
all 2035
imp 2036 80
= 1950 2032
imp 2038 80
all 2039
imp 2040 80
+ 1967 251
= 1970 2042
imp 2043 80
all 2044
imp 2045 80
+ 2042 1
= 2047 5
imp 2048 80
all 2049
imp 2050 80
imp 2051 1985
imp 2046 2052
+ 256 271
spec 2002 2054 2004
spec 2053 2029 2055
= 2003 2054
= 1949 1
imp 2058 1985
spec 96 2003 531
spec 2059 2054 2060
= 1 2032
addS 256 98
law 2063
refl 2054
law 2065
subst 2062 2054 2003 2064 2066
mp 2057 2061 2067
mp 2041 2056 2068
+ 1947 1
= 2070 1947
imp 2071 80
all 2072
imp 2073 80
+ 1967 1
= 2075 1967
imp 2076 80
all 2077
imp 2078 80
+ 1967 5
= 2047 2080
imp 2081 80
all 2082
imp 2083 80
imp 1922 2084
imp 2079 2085
+ 1988 1
= 2087 1988
imp 2088 80
all 2089
imp 2090 80
+ 1988 17
+ 2092 1
+ 1988 5
= 2093 2094
imp 2095 80
all 2096
imp 2097 80
imp 94 2098
imp 2091 2099
all 2100
s 1489
* 2102 250
+ 2103 1
= 2104 98
imp 2105 80
all 2106
imp 2107 80
+ 2103 17
+ 2109 1
= 2110 121
imp 2111 80
all 2112
imp 2113 80
imp 94 2114
imp 2108 2115
all 2116
all 2117
spec 130 256 531
spec 2118 256 2119
spec 2101 271 2120
spec 2086 248 2121
spec 83 256 531
mp 2074 2122 2123
mp 255 2124 531
mp 2037 2069 2125
mp 2016 2031 2126
+ 1956 1
= 2128 1957
imp 2129 80
all 2130
imp 2131 80
= 2008 1956
imp 2133 80
all 2134
imp 2135 80
= 2022 1971
imp 2137 80
all 2138
imp 2139 80
+ 1971 1
= 2141 5
imp 2142 80
all 2143
imp 2144 80
imp 2145 2026
imp 2140 2146
+ 1988 1824
+ 2148 1
= 2149 17
imp 2150 80
all 2151
imp 2152 80
= 2149 5
imp 2154 80
all 2155
imp 2156 80
imp 94 2157
imp 2153 2158
all 2159
spec 111 2029 531
spec 2160 259 2161
spec 2147 260 2162
* 251 145
+ 2164 1
= 2165 1956
imp 2166 80
all 2167
imp 2168 80
= 2008 2164
imp 2170 80
all 2171
imp 2172 80
* 1810 271
= 2022 2174
imp 2175 80
all 2176
imp 2177 80
+ 2174 1
= 2179 5
imp 2180 80
all 2181
imp 2182 80
imp 2183 2026
imp 2178 2184
* 248 6
spec 2160 2186 2161
spec 2185 259 2187
= 2029 2186
= 2007 1
imp 2190 2026
spec 96 2029 531
spec 2191 2186 2192
= 1 2164
mulS 248 5
law 2195
refl 2186
law 2197
subst 2194 2186 2029 2196 2198
mp 2189 2193 2199
mp 2173 2188 2200
= 1754 251
imp 2202 80
all 2203
imp 2204 80
= 1811 1810
imp 2206 80
all 2207
imp 2208 80
* 1810 5
= 2179 2210
imp 2211 80
all 2212
imp 2213 80
imp 1894 2214
imp 2209 2215
= 1825 1824
imp 2217 80
all 2218
imp 2219 80
* 1824 17
+ 2221 1
* 1824 5
= 2222 2223
imp 2224 80
all 2225
imp 2226 80
imp 94 2227
imp 2220 2228
all 2229
+ 2102 1
= 2231 98
imp 2232 80
all 2233
imp 2234 80
* 2102 17
+ 2236 1
= 2237 134
imp 2238 80
all 2239
imp 2240 80
imp 94 2241
imp 2235 2242
all 2243
all 2244
spec 143 248 531
spec 2245 248 2246
spec 2230 6 2247
spec 2216 1 2248
spec 83 248 531
mp 2205 2249 2250
mp 163 2251 531
mp 2169 2201 2252
mp 2136 2163 2253
= 260 260
spec 2130 17 531
refl 260
law 2257
mp 2255 2256 2258
intro 2259
mp 2132 2254 2260
mp 2012 2127 2261
mp 1966 2006 2262
= 260 257
= 1957 1
imp 2265 1981
spec 96 260 531
spec 2266 257 2267
= 1 1948
refl 257
law 2270
subst 2269 257 250 531 2271
subst 2265 250 257 2272 531
mp 2264 2268 2273
mp 1962 2263 2274
mp 1954 1955 2275
intro 2276
imp 181 80
spec 246 1 531
spec 245 5 2279
mp 2278 2280 531
mp 163 2277 2281
intro 2282
dne 2283
intro 2284
intro 2285
intro 2286
gen 2287
gen 2288
gen 2289
gen 2290
gen 2291
gen 2292
mp 270 1946 2293
intro 2294
imp 1622 80
spec 187 1 531
spec 186 5 2297
imp 107 80
imp 2299 440
spec 183 5 531
spec 2300 1 2301
mp 177 2302 531
mp 181 2298 2303
imp 294 107
spec 96 5 531
spec 2305 1 2306
subst 1622 1 5 531 1631
mp 90 2307 2308
mp 94 531 2309
intro 2310
mp 2296 2304 2311
intro 2312
gen 2313
gen 2314
mp 247 2295 2315
intro 2316
spec 175 1 531
spec 1356 1 1357
mp 203 2319 531
subst 1622 1 0 531 1631
mp 1269 2320 2321
intro 2322
mp 169 2318 2323
intro 2324
gen 2325
mp 240 2317 2326
intro 2327
= 199 0
imp 2329 80
all 2330
imp 2331 80
spec 158 0 531
= 8 0
imp 2334 80
all 2335
imp 2336 80
spec 1371 1 1372
spec 1370 0 2338
mp 203 531 531
intro 2340
intro 2341
mp 231 531 2342
intro 2343
dne 2344
mp 203 2339 2345
mp 229 531 531
intro 2347
intro 2348
mp 231 531 2349
intro 2350
dne 2351
mp 181 531 531
intro 2353
intro 2354
mp 228 2352 2355
intro 2356
dne 2357
subst 94 5 0 531 2358
mp 2337 2346 2359
mp 2332 2333 2360
intro 2361
mp 220 531 2362
mp 228 2352 874
intro 2364
dne 2365
mp 224 2363 2366
intro 2367
intro 2368
gen 2369
gen 2370
mp 238 2328 2371
intro 2372
spec 1272 1 1273
mp 88 2374 1378
= 48 17
imp 2376 80
all 2377
imp 2378 80
spec 197 5 531
subst 444 1 0 531 531
mp 2379 2380 2381
mp 219 531 2382
intro 2383
subst 168 0 1 531 1278
mp 168 2384 2385
intro 2386
mp 1270 2375 2387
mp 203 531 2388
spec 217 1 531
spec 216 5 2390
mp 224 2391 531
mp 220 2392 531
mp 181 531 2393
mp 224 2394 531
intro 2395
mp 229 2389 2396
intro 2397
intro 2398
mp 224 2399 877
intro 2400
mp 220 531 531
intro 2402
intro 2403
mp 226 531 2404
intro 2405
dne 2406
mp 220 2401 2407
intro 2408
gen 2409
gen 2410
mp 235 2373 2411
intro 2412
all 368
imp 2414 80
= 99 134
imp 2416 80
all 2417
imp 2418 80
= 114 132
imp 2420 80
all 2421
imp 2422 80
= 133 5
imp 2424 80
all 2425
imp 2426 80
= 114 5
imp 2428 80
all 2429
imp 2430 80
imp 2427 2431
imp 2423 2432
= 1709 17
imp 2434 80
all 2435
imp 2436 80
= 1709 5
imp 2438 80
all 2439
imp 2440 80
imp 94 2441
imp 2437 2442
all 2443
spec 111 17 531
spec 2444 67 2445
spec 2433 5 2446
= 114 287
imp 2448 80
all 2449
imp 2450 80
imp 203 2451
spec 209 17 531
spec 2452 1 2453
mp 168 531 2385
intro 2455
mp 1270 2375 2456
mp 203 2454 2457
mp 2419 2447 2458
= 134 1
imp 2460 2427
spec 96 67 531
spec 2461 5 2462
mp 211 2463 531
mp 2415 2459 2464
intro 2465
* 17 0
mul0 17
law 2468
= 134 362
refl 67
law 2471
subst 2470 1 0 531 2472
subst 2460 2467 0 2469 2473
= 1 134
subst 2475 67 5 531 2472
subst 294 67 0 2474 2476
mp 219 531 2477
intro 2478
mp 169 2466 2479
mp 103 531 2480
intro 2481
gen 2482
mp 213 531 2483
intro 2484
dne 2485
intro 2486
intro 2487
gen 2488
gen 2489
mp 218 2413 2490
intro 2491
* 17 51
+ 2493 1
= 2494 66
imp 2495 80
all 2496
imp 2497 80
= 25 2493
imp 2499 80
all 2500
imp 2501 80
* 98 51
= 99 2503
imp 2504 80
all 2505
imp 2506 80
+ 2503 1
= 2508 5
imp 2509 80
all 2510
imp 2511 80
imp 2512 107
imp 2507 2513
= 114 17
imp 2515 80
all 2516
imp 2517 80
imp 94 2431
imp 2518 2519
all 2520
* 5 51
spec 111 5 531
spec 2521 2522 2523
spec 2514 56 2524
= 5 2522
spec 2305 2522 2306
= 1 2493
spec 53 5 531
refl 2522
law 2530
subst 2528 2522 5 2529 2531
mp 2526 2527 2532
mp 2502 2525 2533
= 25 17
imp 2535 80
all 2536
imp 2537 80
= 99 98
imp 2539 80
all 2540
imp 2541 80
= 2508 134
imp 2543 80
all 2544
imp 2545 80
imp 203 2546
imp 2542 2547
= 114 113
imp 2549 80
all 2550
imp 2551 80
= 133 287
imp 2553 80
all 2554
imp 2555 80
imp 94 2556
imp 2552 2557
all 2558
= 1245 134
imp 2560 80
all 2561
imp 2562 80
imp 94 2563
imp 1713 2564
all 2565
all 2566
spec 143 5 531
spec 2567 5 2568
spec 2559 51 2569
spec 2548 1 2570
spec 83 5 531
mp 2538 2571 2572
mp 203 2573 531
mp 2498 2534 2574
intro 2575
gen 2576
gen 2577
mp 210 2492 2578
intro 2579
subst 1328 48 5 531 1325
subst 294 48 0 1329 2581
mp 219 531 2582
intro 2583
gen 2584
mp 195 531 2585
intro 2586
dne 2587
intro 2588
gen 2589
mp 198 2580 2590
intro 2591
= 146 17
imp 2593 80
all 2594
imp 2595 80
spec 158 5 531
= 272 17
imp 2598 80
all 2599
imp 2600 80
imp 94 1894
imp 2601 2602
= 249 17
imp 2604 80
all 2605
imp 2606 80
imp 94 1669
imp 2607 2608
all 2609
spec 111 6 531
spec 2610 1 2611
spec 2603 5 2612
imp 295 1894
imp 107 2614
spec 187 5 531
spec 2615 1 2616
mp 94 2617 531
mp 164 2618 531
mp 163 2613 2619
mp 181 2620 531
mp 2596 2597 2621
intro 2622
dne 2623
intro 2624
intro 2625
gen 2626
gen 2627
mp 192 2592 2628
intro 2629
mp 169 2318 531
= 249 98
imp 2632 80
all 2633
imp 2634 80
spec 2633 1 531
+ 248 5
= 2637 1
= 1 119
refl 121
law 2640
subst 2639 121 17 531 2641
subst 1389 17 121 2642 1391
= 2637 114
= 1 17
refl 5
law 2646
subst 2645 5 170 531 2647
+ 1 98
+ 51 2649
+ 98 170
+ 113 6
= 1 2652
= 2652 1
+ 98 199
+ 51 5
+ 113 2656
= 2657 1
+ 51 99
+ 113 5
+ 51 2660
= 2661 199
= 114 1847
spec 15 98 531
spec 2663 1 2664
refl 2659
law 2666
subst 2662 99 2649 2665 2667
+ 113 199
+ 51 114
= 2669 2670
+ 250 8
+ 5 1709
= 2672 2673
all 2674
spec 34 98 531
spec 2675 51 2676
spec 2671 1 2677
subst 2658 2659 2650 2668 2678
= 2652 114
= 6 1
+ 1 51
spec 15 1 531
spec 14 51 2683
+ 5 51
= 1 2685
= 2685 1
s 1018
+ 5 0
s 2689
= 2690 170
add0 1
law 2692
refl 2688
law 2694
subst 2691 1018 1 2693 2695
addS 1 0
law 2697
subst 2687 2688 170 2696 2698
refl 2682
law 2700
subst 2686 2682 170 2699 2701
subst 2681 2682 199 2684 2702
refl 2651
law 2704
subst 2680 170 199 2703 2705
subst 2654 2655 2650 2679 2706
subst 2653 2651 2650 2707 2705
+ 51 98
+ 2709 1
+ 51 113
+ 2711 5
= 2712 1
+ 2711 1
= 2714 2670
+ 2656 1
+ 51 8
= 2716 2717
all 2718
spec 23 51 531
spec 2719 98 2720
spec 2715 1 2721
subst 2713 2659 2650 2668 2722
= 2637 13
= 248 1
+ 98 51
spec 2663 51 2664
+ 113 51
= 1 2728
= 2728 1
+ 98 0
s 2731
+ 113 0
s 2733
= 2734 170
add0 98
law 2736
refl 2732
law 2738
subst 2735 2731 98 2737 2739
addS 98 0
law 2741
subst 2730 2732 271 2740 2742
refl 2726
law 2744
subst 2729 2726 271 2743 2745
subst 2725 2726 2709 2727 2746
refl 272
law 2748
subst 2724 271 2709 2747 2749
subst 2638 2710 2650 2723 2750
subst 2638 2650 2651 2708 2751
subst 2644 170 5 2648 2752
subst 2638 121 17 2643 2753
mp 2598 2636 2754
intro 2755
mp 2635 531 2756
intro 2757
gen 2758
mp 173 2631 2759
intro 2760
dne 2761
mp 2601 531 2762
intro 2763
= 98 99
= 1 2731
+ 17 0
add0 17
law 2768
refl 2767
law 2770
subst 2766 2767 17 2769 2771
subst 2765 0 1 2321 2772
subst 1482 25 5 531 2773
mp 37 531 2774
intro 2775
dne 2776
mp 2601 531 2777
intro 2778
mp 169 2764 2779
intro 2780
dne 2781
mp 2601 531 2782
intro 2783
gen 2784
mp 93 531 2785
intro 2786
dne 2787
intro 2788
intro 2789
gen 2790
gen 2791
mp 188 2630 2792
intro 2793
imp 163 80
= 8 145
imp 2796 80
all 2797
imp 2798 80
imp 2795 2799
all 2800
imp 183 2801
all 2802
imp 88 80
imp 2804 2337
all 2805
ind 183
mp 88 531 1378
intro 2808
dne 2809
intro 2810
gen 2811
mp 2806 2807 2812
= 25 271
imp 2814 80
all 2815
imp 2816 80
= 8 248
imp 2818 80
all 2819
imp 2820 80
spec 152 1 531
spec 151 17 2822
imp 2431 80
imp 2824 580
spec 2825 1 531
imp 2431 1692
spec 152 17 531
spec 2827 1 2828
mp 107 2829 531
subst 1669 170 5 2648 2830
mp 2601 531 2831
intro 2832
mp 2299 2826 2833
mp 440 2823 2834
subst 2821 170 5 2648 2835
mp 2817 531 2836
intro 2837
gen 2838
mp 173 2631 2839
intro 2840
dne 2841
mp 2799 531 2842
intro 2843
= 8 271
imp 2845 80
all 2846
imp 2847 80
spec 88 6 531
subst 2848 0 1 2321 2849
mp 2799 531 2850
intro 2851
mp 169 2844 2852
intro 2853
dne 2854
intro 2855
gen 2856
intro 2857
gen 2858
mp 2803 2813 2859
mp 184 2794 2860
intro 2861
= 170 0
imp 2863 80
= 6 170
imp 2865 80
all 2866
imp 2867 80
imp 2864 2868
imp 175 2869
all 2870
= 0 0
imp 2872 80
= 0 170
imp 2874 80
all 2875
imp 2876 80
imp 2873 2877
ind 175
mp 2872 531 1278
intro 2880
dne 2881
intro 2882
mp 2878 2879 2883
= 170 170
spec 2866 1 531
refl 170
law 2887
mp 2885 2886 2888
intro 2889
intro 2890
intro 2891
gen 2892
mp 2871 2884 2893
mp 176 2862 2894
intro 2895
mp 163 2613 531
spec 96 1 531
spec 95 5 2898
subst 2645 5 1 531 2647
mp 1622 2899 2900
mp 181 2897 2901
mp 2596 2597 2902
intro 2903
intro 2904
gen 2905
gen 2906
mp 167 2896 2907
intro 2908
nz 1
law 2910
+ 5 170
= 2912 2689
+ 1 6
= 2914 1018
= 6 0
imp 2915 2916
+ 1 145
= 2918 13
= 145 5
imp 2919 2920
all 2921
spec 46 170 531
spec 2922 0 2923
spec 2917 5 2924
+ 17 6
= 2926 1
+ 145 5
= 2928 1
= 1 2767
add0 5
law 2931
refl 2689
law 2933
subst 2930 2689 5 2932 2934
subst 2929 5 2689 2935 531
+ 51 13
= 1 2928
+ 51 17
+ 2939 5
= 2940 1
+ 51 18
= 2942 199
= 25 42
spec 15 5 531
spec 2944 1 2945
refl 2717
law 2947
subst 2943 8 13 2946 2948
+ 2939 1
+ 51 25
= 2950 2951
spec 2719 5 2720
spec 2952 1 2953
subst 2941 2717 2937 2949 2954
= 2928 13
= 145 1
spec 2944 51 2945
+ 17 51
= 1 2959
= 2959 1
s 2767
= 2962 170
refl 2690
law 2964
subst 2963 2689 5 2932 2965
addS 5 0
law 2967
subst 2961 2690 6 2966 2968
refl 2685
law 2970
subst 2960 2685 6 2969 2971
subst 2957 2685 2656 2958 2972
refl 7
law 2974
subst 2956 6 2656 2973 2975
subst 2929 2716 2937 2955 2976
subst 2938 7 2937 2977 2975
+ 5 199
+ 17 2656
= 2980 1
+ 17 199
= 2982 2951
+ 98 8
+ 5 99
= 2984 2985
all 2986
spec 34 5 531
spec 2987 51 2988
spec 2983 1 2989
subst 2981 2717 2937 2949 2990
= 2926 25
refl 2912
law 2993
subst 2992 170 199 2703 2994
subst 2927 2979 2937 2991 2995
subst 2927 2937 7 2978 2996
subst 2927 7 2689 2936 2997
mp 2913 2925 2998
mp 2863 2911 2999
mp 80 531 3000
intro 3001
gen 3002
mp 156 531 3003
intro 3004
dne 3005
intro 3006
gen 3007
mp 159 2909 3008
intro 3009
spec 1729 1 531
+ 271 5
= 3012 170
= 1 121
refl 25
law 3015
subst 3014 25 5 531 3016
subst 2645 5 25 3017 2647
= 3012 1
+ 51 42
s 25
s 121
= 1 3022
= 3022 1
+ 42 51
+ 5 98
+ 3026 51
= 3027 1
+ 1 2939
= 2979 2717
spec 34 1 531
spec 33 51 3031
spec 3030 17 3032
+ 1 2959
+ 5 2726
= 3035 8
= 99 2649
spec 15 17 531
spec 3037 51 3038
refl 3034
law 3040
subst 3036 2959 2939 3039 3041
+ 3026 1
= 3043 2985
spec 23 1 531
spec 22 17 3045
spec 3044 51 3046
subst 3028 3034 3029 3042 3047
subst 3028 3029 3020 3033 3048
s 42
= 1 3027
+ 42 0
s 3052
+ 3026 0
s 3054
= 3055 170
add0 42
law 3057
refl 3053
law 3059
subst 3056 3052 42 3058 3060
addS 42 0
law 3062
subst 3028 3053 3050 3061 3063
refl 3025
law 3065
subst 3051 3025 3050 3064 3066
= 3022 170
spec 3037 1 3038
refl 3021
law 3070
subst 3068 25 42 3069 3071
subst 3024 3050 3025 3067 3072
subst 3024 3025 3020 3049 3073
subst 3023 3021 3020 3074 3071
+ 2709 5
= 3076 1
+ 51 121
= 3078 199
refl 2951
law 3080
subst 3079 25 42 3069 3081
= 2710 2659
spec 2719 17 2720
spec 3083 1 3084
subst 3077 2951 3020 3082 3085
= 3012 13
= 271 1
= 1 2726
= 2726 1
= 2732 170
refl 2962
law 3092
subst 3091 2767 17 2769 3093
addS 17 0
law 3095
subst 3090 2962 145 3094 3096
refl 2959
law 3098
subst 3089 2959 145 3097 3099
subst 3088 2959 2939 3039 3100
refl 146
law 3102
subst 3087 145 2939 3101 3103
subst 3019 2950 3020 3086 3104
subst 3019 3020 3021 3075 3105
subst 3013 25 5 3018 3106
mp 147 3011 3107
intro 3108
mp 1731 531 3109
intro 3110
gen 3111
mp 93 531 3112
intro 3113
dne 3114
intro 3115
gen 3116
gen 3117
mp 153 3010 3118
intro 3119
= 1149 132
imp 3121 80
all 3122
imp 3123 80
* 987 113
+ 3125 1
= 3126 1148
imp 3127 80
all 3128
imp 3129 80
+ 705 1057
+ 1148 3131
= 3132 132
spec 3128 3131 531
* 17 113
+ 3135 61
+ 3125 3136
= 3137 1286
+ 250 5
+ 987 17
= 1 3140
refl 3139
law 3142
subst 3141 3139 113 531 3143
subst 1860 113 3139 3144 1862
* 3140 5
+ 3135 3146
+ 3125 3147
* 3140 1
= 3148 3149
= 1 2660
refl 99
law 3152
subst 3151 99 17 531 3153
subst 1389 17 99 3154 1391
= 3148 1
* 98 250
+ 705 3157
+ 1923 3158
+ 61 3159
* 3139 99
* 3140 2660
= 1 3162
= 3162 1
+ 5 250
* 3165 2649
+ 17 987
+ 5 113
* 3167 3168
= 3169 1
+ 61 705
+ 1923 3157
+ 3171 3172
+ 452 3135
* 5 987
* 113 987
+ 3175 3176
+ 3174 3177
= 3178 1
+ 705 3172
+ 61 3180
+ 3135 3177
+ 452 3182
= 3183 453
+ 3175 1
+ 3135 3185
+ 3135 1
+ 3175 3187
= 3186 3188
+ 3157 8
+ 3157 1
+ 5 3191
= 3190 3192
all 3193
spec 34 705 531
spec 3194 1923 3195
spec 3189 3157 3196
refl 3181
law 3198
subst 3184 3180 3159 3197 3199
+ 3174 1
+ 452 3187
= 3201 3202
* 17 98
+ 3204 5
+ 3205 1
+ 3204 8
= 3206 3207
all 3208
spec 23 61 531
spec 3209 705 3210
spec 3203 3172 3211
subst 3179 3181 3160 3200 3212
* 5 2649
* 250 2649
+ 3214 3215
* 17 3168
* 987 3168
+ 3217 3218
= 3219 1
+ 3171 3215
+ 3174 3218
= 3222 3201
= 3218 1
* 250 1
+ 3225 1148
+ 1202 3125
= 3227 1
+ 1923 1148
+ 3175 3125
= 3230 3185
* 987 1
* 1 987
= 3232 3233
spec 63 250 531
spec 3234 98 3235
refl 3229
law 3237
subst 3231 1148 3157 3236 3238
+ 1 3125
= 3227 3240
spec 3234 1 3235
refl 3226
law 3243
subst 3241 3225 1923 3242 3244
subst 3228 3229 3172 3239 3245
* 987 8
+ 1202 3232
= 3247 3248
* 1183 8
* 1183 1
+ 1504 3251
= 3250 3252
all 3253
spec 71 250 531
spec 3254 1 3255
spec 3249 98 3256
subst 3224 3226 3172 3246 3257
refl 3221
law 3259
subst 3223 3215 3172 3258 3260
+ 1 3218
= 3219 3262
= 3217 1
+ 56 705
+ 66 3135
+ 1 3135
= 3266 3267
refl 3265
law 3269
subst 3268 56 61 937 3270
* 98 8
+ 134 362
= 3272 3273
all 3274
spec 71 5 531
spec 3275 1 3276
spec 69 98 3277
subst 3264 3265 3171 3271 3278
refl 3216
law 3280
subst 3263 3214 3171 3279 3281
subst 3220 3221 3173 3261 3282
* 3167 1
+ 67 3232
= 3284 3285
* 121 1
+ 362 56
= 3287 3288
all 3289
spec 77 5 531
spec 3290 250 3291
spec 3286 2649 3292
subst 3170 3216 3173 3283 3293
subst 3170 3173 3160 3213 3294
* 3165 99
* 3167 2660
= 3297 3284
refl 3296
law 3299
subst 3298 99 2649 2665 3300
* 1 2660
= 3162 3302
+ 1 987
= 1714 3304
spec 15 250 531
spec 3305 5 3306
refl 3161
law 3308
subst 3303 3139 3165 3307 3309
subst 3164 3296 3166 3301 3310
subst 3164 3166 3160 3295 3311
subst 3163 3161 3160 3312 3309
+ 1923 705
+ 61 3314
+ 3157 3315
+ 3175 3135
+ 452 3317
+ 3176 3318
= 3319 1
+ 3157 3314
+ 61 3321
+ 3176 3317
+ 452 3323
= 3324 453
= 3323 1
+ 3157 705
+ 1923 3327
+ 3176 3135
+ 3175 3329
= 3330 3185
+ 3176 1
+ 1 3176
= 3332 3333
spec 15 3157 531
spec 3334 705 3335
refl 3328
law 3337
subst 3331 3327 3158 3336 3338
+ 3176 3185
+ 3175 3332
= 3340 3341
* 250 1183
+ 3343 8
+ 3343 1
+ 5 3345
= 3344 3346
all 3347
spec 34 3157 531
spec 3348 1923 3349
spec 3342 705 3350
subst 3326 3328 3159 3339 3351
refl 3322
law 3353
subst 3325 3321 3159 3352 3354
+ 3176 453
+ 452 3332
= 3356 3357
spec 3348 61 3349
spec 3358 3314 3359
subst 3320 3322 3160 3355 3360
* 3139 1
+ 705 3362
+ 3157 3363
+ 3176 3147
= 3365 3332
= 3147 1
+ 61 1923
+ 705 3368
+ 452 3175
+ 3135 3370
= 3371 1
+ 705 1923
+ 61 3373
+ 3135 3175
+ 452 3375
= 3376 453
= 3187 3267
spec 15 705 531
spec 3378 1923 3379
refl 3374
law 3381
subst 3377 3373 3314 3380 3382
+ 3135 453
= 3384 3202
spec 3194 61 3195
spec 3385 1923 3386
subst 3372 3374 3315 3383 3387
= 3147 3187
= 3146 1
* 3165 1
* 3167 5
= 3392 1
+ 56 3225
+ 66 1202
= 3395 1
+ 61 3225
+ 452 1202
= 3398 453
refl 3397
law 3400
subst 3399 3225 1923 3242 3401
+ 1 1202
= 3395 3403
refl 3394
law 3405
subst 3404 56 61 937 3406
subst 3396 3397 3368 3402 3407
spec 3286 1 3292
subst 3393 3394 3368 3408 3409
= 3146 61
refl 3362
law 3412
subst 3411 3139 3165 3307 3413
subst 3390 3391 3368 3410 3414
refl 3363
law 3416
subst 3389 3362 3368 3415 3417
subst 3367 3369 3315 3388 3418
refl 3364
law 3420
subst 3366 3363 3315 3419 3421
+ 1 3147
= 3148 3423
+ 1148 3363
refl 3425
law 3426
subst 3424 1148 3157 3236 3427
subst 3156 3364 3316 3422 3428
subst 3156 3316 3160 3361 3429
subst 3156 3160 3161 3313 3430
subst 3150 99 17 3155 3431
subst 3138 3139 113 3145 3432
mp 3133 3134 3433
intro 3434
mp 3130 531 3435
intro 3436
gen 3437
mp 102 531 3438
intro 3439
dne 3440
mp 3124 531 3441
intro 3442
gen 3443
mp 117 531 3444
intro 3445
dne 3446
intro 3447
intro 3448
gen 3449
gen 3450
gen 3451
gen 3452
mp 144 3120 3453
intro 3454
+ 250 98
+ 3456 1
= 3457 119
imp 3458 80
all 3459
imp 3460 80
+ 987 113
+ 3462 1
= 3463 3456
imp 3464 80
all 3465
imp 3466 80
+ 3456 8
= 3468 119
spec 3465 8 531
+ 3462 18
= 3471 2649
+ 3140 1
= 3471 3473
= 3471 1
+ 98 250
+ 5 3476
+ 1 3477
+ 3139 99
+ 3140 2660
= 1 3480
= 3480 1
+ 3165 2649
+ 3167 3168
= 3484 1
+ 1 3476
+ 5 3486
spec 2987 1 2988
spec 32 3476 3488
+ 250 2649
+ 5 3490
+ 987 3168
+ 17 3492
= 3493 25
= 3492 1
+ 1 3456
+ 5 3462
= 3497 8
spec 3305 98 3306
refl 3496
law 3500
subst 3498 3456 3476 3499 3501
+ 987 8
+ 5 1714
= 3503 3504
+ 1183 8
+ 1183 1
+ 5 3507
= 3506 3508
all 3509
spec 34 250 531
spec 3510 1 3511
spec 3505 98 3512
subst 3495 3496 3486 3502 3513
refl 3491
law 3515
subst 3494 3490 3486 3514 3516
+ 3167 1
+ 17 1714
= 3518 3519
+ 121 1
= 3521 2984
all 3522
spec 23 5 531
spec 3523 250 3524
spec 3520 2649 3525
subst 3485 3491 3487 3517 3526
subst 3485 3487 3478 3489 3527
+ 3165 99
+ 3167 2660
= 3530 3518
refl 3529
law 3532
subst 3531 99 2649 2665 3533
+ 1 2660
= 3480 3535
refl 3479
law 3537
subst 3536 3139 3165 3307 3538
subst 3482 3529 3483 3534 3539
subst 3482 3483 3478 3528 3540
subst 3481 3479 3478 3541 3538
+ 3476 13
+ 113 987
+ 5 17
+ 3544 3545
= 3546 1
+ 1 3165
+ 98 3548
+ 5 3167
+ 113 3550
= 3551 1
+ 98 3165
+ 1 3553
+ 113 3167
+ 5 3555
= 3556 8
+ 113 25
+ 17 114
= 3558 3559
spec 2675 5 2676
spec 3560 250 3561
refl 3554
law 3563
subst 3557 3553 3477 3562 3564
+ 113 8
+ 5 114
= 3566 3567
spec 2675 1 2676
spec 3568 3165 3569
subst 3552 3554 3478 3565 3570
+ 250 13
+ 98 3572
+ 987 3545
+ 113 3574
= 3575 114
= 3574 1
+ 1 3139
+ 5 3140
= 3579 8
refl 3578
law 3581
subst 3580 3139 3165 3307 3582
spec 3505 5 3512
subst 3577 3578 3548 3583 3584
refl 3573
law 3586
subst 3576 3572 3548 3585 3587
+ 3544 1
+ 113 1714
= 3589 3590
+ 3139 1
= 3592 2672
all 3593
spec 23 98 531
spec 3594 250 3595
spec 3591 13 3596
subst 3547 3573 3549 3588 3597
subst 3547 3549 3478 3571 3598
+ 3476 8
+ 3544 18
= 3601 3589
refl 3600
law 3603
subst 3602 8 13 2946 3604
+ 1 18
= 3471 3606
refl 3468
law 3608
subst 3607 3456 3476 3499 3609
subst 3475 3600 3543 3605 3610
subst 3475 3543 3478 3599 3611
subst 3475 3478 3479 3542 3612
subst 3474 99 17 3155 3613
subst 3472 3139 113 3145 3614
mp 3469 3470 3615
intro 3616
mp 3467 531 3617
intro 3618
gen 3619
mp 102 531 3620
intro 3621
dne 3622
mp 3461 531 3623
intro 3624
gen 3625
mp 117 531 3626
intro 3627
dne 3628
intro 3629
intro 3630
gen 3631
gen 3632
gen 3633
gen 3634
mp 131 3455 3635
intro 3636
= 3566 17
spec 1711 8 531
+ 250 18
= 3640 1
= 3640 13
+ 250 17
= 1 3643
refl 2660
law 3645
subst 3644 2660 98 531 3646
subst 1320 98 2660 3647 1322
+ 1 3168
+ 2660 1
+ 3643 5
= 1 3651
= 3651 1
+ 3168 1
+ 17 250
+ 3655 5
= 3656 1
+ 5 1847
spec 32 113 3488
+ 17 3139
= 3660 25
= 1709 1850
spec 15 113 531
spec 3662 1 3663
refl 3567
law 3665
subst 3661 114 1847 3664 3666
+ 3655 1
+ 17 1709
= 3668 3669
spec 3523 113 3524
spec 3670 1 3671
subst 3657 3567 3658 3667 3672
subst 3657 3658 3649 3659 3673
= 3651 13
spec 3662 5 3663
refl 3650
law 3677
subst 3675 2660 3168 3676 3678
subst 3653 3654 3649 3674 3679
subst 3652 3650 3649 3680 3678
+ 113 13
+ 250 3545
= 3683 1
+ 5 3643
= 3685 8
refl 3535
law 3687
subst 3686 2660 3168 3676 3688
all 3505
spec 34 113 531
spec 3690 1 3691
spec 2674 5 3692
subst 3684 3535 3649 3689 3693
= 3640 1709
refl 3566
law 3696
subst 3695 8 13 2946 3697
subst 3641 3682 3649 3694 3698
subst 3641 3649 3650 3681 3699
subst 3642 2660 98 3648 3700
subst 3641 99 17 3155 3701
mp 3638 3639 3702
intro 3703
mp 1713 531 3704
intro 3705
gen 3706
mp 102 531 3707
intro 3708
dne 3709
mp 2518 531 3710
intro 3711
gen 3712
mp 102 531 3713
intro 3714
dne 3715
intro 3716
intro 3717
gen 3718
gen 3719
gen 3720
mp 112 3637 3721
intro 3722
= 2689 1
spec 92 0 531
= 2767 1
subst 3726 5 1 531 2932
mp 3724 3725 3727
intro 3728
intro 3729
gen 3730
gen 3731
mp 97 3723 3732
intro 3733
spec 86 1 531
spec 3 1 531
mp 3 3735 3736
intro 3737
gen 3738
mp 89 3734 3739
intro 3740
= 1018 1
spec 81 0 531
mp 3742 3743 2693
intro 3744
gen 3745
mp 84 3741 3746
intro 3747
+ 98 17
* 3749 5
= 3750 1
* 1 18
* 5 3749
= 3753 1
+ 556 61
+ 705 452
= 3756 1
+ 67 61
+ 134 452
= 3759 330
spec 63 1 531
spec 62 5 3761
refl 3758
law 3763
subst 3760 61 56 3762 3764
+ 1 452
= 3756 3766
spec 62 17 3761
refl 3755
law 3769
subst 3767 556 67 3768 3770
subst 3757 3758 74 3765 3771
* 5 99
+ 705 56
= 3773 3774
spec 71 1 531
spec 70 17 3776
spec 3775 5 3777
subst 3754 3755 74 3772 3778
* 3749 1
* 1 3749
= 3780 3781
spec 63 18 531
spec 3782 1 3783
subst 3751 3752 74 3779 3784
gen 3785
gen 3786
gen 3787
mp 78 3748 3788
intro 3789
* 17 2912
* 17 170
+ 66 3792
= 3791 3793
imp 69 3794
all 3795
* 5 1018
* 5 0
+ 56 3798
= 3797 3799
ind 69
* 17 2689
= 3802 1
= 66 1
= 1013 352
= 1 2467
mul0 5
law 3807
refl 3798
law 3809
subst 3806 3798 0 3808 3810
subst 3805 0 3798 3811 1021
= 1 1013
add0 56
law 3814
subst 3813 964 56 3815 1021
subst 3804 964 3799 3812 3816
= 3802 67
refl 3797
law 3819
subst 3818 1018 1 2693 3820
subst 3803 56 3799 3817 3821
mp 3800 3801 3822
* 98 2926
= 3824 1
* 17 9
s 18
* 98 3827
= 3828 1
+ 65 17
* 98 18
+ 3831 98
= 3832 1
+ 68 17
+ 316 134
+ 3835 98
= 3836 1
+ 67 17
+ 66 3838
+ 134 98
+ 316 3840
= 3841 317
* 98 6
= 1 3843
mulS 17 1
law 3845
refl 3792
law 3847
subst 3844 3792 3838 3846 3848
refl 3839
law 3850
subst 3842 3838 3792 3849 3851
+ 3835 1
+ 316 330
= 3853 3854
+ 1443 1
+ 277 8
= 3856 3857
all 3858
spec 23 66 531
spec 3859 67 3860
spec 3855 17 3861
subst 3837 3839 3793 3852 3862
= 3832 2649
refl 3830
law 3865
subst 3864 65 68 531 3866
subst 3833 3834 3793 3863 3867
mulS 17 8
law 3869
subst 3829 3830 3793 3868 3870
= 3824 362
addS 5 1
law 3873
refl 3791
law 3875
subst 3872 2912 9 3874 3876
subst 3825 3826 3793 3871 3877
intro 3878
gen 3879
mp 3796 3823 3880
gen 3881
gen 3882
mp 72 3790 3883
intro 3884
* 5 170
* 170 5
= 3886 3887
imp 62 3888
all 3889
* 1 0
= 3891 48
ind 62
= 3798 1
mul0 1
law 3895
subst 3894 0 48 1330 3896
mp 3892 3893 3897
* 17 6
= 3899 1
+ 56 5
+ 66 17
= 3902 1
+ 61 5
* 6 17
= 1 3905
spec 59 1 531
spec 58 5 3907
refl 3887
law 3909
subst 3906 3887 3904 3908 3910
= 3902 42
refl 3901
law 3913
subst 3912 56 61 531 3914
subst 3903 3904 3887 3911 3915
mulS 5 1
law 3917
subst 3900 3901 3887 3916 3918
intro 3919
gen 3920
mp 3890 3898 3921
gen 3922
mp 64 3885 3923
intro 3924
* 6 170
+ 3886 170
= 3926 3927
imp 58 3928
all 3929
* 170 0
+ 3891 0
= 3931 3932
ind 58
* 6 0
= 3935 1
+ 3798 0
= 1 3937
add0 3891
law 3939
refl 3932
law 3941
subst 3938 3932 3891 3940 3942
= 1 3798
refl 3891
law 3945
subst 3944 3891 0 3896 3946
subst 1269 3891 3932 3943 3947
mul0 170
law 3949
subst 3936 0 3932 3948 3950
mp 3933 3934 3951
* 145 6
= 3953 1
+ 55 6
+ 1744 145
= 3956 1
+ 57 6
+ 66 5
+ 3959 145
= 3960 1
+ 57 5
s 3962
+ 3959 17
s 3964
= 3965 1
+ 3901 1
s 3967
+ 3902 5
s 3969
= 3970 1
+ 3901 170
+ 3902 6
= 3973 2914
= 1 3899
refl 3886
law 3976
subst 3975 3886 3901 3918 3977
refl 3972
law 3979
subst 3974 3901 3886 3978 3980
= 1 3973
addS 3901 1
law 3983
subst 3982 3972 3968 3984 3980
subst 3971 3972 3927 3981 3985
= 3965 170
+ 3959 1
+ 352 5
= 3988 3989
+ 316 5
+ 3991 1
+ 317 5
= 3992 3993
all 3994
spec 29 56 531
spec 3995 1 3996
spec 3990 5 3997
refl 3963
law 3999
subst 3987 3962 3967 3998 4000
subst 3966 3968 3927 3986 4001
addS 57 5
law 4003
subst 3961 3963 3927 4002 4004
= 3956 2918
refl 3955
law 4007
subst 4006 55 57 531 4008
subst 3957 3958 3927 4005 4009
mulS 6 1
law 4011
subst 3954 3955 3927 4010 4012
intro 4013
gen 4014
mp 3930 3952 4015
gen 4016
mp 60 3925 4017
intro 4018
= 2522 1
+ 3891 1
+ 3798 5
= 4022 1
= 4022 13
refl 4021
law 4025
subst 4024 3891 0 3896 4026
subst 4023 2 1 3736 4027
mulS 1 0
law 4029
subst 4020 4021 1 4028 4030
gen 4031
mp 54 4019 4032
intro 4033
* 0 170
= 4035 0
imp 49 4036
all 4037
* 0 0
= 4039 0
ind 49
mul0 0
law 4042
mp 4040 4041 4043
* 0 6
= 4045 1
+ 48 0
+ 1315 0
= 4048 1
add0 48
law 4050
subst 4049 48 0 531 4051
mulS 0 1
law 4053
subst 4046 4047 0 4052 4054
intro 4055
gen 4056
mp 4038 4044 4057
mp 50 4034 4058
intro 4059
= 99 25
imp 4061 1437
= 114 8
= 113 5
imp 4063 4064
all 4065
spec 40 17 531
spec 4066 5 4067
spec 4062 1 4068
= 121 1
= 3026 1
spec 14 5 2683
subst 4071 13 8 4072 531
subst 4070 42 8 4073 3069
mp 36 4069 4074
intro 4075
gen 4076
gen 4077
gen 4078
mp 47 4060 4079
intro 4080
+ 17 170
= 4082 2912
imp 4083 37
imp 38 4084
all 4085
= 2689 1018
imp 4087 90
ind 38
subst 3726 1018 1 2693 531
subst 294 2689 1 4090 2935
intro 4091
mp 4088 4089 4092
= 3021 9
inj 25 8
law 4095
+ 98 6
= 4097 1
subst 4098 2912 9 3874 531
= 1 4097
addS 17 1
law 4101
refl 4082
law 4103
subst 4100 4082 3021 4102 4104
subst 3024 4082 9 4099 4105
mp 4094 4096 4106
mp 36 531 4107
intro 4108
intro 4109
gen 4110
mp 4086 4093 4111
gen 4112
gen 4113
mp 41 4081 4114
intro 4115
+ 98 18
= 4117 1
+ 3749 5
= 4119 1
+ 3545 1
+ 17 98
+ 4122 1
+ 17 99
= 4123 4124
spec 3523 17 3524
spec 4125 1 4126
= 4119 13
spec 3037 5 3038
refl 19
law 4130
subst 4128 18 3545 4129 4131
subst 4120 4121 31 4127 4132
= 1 4119
+ 3749 1
+ 98 25
= 4135 4136
= 3650 3566
all 4138
spec 23 17 531
spec 4139 5 4140
spec 4137 1 4141
subst 4134 19 20 4142 4131
subst 4118 19 31 4133 4143
gen 4144
gen 4145
gen 4146
mp 35 4116 4147
intro 4148
+ 17 13
+ 121 17
= 1 4151
spec 4139 1 4140
spec 3522 5 4153
refl 26
law 4155
subst 4152 26 4150 4154 4156
= 4117 99
refl 20
law 4159
subst 4158 8 13 2946 4160
subst 4118 4150 26 4157 4161
subst 4120 20 26 4162 4142
gen 4163
gen 4164
gen 4165
mp 30 4149 4166
intro 4167
+ 18 170
+ 17 2912
= 4169 4170
imp 21 4171
all 4172
+ 8 0
+ 5 1018
= 4174 4175
ind 21
+ 18 0
= 4178 1
= 18 25
= 1 2689
refl 1018
law 4182
subst 4181 1018 1 2693 4183
refl 8
law 4185
subst 4180 1 1018 4184 4186
add0 8
law 4188
subst 4179 8 4175 4187 4189
mp 4176 4177 4190
+ 3749 6
= 4192 1
s 19
s 4119
= 4195 1
s 20
s 4117
= 4198 1
+ 17 9
+ 98 3827
= 4201 99
= 1 2926
subst 4203 2912 9 3874 2994
refl 4200
law 4205
subst 4202 9 2912 4204 4206
= 1 4201
addS 17 8
law 4209
subst 4208 4200 4197 4210 4206
subst 4199 4200 4170 4207 4211
= 4195 170
refl 4194
law 4214
subst 4213 19 20 531 4215
subst 4196 4197 4170 4212 4216
addS 18 1
law 4218
subst 4193 4194 4170 4217 4219
intro 4220
gen 4221
mp 4173 4191 4222
gen 4223
gen 4224
mp 24 4168 4225
intro 4226
+ 170 5
= 2912 4228
imp 14 4229
all 4230
= 1018 2
ind 14
+ 0 5
= 1 4234
refl 2
law 4236
subst 4235 2 1 3736 4237
subst 3724 1 2 4238 2693
mp 4232 4233 4239
= 3827 1
s 13
+ 6 17
= 1 4243
spec 11 1 531
spec 10 5 4245
refl 4228
law 4247
subst 4244 4228 4242 4246 4248
= 3827 170
refl 9
law 4251
subst 4250 8 13 531 4252
subst 4241 4242 4228 4249 4253
subst 2927 9 4228 4254 3874
intro 4255
gen 4256
mp 4231 4240 4257
gen 4258
mp 16 4227 4259
intro 4260
+ 6 170
s 2912
= 4262 4263
imp 10 4264
all 4265
+ 170 0
= 4267 2688
ind 10
+ 6 0
= 4270 1
subst 2865 1 1018 4184 2888
add0 170
law 4273
subst 4271 170 2688 4272 4274
mp 4268 4269 4275
+ 145 6
= 4277 1
s 7
s 2928
= 4280 1
s 9
s 3827
= 4283 170
refl 4282
law 4285
subst 4284 9 2912 4204 4286
= 4280 170
refl 4279
law 4289
subst 4288 7 9 531 4290
subst 4281 4282 4263 4287 4291
addS 6 1
law 4293
subst 4278 4279 4263 4292 4294
intro 4295
gen 4296
mp 4266 4276 4297
gen 4298
mp 12 4261 4299
intro 4300
+ 0 170
= 4302 170
imp 3 4303
all 4304
+ 0 0
= 4306 0
ind 3
add0 0
law 4309
mp 4307 4308 4310
+ 0 6
= 4312 1
s 2
s 4234
= 4315 170
refl 4314
law 4317
subst 4316 2 1 531 4318
addS 0 1
law 4320
subst 4313 4314 170 4319 4321
intro 4322
gen 4323
mp 4305 4311 4324
mp 4 4301 4325"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((((n0 = 0) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False) → ((((n0 = 0) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → (((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False) → False)) → False) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → ((((n0 = 0) → False) → (((n1 * n2) = n0) → False)) → False)) → ((((((n0 = 0) → False) → (((n1 * n2) = n0) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → (((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False) → False)) → False) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)) → False) → False)) → False) → (((((n2 = 0) → (n1 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → ((((n2 * n1) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → ((((n0 = 0) → False) → (((n1 * n2) = n0) → False)) → False)) → ((((((n0 = 0) → False) → (((n1 * n2) = n0) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)) → False) → False)) → False) → (((((n2 = 0) → (n1 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → ((((n2 * n1) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((((n0 = 0) → False) → (((n1 * n2) = n0) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False)) → ((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((((n0 = 0) → False) → (((n1 * n2) = n0) → False)) → False) → False)) → False)) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((((n0 = 0) → False) → (((n2 * n1) = n0) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False)) → ((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((((n0 = 0) → False) → (((n2 * n1) = n0) → False)) → False) → False)) → False)) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((((n0 = 0) → False) → (((n1 * n2) = n0) → False)) → False) → ((((n0 = 0) → False) → (((n2 * n1) = n0) → False)) → False)) → ((((((n0 = 0) → False) → (((n2 * n1) = n0) → False)) → False) → ((((n0 = 0) → False) → (((n1 * n2) = n0) → False)) → False)) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)) → False) → False)) → False) → (((((n2 = 0) → (n1 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → ((((n2 * n1) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False)) → ((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)) → False) → False)) → False) → (((((n2 = 0) → (n1 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → ((((n2 * n1) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 = 0) → False) ∧ (∃ n2 : Nat, ((n1 * n2) = n0))) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0)))) → (((n0 = 0) → False) ∧ (∃ n2 : Nat, ((n1 * n2) = n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) ∧ (∃ n3 : Nat, ((n1 * n3) = n0)))) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0)))))) → (((n0 = 0) → False) ∧ ((n1 * n2) = n0))) ∧ ((((n0 = 0) → False) ∧ ((n1 * n2) = n0)) → (((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) ∧ (∃ n3 : Nat, ((n1 * n3) = n0)))) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (∃ n3 : Nat, ((n2 * n3) = n0)))) ∧ (((n2 = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) ∧ (((n2 * n1) + n3) = n0)))))) → (((n0 = 0) → False) ∧ ((n1 * n2) = n0))) ∧ ((((n0 = 0) → False) ∧ ((n1 * n2) = n0)) → (((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (∃ n3 : Nat, ((n2 * n3) = n0)))) ∧ (((n2 = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) ∧ (((n2 * n1) + n3) = n0))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((n0 = 0) → False) ∧ ((n1 * n2) = n0))) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0))))) ∧ (((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0)))) → (∃ n2 : Nat, (((n0 = 0) → False) ∧ ((n1 * n2) = n0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((n0 = 0) → False) ∧ ((n2 * n1) = n0))) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0))))) ∧ (((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0)))) → (∃ n2 : Nat, (((n0 = 0) → False) ∧ ((n2 * n1) = n0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → False) ∧ ((n1 * n2) = n0)) → (((n0 = 0) → False) ∧ ((n2 * n1) = n0))) ∧ ((((n0 = 0) → False) ∧ ((n2 * n1) = n0)) → (((n0 = 0) → False) ∧ ((n1 * n2) = n0))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (∃ n3 : Nat, ((n2 * n3) = n0)))) ∧ (((n2 = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) ∧ (((n2 * n1) + n3) = n0))))))) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0))))) ∧ (((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0)))) → (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (∃ n3 : Nat, ((n2 * n3) = n0)))) ∧ (((n2 = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) ∧ (((n2 * n1) + n3) = n0)))))))))))))))))) :=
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
