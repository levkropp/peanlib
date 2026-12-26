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
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
all 105
all 106
= 25 0
imp 108 9
v n5
= 110 0
imp 111 9
* 110 3
= 113 49
imp 114 9
all 115
imp 116 9
= 113 25
imp 118 9
all 119
imp 120 9
* 5 3
v n8
= 122 123
imp 124 9
all 125
imp 126 9
= 122 49
imp 128 9
all 129
imp 130 9
= 122 25
imp 132 9
all 133
imp 134 9
imp 131 135
imp 127 136
all 137
imp 138 9
imp 121 139
imp 140 9
imp 141 9
imp 117 142
imp 143 9
= 4 39
imp 145 9
all 146
imp 147 9
= 122 110
imp 149 9
all 150
imp 151 9
= 3 1
imp 153 9
= 3 39
imp 154 155
imp 152 156
all 157
imp 158 9
imp 148 159
imp 160 9
+ 110 3
= 162 1
imp 163 9
all 164
imp 165 9
= 32 0
imp 166 167
= 49 0
imp 169 167
v n9
= 24 171
imp 172 9
all 173
imp 174 9
v n10
* 5 176
s 177
+ 178 3
= 179 55
imp 180 9
all 181
imp 182 9
+ 60 177
= 39 184
imp 185 9
all 186
imp 187 9
imp 188 9
imp 183 189
imp 190 9
imp 48 191
imp 175 192
all 193
all 194
s 49
* 196 5
s 197
= 74 198
imp 199 9
all 200
imp 201 9
* 3 198
+ 203 32
= 13 204
imp 205 9
all 206
imp 207 9
imp 208 9
imp 202 209
imp 210 9
imp 211 9
imp 195 212
imp 213 9
imp 214 9
imp 22 215
imp 216 9
imp 217 9
all 218
imp 219 9
imp 220 9
all 221
imp 222 9
* 3 5
= 224 123
imp 225 9
imp 223 226
imp 227 9
imp 228 9
all 229
imp 230 9
= 4 110
imp 232 9
all 233
imp 234 9
imp 169 9
= 113 5
imp 237 9
all 238
imp 239 9
imp 240 9
imp 236 241
imp 235 242
imp 243 9
imp 231 244
imp 245 9
imp 246 9
imp 170 247
imp 248 9
imp 249 9
imp 168 250
imp 251 9
imp 252 9
all 253
imp 254 9
imp 161 255
imp 161 9
= 13 0
imp 257 258
imp 259 9
imp 256 260
imp 261 9
imp 166 258
imp 108 258
= 24 123
imp 265 9
all 266
imp 267 9
imp 268 192
all 269
all 270
s 25
* 272 5
s 273
= 74 274
imp 275 9
all 276
imp 277 9
* 3 274
+ 279 32
= 13 280
imp 281 9
all 282
imp 283 9
imp 284 9
imp 278 285
imp 286 9
imp 287 9
imp 271 288
imp 289 9
imp 290 9
imp 22 291
imp 292 9
imp 293 9
all 294
imp 295 9
imp 296 9
all 297
imp 298 9
= 224 49
imp 300 9
imp 299 301
imp 302 9
imp 303 9
all 304
imp 305 9
imp 109 241
imp 235 307
imp 308 9
imp 306 309
imp 310 9
imp 311 9
imp 264 312
imp 313 9
imp 314 9
imp 263 315
imp 316 9
imp 317 9
all 318
imp 319 9
imp 161 320
= 5 0
imp 257 322
imp 323 9
imp 321 324
imp 325 9
imp 166 322
imp 111 322
= 24 49
imp 329 9
all 330
imp 331 9
imp 332 192
all 333
all 334
s 110
* 336 5
s 337
= 74 338
imp 339 9
all 340
imp 341 9
* 3 338
+ 343 32
= 13 344
imp 345 9
all 346
imp 347 9
imp 348 9
imp 342 349
imp 350 9
imp 351 9
imp 335 352
imp 353 9
imp 354 9
imp 22 355
imp 356 9
imp 357 9
all 358
imp 359 9
imp 360 9
all 361
imp 362 9
= 224 25
imp 364 9
imp 363 365
imp 366 9
imp 367 9
all 368
imp 369 9
imp 112 241
imp 235 371
imp 372 9
imp 370 373
imp 374 9
imp 375 9
imp 328 376
imp 377 9
imp 378 9
imp 327 379
imp 380 9
imp 381 9
all 382
imp 383 9
imp 161 384
= 3 0
imp 257 386
imp 387 9
imp 385 388
imp 389 9
+ 32 3
= 391 13
imp 392 9
all 393
imp 394 9
= 3 13
imp 395 396
+ 13 3
= 398 32
imp 399 9
all 400
imp 401 9
= 3 5
imp 402 403
imp 404 9
imp 397 405
imp 406 9
imp 390 407
imp 326 408
imp 262 409
imp 144 410
imp 112 411
imp 109 412
all 413
all 414
all 415
all 416
all 417
all 418
all 419
* 49 3
= 421 110
imp 422 9
all 423
imp 424 9
* 25 3
= 426 110
imp 427 9
all 428
imp 429 9
* 123 3
= 431 5
imp 432 9
all 433
imp 434 9
= 421 5
imp 436 9
all 437
imp 438 9
= 426 5
imp 440 9
all 441
imp 442 9
imp 439 443
imp 435 444
all 445
imp 446 9
imp 430 447
imp 448 9
imp 449 9
imp 425 450
imp 451 9
imp 395 403
imp 402 396
imp 454 9
imp 453 455
imp 456 9
imp 390 457
imp 326 458
imp 262 459
imp 452 460
imp 112 461
imp 109 462
all 463
all 464
all 465
all 466
all 467
all 468
all 469
= 426 49
imp 471 9
all 472
imp 473 9
= 39 0
imp 111 475
+ 1 3
= 477 25
imp 478 9
all 479
imp 480 9
= 31 49
imp 482 9
all 483
imp 484 9
* 25 110
+ 486 3
= 487 49
imp 488 9
imp 485 489
imp 490 9
imp 491 9
all 492
imp 493 9
imp 481 494
imp 495 9
imp 476 496
imp 497 9
+ 5 3
= 499 13
imp 402 500
imp 395 386
imp 502 9
imp 501 503
imp 504 9
imp 390 505
imp 326 506
imp 262 507
imp 498 508
imp 474 509
all 510
all 511
all 512
all 513
all 514
all 515
all 516
imp 517 9
imp 470 518
imp 519 9
imp 520 9
imp 420 521
imp 522 9
imp 523 9
imp 107 524
imp 525 9"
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
= 65 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 61 8
imp 100 95
all 101
imp 102 95
all 103
= 65 1
imp 105 95
all 106
imp 107 95
all 108
= 11 8
imp 110 95
all 111
imp 112 95
all 113
= 5 8
imp 115 95
all 116
imp 117 95
all 118
= 11 9
imp 120 95
all 121
imp 122 95
all 123
= 8 0
= 28 8
imp 126 95
all 127
imp 128 95
imp 125 129
all 130
all 131
v n3
+ 133 0
= 134 20
imp 135 95
all 136
imp 137 95
= 134 8
imp 139 95
all 140
imp 141 95
imp 129 142
imp 138 143
all 144
all 145
all 146
v n4
+ 148 0
= 149 133
imp 150 95
all 151
imp 152 95
+ 148 20
+ 154 0
+ 133 8
= 155 156
imp 157 95
all 158
imp 159 95
imp 129 160
imp 153 161
all 162
all 163
all 164
all 165
* 148 20
+ 167 0
* 133 8
= 168 169
imp 170 95
all 171
imp 172 95
imp 129 173
imp 153 174
all 175
all 176
all 177
all 178
+ 156 0
= 180 21
imp 181 95
all 182
imp 183 95
imp 184 138
all 185
all 186
all 187
s 20
+ 189 0
= 190 9
imp 191 95
all 192
imp 193 95
imp 129 194
all 195
all 196
= 10 8
imp 198 95
all 199
imp 200 95
imp 201 95
all 202
= 190 8
imp 204 95
all 205
imp 206 95
imp 125 95
imp 207 208
all 209
all 210
= 0 1
imp 212 95
s 0
= 8 214
imp 215 95
all 216
imp 217 95
imp 213 218
all 219
imp 129 95
= 11 20
imp 222 95
all 223
imp 224 95
imp 221 225
all 226
all 227
imp 208 207
imp 129 229
all 230
all 231
imp 225 125
imp 129 233
all 234
all 235
= 11 1
imp 237 212
all 238
all 239
* 20 214
* 8 214
= 241 242
imp 243 40
imp 138 244
all 245
all 246
all 247
all 244
all 249
all 250
s 57
+ 252 0
* 57 8
s 254
= 253 255
imp 256 95
all 257
imp 258 95
* 0 255
+ 260 57
= 20 261
imp 262 95
all 263
imp 264 95
imp 265 95
imp 259 266
imp 267 95
= 190 1
imp 269 95
all 270
imp 271 95
* 189 133
s 273
= 10 274
imp 275 95
all 276
imp 277 95
* 0 274
+ 279 8
= 148 280
imp 281 95
all 282
imp 283 95
imp 284 95
imp 278 285
imp 286 95
v n5
* 8 288
s 289
+ 290 0
s 189
* 292 133
s 293
= 291 294
imp 295 95
all 296
imp 297 95
* 0 294
+ 299 289
= 148 300
imp 301 95
all 302
imp 303 95
imp 304 95
imp 298 305
imp 306 95
imp 287 307
imp 272 308
all 309
all 310
imp 268 95
imp 311 312
imp 313 95
imp 314 95
imp 268 315
imp 316 95
imp 317 95
all 318
imp 319 95
imp 320 95
all 321
imp 322 95
all 323
+ 57 0
= 325 9
imp 326 95
all 327
imp 328 95
all 329
= 325 20
imp 331 95
all 332
imp 333 95
= 325 8
imp 335 95
all 336
imp 337 95
= 325 75
imp 339 95
all 340
imp 341 95
imp 338 342
imp 334 343
all 344
all 345
* 133 0
= 347 20
imp 348 95
all 349
imp 350 95
= 347 75
imp 352 95
all 353
imp 354 95
imp 351 355
all 356
all 357
all 358
imp 194 129
all 360
all 361
= 28 75
imp 363 95
all 364
imp 365 95
imp 338 366
all 367
all 368
= 11 133
imp 370 95
all 371
imp 372 95
= 65 20
imp 374 95
all 375
imp 376 95
imp 373 377
imp 338 378
all 379
imp 142 95
imp 380 381
imp 382 95
imp 383 95
imp 338 384
imp 385 95
imp 386 95
all 387
imp 388 95
all 389
all 390
s 133
= 10 392
imp 393 95
all 394
imp 395 95
* 392 0
+ 397 8
= 398 20
imp 399 95
all 400
imp 401 95
imp 402 95
imp 396 403
imp 404 95
imp 405 95
all 406
imp 407 95
all 408
all 409
* 274 0
+ 411 8
= 412 148
imp 413 95
all 414
imp 415 95
imp 416 95
imp 278 417
imp 418 95
imp 419 287
all 420
all 421
all 422
all 423
imp 287 95
all 425
imp 426 95
all 427
all 428
all 429
imp 338 218
all 431
* 8 8
* 8 433
s 434
= 64 435
imp 436 95
all 437
imp 438 95
imp 338 439
all 440
* 133 20
* 442 65
* 169 76
= 443 444
all 445
all 446
all 447
all 448
= 325 148
imp 450 95
all 451
imp 452 95
= 11 148
imp 454 95
all 455
imp 456 95
= 65 288
imp 458 95
all 459
imp 460 95
imp 457 461
imp 338 462
all 463
= 28 133
imp 465 95
all 466
imp 467 95
= 10 20
imp 469 95
all 470
imp 471 95
* 189 288
s 473
* 474 8
* 392 288
s 476
* 477 0
s 478
= 475 479
imp 480 95
all 481
imp 482 95
imp 483 95
all 484
imp 485 95
imp 472 486
imp 468 487
imp 464 488
imp 453 489
all 490
all 491
all 492
all 493
s 76
* 8 495
+ 496 0
* 20 497
s 498
s 75
* 500 495
= 499 501
all 502
all 503
all 504
= 65 133
imp 506 95
all 507
imp 508 95
imp 225 509
imp 338 510
all 511
= 10 133
imp 513 95
all 514
imp 515 95
* 9 148
s 517
* 518 0
* 392 148
s 520
* 521 20
s 522
= 519 523
imp 524 95
all 525
imp 526 95
imp 516 527
all 528
imp 529 95
all 530
imp 531 95
imp 512 532
imp 334 533
all 534
all 535
s 397
+ 442 8
* 537 538
+ 20 539
* 0 538
+ 541 20
* 542 392
+ 543 8
= 540 544
all 545
all 546
all 547
all 548
= 190 521
imp 550 95
all 551
imp 552 95
* 0 521
+ 554 20
= 288 555
imp 556 95
all 557
imp 558 95
imp 559 95
imp 553 560
imp 561 95
* 521 0
= 563 8
imp 564 95
all 565
imp 566 95
+ 288 8
= 568 555
imp 569 95
all 570
imp 571 95
imp 572 95
imp 553 573
imp 574 95
imp 567 575
imp 562 576
all 577
all 578
all 579
all 580
all 581
= 325 133
imp 583 95
all 584
imp 585 95
= 65 148
imp 587 95
all 588
imp 589 95
imp 373 590
imp 338 591
all 592
= 8 555
imp 594 95
all 595
imp 596 95
imp 597 95
imp 553 598
imp 599 95
= 190 288
imp 601 95
all 602
imp 603 95
v n6
* 189 605
s 606
= 10 607
imp 608 95
all 609
imp 610 95
v n7
* 0 607
+ 613 8
= 612 614
imp 615 95
all 616
imp 617 95
imp 618 95
imp 611 619
imp 620 95
= 133 614
imp 622 95
all 623
imp 624 95
imp 625 95
imp 611 626
imp 627 95
imp 621 628
imp 604 629
all 630
all 631
imp 632 95
imp 600 633
imp 634 95
imp 635 95
all 636
imp 637 95
imp 373 638
imp 593 639
imp 586 640
all 641
all 642
all 643
all 644
imp 287 457
all 646
all 647
all 648
all 649
imp 221 472
all 651
all 652
s 148
+ 654 0
s 288
= 655 656
imp 657 95
all 658
imp 659 95
* 654 8
+ 661 133
= 662 288
* 654 0
+ 664 20
= 665 288
imp 666 225
imp 663 667
imp 660 668
all 669
all 670
all 671
all 672
all 673
all 674
= 190 392
imp 676 95
all 677
imp 678 95
+ 397 20
= 680 148
imp 681 95
all 682
imp 683 95
imp 684 95
imp 679 685
imp 686 95
= 398 148
imp 688 95
all 689
imp 690 95
imp 691 95
imp 396 692
imp 693 95
imp 694 125
imp 687 695
all 696
all 697
all 698
all 699
imp 287 419
all 701
all 702
all 703
all 704
= 10 521
imp 706 95
all 707
imp 708 95
+ 554 8
= 288 710
imp 711 95
all 712
imp 713 95
imp 714 95
imp 709 715
imp 716 95
imp 717 125
imp 562 718
all 719
all 720
all 721
all 722
all 723
= 149 8
imp 725 95
all 726
imp 727 95
* 189 148
s 729
= 10 730
imp 731 95
all 732
imp 733 95
* 0 730
+ 735 8
= 133 736
imp 737 95
all 738
imp 739 95
imp 740 95
imp 734 741
imp 742 95
imp 621 743
imp 604 744
all 745
all 746
imp 747 95
all 748
imp 749 95
imp 728 750
imp 380 751
imp 338 752
all 753
all 754
all 755
all 756
+ 392 0
s 661
= 758 759
imp 760 95
all 761
imp 762 95
* 0 759
+ 764 133
= 20 765
imp 766 95
all 767
imp 768 95
imp 769 95
imp 763 770
imp 771 95
= 190 605
imp 773 95
all 774
imp 775 95
* 189 612
s 777
= 10 778
imp 779 95
all 780
imp 781 95
v n8
* 0 778
+ 784 8
= 783 785
imp 786 95
all 787
imp 788 95
imp 789 95
imp 782 790
imp 791 95
imp 792 287
imp 776 793
all 794
all 795
imp 796 95
imp 772 797
imp 798 95
imp 799 95
all 800
imp 801 95
imp 802 95
all 803
imp 804 95
all 805
all 806
all 807
all 808
* 189 783
s 810
= 10 811
imp 812 95
all 813
imp 814 95
v n9
* 0 811
+ 817 8
= 816 818
imp 819 95
all 820
imp 821 95
imp 822 95
imp 815 823
imp 824 95
imp 825 621
imp 604 826
all 827
all 828
= 190 133
imp 830 95
all 831
imp 832 95
= 288 736
imp 834 95
all 835
imp 836 95
imp 837 95
imp 734 838
imp 839 95
imp 840 621
imp 833 841
imp 829 842
all 843
all 844
all 845
all 846
all 847
all 848
all 849
* 8 612
s 851
+ 852 0
= 853 294
imp 854 95
all 855
imp 856 95
+ 299 851
= 148 858
imp 859 95
all 860
imp 861 95
imp 862 95
imp 857 863
imp 864 95
imp 287 865
imp 776 866
all 867
all 868
imp 772 95
imp 869 870
imp 871 95
imp 872 95
imp 268 873
imp 874 95
imp 875 95
all 876
imp 877 95
imp 878 95
all 879
imp 880 95
s 605
= 190 882
imp 883 95
all 884
imp 885 95
imp 886 866
all 887
all 888
* 133 288
s 890
+ 891 0
s 654
* 893 8
s 894
= 892 895
imp 896 95
all 897
imp 898 95
* 0 895
+ 900 890
= 20 901
imp 902 95
all 903
imp 904 95
imp 905 95
imp 899 906
imp 907 95
imp 908 95
imp 889 909
imp 910 95
imp 911 95
imp 268 912
imp 913 95
imp 914 95
all 915
imp 916 95
imp 917 95
all 918
imp 919 95
imp 881 920
all 921
all 922
all 923
imp 881 95
all 925
imp 926 95
all 927
all 928
= 54 8
imp 930 95
all 931
imp 932 95
imp 933 212
all 934
= 20 1
imp 936 95
imp 509 377
imp 590 938
all 939
imp 940 95
imp 377 941
imp 942 95
imp 943 95
imp 509 944
imp 945 95
imp 946 213
imp 937 947
all 948
all 949
all 950
= 253 8
imp 952 95
all 953
imp 954 95
= 0 57
imp 956 95
= 0 8
imp 957 958
imp 377 959
all 960
imp 961 95
imp 955 962
imp 963 95
imp 964 95
= 253 20
imp 966 95
all 967
imp 968 95
= 0 20
imp 957 970
imp 509 971
all 972
imp 973 95
imp 969 974
imp 975 95
= 134 57
imp 977 95
all 978
imp 979 95
= 8 1
imp 980 981
= 133 1
imp 983 981
= 190 612
imp 985 95
all 986
imp 987 95
* 8 783
s 989
+ 990 0
= 991 294
imp 992 95
all 993
imp 994 95
+ 299 989
= 148 996
imp 997 95
all 998
imp 999 95
imp 1000 95
imp 995 1001
imp 1002 95
imp 287 1003
imp 988 1004
all 1005
all 1006
* 656 8
s 1008
= 758 1009
imp 1010 95
all 1011
imp 1012 95
* 0 1009
+ 1014 133
= 20 1015
imp 1016 95
all 1017
imp 1018 95
imp 1019 95
imp 1013 1020
imp 1021 95
imp 1022 95
imp 1007 1023
imp 1024 95
imp 1025 95
imp 268 1026
imp 1027 95
imp 1028 95
all 1029
imp 1030 95
imp 1031 95
all 1032
imp 1033 95
= 70 148
imp 1035 95
imp 1034 1036
imp 1037 95
imp 1038 95
all 1039
imp 1040 95
= 253 133
imp 1042 95
all 1043
imp 1044 95
imp 983 95
= 347 8
imp 1047 95
all 1048
imp 1049 95
imp 1050 95
imp 1046 1051
imp 1045 1052
imp 1053 95
imp 1041 1054
imp 1055 95
imp 1056 95
imp 984 1057
imp 1058 95
imp 1059 95
imp 982 1060
imp 1061 95
imp 1062 95
all 1063
imp 1064 95
imp 976 1065
imp 976 95
imp 1067 212
imp 1068 95
imp 1066 1069
imp 1070 95
imp 1071 212
all 1072
imp 965 1073
all 1074
all 1075
= 76 8
imp 1077 95
all 1078
imp 1079 95
imp 1080 1050
imp 351 1081
all 1082
all 1083
all 1084
* 8 605
s 1086
+ 1087 0
= 1088 294
imp 1089 95
all 1090
imp 1091 95
+ 299 1086
= 148 1093
imp 1094 95
all 1095
imp 1096 95
imp 1097 95
imp 1092 1098
imp 1099 95
imp 287 1100
imp 272 1101
all 1102
all 1103
= 758 255
imp 1105 95
all 1106
imp 1107 95
+ 260 133
= 20 1109
imp 1110 95
all 1111
imp 1112 95
imp 1113 95
imp 1108 1114
imp 1115 95
imp 1116 95
imp 1104 1117
imp 1118 95
imp 1119 95
imp 268 1120
imp 1121 95
imp 1122 95
all 1123
imp 1124 95
imp 1125 95
all 1126
imp 1127 95
imp 1128 956
all 1129
all 1130
= 758 895
imp 1132 95
all 1133
imp 1134 95
+ 900 133
= 20 1136
imp 1137 95
all 1138
imp 1139 95
imp 1140 95
imp 1135 1141
imp 1142 95
imp 1143 95
imp 889 1144
imp 1145 95
imp 1146 95
imp 268 1147
imp 1148 95
imp 1149 95
all 1150
imp 1151 95
imp 1152 95
all 1153
imp 1154 95
* 0 133
= 8 1156
imp 1157 95
imp 1034 1158
imp 1159 95
imp 1160 95
all 1161
imp 1162 95
imp 1155 1163
all 1164
all 1165
all 1166
= 655 1009
imp 1168 95
all 1169
imp 1170 95
+ 1014 148
= 20 1172
imp 1173 95
all 1174
imp 1175 95
imp 1176 95
imp 1171 1177
imp 1178 95
imp 1179 95
imp 1007 1180
imp 1181 95
imp 1182 95
imp 268 1183
imp 1184 95
imp 1185 95
all 1186
imp 1187 95
imp 1188 95
all 1189
imp 1190 95
imp 1034 125
imp 1191 1192
all 1193
all 1194
all 1195
all 1196
* 8 816
s 1198
+ 1199 0
= 1200 294
imp 1201 95
all 1202
imp 1203 95
+ 299 1198
= 148 1205
imp 1206 95
all 1207
imp 1208 95
imp 1209 95
imp 1204 1210
imp 1211 95
imp 287 1212
imp 776 1213
all 1214
all 1215
imp 1216 870
imp 1217 95
imp 1218 95
imp 268 1219
imp 1220 95
imp 1221 95
all 1222
imp 1223 95
imp 1224 95
all 1225
imp 1226 95
+ 783 605
= 190 1228
imp 1229 95
all 1230
imp 1231 95
imp 1232 1213
all 1233
all 1234
* 288 133
s 1236
+ 1237 0
+ 605 148
s 1239
* 1240 8
s 1241
= 1238 1242
imp 1243 95
all 1244
imp 1245 95
* 0 1242
+ 1247 1236
= 20 1248
imp 1249 95
all 1250
imp 1251 95
imp 1252 95
imp 1246 1253
imp 1254 95
imp 1255 95
imp 1235 1256
imp 1257 95
imp 1258 95
imp 268 1259
imp 1260 95
imp 1261 95
all 1262
imp 1263 95
imp 1264 95
all 1265
imp 1266 95
imp 1227 1267
all 1268
all 1269
imp 881 1270
all 1271
all 1272
all 1273
= 190 783
imp 1275 95
all 1276
imp 1277 95
imp 1278 1213
all 1279
all 1280
* 882 8
s 1282
= 655 1283
imp 1284 95
all 1285
imp 1286 95
* 0 1283
+ 1288 148
= 20 1289
imp 1290 95
all 1291
imp 1292 95
imp 1293 95
imp 1287 1294
imp 1295 95
imp 1296 95
imp 1281 1297
imp 1298 95
imp 1299 95
imp 268 1300
imp 1301 95
imp 1302 95
all 1303
imp 1304 95
imp 1305 95
all 1306
imp 1307 95
imp 988 1213
all 1309
all 1310
imp 1311 1023
imp 1312 95
imp 1313 95
imp 268 1314
imp 1315 95
imp 1316 95
all 1317
imp 1318 95
imp 1319 95
all 1320
imp 1321 95
imp 1322 1080
imp 1308 1323
imp 153 1324
all 1325
all 1326
all 1327
all 1328
all 1329
* 442 0
= 1331 169
imp 1332 95
all 1333
imp 1334 95
imp 1335 1080
imp 937 1336
all 1337
all 1338
all 1339
= 253 288
imp 1341 95
all 1342
imp 1343 95
v n10
* 8 1345
s 1346
+ 1347 0
= 1348 294
imp 1349 95
all 1350
imp 1351 95
+ 299 1346
= 148 1353
imp 1354 95
all 1355
imp 1356 95
imp 1357 95
imp 1352 1358
imp 1359 95
imp 287 1360
imp 988 1361
all 1362
all 1363
imp 1364 1023
imp 1365 95
imp 1366 95
imp 268 1367
imp 1368 95
imp 1369 95
all 1370
imp 1371 95
imp 1372 95
all 1373
imp 1374 95
= 70 133
imp 1375 1376
all 1377
* 288 0
= 1379 8
imp 1380 95
all 1381
imp 1382 95
imp 1383 95
= 190 816
imp 1385 95
all 1386
imp 1387 95
imp 1388 1361
all 1389
all 1390
s 612
* 1392 8
s 1393
= 758 1394
imp 1395 95
all 1396
imp 1397 95
* 0 1394
+ 1399 133
= 20 1400
imp 1401 95
all 1402
imp 1403 95
imp 1404 95
imp 1398 1405
imp 1406 95
imp 1407 95
imp 1391 1408
imp 1409 95
imp 1410 95
imp 268 1411
imp 1412 95
imp 1413 95
all 1414
imp 1415 95
imp 1416 95
all 1417
imp 1418 95
imp 1419 590
all 1420
= 149 20
imp 1422 95
all 1423
imp 1424 95
imp 1421 1425
imp 1425 1421
imp 1427 95
imp 1426 1428
imp 1429 95
imp 1384 1430
imp 1378 1431
imp 937 1432
imp 1344 1433
all 1434
all 1435
all 1436
all 1437
all 1438
+ 288 0
= 1440 57
imp 1441 95
all 1442
imp 1443 95
imp 1444 936
imp 983 936
imp 1278 1361
all 1447
all 1448
= 758 1283
imp 1450 95
all 1451
imp 1452 95
+ 1288 133
= 20 1454
imp 1455 95
all 1456
imp 1457 95
imp 1458 95
imp 1453 1459
imp 1460 95
imp 1461 95
imp 1449 1462
imp 1463 95
imp 1464 95
imp 268 1465
imp 1466 95
imp 1467 95
all 1468
imp 1469 95
imp 1470 95
all 1471
imp 1472 95
* 0 20
= 1474 148
imp 1475 95
imp 1473 1476
imp 1477 95
imp 1478 95
all 1479
imp 1480 95
= 1379 20
imp 1482 95
all 1483
imp 1484 95
imp 1485 95
imp 1046 1486
imp 1344 1487
imp 1488 95
imp 1481 1489
imp 1490 95
imp 1491 95
imp 1446 1492
imp 1493 95
imp 1494 95
imp 1445 1495
imp 1496 95
imp 1322 1376
imp 1497 1498
all 1499
all 1500
all 1501
all 1502
all 1503
= 149 57
imp 1505 95
all 1506
imp 1507 95
imp 1508 981
imp 936 981
imp 1376 95
imp 1322 1511
imp 1512 95
imp 1513 95
all 1514
imp 1515 95
= 253 148
imp 1517 95
all 1518
imp 1519 95
* 148 0
= 1521 8
imp 1522 95
all 1523
imp 1524 95
imp 1525 95
imp 937 1526
imp 1520 1527
imp 1528 95
imp 1516 1529
imp 1530 95
imp 1531 95
imp 1510 1532
imp 1533 95
imp 1534 95
imp 1509 1535
imp 1536 95
all 1498
imp 1537 1538
all 1539
all 1540
all 1541
all 1542
imp 1537 1528
all 1544
all 1545
all 1546
all 1547
= 655 133
imp 1549 95
all 1550
imp 1551 95
s 167
+ 1553 0
= 1554 169
imp 1555 95
all 1556
imp 1557 95
imp 129 1558
imp 334 1559
imp 1552 1560
all 1561
all 1562
all 1563
all 1564
imp 1537 95
all 1566
imp 1567 95
imp 1568 95
all 1569
imp 1570 95
all 1571
all 1572
imp 1034 377
all 1574
imp 1444 981
imp 1375 1511
imp 1577 95
imp 1578 95
all 1579
imp 1580 95
imp 937 1384
imp 1344 1582
imp 1583 95
imp 1581 1584
imp 1585 95
imp 1586 95
imp 1510 1587
imp 1588 95
imp 1589 95
imp 1576 1590
imp 1591 95
imp 1592 95
all 1593
imp 1594 95
imp 1595 142
all 1596
imp 1575 1597
imp 1597 1575
imp 1599 95
imp 1598 1600
imp 1601 95
imp 213 1602
imp 1045 1603
all 1604
all 1605
all 1606
= 0 133
imp 957 1608
imp 590 1609
all 1610
imp 1611 95
imp 1045 1612
imp 1613 95
imp 1508 936
= 148 1
imp 1616 936
imp 1281 1462
imp 1618 95
imp 1619 95
imp 268 1620
imp 1621 95
imp 1622 95
all 1623
imp 1624 95
imp 1625 95
all 1626
imp 1627 95
= 70 288
imp 1629 95
imp 1628 1630
imp 1631 95
imp 1632 95
all 1633
imp 1634 95
imp 1616 95
imp 1636 1526
imp 1520 1637
imp 1638 95
imp 1635 1639
imp 1640 95
imp 1641 95
imp 1617 1642
imp 1643 95
imp 1644 95
imp 1615 1645
imp 1646 95
imp 1647 95
all 1648
imp 1649 95
imp 1614 1650
imp 1614 95
imp 1652 981
imp 1653 95
imp 1651 1654
imp 1655 95
imp 881 590
imp 1656 1657
all 1658
all 1659
all 1660
all 1661
imp 981 95
= 65 605
imp 1664 95
all 1665
imp 1666 95
= 0 288
imp 957 1668
imp 1667 1669
all 1670
imp 1671 95
imp 1344 1672
imp 1673 95
+ 605 0
= 1675 57
imp 1676 95
all 1677
imp 1678 95
imp 1679 936
v n11
* 8 1681
s 1682
+ 1683 0
= 1684 294
imp 1685 95
all 1686
imp 1687 95
+ 299 1682
= 148 1689
imp 1690 95
all 1691
imp 1692 95
imp 1693 95
imp 1688 1694
imp 1695 95
imp 287 1696
imp 1278 1697
all 1698
all 1699
imp 1700 1462
imp 1701 95
imp 1702 95
imp 268 1703
imp 1704 95
imp 1705 95
all 1706
imp 1707 95
imp 1708 95
all 1709
imp 1710 95
imp 1711 1630
imp 1712 95
imp 1713 95
all 1714
imp 1715 95
= 253 605
imp 1717 95
all 1718
imp 1719 95
* 605 0
= 1721 8
imp 1722 95
all 1723
imp 1724 95
imp 1725 95
imp 1636 1726
imp 1720 1727
imp 1728 95
imp 1716 1729
imp 1730 95
imp 1731 95
imp 1617 1732
imp 1733 95
imp 1734 95
imp 1680 1735
imp 1736 95
imp 1737 95
all 1738
imp 1739 95
imp 1674 1740
imp 1674 95
imp 1742 981
imp 1743 95
imp 1741 1744
imp 1745 95
imp 1679 981
imp 988 1697
all 1748
all 1749
imp 1750 1023
imp 1751 95
imp 1752 95
imp 268 1753
imp 1754 95
imp 1755 95
all 1756
imp 1757 95
imp 1758 95
all 1759
imp 1760 95
imp 1761 1036
imp 1762 95
imp 1763 95
all 1764
imp 1765 95
imp 1046 1726
imp 1720 1767
imp 1768 95
imp 1766 1769
imp 1770 95
imp 1771 95
imp 984 1772
imp 1773 95
imp 1774 95
imp 1747 1775
imp 1776 95
imp 1777 95
all 1778
imp 1779 95
imp 1674 1780
imp 1742 212
imp 1782 95
imp 1781 1783
imp 1784 95
imp 1785 129
imp 1746 1786
all 1787
all 1788
imp 213 1789
imp 1663 1790
imp 1080 1791
all 1792
all 1793
all 1794
imp 1071 95
all 1796
imp 1797 95
all 1798
all 1799
imp 1322 590
all 1801
imp 1537 1802
all 1803
all 1804
all 1805
all 1806
= 1 1
imp 1808 981
= 70 1
imp 1810 95
imp 1034 1811
imp 1812 95
imp 1813 95
all 1814
imp 1815 95
imp 1808 95
imp 1817 1051
imp 1045 1818
imp 1819 95
imp 1816 1820
imp 1821 95
imp 1822 95
imp 1809 1823
imp 1824 95
imp 1825 95
imp 982 1826
imp 1827 95
imp 1828 981
all 1829
all 1830
all 1831
imp 1537 1509
all 1833
all 1834
all 1835
all 1836
imp 1679 983
imp 1616 983
imp 1388 1697
all 1840
all 1841
imp 1842 1408
imp 1843 95
imp 1844 95
imp 268 1845
imp 1846 95
imp 1847 95
all 1848
imp 1849 95
imp 1850 95
all 1851
imp 1852 95
= 1156 288
imp 1854 95
imp 1853 1855
imp 1856 95
imp 1857 95
all 1858
imp 1859 95
= 1721 133
imp 1861 95
all 1862
imp 1863 95
imp 1864 95
imp 1636 1865
imp 1720 1866
imp 1867 95
imp 1860 1868
imp 1869 95
imp 1870 95
imp 1839 1871
imp 1872 95
imp 1873 95
imp 1838 1874
imp 1875 95
imp 1616 981
imp 1761 1630
imp 1878 95
imp 1879 95
all 1880
imp 1881 95
imp 1882 1729
imp 1883 95
imp 1884 95
imp 1877 1885
imp 1886 95
imp 1887 95
imp 1747 1888
imp 1889 95
= 133 8
imp 1890 1891
imp 1876 1892
all 1893
all 1894
all 1895
all 1896
all 1897
all 1898
imp 1473 1036
imp 1900 95
imp 1901 95
all 1902
imp 1903 95
imp 1046 1384
imp 1344 1905
imp 1906 95
imp 1904 1907
imp 1908 95
imp 1909 95
imp 1446 1910
imp 1911 95
imp 1912 95
imp 1445 1913
imp 1914 95
imp 1915 95
all 1916
imp 1917 95
imp 1375 1036
imp 1919 95
imp 1920 95
all 1921
imp 1922 95
imp 1923 1907
imp 1924 95
imp 1925 95
imp 984 1926
imp 1927 95
imp 1928 95
imp 1576 1929
imp 1930 95
imp 1931 95
all 1932
imp 1933 95
imp 1934 125
imp 1918 1935
all 1936
all 1937
all 1938
all 1939
= 0 148
imp 957 1941
imp 461 1942
all 1943
imp 1944 95
imp 1520 1945
imp 1946 95
imp 1947 1595
imp 1947 95
imp 1949 212
imp 1950 95
imp 1948 1951
imp 1952 95
imp 1953 142
all 1954
imp 1575 1955
imp 1955 1575
imp 1957 95
imp 1956 1958
imp 1959 95
imp 213 1960
imp 1614 1961
all 1962
all 1963
all 1964
imp 1322 1630
imp 1966 95
imp 1967 95
all 1968
imp 1969 95
imp 1970 1639
imp 1971 95
imp 1972 95
imp 1877 1973
imp 1974 95
imp 1975 95
imp 1509 1976
imp 1977 95
imp 1978 95
all 1979
imp 1980 95
imp 1614 1981
imp 1652 212
imp 1983 95
imp 1982 1984
imp 1985 95
imp 1986 125
imp 1656 1987
all 1988
all 1989
all 1990
all 1991
= 605 1
imp 1993 95
= 288 1
imp 1995 95
= 1379 612
imp 1997 95
all 1998
imp 1999 95
= 1379 605
imp 2001 95
all 2002
imp 2003 95
= 65 783
imp 2005 95
all 2006
imp 2007 95
= 65 612
imp 2009 95
all 2010
imp 2011 95
imp 2012 1667
imp 2008 2013
all 2014
imp 2015 95
imp 2004 2016
imp 2017 95
imp 2018 95
imp 2000 2019
imp 2020 95
imp 1444 983
= 612 1
imp 2023 983
= 70 783
imp 2025 95
imp 1419 2026
imp 2027 95
imp 2028 95
all 2029
imp 2030 95
imp 2023 95
imp 2032 1384
imp 1344 2033
imp 2034 95
imp 2031 2035
imp 2036 95
imp 2037 95
imp 2024 2038
imp 2039 95
imp 2040 95
imp 2022 2041
imp 2042 95
imp 2043 95
all 2044
imp 2045 95
imp 1947 2046
imp 1949 936
imp 2048 95
imp 2047 2049
imp 2050 95
imp 1993 936
= 70 612
imp 2053 95
imp 1473 2054
imp 2055 95
imp 2056 95
all 2057
imp 2058 95
imp 1994 1384
imp 1344 2060
imp 2061 95
imp 2059 2062
imp 2063 95
imp 2064 95
imp 2052 2065
imp 2066 95
imp 2067 95
imp 1445 2068
imp 2069 95
imp 2070 95
all 2071
imp 2072 95
imp 1947 2073
imp 1949 981
imp 2075 95
imp 2074 2076
imp 2077 95
imp 1995 981
= 70 605
imp 2080 95
imp 1375 2081
imp 2082 95
imp 2083 95
all 2084
imp 2085 95
imp 1996 1384
imp 1344 2087
imp 2088 95
imp 2086 2089
imp 2090 95
imp 2091 95
imp 2079 2092
imp 2093 95
imp 2094 95
imp 1576 2095
imp 2096 95
imp 2097 95
all 2098
imp 2099 95
imp 1947 2100
imp 2101 1951
imp 2102 95
imp 138 970
imp 468 958
imp 2105 95
imp 2104 2106
imp 2107 95
imp 2103 2108
imp 2078 2109
imp 2051 2110
imp 2021 2111
imp 1996 2112
imp 1994 2113
all 2114
all 2115
all 2116
all 2117
all 2118
all 2119
all 2120
imp 237 95
all 2122
imp 2123 95
imp 2124 212
all 2125
imp 377 377
imp 108 2127
all 2128
imp 2129 95
imp 98 2130
imp 2131 95
imp 2132 95
imp 108 2133
imp 2134 95
all 2135
+ 75 0
= 2137 133
imp 2138 95
imp 516 2139
imp 2140 95
imp 2141 95
all 2142
imp 2143 95
imp 2144 95
all 2145
imp 2146 95
imp 338 2147
all 2148
all 2149
imp 936 1608
+ 347 8
= 2152 148
imp 2153 95
all 2154
imp 2155 95
imp 2156 95
imp 516 2157
imp 2158 95
imp 586 2159
imp 2160 95
imp 2151 2161
imp 2162 95
imp 2141 2163
all 2164
all 2165
all 2166
all 2167
imp 981 970
+ 76 8
= 2170 133
imp 2171 95
all 2172
imp 2173 95
imp 2174 95
imp 472 2175
imp 2176 95
imp 334 2177
imp 2178 95
imp 2169 2179
imp 2180 95
imp 2181 95
all 2182
imp 2183 95
all 2184
all 2185
imp 590 377
imp 509 2187
all 2188
imp 2189 95
imp 509 2190
imp 2191 95
imp 2192 95
imp 377 2193
imp 2194 95
imp 946 2195
all 2196
all 2197
all 2198
= 347 21
imp 2200 95
all 2201
imp 2202 95
imp 2203 1050
imp 351 2204
all 2205
all 2206
all 2207
imp 2203 351
imp 1050 2209
all 2210
all 2211
all 2212
+ 20 169
+ 1 347
= 2214 2215
imp 2216 95
all 2217
imp 2218 95
imp 2219 95
all 2220
imp 2221 95
imp 2222 1080
all 2223
all 2224
* 288 8
+ 148 2226
+ 133 1379
= 2227 2228
imp 2229 95
all 2230
imp 2231 95
imp 2232 95
all 2233
imp 2234 95
+ 133 2226
+ 20 1379
= 2236 2237
imp 2238 95
all 2239
imp 2240 95
imp 2241 95
all 2242
imp 2243 95
= 2227 2237
imp 2245 95
all 2246
imp 2247 95
imp 2248 95
all 2249
imp 2250 95
imp 2244 2251
imp 2235 2252
all 2253
all 2254
all 2255
all 2256
* 148 8
+ 133 2258
+ 20 1521
= 2259 2260
imp 2261 95
all 2262
imp 2263 95
imp 2264 95
all 2265
imp 2266 95
+ 20 2258
+ 133 1521
= 2268 2269
imp 2270 95
all 2271
imp 2272 95
imp 2273 95
all 2274
imp 2275 95
imp 2267 2276
all 2277
all 2278
all 2279
= 1521 133
imp 2281 95
all 2282
imp 2283 95
imp 2267 2244
imp 2284 2285
all 2286
all 2287
all 2288
all 2289
imp 1080 2222
all 2291
all 2292
imp 461 377
imp 590 2294
all 2295
imp 2296 95
imp 590 2297
imp 2298 95
imp 2299 95
imp 509 2300
imp 2301 95
imp 509 2294
all 2303
imp 2304 95
imp 590 2305
imp 2306 95
imp 2307 95
imp 377 2308
imp 2309 95
imp 2302 2310
imp 2235 2311
all 2312
all 2313
all 2314
all 2315
= 10 148
imp 2317 95
all 2318
imp 2319 95
+ 442 0
= 2321 148
imp 2322 95
imp 2320 2323
imp 2324 95
imp 2325 95
all 2326
imp 2327 95
imp 586 2328
imp 2329 95
imp 1510 2330
imp 2331 95
imp 2141 2332
all 2333
all 2334
all 2335
all 2336
imp 981 212
imp 334 2144
imp 2339 95
imp 2338 2340
imp 2341 95
imp 2342 95
all 2343
imp 2344 95
all 2345
all 2346
= 758 288
imp 2348 95
all 2349
imp 2350 95
* 148 133
+ 2352 20
= 2353 288
imp 2354 95
imp 2351 2355
imp 2356 95
= 10 288
imp 2358 95
all 2359
imp 2360 95
+ 2258 0
= 2362 288
imp 2363 95
imp 2361 2364
imp 2365 95
= 20 0
imp 2367 95
imp 1891 2368
imp 2369 95
imp 2366 2370
imp 2357 2371
all 2372
all 2373
all 2374
all 2375
all 2376
all 2377
imp 2163 2141
imp 2332 2379
imp 586 2380
all 2381
all 2382
all 2383
all 2384
imp 2163 2138
imp 2332 2386
all 2387
all 2388
all 2389
all 2390
+ 148 347
= 2214 2392
imp 2393 95
all 2394
imp 2395 95
imp 2396 95
all 2397
imp 2398 95
imp 2181 2399
all 2400
all 2401
all 2402
= 8 20
imp 983 2404
= 190 148
imp 2406 95
all 2407
imp 2408 95
+ 1521 20
= 2410 133
imp 2411 95
all 2412
imp 2413 95
imp 2414 95
imp 2409 2415
imp 2416 95
imp 453 2417
imp 2418 95
imp 2405 2419
imp 2420 95
imp 461 2187
all 2422
imp 2423 95
imp 509 2424
imp 2425 95
imp 2426 95
imp 590 2427
imp 2428 95
imp 2310 2429
imp 2421 2430
all 2431
all 2432
all 2433
all 2434
imp 946 95
all 2436
imp 2437 95
imp 468 2438
all 2439
all 2440
all 2441
all 2438
all 2443
imp 213 129
imp 1080 2445
all 2446
all 2447
imp 377 125
imp 1080 2449
all 2450
all 2451
= 1521 20
imp 2453 95
all 2454
imp 2455 95
imp 1525 1050
imp 1383 2457
all 2458
imp 2459 95
imp 351 2460
imp 2461 95
imp 2462 95
imp 2456 2463
imp 2464 95
imp 1525 1080
imp 1383 2466
all 2467
imp 2468 95
imp 1050 2469
imp 2470 95
imp 2471 95
imp 1525 2472
imp 2473 95
imp 2474 125
imp 2465 2475
all 2476
all 2477
all 2478
all 2479
imp 936 212
+ 169 0
= 2482 148
imp 2483 95
imp 2320 2484
imp 2485 95
imp 2486 95
all 2487
imp 2488 95
imp 586 2489
imp 2490 95
imp 2481 2491
imp 2492 95
imp 2493 125
imp 2332 2494
all 2495
all 2496
all 2497
all 2498
= 2482 20
imp 2500 95
imp 2320 2501
imp 2502 95
imp 2503 95
all 2504
imp 2505 95
imp 586 2506
imp 2507 95
imp 2481 2508
imp 2509 95
imp 2510 1077
imp 351 2511
all 2512
all 2513
all 2514
imp 1080 1335
all 2516
all 2517
all 2518
= 347 288
imp 2520 95
all 2521
imp 2522 95
= 347 148
imp 2524 95
all 2525
imp 2526 95
imp 461 590
imp 1667 2528
all 2529
imp 2530 95
imp 2527 2531
imp 2532 95
imp 2533 95
imp 2523 2534
imp 2535 95
* 20 288
= 65 2537
imp 2538 95
all 2539
imp 2540 95
* 20 148
= 65 2542
imp 2543 95
all 2544
imp 2545 95
* 20 133
= 65 2547
imp 2548 95
all 2549
imp 2550 95
imp 2546 2551
imp 2541 2552
imp 2536 2553
all 2554
all 2555
all 2556
all 2557
all 2558
imp 1808 212
= 325 1
imp 2561 95
all 2562
imp 2563 95
= 10 1
imp 2565 95
all 2566
imp 2567 95
* 1 8
+ 2569 0
= 2570 20
imp 2571 95
imp 2568 2572
imp 2573 95
imp 2574 95
all 2575
imp 2576 95
imp 2564 2577
imp 2578 95
imp 2560 2579
imp 2580 95
imp 2581 212
all 2582
all 2583
= 76 148
imp 2585 95
all 2586
imp 2587 95
= 76 133
imp 2589 95
all 2590
imp 2591 95
imp 590 509
imp 461 2593
all 2594
imp 2595 95
imp 2592 2596
imp 2597 95
imp 2598 95
imp 2588 2599
imp 2600 95
= 2137 2352
imp 2602 95
imp 516 2603
imp 2604 95
imp 2605 95
all 2606
imp 2607 95
imp 334 2608
imp 2609 95
imp 2338 2610
imp 2611 95
imp 2612 2474
imp 2601 2613
all 2614
all 2615
all 2616
all 2617
= 65 442
imp 2474 2619
imp 2601 2620
all 2621
all 2622
all 2623
all 2624
imp 1890 95
all 2626
imp 2627 95
imp 2628 970
all 2629
imp 1537 2630
all 2631
all 2632
all 2633
all 2634
imp 125 1080
all 2636
all 2637
imp 377 956
imp 509 2639
all 2640
= 61 20
imp 2642 95
all 2643
imp 2644 95
= 65 57
imp 2646 95
all 2647
imp 2648 95
imp 377 2649
imp 509 2650
all 2651
imp 2652 95
imp 103 2653
imp 2654 95
imp 2655 95
imp 2645 2656
imp 2657 95
imp 2641 2658
all 2659
all 2660
imp 509 956
imp 377 2662
all 2663
imp 2619 95
all 2665
imp 2666 95
imp 2667 509
imp 509 2667
imp 2669 95
imp 2668 2670
imp 2671 95
imp 2664 2672
all 2673
all 2674
all 2675
imp 590 956
imp 377 2677
all 2678
imp 2667 377
imp 377 2667
imp 2681 95
imp 2680 2682
imp 2683 95
imp 2679 2684
all 2685
all 2686
all 2687
imp 351 95
imp 355 95
imp 1051 2690
imp 2689 2691
imp 1614 2692
all 2693
all 2694
all 2695
= 253 612
imp 2697 95
all 2698
imp 2699 95
= 0 612
imp 957 2701
imp 2008 2702
all 2703
imp 2704 95
imp 2700 2705
imp 2706 95
+ 612 0
= 2708 57
imp 2709 95
all 2710
imp 2711 95
imp 2712 983
imp 1995 983
v n12
* 8 2715
s 2716
+ 2717 0
= 2718 294
imp 2719 95
all 2720
imp 2721 95
+ 299 2716
= 148 2723
imp 2724 95
all 2725
imp 2726 95
imp 2727 95
imp 2722 2728
imp 2729 95
imp 287 2730
imp 1388 2731
all 2732
all 2733
imp 2734 1408
imp 2735 95
imp 2736 95
imp 268 2737
imp 2738 95
imp 2739 95
all 2740
imp 2741 95
imp 2742 95
all 2743
imp 2744 95
= 1474 605
imp 2746 95
imp 2745 2747
imp 2748 95
imp 2749 95
all 2750
imp 2751 95
* 612 0
= 2753 20
imp 2754 95
all 2755
imp 2756 95
imp 2757 95
imp 1996 2758
imp 2700 2759
imp 2760 95
imp 2752 2761
imp 2762 95
imp 2763 95
imp 2714 2764
imp 2765 95
imp 2766 95
imp 2713 2767
imp 2768 95
imp 2712 936
imp 1278 2731
all 2771
all 2772
imp 2773 1462
imp 2774 95
imp 2775 95
imp 268 2776
imp 2777 95
imp 2778 95
all 2779
imp 2780 95
imp 2781 95
all 2782
imp 2783 95
imp 2784 1630
imp 2785 95
imp 2786 95
all 2787
imp 2788 95
= 2753 8
imp 2790 95
all 2791
imp 2792 95
imp 2793 95
imp 1636 2794
imp 2700 2795
imp 2796 95
imp 2789 2797
imp 2798 95
imp 2799 95
imp 1617 2800
imp 2801 95
imp 2802 95
imp 2770 2803
imp 2804 95
+ 133 20
= 2806 1
imp 2712 2807
* 288 148
= 2809 1
imp 2810 2807
+ 816 783
= 190 2812
imp 2813 95
all 2814
imp 2815 95
imp 2816 2731
all 2817
all 2818
+ 612 605
s 2820
* 2821 8
s 2822
= 758 2823
imp 2824 95
all 2825
imp 2826 95
* 0 2823
+ 2828 133
= 20 2829
imp 2830 95
all 2831
imp 2832 95
imp 2833 95
imp 2827 2834
imp 2835 95
imp 2836 95
imp 2819 2837
imp 2838 95
imp 2839 95
imp 268 2840
imp 2841 95
imp 2842 95
all 2843
imp 2844 95
imp 2845 95
all 2846
imp 2847 95
* 0 75
* 605 288
= 2849 2850
imp 2851 95
imp 2848 2852
imp 2853 95
imp 2854 95
all 2855
imp 2856 95
imp 2810 95
= 2753 75
imp 2859 95
all 2860
imp 2861 95
imp 2862 95
imp 2858 2863
imp 2700 2864
imp 2865 95
imp 2857 2866
imp 2867 95
imp 2868 95
imp 2811 2869
imp 2870 95
imp 2871 95
imp 2808 2872
imp 2873 95
imp 2805 2874
imp 2769 2875
imp 1636 2876
imp 1996 2877
imp 2707 2878
all 2879
all 2880
all 2881
all 2882
all 2883
all 2884
all 2885
imp 2810 983
= 70 2850
imp 2888 95
imp 2745 2889
imp 2890 95
imp 2891 95
all 2892
imp 2893 95
imp 2858 2794
imp 2700 2895
imp 2896 95
imp 2894 2897
imp 2898 95
imp 2899 95
imp 2887 2900
imp 2901 95
imp 2902 95
imp 2713 2903
imp 2904 95
imp 2905 95
all 2906
imp 2907 95
imp 1995 936
imp 2784 2081
imp 2910 95
imp 2911 95
all 2912
imp 2913 95
imp 1996 2794
imp 2700 2915
imp 2916 95
imp 2914 2917
imp 2918 95
imp 2919 95
imp 2909 2920
imp 2921 95
imp 2922 95
imp 2770 2923
imp 2924 95
imp 2925 95
all 2926
imp 2927 95
imp 2712 981
imp 988 2731
all 2930
all 2931
imp 2932 1023
imp 2933 95
imp 2934 95
imp 268 2935
imp 2936 95
imp 2937 95
all 2938
imp 2939 95
imp 2940 95
all 2941
imp 2942 95
imp 2943 1630
imp 2944 95
imp 2945 95
all 2946
imp 2947 95
imp 2948 2797
imp 2949 95
imp 2950 95
imp 1877 2951
imp 2952 95
imp 2953 95
imp 2929 2954
imp 2955 95
imp 2956 95
all 2957
imp 2958 95
= 20 11
imp 2959 2960
imp 2928 2961
imp 2908 2962
all 2963
all 2964
all 2965
imp 213 2966
imp 1663 2967
imp 1614 2968
all 2969
all 2970
all 2971
= 0 605
imp 957 2973
imp 2012 2974
all 2975
imp 2976 95
imp 1720 2977
imp 2978 95
imp 2979 2908
imp 2979 95
imp 2981 936
imp 2982 95
imp 2980 2983
imp 2984 95
imp 2979 2928
imp 2981 981
imp 2987 95
imp 2986 2988
imp 2989 95
imp 2979 2959
imp 2981 212
imp 2992 95
imp 2991 2993
imp 2994 95
imp 2995 2960
imp 2990 2996
imp 2985 2997
all 2998
all 2999
all 3000
imp 213 3001
imp 1663 3002
all 3003
all 3004
all 3005
= 2753 288
imp 3007 95
all 3008
imp 3009 95
= 1721 288
imp 3011 95
all 3012
imp 3013 95
* 783 0
= 3015 8
imp 3016 95
all 3017
imp 3018 95
imp 2793 1725
imp 3019 3020
all 3021
imp 3022 95
imp 3014 3023
imp 3024 95
imp 3025 95
imp 3010 3026
imp 3027 95
imp 138 958
imp 468 970
imp 3030 95
imp 3029 3031
imp 3032 95
imp 2103 3033
imp 2078 3034
imp 2051 3035
imp 3028 3036
imp 1996 3037
imp 1994 3038
all 3039
all 3040
all 3041
all 3042
all 3043
all 3044
all 3045
= 2137 1
imp 3047 95
imp 516 3048
imp 3049 95
imp 3050 95
all 3051
imp 3052 95
imp 334 3053
imp 3054 95
imp 2338 3055
imp 3056 95
imp 3057 212
all 3058
all 3059
imp 1828 95
all 3061
imp 3062 95
imp 3063 212
all 3064
all 3065
imp 976 3063
imp 3067 1069
imp 3068 95
imp 3069 212
all 3070
all 3071
= 1721 612
imp 3073 95
all 3074
imp 3075 95
imp 1995 1616
= 325 605
imp 3078 95
all 3079
imp 3080 95
= 10 612
imp 3082 95
all 3083
imp 3084 95
+ 2850 0
= 3086 612
imp 3087 95
imp 3085 3088
imp 3089 95
imp 3090 95
all 3091
imp 3092 95
imp 3081 3093
imp 3094 95
imp 3077 3095
imp 3096 95
imp 468 222
imp 138 212
imp 3099 95
imp 3098 3100
imp 3101 95
imp 2103 3102
imp 2078 3103
imp 2051 3104
imp 3097 3105
imp 3076 3106
all 3107
all 3108
all 3109
all 3110
all 3111
all 3112
all 3113
imp 3114 95
imp 3046 3115
imp 3116 95
imp 3117 95
imp 2121 3118
imp 3119 95
hyp
mp 929 3121 3121
mp 2121 3121 3121
mp 3046 3121 3121
mp 3114 3124 3121
intro 3125
mp 3117 3123 3126
intro 3127
mp 3120 3122 3128
intro 3129
intro 3130
= 2850 1
imp 3132 983
* 612 605
= 70 3134
imp 3135 95
imp 1419 3136
imp 3137 95
imp 3138 95
all 3139
imp 3140 95
imp 3132 95
imp 3142 1384
imp 1344 3143
imp 3144 95
imp 3141 3145
imp 3146 95
imp 3147 95
imp 3133 3148
imp 3149 95
imp 3150 95
imp 2022 3151
imp 3152 95
imp 3153 95
all 3154
imp 3155 95
imp 1947 3156
imp 3157 2049
imp 3158 95
imp 1679 1616
= 3134 1
imp 3161 1616
= 190 1345
imp 3163 95
all 3164
imp 3165 95
imp 3166 1697
all 3167
all 3168
s 783
* 3170 8
s 3171
= 758 3172
imp 3173 95
all 3174
imp 3175 95
* 0 3172
+ 3177 133
= 20 3178
imp 3179 95
all 3180
imp 3181 95
imp 3182 95
imp 3176 3183
imp 3184 95
imp 3185 95
imp 3169 3186
imp 3187 95
imp 3188 95
imp 268 3189
imp 3190 95
imp 3191 95
all 3192
imp 3193 95
imp 3194 95
all 3195
imp 3196 95
* 783 612
= 70 3198
imp 3199 95
imp 3197 3200
imp 3201 95
imp 3202 95
all 3203
imp 3204 95
imp 3161 95
imp 3206 1726
imp 1720 3207
imp 3208 95
imp 3205 3209
imp 3210 95
imp 3211 95
imp 3162 3212
imp 3213 95
imp 3214 95
imp 3160 3215
imp 3216 95
imp 3217 95
all 3218
imp 3219 95
imp 1674 3220
imp 1742 983
imp 3222 95
imp 3221 3223
imp 3224 95
imp 1853 2026
imp 3226 95
imp 3227 95
all 3228
imp 3229 95
imp 2032 1726
imp 1720 3231
imp 3232 95
imp 3230 3233
imp 3234 95
imp 3235 95
imp 2024 3236
imp 3237 95
imp 3238 95
imp 1838 3239
imp 3240 95
imp 3241 95
all 3242
imp 3243 95
imp 1674 3244
imp 1742 936
imp 3246 95
imp 3245 3247
imp 3248 95
imp 1993 981
imp 1761 2054
imp 3251 95
imp 3252 95
all 3253
imp 3254 95
imp 1994 1726
imp 1720 3256
imp 3257 95
imp 3255 3258
imp 3259 95
imp 3260 95
imp 3250 3261
imp 3262 95
imp 3263 95
imp 1747 3264
imp 3265 95
imp 3266 95
all 3267
imp 3268 95
imp 1674 3269
imp 3270 1783
imp 3271 95
= 133 28
imp 3272 3273
imp 3249 3274
imp 3225 3275
imp 2712 1995
= 3198 1
imp 3278 1995
= 190 1681
imp 3280 95
all 3281
imp 3282 95
imp 3283 2731
all 3284
all 3285
s 816
* 3287 8
s 3288
= 758 3289
imp 3290 95
all 3291
imp 3292 95
* 0 3289
+ 3294 133
= 20 3295
imp 3296 95
all 3297
imp 3298 95
imp 3299 95
imp 3293 3300
imp 3301 95
imp 3302 95
imp 3286 3303
imp 3304 95
imp 3305 95
imp 268 3306
imp 3307 95
imp 3308 95
all 3309
imp 3310 95
imp 3311 95
all 3312
imp 3313 95
* 816 783
= 70 3315
imp 3316 95
imp 3314 3317
imp 3318 95
imp 3319 95
all 3320
imp 3321 95
imp 3278 95
imp 3323 2794
imp 2700 3324
imp 3325 95
imp 3322 3326
imp 3327 95
imp 3328 95
imp 3279 3329
imp 3330 95
imp 3331 95
imp 3277 3332
imp 3333 95
imp 3334 95
all 3335
imp 3336 95
imp 2979 3337
imp 2981 1616
imp 3339 95
imp 3338 3340
imp 3341 95
= 783 1
imp 3343 936
= 70 816
imp 3345 95
imp 2784 3346
imp 3347 95
imp 3348 95
all 3349
imp 3350 95
imp 3343 95
imp 3352 2794
imp 2700 3353
imp 3354 95
imp 3351 3355
imp 3356 95
imp 3357 95
imp 3344 3358
imp 3359 95
imp 3360 95
imp 2770 3361
imp 3362 95
imp 3363 95
all 3364
imp 3365 95
imp 2979 3366
imp 3367 2988
imp 3368 95
imp 2023 981
imp 2943 2026
imp 3371 95
imp 3372 95
all 3373
imp 3374 95
imp 2032 2794
imp 2700 3376
imp 3377 95
imp 3375 3378
imp 3379 95
imp 3380 95
imp 3370 3381
imp 3382 95
imp 3383 95
imp 2929 3384
imp 3385 95
imp 3386 95
all 3387
imp 3388 95
imp 2979 3389
imp 3390 2993
imp 3391 95
= 148 11
imp 3392 3393
imp 3369 3394
imp 3342 3395
all 3396
+ 783 0
= 3398 57
imp 3399 95
all 3400
imp 3401 95
imp 3402 983
= 3315 1
imp 3404 983
v n13
* 8 3406
s 3407
+ 3408 0
= 3409 294
imp 3410 95
all 3411
imp 3412 95
+ 299 3407
= 148 3414
imp 3415 95
all 3416
imp 3417 95
imp 3418 95
imp 3413 3419
imp 3420 95
imp 287 3421
imp 1388 3422
all 3423
all 3424
imp 3425 1408
imp 3426 95
imp 3427 95
imp 268 3428
imp 3429 95
imp 3430 95
all 3431
imp 3432 95
imp 3433 95
all 3434
imp 3435 95
* 1345 816
= 70 3437
imp 3438 95
imp 3436 3439
imp 3440 95
imp 3441 95
all 3442
imp 3443 95
= 253 783
imp 3445 95
all 3446
imp 3447 95
imp 3404 95
imp 3019 95
imp 3449 3450
imp 3448 3451
imp 3452 95
imp 3444 3453
imp 3454 95
imp 3455 95
imp 3405 3456
imp 3457 95
imp 3458 95
imp 3403 3459
imp 3460 95
imp 3461 95
all 3462
imp 3463 95
imp 2707 3464
imp 2707 95
imp 3466 936
imp 3467 95
imp 3465 3468
imp 3469 95
imp 3402 936
= 816 1
imp 3472 936
imp 1278 3422
all 3474
all 3475
imp 3476 1462
imp 3477 95
imp 3478 95
imp 268 3479
imp 3480 95
imp 3481 95
all 3482
imp 3483 95
imp 3484 95
all 3485
imp 3486 95
= 70 1345
imp 3488 95
imp 3487 3489
imp 3490 95
imp 3491 95
all 3492
imp 3493 95
imp 3472 95
imp 3495 3450
imp 3448 3496
imp 3497 95
imp 3494 3498
imp 3499 95
imp 3500 95
imp 3473 3501
imp 3502 95
imp 3503 95
imp 3471 3504
imp 3505 95
imp 3506 95
all 3507
imp 3508 95
imp 2707 3509
imp 3466 981
imp 3511 95
imp 3510 3512
imp 3513 95
imp 3402 981
imp 3343 981
imp 988 3422
all 3517
all 3518
imp 3519 1023
imp 3520 95
imp 3521 95
imp 268 3522
imp 3523 95
imp 3524 95
all 3525
imp 3526 95
imp 3527 95
all 3528
imp 3529 95
imp 3530 3346
imp 3531 95
imp 3532 95
all 3533
imp 3534 95
imp 3352 3450
imp 3448 3536
imp 3537 95
imp 3535 3538
imp 3539 95
imp 3540 95
imp 3516 3541
imp 3542 95
imp 3543 95
imp 3515 3544
imp 3545 95
imp 3546 95
all 3547
imp 3548 95
imp 2707 3549
imp 3466 212
imp 3551 95
imp 3550 3552
imp 3553 95
imp 3554 2960
imp 3514 3555
imp 3470 3556
all 3557
all 3558
= 65 816
imp 3560 95
all 3561
imp 3562 95
= 0 783
imp 957 3564
imp 3563 3565
all 3566
imp 3567 95
imp 3448 3568
imp 3569 95
+ 816 0
= 3571 57
imp 3572 95
all 3573
imp 3574 95
imp 3575 983
* 1345 148
= 3577 1
imp 3578 983
v n14
* 8 3580
s 3581
+ 3582 0
= 3583 294
imp 3584 95
all 3585
imp 3586 95
+ 299 3581
= 148 3588
imp 3589 95
all 3590
imp 3591 95
imp 3592 95
imp 3587 3593
imp 3594 95
imp 287 3595
imp 1388 3596
all 3597
all 3598
imp 3599 1408
imp 3600 95
imp 3601 95
imp 268 3602
imp 3603 95
imp 3604 95
all 3605
imp 3606 95
imp 3607 95
all 3608
imp 3609 95
* 1681 288
= 70 3611
imp 3612 95
imp 3610 3613
imp 3614 95
imp 3615 95
all 3616
imp 3617 95
= 253 816
imp 3619 95
all 3620
imp 3621 95
imp 3578 95
* 816 0
= 3624 8
imp 3625 95
all 3626
imp 3627 95
imp 3628 95
imp 3623 3629
imp 3622 3630
imp 3631 95
imp 3618 3632
imp 3633 95
imp 3634 95
imp 3579 3635
imp 3636 95
imp 3637 95
imp 3576 3638
imp 3639 95
imp 3640 95
all 3641
imp 3642 95
imp 3570 3643
imp 3570 95
imp 3645 936
imp 3646 95
imp 3644 3647
imp 3648 95
imp 3575 936
= 1345 1
imp 3651 936
imp 1278 3596
all 3653
all 3654
imp 3655 1462
imp 3656 95
imp 3657 95
imp 268 3658
imp 3659 95
imp 3660 95
all 3661
imp 3662 95
imp 3663 95
all 3664
imp 3665 95
= 70 1681
imp 3667 95
imp 3666 3668
imp 3669 95
imp 3670 95
all 3671
imp 3672 95
imp 3651 95
imp 3674 3629
imp 3622 3675
imp 3676 95
imp 3673 3677
imp 3678 95
imp 3679 95
imp 3652 3680
imp 3681 95
imp 3682 95
imp 3650 3683
imp 3684 95
imp 3685 95
all 3686
imp 3687 95
imp 3570 3688
imp 3645 981
imp 3690 95
imp 3689 3691
imp 3692 95
imp 3575 981
imp 988 3596
all 3695
all 3696
imp 3697 1023
imp 3698 95
imp 3699 95
imp 268 3700
imp 3701 95
imp 3702 95
all 3703
imp 3704 95
imp 3705 95
all 3706
imp 3707 95
imp 3708 1630
imp 3709 95
imp 3710 95
all 3711
imp 3712 95
imp 1636 3629
imp 3622 3714
imp 3715 95
imp 3713 3716
imp 3717 95
imp 3718 95
imp 1877 3719
imp 3720 95
imp 3721 95
imp 3694 3722
imp 3723 95
imp 3724 95
all 3725
imp 3726 95
imp 3570 3727
imp 3645 212
imp 3729 95
imp 3728 3730
imp 3731 95
imp 3732 2960
imp 3693 3733
imp 3649 3734
all 3735
all 3736
all 3737
imp 213 3738
imp 1994 3739
= 65 1345
imp 3741 95
all 3742
imp 3743 95
= 0 816
imp 957 3745
imp 3744 3746
all 3747
imp 3748 95
imp 3622 3749
imp 3750 95
+ 1345 0
= 3752 57
imp 3753 95
all 3754
imp 3755 95
imp 3756 983
v n15
* 8 3758
s 3759
+ 3760 0
= 3761 294
imp 3762 95
all 3763
imp 3764 95
+ 299 3759
= 148 3766
imp 3767 95
all 3768
imp 3769 95
imp 3770 95
imp 3765 3771
imp 3772 95
imp 287 3773
imp 1388 3774
all 3775
all 3776
imp 3777 1408
imp 3778 95
imp 3779 95
imp 268 3780
imp 3781 95
imp 3782 95
all 3783
imp 3784 95
imp 3785 95
all 3786
imp 3787 95
imp 3788 2889
imp 3789 95
imp 3790 95
all 3791
imp 3792 95
= 253 1345
imp 3794 95
all 3795
imp 3796 95
* 1345 0
= 3798 8
imp 3799 95
all 3800
imp 3801 95
imp 3802 95
imp 2858 3803
imp 3797 3804
imp 3805 95
imp 3793 3806
imp 3807 95
imp 3808 95
imp 2887 3809
imp 3810 95
imp 3811 95
imp 3757 3812
imp 3813 95
imp 3814 95
all 3815
imp 3816 95
imp 3751 3817
imp 3751 95
imp 3819 936
imp 3820 95
imp 3818 3821
imp 3822 95
imp 3756 936
imp 1278 3774
all 3825
all 3826
imp 3827 1462
imp 3828 95
imp 3829 95
imp 268 3830
imp 3831 95
imp 3832 95
all 3833
imp 3834 95
imp 3835 95
all 3836
imp 3837 95
imp 3838 2081
imp 3839 95
imp 3840 95
all 3841
imp 3842 95
imp 1996 3803
imp 3797 3844
imp 3845 95
imp 3843 3846
imp 3847 95
imp 3848 95
imp 2909 3849
imp 3850 95
imp 3851 95
imp 3824 3852
imp 3853 95
imp 3854 95
all 3855
imp 3856 95
imp 3751 3857
imp 3819 981
imp 3859 95
imp 3858 3860
imp 3861 95
imp 3756 981
imp 988 3774
all 3864
all 3865
imp 3866 1023
imp 3867 95
imp 3868 95
imp 268 3869
imp 3870 95
imp 3871 95
all 3872
imp 3873 95
imp 3874 95
all 3875
imp 3876 95
imp 3877 1630
imp 3878 95
imp 3879 95
all 3880
imp 3881 95
imp 1636 3803
imp 3797 3883
imp 3884 95
imp 3882 3885
imp 3886 95
imp 3887 95
imp 1877 3888
imp 3889 95
imp 3890 95
imp 3863 3891
imp 3892 95
imp 3893 95
all 3894
imp 3895 95
imp 3751 3896
imp 3819 212
imp 3898 95
imp 3897 3899
imp 3900 95
imp 3901 2960
imp 3862 3902
imp 3823 3903
all 3904
all 3905
all 3906
imp 213 3907
imp 1663 3908
all 3909
spec 3005 133 3121
spec 3910 288 3911
spec 3740 148 3912
mp 1996 3913 3121
mp 1636 3914 3121
spec 3559 20 3915
spec 3397 8 3916
spec 3276 0 3917
imp 981 1616
= 70 20
imp 3920 95
imp 3197 3921
imp 3922 95
imp 3923 95
all 3924
imp 3925 95
imp 1663 1726
imp 1720 3927
imp 3928 95
imp 3926 3929
imp 3930 95
imp 3931 95
imp 3919 3932
imp 3933 95
imp 3934 95
imp 3160 3935
imp 3936 95
imp 3937 95
all 3938
imp 3939 95
imp 1674 3940
imp 3941 3223
imp 3942 95
= 0 2850
= 2753 783
imp 3945 95
all 3946
imp 3947 95
imp 1993 212
= 325 612
imp 3950 95
all 3951
imp 3952 95
= 10 783
imp 3954 95
all 3955
imp 3956 95
* 612 8
+ 3958 0
= 3959 783
imp 3960 95
imp 3957 3961
imp 3962 95
imp 3963 95
all 3964
imp 3965 95
imp 3953 3966
imp 3967 95
imp 3949 3968
imp 3969 95
imp 3970 3073
imp 3948 3971
= 3015 20
imp 3973 95
all 3974
imp 3975 95
imp 2023 212
= 325 783
imp 3978 95
all 3979
imp 3980 95
= 10 816
imp 3982 95
all 3983
imp 3984 95
* 783 8
+ 3986 0
= 3987 20
imp 3988 95
imp 3985 3989
imp 3990 95
imp 3991 95
all 3992
imp 3993 95
imp 3981 3994
imp 3995 95
imp 3977 3996
imp 3997 95
imp 3998 2790
imp 3976 3999
all 4000
spec 2514 288 3121
spec 4001 605 4002
spec 3972 148 4003
mp 3076 4004 3121
mp 3097 4005 3121
refl 2809
law 4007
subst 3944 2809 605 4006 4008
subst 3943 605 2809 4009 3121
mp 3159 3918 4010
mp 2078 4011 3121
mp 2103 4012 3121
refl 20
law 4014
subst 1608 20 11 4013 4015
intro 4016
mp 3098 3121 4017
spec 2125 0 3121
+ 8 20
+ 4020 0
+ 1 20
= 4021 4022
imp 4023 95
all 4024
imp 4025 95
+ 1 8
= 22 4027
imp 4028 95
all 4029
imp 4030 95
= 28 1
imp 4032 95
all 4033
imp 4034 95
imp 4031 4035
spec 187 0 3121
spec 186 1 4037
spec 4036 8 4038
= 22 4022
imp 4040 95
all 4041
imp 4042 95
= 4021 21
imp 4044 95
all 4045
imp 4046 95
+ 20 133
+ 4048 0
= 4049 2806
imp 4050 95
all 4051
imp 4052 95
+ 2806 0
= 4054 8
imp 4055 95
all 4056
imp 4057 95
= 4049 8
imp 4059 95
all 4060
imp 4061 95
imp 4058 4062
imp 4053 4063
+ 133 148
+ 4065 0
= 4066 20
imp 4067 95
all 4068
imp 4069 95
= 4066 8
imp 4071 95
all 4072
imp 4073 95
imp 129 4074
imp 4070 4075
all 4076
spec 146 16 3121
spec 4077 11 4078
spec 4064 4027 4079
= 16 11
= 4020 0
imp 4082 4062
spec 131 16 3121
spec 4083 11 4084
= 0 21
= 28 45
spec 18 8 3121
spec 4087 0 4088
refl 11
law 4090
subst 4086 11 16 4089 4091
mp 4081 4085 4092
mp 4047 4080 4093
= 28 4022
imp 4095 95
all 4096
imp 4097 95
= 22 20
imp 4099 95
all 4100
imp 4101 95
= 4054 133
imp 4103 95
all 4104
imp 4105 95
imp 142 4058
imp 4106 4107
+ 148 133
+ 4109 0
= 4110 20
imp 4111 95
all 4112
imp 4113 95
= 4110 8
imp 4115 95
all 4116
imp 4117 95
imp 129 4118
imp 4114 4119
all 4120
spec 146 11 3121
spec 4121 8 4122
spec 4108 4027 4123
subst 373 20 11 4013 3121
mp 4102 4124 4125
= 8 4027
imp 2367 142
spec 131 8 3121
spec 4128 4027 4129
= 0 4022
spec 6 8 3121
refl 4027
law 4133
subst 4131 4027 8 4132 4134
mp 4127 4130 4135
mp 4098 4126 4136
mp 4043 4094 4137
mp 4026 4039 4138
mp 2124 4019 4139
intro 4140
mp 3099 4018 4141
intro 4142
intro 4143
= 612 0
= 2850 0
* 288 1
spec 52 288 3121
= 2850 1721
subst 4149 148 1 3121 4008
subst 4146 4147 1 4148 4150
subst 4145 2809 1 4151 4009
mp 1993 3121 4152
intro 4153
mp 1636 4144 4154
intro 4155
= 54 612
imp 4157 95
all 4158
imp 4159 95
spec 934 605 3121
subst 2008 288 1 3121 3121
mp 4160 4161 4162
mp 1993 3121 4163
intro 4164
mp 1996 4156 4165
mp 3102 3121 4166
intro 4167
imp 1808 983
imp 1419 1811
imp 4170 95
imp 4171 95
all 4172
imp 4173 95
imp 1817 1384
imp 1344 4175
imp 4176 95
imp 4174 4177
imp 4178 95
imp 4179 95
imp 4169 4180
imp 4181 95
imp 4182 95
imp 2022 4183
imp 4184 95
imp 4185 95
all 4186
imp 4187 95
imp 1947 4188
imp 4189 2049
imp 4190 95
imp 1375 1811
imp 4192 95
imp 4193 95
all 4194
imp 4195 95
imp 4196 4177
imp 4197 95
imp 4198 95
imp 1809 4199
imp 4200 95
imp 4201 95
imp 1576 4202
imp 4203 95
imp 4204 95
all 4205
imp 4206 95
imp 1947 4207
imp 4208 1951
imp 4209 95
= 21 0
+ 8 1
+ 20 1
= 4213 0
subst 1608 20 1 3121 4015
spec 2125 8 3121
subst 142 20 1 3121 3121
mp 4035 4216 4217
subst 2367 1 20 4215 4218
spec 3 8 3121
subst 4214 8 20 4219 4220
= 21 28
subst 4222 0 1 3121 4091
subst 4211 4212 20 4221 4223
intro 4224
mp 3098 3121 4225
intro 3121
mp 3099 4226 4227
intro 4228
intro 4229
imp 1761 1811
imp 4231 95
imp 4232 95
all 4233
imp 4234 95
imp 1817 1726
imp 1720 4236
imp 4237 95
imp 4235 4238
imp 4239 95
imp 4240 95
imp 1809 4241
imp 4242 95
imp 4243 95
imp 1747 4244
imp 4245 95
imp 4246 95
all 4247
imp 4248 95
imp 1674 4249
imp 4250 1783
imp 4251 95
imp 4252 212
spec 3071 133 3121
spec 4253 0 4254
mp 4210 4255 3121
mp 212 4230 4256
intro 4257
spec 4253 20 4254
mp 4191 4259 3121
mp 936 4258 4260
intro 4261
imp 981 936
imp 1711 3921
imp 4264 95
imp 4265 95
all 4266
imp 4267 95
imp 4268 3929
imp 4269 95
imp 4270 95
imp 4263 4271
imp 4272 95
imp 4273 95
imp 1680 4274
imp 4275 95
imp 4276 95
all 4277
imp 4278 95
imp 1674 4279
imp 4280 1744
imp 4281 95
= 3086 1
imp 4283 95
imp 3085 4284
imp 4285 95
imp 4286 95
all 4287
imp 4288 95
imp 3081 4289
imp 4290 95
imp 3077 4291
imp 4292 95
= 3959 1
imp 4294 95
imp 3957 4295
imp 4296 95
imp 4297 95
all 4298
imp 4299 95
imp 3953 4300
imp 4301 95
imp 3949 4302
imp 4303 95
imp 4304 212
spec 3059 288 3121
spec 4305 148 4306
imp 1993 1995
+ 3134 0
= 4309 8
imp 4310 95
imp 3957 4311
imp 4312 95
imp 4313 95
all 4314
imp 4315 95
imp 3953 4316
imp 4317 95
imp 4308 4318
imp 4319 95
subst 4320 605 1 3121 3121
mp 4293 4307 4321
subst 4282 148 1 4322 3121
mp 4210 4262 4323
intro 4324
subst 3943 605 1 3121 3121
mp 4191 4325 4326
mp 3102 3121 4327
intro 4328
mp 1994 4168 4329
intro 4330
dne 4331
intro 4332
intro 4333
intro 4334
intro 4335
intro 4336
gen 4337
gen 4338
gen 4339
gen 4340
gen 4341
gen 4342
gen 4343
mp 3114 3131 4344
intro 4345
mp 1068 3121 3121
intro 4347
intro 4348
mp 3068 3121 4349
intro 4350
dne 4351
mp 1067 4352 3121
mp 212 3121 4353
intro 4354
imp 1322 1811
imp 4356 95
imp 4357 95
all 4358
imp 4359 95
imp 1817 1526
imp 1520 4361
imp 4362 95
imp 4360 4363
imp 4364 95
imp 4365 95
imp 1809 4366
imp 4367 95
imp 4368 95
imp 1509 4369
imp 4370 95
imp 4371 95
all 4372
imp 4373 95
imp 4374 212
spec 3065 8 3121
spec 4375 0 4376
mp 3067 3121 3121
intro 4378
intro 4379
mp 3068 3121 4380
intro 4381
dne 4382
mp 976 4383 3121
mp 3063 4377 4384
mp 212 3121 4385
intro 4386
mp 1067 4355 4387
intro 4388
dne 4389
intro 4390
gen 4391
gen 4392
mp 3072 4346 4393
intro 4394
imp 1808 936
imp 1628 1811
imp 4397 95
imp 4398 95
all 4399
imp 4400 95
imp 4401 4363
imp 4402 95
imp 4403 95
imp 4396 4404
imp 4405 95
imp 4406 95
imp 1615 4407
imp 4408 95
imp 4409 936
imp 4204 981
all 4411
spec 1831 20 3121
spec 4412 8 4413
spec 4410 0 4414
mp 1828 4415 3121
mp 981 3121 4416
intro 4417
gen 4418
mp 3062 3121 4419
intro 4420
dne 4421
intro 4422
gen 4423
gen 4424
mp 3066 4395 4425
intro 4426
imp 981 1808
* 20 1
+ 4429 0
= 4430 1
imp 4431 95
imp 516 4432
imp 4433 95
imp 4434 95
all 4435
imp 4436 95
imp 334 4437
imp 4438 95
imp 4428 4439
imp 4440 95
= 2321 1
imp 4442 95
imp 2320 4443
imp 4444 95
imp 4445 95
all 4446
imp 4447 95
imp 586 4448
imp 4449 95
imp 1510 4450
imp 4451 95
= 2482 1
imp 4453 95
imp 2320 4454
imp 4455 95
imp 4456 95
all 4457
imp 4458 95
imp 586 4459
imp 4460 95
imp 2481 4461
imp 4462 95
imp 4463 125
imp 4452 4464
= 168 1
imp 4466 95
imp 2361 4467
imp 4468 95
imp 4469 95
all 4470
imp 4471 95
imp 453 4472
imp 4473 95
imp 984 4474
imp 4475 95
imp 983 212
= 2362 1
imp 4478 95
imp 2361 4479
imp 4480 95
imp 4481 95
all 4482
imp 4483 95
imp 453 4484
imp 4485 95
imp 4477 4486
imp 4487 95
imp 4488 125
imp 4476 4489
all 4490
all 4465
all 4492
spec 2498 1 3121
spec 4493 8 4494
spec 4491 0 4495
spec 4465 1 4496
mp 3057 4497 3121
refl 1
law 4499
intro 4500
mp 4428 3121 4501
* 8 1
+ 4503 1
= 4504 1
imp 4505 95
imp 334 4506
imp 4507 95
spec 4435 1 3121
mp 334 3121 3121
+ 4429 1
= 4511 0
+ 1 1
add0 1
law 4514
= 4511 2
mul0 8
law 4517
refl 4504
law 4519
subst 4516 4503 1 4518 4520
subst 4512 4513 1 4515 4521
mp 4505 4510 4522
intro 4523
mp 4508 4509 4524
intro 4525
intro 4526
mp 4438 4502 4527
intro 4528
mp 4441 4498 4529
intro 4530
gen 4531
gen 4532
mp 3060 4427 4533
intro 4534
imp 2008 377
imp 3563 4536
all 4537
imp 4538 95
imp 2012 4539
imp 4540 95
imp 4541 95
imp 2008 4542
imp 4543 95
imp 4544 95
all 4545
imp 3744 938
all 4547
imp 4548 95
imp 377 4549
imp 4550 95
imp 4551 95
imp 3563 4552
imp 4553 95
imp 4554 95
all 4555
imp 4556 95
spec 2443 605 3121
spec 4557 288 4558
imp 153 2404
= 134 148
imp 4561 95
all 4562
imp 4563 95
= 8 133
imp 4564 4565
imp 4566 95
imp 4560 4567
imp 4568 95
imp 2943 1511
imp 4570 95
imp 4571 95
all 4572
imp 4573 95
imp 937 2794
imp 2700 4575
imp 4576 95
imp 4574 4577
imp 4578 95
imp 4579 95
imp 1510 4580
imp 4581 95
imp 4582 95
imp 2929 4583
imp 4584 95
imp 4585 95
all 4586
imp 4587 95
imp 2979 4588
imp 4589 2993
imp 4590 95
imp 4591 95
all 4592
spec 1799 0 3121
spec 1798 148 4594
= 1440 148
imp 4596 95
all 4597
imp 4598 95
= 20 133
imp 4599 4600
= 149 288
imp 4602 95
all 4603
imp 4604 95
= 20 148
imp 4605 4606
imp 4607 95
imp 4601 4608
imp 4609 95
= 3437 1
imp 4611 981
* 1681 1345
= 70 4613
imp 4614 95
imp 3530 4615
imp 4616 95
imp 4617 95
all 4618
imp 4619 95
imp 4611 95
imp 4621 3450
imp 3448 4622
imp 4623 95
imp 4620 4624
imp 4625 95
imp 4626 95
imp 4612 4627
imp 4628 95
imp 4629 95
imp 3515 4630
imp 4631 95
imp 4632 95
all 4633
imp 4634 95
imp 2707 4635
imp 4636 3552
imp 4637 95
imp 4638 95
all 4639
= 4613 1
imp 4641 981
* 2715 1681
= 70 4643
imp 4644 95
imp 1034 4645
imp 4646 95
imp 4647 95
all 4648
imp 4649 95
imp 4641 95
imp 4651 1051
imp 1045 4652
imp 4653 95
imp 4650 4654
imp 4655 95
imp 4656 95
imp 4642 4657
imp 4658 95
imp 4659 95
imp 982 4660
imp 4661 95
imp 4662 95
all 4663
imp 4664 95
imp 976 4665
imp 4666 1069
imp 4667 95
imp 4668 95
all 4669
imp 4670 95
spec 1799 3198 3121
spec 4671 288 4672
= 1675 288
imp 4674 95
all 4675
imp 4676 95
= 133 148
imp 4677 4678
= 1440 605
imp 4680 95
all 4681
imp 4682 95
= 133 288
imp 4683 4684
imp 4685 95
imp 4679 4686
imp 4687 95
+ 288 133
+ 288 148
= 4689 4690
+ 0 148
+ 0 288
= 4692 4693
= 148 288
imp 4694 4695
= 4693 16
= 288 8
imp 4697 4698
all 4699
spec 49 133 3121
spec 4700 148 4701
spec 4696 288 4702
+ 605 288
= 4692 4704
= 8 288
imp 4677 4706
= 8 148
imp 4683 4708
imp 4709 95
imp 4707 4710
imp 3487 1036
imp 4712 95
imp 4713 95
all 4714
imp 4715 95
imp 1046 3450
imp 3448 4717
imp 4718 95
imp 4716 4719
imp 4720 95
imp 4721 95
imp 1446 4722
imp 4723 95
imp 4724 95
imp 3471 4725
imp 4726 95
imp 4727 95
all 4728
imp 4729 95
imp 2707 4730
imp 4731 3512
imp 4732 95
imp 3402 1995
imp 3472 1995
imp 3283 3422
all 4736
all 4737
imp 4738 3303
imp 4739 95
imp 4740 95
imp 268 4741
imp 4742 95
imp 4743 95
all 4744
imp 4745 95
imp 4746 95
all 4747
imp 4748 95
imp 4749 3489
imp 4750 95
imp 4751 95
all 4752
imp 4753 95
imp 4754 3498
imp 4755 95
imp 4756 95
imp 4735 4757
imp 4758 95
imp 4759 95
imp 4734 4760
imp 4761 95
imp 4762 95
all 4763
imp 4764 95
imp 2707 4765
imp 3466 1616
imp 4767 95
imp 4766 4768
imp 4769 95
imp 3402 1993
imp 3651 1993
= 190 2715
imp 4773 95
all 4774
imp 4775 95
imp 4776 3422
all 4777
all 4778
s 1345
* 4780 8
s 4781
= 758 4782
imp 4783 95
all 4784
imp 4785 95
* 0 4782
+ 4787 133
= 20 4788
imp 4789 95
all 4790
imp 4791 95
imp 4792 95
imp 4786 4793
imp 4794 95
imp 4795 95
imp 4779 4796
imp 4797 95
imp 4798 95
imp 268 4799
imp 4800 95
imp 4801 95
all 4802
imp 4803 95
imp 4804 95
all 4805
imp 4806 95
imp 4807 3668
imp 4808 95
imp 4809 95
all 4810
imp 4811 95
imp 3674 3450
imp 3448 4813
imp 4814 95
imp 4812 4815
imp 4816 95
imp 4817 95
imp 4772 4818
imp 4819 95
imp 4820 95
imp 4771 4821
imp 4822 95
imp 4823 95
all 4824
imp 4825 95
imp 2707 4826
imp 3466 1995
imp 4828 95
imp 4827 4829
imp 4830 95
= 347 1345
imp 4832 95
all 4833
imp 4834 95
= 347 816
imp 4836 95
all 4837
imp 4838 95
= 65 1681
imp 4840 95
all 4841
imp 4842 95
imp 3744 590
imp 4843 4844
all 4845
imp 4846 95
imp 4839 4847
imp 4848 95
imp 4849 95
imp 4835 4850
imp 4851 95
= 1521 1681
imp 4853 95
all 4854
imp 4855 95
= 1521 1345
imp 4857 95
all 4858
imp 4859 95
= 65 2715
imp 4861 95
all 4862
imp 4863 95
imp 4843 461
imp 4864 4865
all 4866
imp 4867 95
imp 4860 4868
imp 4869 95
imp 4870 95
imp 4856 4871
imp 4872 95
imp 3575 2023
= 1681 1
imp 4875 2023
= 190 3406
imp 4877 95
all 4878
imp 4879 95
imp 4880 3596
all 4881
all 4882
s 1681
* 4884 8
s 4885
= 758 4886
imp 4887 95
all 4888
imp 4889 95
* 0 4886
+ 4891 133
= 20 4892
imp 4893 95
all 4894
imp 4895 95
imp 4896 95
imp 4890 4897
imp 4898 95
imp 4899 95
imp 4883 4900
imp 4901 95
imp 4902 95
imp 268 4903
imp 4904 95
imp 4905 95
all 4906
imp 4907 95
imp 4908 95
all 4909
imp 4910 95
= 70 2715
imp 4912 95
imp 4911 4913
imp 4914 95
imp 4915 95
all 4916
imp 4917 95
imp 4875 95
imp 4919 3629
imp 3622 4920
imp 4921 95
imp 4918 4922
imp 4923 95
imp 4924 95
imp 4876 4925
imp 4926 95
imp 4927 95
imp 4874 4928
imp 4929 95
imp 4930 95
all 4931
imp 4932 95
imp 3570 4933
imp 3645 1993
imp 4935 95
imp 4934 4936
imp 4937 95
imp 3575 1993
imp 4776 3596
all 4940
all 4941
imp 4942 4796
imp 4943 95
imp 4944 95
imp 268 4945
imp 4946 95
imp 4947 95
all 4948
imp 4949 95
imp 4950 95
all 4951
imp 4952 95
imp 4953 3668
imp 4954 95
imp 4955 95
all 4956
imp 4957 95
imp 4958 3677
imp 4959 95
imp 4960 95
imp 4772 4961
imp 4962 95
imp 4963 95
imp 4939 4964
imp 4965 95
imp 4966 95
all 4967
imp 4968 95
imp 3570 4969
imp 3645 1995
imp 4971 95
imp 4970 4972
imp 4973 95
= 2708 605
imp 4975 95
all 4976
imp 4977 95
imp 4978 2973
= 1675 612
imp 4980 95
all 4981
imp 4982 95
imp 4983 1668
imp 4984 95
imp 4979 4985
imp 4986 95
imp 3732 4987
imp 4974 4988
imp 4938 4989
imp 4873 4990
imp 3495 4991
imp 3674 4992
= 1379 2715
imp 4994 95
all 4995
imp 4996 95
= 1379 1681
imp 4998 95
all 4999
imp 5000 95
= 65 3406
imp 5002 95
all 5003
imp 5004 95
imp 4864 1667
imp 5005 5006
all 5007
imp 5008 95
imp 5001 5009
imp 5010 95
imp 5011 95
imp 4997 5012
imp 5013 95
imp 3756 3343
= 2715 1
imp 5016 3343
= 190 3580
imp 5018 95
all 5019
imp 5020 95
imp 5021 3774
all 5022
all 5023
s 2715
* 5025 8
s 5026
= 758 5027
imp 5028 95
all 5029
imp 5030 95
* 0 5027
+ 5032 133
= 20 5033
imp 5034 95
all 5035
imp 5036 95
imp 5037 95
imp 5031 5038
imp 5039 95
imp 5040 95
imp 5024 5041
imp 5042 95
imp 5043 95
imp 268 5044
imp 5045 95
imp 5046 95
all 5047
imp 5048 95
imp 5049 95
all 5050
imp 5051 95
= 70 3406
imp 5053 95
imp 5052 5054
imp 5055 95
imp 5056 95
all 5057
imp 5058 95
imp 5016 95
imp 5060 3803
imp 3797 5061
imp 5062 95
imp 5059 5063
imp 5064 95
imp 5065 95
imp 5017 5066
imp 5067 95
imp 5068 95
imp 5015 5069
imp 5070 95
imp 5071 95
all 5072
imp 5073 95
imp 3751 5074
imp 3819 2023
imp 5076 95
imp 5075 5077
imp 5078 95
imp 4875 936
imp 3838 4913
imp 5081 95
imp 5082 95
all 5083
imp 5084 95
imp 4919 3803
imp 3797 5086
imp 5087 95
imp 5085 5088
imp 5089 95
imp 5090 95
imp 5080 5091
imp 5092 95
imp 5093 95
imp 3824 5094
imp 5095 95
imp 5096 95
all 5097
imp 5098 95
imp 3751 5099
imp 5100 3860
imp 5101 95
imp 3877 2081
imp 5103 95
imp 5104 95
all 5105
imp 5106 95
imp 5107 3846
imp 5108 95
imp 5109 95
imp 2079 5110
imp 5111 95
imp 5112 95
imp 3863 5113
imp 5114 95
imp 5115 95
all 5116
imp 5117 95
imp 3751 5118
imp 5119 3899
imp 5120 95
= 3398 20
imp 5122 95
all 5123
imp 5124 95
imp 5125 2701
= 28 783
imp 5127 95
all 5128
imp 5129 95
imp 5130 958
imp 5131 95
imp 5126 5132
imp 5133 95
imp 5121 5134
imp 5102 5135
imp 5079 5136
imp 5014 5137
imp 3674 5138
imp 4919 5139
all 5140
= 1721 3406
imp 5142 95
all 5143
imp 5144 95
= 1721 2715
imp 5146 95
all 5147
imp 5148 95
= 65 3580
imp 5150 95
all 5151
imp 5152 95
imp 5005 2012
imp 5153 5154
all 5155
imp 5156 95
imp 5149 5157
imp 5158 95
imp 5159 95
imp 5145 5160
imp 5161 95
= 0 1345
imp 957 5163
imp 4843 5164
all 5165
imp 5166 95
imp 3797 5167
imp 5168 95
+ 1681 0
= 5170 57
imp 5171 95
all 5172
imp 5173 95
imp 5174 983
= 3406 1
imp 5176 983
v n16
* 8 5178
s 5179
+ 5180 0
= 5181 294
imp 5182 95
all 5183
imp 5184 95
+ 299 5179
= 148 5186
imp 5187 95
all 5188
imp 5189 95
imp 5190 95
imp 5185 5191
imp 5192 95
imp 287 5193
imp 1388 5194
all 5195
all 5196
imp 5197 1408
imp 5198 95
imp 5199 95
imp 268 5200
imp 5201 95
imp 5202 95
all 5203
imp 5204 95
imp 5205 95
all 5206
imp 5207 95
= 70 3580
imp 5209 95
imp 5208 5210
imp 5211 95
imp 5212 95
all 5213
imp 5214 95
= 253 1681
imp 5216 95
all 5217
imp 5218 95
imp 5176 95
* 1681 0
= 5221 8
imp 5222 95
all 5223
imp 5224 95
imp 5225 95
imp 5220 5226
imp 5219 5227
imp 5228 95
imp 5215 5229
imp 5230 95
imp 5231 95
imp 5177 5232
imp 5233 95
imp 5234 95
imp 5175 5235
imp 5236 95
imp 5237 95
all 5238
imp 5239 95
imp 5169 5240
imp 5169 95
imp 5242 936
imp 5243 95
imp 5241 5244
imp 5245 95
imp 5174 936
imp 5016 936
imp 1278 5194
all 5249
all 5250
imp 5251 1462
imp 5252 95
imp 5253 95
imp 268 5254
imp 5255 95
imp 5256 95
all 5257
imp 5258 95
imp 5259 95
all 5260
imp 5261 95
imp 5262 5054
imp 5263 95
imp 5264 95
all 5265
imp 5266 95
imp 5060 5226
imp 5219 5268
imp 5269 95
imp 5267 5270
imp 5271 95
imp 5272 95
imp 5248 5273
imp 5274 95
imp 5275 95
imp 5247 5276
imp 5277 95
imp 5278 95
all 5279
imp 5280 95
imp 5169 5281
imp 5242 981
imp 5283 95
imp 5282 5284
imp 5285 95
imp 5174 981
imp 988 5194
all 5288
all 5289
imp 5290 1023
imp 5291 95
imp 5292 95
imp 268 5293
imp 5294 95
imp 5295 95
all 5296
imp 5297 95
imp 5298 95
all 5299
imp 5300 95
imp 5301 2054
imp 5302 95
imp 5303 95
all 5304
imp 5305 95
imp 1994 5226
imp 5219 5307
imp 5308 95
imp 5306 5309
imp 5310 95
imp 5311 95
imp 3250 5312
imp 5313 95
imp 5314 95
imp 5287 5315
imp 5316 95
imp 5317 95
all 5318
imp 5319 95
imp 5169 5320
imp 5242 212
imp 5322 95
imp 5321 5323
imp 5324 95
imp 5325 2108
imp 5286 5326
imp 5246 5327
imp 5162 5328
imp 4919 5329
imp 5060 5330
all 5331
all 5332
= 2753 3580
imp 5334 95
all 5335
imp 5336 95
= 2753 3406
imp 5338 95
all 5339
imp 5340 95
= 65 3758
imp 5342 95
all 5343
imp 5344 95
imp 5153 2008
imp 5345 5346
all 5347
imp 5348 95
imp 5341 5349
imp 5350 95
imp 5351 95
imp 5337 5352
imp 5353 95
= 3580 1
imp 5355 983
= 70 3758
imp 5357 95
imp 1419 5358
imp 5359 95
imp 5360 95
all 5361
imp 5362 95
imp 5355 95
imp 5364 1384
imp 1344 5365
imp 5366 95
imp 5363 5367
imp 5368 95
imp 5369 95
imp 5356 5370
imp 5371 95
imp 5372 95
imp 2022 5373
imp 5374 95
imp 5375 95
all 5376
imp 5377 95
imp 1947 5378
imp 5379 2049
imp 5380 95
imp 5176 936
imp 1473 5210
imp 5383 95
imp 5384 95
all 5385
imp 5386 95
imp 5220 1384
imp 1344 5388
imp 5389 95
imp 5387 5390
imp 5391 95
imp 5392 95
imp 5382 5393
imp 5394 95
imp 5395 95
imp 1445 5396
imp 5397 95
imp 5398 95
all 5399
imp 5400 95
imp 1947 5401
imp 5402 2076
imp 5403 95
imp 1375 2026
imp 5405 95
imp 5406 95
all 5407
imp 5408 95
imp 5409 2035
imp 5410 95
imp 5411 95
imp 3370 5412
imp 5413 95
imp 5414 95
imp 1576 5415
imp 5416 95
imp 5417 95
all 5418
imp 5419 95
imp 1947 5420
imp 5421 1951
imp 5422 95
imp 5423 2108
imp 5404 5424
imp 5381 5425
imp 5354 5426
imp 5060 5427
imp 5220 5428
all 5429
all 5430
all 5431
= 1379 3758
imp 5433 95
all 5434
imp 5435 95
= 1379 3580
imp 5437 95
all 5438
imp 5439 95
= 65 5178
imp 5441 95
all 5442
imp 5443 95
imp 5345 1667
imp 5444 5445
all 5446
imp 5447 95
imp 5440 5448
imp 5449 95
imp 5450 95
imp 5436 5451
imp 5452 95
= 3758 1
imp 5454 983
= 70 5178
imp 5456 95
imp 1419 5457
imp 5458 95
imp 5459 95
all 5460
imp 5461 95
imp 5454 95
imp 5463 1384
imp 1344 5464
imp 5465 95
imp 5462 5466
imp 5467 95
imp 5468 95
imp 5455 5469
imp 5470 95
imp 5471 95
imp 2022 5472
imp 5473 95
imp 5474 95
all 5475
imp 5476 95
imp 1947 5477
imp 5478 2049
imp 5479 95
imp 5355 936
imp 1473 5358
imp 5482 95
imp 5483 95
all 5484
imp 5485 95
imp 5486 5367
imp 5487 95
imp 5488 95
imp 5481 5489
imp 5490 95
imp 5491 95
imp 1445 5492
imp 5493 95
imp 5494 95
all 5495
imp 5496 95
imp 1947 5497
imp 5498 2076
imp 5499 95
imp 5500 2109
imp 5480 5501
imp 5453 5502
imp 5220 5503
imp 5364 5504
all 5505
all 5506
all 5507
all 5508
= 1379 5178
imp 5510 95
all 5511
imp 5512 95
v n17
= 65 5514
imp 5515 95
all 5516
imp 5517 95
imp 5518 2013
all 5519
imp 5520 95
imp 2004 5521
imp 5522 95
imp 5523 95
imp 5513 5524
imp 5525 95
= 5178 1
imp 5527 983
= 70 5514
imp 5529 95
imp 1419 5530
imp 5531 95
imp 5532 95
all 5533
imp 5534 95
imp 5527 95
imp 5536 1384
imp 1344 5537
imp 5538 95
imp 5535 5539
imp 5540 95
imp 5541 95
imp 5528 5542
imp 5543 95
imp 5544 95
imp 2022 5545
imp 5546 95
imp 5547 95
all 5548
imp 5549 95
imp 1947 5550
imp 5551 2049
imp 5552 95
imp 5553 2110
imp 5526 5554
imp 1996 5555
imp 5463 5556
all 5557
all 5558
all 5559
all 5560
all 5561
spec 2120 816 3121
spec 5562 783 5563
spec 5509 20 5564
spec 5432 605 5565
spec 5333 288 5566
spec 5141 148 5567
spec 4993 8 5568
mp 3495 5569 3121
mp 3352 5570 3121
mp 4852 5571 3121
mp 4831 5572 3121
mp 4770 5573 3121
mp 4733 5574 3121
mp 4707 3121 3121
intro 5576
intro 5577
mp 4711 5575 5578
intro 5579
dne 5580
mp 4677 5581 3121
+ 20 148
= 5583 0
imp 4641 936
imp 3666 4645
imp 5586 95
imp 5587 95
all 5588
imp 5589 95
imp 4651 3629
imp 3622 5591
imp 5592 95
imp 5590 5593
imp 5594 95
imp 5595 95
imp 5585 5596
imp 5597 95
imp 5598 95
imp 3650 5599
imp 5600 95
imp 5601 95
all 5602
imp 5603 95
imp 3570 5604
imp 5605 3691
imp 5606 95
imp 3651 981
imp 3708 3668
imp 5609 95
imp 5610 95
all 5611
imp 5612 95
imp 5613 3677
imp 5614 95
imp 5615 95
imp 5608 5616
imp 5617 95
imp 5618 95
imp 3694 5619
imp 5620 95
imp 5621 95
all 5622
imp 5623 95
imp 3570 5624
imp 5625 3730
imp 5626 95
= 8 1675
imp 5627 5628
imp 4938 5629
imp 5607 5630
= 4643 1
imp 5632 983
* 3406 2715
= 70 5634
imp 5635 95
imp 3788 5636
imp 5637 95
imp 5638 95
all 5639
imp 5640 95
imp 5632 95
imp 5642 3803
imp 3797 5643
imp 5644 95
imp 5641 5645
imp 5646 95
imp 5647 95
imp 5633 5648
imp 5649 95
imp 5650 95
imp 3757 5651
imp 5652 95
imp 5653 95
all 5654
imp 5655 95
imp 3751 5656
imp 5657 3821
imp 5658 95
imp 3838 5054
imp 5660 95
imp 5661 95
all 5662
imp 5663 95
imp 5664 5063
imp 5665 95
imp 5666 95
imp 5248 5667
imp 5668 95
imp 5669 95
imp 3824 5670
imp 5671 95
imp 5672 95
all 5673
imp 5674 95
imp 3751 5675
imp 5676 3860
imp 5677 95
imp 4875 981
imp 3877 4913
imp 5680 95
imp 5681 95
all 5682
imp 5683 95
imp 5684 5088
imp 5685 95
imp 5686 95
imp 5679 5687
imp 5688 95
imp 5689 95
imp 3863 5690
imp 5691 95
imp 5692 95
all 5693
imp 5694 95
imp 3751 5695
imp 5696 3899
imp 5697 95
imp 5698 2960
imp 5678 5699
imp 5659 5700
all 5701
= 5634 1
imp 5703 983
* 3580 3406
= 70 5705
imp 5706 95
imp 5208 5707
imp 5708 95
imp 5709 95
all 5710
imp 5711 95
imp 5703 95
imp 5713 5226
imp 5219 5714
imp 5715 95
imp 5712 5716
imp 5717 95
imp 5718 95
imp 5704 5719
imp 5720 95
imp 5721 95
imp 5175 5722
imp 5723 95
imp 5724 95
all 5725
imp 5726 95
imp 5169 5727
imp 5728 5244
imp 5729 95
imp 5262 5210
imp 5731 95
imp 5732 95
all 5733
imp 5734 95
imp 5735 5229
imp 5736 95
imp 5737 95
imp 5382 5738
imp 5739 95
imp 5740 95
imp 5247 5741
imp 5742 95
imp 5743 95
all 5744
imp 5745 95
imp 5169 5746
imp 5747 5284
imp 5748 95
imp 5016 981
imp 5301 5054
imp 5751 95
imp 5752 95
all 5753
imp 5754 95
imp 5755 5270
imp 5756 95
imp 5757 95
imp 5750 5758
imp 5759 95
imp 5760 95
imp 5287 5761
imp 5762 95
imp 5763 95
all 5764
imp 5765 95
imp 5169 5766
imp 5767 5323
imp 5768 95
imp 5769 2960
imp 5749 5770
imp 5730 5771
all 5772
all 5773
= 0 1681
imp 957 5775
imp 4864 5776
all 5777
imp 5778 95
imp 5219 5779
imp 5780 95
+ 2715 0
= 5782 57
imp 5783 95
all 5784
imp 5785 95
imp 5786 983
* 3580 148
= 5788 1
imp 5789 983
* 8 5514
s 5791
+ 5792 0
= 5793 294
imp 5794 95
all 5795
imp 5796 95
+ 299 5791
= 148 5798
imp 5799 95
all 5800
imp 5801 95
imp 5802 95
imp 5797 5803
imp 5804 95
imp 287 5805
imp 1388 5806
all 5807
all 5808
imp 5809 1408
imp 5810 95
imp 5811 95
imp 268 5812
imp 5813 95
imp 5814 95
all 5815
imp 5816 95
imp 5817 95
all 5818
imp 5819 95
* 3758 288
= 70 5821
imp 5822 95
imp 5820 5823
imp 5824 95
imp 5825 95
all 5826
imp 5827 95
= 253 2715
imp 5829 95
all 5830
imp 5831 95
imp 5789 95
* 2715 0
= 5834 8
imp 5835 95
all 5836
imp 5837 95
imp 5838 95
imp 5833 5839
imp 5832 5840
imp 5841 95
imp 5828 5842
imp 5843 95
imp 5844 95
imp 5790 5845
imp 5846 95
imp 5847 95
imp 5787 5848
imp 5849 95
imp 5850 95
all 5851
imp 5852 95
imp 5781 5853
imp 5781 95
imp 5855 936
imp 5856 95
imp 5854 5857
imp 5858 95
imp 5786 936
imp 1278 5806
all 5861
all 5862
imp 5863 1462
imp 5864 95
imp 5865 95
imp 268 5866
imp 5867 95
imp 5868 95
all 5869
imp 5870 95
imp 5871 95
all 5872
imp 5873 95
imp 5874 5358
imp 5875 95
imp 5876 95
all 5877
imp 5878 95
imp 5364 5839
imp 5832 5880
imp 5881 95
imp 5879 5882
imp 5883 95
imp 5884 95
imp 5481 5885
imp 5886 95
imp 5887 95
imp 5860 5888
imp 5889 95
imp 5890 95
all 5891
imp 5892 95
imp 5781 5893
imp 5855 981
imp 5895 95
imp 5894 5896
imp 5897 95
imp 5786 981
imp 988 5806
all 5900
all 5901
imp 5902 1023
imp 5903 95
imp 5904 95
imp 268 5905
imp 5906 95
imp 5907 95
all 5908
imp 5909 95
imp 5910 95
all 5911
imp 5912 95
imp 5913 1630
imp 5914 95
imp 5915 95
all 5916
imp 5917 95
imp 1636 5839
imp 5832 5919
imp 5920 95
imp 5918 5921
imp 5922 95
imp 5923 95
imp 1877 5924
imp 5925 95
imp 5926 95
imp 5899 5927
imp 5928 95
imp 5929 95
all 5930
imp 5931 95
imp 5781 5932
imp 5855 212
imp 5934 95
imp 5933 5935
imp 5936 95
imp 5937 2960
imp 5898 5938
imp 5859 5939
all 5940
all 5941
all 5942
imp 213 5943
imp 3674 5944
= 0 2715
imp 957 5946
imp 5005 5947
all 5948
imp 5949 95
imp 5832 5950
imp 5951 95
+ 3406 0
= 5953 57
imp 5954 95
all 5955
imp 5956 95
imp 5957 983
v n18
* 8 5959
s 5960
+ 5961 0
= 5962 294
imp 5963 95
all 5964
imp 5965 95
+ 299 5960
= 148 5967
imp 5968 95
all 5969
imp 5970 95
imp 5971 95
imp 5966 5972
imp 5973 95
imp 287 5974
imp 1388 5975
all 5976
all 5977
imp 5978 1408
imp 5979 95
imp 5980 95
imp 268 5981
imp 5982 95
imp 5983 95
all 5984
imp 5985 95
imp 5986 95
all 5987
imp 5988 95
imp 5989 2889
imp 5990 95
imp 5991 95
all 5992
imp 5993 95
= 253 3406
imp 5995 95
all 5996
imp 5997 95
* 3406 0
= 5999 8
imp 6000 95
all 6001
imp 6002 95
imp 6003 95
imp 2858 6004
imp 5998 6005
imp 6006 95
imp 5994 6007
imp 6008 95
imp 6009 95
imp 2887 6010
imp 6011 95
imp 6012 95
imp 5958 6013
imp 6014 95
imp 6015 95
all 6016
imp 6017 95
imp 5952 6018
imp 5952 95
imp 6020 936
imp 6021 95
imp 6019 6022
imp 6023 95
imp 5957 936
imp 1278 5975
all 6026
all 6027
imp 6028 1462
imp 6029 95
imp 6030 95
imp 268 6031
imp 6032 95
imp 6033 95
all 6034
imp 6035 95
imp 6036 95
all 6037
imp 6038 95
imp 6039 2081
imp 6040 95
imp 6041 95
all 6042
imp 6043 95
imp 1996 6004
imp 5998 6045
imp 6046 95
imp 6044 6047
imp 6048 95
imp 6049 95
imp 2909 6050
imp 6051 95
imp 6052 95
imp 6025 6053
imp 6054 95
imp 6055 95
all 6056
imp 6057 95
imp 5952 6058
imp 6020 981
imp 6060 95
imp 6059 6061
imp 6062 95
imp 5957 981
imp 988 5975
all 6065
all 6066
imp 6067 1023
imp 6068 95
imp 6069 95
imp 268 6070
imp 6071 95
imp 6072 95
all 6073
imp 6074 95
imp 6075 95
all 6076
imp 6077 95
imp 6078 1630
imp 6079 95
imp 6080 95
all 6081
imp 6082 95
imp 1636 6004
imp 5998 6084
imp 6085 95
imp 6083 6086
imp 6087 95
imp 6088 95
imp 1877 6089
imp 6090 95
imp 6091 95
imp 6064 6092
imp 6093 95
imp 6094 95
all 6095
imp 6096 95
imp 5952 6097
imp 6020 212
imp 6099 95
imp 6098 6100
imp 6101 95
imp 6102 2960
imp 6063 6103
imp 6024 6104
all 6105
all 6106
all 6107
imp 213 6108
imp 1663 6109
all 6110
spec 3005 605 3121
spec 6111 816 6112
spec 5945 783 6113
mp 3495 6114 3121
mp 3352 6115 3121
spec 5774 0 6116
spec 5702 288 6117
spec 5631 148 6118
mp 4638 6119 3121
mp 4831 6120 3121
mp 4770 6121 3121
+ 8 133
imp 3402 1616
imp 3343 1616
imp 3166 3422
all 6126
all 6127
imp 6128 3186
imp 6129 95
imp 6130 95
imp 268 6131
imp 6132 95
imp 6133 95
all 6134
imp 6135 95
imp 6136 95
all 6137
imp 6138 95
imp 6139 3346
imp 6140 95
imp 6141 95
all 6142
imp 6143 95
imp 6144 3538
imp 6145 95
imp 6146 95
imp 6125 6147
imp 6148 95
imp 6149 95
imp 6124 6150
imp 6151 95
imp 6152 95
all 6153
imp 6154 95
imp 2707 6155
imp 3466 983
imp 6157 95
imp 6156 6158
imp 6159 95
* 133 783
= 6161 1
imp 6162 981
* 148 816
= 70 6164
imp 6165 95
imp 3530 6166
imp 6167 95
imp 6168 95
all 6169
imp 6170 95
imp 6162 95
imp 6172 3450
imp 3448 6173
imp 6174 95
imp 6171 6175
imp 6176 95
imp 6177 95
imp 6163 6178
imp 6179 95
imp 6180 95
imp 3515 6181
imp 6182 95
imp 6183 95
all 6184
imp 6185 95
imp 2707 6186
imp 6187 3552
imp 6188 95
= 6164 1
imp 6190 936
* 288 1345
= 70 6192
imp 6193 95
imp 3666 6194
imp 6195 95
imp 6196 95
all 6197
imp 6198 95
imp 6190 95
imp 6200 3629
imp 3622 6201
imp 6202 95
imp 6199 6203
imp 6204 95
imp 6205 95
imp 6191 6206
imp 6207 95
imp 6208 95
imp 3650 6209
imp 6210 95
imp 6211 95
all 6212
imp 6213 95
imp 3570 6214
imp 6215 3691
imp 6216 95
imp 3610 1630
imp 6218 95
imp 6219 95
all 6220
imp 6221 95
imp 6222 3716
imp 6223 95
imp 6224 95
imp 1839 6225
imp 6226 95
imp 6227 95
imp 3576 6228
imp 6229 95
imp 6230 95
all 6231
imp 6232 95
imp 3570 6233
imp 6234 3647
imp 6235 95
imp 3472 981
imp 3708 3489
imp 6238 95
imp 6239 95
all 6240
imp 6241 95
imp 3495 3629
imp 3622 6243
imp 6244 95
imp 6242 6245
imp 6246 95
imp 6247 95
imp 6237 6248
imp 6249 95
imp 6250 95
imp 3694 6251
imp 6252 95
imp 6253 95
all 6254
imp 6255 95
imp 3570 6256
imp 6257 3730
imp 6258 95
= 8 28
imp 6259 6260
imp 6236 6261
imp 6217 6262
= 6192 1
imp 6264 983
* 605 1681
= 70 6266
imp 6267 95
imp 3788 6268
imp 6269 95
imp 6270 95
all 6271
imp 6272 95
imp 6264 95
imp 6274 3803
imp 3797 6275
imp 6276 95
imp 6273 6277
imp 6278 95
imp 6279 95
imp 6265 6280
imp 6281 95
imp 6282 95
imp 3757 6283
imp 6284 95
imp 6285 95
all 6286
imp 6287 95
imp 3751 6288
imp 6289 3821
imp 6290 95
imp 3877 3668
imp 6292 95
imp 6293 95
all 6294
imp 6295 95
imp 3674 3803
imp 3797 6297
imp 6298 95
imp 6296 6299
imp 6300 95
imp 6301 95
imp 5608 6302
imp 6303 95
imp 6304 95
imp 3863 6305
imp 6306 95
imp 6307 95
all 6308
imp 6309 95
imp 3751 6310
imp 6311 3899
imp 6312 95
imp 6313 2960
imp 3862 6314
imp 6291 6315
all 6316
= 6266 1
imp 6318 983
* 612 2715
= 70 6320
imp 6321 95
imp 5208 6322
imp 6323 95
imp 6324 95
all 6325
imp 6326 95
imp 6318 95
imp 6328 5226
imp 5219 6329
imp 6330 95
imp 6327 6331
imp 6332 95
imp 6333 95
imp 6319 6334
imp 6335 95
imp 6336 95
imp 5175 6337
imp 6338 95
imp 6339 95
all 6340
imp 6341 95
imp 5169 6342
imp 6343 5244
imp 6344 95
imp 5262 2054
imp 6346 95
imp 6347 95
all 6348
imp 6349 95
imp 6350 5309
imp 6351 95
imp 6352 95
imp 2052 6353
imp 6354 95
imp 6355 95
imp 5247 6356
imp 6357 95
imp 6358 95
all 6359
imp 6360 95
imp 5169 6361
imp 6362 5284
imp 6363 95
imp 5301 4913
imp 6365 95
imp 6366 95
all 6367
imp 6368 95
imp 4919 5226
imp 5219 6370
imp 6371 95
imp 6369 6372
imp 6373 95
imp 6374 95
imp 5679 6375
imp 6376 95
imp 6377 95
imp 5287 6378
imp 6379 95
imp 6380 95
all 6381
imp 6382 95
imp 5169 6383
imp 6384 5323
imp 6385 95
imp 6386 2960
imp 6364 6387
imp 6345 6388
all 6389
all 6390
* 612 148
= 6392 1
imp 6393 983
* 783 288
= 70 6395
imp 6396 95
imp 5820 6397
imp 6398 95
imp 6399 95
all 6400
imp 6401 95
imp 6393 95
imp 6403 5839
imp 5832 6404
imp 6405 95
imp 6402 6406
imp 6407 95
imp 6408 95
imp 6394 6409
imp 6410 95
imp 6411 95
imp 5787 6412
imp 6413 95
imp 6414 95
all 6415
imp 6416 95
imp 5781 6417
imp 6418 5857
imp 6419 95
imp 2023 936
imp 5874 2026
imp 6422 95
imp 6423 95
all 6424
imp 6425 95
imp 2032 5839
imp 5832 6427
imp 6428 95
imp 6426 6429
imp 6430 95
imp 6431 95
imp 6421 6432
imp 6433 95
imp 6434 95
imp 5860 6435
imp 6436 95
imp 6437 95
all 6438
imp 6439 95
imp 5781 6440
imp 6441 5896
imp 6442 95
imp 6443 5938
imp 6420 6444
all 6445
all 6446
all 6447
imp 213 6448
imp 1046 6449
spec 6111 20 6112
spec 6450 612 6451
mp 937 6452 3121
mp 2032 6453 3121
spec 6391 0 6454
spec 6317 8 6455
spec 6263 133 6456
imp 3666 3921
imp 6458 95
imp 6459 95
all 6460
imp 6461 95
imp 1663 3629
imp 3622 6463
imp 6464 95
imp 6462 6465
imp 6466 95
imp 6467 95
imp 4263 6468
imp 6469 95
imp 6470 95
imp 3650 6471
imp 6472 95
imp 6473 95
all 6474
imp 6475 95
imp 3570 6476
imp 6477 3691
imp 6478 95
* 20 612
= 0 6161
= 3798 783
imp 6482 95
all 6483
imp 6484 95
= 3624 783
imp 6486 95
all 6487
imp 6488 95
imp 3802 3628
imp 5225 6490
all 6491
imp 6492 95
imp 6489 6493
imp 6494 95
imp 6495 95
imp 6485 6496
imp 6497 95
imp 5225 1080
imp 5838 6499
all 6500
imp 6501 95
imp 3802 6502
imp 6503 95
imp 6504 95
imp 5225 6505
imp 6506 95
= 347 3437
imp 6507 6508
imp 4873 6509
= 76 2715
imp 6511 95
all 6512
imp 6513 95
= 76 1681
imp 6515 95
all 6516
imp 6517 95
imp 4864 509
imp 5005 6519
all 6520
imp 6521 95
imp 6518 6522
imp 6523 95
imp 6524 95
imp 6514 6525
imp 6526 95
imp 5838 1080
imp 6003 6528
all 6529
imp 6530 95
imp 5225 6531
imp 6532 95
imp 6533 95
imp 5838 6534
imp 6535 95
= 65 4613
imp 6536 6537
imp 6527 6538
all 6539
= 76 3406
imp 6541 95
all 6542
imp 6543 95
imp 5153 2593
all 6545
imp 6546 95
imp 2592 6547
imp 6548 95
imp 6549 95
imp 6544 6550
imp 6551 95
* 3580 0
= 6553 8
imp 6554 95
all 6555
imp 6556 95
imp 6557 2466
all 6558
imp 6559 95
imp 1050 6560
imp 6561 95
imp 6562 95
imp 6003 6563
imp 6564 95
* 2715 20
= 65 6566
imp 6565 6567
imp 6552 6568
all 6569
all 6570
spec 2624 816 3121
spec 6571 783 6572
spec 6540 20 6573
spec 6510 612 6574
mp 4852 6575 3121
mp 6498 6576 3121
refl 6480
law 6578
subst 6481 6480 3315 6577 6579
subst 6479 3315 6480 6580 3121
mp 6189 6457 6581
mp 4733 6582 3121
mp 6160 6583 3121
refl 0
law 6585
subst 958 0 6123 6584 6586
subst 5584 0 4690 6122 6587
subst 4705 8 288 5582 6588
mp 4691 4703 6589
intro 6590
mp 4679 3121 6591
+ 148 288
= 4109 6593
+ 0 605
= 4692 6595
= 148 605
imp 6596 6597
spec 4700 288 4701
spec 6598 148 6599
= 4690 0
= 1675 6595
spec 18 288 3121
spec 6602 148 6603
mp 4709 3121 3121
intro 6605
intro 6606
mp 4711 5575 6607
intro 6608
dne 6609
mp 4683 6610 3121
subst 4705 8 148 6611 6588
subst 6601 4690 6593 6604 6612
mp 6594 6600 6613
intro 6614
mp 4685 6592 6615
intro 6616
mp 4688 3121 6617
intro 6618
gen 6619
mp 4640 4673 6620
intro 6621
dne 6622
mp 4610 3121 6623
intro 6624
gen 6625
mp 4593 4595 6626
intro 6627
dne 6628
intro 6629
= 1 3134
= 325 3198
imp 6632 95
all 6633
imp 6634 95
= 1 0
imp 6636 95
imp 338 6637
spec 210 1 3121
spec 6638 3134 6639
= 325 816
imp 6641 95
all 6642
imp 6643 95
* 816 8
= 325 6645
imp 6646 95
all 6647
imp 6648 95
imp 338 6649
imp 6644 6650
spec 345 612 3121
spec 6651 605 6652
= 1 612
imp 6654 95
= 5 783
imp 6656 95
all 6657
imp 6658 95
imp 6637 338
imp 118 6660
spec 231 1 3121
spec 6661 612 6662
spec 118 612 3121
mp 6659 6663 6664
subst 212 1 612 3121 4500
mp 2023 3121 6666
intro 6667
mp 6655 6665 6668
mp 3981 6653 6669
= 1 605
imp 6671 95
= 5 612
imp 6673 95
all 6674
imp 6675 95
spec 6661 605 6662
spec 118 605 3121
mp 6676 6677 6678
subst 212 1 605 3121 4500
mp 1993 3121 6680
intro 6681
mp 6672 6679 6682
mp 3953 6670 6683
mp 6635 6640 6684
* 0 288
= 3015 605
imp 6687 95
all 6688
imp 6689 95
= 2753 605
imp 6691 95
all 6692
imp 6693 95
imp 3019 2793
imp 3628 6695
all 6696
imp 6697 95
imp 6694 6698
imp 6699 95
imp 6700 95
imp 6690 6701
imp 6702 95
= 76 816
imp 6704 95
all 6705
imp 6706 95
= 76 783
imp 6708 95
all 6709
imp 6710 95
imp 3563 509
imp 3744 6712
all 6713
imp 6714 95
imp 6711 6715
imp 6716 95
imp 6717 95
imp 6707 6718
imp 6719 95
imp 3628 1080
imp 3802 6721
all 6722
imp 6723 95
imp 3019 6724
imp 6725 95
imp 6726 95
imp 3628 6727
imp 6728 95
= 65 3198
imp 6729 6730
imp 6720 6731
= 76 1345
imp 6733 95
all 6734
imp 6735 95
imp 3744 509
imp 4843 6737
all 6738
imp 6739 95
imp 6707 6740
imp 6741 95
imp 6742 95
imp 6736 6743
imp 6744 95
imp 3802 1080
imp 5225 6746
all 6747
imp 6748 95
imp 3628 6749
imp 6750 95
imp 6751 95
imp 3802 6752
imp 6753 95
= 65 3315
imp 6754 6755
imp 6745 6756
all 6757
imp 4864 2593
all 6759
imp 6760 95
imp 2592 6761
imp 6762 95
imp 6763 95
imp 6518 6764
imp 6765 95
imp 5838 2466
all 6767
imp 6768 95
imp 1050 6769
imp 6770 95
imp 6771 95
imp 5225 6772
imp 6773 95
* 1345 20
= 65 6775
imp 6774 6776
imp 6766 6777
all 6778
all 6779
spec 2624 612 3121
spec 6780 605 6781
spec 6758 0 6782
spec 6732 288 6783
mp 4544 6784 3121
mp 6703 6785 3121
= 4503 65
refl 288
law 6788
subst 2973 288 1 3121 6789
refl 51
law 6791
subst 6787 1 288 6790 6792
= 0 4503
spec 52 0 3121
subst 6794 51 1 6795 6792
subst 6636 51 6686 6793 6796
subst 6636 6686 3134 6786 6797
mp 6631 6685 6798
intro 6799
mp 1996 6630 6800
intro 6801
imp 3563 377
imp 3744 6803
all 6804
imp 6805 95
imp 2008 6806
imp 6807 95
imp 6808 95
imp 3563 6809
imp 6810 95
imp 6811 213
imp 3352 6812
imp 4843 938
all 6814
imp 6815 95
imp 377 6816
imp 6817 95
imp 6818 95
imp 3744 6819
imp 6820 95
imp 6821 213
imp 3495 6822
all 6823
spec 950 612 3121
spec 6824 605 6825
spec 6813 0 6826
mp 2032 6827 3121
mp 4544 6828 3121
mp 213 6802 6829
mp 4569 3121 6830
intro 6831
gen 6832
mp 4546 4559 6833
intro 6834
dne 6835
intro 6836
intro 6837
intro 6838
intro 6839
intro 6840
intro 6841
gen 6842
gen 6843
gen 6844
gen 6845
gen 6846
gen 6847
gen 6848
mp 3046 4535 6849
intro 6850
= 133 0
= 16 1
mp 2987 3121 3121
intro 6854
intro 6855
mp 2989 3121 6856
intro 6857
dne 6858
mp 2981 6859 3121
refl 8
law 6861
subst 970 8 1 6860 6862
= 5 1
mp 2992 3121 3121
intro 6865
intro 6866
mp 2994 3121 6867
intro 6868
dne 6869
mp 2981 6870 3121
subst 958 0 1 6871 6586
subst 6864 1 0 6872 4515
subst 6853 1 8 6863 6873
subst 4086 11 1 6874 4091
mp 2982 3121 3121
intro 6876
intro 6877
mp 2984 3121 6878
intro 6879
dne 6880
mp 2981 6881 3121
subst 6852 1 11 6875 6882
mp 2960 3121 6883
intro 6884
imp 3132 1616
imp 6139 3136
imp 6887 95
imp 6888 95
all 6889
imp 6890 95
imp 3142 3450
imp 3448 6892
imp 6893 95
imp 6891 6894
imp 6895 95
imp 6896 95
imp 6886 6897
imp 6898 95
imp 6899 95
imp 6124 6900
imp 6901 95
imp 6902 95
all 6903
imp 6904 95
imp 1993 983
imp 3436 2054
imp 6907 95
imp 6908 95
all 6909
imp 6910 95
imp 1994 3450
imp 3448 6912
imp 6913 95
imp 6911 6914
imp 6915 95
imp 6916 95
imp 6906 6917
imp 6918 95
imp 6919 95
imp 3403 6920
imp 6921 95
imp 6922 95
all 6923
imp 6924 95
imp 3530 2081
imp 6926 95
imp 6927 95
all 6928
imp 6929 95
imp 1996 3450
imp 3448 6931
imp 6932 95
imp 6930 6933
imp 6934 95
imp 6935 95
imp 2079 6936
imp 6937 95
imp 6938 95
imp 3515 6939
imp 6940 95
imp 6941 95
all 6942
imp 6943 95
imp 6944 3273
imp 6925 6945
imp 6905 6946
imp 3575 1995
imp 3161 1995
imp 3283 3596
all 6950
all 6951
imp 6952 3303
imp 6953 95
imp 6954 95
imp 268 6955
imp 6956 95
imp 6957 95
all 6958
imp 6959 95
imp 6960 95
all 6961
imp 6962 95
imp 6963 3200
imp 6964 95
imp 6965 95
all 6966
imp 6967 95
imp 3206 3629
imp 3622 6969
imp 6970 95
imp 6968 6971
imp 6972 95
imp 6973 95
imp 6949 6974
imp 6975 95
imp 6976 95
imp 6948 6977
imp 6978 95
imp 6979 95
all 6980
imp 6981 95
imp 3666 2026
imp 6983 95
imp 6984 95
all 6985
imp 6986 95
imp 2032 3629
imp 3622 6988
imp 6989 95
imp 6987 6990
imp 6991 95
imp 6992 95
imp 6421 6993
imp 6994 95
imp 6995 95
imp 3650 6996
imp 6997 95
imp 6998 95
all 6999
imp 7000 95
imp 3708 2054
imp 7002 95
imp 7003 95
all 7004
imp 7005 95
imp 1994 3629
imp 3622 7007
imp 7008 95
imp 7006 7009
imp 7010 95
imp 7011 95
imp 3250 7012
imp 7013 95
imp 7014 95
imp 3694 7015
imp 7016 95
imp 7017 95
all 7018
imp 7019 95
imp 7020 3393
imp 7001 7021
imp 6982 7022
all 7023
imp 3278 983
imp 3788 3317
imp 7026 95
imp 7027 95
all 7028
imp 7029 95
imp 3323 3803
imp 3797 7031
imp 7032 95
imp 7030 7033
imp 7034 95
imp 7035 95
imp 7025 7036
imp 7037 95
imp 7038 95
imp 3757 7039
imp 7040 95
imp 7041 95
all 7042
imp 7043 95
imp 3838 3346
imp 7045 95
imp 7046 95
all 7047
imp 7048 95
imp 3352 3803
imp 3797 7050
imp 7051 95
imp 7049 7052
imp 7053 95
imp 7054 95
imp 3344 7055
imp 7056 95
imp 7057 95
imp 3824 7058
imp 7059 95
imp 7060 95
all 7061
imp 7062 95
imp 3877 2026
imp 7064 95
imp 7065 95
all 7066
imp 7067 95
imp 2032 3803
imp 3797 7069
imp 7070 95
imp 7068 7071
imp 7072 95
imp 7073 95
imp 3370 7074
imp 7075 95
imp 7076 95
imp 3863 7077
imp 7078 95
imp 7079 95
all 7080
imp 7081 95
imp 7082 2960
imp 7063 7083
imp 7044 7084
all 7085
all 7086
* 816 148
= 7088 1
imp 7089 983
* 1345 288
= 70 7091
imp 7092 95
imp 5208 7093
imp 7094 95
imp 7095 95
all 7096
imp 7097 95
imp 7089 95
imp 7099 5226
imp 5219 7100
imp 7101 95
imp 7098 7102
imp 7103 95
imp 7104 95
imp 7090 7105
imp 7106 95
imp 7107 95
imp 5175 7108
imp 7109 95
imp 7110 95
all 7111
imp 7112 95
imp 5262 3489
imp 7114 95
imp 7115 95
all 7116
imp 7117 95
imp 3495 5226
imp 5219 7119
imp 7120 95
imp 7118 7121
imp 7122 95
imp 7123 95
imp 3473 7124
imp 7125 95
imp 7126 95
imp 5247 7127
imp 7128 95
imp 7129 95
all 7130
imp 7131 95
imp 5301 1630
imp 7133 95
imp 7134 95
all 7135
imp 7136 95
imp 1636 5226
imp 5219 7138
imp 7139 95
imp 7137 7140
imp 7141 95
imp 7142 95
imp 1877 7143
imp 7144 95
imp 7145 95
imp 5287 7146
imp 7147 95
imp 7148 95
all 7149
imp 7150 95
imp 7151 2960
imp 7132 7152
imp 7113 7153
all 7154
all 7155
all 7156
imp 213 7157
imp 1996 7158
imp 2707 7159
imp 5820 2889
imp 7161 95
imp 7162 95
all 7163
imp 7164 95
imp 2858 5839
imp 5832 7166
imp 7167 95
imp 7165 7168
imp 7169 95
imp 7170 95
imp 2887 7171
imp 7172 95
imp 7173 95
imp 5787 7174
imp 7175 95
imp 7176 95
all 7177
imp 7178 95
imp 5874 2081
imp 7180 95
imp 7181 95
all 7182
imp 7183 95
imp 1996 5839
imp 5832 7185
imp 7186 95
imp 7184 7187
imp 7188 95
imp 7189 95
imp 2909 7190
imp 7191 95
imp 7192 95
imp 5860 7193
imp 7194 95
imp 7195 95
all 7196
imp 7197 95
imp 5932 2960
imp 7198 7199
imp 7179 7200
all 7201
all 7202
all 7203
imp 213 7204
imp 1663 7205
imp 3570 7206
all 7207
spec 2971 288 3121
spec 7208 148 7209
spec 7160 133 7210
mp 2979 7211 3121
mp 1636 7212 3121
mp 1046 7213 3121
spec 7087 20 7214
spec 7024 8 7215
spec 6947 0 7216
mp 2980 3121 3121
intro 7218
intro 7219
mp 2984 3121 7220
intro 7221
dne 7222
mp 2979 7223 3121
mp 2908 7217 7224
mp 2986 3121 3121
intro 7226
intro 7227
mp 2989 3121 7228
intro 7229
dne 7230
mp 2979 7231 3121
mp 2928 7225 7232
mp 2991 3121 3121
intro 7234
intro 7235
mp 2994 3121 7236
intro 7237
dne 7238
mp 2979 7239 3121
mp 2959 7233 7240
mp 2960 3121 7241
intro 7242
mp 2981 6885 7243
intro 7244
dne 7245
intro 7246
intro 7247
intro 7248
gen 7249
gen 7250
gen 7251
intro 7252
intro 7253
gen 7254
gen 7255
gen 7256
mp 3006 6851 7257
intro 7258
= 133 21
imp 3487 2081
imp 7261 95
imp 7262 95
all 7263
imp 7264 95
imp 7265 6933
imp 7266 95
imp 7267 95
imp 2909 7268
imp 7269 95
imp 7270 95
imp 3471 7271
imp 7272 95
imp 7273 95
all 7274
= 148 2806
imp 3278 981
imp 3877 3317
imp 7278 95
imp 7279 95
all 7280
imp 7281 95
imp 7282 7033
imp 7283 95
imp 7284 95
imp 7277 7285
imp 7286 95
imp 7287 95
imp 3863 7288
imp 7289 95
imp 7290 95
all 7291
imp 7292 95
= 0 4109
imp 7293 7294
imp 3402 2807
imp 3132 2807
imp 2816 3422
all 7298
all 7299
imp 7300 2837
imp 7301 95
imp 7302 95
imp 268 7303
imp 7304 95
imp 7305 95
all 7306
imp 7307 95
imp 7308 95
all 7309
imp 7310 95
= 2849 3134
imp 7312 95
imp 7311 7313
imp 7314 95
imp 7315 95
all 7316
imp 7317 95
= 3015 75
imp 7319 95
all 7320
imp 7321 95
imp 7322 95
imp 3142 7323
imp 3448 7324
imp 7325 95
imp 7318 7326
imp 7327 95
imp 7328 95
imp 7297 7329
imp 7330 95
imp 7331 95
imp 7296 7332
imp 7333 95
= 4109 1
imp 3575 7335
imp 3161 7335
+ 1345 816
= 190 7338
imp 7339 95
all 7340
imp 7341 95
imp 7342 3596
all 7343
all 7344
+ 783 612
s 7346
* 7347 8
s 7348
= 758 7349
imp 7350 95
all 7351
imp 7352 95
* 0 7349
+ 7354 133
= 20 7355
imp 7356 95
all 7357
imp 7358 95
imp 7359 95
imp 7353 7360
imp 7361 95
imp 7362 95
imp 7345 7363
imp 7364 95
imp 7365 95
imp 268 7366
imp 7367 95
imp 7368 95
all 7369
imp 7370 95
imp 7371 95
all 7372
imp 7373 95
imp 7374 3200
imp 7375 95
imp 7376 95
all 7377
imp 7378 95
imp 7379 6971
imp 7380 95
imp 7381 95
imp 7337 7382
imp 7383 95
imp 7384 95
imp 7336 7385
imp 7386 95
imp 3404 981
imp 5301 3439
imp 7389 95
imp 7390 95
all 7391
imp 7392 95
imp 3449 5226
imp 5219 7394
imp 7395 95
imp 7393 7396
imp 7397 95
imp 7398 95
imp 7388 7399
imp 7400 95
imp 7401 95
imp 5287 7402
imp 7403 95
imp 7404 95
all 7405
imp 7406 95
= 0 4690
imp 7407 7408
all 7409
imp 7387 7410
imp 5913 4615
imp 7412 95
imp 7413 95
all 7414
imp 7415 95
imp 4621 5839
imp 5832 7417
imp 7418 95
imp 7416 7419
imp 7420 95
imp 7421 95
imp 4612 7422
imp 7423 95
imp 7424 95
imp 5899 7425
imp 7426 95
imp 7427 95
all 7428
imp 7429 95
imp 7430 970
all 7431
imp 7290 7432
all 7433
imp 5301 1511
imp 7435 95
imp 7436 95
all 7437
imp 7438 95
imp 937 5226
imp 5219 7440
imp 7441 95
imp 7439 7442
imp 7443 95
imp 7444 95
imp 1510 7445
imp 7446 95
imp 7447 95
imp 5287 7448
imp 7449 95
imp 6097 970
all 7451
imp 7450 7452
all 7453
all 7454
spec 2634 612 3121
spec 7455 2850 7456
spec 7434 2806 7457
spec 7411 65 7458
= 1474 612
imp 7460 95
imp 3436 7461
imp 7462 95
imp 7463 95
all 7464
imp 7465 95
imp 3976 95
imp 1994 7467
imp 3448 7468
imp 7469 95
imp 7466 7470
imp 7471 95
imp 7472 95
imp 6906 7473
imp 7474 95
imp 7475 95
imp 3403 7476
imp 7477 95
imp 3575 1616
imp 2023 1616
imp 3166 3596
all 7481
all 7482
imp 7483 3186
imp 7484 95
imp 7485 95
imp 268 7486
imp 7487 95
imp 7488 95
all 7489
imp 7490 95
imp 7491 95
all 7492
imp 7493 95
= 1156 783
imp 7495 95
imp 7494 7496
imp 7497 95
imp 7498 95
all 7499
imp 7500 95
= 3624 133
imp 7502 95
all 7503
imp 7504 95
imp 7505 95
imp 2032 7506
imp 3622 7507
imp 7508 95
imp 7501 7509
imp 7510 95
imp 7511 95
imp 7480 7512
imp 7513 95
imp 7514 95
imp 7479 7515
imp 7516 95
imp 3610 2054
imp 7518 95
imp 7519 95
all 7520
imp 7521 95
imp 7522 7009
imp 7523 95
imp 7524 95
imp 6906 7525
imp 7526 95
imp 7527 95
imp 3576 7528
imp 7529 95
* 0 169
= 7531 3198
imp 7532 95
imp 7374 7533
imp 7534 95
imp 7535 95
all 7536
imp 7537 95
= 3624 169
imp 7539 95
all 7540
imp 7541 95
imp 7542 95
imp 3206 7543
imp 3622 7544
imp 7545 95
imp 7538 7546
imp 7547 95
imp 7548 95
imp 7337 7549
imp 7550 95
imp 7551 95
imp 7336 7552
imp 7553 95
imp 7530 7554
imp 7517 7555
imp 1994 7556
imp 2032 7557
imp 3751 7558
imp 3756 1995
imp 3343 1995
imp 3283 3774
all 7562
all 7563
imp 7564 3303
imp 7565 95
imp 7566 95
imp 268 7567
imp 7568 95
imp 7569 95
all 7570
imp 7571 95
imp 7572 95
all 7573
imp 7574 95
= 1474 816
imp 7576 95
imp 7575 7577
imp 7578 95
imp 7579 95
all 7580
imp 7581 95
= 3798 20
imp 7583 95
all 7584
imp 7585 95
imp 7586 95
imp 3352 7587
imp 3797 7588
imp 7589 95
imp 7582 7590
imp 7591 95
imp 7592 95
imp 7561 7593
imp 7594 95
imp 7595 95
imp 7560 7596
imp 7597 95
imp 3756 1616
imp 3166 3774
all 7600
all 7601
imp 7602 3186
imp 7603 95
imp 7604 95
imp 268 7605
imp 7606 95
imp 7607 95
all 7608
imp 7609 95
imp 7610 95
all 7611
imp 7612 95
imp 7613 2026
imp 7614 95
imp 7615 95
all 7616
imp 7617 95
imp 7618 7071
imp 7619 95
imp 7620 95
imp 7480 7621
imp 7622 95
imp 7623 95
imp 7599 7624
imp 7625 95
= 4690 1
imp 3756 7627
imp 3278 7627
+ 1681 1345
= 190 7630
imp 7631 95
all 7632
imp 7633 95
imp 7634 3774
all 7635
all 7636
s 2812
* 7638 8
s 7639
= 758 7640
imp 7641 95
all 7642
imp 7643 95
* 0 7640
+ 7645 133
= 20 7646
imp 7647 95
all 7648
imp 7649 95
imp 7650 95
imp 7644 7651
imp 7652 95
imp 7653 95
imp 7637 7654
imp 7655 95
imp 7656 95
imp 268 7657
imp 7658 95
imp 7659 95
all 7660
imp 7661 95
imp 7662 95
all 7663
imp 7664 95
= 2849 3315
imp 7666 95
imp 7665 7667
imp 7668 95
imp 7669 95
all 7670
imp 7671 95
= 3798 75
imp 7673 95
all 7674
imp 7675 95
imp 7676 95
imp 3323 7677
imp 3797 7678
imp 7679 95
imp 7672 7680
imp 7681 95
imp 7682 95
imp 7629 7683
imp 7684 95
imp 7685 95
imp 7628 7686
imp 7687 95
imp 7626 7688
imp 7598 7689
imp 2032 7690
imp 3352 7691
imp 5169 7692
all 7693
imp 5174 1993
imp 3472 1993
imp 4776 5194
all 7697
all 7698
imp 7699 4796
imp 7700 95
imp 7701 95
imp 268 7702
imp 7703 95
imp 7704 95
all 7705
imp 7706 95
imp 7707 95
all 7708
imp 7709 95
= 1474 1345
imp 7711 95
imp 7710 7712
imp 7713 95
imp 7714 95
all 7715
imp 7716 95
= 5221 20
imp 7718 95
all 7719
imp 7720 95
imp 7721 95
imp 3495 7722
imp 5219 7723
imp 7724 95
imp 7717 7725
imp 7726 95
imp 7727 95
imp 7696 7728
imp 7729 95
imp 7730 95
imp 7695 7731
imp 7732 95
imp 5262 3346
imp 7734 95
imp 7735 95
all 7736
imp 7737 95
imp 3352 5226
imp 5219 7739
imp 7740 95
imp 7738 7741
imp 7742 95
imp 7743 95
imp 3344 7744
imp 7745 95
imp 7746 95
imp 5247 7747
imp 7748 95
+ 605 20
= 7750 1
imp 5174 7751
imp 3404 7751
+ 2715 783
= 190 7754
imp 7755 95
all 7756
imp 7757 95
imp 7758 5194
all 7759
all 7760
+ 1345 605
s 7762
* 7763 8
s 7764
= 758 7765
imp 7766 95
all 7767
imp 7768 95
* 0 7765
+ 7770 133
= 20 7771
imp 7772 95
all 7773
imp 7774 95
imp 7775 95
imp 7769 7776
imp 7777 95
imp 7778 95
imp 7761 7779
imp 7780 95
imp 7781 95
imp 268 7782
imp 7783 95
imp 7784 95
all 7785
imp 7786 95
imp 7787 95
all 7788
imp 7789 95
= 2849 3437
imp 7791 95
imp 7790 7792
imp 7793 95
imp 7794 95
all 7795
imp 7796 95
= 5221 75
imp 7798 95
all 7799
imp 7800 95
imp 7801 95
imp 3449 7802
imp 5219 7803
imp 7804 95
imp 7797 7805
imp 7806 95
imp 7807 95
imp 7753 7808
imp 7809 95
imp 7810 95
imp 7752 7811
imp 7812 95
imp 7749 7813
imp 7733 7814
imp 3352 7815
imp 3495 7816
imp 5781 7817
all 7818
all 7819
imp 3651 983
= 1474 1681
imp 7822 95
imp 5820 7823
imp 7824 95
imp 7825 95
all 7826
imp 7827 95
= 5834 20
imp 7829 95
all 7830
imp 7831 95
imp 7832 95
imp 3674 7833
imp 5832 7834
imp 7835 95
imp 7828 7836
imp 7837 95
imp 7838 95
imp 7821 7839
imp 7840 95
imp 7841 95
imp 5787 7842
imp 7843 95
imp 5874 3489
imp 7845 95
imp 7846 95
all 7847
imp 7848 95
imp 3495 5839
imp 5832 7850
imp 7851 95
imp 7849 7852
imp 7853 95
imp 7854 95
imp 3473 7855
imp 7856 95
imp 7857 95
imp 5860 7858
imp 7859 95
imp 5786 2807
imp 4611 2807
imp 2816 5806
all 7863
all 7864
imp 7865 2837
imp 7866 95
imp 7867 95
imp 268 7868
imp 7869 95
imp 7870 95
all 7871
imp 7872 95
imp 7873 95
all 7874
imp 7875 95
= 2849 4613
imp 7877 95
imp 7876 7878
imp 7879 95
imp 7880 95
all 7881
imp 7882 95
= 5834 75
imp 7884 95
all 7885
imp 7886 95
imp 7887 95
imp 4621 7888
imp 5832 7889
imp 7890 95
imp 7883 7891
imp 7892 95
imp 7893 95
imp 7862 7894
imp 7895 95
imp 7896 95
imp 7861 7897
imp 7898 95
imp 7860 7899
imp 7844 7900
imp 3495 7901
imp 3674 7902
imp 5952 7903
all 7904
all 7905
all 7906
= 0 3406
imp 957 7908
imp 5153 7909
all 7910
imp 7911 95
imp 5998 7912
imp 7913 95
imp 4875 983
= 1474 2715
imp 7916 95
imp 5989 7917
imp 7918 95
imp 7919 95
all 7920
imp 7921 95
= 5999 20
imp 7923 95
all 7924
imp 7925 95
imp 7926 95
imp 4919 7927
imp 5998 7928
imp 7929 95
imp 7922 7930
imp 7931 95
imp 7932 95
imp 7915 7933
imp 7934 95
imp 7935 95
imp 5958 7936
imp 7937 95
imp 6039 1630
imp 7939 95
imp 7940 95
all 7941
imp 7942 95
imp 7943 6086
imp 7944 95
imp 7945 95
imp 1617 7946
imp 7947 95
imp 7948 95
imp 6025 7949
imp 7950 95
imp 5957 2807
* 1681 148
= 7953 1
imp 7954 2807
imp 2816 5975
all 7956
all 7957
imp 7958 2837
imp 7959 95
imp 7960 95
imp 268 7961
imp 7962 95
imp 7963 95
all 7964
imp 7965 95
imp 7966 95
all 7967
imp 7968 95
* 2715 288
= 2849 7970
imp 7971 95
imp 7969 7972
imp 7973 95
imp 7974 95
all 7975
imp 7976 95
imp 7954 95
= 5999 75
imp 7979 95
all 7980
imp 7981 95
imp 7982 95
imp 7978 7983
imp 5998 7984
imp 7985 95
imp 7977 7986
imp 7987 95
imp 7988 95
imp 7955 7989
imp 7990 95
imp 7991 95
imp 7952 7992
imp 7993 95
imp 7951 7994
imp 7938 7995
imp 1636 7996
imp 4919 7997
imp 7914 7998
all 7999
all 8000
all 8001
all 8002
= 253 3580
imp 8004 95
all 8005
imp 8006 95
= 0 3580
imp 957 8008
imp 5345 8009
all 8010
imp 8011 95
imp 8007 8012
imp 8013 95
+ 3580 0
= 8015 57
imp 8016 95
all 8017
imp 8018 95
imp 8019 983
v n19
* 8 8021
s 8022
+ 8023 0
= 8024 294
imp 8025 95
all 8026
imp 8027 95
+ 299 8022
= 148 8029
imp 8030 95
all 8031
imp 8032 95
imp 8033 95
imp 8028 8034
imp 8035 95
imp 287 8036
imp 1388 8037
all 8038
all 8039
imp 8040 1408
imp 8041 95
imp 8042 95
imp 268 8043
imp 8044 95
imp 8045 95
all 8046
imp 8047 95
imp 8048 95
all 8049
imp 8050 95
imp 8051 2747
imp 8052 95
imp 8053 95
all 8054
imp 8055 95
= 6553 20
imp 8057 95
all 8058
imp 8059 95
imp 8060 95
imp 1996 8061
imp 8007 8062
imp 8063 95
imp 8056 8064
imp 8065 95
imp 8066 95
imp 2714 8067
imp 8068 95
imp 8069 95
imp 8020 8070
imp 8071 95
imp 8019 936
imp 1278 8037
all 8074
all 8075
imp 8076 1462
imp 8077 95
imp 8078 95
imp 268 8079
imp 8080 95
imp 8081 95
all 8082
imp 8083 95
imp 8084 95
all 8085
imp 8086 95
imp 8087 1630
imp 8088 95
imp 8089 95
all 8090
imp 8091 95
imp 6557 95
imp 1636 8093
imp 8007 8094
imp 8095 95
imp 8092 8096
imp 8097 95
imp 8098 95
imp 1617 8099
imp 8100 95
imp 8101 95
imp 8073 8102
imp 8103 95
imp 8019 2807
imp 2816 8037
all 8106
all 8107
imp 8108 2837
imp 8109 95
imp 8110 95
imp 268 8111
imp 8112 95
imp 8113 95
all 8114
imp 8115 95
imp 8116 95
all 8117
imp 8118 95
imp 8119 2852
imp 8120 95
imp 8121 95
all 8122
imp 8123 95
= 6553 75
imp 8125 95
all 8126
imp 8127 95
imp 8128 95
imp 2858 8129
imp 8007 8130
imp 8131 95
imp 8124 8132
imp 8133 95
imp 8134 95
imp 2811 8135
imp 8136 95
imp 8137 95
imp 8105 8138
imp 8139 95
imp 8104 8140
imp 8072 8141
imp 1636 8142
imp 1996 8143
imp 8014 8144
all 8145
all 8146
all 8147
all 8148
all 8149
spec 2885 612 3121
spec 8150 605 8151
spec 8003 288 8152
spec 7907 133 8153
spec 7820 20 8154
spec 7694 8 8155
spec 7559 0 8156
mp 3570 8157 3121
mp 1994 8158 3121
mp 1996 8159 3121
mp 7478 8160 3121
mp 7273 8161 3121
mp 7334 7459 8162
spec 7295 148 8163
mp 6982 8164 3121
mp 7276 3121 8165
intro 8166
gen 8167
mp 7275 3121 8168
intro 8169
dne 8170
mp 7260 3121 8171
intro 8172
gen 8173
mp 2927 3121 8174
intro 8175
dne 8176
intro 8177
intro 8178
intro 8179
gen 8180
gen 8181
gen 8182
intro 8183
intro 8184
intro 8185
gen 8186
gen 8187
gen 8188
mp 2972 7259 8189
intro 8190
imp 3402 7335
imp 3132 7335
imp 7342 3422
all 8194
all 8195
imp 8196 7363
imp 8197 95
imp 8198 95
imp 268 8199
imp 8200 95
imp 8201 95
all 8202
imp 8203 95
imp 8204 95
all 8205
imp 8206 95
* 0 442
= 8208 3134
imp 8209 95
imp 8207 8210
imp 8211 95
imp 8212 95
all 8213
imp 8214 95
= 3015 442
imp 8216 95
all 8217
imp 8218 95
imp 8219 95
imp 3142 8220
imp 3448 8221
imp 8222 95
imp 8215 8223
imp 8224 95
imp 8225 95
imp 8193 8226
imp 8227 95
imp 8228 95
imp 8192 8229
imp 8230 95
imp 3436 2747
imp 8232 95
imp 8233 95
all 8234
imp 8235 95
imp 1996 7467
imp 3448 8237
imp 8238 95
imp 8236 8239
imp 8240 95
imp 8241 95
imp 2714 8242
imp 8243 95
imp 8244 95
imp 3403 8245
imp 8246 95
imp 3575 7627
imp 3161 7627
imp 7634 3596
all 8250
all 8251
imp 8252 7654
imp 8253 95
imp 8254 95
imp 268 8255
imp 8256 95
imp 8257 95
all 8258
imp 8259 95
imp 8260 95
all 8261
imp 8262 95
* 0 2352
= 8264 3198
imp 8265 95
imp 8263 8266
imp 8267 95
imp 8268 95
all 8269
imp 8270 95
= 3624 2352
imp 8272 95
all 8273
imp 8274 95
imp 8275 95
imp 3206 8276
imp 3622 8277
imp 8278 95
imp 8271 8279
imp 8280 95
imp 8281 95
imp 8249 8282
imp 8283 95
imp 8284 95
imp 8248 8285
imp 8286 95
= 253 57
imp 8288 95
all 8289
imp 8290 95
spec 202 57 3121
= 3752 8
imp 8293 95
all 8294
imp 8295 95
imp 8296 955
imp 3797 8297
imp 129 955
imp 969 8299
all 8300
spec 146 252 3121
spec 8301 783 8302
spec 8298 57 8303
mp 3622 3121 3121
intro 8305
intro 8306
mp 3750 3121 8307
intro 8308
dne 8309
mp 3622 8304 8310
mp 3575 8311 3121
mp 8291 8292 8312
intro 8313
dne 8314
intro 8315
mp 8248 3121 8316
= 0 3198
refl 3134
law 8319
subst 8318 3134 1 3121 8320
mp 6631 6685 8321
intro 8322
mp 3161 8323 3121
intro 8324
dne 8325
intro 8326
mp 8249 3121 8327
s 2352
+ 8329 0
= 8330 7349
imp 8331 95
all 8332
imp 8333 95
+ 7354 2352
= 20 8335
imp 8336 95
all 8337
imp 8338 95
imp 8339 95
imp 8334 8340
imp 8341 95
imp 8342 95
imp 8196 8343
imp 8344 95
imp 8345 95
imp 268 8346
imp 8347 95
imp 8348 95
all 8349
imp 8350 95
imp 8351 95
all 8352
imp 8353 95
* 65 442
= 8355 3134
imp 8356 95
imp 8354 8357
imp 8358 95
spec 8269 65 3121
= 1238 7640
imp 8361 95
all 8362
imp 8363 95
+ 7645 1236
= 20 8365
imp 8366 95
all 8367
imp 8368 95
imp 8369 95
imp 8364 8370
imp 8371 95
imp 8372 95
imp 8252 8373
imp 8374 95
imp 8375 95
imp 268 8376
imp 8377 95
imp 8378 95
all 8379
imp 8380 95
imp 8381 95
all 8382
imp 8383 95
imp 7494 8384
imp 776 3774
all 8386
all 8387
imp 8388 870
imp 8389 95
imp 8390 95
imp 268 8391
imp 8392 95
imp 8393 95
all 8394
imp 8395 95
imp 8396 95
all 8397
imp 8398 95
+ 2715 605
= 190 8400
imp 8401 95
all 8402
imp 8403 95
imp 8404 3774
all 8405
all 8406
* 605 133
s 8408
+ 8409 0
+ 1345 148
s 8411
* 8412 8
s 8413
= 8410 8414
imp 8415 95
all 8416
imp 8417 95
* 0 8414
+ 8419 8408
= 20 8420
imp 8421 95
all 8422
imp 8423 95
imp 8424 95
imp 8418 8425
imp 8426 95
imp 8427 95
imp 8407 8428
imp 8429 95
imp 8430 95
imp 268 8431
imp 8432 95
imp 8433 95
all 8434
imp 8435 95
imp 8436 95
all 8437
imp 8438 95
imp 8399 8439
all 8440
= 655 3172
imp 8442 95
all 8443
imp 8444 95
+ 3177 148
= 20 8446
imp 8447 95
all 8448
imp 8449 95
imp 8450 95
imp 8445 8451
imp 8452 95
imp 8453 95
imp 6128 8454
imp 8455 95
imp 8456 95
imp 268 8457
imp 8458 95
imp 8459 95
all 8460
imp 8461 95
imp 8462 95
all 8463
imp 8464 95
imp 776 5194
all 8466
all 8467
imp 8468 870
imp 8469 95
imp 8470 95
imp 268 8471
imp 8472 95
imp 8473 95
all 8474
imp 8475 95
imp 8476 95
all 8477
imp 8478 95
+ 3406 605
= 190 8480
imp 8481 95
all 8482
imp 8483 95
imp 8484 5194
all 8485
all 8486
+ 1681 148
s 8488
* 8489 8
s 8490
= 1238 8491
imp 8492 95
all 8493
imp 8494 95
* 0 8491
+ 8496 1236
= 20 8497
imp 8498 95
all 8499
imp 8500 95
imp 8501 95
imp 8495 8502
imp 8503 95
imp 8504 95
imp 8487 8505
imp 8506 95
imp 8507 95
imp 268 8508
imp 8509 95
imp 8510 95
all 8511
imp 8512 95
imp 8513 95
all 8514
imp 8515 95
imp 8479 8516
all 8517
all 8518
imp 6963 8519
imp 776 5806
all 8521
all 8522
imp 8523 870
imp 8524 95
imp 8525 95
imp 268 8526
imp 8527 95
imp 8528 95
all 8529
imp 8530 95
imp 8531 95
all 8532
imp 8533 95
imp 1232 5806
all 8535
all 8536
imp 8537 1256
imp 8538 95
imp 8539 95
imp 268 8540
imp 8541 95
imp 8542 95
all 8543
imp 8544 95
imp 8545 95
all 8546
imp 8547 95
imp 8534 8548
all 8549
all 8550
imp 8399 8551
all 8552
spec 1273 783 3121
spec 8553 288 8554
spec 8520 8 8555
mp 8465 8556 3121
spec 8441 148 8557
spec 8385 0 8558
mp 3436 8559 3121
mp 8354 3121 8560
* 75 2352
= 8562 0
* 8 133
* 8564 1474
* 2542 8564
= 8566 0
* 612 1474
* 783 8564
= 8569 3015
refl 8568
law 8571
subst 8570 1474 605 3121 8572
* 0 8564
= 8566 8574
refl 8565
law 8576
subst 8575 8564 612 3121 8577
subst 8567 8568 3134 8573 8578
* 8 2547
* 0 8580
= 0 8566
* 0 2547
* 8 8583
* 133 148
* 8 8585
* 20 8586
= 8587 0
* 70 2547
* 8 20
* 8590 0
* 8 76
= 8591 8592
spec 92 0 3121
spec 91 8 8594
spec 8593 2547 8595
* 65 2547
* 75 8585
* 0 8585
= 8598 8599
= 76 1474
spec 72 8 3121
spec 8601 0 8602
refl 8597
law 8604
subst 8600 65 70 8603 8605
= 0 8598
* 169 0
* 133 65
= 8608 8609
all 8610
spec 92 8 3121
spec 8611 0 8612
spec 90 2547 8613
subst 8607 8597 8584 8614 8605
subst 8588 8597 8589 8606 8615
subst 8588 8589 8581 8596 8616
* 133 1474
* 8 8618
* 148 8564
* 20 8620
= 8621 76
= 8620 0
* 8 2352
= 8624 65
* 0 148
= 1521 8626
spec 72 133 3121
spec 8627 20 8628
refl 8208
law 8630
subst 8625 442 2547 8629 8631
* 1156 20
* 8 148
* 8634 0
* 8 1521
= 8635 8636
spec 91 133 8594
spec 8637 20 8638
* 347 20
* 2258 133
= 8641 1156
spec 8627 0 8628
refl 8640
law 8644
subst 8642 347 1156 8643 8645
= 0 8641
* 2258 0
* 148 65
= 8648 8649
* 2226 0
* 288 65
= 8651 8652
all 8653
spec 92 133 3121
spec 8654 0 8655
spec 8650 20 8656
subst 8647 8640 8618 8657 8645
subst 8623 8640 8633 8646 8658
subst 8623 8633 8208 8639 8659
subst 8623 8208 8583 8632 8660
refl 8619
law 8662
subst 8622 8618 8583 8661 8663
* 2542 0
* 20 1521
= 8665 8666
spec 8611 133 8612
spec 8667 1474 8668
subst 8567 8619 8584 8664 8669
subst 8567 8584 8581 8617 8670
subst 8582 8565 8581 8671 8577
* 70 442
* 8590 2352
= 8674 8591
refl 8673
law 8676
subst 8675 442 2547 8629 8677
= 8562 8264
refl 8355
law 8680
subst 8679 65 70 8603 8681
subst 8563 8673 8589 8678 8682
subst 8563 8589 8581 8596 8683
subst 8563 8581 8565 8672 8684
subst 8563 8565 3134 8579 8685
mp 8356 8561 8686
intro 8687
mp 8359 8360 8688
intro 8689
mp 8271 3121 8690
= 3624 148
imp 8692 95
all 8693
imp 8694 95
imp 8695 95
= 3798 288
imp 8697 95
all 8698
imp 8699 95
imp 8700 95
= 3798 2226
imp 8702 95
all 8703
imp 8704 95
imp 8705 95
imp 3803 8706
imp 8701 8707
imp 5169 8708
imp 5226 7802
imp 7722 8710
imp 5781 8711
all 8712
spec 2695 783 3121
spec 8713 133 8714
spec 8709 20 8715
mp 3751 8716 3121
imp 2023 1995
= 8626 783
imp 8719 95
imp 6963 8720
imp 8721 95
imp 8722 95
all 8723
imp 8724 95
imp 2032 8696
imp 3622 8726
imp 8727 95
imp 8725 8728
imp 8729 95
imp 8730 95
imp 8718 8731
imp 8732 95
imp 8733 95
imp 6948 8734
imp 8735 95
imp 3756 1993
imp 3343 1993
imp 4776 3774
all 8739
all 8740
imp 8741 4796
imp 8742 95
imp 8743 95
imp 268 8744
imp 8745 95
imp 8746 95
all 8747
imp 8748 95
imp 8749 95
all 8750
imp 8751 95
imp 8752 3346
imp 8753 95
imp 8754 95
all 8755
imp 8756 95
imp 8757 7052
imp 8758 95
imp 8759 95
imp 8738 8760
imp 8761 95
imp 8762 95
imp 8737 8763
imp 8764 95
imp 8765 7051
imp 5301 3489
imp 8767 95
imp 8768 95
all 8769
imp 8770 95
imp 8771 7121
imp 8772 95
imp 8773 95
imp 6237 8774
imp 8775 95
imp 8776 95
imp 5287 8777
imp 8778 95
imp 8779 7120
all 8780
imp 5913 1511
imp 8782 95
imp 8783 95
all 8784
imp 8785 95
imp 937 5839
imp 5832 8787
imp 8788 95
imp 8786 8789
imp 8790 95
imp 8791 95
imp 1510 8792
imp 8793 95
imp 8794 95
imp 5899 8795
imp 8796 95
imp 8797 8788
all 8798
all 8799
spec 1547 783 3121
spec 8800 612 8801
spec 8781 288 8802
spec 8766 133 8803
mp 8736 8804 3121
mp 3622 8805 8310
mp 2032 8806 3121
mp 8696 8717 8807
imp 1993 1616
= 1156 612
imp 8810 95
imp 7494 8811
imp 8812 95
imp 8813 95
all 8814
imp 8815 95
imp 1994 7506
imp 3622 8817
imp 8818 95
imp 8816 8819
imp 8820 95
imp 8821 95
imp 8809 8822
imp 8823 95
imp 8824 95
imp 7479 8825
imp 8826 95
imp 7575 2026
imp 8828 95
imp 8829 95
all 8830
imp 8831 95
imp 8832 7071
imp 8833 95
imp 8834 95
imp 8718 8835
imp 8836 95
imp 8837 95
imp 7560 8838
imp 8839 95
imp 8840 7070
imp 5301 3346
imp 8842 95
imp 8843 95
all 8844
imp 8845 95
imp 8846 7741
imp 8847 95
imp 8848 95
imp 3516 8849
imp 8850 95
imp 8851 95
imp 5287 8852
imp 8853 95
imp 8854 7740
all 8855
spec 8800 605 8801
spec 8856 148 8857
spec 8841 20 8858
mp 8827 8859 3121
mp 3622 8860 8310
mp 1994 8861 3121
mp 7506 8808 8862
intro 8863
intro 8864
mp 8278 8691 8865
intro 8866
mp 8281 8328 8867
intro 8868
mp 8284 8317 8869
intro 8870
intro 8871
mp 2746 3121 3121
intro 8873
intro 8874
mp 8232 3121 8875
intro 8876
dne 8877
mp 2746 8872 8878
intro 8879
mp 3436 3121 3121
intro 8881
intro 8882
mp 8232 3121 8883
intro 8884
dne 8885
mp 3436 8880 8886
intro 8887
mp 8233 8888 3121
mp 8287 3121 8889
intro 8890
gen 8891
mp 8235 3121 8892
intro 8893
dne 8894
intro 8895
mp 8238 3121 3121
intro 8897
intro 8898
mp 8240 3121 8899
intro 8900
dne 8901
mp 8238 8896 8902
intro 8903
mp 8236 3121 3121
intro 8905
intro 8906
mp 8240 3121 8907
intro 8908
dne 8909
mp 8236 8904 8910
intro 8911
mp 8241 3121 3121
intro 8913
intro 8914
mp 8243 3121 8915
intro 8916
dne 8917
mp 8241 8912 8918
intro 8919
mp 2714 3121 3121
intro 8921
intro 8922
mp 8243 3121 8923
intro 8924
dne 8925
mp 2714 8920 8926
intro 8927
mp 8244 3121 3121
intro 8929
intro 8930
mp 8246 3121 8931
intro 8932
dne 8933
mp 8244 8928 8934
intro 8935
mp 3403 3121 3121
intro 8937
intro 8938
mp 8246 3121 8939
intro 8940
dne 8941
mp 3403 8936 8942
intro 8943
mp 8247 8944 3121
intro 8945
mp 2748 3121 8875
intro 8947
dne 8948
mp 2746 8946 8949
intro 8950
mp 2745 3121 3121
intro 8952
intro 8953
mp 2748 3121 8954
intro 8955
dne 8956
mp 2745 8951 8957
intro 8958
mp 2749 8959 3121
mp 8231 3121 8960
intro 8961
gen 8962
mp 2751 3121 8963
intro 8964
dne 8965
intro 8966
mp 2760 3121 3121
intro 8968
intro 8969
mp 2762 3121 8970
intro 8971
dne 8972
mp 2760 8967 8973
intro 8974
mp 2752 3121 3121
intro 8976
intro 8977
mp 2762 3121 8978
intro 8979
dne 8980
mp 2752 8975 8981
intro 8982
mp 2763 3121 3121
intro 8984
intro 8985
mp 2765 3121 8986
intro 8987
dne 8988
mp 2763 8983 8989
intro 8990
mp 2765 3121 8923
intro 8992
dne 8993
mp 2714 8991 8994
intro 8995
mp 2766 3121 3121
intro 8997
intro 8998
mp 2768 3121 8999
intro 9000
dne 9001
mp 2766 8996 9002
intro 9003
mp 2713 3121 3121
intro 9005
intro 9006
mp 2768 3121 9007
intro 9008
dne 9009
mp 2713 9004 9010
intro 9011
mp 2769 9012 3121
intro 9013
intro 9014
intro 9015
intro 9016
intro 9017
gen 9018
gen 9019
gen 9020
gen 9021
gen 9022
gen 9023
gen 9024
mp 2886 8191 9025
intro 9026
imp 355 1050
imp 1050 355
imp 9029 95
imp 9028 9030
imp 590 2662
all 9032
imp 461 956
imp 377 9034
all 9035
= 65 167
imp 9037 95
all 9038
imp 9039 95
imp 9040 377
imp 377 9040
imp 9042 95
imp 9041 9043
imp 9044 95
imp 9036 9045
all 9046
spec 2687 8 3121
spec 9047 0 9048
spec 2685 20 9049
mp 1944 3121 3121
intro 9051
intro 9052
mp 1946 3121 9053
intro 9054
dne 9055
spec 1943 0 9056
mp 590 9057 3121
mp 957 9058 3121
subst 590 0 133 9059 3121
mp 2284 3121 9060
intro 9061
dne 9062
intro 9063
intro 9064
gen 9065
mp 9033 9050 9066
mp 9028 3121 3121
intro 9068
intro 9069
mp 9031 9067 9070
intro 9071
dne 9072
mp 355 9073 3121
mp 1050 3121 9074
intro 9075
intro 9076
intro 9077
intro 9078
gen 9079
gen 9080
gen 9081
mp 2696 9027 9082
intro 9083
imp 2551 377
imp 377 2551
imp 9086 95
imp 9085 9087
= 65 8585
imp 9089 95
all 9090
imp 9091 95
imp 9092 509
imp 509 9092
imp 9094 95
imp 9093 9095
imp 9096 95
imp 9036 9097
imp 9040 590
imp 590 9040
imp 9100 95
imp 9099 9101
imp 9102 95
imp 2664 9103
all 9104
spec 2675 8 3121
spec 9105 20 9106
spec 9098 0 9107
mp 2679 9108 3121
mp 9085 3121 3121
intro 9110
intro 9111
mp 9088 9109 9112
intro 9113
dne 9114
= 347 1156
spec 72 20 3121
spec 9116 8 9117
subst 1080 75 8590 9118 3121
mp 2551 9115 9119
intro 9120
mp 2680 3121 9121
= 0 442
refl 75
law 9124
subst 9123 75 8590 9118 9125
= 76 169
imp 9127 95
all 9128
imp 9129 95
imp 2592 9130
spec 358 0 3121
spec 357 8 9132
spec 9131 20 9133
mp 377 9134 3121
subst 1080 8590 75 9126 9135
intro 9136
mp 2681 9122 9137
intro 9138
intro 9139
gen 9140
gen 9141
gen 9142
mp 2688 9084 9143
intro 9144
* 20 57
spec 59 20 3121
= 65 169
imp 9148 95
all 9149
imp 9150 95
imp 509 2649
imp 377 9152
all 9153
imp 9154 95
imp 2645 9155
imp 9156 95
imp 9157 95
imp 103 9158
imp 9159 95
= 61 133
imp 9161 95
all 9162
imp 9163 95
imp 590 2649
imp 509 9165
all 9166
imp 9167 95
imp 9164 9168
imp 9169 95
imp 9170 95
imp 2645 9171
imp 9172 95
= 65 2352
imp 9174 95
all 9175
imp 9176 95
* 148 57
= 65 9178
imp 9179 95
all 9180
imp 9181 95
imp 9177 9182
imp 9040 9183
imp 9173 9184
= 61 148
imp 9186 95
all 9187
imp 9188 95
imp 461 2649
imp 590 9190
all 9191
imp 9192 95
imp 9189 9193
imp 9194 95
imp 9195 95
imp 9164 9196
imp 9197 95
= 65 9146
imp 9199 95
all 9200
imp 9201 95
imp 2546 9202
imp 2551 9203
imp 9198 9204
all 9205
imp 1667 590
imp 461 9207
all 9208
imp 9209 95
imp 2523 9210
imp 9211 95
imp 9212 95
imp 2527 9213
imp 9214 95
imp 2541 2551
imp 2546 9216
imp 9215 9217
all 9218
all 9219
spec 2558 0 3121
spec 2557 8 9221
spec 9220 57 9222
spec 9206 20 9223
spec 9185 0 9224
spec 2660 0 3121
spec 2659 8 9226
mp 2664 9227 3121
mp 9160 9225 9228
= 1474 76
spec 9149 20 3121
= 0 169
spec 9116 0 9117
refl 76
law 9234
subst 9232 76 1474 9233 9235
mp 9230 9231 9236
intro 9237
mp 9151 9229 9238
mp 2667 9239 3121
subst 1080 9146 20 9147 9240
intro 9241
mp 2668 3121 9242
= 76 2258
imp 9244 95
all 9245
imp 9246 95
imp 2588 9247
spec 357 20 9132
spec 9248 8 9249
mp 509 9250 3121
intro 9251
mp 2669 9243 9252
intro 9253
intro 9254
gen 9255
gen 9256
gen 9257
mp 2676 9145 9258
intro 9259
spec 103 8 3121
mp 2645 3121 9261
spec 103 0 3121
mp 103 3121 9263
spec 2637 0 3121
spec 2636 57 9265
spec 9032 0 3121
mp 509 9267 3121
mp 377 9268 3121
mp 956 9266 9269
intro 9270
intro 9271
gen 9272
mp 2652 9264 9273
intro 9274
mp 2655 9262 9275
intro 9276
intro 9277
gen 9278
gen 9279
mp 2661 9260 9280
intro 9281
spec 98 8 3121
subst 1050 8 0 3121 9283
intro 9284
gen 9285
gen 9286
mp 2638 9282 9287
intro 9288
imp 2784 2747
imp 9290 95
imp 9291 95
all 9292
imp 9293 95
imp 9294 2761
imp 9295 95
imp 9296 95
imp 2909 9297
imp 9298 95
imp 9299 95
imp 2770 9300
imp 9301 95
imp 2712 1616
imp 3166 2731
all 9304
all 9305
imp 9306 3186
imp 9307 95
imp 9308 95
imp 268 9309
imp 9310 95
imp 9311 95
all 9312
imp 9313 95
imp 9314 95
all 9315
imp 9316 95
imp 9317 2081
imp 9318 95
imp 9319 95
all 9320
imp 9321 95
imp 9322 2917
imp 9323 95
imp 9324 95
imp 3077 9325
imp 9326 95
imp 9327 95
imp 9303 9328
imp 9329 95
imp 9330 4606
imp 9302 9331
imp 3436 8811
imp 9333 95
imp 9334 95
all 9335
imp 9336 95
= 3015 133
imp 9338 95
all 9339
imp 9340 95
imp 9341 95
imp 1994 9342
imp 3448 9343
imp 9344 95
imp 9337 9345
imp 9346 95
imp 9347 95
imp 6906 9348
imp 9349 95
imp 9350 95
imp 3403 9351
imp 9352 95
imp 3530 2054
imp 9354 95
imp 9355 95
all 9356
imp 9357 95
imp 9358 6914
imp 9359 95
imp 9360 95
imp 3250 9361
imp 9362 95
imp 9363 95
imp 3515 9364
imp 9365 95
imp 9366 1891
imp 9353 9367
all 9368
imp 3708 2026
imp 9370 95
imp 9371 95
all 9372
imp 9373 95
imp 9374 6990
imp 9375 95
imp 9376 95
imp 3370 9377
imp 9378 95
imp 9379 95
imp 3694 9380
imp 9381 95
= 148 8
imp 9382 9383
imp 7517 9384
all 9385
all 9386
imp 3343 983
= 1156 816
imp 9389 95
imp 3788 9390
imp 9391 95
imp 9392 95
all 9393
imp 9394 95
= 3798 133
imp 9396 95
all 9397
imp 9398 95
imp 9399 95
imp 3352 9400
imp 3797 9401
imp 9402 95
imp 9395 9403
imp 9404 95
imp 9405 95
imp 9388 9406
imp 9407 95
imp 9408 95
imp 3757 9409
imp 9410 95
imp 3877 3346
imp 9412 95
imp 9413 95
all 9414
imp 9415 95
imp 9416 7052
imp 9417 95
imp 9418 95
imp 3516 9419
imp 9420 95
imp 9421 95
imp 3863 9422
imp 9423 95
imp 9424 1891
imp 9411 9425
all 9426
all 9427
all 9428
imp 5208 1855
imp 9430 95
imp 9431 95
all 9432
imp 9433 95
= 5221 133
imp 9435 95
all 9436
imp 9437 95
imp 9438 95
imp 1636 9439
imp 5219 9440
imp 9441 95
imp 9434 9442
imp 9443 95
imp 9444 95
imp 1839 9445
imp 9446 95
imp 9447 95
imp 5175 9448
imp 9449 95
imp 7148 1891
imp 9450 9451
all 9452
all 9453
all 9454
all 9455
spec 1898 288 3121
spec 9456 148 9457
spec 9429 8 9458
spec 9387 0 9459
spec 9369 133 9460
spec 9332 20 9461
mp 1890 9462 3121
mp 1876 9463 3121
mp 4565 3121 9464
intro 9465
gen 9466
mp 2627 3121 9467
intro 9468
dne 9469
intro 9470
gen 9471
intro 9472
gen 9473
gen 9474
gen 9475
gen 9476
mp 2635 9289 9477
intro 9478
= 2482 2809
imp 9480 95
imp 2320 9481
imp 9482 95
imp 9483 95
all 9484
imp 9485 95
imp 586 9486
imp 9487 95
imp 2481 9488
imp 9489 95
imp 9490 95
all 9491
= 2137 2850
imp 9493 95
imp 516 9494
imp 9495 95
imp 9496 95
all 9497
imp 9498 95
imp 334 9499
imp 9500 95
imp 2338 9501
imp 9502 95
imp 9503 95
all 9504
imp 9505 95
spec 2346 442 3121
spec 9506 8 9507
= 75 2352
= 442 0
= 347 2809
imp 9511 95
all 9512
imp 9513 95
= 1521 2850
imp 9515 95
all 9516
imp 9517 95
= 2362 2850
imp 9519 95
imp 2361 9520
imp 9521 95
imp 9522 95
all 9523
imp 9524 95
imp 453 9525
imp 9526 95
imp 4477 9527
imp 9528 95
imp 9529 9511
imp 9518 9530
imp 1616 212
= 325 288
imp 9533 95
all 9534
imp 9535 95
= 10 605
imp 9537 95
all 9538
imp 9539 95
+ 2226 0
= 9541 20
imp 9542 95
imp 9540 9543
imp 9544 95
imp 9545 95
all 9546
imp 9547 95
imp 9536 9548
imp 9549 95
imp 9532 9550
imp 9551 95
imp 9552 1522
imp 1485 9553
all 9554
spec 2514 20 3121
spec 9555 2352 9556
spec 9531 0 9557
= 1521 605
imp 9559 95
all 9560
imp 9561 95
* 605 8
= 1521 9563
imp 9564 95
all 9565
imp 9566 95
imp 9562 9567
= 1379 75
imp 9569 95
all 9570
imp 9571 95
imp 1485 9572
all 9573
spec 358 20 3121
spec 9574 148 9575
spec 9568 133 9576
mp 2523 3121 3121
intro 9578
intro 9579
mp 2535 3121 9580
intro 9581
dne 9582
mp 2523 9577 9583
mp 9514 9558 9584
mp 9490 9585 3121
= 442 347
imp 1383 1080
imp 1725 9588
all 9589
imp 9590 95
imp 1525 9591
imp 9592 95
imp 9593 95
imp 1383 9594
imp 9595 95
imp 1383 1050
imp 1725 9597
all 9598
imp 9599 95
imp 2456 9600
imp 9601 95
imp 9602 95
imp 1485 9603
imp 9604 95
= 1379 133
imp 9606 95
all 9607
imp 9608 95
imp 1725 1525
imp 2793 9610
all 9611
imp 9612 95
imp 9609 9613
imp 9614 95
imp 9615 95
imp 1864 9616
imp 9617 95
imp 1725 1080
imp 2793 9619
all 9620
imp 9621 95
imp 1383 9622
imp 9623 95
imp 9624 95
imp 1725 9625
imp 9626 95
imp 9627 2367
imp 9618 9628
= 1721 20
imp 9630 95
all 9631
imp 9632 95
imp 2793 1050
imp 3019 9634
all 9635
imp 9636 95
imp 9633 9637
imp 9638 95
imp 9639 95
imp 2757 9640
imp 9641 95
imp 2793 1080
imp 3019 9643
all 9644
imp 9645 95
imp 1725 9646
imp 9647 95
imp 9648 95
imp 2793 9649
imp 9650 95
imp 9651 125
imp 9642 9652
all 9653
imp 3628 2457
all 9655
imp 9656 95
imp 351 9657
imp 9658 95
imp 9659 95
imp 3976 9660
imp 9661 95
imp 3628 2466
all 9663
imp 9664 95
imp 1050 9665
imp 9666 95
imp 9667 95
imp 3019 9668
imp 9669 95
imp 9670 125
imp 9662 9671
all 9672
all 9673
spec 2479 148 3121
spec 9674 133 9675
spec 9654 8 9676
spec 9629 0 9677
mp 9605 9678 3121
= 1521 288
imp 9680 95
all 9681
imp 9682 95
imp 1667 461
imp 2012 9684
all 9685
imp 9686 95
imp 9683 9687
imp 9688 95
imp 9689 95
imp 9562 9690
imp 9691 95
imp 9529 9627
imp 9692 9693
= 76 612
imp 9695 95
all 9696
imp 9697 95
= 76 605
imp 9699 95
all 9700
imp 9701 95
imp 2012 509
imp 2008 9703
all 9704
imp 9705 95
imp 9702 9706
imp 9707 95
imp 9708 95
imp 9698 9709
imp 9710 95
= 2137 3134
imp 9712 95
imp 516 9713
imp 9714 95
imp 9715 95
all 9716
imp 9717 95
imp 334 9718
imp 9719 95
imp 2338 9720
imp 9721 95
imp 9722 9651
imp 9711 9723
all 9724
imp 3563 2593
all 9726
imp 9727 95
imp 2592 9728
imp 9729 95
imp 9730 95
imp 6711 9731
imp 9732 95
* 783 133
= 2137 9734
imp 9735 95
imp 516 9736
imp 9737 95
imp 9738 95
all 9739
imp 9740 95
imp 334 9741
imp 9742 95
imp 2338 9743
imp 9744 95
imp 9745 9670
imp 9733 9746
all 9747
all 9748
spec 2617 148 3121
spec 9749 133 9750
spec 9725 20 9751
spec 9694 0 9752
mp 2536 9753 3121
mp 9490 9754 3121
mp 9596 9679 9755
subst 9587 8 0 9756 9125
subst 9510 76 2352 9586 9757
mp 9509 3121 9758
intro 9759
gen 9760
mp 9492 9508 9761
intro 9762
dne 9763
intro 9764
intro 9765
gen 9766
gen 9767
gen 9768
gen 9769
mp 2625 9479 9770
intro 9771
mp 2598 3121 3121
intro 9773
intro 9774
mp 2600 3121 9775
intro 9776
dne 9777
mp 2592 3121 3121
intro 9779
intro 9780
mp 2597 9778 9781
intro 9782
dne 9783
spec 1483 0 3121
= 133 214
imp 9786 95
all 9787
spec 219 20 3121
mp 937 9789 3121
= 2226 20
* 2226 214
= 9792 241
* 605 20
* 9794 214
* 133 214
= 9795 9796
= 9794 133
imp 9797 9798
* 612 133
* 9800 214
= 9801 242
= 9800 8
imp 9802 9803
all 9804
spec 250 2226 3121
spec 9805 20 9806
spec 9799 0 9807
* 9794 0
= 9809 347
* 9794 148
= 9811 0
* 288 169
* 605 167
= 9814 0
= 0 2352
+ 2352 0
= 9817 2850
imp 9818 95
imp 2361 9819
imp 9820 95
imp 9821 95
all 9822
imp 9823 95
imp 453 9824
imp 9825 95
imp 1446 9826
imp 9827 95
= 1379 3134
imp 9829 95
all 9830
imp 9831 95
= 9541 3134
imp 9833 95
imp 9540 9834
imp 9835 95
imp 9836 95
all 9837
imp 9838 95
imp 9536 9839
imp 9840 95
imp 9532 9841
imp 9842 95
imp 9843 9515
imp 9832 9844
imp 1995 212
+ 9563 0
= 9847 20
imp 9848 95
imp 3085 9849
imp 9850 95
imp 9851 95
all 9852
imp 9853 95
imp 3081 9854
imp 9855 95
imp 9846 9856
imp 9857 95
imp 9858 1380
imp 9633 9859
all 9860
spec 2514 133 3121
spec 9861 2809 9862
spec 9845 20 9863
= 1379 3958
imp 9865 95
all 9866
imp 9867 95
imp 2000 9868
= 1721 75
imp 9870 95
all 9871
imp 9872 95
imp 9633 9873
all 9874
spec 358 133 3121
spec 9875 288 9876
spec 9869 148 9877
mp 9562 3121 3121
intro 9879
intro 9880
mp 9691 3121 9881
intro 9882
dne 9883
mp 9562 9878 9884
mp 9518 9864 9885
mp 9828 9886 3121
refl 442
law 9888
subst 9816 442 2809 9887 9889
subst 4146 442 2547 8629 9890
= 9814 1721
refl 9813
law 9893
subst 9892 169 148 3121 9894
subst 9815 2809 2547 9891 9895
* 8 890
= 0 9814
* 288 8564
* 605 2542
= 9900 0
* 8 1236
* 605 148
* 20 9903
= 9904 76
* 0 605
= 1721 9906
spec 72 288 3121
spec 9907 133 9908
refl 9902
law 9910
subst 9905 1236 890 9909 9911
* 289 133
* 20 605
* 9914 0
* 20 1721
= 9915 9916
spec 8611 288 8612
spec 9917 133 9918
* 2226 133
= 9811 8626
spec 9907 8 9908
refl 9920
law 9923
subst 9921 2226 289 9922 9924
= 0 9811
* 605 76
= 9809 9927
* 3958 0
* 612 65
= 9929 9930
all 9931
spec 92 288 3121
spec 9932 8 9933
spec 9928 133 9934
subst 9926 9920 9899 9935 9924
subst 9901 9920 9913 9925 9936
subst 9901 9913 9902 9919 9937
subst 9901 9902 9897 9912 9938
spec 8627 8 8628
subst 9892 169 8564 9940 9894
subst 9815 9899 9897 9939 9941
subst 9898 9813 9897 9942 9894
* 9914 148
= 9944 0
subst 9945 9902 9897 9912 9919
subst 9812 9913 9897 9946 9925
subst 9812 9897 9813 9943 9947
subst 9812 9813 2547 9896 9948
subst 9810 133 214 3121 9949
mp 9793 9808 9950
mp 9791 3121 9951
intro 9952
gen 9953
mp 9788 9790 9954
intro 9955
dne 9956
mp 1522 9785 9957
intro 9958
mp 1485 3121 9959
intro 9960
gen 9961
mp 2591 9784 9962
intro 9963
dne 9964
mp 1525 3121 9965
mp 2588 3121 3121
intro 9967
intro 9968
mp 2600 3121 9969
intro 9970
dne 9971
spec 2454 0 3121
= 2258 20
* 2258 214
= 9975 241
* 288 20
* 9977 214
= 9978 9796
= 9977 133
imp 9979 9980
* 8408 214
= 9982 242
= 8408 8
imp 9983 9984
all 9985
spec 250 2258 3121
spec 9986 20 9987
spec 9981 0 9988
* 9977 0
= 9990 347
* 9977 148
= 9992 0
* 169 148
* 167 288
= 9995 0
= 9995 6686
refl 9994
law 9998
subst 9997 169 288 3121 9999
subst 9996 2809 2547 9891 10000
= 0 9995
* 8564 148
spec 8667 148 8668
subst 9997 169 8564 9940 9999
subst 9996 10003 8586 10004 10005
subst 10002 9994 8586 10006 9999
* 8634 133
* 2537 148
= 10009 0
* 20 2809
= 10011 76
= 1379 6686
spec 72 148 3121
spec 10013 133 10014
refl 8624
law 10016
subst 10012 2352 8585 10015 10017
* 2537 0
* 20 1379
= 10019 10020
spec 8611 148 8612
spec 10021 133 10022
subst 10010 8624 8586 10018 10023
= 9992 8626
spec 10013 8 10014
refl 8641
law 10027
subst 10025 2258 8634 10026 10028
subst 9993 10008 8586 10024 10029
subst 9993 8586 9994 10007 10030
subst 9993 9994 2547 10001 10031
subst 9991 133 214 3121 10032
mp 9976 9989 10033
mp 9974 3121 10034
intro 10035
gen 10036
mp 9788 9790 10037
intro 10038
dne 10039
mp 1047 9973 10040
intro 10041
mp 2456 3121 10042
intro 10043
gen 10044
mp 2587 9972 10045
intro 10046
dne 10047
mp 1050 3121 10048
= 1379 8634
imp 10050 95
all 10051
= 1379 289
imp 10053 95
all 10054
imp 10055 95
= 1379 1086
imp 10057 95
all 10058
imp 10059 95
= 65 6480
imp 10061 95
all 10062
imp 10063 95
= 65 9914
imp 10065 95
all 10066
imp 10067 95
imp 10068 2541
imp 10064 10069
imp 2021 10070
= 1721 783
imp 10072 95
all 10073
imp 10074 95
imp 2008 2012
imp 3563 10076
all 10077
imp 10078 95
imp 3076 10079
imp 10080 95
imp 10081 95
imp 10075 10082
imp 10083 95
* 20 783
= 65 10085
imp 10086 95
all 10087
imp 10088 95
imp 10064 10068
imp 10089 10090
imp 10084 10091
all 10092
= 347 783
imp 10094 95
all 10095
imp 10096 95
imp 3563 590
imp 3744 10098
all 10099
imp 10100 95
imp 10097 10101
imp 10102 95
imp 10103 95
imp 4839 10104
imp 10105 95
* 20 816
= 65 10107
imp 10108 95
all 10109
imp 10110 95
imp 10089 2551
imp 10111 10112
imp 10106 10113
all 10114
all 10115
imp 4843 2528
all 10117
imp 10118 95
imp 2527 10119
imp 10120 95
imp 10121 95
imp 4835 10122
imp 10123 95
* 20 1345
= 65 10125
imp 10126 95
all 10127
imp 10128 95
imp 10129 2552
imp 10124 10130
all 10131
all 10132
all 10133
spec 2558 288 3121
spec 10134 148 10135
spec 10116 133 10136
spec 10093 0 10137
spec 10071 148 10138
mp 9692 10139 3121
spec 9907 0 9908
= 0 9563
refl 1379
law 10143
subst 10142 1379 8 3121 10144
subst 2367 1379 6686 10141 10145
subst 1725 8 6686 10146 3121
mp 10060 10140 10147
spec 10054 0 3121
spec 10013 0 10014
mp 8627 10149 10150
intro 10151
mp 10056 10148 10152
spec 2282 0 3121
= 288 214
imp 10155 95
all 10156
spec 219 148 3121
mp 1636 10158 3121
= 2258 133
= 9975 9796
* 148 214
= 9978 10162
= 9977 148
imp 10163 10164
spec 9986 133 9987
spec 10165 0 10166
= 9990 1521
* 9977 605
= 10169 0
* 2809 8
* 2850 20
= 10172 0
* 3134 8
* 3198 20
= 10175 0
* 612 9563
* 612 20
* 783 10178
= 10179 0
* 612 2537
* 133 605
* 783 10182
= 10183 0
* 10178 288
* 9734 605
= 10186 9906
refl 10185
law 10188
subst 10187 10178 133 3121 10189
* 288 612
* 20 10191
= 0 10186
= 10186 0
* 6480 288
* 6161 605
= 10196 0
* 612 288
* 20 10198
* 783 605
* 133 10200
= 10201 347
* 0 783
= 3015 10203
spec 72 612 3121
spec 10204 288 10205
refl 10199
law 10207
subst 10202 10198 10191 10206 10208
* 6161 0
* 133 3015
= 10210 10211
all 8650
spec 92 20 3121
spec 10213 612 10214
spec 10212 288 10215
subst 10197 10199 10192 10209 10216
spec 10204 20 10205
subst 10187 10178 6480 10218 10189
subst 10194 10195 10192 10217 10219
subst 10193 10185 10192 10220 10189
* 9734 0
* 783 347
= 10222 10223
* 6645 0
* 816 65
= 10225 10226
all 10227
spec 92 612 3121
spec 10228 20 10229
spec 10224 288 10230
subst 10193 10185 10181 10231 10189
subst 10184 10185 10195 10219 10232
subst 10184 10195 10199 10216 10233
subst 10184 10199 10192 10209 10234
subst 10184 10192 10185 10221 10235
subst 10184 10185 890 10190 10236
= 10179 3015
refl 10177
law 10239
subst 10238 9563 2537 3121 10240
subst 10180 10181 890 10237 10241
* 605 612
* 8 10243
= 0 10179
* 612 1086
* 783 6480
= 10247 0
* 8 3134
* 20 3198
= 10250 76
spec 10204 605 10205
refl 10249
law 10253
subst 10251 3134 10243 10252 10254
* 851 605
* 10085 0
* 20 3015
= 10257 10258
spec 8611 612 8612
spec 10259 605 10260
* 3958 605
* 783 20
* 10263 612
* 0 612
= 10264 10265
spec 10204 8 10205
refl 10262
law 10268
subst 10266 3958 851 10267 10269
= 0 10264
* 10263 0
* 783 76
= 10272 10273
spec 10228 8 10229
spec 10274 605 10275
subst 10271 10262 10246 10276 10269
subst 10248 10262 10256 10270 10277
subst 10248 10256 10249 10261 10278
subst 10248 10249 10244 10255 10279
= 2753 10265
spec 72 605 3121
spec 10281 8 10282
subst 10238 9563 1086 10283 10240
subst 10180 10246 10244 10280 10284
subst 10245 10177 10244 10285 10240
* 10243 8
* 612 783
* 10288 20
= 10289 0
* 605 851
* 612 10085
= 10292 0
* 1086 612
* 6480 0
* 20 2753
= 10295 10296
spec 8611 605 8612
spec 10297 612 10298
* 9563 612
* 10178 783
= 10301 10203
refl 10300
law 10303
subst 10302 9563 1086 10283 10304
= 0 10301
* 10178 0
* 612 76
= 10307 10308
* 3986 0
* 783 65
= 10310 10311
all 10312
spec 92 605 3121
spec 10313 8 10314
spec 10309 612 10315
subst 10306 10300 10291 10316 10304
subst 10293 10300 10294 10305 10317
subst 10293 10294 10244 10299 10318
* 605 3958
* 612 10263
= 10321 2753
refl 10320
law 10323
subst 10322 3958 851 10267 10324
* 10288 0
* 612 3015
= 10326 10327
spec 10313 612 10314
spec 10328 8 10329
subst 10290 10320 10291 10325 10330
subst 10290 10291 10244 10319 10331
= 10175 1474
refl 10174
law 10334
subst 10333 3134 10243 10252 10335
subst 10176 10287 10244 10332 10336
subst 10176 10244 10177 10286 10337
subst 10176 10177 890 10242 10338
= 10172 1474
= 3086 3198
imp 10341 95
imp 3085 10342
imp 10343 95
imp 10344 95
all 10345
imp 10346 95
imp 3081 10347
imp 10348 95
imp 3077 10349
imp 10350 95
= 1721 3198
imp 10352 95
all 10353
imp 10354 95
= 2753 3315
imp 10356 95
all 10357
imp 10358 95
= 3959 3315
imp 10360 95
imp 3957 10361
imp 10362 95
imp 10363 95
all 10364
imp 10365 95
imp 3953 10366
imp 10367 95
imp 3949 10368
imp 10369 95
imp 10370 10352
imp 10359 10371
spec 4001 3134 4002
spec 10372 148 10373
= 2753 816
imp 10375 95
all 10376
imp 10377 95
= 2753 6645
imp 10379 95
all 10380
imp 10381 95
imp 10378 10382
imp 3976 7322
all 10384
spec 358 288 3121
spec 10385 612 10386
spec 10383 605 10387
mp 10075 3121 3121
intro 10389
intro 10390
mp 10083 3121 10391
intro 10392
dne 10393
mp 10075 10388 10394
mp 10355 10374 10395
mp 10351 10396 3121
refl 10171
law 10398
subst 10340 2809 3134 10397 10399
subst 10173 10174 890 10339 10400
* 148 288
* 8 10402
= 0 10172
* 10402 8
* 288 605
* 10406 20
= 10407 0
* 148 289
* 288 9914
= 10410 0
* 8634 288
spec 10021 288 10022
* 2258 288
= 10169 9906
refl 10414
law 10416
subst 10415 2258 8634 10026 10417
= 0 10169
* 288 76
= 9990 10420
* 9563 0
* 605 65
= 10422 10423
all 10424
spec 92 148 3121
spec 10425 8 10426
spec 10421 288 10427
subst 10419 10414 10409 10428 10417
subst 10411 10414 10412 10418 10429
subst 10411 10412 10403 10413 10430
* 148 2226
* 288 9794
= 10433 1379
refl 10432
law 10435
subst 10434 2226 289 9922 10436
* 10406 0
* 288 1721
= 10438 10439
spec 10425 288 10426
spec 10440 8 10441
subst 10408 10432 10409 10437 10442
subst 10408 10409 10403 10431 10443
spec 9907 148 9908
subst 10340 2809 10402 10445 10399
subst 10173 10405 10403 10444 10446
subst 10404 10171 10403 10447 10399
subst 10170 10412 10403 10413 10418
subst 10170 10403 10171 10448 10449
subst 10170 10171 890 10401 10450
subst 10168 288 214 3121 10451
mp 10161 10167 10452
mp 10160 3121 10453
intro 10454
gen 10455
mp 10157 10159 10456
intro 10457
dne 10458
mp 348 10154 10459
intro 10460
mp 2284 3121 10461
intro 10462
gen 10463
mp 10052 10153 10464
intro 10465
dne 10466
mp 351 3121 10467
intro 10468
gen 10469
mp 1382 3121 10470
intro 10471
dne 10472
intro 10473
intro 10474
gen 10475
mp 2468 10049 10476
intro 10477
mp 2471 9966 10478
intro 10479
mp 2474 3121 10480
intro 10481
= 2570 2352
imp 10483 95
imp 2568 10484
imp 10485 95
imp 10486 95
all 10487
imp 10488 95
imp 2564 10489
imp 10490 95
imp 2560 10491
imp 10492 95
= 2570 2809
imp 10494 95
imp 2568 10495
imp 10496 95
imp 10497 95
all 10498
imp 10499 95
imp 2564 10500
imp 10501 95
imp 2560 10502
imp 10503 95
imp 10504 212
spec 2583 442 3121
spec 10505 0 10506
imp 212 981
+ 8590 0
= 10509 2809
imp 10510 95
imp 472 10511
imp 10512 95
imp 10513 95
all 10514
imp 10515 95
imp 338 10516
imp 10517 95
imp 10508 10518
imp 10519 95
subst 10520 8 1 3121 3121
mp 10493 10507 10521
subst 958 0 1 10522 6586
= 347 1
imp 10524 95
all 10525
imp 10526 95
imp 1525 933
imp 1383 10528
all 10529
imp 10530 95
imp 10527 10531
imp 10532 95
= 1521 1
imp 10534 95
all 10535
imp 10536 95
spec 108 133 3121
mp 10537 3121 10538
spec 108 20 3121
mp 10527 3121 10540
imp 9562 9610
imp 1080 1383
imp 1485 10543
all 10544
spec 1084 20 3121
spec 10545 148 10546
spec 10542 0 10547
mp 2523 10548 9583
mp 1383 10549 3121
subst 377 20 1 3121 10550
intro 10551
intro 10552
gen 10553
mp 10530 10541 10554
intro 10555
mp 10533 10539 10556
intro 10557
subst 9596 1 0 10523 10558
mp 2474 3121 10559
intro 10560
mp 1663 10482 10561
intro 10562
dne 10563
intro 10564
intro 10565
gen 10566
gen 10567
gen 10568
gen 10569
mp 2618 9772 10570
intro 10571
mp 2560 3121 3121
intro 10573
intro 10574
mp 2580 3121 10575
intro 10576
dne 10577
mp 1808 10578 4500
intro 10579
gen 10580
gen 10581
mp 2584 10572 10582
intro 10583
= 65 10182
imp 10585 95
all 10586
imp 10587 95
= 65 890
imp 10589 95
all 10590
imp 10591 95
* 148 612
= 65 10593
imp 10594 95
all 10595
imp 10596 95
* 148 605
= 65 10598
imp 10599 95
all 10600
imp 10601 95
imp 10602 377
imp 10597 10603
all 10604
imp 10605 95
imp 10592 10606
imp 10607 95
imp 10608 95
imp 10588 10609
imp 10610 95
imp 10611 95
all 10612
* 288 783
= 65 10614
imp 10615 95
all 10616
imp 10617 95
imp 10618 938
all 10619
imp 10620 95
imp 377 10621
imp 10622 95
imp 10623 95
imp 10597 10624
imp 10625 95
imp 10626 95
all 10627
imp 10628 95
spec 2443 8634 3121
spec 10629 8564 10630
= 76 8585
imp 10632 95
all 10633
imp 10634 95
= 347 890
imp 10636 95
all 10637
imp 10638 95
= 347 10182
imp 10640 95
all 10641
imp 10642 95
mp 10608 3121 3121
intro 10644
intro 10645
mp 10610 3121 10646
intro 10647
dne 10648
mp 10605 3121 3121
intro 10650
intro 10651
mp 10607 10649 10652
intro 10653
dne 10654
spec 10604 20 10655
= 2537 2537
spec 10641 288 3121
refl 2537
law 10659
mp 10657 10658 10660
intro 10661
mp 10643 10656 10662
= 2542 2542
spec 10637 148 3121
refl 2542
law 10666
mp 10664 10665 10667
intro 10668
mp 10639 10663 10669
= 347 10402
imp 10671 95
all 10672
imp 10673 95
= 76 10402
imp 10675 95
all 10676
imp 10677 95
imp 1050 1525
imp 2284 10679
spec 10545 8 10546
spec 10680 8585 10681
= 347 10598
imp 10683 95
all 10684
imp 10685 95
= 347 10593
imp 10687 95
all 10688
imp 10689 95
= 65 10191
imp 10691 95
all 10692
imp 10693 95
imp 10694 509
imp 10618 10695
= 76 10598
imp 10697 95
all 10698
imp 10699 95
all 10696
imp 10701 95
imp 10700 10702
= 76 10593
imp 10704 95
all 10705
imp 10706 95
imp 10703 95
imp 10708 95
imp 10707 10709
mp 10708 3121 3121
intro 10711
intro 10712
mp 10710 3121 10713
intro 10714
dne 10715
mp 10701 3121 3121
intro 10717
intro 10718
mp 10703 10716 10719
intro 10720
dne 10721
spec 10696 20 10722
mp 10690 10723 3121
mp 10686 10724 3121
mp 351 10682 10725
= 65 10406
imp 10727 95
all 10728
imp 10729 95
= 9990 2226
imp 10731 95
all 10732
imp 10733 95
imp 1080 10734
= 9809 9563
imp 10736 95
all 10737
imp 10738 95
imp 1080 10739
all 10740
spec 2518 133 3121
spec 10741 0 10742
spec 10735 148 10743
mp 2018 3121 3121
intro 10745
intro 10746
mp 2020 3121 10747
intro 10748
dne 10749
mp 2015 3121 3121
intro 10751
intro 10752
mp 2017 10750 10753
intro 10754
dne 10755
spec 2014 0 10756
= 8648 10593
imp 10758 95
all 10759
imp 10760 95
imp 10734 1080
imp 1636 10762
imp 10739 1080
imp 1996 10764
all 10765
spec 1339 133 3121
spec 10766 0 10767
spec 10763 605 10768
mp 1046 10769 3121
= 0 2258
refl 347
law 10772
subst 10771 347 8 3121 10773
mp 10707 3121 3121
intro 10775
intro 10776
mp 10710 3121 10777
intro 10778
dne 10779
subst 10618 8 347 10774 10780
mp 10761 10770 10781
mp 2012 10757 10782
= 8648 10598
imp 10784 95
all 10785
imp 10786 95
spec 10763 288 10768
mp 1046 10788 3121
mp 10700 3121 3121
intro 10790
intro 10791
mp 10703 10716 10792
intro 10793
dne 10794
subst 10694 8 347 10774 10795
mp 10787 10789 10796
mp 1667 10783 10797
mp 461 10744 10798
subst 10730 347 8 3121 10799
mp 10678 10726 10800
mp 10674 3121 10801
intro 10802
gen 10803
mp 1049 10670 10804
intro 10805
dne 10806
mp 10635 3121 10807
intro 10808
gen 10809
mp 10613 10631 10810
intro 10811
dne 10812
mp 2551 3121 10813
intro 10814
= 0 2547
= 1156 1
subst 970 8 1 3121 6862
spec 55 20 3121
subst 10817 1 8 10818 10819
refl 8590
law 10821
subst 10816 8590 1 10820 10822
spec 108 0 3121
subst 1080 1 8590 10823 10824
mp 2551 3121 10825
intro 10826
mp 1663 10815 10827
intro 10828
dne 10829
intro 10830
intro 10831
intro 10832
gen 10833
gen 10834
gen 10835
gen 10836
gen 10837
mp 2559 10584 10838
intro 10839
* 2352 0
= 10841 167
imp 10842 95
all 10843
imp 10844 95
spec 10843 0 3121
* 2352 8
= 10847 0
* 133 76
* 148 169
= 10850 1521
refl 10849
law 10852
subst 10851 76 8 3121 10853
= 0 10850
= 10850 0
subst 10851 76 1474 9233 10853
subst 10856 8618 8583 8661 10857
subst 10855 10849 8583 10858 10853
* 2547 0
* 8585 8
= 10861 0
* 20 1156
* 133 8634
= 10864 0
* 1474 133
* 8564 0
* 8 347
= 10867 10868
spec 91 20 8594
spec 10869 133 10870
* 76 133
= 9994 8626
refl 10872
law 10874
subst 10873 76 1474 9233 10875
= 0 9994
spec 10213 0 10214
spec 8610 133 10878
subst 10877 10872 10863 10879 10875
subst 10865 10872 10866 10876 10880
subst 10865 10866 8583 10871 10881
* 20 347
* 133 2258
= 10884 347
refl 10883
law 10886
subst 10885 347 1156 8643 10887
* 8585 0
* 133 1521
= 10889 10890
spec 10213 133 10214
spec 10891 0 10892
subst 10862 10883 10863 10888 10893
subst 10862 10863 8583 10882 10894
= 10847 70
refl 1331
law 10897
subst 10896 442 2547 8629 10898
subst 10848 10860 8583 10895 10899
subst 10848 8583 10849 10859 10900
subst 10848 10849 169 10854 10901
mp 1332 10846 10902
intro 10903
mp 10845 3121 10904
intro 10905
gen 10906
mp 1079 3121 10907
intro 10908
dne 10909
intro 10910
gen 10911
gen 10912
gen 10913
mp 2519 10840 10914
intro 10915
= 169 20
= 167 0
= 167 1521
= 2362 133
imp 10920 95
imp 2361 10921
imp 10922 95
imp 10923 95
all 10924
imp 10925 95
imp 453 10926
imp 10927 95
imp 4477 10928
imp 10929 95
= 168 133
imp 10931 95
imp 2361 10932
imp 10933 95
imp 10934 95
all 10935
imp 10936 95
imp 453 10937
imp 10938 95
imp 984 10939
imp 10940 95
+ 1236 0
= 10942 148
imp 10943 95
imp 9540 10944
imp 10945 95
imp 10946 95
all 10947
imp 10948 95
imp 9536 10949
imp 10950 95
imp 1617 10951
imp 10952 95
= 9541 148
imp 10954 95
imp 9540 10955
imp 10956 95
imp 10957 95
all 10958
imp 10959 95
imp 9536 10960
imp 10961 95
imp 9532 10962
imp 10963 95
imp 10964 2367
imp 10953 10965
+ 9794 0
= 10967 288
imp 10968 95
imp 3085 10969
imp 10970 95
imp 10971 95
all 10972
imp 10973 95
imp 3081 10974
imp 10975 95
imp 2079 10976
imp 10977 95
= 9847 288
imp 10979 95
imp 3085 10980
imp 10981 95
imp 10982 95
all 10983
imp 10984 95
imp 3081 10985
imp 10986 95
imp 9846 10987
imp 10988 95
imp 10989 125
imp 10978 10990
all 10991
= 2321 605
imp 10993 95
imp 2320 10994
imp 10995 95
imp 10996 95
all 10997
imp 10998 95
imp 586 10999
imp 11000 95
imp 1510 11001
imp 11002 95
= 2482 605
imp 11004 95
imp 2320 11005
imp 11006 95
imp 11007 95
all 11008
imp 11009 95
imp 586 11010
imp 11011 95
imp 2481 11012
imp 11013 95
imp 11014 125
imp 11003 11015
all 11016
all 11017
spec 2498 20 3121
spec 11018 133 11019
spec 10992 8 11020
spec 10966 0 11021
mp 10941 11022 3121
+ 347 1
= 11024 20
imp 11025 95
imp 453 11026
imp 11027 95
+ 9977 0
= 11029 148
imp 11030 95
imp 9540 11031
imp 11032 95
imp 11033 95
all 11034
imp 11035 95
imp 9536 11036
imp 11037 95
imp 1877 11038
imp 11039 95
imp 10923 11040
imp 10957 10978
all 11042
= 2137 288
imp 11044 95
imp 516 11045
imp 11046 95
imp 11047 11003
all 11048
all 11049
spec 2336 20 3121
spec 11050 133 11051
spec 11043 0 11052
spec 11041 1 11053
= 1 133
imp 11055 95
= 5 148
imp 11057 95
all 11058
imp 11059 95
spec 6661 133 6662
spec 118 133 3121
mp 11060 11061 11062
subst 212 1 133 3121 4500
mp 983 3121 11064
intro 11065
mp 11056 11063 11066
mp 453 3121 11067
+ 2258 1
= 11069 0
subst 10771 347 1156 8643 10773
+ 1156 1
add0 1156
law 11073
= 11069 2
refl 11024
law 11076
subst 11075 347 1156 8643 11077
subst 11070 11072 1156 11074 11078
subst 11070 1156 347 11071 11079
subst 11070 347 20 3121 11080
mp 11025 11068 11081
intro 11082
mp 11028 11054 11083
mp 10930 11023 11084
refl 169
law 11086
subst 10919 8 0 11085 11087
subst 10918 347 20 3121 11088
mp 10917 3121 11089
intro 11090
* 1 20
= 11092 0
= 2569 0
= 2569 70
refl 133
law 11096
subst 1941 133 1 3121 11097
refl 54
law 11099
subst 11095 1 133 11098 11100
subst 11094 347 20 3121 11101
= 0 2569
spec 55 0 3121
subst 11103 54 1 11104 11100
spec 55 8 3121
subst 11093 1 54 11105 11106
subst 11093 54 20 11102 11107
= 167 1474
subst 11109 133 1 3121 11087
subst 10918 2569 20 11108 11110
mp 10917 3121 11111
intro 11112
mp 1046 11091 11113
intro 11114
dne 11115
mp 10917 3121 11116
intro 11117
gen 11118
mp 350 3121 11119
intro 11120
dne 11121
intro 11122
intro 11123
gen 11124
gen 11125
gen 11126
mp 2515 10916 11127
intro 11128
mp 2329 3121 3121
intro 11130
intro 11131
mp 2331 3121 11132
intro 11133
dne 11134
= 1 20
imp 11136 95
= 5 133
imp 11138 95
all 11139
imp 11140 95
spec 6661 20 6662
spec 118 20 3121
mp 11141 11142 11143
subst 212 1 20 3121 4500
mp 936 3121 11145
intro 11146
mp 11137 11144 11147
mp 586 11135 11148
= 168 288
imp 11150 95
imp 2361 11151
imp 11152 95
imp 11153 95
all 11154
imp 11155 95
imp 453 11156
imp 11157 95
imp 984 11158
mp 11157 3121 3121
intro 11160
intro 11161
mp 11159 3121 11162
intro 11163
dne 11164
mp 453 11165 11067
= 133 20
imp 11167 208
+ 2352 8
= 11169 288
imp 11170 95
imp 604 11171
imp 11172 95
= 758 605
imp 11174 95
all 11175
imp 11176 95
+ 2809 20
= 11178 605
imp 11179 95
imp 11177 11180
imp 11181 95
= 10942 605
imp 11183 95
imp 9540 11184
imp 11185 95
= 148 133
imp 11187 2368
imp 11188 95
imp 11186 11189
imp 11182 11190
= 655 612
imp 11192 95
all 11193
imp 11194 95
+ 2850 133
= 11196 612
imp 11197 95
imp 11195 11198
imp 11199 95
= 9847 612
imp 11201 95
imp 3085 11202
imp 11203 95
imp 6852 95
imp 4698 11205
imp 11206 95
imp 11204 11207
imp 11200 11208
all 11209
= 758 783
imp 11211 95
all 11212
imp 11213 95
+ 3134 20
= 11215 783
imp 11216 95
imp 11214 11217
imp 11218 95
= 605 8
imp 11220 2368
imp 11221 95
imp 3963 11222
imp 11219 11223
all 11224
all 11225
= 758 816
imp 11227 95
all 11228
imp 11229 95
+ 9734 20
= 11231 816
imp 11232 95
imp 11230 11233
imp 11234 95
= 3987 816
imp 11236 95
imp 3985 11237
imp 11238 95
imp 11239 2370
imp 11235 11240
all 11241
all 11242
all 11243
= 2353 1345
imp 11245 95
imp 2351 11246
imp 11247 95
= 2362 1345
imp 11249 95
imp 2361 11250
imp 11251 95
imp 11252 2370
imp 11248 11253
all 11254
all 11255
all 11256
all 11257
spec 2377 288 3121
spec 11258 148 11259
spec 11244 133 11260
spec 11226 8 11261
spec 11210 20 11262
spec 11191 0 11263
mp 11173 11264 3121
mp 11153 11265 3121
mp 11167 3121 3121
intro 11267
intro 11268
mp 11168 11266 11269
intro 11270
dne 11271
intro 11272
mp 11150 3121 3121
intro 11274
intro 11275
mp 11152 3121 11276
intro 11277
dne 11278
mp 11150 11273 11279
intro 11280
mp 2361 3121 3121
intro 11282
intro 11283
mp 11152 3121 11284
intro 11285
dne 11286
mp 2361 11281 11287
intro 11288
mp 11153 11289 3121
mp 11167 3121 11290
intro 11291
gen 11292
mp 11155 11166 11293
intro 11294
dne 11295
intro 11296
mp 2322 3121 3121
intro 11298
intro 11299
mp 2324 3121 11300
intro 11301
dne 11302
mp 2322 11297 11303
intro 11304
mp 2320 3121 3121
intro 11306
intro 11307
mp 2324 3121 11308
intro 11309
dne 11310
mp 2320 11305 11311
intro 11312
mp 2325 11313 3121
mp 40 3121 11314
intro 11315
gen 11316
mp 2327 11149 11317
intro 11318
dne 11319
mp 125 3121 11320
intro 11321
mp 2481 3121 3121
intro 11323
intro 11324
mp 2492 3121 11325
intro 11326
dne 11327
mp 936 11328 3121
subst 958 0 1 11329 6586
mp 1510 3121 3121
intro 11331
intro 11332
mp 2331 3121 11333
intro 11334
dne 11335
mp 936 11336 3121
subst 2367 1 0 11330 11337
mp 125 3121 11338
intro 11339
mp 937 11322 11340
intro 11341
dne 11342
intro 11343
intro 11344
gen 11345
gen 11346
gen 11347
gen 11348
mp 2499 11129 11349
intro 11350
imp 509 2367
imp 1050 11352
spec 2451 8 3121
spec 11353 0 11354
mp 2462 3121 3121
intro 11356
intro 11357
mp 2464 3121 11358
intro 11359
dne 11360
mp 2459 3121 3121
intro 11362
intro 11363
mp 2461 11361 11364
intro 11365
dne 11366
spec 2458 0 11367
mp 1525 3121 3121
intro 11369
intro 11370
mp 2473 3121 11371
intro 11372
dne 11373
mp 1525 11368 11374
mp 2471 3121 3121
intro 11376
intro 11377
mp 2473 3121 11378
intro 11379
dne 11380
mp 1050 3121 3121
intro 11382
intro 11383
mp 2470 11381 11384
intro 11385
dne 11386
mp 1050 11375 11387
mp 1080 11355 11388
mp 2468 3121 3121
intro 11390
intro 11391
mp 2470 11381 11392
intro 11393
dne 11394
spec 2467 8 11395
mp 2456 3121 3121
intro 11397
intro 11398
mp 2464 3121 11399
intro 11400
dne 11401
mp 2456 11396 11402
mp 351 3121 3121
intro 11404
intro 11405
mp 2461 11361 11406
intro 11407
dne 11408
mp 351 11403 11409
mp 377 11389 11410
intro 11411
intro 11412
gen 11413
gen 11414
gen 11415
gen 11416
mp 2480 11351 11417
intro 11418
imp 373 2367
imp 142 11420
spec 235 8 3121
spec 11421 0 11422
imp 213 142
imp 1050 11424
spec 2447 8 3121
spec 11425 0 11426
mp 1080 11427 3121
mp 213 11428 3121
mp 129 11423 11429
spec 2447 0 3121
spec 2446 8 11431
mp 377 11432 3121
mp 1663 11433 3121
mp 225 11430 11434
mp 125 3121 11435
intro 11436
subst 125 1 8 10818 3121
intro 11438
= 54 20
imp 11440 95
all 11441
imp 11442 95
spec 934 8 3121
subst 509 0 1 3121 3121
mp 11443 11444 11445
mp 981 11439 11446
subst 958 0 8 11447 6586
mp 125 3121 11448
intro 11449
mp 213 11437 11450
intro 11451
dne 11452
mp 125 3121 11453
intro 11454
subst 958 0 1 3121 6586
subst 2367 1 0 11456 3121
intro 11457
spec 934 0 3121
subst 377 8 1 3121 3121
mp 933 11459 11460
mp 212 11458 11461
mp 125 3121 11462
intro 11463
mp 1663 11455 11464
intro 11465
dne 11466
intro 11467
intro 11468
gen 11469
gen 11470
mp 2452 11419 11471
intro 11472
all 2501
imp 11474 95
= 134 169
imp 11476 95
all 11477
imp 11478 95
= 149 167
imp 11480 95
all 11481
imp 11482 95
= 168 8
imp 11484 95
all 11485
imp 11486 95
imp 11487 728
imp 11483 11488
= 1440 20
imp 11490 95
all 11491
imp 11492 95
= 1440 8
imp 11494 95
all 11495
imp 11496 95
imp 129 11497
imp 11493 11498
all 11499
spec 146 20 3121
spec 11500 76 11501
spec 11489 8 11502
= 149 2258
imp 11504 95
all 11505
imp 11506 95
imp 338 11507
spec 368 20 3121
spec 11508 0 11509
spec 6661 0 6662
spec 118 0 3121
mp 118 11511 11512
subst 212 1 0 3121 4500
mp 212 3121 11514
intro 11515
mp 6637 11513 11516
mp 338 11510 11517
mp 11479 11503 11518
= 169 0
imp 11520 11487
spec 131 76 3121
spec 11521 8 11522
mp 1077 11523 3121
mp 11475 11519 11524
intro 11525
mul0 20
law 11527
= 169 347
subst 11529 0 1 3121 9235
subst 11520 4429 1 11528 11530
subst 9232 76 8 3121 9235
subst 2367 76 1 11531 11532
mp 981 3121 11533
intro 11534
mp 213 11526 11535
mp 138 3121 11536
intro 11537
gen 11538
mp 1079 3121 11539
intro 11540
dne 11541
intro 11542
intro 11543
gen 11544
gen 11545
mp 2448 11473 11546
intro 11547
= 28 20
imp 11549 95
all 11550
imp 11551 95
= 134 133
imp 11553 95
all 11554
imp 11555 95
imp 461 938
all 11557
imp 11558 95
imp 377 11559
imp 11560 95
imp 11561 95
imp 590 11562
imp 11563 95
imp 11564 95
all 11565
imp 11566 95
imp 11556 11567
= 28 148
imp 11569 95
all 11570
imp 11571 95
imp 11572 2438
all 11573
spec 2441 8 3121
spec 11574 8 11575
spec 11568 0 11576
spec 113 8 3121
mp 11552 11577 11578
gen 11579
gen 11580
mp 2444 11548 11581
intro 11582
= 28 392
imp 11584 95
all 11585
imp 11586 95
imp 11587 2438
all 11588
all 11589
imp 2441 11590
all 11591
imp 4035 2438
all 11593
all 11594
ind 2441
imp 509 2127
all 11597
imp 11598 95
imp 98 11599
imp 11600 95
imp 11601 95
imp 377 11602
imp 11603 95
spec 2436 0 3121
= 76 20
imp 11606 95
all 11607
imp 11608 95
imp 509 509
imp 377 11610
all 11611
imp 11612 95
imp 11609 11613
imp 11614 95
imp 11615 95
imp 1080 11616
imp 11617 95
mp 4035 4216 3121
subst 970 8 1 11619 6862
spec 2135 0 3121
subst 11618 1 8 11620 11621
mp 11604 11605 11622
intro 11623
intro 11624
gen 11625
gen 11626
mp 11595 11596 11627
imp 936 958
= 2152 20
imp 11630 95
all 11631
imp 11632 95
imp 11633 95
imp 516 11634
imp 11635 95
imp 586 11636
imp 11637 95
imp 11629 11638
imp 11639 95
imp 11640 95
all 11641
spec 2185 0 3121
spec 2184 8 11643
imp 2429 95
all 11645
imp 11646 95
imp 2310 95
all 11648
= 28 288
imp 11650 95
all 11651
imp 11652 95
imp 11653 2438
= 28 605
imp 11655 95
all 11656
imp 11657 95
imp 11658 2438
all 11659
spec 11660 0 3121
spec 11654 20 11661
= 10 654
imp 11663 95
all 11664
imp 11665 95
spec 361 0 3121
spec 360 133 11667
= 134 654
imp 11669 95
all 11670
imp 11671 95
imp 728 207
imp 2409 11673
= 758 20
imp 11675 95
all 11676
imp 11677 95
= 758 8
imp 11679 95
all 11680
imp 11681 95
imp 129 11682
imp 11678 11683
all 11684
spec 146 214 3121
spec 11685 20 11686
spec 11674 392 11687
mp 11637 3121 3121
intro 11689
intro 11690
mp 11639 3121 11691
intro 11692
dne 11693
mp 586 11694 11148
mp 516 3121 3121
intro 11696
intro 11697
mp 11635 11695 11698
intro 11699
dne 11700
mp 516 11688 11701
mp 11672 11702 3121
mp 11666 11668 11703
mp 457 11662 11704
imp 1667 2294
all 11706
imp 11707 95
imp 590 11708
imp 11709 95
imp 11710 95
imp 461 11711
imp 11712 95
imp 11713 95
all 11714
imp 11715 95
spec 11714 0 3121
imp 1616 4600
+ 1379 133
= 11719 148
imp 11720 95
all 11721
imp 11722 95
imp 11723 95
imp 2351 11724
imp 11725 95
imp 9536 11726
imp 11727 95
imp 11718 11728
imp 11729 95
imp 1667 377
imp 590 11731
all 11732
imp 11733 95
imp 461 11734
imp 11735 95
imp 11736 95
imp 509 11737
imp 11738 95
imp 11739 11713
imp 11730 11740
imp 1995 4708
+ 1721 20
= 11743 288
imp 11744 95
all 11745
imp 11746 95
imp 11747 95
imp 776 11748
imp 11749 95
imp 3081 11750
imp 11751 95
imp 11742 11752
imp 11753 95
imp 2012 377
imp 509 11755
all 11756
imp 11757 95
imp 1667 11758
imp 11759 95
imp 11760 95
imp 377 11761
imp 11762 95
imp 2012 11731
all 11764
imp 11765 95
imp 461 11766
imp 11767 95
imp 11768 95
imp 1667 11769
imp 11770 95
imp 11763 11771
imp 11754 11772
all 11773
imp 1993 2404
+ 2753 20
= 11776 133
imp 11777 95
all 11778
imp 11779 95
imp 11780 95
imp 988 11781
imp 11782 95
imp 3953 11783
imp 11784 95
imp 11775 11785
imp 11786 95
imp 509 4536
all 11788
imp 11789 95
imp 2012 11790
imp 11791 95
imp 11792 95
imp 377 11793
imp 11794 95
imp 2008 2187
all 11796
imp 11797 95
imp 509 11798
imp 11799 95
imp 11800 95
imp 2012 11801
imp 11802 95
imp 11795 11803
imp 11787 11804
all 11805
all 11806
spec 2434 133 3121
spec 11807 20 11808
spec 11774 8 11809
spec 11741 0 11810
mp 2421 11811 3121
mp 2310 11812 3121
mp 2429 11717 11813
intro 11814
mp 11716 3121 11815
intro 11816
gen 11817
mp 11649 11705 11818
intro 11819
dne 11820
mp 11647 3121 11821
intro 11822
gen 11823
mp 11642 11644 11824
intro 11825
dne 11826
mp 2438 3121 11827
intro 11828
subst 11618 1 8 10818 11621
mp 11604 11605 11830
intro 11831
mp 2438 3121 11832
intro 11833
mp 1663 11829 11834
intro 11835
dne 11836
intro 11837
gen 11838
gen 11839
intro 11840
gen 11841
mp 11592 11628 11842
mp 2442 11583 11843
intro 11844
imp 461 11731
all 11846
imp 11847 95
imp 461 11848
imp 11849 95
imp 11850 95
imp 590 11851
imp 11852 95
imp 11853 11713
imp 1667 938
all 11855
imp 11856 95
imp 377 11857
imp 11858 95
imp 11859 95
imp 461 11860
imp 11861 95
imp 509 11731
all 11863
imp 11864 95
imp 461 11865
imp 11866 95
imp 11867 95
imp 377 11868
imp 11869 95
imp 11862 11870
all 11871
spec 2198 20 3121
spec 11872 133 11873
spec 11854 0 11874
+ 148 1379
= 2236 11876
imp 11877 95
all 11878
imp 11879 95
imp 11880 95
all 11881
imp 11882 95
+ 148 9563
+ 288 1721
= 11884 11885
imp 11886 95
all 11887
imp 11888 95
imp 11889 95
all 11890
imp 11891 95
imp 11739 11853
imp 11892 11893
+ 288 3958
+ 133 2753
= 11895 11896
imp 11897 95
all 11898
imp 11899 95
imp 11900 95
all 11901
imp 11902 95
imp 461 11755
all 11904
imp 11905 95
imp 1667 11906
imp 11907 95
imp 11908 95
imp 590 11909
imp 11910 95
imp 11911 11763
imp 11903 11912
all 11913
+ 148 3986
+ 133 3015
= 11915 11916
imp 11917 95
all 11918
imp 11919 95
imp 11920 95
all 11921
imp 11922 95
imp 590 4536
all 11924
imp 11925 95
imp 2012 11926
imp 11927 95
imp 11928 95
imp 509 11929
imp 11930 95
imp 11931 11795
imp 11923 11932
all 11933
all 11934
spec 2315 133 3121
spec 11935 8 11936
spec 11914 20 11937
spec 11894 0 11938
imp 1616 1608
+ 1379 8
= 11941 148
imp 11942 95
all 11943
imp 11944 95
imp 11945 95
imp 2361 11946
imp 11947 95
imp 9536 11948
imp 11949 95
imp 11940 11950
imp 11951 95
+ 20 9563
= 11953 11885
imp 11954 95
all 11955
imp 11956 95
imp 11957 95
all 11958
imp 11959 95
imp 11952 11960
imp 981 1941
= 2170 288
imp 11963 95
all 11964
imp 11965 95
imp 11966 95
imp 472 11967
imp 11968 95
imp 334 11969
imp 11970 95
imp 11962 11971
imp 11972 95
+ 605 347
= 2214 11974
imp 11975 95
all 11976
imp 11977 95
imp 11978 95
all 11979
imp 11980 95
imp 11973 11981
all 11982
spec 2402 20 3121
spec 11983 133 11984
spec 11961 8 11985
mp 2421 11986 3121
mp 11883 11939 11987
mp 2310 11988 3121
mp 2302 11875 11989
intro 11990
intro 11991
gen 11992
gen 11993
gen 11994
gen 11995
mp 2435 11845 11996
intro 11997
imp 2493 95
all 11999
imp 11047 95
all 12001
imp 12002 95
imp 334 12003
imp 12004 95
imp 2338 12005
imp 12006 95
imp 12007 95
all 12008
imp 12009 95
spec 2346 20 3121
spec 12010 8 12011
+ 288 1521
= 2259 12013
imp 12014 95
all 12015
imp 12016 95
imp 12017 95
all 12018
imp 12019 95
spec 12018 0 3121
+ 8 76
+ 133 4429
= 12022 12023
spec 2394 1 3121
= 2214 0
+ 169 20
= 12027 0
* 133 1
+ 148 12029
= 0 12030
= 12030 0
+ 133 1
add0 133
law 12034
= 12030 149
refl 12023
law 12037
subst 12036 4429 1 11528 12038
subst 12032 12033 133 12035 12039
subst 12031 12023 133 12040 12038
imp 936 4565
+ 347 20
= 12043 148
imp 12044 95
all 12045
imp 12046 95
imp 12047 95
imp 833 12048
imp 12049 95
imp 586 12050
imp 12051 95
imp 12042 12052
imp 12053 95
imp 11159 95
imp 983 1941
+ 1521 8
= 12057 288
imp 12058 95
all 12059
imp 12060 95
imp 12061 95
imp 2320 12062
imp 12063 95
imp 453 12064
imp 12065 95
imp 12056 12066
imp 12067 95
imp 12068 2483
imp 12055 12069
= 11029 605
imp 12071 95
imp 9540 12072
imp 12073 95
imp 12074 95
all 12075
imp 12076 95
imp 9536 12077
imp 12078 95
imp 1877 12079
imp 12080 95
imp 1616 1668
= 11941 605
imp 12083 95
all 12084
imp 12085 95
imp 12086 95
imp 2361 12087
imp 12088 95
imp 9536 12089
imp 12090 95
imp 12082 12091
imp 12092 95
imp 12093 2363
imp 12081 12094
all 12095
= 2321 612
imp 12097 95
imp 2320 12098
imp 12099 95
imp 12100 95
all 12101
imp 12102 95
imp 586 12103
imp 12104 95
imp 1510 12105
imp 12106 95
imp 936 2973
= 2152 612
imp 12109 95
all 12110
imp 12111 95
imp 12112 95
imp 516 12113
imp 12114 95
imp 586 12115
imp 12116 95
imp 12108 12117
imp 12118 95
= 2137 605
imp 12119 12120
imp 12107 12121
all 12122
all 12123
spec 2390 133 3121
spec 12124 20 12125
spec 12096 0 12126
spec 12070 8 12127
mp 2493 12128 3121
mp 12054 12129 3121
subst 12028 133 12023 12041 12130
+ 1474 8
= 0 12027
= 12027 45
refl 2170
law 12135
subst 12134 76 1474 9233 12136
subst 12133 2170 12132 12137 12136
+ 8 1474
spec 4087 1474 4088
= 2214 28
refl 12022
law 12142
subst 12141 76 1474 9233 12143
subst 12026 12139 12132 12140 12144
subst 12026 12132 2170 12138 12145
subst 12026 2170 12023 12131 12146
mp 12024 12025 12147
intro 12148
mp 2396 12021 12149
intro 12150
mp 12020 3121 12151
intro 12152
gen 12153
mp 12000 12012 12154
intro 12155
dne 12156
intro 12157
gen 12158
gen 12159
gen 12160
mp 2403 11998 12161
intro 12162
= 9817 288
imp 12164 95
imp 2361 12165
imp 12166 95
imp 12167 95
all 12168
imp 12169 95
imp 453 12170
imp 12171 95
imp 1446 12172
imp 12173 95
imp 12068 2325
imp 12174 12175
imp 453 12176
imp 12093 2366
imp 12081 12178
imp 9536 12179
all 12180
imp 12120 95
imp 516 12182
imp 12183 95
imp 12119 12184
imp 12107 12185
imp 586 12186
all 12187
all 12188
spec 2384 133 3121
spec 12189 20 12190
spec 12181 8 12191
spec 12177 0 12192
mp 586 12193 11148
mp 2332 12194 3121
mp 2163 12195 3121
mp 2138 3121 3121
intro 12197
intro 12198
mp 2140 12196 12199
intro 12200
dne 12201
mp 2138 3121 12202
intro 12203
= 538 0
mp 2151 3121 3121
intro 12206
intro 12207
mp 2162 3121 12208
intro 12209
dne 12210
mp 936 12211 3121
spec 6 0 3121
= 538 16
= 442 1474
subst 12215 20 1 3121 9125
subst 9510 2569 1 11106 12216
refl 2137
law 12218
subst 12214 75 1 12217 12219
subst 12205 5 0 12213 12220
subst 12205 0 133 12212 12221
mp 2138 3121 12222
intro 12223
mp 937 12204 12224
intro 12225
dne 12226
intro 12227
intro 12228
gen 12229
gen 12230
gen 12231
gen 12232
mp 2391 12163 12233
intro 12234
mp 586 11135 3121
= 538 148
imp 12237 95
imp 2409 12238
imp 12239 95
= 2410 288
imp 12241 95
all 12242
imp 12243 95
imp 12244 95
imp 2409 12245
imp 12246 95
imp 2351 12242
imp 12248 95
+ 2809 0
= 12250 605
imp 12251 95
imp 9540 12252
imp 12253 95
imp 2404 95
imp 6852 12255
= 9541 605
imp 12257 95
imp 9540 12258
imp 12259 95
imp 9383 2368
imp 12261 95
imp 12260 12262
imp 11182 12263
spec 11210 0 11262
spec 12264 20 12265
mp 11173 12266 3121
mp 12249 12267 3121
mp 2404 3121 3121
intro 12269
intro 12270
mp 12256 12268 12271
intro 12272
dne 12273
subst 12254 8 20 12274 3121
intro 12275
mp 2351 3121 3121
mp 12241 12277 3121
intro 12278
mp 12249 12276 12279
mp 2357 3121 12280
intro 12281
gen 12282
mp 12243 3121 12283
intro 12284
dne 12285
intro 12286
mp 12244 3121 3121
intro 12288
intro 12289
mp 12246 3121 12290
intro 12291
dne 12292
mp 12244 12287 12293
intro 12294
mp 2409 3121 3121
intro 12296
intro 12297
mp 12246 3121 12298
intro 12299
dne 12300
mp 2409 12295 12301
intro 12302
imp 983 4708
imp 453 12247
imp 12305 95
imp 12304 12306
mp 12305 3121 3121
intro 12308
intro 12309
mp 12307 3121 12310
intro 12311
dne 12312
mp 453 12313 3121
mp 12247 12303 12314
intro 12315
mp 2322 12316 11303
intro 12317
mp 2320 12318 11311
intro 12319
mp 2325 12320 3121
mp 12240 3121 12321
intro 12322
gen 12323
mp 2327 12236 12324
intro 12325
dne 12326
intro 12327
intro 12328
intro 12329
gen 12330
gen 12331
gen 12332
gen 12333
mp 2385 12235 12334
intro 12335
spec 431 148 3121
= 325 392
imp 12338 95
all 12339
imp 12340 95
= 325 654
imp 12342 95
all 12343
imp 12344 95
= 655 8
imp 12346 95
all 12347
imp 12348 95
imp 12349 338
imp 12345 12350
imp 129 338
imp 334 12352
all 12353
spec 146 57 3121
spec 12354 189 12355
spec 12351 148 12356
imp 118 329
spec 196 1 3121
spec 12358 20 12359
mp 11141 12360 11143
mp 12341 12357 12361
intro 12277
intro 12363
mp 2356 3121 12364
intro 12365
dne 12366
mp 2351 12362 12367
mp 9536 12337 12368
= 148 20
imp 1891 95
imp 12370 12371
imp 12372 95
= 655 9
imp 12374 95
all 12375
imp 12376 95
* 214 148
+ 12378 133
= 12379 605
imp 12380 95
imp 12377 12381
imp 12382 95
* 214 20
+ 12384 8
= 12385 605
imp 12386 95
imp 194 12387
imp 12388 95
= 134 288
imp 12390 95
all 12391
imp 12392 95
= 1440 133
imp 12394 95
all 12395
imp 12396 95
= 1675 8
imp 12398 95
all 12399
imp 12400 95
= 11 605
imp 12402 95
all 12403
imp 12404 95
= 288 0
imp 12405 12406
imp 12401 12407
spec 235 148 3121
spec 12408 20 12409
= 758 189
imp 12411 95
all 12412
imp 12413 95
* 9 133
+ 12415 20
= 12416 612
+ 64 148
= 12418 612
imp 12419 457
imp 12417 12420
imp 12414 12421
= 655 392
imp 12423 95
all 12424
imp 12425 95
* 189 8
+ 12427 133
= 12428 783
* 189 0
+ 12430 288
= 12431 783
imp 12432 225
imp 12429 12433
imp 12426 12434
all 12435
+ 656 0
= 12437 654
imp 12438 95
all 12439
imp 12440 95
* 392 8
+ 12442 148
= 12443 816
= 680 816
imp 12445 225
imp 12444 12446
imp 12441 12447
all 12448
all 12449
= 662 1345
= 665 1345
imp 12452 225
imp 12451 12453
imp 660 12454
all 12455
all 12456
all 12457
= 662 1681
= 665 1681
imp 12460 225
imp 12459 12461
imp 660 12462
all 12463
all 12464
all 12465
all 12466
spec 674 605 3121
spec 12467 0 12468
spec 12458 8 12469
spec 12450 133 12470
spec 12436 20 12471
spec 12422 148 12472
mp 194 12473 3121
mp 12386 12474 3121
mp 12380 12475 3121
mp 12397 12410 12476
= 12437 189
imp 12478 95
all 12479
imp 12480 95
* 9 288
+ 12482 148
= 12483 612
+ 64 20
= 12485 612
imp 12486 12405
imp 12484 12487
imp 12481 12488
+ 882 0
= 12490 392
imp 12491 95
all 12492
imp 12493 95
+ 12427 288
= 12495 783
+ 12430 133
= 12497 783
imp 12498 225
imp 12496 12499
imp 12494 12500
all 12501
+ 1392 0
= 12503 654
imp 12504 95
all 12505
imp 12506 95
+ 12442 605
= 12508 816
imp 12509 12446
imp 12507 12510
all 12511
all 12512
spec 12458 133 12469
spec 12513 8 12514
spec 12502 148 12515
spec 12489 20 12516
mp 12377 12517 3121
mp 12380 12518 3121
mp 12386 12519 3121
mp 12393 12477 12520
mp 12370 3121 12521
+ 12378 8
= 12379 12523
= 4692 45
imp 12525 12370
spec 4700 8 4701
spec 12526 12378 12527
= 12483 0
= 12416 12485
refl 148
law 12531
subst 1668 148 20 12521 12532
refl 12385
law 12534
subst 12530 20 148 12533 12535
= 0 12416
subst 12537 12385 605 3121 12535
subst 4145 12385 12523 12536 12538
subst 12529 605 12523 12539 3121
mp 12524 12528 12540
mp 1891 12522 12541
intro 12542
intro 12543
mp 12386 3121 3121
intro 12545
intro 12546
mp 12388 3121 12547
intro 12548
dne 12549
mp 12386 12544 12550
intro 12551
mp 194 3121 3121
intro 12553
intro 12554
mp 12388 3121 12555
intro 12556
dne 12557
mp 194 12552 12558
intro 12559
+ 1156 20
= 12561 612
imp 12562 95
imp 11682 12563
imp 12564 95
subst 12565 288 214 3121 3121
mp 12389 12560 12566
intro 12567
mp 12380 3121 3121
intro 12569
intro 12570
mp 12382 3121 12571
intro 12572
dne 12573
mp 12380 12568 12574
intro 12575
mp 12377 3121 3121
intro 12577
intro 12578
mp 12382 3121 12579
intro 12580
dne 12581
mp 12377 12576 12582
intro 12583
= 12437 8
imp 12585 95
all 12586
imp 12587 95
+ 6686 148
= 12589 612
imp 12590 95
imp 12588 12591
imp 12592 95
subst 12593 288 214 3121 3121
mp 12383 12584 12594
mp 12373 3121 12595
intro 12596
gen 12597
mp 10157 12369 12598
intro 12599
dne 12600
intro 12601
intro 12602
gen 12603
gen 12604
gen 12605
gen 12606
gen 12607
gen 12608
mp 2378 12336 12609
intro 12610
= 2137 148
imp 12612 95
imp 516 12613
imp 12614 95
imp 12615 95
all 12616
imp 12617 95
imp 12618 95
all 12619
imp 12620 95
imp 338 12621
spec 2149 8 3121
spec 12622 0 12623
mp 338 12624 11517
imp 12000 95
imp 2366 95
all 12627
imp 12628 95
imp 453 12629
imp 12630 95
imp 4477 12631
imp 12632 95
imp 12633 95
all 12634
imp 12635 95
spec 12634 8 3121
imp 2325 12174
imp 2366 12081
all 12639
imp 12184 12107
all 12641
all 12642
spec 2336 133 3121
spec 12643 20 12644
spec 12640 8 12645
spec 12638 0 12646
mp 2141 12647 3121
mp 2332 12637 12648
intro 12649
mp 12636 3121 12650
intro 12651
gen 12652
mp 2143 3121 12653
intro 12654
dne 12655
mp 12626 3121 12656
intro 12657
gen 12658
mp 2146 12625 12659
intro 12660
dne 12661
mp 2345 3121 12662
intro 12663
imp 212 1808
+ 4503 0
= 12666 20
imp 12667 95
imp 472 12668
imp 12669 95
imp 12670 95
all 12671
imp 12672 95
imp 338 12673
imp 12674 95
imp 12665 12675
imp 12676 95
spec 2343 1 3121
mp 12665 3121 4501
spec 6638 0 6639
mp 338 12680 3121
mp 6636 12681 11456
intro 12682
dne 12683
intro 12684
mp 12674 12679 12685
intro 12686
mp 12677 12678 12687
intro 12688
mp 2345 3121 12689
intro 12690
mp 213 12664 12691
intro 12692
dne 12693
gen 12694
gen 12695
mp 2347 12611 12696
intro 12697
spec 6638 20 6639
= 325 189
imp 12700 95
all 12701
imp 12702 95
imp 207 338
imp 12703 12704
spec 12354 214 12355
spec 12705 20 12706
spec 12358 0 12359
mp 118 12708 11512
mp 329 12707 12709
mp 2140 3121 11698
intro 12711
dne 12712
mp 516 12710 12713
mp 586 12699 12714
mp 11136 12715 4215
intro 12716
dne 12717
intro 12718
mp 1510 3121 12719
spec 2326 0 3121
mp 2141 12721 3121
intro 12722
intro 12723
mp 2329 12720 12724
intro 12725
intro 12726
gen 12727
gen 12728
gen 12729
gen 12730
mp 2337 12698 12731
intro 12732
+ 133 75
+ 1 76
= 12734 12735
imp 12736 95
all 12737
imp 12738 95
imp 12739 95
all 12740
imp 12741 95
spec 2224 0 3121
spec 2223 8 12743
+ 148 75
= 12745 12735
imp 12746 95
all 12747
imp 12748 95
imp 12749 95
all 12750
imp 12751 95
+ 148 76
= 12734 12753
imp 12754 95
all 12755
imp 12756 95
imp 12757 95
all 12758
imp 12759 95
+ 148 169
+ 288 347
= 12761 12762
imp 12763 95
all 12764
imp 12765 95
imp 12766 95
all 12767
imp 12768 95
+ 288 169
+ 20 347
= 12770 12771
imp 12772 95
all 12773
imp 12774 95
imp 12775 95
all 12776
imp 12777 95
= 12761 12771
imp 12779 95
all 12780
imp 12781 95
imp 12782 95
all 12783
imp 12784 95
imp 12778 12785
imp 12769 12786
+ 288 2258
= 12788 2269
imp 12789 95
all 12790
imp 12791 95
imp 12792 95
all 12793
imp 12794 95
= 12788 2260
imp 12796 95
all 12797
imp 12798 95
imp 12799 95
all 12800
imp 12801 95
imp 2267 12802
imp 12795 12803
all 12804
spec 2256 0 3121
spec 2255 8 12806
spec 12805 20 12807
spec 12787 1 12808
+ 133 76
= 12745 12810
imp 12811 95
all 12812
imp 12813 95
imp 12814 95
all 12815
imp 12816 95
= 2214 12762
imp 12818 95
all 12819
imp 12820 95
imp 12821 95
all 12822
imp 12823 95
imp 12778 12824
spec 2279 0 3121
spec 2278 20 12826
spec 12825 8 12827
= 76 288
imp 12829 95
all 12830
imp 12831 95
+ 288 9563
+ 20 1721
= 12833 12834
imp 12835 95
all 12836
imp 12837 95
imp 12838 95
all 12839
imp 12840 95
imp 12841 12778
imp 12832 12842
= 347 605
imp 12844 95
all 12845
imp 12846 95
+ 133 3958
+ 20 2753
= 12848 12849
imp 12850 95
all 12851
imp 12852 95
imp 12853 95
all 12854
imp 12855 95
imp 12856 2267
imp 12847 12857
all 12858
spec 2289 0 3121
spec 2288 133 12860
spec 12859 20 12861
spec 12843 8 12862
mp 2299 3121 3121
intro 12864
intro 12865
mp 2301 3121 12866
intro 12867
dne 12868
mp 590 3121 3121
intro 12870
intro 12871
mp 2298 12869 12872
intro 12873
dne 12874
mp 590 12863 12875
mp 2235 12876 3121
mp 12817 12828 12877
mp 12760 12809 12878
spec 2292 0 3121
spec 2291 20 12880
mp 509 3121 3121
intro 12882
intro 12883
mp 2301 3121 12884
intro 12885
dne 12886
mp 509 12881 12887
mp 12752 12879 12888
mp 12742 12744 12889
mp 377 3121 12890
mp 590 3121 12875
imp 1667 509
imp 461 12893
all 12894
imp 12895 95
imp 12832 12896
imp 12897 95
imp 12898 95
imp 2588 12899
mp 12898 3121 3121
intro 12901
intro 12902
mp 12900 3121 12903
intro 12904
dne 12905
mp 12895 3121 3121
intro 12907
intro 12908
mp 12897 12906 12909
intro 12910
dne 12911
spec 12894 0 12912
+ 288 75
= 12914 12735
imp 12915 95
all 12916
imp 12917 95
imp 12918 95
all 12919
imp 12920 95
spec 2223 133 12743
= 12914 12753
imp 12923 95
all 12924
imp 12925 95
imp 12926 95
all 12927
imp 12928 95
+ 605 169
= 12930 12762
imp 12931 95
all 12932
imp 12933 95
imp 12934 95
all 12935
imp 12936 95
= 12930 12771
imp 12938 95
all 12939
imp 12940 95
imp 12941 95
all 12942
imp 12943 95
imp 12778 12944
imp 12937 12945
+ 612 2258
= 12947 2269
imp 12948 95
all 12949
imp 12950 95
imp 12951 95
all 12952
imp 12953 95
= 12947 2260
imp 12955 95
all 12956
imp 12957 95
imp 12958 95
all 12959
imp 12960 95
imp 2267 12961
imp 12954 12962
all 12963
spec 2255 133 12806
spec 12964 20 12965
spec 12946 1 12966
+ 288 76
= 12745 12968
imp 12969 95
all 12970
imp 12971 95
imp 12972 95
all 12973
imp 12974 95
spec 12825 133 12827
= 11895 12849
imp 12977 95
all 12978
imp 12979 95
imp 12980 95
all 12981
imp 12982 95
imp 12983 12778
imp 9702 12984
= 347 612
imp 12986 95
all 12987
imp 12988 95
+ 133 3986
+ 20 3015
= 12990 12991
imp 12992 95
all 12993
imp 12994 95
imp 12995 95
all 12996
imp 12997 95
imp 12998 2267
imp 12989 12999
all 13000
spec 2288 148 12860
spec 13001 20 13002
spec 12985 133 13003
mp 461 13004 3121
+ 148 1721
= 12833 13006
imp 13007 95
all 13008
imp 13009 95
imp 13010 95
all 13011
imp 13012 95
+ 605 3958
= 13014 12849
imp 13015 95
all 13016
imp 13017 95
imp 13018 95
all 13019
imp 13020 95
+ 20 3958
+ 605 2753
= 13022 13023
imp 13024 95
all 13025
imp 13026 95
imp 13027 95
all 13028
imp 13029 95
imp 13021 13030
+ 20 3986
= 13032 11916
imp 13033 95
all 13034
imp 13035 95
imp 13036 95
all 13037
imp 13038 95
imp 12998 13039
all 13040
spec 2279 148 3121
spec 13041 133 13042
spec 13031 20 13043
mp 13013 13044 3121
mp 11892 13005 13045
mp 12975 12976 13046
mp 12929 12967 13047
mp 509 12881 3121
mp 12752 13048 13049
mp 12921 12922 13050
mp 590 12913 13051
mp 461 13052 3121
intro 13053
intro 13054
gen 13055
mp 2304 12892 13056
intro 13057
mp 2307 12891 13058
intro 13059
intro 13060
intro 13061
gen 13062
gen 13063
gen 13064
gen 13065
mp 2316 12733 13066
intro 13067
+ 1 1521
= 2259 13069
imp 13070 95
all 13071
imp 13072 95
imp 13073 95
all 13074
imp 13075 95
+ 20 12029
= 13077 2215
imp 13078 95
all 13079
imp 13080 95
spec 13074 1 3121
+ 8 4429
= 13083 12735
spec 13079 0 3121
= 13077 0
+ 1 169
= 0 13087
= 13087 0
+ 1 1474
spec 6 1474 3121
= 13087 5
refl 12735
law 13093
subst 13092 76 1474 9233 13094
subst 13089 13090 1474 13091 13095
subst 13088 12735 1474 13096 13094
subst 11520 1474 12735 13097 9233
subst 2367 76 12735 13098 11532
add0 8
law 13100
= 13077 28
refl 13083
law 13103
subst 13102 4429 1 11528 13104
subst 13086 4212 8 13101 13105
subst 13086 8 12735 13099 13106
mp 13084 13085 13107
intro 13108
mp 13081 13082 13109
intro 13110
mp 13076 3121 13111
intro 13112
gen 13113
mp 1079 3121 13114
intro 13115
dne 13116
intro 13117
gen 13118
gen 13119
mp 2293 13068 13120
intro 13121
+ 133 1721
= 11884 13123
imp 13124 95
all 13125
imp 13126 95
imp 13127 95
all 13128
imp 13129 95
+ 148 2753
= 11895 13131
imp 13132 95
all 13133
imp 13134 95
imp 13135 95
all 13136
imp 13137 95
+ 605 3986
+ 288 3015
= 13139 13140
imp 13141 95
all 13142
imp 13143 95
imp 13144 95
all 13145
imp 13146 95
* 612 442
+ 288 13148
= 13149 13131
imp 13150 95
all 13151
imp 13152 95
spec 13145 75 3121
* 605 75
+ 148 13155
+ 133 9927
= 13156 13157
spec 13151 76 3121
= 13149 0
* 9794 8
+ 148 13161
* 9800 20
+ 288 13163
= 13164 0
+ 288 9794
= 13166 0
= 11884 0
+ 133 9809
* 9800 8
+ 148 13170
= 13171 0
* 0 9914
+ 13173 133
* 612 169
+ 148 13175
= 0 13176
= 13176 0
+ 133 13173
= 149 4692
spec 18 133 3121
spec 13180 13173 13181
= 13176 149
= 13175 0
* 605 1474
* 612 8564
= 13186 0
* 0 9794
* 8 9800
= 13189 65
spec 10281 20 10282
refl 13188
law 13192
subst 13190 9794 9914 13191 13193
* 9906 20
* 851 0
* 8 2753
= 13196 13197
spec 91 605 8594
spec 13198 20 13199
* 1721 20
* 3958 133
= 13202 1156
spec 10281 0 10282
refl 13201
law 13205
subst 13203 1721 9906 13204 13206
= 0 13202
spec 10313 0 10314
spec 9931 20 13209
subst 13208 13201 13185 13210 13206
subst 13187 13201 13195 13207 13211
subst 13187 13195 13188 13200 13212
subst 13187 13188 13173 13194 13213
= 13175 2753
refl 9927
law 13216
subst 13215 76 1474 9233 13217
subst 13184 13185 13173 13214 13218
refl 13157
law 13220
subst 13183 9927 13173 13219 13221
subst 13178 13179 13174 13182 13222
subst 13177 13157 13174 13223 13221
= 13171 149
= 13170 0
* 133 612
* 13227 8
= 13228 0
* 20 9906
* 133 851
= 13231 0
* 1474 605
spec 10869 605 10870
* 76 605
* 169 612
= 13236 10265
refl 13235
law 13238
subst 13237 76 1474 9233 13239
= 0 13236
spec 8610 605 10878
subst 13241 13235 13230 13242 13239
subst 13232 13235 13233 13240 13243
subst 13232 13233 13173 13234 13244
* 133 3958
= 13246 347
refl 9916
law 13248
subst 13247 1721 9906 13204 13249
* 13227 0
* 133 2753
= 13251 13252
spec 10213 605 10214
spec 13253 0 13254
subst 13229 9916 13230 13250 13255
subst 13229 13230 13173 13245 13256
= 13170 70
refl 9809
law 13259
subst 13258 9794 9914 13191 13260
subst 13226 9915 13173 13257 13261
refl 13169
law 13263
subst 13225 9809 13173 13262 13264
subst 13172 13179 13174 13182 13265
subst 13172 13174 13157 13224 13266
+ 148 70
= 11884 13268
= 0 9800
refl 9794
law 13271
subst 13270 9794 288 3121 13272
refl 2228
law 13274
subst 13269 288 9794 13273 13275
subst 13168 13169 13157 13267 13276
subst 13167 2228 13157 13277 3121
+ 288 1474
= 13164 13279
refl 13162
law 13281
subst 13280 9794 288 3121 13282
subst 13165 2227 13157 13278 13283
* 8 9914
+ 13285 148
= 0 13164
+ 148 13285
= 1440 4693
spec 18 148 3121
spec 13289 13285 13290
= 13164 1440
= 13163 0
* 9914 8
* 13227 20
= 13295 0
* 20 1086
* 133 6480
= 13298 0
* 8590 605
= 10860 10883
spec 8611 20 8612
spec 13301 605 13302
* 75 605
* 442 612
= 13305 10265
refl 13304
law 13307
subst 13306 75 8590 9118 13308
= 0 13305
= 1331 10849
spec 10213 8 10214
spec 13311 605 13312
subst 13310 13304 13297 13313 13308
subst 13299 13304 13300 13309 13314
subst 13299 13300 13285 13303 13315
* 20 9563
* 133 10178
= 13318 347
refl 13317
law 13320
subst 13319 9563 1086 10283 13321
spec 13253 8 13254
subst 13296 13317 13297 13322 13323
subst 13296 13297 13285 13316 13324
= 13163 1474
refl 13161
law 13327
subst 13326 9794 9914 13191 13328
subst 13293 13294 13285 13325 13329
subst 13292 13161 13285 13330 13282
subst 13165 13288 13286 13291 13331
subst 13287 13162 13286 13332 13282
= 13149 1440
= 13148 0
* 605 8590
* 612 2547
= 13337 0
* 8 9794
* 20 9800
= 13340 76
refl 13339
law 13342
subst 13341 9794 9914 13191 13343
* 1086 20
spec 10297 20 10298
* 9563 20
* 10178 133
= 13348 1156
refl 13347
law 13350
subst 13349 9563 1086 10283 13351
= 0 13348
spec 10309 20 10315
subst 13353 13347 13336 13354 13351
subst 13338 13347 13345 13352 13355
subst 13338 13345 13339 13346 13356
subst 13338 13339 13285 13344 13357
= 13148 2753
refl 13155
law 13360
subst 13359 75 8590 9118 13361
subst 13335 13336 13285 13358 13362
refl 13156
law 13364
subst 13334 13155 13285 13363 13365
subst 13160 13288 13286 13291 13366
subst 13160 13286 13162 13333 13367
subst 13160 13162 13157 13284 13368
mp 13158 13159 13369
intro 13370
mp 13153 13154 13371
intro 13372
mp 13147 3121 13373
intro 13374
gen 13375
mp 2231 3121 13376
intro 13377
dne 13378
mp 13138 3121 13379
intro 13380
gen 13381
mp 2234 3121 13382
intro 13383
dne 13384
mp 13130 3121 13385
intro 13386
gen 13387
mp 2283 3121 13388
intro 13389
dne 13390
intro 13391
intro 13392
gen 13393
gen 13394
gen 13395
gen 13396
mp 2290 13122 13397
intro 13398
spec 11890 0 3121
= 2260 2259
spec 11878 8 3121
+ 148 9977
= 0 13403
refl 2259
law 13405
subst 13404 2259 2260 3121 13406
mp 13401 13402 13407
intro 13408
mp 11880 13400 13409
intro 13410
mp 11892 3121 13411
intro 13412
gen 13413
mp 2263 3121 13414
intro 13415
dne 13416
mp 11883 3121 13417
intro 13418
gen 13419
mp 2266 3121 13420
intro 13421
dne 13422
intro 13423
gen 13424
gen 13425
gen 13426
mp 2280 13399 13427
intro 13428
= 12833 13123
imp 13430 95
all 13431
imp 13432 95
imp 13433 95
all 13434
imp 13435 95
= 13014 13131
imp 13437 95
all 13438
imp 13439 95
imp 13440 95
all 13441
imp 13442 95
+ 612 3986
= 13444 13140
imp 13445 95
all 13446
imp 13447 95
imp 13448 95
all 13449
imp 13450 95
+ 783 6645
+ 605 3624
= 13452 13453
imp 13454 95
all 13455
imp 13456 95
imp 13457 95
all 13458
imp 13459 95
* 783 154
+ 612 13461
= 13462 13140
imp 13463 95
all 13464
imp 13465 95
spec 13458 156 3121
* 612 156
+ 605 13468
* 612 28
+ 148 13470
= 13469 13471
spec 13464 28 3121
= 13462 0
+ 605 9800
+ 13475 3958
* 783 148
+ 612 13477
+ 13478 10263
= 13479 0
+ 288 10178
+ 13481 3958
+ 605 9734
+ 13483 10263
= 13484 0
+ 11895 10178
+ 605 10263
+ 13487 9734
= 13488 0
+ 13131 10178
+ 288 3986
+ 13491 9734
= 13492 0
+ 6480 148
+ 10265 13494
* 783 156
+ 288 13496
= 0 13497
= 13497 0
+ 10265 6480
+ 148 13500
+ 989 6161
+ 288 13502
= 13503 0
+ 148 6480
+ 10265 13505
+ 288 6161
+ 989 13507
+ 989 0
= 13508 13509
spec 13289 6480 13290
refl 13506
law 13512
subst 13510 13505 13494 13511 13513
+ 288 13509
+ 989 1440
= 13515 13516
+ 605 11
+ 8 1675
= 13518 13519
all 13520
spec 37 148 3121
spec 13521 10265 13522
spec 13517 6480 13523
subst 13504 13506 13495 13514 13524
= 13497 1440
= 13496 0
* 612 45
* 783 6123
= 13529 0
+ 2753 10178
+ 3986 9734
= 13532 0
+ 10265 10178
+ 989 9734
= 13535 13509
refl 13534
law 13537
subst 13536 10178 6480 10218 13538
+ 0 9734
= 13532 13540
spec 10204 0 10205
refl 13531
law 13543
subst 13541 2753 10265 13542 13544
subst 13533 13534 13500 13539 13545
* 783 11
+ 3986 3015
= 13547 13548
* 816 11
+ 6645 3624
= 13550 13551
all 13552
spec 80 612 3121
spec 13553 0 13554
spec 13549 20 13555
subst 13530 13531 13500 13546 13556
= 13496 3015
+ 0 133
= 134 13559
spec 18 20 3121
spec 13560 0 13561
refl 13470
law 13563
subst 13558 28 45 13562 13564
subst 13527 13528 13500 13557 13565
refl 13471
law 13567
subst 13526 13470 13500 13566 13568
subst 13499 13501 13495 13525 13569
subst 13498 13471 13495 13570 13568
+ 10265 148
+ 13572 6480
+ 989 288
+ 13574 6161
= 13575 0
+ 13574 0
= 13577 13516
+ 10107 8
+ 13579 0
+ 10107 11
= 13580 13581
all 13582
spec 26 10265 3121
spec 13583 148 13584
spec 13578 6480 13585
subst 13576 13506 13495 13514 13586
+ 13572 10178
+ 13574 9734
= 13589 13577
refl 13588
law 13591
subst 13590 10178 6480 10218 13592
= 13492 13540
= 13491 0
+ 148 10265
spec 13289 10265 13290
= 13491 1440
refl 13131
law 13599
subst 13598 2753 10265 13542 13600
subst 13595 13596 13572 13597 13601
refl 13490
law 13603
subst 13594 13131 13572 13602 13604
subst 13493 13588 13573 13593 13605
subst 13493 13573 13495 13587 13606
subst 13493 13495 13471 13571 13607
= 13488 13540
refl 13486
law 13610
subst 13609 11895 13131 3121 13611
subst 13489 13490 13471 13608 13612
+ 6480 288
+ 851 13614
= 0 13488
+ 851 288
+ 13617 6480
+ 10085 605
+ 13619 6161
= 13620 0
+ 288 6480
+ 851 13622
+ 605 6161
+ 10085 13624
+ 10085 0
= 13625 13626
spec 6602 6480 6603
refl 13623
law 13629
subst 13627 13622 13614 13628 13630
+ 13619 0
+ 10085 1675
= 13632 13633
* 133 816
+ 13635 8
+ 13636 0
+ 13635 11
= 13637 13638
all 13639
spec 26 851 3121
spec 13640 288 13641
spec 13634 6480 13642
subst 13621 13623 13615 13631 13643
+ 13617 10178
+ 13619 9734
= 13646 13632
refl 13645
law 13648
subst 13647 10178 6480 10218 13649
= 13487 0
+ 288 851
spec 6602 851 6603
= 13487 1675
refl 11895
law 13655
subst 13654 3958 851 10267 13656
subst 13651 13652 13617 13653 13657
subst 13609 11895 13617 13658 13611
subst 13489 13645 13618 13650 13659
subst 13489 13618 13615 13644 13660
subst 13616 13486 13615 13661 13611
+ 13614 851
+ 6161 605
+ 13664 10085
= 13665 0
+ 6480 13617
+ 6161 13626
+ 6161 0
+ 10085 13669
= 13668 13670
+ 6164 11
+ 6164 0
+ 8 13673
= 13672 13674
all 13675
spec 37 6480 3121
spec 13676 851 13677
spec 13671 288 13678
+ 6480 13652
+ 605 10085
+ 6161 13681
= 13682 13669
refl 13680
law 13684
subst 13683 13652 13617 13653 13685
+ 13664 0
+ 6161 1675
= 13687 13688
+ 6164 8
+ 13690 0
= 13691 13672
all 13692
spec 26 6480 3121
spec 13693 288 13694
spec 13689 851 13695
subst 13666 13680 13667 13686 13696
subst 13666 13667 13615 13679 13697
+ 13614 3958
+ 13664 10263
= 13700 13687
refl 13699
law 13702
subst 13701 3958 851 10267 13703
+ 0 10263
= 13484 13705
= 13483 0
= 13483 1675
refl 13481
law 13709
subst 13708 10178 6480 10218 13710
subst 13707 13622 13614 13628 13711
refl 13482
law 13713
subst 13706 13481 13614 13712 13714
subst 13485 13699 13663 13704 13715
subst 13485 13663 13615 13698 13716
subst 13485 13615 13486 13662 13717
subst 13485 13486 13471 13613 13718
= 13479 13705
refl 13476
law 13721
subst 13720 13475 13481 3121 13722
subst 13480 13482 13471 13719 13723
+ 13227 605
+ 851 13725
= 0 13479
+ 13725 851
* 148 783
+ 13729 612
+ 13730 10085
= 13731 0
+ 851 605
+ 13227 13733
+ 13729 13626
+ 13729 0
+ 10085 13736
= 13735 13737
* 288 816
+ 13739 11
+ 13739 0
+ 8 13741
= 13740 13742
all 13743
spec 37 13227 3121
spec 13744 851 13745
spec 13738 605 13746
+ 605 851
+ 13227 13748
+ 612 10085
+ 13729 13750
= 13751 13736
+ 0 612
= 2708 13753
spec 18 605 3121
spec 13754 851 13755
refl 13749
law 13757
subst 13752 13748 13733 13756 13758
+ 13730 0
+ 13729 2708
= 13760 13761
+ 13739 8
+ 13763 0
= 13764 13740
all 13765
spec 26 13227 3121
spec 13766 605 13767
spec 13762 851 13768
subst 13732 13749 13734 13759 13769
subst 13732 13734 13726 13747 13770
+ 13725 3958
+ 13730 10263
= 13773 13760
refl 13772
law 13775
subst 13774 3958 851 10267 13776
= 13478 0
+ 605 13227
spec 13754 13227 13755
= 13478 2708
spec 10204 133 10205
refl 13475
law 13783
subst 13781 9800 13227 13782 13784
subst 13778 13779 13725 13780 13785
subst 13720 13475 13725 13786 13722
subst 13480 13772 13728 13777 13787
subst 13480 13728 13726 13771 13788
subst 13727 13476 13726 13789 13722
+ 851 13227
+ 605 13791
+ 10085 13729
+ 612 13793
= 13794 0
+ 851 13779
+ 612 13729
+ 10085 13797
= 13798 13626
refl 13796
law 13800
subst 13799 13779 13725 13780 13801
+ 612 13626
+ 10085 2708
= 13803 13804
+ 783 11
+ 8 3398
= 13806 13807
all 13808
spec 37 605 3121
spec 13809 851 13810
spec 13805 13227 13811
subst 13795 13796 13726 13802 13812
= 13462 2708
= 13461 0
* 612 6123
* 783 5583
= 13817 0
+ 3958 9800
+ 10263 13477
= 13820 0
+ 851 9800
+ 10085 13477
= 13823 13626
refl 13822
law 13825
subst 13824 9800 13227 13782 13826
+ 0 13477
= 13820 13828
refl 13819
law 13830
subst 13829 3958 851 10267 13831
subst 13821 13822 13791 13827 13832
* 783 28
+ 10263 3015
= 13834 13835
spec 13553 8 13554
spec 13836 133 13837
subst 13818 13819 13791 13833 13838
= 13461 3015
spec 13180 8 13181
refl 13468
law 13842
subst 13840 156 6123 13841 13843
subst 13815 13816 13791 13839 13844
refl 13469
law 13846
subst 13814 13468 13791 13845 13847
subst 13474 13792 13726 13813 13848
subst 13474 13726 13476 13790 13849
subst 13474 13476 13471 13724 13850
mp 13472 13473 13851
intro 13852
mp 13466 13467 13853
intro 13854
mp 13460 3121 13855
intro 13856
gen 13857
mp 13134 3121 13858
intro 13859
dne 13860
mp 13451 3121 13861
intro 13862
gen 13863
mp 13137 3121 13864
intro 13865
dne 13866
mp 13443 3121 13867
intro 13868
gen 13869
mp 2231 3121 13870
intro 13871
dne 13872
mp 13436 3121 13873
intro 13874
gen 13875
mp 2234 3121 13876
intro 13877
dne 13878
intro 13879
intro 13880
gen 13881
gen 13882
gen 13883
gen 13884
mp 2257 13429 13885
intro 13886
+ 133 167
= 1521 13888
imp 13889 95
all 13890
imp 13891 95
= 1521 167
imp 13893 95
all 13894
imp 13895 95
+ 148 8
= 1379 13897
imp 13898 95
all 13899
imp 13900 95
= 1379 148
imp 13902 95
all 13903
imp 13904 95
imp 13901 13905
imp 1383 13906
= 1721 21
imp 13908 95
all 13909
imp 13910 95
imp 13911 9633
imp 1725 13912
all 13913
spec 2212 133 3121
spec 13914 20 13915
spec 13907 169 13916
= 169 169
spec 13894 8 3121
mp 13918 13919 11087
intro 13920
mp 13896 13917 13921
= 347 2214
spec 13890 0 3121
= 2258 0
= 0 13888
refl 2214
law 13927
subst 13926 2214 2215 3121 13928
+ 1 2258
= 0 13930
= 13930 0
+ 1 1156
spec 6 1156 3121
= 13930 5
refl 2215
law 13936
subst 13935 347 1156 8643 13937
subst 13932 13933 1156 13934 13938
subst 13931 2215 1156 13939 13937
subst 13925 1156 2215 13940 8643
subst 13925 2215 2214 13929 13941
mp 13923 13924 13942
intro 13943
mp 13892 13922 13944
mp 2284 3121 13945
intro 13946
gen 13947
mp 2218 3121 13948
intro 13949
dne 13950
mp 351 3121 13951
intro 13952
gen 13953
mp 2221 3121 13954
intro 13955
dne 13956
intro 13957
gen 13958
gen 13959
mp 2225 13887 13960
intro 13961
= 347 4020
imp 13963 95
all 13964
imp 13965 95
= 1521 21
imp 13967 95
all 13968
imp 13969 95
imp 13970 1525
imp 2456 13971
= 1379 21
imp 13973 95
all 13974
imp 13975 95
imp 13976 1383
imp 1485 13977
all 13978
spec 2207 20 3121
spec 13979 0 13980
spec 13972 8 13981
mp 1050 13982 3121
subst 1525 11 16 4089 3121
mp 13966 13983 13984
intro 13985
intro 13986
gen 13987
gen 13988
gen 13989
mp 2213 13962 13990
intro 13991
= 1521 2806
imp 13993 95
all 13994
= 4110 148
imp 13996 95
all 13997
imp 13998 95
spec 108 148 3121
subst 1725 1 20 4215 14000
intro 14001
= 134 1
imp 14003 95
all 14004
imp 14005 95
spec 2125 20 3121
+ 1 148
= 4066 14008
imp 14009 95
all 14010
imp 14011 95
+ 13897 0
= 14013 4027
imp 14014 95
all 14015
imp 14016 95
= 149 1
imp 14018 95
all 14019
imp 14020 95
imp 14017 14021
+ 568 0
= 14023 21
imp 14024 95
all 14025
imp 14026 95
imp 14027 11493
all 14028
spec 187 20 3121
spec 14029 1 14030
spec 14022 133 14031
= 4110 14008
imp 14033 95
all 14034
imp 14035 95
= 4066 4109
imp 14037 95
all 14038
imp 14039 95
+ 6593 0
= 14041 4690
imp 14042 95
all 14043
imp 14044 95
+ 4690 0
= 14046 8
imp 14047 95
all 14048
imp 14049 95
= 14041 8
imp 14051 95
all 14052
imp 14053 95
imp 14050 14054
imp 14045 14055
+ 1 133
+ 288 605
+ 14058 0
= 14059 20
imp 14060 95
all 14061
imp 14062 95
= 14059 8
imp 14064 95
all 14065
imp 14066 95
imp 129 14067
imp 14063 14068
all 14069
spec 146 4048 3121
spec 14070 2806 14071
spec 14056 14057 14072
= 4048 2806
= 4065 0
imp 14075 14054
spec 131 4048 3121
spec 14076 2806 14077
spec 13180 20 13181
refl 2806
law 14080
subst 7294 2806 4048 14079 14081
mp 14074 14078 14082
mp 14040 14073 14083
= 149 14008
imp 14085 95
all 14086
imp 14087 95
= 14046 288
imp 14089 95
all 14090
imp 14091 95
imp 11497 14050
imp 14092 14093
+ 4704 0
= 14095 20
imp 14096 95
all 14097
imp 14098 95
= 14095 8
imp 14100 95
all 14101
imp 14102 95
imp 129 14103
imp 14099 14104
all 14105
spec 146 2806 3121
spec 14106 133 14107
spec 14094 14057 14108
mp 13999 14109 3121
= 133 14057
= 148 0
imp 14112 11497
spec 131 133 3121
spec 14113 14057 14114
= 0 14008
spec 6 133 3121
refl 14057
law 14118
subst 14116 14057 133 14117 14119
mp 14111 14115 14120
mp 14088 14110 14121
mp 14036 14084 14122
mp 14012 14032 14123
mp 14006 14007 14124
mp 936 14002 14125
intro 14126
all 10955
imp 14128 95
= 4110 2226
imp 14130 95
all 14131
imp 14132 95
= 14046 9794
imp 14134 95
all 14135
imp 14136 95
= 10967 8
imp 14138 95
all 14139
imp 14140 95
imp 14141 14050
imp 14137 14142
spec 14106 1521 14107
spec 14143 133 14144
= 2806 1521
= 4109 0
imp 14147 14050
spec 131 2806 3121
spec 14148 1521 14149
= 0 2226
refl 1521
law 14152
subst 14151 1521 2806 3121 14153
mp 14146 14150 14154
mp 14133 14145 14155
all 11031
imp 14157 95
= 9541 9977
imp 14159 95
all 14160
imp 14161 95
= 10967 8408
imp 14163 95
all 14164
imp 14165 95
+ 8408 0
= 14167 8
imp 14168 95
all 14169
imp 14170 95
imp 14171 14141
imp 14166 14172
+ 9800 0
= 14174 20
imp 14175 95
all 14176
imp 14177 95
= 14174 8
imp 14179 95
all 14180
imp 14181 95
imp 129 14182
imp 14178 14183
all 14184
spec 146 1521 3121
spec 14185 2258 14186
spec 14173 133 14187
= 1440 288
imp 14189 95
all 14190
imp 14191 95
= 1675 605
imp 14193 95
all 14194
imp 14195 95
= 10967 9563
imp 14197 95
all 14198
imp 14199 95
imp 129 14200
imp 14196 14201
= 2708 612
imp 14203 95
all 14204
imp 14205 95
+ 10178 0
= 14207 3958
imp 14208 95
all 14209
imp 14210 95
imp 129 14211
imp 14206 14212
all 14213
= 3398 133
imp 14215 95
all 14216
imp 14217 95
+ 10263 0
= 14219 169
imp 14220 95
all 14221
imp 14222 95
imp 129 14223
imp 14218 14224
all 14225
all 14226
spec 178 148 3121
spec 14227 148 14228
spec 14214 0 14229
spec 14202 8 14230
spec 113 148 3121
mp 14192 14231 14232
imp 381 373
spec 227 8 3121
spec 14234 0 14235
mp 221 14236 3121
mp 225 14233 14237
mp 14162 14188 14238
= 9977 0
imp 14240 14171
spec 131 2258 3121
spec 14241 133 14242
mp 10160 14243 3121
mp 14158 14239 14244
mp 14129 14156 14245
mp 13999 14127 14246
mp 9609 3121 14247
intro 14248
= 1721 148
imp 14250 95
all 14251
imp 14252 95
spec 14251 0 3121
= 11876 4109
+ 0 9563
= 14256 4692
= 9563 148
imp 14257 14258
+ 0 10178
= 14260 16
= 10178 8
imp 14261 14262
all 14263
spec 49 1379 3121
spec 14264 133 14265
spec 14259 148 14266
= 12833 0
+ 9977 1379
+ 8408 9563
= 14270 0
* 288 28
* 605 156
= 14273 0
= 14273 1721
refl 14272
law 14276
subst 14275 28 8 3121 14277
subst 14274 2226 4109 3121 14278
= 0 14273
* 605 134
+ 8408 1721
= 14281 14282
* 612 11
+ 3958 2753
= 14284 14285
all 14286
spec 80 288 3121
spec 14287 20 14288
spec 14283 0 14289
subst 14280 14272 14269 14290 14277
subst 14271 14272 4109 14279 14291
= 12833 14256
= 0 8408
refl 9977
law 14295
subst 14294 9977 148 3121 14296
refl 11876
law 14298
subst 14293 148 9977 14297 14299
subst 14268 14269 4109 14292 14300
mp 14255 14267 14301
mp 9606 14254 14302
intro 14303
mp 14253 3121 14304
intro 14305
gen 14306
mp 128 3121 14307
intro 14308
dne 14309
mp 9609 3121 14310
intro 14311
mp 221 14249 14312
intro 14313
dne 14314
mp 9609 3121 14315
intro 14316
gen 14317
mp 13995 3121 14318
intro 14319
dne 14320
mp 2456 3121 14321
intro 14322
gen 14323
mp 350 3121 14324
intro 14325
dne 14326
intro 14327
intro 14328
gen 14329
gen 14330
gen 14331
mp 2208 13992 14332
intro 14333
mp 943 3121 3121
intro 14335
intro 14336
mp 945 3121 14337
intro 14338
dne 14339
mp 377 3121 3121
intro 14341
intro 14342
mp 942 14340 14343
intro 14344
dne 14345
mp 377 3121 14346
mp 945 3121 12884
intro 14348
dne 14349
mp 509 3121 14350
mp 2595 3121 3121
intro 14352
intro 14353
mp 2597 9778 14354
intro 14355
dne 14356
spec 2594 0 14357
mp 590 14358 3121
mp 509 14359 3121
intro 14360
intro 14361
gen 14362
mp 2189 14351 14363
intro 14364
mp 2192 14347 14365
intro 14366
intro 14367
gen 14368
gen 14369
gen 14370
mp 2199 14334 14371
intro 14372
imp 2163 95
all 14374
imp 14375 95
imp 12068 95
all 14377
imp 14378 95
spec 14377 0 3121
imp 2325 12068
imp 2366 12093
all 14382
imp 12184 12119
all 14384
all 14385
spec 2167 133 3121
spec 14386 20 14387
spec 14383 8 14388
spec 14381 0 14389
mp 2141 14390 3121
mp 2163 14380 14391
intro 14392
mp 14379 3121 14393
intro 14394
gen 14395
mp 2143 3121 14396
intro 14397
dne 14398
mp 14376 3121 14399
intro 14400
gen 14401
mp 2146 12625 14402
intro 14403
dne 14404
mp 2184 3121 14405
intro 14406
= 8 8
imp 212 14408
+ 65 20
= 14410 20
imp 14411 95
all 14412
imp 14413 95
imp 14414 95
imp 207 14415
imp 14416 95
imp 338 14417
imp 14418 95
imp 14409 14419
imp 14420 95
spec 2182 8 3121
intro 6862
mp 14409 3121 14423
mp 14418 14424 12685
intro 14425
mp 14421 14422 14426
intro 14427
mp 2184 3121 14428
intro 14429
mp 213 14407 14430
intro 14431
dne 14432
gen 14433
gen 14434
mp 2186 14373 14435
intro 14436
mp 2151 3121 12719
mp 516 3121 12713
spec 2154 8 3121
mp 2140 3121 12199
intro 14441
dne 14442
mp 2138 14440 14443
intro 14444
mp 2156 14439 14445
intro 14446
intro 14447
mp 2160 14438 14448
intro 14449
intro 14450
gen 14451
gen 14452
gen 14453
gen 14454
mp 2168 14437 14455
intro 14456
spec 431 0 3121
mp 338 14458 3121
imp 2489 95
all 14460
imp 14461 95
imp 12003 95
all 14463
imp 14464 95
subst 970 8 214 3121 6862
= 10 189
imp 14467 95
all 14468
imp 14469 95
+ 12430 8
= 14471 148
imp 14472 95
all 14473
imp 14474 95
imp 14475 95
imp 14470 14476
imp 14477 95
imp 14478 95
all 14479
spec 409 0 3121
spec 408 20 14481
+ 12442 0
= 14483 288
imp 14484 95
imp 11666 14485
imp 14486 95
imp 14487 95
all 14488
imp 14489 95
imp 14490 95
all 14491
imp 14492 95
= 10 656
imp 14494 95
all 14495
imp 14496 95
+ 661 0
= 14498 605
imp 14499 95
imp 14497 14500
imp 14501 95
imp 14502 95
all 14503
imp 14504 95
imp 14505 95
all 14506
imp 14507 95
spec 14506 0 3121
imp 679 14473
imp 14510 95
spec 14488 8 3121
mp 679 3121 3121
mp 14472 14513 3121
intro 14514
mp 14511 14512 14515
intro 14516
mp 14490 14509 14517
intro 14518
mp 14508 3121 14519
intro 14520
gen 14521
mp 14474 3121 14522
intro 14523
dne 14524
intro 14525
mp 14475 3121 3121
intro 14527
intro 14528
mp 14477 3121 14529
intro 14530
dne 14531
mp 14475 14526 14532
intro 14533
mp 14470 3121 3121
intro 14535
intro 14536
mp 14477 3121 14537
intro 14538
dne 14539
mp 14470 14534 14540
intro 14541
mp 14478 14542 3121
mp 14493 3121 14543
intro 14544
gen 14545
mp 14480 14482 14546
intro 14547
dne 14548
subst 14465 214 8 14466 14549
mp 14462 3121 14550
intro 14551
gen 14552
mp 217 14459 14553
intro 14554
dne 14555
intro 14556
gen 14557
gen 14558
mp 2150 14457 14559
intro 14560
mp 108 3121 10824
spec 98 0 3121
mp 98 3121 14563
intro 4227
gen 14565
mp 2129 14564 14566
intro 14567
mp 2132 14562 14568
intro 14569
gen 14570
mp 2136 14561 14571
intro 14572
spec 235 0 3121
spec 234 1 14574
mp 2124 14575 3121
mp 118 14576 11512
intro 14577
gen 14578
mp 2126 14573 14579
intro 14580
imp 1761 3346
imp 14582 95
imp 14583 95
all 14584
imp 14585 95
imp 3352 1726
imp 1720 14587
imp 14588 95
imp 14586 14589
imp 14590 95
imp 14591 95
imp 3516 14592
imp 14593 95
imp 14594 95
imp 1747 14595
imp 14596 95
imp 14597 95
all 14598
imp 14599 95
imp 1674 14600
imp 14601 1783
imp 14602 95
imp 14603 212
imp 1034 3489
imp 14605 95
imp 14606 95
all 14607
imp 14608 95
imp 3495 1051
imp 1045 14610
imp 14611 95
imp 14609 14612
imp 14613 95
imp 14614 95
imp 6237 14615
imp 14616 95
imp 14617 95
imp 982 14618
imp 14619 95
imp 14620 95
all 14621
imp 14622 95
imp 976 14623
imp 14624 1069
imp 14625 95
imp 14626 212
all 14627
imp 965 14628
spec 1075 605 3121
spec 14629 133 14630
mp 1949 14631 3121
spec 14604 20 14632
mp 2051 14633 3121
subst 1608 20 1 14634 4015
imp 3272 212
imp 1034 2026
imp 14637 95
imp 14638 95
all 14639
imp 14640 95
imp 2032 1051
imp 1045 14642
imp 14643 95
imp 14641 14644
imp 14645 95
imp 14646 95
imp 3370 14647
imp 14648 95
imp 14649 95
imp 982 14650
imp 14651 95
imp 14652 95
all 14653
imp 14654 95
imp 976 14655
imp 14656 1069
imp 14657 95
imp 14658 212
all 14659
imp 965 14660
spec 1075 148 3121
spec 14661 133 14662
mp 1949 14663 3121
spec 14636 0 14664
mp 2103 14665 3121
subst 125 1 20 14635 14666
mp 970 3121 14667
intro 14668
spec 234 20 14574
imp 1711 2054
imp 14671 95
imp 14672 95
all 14673
imp 14674 95
imp 14675 3258
imp 14676 95
imp 14677 95
imp 2052 14678
imp 14679 95
imp 14680 95
imp 1680 14681
imp 14682 95
imp 14683 95
all 14684
imp 14685 95
imp 1674 14686
imp 14687 1744
imp 14688 95
imp 14603 129
imp 14689 14690
imp 2784 2026
imp 14692 95
imp 14693 95
all 14694
imp 14695 95
imp 14696 3378
imp 14697 95
imp 14698 95
imp 6421 14699
imp 14700 95
imp 14701 95
imp 2770 14702
imp 14703 95
imp 14704 95
all 14705
imp 14706 95
imp 2979 14707
imp 14708 2988
imp 14709 95
imp 2943 3489
imp 14711 95
imp 14712 95
all 14713
imp 14714 95
imp 3495 2794
imp 2700 14716
imp 14717 95
imp 14715 14718
imp 14719 95
imp 14720 95
imp 6237 14721
imp 14722 95
imp 14723 95
imp 2929 14724
imp 14725 95
imp 14726 95
all 14727
imp 14728 95
imp 2979 14729
imp 14730 2993
imp 14731 95
imp 14732 129
imp 14710 14733
all 14734
imp 3487 3346
imp 14736 95
imp 14737 95
all 14738
imp 14739 95
imp 14740 3538
imp 14741 95
imp 14742 95
imp 3344 14743
imp 14744 95
imp 14745 95
imp 3471 14746
imp 14747 95
imp 14748 95
all 14749
imp 14750 95
imp 2707 14751
imp 14752 3512
imp 14753 95
imp 3530 1036
imp 14755 95
imp 14756 95
all 14757
imp 14758 95
imp 14759 4719
imp 14760 95
imp 14761 95
imp 984 14762
imp 14763 95
imp 14764 95
imp 3515 14765
imp 14766 95
imp 14767 95
all 14768
imp 14769 95
imp 2707 14770
imp 14771 3552
imp 14772 95
imp 14773 129
imp 14754 14774
all 14775
all 14776
imp 213 14777
imp 1996 14778
imp 1725 14779
imp 3666 1630
imp 14781 95
imp 14782 95
all 14783
imp 14784 95
imp 14785 3716
imp 14786 95
imp 14787 95
imp 1617 14788
imp 14789 95
imp 14790 95
imp 3650 14791
imp 14792 95
imp 14793 95
all 14794
imp 14795 95
imp 3570 14796
imp 14797 3691
imp 14798 95
imp 3708 1036
imp 14800 95
imp 14801 95
all 14802
imp 14803 95
imp 1046 3629
imp 3622 14805
imp 14806 95
imp 14804 14807
imp 14808 95
imp 14809 95
imp 984 14810
imp 14811 95
imp 14812 95
imp 3694 14813
imp 14814 95
imp 14815 95
all 14816
imp 14817 95
imp 3570 14818
imp 14819 3730
imp 14820 95
imp 14821 129
imp 14799 14822
all 14823
all 14824
imp 213 14825
imp 1663 14826
imp 1080 14827
all 14828
spec 1794 133 3121
spec 14829 148 14830
spec 14780 605 14831
mp 2000 3121 3121
intro 14833
intro 14834
mp 2020 3121 14835
intro 14836
dne 14837
mp 2000 14832 14838
mp 1636 14839 3121
mp 1994 14840 3121
spec 14735 0 14841
spec 14691 20 14842
mp 2103 14843 3121
mp 2051 14844 3121
mp 373 14670 14845
imp 3272 728
imp 1628 1667
all 14848
all 14847
imp 14849 14850
imp 14850 14849
imp 14852 95
imp 14851 14853
imp 1419 377
all 14855
imp 4591 11497
all 14857
imp 14856 14858
imp 14858 14856
imp 14860 95
imp 14859 14861
imp 14862 95
imp 213 14863
imp 1674 14864
imp 1761 377
all 14866
imp 3530 1511
imp 14868 95
imp 14869 95
all 14870
imp 14871 95
imp 937 3450
imp 3448 14873
imp 14874 95
imp 14872 14875
imp 14876 95
imp 14877 95
imp 1510 14878
imp 14879 95
imp 14880 95
imp 3515 14881
imp 14882 95
imp 14883 95
all 14884
imp 14885 95
imp 2707 14886
imp 14887 3552
imp 14888 95
imp 14889 142
all 14890
imp 14867 14891
imp 14891 14867
imp 14893 95
imp 14892 14894
imp 14895 95
imp 213 14896
imp 2979 14897
all 14898
spec 1964 133 3121
spec 14899 20 14900
spec 14865 148 14901
mp 1947 14902 3121
mp 1636 14903 3121
mp 14851 3121 3121
intro 14905
intro 14906
mp 14854 14904 14907
intro 14908
dne 14909
mp 10081 3121 3121
intro 14911
intro 14912
mp 10083 3121 14913
intro 14914
dne 14915
mp 10078 3121 3121
intro 14917
intro 14918
mp 10080 14916 14919
intro 14920
dne 14921
spec 10077 0 14922
imp 1419 3563
imp 14732 11497
all 14925
all 14924
imp 14927 14926
imp 14926 14927
imp 14929 95
imp 14928 14930
imp 3197 377
all 14932
imp 14889 12401
all 14934
imp 14933 14935
imp 14935 14933
imp 14937 95
imp 14936 14938
imp 14939 95
imp 213 14940
imp 2979 14941
imp 2943 377
all 14943
imp 3708 1511
imp 14945 95
imp 14946 95
all 14947
imp 14948 95
imp 937 3629
imp 3622 14950
imp 14951 95
imp 14949 14952
imp 14953 95
imp 14954 95
imp 1510 14955
imp 14956 95
imp 14957 95
imp 3694 14958
imp 14959 95
imp 14960 95
all 14961
imp 14962 95
imp 3570 14963
imp 14964 3730
imp 14965 95
imp 14966 142
all 14967
imp 14944 14968
imp 14968 14944
imp 14970 95
imp 14969 14971
imp 14972 95
imp 213 14973
imp 2707 14974
all 14975
spec 1964 148 3121
spec 14976 133 14977
spec 14942 612 14978
mp 1674 14979 3121
mp 2032 14980 3121
mp 14929 3121 3121
intro 14982
intro 14983
mp 14931 14981 14984
intro 14985
dne 14986
imp 3314 3489
imp 14988 95
imp 14989 95
all 14990
imp 14991 95
imp 14992 14718
imp 14993 95
imp 14994 95
imp 4735 14995
imp 14996 95
imp 14997 95
imp 3277 14998
imp 14999 95
imp 15000 95
all 15001
imp 15002 95
imp 2979 15003
imp 15004 3340
imp 15005 95
imp 3530 3668
imp 15007 95
imp 15008 95
all 15009
imp 15010 95
imp 15011 4815
imp 15012 95
imp 15013 95
imp 5608 15014
imp 15015 95
imp 15016 95
imp 3515 15017
imp 15018 95
imp 15019 95
all 15020
imp 15021 95
imp 2707 15022
imp 15023 3552
imp 15024 95
imp 15025 12406
imp 4831 15026
imp 3666 4913
imp 15028 95
imp 15029 95
all 15030
imp 15031 95
imp 15032 4922
imp 15033 95
imp 15034 95
imp 5080 15035
imp 15036 95
imp 15037 95
imp 3650 15038
imp 15039 95
imp 15040 95
all 15041
imp 15042 95
imp 3570 15043
imp 15044 3691
imp 15045 95
imp 3708 4913
imp 15047 95
imp 15048 95
all 15049
imp 15050 95
imp 15051 4922
imp 15052 95
imp 15053 95
imp 5679 15054
imp 15055 95
imp 15056 95
imp 3694 15057
imp 15058 95
imp 15059 95
all 15060
imp 15061 95
imp 3570 15062
imp 15063 3730
imp 15064 95
imp 15065 125
imp 15046 15066
all 15067
imp 1628 5054
imp 15069 95
imp 15070 95
all 15071
imp 15072 95
imp 5060 1526
imp 1520 15074
imp 15075 95
imp 15073 15076
imp 15077 95
imp 15078 95
imp 5248 15079
imp 15080 95
imp 15081 95
imp 1615 15082
imp 15083 95
imp 15084 95
all 15085
imp 15086 95
imp 1614 15087
imp 15088 1654
imp 15089 95
imp 1322 5054
imp 15091 95
imp 15092 95
all 15093
imp 15094 95
imp 15095 15076
imp 15096 95
imp 15097 95
imp 5750 15098
imp 15099 95
imp 15100 95
imp 1509 15101
imp 15102 95
imp 15103 95
all 15104
imp 15105 95
imp 1614 15106
imp 15107 1984
imp 15108 95
imp 15109 125
imp 15090 15110
all 15111
all 15112
spec 1991 783 3121
spec 15113 288 15114
spec 15068 148 15115
spec 15027 0 15116
mp 15006 15117 3121
mp 14732 15118 3121
subst 12401 148 0 15119 14232
intro 15120
gen 15121
mp 14926 14987 15122
spec 14924 0 15123
mp 1628 15124 3121
mp 2008 14923 15125
imp 1419 2008
imp 2943 3346
imp 15128 95
imp 15129 95
all 15130
imp 15131 95
imp 15132 3355
imp 15133 95
imp 15134 95
imp 3516 15135
imp 15136 95
imp 15137 95
imp 2929 15138
imp 15139 95
imp 15140 95
all 15141
imp 15142 95
imp 2979 15143
imp 15144 2993
imp 15145 95
imp 15146 11497
all 15147
all 15127
imp 15149 15148
imp 15148 15149
imp 15151 95
imp 15150 15152
spec 14942 605 14978
mp 1674 15154 3121
mp 1994 15155 3121
mp 15151 3121 3121
intro 15157
intro 15158
mp 15153 15156 15159
intro 15160
dne 15161
imp 9317 3346
imp 15163 95
imp 15164 95
all 15165
imp 15166 95
imp 15167 3355
imp 15168 95
imp 15169 95
imp 6125 15170
imp 15171 95
imp 15172 95
imp 9303 15173
imp 15174 95
imp 15175 95
all 15176
imp 15177 95
imp 2979 15178
imp 2981 983
imp 15180 95
imp 15179 15181
imp 15182 95
imp 3530 3489
imp 15184 95
imp 15185 95
all 15186
imp 15187 95
imp 15188 3498
imp 15189 95
imp 15190 95
imp 6237 15191
imp 15192 95
imp 15193 95
imp 3515 15194
imp 15195 95
imp 15196 95
all 15197
imp 15198 95
imp 2707 15199
imp 15200 3552
imp 15201 95
imp 15202 14112
imp 4770 15203
imp 5627 125
imp 3693 15205
all 15206
imp 1628 4913
imp 15208 95
imp 15209 95
all 15210
imp 15211 95
imp 4919 1526
imp 1520 15213
imp 15214 95
imp 15212 15215
imp 15216 95
imp 15217 95
imp 5080 15218
imp 15219 95
imp 15220 95
imp 1615 15221
imp 15222 95
imp 15223 95
all 15224
imp 15225 95
imp 1614 15226
imp 15227 1654
imp 15228 95
imp 1322 4913
imp 15230 95
imp 15231 95
all 15232
imp 15233 95
imp 15234 15215
imp 15235 95
imp 15236 95
imp 5679 15237
imp 15238 95
imp 15239 95
imp 1509 15240
imp 15241 95
imp 15242 95
all 15243
imp 15244 95
imp 1614 15245
imp 15246 1984
imp 15247 95
imp 15248 125
imp 15229 15249
all 15250
all 15251
spec 1991 612 3121
spec 15252 288 15253
spec 15207 133 15254
spec 15204 0 15255
mp 15183 15256 3121
mp 15146 15257 3121
subst 12401 133 0 15258 3121
intro 15259
gen 15260
mp 15148 15162 15261
spec 15127 0 15262
mp 1628 15263 3121
mp 2012 15126 15264
intro 15265
gen 15266
mp 14849 14910 15267
spec 14847 0 15268
mp 2103 15269 3121
mp 142 14846 15270
mp 970 3121 15271
intro 15272
mp 1949 14669 15273
intro 15274
dne 15275
intro 15276
mp 2104 3121 15277
imp 1761 2026
imp 15279 95
imp 15280 95
all 15281
imp 15282 95
imp 15283 3233
imp 15284 95
imp 15285 95
imp 3370 15286
imp 15287 95
imp 15288 95
imp 1747 15289
imp 15290 95
imp 15291 95
all 15292
imp 15293 95
imp 1674 15294
imp 15295 1783
imp 15296 95
imp 15297 212
imp 1034 3346
imp 15299 95
imp 15300 95
all 15301
imp 15302 95
imp 3352 1051
imp 1045 15304
imp 15305 95
imp 15303 15306
imp 15307 95
imp 15308 95
imp 3516 15309
imp 15310 95
imp 15311 95
imp 982 15312
imp 15313 95
imp 15314 95
all 15315
imp 15316 95
imp 976 15317
imp 15318 1069
imp 15319 95
imp 15320 212
all 15321
imp 965 15322
spec 1075 288 3121
spec 15323 133 15324
mp 1949 15325 3121
spec 15298 8 15326
mp 2078 15327 3121
subst 970 8 1 15328 6862
subst 125 1 8 15329 14666
mp 958 3121 15330
intro 15331
spec 234 8 14574
imp 15297 129
imp 14689 15334
imp 15146 129
imp 14710 15336
all 15337
spec 14780 288 14831
mp 2004 3121 3121
intro 15340
intro 15341
mp 2017 10750 15342
intro 15343
dne 15344
mp 2004 15339 15345
mp 1636 15346 3121
mp 1996 15347 3121
spec 15338 0 15348
spec 15335 8 15349
mp 2103 15350 3121
mp 2078 15351 3121
mp 225 15333 15352
imp 3272 142
imp 1322 1667
all 15355
all 15354
imp 15356 15357
imp 15357 15356
imp 15359 95
imp 15358 15360
imp 1473 377
all 15362
imp 4591 728
all 15364
imp 15363 15365
imp 15365 15363
imp 15367 95
imp 15366 15368
imp 15369 95
imp 213 15370
imp 1674 15371
spec 14899 8 14900
spec 15372 148 15373
mp 1947 15374 3121
mp 1636 15375 3121
mp 15358 3121 3121
intro 15377
intro 15378
mp 15361 15376 15379
intro 15380
dne 15381
imp 1473 3563
imp 14732 728
all 15384
all 15383
imp 15386 15385
imp 15385 15386
imp 15388 95
imp 15387 15389
imp 1853 377
all 15391
imp 14889 11497
all 15393
imp 15392 15394
imp 15394 15392
imp 15396 95
imp 15395 15397
imp 15398 95
imp 213 15399
imp 2979 15400
spec 14976 20 14977
spec 15401 612 15402
mp 1674 15403 3121
mp 2032 15404 3121
mp 15388 3121 3121
intro 15406
intro 15407
mp 15390 15405 15408
intro 15409
dne 15410
subst 11497 148 0 15119 3121
intro 15412
gen 15413
mp 15385 15411 15414
spec 15383 0 15415
mp 1322 15416 3121
mp 2008 14923 15417
imp 1473 2008
imp 15146 728
all 15420
all 15419
imp 15422 15421
imp 15421 15422
imp 15424 95
imp 15423 15425
spec 15401 605 15402
mp 1674 15427 3121
mp 1994 15428 3121
mp 15424 3121 3121
intro 15430
intro 15431
mp 15426 15429 15432
intro 15433
dne 15434
spec 113 133 3121
subst 11497 133 0 15258 15436
intro 15437
gen 15438
mp 15421 15435 15439
spec 15419 0 15440
mp 1322 15441 3121
mp 2012 15418 15442
intro 15443
gen 15444
mp 15356 15382 15445
spec 15354 0 15446
mp 2103 15447 3121
mp 129 15353 15448
mp 958 3121 15449
intro 15450
mp 1949 15332 15451
intro 15452
dne 15453
intro 15454
mp 2105 15278 15455
intro 15456
intro 15457
imp 4544 213
imp 2032 15459
imp 4554 213
imp 3352 15461
all 15462
spec 950 605 3121
spec 15463 288 15464
spec 15460 148 15465
mp 1994 15466 3121
mp 2021 15467 3121
mp 1636 15458 15468
intro 15469
intro 15470
intro 15471
intro 15472
intro 15473
intro 15474
gen 15475
gen 15476
gen 15477
gen 15478
gen 15479
gen 15480
gen 15481
mp 2121 14581 15482
intro 15483
mp 1983 3121 3121
intro 15485
intro 15486
mp 1985 3121 15487
intro 15488
dne 15489
mp 1652 15490 3121
subst 958 0 1 15491 6586
mp 1653 3121 3121
intro 15493
intro 15494
mp 1655 3121 15495
intro 15496
dne 15497
mp 1652 15498 3121
subst 2367 1 0 15492 15499
mp 125 3121 15500
intro 15501
imp 1419 2081
imp 15503 95
imp 15504 95
all 15505
imp 15506 95
imp 15507 2089
imp 15508 95
imp 15509 95
imp 2714 15510
imp 15511 95
imp 15512 95
imp 2022 15513
imp 15514 95
imp 15515 95
all 15516
imp 15517 95
imp 2100 2367
imp 15518 15519
imp 3269 125
imp 14686 15521
all 15522
imp 2784 1036
imp 15524 95
imp 15525 95
all 15526
imp 15527 95
imp 1046 2794
imp 2700 15529
imp 15530 95
imp 15528 15531
imp 15532 95
imp 15533 95
imp 1446 15534
imp 15535 95
imp 15536 95
imp 2770 15537
imp 15538 95
imp 15539 95
all 15540
imp 15541 95
imp 2943 1036
imp 15543 95
imp 15544 95
all 15545
imp 15546 95
imp 15547 15531
imp 15548 95
imp 15549 95
imp 984 15550
imp 15551 95
imp 15552 95
imp 2929 15553
imp 15554 95
imp 15555 95
all 15556
imp 15557 95
imp 15558 125
imp 15542 15559
all 15560
all 15561
spec 1939 20 3121
spec 15562 133 15563
spec 15523 8 15564
spec 15520 0 15565
mp 1651 3121 3121
intro 15567
intro 15568
mp 1655 3121 15569
intro 15570
dne 15571
mp 1614 15572 3121
mp 1650 15566 15573
mp 1982 3121 3121
intro 15575
intro 15576
mp 1985 3121 15577
intro 15578
dne 15579
mp 1614 15580 3121
mp 1981 15574 15581
mp 125 3121 15582
intro 15583
mp 1652 15502 15584
intro 15585
dne 15586
intro 15587
intro 15588
gen 15589
gen 15590
gen 15591
gen 15592
mp 1992 15484 15593
intro 15594
imp 1780 728
spec 15596 0 3121
mp 1948 3121 3121
intro 15598
intro 15599
mp 1952 3121 15600
intro 15601
dne 15602
mp 1947 15603 3121
mp 1595 15597 15604
intro 15605
gen 15606
intro 15607
imp 1628 377
all 15609
imp 1761 1511
imp 15611 95
imp 15612 95
all 15613
imp 15614 95
imp 937 1726
imp 1720 15616
imp 15617 95
imp 15615 15618
imp 15619 95
imp 15620 95
imp 1510 15621
imp 15622 95
imp 15623 95
imp 1747 15624
imp 15625 95
imp 15626 95
all 15627
imp 15628 95
imp 15629 728
all 15630
imp 15610 15631
imp 15631 15610
imp 15633 95
imp 15632 15634
imp 15635 95
imp 213 15636
imp 1520 15637
imp 1375 377
all 15639
imp 4588 142
all 15641
imp 15640 15642
imp 15642 15640
imp 15644 95
imp 15643 15645
imp 15646 95
imp 213 15647
imp 1344 15648
all 15649
spec 1606 20 3121
spec 15650 8 15651
spec 15638 0 15652
mp 1045 3121 3121
intro 15654
intro 15655
mp 1613 3121 15656
intro 15657
dne 15658
mp 1045 15653 15659
mp 213 15660 3121
mp 1598 3121 3121
intro 15662
intro 15663
mp 1601 15661 15664
intro 15665
dne 15666
mp 1575 15667 3121
mp 1597 15608 15668
intro 15669
mp 1956 3121 15670
mp 1599 3121 3121
intro 15672
intro 15673
mp 1601 15661 15674
intro 15675
dne 15676
imp 1785 95
all 15678
imp 1034 1630
imp 15680 95
imp 15681 95
all 15682
imp 15683 95
imp 1636 1051
imp 1045 15685
imp 15686 95
imp 15684 15687
imp 15688 95
imp 15689 95
imp 1877 15690
imp 15691 95
imp 15692 95
imp 982 15693
imp 15694 95
imp 15695 95
all 15696
imp 15697 95
imp 976 15698
imp 15699 1069
imp 15700 95
imp 15701 95
all 15702
imp 15703 95
spec 1799 8 3121
spec 15704 133 15705
imp 1711 1036
imp 15707 95
imp 15708 95
all 15709
imp 15710 95
imp 15711 1769
imp 15712 95
imp 15713 95
imp 1446 15714
imp 15715 95
imp 15716 95
imp 1680 15717
imp 15718 95
imp 15719 95
all 15720
imp 15721 95
imp 2805 95
all 15723
imp 15724 95
imp 2959 125
imp 15725 15726
imp 7275 95
imp 6944 125
imp 15728 15729
all 15730
imp 3666 1036
imp 15732 95
imp 15733 95
all 15734
imp 15735 95
imp 15736 14807
imp 15737 95
imp 15738 95
imp 1446 15739
imp 15740 95
imp 15741 95
imp 3650 15742
imp 15743 95
imp 15744 95
all 15745
imp 15746 95
imp 14818 125
imp 15747 15748
all 15749
all 15750
spec 1939 148 3121
spec 15751 20 15752
spec 15731 0 15753
spec 15727 8 15754
mp 1781 3121 3121
intro 15756
intro 15757
mp 1784 3121 15758
intro 15759
dne 15760
mp 1674 15761 3121
mp 1780 15755 15762
mp 15722 15763 3121
imp 2995 11497
spec 15765 0 3121
mp 1785 15766 3121
subst 11497 0 8 15764 15767
mp 1425 3121 15768
intro 15769
gen 15770
mp 15679 15706 15771
intro 15772
dne 15773
intro 15774
gen 15775
mp 1597 15677 15776
intro 15777
mp 1957 15671 15778
intro 15779
intro 15780
intro 15781
gen 15782
gen 15783
gen 15784
mp 1965 15595 15785
intro 15786
= 1474 288
imp 15788 95
imp 1853 15789
imp 15790 95
imp 15791 95
all 15792
imp 15793 95
imp 9633 95
imp 1636 15795
imp 1720 15796
imp 15797 95
imp 15794 15798
imp 15799 95
imp 15800 95
imp 1839 15801
imp 15802 95
imp 15803 95
imp 1838 15804
imp 15805 95
= 1156 605
imp 15807 95
imp 9317 15808
imp 15809 95
imp 15810 95
all 15811
imp 15812 95
= 2753 133
imp 15814 95
all 15815
imp 15816 95
imp 15817 95
imp 1996 15818
imp 2700 15819
imp 15820 95
imp 15813 15821
imp 15822 95
imp 15823 95
imp 3077 15824
imp 15825 95
imp 15826 95
imp 9303 15827
imp 15828 95
imp 2745 2081
imp 15830 95
imp 15831 95
all 15832
imp 15833 95
imp 15834 2917
imp 15835 95
imp 15836 95
imp 2714 15837
imp 15838 95
imp 15839 95
imp 2713 15840
imp 15841 95
imp 15842 11187
imp 15829 15843
= 8626 612
imp 15845 95
imp 4749 15846
imp 15847 95
imp 15848 95
all 15849
imp 15850 95
= 3015 148
imp 15852 95
all 15853
imp 15854 95
imp 15855 95
imp 1994 15856
imp 3448 15857
imp 15858 95
imp 15851 15859
imp 15860 95
imp 15861 95
imp 4308 15862
imp 15863 95
imp 15864 95
imp 4734 15865
imp 15866 95
imp 9366 4698
imp 15867 15868
all 15869
imp 2023 1993
imp 4953 7496
imp 15872 95
imp 15873 95
all 15874
imp 15875 95
imp 15876 7509
imp 15877 95
imp 15878 95
imp 15871 15879
imp 15880 95
imp 15881 95
imp 4939 15882
imp 15883 95
imp 9382 11220
imp 15884 15885
all 15886
all 15887
spec 9429 133 9458
spec 15888 8 15889
spec 15870 20 15890
spec 15844 0 15891
mp 15806 15892 3121
mp 1737 15893 3121
mp 11167 3121 15894
intro 15895
gen 15896
mp 1739 3121 15897
intro 15898
dne 15899
mp 40 3121 15900
intro 15901
gen 15902
mp 1917 3121 15903
intro 15904
dne 15905
intro 15906
intro 15907
gen 15908
gen 15909
gen 15910
gen 15911
mp 1940 15787 15912
intro 15913
imp 1679 95
= 11 288
imp 15916 95
all 15917
imp 15918 95
imp 15919 14112
imp 11497 15920
spec 235 133 3121
spec 15921 8 15922
imp 1853 1667
all 15924
imp 15925 1425
imp 1425 15925
imp 15927 95
imp 15926 15928
imp 1761 1629
all 15930
imp 2784 2080
all 15932
imp 9317 2012
all 15934
imp 15935 12397
imp 12397 15935
imp 15937 95
imp 15936 15938
imp 15939 95
imp 2794 15940
imp 15933 15941
imp 1996 15942
imp 2700 15943
imp 3530 2053
all 15945
imp 4749 2008
all 15947
= 1675 20
imp 15949 95
all 15950
imp 15951 95
imp 15948 15952
imp 15952 15948
imp 15954 95
imp 15953 15955
imp 15956 95
imp 3450 15957
imp 15946 15958
imp 1994 15959
imp 3448 15960
all 15961
imp 3708 1376
all 15963
imp 4953 590
all 15965
= 2708 20
imp 15967 95
all 15968
imp 15969 95
imp 15966 15970
imp 15970 15966
imp 15972 95
imp 15971 15973
imp 15974 95
imp 3629 15975
imp 15964 15976
imp 937 15977
imp 3622 15978
all 15979
all 15980
imp 3877 1376
all 15982
imp 3788 590
all 15984
imp 15985 1425
imp 1425 15985
imp 15987 95
imp 15986 15988
imp 15989 95
imp 3803 15990
imp 15983 15991
imp 937 15992
imp 3797 15993
all 15994
all 15995
all 15996
spec 1438 288 3121
spec 15997 133 15998
spec 15981 148 15999
spec 15962 8 16000
spec 15944 0 16001
= 2708 8
imp 16003 95
all 16004
imp 16005 95
imp 16006 95
imp 16007 3085
spec 652 288 3121
spec 16008 57 16009
mp 15915 16010 3121
mp 1720 16002 16011
mp 1636 16012 3121
imp 2925 15933
imp 9366 15946
all 16015
imp 14960 15964
all 16017
all 16018
spec 1542 288 3121
spec 16019 148 16020
spec 16016 8 16021
spec 16014 0 16022
mp 1890 16023 3121
mp 15931 16013 16024
imp 2925 2916
imp 9366 6913
all 16027
imp 14960 14951
all 16029
all 16030
spec 1547 288 3121
spec 16031 148 16032
spec 16028 8 16033
spec 16026 0 16034
mp 1890 16035 3121
mp 1720 16036 16011
mp 1636 16037 3121
mp 1726 16025 16038
mp 15926 3121 3121
intro 16040
intro 16041
mp 15929 16039 16042
intro 16043
dne 16044
imp 9330 15935
imp 3530 2008
all 16047
imp 9366 16048
all 16049
imp 3708 590
all 16051
imp 14960 16052
all 16053
all 16054
spec 1806 288 3121
spec 16055 148 16056
spec 16050 133 16057
spec 16046 20 16058
mp 1876 16059 3121
mp 15925 16045 16060
mp 1425 15923 16061
imp 1761 1667
all 16063
imp 16064 11572
imp 11572 16064
imp 16066 95
imp 16065 16067
imp 1853 1854
all 16069
imp 9317 2080
all 16071
imp 2784 2012
all 16073
imp 16074 12393
imp 12393 16074
imp 16076 95
imp 16075 16077
imp 16078 95
imp 2794 16079
imp 16072 16080
imp 1996 16081
imp 2700 16082
imp 3436 2008
all 16084
imp 16085 1425
imp 1425 16085
imp 16087 95
imp 16086 16088
imp 16089 95
imp 3450 16090
imp 15946 16091
imp 1994 16092
imp 3448 16093
all 16094
imp 7494 590
all 16096
imp 16097 11493
imp 11493 16097
imp 16099 95
imp 16098 16100
imp 16101 95
imp 3629 16102
imp 15964 16103
imp 937 16104
imp 3622 16105
all 16106
all 16107
spec 15997 8 15998
spec 16108 148 16109
spec 16095 133 16110
spec 16083 20 16111
mp 1720 16112 16011
mp 1636 16113 3121
imp 9330 16072
spec 16016 133 16021
spec 16115 20 16116
mp 1876 16117 3121
mp 16070 16114 16118
imp 9330 2916
spec 16028 133 16033
spec 16120 20 16121
mp 1876 16122 3121
mp 1720 16123 16011
mp 1636 16124 3121
mp 1865 16119 16125
mp 16065 3121 3121
intro 16127
intro 16128
mp 16068 16126 16129
intro 16130
dne 16131
imp 2925 16074
spec 16050 8 16057
spec 16133 0 16134
mp 1890 16135 3121
mp 16064 16132 16136
mp 11572 16062 16137
mp 1891 3121 16138
intro 16139
imp 2784 1811
imp 16141 95
imp 16142 95
all 16143
imp 16144 95
imp 1817 2794
imp 2700 16146
imp 16147 95
imp 16145 16148
imp 16149 95
imp 16150 95
imp 4396 16151
imp 16152 95
imp 16153 95
imp 2770 16154
imp 16155 95
imp 16156 936
imp 3530 1811
imp 16158 95
imp 16159 95
all 16160
imp 16161 95
imp 1817 3450
imp 3448 16163
imp 16164 95
imp 16162 16165
imp 16166 95
imp 16167 95
imp 1809 16168
imp 16169 95
imp 16170 95
imp 3515 16171
imp 16172 95
imp 16173 981
all 16174
spec 1831 288 3121
spec 16175 8 16176
spec 16157 0 16177
imp 212 936
= 1474 8
imp 16180 95
imp 2784 16181
imp 16182 95
imp 16183 95
all 16184
imp 16185 95
imp 213 2758
imp 2700 16187
imp 16188 95
imp 16186 16189
imp 16190 95
imp 16191 95
imp 16179 16192
imp 16193 95
imp 16194 95
imp 2770 16195
imp 16196 95
subst 16197 148 1 3121 3121
mp 4246 16178 16198
subst 970 8 1 16199 6862
imp 10817 95
imp 1853 16201
imp 16202 95
imp 16203 95
all 16204
imp 16205 95
imp 1817 1865
imp 1720 16207
imp 16208 95
imp 16206 16209
imp 16210 95
imp 16211 95
imp 4169 16212
imp 16213 95
imp 16214 95
imp 1838 16215
imp 16216 95
imp 1808 1616
imp 9317 1811
imp 16219 95
imp 16220 95
all 16221
imp 16222 95
imp 16223 16148
imp 16224 95
imp 16225 95
imp 16218 16226
imp 16227 95
imp 16228 95
imp 9303 16229
imp 16230 95
imp 16231 1616
spec 16175 133 16176
spec 16232 20 16233
imp 212 1616
= 8626 8
imp 16236 95
imp 9317 16237
imp 16238 95
imp 16239 95
all 16240
imp 16241 95
= 2753 148
imp 16243 95
all 16244
imp 16245 95
imp 16246 95
imp 213 16247
imp 2700 16248
imp 16249 95
imp 16242 16250
imp 16251 95
imp 16252 95
imp 16235 16253
imp 16254 95
imp 16255 95
imp 9303 16256
imp 16257 95
subst 16258 148 1 3121 3121
mp 16217 16234 16259
subst 14112 1 8 16200 16260
mp 1891 3121 16261
intro 16262
mp 1636 16140 16263
intro 16264
dne 16265
mp 1891 3121 16266
intro 16267
imp 2925 2770
imp 9366 3515
all 16270
imp 14960 3694
all 16272
all 16273
spec 1836 288 3121
spec 16274 148 16275
spec 16271 8 16276
spec 16269 0 16277
mp 1890 16278 3121
mp 1679 16279 3121
subst 970 8 1 16280 6862
imp 9330 9303
spec 16271 133 16276
spec 16282 20 16283
mp 1876 16284 3121
mp 1679 16285 3121
subst 14112 1 8 16281 16286
mp 1891 3121 16287
intro 16288
mp 15915 16268 16289
intro 16290
dne 16291
intro 16292
intro 16293
gen 16294
gen 16295
gen 16296
gen 16297
gen 16298
gen 16299
mp 1899 15914 16300
intro 16301
mp 1508 3121 3121
intro 16303
mp 1528 3121 3121
intro 16305
intro 16306
mp 1530 3121 16307
intro 16308
dne 16309
mp 1528 16304 16310
intro 16311
mp 1516 3121 3121
intro 16313
intro 16314
mp 1530 3121 16315
intro 16316
dne 16317
mp 1516 16312 16318
intro 16319
mp 1531 3121 3121
intro 16321
intro 16322
mp 1533 3121 16323
intro 16324
dne 16325
mp 1531 16320 16326
intro 16327
mp 1533 3121 11333
intro 16329
dne 16330
mp 1510 16328 16331
intro 16332
mp 1534 3121 3121
intro 16334
intro 16335
mp 1536 3121 16336
intro 16337
dne 16338
mp 1534 16333 16339
intro 16340
mp 1509 3121 3121
intro 16342
intro 16343
mp 1536 3121 16344
intro 16345
dne 16346
mp 1509 16341 16347
intro 16348
mp 1537 16349 3121
intro 16350
intro 16351
gen 16352
gen 16353
gen 16354
gen 16355
mp 1837 16302 16356
intro 16357
mp 1808 3121 4500
intro 16359
mp 1819 3121 3121
intro 16361
intro 16362
mp 1821 3121 16363
intro 16364
dne 16365
mp 1819 16360 16366
intro 16367
mp 1816 3121 3121
intro 16369
intro 16370
mp 1821 3121 16371
intro 16372
dne 16373
mp 1816 16368 16374
intro 16375
mp 1822 3121 3121
intro 16377
intro 16378
mp 1824 3121 16379
intro 16380
dne 16381
mp 1822 16376 16382
intro 16383
mp 1809 3121 3121
intro 16385
intro 16386
mp 1824 3121 16387
intro 16388
dne 16389
mp 1809 16384 16390
intro 16391
mp 1825 3121 3121
intro 16393
intro 16394
mp 1827 3121 16395
intro 16396
dne 16397
mp 1825 16392 16398
intro 16399
mp 982 3121 3121
intro 16401
intro 16402
mp 1827 3121 16403
intro 16404
dne 16405
mp 982 16400 16406
intro 16407
mp 1828 16408 3121
intro 16409
gen 16410
gen 16411
gen 16412
mp 1832 16358 16413
intro 16414
spec 588 8 3121
imp 1473 1475
imp 1876 16417
imp 9317 2747
imp 16419 95
imp 16420 95
all 16421
imp 16422 95
imp 16423 2761
imp 16424 95
imp 16425 95
imp 3077 16426
imp 16427 95
imp 16428 95
imp 9303 16429
imp 16430 95
imp 1853 1629
imp 16431 16432
all 16433
imp 3487 7461
imp 16435 95
imp 16436 95
all 16437
imp 16438 95
imp 16439 7470
imp 16440 95
imp 16441 95
imp 2052 16442
imp 16443 95
imp 16444 95
imp 3471 16445
imp 16446 95
imp 2943 2080
imp 16447 16448
all 16449
all 16450
imp 3666 1476
imp 16452 95
imp 16453 95
all 16454
imp 16455 95
= 3624 20
imp 16457 95
all 16458
imp 16459 95
imp 16460 95
imp 1046 16461
imp 3622 16462
imp 16463 95
imp 16456 16464
imp 16465 95
imp 16466 95
imp 1446 16467
imp 16468 95
imp 16469 95
imp 3650 16470
imp 16471 95
imp 3530 1376
imp 16472 16473
all 16474
all 16475
all 16476
spec 1503 148 3121
spec 16477 133 16478
spec 16451 20 16479
spec 16434 8 16480
spec 16418 0 16481
mp 1497 16482 3121
mp 1322 16483 3121
mp 1376 16416 16484
intro 16485
intro 16486
gen 16487
intro 16488
gen 16489
gen 16490
gen 16491
gen 16492
mp 1807 16415 16493
intro 16494
= 28 57
imp 16496 95
all 16497
imp 16498 95
imp 16499 1808
imp 936 1808
imp 272 866
all 16502
all 16503
imp 16504 1117
imp 16505 95
imp 16506 95
imp 268 16507
imp 16508 95
imp 16509 95
all 16510
imp 16511 95
imp 16512 95
all 16513
imp 16514 95
imp 16515 1511
imp 16516 95
imp 16517 95
all 16518
imp 16519 95
imp 1080 95
imp 937 16521
imp 969 16522
imp 16523 95
imp 16520 16524
imp 16525 95
imp 16526 95
imp 16501 16527
imp 16528 95
imp 16529 95
imp 16500 16530
imp 16531 95
imp 16532 95
all 16533
imp 16534 95
imp 964 16535
imp 965 1808
imp 16537 95
imp 16536 16538
imp 16539 95
spec 1796 1 3121
mp 964 3121 3121
intro 16542
dne 16543
intro 16544
mp 16536 3121 16545
mp 16537 16546 4501
intro 16547
mp 16540 16541 16548
intro 16549
mp 1798 3121 16550
intro 16551
imp 1065 95
all 16553
spec 1572 0 3121
spec 1571 8 16555
imp 1986 95
all 16557
imp 16558 95
spec 16557 0 3121
mp 1066 3121 4227
mp 976 3121 3121
intro 16562
dne 16563
intro 16564
mp 1068 16561 16565
intro 16566
mp 1071 16560 16567
intro 16568
mp 16559 3121 16569
intro 16570
gen 16571
mp 16554 16556 16572
intro 16573
dne 16574
mp 1798 3121 16575
intro 16576
mp 965 16552 16577
intro 16578
dne 16579
gen 16580
gen 16581
mp 1800 16495 16582
intro 16583
imp 1595 95
all 16585
imp 16586 95
spec 1572 8 3121
spec 16587 0 16588
imp 1934 95
all 16590
imp 16591 95
imp 2628 95
all 16593
imp 16594 95
spec 16593 8 3121
spec 1916 0 3121
mp 1537 16597 3121
intro 16598
mp 1918 16596 16599
intro 16600
mp 16595 3121 16601
intro 16602
gen 16603
mp 1567 3121 16604
intro 16605
dne 16606
mp 16592 3121 16607
intro 16608
gen 16609
mp 1570 16589 16610
intro 16611
dne 16612
gen 16613
gen 16614
mp 1573 16584 16615
intro 16616
spec 4128 0 4129
mp 1782 3121 3121
intro 16619
intro 16620
mp 1784 3121 16621
intro 16622
dne 16623
mp 1742 16624 3121
subst 958 0 1 16625 6586
mp 1743 3121 3121
intro 16627
intro 16628
mp 1745 3121 16629
intro 16630
dne 16631
mp 1742 16632 3121
subst 2367 1 0 16626 16633
mp 125 16618 16634
mp 129 3121 16635
intro 16636
imp 2959 142
imp 1375 590
all 16639
all 16638
imp 16640 16641
imp 16641 16640
imp 16643 95
imp 16642 16644
imp 1711 377
all 16646
imp 14886 728
all 16648
imp 16647 16649
imp 16649 16647
imp 16651 95
imp 16650 16652
imp 16653 95
imp 213 16654
imp 1720 16655
imp 14963 142
all 16657
imp 14944 16658
imp 16658 14944
imp 16660 95
imp 16659 16661
imp 16662 95
imp 213 16663
imp 2700 16664
all 16665
spec 1606 148 3121
spec 16666 8 16667
spec 16656 20 16668
mp 1344 3121 3121
intro 16670
intro 16671
mp 1673 3121 16672
intro 16673
dne 16674
mp 1344 16669 16675
mp 937 16676 3121
mp 16642 3121 3121
intro 16678
intro 16679
mp 16645 16677 16680
intro 16681
dne 16682
imp 9702 9619
spec 1084 0 3121
spec 1083 148 16685
spec 16684 133 16686
imp 15842 95
all 16688
imp 16689 95
imp 2979 16690
imp 16691 2983
imp 16692 95
imp 6139 2054
imp 16694 95
imp 16695 95
all 16696
imp 16697 95
imp 16698 6914
imp 16699 95
imp 16700 95
imp 8809 16701
imp 16702 95
imp 16703 95
imp 6124 16704
imp 16705 95
imp 16706 95
all 16707
imp 16708 95
imp 2707 16709
imp 16710 6158
imp 16711 95
imp 1711 1667
imp 16712 16713
imp 3570 7001
imp 16715 3691
imp 16716 95
imp 776 2731
all 16718
all 16719
imp 16720 870
imp 16721 95
imp 16722 95
imp 268 16723
imp 16724 95
imp 16725 95
all 16726
imp 16727 95
imp 16728 95
all 16729
imp 16730 95
imp 16731 2012
imp 16717 16732
all 16733
imp 1628 3346
imp 16735 95
imp 16736 95
all 16737
imp 16738 95
imp 3352 1526
imp 1520 16740
imp 16741 95
imp 16739 16742
imp 16743 95
imp 16744 95
imp 3344 16745
imp 16746 95
imp 16747 95
imp 1615 16748
imp 16749 95
imp 16750 95
all 16751
imp 16752 95
imp 1614 16753
imp 16754 1654
imp 16755 95
imp 881 2008
imp 16756 16757
all 16758
all 16759
spec 1661 148 3121
spec 16760 288 16761
spec 16734 20 16762
spec 16714 0 16763
mp 16693 16764 3121
mp 1375 16765 3121
mp 461 16687 16766
mp 13905 16767 3121
intro 16768
gen 16769
mp 16640 16683 16770
spec 16638 0 16771
mp 1780 16772 15762
mp 129 3121 16773
intro 16774
mp 1742 16637 16775
intro 16776
dne 16777
intro 16778
intro 16779
gen 16780
gen 16781
intro 16782
intro 16783
intro 16784
gen 16785
gen 16786
gen 16787
mp 1795 16617 16788
intro 16789
imp 272 1004
all 16791
all 16792
imp 16793 1117
imp 16794 95
imp 16795 95
imp 268 16796
imp 16797 95
imp 16798 95
all 16799
imp 16800 95
imp 16801 95
all 16802
imp 16803 95
imp 16804 956
spec 1130 20 3121
spec 16805 0 16806
imp 604 1004
all 16808
all 16809
s 12442
= 655 16811
imp 16812 95
all 16813
imp 16814 95
* 0 16811
+ 16816 148
= 20 16817
imp 16818 95
all 16819
imp 16820 95
imp 16821 95
imp 16815 16822
imp 16823 95
imp 16824 95
imp 16810 16825
imp 16826 95
imp 16827 95
imp 268 16828
imp 16829 95
imp 16830 95
all 16831
imp 16832 95
imp 16833 95
all 16834
imp 16835 95
subst 16836 8 1 15499 3121
mp 16515 16807 16837
subst 958 0 57 16838 6586
spec 103 133 3121
subst 461 57 0 16839 16840
mp 590 3121 16841
intro 16842
spec 12830 0 3121
imp 1419 2747
imp 16845 95
imp 16846 95
all 16847
imp 16848 95
imp 1996 1486
imp 1344 16850
imp 16851 95
imp 16849 16852
imp 16853 95
imp 16854 95
imp 2714 16855
imp 16856 95
imp 16857 95
imp 2022 16858
imp 16859 95
imp 1628 1629
imp 16860 16861
imp 3197 7461
imp 16863 95
imp 16864 95
all 16865
imp 16866 95
imp 1994 15795
imp 1720 16868
imp 16869 95
imp 16867 16870
imp 16871 95
imp 16872 95
imp 8809 16873
imp 16874 95
imp 16875 95
imp 3160 16876
imp 16877 95
imp 1419 2080
imp 16878 16879
all 16880
= 1474 783
imp 16882 95
imp 2784 16883
imp 16884 95
imp 16885 95
all 16886
imp 16887 95
imp 2032 2758
imp 2700 16889
imp 16890 95
imp 16888 16891
imp 16892 95
imp 16893 95
imp 6421 16894
imp 16895 95
imp 16896 95
imp 2770 16897
imp 16898 95
imp 1761 2053
imp 16899 16900
all 16901
all 16902
imp 3487 1476
imp 16904 95
imp 16905 95
all 16906
imp 16907 95
imp 1046 7467
imp 3448 16909
imp 16910 95
imp 16908 16911
imp 16912 95
imp 16913 95
imp 1446 16914
imp 16915 95
imp 16916 95
imp 3471 16917
imp 16918 95
imp 2943 1376
imp 16919 16920
all 16921
all 16922
all 16923
spec 1503 133 3121
spec 16924 148 16925
spec 16903 20 16926
spec 16881 0 16927
spec 16862 8 16928
mp 1647 16929 3121
mp 1191 16930 3121
mp 587 16844 16931
intro 16932
mp 12832 3121 16933
intro 16934
gen 16935
mp 1649 15573 16936
intro 16937
dne 16938
mp 590 3121 16939
intro 16940
mp 1652 16843 16941
intro 16942
dne 16943
intro 16944
intro 16945
gen 16946
gen 16947
gen 16948
gen 16949
mp 1662 16790 16950
intro 16951
imp 1711 1035
all 16953
imp 3197 461
all 16955
imp 16956 12397
imp 12397 16956
imp 16958 95
imp 16957 16959
imp 16960 95
imp 1726 16961
imp 16954 16962
imp 1046 16963
imp 1720 16964
imp 2943 1629
all 16966
imp 3314 1667
all 16968
imp 16969 15952
imp 15952 16969
imp 16971 95
imp 16970 16972
imp 16973 95
imp 2794 16974
imp 16967 16975
imp 1636 16976
imp 2700 16977
all 16978
all 16473
imp 4807 590
all 16981
imp 16982 15970
imp 15970 16982
imp 16984 95
imp 16983 16985
imp 16986 95
imp 3450 16987
imp 16980 16988
imp 937 16989
imp 3448 16990
all 16991
all 16992
imp 3610 590
all 16994
imp 16995 1425
imp 1425 16995
imp 16997 95
imp 16996 16998
imp 16999 95
imp 3629 17000
imp 15964 17001
imp 937 17002
imp 3622 17003
all 17004
all 17005
all 17006
spec 1438 148 3121
spec 17007 133 17008
spec 16993 20 17009
spec 16979 8 17010
spec 16965 0 17011
mp 1344 17012 3121
mp 937 17013 3121
imp 15719 16954
imp 2956 16967
all 17016
imp 14883 16980
all 17018
all 17019
spec 1542 148 3121
spec 17020 20 17021
spec 17017 8 17022
spec 17015 0 17023
mp 1592 17024 3121
mp 1378 17014 17025
imp 15719 1768
imp 2956 2796
all 17028
imp 14883 14874
all 17030
all 17031
spec 1547 148 3121
spec 17032 20 17033
spec 17029 8 17034
spec 17027 0 17035
mp 1592 17036 3121
mp 1344 17037 3121
mp 937 17038 3121
mp 1384 17026 17039
mp 1426 3121 3121
intro 17041
intro 17042
mp 1429 17040 17043
intro 17044
dne 17045
mp 1421 17046 3121
mp 1425 3121 17047
intro 17048
gen 17049
mp 1594 3121 17050
intro 17051
dne 17052
intro 17053
gen 17054
intro 17055
mp 1598 3121 17056
imp 15629 95
all 17058
imp 17059 95
spec 1572 20 3121
spec 17060 0 17061
imp 1628 509
all 17063
mp 1427 3121 3121
intro 17065
intro 17066
mp 1429 17040 17067
intro 17068
dne 17069
imp 2959 11497
spec 17071 8 3121
spec 15720 0 3121
mp 1592 17073 3121
intro 17074
mp 15722 17072 17075
mp 1425 17070 17076
mp 1421 3121 17077
intro 17078
gen 17079
mp 1594 3121 17080
intro 17081
dne 17082
mp 17064 3121 17083
intro 17084
gen 17085
mp 16586 17062 17086
intro 17087
dne 17088
intro 17089
mp 1599 17057 17090
intro 17091
intro 17092
intro 17093
gen 17094
gen 17095
gen 17096
mp 1607 16952 17097
intro 17098
imp 472 16587
all 17100
all 17101
= 10 9
imp 17103 95
all 17104
imp 17105 95
imp 14470 16587
imp 472 17060
all 17108
spec 17109 214 3121
spec 17107 0 17110
spec 113 214 3121
mp 17106 17111 17112
gen 17113
intro 17114
all 17107
imp 17101 17116
all 17117
imp 2568 1571
all 17119
ind 17101
spec 202 0 3121
imp 118 207
imp 272 17123
spec 11685 1 11686
spec 17124 0 17125
mp 2568 17126 3121
mp 118 17127 11512
mp 201 17122 17128
intro 17129
dne 17130
intro 17131
gen 17132
mp 17120 17121 17133
imp 980 95
imp 1508 1808
imp 272 1213
all 17137
all 17138
imp 17139 1117
imp 17140 95
imp 17141 95
imp 268 17142
imp 17143 95
imp 17144 95
all 17145
imp 17146 95
imp 17147 95
all 17148
imp 17149 95
imp 17150 3921
imp 17151 95
imp 17152 95
all 17153
imp 17154 95
imp 1663 1526
imp 1520 17156
imp 17157 95
imp 17155 17158
imp 17159 95
imp 17160 95
imp 4428 17161
imp 17162 95
imp 17163 95
imp 17136 17164
imp 17165 95
imp 17166 95
all 17167
imp 17168 95
spec 16585 1 3121
imp 980 1808
= 70 8
imp 17172 95
imp 16804 17173
imp 17174 95
imp 17175 95
all 17176
imp 17177 95
imp 213 1051
imp 1045 17179
imp 17180 95
imp 17178 17181
imp 17182 95
imp 17183 95
imp 12665 17184
imp 17185 95
imp 17186 95
imp 17171 17187
imp 17188 95
spec 17167 0 3121
mp 17171 3121 4501
imp 16504 312
imp 17192 95
imp 17193 95
imp 268 17194
imp 17195 95
imp 17196 95
all 17197
imp 17198 95
imp 17199 95
all 17200
imp 17201 95
imp 62 95
imp 17202 17203
imp 17204 95
spec 17176 57 3121
spec 323 20 3121
mp 17202 3121 17207
spec 62 0 3121
mp 62 17208 17209
intro 17210
mp 17205 17206 17211
intro 17212
mp 17178 3121 17213
mp 17180 17214 14565
intro 17215
mp 17183 12679 17216
intro 17217
mp 17186 17191 17218
intro 17219
mp 17189 17190 17220
intro 17221
mp 17169 17170 17222
intro 17223
mp 16587 3121 17224
intro 17225
imp 1780 95
all 17227
imp 17228 95
imp 4588 95
all 17230
imp 17231 95
imp 516 17232
spec 17233 0 3121
+ 255 0
= 17235 20
imp 17236 95
all 17237
imp 17238 95
= 10 255
imp 17240 95
all 17241
imp 17242 95
* 57 20
s 17244
= 190 17245
imp 17246 95
all 17247
imp 17248 95
+ 17245 0
= 17250 8
imp 17251 95
all 17252
imp 17253 95
imp 17254 207
imp 17249 17255
s 61
spec 11685 17257 11686
spec 17256 8 17258
= 214 17257
= 9 0
imp 17261 207
spec 131 214 3121
spec 17262 17257 17263
= 0 255
= 255 0
+ 0 57
spec 18 0 3121
spec 17 57 17268
+ 8 57
= 0 17270
= 17270 0
s 2
s 4212
= 17274 214
add0 0
law 17276
refl 17273
law 17278
subst 17275 2 0 17277 17279
addS 0 1
law 17281
subst 17272 17273 214 17280 17282
refl 17267
law 17284
subst 17271 17267 214 17283 17285
= 255 214
refl 17257
law 17288
subst 17287 61 0 17209 17289
subst 17266 214 17267 17286 17290
subst 17266 17267 325 17269 17291
subst 17265 17257 325 17292 17289
subst 17261 17267 325 17269 17286
subst 17261 325 17257 17293 17294
mp 17260 17264 17295
mp 17243 17259 17296
= 2362 20
imp 17298 95
all 17299
imp 17300 95
= 17235 2258
imp 17302 95
all 17303
imp 17304 95
= 17250 9977
imp 17306 95
all 17307
imp 17308 95
= 11029 8
imp 17310 95
all 17311
imp 17312 95
imp 17313 17254
imp 17309 17314
* 57 133
s 17316
+ 17317 0
= 17318 20
imp 17319 95
all 17320
imp 17321 95
= 17318 8
imp 17323 95
all 17324
imp 17325 95
imp 129 17326
imp 17322 17327
all 17328
spec 146 17257 3121
spec 17329 347 17330
spec 17315 8 17331
= 17250 2226
imp 17333 95
all 17334
imp 17335 95
imp 129 17336
imp 334 17337
imp 1344 17338
= 17250 9563
imp 17340 95
all 17341
imp 17342 95
imp 129 17343
imp 334 17344
imp 1720 17345
all 17346
= 17250 169
imp 17348 95
all 17349
imp 17350 95
imp 129 17351
imp 334 17352
imp 1045 17353
all 17354
all 17355
spec 1564 57 3121
spec 17356 133 17357
spec 17347 0 17358
spec 17339 0 17359
imp 1508 95
imp 11497 95
imp 17362 2361
spec 652 133 3121
spec 17363 57 17364
mp 17361 17365 3121
mp 1520 17360 17366
mul0 133
law 17368
subst 10534 1 0 11456 17369
subst 2367 347 1 17370 10774
mp 981 3121 17371
intro 17372
mp 212 17373 11514
intro 17374
mp 6637 11513 17375
mp 338 17367 17376
spec 113 0 3121
mp 113 17377 17378
mp 17305 17332 17379
imp 13925 17313
spec 131 347 3121
spec 17381 8 17382
mp 1047 17383 3121
mp 17301 17380 17384
mp 17239 17297 17385
mp 472 17234 17386
imp 2959 95
all 17388
imp 17389 95
imp 6944 95
all 17391
imp 17392 95
imp 7020 95
all 17394
imp 17395 95
= 392 1
imp 3402 17397
imp 1995 17397
= 190 3287
imp 17400 95
all 17401
imp 17402 95
imp 17403 3422
all 17404
all 17405
s 1392
* 17407 8
s 17408
= 758 17409
imp 17410 95
all 17411
imp 17412 95
* 0 17409
+ 17414 133
= 20 17415
imp 17416 95
all 17417
imp 17418 95
imp 17419 95
imp 17413 17420
imp 17421 95
imp 17422 95
imp 17406 17423
imp 17424 95
imp 17425 95
imp 268 17426
imp 17427 95
imp 17428 95
all 17429
imp 17430 95
imp 17431 95
all 17432
imp 17433 95
imp 17434 2081
imp 17435 95
imp 17436 95
all 17437
imp 17438 95
imp 17439 6933
imp 17440 95
imp 17441 95
imp 17399 17442
imp 17443 95
imp 17444 95
imp 17398 17445
imp 17446 95
imp 17447 95
all 17448
imp 17449 95
spec 17394 189 3121
= 189 1
imp 2712 17452
imp 1616 17452
= 190 3170
imp 17455 95
all 17456
imp 17457 95
imp 17458 2731
all 17459
all 17460
s 882
* 17462 8
s 17463
= 758 17464
imp 17465 95
all 17466
imp 17467 95
* 0 17464
+ 17469 133
= 20 17470
imp 17471 95
all 17472
imp 17473 95
imp 17474 95
imp 17468 17475
imp 17476 95
imp 17477 95
imp 17461 17478
imp 17479 95
imp 17480 95
imp 268 17481
imp 17482 95
imp 17483 95
all 17484
imp 17485 95
imp 17486 95
all 17487
imp 17488 95
imp 17489 15789
imp 17490 95
imp 17491 95
all 17492
imp 17493 95
imp 1636 2758
imp 2700 17495
imp 17496 95
imp 17494 17497
imp 17498 95
imp 17499 95
imp 17454 17500
imp 17501 95
imp 17502 95
imp 17453 17503
imp 17504 95
spec 17448 8 3121
mp 2712 3121 3121
intro 17507
dne 17508
intro 17509
mp 17453 3121 17510
mp 1616 3121 3121
intro 17512
dne 17513
intro 17514
mp 17454 3121 17515
= 190 1392
imp 17517 95
all 17518
imp 17519 95
imp 17520 1697
all 17521
all 17522
s 13635
+ 17524 0
s 656
* 17526 8
s 17527
= 17525 17528
imp 17529 95
all 17530
imp 17531 95
* 0 17528
+ 17533 13635
= 20 17534
imp 17535 95
all 17536
imp 17537 95
imp 17538 95
imp 17532 17539
imp 17540 95
imp 17541 95
imp 17523 17542
imp 17543 95
imp 17544 95
imp 268 17545
imp 17546 95
imp 17547 95
all 17548
imp 17549 95
imp 17550 95
all 17551
imp 17552 95
* 9906 8
= 17554 148
imp 17555 95
imp 17553 17556
imp 17557 95
spec 17492 9906 3121
* 133 1345
s 17560
+ 17561 0
= 17562 17464
imp 17563 95
all 17564
imp 17565 95
+ 17469 17560
= 20 17567
imp 17568 95
all 17569
imp 17570 95
imp 17571 95
imp 17566 17572
imp 17573 95
imp 17574 95
imp 17461 17575
imp 17576 95
imp 17577 95
imp 268 17578
imp 17579 95
imp 17580 95
all 17581
imp 17582 95
imp 17583 95
all 17584
imp 17585 95
imp 2784 17586
imp 776 3422
all 17588
all 17589
imp 17590 870
imp 17591 95
imp 17592 95
imp 268 17593
imp 17594 95
imp 17595 95
all 17596
imp 17597 95
imp 17598 95
all 17599
imp 17600 95
imp 886 3422
all 17602
all 17603
* 133 1681
s 17605
+ 17606 0
= 17607 895
imp 17608 95
all 17609
imp 17610 95
+ 900 17605
= 20 17612
imp 17613 95
all 17614
imp 17615 95
imp 17616 95
imp 17611 17617
imp 17618 95
imp 17619 95
imp 17604 17620
imp 17621 95
imp 17622 95
imp 268 17623
imp 17624 95
imp 17625 95
all 17626
imp 17627 95
imp 17628 95
all 17629
imp 17630 95
imp 17601 17631
all 17632
spec 923 605 3121
spec 17633 20 17634
spec 17587 0 17635
mp 1761 17636 3121
mp 17553 3121 17637
* 851 20
= 17639 0
* 605 70
* 612 8590
= 17642 0
= 17642 2753
refl 17641
law 17645
subst 17644 70 133 3121 17646
subst 17643 8408 148 3121 17647
* 0 1086
= 0 17642
* 0 9563
* 8 10178
= 17652 65
refl 17651
law 17654
subst 17653 9563 1086 10283 17655
spec 13198 8 13199
* 1721 8
* 3958 20
= 17659 1474
refl 17658
law 17661
subst 17660 1721 9906 13204 17662
= 0 17659
spec 9931 8 13209
subst 17664 17658 17641 17665 17662
subst 17643 17658 17554 17663 17666
subst 17643 17554 17651 17657 17667
subst 17643 17651 17649 17656 17668
subst 17650 17641 17649 17669 17646
subst 17640 17651 17649 17656 17657
subst 17640 17649 17641 17670 17671
subst 17640 17641 148 17648 17672
mp 17555 17638 17673
intro 17674
mp 17558 17559 17675
intro 17676
mp 17494 3121 17677
mp 2700 3121 3121
= 2753 1
mul0 605
law 17681
subst 17680 1 133 11098 17682
= 0 6392
refl 8408
law 17685
subst 17684 8408 148 3121 17686
subst 12406 8408 1 17683 17687
mp 1616 3121 17688
intro 17689
mp 1046 17679 17690
intro 17691
intro 17692
mp 17496 17678 17693
intro 17694
mp 17499 17516 17695
intro 17696
mp 17502 17511 17697
intro 17698
mp 17505 17506 17699
intro 17700
mp 17450 17451 17701
intro 17702
intro 17703
mp 1376 3121 3121
intro 17705
intro 17706
mp 15611 3121 17707
intro 17708
dne 17709
mp 1376 17704 17710
intro 17711
mp 1761 3121 3121
intro 17713
intro 17714
mp 15611 3121 17715
intro 17716
dne 17717
mp 1761 17712 17718
intro 17719
mp 15612 17720 3121
mp 17396 3121 17721
intro 17722
gen 17723
mp 15614 3121 17724
intro 17725
dne 17726
intro 17727
mp 15617 3121 3121
intro 17729
intro 17730
mp 15619 3121 17731
intro 17732
dne 17733
mp 15617 17728 17734
intro 17735
mp 15615 3121 3121
intro 17737
intro 17738
mp 15619 3121 17739
intro 17740
dne 17741
mp 15615 17736 17742
intro 17743
mp 15620 3121 3121
intro 17745
intro 17746
mp 15622 3121 17747
intro 17748
dne 17749
mp 15620 17744 17750
intro 17751
mp 15622 3121 11333
intro 17753
dne 17754
mp 1510 17752 17755
intro 17756
mp 15623 3121 3121
intro 17758
intro 17759
mp 15625 3121 17760
intro 17761
dne 17762
mp 15623 17757 17763
intro 17764
mp 1747 3121 3121
intro 17766
intro 17767
mp 15625 3121 17768
intro 17769
dne 17770
mp 1747 17765 17771
intro 17772
mp 15626 17773 3121
mp 17393 3121 17774
intro 17775
gen 17776
mp 15628 3121 17777
intro 17778
dne 17779
mp 17390 3121 17780
intro 17781
gen 17782
mp 17059 17387 17783
intro 17784
dne 17785
mp 17229 3121 17786
intro 17787
gen 17788
mp 1049 3121 17789
intro 17790
dne 17791
mp 16587 3121 17792
intro 17793
mp 1051 17226 17794
intro 17795
dne 17796
mp 16587 3121 17797
intro 17798
mp 212 3121 3121
intro 17800
dne 17801
intro 17802
intro 17803
mp 17180 17214 17804
intro 17805
mp 17183 12679 17806
intro 17807
mp 17186 17191 17808
intro 17809
mp 17189 17190 17810
intro 17811
mp 17169 17170 17812
intro 17813
mp 16587 3121 17814
intro 17815
mp 213 17799 17816
intro 17817
dne 17818
mp 16587 3121 17819
intro 17820
imp 728 955
imp 1520 17822
spec 8301 20 8302
spec 17823 57 17824
mp 1045 17825 3121
mp 980 17826 3121
mp 8291 8292 17827
intro 17828
dne 17829
intro 17830
intro 17831
mp 17180 17214 17832
intro 17833
mp 17183 12679 17834
intro 17835
mp 17186 17191 17836
intro 17837
mp 17189 17190 17838
intro 17839
mp 17169 17170 17840
intro 17841
mp 16587 3121 17842
intro 17843
mp 17135 17821 17844
intro 17845
dne 17846
intro 17847
imp 2320 17232
spec 17849 0 3121
imp 142 207
imp 833 17851
spec 11685 8 11686
spec 17852 20 17853
mp 472 17854 3121
= 758 9
imp 17856 95
all 17857
imp 17858 95
imp 17859 142
spec 361 8 3121
spec 17860 20 17861
mp 679 17862 3121
mp 468 17855 17863
mp 516 17850 17864
intro 17865
gen 17866
mp 17109 17848 17867
intro 17868
gen 17869
intro 17870
gen 17871
mp 17118 17134 17872
mp 17102 17115 17873
gen 17874
mp 1573 17099 17875
intro 17876
* 654 20
+ 17878 0
= 17879 169
imp 17880 95
all 17881
imp 17882 95
= 1554 17878
imp 17884 95
all 17885
imp 17886 95
* 656 133
= 1238 17888
imp 17889 95
all 17890
imp 17891 95
+ 17888 0
= 17893 8
imp 17894 95
all 17895
imp 17896 95
= 1238 8
imp 17898 95
all 17899
imp 17900 95
imp 17897 17901
imp 17892 17902
s 9903
+ 17904 0
= 17905 20
imp 17906 95
all 17907
imp 17908 95
= 17905 8
imp 17910 95
all 17911
imp 17912 95
imp 129 17913
imp 17909 17914
all 17915
s 169
spec 146 17917 3121
spec 17916 12442 17918
spec 17903 76 17919
+ 167 57
+ 17921 0
= 17922 17878
imp 17923 95
all 17924
imp 17925 95
= 1554 17921
imp 17927 95
all 17928
imp 17929 95
+ 1236 57
= 1238 17931
imp 17932 95
all 17933
imp 17934 95
+ 17931 0
= 17936 8
imp 17937 95
all 17938
imp 17939 95
imp 17940 17901
imp 17935 17941
+ 169 57
spec 17916 17943 17918
spec 17942 12442 17944
= 17917 17943
= 1553 0
imp 17947 17901
spec 131 17917 3121
spec 17948 17943 17949
+ 57 8564
= 0 17921
= 17921 0
+ 8564 57
+ 2542 0
+ 0 2542
= 17955 17956
spec 18 8564 3121
spec 17957 57 17958
= 17921 17267
refl 17943
law 17961
subst 17960 169 8564 9940 17962
subst 17953 17954 17951 17959 17963
subst 17952 17943 17951 17964 17962
s 8564
+ 2542 57
= 0 17967
= 17967 0
+ 8564 1
s 17970
+ 2542 1
s 17972
= 17973 214
add0 8564
law 17975
refl 17971
law 17977
subst 17974 17970 8564 17976 17978
addS 8564 1
law 17980
subst 17969 17971 17966 17979 17981
refl 17954
law 17983
subst 17968 17954 17966 17982 17984
= 1553 214
refl 17917
law 17987
subst 17986 169 8564 9940 17988
subst 17947 17966 17954 17985 17989
subst 17947 17954 17951 17959 17990
subst 17947 17951 17943 17965 17991
mp 17946 17950 17992
mp 17930 17945 17993
+ 167 20
+ 17995 0
= 17996 17878
imp 17997 95
all 17998
imp 17999 95
= 17922 17995
imp 18001 95
all 18002
imp 18003 95
+ 1236 133
= 17936 18005
imp 18006 95
all 18007
imp 18008 95
+ 18005 0
= 18010 8
imp 18011 95
all 18012
imp 18013 95
imp 18014 17940
imp 18009 18015
+ 9903 57
+ 18017 0
= 18018 20
imp 18019 95
all 18020
imp 18021 95
= 18018 8
imp 18023 95
all 18024
imp 18025 95
imp 129 18026
imp 18022 18027
all 18028
+ 169 8
spec 146 17943 3121
spec 18029 18030 18031
spec 18016 12442 18032
= 168 167
imp 18034 95
all 18035
imp 18036 95
= 10942 1236
imp 18038 95
all 18039
imp 18040 95
+ 1236 8
= 17936 18042
imp 18043 95
all 18044
imp 18045 95
imp 338 18046
imp 18041 18047
+ 9903 0
= 18049 9903
imp 18050 95
all 18051
imp 18052 95
+ 9903 20
+ 18054 0
+ 9903 8
= 18055 18056
imp 18057 95
all 18058
imp 18059 95
imp 129 18060
imp 18053 18061
all 18062
+ 10198 0
= 18064 133
imp 18065 95
all 18066
imp 18067 95
+ 10198 20
+ 18069 0
= 18070 156
imp 18071 95
all 18072
imp 18073 95
imp 129 18074
imp 18068 18075
all 18076
all 18077
spec 165 169 3121
spec 18078 169 18079
spec 18063 57 18080
spec 18048 8 18081
spec 113 169 3121
mp 18037 18082 18083
mp 334 18084 3121
mp 18004 18033 18085
= 18030 12442
= 17995 0
imp 18088 18014
spec 131 18030 3121
spec 18089 12442 18090
+ 8 8564
= 0 17878
= 17878 0
+ 57 133
* 18095 8
+ 57 148
* 18097 20
= 18098 0
+ 254 169
+ 17244 167
= 18101 0
+ 8 169
+ 20 167
= 18104 28
refl 18103
law 18106
subst 18105 169 8564 9940 18107
+ 0 167
= 18101 18109
spec 62 8 3121
refl 18100
law 18112
subst 18110 254 8 18111 18113
subst 18102 18103 18092 18108 18114
* 18097 0
+ 61 1521
= 18116 18117
+ 57 8
* 18119 0
+ 61 65
= 18120 18121
all 18122
spec 86 57 3121
spec 18123 133 18124
spec 18118 8 18125
subst 18099 18100 18092 18115 18126
= 17878 1474
= 654 0
+ 133 57
spec 13180 57 13181
+ 148 57
= 0 18132
= 18132 0
s 12033
+ 148 1
s 18136
= 18137 214
refl 18135
law 18139
subst 18138 12033 133 12035 18140
addS 133 1
law 18142
subst 18134 18135 392 18141 18143
refl 18130
law 18145
subst 18133 18130 392 18144 18146
subst 18129 18130 18095 18131 18147
refl 12442
law 18149
subst 18128 392 18095 18148 18150
subst 18094 18096 18092 18127 18151
subst 18093 12442 18092 18152 18150
+ 8564 8
spec 17957 8 17958
= 17995 45
refl 18030
law 18157
subst 18156 169 8564 9940 18158
subst 18088 18154 18092 18155 18159
subst 18088 18092 12442 18153 18160
mp 18087 18091 18161
mp 18000 18086 18162
mp 17926 17994 18163
mp 17887 17920 18164
= 12437 148
imp 18166 95
all 18167
imp 18168 95
= 17893 2258
imp 18170 95
all 18171
imp 18172 95
imp 142 18173
imp 18169 18174
= 12490 288
imp 18176 95
all 18177
imp 18178 95
* 882 20
+ 18180 0
= 18181 2226
imp 18182 95
all 18183
imp 18184 95
imp 129 18185
imp 18179 18186
all 18187
= 12503 133
imp 18189 95
all 18190
imp 18191 95
* 1392 20
+ 18193 0
= 18194 169
imp 18195 95
all 18196
imp 18197 95
imp 129 18198
imp 18192 18199
all 18200
all 18201
spec 178 392 3121
spec 18202 20 18203
spec 18188 8 18204
spec 18175 0 18205
mp 1552 18206 3121
mp 129 18207 3121
mp 17883 18165 18208
intro 18209
intro 18210
intro 18211
gen 18212
gen 18213
gen 18214
gen 18215
mp 1565 17877 18216
intro 18217
mp 1520 3121 3121
mp 937 18219 3121
intro 18220
mp 1528 18221 16310
intro 18222
mp 1516 18223 16318
intro 18224
mp 1531 18225 16326
intro 18226
mp 1510 18227 16331
intro 18228
mp 1534 18229 16339
intro 18230
mp 1509 18231 16347
intro 18232
mp 1537 18233 3121
intro 18234
intro 18235
intro 18236
gen 18237
gen 18238
gen 18239
gen 18240
mp 1548 18218 18241
intro 18242
intro 16484
gen 18244
intro 18245
gen 18246
gen 18247
gen 18248
gen 18249
mp 1543 18243 18250
intro 18251
= 8590 148
imp 1449 1297
imp 18254 95
imp 18255 95
imp 268 18256
imp 18257 95
imp 18258 95
all 18259
imp 18260 95
imp 18261 95
all 18262
imp 18263 95
= 655 1394
imp 18265 95
all 18266
imp 18267 95
+ 1399 148
= 20 18269
imp 18270 95
all 18271
imp 18272 95
imp 18273 95
imp 18268 18274
imp 18275 95
imp 18276 95
imp 1842 18277
imp 18278 95
imp 18279 95
imp 268 18280
imp 18281 95
imp 18282 95
all 18283
imp 18284 95
imp 18285 95
all 18286
imp 18287 95
imp 1853 125
imp 18288 18289
imp 9306 8454
imp 18291 95
imp 18292 95
imp 268 18293
imp 18294 95
imp 18295 95
all 18296
imp 18297 95
imp 18298 95
all 18299
imp 18300 95
imp 9317 125
imp 18301 18302
all 18303
imp 3519 1180
imp 18305 95
imp 18306 95
imp 268 18307
imp 18308 95
imp 18309 95
all 18310
imp 18311 95
imp 18312 95
all 18313
imp 18314 95
imp 3530 125
imp 18315 18316
all 18317
all 18318
spec 1196 288 3121
spec 18319 133 18320
spec 18304 0 18321
spec 18290 8 18322
mp 1473 18323 3121
mp 18264 18324 3121
subst 1854 0 8 18325 3121
intro 18326
mp 1475 3121 3121
intro 18328
intro 18329
mp 1477 3121 18330
intro 18331
dne 18332
mp 1475 18327 18333
intro 18334
mp 1473 3121 3121
intro 18336
intro 18337
mp 1477 3121 18338
intro 18339
dne 18340
mp 1473 18335 18341
intro 18342
mp 1478 18343 3121
mp 18253 3121 18344
intro 18345
gen 18346
mp 1480 3121 18347
intro 18348
dne 18349
intro 18350
mp 1488 3121 3121
intro 18352
intro 18353
mp 1490 3121 18354
intro 18355
dne 18356
mp 1488 18351 18357
intro 18358
mp 1481 3121 3121
intro 18360
intro 18361
mp 1490 3121 18362
intro 18363
dne 18364
mp 1481 18359 18365
intro 18366
mp 1491 3121 3121
intro 18368
intro 18369
mp 1493 3121 18370
intro 18371
dne 18372
mp 1491 18367 18373
intro 18374
mp 1446 3121 3121
intro 18376
intro 18377
mp 1493 3121 18378
intro 18379
dne 18380
mp 1446 18375 18381
intro 18382
mp 1494 3121 3121
intro 18384
intro 18385
mp 1496 3121 18386
intro 18387
dne 18388
mp 1494 18383 18389
intro 18390
mp 1445 3121 3121
intro 18392
intro 18393
mp 1496 3121 18394
intro 18395
dne 18396
mp 1445 18391 18397
intro 18398
mp 1497 18399 3121
intro 18400
intro 18401
gen 18402
gen 18403
gen 18404
gen 18405
gen 18406
mp 1504 18252 18407
intro 18408
imp 1375 95
all 18410
imp 776 1697
all 18412
all 18413
imp 18414 870
imp 18415 95
imp 18416 95
imp 268 18417
imp 18418 95
imp 18419 95
all 18420
imp 18421 95
imp 18422 95
all 18423
imp 18424 95
imp 18425 95
all 18426
imp 18427 95
spec 928 148 3121
spec 18428 8 18429
imp 3197 95
all 18431
imp 16731 95
all 18433
imp 18434 95
spec 928 288 3121
spec 18435 148 18436
= 10295 288
imp 18438 95
all 18439
imp 18440 95
= 10295 2547
imp 18442 95
all 18443
imp 18444 95
= 10210 169
imp 18446 95
all 18447
imp 18448 95
imp 18449 3019
imp 937 18450
* 167 0
= 18452 2258
imp 18453 95
all 18454
imp 18455 95
imp 18456 1080
imp 1046 18457
all 18458
spec 1339 8 3121
spec 18459 605 18460
spec 18451 20 18461
subst 10816 8590 148 3121 10822
subst 12406 8590 1 10820 18463
mp 1616 3121 18464
intro 18465
mp 1663 18462 18466
= 10210 8
imp 18468 95
all 18469
imp 18470 95
subst 18471 148 8590 18463 3121
mp 18445 18467 18472
mp 15817 3121 18473
intro 18474
= 10295 8
imp 18476 95
all 18477
imp 18478 95
= 10210 20
imp 18480 95
all 18481
imp 18482 95
imp 1080 18471
imp 18483 18484
* 6164 0
= 18486 20
imp 18487 95
all 18488
imp 18489 95
= 18486 8
imp 18491 95
all 18492
imp 18493 95
imp 1080 18494
imp 18490 18495
all 18496
spec 1084 1086 3121
spec 18497 0 18498
spec 18485 148 18499
imp 17458 1697
all 18501
all 18502
s 6164
+ 18504 0
= 18505 17464
imp 18506 95
all 18507
imp 18508 95
+ 17469 6164
= 20 18510
imp 18511 95
all 18512
imp 18513 95
imp 18514 95
imp 18509 18515
imp 18516 95
imp 18517 95
imp 18503 18518
imp 18519 95
imp 18520 95
imp 268 18521
imp 18522 95
imp 18523 95
all 18524
imp 18525 95
imp 18526 95
all 18527
imp 18528 95
= 655 605
imp 18530 95
all 18531
imp 18532 95
= 12437 612
imp 18534 95
all 18535
imp 18536 95
imp 17403 2731
all 18538
all 18539
s 6192
+ 18541 0
= 18542 17409
imp 18543 95
all 18544
imp 18545 95
+ 17414 6192
= 20 18547
imp 18548 95
all 18549
imp 18550 95
imp 18551 95
imp 18546 18552
imp 18553 95
imp 18554 95
imp 18540 18555
imp 18556 95
imp 18557 95
imp 268 18558
imp 18559 95
imp 18560 95
all 18561
imp 18562 95
imp 18563 95
all 18564
imp 18565 95
imp 3314 18471
imp 18566 18567
imp 18537 18568
= 12490 783
imp 18570 95
all 18571
imp 18572 95
= 190 4780
imp 18574 95
all 18575
imp 18576 95
imp 18577 3422
all 18578
all 18579
s 3170
* 18581 8
s 18582
= 655 18583
imp 18584 95
all 18585
imp 18586 95
* 0 18583
+ 18588 148
= 20 18589
imp 18590 95
all 18591
imp 18592 95
imp 18593 95
imp 18587 18594
imp 18595 95
imp 18596 95
imp 18580 18597
imp 18598 95
imp 18599 95
imp 268 18600
imp 18601 95
imp 18602 95
all 18603
imp 18604 95
imp 18605 95
all 18606
imp 18607 95
imp 4807 1080
imp 18608 18609
imp 18573 18610
all 18611
= 190 4884
imp 18613 95
all 18614
imp 18615 95
imp 18616 3596
all 18617
all 18618
s 3287
* 18620 8
s 18621
= 655 18622
imp 18623 95
all 18624
imp 18625 95
* 0 18622
+ 18627 148
= 20 18628
imp 18629 95
all 18630
imp 18631 95
imp 18632 95
imp 18626 18633
imp 18634 95
imp 18635 95
imp 18619 18636
imp 18637 95
imp 18638 95
imp 268 18639
imp 18640 95
imp 18641 95
all 18642
imp 18643 95
imp 18644 95
all 18645
imp 18646 95
imp 3708 1080
imp 18647 18648
imp 18192 18649
all 18650
all 18651
imp 3827 1297
imp 18653 95
imp 18654 95
imp 268 18655
imp 18656 95
imp 18657 95
all 18658
imp 18659 95
imp 18660 95
all 18661
imp 18662 95
imp 3877 1080
imp 18663 18664
imp 153 18665
all 18666
all 18667
all 18668
spec 1329 605 3121
spec 18669 392 18670
spec 18652 288 18671
spec 18612 1086 18672
spec 18569 0 18673
= 1675 148
imp 18675 95
all 18676
imp 18677 95
imp 18678 95
spec 16008 133 16009
mp 18679 18680 3121
mp 18533 18674 18681
imp 1700 1297
imp 18683 95
imp 18684 95
imp 268 18685
imp 18686 95
imp 18687 95
all 18688
imp 18689 95
imp 18690 95
all 18691
imp 18692 95
= 17562 17409
imp 18694 95
all 18695
imp 18696 95
+ 17414 17560
= 20 18698
imp 18699 95
all 18700
imp 18701 95
imp 18702 95
imp 18697 18703
imp 18704 95
imp 18705 95
imp 18540 18706
imp 18707 95
imp 18708 95
imp 268 18709
imp 18710 95
imp 18711 95
all 18712
imp 18713 95
imp 18714 95
all 18715
imp 18716 95
imp 2745 18717
spec 17633 133 17634
spec 18718 8 18719
mp 18693 18720 3121
mp 18529 18682 18721
mp 3197 18722 3121
mp 18479 18500 18723
spec 16968 0 3121
mp 3197 18725 3121
mp 461 18724 18726
mp 18441 18475 18727
intro 18728
imp 2745 1854
spec 18730 8 3121
mp 18693 18731 3121
mp 18253 18729 18732
mp 95 3121 18733
intro 18734
gen 18735
mp 18432 18437 18736
intro 18737
dne 18738
mp 95 3121 18739
intro 18740
gen 18741
mp 18411 18430 18742
intro 18743
dne 18744
intro 18745
dne 18746
intro 18747
mp 1426 3121 18748
imp 1711 95
all 18750
spec 18435 20 18436
imp 1080 1525
imp 2456 18753
all 18754
spec 1084 8 3121
spec 18755 0 18756
spec 1082 148 18757
imp 3169 8454
imp 18759 95
imp 18760 95
imp 268 18761
imp 18762 95
imp 18763 95
all 18764
imp 18765 95
imp 18766 95
all 18767
imp 18768 95
= 2708 288
imp 18770 95
all 18771
imp 18772 95
= 12437 3289
imp 18774 95
all 18775
imp 18776 95
+ 3294 288
= 20 18778
imp 18779 95
all 18780
imp 18781 95
imp 18782 95
imp 18777 18783
imp 18784 95
imp 18785 95
imp 3286 18786
imp 18787 95
imp 18788 95
imp 268 18789
imp 18790 95
imp 18791 95
all 18792
imp 18793 95
imp 18794 95
all 18795
imp 18796 95
imp 2745 1050
imp 18797 18798
imp 18773 18799
= 3398 605
imp 18801 95
all 18802
imp 18803 95
= 655 4782
imp 18805 95
all 18806
imp 18807 95
+ 4787 148
= 20 18809
imp 18810 95
all 18811
imp 18812 95
imp 18813 95
imp 18808 18814
imp 18815 95
imp 18816 95
imp 4779 18817
imp 18818 95
imp 18819 95
imp 268 18820
imp 18821 95
imp 18822 95
all 18823
imp 18824 95
imp 18825 95
all 18826
imp 18827 95
imp 6139 1080
imp 18828 18829
imp 18804 18830
all 18831
= 3571 133
imp 18833 95
all 18834
imp 18835 95
= 655 4886
imp 18837 95
all 18838
imp 18839 95
+ 4891 148
= 20 18841
imp 18842 95
all 18843
imp 18844 95
imp 18845 95
imp 18840 18846
imp 18847 95
imp 18848 95
imp 4883 18849
imp 18850 95
imp 18851 95
imp 268 18852
imp 18853 95
imp 18854 95
all 18855
imp 18856 95
imp 18857 95
all 18858
imp 18859 95
imp 18860 18648
imp 18836 18861
all 18862
all 18863
spec 18669 288 18670
spec 18864 133 18865
spec 18832 8 18866
spec 18800 0 18867
mp 18678 18868 3121
mp 18769 18869 3121
mp 1711 18870 3121
mp 1080 18758 18871
spec 459 20 3121
spec 18730 0 3121
mp 1711 18874 3121
mp 1475 18873 18875
intro 18876
mp 461 18872 18877
mp 12832 3121 18878
intro 18879
gen 18880
mp 18751 18752 18881
intro 18882
dne 18883
intro 18884
gen 18885
intro 18886
mp 1427 18749 18887
intro 18888
intro 18889
intro 18890
intro 18891
intro 18892
gen 18893
gen 18894
gen 18895
gen 18896
gen 18897
mp 1439 18409 18898
intro 18899
spec 349 0 3121
= 148 214
imp 18902 95
all 18903
spec 219 133 3121
mp 1046 18905 3121
* 169 214
= 18907 241
* 167 214
= 18909 9796
= 167 133
imp 18910 18911
* 1236 214
= 18913 242
= 1236 8
imp 18914 18915
all 18916
spec 250 169 3121
spec 18917 20 18918
spec 18912 0 18919
= 18452 347
* 2809 20
= 18922 0
spec 10013 20 10014
subst 18923 167 2542 18924 3121
= 0 18922
* 10402 20
= 18927 0
* 148 2537
= 18929 0
* 148 76
= 18452 18931
spec 8654 8 8655
spec 18932 148 18933
subst 10002 9994 10864 18934 9999
subst 18930 9994 10003 10005 18935
subst 18930 10003 8586 10004 18936
* 148 9977
= 18938 1521
refl 10884
law 18940
subst 18939 2258 8634 10026 18941
* 10402 0
* 148 1379
= 18943 18944
spec 8654 148 8655
spec 18945 8 18946
subst 18928 10884 10864 18942 18947
subst 18928 10864 8586 18937 18948
= 18922 1474
refl 10847
law 18951
subst 18950 2352 8585 10015 18952
subst 18923 10861 8586 18949 18953
subst 18926 10847 8586 18954 18952
subst 9996 8586 10847 18955 10006
subst 9996 10847 2542 18925 18956
subst 18921 148 214 3121 18957
mp 18908 18920 18958
mp 10917 3121 18959
intro 18960
gen 18961
mp 18904 18906 18962
intro 18963
dne 18964
mp 1077 18901 18965
intro 18966
mp 351 3121 18967
intro 18968
gen 18969
mp 1334 3121 18970
intro 18971
dne 18972
intro 18973
intro 18974
gen 18975
gen 18976
gen 18977
mp 1340 18900 18978
intro 18979
spec 18435 0 18436
= 12437 1394
imp 18982 95
all 18983
imp 18984 95
+ 1399 288
= 20 18986
imp 18987 95
all 18988
imp 18989 95
imp 18990 95
imp 18985 18991
imp 18992 95
imp 18993 95
imp 1842 18994
imp 18995 95
imp 18996 95
imp 268 18997
imp 18998 95
imp 18999 95
all 19000
imp 19001 95
imp 19002 95
all 19003
imp 19004 95
= 8410 1394
imp 19006 95
all 19007
imp 19008 95
+ 1399 8408
= 20 19010
imp 19011 95
all 19012
imp 19013 95
imp 19014 95
imp 19009 19015
imp 19016 95
imp 19017 95
imp 1842 19018
imp 19019 95
imp 19020 95
imp 268 19021
imp 19022 95
imp 19023 95
all 19024
imp 19025 95
imp 19026 95
all 19027
imp 19028 95
s 6392
+ 19030 0
= 19031 3172
imp 19032 95
all 19033
imp 19034 95
+ 3177 6392
= 20 19036
imp 19037 95
all 19038
imp 19039 95
imp 19040 95
imp 19035 19041
imp 19042 95
imp 19043 95
imp 9306 19044
imp 19045 95
imp 19046 95
imp 268 19047
imp 19048 95
imp 19049 95
all 19050
imp 19051 95
imp 19052 95
all 19053
imp 19054 95
imp 9317 13925
imp 19055 19056
= 655 3289
imp 19058 95
all 19059
imp 19060 95
+ 3294 148
= 20 19062
imp 19063 95
all 19064
imp 19065 95
imp 19066 95
imp 19061 19067
imp 19068 95
imp 19069 95
imp 4738 19070
imp 19071 95
imp 19072 95
imp 268 19073
imp 19074 95
imp 19075 95
all 19076
imp 19077 95
imp 19078 95
all 19079
imp 19080 95
imp 4749 125
imp 19081 19082
all 19083
imp 3697 1180
imp 19085 95
imp 19086 95
imp 268 19087
imp 19088 95
imp 19089 95
all 19090
imp 19091 95
imp 19092 95
all 19093
imp 19094 95
imp 3708 125
imp 19095 19096
all 19097
all 19098
spec 1196 605 3121
spec 19099 148 19100
spec 19084 347 19101
spec 19057 20 19102
imp 604 2731
all 19104
all 19105
= 19031 16811
imp 19107 95
all 19108
imp 19109 95
+ 16816 6392
= 20 19111
imp 19112 95
all 19113
imp 19114 95
imp 19115 95
imp 19110 19116
imp 19117 95
imp 19118 95
imp 19106 19119
imp 19120 95
imp 19121 95
imp 268 19122
imp 19123 95
imp 19124 95
all 19125
imp 19126 95
imp 19127 95
all 19128
imp 19129 95
+ 1681 612
= 190 19131
imp 19132 95
all 19133
imp 19134 95
imp 19135 2731
all 19136
all 19137
s 9800
+ 19139 0
+ 816 288
s 19141
* 19142 8
s 19143
= 19140 19144
imp 19145 95
all 19146
imp 19147 95
* 0 19144
+ 19149 9800
= 20 19150
imp 19151 95
all 19152
imp 19153 95
imp 19154 95
imp 19148 19155
imp 19156 95
imp 19157 95
imp 19138 19158
imp 19159 95
imp 19160 95
imp 268 19161
imp 19162 95
imp 19163 95
all 19164
imp 19165 95
imp 19166 95
all 19167
imp 19168 95
imp 2943 19169
imp 8404 3422
all 19171
all 19172
s 9734
+ 19174 0
= 19175 8414
imp 19176 95
all 19177
imp 19178 95
+ 8419 9734
= 20 19180
imp 19181 95
all 19182
imp 19183 95
imp 19184 95
imp 19179 19185
imp 19186 95
imp 19187 95
imp 19173 19188
imp 19189 95
imp 19190 95
imp 268 19191
imp 19192 95
imp 19193 95
all 19194
imp 19195 95
imp 19196 95
all 19197
imp 19198 95
imp 17601 19199
all 19200
= 12490 3172
imp 19202 95
all 19203
imp 19204 95
+ 3177 605
= 20 19206
imp 19207 95
all 19208
imp 19209 95
imp 19210 95
imp 19205 19211
imp 19212 95
imp 19213 95
imp 3169 19214
imp 19215 95
imp 19216 95
imp 268 19217
imp 19218 95
imp 19219 95
all 19220
imp 19221 95
imp 19222 95
all 19223
imp 19224 95
imp 776 3596
all 19226
all 19227
imp 19228 870
imp 19229 95
imp 19230 95
imp 268 19231
imp 19232 95
imp 19233 95
all 19234
imp 19235 95
imp 19236 95
all 19237
imp 19238 95
imp 8484 3596
all 19240
all 19241
imp 19242 8505
imp 19243 95
imp 19244 95
imp 268 19245
imp 19246 95
imp 19247 95
all 19248
imp 19249 95
imp 19250 95
all 19251
imp 19252 95
imp 19239 19253
all 19254
all 19255
imp 3314 19256
imp 1232 3774
all 19258
all 19259
imp 19260 1256
imp 19261 95
imp 19262 95
imp 268 19263
imp 19264 95
imp 19265 95
all 19266
imp 19267 95
imp 19268 95
all 19269
imp 19270 95
imp 8399 19271
all 19272
all 19273
imp 17601 19274
all 19275
spec 1273 605 3121
spec 19276 288 19277
spec 19257 133 19278
mp 19225 19279 3121
spec 19201 8 19280
spec 19170 0 19281
mp 18425 19282 3121
subst 19130 568 148 3121 19283
mp 19029 19103 19284
mp 19005 19285 3121
= 347 347
= 1521 2258
imp 19288 95
spec 19289 0 3121
mp 19287 19290 10773
intro 19291
subst 1383 347 20 19286 19292
mp 2284 3121 19293
intro 19294
gen 19295
mp 18427 18981 19296
intro 19297
dne 19298
mp 351 3121 19299
intro 19300
gen 19301
mp 152 3121 19302
intro 19303
dne 19304
intro 19305
intro 19306
intro 19307
gen 19308
gen 19309
gen 19310
gen 19311
gen 19312
mp 1330 18980 19313
intro 19314
imp 886 1213
all 19316
all 19317
imp 19318 1144
imp 19319 95
imp 19320 95
imp 268 19321
imp 19322 95
imp 19323 95
all 19324
imp 19325 95
imp 19326 95
all 19327
imp 19328 95
+ 783 882
= 190 19330
imp 19331 95
all 19332
imp 19333 95
imp 19334 1213
all 19335
all 19336
+ 605 654
s 19338
* 19339 8
s 19340
= 1238 19341
imp 19342 95
all 19343
imp 19344 95
* 0 19341
+ 19346 1236
= 20 19347
imp 19348 95
all 19349
imp 19350 95
imp 19351 95
imp 19345 19352
imp 19353 95
imp 19354 95
imp 19337 19355
imp 19356 95
imp 19357 95
imp 268 19358
imp 19359 95
imp 19360 95
all 19361
imp 19362 95
imp 19363 95
all 19364
imp 19365 95
imp 19329 19366
all 19367
imp 1269 19368
all 19369
+ 612 1
= 190 19371
imp 19372 95
all 19373
imp 19374 95
imp 19375 1004
all 19376
all 19377
+ 288 1
s 19379
* 19380 8
s 19381
= 8330 19382
imp 19383 95
all 19384
imp 19385 95
* 0 19382
+ 19387 2352
= 20 19388
imp 19389 95
all 19390
imp 19391 95
imp 19392 95
imp 19386 19393
imp 19394 95
imp 19395 95
imp 19378 19396
imp 19397 95
imp 19398 95
imp 268 19399
imp 19400 95
imp 19401 95
all 19402
imp 19403 95
imp 19404 95
all 19405
imp 19406 95
imp 16804 19407
all 19408
ind 1269
+ 783 1
= 190 19411
imp 19412 95
all 19413
imp 19414 95
imp 19415 1213
all 19416
all 19417
+ 605 1
s 19419
* 19420 8
s 19421
= 758 19422
imp 19423 95
all 19424
imp 19425 95
* 0 19422
+ 19427 133
= 20 19428
imp 19429 95
all 19430
imp 19431 95
imp 19432 95
imp 19426 19433
imp 19434 95
imp 19435 95
imp 19418 19436
imp 19437 95
imp 19438 95
imp 268 19439
imp 19440 95
imp 19441 95
all 19442
imp 19443 95
imp 19444 95
all 19445
imp 19446 95
= 0 75
imp 17150 956
spec 1130 133 3121
spec 19449 0 19450
mp 16804 19451 3121
subst 958 0 57 19452 6586
spec 59 8 3121
subst 11606 57 0 19453 19454
refl 65
law 19456
subst 19448 65 8 19455 19457
imp 604 1213
all 19459
all 19460
= 12437 16811
imp 19462 95
all 19463
imp 19464 95
+ 16816 288
= 20 19466
imp 19467 95
all 19468
imp 19469 95
imp 19470 95
imp 19465 19471
imp 19472 95
imp 19473 95
imp 19461 19474
imp 19475 95
imp 19476 95
imp 268 19477
imp 19478 95
imp 19479 95
all 19480
imp 19481 95
imp 19482 95
all 19483
imp 19484 95
= 0 12033
add0 20
law 19487
refl 4213
law 19489
subst 19486 4213 20 19488 19490
subst 19485 20 4213 19491 3121
subst 19447 8 65 19458 19492
intro 19493
gen 19494
mp 19409 19410 19495
= 8 6686
imp 19497 95
imp 1375 19498
imp 19499 95
imp 19500 95
all 19501
imp 17520 1361
all 19503
all 19504
= 758 17528
imp 19506 95
all 19507
imp 19508 95
+ 17533 133
= 20 19510
imp 19511 95
all 19512
imp 19513 95
imp 19514 95
imp 19509 19515
imp 19516 95
imp 19517 95
imp 19505 19518
imp 19519 95
imp 19520 95
imp 268 19521
imp 19522 95
imp 19523 95
all 19524
imp 19525 95
imp 19526 95
all 19527
imp 19528 95
= 8 9906
imp 19530 95
imp 1711 19531
imp 19532 95
imp 19533 95
all 19534
imp 19535 95
imp 19529 19536
imp 886 1697
all 19538
all 19539
imp 19540 1144
imp 19541 95
imp 19542 95
imp 268 19543
imp 19544 95
imp 19545 95
all 19546
imp 19547 95
imp 19548 95
all 19549
imp 19550 95
= 8 10265
imp 19552 95
imp 2943 19553
imp 19554 95
imp 19555 95
all 19556
imp 19557 95
imp 19551 19558
all 19559
spec 1166 148 3121
spec 19560 8 19561
spec 19537 0 19562
mp 19329 19563 3121
+ 816 1392
= 190 19565
imp 19566 95
all 19567
imp 19568 95
imp 19569 1361
all 19570
all 19571
+ 612 656
s 19573
* 19574 8
s 19575
= 17905 19576
imp 19577 95
all 19578
imp 19579 95
* 0 19576
+ 19581 9903
= 20 19582
imp 19583 95
all 19584
imp 19585 95
imp 19586 95
imp 19580 19587
imp 19588 95
imp 19589 95
imp 19572 19590
imp 19591 95
imp 19592 95
imp 268 19593
imp 19594 95
imp 19595 95
all 19596
imp 19597 95
imp 19598 95
all 19599
imp 19600 95
+ 1345 3170
= 190 19602
imp 19603 95
all 19604
imp 19605 95
imp 19606 1697
all 19607
all 19608
s 19330
* 19610 8
s 19611
= 758 19612
imp 19613 95
all 19614
imp 19615 95
* 0 19612
+ 19617 133
= 20 19618
imp 19619 95
all 19620
imp 19621 95
imp 19622 95
imp 19616 19623
imp 19624 95
imp 19625 95
imp 19609 19626
imp 19627 95
imp 19628 95
imp 268 19629
imp 19630 95
imp 19631 95
all 19632
imp 19633 95
imp 19634 95
all 19635
imp 19636 95
* 347 288
* 2258 605
= 19639 0
* 133 6686
* 148 1086
= 19642 1521
subst 970 8 6686 3121 6862
refl 19641
law 19645
subst 19643 6686 8 19644 19646
* 0 890
= 0 19642
= 19642 0
* 1156 288
spec 8637 288 8638
= 19639 9906
refl 19638
law 19654
subst 19653 347 1156 8643 19655
= 0 19639
spec 8650 288 8656
subst 19657 19638 19641 19658 19655
subst 19650 19638 19651 19656 19659
subst 19650 19651 19648 19652 19660
subst 19649 19641 19648 19661 19646
subst 19640 19651 19648 19652 19656
subst 19640 19648 19641 19662 19663
subst 19640 19641 169 19647 19664
imp 604 1697
all 19666
all 19667
* 6392 816
s 19669
+ 19670 0
= 19671 16811
imp 19672 95
all 19673
imp 19674 95
+ 16816 19669
= 20 19676
imp 19677 95
all 19678
imp 19679 95
imp 19680 95
imp 19675 19681
imp 19682 95
imp 19683 95
imp 19668 19684
imp 19685 95
imp 19686 95
imp 268 19687
imp 19688 95
imp 19689 95
all 19690
imp 19691 95
imp 19692 95
all 19693
imp 19694 95
s 154
+ 148 189
s 4689
= 19698 0
+ 57 5583
+ 288 392
= 0 19701
= 19701 0
+ 57 20
+ 148 19704
+ 288 18095
= 19706 0
+ 57 154
+ 57 4689
= 19709 325
spec 13289 20 13290
refl 19708
law 19712
subst 19710 154 5583 19711 19713
+ 288 325
+ 57 1440
= 19715 19716
spec 13521 57 13522
spec 19717 20 19718
subst 19707 19708 19700 19714 19719
= 19701 1440
= 392 0
+ 20 57
spec 13560 57 13561
= 0 18130
= 18130 0
s 4213
= 18135 214
refl 19727
law 19729
subst 19728 4213 20 19488 19730
addS 20 1
law 19732
subst 19726 19727 189 19731 19733
refl 19723
law 19735
subst 19725 19723 189 19734 19736
subst 19722 19723 19704 19724 19737
refl 19697
law 19739
subst 19721 189 19704 19738 19740
subst 19703 19705 19700 19720 19741
subst 19702 19697 19700 19742 19740
+ 5583 57
+ 133 288
+ 19745 57
= 19746 0
+ 20 18097
+ 133 325
+ 57 134
= 19749 19750
+ 148 11
+ 8 149
= 19752 19753
all 19754
spec 37 20 3121
spec 19755 57 19756
spec 19751 148 19757
+ 20 18132
+ 288 57
+ 133 19760
= 19761 134
spec 13289 57 13290
refl 19759
law 19764
subst 19762 18132 18097 19763 19765
+ 19745 0
+ 133 1440
= 19767 19768
= 14013 19752
all 19770
spec 26 20 3121
spec 19771 148 19772
spec 19769 57 19773
subst 19747 19759 19748 19766 19774
subst 19747 19748 19700 19758 19775
s 5583
= 0 19746
+ 5583 1
s 19779
+ 19745 1
s 19781
= 19782 214
add0 5583
law 19784
refl 19780
law 19786
subst 19783 19779 5583 19785 19787
addS 5583 1
law 19789
subst 19747 19780 19777 19788 19790
refl 19744
law 19792
subst 19778 19744 19777 19791 19793
= 19698 214
refl 19696
law 19796
subst 19795 154 5583 19711 19797
subst 19699 19777 19744 19794 19798
subst 19699 19744 19700 19776 19799
subst 19699 19700 19697 19743 19800
+ 816 612
= 190 19802
imp 19803 95
all 19804
imp 19805 95
imp 19806 1361
all 19807
all 19808
+ 612 288
s 19810
* 19811 8
s 19812
= 8410 19813
imp 19814 95
all 19815
imp 19816 95
* 0 19813
+ 19818 8408
= 20 19819
imp 19820 95
all 19821
imp 19822 95
imp 19823 95
imp 19817 19824
imp 19825 95
imp 19826 95
imp 19809 19827
imp 19828 95
imp 19829 95
imp 268 19830
imp 19831 95
imp 19832 95
all 19833
imp 19834 95
imp 19835 95
all 19836
imp 19837 95
+ 1345 783
= 190 19839
imp 19840 95
all 19841
imp 19842 95
imp 19843 1697
all 19844
all 19845
s 1228
* 19847 8
s 19848
= 758 19849
imp 19850 95
all 19851
imp 19852 95
* 0 19849
+ 19854 133
= 20 19855
imp 19856 95
all 19857
imp 19858 95
imp 19859 95
imp 19853 19860
imp 19861 95
imp 19862 95
imp 19846 19863
imp 19864 95
imp 19865 95
imp 268 19866
imp 19867 95
imp 19868 95
all 19869
imp 19870 95
imp 19871 95
all 19872
imp 19873 95
s 19839
= 190 19875
imp 19876 95
all 19877
imp 19878 95
imp 19879 1697
all 19880
all 19881
s 19847
* 19883 8
s 19884
= 17525 19885
imp 19886 95
all 19887
imp 19888 95
* 0 19885
+ 19890 13635
= 20 19891
imp 19892 95
all 19893
imp 19894 95
imp 19895 95
imp 19889 19896
imp 19897 95
imp 19898 95
imp 19882 19899
imp 19900 95
imp 19901 95
imp 268 19902
imp 19903 95
imp 19904 95
all 19905
imp 19906 95
imp 19907 95
all 19908
imp 19909 95
imp 19874 19910
imp 886 2731
all 19912
all 19913
= 17562 895
imp 19915 95
all 19916
imp 19917 95
+ 900 17560
= 20 19919
imp 19920 95
all 19921
imp 19922 95
imp 19923 95
imp 19918 19924
imp 19925 95
imp 19926 95
imp 19914 19927
imp 19928 95
imp 19929 95
imp 268 19930
imp 19931 95
imp 19932 95
all 19933
imp 19934 95
imp 19935 95
all 19936
imp 19937 95
imp 16731 19938
all 19939
spec 923 288 3121
spec 19940 154 19941
spec 19911 347 19942
= 19140 19849
imp 19944 95
all 19945
imp 19946 95
+ 19854 9800
= 20 19948
imp 19949 95
all 19950
imp 19951 95
imp 19952 95
imp 19947 19953
imp 19954 95
imp 19955 95
imp 19846 19956
imp 19957 95
imp 19958 95
imp 268 19959
imp 19960 95
imp 19961 95
all 19962
imp 19963 95
imp 19964 95
all 19965
imp 19966 95
imp 1711 19967
spec 19968 0 3121
mp 1375 19969 3121
mp 19838 19943 19970
subst 19695 19696 19697 19801 19971
subst 19637 19638 169 19665 19972
intro 19973
mp 19497 3121 3121
intro 19975
intro 19976
mp 19499 3121 19977
intro 19978
dne 19979
mp 19497 19974 19980
intro 19981
mp 1375 3121 3121
intro 19983
intro 19984
mp 19499 3121 19985
intro 19986
dne 19987
mp 1375 19982 19988
intro 19989
mp 19500 19990 3121
mp 19601 3121 19991
intro 19992
gen 19993
mp 19502 19564 19994
intro 19995
dne 19996
intro 19997
gen 19998
intro 19999
gen 20000
mp 19370 19496 20001
intro 20002
gen 20003
gen 20004
gen 20005
mp 1274 19315 20006
intro 20007
imp 17520 1004
all 20009
all 20010
= 655 17528
imp 20012 95
all 20013
imp 20014 95
+ 17533 148
= 20 20016
imp 20017 95
all 20018
imp 20019 95
imp 20020 95
imp 20015 20021
imp 20022 95
imp 20023 95
imp 20011 20024
imp 20025 95
imp 20026 95
imp 268 20027
imp 20028 95
imp 20029 95
all 20030
imp 20031 95
imp 20032 95
all 20033
imp 20034 95
imp 20011 19518
imp 20036 95
imp 20037 95
imp 268 20038
imp 20039 95
imp 20040 95
all 20041
imp 20042 95
imp 20043 95
all 20044
imp 20045 95
imp 20046 125
imp 20035 20047
all 20048
all 20049
imp 1195 20050
all 20051
= 655 255
imp 20053 95
all 20054
imp 20055 95
+ 260 148
= 20 20057
imp 20058 95
all 20059
imp 20060 95
imp 20061 95
imp 20056 20062
imp 20063 95
imp 20064 95
imp 16504 20065
imp 20066 95
imp 20067 95
imp 268 20068
imp 20069 95
imp 20070 95
all 20071
imp 20072 95
imp 20073 95
all 20074
imp 20075 95
imp 16515 125
imp 20076 20077
all 20078
all 20079
ind 1195
mp 16515 16807 3121
subst 958 0 57 20082 6586
spec 16805 8 16806
mp 20076 20084 3121
subst 2367 57 0 20083 20085
intro 20086
intro 20087
gen 20088
gen 20089
mp 20080 20081 20090
= 20 8626
imp 20092 95
imp 1628 20093
imp 20094 95
imp 20095 95
all 20096
imp 17458 1213
all 20098
all 20099
imp 20100 17478
imp 20101 95
imp 20102 95
imp 268 20103
imp 20104 95
imp 20105 95
all 20106
imp 20107 95
imp 20108 95
all 20109
imp 20110 95
imp 1419 19498
imp 20112 95
imp 20113 95
all 20114
imp 20115 95
imp 20111 20116
imp 886 1361
all 20118
all 20119
imp 20120 1144
imp 20121 95
imp 20122 95
imp 268 20123
imp 20124 95
imp 20125 95
all 20126
imp 20127 95
imp 20128 95
all 20129
imp 20130 95
imp 1761 19531
imp 20132 95
imp 20133 95
all 20134
imp 20135 95
imp 20131 20136
all 20137
spec 1166 133 3121
spec 20138 20 20139
spec 20117 8 20140
mp 20035 20141 3121
= 20 6686
imp 20143 95
imp 1419 20144
imp 20145 95
imp 20146 95
all 20147
= 655 17464
imp 20149 95
all 20150
imp 20151 95
+ 17469 148
= 20 20153
imp 20154 95
all 20155
imp 20156 95
imp 20157 95
imp 20152 20158
imp 20159 95
imp 20160 95
imp 20100 20161
imp 20162 95
imp 20163 95
imp 268 20164
imp 20165 95
imp 20166 95
all 20167
imp 20168 95
imp 20169 95
all 20170
imp 20171 95
imp 17403 1361
all 20173
all 20174
imp 20175 17423
imp 20176 95
imp 20177 95
imp 268 20178
imp 20179 95
imp 20180 95
all 20181
imp 20182 95
imp 20183 95
all 20184
imp 20185 95
imp 3197 19531
imp 20187 95
imp 20188 95
all 20189
imp 20190 95
imp 20186 20191
spec 19560 133 19561
spec 20192 8 20193
mp 20172 20194 3121
= 9914 0
mp 20143 3121 3121
intro 20197
intro 20198
mp 20145 3121 20199
intro 20200
dne 20201
subst 1608 20 6686 20202 4015
= 9914 9906
imp 1391 18277
imp 20205 95
imp 20206 95
imp 268 20207
imp 20208 95
imp 20209 95
all 20210
imp 20211 95
imp 20212 95
all 20213
imp 20214 95
= 12437 3172
imp 20216 95
all 20217
imp 20218 95
+ 3177 288
= 20 20220
imp 20221 95
all 20222
imp 20223 95
imp 20224 95
imp 20219 20225
imp 20226 95
imp 20227 95
imp 3169 20228
imp 20229 95
imp 20230 95
imp 268 20231
imp 20232 95
imp 20233 95
all 20234
imp 20235 95
imp 20236 95
all 20237
imp 20238 95
imp 3197 2367
imp 20239 20240
imp 3286 19070
imp 20242 95
imp 20243 95
imp 268 20244
imp 20245 95
imp 20246 95
all 20247
imp 20248 95
imp 20249 95
all 20250
imp 20251 95
imp 3314 125
imp 20252 20253
all 20254
spec 20255 8 3121
spec 20241 0 20256
= 133 289
imp 20258 95
imp 20215 20259
mp 20215 3121 3121
intro 20261
intro 20262
mp 20260 3121 20263
intro 20264
dne 20265
mp 20215 20257 20266
mp 1419 3121 3121
intro 20268
intro 20269
mp 20145 3121 20270
intro 20271
dne 20272
mp 1419 20267 20273
refl 289
law 20275
subst 20204 8 0 20274 20276
subst 20196 6686 20 20203 20277
mp 20258 3121 3121
intro 20279
intro 20280
mp 20260 3121 20281
intro 20282
dne 20283
subst 14112 289 20 20278 20284
mp 11167 3121 20285
intro 20286
gen 20287
mp 20148 20195 20288
intro 20289
dne 20290
mp 40 3121 20291
intro 20292
gen 20293
mp 20097 20142 20294
intro 20295
dne 20296
intro 20297
intro 20298
gen 20299
gen 20300
intro 20301
gen 20302
mp 20052 20091 20303
gen 20304
mp 1197 20008 20305
intro 20306
imp 20097 95
= 133 6686
imp 20309 95
imp 1419 20310
imp 20311 95
imp 20312 95
all 20313
imp 20314 95
* 656 20
s 20316
= 10 20317
imp 20318 95
all 20319
imp 20320 95
* 0 20317
+ 20322 8
= 133 20323
imp 20324 95
all 20325
imp 20326 95
imp 20327 95
imp 20321 20328
imp 20329 95
imp 20330 95
all 20331
= 288 280
imp 20333 95
all 20334
imp 20335 95
imp 20336 95
imp 278 20337
imp 20338 95
imp 20339 95
all 20340
imp 20341 95
all 20342
spec 429 8 3121
spec 20343 0 20344
spec 427 133 20345
= 148 9906
imp 20347 95
imp 3197 20348
imp 20349 95
imp 20350 95
all 20351
imp 20352 95
spec 20351 0 3121
= 148 261
imp 20355 95
all 20356
imp 20357 95
imp 20358 95
imp 259 20359
imp 20360 95
= 605 280
imp 20362 95
all 20363
imp 20364 95
imp 20365 95
imp 278 20366
imp 20367 95
= 605 1205
imp 20369 95
all 20370
imp 20371 95
imp 20372 95
imp 1204 20373
imp 20374 95
imp 20368 20375
imp 1278 20376
all 20377
all 20378
= 190 1283
imp 20380 95
all 20381
imp 20382 95
+ 1288 20
= 148 20384
imp 20385 95
all 20386
imp 20387 95
imp 20388 95
imp 20383 20389
imp 20390 95
imp 20391 95
imp 20379 20392
imp 20393 95
imp 20394 95
imp 20361 20395
imp 20396 95
imp 20397 95
all 20398
imp 20399 95
spec 1417 20 3121
= 253 17245
imp 20402 95
all 20403
imp 20404 95
* 0 17245
+ 20406 57
= 133 20407
imp 20408 95
all 20409
imp 20410 95
imp 20411 95
imp 20405 20412
imp 20413 95
* 292 148
s 20415
= 991 20416
imp 20417 95
all 20418
imp 20419 95
* 0 20416
+ 20421 989
= 288 20422
imp 20423 95
all 20424
imp 20425 95
imp 20426 95
imp 20420 20427
imp 20428 95
imp 840 20429
imp 988 20430
all 20431
all 20432
imp 20433 20331
imp 20434 95
imp 20435 95
imp 20414 20436
imp 20437 95
spec 20398 8 3121
mp 20414 3121 3121
= 758 3170
imp 20441 95
all 20442
imp 20443 95
= 10 477
imp 20445 95
all 20446
imp 20447 95
* 0 477
+ 20449 8
= 605 20450
imp 20451 95
all 20452
imp 20453 95
imp 20454 95
imp 20448 20455
imp 20456 95
s 392
* 20458 288
s 20459
= 1200 20460
imp 20461 95
all 20462
imp 20463 95
* 0 20460
+ 20465 1198
= 605 20466
imp 20467 95
all 20468
imp 20469 95
imp 20470 95
imp 20464 20471
imp 20472 95
imp 20457 20473
imp 20444 20474
* 292 605
s 20476
= 1348 20477
imp 20478 95
all 20479
imp 20480 95
* 0 20477
+ 20482 1346
= 612 20483
imp 20484 95
all 20485
imp 20486 95
imp 20487 95
imp 20481 20488
imp 20489 95
imp 621 20490
imp 17403 20491
all 20492
spec 20493 8 3121
spec 20475 0 20494
= 2708 1392
imp 20496 95
all 20497
imp 20498 95
= 3398 8
imp 20500 95
all 20501
imp 20502 95
imp 20503 11682
imp 11214 20504
= 655 20
imp 20506 95
all 20507
imp 20508 95
imp 129 12349
imp 20509 20510
all 20511
spec 146 9 3121
spec 20512 605 20513
spec 20505 882 20514
mp 988 20515 3121
spec 123 605 3121
mp 20499 20516 20517
mp 17520 20495 20518
mp 840 20519 3121
intro 20520
intro 20521
gen 20522
gen 20523
mp 20433 3121 20524
mp 20330 20525 3121
intro 20526
mp 20435 20440 20527
intro 20528
mp 20438 20439 20529
intro 20530
mp 20400 20401 20531
intro 20532
mp 1419 3121 20533
* 17526 20
s 20535
= 1088 20536
imp 20537 95
all 20538
imp 20539 95
* 0 20536
+ 20541 1086
= 133 20542
imp 20543 95
all 20544
imp 20545 95
imp 20546 95
imp 20540 20547
imp 20548 95
= 655 20536
imp 20550 95
all 20551
imp 20552 95
+ 20541 148
= 133 20554
imp 20555 95
all 20556
imp 20557 95
imp 20558 95
imp 20553 20559
imp 20560 95
* 17462 133
s 20562
= 12437 20563
imp 20564 95
all 20565
imp 20566 95
* 0 20563
+ 20568 288
= 148 20569
imp 20570 95
all 20571
imp 20572 95
imp 20573 95
imp 20567 20574
imp 20575 95
= 10 20563
imp 20577 95
all 20578
imp 20579 95
+ 20568 8
= 148 20581
imp 20582 95
all 20583
imp 20584 95
imp 20585 95
imp 20580 20586
imp 20587 95
imp 20588 14112
imp 20576 20589
* 17407 148
s 20591
= 190 20592
imp 20593 95
all 20594
imp 20595 95
* 0 20592
+ 20597 20
= 288 20598
imp 20599 95
all 20600
imp 20601 95
imp 20602 95
imp 20596 20603
imp 20604 95
= 10 20592
imp 20606 95
all 20607
imp 20608 95
+ 20597 8
= 288 20610
imp 20611 95
all 20612
imp 20613 95
imp 20614 95
imp 20609 20615
imp 20616 95
imp 20617 125
imp 20605 20618
all 20619
= 190 477
imp 20621 95
all 20622
imp 20623 95
+ 20449 20
= 605 20625
imp 20626 95
all 20627
imp 20628 95
imp 20629 95
imp 20624 20630
imp 20631 95
imp 20457 125
imp 20632 20633
all 20634
all 20635
= 612 555
imp 20637 95
all 20638
imp 20639 95
imp 20640 95
imp 553 20641
imp 20642 95
= 612 710
imp 20644 95
all 20645
imp 20646 95
imp 20647 95
imp 709 20648
imp 20649 95
imp 20650 125
imp 20643 20651
all 20652
all 20653
all 20654
spec 723 20 3121
spec 20655 8 20656
spec 20636 654 20657
spec 20620 133 20658
spec 20590 6686 20659
mp 20561 20660 3121
= 12437 656
imp 20662 95
all 20663
imp 20664 95
= 12490 882
imp 20666 95
all 20667
imp 20668 95
* 882 133
s 20670
= 10 20671
imp 20672 95
all 20673
imp 20674 95
* 0 20671
+ 20676 8
= 148 20677
imp 20678 95
all 20679
imp 20680 95
imp 20681 95
imp 20675 20682
imp 20683 95
= 853 20563
imp 20685 95
all 20686
imp 20687 95
+ 20568 851
= 148 20689
imp 20690 95
all 20691
imp 20692 95
imp 20693 95
imp 20688 20694
imp 20695 95
imp 20684 20696
imp 20669 20697
imp 17520 20430
all 20699
spec 20700 148 3121
spec 20698 0 20701
spec 113 654 3121
mp 20665 20702 20703
mp 20330 20704 3121
mp 20549 20661 20705
mp 20309 20534 20706
intro 20707
mp 20312 20354 20708
intro 20709
mp 20353 3121 20710
intro 20711
gen 20712
mp 20332 20346 20713
intro 20714
dne 20715
intro 20716
mp 1143 3121 3121
intro 20718
intro 20719
mp 1145 3121 20720
intro 20721
dne 20722
mp 1143 20717 20723
intro 20724
mp 889 3121 3121
intro 20726
intro 20727
mp 1145 3121 20728
intro 20729
dne 20730
mp 889 20725 20731
intro 20732
mp 1146 3121 3121
intro 20734
intro 20735
mp 1148 3121 20736
intro 20737
dne 20738
mp 1146 20733 20739
intro 20740
mp 268 3121 3121
intro 20742
intro 20743
mp 1148 3121 20744
intro 20745
dne 20746
mp 268 20741 20747
intro 20748
mp 1149 20749 3121
mp 20315 3121 20750
intro 20751
gen 20752
mp 1151 3121 20753
intro 20754
dne 20755
mp 20308 3121 20756
intro 20757
gen 20758
mp 1154 3121 20759
intro 20760
dne 20761
intro 20762
gen 20763
gen 20764
gen 20765
mp 1167 20307 20766
intro 20767
= 8 57
= 20 57
= 655 17245
imp 20771 95
all 20772
imp 20773 95
+ 20406 148
= 133 20775
imp 20776 95
all 20777
imp 20778 95
imp 20779 95
imp 20774 20780
imp 20781 95
= 10 17245
imp 20783 95
all 20784
imp 20785 95
+ 20406 8
= 133 20787
imp 20788 95
all 20789
imp 20790 95
imp 20791 95
imp 20786 20792
imp 20793 95
imp 20794 6852
imp 20782 20795
= 190 17317
imp 20797 95
all 20798
imp 20799 95
* 0 17317
+ 20801 20
= 148 20802
imp 20803 95
all 20804
imp 20805 95
imp 20806 95
imp 20800 20807
imp 20808 95
= 10 17317
imp 20810 95
all 20811
imp 20812 95
+ 20801 8
= 148 20814
imp 20815 95
all 20816
imp 20817 95
imp 20818 95
imp 20813 20819
imp 20820 95
imp 20821 125
imp 20809 20822
all 20823
= 605 555
imp 20825 95
all 20826
imp 20827 95
imp 20828 95
imp 553 20829
imp 20830 95
= 605 710
imp 20832 95
all 20833
imp 20834 95
imp 20835 95
imp 709 20836
imp 20837 95
imp 20838 125
imp 20831 20839
all 20840
all 20841
all 20842
spec 723 8 3121
spec 20843 0 20844
spec 721 1 20845
spec 20824 20 20846
spec 20796 57 20847
mp 1116 20848 3121
mp 268 20849 3121
intro 20850
mp 1116 3121 3121
intro 20852
intro 20853
mp 1118 3121 20854
intro 20855
dne 20856
mp 1116 20851 20857
intro 20858
mp 1104 3121 3121
intro 20860
intro 20861
mp 1118 3121 20862
intro 20863
dne 20864
mp 1104 20859 20865
intro 20866
mp 1119 3121 3121
intro 20868
intro 20869
mp 1121 3121 20870
intro 20871
dne 20872
mp 1119 20867 20873
intro 20874
mp 1121 3121 20744
intro 20876
dne 20877
mp 268 20875 20878
intro 20879
mp 1122 20880 3121
mp 20770 3121 20881
intro 20882
gen 20883
mp 1124 3121 20884
intro 20885
dne 20886
mp 20769 3121 20887
intro 20888
gen 20889
mp 1127 3121 20890
intro 20891
dne 20892
intro 20893
gen 20894
gen 20895
mp 1131 20768 20896
intro 20897
= 8649 20
spec 9607 65 3121
* 288 75
= 20901 0
* 9977 8
= 20903 0
= 20903 70
refl 8648
law 20906
subst 20905 2258 133 3121 20907
subst 20904 347 20 3121 20908
= 0 20903
spec 10421 0 10427
subst 20910 8648 8649 20911 20907
subst 20902 8648 20 20909 20912
mp 20899 20900 20913
intro 20914
mp 9609 3121 20915
intro 20916
gen 20917
mp 350 3121 20918
intro 20919
dne 20920
mp 2456 3121 20921
intro 20922
gen 20923
mp 350 3121 20924
intro 20925
dne 20926
intro 20927
intro 20928
gen 20929
gen 20930
gen 20931
mp 1085 20898 20932
intro 20933
mp 1070 3121 4349
intro 20935
dne 20936
mp 1067 20937 3121
intro 20938
gen 20939
intro 20940
gen 20941
gen 20942
mp 1076 20934 20943
intro 20944
= 54 133
imp 20946 95
all 20947
imp 20948 95
spec 934 20 3121
subst 590 0 1 3121 14350
mp 20949 20950 20951
mp 936 3121 20952
intro 20953
intro 20954
intro 20955
gen 20956
gen 20957
gen 20958
mp 951 20945 20959
intro 20960
subst 11103 54 8 3121 11100
subst 2367 54 1 11104 20962
mp 981 3121 20963
intro 20964
gen 20965
mp 932 3121 20966
intro 20967
dne 20968
intro 20969
gen 20970
mp 935 20961 20971
intro 20972
imp 1155 95
all 20974
imp 20975 95
imp 927 20976
all 20977
imp 1128 95
all 20979
imp 20980 95
ind 927
spec 20979 57 3121
spec 323 0 3121
mp 323 20983 20984
intro 20985
mp 20981 20982 20986
imp 20046 95
all 20988
imp 20989 95
spec 20988 1474 3121
s 10182
+ 20992 0
= 20993 17528
imp 20994 95
all 20995
imp 20996 95
+ 17533 10182
= 20 20998
imp 20999 95
all 21000
imp 21001 95
imp 21002 95
imp 20997 21003
imp 21004 95
imp 21005 95
imp 20011 21006
imp 21007 95
imp 21008 95
imp 268 21009
imp 21010 95
imp 21011 95
all 21012
imp 21013 95
imp 21014 95
all 21015
imp 21016 95
imp 1034 21017
s 13227
+ 21019 0
= 21020 895
imp 21021 95
all 21022
imp 21023 95
+ 900 13227
= 20 21025
imp 21026 95
all 21027
imp 21028 95
imp 21029 95
imp 21024 21030
imp 21031 95
imp 21032 95
imp 19318 21033
imp 21034 95
imp 21035 95
imp 268 21036
imp 21037 95
imp 21038 95
all 21039
imp 21040 95
imp 21041 95
all 21042
imp 21043 95
imp 1227 21044
all 21045
spec 923 20 3121
spec 21046 8 21047
spec 21018 0 21048
mp 881 21049 3121
mp 920 20991 21050
intro 21051
mp 20990 3121 21052
intro 21053
gen 21054
mp 926 3121 21055
intro 21056
dne 21057
intro 21058
gen 21059
mp 20978 20987 21060
gen 21061
mp 929 20973 21062
intro 21063
s 10598
+ 21065 0
= 21066 17528
imp 21067 95
all 21068
imp 21069 95
+ 17533 10598
= 20 21071
imp 21072 95
all 21073
imp 21074 95
imp 21075 95
imp 21070 21076
imp 21077 95
imp 21078 95
imp 20011 21079
imp 21080 95
imp 21081 95
imp 268 21082
imp 21083 95
imp 21084 95
all 21085
imp 21086 95
imp 21087 95
all 21088
imp 21089 95
s 10191
+ 21091 0
= 21092 17464
imp 21093 95
all 21094
imp 21095 95
+ 17469 10191
= 20 21097
imp 21098 95
all 21099
imp 21100 95
imp 21101 95
imp 21096 21102
imp 21103 95
imp 21104 95
imp 20100 21105
imp 21106 95
imp 21107 95
imp 268 21108
imp 21109 95
imp 21110 95
all 21111
imp 21112 95
imp 21113 95
all 21114
imp 21115 95
= 10 474
imp 21117 95
all 21118
imp 21119 95
* 0 474
+ 21121 8
= 605 21122
imp 21123 95
all 21124
imp 21125 95
imp 21126 95
imp 21120 21127
imp 21128 95
imp 21129 287
imp 17458 21130
all 21131
all 21132
imp 21133 95
imp 21104 21134
imp 21135 95
imp 21136 95
all 21137
imp 21138 95
imp 21139 95
all 21140
imp 621 287
imp 17403 21142
all 21143
all 21144
imp 21145 95
imp 17422 21146
imp 21147 95
imp 21148 95
all 21149
imp 21150 95
imp 21151 95
all 21152
imp 21153 95
= 816 785
imp 21155 95
all 21156
imp 21157 95
imp 21158 95
imp 782 21159
imp 21160 95
imp 21161 287
imp 776 21162
all 21163
all 21164
imp 21165 95
imp 772 21166
imp 21167 95
imp 21168 95
all 21169
imp 21170 95
imp 21171 95
all 21172
imp 21173 95
all 21174
all 21175
spec 808 8 3121
spec 21176 0 21177
spec 806 392 21178
spec 21154 2542 21179
* 605 783
s 21181
+ 21182 0
= 21183 17409
imp 21184 95
all 21185
imp 21186 95
+ 17414 21181
= 20 21188
imp 21189 95
all 21190
imp 21191 95
imp 21192 95
imp 21187 21193
imp 21194 95
imp 21195 95
imp 20175 21196
imp 21197 95
imp 21198 95
imp 268 21199
imp 21200 95
imp 21201 95
all 21202
imp 21203 95
imp 21204 95
all 21205
imp 21206 95
imp 18577 1697
all 21208
all 21209
* 612 816
s 21211
+ 21212 0
= 21213 18583
imp 21214 95
all 21215
imp 21216 95
+ 18588 21211
= 20 21218
imp 21219 95
all 21220
imp 21221 95
imp 21222 95
imp 21217 21223
imp 21224 95
imp 21225 95
imp 21210 21226
imp 21227 95
imp 21228 95
imp 268 21229
imp 21230 95
imp 21231 95
all 21232
imp 21233 95
imp 21234 95
all 21235
imp 21236 95
= 133 261
imp 21238 95
all 21239
imp 21240 95
imp 21241 95
imp 259 21242
imp 21243 95
= 288 1353
imp 21245 95
all 21246
imp 21247 95
imp 21248 95
imp 1352 21249
imp 21250 95
imp 20339 21251
imp 17403 21252
all 21253
all 21254
= 133 21188
imp 21256 95
all 21257
imp 21258 95
imp 21259 95
imp 21187 21260
imp 21261 95
imp 21262 95
imp 21255 21263
imp 21264 95
imp 21265 95
imp 21244 21266
imp 21267 95
imp 21268 95
all 21269
imp 21270 95
spec 21235 8 3121
spec 21269 0 3121
= 253 17317
imp 21274 95
all 21275
imp 21276 95
+ 20801 57
= 148 21278
imp 21279 95
all 21280
imp 21281 95
imp 21282 95
imp 21277 21283
imp 21284 95
= 325 882
imp 21286 95
all 21287
imp 21288 95
= 325 1392
imp 21290 95
all 21291
imp 21292 95
* 57 148
s 21294
= 10 21295
imp 21296 95
all 21297
imp 21298 95
* 0 21295
+ 21300 8
= 288 21301
imp 21302 95
all 21303
imp 21304 95
imp 21305 95
imp 21299 21306
imp 21307 95
imp 21308 20794
imp 21293 21309
spec 21132 1 3121
spec 21310 57 21311
spec 329 288 3121
mp 21289 21312 21313
mp 21285 21314 3121
mp 268 3121 21315
= 8 612
imp 21317 95
* 292 288
s 21319
= 1200 21320
imp 21321 95
all 21322
imp 21323 95
* 0 21320
+ 21325 1198
= 605 21326
imp 21327 95
all 21328
imp 21329 95
imp 21330 95
imp 21324 21331
imp 21332 95
+ 292 0
= 21334 3170
imp 21335 95
all 21336
imp 21337 95
+ 20458 0
= 21339 3287
imp 21340 95
all 21341
imp 21342 95
* 20458 605
s 21344
= 10 21345
imp 21346 95
all 21347
imp 21348 95
* 0 21345
+ 21350 8
= 612 21351
imp 21352 95
all 21353
imp 21354 95
imp 21355 95
imp 21349 21356
imp 21357 95
* 20458 148
s 21359
= 10 21360
imp 21361 95
all 21362
imp 21363 95
* 0 21360
+ 21365 8
= 288 21366
imp 21367 95
all 21368
imp 21369 95
imp 21370 95
imp 21364 21371
imp 21372 95
imp 21358 21373
imp 21343 21374
imp 792 21129
imp 18577 21376
all 21377
spec 21378 9 3121
spec 21375 10203 21379
= 21339 9
imp 21381 95
all 21382
imp 21383 95
imp 11682 21384
spec 196 9 3121
spec 21385 612 21386
mp 1278 21387 3121
mp 21338 21380 21388
* 392 605
s 21390
= 10 21391
imp 21392 95
all 21393
imp 21394 95
* 0 21391
+ 21396 8
= 612 21397
imp 21398 95
all 21399
imp 21400 95
imp 21401 95
imp 21395 21402
imp 21403 95
= 1348 21345
imp 21405 95
all 21406
imp 21407 95
+ 21350 1346
= 612 21409
imp 21410 95
all 21411
imp 21412 95
imp 21413 95
imp 21408 21414
imp 21415 95
imp 21404 21416
imp 11230 21417
* 292 612
s 21419
= 1684 21420
imp 21421 95
all 21422
imp 21423 95
* 0 21420
+ 21425 1682
= 783 21426
imp 21427 95
all 21428
imp 21429 95
imp 21430 95
imp 21424 21431
imp 21432 95
imp 792 21433
imp 3166 21434
all 21435
spec 21436 8 3121
spec 21418 0 21437
mp 1278 21438 3121
all 21378
imp 18616 826
all 21441
all 21442
= 758 3287
imp 21444 95
all 21445
imp 21446 95
imp 717 21404
imp 21447 21448
imp 21443 21449
= 190 5025
imp 21451 95
all 21452
imp 21453 95
* 189 816
s 21455
= 10 21456
imp 21457 95
all 21458
imp 21459 95
* 0 21456
+ 21461 8
= 1345 21462
imp 21463 95
all 21464
imp 21465 95
imp 21466 95
imp 21460 21467
imp 21468 95
imp 21469 792
imp 21454 21470
all 21471
all 21472
imp 21129 792
imp 18577 21474
imp 21473 21475
all 21476
* 189 1345
s 21478
= 10 21479
imp 21480 95
all 21481
imp 21482 95
* 0 21479
+ 21484 8
= 1681 21485
imp 21486 95
all 21487
imp 21488 95
imp 21489 95
imp 21483 21490
imp 21491 95
imp 21492 825
imp 604 21493
all 21494
all 21495
imp 621 825
imp 833 21497
imp 21496 21498
all 21499
all 21500
* 189 1681
s 21502
= 10 21503
imp 21504 95
all 21505
imp 21506 95
* 0 21503
+ 21508 8
= 2715 21509
imp 21510 95
all 21511
imp 21512 95
imp 21513 95
imp 21507 21514
imp 21515 95
= 1345 614
imp 21517 95
all 21518
imp 21519 95
imp 21520 95
imp 611 21521
imp 21522 95
imp 21516 21523
imp 604 21524
all 21525
all 21526
= 783 736
imp 21528 95
all 21529
imp 21530 95
imp 21531 95
imp 734 21532
imp 21533 95
imp 21534 21469
imp 833 21535
imp 21527 21536
all 21537
all 21538
all 21539
* 189 2715
s 21541
= 10 21542
imp 21543 95
all 21544
imp 21545 95
* 0 21542
+ 21547 8
= 3406 21548
imp 21549 95
all 21550
imp 21551 95
imp 21552 95
imp 21546 21553
imp 21554 95
imp 21555 621
imp 604 21556
all 21557
all 21558
imp 840 21492
imp 833 21560
imp 21559 21561
all 21562
all 21563
all 21564
all 21565
= 3580 818
imp 21567 95
all 21568
imp 21569 95
imp 21570 95
imp 815 21571
imp 21572 95
imp 21573 621
imp 604 21574
all 21575
all 21576
= 2715 614
imp 21578 95
all 21579
imp 21580 95
imp 21581 95
imp 611 21582
imp 21583 95
imp 840 21584
imp 833 21585
imp 21577 21586
all 21587
all 21588
all 21589
all 21590
all 21591
spec 849 288 3121
spec 21592 148 21593
spec 21566 133 21594
spec 21540 20 21595
spec 21501 1392 21596
spec 21477 8 21597
spec 21450 0 21598
mp 21440 21599 3121
mp 17458 21600 3121
mp 287 21601 3121
mp 21129 21439 21602
mp 21333 21389 21603
intro 21604
imp 2368 11682
imp 142 21606
spec 231 8 3121
spec 21607 612 21608
spec 17860 612 17861
mp 17458 21610 3121
mp 5130 21609 21611
mp 21318 21612 3121
mp 1278 21605 21613
mp 1212 3121 21614
intro 21615
s 10125
+ 21617 0
s 9
* 21619 148
s 21620
= 21618 21621
imp 21622 95
all 21623
imp 21624 95
* 0 21621
+ 21626 10125
= 288 21627
imp 21628 95
all 21629
imp 21630 95
imp 21631 95
imp 21625 21632
imp 21633 95
subst 970 8 612 3121 6862
* 18620 148
s 21636
= 1348 21637
imp 21638 95
all 21639
imp 21640 95
* 0 21637
+ 21642 1346
= 288 21643
imp 21644 95
all 21645
imp 21646 95
imp 21647 95
imp 21641 21648
imp 21649 95
* 3170 133
s 21651
= 10 21652
imp 21653 95
all 21654
imp 21655 95
* 0 21652
+ 21657 8
= 148 21658
imp 21659 95
all 21660
imp 21661 95
imp 21662 95
imp 21656 21663
imp 21664 95
= 12503 21652
imp 21666 95
all 21667
imp 21668 95
+ 21657 612
= 148 21670
imp 21671 95
all 21672
imp 21673 95
imp 21674 95
imp 21669 21675
imp 21676 95
+ 3170 0
* 3287 148
s 21679
= 21678 21680
imp 21681 95
all 21682
imp 21683 95
* 0 21680
+ 21685 783
= 288 21686
imp 21687 95
all 21688
imp 21689 95
imp 21690 95
imp 21684 21691
imp 21692 95
= 10 21680
imp 21694 95
all 21695
imp 21696 95
+ 21685 8
= 288 21698
imp 21699 95
all 21700
imp 21701 95
imp 21702 95
imp 21697 21703
imp 21704 95
imp 21705 4145
imp 21693 21706
* 4780 288
s 21708
= 190 21709
imp 21710 95
all 21711
imp 21712 95
* 0 21709
+ 21714 20
= 605 21715
imp 21716 95
all 21717
imp 21718 95
imp 21719 95
imp 21713 21720
imp 21721 95
= 10 21709
imp 21723 95
all 21724
imp 21725 95
+ 21714 8
= 605 21727
imp 21728 95
all 21729
imp 21730 95
imp 21731 95
imp 21726 21732
imp 21733 95
imp 21734 125
imp 21722 21735
all 21736
= 190 21391
imp 21738 95
all 21739
imp 21740 95
+ 21396 20
= 612 21742
imp 21743 95
all 21744
imp 21745 95
imp 21746 95
imp 21741 21747
imp 21748 95
imp 21404 125
imp 21749 21750
all 21751
all 21752
= 783 555
imp 21754 95
all 21755
imp 21756 95
imp 21757 95
imp 553 21758
imp 21759 95
= 783 710
imp 21761 95
all 21762
imp 21763 95
imp 21764 95
imp 709 21765
imp 21766 95
imp 21767 125
imp 21760 21768
all 21769
all 21770
all 21771
spec 723 133 3121
spec 21772 20 21773
spec 21753 612 21774
spec 21737 605 21775
spec 21707 0 21776
* 3170 288
s 21778
= 12503 21779
imp 21780 95
all 21781
imp 21782 95
* 0 21779
+ 21784 612
= 605 21785
imp 21786 95
all 21787
imp 21788 95
imp 21789 95
imp 21783 21790
imp 21791 95
= 21678 3170
imp 21793 95
all 21794
imp 21795 95
+ 3287 0
= 21797 3287
imp 21798 95
all 21799
imp 21800 95
* 3287 605
s 21802
= 10 21803
imp 21804 95
all 21805
imp 21806 95
* 0 21803
+ 21808 8
= 612 21809
imp 21810 95
all 21811
imp 21812 95
imp 21813 95
imp 21807 21814
imp 21815 95
imp 21816 21705
imp 21801 21817
spec 21378 612 3121
spec 21818 605 21819
spec 113 1392 3121
mp 21796 21820 21821
mp 21792 21822 3121
mp 21677 21777 21823
= 190 518
imp 21825 95
all 21826
imp 21827 95
* 0 518
+ 21829 20
= 288 21830
imp 21831 95
all 21832
imp 21833 95
imp 21834 95
imp 21828 21835
imp 21836 95
subst 21837 8 612 3121 3121
mp 21665 21824 21838
subst 21650 605 0 21839 3121
subst 21634 612 8 21635 21840
mp 1212 3121 21841
intro 21842
mp 21318 21616 21843
intro 21844
dne 21845
intro 21846
intro 21847
gen 21848
gen 21849
mp 20100 3121 21850
mp 21104 21851 3121
intro 21852
mp 21107 21316 21853
intro 21854
mp 21110 21273 21855
intro 21856
mp 21271 21272 21857
intro 21858
intro 21859
mp 21133 3121 3121
intro 21861
intro 21862
mp 21135 3121 21863
intro 21864
dne 21865
mp 21133 21860 21866
intro 21867
mp 21104 3121 3121
intro 21869
intro 21870
mp 21135 3121 21871
intro 21872
dne 21873
mp 21104 21868 21874
intro 21875
mp 21136 21876 3121
mp 21237 3121 21877
intro 21878
gen 21879
mp 21138 3121 21880
intro 21881
dne 21882
mp 21207 3121 21883
intro 21884
gen 21885
mp 21141 21180 21886
intro 21887
dne 21888
intro 21889
mp 772 3121 3121
intro 21891
intro 21892
mp 871 3121 21893
intro 21894
dne 21895
mp 772 21890 21896
intro 21897
mp 869 3121 3121
intro 21899
intro 21900
mp 871 3121 21901
intro 21902
dne 21903
mp 869 21898 21904
intro 21905
mp 872 3121 3121
intro 21907
intro 21908
mp 874 3121 21909
intro 21910
dne 21911
mp 872 21906 21912
intro 21913
mp 874 3121 20744
intro 21915
dne 21916
mp 268 21914 21917
intro 21918
mp 875 21919 3121
mp 21116 3121 21920
intro 21921
gen 21922
mp 877 3121 21923
intro 21924
dne 21925
mp 21090 3121 21926
intro 21927
gen 21928
mp 880 3121 21929
intro 21930
dne 21931
intro 21932
gen 21933
gen 21934
gen 21935
mp 924 21064 21936
intro 21937
* 392 612
s 21939
= 10 21940
imp 21941 95
all 21942
imp 21943 95
* 0 21940
+ 21945 8
= 783 21946
imp 21947 95
all 21948
imp 21949 95
imp 21950 95
imp 21944 21951
imp 21952 95
imp 21953 95
all 21954
imp 825 95
all 21956
imp 21957 95
= 1345 280
imp 21959 95
all 21960
imp 21961 95
imp 21962 95
imp 278 21963
imp 21964 95
imp 21965 95
all 21966
imp 21967 95
all 21968
spec 429 605 3121
spec 21969 288 21970
spec 21958 8 21971
= 190 21940
imp 21973 95
all 21974
imp 21975 95
+ 21945 20
= 783 21977
imp 21978 95
all 21979
imp 21980 95
imp 21981 95
imp 21976 21982
imp 21983 95
* 654 783
s 21985
= 10 21986
imp 21987 95
all 21988
imp 21989 95
* 0 21986
+ 21991 8
= 816 21992
imp 21993 95
all 21994
imp 21995 95
imp 21996 95
imp 21990 21997
imp 21998 95
* 654 605
s 22000
= 190 22001
imp 22002 95
all 22003
imp 22004 95
* 0 22001
+ 22006 20
= 612 22007
imp 22008 95
all 22009
imp 22010 95
imp 22011 95
imp 22005 22012
imp 22013 95
= 10 22001
imp 22015 95
all 22016
imp 22017 95
+ 22006 8
= 612 22019
imp 22020 95
all 22021
imp 22022 95
imp 22023 95
imp 22018 22024
imp 22025 95
imp 22026 125
imp 22014 22027
* 656 612
s 22029
= 190 22030
imp 22031 95
all 22032
imp 22033 95
* 0 22030
+ 22035 20
= 783 22036
imp 22037 95
all 22038
imp 22039 95
imp 22040 95
imp 22034 22041
imp 22042 95
= 10 22030
imp 22044 95
all 22045
imp 22046 95
+ 22035 8
= 783 22048
imp 22049 95
all 22050
imp 22051 95
imp 22052 95
imp 22047 22053
imp 22054 95
imp 22055 125
imp 22043 22056
all 22057
* 392 783
s 22059
= 190 22060
imp 22061 95
all 22062
imp 22063 95
* 0 22060
+ 22065 20
= 816 22066
imp 22067 95
all 22068
imp 22069 95
imp 22070 95
imp 22064 22071
imp 22072 95
= 10 22060
imp 22074 95
all 22075
imp 22076 95
+ 22065 8
= 816 22078
imp 22079 95
all 22080
imp 22081 95
imp 22082 95
imp 22077 22083
imp 22084 95
imp 22085 125
imp 22073 22086
all 22087
all 22088
= 1345 555
imp 22090 95
all 22091
imp 22092 95
imp 22093 95
imp 553 22094
imp 22095 95
= 1345 710
imp 22097 95
all 22098
imp 22099 95
imp 22100 95
imp 709 22101
imp 22102 95
imp 22103 125
imp 22096 22104
all 22105
all 22106
all 22107
spec 723 288 3121
spec 22108 148 22109
spec 22089 20 22110
spec 22058 0 22111
spec 22028 8 22112
= 758 148
imp 22114 95
all 22115
imp 22116 95
= 655 288
imp 22118 95
all 22119
imp 22120 95
imp 21999 22026
imp 22121 22122
imp 776 21470
all 22124
spec 22125 20 3121
spec 22123 0 22126
mp 22117 22127 3121
mp 21953 22128 3121
mp 20457 22113 22129
mp 20632 22130 3121
subst 21999 0 8 22131 3121
mp 21984 3121 22132
intro 22133
gen 22134
mp 21955 21972 22135
intro 22136
dne 22137
intro 22138
intro 22139
intro 22140
gen 22141
gen 22142
gen 22143
gen 22144
gen 22145
gen 22146
gen 22147
mp 850 21938 22148
intro 22149
imp 457 377
imp 338 22151
all 22152
+ 288 20
+ 22154 0
= 22155 8
imp 22156 95
all 22157
imp 22158 95
imp 22159 95
imp 22153 22160
imp 22161 95
imp 22162 95
imp 338 22163
imp 22164 95
imp 22165 95
all 22166
+ 605 133
+ 22168 0
= 22169 8
imp 22170 95
all 22171
imp 22172 95
imp 22173 95
imp 380 22174
imp 22175 95
imp 22176 95
imp 338 22177
imp 22178 95
imp 22179 95
all 22180
imp 22181 95
spec 390 134 3121
spec 22182 8 22183
imp 825 287
imp 988 22185
all 22186
all 22187
imp 22188 95
imp 1179 22189
imp 22190 95
imp 22191 95
all 22192
imp 22193 95
imp 22194 95
all 22195
imp 22196 95
imp 792 743
imp 776 22198
all 22199
all 22200
imp 22201 95
all 22202
imp 15919 377
imp 338 22204
all 22205
imp 825 743
imp 988 22207
all 22208
all 22209
imp 22210 95
all 22211
imp 22212 95
imp 12401 22213
imp 22206 22214
imp 338 22215
imp 21469 743
imp 604 22217
all 22218
all 22219
imp 22220 95
all 22221
imp 22222 95
imp 16006 22223
imp 380 22224
imp 338 22225
all 22226
= 1681 614
imp 22228 95
all 22229
imp 22230 95
imp 22231 95
imp 611 22232
imp 22233 95
imp 22234 743
imp 604 22235
all 22236
all 22237
imp 22238 95
all 22239
imp 22240 95
imp 20503 22241
imp 380 22242
imp 338 22243
all 22244
all 22245
spec 756 148 3121
spec 22246 133 22247
spec 22227 20 22248
spec 22216 0 22249
mp 338 22250 3121
mp 22153 22251 3121
= 1440 22154
imp 22253 95
all 22254
imp 22255 95
= 1675 22168
imp 22257 95
all 22258
imp 22259 95
imp 22173 12401
imp 22260 22261
imp 129 16006
imp 15970 22263
all 22264
spec 146 148 3121
spec 22265 13897 22266
spec 22262 0 22267
= 13897 13897
spec 22254 8 3121
refl 13897
law 22271
mp 22269 22270 22272
intro 22273
mp 22256 22268 22274
mp 22159 22275 3121
mp 11497 22252 22276
= 12437 1283
imp 22278 95
all 22279
imp 22280 95
+ 1288 288
= 20 22282
imp 22283 95
all 22284
imp 22285 95
imp 22286 95
imp 22281 22287
imp 22288 95
imp 21469 287
imp 1278 22290
all 22291
all 22292
imp 22293 95
imp 22289 22294
imp 22295 95
imp 22296 95
all 22297
imp 22298 95
imp 22299 95
all 22300
imp 22301 95
s 17888
= 655 22303
imp 22304 95
all 22305
imp 22306 95
* 0 22303
+ 22308 148
= 8 22309
imp 22310 95
all 22311
imp 22312 95
imp 22313 95
imp 22307 22314
imp 22315 95
= 148 21122
imp 22317 95
all 22318
imp 22319 95
imp 22320 95
imp 21120 22321
imp 22322 95
= 133 21122
imp 22324 95
all 22325
imp 22326 95
imp 22327 95
imp 21120 22328
imp 22329 95
imp 22323 22330
imp 988 22331
all 22332
all 22333
imp 22334 95
imp 22316 22335
imp 22336 95
imp 22337 95
all 22338
imp 15919 509
imp 338 22340
all 22341
imp 12405 590
imp 338 22343
all 22344
* 882 148
s 22346
= 190 22347
imp 22348 95
all 22349
imp 22350 95
* 0 22347
+ 22352 20
= 8 22353
imp 22354 95
all 22355
imp 22356 95
imp 22357 95
imp 22351 22358
imp 22359 95
= 288 614
imp 22361 95
all 22362
imp 22363 95
imp 22364 95
imp 611 22365
imp 22366 95
imp 22367 628
imp 1278 22368
all 22369
all 22370
imp 22371 95
imp 22360 22372
imp 22373 95
imp 22374 95
all 22375
imp 22376 95
imp 373 22377
imp 22345 22378
imp 586 22379
imp 373 461
imp 338 22381
all 22382
= 8 20625
imp 22384 95
all 22385
imp 22386 95
imp 22387 95
imp 20624 22388
imp 22389 95
= 605 785
imp 22391 95
all 22392
imp 22393 95
imp 22394 95
imp 782 22395
imp 22396 95
= 133 785
imp 22398 95
all 22399
imp 22400 95
imp 22401 95
imp 782 22402
imp 22403 95
imp 22397 22404
imp 604 22405
all 22406
all 22407
imp 22408 95
imp 22390 22409
imp 22410 95
imp 22411 95
all 22412
imp 22413 95
imp 457 22414
imp 22383 22415
imp 453 22416
all 22417
spec 644 0 3121
spec 643 8 22419
spec 22418 133 22420
spec 22380 20 22421
mp 334 22422 3121
mp 22342 22423 3121
= 22169 20
imp 22425 95
all 22426
imp 22427 95
= 134 22168
imp 22429 95
all 22430
imp 22431 95
+ 612 148
= 149 22433
imp 22434 95
all 22435
imp 22436 95
+ 22433 0
= 22438 8
imp 22439 95
all 22440
imp 22441 95
imp 22442 728
imp 22437 22443
spec 11500 22154 11501
spec 22444 8 22445
+ 20 288
= 22447 22154
spec 22430 288 3121
spec 13560 288 13561
mp 22448 22449 22450
intro 22451
mp 22432 22446 22452
mp 22428 22453 3121
mp 138 22424 22454
= 12490 1394
imp 22456 95
all 22457
imp 22458 95
+ 1399 605
= 20 22460
imp 22461 95
all 22462
imp 22463 95
imp 22464 95
imp 22459 22465
imp 22466 95
imp 21492 287
imp 1388 22468
all 22469
all 22470
imp 22471 95
imp 22467 22472
imp 22473 95
imp 22474 95
all 22475
imp 22476 95
imp 22477 95
all 22478
imp 22479 95
spec 22478 0 3121
imp 825 22330
imp 988 22482
all 22483
all 22484
imp 22485 95
imp 22316 22486
imp 22487 95
spec 22297 20 3121
mp 22316 3121 3121
= 288 21397
imp 22491 95
all 22492
imp 22493 95
imp 22494 95
imp 21395 22495
imp 22496 95
= 148 21397
imp 22498 95
all 22499
imp 22500 95
imp 22501 95
imp 21395 22502
imp 22503 95
imp 22497 22504
imp 11214 22505
= 288 785
imp 22507 95
all 22508
imp 22509 95
imp 22510 95
imp 782 22511
imp 22512 95
imp 22397 22513
imp 1388 22514
all 22515
spec 22516 8 3121
spec 22506 0 22517
mp 988 22518 3121
* 392 816
s 22520
= 10 22521
imp 22522 95
all 22523
imp 22524 95
* 0 22521
+ 22526 8
= 1345 22527
imp 22528 95
all 22529
imp 22530 95
imp 22531 95
imp 22525 22532
imp 22533 95
imp 22534 22497
imp 11214 22535
imp 21492 22397
imp 1388 22537
all 22538
spec 22539 8 3121
spec 22536 0 22540
mp 988 22541 3121
mp 825 22542 3121
mp 22323 22519 22543
intro 22544
intro 22545
gen 22546
gen 22547
mp 22485 22490 22548
intro 22549
mp 22488 22489 22550
intro 22551
mp 22299 22481 22552
intro 22553
intro 22554
mp 22334 3121 3121
intro 22556
intro 22557
mp 22336 3121 22558
intro 22559
dne 22560
mp 22334 22555 22561
intro 22562
intro 22490
intro 22564
mp 22336 3121 22565
intro 22566
dne 22567
mp 22316 22563 22568
intro 22569
mp 22337 22570 3121
mp 22480 3121 22571
intro 22572
gen 22573
mp 22339 22455 22574
intro 22575
dne 22576
mp 22302 3121 22577
intro 22578
gen 22579
mp 22203 22277 22580
intro 22581
dne 22582
intro 22583
mp 22159 3121 3121
intro 22585
intro 22586
mp 22161 3121 22587
intro 22588
dne 22589
mp 22159 22584 22590
intro 22591
mp 22153 3121 3121
intro 22593
intro 22594
mp 22161 3121 22595
intro 22596
dne 22597
mp 22153 22592 22598
intro 22599
mp 22162 3121 3121
intro 22601
intro 22602
mp 22164 3121 22603
intro 22604
dne 22605
mp 22162 22600 22606
intro 22607
mp 338 3121 3121
intro 22609
intro 22610
mp 22164 3121 22611
intro 22612
dne 22613
mp 338 22608 22614
intro 22615
mp 22165 22616 3121
mp 22197 3121 22617
intro 22618
gen 22619
mp 22167 22184 22620
intro 22621
dne 22622
gen 22623
gen 22624
gen 22625
gen 22626
mp 809 22150 22627
intro 22628
imp 792 22330
imp 2409 22630
all 22631
all 22632
imp 22633 95
all 22634
imp 22635 95
imp 373 22636
all 22637
spec 22637 8 3121
mp 11552 22639 11578
intro 22640
= 190 654
imp 22642 95
all 22643
imp 22644 95
imp 22645 22630
all 22646
all 22647
imp 22648 95
all 22649
imp 22650 95
imp 516 22651
imp 22637 22652
all 22653
= 5 20
imp 22655 95
all 22656
imp 22657 95
imp 272 744
all 22659
all 22660
imp 22661 95
all 22662
imp 22663 95
imp 22658 22664
ind 22637
= 1 280
imp 22667 95
all 22668
imp 22669 95
imp 22670 95
imp 278 22671
imp 22672 95
imp 21129 22673
imp 272 22674
all 22675
all 22676
spec 22662 1 3121
= 190 20
imp 22679 95
all 22680
imp 22681 95
spec 202 8 3121
= 758 1
imp 22684 95
all 22685
imp 22686 95
imp 118 11682
imp 22687 22688
spec 20512 1 20513
spec 22689 8 22690
mp 272 22691 3121
spec 118 8 3121
mp 22658 22692 22693
mp 22682 22683 22694
intro 22695
dne 22696
intro 22697
intro 22698
gen 22699
gen 22700
mp 22677 22678 22701
intro 22702
intro 22703
mp 22665 22666 22704
mp 373 3121 3121
= 190 656
imp 22707 95
all 22708
imp 22709 95
imp 825 628
imp 22710 22711
all 22712
all 22713
imp 22714 95
all 22715
imp 22716 95
imp 21404 95
all 22718
imp 792 95
all 22720
imp 22721 95
= 816 280
imp 22723 95
all 22724
imp 22725 95
imp 22726 95
imp 278 22727
imp 22728 95
imp 22729 95
all 22730
imp 22731 95
all 22732
spec 429 288 3121
spec 22733 148 22734
spec 22722 8 22735
imp 21469 22404
imp 886 22737
all 22738
all 22739
imp 22740 95
all 22741
imp 22742 95
* 654 288
s 22744
= 190 22745
imp 22746 95
all 22747
imp 22748 95
* 0 22745
+ 22750 20
= 8 22751
imp 22752 95
all 22753
imp 22754 95
imp 22755 95
imp 22749 22756
imp 22757 95
imp 22513 22404
imp 776 22759
all 22760
all 22761
imp 22762 95
imp 22758 22763
imp 22764 95
imp 22765 95
all 22766
imp 15919 1667
imp 338 22768
all 22769
* 656 605
s 22771
= 190 22772
imp 22773 95
all 22774
imp 22775 95
* 0 22772
+ 22777 20
= 8 22778
imp 22779 95
all 22780
imp 22781 95
imp 22782 95
imp 22776 22783
imp 22784 95
= 605 818
imp 22786 95
all 22787
imp 22788 95
imp 22789 95
imp 815 22790
imp 22791 95
= 133 818
imp 22793 95
all 22794
imp 22795 95
imp 22796 95
imp 815 22797
imp 22798 95
imp 22792 22799
imp 988 22800
all 22801
all 22802
imp 22803 95
imp 22785 22804
imp 22805 95
imp 22806 95
all 22807
imp 22808 95
imp 15919 22809
imp 22770 22810
imp 9536 22811
imp 373 2012
imp 338 22813
all 22814
= 8 21977
imp 22816 95
all 22817
imp 22818 95
imp 22819 95
imp 21976 22820
imp 22821 95
= 612 21462
imp 22823 95
all 22824
imp 22825 95
imp 22826 95
imp 21460 22827
imp 22828 95
= 133 21462
imp 22830 95
all 22831
imp 22832 95
imp 22833 95
imp 21460 22834
imp 22835 95
imp 22829 22836
imp 604 22837
all 22838
all 22839
imp 22840 95
imp 22822 22841
imp 22842 95
imp 22843 95
all 22844
imp 22845 95
imp 12405 22846
imp 22815 22847
imp 3081 22848
all 22849
= 783 614
imp 22851 95
all 22852
imp 22853 95
imp 22854 95
imp 611 22855
imp 22856 95
imp 22857 628
imp 604 22858
all 22859
all 22860
imp 22861 95
imp 600 22862
imp 22863 95
imp 22864 95
all 22865
imp 22866 95
imp 373 22867
imp 593 22868
imp 586 22869
all 22870
all 22871
spec 644 8 3121
spec 22872 133 22873
spec 22850 20 22874
spec 22812 0 22875
mp 453 22876 3121
= 11 612
imp 22878 95
all 22879
imp 22880 95
imp 22881 1667
imp 338 22882
spec 22883 0 3121
mp 338 22884 3121
= 149 605
imp 22886 95
all 22887
imp 22888 95
imp 11497 129
imp 11653 22890
spec 146 0 3121
spec 145 133 22892
spec 22891 288 22893
mp 457 22894 3121
mp 22889 22895 3121
mp 12405 22885 22896
intro 22897
intro 22898
gen 22899
mp 464 22877 22900
= 2708 148
imp 22902 95
all 22903
imp 22904 95
imp 20503 129
imp 5130 22906
spec 145 605 22892
spec 22907 133 22908
* 654 612
s 22910
= 10 22911
imp 22912 95
all 22913
imp 22914 95
* 0 22911
+ 22916 8
= 783 22917
imp 22918 95
all 22919
imp 22920 95
imp 22921 95
imp 22915 22922
imp 22923 95
= 11 783
imp 22925 95
all 22926
imp 22927 95
imp 22924 22928
= 11 816
imp 22930 95
all 22931
imp 22932 95
imp 825 22933
all 22934
= 11 1345
imp 22936 95
all 22937
imp 22938 95
imp 21965 22939
all 22940
all 22941
spec 649 605 3121
spec 22942 288 22943
spec 22935 20 22944
spec 22929 0 22945
mp 21404 22946 3121
mp 22881 22909 22947
mp 22905 22948 3121
mp 457 22901 22949
imp 21492 22799
imp 17520 22951
all 22952
all 22953
imp 22954 95
all 22955
imp 22956 95
spec 22955 0 3121
imp 4706 95
= 758 612
imp 22960 95
all 22961
imp 22962 95
= 605 22078
imp 22964 95
all 22965
imp 22966 95
imp 22967 95
imp 22077 22968
imp 22969 95
= 148 22078
imp 22971 95
all 22972
imp 22973 95
imp 22974 95
imp 22077 22975
imp 22976 95
imp 22970 22977
imp 22963 22978
= 288 21462
imp 22980 95
all 22981
imp 22982 95
imp 22983 95
imp 21460 22984
imp 22985 95
imp 22829 22986
imp 1278 22987
all 22988
spec 22989 8 3121
spec 22979 0 22990
mp 776 22991 3121
* 392 1345
s 22993
= 10 22994
imp 22995 95
all 22996
imp 22997 95
* 0 22994
+ 22999 8
= 1681 23000
imp 23001 95
all 23002
imp 23003 95
imp 23004 95
imp 22998 23005
imp 23006 95
imp 23007 22970
imp 22963 23008
imp 21516 22829
imp 1278 23010
all 23011
spec 23012 8 3121
spec 23009 0 23013
mp 776 23014 3121
mp 21469 23015 3121
mp 22513 22992 23016
intro 23017
spec 21607 288 21608
spec 17860 288 17861
mp 886 23020 3121
mp 11658 23019 23021
mp 22959 23022 3121
mp 776 23018 23023
mp 22404 3121 23024
intro 23025
* 9 783
s 23027
= 190 23028
imp 23029 95
all 23030
imp 23031 95
* 0 23028
+ 23033 20
= 148 23034
imp 23035 95
all 23036
imp 23037 95
imp 23038 95
imp 23032 23039
imp 23040 95
subst 970 8 288 3121 6862
* 882 816
s 23043
= 10 23044
imp 23045 95
all 23046
imp 23047 95
* 0 23044
+ 23049 8
= 1345 23050
imp 23051 95
all 23052
imp 23053 95
imp 23054 95
imp 23048 23055
imp 23056 95
* 1392 783
s 23058
= 10 23059
imp 23060 95
all 23061
imp 23062 95
* 0 23059
+ 23064 8
= 148 23065
imp 23066 95
all 23067
imp 23068 95
imp 23069 95
imp 23063 23070
imp 23071 95
= 655 23044
imp 23073 95
all 23074
imp 23075 95
+ 23049 148
= 1345 23077
imp 23078 95
all 23079
imp 23080 95
imp 23081 95
imp 23076 23082
imp 23083 95
* 1392 1345
s 23085
= 12437 23086
imp 23087 95
all 23088
imp 23089 95
* 0 23086
+ 23091 288
= 1681 23092
imp 23093 95
all 23094
imp 23095 95
imp 23096 95
imp 23090 23097
imp 23098 95
= 10 23086
imp 23100 95
all 23101
imp 23102 95
+ 23091 8
= 1681 23104
imp 23105 95
all 23106
imp 23107 95
imp 23108 95
imp 23103 23109
imp 23110 95
imp 23111 14112
imp 23099 23112
* 3170 1681
s 23114
= 190 23115
imp 23116 95
all 23117
imp 23118 95
* 0 23115
+ 23120 20
= 2715 23121
imp 23122 95
all 23123
imp 23124 95
imp 23125 95
imp 23119 23126
imp 23127 95
= 10 23115
imp 23129 95
all 23130
imp 23131 95
+ 23120 8
= 2715 23133
imp 23134 95
all 23135
imp 23136 95
imp 23137 95
imp 23132 23138
imp 23139 95
imp 23140 125
imp 23128 23141
all 23142
* 392 2715
s 23144
= 190 23145
imp 23146 95
all 23147
imp 23148 95
* 0 23145
+ 23150 20
= 3406 23151
imp 23152 95
all 23153
imp 23154 95
imp 23155 95
imp 23149 23156
imp 23157 95
= 10 23145
imp 23159 95
all 23160
imp 23161 95
+ 23150 8
= 3406 23163
imp 23164 95
all 23165
imp 23166 95
imp 23167 95
imp 23162 23168
imp 23169 95
imp 23170 125
imp 23158 23171
all 23172
all 23173
= 3580 555
imp 23175 95
all 23176
imp 23177 95
imp 23178 95
imp 553 23179
imp 23180 95
= 3580 710
imp 23182 95
all 23183
imp 23184 95
imp 23185 95
imp 709 23186
imp 23187 95
imp 23188 125
imp 23181 23189
all 23190
all 23191
all 23192
spec 723 816 3121
spec 23193 783 23194
spec 23174 288 23195
spec 23143 133 23196
spec 23113 0 23197
mp 23084 23198 3121
mp 23057 23199 3121
subst 23072 133 0 23200 3121
intro 23201
* 9 1345
s 23203
= 190 23204
imp 23205 95
all 23206
imp 23207 95
* 0 23204
+ 23209 20
= 1681 23210
imp 23211 95
all 23212
imp 23213 95
imp 23214 95
imp 23208 23215
imp 23216 95
subst 2973 288 8 23042 6789
subst 23217 8 288 23218 3121
mp 23057 23202 23219
subst 23041 288 8 23042 23220
mp 22404 3121 23221
intro 23222
mp 22959 23026 23223
intro 23224
dne 23225
intro 23226
intro 23227
gen 23228
gen 23229
mp 22740 22958 23230
intro 23231
intro 23232
mp 22762 3121 3121
intro 23234
intro 23235
mp 22764 3121 23236
intro 23237
dne 23238
mp 22762 23233 23239
intro 23240
mp 22758 3121 3121
intro 23242
intro 23243
mp 22764 3121 23244
intro 23245
dne 23246
mp 22758 23241 23247
intro 23248
mp 22765 23249 3121
mp 22957 3121 23250
intro 23251
gen 23252
mp 22767 22950 23253
intro 23254
dne 23255
mp 22743 3121 23256
intro 23257
gen 23258
mp 22719 22736 23259
intro 23260
dne 23261
mp 22717 3121 23262
intro 23263
gen 23264
mp 22635 22706 23265
intro 23266
dne 23267
intro 23268
= 28 189
imp 23270 95
all 23271
imp 23272 95
imp 207 129
imp 23273 23274
spec 145 214 22892
spec 23275 20 23276
spec 123 0 3121
mp 123 23277 23278
mp 516 23279 3121
mp 373 23269 23280
intro 23281
intro 23282
gen 23283
mp 22654 22705 23284
mp 22638 22641 23285
intro 23286
intro 23287
intro 23288
gen 23289
gen 23290
gen 23291
gen 23292
mp 757 22629 23293
intro 23294
+ 563 8
= 23296 288
imp 23297 95
all 23298
imp 23299 95
imp 23300 95
imp 709 23301
imp 23302 95
+ 563 20
= 23304 288
imp 23305 95
all 23306
imp 23307 95
imp 23308 95
imp 553 23309
imp 23310 95
= 758 22745
imp 23312 95
all 23313
imp 23314 95
* 22745 0
+ 23316 133
= 23317 605
imp 23318 95
all 23319
imp 23320 95
imp 23321 95
imp 23315 23322
imp 23323 95
= 10 22745
imp 23325 95
all 23326
imp 23327 95
+ 23316 8
= 23329 605
imp 23330 95
all 23331
imp 23332 95
imp 23333 95
imp 23328 23334
imp 23335 95
imp 23336 2367
imp 23324 23337
* 22772 0
+ 23339 20
= 23340 612
imp 23341 95
all 23342
imp 23343 95
imp 23344 95
imp 22776 23345
imp 23346 95
= 10 22772
imp 23348 95
all 23349
imp 23350 95
+ 23339 8
= 23352 612
imp 23353 95
all 23354
imp 23355 95
imp 23356 95
imp 23351 23357
imp 23358 95
imp 23359 125
imp 23347 23360
all 23361
= 680 783
imp 23363 95
all 23364
imp 23365 95
imp 23366 95
imp 679 23367
imp 23368 95
= 398 783
imp 23370 95
all 23371
imp 23372 95
imp 23373 95
imp 396 23374
imp 23375 95
imp 23376 125
imp 23369 23377
all 23378
all 23379
spec 699 148 3121
spec 23380 273 23381
spec 23362 8 23382
spec 23338 0 23383
+ 22750 8
= 605 23385
imp 23386 95
all 23387
imp 23388 95
imp 23389 95
imp 23328 23390
imp 23391 95
imp 23392 23336
* 607 0
+ 23394 8
= 23395 612
imp 23396 95
all 23397
imp 23398 95
imp 23399 95
imp 611 23400
imp 23401 95
imp 621 23402
all 23403
= 783 280
imp 23405 95
all 23406
imp 23407 95
imp 23408 95
imp 278 23409
imp 23410 95
= 412 783
imp 23412 95
all 23413
imp 23414 95
imp 23415 95
imp 278 23416
imp 23417 95
imp 23411 23418
all 23419
all 23420
spec 704 148 3121
spec 23421 133 23422
spec 23404 20 23423
spec 23393 8 23424
mp 562 23425 3121
mp 23311 23384 23426
spec 23393 0 23424
mp 717 23428 3121
mp 23303 23427 23429
intro 23430
intro 23431
gen 23432
gen 23433
gen 23434
gen 23435
gen 23436
mp 724 23295 23437
intro 23438
mp 278 3121 3121
intro 23440
intro 23441
mp 286 3121 23442
intro 23443
dne 23444
mp 278 3121 23445
mp 284 3121 3121
intro 23447
intro 23448
mp 286 3121 23449
intro 23450
dne 23451
spec 23306 0 3121
* 521 8
+ 23454 20
= 23455 0
subst 1668 148 280 3121 12532
= 23455 45
= 563 554
spec 72 274 3121
spec 23459 0 23460
refl 412
law 23462
subst 23458 411 279 23461 23463
subst 23456 280 148 23457 23464
mp 413 23453 23465
intro 23466
mp 23308 3121 23467
intro 23468
gen 23469
mp 283 23452 23470
intro 23471
dne 23472
mp 416 23446 23473
intro 23474
intro 23475
gen 23476
gen 23477
gen 23478
gen 23479
mp 705 23439 23480
intro 23481
imp 666 95
all 23483
+ 661 20
= 662 23485
= 4692 13559
imp 23487 11187
spec 4700 20 4701
spec 23488 661 23489
+ 20316 148
= 23491 0
= 605 0
* 656 0
+ 23494 133
+ 20316 133
= 23495 23496
= 758 656
imp 23498 95
all 23499
imp 23500 95
= 655 882
imp 23502 95
all 23503
imp 23504 95
+ 1008 133
= 23506 605
+ 23494 148
= 23508 605
imp 23509 225
imp 23507 23510
imp 23505 23511
= 12437 1392
imp 23513 95
all 23514
imp 23515 95
+ 1282 148
= 23517 612
* 882 0
+ 23519 288
= 23520 612
imp 23521 225
imp 23518 23522
imp 23516 23523
all 23524
= 12490 3170
imp 23526 95
all 23527
imp 23528 95
+ 1393 288
= 23530 783
* 1392 0
+ 23532 20
= 23533 783
imp 23534 225
imp 23531 23535
imp 23529 23536
all 23537
all 23538
= 655 3287
imp 23540 95
all 23541
imp 23542 95
+ 3171 133
= 23544 816
* 3170 0
+ 23546 20
= 23547 816
imp 23548 225
imp 23545 23549
imp 23543 23550
all 23551
all 23552
all 23553
all 12458
spec 674 288 3121
spec 23555 148 23556
spec 23554 20 23557
spec 23539 133 23558
spec 23525 0 23559
spec 23512 8 23560
mp 23501 23561 3121
mp 666 23562 3121
mp 663 23563 3121
mp 129 11423 23564
= 12437 882
imp 23566 95
all 23567
imp 23568 95
= 23491 605
= 23495 605
imp 23571 373
imp 23570 23572
imp 23569 23573
= 12490 1392
imp 23575 95
all 23576
imp 23577 95
+ 1282 288
= 23579 612
+ 23519 148
= 23581 612
imp 23582 225
imp 23580 23583
imp 23578 23584
all 23585
= 12503 3170
imp 23587 95
all 23588
imp 23589 95
+ 1393 605
= 23591 783
imp 23592 23535
imp 23590 23593
all 23594
all 23595
spec 23554 133 23557
spec 23596 20 23597
spec 23586 8 23598
spec 23574 0 23599
mp 660 23600 3121
mp 663 23601 3121
mp 666 23602 3121
mp 225 23565 23603
subst 970 8 0 23604 6862
subst 958 0 8 23605 6586
refl 23485
law 23607
subst 23497 8 0 23606 23608
= 0 23506
refl 665
law 23611
subst 23610 665 288 3121 23612
subst 23493 665 23485 23609 23613
subst 23492 288 23485 23614 3121
mp 23486 23490 23615
mp 11167 3121 23616
intro 23617
gen 23618
mp 23484 3121 23619
intro 23620
dne 23621
mp 40 3121 23622
intro 23623
gen 23624
mp 683 3121 23625
intro 23626
dne 23627
intro 23628
mp 691 3121 3121
intro 23630
intro 23631
mp 693 3121 23632
intro 23633
dne 23634
mp 691 23629 23635
intro 23636
mp 396 3121 3121
intro 23638
intro 23639
mp 693 3121 23640
intro 23641
dne 23642
mp 396 23637 23643
intro 23644
mp 694 23645 3121
intro 23646
mp 684 3121 3121
intro 23648
intro 23649
mp 686 3121 23650
intro 23651
dne 23652
mp 684 23647 23653
intro 23654
intro 14513
intro 23656
mp 686 3121 23657
intro 23658
dne 23659
mp 679 23655 23660
intro 23661
mp 687 23662 3121
intro 23663
intro 23664
gen 23665
gen 23666
gen 23667
gen 23668
mp 700 23482 23669
intro 23670
s 23491
+ 23672 0
= 23673 23491
imp 23674 95
all 23675
imp 23676 95
spec 202 662 3121
+ 23506 0
= 23679 23491
imp 23680 95
all 23681
imp 23682 95
= 23673 23506
imp 23684 95
all 23685
imp 23686 95
+ 20670 288
s 23688
+ 23689 0
+ 18180 148
= 23690 23691
imp 23692 95
all 23693
imp 23694 95
+ 23691 0
= 23696 8
imp 23697 95
all 23698
imp 23699 95
= 23690 8
imp 23701 95
all 23702
imp 23703 95
imp 23700 23704
imp 23695 23705
* 1392 148
+ 23707 605
s 23708
+ 23709 0
= 23710 20
imp 23711 95
all 23712
imp 23713 95
= 23710 8
imp 23715 95
all 23716
imp 23717 95
imp 129 23718
imp 23714 23719
all 23720
s 662
spec 146 23722 3121
spec 23721 665 23723
spec 23706 662 23724
+ 20316 656
+ 23726 0
= 23727 23506
imp 23728 95
all 23729
imp 23730 95
= 23673 23726
imp 23732 95
all 23733
imp 23734 95
+ 20670 882
= 23690 23736
imp 23737 95
all 23738
imp 23739 95
+ 23736 0
= 23741 8
imp 23742 95
all 23743
imp 23744 95
imp 23745 23704
imp 23740 23746
+ 661 654
spec 23721 23748 23723
spec 23747 665 23749
+ 20316 654
+ 23751 0
= 23752 23726
imp 23753 95
all 23754
imp 23755 95
= 23673 23751
imp 23757 95
all 23758
imp 23759 95
+ 20670 656
= 23690 23761
imp 23762 95
all 23763
imp 23764 95
+ 23761 0
= 23766 8
imp 23767 95
all 23768
imp 23769 95
imp 23770 23704
imp 23765 23771
+ 661 392
spec 23721 23773 23723
spec 23772 23748 23774
= 23722 23773
= 23672 0
imp 23777 23704
spec 131 23722 3121
spec 23778 23773 23779
= 0 23751
addS 661 133
law 23782
refl 23773
law 23784
subst 23781 23773 23722 23783 23785
mp 23776 23780 23786
mp 23760 23775 23787
+ 20316 0
= 23789 20316
imp 23790 95
all 23791
imp 23792 95
+ 20670 0
= 23794 20670
imp 23795 95
all 23796
imp 23797 95
+ 20670 8
= 23766 23799
imp 23800 95
all 23801
imp 23802 95
imp 12588 23803
imp 23798 23804
+ 23707 0
= 23806 23707
imp 23807 95
all 23808
imp 23809 95
+ 23707 20
+ 23811 0
+ 23707 8
= 23812 23813
imp 23814 95
all 23815
imp 23816 95
imp 129 23817
imp 23810 23818
all 23819
+ 21778 0
= 23821 133
imp 23822 95
all 23823
imp 23824 95
+ 21778 20
+ 23826 0
= 23827 156
imp 23828 95
all 23829
imp 23830 95
imp 129 23831
imp 23825 23832
all 23833
all 23834
spec 165 661 3121
spec 23835 661 23836
spec 23820 392 23837
spec 23805 654 23838
spec 113 661 3121
mp 23793 23839 23840
mp 660 23841 3121
mp 23756 23788 23842
mp 23735 23750 23843
+ 1008 0
= 23845 23506
imp 23846 95
all 23847
imp 23848 95
= 23727 1008
imp 23850 95
all 23851
imp 23852 95
= 23741 18180
imp 23854 95
all 23855
imp 23856 95
= 18181 8
imp 23858 95
all 23859
imp 23860 95
imp 23861 23745
imp 23857 23862
+ 23707 1392
+ 23864 0
= 23865 20
imp 23866 95
all 23867
imp 23868 95
= 23865 8
imp 23870 95
all 23871
imp 23872 95
imp 129 23873
imp 23869 23874
all 23875
spec 146 23748 3121
spec 23876 664 23877
spec 23863 665 23878
* 656 189
+ 23880 0
= 23881 1008
imp 23882 95
all 23883
imp 23884 95
= 23727 23880
imp 23886 95
all 23887
imp 23888 95
* 882 392
= 23741 23890
imp 23891 95
all 23892
imp 23893 95
+ 23890 0
= 23895 8
imp 23896 95
all 23897
imp 23898 95
imp 23899 23745
imp 23894 23900
* 654 9
spec 23876 23902 23877
spec 23901 664 23903
= 23748 23902
= 23726 0
imp 23906 23745
spec 131 23748 3121
spec 23907 23902 23908
= 0 23880
mulS 654 8
law 23911
refl 23902
law 23913
subst 23910 23902 23748 23912 23914
mp 23905 23909 23915
mp 23889 23904 23916
= 23895 1282
imp 23918 95
all 23919
imp 23920 95
imp 11682 23921
imp 20669 23922
= 12503 1392
imp 23924 95
all 23925
imp 23926 95
= 18194 1393
imp 23928 95
all 23929
imp 23930 95
imp 129 23931
imp 23927 23932
all 23933
= 21678 133
imp 23935 95
all 23936
imp 23937 95
* 3170 20
+ 23939 0
= 23940 169
imp 23941 95
all 23942
imp 23943 95
imp 129 23944
imp 23938 23945
all 23946
all 23947
spec 178 654 3121
spec 23948 654 23949
spec 23934 9 23950
spec 23923 0 23951
mp 20665 23952 20703
mp 207 23953 3121
mp 23885 23917 23954
mp 23853 23879 23955
= 665 665
spec 23847 20 3121
mp 23957 23958 23612
intro 23959
mp 23849 23956 23960
mp 23731 23844 23961
mp 23687 23725 23962
= 665 662
= 23506 0
imp 23965 23700
spec 131 665 3121
spec 23966 662 23967
= 0 23491
refl 662
law 23970
subst 23969 662 288 3121 23971
subst 23965 288 662 23972 3121
mp 23964 23968 23973
mp 23683 23963 23974
mp 23677 23678 23975
intro 23976
imp 225 95
spec 652 0 3121
spec 651 8 23979
mp 23978 23980 3121
mp 207 23977 23981
intro 23982
dne 23983
intro 23984
intro 23985
intro 23986
gen 23987
gen 23988
gen 23989
gen 23990
gen 23991
gen 23992
mp 675 23671 23993
intro 23994
imp 958 95
spec 231 0 3121
spec 230 8 23997
mp 225 23998 14237
subst 958 0 8 3121 6586
mp 125 16618 24000
mp 129 3121 24001
intro 24002
mp 23996 23999 24003
intro 24004
gen 24005
gen 24006
mp 653 23995 24007
intro 24008
+ 8 279
= 24010 148
spec 11651 279 3121
* 8 521
+ 20 24013
= 24014 0
spec 4087 279 4088
subst 24015 280 148 23457 24016
mp 24011 24012 24017
intro 24018
mp 11653 3121 24019
intro 24020
gen 24021
mp 283 23452 24022
intro 24023
dne 24024
intro 24025
gen 24026
gen 24027
gen 24028
gen 24029
mp 650 24009 24030
intro 24031
s 12482
* 24033 0
* 22745 20
s 24035
= 24034 24036
imp 24037 95
all 24038
imp 24039 95
imp 2320 24040
all 24041
imp 24042 95
all 24043
imp 225 461
imp 338 24045
all 24046
* 9 605
s 24048
* 24049 0
* 21391 20
s 24051
= 24050 24052
imp 24053 95
all 24054
imp 24055 95
imp 516 24056
all 24057
imp 24058 95
all 24059
imp 24060 95
imp 24047 24061
imp 453 24062
spec 535 20 3121
spec 24063 8 24064
mp 586 24065 3121
mp 593 24066 3121
+ 22750 133
= 8 24068
imp 24069 95
all 24070
imp 24071 95
imp 24072 95
imp 23315 24073
imp 24074 95
imp 792 22404
imp 776 24076
all 24077
all 24078
imp 24079 95
imp 24075 24080
imp 24081 95
imp 24082 95
all 24083
imp 24084 95
s 23454
* 520 288
+ 24087 20
* 24086 24088
+ 288 24089
= 24090 555
imp 24091 95
all 24092
imp 24093 95
imp 24094 95
imp 553 24095
imp 24096 95
* 22772 133
s 24098
* 22771 612
+ 24100 148
* 24099 24101
+ 612 24102
= 24103 614
imp 24104 95
all 24105
imp 24106 95
imp 24107 95
imp 611 24108
imp 24109 95
imp 621 24110
imp 604 24111
all 24112
all 24113
imp 24114 95
imp 24097 24115
imp 24116 95
s 411
* 273 148
+ 24119 8
* 24118 24120
+ 148 24121
spec 24083 24122 3121
= 28 520
imp 24124 95
all 24125
imp 24126 95
imp 142 17859
spec 196 8 3121
spec 24128 273 24129
= 149 520
imp 24131 95
all 24132
imp 24133 95
imp 11497 142
imp 12393 24135
imp 129 728
imp 1425 24137
all 24138
spec 146 8 3121
spec 24139 133 24140
spec 24136 273 24141
mp 11572 24142 3121
+ 21294 0
= 24144 520
imp 24145 95
all 24146
imp 24147 95
= 149 21294
imp 24149 95
all 24150
imp 24151 95
* 57 288
= 1440 24153
imp 24154 95
all 24155
imp 24156 95
+ 24153 0
= 24158 8
imp 24159 95
all 24160
imp 24161 95
imp 24162 11497
imp 24157 24163
imp 129 12401
imp 15952 24165
all 24166
spec 146 133 3121
spec 24167 17316 24168
spec 24164 273 24169
= 133 17316
spec 14113 17316 14114
= 0 21294
spec 62 133 3121
refl 17316
law 24175
subst 24173 17316 133 24174 24176
mp 24171 24172 24177
mp 24152 24170 24178
= 149 148
imp 24180 95
all 24181
imp 24182 95
= 24158 661
imp 24184 95
all 24185
imp 24186 95
imp 11497 24187
imp 12345 24188
= 325 656
imp 24190 95
all 24191
imp 24192 95
+ 17244 0
= 24194 1008
imp 24195 95
all 24196
imp 24197 95
imp 129 24198
imp 24193 24199
all 24200
= 24194 169
imp 24202 95
all 24203
imp 24204 95
imp 129 24205
imp 586 24206
all 24207
all 24208
spec 178 57 3121
spec 24209 189 24210
spec 24201 133 24211
spec 24189 133 24212
spec 329 20 3121
mp 12341 24213 24214
mp 24183 24215 15436
mp 24148 24179 24216
mp 24134 24143 24217
mp 24127 24130 24218
mp 553 3121 24219
* 0 24120
+ 24221 148
* 24222 274
+ 24223 8
= 24122 24224
spec 24092 24222 3121
s 563
* 24227 24088
+ 288 24228
* 0 24088
+ 24230 288
* 24231 521
+ 24232 20
= 24229 24233
s 23316
* 22744 605
+ 24236 8
* 24235 24237
+ 605 24238
* 0 24237
+ 24240 605
* 24241 22745
+ 24242 8
= 24239 24243
all 24244
s 23339
* 22771 20
+ 24247 8
* 24246 24248
+ 20 24249
* 0 24248
+ 24251 20
* 24252 22772
+ 24253 8
= 24250 24254
all 24255
all 24256
spec 548 273 3121
spec 24257 148 24258
spec 24245 8 24259
spec 24234 0 24260
mp 24225 24226 24261
intro 24262
mp 24094 24220 24263
intro 24264
mp 24097 3121 24265
= 23394 24102
imp 24267 95
all 24268
imp 24269 95
* 21940 0
= 24271 8
imp 24272 95
all 24273
imp 24274 95
+ 783 8
= 24276 21977
imp 24277 95
all 24278
imp 24279 95
imp 24280 95
imp 21976 24281
imp 24282 95
imp 24275 24283
imp 21984 24284
+ 24236 133
* 24036 24286
= 190 21986
imp 24288 95
all 24289
imp 24290 95
+ 21991 20
= 816 24292
imp 24293 95
all 24294
imp 24295 95
imp 24296 95
imp 24291 24297
imp 24298 95
* 21986 0
= 24300 8
imp 24301 95
all 24302
imp 24303 95
+ 816 8
= 24305 24292
imp 24306 95
all 24307
imp 24308 95
imp 24309 95
imp 24291 24310
imp 24311 95
imp 24304 24312
imp 24299 24313
all 24314
= 190 22521
imp 24316 95
all 24317
imp 24318 95
+ 22526 20
= 1345 24320
imp 24321 95
all 24322
imp 24323 95
imp 24324 95
imp 24319 24325
imp 24326 95
* 22521 0
= 24328 8
imp 24329 95
all 24330
imp 24331 95
+ 1345 8
= 24333 24320
imp 24334 95
all 24335
imp 24336 95
imp 24337 95
imp 24319 24338
imp 24339 95
imp 24332 24340
imp 24327 24341
all 24342
all 24343
= 1681 555
imp 24345 95
all 24346
imp 24347 95
imp 24348 95
imp 553 24349
imp 24350 95
+ 1681 8
= 24352 555
imp 24353 95
all 24354
imp 24355 95
imp 24356 95
imp 553 24357
imp 24358 95
imp 567 24359
imp 24351 24360
all 24361
all 24362
all 24363
spec 581 605 3121
spec 24364 288 24365
spec 24344 8 24366
spec 24315 0 24367
spec 24285 24287 24368
mp 621 24369 3121
= 23394 24099
imp 24371 95
all 24372
imp 24373 95
* 882 612
s 24375
* 24376 148
s 24377
= 24271 24378
imp 24379 95
all 24380
imp 24381 95
* 24378 8
= 24271 24383
imp 24384 95
all 24385
imp 24386 95
imp 24382 24387
= 24300 20
imp 24389 95
all 24390
imp 24391 95
= 24300 75
imp 24393 95
all 24394
imp 24395 95
imp 24392 24396
all 24397
spec 358 24033 3121
spec 24398 24036 24399
spec 24388 24286 24400
* 9 612
s 24402
* 24403 0
= 24404 24378
imp 24405 95
all 24406
imp 24407 95
imp 9540 24408
spec 24409 8 3121
mp 604 24410 3121
mp 24374 24401 24411
mp 24270 24370 24412
intro 24413
intro 24414
gen 24415
gen 24416
mp 24114 24266 24417
intro 24418
mp 24117 24123 24419
intro 24420
mp 24085 3121 24421
intro 24422
gen 24423
mp 24044 24067 24424
intro 24425
dne 24426
intro 24427
intro 24428
intro 24429
gen 24430
gen 24431
gen 24432
gen 24433
mp 645 24032 24434
intro 24435
mp 553 3121 3121
intro 24437
intro 24438
mp 561 3121 24439
intro 24440
dne 24441
mp 553 3121 24442
mp 559 3121 3121
intro 24444
intro 24445
mp 561 3121 24446
intro 24447
dne 24448
= 7750 24068
imp 24450 95
all 24451
imp 24452 95
= 23316 20
imp 24454 95
all 24455
+ 612 133
+ 22777 148
= 24457 24458
imp 24459 95
all 24460
imp 24461 95
* 11 22745
+ 24463 133
= 7750 24464
spec 24460 11 3121
* 21 22772
+ 24467 148
= 13559 24468
* 8 22745
+ 24470 133
refl 605
law 24472
subst 2701 605 24471 3121 24473
* 20 22772
+ 24475 148
+ 24476 0
= 24477 24468
* 22772 8
= 0 24479
refl 23316
law 24481
subst 24480 23316 20 3121 24482
subst 1608 20 23316 24483 4015
+ 24476 24479
= 24485 0
* 0 10402
+ 289 133
+ 10403 24488
+ 8 24489
+ 6686 24490
+ 24487 24491
+ 0 24492
= 0 24468
= 24468 0
+ 10403 289
+ 8 24496
+ 6686 24497
+ 24487 24498
+ 0 24499
+ 24500 133
* 8 10406
* 20 10406
+ 24503 9914
+ 20 24504
+ 1086 24505
+ 24502 24506
+ 8 24507
+ 24508 148
= 24509 0
+ 24499 133
+ 0 24511
+ 24507 148
+ 8 24513
= 24514 11
= 24513 0
+ 24498 133
+ 24487 24517
+ 24506 148
+ 24502 24519
+ 24502 0
= 24520 24521
= 24519 0
+ 24497 133
+ 6686 24524
+ 24505 148
+ 1086 24526
+ 1086 0
= 24527 24528
= 24526 0
+ 24496 133
+ 8 24531
+ 24504 148
+ 20 24533
= 24534 28
+ 24504 0
+ 9914 0
+ 24503 24537
= 24536 24538
* 133 10243
+ 24540 8
+ 24541 0
+ 24540 11
= 24542 24543
all 24544
spec 26 10403 3121
spec 24545 289 24546
spec 24539 133 24547
refl 24532
law 24549
subst 24535 24531 24489 24548 24550
+ 24505 0
+ 20 24536
= 24552 24553
+ 133 11
= 180 24555
all 24556
spec 26 8 3121
spec 24557 24496 24558
spec 24554 133 24559
subst 24530 24532 24490 24551 24560
refl 24525
law 24562
subst 24529 24524 24490 24561 24563
+ 24506 0
+ 1086 24552
= 24565 24566
+ 6480 8
+ 24568 0
+ 6480 11
= 24569 24570
all 24571
spec 26 6686 3121
spec 24572 24497 24573
spec 24567 133 24574
subst 24523 24525 24491 24564 24575
refl 24518
law 24577
subst 24522 24517 24491 24576 24578
+ 24507 0
+ 24502 24565
= 24580 24581
* 20 10243
+ 24583 8
+ 24584 0
+ 24583 11
= 24585 24586
all 24587
spec 26 24487 3121
spec 24588 24498 24589
spec 24582 133 24590
subst 24516 24518 24492 24579 24591
refl 24512
law 24593
subst 24515 24511 24492 24592 24594
+ 24508 0
+ 8 24580
= 24596 24597
spec 26 0 3121
spec 25 24499 24599
spec 24598 133 24600
subst 24510 24512 24493 24595 24601
= 24468 4692
= 24467 0
+ 10402 288
+ 57 24605
* 16 24606
+ 10406 605
+ 57 24608
* 4020 24609
= 24610 0
+ 24487 6686
+ 0 24612
+ 24613 24497
+ 24502 1086
+ 8 24615
+ 24616 24505
= 24617 0
+ 24612 24497
+ 0 24619
+ 24615 24505
+ 8 24621
= 24622 11
+ 24615 0
+ 24502 24528
= 24624 24625
spec 24588 6686 24589
spec 24626 24497 24627
refl 24620
law 24629
subst 24623 24619 24499 24628 24630
+ 24616 0
+ 8 24624
= 24632 24633
spec 25 24612 24599
spec 24634 24497 24635
subst 24618 24620 24500 24631 24636
* 0 24606
* 8 24606
+ 24638 24639
* 8 24609
* 20 24609
+ 24641 24642
= 24643 0
+ 24613 24639
+ 24616 24642
= 24646 24632
= 24642 0
* 8 57
* 8 24605
+ 24649 24650
* 20 24608
+ 9146 24652
= 24653 0
+ 8 24650
+ 20 24652
= 24656 28
+ 10406 0
* 20 24658
+ 24503 76
= 24659 24660
* 133 11
+ 169 347
= 24662 24663
all 24664
spec 80 8 3121
spec 24665 10402 24666
spec 24661 288 24667
refl 24655
law 24669
subst 24657 24650 24496 24668 24670
+ 0 24652
= 24653 24672
refl 24651
law 24674
subst 24673 24649 8 19454 24675
subst 24654 24655 24497 24671 24676
* 20 325
+ 9146 76
= 24678 24679
spec 24665 57 24666
spec 24680 24605 24681
subst 24648 24651 24497 24677 24682
refl 24645
law 24684
subst 24647 24639 24497 24683 24685
+ 0 24642
= 24643 24687
= 24641 0
* 0 24605
+ 58 24690
* 8 24608
+ 24649 24692
= 24693 0
+ 0 24690
+ 8 24692
= 24696 11
* 8 24658
+ 24502 65
= 24698 24699
spec 80 0 3121
spec 79 10402 24701
spec 24700 288 24702
refl 24695
law 24704
subst 24697 24690 24612 24703 24705
+ 0 24692
= 24693 24707
spec 59 0 3121
refl 24691
law 24710
subst 24708 58 0 24709 24711
subst 24694 24695 24613 24706 24712
* 8 325
+ 24649 65
= 24714 24715
spec 79 57 24701
spec 24716 24605 24717
subst 24689 24691 24613 24713 24718
refl 24640
law 24720
subst 24688 24638 24613 24719 24721
subst 24644 24645 24614 24686 24722
* 4020 0
+ 65 76
= 24724 24725
spec 86 0 3121
spec 85 8 24727
spec 24726 24606 24728
subst 24611 24640 24614 24723 24729
subst 24611 24614 24500 24637 24730
* 16 22745
* 4020 22772
= 24733 24724
= 22772 0
+ 24605 57
+ 24608 57
= 24737 0
+ 57 288
+ 10402 24739
+ 10406 325
+ 57 24658
= 24741 24742
+ 10243 11
+ 10243 0
+ 8 24745
= 24744 24746
all 24747
spec 37 10402 3121
spec 24748 57 24749
spec 24743 288 24750
+ 10402 19760
+ 605 57
+ 10406 24753
= 24754 24658
spec 6602 57 6603
refl 24752
law 24757
subst 24755 19760 24739 24756 24758
+ 24608 0
+ 10406 1675
= 24760 24761
+ 10243 8
+ 24763 0
= 24764 24744
all 24765
spec 26 10402 3121
spec 24766 288 24767
spec 24762 57 24768
subst 24738 24752 24740 24759 24769
subst 24738 24740 24606 24751 24770
s 24605
= 0 24737
+ 24605 1
s 24774
+ 24608 1
s 24776
= 24777 214
add0 24605
law 24779
refl 24775
law 24781
subst 24778 24774 24605 24780 24782
addS 24605 1
law 24784
subst 24738 24775 24772 24783 24785
refl 24736
law 24787
subst 24773 24736 24772 24786 24788
= 22772 214
= 22771 0
* 18097 288
* 24739 605
= 24793 0
+ 288 10402
spec 6602 10402 6603
+ 24153 10402
* 57 605
+ 24798 10406
+ 0 10406
= 24799 24800
spec 62 288 3121
refl 24797
law 24803
subst 24801 24153 288 24802 24804
* 24739 0
+ 61 1379
= 24806 24807
spec 18123 148 18124
spec 24808 288 24809
subst 24794 24797 24795 24805 24810
subst 24794 24795 24605 24796 24811
= 22771 9906
= 656 0
= 0 19760
= 19760 0
= 19380 214
add0 148
law 24818
refl 18137
law 24820
subst 24817 18136 148 24819 24821
addS 148 1
law 24823
subst 24816 18137 654 24822 24824
refl 18132
law 24826
subst 24815 18132 654 24825 24827
subst 24814 18132 18097 19763 24828
refl 22744
law 24830
subst 24813 654 18097 24829 24831
subst 24791 24792 24605 24812 24832
refl 22745
law 24834
subst 24790 22744 24605 24833 24835
subst 24735 24772 24736 24789 24836
subst 24735 24736 24606 24771 24837
refl 24732
law 24839
subst 24734 22745 24606 24838 24840
= 24467 22777
refl 24463
law 24843
subst 24842 11 16 4089 24844
subst 24604 24732 24607 24841 24845
subst 24604 24607 24500 24731 24846
refl 24464
law 24848
subst 24603 24463 24500 24847 24849
subst 24495 24501 24493 24602 24850
subst 24494 24464 24493 24851 24849
+ 24490 24613
+ 9914 148
+ 24503 24854
+ 20 24855
+ 24856 24616
= 24857 0
+ 6686 24489
+ 24487 24859
+ 0 24860
+ 8 24861
+ 1086 24855
+ 24502 24863
+ 8 24864
+ 20 24865
= 24866 0
+ 8 24860
+ 0 24868
+ 20 24864
+ 8 24870
= 24871 11
= 24870 0
+ 8 24859
+ 24487 24874
+ 20 24863
+ 24502 24876
= 24877 24521
+ 20 24528
+ 1086 28
= 24879 24880
+ 8 134
= 24555 24882
all 24883
spec 37 8 3121
spec 24884 6686 24885
spec 24881 24489 24886
refl 24875
law 24888
subst 24878 24874 24491 24887 24889
+ 20 24521
+ 24502 28
= 24891 24892
spec 24884 24487 24885
spec 24893 24859 24894
subst 24873 24875 24492 24890 24895
refl 24869
law 24897
subst 24872 24868 24492 24896 24898
spec 24884 0 24885
spec 35 24860 24900
subst 24867 24869 24493 24899 24901
+ 24489 24613
+ 8 24903
+ 24855 24616
+ 20 24905
= 24906 28
= 24905 0
+ 6686 24488
+ 24487 24909
+ 0 24910
+ 10403 24911
+ 1086 24854
+ 24502 24913
+ 8 24914
+ 24503 24915
= 24916 0
+ 10403 24910
+ 0 24918
+ 24503 24914
+ 8 24920
= 24921 11
= 24920 0
+ 10403 24909
+ 24487 24924
+ 24503 24913
+ 24502 24926
= 24927 24521
+ 24503 24528
+ 24503 0
+ 1086 24930
= 24929 24931
+ 24540 0
+ 8 24933
= 24543 24934
all 24935
spec 37 10403 3121
spec 24936 6686 24937
spec 24932 24488 24938
refl 24925
law 24940
subst 24928 24924 24859 24939 24941
+ 24503 24521
+ 24502 24930
= 24943 24944
spec 24936 24487 24937
spec 24945 24909 24946
subst 24923 24925 24860 24942 24947
refl 24919
law 24949
subst 24922 24918 24860 24948 24950
+ 24503 11
+ 8 24930
= 24952 24953
spec 24936 0 24937
spec 24954 24910 24955
subst 24917 24919 24861 24951 24956
+ 24488 24613
+ 10403 24958
+ 24854 24616
+ 24503 24960
= 24961 24930
= 24960 0
+ 6686 133
+ 24487 24964
+ 0 24965
+ 289 24966
+ 1086 148
+ 24502 24968
+ 8 24969
+ 9914 24970
= 24971 0
+ 289 24965
+ 0 24973
+ 9914 24969
+ 8 24975
= 24976 11
= 24975 0
+ 289 24964
+ 24487 24979
+ 9914 24968
+ 24502 24981
= 24982 24521
+ 9914 24528
+ 1086 24537
= 24984 24985
+ 13227 11
+ 13227 0
+ 8 24988
= 24987 24989
all 24990
spec 37 289 3121
spec 24991 6686 24992
spec 24986 133 24993
refl 24980
law 24995
subst 24983 24979 24909 24994 24996
+ 9914 24521
+ 24502 24537
= 24998 24999
spec 24991 24487 24992
spec 25000 24964 25001
subst 24978 24980 24910 24997 25002
refl 24974
law 25004
subst 24977 24973 24910 25003 25005
+ 9914 11
+ 8 24537
= 25007 25008
spec 24991 0 24992
spec 25009 24965 25010
subst 24972 24974 24911 25006 25011
+ 133 24613
+ 289 25013
+ 148 24616
+ 9914 25015
= 25016 24537
= 25015 0
+ 133 24612
+ 0 25019
+ 148 24615
+ 8 25021
= 25022 11
= 25021 0
+ 133 6686
+ 24487 25025
+ 148 1086
+ 24502 25027
= 25028 24521
spec 13180 6686 13181
refl 25026
law 25031
subst 25029 25025 24964 25030 25032
+ 148 24521
+ 24502 149
= 25034 25035
+ 288 11
+ 8 1440
= 25037 25038
all 25039
spec 37 133 3121
spec 25040 24487 25041
spec 25036 6686 25042
subst 25024 25026 24965 25033 25043
refl 25020
law 25045
subst 25023 25019 24965 25044 25046
spec 25040 0 25041
spec 19754 24612 25048
subst 25018 25020 24966 25047 25049
refl 25014
law 25051
subst 25017 25013 24966 25050 25052
+ 24854 0
+ 9914 149
= 25054 25055
+ 13227 8
+ 25057 0
= 25058 24987
all 25059
spec 26 289 3121
spec 25060 133 25061
spec 25056 24613 25062
subst 24963 25014 24967 25053 25063
subst 24963 24967 24911 25012 25064
refl 24959
law 25066
subst 24962 24958 24911 25065 25067
+ 24855 0
+ 24503 25054
= 25069 25070
spec 24545 24488 24546
spec 25071 24613 25072
subst 24908 24959 24912 25068 25073
subst 24908 24912 24861 24957 25074
refl 24904
law 25076
subst 24907 24903 24861 25075 25077
+ 24856 0
+ 20 25069
= 25079 25080
spec 24557 24489 24558
spec 25081 24613 25082
subst 24858 24904 24862 25078 25083
subst 24858 24862 24493 24902 25084
+ 24490 23316
+ 24856 24479
= 25087 25079
= 24479 0
* 24606 0
* 24609 8
= 25091 0
* 24605 0
+ 61 25093
* 24608 8
+ 254 25095
= 25096 0
+ 0 25093
+ 8 25095
= 25099 11
= 25095 0
+ 18943 1379
* 10406 8
+ 25103 9563
= 25104 0
+ 24487 1379
+ 24502 9563
= 25107 24521
refl 25106
law 25109
subst 25108 1379 6686 10141 25110
= 25104 14256
= 25103 0
* 148 6686
* 288 1086
= 25115 0
* 8626 288
* 289 0
* 8 1379
= 25118 25119
spec 91 148 8594
spec 25120 288 25121
* 1521 288
* 2226 605
= 25124 9906
refl 25123
law 25126
subst 25125 1521 8626 10150 25127
= 0 25124
spec 10425 0 10426
spec 8653 288 25130
subst 25129 25123 25114 25131 25127
subst 25116 25123 25117 25128 25132
subst 25116 25117 24487 25122 25133
* 288 9563
= 25135 1379
refl 18944
law 25137
subst 25136 1379 6686 10141 25138
spec 10440 0 10441
subst 25113 18944 25114 25139 25140
subst 25113 25114 24487 25134 25141
refl 25102
law 25143
subst 25112 18943 24487 25142 25144
subst 25105 25106 24612 25111 25145
* 24608 0
+ 10438 1721
= 25147 25148
* 24763 0
* 10243 0
+ 25151 65
= 25150 25152
all 25153
spec 86 10402 3121
spec 25154 288 25155
spec 25149 0 25156
subst 25101 25102 24612 25146 25157
refl 25098
law 25159
subst 25100 25093 24612 25158 25160
+ 0 25095
= 25096 25162
refl 25094
law 25164
subst 25163 61 0 17209 25165
subst 25097 25098 24613 25161 25166
* 24609 0
+ 61 25147
= 25168 25169
spec 18123 24605 18124
spec 25170 0 25171
subst 25092 25094 24613 25167 25172
= 24479 70
subst 25174 22745 24606 24838 24482
subst 25089 25090 24613 25173 25175
refl 25086
law 25177
subst 25088 23316 24613 25176 25178
+ 0 24479
= 24485 25180
= 24476 0
= 24476 4692
= 24475 0
= 24475 76
refl 24470
law 25186
subst 25185 22745 24606 24838 25187
subst 25184 24639 24497 24683 25188
refl 24471
law 25190
subst 25183 24470 24497 25189 25191
subst 25182 24524 24490 24561 25192
+ 24471 23316
refl 25194
law 25195
subst 25181 24471 24490 25193 25196
subst 24486 25086 24853 25179 25197
subst 24486 24853 24493 25085 25198
subst 24486 24493 24464 24852 25199
subst 24478 23316 20 24484 25200
subst 24469 24471 605 24474 25201
mp 24465 24466 25202
intro 25203
mp 24462 3121 25204
intro 25205
gen 25206
mp 24456 3121 25207
intro 25208
dne 25209
mp 24453 3121 25210
intro 25211
gen 25212
mp 558 24449 25213
intro 25214
dne 25215
mp 572 24443 25216
intro 25217
intro 25218
intro 25219
gen 25220
gen 25221
gen 25222
gen 25223
gen 25224
mp 582 24436 25225
intro 25226
* 759 2353
+ 133 25228
= 25229 0
* 133 133
* 20 25231
* 0 25232
+ 20 2547
+ 8 25234
+ 25233 25235
+ 8583 25236
+ 8574 25237
+ 70 25238
* 8 2353
+ 25240 133
* 25241 654
+ 25242 20
= 0 25243
= 25243 0
+ 25233 25234
+ 8583 25246
+ 8574 25247
+ 70 25248
+ 25249 8
* 8 2542
* 148 148
* 133 25252
* 8 25253
+ 133 8585
+ 25254 25255
+ 8586 25256
+ 25251 25257
+ 8590 25258
+ 25259 20
= 25260 0
+ 25248 8
+ 70 25262
+ 25258 20
+ 8590 25264
= 25265 10509
= 25264 0
+ 25247 8
+ 8574 25268
+ 25257 20
+ 25251 25270
+ 25251 0
= 25271 25272
= 25270 0
+ 25246 8
+ 8583 25275
+ 25256 20
+ 8586 25277
+ 8586 0
= 25278 25279
= 25277 0
+ 25234 8
+ 25233 25282
+ 25255 20
+ 25254 25284
+ 25254 0
= 25285 25286
= 25284 0
+ 8 2547
+ 20 25289
+ 133 28
+ 20 134
= 25291 25292
spec 19755 8 19756
spec 25293 2547 25294
+ 2547 8
+ 20 25296
+ 8585 20
+ 133 25298
= 25299 134
+ 8585 0
+ 0 8585
= 25301 25302
spec 18 2547 3121
spec 25303 8 25304
refl 25297
law 25306
subst 25300 25296 25289 25305 25307
+ 25255 0
+ 133 25301
= 25309 25310
spec 19771 2547 19772
spec 25311 8 25312
subst 25288 25297 25290 25308 25313
subst 25288 25290 25235 25295 25314
refl 25283
law 25316
subst 25287 25282 25235 25315 25317
+ 25256 0
+ 25254 25309
= 25319 25320
* 288 288
* 148 25322
* 20 25323
+ 25324 8
+ 25325 0
+ 25324 11
= 25326 25327
all 25328
spec 26 25233 3121
spec 25329 25234 25330
spec 25321 8 25331
subst 25281 25283 25236 25318 25332
refl 25276
law 25334
subst 25280 25275 25236 25333 25335
+ 25257 0
+ 8586 25319
= 25337 25338
* 20 10402
+ 25340 8
+ 25341 0
+ 25340 11
= 25342 25343
all 25344
spec 26 8583 3121
spec 25345 25246 25346
spec 25339 8 25347
subst 25274 25276 25237 25336 25348
refl 25269
law 25350
subst 25273 25268 25237 25349 25351
+ 25258 0
+ 25251 25337
= 25353 25354
* 20 890
+ 25356 8
+ 25357 0
+ 25356 11
= 25358 25359
all 25360
spec 26 8574 3121
spec 25361 25247 25362
spec 25355 8 25363
subst 25267 25269 25238 25352 25364
refl 25263
law 25366
subst 25266 25262 25238 25365 25367
+ 25259 0
+ 8590 25353
= 25369 25370
+ 25296 0
+ 2547 11
= 25372 25373
all 25374
spec 26 70 3121
spec 25375 25248 25376
spec 25371 8 25377
subst 25261 25263 25239 25368 25378
= 25243 45
= 25242 0
+ 8583 20
+ 70 25382
* 25383 18095
+ 8586 133
+ 8590 25385
* 25386 18097
= 25387 0
+ 70 8574
+ 25389 25247
+ 8590 25251
+ 25391 0
+ 8590 25272
= 25392 25393
spec 25375 8574 25376
spec 25394 25247 25395
* 70 18095
* 25382 18095
+ 25397 25398
* 8590 18097
* 25385 18097
+ 25400 25401
= 25402 0
+ 25389 25398
+ 25391 25401
= 25405 25392
= 25401 0
+ 8583 25233
+ 25408 25234
+ 8586 25254
+ 25410 0
+ 8586 25286
= 25411 25412
spec 25345 25233 25346
spec 25413 25234 25414
* 8583 18095
* 20 18095
+ 25416 25417
* 8586 18097
* 133 18097
+ 25419 25420
= 25421 0
+ 25408 25417
+ 25410 25420
= 25424 25411
= 25420 0
+ 9146 2547
* 133 57
+ 25428 8585
= 25429 25302
refl 25427
law 25431
subst 25430 9146 20 9147 25432
* 133 325
+ 25428 347
= 25434 25435
* 148 11
+ 2258 1521
= 25437 25438
all 25439
spec 80 20 3121
spec 25440 57 25441
spec 25436 133 25442
subst 25426 25427 25234 25433 25443
refl 25423
law 25445
subst 25425 25417 25234 25444 25446
+ 0 25420
= 25421 25448
= 25419 0
* 8583 57
* 8583 133
+ 25451 25452
* 8586 57
* 8586 148
+ 25454 25455
= 25456 0
+ 8583 25452
+ 8586 25455
= 25459 25279
= 25455 0
* 2547 133
* 0 25462
* 8585 148
* 8 25464
= 25465 65
spec 10891 133 10892
refl 25463
law 25468
subst 25466 25462 25232 25467 25469
* 8586 0
* 8 10889
= 25471 25472
spec 91 2547 8594
spec 25473 133 25474
subst 25461 25463 25233 25470 25475
refl 25458
law 25477
subst 25460 25452 25233 25476 25478
+ 0 25455
= 25456 25480
spec 59 8583 3121
refl 25453
law 25483
subst 25481 25451 8583 25482 25484
subst 25457 25458 25408 25479 25485
* 8586 325
+ 25454 25471
= 25487 25488
* 25340 11
* 25340 8
* 25340 0
+ 25491 25492
= 25490 25493
all 25494
spec 80 8583 3121
spec 25495 57 25496
spec 25489 133 25497
subst 25450 25453 25408 25486 25498
refl 25418
law 25500
subst 25449 25416 25408 25499 25501
subst 25422 25423 25409 25447 25502
* 25385 0
+ 25471 347
= 25504 25505
* 25341 0
+ 25492 65
= 25507 25508
all 25509
spec 86 8583 3121
spec 25510 20 25511
spec 25506 18095 25512
subst 25407 25418 25409 25503 25513
subst 25407 25409 25247 25415 25514
refl 25404
law 25516
subst 25406 25398 25247 25515 25517
+ 0 25401
= 25402 25519
= 25400 0
* 70 57
* 70 133
+ 25522 25523
* 8590 57
* 8590 148
+ 25525 25526
= 25527 0
+ 70 25523
+ 8590 25526
= 25530 10509
spec 8593 133 8595
refl 25529
law 25533
subst 25531 25523 8574 25532 25534
+ 0 25526
= 25527 25536
spec 59 70 3121
refl 25524
law 25539
subst 25537 25522 70 25538 25540
subst 25528 25529 25389 25535 25541
* 8590 325
+ 25525 8591
= 25543 25544
* 2547 11
* 2547 8
+ 25547 10860
= 25546 25548
all 25549
spec 80 70 3121
spec 25550 57 25551
spec 25545 133 25552
subst 25521 25524 25389 25542 25553
refl 25399
law 25555
subst 25520 25397 25389 25554 25556
subst 25403 25404 25390 25518 25557
* 25386 0
+ 8591 25504
= 25559 25560
* 25296 0
+ 10860 65
= 25562 25563
all 25564
spec 86 70 3121
spec 25565 25382 25566
spec 25561 18095 25567
subst 25388 25399 25390 25558 25568
subst 25388 25390 25249 25396 25569
* 25383 392
* 25386 654
= 25572 25559
refl 25571
law 25574
subst 25573 392 18095 18148 25575
* 0 654
= 25242 25577
= 25241 0
+ 70 8583
+ 25580 20
+ 8590 8586
+ 25582 0
+ 8590 25279
= 25583 25584
spec 25375 8583 25376
spec 25585 20 25586
= 25241 13559
= 25240 0
* 0 25289
* 8 28
+ 8590 65
= 25591 25592
spec 79 8 24701
spec 25593 2547 25594
= 25240 65
= 2353 0
= 2353 45
refl 538
law 25599
subst 25598 442 2547 8629 25600
subst 25597 25296 25289 25305 25601
refl 541
law 25603
subst 25596 538 25289 25602 25604
subst 25589 25590 25580 25595 25605
refl 542
law 25607
subst 25588 541 25580 25606 25608
subst 25579 25581 25383 25587 25609
refl 543
law 25611
subst 25578 542 25383 25610 25612
subst 25381 25571 25384 25576 25613
subst 25381 25384 25249 25570 25614
refl 544
law 25616
subst 25380 543 25249 25615 25617
subst 25245 25250 25239 25379 25618
subst 25244 544 25239 25619 25617
+ 25233 25289
+ 8583 25621
+ 8574 25622
+ 70 25623
+ 20 25624
+ 20 8585
+ 25254 25626
+ 8586 25627
+ 25251 25628
+ 8590 25629
+ 133 25630
= 25631 0
+ 20 25623
+ 70 25633
+ 133 25629
+ 8590 25635
= 25636 10509
= 25635 0
+ 20 25622
+ 8574 25639
+ 133 25628
+ 25251 25641
= 25642 25272
= 25641 0
+ 20 25621
+ 8583 25645
+ 133 25627
+ 8586 25647
= 25648 25279
= 25647 0
+ 25233 25290
+ 133 25626
+ 25254 25652
= 25653 25286
refl 25651
law 25655
subst 25654 25290 25235 25295 25656
+ 133 25286
+ 25254 134
= 25658 25659
spec 19755 25233 19756
spec 25660 25289 25661
subst 25650 25651 25236 25657 25662
refl 25646
law 25664
subst 25649 25645 25236 25663 25665
+ 133 25279
+ 8586 134
= 25667 25668
spec 19755 8583 19756
spec 25669 25621 25670
subst 25644 25646 25237 25666 25671
refl 25640
law 25673
subst 25643 25639 25237 25672 25674
+ 133 25272
+ 25251 134
= 25676 25677
spec 19755 8574 19756
spec 25678 25622 25679
subst 25638 25640 25238 25675 25680
refl 25634
law 25682
subst 25637 25633 25238 25681 25683
+ 133 10509
+ 8590 134
= 25685 25686
spec 19755 70 19756
spec 25687 25623 25688
subst 25632 25634 25239 25684 25689
= 25229 134
= 25228 0
+ 0 1156
+ 57 25693
* 25694 25289
+ 8 8634
+ 57 25696
* 25697 25626
= 25698 0
+ 8574 25408
+ 70 25700
+ 25289 25701
+ 25251 25410
+ 8590 25703
+ 25626 25704
= 25705 0
+ 25233 2547
+ 8583 25707
+ 8574 25708
+ 70 25709
+ 8 25710
+ 25254 8585
+ 8586 25712
+ 25251 25713
+ 8590 25714
+ 20 25715
= 25716 0
+ 8 25709
+ 70 25718
+ 20 25714
+ 8590 25720
= 25721 10509
= 25720 0
+ 8 25708
+ 8574 25724
+ 20 25713
+ 25251 25726
= 25727 25272
= 25726 0
+ 8 25707
+ 8583 25730
+ 20 25712
+ 8586 25732
= 25733 25279
+ 20 25286
+ 25254 28
= 25735 25736
spec 24884 25233 24885
spec 25737 2547 25738
refl 25731
law 25740
subst 25734 25730 25621 25739 25741
+ 20 25279
+ 8586 28
= 25743 25744
spec 24884 8583 24885
spec 25745 25707 25746
subst 25729 25731 25622 25742 25747
refl 25725
law 25749
subst 25728 25724 25622 25748 25750
+ 20 25272
+ 25251 28
= 25752 25753
spec 24884 8574 24885
spec 25754 25708 25755
subst 25723 25725 25623 25751 25756
refl 25719
law 25758
subst 25722 25718 25623 25757 25759
+ 20 10509
+ 8590 28
= 25761 25762
spec 24884 70 24885
spec 25763 25709 25764
subst 25717 25719 25624 25760 25765
+ 2547 25701
+ 8 25767
+ 8585 25704
+ 20 25769
= 25770 28
= 25769 0
+ 2547 25700
+ 70 25773
+ 8585 25703
+ 8590 25775
= 25776 10509
= 25775 0
+ 2547 25408
+ 8574 25779
+ 8585 25410
+ 25251 25781
= 25782 25272
= 25781 0
+ 2547 25233
+ 8583 25785
+ 8585 25254
+ 8586 25787
= 25788 25279
spec 25303 25233 25304
refl 25786
law 25791
subst 25789 25785 25707 25790 25792
+ 8585 25279
+ 8586 25301
= 25794 25795
+ 10402 11
+ 10402 0
+ 8 25798
= 25797 25799
all 25800
spec 37 2547 3121
spec 25801 8583 25802
spec 25796 25233 25803
subst 25784 25786 25708 25793 25804
refl 25780
law 25806
subst 25783 25779 25708 25805 25807
+ 8585 25272
+ 25251 25301
= 25809 25810
spec 25801 8574 25802
spec 25811 25408 25812
subst 25778 25780 25709 25808 25813
refl 25774
law 25815
subst 25777 25773 25709 25814 25816
+ 8585 10509
+ 8590 25301
= 25818 25819
spec 25801 70 25802
spec 25820 25700 25821
subst 25772 25774 25710 25817 25822
refl 25768
law 25824
subst 25771 25767 25710 25823 25825
+ 25626 0
+ 20 25301
= 25827 25828
spec 24557 2547 24558
spec 25829 25701 25830
subst 25706 25768 25711 25826 25831
subst 25706 25711 25624 25766 25832
* 57 25289
* 25693 25289
+ 25834 25835
* 57 25626
* 25696 25626
+ 25837 25838
= 25839 0
+ 25289 25835
+ 25626 25838
= 25842 25827
= 25838 0
+ 8574 25233
+ 25580 25845
+ 25251 25254
+ 25582 25847
= 25848 0
+ 8583 25845
+ 70 25850
+ 8586 25847
+ 8590 25852
= 25853 10509
+ 8586 25272
+ 25251 25279
= 25855 25856
+ 25340 0
+ 8 25858
= 25343 25859
all 25860
spec 37 8583 3121
spec 25861 8574 25862
spec 25857 25233 25863
refl 25851
law 25865
subst 25854 25850 25700 25864 25866
spec 25585 25845 25586
subst 25849 25851 25701 25867 25868
* 1156 25289
+ 25590 25870
* 8 25626
* 8634 25626
+ 25872 25873
= 25874 0
+ 25580 25870
+ 25582 25873
= 25877 25583
= 25873 0
* 1156 8
* 1156 2547
+ 25880 25881
* 8634 20
* 8634 8585
+ 25883 25884
= 25885 0
+ 8574 25881
+ 25251 25884
= 25888 25272
= 25884 0
* 133 2547
* 0 25891
* 148 8585
* 8 25893
= 25894 65
= 25893 0
* 442 133
* 2352 148
= 25898 8626
refl 25897
law 25900
subst 25899 442 2547 8629 25901
= 0 25898
* 148 347
= 10841 25904
spec 8654 20 8655
spec 25905 133 25906
subst 25903 25897 25891 25907 25901
subst 25896 25897 25462 25902 25908
subst 25896 25462 25232 25467 25909
refl 25892
law 25911
subst 25895 25891 25232 25910 25912
spec 8637 2547 8638
subst 25890 25892 25233 25913 25914
refl 25887
law 25916
subst 25889 25881 25233 25915 25917
+ 0 25884
= 25885 25919
= 25883 0
* 8 167
= 25922 65
refl 7531
law 25924
subst 25923 169 8564 9940 25925
spec 8637 8 8638
subst 25921 7531 8574 25926 25927
refl 25882
law 25929
subst 25920 25880 8574 25928 25930
subst 25886 25887 25845 25918 25931
* 8634 28
+ 25883 8635
= 25933 25934
* 2537 11
* 2537 8
+ 25937 10019
= 25936 25938
all 25939
spec 80 1156 3121
spec 25940 8 25941
spec 25935 2547 25942
subst 25879 25882 25845 25932 25943
refl 25876
law 25945
subst 25878 25870 25845 25944 25946
+ 0 25873
= 25874 25948
refl 25871
law 25950
subst 25949 25590 25580 25595 25951
subst 25875 25876 25846 25947 25952
* 25696 0
+ 65 8635
= 25954 25955
spec 85 1156 24727
spec 25956 25289 25957
subst 25844 25871 25846 25953 25958
subst 25844 25846 25701 25869 25959
refl 25841
law 25961
subst 25843 25835 25701 25960 25962
+ 0 25838
= 25839 25964
= 25837 0
* 57 2547
+ 254 25967
* 57 8585
+ 17244 25969
= 25970 0
+ 8 25967
+ 20 25969
= 25973 28
spec 62 2547 3121
refl 25972
law 25976
subst 25974 25967 2547 25975 25977
+ 0 25969
= 25970 25979
refl 25968
law 25981
subst 25980 254 8 18111 25982
subst 25971 25972 25289 25978 25983
* 57 28
+ 17244 61
= 25985 25986
* 57 11
+ 254 61
= 25988 25989
all 25990
spec 80 57 3121
spec 25991 8 25992
spec 25987 2547 25993
subst 25966 25968 25289 25984 25994
refl 25836
law 25996
subst 25965 25834 25289 25995 25997
subst 25840 25841 25702 25963 25998
* 25697 0
+ 61 25954
= 26000 26001
spec 18123 25693 18124
spec 26002 25289 26003
subst 25699 25836 25702 25999 26004
subst 25699 25702 25624 25833 26005
* 25694 538
* 25697 2353
= 26008 26000
refl 26007
law 26010
subst 26009 538 25289 25602 26011
* 0 2353
= 25228 26013
= 759 0
+ 25693 57
+ 25696 57
= 26017 0
+ 57 1156
+ 0 26019
+ 8 325
+ 57 11
= 26021 26022
spec 37 0 3121
spec 36 57 26024
spec 26023 1156 26025
+ 1156 57
+ 0 26027
+ 8634 57
+ 8 26029
= 26030 11
+ 8634 0
+ 0 8634
= 26032 26033
spec 18 1156 3121
spec 26034 57 26035
refl 26028
law 26037
subst 26031 26027 26019 26036 26038
+ 25696 0
+ 8 26032
= 26040 26041
spec 25 1156 24599
spec 26042 57 26043
subst 26018 26028 26020 26039 26044
subst 26018 26020 25694 26026 26045
s 25693
= 0 26017
+ 25693 1
s 26049
+ 25696 1
s 26051
= 26052 214
add0 25693
law 26054
refl 26050
law 26056
subst 26053 26049 25693 26055 26057
addS 25693 1
law 26059
subst 26018 26050 26047 26058 26060
refl 26016
law 26062
subst 26048 26016 26047 26061 26063
= 759 214
= 661 0
* 18095 0
* 18097 8
= 26068 0
+ 61 347
+ 254 2258
= 26071 0
+ 0 347
+ 8 2258
= 26074 11
refl 26073
law 26076
subst 26075 347 1156 8643 26077
+ 0 2258
= 26071 26079
refl 26070
law 26081
subst 26080 61 0 17209 26082
subst 26072 26073 25693 26078 26083
spec 18118 0 18125
subst 26069 26070 25693 26084 26085
= 661 70
refl 397
law 26088
subst 26087 392 18095 18148 26089
subst 26066 26067 25693 26086 26090
refl 537
law 26092
subst 26065 397 25693 26091 26093
subst 26015 26047 26016 26064 26094
subst 26015 26016 25694 26046 26095
refl 539
law 26097
subst 26014 537 25694 26096 26098
subst 25692 26007 25695 26012 26099
subst 25692 25695 25624 26006 26100
refl 540
law 26102
subst 25691 539 25624 26101 26103
subst 25230 25625 25239 25690 26104
subst 25230 25239 544 25620 26105
gen 26106
gen 26107
gen 26108
gen 26109
mp 549 25227 26110
intro 26111
imp 516 24040
all 26113
imp 26114 95
all 26115
imp 26116 95
imp 225 26117
all 26118
spec 26118 0 3121
mp 113 26120 17378
intro 26121
imp 396 24040
all 26123
imp 26124 95
all 26125
imp 26126 95
imp 472 26127
imp 26118 26128
all 26129
imp 2568 527
all 26131
imp 26132 95
all 26133
imp 26134 95
imp 118 26135
ind 26118
s 12415
* 26138 0
* 274 1
s 26140
= 26139 26141
imp 26142 95
all 26143
imp 26144 95
imp 2568 26145
all 26146
spec 26133 1 3121
mp 26147 26148 17133
intro 26149
intro 26150
mp 26136 26137 26151
spec 23275 8 23276
mp 123 26153 23278
mp 472 26154 3121
mp 225 3121 26155
* 22772 20
s 26157
= 24050 26158
imp 26159 95
all 26160
imp 26161 95
imp 11666 26162
all 26163
imp 26164 95
all 26165
imp 26166 95
* 477 8
= 26168 24235
imp 26169 95
all 26170
imp 26171 95
imp 26172 95
all 26173
* 607 8
= 26175 24246
imp 26176 95
all 26177
imp 26178 95
imp 26179 95
all 26180
imp 26181 95
imp 2320 26182
imp 24183 26183
imp 22770 26184
imp 9536 26185
imp 12405 2012
imp 338 26187
all 26188
* 778 8
s 24271
= 26190 26191
imp 26192 95
all 26193
imp 26194 95
imp 26195 95
all 26196
imp 26197 95
imp 472 26198
imp 11653 26199
imp 26189 26200
imp 3081 26201
all 26202
imp 457 2008
imp 338 26204
all 26205
* 811 8
* 22060 0
s 26208
= 26207 26209
imp 26210 95
all 26211
imp 26212 95
imp 26213 95
all 26214
imp 26215 95
imp 472 26216
imp 468 26217
imp 26206 26218
imp 3953 26219
all 26220
all 26221
spec 493 133 3121
spec 26222 20 26223
spec 26203 20 26224
spec 26186 8 26225
mp 453 26226 3121
mp 464 26227 3121
spec 113 20 3121
mp 11556 26228 26229
mp 833 26230 3121
* 24376 20
s 26232
= 24404 26233
imp 26234 95
all 26235
imp 26236 95
imp 14497 26237
all 26238
imp 26239 95
all 26240
imp 26241 95
= 10 882
imp 26243 95
all 26244
imp 26245 95
* 23028 0
* 23059 20
s 26248
= 26247 26249
imp 26250 95
all 26251
imp 26252 95
imp 26246 26253
all 26254
imp 26255 95
all 26256
imp 26257 95
* 148 26233
+ 26259 20
* 24376 26260
s 26261
= 24404 26262
imp 26263 95
all 26264
imp 26265 95
imp 14497 26266
all 26267
* 20 24235
+ 26269 0
spec 26256 26270 3121
* 811 0
= 26272 8
imp 26273 95
all 26274
imp 26275 95
s 24479
* 24099 26277
* 133 26277
+ 26279 8
* 22772 26280
s 26281
= 0 26262
* 24376 0
s 26284
* 148 26285
+ 26286 0
* 24376 26287
s 26288
* 24378 26285
= 26289 26290
* 23059 0
s 26292
* 8 26293
+ 26294 0
* 23059 26295
s 26296
* 23059 8
s 26298
* 26299 26293
= 26297 26300
all 26301
spec 504 22772 3121
spec 26302 133 26303
spec 26291 8 26304
refl 26282
law 26306
subst 26283 26282 26278 26305 26307
imp 1941 95
* 24378 26233
= 24404 26310
imp 26311 95
all 26312
imp 26313 95
* 23059 288
s 26315
= 26272 26316
imp 26317 95
all 26318
imp 26319 95
* 26316 8
= 26272 26321
imp 26322 95
all 26323
imp 26324 95
imp 26320 26325
= 24328 20
imp 26327 95
all 26328
imp 26329 95
= 24328 75
imp 26331 95
all 26332
imp 26333 95
imp 26330 26334
all 26335
* 214 605
s 26337
spec 358 26338 3121
spec 26336 24099 26339
spec 26326 26277 26340
= 26247 26316
imp 26342 95
all 26343
imp 26344 95
imp 9540 26345
spec 26346 0 3121
spec 230 148 23997
spec 360 148 11667
mp 14497 26349 3121
mp 15919 26348 26350
mp 26309 26351 3121
mp 2361 26347 26352
mp 24408 26341 26353
mp 26314 3121 26354
intro 26355
* 23059 133
s 26357
* 26316 26358
= 26247 26359
imp 26360 95
all 26361
imp 26362 95
subst 958 0 148 3121 6586
* 882 783
s 26365
* 26366 0
= 26367 8
imp 26368 95
all 26369
imp 26370 95
* 26277 24099
= 0 26310
* 24378 0
* 0 24378
= 26374 26375
spec 72 24099 3121
spec 26376 26277 26377
refl 26278
law 26379
subst 26373 26278 26372 26378 26380
* 22030 0
= 26382 26233
imp 26383 95
all 26384
imp 26385 95
= 26367 26358
imp 26387 95
all 26388
imp 26389 95
* 26358 8
= 26367 26391
imp 26392 95
all 26393
imp 26394 95
imp 26390 26395
* 1392 816
s 26397
* 26398 0
= 26399 20
imp 26400 95
all 26401
imp 26402 95
= 26399 75
imp 26404 95
all 26405
imp 26406 95
imp 26403 26407
all 26408
spec 358 22001 3121
spec 26409 26277 26410
spec 26396 24099 26411
* 22001 20
= 26413 26277
spec 26384 20 3121
mp 26414 26415 3121
intro 26416
mp 26386 26412 26417
subst 26371 26372 26278 26381 26418
subst 26363 148 0 26364 26419
mp 26314 3121 26420
intro 26421
mp 26309 26356 26422
intro 26423
dne 26424
subst 26276 26278 26282 26308 26425
intro 26426
gen 26427
mp 26268 26271 26428
intro 26429
mp 26258 3121 26430
intro 26431
gen 26432
mp 26171 3121 26433
intro 26434
dne 26435
mp 26242 3121 26436
intro 26437
gen 26438
mp 26174 26231 26439
intro 26440
dne 26441
mp 26167 3121 26442
intro 26443
gen 26444
mp 26116 26156 26445
intro 26446
dne 26447
intro 26448
intro 26449
gen 26450
mp 26130 26152 26451
mp 26119 26122 26452
intro 26453
intro 26454
gen 26455
gen 26456
mp 536 26112 26457
intro 26458
* 20 17917
+ 26460 8
* 133 26461
s 26462
= 26463 0
* 20 20
* 8 26465
* 0 26466
+ 1474 8590
+ 26467 26468
+ 57 26469
s 442
* 26471 17917
= 0 26472
= 26472 0
+ 57 8590
+ 57 1474
* 26475 26476
+ 57 2547
* 26478 17951
= 26479 0
+ 26467 8590
+ 26476 26481
* 8 25232
+ 26483 2547
+ 17951 26484
= 26485 0
+ 1474 26481
+ 57 26487
+ 8564 26484
+ 57 26489
= 26490 325
+ 26483 0
+ 8564 26492
+ 8564 0
+ 26483 26494
= 26493 26495
+ 2542 11
+ 8 17955
= 26497 26498
all 26499
spec 37 1474 3121
spec 26500 26467 26501
spec 26496 8590 26502
refl 26488
law 26504
subst 26491 26487 26469 26503 26505
+ 17951 0
+ 57 26494
= 26507 26508
+ 18119 0
= 26510 26022
all 26511
spec 26 57 3121
spec 26512 1474 26513
spec 26509 26481 26514
subst 26486 26488 26470 26506 26515
* 57 26476
* 8590 26476
+ 26517 26518
* 57 17951
* 2547 17951
+ 26520 26521
= 26522 0
+ 26476 26518
+ 17951 26521
= 26525 26507
= 26521 0
+ 8590 26467
+ 2547 0
+ 0 2547
= 26529 26530
spec 18 8590 3121
spec 26531 26467 26532
* 8590 1474
+ 25525 26534
* 2547 57
* 2547 8564
+ 26536 26537
= 26538 0
+ 8590 26534
+ 2547 26537
= 26541 26529
= 26537 0
* 0 26465
* 8 26544
* 8 25231
* 20 26546
= 26547 0
* 70 26465
spec 8593 26465 8595
* 65 26465
* 75 25231
* 0 25231
= 26552 26553
refl 26551
law 26555
subst 26554 65 70 8603 26556
= 0 26552
spec 90 26465 8613
subst 26558 26551 26545 26559 26556
subst 26548 26551 26549 26557 26560
subst 26548 26549 26467 26550 26561
* 20 1474
* 8 26563
* 133 8564
* 20 26565
= 26566 76
= 26565 0
* 1474 20
spec 10869 20 10870
* 76 20
* 169 133
= 26572 1156
refl 26571
law 26574
subst 26573 76 1474 9233 26575
= 0 26572
spec 8610 20 10878
subst 26577 26571 26563 26578 26575
subst 26568 26571 26569 26576 26579
subst 26568 26569 26544 26570 26580
refl 26564
law 26582
subst 26567 26563 26544 26581 26583
spec 13301 1474 13302
subst 26543 26564 26545 26584 26585
subst 26543 26545 26467 26562 26586
refl 26540
law 26588
subst 26542 26534 26467 26587 26589
+ 0 26537
= 26538 26591
spec 59 8590 3121
refl 26535
law 26594
subst 26592 25525 8590 26593 26595
subst 26539 26540 26528 26590 26596
* 2547 325
+ 26536 10860
= 26598 26599
* 8585 11
+ 10861 10889
= 26601 26602
all 26603
spec 80 8590 3121
spec 26604 57 26605
spec 26600 1474 26606
subst 26527 26535 26528 26597 26607
subst 26527 26528 26481 26533 26608
refl 26524
law 26610
subst 26526 26518 26481 26609 26611
+ 0 26521
= 26522 26613
= 26520 0
* 57 57
* 57 1474
+ 26616 26617
* 57 8564
+ 26616 26619
= 26620 0
+ 57 26617
+ 57 26619
= 26623 325
spec 62 1474 3121
refl 26622
law 26626
subst 26624 26617 1474 26625 26627
+ 0 26619
= 26620 26629
spec 62 57 3121
refl 26618
law 26632
subst 26630 26616 57 26631 26633
subst 26621 26622 26476 26628 26634
* 57 325
+ 26616 61
= 26636 26637
spec 25991 57 25992
spec 26638 1474 26639
subst 26615 26618 26476 26635 26640
refl 26519
law 26642
subst 26614 26517 26476 26641 26643
subst 26523 26524 26482 26612 26644
* 26478 0
+ 61 10860
= 26646 26647
spec 18123 8590 18124
spec 26648 26476 26649
subst 26480 26519 26482 26645 26650
subst 26480 26482 26470 26516 26651
* 26475 495
* 26478 17917
= 26654 26646
= 17917 0
+ 1474 57
+ 0 8564
= 26494 26658
spec 18 1474 3121
spec 26659 57 26660
s 1474
= 0 17954
= 17954 0
+ 1474 1
s 26665
= 17971 214
add0 1474
law 26668
refl 26666
law 26670
subst 26667 26665 1474 26669 26671
addS 1474 1
law 26673
subst 26664 26666 26662 26672 26674
refl 26657
law 26676
subst 26663 26657 26662 26675 26677
= 17917 214
refl 495
law 26680
subst 26679 76 1474 9233 26681
subst 26656 26662 26657 26678 26682
subst 26656 26657 26476 26661 26683
refl 26653
law 26685
subst 26655 495 26476 26684 26686
* 0 17917
= 26472 26688
= 26471 0
+ 8590 57
spec 26531 57 26532
s 8590
+ 2547 57
= 0 26694
= 26694 0
+ 8590 1
s 26697
+ 2547 1
s 26699
= 26700 214
add0 8590
law 26702
refl 26698
law 26704
subst 26701 26697 8590 26703 26705
addS 8590 1
law 26707
subst 26696 26698 26693 26706 26708
refl 26691
law 26710
subst 26695 26691 26693 26709 26711
= 26471 214
refl 500
law 26714
subst 26713 75 8590 9118 26715
subst 26690 26693 26691 26712 26716
subst 26690 26691 26475 26692 26717
refl 501
law 26719
subst 26689 500 26475 26718 26720
subst 26474 26653 26477 26687 26721
subst 26474 26477 26470 26652 26722
subst 26473 501 26470 26723 26720
+ 26469 57
+ 8564 2547
+ 26483 26726
+ 26727 57
= 26728 0
+ 57 26468
+ 26467 26730
+ 26483 325
+ 57 26492
= 26732 26733
* 20 25253
+ 26735 11
+ 26735 0
+ 8 26737
= 26736 26738
all 26739
spec 37 26467 3121
spec 26740 57 26741
spec 26734 26468 26742
+ 26468 57
+ 26467 26744
+ 26726 57
+ 26483 26746
= 26747 26492
= 26746 0
+ 1474 26475
+ 8564 325
= 26751 26508
spec 26500 57 26501
spec 26752 8590 26753
+ 1474 26691
+ 8564 26694
= 26756 26494
refl 26755
law 26758
subst 26757 26691 26475 26692 26759
+ 26726 0
+ 8564 26529
= 26761 26762
+ 2542 8
+ 26764 0
= 26765 26497
all 26766
spec 26 1474 3121
spec 26767 8590 26768
spec 26763 57 26769
subst 26749 26755 26750 26760 26770
subst 26749 26750 26730 26754 26771
refl 26745
law 26773
subst 26748 26744 26730 26772 26774
+ 26727 0
+ 26483 26761
= 26776 26777
+ 26735 8
+ 26779 0
= 26780 26736
all 26781
spec 26 26467 3121
spec 26782 26468 26783
spec 26778 57 26784
subst 26729 26745 26731 26775 26785
subst 26729 26731 26470 26743 26786
s 26469
= 0 26728
+ 26469 1
s 26790
+ 26727 1
s 26792
= 26793 214
add0 26469
law 26795
refl 26791
law 26797
subst 26794 26790 26469 26796 26798
addS 26469 1
law 26800
subst 26729 26791 26788 26799 26801
refl 26725
law 26803
subst 26789 26725 26788 26802 26804
= 26463 214
= 26462 0
* 0 8590
+ 26808 8
+ 0 26809
* 20 26810
+ 8580 20
+ 8 26812
* 133 26813
= 26814 0
* 20 26809
+ 76 26816
* 133 26812
+ 169 26818
= 26819 0
+ 1474 26816
+ 8564 26818
= 26822 26494
= 26818 0
* 20 26808
+ 26825 75
* 133 8580
+ 26827 442
= 26828 0
+ 26467 75
+ 26483 442
= 26831 26492
refl 26830
law 26833
subst 26832 75 8590 9118 26834
+ 0 442
= 26828 26836
= 26827 0
* 20 8590
* 0 26839
* 8 25891
= 26841 65
= 25891 0
* 8590 20
spec 13301 20 13302
* 75 20
= 25897 1156
refl 26846
law 26848
subst 26847 75 8590 9118 26849
= 0 25897
spec 13311 20 13312
subst 26851 26846 26839 26852 26849
subst 26843 26846 26844 26850 26853
subst 26843 26844 26466 26845 26854
refl 26840
law 26856
subst 26842 26839 26466 26855 26857
* 1474 8590
spec 10869 8590 10870
* 76 8590
* 169 2547
= 26862 8583
refl 26861
law 26864
subst 26863 76 1474 9233 26865
= 0 26862
spec 8610 8590 10878
subst 26867 26861 26825 26868 26865
subst 26838 26861 26859 26866 26869
subst 26838 26859 26840 26860 26870
subst 26838 26840 26467 26858 26871
refl 26826
law 26873
subst 26837 26825 26467 26872 26874
subst 26829 26830 26481 26835 26875
+ 8580 0
* 133 26877
+ 26827 347
= 26878 26879
spec 25440 26808 25441
spec 26880 8 26881
subst 26824 26826 26481 26876 26882
refl 26821
law 26884
subst 26823 26816 26481 26883 26885
+ 0 26818
= 26819 26887
refl 26817
law 26889
subst 26888 76 1474 9233 26890
subst 26820 26821 26487 26886 26891
spec 25440 0 25441
spec 24664 26809 26893
subst 26815 26817 26487 26892 26894
subst 26815 26487 26469 26503 26895
= 26462 347
= 26461 0
+ 26809 0
+ 26812 8
= 26900 0
+ 26808 16
+ 8580 11
+ 8 26877
= 26903 26904
* 20 8585
+ 26906 11
+ 26906 0
+ 8 26908
= 26907 26909
all 26910
spec 37 26808 3121
spec 26911 0 26912
spec 26905 8 26913
+ 26808 11
+ 8580 21
= 26916 26877
refl 26915
law 26918
subst 26917 11 16 4089 26919
+ 26812 0
+ 8580 28
= 26921 26922
+ 26906 8
+ 26924 0
= 26925 26907
all 26926
spec 26 26808 3121
spec 26927 8 26928
spec 26923 0 26929
subst 26901 26915 26902 26920 26930
subst 26901 26902 26810 26914 26931
= 26461 16
= 26460 0
* 8 26476
* 20 17951
= 26936 0
+ 8 26808
spec 4087 26808 4088
* 8 1474
+ 24649 26940
* 20 8564
+ 9146 26942
= 26943 0
+ 8 26940
+ 20 26942
= 26946 28
= 26942 0
* 70 20
spec 8593 20 8595
* 65 20
* 75 133
= 26952 1156
refl 26951
law 26954
subst 26953 65 70 8603 26955
= 0 26952
spec 90 20 8613
subst 26957 26951 26940 26958 26955
subst 26948 26951 26949 26956 26959
subst 26948 26949 26808 26950 26960
refl 26945
law 26962
subst 26947 26940 26808 26961 26963
+ 0 26942
= 26943 26965
refl 26941
law 26967
subst 26966 24649 8 19454 26968
subst 26944 26945 26938 26964 26969
spec 24680 1474 24681
subst 26937 26941 26938 26970 26971
subst 26937 26938 26809 26939 26972
= 26460 76
refl 496
law 26975
subst 26974 495 26476 26684 26976
subst 26934 26935 26809 26973 26977
refl 497
law 26979
subst 26933 496 26809 26978 26980
subst 26898 26899 26810 26932 26981
refl 498
law 26983
subst 26897 497 26810 26982 26984
subst 26807 26811 26469 26896 26985
refl 499
law 26987
subst 26806 498 26469 26986 26988
subst 26464 26788 26725 26805 26989
subst 26464 26725 26470 26787 26990
subst 26464 26470 501 26724 26991
gen 26992
gen 26993
gen 26994
mp 505 26459 26995
intro 26996
* 21391 8
* 22001 0
s 26999
= 26998 27000
imp 27001 95
all 27002
imp 27003 95
imp 27004 95
all 27005
imp 27006 95
= 64 288
imp 27008 95
all 27009
spec 22769 214 3121
spec 329 0 3121
mp 329 27011 27012
spec 11674 133 11687
+ 214 8
= 27015 20
spec 514 8 3121
+ 9 20
= 27018 0
+ 57 16
+ 189 8
= 0 27021
= 27021 0
+ 19704 8
= 27024 0
+ 57 21
= 27026 325
refl 26022
law 27028
subst 27027 11 16 4089 27029
+ 19704 0
+ 57 28
= 27031 27032
spec 26512 8 26513
spec 27033 0 27034
subst 27025 26022 27020 27030 27035
= 27021 16
= 189 0
spec 4087 57 4088
= 0 19723
= 19723 0
= 19727 214
refl 17274
law 27043
subst 27042 4212 8 13101 27044
addS 8 1
law 27046
subst 27041 17274 9 27045 27047
refl 17270
law 27049
subst 27040 17270 9 27048 27050
subst 27038 17270 18119 27039 27051
refl 10
law 27053
subst 27037 9 18119 27052 27054
subst 27023 26510 27020 27036 27055
subst 27022 10 27020 27056 27054
+ 325 8
spec 26512 0 26513
spec 26511 8 27059
= 27018 45
refl 27015
law 27062
subst 27061 214 325 17294 27063
subst 27019 27058 27020 27060 27064
subst 27019 27020 10 27057 27065
subst 27019 10 20 3121 27066
mp 27016 27017 27067
intro 27068
mp 516 27014 27069
mp 4564 27070 3121
mp 2320 27013 27071
* 22911 8
s 26382
= 27073 27074
imp 27075 95
all 27076
imp 27077 95
imp 27078 95
all 27079
imp 27080 95
* 21391 0
* 21390 21390
* 21390 27083
s 27084
= 27082 27085
imp 27086 95
all 27087
= 325 21390
imp 27089 95
all 27090
imp 27091 95
spec 440 473 3121
= 325 661
imp 27094 95
all 27095
imp 27096 95
imp 338 27097
imp 12345 27098
spec 345 189 3121
spec 27099 288 27100
mp 12341 27101 24214
mp 3081 27102 3121
mp 27092 27093 27103
* 656 783
s 27105
* 27106 8
s 26367
= 27107 27108
imp 27109 95
all 27110
imp 27111 95
imp 27112 95
all 27113
imp 27114 95
* 654 22910
* 17878 27116
+ 27117 8
* 22911 27118
= 27119 27074
imp 27120 95
all 27121
imp 27122 95
* 392 21390
* 12442 27124
+ 27125 0
spec 27113 27126 3121
* 21391 27126
* 22001 27125
s 27129
= 27128 27130
spec 27121 27125 3121
= 27119 0
* 21391 27125
+ 27134 27082
* 22911 27117
+ 27136 27073
= 27137 0
+ 27134 27085
* 22910 22910
* 22910 27140
s 27141
+ 27136 27142
= 27143 0
* 606 27125
s 27145
+ 27134 27146
* 21939 27117
s 27148
+ 27136 27149
= 27150 0
+ 21391 606
* 27152 27125
s 27153
+ 22911 21939
* 27155 27117
s 27156
* 0 27117
s 27158
= 27157 27159
= 0 22030
= 22030 0
+ 392 189
* 27163 605
s 27164
+ 654 392
* 27166 612
s 27167
= 27168 0
+ 21390 606
s 27170
= 0 27155
+ 22911 0
+ 22910 0
s 27174
= 27173 27175
spec 14 21390 3121
spec 27176 606 27177
refl 27152
law 27179
subst 27172 27152 27171 27178 27180
= 27168 214
* 27166 0
+ 664 397
= 27183 27184
+ 656 8
* 27186 0
+ 23494 65
= 27187 27188
all 27189
spec 86 392 3121
spec 27190 189 27191
spec 27185 605 27192
refl 27165
law 27194
subst 27182 27164 27170 27193 27195
subst 27169 27171 27152 27181 27196
s 10265
= 22030 27198
+ 392 20
s 27200
= 0 27166
addS 392 20
law 27203
refl 27163
law 27205
subst 27202 27163 27201 27204 27206
= 656 214
+ 654 133
= 0 27209
refl 27200
law 27211
subst 27210 27200 148 3121 27212
refl 654
law 27214
subst 27208 148 27200 27213 27215
subst 24814 27201 27163 27207 27216
refl 22001
law 27218
subst 27199 654 27163 27217 27219
subst 27162 27165 27152 27197 27220
subst 27161 22001 27152 27221 27219
refl 27154
law 27223
subst 27160 27152 22001 27222 27224
+ 27134 27145
s 27226
+ 27136 27148
s 27228
= 27229 214
= 0 27156
* 27155 0
* 22911 0
* 21939 0
+ 27233 27234
= 27232 27235
+ 27106 8
* 27237 0
* 27106 0
+ 27239 65
= 27238 27240
all 27241
spec 86 21391 3121
spec 27242 606 27243
spec 27236 27125 27244
refl 27153
law 27246
subst 27231 27153 27226 27245 27247
refl 27227
law 27249
subst 27230 27226 27153 27248 27250
addS 27134 27145
law 27252
subst 27151 27227 27154 27251 27253
subst 27151 27154 27130 27225 27254
+ 27136 214
= 27143 27256
= 0 27148
= 27148 0
* 189 12442
* 605 27124
* 27260 27261
* 612 27116
* 0 27263
= 27264 27141
* 392 17878
= 0 27266
= 27266 0
* 392 12427
* 392 20
* 654 27270
= 27271 664
refl 27269
law 27273
subst 27272 12427 605 3121 27274
+ 8580 8564
+ 8590 27276
+ 8 27277
= 0 27271
= 27271 0
+ 8 8590
* 18095 27281
* 18097 25234
= 27283 0
+ 27281 27276
+ 25234 0
+ 20 26529
= 27286 27287
spec 24557 8590 24558
spec 27288 27276 27289
* 57 27281
* 133 27281
+ 27291 27292
* 57 25234
* 148 25234
+ 27294 27295
= 27296 0
+ 27281 27292
+ 25234 27295
= 27299 27286
= 27295 0
+ 8564 8580
spec 17957 8580 17958
* 133 8590
+ 169 27304
* 148 2547
+ 167 27306
= 27307 0
+ 8564 27304
+ 2542 27306
= 27310 17955
= 27306 0
* 8 442
* 20 2352
= 27314 76
refl 27313
law 27316
subst 27315 442 2547 8629 27317
* 8564 20
spec 8667 20 8668
* 169 20
* 167 133
= 27322 1156
refl 27321
law 27324
subst 27323 169 8564 9940 27325
= 0 27322
spec 18932 20 18933
subst 27327 27321 27304 27328 27325
subst 27312 27321 27319 27326 27329
subst 27312 27319 27313 27320 27330
subst 27312 27313 8580 27318 27331
refl 27309
law 27333
subst 27311 27304 8580 27332 27334
+ 0 27306
= 27307 27336
refl 27305
law 27338
subst 27337 169 8564 9940 27339
subst 27308 27309 27302 27335 27340
* 148 28
+ 167 1521
= 27342 27343
* 288 11
+ 2226 1379
= 27345 27346
all 27347
spec 80 133 3121
spec 27348 8 27349
spec 27344 8590 27350
subst 27301 27305 27302 27341 27351
subst 27301 27302 27276 27303 27352
refl 27298
law 27354
subst 27300 27292 27276 27353 27355
+ 0 27295
= 27296 27357
= 27294 0
* 57 8590
+ 254 27360
+ 17244 25967
= 27362 0
+ 8 27360
+ 20 25967
= 27365 28
spec 62 8590 3121
refl 27364
law 27368
subst 27366 27360 8590 27367 27369
+ 0 25967
= 27362 27371
refl 27361
law 27373
subst 27372 254 8 18111 27374
subst 27363 27364 27281 27370 27375
spec 25987 8590 25993
subst 27359 27361 27281 27376 27377
refl 27293
law 27379
subst 27358 27291 27281 27378 27380
subst 27297 27298 27285 27356 27381
spec 18118 27281 18125
subst 27284 27293 27285 27382 27383
subst 27284 27285 27278 27290 27384
* 18095 12427
* 18097 27270
= 27387 18116
= 27270 0
* 19704 8
* 18095 20
= 27391 0
+ 254 75
+ 17244 442
= 27394 0
+ 8 75
+ 20 442
= 27397 28
refl 27396
law 27399
subst 27398 75 8590 9118 27400
= 27394 26836
refl 27393
law 27403
subst 27402 254 8 18111 27404
subst 27395 27396 27281 27401 27405
= 26067 26070
spec 18123 20 18124
spec 27407 8 27408
subst 27392 27393 27281 27406 27409
= 27270 1474
refl 12427
law 27412
subst 27411 189 19704 19738 27413
subst 27389 27390 27281 27410 27414
refl 27386
law 27416
subst 27388 12427 27281 27415 27417
* 0 27270
= 27271 27419
subst 27420 392 18095 18148 27274
subst 27280 27386 27282 27418 27421
subst 27280 27282 27278 27385 27422
subst 27279 27269 27278 27423 27274
* 19704 18092
+ 20 2542
* 18095 27426
= 27427 0
+ 8590 8580
+ 18092 27429
+ 2547 26906
+ 27426 27431
= 27432 0
+ 8564 27429
+ 8 27434
+ 2542 27431
+ 20 27436
= 27437 28
= 27436 0
+ 8590 27302
+ 2542 26906
+ 2547 27441
= 27442 26529
refl 27440
law 27444
subst 27443 27302 27276 27303 27445
+ 2542 26529
+ 2547 17955
= 27447 27448
+ 890 11
+ 890 0
+ 8 27451
= 27450 27452
all 27453
spec 37 8564 3121
spec 27454 8590 27455
spec 27449 8580 27456
subst 27439 27440 27277 27446 27457
refl 27435
law 27459
subst 27438 27434 27277 27458 27460
+ 27426 0
+ 20 17955
= 27462 27463
spec 24557 8564 24558
spec 27464 27429 27465
subst 27433 27435 27278 27461 27466
* 57 18092
* 20 18092
+ 27468 27469
* 57 27426
* 133 27426
+ 27471 27472
= 27473 0
+ 18092 27469
+ 27426 27472
= 27476 27462
= 27472 0
+ 75 26942
* 133 2542
+ 442 27480
= 27481 0
+ 8590 26942
+ 2547 27480
= 27484 26529
= 27480 0
* 8590 133
spec 13301 133 13302
* 442 148
= 27489 8626
refl 26952
law 27491
subst 27490 75 8590 9118 27492
= 0 27489
spec 13311 133 13312
subst 27494 26952 26942 27495 27492
subst 27486 26952 27487 27493 27496
subst 27486 27487 8580 27488 27497
refl 27483
law 27499
subst 27485 26942 8580 27498 27500
+ 0 27480
= 27481 27502
refl 27479
law 27504
subst 27503 75 8590 9118 27505
subst 27482 27483 27429 27501 27506
* 133 28
+ 442 347
= 27508 27509
spec 25440 8 25441
spec 27510 8564 27511
subst 27478 27479 27429 27507 27512
refl 27475
law 27514
subst 27477 27469 27429 27513 27515
+ 0 27472
= 27473 27517
= 27471 0
+ 254 26619
* 57 2542
+ 17244 27521
= 27522 0
+ 8 26619
+ 20 27521
= 27525 28
spec 62 8564 3121
refl 27524
law 27528
subst 27526 26619 8564 27527 27529
+ 0 27521
= 27522 27531
refl 27520
law 27533
subst 27532 254 8 18111 27534
subst 27523 27524 18092 27530 27535
spec 25987 8564 25993
subst 27519 27520 18092 27536 27537
refl 27470
law 27539
subst 27518 27468 18092 27538 27540
subst 27474 27475 27430 27516 27541
spec 27407 18092 27408
subst 27428 27470 27430 27542 27543
subst 27428 27430 27278 27467 27544
* 19704 12442
* 18095 17878
= 27547 26067
refl 27546
law 27549
subst 27548 12442 18092 18152 27550
* 0 17878
= 27266 27552
refl 27260
law 27554
subst 27553 189 19704 19738 27555
subst 27268 27546 27425 27551 27556
subst 27268 27425 27278 27545 27557
subst 27268 27278 27269 27424 27558
subst 27268 27269 21390 27275 27559
subst 27267 27260 21390 27560 27555
* 22910 0
= 27562 27141
= 0 27263
= 27263 0
* 605 392
* 27566 21390
* 612 654
* 27568 22910
* 0 22910
= 27569 27570
spec 10281 392 10282
refl 27567
law 27573
subst 27571 27566 21390 27572 27574
= 0 27569
* 27568 0
* 612 664
= 27577 27578
spec 10313 392 10314
spec 27579 21390 27580
subst 27576 27567 27261 27581 27574
subst 27565 27567 27083 27575 27582
refl 27261
law 27584
subst 27564 27261 27083 27583 27585
refl 27084
law 27587
subst 27563 27083 27261 27586 27588
subst 27265 21390 27260 27561 27589
* 17878 0
* 21939 27591
* 27266 2753
= 27592 27593
* 21985 65
* 661 3015
= 27595 27596
all 27597
* 20316 65
* 1008 76
= 27599 27600
all 27601
all 27602
spec 448 189 3121
spec 27603 605 27604
spec 27598 12442 27605
spec 27594 27124 27606
subst 27259 27262 27084 27590 27607
refl 27145
law 27609
subst 27258 27145 27084 27608 27610
refl 27139
law 27612
subst 27257 27084 27145 27611 27613
subst 27144 27147 27130 27255 27614
+ 27136 0
= 27137 27616
refl 27135
law 27618
subst 27617 27082 27085 3121 27619
subst 27138 27139 27130 27615 27620
+ 27117 0
* 22911 27622
+ 27136 27233
= 27623 27624
* 27106 11
+ 27107 27239
= 27626 27627
all 27628
spec 80 21391 3121
spec 27629 27125 27630
spec 27625 0 27631
subst 27133 27135 27130 27621 27632
mp 27131 27132 27633
intro 27634
mp 27123 27127 27635
intro 27636
mp 27115 3121 27637
intro 27638
gen 27639
mp 27088 27104 27640
intro 27641
dne 27642
mp 27081 3121 27643
intro 27644
gen 27645
mp 27010 27072 27646
intro 27647
dne 27648
mp 27007 3121 27649
intro 27650
gen 27651
mp 471 3121 27652
intro 27653
dne 27654
intro 27655
intro 27656
intro 27657
intro 27658
gen 27659
gen 27660
gen 27661
gen 27662
mp 494 26997 27663
intro 27664
* 2352 75
= 27666 0
* 133 89
* 133 75
* 148 27669
= 27670 0
* 133 8592
* 167 169
= 0 27673
spec 18932 76 18933
refl 444
law 27676
subst 27674 444 27672 27675 27677
= 27670 1521
= 27669 0
* 20 169
= 0 27681
= 27681 0
= 27681 76
refl 8592
law 27685
subst 27684 76 1474 9233 27686
subst 27683 26940 26808 26961 27687
subst 27682 8592 26808 27688 27686
* 20 70
= 27304 0
= 27313 65
refl 2849
law 27693
subst 27692 75 8590 9118 27694
* 1474 8
spec 10869 8 10870
* 76 8
= 27321 1474
refl 27698
law 27700
subst 27699 76 1474 9233 27701
= 0 27321
spec 8610 8 10878
subst 27703 27698 27690 27704 27701
subst 27691 27698 27696 27702 27705
subst 27691 27696 2849 27697 27706
subst 27691 2849 26808 27695 27707
= 27669 347
refl 89
law 27710
subst 27709 65 70 8603 27711
subst 27680 27690 26808 27708 27712
subst 27680 26808 8592 27689 27713
refl 27668
law 27715
subst 27679 89 8592 27714 27716
subst 27671 27672 444 27678 27717
spec 25905 65 25906
subst 27667 27668 444 27718 27719
gen 27720
gen 27721
gen 27722
gen 27723
mp 449 27665 27724
intro 27725
* 20 26465
s 27727
= 12430 27728
imp 27729 95
all 27730
imp 27731 95
s 65
* 9 27733
= 27734 435
spec 27730 27733 3121
s 70
* 214 27737
* 0 0
* 0 27739
s 27740
= 27738 27741
* 9 8
s 27743
* 21619 27744
= 27745 0
+ 27739 27740
+ 27739 27747
+ 27739 27748
+ 0 27749
+ 0 27750
+ 0 27751
+ 57 27752
+ 57 27753
* 214 214
* 214 27755
s 27756
* 9 9
* 9 27758
s 27759
= 0 27760
= 27760 0
+ 27753 57
+ 433 434
+ 433 27764
+ 433 27765
+ 8 27766
+ 8 27767
+ 8 27768
+ 57 27769
+ 27770 57
= 27771 0
+ 27752 57
+ 57 27773
+ 27769 57
+ 57 27775
= 27776 325
= 27775 0
+ 57 27751
+ 0 27779
spec 26023 27751 26025
+ 27751 57
+ 0 27782
+ 27768 57
+ 8 27784
= 27785 11
= 27784 0
+ 57 27750
+ 0 27788
spec 26023 27750 26025
+ 27750 57
+ 0 27791
+ 27767 57
+ 8 27793
= 27794 11
= 27793 0
+ 57 27749
+ 0 27797
spec 26023 27749 26025
+ 27749 57
+ 0 27800
+ 27766 57
+ 8 27802
= 27803 11
= 27802 0
+ 57 27748
+ 27739 27806
+ 433 325
+ 433 0
+ 57 27809
= 27808 27810
+ 26465 11
+ 26465 0
+ 8 27813
= 27812 27814
all 27815
spec 37 27739 3121
spec 27816 57 27817
spec 27811 27748 27818
+ 27748 57
+ 27739 27820
+ 27765 57
+ 433 27822
= 27823 27809
= 27822 0
+ 57 27747
+ 27739 27826
spec 27811 27747 27818
+ 27747 57
+ 27739 27829
+ 27764 57
+ 433 27831
= 27832 27809
= 27831 0
+ 57 27740
+ 27739 27835
spec 27811 27740 27818
+ 27740 57
+ 27739 27838
+ 434 57
+ 433 27840
= 27841 27809
+ 434 0
+ 0 434
= 27843 27844
spec 18 27740 3121
spec 27845 57 27846
refl 27839
law 27848
subst 27842 27838 27835 27847 27849
+ 27764 0
+ 433 27843
= 27851 27852
+ 26465 8
+ 27854 0
= 27855 27812
all 27856
spec 26 27739 3121
spec 27857 27740 27858
spec 27853 57 27859
subst 27834 27839 27836 27850 27860
subst 27834 27836 27826 27837 27861
refl 27830
law 27863
subst 27833 27829 27826 27862 27864
+ 27765 0
+ 433 27851
= 27866 27867
spec 27857 27747 27858
spec 27868 57 27869
subst 27825 27830 27827 27865 27870
subst 27825 27827 27806 27828 27871
refl 27821
law 27873
subst 27824 27820 27806 27872 27874
+ 27766 0
+ 433 27866
= 27876 27877
spec 27857 27748 27858
spec 27878 57 27879
subst 27805 27821 27807 27875 27880
subst 27805 27807 27797 27819 27881
refl 27801
law 27883
subst 27804 27800 27797 27882 27884
+ 27767 0
+ 8 27876
= 27886 27887
spec 25 27749 24599
spec 27888 57 27889
subst 27796 27801 27798 27885 27890
subst 27796 27798 27788 27799 27891
refl 27792
law 27893
subst 27795 27791 27788 27892 27894
+ 27768 0
+ 8 27886
= 27896 27897
spec 25 27750 24599
spec 27898 57 27899
subst 27787 27792 27789 27895 27900
subst 27787 27789 27779 27790 27901
refl 27783
law 27903
subst 27786 27782 27779 27902 27904
+ 27769 0
+ 8 27896
= 27906 27907
spec 25 27751 24599
spec 27908 57 27909
subst 27778 27783 27780 27905 27910
subst 27778 27780 27753 27781 27911
refl 27774
law 27913
subst 27777 27773 27753 27912 27914
+ 27770 0
+ 57 27906
= 27916 27917
spec 26512 27752 26513
spec 27918 57 27919
subst 27772 27774 27754 27915 27920
s 27753
= 0 27771
+ 27753 1
s 27924
+ 27770 1
s 27926
= 27927 214
add0 27753
law 27929
refl 27925
law 27931
subst 27928 27924 27753 27930 27932
addS 27753 1
law 27934
subst 27772 27925 27922 27933 27935
refl 27763
law 27937
subst 27923 27763 27922 27936 27938
= 27760 214
= 27759 0
+ 0 27739
+ 0 27942
+ 57 27943
* 325 27944
+ 8 433
+ 8 27946
+ 57 27947
* 18119 27948
= 27949 0
+ 0 27748
+ 27944 27951
+ 8 27765
+ 27948 27953
= 27954 0
+ 27943 27951
+ 57 27956
+ 27947 27953
+ 57 27958
= 27959 325
= 27958 0
+ 27942 27951
+ 0 27962
+ 27946 27953
+ 8 27964
= 27965 11
= 27964 0
+ 27739 27951
+ 0 27968
+ 433 27953
+ 8 27970
= 27971 11
+ 433 11
+ 8 27809
= 27973 27974
spec 27816 0 27817
spec 27975 27748 27976
refl 27969
law 27978
subst 27972 27968 27750 27977 27979
+ 27946 0
= 27981 27974
spec 25 27739 24599
spec 27982 27951 27983
subst 27967 27969 27751 27980 27984
refl 27963
law 27986
subst 27966 27962 27751 27985 27987
+ 27947 0
+ 8 27981
= 27989 27990
spec 25 27942 24599
spec 27991 27951 27992
subst 27961 27963 27752 27988 27993
refl 27957
law 27995
subst 27960 27956 27752 27994 27996
+ 27948 0
+ 57 27989
= 27998 27999
spec 26512 27943 26513
spec 28000 27951 28001
subst 27955 27957 27753 27997 28002
* 57 27944
* 0 27944
+ 28004 28005
* 57 27948
* 8 27948
+ 28007 28008
= 28009 0
+ 27944 28005
+ 27948 28008
= 28012 27998
= 28008 0
* 0 27943
+ 58 28015
* 8 27947
+ 24649 28017
= 28018 0
+ 0 28015
+ 8 28017
= 28021 11
= 28017 0
* 0 27942
+ 27739 28024
* 8 27946
+ 433 28026
= 28027 27809
* 8 11
+ 433 65
= 28029 28030
spec 79 0 24701
spec 28031 27739 28032
refl 28025
law 28034
subst 28028 28024 27747 28033 28035
spec 28031 27942 28032
subst 28023 28025 27748 28036 28037
refl 28020
law 28039
subst 28022 28015 27748 28038 28040
+ 0 28017
= 28018 28042
refl 28016
law 28044
subst 28043 58 0 24709 28045
subst 28019 28020 27951 28041 28046
spec 24716 27943 24717
subst 28014 28016 27951 28047 28048
refl 28011
law 28050
subst 28013 28005 27951 28049 28051
+ 0 28008
= 28009 28053
= 28007 0
* 57 27943
+ 26616 28056
* 57 27947
+ 26616 28058
= 28059 0
+ 57 28056
+ 57 28058
= 28062 325
= 28058 0
* 57 27942
+ 61 28065
* 57 27946
+ 254 28067
= 28068 0
+ 0 28065
+ 8 28067
= 28071 11
= 28067 0
* 57 27739
+ 61 28074
* 57 433
+ 254 28076
= 28077 0
+ 0 28074
+ 8 28076
= 28080 11
spec 62 27739 3121
refl 28079
law 28083
subst 28081 28074 27739 28082 28084
+ 0 28076
= 28077 28086
refl 28075
law 28088
subst 28087 61 0 17209 28089
subst 28078 28079 27942 28085 28090
spec 25991 0 25992
spec 25990 27739 28092
subst 28073 28075 27942 28091 28093
refl 28070
law 28095
subst 28072 28065 27942 28094 28096
+ 0 28067
= 28068 28098
refl 28066
law 28100
subst 28099 61 0 17209 28101
subst 28069 28070 27943 28097 28102
spec 25990 27942 28092
subst 28064 28066 27943 28103 28104
refl 28061
law 28106
subst 28063 28056 27943 28105 28107
+ 0 28058
= 28059 28109
refl 28057
law 28111
subst 28110 26616 57 26631 28112
subst 28060 28061 27944 28108 28113
spec 26638 27943 26639
subst 28055 28057 27944 28114 28115
refl 28006
law 28117
subst 28054 28004 27944 28116 28118
subst 28010 28011 27952 28052 28119
spec 18123 0 18124
spec 18122 27944 28121
subst 27950 28006 27952 28120 28122
subst 27950 27952 27753 28003 28123
* 325 27755
* 18119 27758
= 28126 18120
= 27758 0
* 325 325
* 18119 18119
= 28130 0
+ 325 27942
spec 26511 27942 27059
* 0 325
+ 26636 28134
* 57 18119
* 8 18119
+ 28136 28137
= 28138 0
+ 325 28134
+ 18119 28137
= 28141 26510
= 28137 0
+ 58 27739
+ 24649 433
+ 0 433
= 28145 28146
refl 28144
law 28148
subst 28147 58 0 24709 28149
spec 24716 0 24717
subst 28143 28144 27942 28150 28151
refl 28140
law 28153
subst 28142 28134 27942 28152 28154
+ 0 28137
= 28138 28156
= 28136 0
+ 26616 254
= 28159 0
+ 57 61
+ 57 254
= 28162 325
refl 28161
law 28164
subst 28163 61 0 17209 28165
+ 0 254
= 28159 28167
refl 26637
law 28169
subst 28168 26616 57 26631 28170
subst 28160 28161 325 28166 28171
spec 26638 0 26639
subst 28158 26637 325 28172 28173
refl 28135
law 28175
subst 28157 26636 325 28174 28176
subst 28139 28140 28132 28155 28177
spec 18122 325 28121
subst 28131 28135 28132 28178 28179
subst 28131 28132 27944 28133 28180
* 325 214
* 18119 9
= 28183 18120
refl 28182
law 28185
subst 28184 214 325 17294 28186
* 0 9
= 27758 28188
refl 27755
law 28190
subst 28189 214 325 17294 28191
subst 28128 28182 28129 28187 28192
subst 28128 28129 27944 28181 28193
refl 28125
law 28195
subst 28127 27755 27944 28194 28196
* 0 27758
= 27759 28198
refl 27756
law 28200
subst 28199 214 325 17294 28201
subst 27941 28125 27945 28197 28202
subst 27941 27945 27753 28124 28203
refl 27757
law 28205
subst 27940 27756 27753 28204 28206
subst 27762 27922 27763 27939 28207
subst 27762 27763 27754 27921 28208
subst 27761 27757 27754 28209 28206
+ 57 325
+ 57 27942
* 28211 28212
+ 57 18119
+ 57 27946
* 28214 28215
= 28216 0
+ 0 27951
+ 57 28218
+ 28212 28219
+ 8 27953
+ 57 28221
+ 28215 28222
= 28223 0
+ 27942 28219
+ 57 28225
+ 27946 28222
+ 57 28227
= 28228 325
= 28227 0
+ 27739 28219
+ 0 28231
+ 433 28222
+ 8 28233
= 28234 11
= 28233 0
+ 27739 28218
+ 57 28237
+ 433 28221
+ 57 28239
= 28240 325
= 28239 0
spec 27975 27951 27976
subst 28242 27969 27751 27980 28243
refl 28238
law 28245
subst 28241 28237 27751 28244 28246
spec 27811 28218 27818
subst 28236 28238 27779 28247 28248
refl 28232
law 28250
subst 28235 28231 27779 28249 28251
spec 27982 28219 27983
subst 28230 28232 27780 28252 28253
subst 28230 27780 27753 27781 28254
refl 28226
law 28256
subst 28229 28225 27753 28255 28257
+ 28215 0
+ 57 27981
= 28259 28260
spec 26512 27942 26513
spec 28261 28219 28262
subst 28224 28226 27754 28258 28263
* 57 28212
* 325 28212
+ 28265 28266
* 57 28215
* 18119 28215
+ 28268 28269
= 28270 0
+ 28212 28266
+ 28215 28269
= 28273 28259
= 28269 0
+ 0 27747
+ 28212 28276
+ 8 27764
+ 28215 28278
= 28279 0
+ 27942 28276
+ 57 28281
+ 27946 28278
+ 57 28283
= 28284 325
= 28283 0
+ 27739 28276
+ 0 28287
+ 433 28278
+ 8 28289
= 28290 11
spec 27975 27747 27976
refl 28288
law 28293
subst 28291 28287 27951 28292 28294
spec 27982 28276 27983
subst 28286 28288 28218 28295 28296
refl 28282
law 28298
subst 28285 28281 28218 28297 28299
spec 28261 28276 28262
subst 28280 28282 28219 28300 28301
* 0 28212
+ 28265 28303
* 8 28215
+ 28268 28305
= 28306 0
+ 28212 28303
+ 28215 28305
= 28309 28259
= 28305 0
+ 58 28024
+ 24649 28026
= 28313 0
+ 0 28024
+ 8 28026
= 28316 11
refl 28315
law 28318
subst 28317 28024 27747 28033 28319
+ 0 28026
= 28313 28321
refl 28312
law 28323
subst 28322 58 0 24709 28324
subst 28314 28315 28276 28320 28325
spec 24716 27942 24717
subst 28311 28312 28276 28326 28327
refl 28308
law 28329
subst 28310 28303 28276 28328 28330
+ 0 28305
= 28306 28332
= 28268 0
+ 26616 28065
+ 26616 28067
= 28336 0
+ 57 28065
+ 57 28067
= 28339 325
refl 28338
law 28341
subst 28340 28065 27942 28094 28342
= 28336 28098
refl 28335
law 28345
subst 28344 26616 57 26631 28346
subst 28337 28338 28212 28343 28347
spec 26638 27942 26639
subst 28334 28335 28212 28348 28349
refl 28304
law 28351
subst 28333 28265 28212 28350 28352
subst 28307 28308 28277 28331 28353
spec 18122 28212 28121
subst 28275 28304 28277 28354 28355
subst 28275 28277 28219 28302 28356
refl 28272
law 28358
subst 28274 28266 28219 28357 28359
+ 0 28269
= 28270 28361
refl 28267
law 28363
subst 28362 28265 28212 28350 28364
subst 28271 28272 28220 28360 28365
* 28214 0
+ 61 18120
= 28367 28368
spec 18123 325 18124
spec 28369 28212 28370
subst 28217 28267 28220 28366 28371
subst 28217 28220 27754 28264 28372
* 214 0
s 28374
* 28211 28375
* 28214 27744
= 28377 28367
= 27744 0
+ 27942 57
+ 27946 57
= 28381 0
+ 57 27739
+ 0 28383
spec 26023 27739 26025
+ 27739 57
+ 0 28386
+ 433 57
+ 8 28388
= 28389 11
= 27809 28146
spec 18 27739 3121
spec 28391 57 28392
refl 28387
law 28394
subst 28390 28386 28383 28393 28395
spec 27982 57 27983
subst 28382 28387 28384 28396 28397
subst 28382 28384 28212 28385 28398
s 27942
= 0 28381
+ 27942 1
s 28402
+ 27946 1
s 28404
= 28405 214
add0 27942
law 28407
refl 28403
law 28409
subst 28406 28402 27942 28408 28410
addS 27942 1
law 28412
subst 28382 28403 28400 28411 28413
refl 28380
law 28415
subst 28401 28380 28400 28414 28416
= 27744 214
= 27743 0
* 325 0
* 18119 8
= 28421 0
+ 61 27739
+ 254 433
= 28424 28146
refl 28423
law 28426
subst 28425 61 0 17209 28427
spec 18122 0 28121
subst 28422 28423 27942 28428 28429
= 27743 70
refl 28374
law 28432
subst 28431 214 325 17294 28433
subst 28419 28420 27942 28430 28434
refl 28375
law 28436
subst 28418 28374 27942 28435 28437
subst 28379 28400 28380 28417 28438
subst 28379 28380 28212 28399 28439
refl 28376
law 28441
subst 28378 28375 28212 28440 28442
* 0 27744
= 27745 28444
s 214
= 21619 0
+ 325 57
+ 18119 57
= 28449 0
+ 57 17267
+ 57 17270
= 28452 325
refl 28451
law 28454
subst 28453 17267 325 17269 28455
spec 26511 57 27059
subst 28450 28451 28211 28456 28457
s 325
= 0 28449
+ 325 1
s 28461
+ 18119 1
s 28463
= 28464 214
add0 325
law 28466
refl 28462
law 28468
subst 28465 28461 325 28467 28469
addS 325 1
law 28471
subst 28450 28462 28459 28470 28472
refl 28448
law 28474
subst 28460 28448 28459 28473 28475
= 21619 214
refl 28446
law 28478
subst 28477 214 325 17294 28479
subst 28447 28459 28448 28476 28480
subst 28447 28448 28211 28458 28481
* 28446 28375
refl 28483
law 28484
subst 28445 28446 28211 28482 28485
subst 27746 28376 28213 28443 28486
subst 27746 28213 27754 28373 28487
subst 27746 27754 27757 28210 28488
subst 27742 214 8 14466 28489
mp 27735 27736 28490
intro 28491
mp 27732 3121 28492
intro 28493
gen 28494
mp 217 14459 28495
intro 28496
dne 28497
intro 28498
gen 28499
mp 441 27726 28500
intro 28501
spec 219 0 3121
mp 213 28503 12683
intro 28504
gen 28505
mp 432 28502 28506
intro 28507
imp 419 95
all 28509
= 23296 20
imp 28511 95
all 28512
imp 28513 95
imp 28514 95
imp 709 28515
imp 28516 95
imp 28517 95
all 28518
imp 28519 95
* 214 8
spec 409 28521 3121
spec 28520 20 28522
imp 717 95
all 28524
imp 28525 95
spec 28524 0 3121
imp 23303 717
* 474 0
+ 28529 8
= 28530 605
imp 28531 95
all 28532
imp 28533 95
imp 28534 95
imp 21120 28535
imp 28536 95
imp 28537 21129
all 28538
= 412 612
imp 28540 95
all 28541
imp 28542 95
imp 28543 95
imp 278 28544
imp 28545 95
= 612 280
imp 28547 95
all 28548
imp 28549 95
imp 28550 95
imp 278 28551
imp 28552 95
imp 28546 28553
all 28554
all 28555
spec 423 133 3121
spec 28556 20 28557
spec 28539 8 28558
spec 28528 0 28559
mp 419 28560 3121
mp 287 28527 28561
intro 28562
mp 28526 3121 28563
intro 28564
gen 28565
mp 28510 28523 28566
intro 28567
dne 28568
gen 28569
gen 28570
gen 28571
mp 430 28508 28572
intro 28573
mp 418 3121 23442
intro 28575
dne 28576
mp 278 3121 28577
mp 416 3121 3121
intro 28579
intro 28580
mp 418 3121 28581
intro 28582
dne 28583
spec 557 0 3121
= 0 23455
subst 28586 412 148 3121 23463
subst 12406 412 280 23464 28587
mp 281 28585 28588
intro 28589
mp 559 3121 28590
intro 28591
gen 28592
mp 415 28584 28593
intro 28594
dne 28595
mp 284 28578 28596
intro 28597
intro 28598
gen 28599
gen 28600
gen 28601
gen 28602
mp 424 28574 28603
intro 28604
= 398 189
imp 28606 95
all 28607
imp 28608 95
imp 28609 95
imp 396 28610
imp 28611 95
imp 28612 95
all 28613
imp 28614 95
imp 408 28615
all 28616
= 14471 1
imp 28618 95
all 28619
imp 28620 95
imp 28621 95
imp 14470 28622
imp 28623 95
imp 28624 95
all 28625
imp 28626 95
ind 408
+ 64 1
= 28629 1
imp 28630 95
all 28631
imp 28632 95
imp 28633 95
imp 329 28634
imp 28635 95
spec 28625 1 3121
mp 329 3121 27012
* 214 1
+ 28639 1
= 28640 1
spec 28631 1 3121
* 9 1
+ 28643 1
= 28644 0
mul0 214
law 28646
add0 28639
law 28648
subst 28645 28639 1 28647 28649
mp 28641 28642 28650
intro 28651
mp 28633 28638 28652
intro 28653
mp 28636 28637 28654
intro 28655
mp 28627 28628 28656
+ 664 8
= 28658 392
imp 28659 95
all 28660
imp 28661 95
imp 28662 95
imp 11666 28663
imp 28664 95
imp 28665 95
all 28666
imp 28667 95
mp 402 3121 3121
intro 28669
intro 28670
mp 404 3121 28671
intro 28672
dne 28673
+ 23494 8
= 28675 654
imp 28676 95
all 28677
imp 28678 95
imp 28679 95
imp 14497 28680
imp 28681 95
imp 28682 95
all 28683
imp 28684 95
= 9 392
imp 28686 95
= 21334 654
imp 28688 95
all 28689
imp 28690 95
+ 664 189
= 28692 392
imp 28693 95
all 28694
imp 28695 95
imp 28696 95
imp 28691 28697
imp 28698 95
spec 28683 9 3121
imp 27038 95
= 21339 8
imp 28702 95
all 28703
imp 28704 95
imp 28701 28705
imp 11682 28706
spec 231 9 3121
spec 28707 392 28708
mp 22645 28709 3121
mp 28687 28710 3121
mp 28691 3121 28711
+ 397 9
= 28713 189
spec 28694 0 3121
+ 661 189
= 28716 0
s 398
s 23485
= 28719 214
refl 28718
law 28721
subst 28720 398 20 3121 28722
addS 397 8
law 28724
subst 28717 28718 189 28723 28725
mp 28714 28715 28726
intro 28727
mp 28696 28712 28728
intro 28729
mp 28699 28700 28730
intro 28731
mp 28685 3121 28732
intro 28733
+ 664 1
= 28735 392
imp 28736 95
all 28737
imp 28738 95
imp 28739 95
imp 12345 28740
imp 28741 95
spec 28683 1 3121
spec 329 133 3121
mp 12345 3121 28744
* 392 214
+ 28746 1
= 28747 189
spec 28737 214 3121
+ 23902 1
= 28750 0
+ 397 392
= 23748 0
+ 70 0
+ 70 189
= 28754 28755
= 0 654
= 0 189
refl 9
law 28759
subst 28758 9 392 3121 28760
refl 392
law 28762
subst 28757 392 9 28761 28763
+ 64 9
refl 28765
law 28766
subst 28756 9 392 28764 28767
subst 28753 28713 189 28726 28768
mulS 392 0
law 28770
add0 28746
law 28772
subst 28751 28746 28752 28771 28773
subst 28751 28752 189 28769 28774
mp 28748 28749 28775
intro 28776
mp 28739 28745 28777
intro 28778
mp 28742 28743 28779
intro 28780
mp 28685 3121 28781
intro 28782
mp 28687 28734 28783
intro 28784
dne 28785
mp 28685 3121 28786
intro 28787
gen 28788
mp 401 28674 28789
intro 28790
dne 28791
intro 28792
mp 404 3121 23640
intro 28794
dne 28795
mp 396 28793 28796
mp 28668 3121 28797
intro 28798
gen 28799
mp 407 3121 28800
intro 28801
dne 28802
intro 28803
gen 28804
mp 28617 28657 28805
gen 28806
mp 410 28605 28807
intro 28808
= 11 392
imp 28810 95
all 28811
imp 28812 95
imp 28813 377
imp 338 28814
all 28815
imp 28816 381
imp 28817 95
imp 28818 95
imp 338 28819
imp 28820 95
imp 28821 95
all 28822
imp 28823 95
imp 389 28824
all 28825
imp 2124 377
imp 338 28827
all 28828
imp 28829 221
imp 28830 95
imp 28831 95
imp 338 28832
imp 28833 95
imp 28834 95
all 28835
imp 28836 95
ind 389
= 65 189
imp 28839 95
all 28840
imp 28841 95
imp 2124 28842
imp 338 28843
all 28844
imp 123 95
imp 28845 28846
imp 28847 95
imp 28848 95
imp 329 28849
imp 28850 95
spec 28835 214 3121
spec 202 1 3121
spec 12354 0 12355
spec 12353 1 28854
mp 338 28855 3121
mp 2124 28856 3121
mp 2564 28853 28857
intro 28858
dne 28859
intro 28860
intro 28861
gen 28862
mp 28845 3121 28863
mp 123 28864 23278
intro 28865
mp 28848 28638 28866
intro 28867
mp 28851 28852 28868
intro 28869
mp 28837 28838 28870
= 11 654
imp 28872 95
all 28873
imp 28874 95
imp 28875 377
imp 338 28876
all 28877
imp 728 95
imp 28878 28879
imp 28880 95
imp 28881 95
imp 338 28882
imp 28883 95
imp 28884 95
all 28885
imp 28886 95
* 8 189
= 325 28888
imp 28889 95
all 28890
imp 28891 95
* 20 392
= 65 28893
imp 28894 95
all 28895
imp 28896 95
imp 28813 28897
imp 338 28898
all 28899
= 134 28888
imp 28901 95
all 28902
imp 28903 95
imp 28904 95
imp 28900 28905
imp 28906 95
imp 28907 95
imp 28892 28908
imp 28909 95
spec 28885 28188 3121
spec 345 0 3121
spec 344 9 28912
mp 338 28913 3121
spec 329 8 3121
mp 12703 28914 28915
mp 28892 3121 28916
imp 28758 95
spec 9131 189 9133
imp 457 509
imp 338 28920
spec 28921 0 3121
mp 338 28922 3121
spec 360 20 11667
spec 230 189 23997
mp 28813 28925 3121
mp 28918 28926 3121
mp 396 28924 28927
mp 373 28923 28928
mp 377 28919 28929
mp 28897 3121 28930
intro 28931
= 70 28888
spec 28895 8 3121
= 1474 28893
subst 958 0 189 3121 6586
* 0 392
= 397 28937
spec 72 189 3121
spec 28938 8 28939
subst 28935 189 0 28936 28940
mp 28933 28934 28941
intro 28942
mp 28897 3121 28943
intro 28944
mp 28918 28932 28945
intro 28946
dne 28947
intro 28948
intro 28949
gen 28950
mp 28900 3121 28951
= 11 28888
imp 28953 95
all 28954
imp 28955 95
spec 11500 0 11501
spec 24138 28188 28957
mp 142 28958 3121
spec 368 0 3121
spec 367 9 28960
mp 12703 28961 28915
mp 28956 28959 28962
mp 28904 28952 28963
intro 28964
mp 28907 28917 28965
intro 28966
mp 28910 28911 28967
intro 28968
intro 28969
mp 142 3121 3121
intro 28971
intro 28972
mp 382 3121 28973
intro 28974
dne 28975
mp 142 28970 28976
intro 28977
mp 380 3121 3121
intro 28979
intro 28980
mp 382 3121 28981
intro 28982
dne 28983
mp 380 28978 28984
intro 28985
mp 383 3121 3121
intro 28987
intro 28988
mp 385 3121 28989
intro 28990
dne 28991
mp 383 28986 28992
intro 28993
mp 385 3121 22611
intro 28995
dne 28996
mp 338 28994 28997
intro 28998
mp 386 28999 3121
mp 28887 3121 29000
intro 29001
gen 29002
mp 388 3121 29003
intro 29004
dne 29005
intro 29006
gen 29007
mp 28826 28871 29008
gen 29009
mp 391 28809 29010
intro 29011
+ 9146 0
= 29013 75
imp 29014 95
all 29015
imp 29016 95
= 28 9146
imp 29018 95
all 29019
imp 29020 95
= 134 25428
imp 29022 95
all 29023
imp 29024 95
+ 25428 0
= 29026 8
imp 29027 95
all 29028
imp 29029 95
imp 29030 142
imp 29025 29031
spec 24139 24649 24140
spec 29032 65 29033
= 8 24649
spec 4128 24649 4129
= 0 9146
refl 24649
law 29038
subst 29037 24649 8 19454 29039
mp 29035 29036 29040
mp 29021 29034 29041
= 29026 169
imp 29043 95
all 29044
imp 29045 95
imp 338 29046
imp 11556 29047
= 168 2258
imp 29049 95
all 29050
imp 29051 95
imp 129 29052
imp 24183 29053
all 29054
= 11029 169
imp 29056 95
all 29057
imp 29058 95
imp 129 29059
imp 12397 29060
all 29061
all 29062
spec 178 8 3121
spec 29063 8 29064
spec 29055 57 29065
spec 29048 0 29066
mp 11552 29067 11578
mp 338 29068 3121
mp 29017 29042 29069
intro 29070
gen 29071
gen 29072
mp 369 29012 29073
intro 29074
+ 19723 0
= 29076 17270
imp 29077 95
all 29078
imp 29079 95
= 14013 21
imp 29081 95
all 29082
imp 29083 95
imp 29084 1425
all 29085
spec 187 8 3121
spec 29086 0 29087
spec 185 57 29088
= 190 17270
imp 29090 95
all 29091
imp 29092 95
= 29076 189
imp 29094 95
all 29095
imp 29096 95
+ 18130 0
= 29098 392
imp 29099 95
all 29100
imp 29101 95
= 29098 8
imp 29103 95
all 29104
imp 29105 95
imp 11682 29106
imp 29102 29107
+ 18132 0
= 29109 20
imp 29110 95
all 29111
imp 29112 95
= 29109 8
imp 29114 95
all 29115
imp 29116 95
imp 129 29117
imp 29113 29118
all 29119
spec 146 17270 3121
spec 29120 9 29121
spec 29108 17267 29122
= 17270 9
imp 27041 29106
spec 131 17270 3121
spec 29125 9 29126
subst 28758 9 18119 27052 28760
subst 27041 18119 9 29128 27039
mp 29124 29127 29129
mp 29097 29123 29130
= 10 17270
imp 29132 95
all 29133
imp 29134 95
imp 207 11682
imp 12414 29136
spec 20512 214 20513
spec 29137 17267 29138
mp 194 29139 3121
= 214 17267
spec 17262 17267 17263
subst 17271 17267 325 17269 17285
subst 17261 325 17267 29143 17294
mp 29141 29142 29144
mp 29135 29140 29145
mp 29093 29131 29146
mp 29080 29089 29147
intro 29148
gen 29149
gen 29150
mp 362 29075 29151
intro 29152
= 1521 442
imp 29154 95
all 29155
imp 29156 95
* 133 70
= 29158 75
spec 29155 70 3121
* 148 8590
= 29161 0
* 347 8
* 2258 20
= 29164 1474
refl 29163
law 29166
subst 29165 347 20 3121 29167
= 0 29164
spec 8650 8 8656
subst 29169 29163 29158 29170 29167
subst 29162 29163 75 29168 29171
mp 29159 29160 29172
intro 29173
mp 29157 3121 29174
intro 29175
gen 29176
mp 350 3121 29177
intro 29178
dne 29179
intro 29180
gen 29181
gen 29182
gen 29183
mp 359 29153 29184
intro 29185
+ 26616 0
= 29187 75
imp 29188 95
all 29189
imp 29190 95
= 325 26616
imp 29192 95
all 29193
imp 29194 95
= 29187 8
imp 29196 95
all 29197
imp 29198 95
imp 29199 338
imp 29195 29200
spec 12354 26616 12355
spec 29201 65 29202
= 57 26616
= 57 0
imp 29205 338
spec 131 57 3121
spec 29206 26616 29207
= 0 26616
refl 26616
law 29210
subst 29209 26616 57 26631 29211
mp 29204 29208 29212
mp 29195 29203 29213
= 29187 169
imp 29215 95
all 29216
imp 29217 95
imp 338 29218
imp 586 29219
= 24194 2258
imp 29221 95
all 29222
imp 29223 95
imp 129 29224
imp 453 29225
all 29226
spec 24209 8 24210
spec 29227 57 29228
spec 29220 0 29229
mp 334 29230 3121
mp 338 29231 3121
mp 29191 29214 29232
intro 29233
intro 29234
gen 29235
gen 29236
mp 346 29186 29237
intro 29238
gen 12709
mp 330 29239 29240
intro 29241
= 57 261
imp 29243 95
all 29244
imp 29245 95
imp 29246 95
imp 259 29247
imp 29248 95
= 57 280
imp 29250 95
all 29251
imp 29252 95
imp 29253 95
imp 278 29254
imp 29255 95
s 8634
+ 29257 0
= 29258 294
imp 29259 95
all 29260
imp 29261 95
+ 299 8634
= 57 29263
imp 29264 95
all 29265
imp 29266 95
imp 29267 95
imp 29262 29268
imp 29269 95
imp 29256 29270
imp 272 29271
all 29272
all 29273
imp 29249 95
imp 29274 29275
imp 29276 95
imp 29277 95
imp 29249 29278
imp 29279 95
imp 29280 95
all 29281
imp 29282 95
spec 321 57 3121
s 26616
= 253 29285
imp 29286 95
all 29287
imp 29288 95
* 0 29285
+ 29290 57
= 57 29291
imp 29292 95
all 29293
imp 29294 95
imp 29295 95
imp 29289 29296
imp 29297 95
* 189 57
s 29299
= 10 29300
imp 29301 95
all 29302
imp 29303 95
* 0 29300
+ 29305 8
= 57 29306
imp 29307 95
all 29308
imp 29309 95
imp 29310 95
imp 29304 29311
imp 29312 95
+ 17966 0
* 292 57
s 29315
= 29314 29316
imp 29317 95
all 29318
imp 29319 95
* 0 29316
+ 29321 8564
= 57 29322
imp 29323 95
all 29324
imp 29325 95
imp 29326 95
imp 29320 29327
imp 29328 95
imp 29313 29329
imp 272 29330
all 29331
all 29332
imp 29298 95
imp 29333 29334
imp 29335 95
imp 29336 95
imp 29298 29337
imp 29338 95
spec 29281 57 3121
+ 252 1
= 29341 29285
spec 29287 1 3121
= 29341 0
+ 57 57
= 0 29285
= 29285 0
= 0 29345
= 29345 0
+ 57 1
s 29350
= 29351 214
add0 57
law 29353
refl 29351
law 29355
subst 29352 29350 57 29354 29356
addS 57 1
law 29358
subst 29349 29351 252 29357 29359
refl 29345
law 29361
subst 29348 29345 252 29360 29362
= 29285 214
refl 29285
law 29365
subst 29364 26616 57 26631 29366
subst 29347 252 29345 29363 29367
subst 29346 29285 29345 29368 29366
+ 29345 1
add0 29345
law 29371
= 29341 2
refl 29341
law 29374
subst 29373 252 29345 29363 29375
subst 29344 29370 29345 29372 29376
subst 29344 29345 29285 29369 29377
mp 29342 29343 29378
intro 29379
mp 29289 3121 29380
* 1 29285
+ 29382 57
= 57 29383
spec 29293 1 3121
= 0 29383
= 29383 0
+ 1 57
spec 6 57 3121
= 29383 17267
= 29382 0
* 1 29345
spec 55 29345 3121
= 29382 54
refl 29382
law 29395
subst 29394 29285 29345 29368 29396
subst 29391 29392 1 29393 29397
refl 29383
law 29399
subst 29390 29382 1 29398 29400
subst 29387 29388 57 29389 29401
subst 29386 29383 57 29402 29400
mp 29384 29385 29403
intro 29404
mp 29295 29381 29405
intro 29406
mp 29298 3121 29407
mp 29333 3121 22701
mp 29298 29409 29407
intro 29410
mp 29336 29408 29411
intro 29412
mp 29339 29340 29413
intro 29414
mp 29283 29284 29415
intro 29416
gen 29417
mp 324 29242 29418
intro 29419
imp 138 95
= 242 241
= 241 9796
imp 29423 4600
imp 4564 29424
= 9796 242
imp 29426 1891
imp 1425 29427
all 29428
spec 247 8 3121
spec 29429 20 29430
spec 29425 0 29431
imp 28879 457
spec 227 20 3121
spec 29433 8 29434
mp 29421 29435 3121
mp 468 29432 29436
* 133 9
= 0 29438
refl 241
law 29440
subst 29439 241 242 3121 29441
mp 29422 29437 29442
subst 970 8 20 29443 6862
mp 40 3121 29444
intro 29445
= 9796 241
imp 29447 11167
imp 153 29448
= 10162 242
imp 29450 9383
imp 11493 29451
all 29452
spec 247 20 3121
spec 29453 8 29454
spec 29449 0 29455
mp 138 29456 3121
mp 243 29457 3121
mp 40 3121 29458
intro 29459
mp 29421 29446 29460
intro 29461
dne 29462
intro 29463
gen 29464
gen 29465
gen 29466
mp 251 29420 29467
intro 29468
= 28188 1
= 148 149
= 0 18136
refl 12033
law 29473
subst 29472 12033 133 12035 29474
subst 29471 1 0 11456 29475
subst 14112 134 20 3121 29476
intro 29477
= 28754 1
= 10509 1
imp 29480 212
spec 239 70 3121
spec 29481 0 29482
+ 8590 8
= 29484 0
= 0 28888
mulS 0 8
law 29487
refl 28188
law 29489
subst 29486 28188 28754 29488 29490
subst 29485 28188 1 3121 29491
mp 29479 29483 29492
mp 212 29478 29493
intro 29494
+ 29438 28188
+ 29438 1
= 29496 29497
+ 0 28888
= 29499 2
= 28888 1
imp 29500 29501
+ 0 28893
= 29503 16
= 28893 8
imp 29504 29505
all 29506
spec 49 28188 3121
spec 29507 1 29508
spec 29502 29438 29509
* 148 189
+ 29511 28888
= 29512 0
* 134 9
* 13897 189
= 29515 0
* 20 9
* 133 189
= 29518 0
+ 29511 1
= 0 29520
add0 29438
law 29522
refl 29497
law 29524
subst 29521 29497 29438 29523 29525
= 0 29511
refl 29438
law 29528
subst 29527 29438 29517 3121 29529
subst 29519 29438 29497 29526 29530
* 0 189
= 29515 29532
refl 29514
law 29534
subst 29533 134 20 3121 29535
subst 29516 29517 29497 29531 29536
+ 8564 133
+ 70 29538
+ 0 29539
= 0 29515
* 13559 18119
+ 8 148
* 29543 19704
= 29544 0
+ 0 70
+ 29546 29538
+ 27281 0
+ 8 10509
= 29548 29549
spec 25 70 24599
spec 29550 29538 29551
* 0 18119
* 133 18119
+ 29553 29554
* 8 19704
* 148 19704
+ 29556 29557
= 29558 0
+ 29546 29554
+ 27281 29557
= 29561 29548
= 29557 0
+ 133 8564
spec 13180 8564 13181
+ 25428 169
+ 9178 167
= 29567 0
+ 133 169
+ 148 167
= 29570 149
refl 29569
law 29572
subst 29571 169 8564 9940 29573
= 29567 18109
spec 59 133 3121
refl 29566
law 29577
subst 29575 25428 133 29576 29578
subst 29568 29569 29564 29574 29579
* 148 325
+ 9178 1521
= 29581 29582
spec 27348 57 27349
spec 29583 8 29584
subst 29563 29566 29564 29580 29585
subst 29563 29564 29538 29565 29586
refl 29560
law 29588
subst 29562 29554 29538 29587 29589
+ 0 29557
= 29558 29591
= 29556 0
+ 58 70
+ 24649 8590
+ 0 8590
= 29595 29596
refl 29594
law 29598
subst 29597 58 0 24709 29599
spec 24716 8 24717
subst 29593 29594 29546 29600 29601
refl 29555
law 29603
subst 29592 29553 29546 29602 29604
subst 29559 29560 29547 29590 29605
* 29543 0
+ 65 1521
= 29607 29608
spec 85 133 24727
spec 29609 18119 29610
subst 29545 29555 29547 29606 29611
subst 29545 29547 29540 29552 29612
* 13559 9
* 29543 189
= 29615 29607
refl 29614
law 29617
subst 29616 9 18119 27052 29618
spec 13180 0 13181
subst 29533 134 13559 29620 29535
subst 29516 29614 29542 29619 29621
subst 29516 29542 29540 29613 29622
subst 29541 29514 29540 29623 29535
+ 29538 29546
+ 2542 148
+ 29626 27281
= 29627 0
+ 70 133
+ 0 29629
+ 8564 29630
+ 8590 148
+ 8 29632
+ 2542 29633
= 29634 0
+ 8564 29629
+ 0 29636
+ 2542 29632
+ 8 29638
= 29639 11
+ 2542 10509
+ 8590 17955
= 29641 29642
spec 27454 70 27455
spec 29643 133 29644
refl 29637
law 29646
subst 29640 29636 29539 29645 29647
spec 27454 0 27455
spec 26499 29629 29649
subst 29635 29637 29540 29648 29650
+ 133 29546
+ 8564 29652
+ 148 27281
+ 2542 29654
= 29655 17955
= 29654 0
+ 133 70
+ 0 29658
+ 148 8590
+ 8 29660
= 29661 11
spec 13180 70 13181
refl 29659
law 29664
subst 29662 29658 29629 29663 29665
spec 19754 70 25048
subst 29657 29659 29630 29666 29667
refl 29653
law 29669
subst 29656 29652 29630 29668 29670
+ 29626 0
+ 2542 149
= 29672 29673
+ 890 8
+ 29675 0
= 29676 27450
all 29677
spec 26 8564 3121
spec 29678 133 29679
spec 29674 29546 29680
subst 29628 29653 29631 29671 29681
subst 29628 29631 29540 29651 29682
+ 29538 28188
+ 29626 28888
= 29685 29672
= 28888 0
= 28888 65
subst 29688 9 18119 27052 29490
subst 29687 29553 29546 29602 29689
refl 29684
law 29691
subst 29686 28188 29546 29690 29692
= 29512 29499
= 29511 0
= 29511 1521
subst 29696 9 18119 27052 29529
subst 29695 29554 29538 29587 29697
refl 29496
law 29699
subst 29694 29438 29538 29698 29700
subst 29513 29684 29625 29693 29701
subst 29513 29625 29540 29683 29702
subst 29513 29540 29514 29624 29703
subst 29513 29514 29497 29537 29704
mp 29498 29510 29705
mp 29470 29495 29706
mp 11167 3121 29707
intro 29708
gen 29709
mp 137 3121 29710
intro 29711
dne 29712
intro 29713
intro 29714
gen 29715
gen 29716
gen 29717
mp 248 29469 29718
intro 29719
+ 8 214
= 29721 1
= 214 1
imp 29722 29723
imp 238 29724
all 29725
= 2 1
imp 29727 1808
ind 238
mp 29728 29729 4501
= 12 1
nz 11
law 29732
s 21
= 29734 0
+ 20 9
= 0 29736
addS 8 0
law 29738
refl 29721
law 29740
subst 29737 29721 12 29739 29741
subst 29735 29721 1 3121 29742
mp 29731 29733 29743
intro 29744
dne 29745
intro 29746
intro 29747
gen 29748
mp 29726 29730 29749
gen 29750
mp 240 29720 29751
intro 29752
spec 20512 0 20513
spec 11684 8 29754
spec 21607 0 21608
mp 129 29756 3121
mp 208 29757 3121
mp 207 29755 29758
mp 225 29759 3121
mp 22682 22683 29760
intro 29761
dne 29762
intro 29763
intro 29764
gen 29765
gen 29766
mp 236 29753 29767
intro 29768
mp 213 28503 3121
spec 1550 0 3121
+ 654 8
= 29772 0
= 0 154
refl 156
law 29775
subst 29774 156 20 3121 29776
subst 1608 20 156 29777 4015
= 29772 149
+ 57 13559
+ 133 214
+ 148 9
= 0 29782
= 29782 0
+ 148 18119
= 29785 0
+ 57 13897
= 29787 325
refl 19750
law 29789
subst 29788 134 13559 29620 29790
+ 148 325
+ 57 149
= 29792 29793
spec 25040 57 25041
spec 29794 0 29795
subst 29786 19750 29780 29791 29796
= 29782 149
refl 29781
law 29799
subst 29798 214 325 17294 29800
subst 29784 19749 29780 29797 29801
subst 29783 29781 29780 29802 29800
+ 18095 0
+ 18097 8
= 29805 0
+ 18097 0
= 29807 29793
spec 26512 133 26513
spec 29808 0 29809
subst 29806 19750 29780 29791 29810
= 29772 16
refl 758
law 29813
subst 29812 392 18095 18148 29814
subst 29773 29804 29780 29811 29815
subst 29773 29780 29781 29803 29816
subst 29779 214 8 14466 29817
subst 29773 156 20 29778 29818
mp 11675 29771 29819
intro 29820
mp 1552 3121 29821
intro 29822
gen 29823
mp 217 29770 29824
intro 29825
dne 29826
mp 11678 3121 29827
intro 29828
= 133 134
subst 29830 1 0 11456 19491
subst 6852 28 8 3121 29831
mp 40 3121 29832
intro 29833
dne 29834
mp 11678 3121 29835
intro 29836
mp 213 29829 29837
intro 29838
dne 29839
mp 11678 3121 29840
intro 29841
gen 29842
mp 128 3121 29843
intro 29844
dne 29845
intro 29846
intro 29847
gen 29848
gen 29849
mp 232 29769 29850
intro 29851
imp 207 95
= 11 189
imp 29854 95
all 29855
imp 29856 95
imp 29853 29857
all 29858
imp 227 29859
all 29860
imp 118 95
imp 29862 2124
all 29863
ind 227
mp 118 3121 11512
intro 29866
dne 29867
intro 29868
gen 29869
mp 29864 29865 29870
spec 196 0 3121
spec 195 20 29872
spec 29433 0 3121
imp 728 12377
spec 196 20 3121
spec 29875 0 29876
mp 142 29877 3121
subst 12349 214 8 14466 29878
mp 11678 3121 29879
intro 29880
mp 381 29874 29881
mp 373 29873 29882
subst 28875 214 8 14466 29883
mp 11587 3121 29884
intro 29885
gen 29886
mp 217 29770 29887
intro 29888
dne 29889
mp 29857 3121 29890
intro 29891
spec 118 9 3121
subst 28813 1 0 11456 29893
mp 29857 3121 29894
intro 29895
mp 213 29892 29896
intro 29897
dne 29898
intro 29899
gen 29900
intro 29901
gen 29902
mp 29861 29871 29903
mp 228 29852 29904
intro 29905
imp 29723 95
= 9 214
imp 29908 95
all 29909
imp 29910 95
imp 29907 29911
imp 219 29912
all 29913
= 1 214
imp 29915 95
all 29916
imp 29917 95
imp 1817 29918
ind 219
dne 16360
intro 29921
mp 29919 29920 29922
= 214 214
spec 29909 0 3121
refl 214
law 29926
mp 29924 29925 29927
intro 29928
intro 29929
intro 29930
gen 29931
mp 29914 29923 29932
mp 220 29906 29933
intro 29934
mp 207 29755 3121
spec 131 0 3121
spec 130 8 29937
subst 970 8 0 3121 6862
mp 958 29938 29939
mp 225 29936 29940
mp 22682 22683 29941
intro 29942
intro 29943
gen 29944
gen 29945
mp 211 29935 29946
intro 29947
nz 0
law 29949
= 29721 4212
+ 0 9
= 29952 2
= 9 1
imp 29953 29954
+ 0 189
= 29956 16
= 189 8
imp 29957 29958
all 29959
spec 49 214 3121
spec 29960 1 29961
spec 29955 8 29962
= 29736 0
= 0 4213
refl 4212
law 29966
subst 29965 4212 8 13101 29967
subst 27023 8 4212 29968 3121
+ 20 18119
= 29970 0
+ 20 325
= 29972 27032
spec 24884 57 24885
spec 29973 0 29974
subst 29971 26022 27020 27030 29975
= 29736 28
subst 29977 214 325 17294 29741
subst 29964 26021 27020 29976 29978
subst 29964 27020 10 27057 29979
subst 29964 10 4212 29969 29980
mp 29951 29963 29981
mp 29723 29950 29982
mp 95 3121 29983
intro 29984
gen 29985
mp 200 3121 29986
intro 29987
dne 29988
intro 29989
gen 29990
mp 203 29948 29991
intro 29992
spec 12412 0 3121
+ 392 8
= 29995 214
= 0 156
refl 28
law 29998
subst 29997 28 8 3121 29999
subst 970 8 28 30000 6862
= 29995 0
+ 57 45
s 28
s 156
= 0 30005
= 30005 0
+ 45 57
+ 6123 57
= 30009 0
+ 0 19704
spec 26023 20 26025
+ 0 19723
+ 8 18130
= 30014 11
refl 30013
law 30016
subst 30015 19723 19704 19724 30017
+ 6123 0
= 30019 24882
spec 25 20 24599
spec 30020 57 30021
subst 30010 30013 30011 30018 30022
subst 30010 30011 30003 30012 30023
s 45
= 0 30009
+ 45 1
s 30027
+ 6123 1
s 30029
= 30030 214
add0 45
law 30032
refl 30028
law 30034
subst 30031 30027 45 30033 30035
addS 45 1
law 30037
subst 30010 30028 30025 30036 30038
refl 30008
law 30040
subst 30026 30008 30025 30039 30041
= 30005 214
refl 30004
law 30044
subst 30043 28 45 13562 30045
subst 30007 30025 30008 30042 30046
subst 30007 30008 30003 30024 30047
subst 30006 30004 30003 30048 30045
+ 18095 8
= 30050 0
+ 57 156
= 30052 325
refl 27032
law 30054
subst 30053 28 45 13562 30055
= 29804 19750
spec 26512 20 26513
spec 30057 0 30058
subst 30051 27032 30003 30056 30059
= 29995 16
refl 190
law 30062
subst 30061 189 19704 19738 30063
subst 30002 27031 30003 30060 30064
subst 30002 30003 30004 30049 30065
subst 29996 28 8 30001 30066
mp 191 29994 30067
intro 30068
mp 12414 3121 30069
intro 30070
gen 30071
mp 128 3121 30072
intro 30073
dne 30074
intro 30075
gen 30076
gen 30077
mp 197 29993 30078
intro 30079
spec 151 0 3121
+ 134 8
= 30082 21
= 14013 134
= 13897 133
imp 30084 30085
= 22155 11
= 22154 8
imp 30087 30088
all 30089
spec 43 134 3121
spec 30090 20 30091
spec 30086 8 30092
+ 13897 20
= 30094 0
+ 0 6123
+ 154 8
= 0 30097
= 30097 0
+ 5583 8
= 30100 0
+ 8 13559
spec 35 133 24900
+ 20 13897
= 30104 28
refl 24882
law 30106
subst 30105 134 13559 29620 30107
+ 5583 0
+ 20 149
= 30109 30110
spec 24557 133 24558
spec 30111 0 30112
subst 30101 24882 30102 30108 30113
subst 30101 30102 30096 30103 30114
= 30097 16
refl 180
law 30117
subst 30116 156 6123 13841 30118
subst 30099 30019 30096 30115 30119
subst 30098 180 30096 30120 30118
+ 13559 8
+ 29543 20
= 30123 0
+ 0 156
+ 8 154
= 30126 11
refl 30125
law 30128
subst 30127 156 6123 13841 30129
+ 29543 0
= 30131 19753
spec 25 133 24599
spec 30132 8 30133
subst 30124 30125 30096 30130 30134
= 30094 45
refl 30082
law 30137
subst 30136 134 13559 29620 30138
subst 30095 30122 30096 30135 30139
subst 30095 30096 180 30121 30140
subst 30095 180 21 3121 30141
mp 30083 30093 30142
mp 135 30081 30143
intro 30144
mp 153 3121 30145
intro 30146
gen 30147
mp 183 3121 30148
intro 30149
dne 30150
intro 30151
gen 30152
gen 30153
gen 30154
mp 188 30080 30155
intro 30156
= 10942 167
imp 30158 95
all 30159
imp 30160 95
= 18049 1236
imp 30162 95
all 30163
imp 30164 95
+ 8564 1521
+ 1236 30166
= 30167 167
spec 30163 30166 3121
+ 2542 70
+ 9903 30170
= 30171 1156
= 0 7750
refl 568
law 30174
subst 30173 568 148 3121 30175
subst 1668 148 568 30176 12532
* 7750 8
+ 2542 30178
+ 9903 30179
* 7750 0
= 30180 30181
= 0 13897
refl 134
law 30184
subst 30183 134 20 3121 30185
subst 1608 20 134 30186 4015
= 30180 0
+ 8564 890
+ 6686 30189
+ 70 30190
* 568 134
* 7750 13897
= 0 30193
= 30193 0
+ 8 288
* 30196 13559
+ 20 605
* 30198 29543
= 30199 0
+ 70 8564
+ 6686 890
+ 30201 30202
+ 8590 2542
+ 1086 10598
+ 30204 30205
= 30206 0
+ 8564 30202
+ 70 30208
+ 2542 30205
+ 8590 30210
= 30211 10509
+ 2542 24528
+ 1086 17955
= 30213 30214
spec 27454 6686 27455
spec 30215 890 30216
refl 30209
law 30218
subst 30212 30208 30190 30217 30219
+ 30204 0
= 30221 29642
spec 25375 8564 25376
spec 30222 30202 30223
subst 30207 30209 30191 30220 30224
* 8 13559
* 288 13559
+ 30226 30227
* 20 29543
* 605 29543
+ 30229 30230
= 30231 0
+ 30201 30227
+ 30204 30230
= 30234 30221
= 30230 0
+ 1379 1236
+ 9563 9903
= 30238 0
+ 6686 1236
+ 1086 9903
= 30241 24528
refl 30240
law 30243
subst 30242 1236 890 9909 30244
+ 0 9903
= 30238 30246
refl 30237
law 30248
subst 30247 1379 6686 10141 30249
subst 30239 30240 30202 30245 30250
* 605 11
+ 9563 1721
= 30252 30253
spec 14287 0 14288
spec 30254 133 30255
subst 30236 30237 30202 30251 30256
refl 30233
law 30258
subst 30235 30227 30202 30257 30259
+ 0 30230
= 30231 30261
= 30229 0
+ 65 8564
+ 75 2542
= 30265 17956
refl 30264
law 30267
subst 30266 65 70 8603 30268
spec 24665 0 24666
spec 78 133 30270
subst 30263 30264 30201 30269 30271
refl 30228
law 30273
subst 30262 30226 30201 30272 30274
subst 30232 30233 30203 30260 30275
* 30198 0
+ 76 1721
= 30277 30278
* 156 0
+ 347 65
= 30280 30281
all 30282
spec 86 8 3121
spec 30283 288 30284
spec 30279 13559 30285
subst 30200 30228 30203 30276 30286
subst 30200 30203 30191 30225 30287
* 30196 134
* 30198 13897
= 30290 30277
refl 30289
law 30292
subst 30291 134 13559 29620 30293
* 0 13897
= 30193 30295
spec 6602 8 6603
refl 30192
law 30298
subst 30296 568 30196 30297 30299
subst 30195 30289 30197 30294 30300
subst 30195 30197 30191 30288 30301
subst 30194 30192 30191 30302 30299
+ 6686 8564
+ 70 30304
+ 890 30305
+ 1086 2542
+ 8590 30307
+ 10598 30308
= 30309 0
+ 890 30304
+ 70 30311
+ 10598 30307
+ 8590 30313
= 30314 10509
= 30313 0
+ 890 8564
+ 6686 30317
+ 10598 2542
+ 1086 30319
= 30320 24528
+ 10598 0
+ 0 10598
= 30322 30323
spec 18 890 3121
spec 30324 8564 30325
refl 30318
law 30327
subst 30321 30317 30189 30326 30328
+ 10598 24528
+ 1086 30322
= 30330 30331
+ 10191 11
+ 10191 0
+ 8 30334
= 30333 30335
all 30336
spec 37 890 3121
spec 30337 6686 30338
spec 30332 8564 30339
subst 30316 30318 30190 30329 30340
refl 30312
law 30342
subst 30315 30311 30190 30341 30343
+ 10598 10509
+ 8590 30322
= 30345 30346
spec 30337 70 30338
spec 30347 30304 30348
subst 30310 30312 30191 30344 30349
* 568 0
+ 8564 30351
+ 890 30352
+ 10598 30179
= 30354 30322
= 30179 0
+ 70 6686
+ 8564 30357
+ 8590 1086
+ 2542 30359
= 30360 0
+ 8564 6686
+ 70 30362
+ 2542 1086
+ 8590 30364
= 30365 10509
spec 17957 6686 17958
refl 30363
law 30368
subst 30366 30362 30304 30367 30369
spec 29643 6686 29644
subst 30361 30363 30305 30370 30371
= 30179 17955
= 30178 0
* 30196 0
* 30198 8
= 30376 0
+ 65 1379
+ 75 9563
= 30379 0
+ 70 1379
+ 8590 9563
= 30382 10509
refl 30381
law 30384
subst 30383 1379 6686 10141 30385
= 30379 14256
refl 30378
law 30388
subst 30387 65 70 8603 30389
subst 30380 30381 30357 30386 30390
spec 30279 0 30285
subst 30377 30378 30357 30391 30392
= 30178 70
refl 30351
law 30395
subst 30394 568 30196 30297 30396
subst 30374 30375 30357 30393 30397
refl 30352
law 30399
subst 30373 30351 30357 30398 30400
subst 30356 30358 30305 30372 30401
refl 30353
law 30403
subst 30355 30352 30305 30402 30404
+ 0 30179
= 30180 30406
+ 1236 30352
refl 30408
law 30409
subst 30407 1236 890 9909 30410
subst 30188 30353 30306 30405 30411
subst 30188 30306 30191 30350 30412
subst 30188 30191 30192 30303 30413
subst 30182 134 20 30187 30414
subst 30172 568 148 30177 30415
mp 30168 30169 30416
intro 30417
mp 30165 3121 30418
intro 30419
gen 30420
mp 137 3121 30421
intro 30422
dne 30423
mp 30161 3121 30424
intro 30425
gen 30426
mp 152 3121 30427
intro 30428
dne 30429
intro 30430
intro 30431
gen 30432
gen 30433
gen 30434
gen 30435
mp 179 30157 30436
intro 30437
+ 4689 0
= 30439 154
imp 30440 95
all 30441
imp 30442 95
+ 1239 0
= 30444 4689
imp 30445 95
all 30446
imp 30447 95
+ 4689 11
= 30449 154
spec 30446 11 3121
+ 1239 21
= 30452 13559
+ 7750 0
= 30452 30454
= 30452 0
+ 8 19745
+ 0 30457
+ 568 134
+ 7750 13897
= 0 30460
= 30460 0
+ 30196 13559
+ 30198 29543
= 30464 0
+ 0 19745
+ 8 30466
spec 35 19745 24900
+ 288 13559
+ 8 30469
+ 605 29543
+ 20 30471
= 30472 28
= 30471 0
+ 0 4689
+ 8 1239
= 30476 11
spec 6602 133 6603
refl 30475
law 30479
subst 30477 4689 19745 30478 30480
+ 612 11
+ 8 2708
= 30482 30483
all 30484
spec 37 288 3121
spec 30485 0 30486
spec 13520 133 30487
subst 30474 30475 30466 30481 30488
refl 30470
law 30490
subst 30473 30469 30466 30489 30491
+ 30198 0
+ 20 1675
= 30493 30494
spec 24557 288 24558
spec 30495 13559 30496
subst 30465 30470 30467 30492 30497
subst 30465 30467 30458 30468 30498
+ 30196 134
+ 30198 13897
= 30501 30493
refl 30500
law 30503
subst 30502 134 13559 29620 30504
+ 0 13897
= 30460 30506
refl 30459
law 30508
subst 30507 568 30196 30297 30509
subst 30462 30500 30463 30505 30510
subst 30462 30463 30458 30499 30511
subst 30461 30459 30458 30512 30509
+ 19745 16
+ 148 605
+ 30515 4020
= 30516 0
+ 0 30196
+ 133 30518
+ 8 30198
+ 148 30520
= 30521 0
+ 133 30196
+ 0 30523
+ 148 30198
+ 8 30525
= 30526 11
+ 148 28
= 30528 30110
spec 25040 8 25041
spec 30529 288 30530
refl 30524
law 30532
subst 30527 30523 30457 30531 30533
spec 19754 30196 25048
subst 30522 30524 30458 30534 30535
+ 288 16
+ 133 30537
+ 605 4020
+ 148 30539
= 30540 149
= 30539 0
+ 0 568
+ 8 7750
= 30544 11
refl 30543
law 30546
subst 30545 568 30196 30297 30547
spec 13520 8 30487
subst 30542 30543 30518 30548 30549
refl 30538
law 30551
subst 30541 30537 30518 30550 30552
+ 30515 0
+ 148 1675
= 30554 30555
= 14023 25037
all 30557
spec 26 133 3121
spec 30558 288 30559
spec 30556 16 30560
subst 30517 30538 30519 30553 30561
subst 30517 30519 30458 30536 30562
+ 19745 11
+ 30515 21
= 30565 30554
refl 30564
law 30567
subst 30566 11 16 4089 30568
+ 0 21
= 30452 30570
refl 30449
law 30572
subst 30571 4689 19745 30478 30573
subst 30456 30564 30514 30569 30574
subst 30456 30514 30458 30563 30575
subst 30456 30458 30459 30513 30576
subst 30455 134 20 30187 30577
subst 30453 568 148 30177 30578
mp 30450 30451 30579
intro 30580
mp 30448 3121 30581
intro 30582
gen 30583
mp 137 3121 30584
intro 30585
dne 30586
mp 30443 3121 30587
intro 30588
gen 30589
mp 152 3121 30590
intro 30591
dne 30592
intro 30593
intro 30594
gen 30595
gen 30596
gen 30597
gen 30598
mp 166 30438 30599
intro 30600
= 19752 20
spec 12395 11 3121
+ 288 21
= 30604 0
= 30604 16
= 0 22154
subst 30607 13897 133 3121 22272
subst 1941 133 13897 30608 11097
+ 0 29543
+ 22154 8
= 0 30611
= 30611 0
+ 22447 8
= 30614 0
+ 8 4692
spec 35 148 24900
+ 20 568
= 30618 28
spec 13289 0 13290
refl 19753
law 30621
subst 30619 149 4692 30620 30622
+ 22447 0
+ 20 1440
= 30624 30625
spec 24557 148 24558
spec 30626 0 30627
subst 30615 19753 30616 30623 30628
subst 30615 30616 30610 30617 30629
= 30611 16
spec 13289 8 13290
refl 14013
law 30633
subst 30631 13897 29543 30632 30634
subst 30613 30131 30610 30630 30635
subst 30612 14013 30610 30636 30634
+ 148 16
+ 288 4020
= 30639 0
+ 8 22154
= 30641 11
refl 30506
law 30643
subst 30642 13897 29543 30632 30644
spec 13521 0 13522
spec 25039 8 30646
subst 30640 30506 30610 30645 30647
= 30604 1440
refl 19752
law 30650
subst 30649 11 16 4089 30651
subst 30605 30638 30610 30648 30652
subst 30605 30610 14013 30637 30653
subst 30606 13897 133 30609 30654
subst 30605 134 20 30187 30655
mp 30602 30603 30656
intro 30657
mp 12397 3121 30658
intro 30659
gen 30660
mp 137 3121 30661
intro 30662
dne 30663
mp 1425 3121 30664
intro 30665
gen 30666
mp 137 3121 30667
intro 30668
dne 30669
intro 30670
intro 30671
gen 30672
gen 30673
gen 30674
mp 147 30601 30675
intro 30676
= 4212 0
spec 127 1 3121
subst 4214 8 0 3121 13101
mp 30678 30679 30680
intro 30681
intro 30682
gen 30683
gen 30684
mp 132 30677 30685
intro 30686
= 17267 214
spec 121 57 3121
= 0 9
subst 30690 214 325 17294 29927
subst 17272 325 214 30691 17269
mp 30688 30689 30692
intro 30693
gen 30694
mp 124 30687 30695
intro 30696
spec 116 0 3121
mp 6 30698 12213
intro 30699
gen 30700
mp 119 30697 30701
intro 30702
spec 111 1 3121
mp 3 30704 17277
intro 30705
gen 30706
mp 114 30703 30707
intro 30708
spec 106 1 3121
mul0 0
law 30711
mp 52 30710 30712
intro 30713
gen 30714
mp 109 30709 30715
intro 30716
spec 101 0 3121
mp 62 30718 17209
intro 30719
gen 30720
mp 104 30717 30721
intro 30722
spec 96 57 3121
mp 59 30724 24709
intro 30725
gen 30726
mp 99 30723 30727
intro 30728
* 75 214
* 20 242
= 30730 30731
imp 90 30732
all 30733
* 65 1
* 8 51
= 30735 30736
ind 90
* 75 1
= 30739 0
= 4429 76
subst 6794 51 1 30712 6792
refl 4503
law 30743
subst 30741 1 51 30742 30744
= 0 4429
subst 30746 4503 1 4518 30744
subst 6636 4503 30736 30745 30747
mul0 65
law 30749
subst 30740 1 30736 30748 30750
mp 30737 30738 30751
* 442 9
= 30753 0
+ 88 75
* 442 8
+ 30756 442
= 30757 0
+ 89 75
+ 27669 442
= 30760 0
+ 65 8
* 20 30762
+ 75 20
* 133 30764
= 30765 347
= 0 29517
mulS 8 0
law 30768
refl 242
law 30770
subst 30767 242 30762 30769 30771
refl 30763
law 30773
subst 30766 30762 242 30772 30774
= 0 30765
* 133 2137
+ 27669 347
= 30777 30778
spec 25440 65 25441
spec 30779 8 30780
subst 30776 30763 30759 30781 30774
subst 30761 30763 30731 30775 30782
= 30757 26836
refl 30755
law 30785
subst 30784 88 89 3121 30786
subst 30758 30759 30731 30783 30787
mulS 75 0
law 30789
subst 30754 30755 30731 30788 30790
intro 30791
gen 30792
mp 30734 30752 30793
gen 30794
gen 30795
mp 93 30729 30796
intro 30797
* 2806 8
= 30799 0
* 0 21
* 8 2806
= 30802 0
+ 1474 70
+ 8564 8590
= 30805 0
+ 76 70
+ 169 8590
= 30808 2482
spec 72 0 3121
spec 71 8 30810
refl 30807
law 30812
subst 30809 70 65 30811 30813
= 30805 29596
spec 71 20 30810
refl 30804
law 30817
subst 30815 1474 76 30816 30818
subst 30806 30807 83 30814 30819
* 8 134
+ 8564 65
= 30821 30822
spec 79 20 24701
spec 30823 8 30824
subst 30803 30804 83 30820 30825
* 2806 0
* 0 2806
= 30827 30828
spec 72 21 3121
spec 30829 0 30830
subst 30800 30801 83 30826 30831
gen 30832
gen 30833
gen 30834
mp 87 30798 30835
intro 30836
* 20 29721
+ 75 241
= 30838 30839
imp 78 30840
all 30841
* 8 2
+ 65 4503
= 30843 30844
ind 78
* 20 4212
= 30847 0
= 75 0
+ 65 1
+ 75 1
= 30851 2137
refl 30850
law 30853
subst 30852 1 4503 30747 30854
= 0 30851
add0 65
law 30857
subst 30856 30850 65 30858 30854
subst 30849 30850 30844 30855 30859
= 30847 76
refl 30843
law 30862
subst 30861 2 0 17277 30863
subst 30848 65 30844 30860 30864
mp 30845 30846 30865
* 133 29736
= 30867 0
* 20 12
* 133 29734
= 30870 0
+ 74 20
* 133 21
+ 30873 133
= 30874 0
+ 77 20
+ 442 169
+ 30877 133
= 30878 0
+ 76 20
+ 75 30880
+ 169 133
+ 442 30882
= 30883 2321
mulS 20 0
law 30885
subst 29439 241 30880 30886 29441
refl 30881
law 30888
subst 30884 30880 241 30887 30889
+ 30877 0
+ 442 2482
= 30891 30892
+ 11169 0
+ 2352 11
= 30894 30895
all 30896
spec 26 75 3121
spec 30897 76 30898
spec 30893 20 30899
subst 30879 30881 30839 30890 30900
= 30874 13559
refl 30872
law 30903
subst 30902 74 77 3121 30904
subst 30875 30876 30839 30901 30905
mulS 20 11
law 30907
subst 30871 30872 30839 30906 30908
= 30867 347
refl 30838
law 30911
subst 30910 29721 12 29739 30912
subst 30868 30869 30839 30909 30913
intro 30914
gen 30915
mp 30842 30866 30916
gen 30917
gen 30918
mp 81 30837 30919
intro 30920
= 242 28521
imp 71 30922
all 30923
= 51 54
ind 71
= 4503 0
subst 30927 1 54 11105 30712
mp 30925 30926 30928
= 29517 0
= 30764 0
+ 70 8
* 9 20
= 0 30933
spec 68 0 3121
spec 67 8 30935
refl 28521
law 30937
subst 30934 28521 30932 30936 30938
= 30764 45
refl 30762
law 30941
subst 30940 65 70 3121 30942
subst 30931 30932 28521 30939 30943
subst 30930 30762 28521 30944 30769
intro 30945
gen 30946
mp 30924 30929 30947
gen 30948
mp 73 30921 30949
intro 30950
* 9 214
+ 242 214
= 30952 30953
imp 67 30954
all 30955
+ 51 1
= 28639 30957
ind 67
= 28643 0
= 0 4504
add0 51
law 30962
refl 30957
law 30964
subst 30961 30957 51 30963 30965
subst 6636 51 30957 30966 30742
subst 30960 1 30957 30967 28647
mp 30958 30959 30968
* 189 9
= 30970 0
+ 12427 189
= 30972 0
+ 66 9
+ 75 8
+ 30975 189
= 30976 0
+ 66 8
s 30978
+ 30975 20
s 30980
= 30981 0
+ 30762 0
s 30983
+ 30764 8
s 30985
= 30986 0
+ 30762 214
+ 30764 9
= 30989 29952
refl 30988
law 30991
subst 30990 30762 242 30772 30992
= 0 30989
addS 30762 0
law 30995
subst 30994 30988 30984 30996 30992
subst 30987 30988 30953 30993 30997
= 30981 214
+ 30975 0
+ 2137 8
= 31000 31001
+ 538 0
+ 2321 8
= 31003 31004
all 31005
spec 32 65 3121
spec 31006 0 31007
spec 31002 8 31008
refl 30979
law 31010
subst 30999 30978 30983 31009 31011
subst 30982 30984 30953 30998 31012
addS 66 8
law 31014
subst 30977 30979 30953 31013 31015
= 30972 29956
subst 31017 64 66 3121 28767
subst 30973 30974 30953 31016 31018
mulS 9 0
law 31020
subst 30971 28765 30953 31019 31021
intro 31022
gen 31023
mp 30956 30969 31024
gen 31025
mp 69 30951 31026
intro 31027
* 57 214
= 31029 214
imp 62 31030
all 31031
* 57 1
= 31033 1
ind 62
mul0 57
law 31036
mp 31034 31035 31037
* 57 9
= 31039 0
+ 61 57
+ 254 57
= 31042 0
+ 61 1
s 31044
+ 254 1
s 31046
= 31047 0
subst 17287 61 0 3121 17289
= 31047 214
add0 61
law 31051
refl 31045
law 31053
subst 31050 31044 61 31052 31054
subst 31048 17257 214 31049 31055
addS 61 1
law 31057
subst 31043 31045 214 31056 31058
mulS 57 0
law 31060
subst 31040 31041 214 31059 31061
intro 31062
gen 31063
mp 31032 31038 31064
mp 63 31028 31065
intro 31066
= 24649 0
+ 51 0
+ 4503 8
= 31070 0
= 31070 16
refl 31069
law 31073
subst 31072 51 1 30712 31074
subst 31071 5 0 12213 31075
mulS 0 1
law 31077
subst 31068 31069 0 31076 31078
gen 31079
mp 60 31067 31080
intro 31081
* 1 214
= 31083 1
imp 55 31084
all 31085
* 1 1
= 31087 1
ind 55
mul0 1
law 31090
mp 31088 31089 31091
* 1 9
= 31093 0
+ 54 1
+ 2569 1
= 31096 0
add0 54
law 31098
subst 31097 54 1 3121 31099
mulS 1 0
law 31101
subst 31094 31095 1 31100 31102
intro 31103
gen 31104
mp 31086 31092 31105
mp 56 31082 31106
intro 31107
gen 30712
mp 53 31108 31109
intro 31110
= 134 28
imp 31112 11167
= 149 11
imp 31114 9383
all 31115
spec 43 20 3121
spec 31116 8 31117
spec 31113 0 31118
= 156 0
= 6123 0
spec 17 8 17268
subst 31121 16 11 31122 3121
subst 31120 45 11 31123 13562
mp 39 31119 31124
intro 31125
gen 31126
gen 31127
gen 31128
mp 50 31111 31129
intro 31130
+ 20 214
= 31132 29721
imp 31133 40
imp 41 31134
all 31135
= 4212 2
imp 31137 125
ind 41
subst 4214 2 0 17277 3121
subst 2367 4212 0 31140 29968
intro 31141
mp 31138 31139 31142
= 30004 12
inj 28 11
law 31145
+ 133 9
= 31147 0
subst 31148 29721 12 29739 3121
= 0 31147
addS 20 0
law 31151
refl 31132
law 31153
subst 31150 31132 30004 31152 31154
subst 30007 31132 12 31149 31155
mp 31144 31146 31156
mp 39 3121 31157
intro 31158
intro 31159
gen 31160
mp 31136 31143 31161
gen 31162
gen 31163
mp 44 31131 31164
intro 31165
+ 133 21
= 31167 0
+ 2806 8
= 31169 0
= 4049 25292
spec 24557 20 24558
spec 31171 0 31172
= 31169 16
spec 13560 8 13561
refl 22
law 31176
subst 31174 21 4020 31175 31177
subst 31170 4021 34 31173 31178
= 0 31169
= 4054 25291
spec 19771 8 19772
spec 31181 0 31182
subst 31180 22 23 31183 31177
subst 31168 22 34 31179 31184
gen 31185
gen 31186
gen 31187
mp 38 31166 31188
intro 31189
+ 20 16
+ 156 20
= 0 31192
spec 19771 0 19772
spec 24556 8 31194
refl 29
law 31196
subst 31193 29 31191 31195 31197
= 31167 134
refl 23
law 31200
subst 31199 11 16 4089 31201
subst 31168 31191 29 31198 31202
subst 31170 23 29 31203 31183
gen 31204
gen 31205
gen 31206
mp 33 31190 31207
intro 31208
+ 21 214
+ 20 29721
= 31210 31211
imp 24 31212
all 31213
+ 11 1
+ 8 2
= 31215 31216
ind 24
+ 21 1
= 31219 0
= 0 4212
refl 2
law 31222
subst 31221 2 0 17277 31223
subst 4222 0 2 31224 4091
add0 11
law 31226
subst 31220 11 31216 31225 31227
mp 31217 31218 31228
+ 2806 9
= 31230 0
s 22
s 31169
= 31233 0
s 23
s 31167
= 31236 0
+ 20 12
+ 133 29734
= 31239 134
refl 31238
law 31241
subst 31240 12 29721 29742 31242
= 0 31239
addS 20 11
law 31245
subst 31244 31238 31235 31246 31242
subst 31237 31238 31211 31243 31247
= 31233 214
refl 31232
law 31250
subst 31249 22 23 3121 31251
subst 31234 31235 31211 31248 31252
addS 21 0
law 31254
subst 31231 31232 31211 31253 31255
intro 31256
gen 31257
mp 31214 31229 31258
gen 31259
gen 31260
mp 27 31209 31261
intro 31262
= 29721 27015
imp 17 31264
all 31265
= 2 5
ind 17
= 0 4027
refl 5
law 31270
subst 31269 5 0 12213 31271
subst 30678 0 5 31272 17277
mp 31267 31268 31273
s 16
= 0 27018
spec 14 0 3121
spec 13 8 31277
subst 31276 27015 31275 31278 27063
= 29734 214
refl 12
law 31281
subst 31280 11 16 3121 31282
subst 29735 31275 27015 31279 31283
subst 29964 12 27015 31284 29739
intro 31285
gen 31286
mp 31266 31274 31287
gen 31288
mp 19 31263 31289
intro 31290
+ 9 214
s 29721
= 31292 31293
imp 13 31294
all 31295
+ 214 1
= 31297 17273
ind 13
+ 9 1
= 31300 0
subst 29908 0 2 31224 29927
add0 214
law 31303
subst 31301 214 17273 31302 31304
mp 31298 31299 31305
+ 189 9
= 31307 0
s 10
s 27021
= 31310 0
s 12
s 29734
= 31313 214
refl 31312
law 31315
subst 31314 12 29721 29742 31316
= 31310 214
refl 31309
law 31319
subst 31318 10 12 3121 31320
subst 31311 31312 31293 31317 31321
addS 9 0
law 31323
subst 31308 31309 31293 31322 31324
intro 31325
gen 31326
mp 31296 31306 31327
gen 31328
mp 15 31291 31329
intro 31330
+ 1 214
= 31332 214
imp 6 31333
all 31334
= 4513 1
ind 6
mp 31336 31337 4515
+ 1 9
= 31339 0
s 5
s 4027
= 31342 214
refl 31341
law 31344
subst 31343 5 0 3121 31345
addS 1 0
law 31347
subst 31340 31341 214 31346 31348
intro 31349
gen 31350
mp 31335 31338 31351
mp 7 31331 31352
intro 31353
gen 17277
mp 4 31354 31355"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((((∀ n7 : Nat, (((n2 * n7) = n0) → False)) → False) → (((((∀ n7 : Nat, (((n2 * n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n1) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n2) → False)) → False)))) → False)) → False) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3)))) → False)) → False) → ((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n3 + n8) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n0 = 0) → (n4 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n3)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n4) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n0) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n3) → False)) → False) → (((n0 = 0) → False) → (((∀ n8 : Nat, (((n3 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3)))) → False)) → False) → False) → (n4 = 0)) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3)))) → False)) → False) → ((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n3 + n8) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n1 = 0) → (n5 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n3)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n1) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n3) → False)) → False) → (((n1 = 0) → False) → (((∀ n8 : Nat, (((n3 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3)))) → False)) → False) → False) → (n5 = 0)) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3)))) → False)) → False) → ((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n3 + n8) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n2 = 0) → (n6 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n3)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n2) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n3) → False)) → False) → (((n2 = 0) → False) → (((∀ n8 : Nat, (((n3 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3)))) → False)) → False) → False) → (n6 = 0)) → False)) → False) → (((((∀ n7 : Nat, (((n4 + n7) = n5) → False)) → False) → (n6 = n4)) → ((((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False) → (n6 = n5)) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((((∀ n7 : Nat, (((n0 * n7) = n2) → False)) → False) → (((((∀ n7 : Nat, (((n1 * n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → (((∀ n8 : Nat, (((n1 * n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((n2 * n8) = n7) → False)) → False)))) → False)) → False) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3)))) → False)) → False) → ((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n3 + n8) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n0 = 0) → (n4 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n3)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n4) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n0) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n3) → False)) → False) → (((n0 = 0) → False) → (((∀ n8 : Nat, (((n3 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3)))) → False)) → False) → False) → (n4 = 0)) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3)))) → False)) → False) → ((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n3 + n8) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n1 = 0) → (n5 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n3)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n1) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n3) → False)) → False) → (((n1 = 0) → False) → (((∀ n8 : Nat, (((n3 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3)))) → False)) → False) → False) → (n5 = 0)) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3)))) → False)) → False) → ((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n3 + n8) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n2 = 0) → (n6 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n3)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n2) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n3) → False)) → False) → (((n2 = 0) → False) → (((∀ n8 : Nat, (((n3 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3)))) → False)) → False) → False) → (n6 = 0)) → False)) → False) → (((((∀ n7 : Nat, (((n4 + n7) = n5) → False)) → False) → (n6 = n5)) → ((((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False) → (n6 = n4)) → False)) → False)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((n1 * n7) = n0) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n1) → False)) → False) → ((((n1 * n2) + n7) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3)))) → False)) → False) → ((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n3 + n8) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n0 = 0) → (n4 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n3)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n4) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n0) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n3) → False)) → False) → (((n0 = 0) → False) → (((∀ n8 : Nat, (((n3 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3)))) → False)) → False) → False) → (n4 = 0)) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3)))) → False)) → False) → ((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n3 + n8) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n1 = 0) → (n5 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n3)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n1) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n3) → False)) → False) → (((n1 = 0) → False) → (((∀ n8 : Nat, (((n3 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3)))) → False)) → False) → False) → (n5 = 0)) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3)))) → False)) → False) → ((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n3 + n8) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n2 = 0) → (n6 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n3)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n2) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n3) → False)) → False) → (((n2 = 0) → False) → (((∀ n8 : Nat, (((n3 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3)))) → False)) → False) → False) → (n6 = 0)) → False)) → False) → (((((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False) → ((n5 + n6) = n4)) → ((((∀ n7 : Nat, (((n4 + n7) = n5) → False)) → False) → (n6 = 0)) → False)) → False))))))))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((∃ n7 : Nat, ((n2 * n7) = n0)) ∧ ((∃ n7 : Nat, ((n2 * n7) = n1)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n1)) → (∃ n8 : Nat, ((n7 * n8) = n2))))))) → (((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n3)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n3)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3))))) → (∃ n7 : Nat, (((∃ n8 : Nat, ((n3 + n8) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n0 = 0) → (n4 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n4)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n3)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n3))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n4) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n8)))))))) ∧ ((n8 * n7) = n0))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n3)) → (((n0 = 0) → False) → ((∃ n8 : Nat, ((n3 * n8) = n7)) → False)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n3)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n3)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3))))) → False) → (n4 = 0))) → (((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n3)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n3)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3))))) → (∃ n7 : Nat, (((∃ n8 : Nat, ((n3 + n8) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n1 = 0) → (n5 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n3)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n3))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ ((n8 * n7) = n1))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n3)) → (((n1 = 0) → False) → ((∃ n8 : Nat, ((n3 * n8) = n7)) → False)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n3)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n3)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3))))) → False) → (n5 = 0))) → (((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n3)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n3)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3))))) → (∃ n7 : Nat, (((∃ n8 : Nat, ((n3 + n8) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n2 = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n3)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n3))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))))))) ∧ ((n8 * n7) = n2))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n3)) → (((n2 = 0) → False) → ((∃ n8 : Nat, ((n3 * n8) = n7)) → False)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n3)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n3)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3))))) → False) → (n6 = 0))) → (((∃ n7 : Nat, ((n4 + n7) = n5)) → (n6 = n4)) ∧ ((∃ n7 : Nat, ((n5 + n7) = n4)) → (n6 = n5)))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((∃ n7 : Nat, ((n0 * n7) = n2)) ∧ ((∃ n7 : Nat, ((n1 * n7) = n2)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n0 * n8) = n7)) → ((∃ n8 : Nat, ((n1 * n8) = n7)) → (∃ n8 : Nat, ((n2 * n8) = n7))))))) → (((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n3)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n3)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3))))) → (∃ n7 : Nat, (((∃ n8 : Nat, ((n3 + n8) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n0 = 0) → (n4 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n4)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n3)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n3))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n4) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n8)))))))) ∧ ((n8 * n7) = n0))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n3)) → (((n0 = 0) → False) → ((∃ n8 : Nat, ((n3 * n8) = n7)) → False)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n3)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n3)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3))))) → False) → (n4 = 0))) → (((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n3)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n3)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3))))) → (∃ n7 : Nat, (((∃ n8 : Nat, ((n3 + n8) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n1 = 0) → (n5 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n3)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n3))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ ((n8 * n7) = n1))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n3)) → (((n1 = 0) → False) → ((∃ n8 : Nat, ((n3 * n8) = n7)) → False)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n3)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n3)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3))))) → False) → (n5 = 0))) → (((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n3)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n3)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3))))) → (∃ n7 : Nat, (((∃ n8 : Nat, ((n3 + n8) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n2 = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n3)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n3))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))))))) ∧ ((n8 * n7) = n2))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n3)) → (((n2 = 0) → False) → ((∃ n8 : Nat, ((n3 * n8) = n7)) → False)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n3)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n3)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3))))) → False) → (n6 = 0))) → (((∃ n7 : Nat, ((n4 + n7) = n5)) → (n6 = n5)) ∧ ((∃ n7 : Nat, ((n5 + n7) = n4)) → (n6 = n4)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, ((n1 * n7) = n0)) → ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n1)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n1)) ∧ (((n1 * n2) + n7) = n0))))) → (((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n3)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n3)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3))))) → (∃ n7 : Nat, (((∃ n8 : Nat, ((n3 + n8) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n0 = 0) → (n4 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n4)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n3)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n3))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n4) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n8)))))))) ∧ ((n8 * n7) = n0))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n3)) → (((n0 = 0) → False) → ((∃ n8 : Nat, ((n3 * n8) = n7)) → False)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n3)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n3)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3))))) → False) → (n4 = 0))) → (((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n3)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n3)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3))))) → (∃ n7 : Nat, (((∃ n8 : Nat, ((n3 + n8) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n1 = 0) → (n5 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n3)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n3))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ ((n8 * n7) = n1))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n3)) → (((n1 = 0) → False) → ((∃ n8 : Nat, ((n3 * n8) = n7)) → False)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n3)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n3)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3))))) → False) → (n5 = 0))) → (((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n3)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n3)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3))))) → (∃ n7 : Nat, (((∃ n8 : Nat, ((n3 + n8) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n2 = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n3)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n3))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))))))) ∧ ((n8 * n7) = n2))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n3)) → (((n2 = 0) → False) → ((∃ n8 : Nat, ((n3 * n8) = n7)) → False)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n3)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n3)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3))))) → False) → (n6 = 0))) → (((∃ n7 : Nat, ((n5 + n7) = n4)) → ((n5 + n6) = n4)) ∧ ((∃ n7 : Nat, ((n4 + n7) = n5)) → (n6 = 0)))))))))))))))))) :=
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
