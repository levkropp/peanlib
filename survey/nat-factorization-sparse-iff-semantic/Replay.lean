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
+ 75 3
v n16
= 108 109
imp 110 9
all 111
imp 112 9
v n14
* 75 114
s 115
= 74 116
imp 117 9
all 118
imp 119 9
v n15
* 3 116
+ 122 32
= 121 123
imp 124 9
all 125
imp 126 9
imp 127 9
imp 120 128
imp 129 9
v n12
* 75 131
s 132
= 24 133
imp 134 9
all 135
imp 136 9
v n13
* 3 133
+ 139 13
= 138 140
imp 141 9
all 142
imp 143 9
imp 144 9
imp 137 145
imp 146 9
v n10
* 75 148
s 149
= 31 150
imp 151 9
all 152
imp 153 9
v n11
* 3 150
+ 156 5
= 155 157
imp 158 9
all 159
imp 160 9
imp 161 9
imp 154 162
imp 163 9
= 4 32
imp 165 9
all 166
imp 167 9
* 5 3
= 169 39
imp 170 9
all 171
imp 172 9
= 3 1
imp 174 9
= 3 32
imp 175 176
imp 173 177
all 178
imp 179 9
imp 168 180
imp 181 9
+ 1 3
= 183 13
imp 184 9
all 185
imp 186 9
imp 187 103
imp 188 9
imp 189 9
imp 182 190
imp 191 9
imp 164 192
imp 147 193
imp 130 194
imp 113 195
all 196
all 197
all 198
all 199
= 74 109
imp 201 9
all 202
imp 203 9
= 24 116
imp 205 9
all 206
imp 207 9
+ 122 13
= 121 209
imp 210 9
all 211
imp 212 9
imp 213 9
imp 208 214
imp 215 9
* 73 114
s 217
= 31 218
imp 219 9
all 220
imp 221 9
* 3 218
+ 223 5
= 121 224
imp 225 9
all 226
imp 227 9
imp 228 9
imp 222 229
imp 230 9
= 5 3
= 32 13
imp 232 233
imp 231 234
imp 216 235
imp 204 236
imp 113 237
all 238
all 239
all 240
all 241
* 1 39
s 243
= 4 244
imp 245 9
all 246
imp 247 9
v n5
* 3 244
+ 250 1
= 249 251
imp 252 9
all 253
imp 254 9
imp 255 9
imp 248 256
imp 257 9
= 74 150
imp 259 9
all 260
imp 261 9
+ 156 32
= 155 263
imp 264 9
all 265
imp 266 9
imp 267 9
imp 262 268
imp 269 9
v n8
* 75 271
s 272
= 24 273
imp 274 9
all 275
imp 276 9
v n9
* 3 273
+ 279 13
= 278 280
imp 281 9
all 282
imp 283 9
imp 284 9
imp 277 285
imp 286 9
s 75
* 288 271
s 289
= 31 290
imp 291 9
all 292
imp 293 9
* 3 290
+ 295 5
= 278 296
imp 297 9
all 298
imp 299 9
imp 300 9
imp 294 301
imp 302 9
* 5 13
= 3 304
imp 303 305
imp 287 306
imp 270 307
imp 113 308
all 309
all 310
all 311
all 312
s 131
* 314 39
s 315
= 74 316
imp 317 9
all 318
imp 319 9
* 3 316
+ 321 32
= 249 322
imp 323 9
all 324
imp 325 9
imp 326 9
imp 320 327
imp 328 9
= 4 13
imp 330 9
all 331
imp 332 9
= 169 32
imp 334 9
all 335
imp 336 9
= 3 13
imp 175 338
imp 337 339
all 340
imp 341 9
imp 333 342
imp 343 9
+ 32 3
= 345 1
imp 346 9
all 347
imp 348 9
= 5 0
imp 349 350
= 32 0
imp 352 350
= 24 49
imp 354 9
all 355
imp 356 9
* 5 271
s 358
+ 359 3
= 360 55
imp 361 9
all 362
imp 363 9
+ 60 358
= 39 365
imp 366 9
all 367
imp 368 9
imp 369 9
imp 364 370
imp 371 9
imp 48 372
imp 357 373
all 374
all 375
s 249
* 377 5
s 378
= 74 379
imp 380 9
all 381
imp 382 9
* 3 379
+ 384 32
= 13 385
imp 386 9
all 387
imp 388 9
imp 389 9
imp 383 390
imp 391 9
imp 392 9
imp 376 393
imp 394 9
imp 395 9
imp 22 396
imp 397 9
imp 398 9
all 399
imp 400 9
imp 401 9
all 402
imp 403 9
* 3 5
= 405 39
imp 406 9
imp 404 407
imp 408 9
imp 409 9
all 410
imp 411 9
imp 352 9
* 32 3
= 414 5
imp 415 9
all 416
imp 417 9
imp 418 9
imp 413 419
imp 168 420
imp 421 9
imp 412 422
imp 423 9
imp 424 9
imp 353 425
imp 426 9
imp 427 9
imp 351 428
imp 429 9
imp 430 9
all 431
imp 432 9
imp 344 433
imp 344 9
= 3 0
imp 435 436
imp 437 9
imp 434 438
imp 439 9
= 24 114
imp 441 9
all 442
imp 443 9
* 23 131
s 445
= 108 446
imp 447 9
all 448
imp 449 9
* 3 446
+ 451 39
= 138 452
imp 453 9
all 454
imp 455 9
imp 456 9
imp 450 457
imp 458 9
* 23 148
s 460
= 31 461
imp 462 9
all 463
imp 464 9
* 3 461
+ 466 5
= 155 467
imp 468 9
all 469
imp 470 9
imp 471 9
imp 465 472
imp 473 9
= 13 3
imp 474 475
imp 459 476
imp 444 477
all 478
all 479
= 31 138
imp 481 9
all 482
imp 483 9
* 30 155
s 485
= 74 486
imp 487 9
all 488
imp 489 9
* 3 486
+ 491 32
= 131 492
imp 493 9
all 494
imp 495 9
imp 496 9
imp 490 497
imp 498 9
imp 499 9
imp 484 500
imp 501 9
imp 502 9
all 503
imp 504 9
imp 505 9
imp 506 436
imp 507 9
imp 480 508
imp 509 9
imp 440 510
imp 329 511
imp 313 512
imp 258 513
imp 242 514
imp 200 515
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
all 526
all 527
* 23 49
s 529
= 31 530
imp 531 9
all 532
imp 533 9
* 3 530
+ 535 5
= 271 536
imp 537 9
all 538
imp 539 9
imp 540 9
imp 534 541
imp 542 9
imp 543 48
imp 29 544
all 545
all 546
imp 547 9
imp 90 548
imp 549 9
imp 550 9
all 551
imp 552 9
imp 553 9
all 554
imp 555 9
all 556
all 557
all 558
all 559
imp 560 9
imp 528 561
imp 562 9
imp 563 9
imp 107 564
imp 565 9"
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
* 1 0
= 48 0
all 49
* 0 1
= 51 0
all 52
s 0
* 1 54
= 55 1
all 56
* 54 1
= 58 1
all 59
* 6 1
* 5 1
+ 62 1
= 61 63
all 64
all 65
* 1 5
= 62 67
all 68
all 69
* 17 8
* 17 5
* 17 1
+ 72 73
= 71 74
all 75
all 76
all 77
* 18 1
+ 73 62
= 79 80
all 81
all 82
all 83
* 72 1
* 17 62
= 85 86
all 87
all 88
all 89
= 62 5
bot
imp 91 92
all 93
imp 94 92
all 95
= 58 5
imp 97 92
all 98
imp 99 92
all 100
= 62 0
imp 102 92
all 103
imp 104 92
all 105
= 8 5
imp 107 92
all 108
imp 109 92
all 110
= 2 5
imp 112 92
all 113
imp 114 92
all 115
= 8 6
imp 117 92
all 118
imp 119 92
all 120
= 5 1
= 25 5
imp 123 92
all 124
imp 125 92
imp 122 126
all 127
all 128
v n3
+ 130 1
= 131 17
imp 132 92
all 133
imp 134 92
= 131 5
imp 136 92
all 137
imp 138 92
imp 126 139
imp 135 140
all 141
all 142
all 143
v n4
+ 145 1
= 146 130
imp 147 92
all 148
imp 149 92
+ 145 17
+ 151 1
+ 130 5
= 152 153
imp 154 92
all 155
imp 156 92
imp 126 157
imp 150 158
all 159
all 160
all 161
all 162
* 145 17
+ 164 1
* 130 5
= 165 166
imp 167 92
all 168
imp 169 92
imp 126 170
imp 150 171
all 172
all 173
all 174
all 175
+ 153 1
= 177 18
imp 178 92
all 179
imp 180 92
imp 181 135
all 182
all 183
all 184
s 17
+ 186 1
= 187 6
imp 188 92
all 189
imp 190 92
imp 126 191
all 192
all 193
= 7 5
imp 195 92
all 196
imp 197 92
imp 198 92
all 199
= 187 5
imp 201 92
all 202
imp 203 92
imp 122 92
imp 204 205
all 206
all 207
= 1 0
imp 209 92
s 1
= 5 211
imp 212 92
all 213
imp 214 92
imp 210 215
all 216
imp 126 92
= 8 17
imp 219 92
all 220
imp 221 92
imp 218 222
all 223
all 224
imp 205 204
imp 126 226
all 227
all 228
imp 222 122
imp 126 230
all 231
all 232
= 8 0
imp 234 209
all 235
all 236
* 17 211
* 5 211
= 238 239
imp 240 37
imp 135 241
all 242
all 243
all 244
all 241
all 246
all 247
s 54
+ 249 1
* 54 5
s 251
= 250 252
imp 253 92
all 254
imp 255 92
* 1 252
+ 257 54
= 17 258
imp 259 92
all 260
imp 261 92
imp 262 92
imp 256 263
imp 264 92
= 187 0
imp 266 92
all 267
imp 268 92
* 186 130
s 270
= 7 271
imp 272 92
all 273
imp 274 92
* 1 271
+ 276 5
= 145 277
imp 278 92
all 279
imp 280 92
imp 281 92
imp 275 282
imp 283 92
v n5
* 5 285
s 286
+ 287 1
s 186
* 289 130
s 290
= 288 291
imp 292 92
all 293
imp 294 92
* 1 291
+ 296 286
= 145 297
imp 298 92
all 299
imp 300 92
imp 301 92
imp 295 302
imp 303 92
imp 284 304
imp 269 305
all 306
all 307
imp 265 92
imp 308 309
imp 310 92
imp 311 92
imp 265 312
imp 313 92
imp 314 92
all 315
imp 316 92
imp 317 92
all 318
imp 319 92
all 320
+ 54 1
= 322 6
imp 323 92
all 324
imp 325 92
all 326
= 322 17
imp 328 92
all 329
imp 330 92
= 322 5
imp 332 92
all 333
imp 334 92
= 322 72
imp 336 92
all 337
imp 338 92
imp 335 339
imp 331 340
all 341
all 342
* 130 1
= 344 17
imp 345 92
all 346
imp 347 92
= 344 72
imp 349 92
all 350
imp 351 92
imp 348 352
all 353
all 354
all 355
imp 191 126
all 357
all 358
= 25 72
imp 360 92
all 361
imp 362 92
imp 335 363
all 364
all 365
= 8 130
imp 367 92
all 368
imp 369 92
= 62 17
imp 371 92
all 372
imp 373 92
imp 370 374
imp 335 375
all 376
imp 139 92
imp 377 378
imp 379 92
imp 380 92
imp 335 381
imp 382 92
imp 383 92
all 384
imp 385 92
all 386
all 387
s 130
= 7 389
imp 390 92
all 391
imp 392 92
* 389 1
+ 394 5
= 395 17
imp 396 92
all 397
imp 398 92
imp 399 92
imp 393 400
imp 401 92
imp 402 92
all 403
imp 404 92
all 405
all 406
* 271 1
+ 408 5
= 409 145
imp 410 92
all 411
imp 412 92
imp 413 92
imp 275 414
imp 415 92
imp 416 284
all 417
all 418
all 419
all 420
imp 284 92
all 422
imp 423 92
all 424
all 425
all 426
imp 335 215
all 428
* 5 5
* 5 430
s 431
= 61 432
imp 433 92
all 434
imp 435 92
imp 335 436
all 437
* 130 17
* 439 62
* 166 73
= 440 441
all 442
all 443
all 444
all 445
= 322 145
imp 447 92
all 448
imp 449 92
= 8 145
imp 451 92
all 452
imp 453 92
= 62 285
imp 455 92
all 456
imp 457 92
imp 454 458
imp 335 459
all 460
= 25 130
imp 462 92
all 463
imp 464 92
= 7 17
imp 466 92
all 467
imp 468 92
* 186 285
s 470
* 471 5
* 389 285
s 473
* 474 1
s 475
= 472 476
imp 477 92
all 478
imp 479 92
imp 480 92
all 481
imp 482 92
imp 469 483
imp 465 484
imp 461 485
imp 450 486
all 487
all 488
all 489
all 490
s 73
* 5 492
+ 493 1
* 17 494
s 495
s 72
* 497 492
= 496 498
all 499
all 500
all 501
= 62 130
imp 503 92
all 504
imp 505 92
imp 222 506
imp 335 507
all 508
= 7 130
imp 510 92
all 511
imp 512 92
* 6 145
s 514
* 515 1
* 389 145
s 517
* 518 17
s 519
= 516 520
imp 521 92
all 522
imp 523 92
imp 513 524
all 525
imp 526 92
all 527
imp 528 92
imp 509 529
imp 331 530
all 531
all 532
s 394
+ 439 5
* 534 535
+ 17 536
* 1 535
+ 538 17
* 539 389
+ 540 5
= 537 541
all 542
all 543
all 544
all 545
= 187 518
imp 547 92
all 548
imp 549 92
* 1 518
+ 551 17
= 285 552
imp 553 92
all 554
imp 555 92
imp 556 92
imp 550 557
imp 558 92
* 518 1
= 560 5
imp 561 92
all 562
imp 563 92
+ 285 5
= 565 552
imp 566 92
all 567
imp 568 92
imp 569 92
imp 550 570
imp 571 92
imp 564 572
imp 559 573
all 574
all 575
all 576
all 577
all 578
= 322 130
imp 580 92
all 581
imp 582 92
= 62 145
imp 584 92
all 585
imp 586 92
imp 370 587
imp 335 588
all 589
= 5 552
imp 591 92
all 592
imp 593 92
imp 594 92
imp 550 595
imp 596 92
= 187 285
imp 598 92
all 599
imp 600 92
v n6
* 186 602
s 603
= 7 604
imp 605 92
all 606
imp 607 92
v n7
* 1 604
+ 610 5
= 609 611
imp 612 92
all 613
imp 614 92
imp 615 92
imp 608 616
imp 617 92
= 130 611
imp 619 92
all 620
imp 621 92
imp 622 92
imp 608 623
imp 624 92
imp 618 625
imp 601 626
all 627
all 628
imp 629 92
imp 597 630
imp 631 92
imp 632 92
all 633
imp 634 92
imp 370 635
imp 590 636
imp 583 637
all 638
all 639
all 640
all 641
imp 284 454
all 643
all 644
all 645
all 646
imp 218 469
all 648
all 649
s 145
+ 651 1
s 285
= 652 653
imp 654 92
all 655
imp 656 92
* 651 5
+ 658 130
= 659 285
* 651 1
+ 661 17
= 662 285
imp 663 222
imp 660 664
imp 657 665
all 666
all 667
all 668
all 669
all 670
all 671
= 187 389
imp 673 92
all 674
imp 675 92
+ 394 17
= 677 145
imp 678 92
all 679
imp 680 92
imp 681 92
imp 676 682
imp 683 92
= 395 145
imp 685 92
all 686
imp 687 92
imp 688 92
imp 393 689
imp 690 92
imp 691 122
imp 684 692
all 693
all 694
all 695
all 696
imp 284 416
all 698
all 699
all 700
all 701
= 7 518
imp 703 92
all 704
imp 705 92
+ 551 5
= 285 707
imp 708 92
all 709
imp 710 92
imp 711 92
imp 706 712
imp 713 92
imp 714 122
imp 559 715
all 716
all 717
all 718
all 719
all 720
= 146 5
imp 722 92
all 723
imp 724 92
* 186 145
s 726
= 7 727
imp 728 92
all 729
imp 730 92
* 1 727
+ 732 5
= 130 733
imp 734 92
all 735
imp 736 92
imp 737 92
imp 731 738
imp 739 92
imp 618 740
imp 601 741
all 742
all 743
imp 744 92
all 745
imp 746 92
imp 725 747
imp 377 748
imp 335 749
all 750
all 751
all 752
all 753
+ 389 1
s 658
= 755 756
imp 757 92
all 758
imp 759 92
* 1 756
+ 761 130
= 17 762
imp 763 92
all 764
imp 765 92
imp 766 92
imp 760 767
imp 768 92
= 187 602
imp 770 92
all 771
imp 772 92
* 186 609
s 774
= 7 775
imp 776 92
all 777
imp 778 92
v n8
* 1 775
+ 781 5
= 780 782
imp 783 92
all 784
imp 785 92
imp 786 92
imp 779 787
imp 788 92
imp 789 284
imp 773 790
all 791
all 792
imp 793 92
imp 769 794
imp 795 92
imp 796 92
all 797
imp 798 92
imp 799 92
all 800
imp 801 92
all 802
all 803
all 804
all 805
* 186 780
s 807
= 7 808
imp 809 92
all 810
imp 811 92
v n9
* 1 808
+ 814 5
= 813 815
imp 816 92
all 817
imp 818 92
imp 819 92
imp 812 820
imp 821 92
imp 822 618
imp 601 823
all 824
all 825
= 187 130
imp 827 92
all 828
imp 829 92
= 285 733
imp 831 92
all 832
imp 833 92
imp 834 92
imp 731 835
imp 836 92
imp 837 618
imp 830 838
imp 826 839
all 840
all 841
all 842
all 843
all 844
all 845
all 846
* 5 609
s 848
+ 849 1
= 850 291
imp 851 92
all 852
imp 853 92
+ 296 848
= 145 855
imp 856 92
all 857
imp 858 92
imp 859 92
imp 854 860
imp 861 92
imp 284 862
imp 773 863
all 864
all 865
imp 769 92
imp 866 867
imp 868 92
imp 869 92
imp 265 870
imp 871 92
imp 872 92
all 873
imp 874 92
imp 875 92
all 876
imp 877 92
s 602
= 187 879
imp 880 92
all 881
imp 882 92
imp 883 863
all 884
all 885
* 130 285
s 887
+ 888 1
s 651
* 890 5
s 891
= 889 892
imp 893 92
all 894
imp 895 92
* 1 892
+ 897 887
= 17 898
imp 899 92
all 900
imp 901 92
imp 902 92
imp 896 903
imp 904 92
imp 905 92
imp 886 906
imp 907 92
imp 908 92
imp 265 909
imp 910 92
imp 911 92
all 912
imp 913 92
imp 914 92
all 915
imp 916 92
imp 878 917
all 918
all 919
all 920
imp 878 92
all 922
imp 923 92
all 924
all 925
= 73 5
imp 927 92
all 928
imp 929 92
= 344 5
imp 931 92
all 932
imp 933 92
imp 930 934
imp 348 935
all 936
all 937
all 938
* 5 602
s 940
+ 941 1
= 942 291
imp 943 92
all 944
imp 945 92
+ 296 940
= 145 947
imp 948 92
all 949
imp 950 92
imp 951 92
imp 946 952
imp 953 92
imp 284 954
imp 269 955
all 956
all 957
= 755 252
imp 959 92
all 960
imp 961 92
+ 257 130
= 17 963
imp 964 92
all 965
imp 966 92
imp 967 92
imp 962 968
imp 969 92
imp 970 92
imp 958 971
imp 972 92
imp 973 92
imp 265 974
imp 975 92
imp 976 92
all 977
imp 978 92
imp 979 92
all 980
imp 981 92
= 1 54
imp 982 983
all 984
all 985
= 755 892
imp 987 92
all 988
imp 989 92
+ 897 130
= 17 991
imp 992 92
all 993
imp 994 92
imp 995 92
imp 990 996
imp 997 92
imp 998 92
imp 886 999
imp 1000 92
imp 1001 92
imp 265 1002
imp 1003 92
imp 1004 92
all 1005
imp 1006 92
imp 1007 92
all 1008
imp 1009 92
= 187 609
imp 1011 92
all 1012
imp 1013 92
* 5 780
s 1015
+ 1016 1
= 1017 291
imp 1018 92
all 1019
imp 1020 92
+ 296 1015
= 145 1022
imp 1023 92
all 1024
imp 1025 92
imp 1026 92
imp 1021 1027
imp 1028 92
imp 284 1029
imp 1014 1030
all 1031
all 1032
* 653 5
s 1034
= 755 1035
imp 1036 92
all 1037
imp 1038 92
* 1 1035
+ 1040 130
= 17 1041
imp 1042 92
all 1043
imp 1044 92
imp 1045 92
imp 1039 1046
imp 1047 92
imp 1048 92
imp 1033 1049
imp 1050 92
imp 1051 92
imp 265 1052
imp 1053 92
imp 1054 92
all 1055
imp 1056 92
imp 1057 92
all 1058
imp 1059 92
* 1 130
= 5 1061
imp 1062 92
imp 1060 1063
imp 1064 92
imp 1065 92
all 1066
imp 1067 92
imp 1010 1068
all 1069
all 1070
all 1071
= 652 1035
imp 1073 92
all 1074
imp 1075 92
+ 1040 145
= 17 1077
imp 1078 92
all 1079
imp 1080 92
imp 1081 92
imp 1076 1082
imp 1083 92
imp 1084 92
imp 1033 1085
imp 1086 92
imp 1087 92
imp 265 1088
imp 1089 92
imp 1090 92
all 1091
imp 1092 92
imp 1093 92
all 1094
imp 1095 92
imp 1060 122
imp 1096 1097
all 1098
all 1099
all 1100
all 1101
* 5 813
s 1103
+ 1104 1
= 1105 291
imp 1106 92
all 1107
imp 1108 92
+ 296 1103
= 145 1110
imp 1111 92
all 1112
imp 1113 92
imp 1114 92
imp 1109 1115
imp 1116 92
imp 284 1117
imp 773 1118
all 1119
all 1120
imp 1121 867
imp 1122 92
imp 1123 92
imp 265 1124
imp 1125 92
imp 1126 92
all 1127
imp 1128 92
imp 1129 92
all 1130
imp 1131 92
+ 780 602
= 187 1133
imp 1134 92
all 1135
imp 1136 92
imp 1137 1118
all 1138
all 1139
* 285 130
s 1141
+ 1142 1
+ 602 145
s 1144
* 1145 5
s 1146
= 1143 1147
imp 1148 92
all 1149
imp 1150 92
* 1 1147
+ 1152 1141
= 17 1153
imp 1154 92
all 1155
imp 1156 92
imp 1157 92
imp 1151 1158
imp 1159 92
imp 1160 92
imp 1140 1161
imp 1162 92
imp 1163 92
imp 265 1164
imp 1165 92
imp 1166 92
all 1167
imp 1168 92
imp 1169 92
all 1170
imp 1171 92
imp 1132 1172
all 1173
all 1174
imp 878 1175
all 1176
all 1177
all 1178
= 187 780
imp 1180 92
all 1181
imp 1182 92
imp 1183 1118
all 1184
all 1185
* 879 5
s 1187
= 652 1188
imp 1189 92
all 1190
imp 1191 92
* 1 1188
+ 1193 145
= 17 1194
imp 1195 92
all 1196
imp 1197 92
imp 1198 92
imp 1192 1199
imp 1200 92
imp 1201 92
imp 1186 1202
imp 1203 92
imp 1204 92
imp 265 1205
imp 1206 92
imp 1207 92
all 1208
imp 1209 92
imp 1210 92
all 1211
imp 1212 92
imp 1014 1118
all 1214
all 1215
imp 1216 1049
imp 1217 92
imp 1218 92
imp 265 1219
imp 1220 92
imp 1221 92
all 1222
imp 1223 92
imp 1224 92
all 1225
imp 1226 92
imp 1227 930
imp 1213 1228
imp 150 1229
all 1230
all 1231
all 1232
all 1233
all 1234
= 17 0
imp 1236 92
* 439 1
= 1238 166
imp 1239 92
all 1240
imp 1241 92
imp 1242 930
imp 1237 1243
all 1244
all 1245
all 1246
= 250 285
imp 1248 92
all 1249
imp 1250 92
v n10
* 5 1252
s 1253
+ 1254 1
= 1255 291
imp 1256 92
all 1257
imp 1258 92
+ 296 1253
= 145 1260
imp 1261 92
all 1262
imp 1263 92
imp 1264 92
imp 1259 1265
imp 1266 92
imp 284 1267
imp 1014 1268
all 1269
all 1270
imp 1271 1049
imp 1272 92
imp 1273 92
imp 265 1274
imp 1275 92
imp 1276 92
all 1277
imp 1278 92
imp 1279 92
all 1280
imp 1281 92
= 67 130
imp 1282 1283
all 1284
* 285 1
= 1286 5
imp 1287 92
all 1288
imp 1289 92
imp 1290 92
= 187 813
imp 1292 92
all 1293
imp 1294 92
imp 1295 1268
all 1296
all 1297
s 609
* 1299 5
s 1300
= 755 1301
imp 1302 92
all 1303
imp 1304 92
* 1 1301
+ 1306 130
= 17 1307
imp 1308 92
all 1309
imp 1310 92
imp 1311 92
imp 1305 1312
imp 1313 92
imp 1314 92
imp 1298 1315
imp 1316 92
imp 1317 92
imp 265 1318
imp 1319 92
imp 1320 92
all 1321
imp 1322 92
imp 1323 92
all 1324
imp 1325 92
imp 1326 587
all 1327
= 146 17
imp 1329 92
all 1330
imp 1331 92
imp 1328 1332
imp 1332 1328
imp 1334 92
imp 1333 1335
imp 1336 92
imp 1291 1337
imp 1285 1338
imp 1237 1339
imp 1251 1340
all 1341
all 1342
all 1343
all 1344
all 1345
+ 285 1
= 1347 54
imp 1348 92
all 1349
imp 1350 92
imp 1351 1236
= 130 0
imp 1353 1236
imp 1183 1268
all 1355
all 1356
= 755 1188
imp 1358 92
all 1359
imp 1360 92
+ 1193 130
= 17 1362
imp 1363 92
all 1364
imp 1365 92
imp 1366 92
imp 1361 1367
imp 1368 92
imp 1369 92
imp 1357 1370
imp 1371 92
imp 1372 92
imp 265 1373
imp 1374 92
imp 1375 92
all 1376
imp 1377 92
imp 1378 92
all 1379
imp 1380 92
* 1 17
= 1382 145
imp 1383 92
imp 1381 1384
imp 1385 92
imp 1386 92
all 1387
imp 1388 92
imp 1353 92
= 1286 17
imp 1391 92
all 1392
imp 1393 92
imp 1394 92
imp 1390 1395
imp 1251 1396
imp 1397 92
imp 1389 1398
imp 1399 92
imp 1400 92
imp 1354 1401
imp 1402 92
imp 1403 92
imp 1352 1404
imp 1405 92
imp 1227 1283
imp 1406 1407
all 1408
all 1409
all 1410
all 1411
all 1412
= 146 54
imp 1414 92
all 1415
imp 1416 92
= 5 0
imp 1417 1418
imp 1236 1418
imp 1283 92
imp 1227 1421
imp 1422 92
imp 1423 92
all 1424
imp 1425 92
= 250 145
imp 1427 92
all 1428
imp 1429 92
* 145 1
= 1431 5
imp 1432 92
all 1433
imp 1434 92
imp 1435 92
imp 1237 1436
imp 1430 1437
imp 1438 92
imp 1426 1439
imp 1440 92
imp 1441 92
imp 1420 1442
imp 1443 92
imp 1444 92
imp 1419 1445
imp 1446 92
all 1407
imp 1447 1448
all 1449
all 1450
all 1451
all 1452
imp 1447 1438
all 1454
all 1455
all 1456
all 1457
imp 1227 587
all 1459
imp 1447 1460
all 1461
all 1462
all 1463
all 1464
= 131 54
imp 1466 92
all 1467
imp 1468 92
imp 1469 1418
= 0 0
imp 1471 1418
= 67 0
imp 1473 92
imp 1060 1474
imp 1475 92
imp 1476 92
all 1477
imp 1478 92
= 250 130
imp 1480 92
all 1481
imp 1482 92
imp 1471 92
imp 934 92
imp 1484 1485
imp 1483 1486
imp 1487 92
imp 1479 1488
imp 1489 92
imp 1490 92
imp 1472 1491
imp 1492 92
imp 1493 92
imp 1470 1494
imp 1495 92
imp 1496 1418
all 1497
all 1498
all 1499
imp 1447 1419
all 1501
all 1502
all 1503
all 1504
+ 602 1
= 1506 54
imp 1507 92
all 1508
imp 1509 92
imp 1510 1353
= 145 0
imp 1512 1353
v n11
* 5 1514
s 1515
+ 1516 1
= 1517 291
imp 1518 92
all 1519
imp 1520 92
+ 296 1515
= 145 1522
imp 1523 92
all 1524
imp 1525 92
imp 1526 92
imp 1521 1527
imp 1528 92
imp 284 1529
imp 1295 1530
all 1531
all 1532
imp 1533 1315
imp 1534 92
imp 1535 92
imp 265 1536
imp 1537 92
imp 1538 92
all 1539
imp 1540 92
imp 1541 92
all 1542
imp 1543 92
= 1061 285
imp 1545 92
imp 1544 1546
imp 1547 92
imp 1548 92
all 1549
imp 1550 92
= 250 602
imp 1552 92
all 1553
imp 1554 92
imp 1512 92
* 602 1
= 1557 130
imp 1558 92
all 1559
imp 1560 92
imp 1561 92
imp 1556 1562
imp 1555 1563
imp 1564 92
imp 1551 1565
imp 1566 92
imp 1567 92
imp 1513 1568
imp 1569 92
imp 1570 92
imp 1511 1571
imp 1572 92
imp 1510 1418
imp 1512 1418
imp 1014 1530
all 1576
all 1577
imp 1578 1049
imp 1579 92
imp 1580 92
imp 265 1581
imp 1582 92
imp 1583 92
all 1584
imp 1585 92
imp 1586 92
all 1587
imp 1588 92
= 67 285
imp 1590 92
imp 1589 1591
imp 1592 92
imp 1593 92
all 1594
imp 1595 92
= 1557 5
imp 1597 92
all 1598
imp 1599 92
imp 1600 92
imp 1556 1601
imp 1555 1602
imp 1603 92
imp 1596 1604
imp 1605 92
imp 1606 92
imp 1575 1607
imp 1608 92
imp 1609 92
imp 1574 1610
imp 1611 92
= 130 5
imp 1612 1613
imp 1573 1614
all 1615
all 1616
all 1617
all 1618
all 1619
all 1620
imp 930 92
imp 1447 92
all 1623
imp 1624 92
imp 1625 209
all 1626
imp 1622 1627
all 1628
all 1629
imp 210 126
imp 930 1631
all 1632
all 1633
= 51 5
imp 1635 92
all 1636
imp 1637 92
imp 1638 209
all 1639
imp 374 122
imp 930 1641
all 1642
all 1643
= 62 54
imp 1645 92
all 1646
imp 1647 92
imp 1648 983
all 1649
= 25 54
imp 1651 92
all 1652
imp 1653 92
imp 1654 1627
all 1655
all 1656
= 54 0
imp 1658 1418
= 67 54
imp 1660 92
imp 1060 1661
imp 1662 92
imp 1663 92
all 1664
imp 1665 92
imp 1658 92
imp 1667 1485
imp 1483 1668
imp 1669 92
imp 1666 1670
imp 1671 92
imp 1672 92
imp 1659 1673
imp 1674 92
imp 1675 92
imp 1470 1676
imp 1677 92
imp 1678 92
all 1679
imp 1680 92
imp 1681 209
all 1682
all 1683
= 250 17
imp 1685 92
all 1686
imp 1687 92
imp 983 92
= 1 17
imp 1689 1690
imp 506 1691
all 1692
imp 1693 92
imp 1688 1694
imp 1695 92
imp 1696 1681
imp 1696 92
imp 1698 209
imp 1699 92
imp 1697 1700
imp 1701 92
imp 1702 209
all 1703
all 1704
imp 878 335
all 1706
all 1707
imp 335 1708
all 1709
= 652 130
imp 1711 92
all 1712
imp 1713 92
s 164
+ 1715 1
= 1716 166
imp 1717 92
all 1718
imp 1719 92
imp 126 1720
imp 331 1721
imp 1714 1722
all 1723
all 1724
all 1725
all 1726
imp 1625 92
all 1728
imp 1729 92
all 1730
all 1731
imp 1353 1418
= 67 145
imp 1734 92
imp 1060 1735
imp 1736 92
imp 1737 92
all 1738
imp 1739 92
imp 1390 1485
imp 1483 1741
imp 1742 92
imp 1740 1743
imp 1744 92
imp 1745 92
imp 1733 1746
imp 1747 92
imp 1748 92
imp 1470 1749
imp 1750 92
imp 1751 92
all 1752
imp 1753 92
imp 1696 1754
imp 1755 1700
imp 1756 92
imp 1757 92
all 1758
imp 1759 92
all 1760
all 1761
imp 1612 92
all 1763
imp 1764 92
imp 1765 1690
all 1766
imp 1447 1767
all 1768
all 1769
all 1770
all 1771
imp 234 92
all 1773
imp 1774 92
imp 1775 209
all 1776
imp 374 374
imp 105 1778
all 1779
imp 1780 92
imp 95 1781
imp 1782 92
imp 1783 92
imp 105 1784
imp 1785 92
all 1786
+ 72 1
= 1788 130
imp 1789 92
imp 513 1790
imp 1791 92
imp 1792 92
all 1793
imp 1794 92
imp 1795 92
all 1796
imp 1797 92
imp 335 1798
all 1799
all 1800
= 1 130
imp 1236 1802
+ 344 5
= 1804 145
imp 1805 92
all 1806
imp 1807 92
imp 1808 92
imp 513 1809
imp 1810 92
imp 583 1811
imp 1812 92
imp 1803 1813
imp 1814 92
imp 1792 1815
all 1816
all 1817
all 1818
all 1819
imp 1418 1690
+ 73 5
= 1822 130
imp 1823 92
all 1824
imp 1825 92
imp 1826 92
imp 469 1827
imp 1828 92
imp 331 1829
imp 1830 92
imp 1821 1831
imp 1832 92
imp 1833 92
all 1834
imp 1835 92
all 1836
all 1837
imp 506 374
imp 587 1839
all 1840
imp 1841 92
imp 374 1842
imp 1843 92
imp 1844 92
imp 506 1845
imp 1846 92
imp 587 374
imp 506 1848
all 1849
imp 1850 92
imp 506 1851
imp 1852 92
imp 1853 92
imp 374 1854
imp 1855 92
imp 1847 1856
all 1857
all 1858
all 1859
= 344 18
imp 1861 92
all 1862
imp 1863 92
imp 1864 934
imp 348 1865
all 1866
all 1867
all 1868
imp 1864 348
imp 934 1870
all 1871
all 1872
all 1873
+ 17 166
+ 0 344
= 1875 1876
imp 1877 92
all 1878
imp 1879 92
imp 1880 92
all 1881
imp 1882 92
imp 1883 930
all 1884
all 1885
* 285 5
+ 145 1887
+ 130 1286
= 1888 1889
imp 1890 92
all 1891
imp 1892 92
imp 1893 92
all 1894
imp 1895 92
+ 130 1887
+ 17 1286
= 1897 1898
imp 1899 92
all 1900
imp 1901 92
imp 1902 92
all 1903
imp 1904 92
= 1888 1898
imp 1906 92
all 1907
imp 1908 92
imp 1909 92
all 1910
imp 1911 92
imp 1905 1912
imp 1896 1913
all 1914
all 1915
all 1916
all 1917
* 145 5
+ 130 1919
+ 17 1431
= 1920 1921
imp 1922 92
all 1923
imp 1924 92
imp 1925 92
all 1926
imp 1927 92
+ 17 1919
+ 130 1431
= 1929 1930
imp 1931 92
all 1932
imp 1933 92
imp 1934 92
all 1935
imp 1936 92
imp 1928 1937
all 1938
all 1939
all 1940
= 1431 130
imp 1942 92
all 1943
imp 1944 92
imp 1928 1905
imp 1945 1946
all 1947
all 1948
all 1949
all 1950
imp 930 1883
all 1952
all 1953
imp 458 374
imp 587 1955
all 1956
imp 1957 92
imp 587 1958
imp 1959 92
imp 1960 92
imp 506 1961
imp 1962 92
imp 506 1955
all 1964
imp 1965 92
imp 587 1966
imp 1967 92
imp 1968 92
imp 374 1969
imp 1970 92
imp 1963 1971
imp 1896 1972
all 1973
all 1974
all 1975
all 1976
= 7 145
imp 1978 92
all 1979
imp 1980 92
+ 439 1
= 1982 145
imp 1983 92
imp 1981 1984
imp 1985 92
imp 1986 92
all 1987
imp 1988 92
imp 583 1989
imp 1990 92
imp 1420 1991
imp 1992 92
imp 1792 1993
all 1994
all 1995
all 1996
all 1997
imp 1418 209
imp 331 1795
imp 2000 92
imp 1999 2001
imp 2002 92
imp 2003 92
all 2004
imp 2005 92
all 2006
all 2007
= 755 285
imp 2009 92
all 2010
imp 2011 92
* 145 130
+ 2013 17
= 2014 285
imp 2015 92
imp 2012 2016
imp 2017 92
= 7 285
imp 2019 92
all 2020
imp 2021 92
+ 1919 1
= 2023 285
imp 2024 92
imp 2022 2025
imp 2026 92
= 17 1
imp 2028 92
imp 1613 2029
imp 2030 92
imp 2027 2031
imp 2018 2032
all 2033
all 2034
all 2035
all 2036
all 2037
all 2038
imp 1815 1792
imp 1993 2040
imp 583 2041
all 2042
all 2043
all 2044
all 2045
imp 1815 1789
imp 1993 2047
all 2048
all 2049
all 2050
all 2051
+ 145 344
= 1875 2053
imp 2054 92
all 2055
imp 2056 92
imp 2057 92
all 2058
imp 2059 92
imp 1833 2060
all 2061
all 2062
all 2063
= 5 17
imp 1353 2065
= 187 145
imp 2067 92
all 2068
imp 2069 92
+ 1431 17
= 2071 130
imp 2072 92
all 2073
imp 2074 92
imp 2075 92
imp 2070 2076
imp 2077 92
imp 450 2078
imp 2079 92
imp 2066 2080
imp 2081 92
imp 458 1848
all 2083
imp 2084 92
imp 506 2085
imp 2086 92
imp 2087 92
imp 587 2088
imp 2089 92
imp 1971 2090
imp 2082 2091
all 2092
all 2093
all 2094
all 2095
imp 1847 92
all 2097
imp 2098 92
imp 465 2099
all 2100
all 2101
all 2102
all 2099
all 2104
imp 930 1242
all 2106
all 2107
all 2108
= 344 285
imp 2110 92
all 2111
imp 2112 92
= 344 145
imp 2114 92
all 2115
imp 2116 92
= 62 602
imp 2118 92
all 2119
imp 2120 92
imp 458 587
imp 2121 2122
all 2123
imp 2124 92
imp 2117 2125
imp 2126 92
imp 2127 92
imp 2113 2128
imp 2129 92
* 17 285
= 62 2131
imp 2132 92
all 2133
imp 2134 92
* 17 145
= 62 2136
imp 2137 92
all 2138
imp 2139 92
* 17 130
= 62 2141
imp 2142 92
all 2143
imp 2144 92
imp 2140 2145
imp 2135 2146
imp 2130 2147
all 2148
all 2149
all 2150
all 2151
all 2152
imp 122 930
all 2154
all 2155
imp 374 983
imp 506 2157
all 2158
= 58 17
imp 2160 92
all 2161
imp 2162 92
imp 374 1648
imp 506 2164
all 2165
imp 2166 92
imp 100 2167
imp 2168 92
imp 2169 92
imp 2163 2170
imp 2171 92
imp 2159 2172
all 2173
all 2174
imp 506 983
imp 374 2176
all 2177
= 62 439
imp 2179 92
all 2180
imp 2181 92
imp 2182 506
imp 506 2182
imp 2184 92
imp 2183 2185
imp 2186 92
imp 2178 2187
all 2188
all 2189
all 2190
imp 587 983
imp 374 2192
all 2193
imp 2182 374
imp 374 2182
imp 2196 92
imp 2195 2197
imp 2198 92
imp 2194 2199
all 2200
all 2201
all 2202
imp 1689 1802
imp 587 2204
all 2205
imp 2206 92
imp 1483 2207
imp 2208 92
imp 348 92
imp 352 92
imp 1485 2211
imp 2210 2212
imp 2209 2213
all 2214
all 2215
all 2216
= 250 609
imp 2218 92
all 2219
imp 2220 92
= 62 780
imp 2222 92
all 2223
imp 2224 92
= 1 609
imp 1689 2226
imp 2225 2227
all 2228
imp 2229 92
imp 2221 2230
imp 2231 92
= 285 0
imp 2233 92
+ 609 1
= 2235 54
imp 2236 92
all 2237
imp 2238 92
imp 2239 1353
imp 2233 1353
v n12
* 5 2242
s 2243
+ 2244 1
= 2245 291
imp 2246 92
all 2247
imp 2248 92
+ 296 2243
= 145 2250
imp 2251 92
all 2252
imp 2253 92
imp 2254 92
imp 2249 2255
imp 2256 92
imp 284 2257
imp 1295 2258
all 2259
all 2260
imp 2261 1315
imp 2262 92
imp 2263 92
imp 265 2264
imp 2265 92
imp 2266 92
all 2267
imp 2268 92
imp 2269 92
all 2270
imp 2271 92
= 1382 602
imp 2273 92
imp 2272 2274
imp 2275 92
imp 2276 92
all 2277
imp 2278 92
* 609 1
= 2280 17
imp 2281 92
all 2282
imp 2283 92
imp 2284 92
imp 2234 2285
imp 2221 2286
imp 2287 92
imp 2279 2288
imp 2289 92
imp 2290 92
imp 2241 2291
imp 2292 92
imp 2293 92
imp 2240 2294
imp 2295 92
imp 2239 1236
imp 1512 1236
imp 1183 2258
all 2299
all 2300
imp 2301 1370
imp 2302 92
imp 2303 92
imp 265 2304
imp 2305 92
imp 2306 92
all 2307
imp 2308 92
imp 2309 92
all 2310
imp 2311 92
imp 2312 1591
imp 2313 92
imp 2314 92
all 2315
imp 2316 92
= 2280 5
imp 2318 92
all 2319
imp 2320 92
imp 2321 92
imp 1556 2322
imp 2221 2323
imp 2324 92
imp 2317 2325
imp 2326 92
imp 2327 92
imp 2298 2328
imp 2329 92
imp 2330 92
imp 2297 2331
imp 2332 92
+ 130 17
= 2334 0
imp 2239 2335
* 285 145
= 2337 0
imp 2338 2335
+ 813 780
= 187 2340
imp 2341 92
all 2342
imp 2343 92
imp 2344 2258
all 2345
all 2346
+ 609 602
s 2348
* 2349 5
s 2350
= 755 2351
imp 2352 92
all 2353
imp 2354 92
* 1 2351
+ 2356 130
= 17 2357
imp 2358 92
all 2359
imp 2360 92
imp 2361 92
imp 2355 2362
imp 2363 92
imp 2364 92
imp 2347 2365
imp 2366 92
imp 2367 92
imp 265 2368
imp 2369 92
imp 2370 92
all 2371
imp 2372 92
imp 2373 92
all 2374
imp 2375 92
* 1 72
* 602 285
= 2377 2378
imp 2379 92
imp 2376 2380
imp 2381 92
imp 2382 92
all 2383
imp 2384 92
imp 2338 92
= 2280 72
imp 2387 92
all 2388
imp 2389 92
imp 2390 92
imp 2386 2391
imp 2221 2392
imp 2393 92
imp 2385 2394
imp 2395 92
imp 2396 92
imp 2339 2397
imp 2398 92
imp 2399 92
imp 2336 2400
imp 2401 92
imp 2333 2402
imp 2296 2403
imp 1556 2404
imp 2234 2405
imp 2232 2406
all 2407
all 2408
all 2409
all 2410
all 2411
all 2412
all 2413
imp 1418 92
imp 2338 1353
= 67 2378
imp 2417 92
imp 2272 2418
imp 2419 92
imp 2420 92
all 2421
imp 2422 92
imp 2386 2322
imp 2221 2424
imp 2425 92
imp 2423 2426
imp 2427 92
imp 2428 92
imp 2416 2429
imp 2430 92
imp 2431 92
imp 2240 2432
imp 2433 92
imp 2434 92
all 2435
imp 2436 92
imp 2233 1236
= 67 602
imp 2439 92
imp 2312 2440
imp 2441 92
imp 2442 92
all 2443
imp 2444 92
imp 2234 2322
imp 2221 2446
imp 2447 92
imp 2445 2448
imp 2449 92
imp 2450 92
imp 2438 2451
imp 2452 92
imp 2453 92
imp 2297 2454
imp 2455 92
imp 2456 92
all 2457
imp 2458 92
imp 2239 1418
imp 1014 2258
all 2461
all 2462
imp 2463 1049
imp 2464 92
imp 2465 92
imp 265 2466
imp 2467 92
imp 2468 92
all 2469
imp 2470 92
imp 2471 92
all 2472
imp 2473 92
imp 2474 1591
imp 2475 92
imp 2476 92
all 2477
imp 2478 92
imp 2479 2325
imp 2480 92
imp 2481 92
imp 1575 2482
imp 2483 92
imp 2484 92
imp 2460 2485
imp 2486 92
imp 2487 92
all 2488
imp 2489 92
= 17 8
imp 2490 2491
imp 2459 2492
imp 2437 2493
all 2494
all 2495
all 2496
imp 210 2497
imp 2415 2498
imp 2209 2499
all 2500
all 2501
all 2502
= 62 609
imp 2504 92
all 2505
imp 2506 92
= 1 602
imp 1689 2508
imp 2507 2509
all 2510
imp 2511 92
imp 1555 2512
imp 2513 92
imp 2514 2437
imp 2514 92
imp 2516 1236
imp 2517 92
imp 2515 2518
imp 2519 92
imp 2514 2459
imp 2516 1418
imp 2522 92
imp 2521 2523
imp 2524 92
imp 2514 2490
imp 2516 209
imp 2527 92
imp 2526 2528
imp 2529 92
imp 2530 2491
imp 2525 2531
imp 2520 2532
all 2533
all 2534
all 2535
imp 210 2536
imp 2415 2537
all 2538
all 2539
all 2540
imp 1496 92
all 2542
imp 2543 92
imp 2544 209
all 2545
all 2546
imp 1696 2544
imp 2548 1700
imp 2549 92
imp 2550 209
all 2551
all 2552
* 5 0
s 2554
+ 2555 1
= 2556 291
imp 2557 92
all 2558
imp 2559 92
+ 296 2554
= 145 2561
imp 2562 92
all 2563
imp 2564 92
imp 2565 92
imp 2560 2566
imp 2567 92
imp 284 2568
imp 883 2569
all 2570
all 2571
imp 2572 999
imp 2573 92
imp 2574 92
imp 265 2575
imp 2576 92
imp 2577 92
all 2578
imp 2579 92
imp 2580 92
all 2581
imp 2582 92
imp 2583 209
all 2584
all 2585
imp 1271 1085
imp 2587 92
imp 2588 92
imp 265 2589
imp 2590 92
imp 2591 92
all 2592
imp 2593 92
imp 2594 92
all 2595
imp 2596 92
= 1 285
imp 1689 2598
imp 2121 2599
all 2600
imp 2601 92
imp 1251 2602
imp 2603 92
imp 1589 1421
imp 2605 92
imp 2606 92
all 2607
imp 2608 92
imp 1237 1601
imp 1555 2610
imp 2611 92
imp 2609 2612
imp 2613 92
imp 2614 92
imp 1420 2615
imp 2616 92
imp 2617 92
imp 1574 2618
imp 2619 92
imp 2620 92
all 2621
imp 2622 92
imp 2604 2623
imp 2604 92
imp 2625 209
imp 2626 92
imp 2624 2627
imp 2628 92
= 1 2141
imp 2629 2630
imp 2597 2631
all 2632
all 2633
all 2634
imp 1757 2635
all 2636
all 2637
all 2638
imp 209 1418
= 55 5
imp 2641 92
imp 1060 2642
imp 2643 92
imp 2644 92
all 2645
imp 2646 92
= 344 54
imp 2648 92
all 2649
imp 2650 92
imp 2651 92
imp 210 2652
imp 1483 2653
imp 2654 92
imp 2647 2655
imp 2656 92
imp 2657 92
imp 2640 2658
imp 2659 92
imp 2660 92
imp 1470 2661
imp 2662 92
imp 878 2663
imp 1483 2664
all 2665
all 2666
all 2667
imp 1351 1418
imp 1282 1421
imp 2670 92
imp 2671 92
all 2672
imp 2673 92
imp 1237 1291
imp 1251 2675
imp 2676 92
imp 2674 2677
imp 2678 92
imp 2679 92
imp 1420 2680
imp 2681 92
imp 2682 92
imp 2669 2683
imp 2684 92
imp 2685 92
all 2686
imp 2687 92
imp 2688 1690
imp 1096 2689
all 2690
all 2691
imp 1688 2692
all 2693
all 2694
= 187 54
imp 2696 92
all 2697
imp 2698 92
imp 2699 305
all 2700
all 2701
* 249 5
s 2703
= 755 2704
imp 2705 92
all 2706
imp 2707 92
* 1 2704
+ 2709 130
= 17 2710
imp 2711 92
all 2712
imp 2713 92
imp 2714 92
imp 2708 2715
imp 2716 92
imp 2717 92
imp 2702 2718
imp 2719 92
imp 2720 92
imp 265 2721
imp 2722 92
imp 2723 92
all 2724
imp 2725 92
imp 2726 92
all 2727
imp 2728 92
all 2729
= 250 5
imp 2731 92
all 2732
imp 2733 92
imp 1060 1421
imp 2735 92
imp 2736 92
all 2737
imp 2738 92
imp 1237 1485
imp 1483 2740
imp 2741 92
imp 2739 2742
imp 2743 92
imp 2744 92
imp 1420 2745
imp 2746 92
imp 2747 92
imp 1470 2748
imp 2749 92
imp 2750 92
all 2751
imp 2752 92
imp 2753 983
all 2754
imp 2734 2755
all 2756
= 1 5
imp 1689 2758
imp 374 2759
all 2760
imp 2761 92
imp 2734 2762
imp 2763 92
imp 1696 2753
imp 2765 1700
imp 2766 92
imp 2767 983
all 2768
imp 2764 2769
all 2770
imp 930 122
imp 2154 92
imp 2772 2773
imp 2774 92
imp 2764 2775
imp 1696 2776
all 2777
all 2778
imp 2764 92
imp 1757 209
all 2781
imp 2780 2782
all 2783
all 2784
imp 1757 335
all 2786
imp 2787 2764
all 2788
all 2789
imp 374 92
imp 2791 2782
all 2792
all 2793
imp 2787 374
all 2795
all 2796
imp 1757 210
all 2798
imp 2799 374
all 2800
all 2801
imp 2799 122
imp 1696 2803
all 2804
all 2805
imp 1381 1735
imp 2807 92
imp 2808 92
all 2809
imp 2810 92
imp 1390 1291
imp 1251 2812
imp 2813 92
imp 2811 2814
imp 2815 92
imp 2816 92
imp 1354 2817
imp 2818 92
imp 2819 92
imp 1352 2820
imp 2821 92
imp 2822 92
all 2823
imp 2824 92
imp 1282 1735
imp 2826 92
imp 2827 92
all 2828
imp 2829 92
imp 2830 2814
imp 2831 92
imp 2832 92
imp 1733 2833
imp 2834 92
imp 2835 92
imp 2669 2836
imp 2837 92
imp 2838 92
all 2839
imp 2840 92
imp 2841 122
imp 2825 2842
all 2843
all 2844
all 2845
all 2846
imp 1417 1236
imp 1186 1370
imp 2849 92
imp 2850 92
imp 265 2851
imp 2852 92
imp 2853 92
all 2854
imp 2855 92
imp 2856 92
all 2857
imp 2858 92
imp 2859 1591
imp 2860 92
imp 2861 92
all 2862
imp 2863 92
imp 1556 1436
imp 1430 2865
imp 2866 92
imp 2864 2867
imp 2868 92
imp 2869 92
imp 2298 2870
imp 2871 92
imp 2872 92
imp 2848 2873
imp 2874 92
imp 2875 92
all 2876
imp 2877 92
imp 2209 2878
imp 2209 92
imp 2880 1418
imp 2881 92
imp 2879 2882
imp 2883 92
imp 1227 1591
imp 2885 92
imp 2886 92
all 2887
imp 2888 92
imp 2889 2867
imp 2890 92
imp 2891 92
imp 1575 2892
imp 2893 92
imp 2894 92
imp 1419 2895
imp 2896 92
imp 2897 92
all 2898
imp 2899 92
imp 2209 2900
imp 2880 209
imp 2902 92
imp 2901 2903
imp 2904 92
imp 2905 122
imp 2884 2906
all 2907
all 2908
all 2909
all 2910
imp 2065 983
imp 2065 92
imp 2913 209
imp 2914 92
imp 2912 2915
imp 2916 92
imp 1757 2917
all 2918
all 2919
imp 2764 2920
all 2921
= 5 145
imp 2923 1802
imp 2923 92
imp 2925 209
imp 2926 92
imp 2924 2927
imp 2928 92
imp 1757 2929
all 2930
all 2931
imp 878 2932
imp 2209 2933
all 2934
all 2935
all 2936
v n13
= 652 2938
imp 2939 92
all 2940
imp 2941 92
* 651 1514
s 2943
= 755 2944
imp 2945 92
all 2946
imp 2947 92
* 1 2944
+ 2949 130
= 2242 2950
imp 2951 92
all 2952
imp 2953 92
imp 2954 92
imp 2948 2955
imp 2956 92
* 651 813
s 2958
= 187 2959
imp 2960 92
all 2961
imp 2962 92
* 1 2959
+ 2964 17
= 1252 2965
imp 2966 92
all 2967
imp 2968 92
imp 2969 92
imp 2963 2970
imp 2971 92
* 651 609
s 2973
= 7 2974
imp 2975 92
all 2976
imp 2977 92
* 1 2974
+ 2979 5
= 780 2980
imp 2981 92
all 2982
imp 2983 92
imp 2984 92
imp 2978 2985
imp 2986 92
imp 331 922
imp 2988 92
imp 2989 92
imp 2209 2990
imp 2991 92
imp 2987 2992
imp 2972 2993
imp 2957 2994
imp 2942 2995
all 2996
all 2997
all 2998
all 2999
= 755 2938
imp 3001 92
all 3002
imp 3003 92
= 187 2944
imp 3005 92
all 3006
imp 3007 92
+ 2949 17
= 2242 3009
imp 3010 92
all 3011
imp 3012 92
imp 3013 92
imp 3008 3014
imp 3015 92
* 389 1514
s 3017
= 7 3018
imp 3019 92
all 3020
imp 3021 92
* 1 3018
+ 3023 5
= 2242 3024
imp 3025 92
all 3026
imp 3027 92
imp 3028 92
imp 3022 3029
imp 3030 92
= 130 17
imp 122 3032
imp 3031 3033
imp 3016 3034
imp 3004 3035
imp 2942 3036
all 3037
all 3038
all 3039
all 3040
= 755 2974
imp 3042 92
all 3043
imp 3044 92
+ 2979 130
= 780 3046
imp 3047 92
all 3048
imp 3049 92
imp 3050 92
imp 3045 3051
imp 3052 92
* 651 285
s 3054
= 187 3055
imp 3056 92
all 3057
imp 3058 92
* 1 3055
+ 3060 17
= 602 3061
imp 3062 92
all 3063
imp 3064 92
imp 3065 92
imp 3059 3066
imp 3067 92
* 890 285
s 3069
= 7 3070
imp 3071 92
all 3072
imp 3073 92
* 1 3070
+ 3075 5
= 602 3076
imp 3077 92
all 3078
imp 3079 92
imp 3080 92
imp 3074 3081
imp 3082 92
* 5 17
= 1 3084
imp 3083 3085
imp 3068 3086
imp 3053 3087
imp 2942 3088
all 3089
all 3090
all 3091
all 3092
= 25 1514
imp 3094 92
all 3095
imp 3096 92
* 186 2938
s 3098
= 652 3099
imp 3100 92
all 3101
imp 3102 92
v n14
* 1 3099
+ 3105 145
= 3104 3106
imp 3107 92
all 3108
imp 3109 92
imp 3110 92
imp 3103 3111
imp 3112 92
* 186 1514
s 3114
= 7 3115
imp 3116 92
all 3117
imp 3118 92
* 1 3115
+ 3120 5
= 2242 3121
imp 3122 92
all 3123
imp 3124 92
imp 3125 92
imp 3119 3126
imp 3127 92
imp 3128 2028
imp 3113 3129
imp 773 3130
all 3131
all 3132
* 6 2242
s 3134
= 755 3135
imp 3136 92
all 3137
imp 3138 92
* 1 3135
+ 3140 130
= 2938 3141
imp 3142 92
all 3143
imp 3144 92
imp 3145 92
imp 3139 3146
imp 3147 92
imp 3148 92
imp 2022 3149
imp 3150 92
imp 3151 92
all 3152
imp 3153 92
imp 3154 92
imp 3155 209
imp 3156 92
imp 3133 3157
imp 3158 92
imp 1757 3159
all 3160
all 3161
imp 3162 92
imp 210 3163
imp 3164 92
imp 284 3165
imp 3097 3166
all 3167
all 3168
imp 3093 3169
imp 265 3170
imp 3041 3171
imp 3000 3172
all 3173
all 3174
all 3175
all 3176
all 3177
all 3178
all 3179
all 3180
all 3181
v n16
= 652 3183
imp 3184 92
all 3185
imp 3186 92
* 651 3104
s 3188
= 755 3189
imp 3190 92
all 3191
imp 3192 92
v n15
* 1 3189
+ 3195 130
= 3194 3196
imp 3197 92
all 3198
imp 3199 92
imp 3200 92
imp 3193 3201
imp 3202 92
* 651 2242
s 3204
= 187 3205
imp 3206 92
all 3207
imp 3208 92
* 1 3205
+ 3210 17
= 2938 3211
imp 3212 92
all 3213
imp 3214 92
imp 3215 92
imp 3209 3216
imp 3217 92
* 651 1252
s 3219
= 7 3220
imp 3221 92
all 3222
imp 3223 92
* 1 3220
+ 3225 5
= 1514 3226
imp 3227 92
all 3228
imp 3229 92
imp 3230 92
imp 3224 3231
imp 3232 92
imp 3233 2992
imp 3218 3234
imp 3203 3235
imp 3187 3236
all 3237
all 3238
all 3239
all 3240
= 755 3183
imp 3242 92
all 3243
imp 3244 92
= 187 3189
imp 3246 92
all 3247
imp 3248 92
+ 3195 17
= 3194 3250
imp 3251 92
all 3252
imp 3253 92
imp 3254 92
imp 3249 3255
imp 3256 92
* 389 3104
s 3258
= 7 3259
imp 3260 92
all 3261
imp 3262 92
* 1 3259
+ 3264 5
= 3194 3265
imp 3266 92
all 3267
imp 3268 92
imp 3269 92
imp 3263 3270
imp 3271 92
imp 3272 3033
imp 3257 3273
imp 3245 3274
imp 3187 3275
all 3276
all 3277
all 3278
all 3279
* 54 145
s 3281
= 250 3282
imp 3283 92
all 3284
imp 3285 92
* 1 3282
+ 3287 54
= 285 3288
imp 3289 92
all 3290
imp 3291 92
imp 3292 92
imp 3286 3293
imp 3294 92
= 755 3220
imp 3296 92
all 3297
imp 3298 92
+ 3225 130
= 1514 3300
imp 3301 92
all 3302
imp 3303 92
imp 3304 92
imp 3299 3305
imp 3306 92
* 651 780
s 3308
= 187 3309
imp 3310 92
all 3311
imp 3312 92
* 1 3309
+ 3314 17
= 813 3315
imp 3316 92
all 3317
imp 3318 92
imp 3319 92
imp 3313 3320
imp 3321 92
* 890 780
s 3323
= 7 3324
imp 3325 92
all 3326
imp 3327 92
* 1 3324
+ 3329 5
= 813 3330
imp 3331 92
all 3332
imp 3333 92
imp 3334 92
imp 3328 3335
imp 3336 92
imp 3337 3085
imp 3322 3338
imp 3307 3339
imp 3187 3340
all 3341
all 3342
all 3343
all 3344
s 2242
* 3346 145
s 3347
= 755 3348
imp 3349 92
all 3350
imp 3351 92
* 1 3348
+ 3353 130
= 285 3354
imp 3355 92
all 3356
imp 3357 92
imp 3358 92
imp 3352 3359
imp 3360 92
= 187 3104
imp 3362 92
all 3363
imp 3364 92
* 186 2242
s 3366
= 652 3367
imp 3368 92
all 3369
imp 3370 92
* 1 3367
+ 3372 145
= 2938 3373
imp 3374 92
all 3375
imp 3376 92
imp 3377 92
imp 3371 3378
imp 3379 92
* 186 1252
s 3381
= 7 3382
imp 3383 92
all 3384
imp 3385 92
* 1 3382
+ 3387 5
= 1514 3388
imp 3389 92
all 3390
imp 3391 92
imp 3392 92
imp 3386 3393
imp 3394 92
imp 3395 2028
imp 3380 3396
imp 3365 3397
all 3398
all 3399
= 7 2938
imp 3401 92
all 3402
imp 3403 92
* 6 1514
s 3405
= 755 3406
imp 3407 92
all 3408
imp 3409 92
* 1 3406
+ 3411 130
= 2242 3412
imp 3413 92
all 3414
imp 3415 92
imp 3416 92
imp 3410 3417
imp 3418 92
imp 3419 92
imp 3404 3420
imp 3421 92
imp 3422 92
all 3423
imp 3424 92
imp 3425 92
imp 3426 209
imp 3427 92
imp 3400 3428
imp 3429 92
imp 1757 3430
imp 3361 3431
imp 3345 3432
imp 3295 3433
imp 3280 3434
imp 3241 3435
all 3436
all 3437
all 3438
all 3439
all 3440
all 3441
all 3442
all 3443
all 3444
all 3445
all 3446
all 3447
imp 806 92
imp 3448 3449
imp 3450 92
hyp
mp 926 3452 3452
mp 3448 3452 3452
mp 806 3454 3452
intro 3455
mp 3451 3453 3456
intro 3457
intro 3458
= 187 3194
imp 3460 92
all 3461
imp 3462 92
+ 653 1
= 3464 3099
imp 3465 92
all 3466
imp 3467 92
+ 3105 285
= 3104 3469
imp 3470 92
all 3471
imp 3472 92
imp 3473 92
imp 3468 3474
imp 3475 92
imp 3476 3129
imp 3463 3477
all 3478
all 3479
= 7 3104
imp 3481 92
all 3482
imp 3483 92
= 652 3135
imp 3485 92
all 3486
imp 3487 92
+ 3140 145
= 2938 3489
imp 3490 92
all 3491
imp 3492 92
imp 3493 92
imp 3488 3494
imp 3495 92
imp 3496 92
imp 3484 3497
imp 3498 92
imp 3499 92
all 3500
imp 3501 92
imp 3502 92
imp 3503 209
imp 3504 92
imp 3480 3505
imp 3506 92
imp 2905 3507
imp 2233 1418
imp 1060 2440
imp 3510 92
imp 3511 92
all 3512
imp 3513 92
imp 2234 1485
imp 1483 3515
imp 3516 92
imp 3514 3517
imp 3518 92
imp 3519 92
imp 3509 3520
imp 3521 92
imp 3522 92
imp 1470 3523
imp 3524 92
imp 3525 92
all 3526
imp 3527 92
imp 1696 3528
imp 3529 1700
imp 3530 92
= 187 3183
imp 3532 92
all 3533
imp 3534 92
* 186 3104
s 3536
= 652 3537
imp 3538 92
all 3539
imp 3540 92
* 1 3537
+ 3542 145
= 3194 3543
imp 3544 92
all 3545
imp 3546 92
imp 3547 92
imp 3541 3548
imp 3549 92
= 7 3367
imp 3551 92
all 3552
imp 3553 92
+ 3372 5
= 2938 3555
imp 3556 92
all 3557
imp 3558 92
imp 3559 92
imp 3554 3560
imp 3561 92
imp 3562 2028
imp 3550 3563
imp 3535 3564
all 3565
all 3566
= 7 3194
imp 3568 92
all 3569
imp 3570 92
* 6 2938
s 3572
= 755 3573
imp 3574 92
all 3575
imp 3576 92
* 1 3573
+ 3578 130
= 3104 3579
imp 3580 92
all 3581
imp 3582 92
imp 3583 92
imp 3577 3584
imp 3585 92
imp 3586 92
imp 3571 3587
imp 3588 92
imp 3589 92
all 3590
imp 3591 92
imp 3592 92
imp 3593 209
imp 3594 92
imp 3567 3595
imp 3596 92
imp 3531 3597
all 3598
all 3599
imp 3600 92
imp 1237 3601
+ 2242 1
= 3603 2242
imp 3604 92
all 3605
imp 3606 92
+ 2938 1
= 3608 2938
imp 3609 92
all 3610
imp 3611 92
s 2938
* 3613 285
s 3614
= 7 3615
imp 3616 92
all 3617
imp 3618 92
* 1 3615
+ 3620 5
= 602 3621
imp 3622 92
all 3623
imp 3624 92
imp 3625 92
imp 3619 3626
imp 3627 92
v n17
= 187 3629
imp 3630 92
all 3631
imp 3632 92
* 186 3194
s 3634
= 652 3635
imp 3636 92
all 3637
imp 3638 92
* 1 3635
+ 3640 145
= 3183 3641
imp 3642 92
all 3643
imp 3644 92
imp 3645 92
imp 3639 3646
imp 3647 92
= 7 3099
imp 3649 92
all 3650
imp 3651 92
+ 3105 5
= 3104 3653
imp 3654 92
all 3655
imp 3656 92
imp 3657 92
imp 3652 3658
imp 3659 92
imp 3660 2028
imp 3648 3661
imp 3633 3662
all 3663
all 3664
= 7 3183
imp 3666 92
all 3667
imp 3668 92
* 6 3104
s 3670
= 755 3671
imp 3672 92
all 3673
imp 3674 92
* 1 3671
+ 3676 130
= 3194 3677
imp 3678 92
all 3679
imp 3680 92
imp 3681 92
imp 3675 3682
imp 3683 92
imp 3684 92
imp 3669 3685
imp 3686 92
imp 3687 92
all 3688
imp 3689 92
imp 3690 92
imp 3691 209
imp 3692 92
imp 3665 3693
imp 3694 92
imp 1757 3695
all 3696
all 3697
imp 3698 92
imp 210 3699
imp 3700 92
imp 3628 3701
imp 3612 3702
= 25 3104
imp 3704 92
all 3705
imp 3706 92
* 186 3183
s 3708
= 652 3709
imp 3710 92
all 3711
imp 3712 92
* 1 3709
+ 3714 145
= 3629 3715
imp 3716 92
all 3717
imp 3718 92
imp 3719 92
imp 3713 3720
imp 3721 92
= 7 3537
imp 3723 92
all 3724
imp 3725 92
+ 3542 5
= 3194 3727
imp 3728 92
all 3729
imp 3730 92
imp 3731 92
imp 3726 3732
imp 3733 92
imp 3734 2028
imp 3722 3735
imp 773 3736
all 3737
all 3738
* 6 3194
s 3740
= 755 3741
imp 3742 92
all 3743
imp 3744 92
* 1 3741
+ 3746 130
= 3183 3747
imp 3748 92
all 3749
imp 3750 92
imp 3751 92
imp 3745 3752
imp 3753 92
imp 3754 92
imp 2022 3755
imp 3756 92
imp 3757 92
all 3758
imp 3759 92
imp 3760 92
imp 3761 209
imp 3762 92
imp 3739 3763
imp 3764 92
imp 1757 3765
all 3766
all 3767
imp 3768 92
imp 210 3769
imp 3770 92
imp 618 3771
imp 3707 3772
all 3773
= 652 3629
imp 3775 92
all 3776
imp 3777 92
* 651 3194
s 3779
= 755 3780
imp 3781 92
all 3782
imp 3783 92
* 1 3780
+ 3785 130
= 3183 3786
imp 3787 92
all 3788
imp 3789 92
imp 3790 92
imp 3784 3791
imp 3792 92
* 651 2938
s 3794
= 187 3795
imp 3796 92
all 3797
imp 3798 92
* 1 3795
+ 3800 17
= 3104 3801
imp 3802 92
all 3803
imp 3804 92
imp 3805 92
imp 3799 3806
imp 3807 92
= 7 2944
imp 3809 92
all 3810
imp 3811 92
+ 2949 5
= 2242 3813
imp 3814 92
all 3815
imp 3816 92
imp 3817 92
imp 3812 3818
imp 3819 92
imp 3820 2992
imp 3808 3821
imp 3793 3822
imp 3778 3823
all 3824
all 3825
all 3826
all 3827
= 755 3629
imp 3829 92
all 3830
imp 3831 92
= 187 3780
imp 3833 92
all 3834
imp 3835 92
+ 3785 17
= 3183 3837
imp 3838 92
all 3839
imp 3840 92
imp 3841 92
imp 3836 3842
imp 3843 92
* 389 3194
s 3845
= 7 3846
imp 3847 92
all 3848
imp 3849 92
* 1 3846
+ 3851 5
= 3183 3852
imp 3853 92
all 3854
imp 3855 92
imp 3856 92
imp 3850 3857
imp 3858 92
imp 3859 3033
imp 3844 3860
imp 3832 3861
imp 3778 3862
all 3863
all 3864
all 3865
all 3866
= 602 258
imp 3868 92
all 3869
imp 3870 92
imp 3871 92
imp 256 3872
imp 3873 92
= 1252 3061
imp 3875 92
all 3876
imp 3877 92
imp 3878 92
imp 3059 3879
imp 3880 92
= 1252 3076
imp 3882 92
all 3883
imp 3884 92
imp 3885 92
imp 3074 3886
imp 3887 92
imp 3888 3085
imp 3881 3889
imp 2957 3890
imp 3778 3891
all 3892
all 3893
all 3894
all 3895
= 25 3194
imp 3897 92
all 3898
imp 3899 92
= 780 277
imp 3901 92
all 3902
imp 3903 92
imp 3904 92
imp 275 3905
imp 3906 92
* 186 3629
s 3908
= 652 3909
imp 3910 92
all 3911
imp 3912 92
v n18
* 1 3909
+ 3915 145
= 3914 3916
imp 3917 92
all 3918
imp 3919 92
imp 3920 92
imp 3913 3921
imp 3922 92
= 7 3635
imp 3924 92
all 3925
imp 3926 92
+ 3640 5
= 3183 3928
imp 3929 92
all 3930
imp 3931 92
imp 3932 92
imp 3927 3933
imp 3934 92
imp 3935 2028
imp 3923 3936
imp 773 3937
all 3938
all 3939
* 6 3183
s 3941
= 755 3942
imp 3943 92
all 3944
imp 3945 92
* 1 3942
+ 3947 130
= 3629 3948
imp 3949 92
all 3950
imp 3951 92
imp 3952 92
imp 3946 3953
imp 3954 92
imp 3955 92
imp 2022 3956
imp 3957 92
imp 3958 92
all 3959
imp 3960 92
imp 3961 92
imp 3962 209
imp 3963 92
imp 3940 3964
imp 3965 92
imp 1757 3966
all 3967
all 3968
imp 3969 92
imp 210 3970
imp 3971 92
imp 3907 3972
imp 3900 3973
all 3974
all 3975
imp 3896 3976
imp 3874 3977
imp 3867 3978
imp 3828 3979
= 652 3914
imp 3981 92
all 3982
imp 3983 92
* 651 3183
s 3985
= 755 3986
imp 3987 92
all 3988
imp 3989 92
* 1 3986
+ 3991 130
= 3629 3992
imp 3993 92
all 3994
imp 3995 92
imp 3996 92
imp 3990 3997
imp 3998 92
= 7 3205
imp 4000 92
all 4001
imp 4002 92
+ 3210 5
= 2938 4004
imp 4005 92
all 4006
imp 4007 92
imp 4008 92
imp 4003 4009
imp 4010 92
imp 4011 2992
imp 3257 4012
imp 3999 4013
imp 3984 4014
all 4015
all 4016
all 4017
all 4018
= 755 3914
imp 4020 92
all 4021
imp 4022 92
= 187 3986
imp 4024 92
all 4025
imp 4026 92
+ 3991 17
= 3629 4028
imp 4029 92
all 4030
imp 4031 92
imp 4032 92
imp 4027 4033
imp 4034 92
* 389 3183
s 4036
= 7 4037
imp 4038 92
all 4039
imp 4040 92
* 1 4037
+ 4042 5
= 3629 4043
imp 4044 92
all 4045
imp 4046 92
imp 4047 92
imp 4041 4048
imp 4049 92
imp 4050 3033
imp 4035 4051
imp 4023 4052
imp 3984 4053
all 4054
all 4055
all 4056
all 4057
= 755 3205
imp 4059 92
all 4060
imp 4061 92
+ 3210 130
= 2938 4063
imp 4064 92
all 4065
imp 4066 92
imp 4067 92
imp 4062 4068
imp 4069 92
imp 4070 3087
imp 3984 4071
all 4072
all 4073
all 4074
all 4075
= 25 3183
imp 4077 92
all 4078
imp 4079 92
* 186 3914
s 4081
= 652 4082
imp 4083 92
all 4084
imp 4085 92
v n19
* 1 4082
+ 4088 145
= 4087 4089
imp 4090 92
all 4091
imp 4092 92
imp 4093 92
imp 4086 4094
imp 4095 92
= 7 3709
imp 4097 92
all 4098
imp 4099 92
+ 3714 5
= 3629 4101
imp 4102 92
all 4103
imp 4104 92
imp 4105 92
imp 4100 4106
imp 4107 92
imp 4108 2028
imp 4096 4109
imp 773 4110
all 4111
all 4112
* 6 3629
s 4114
= 755 4115
imp 4116 92
all 4117
imp 4118 92
* 1 4115
+ 4120 130
= 3914 4121
imp 4122 92
all 4123
imp 4124 92
imp 4125 92
imp 4119 4126
imp 4127 92
imp 4128 92
imp 2022 4129
imp 4130 92
imp 4131 92
all 4132
imp 4133 92
imp 4134 92
imp 4135 209
imp 4136 92
imp 4113 4137
imp 4138 92
imp 1757 4139
all 4140
all 4141
imp 4142 92
imp 210 4143
imp 4144 92
imp 284 4145
imp 4080 4146
all 4147
all 4148
imp 4076 4149
imp 265 4150
imp 4058 4151
imp 4019 4152
all 4153
= 652 4087
imp 4155 92
all 4156
imp 4157 92
* 651 3629
s 4159
= 755 4160
imp 4161 92
all 4162
imp 4163 92
* 1 4160
+ 4165 130
= 3914 4166
imp 4167 92
all 4168
imp 4169 92
imp 4170 92
imp 4164 4171
imp 4172 92
= 3104 2980
imp 4174 92
all 4175
imp 4176 92
imp 4177 92
imp 2978 4178
imp 4179 92
imp 4180 2992
imp 3844 4181
imp 4173 4182
imp 4158 4183
all 4184
all 4185
all 4186
all 4187
= 755 4087
imp 4189 92
all 4190
imp 4191 92
= 187 4160
imp 4193 92
all 4194
imp 4195 92
+ 4165 17
= 3914 4197
imp 4198 92
all 4199
imp 4200 92
imp 4201 92
imp 4196 4202
imp 4203 92
* 389 3629
s 4205
= 7 4206
imp 4207 92
all 4208
imp 4209 92
* 1 4206
+ 4211 5
= 3914 4212
imp 4213 92
all 4214
imp 4215 92
imp 4216 92
imp 4210 4217
imp 4218 92
imp 4219 3033
imp 4204 4220
imp 4192 4221
imp 4158 4222
all 4223
all 4224
all 4225
all 4226
= 3104 3046
imp 4228 92
all 4229
imp 4230 92
imp 4231 92
imp 3045 4232
imp 4233 92
imp 4234 3087
imp 4158 4235
all 4236
all 4237
all 4238
all 4239
= 25 3629
imp 4241 92
all 4242
imp 4243 92
* 186 4087
s 4245
= 652 4246
imp 4247 92
all 4248
imp 4249 92
v n20
* 1 4246
+ 4252 145
= 4251 4253
imp 4254 92
all 4255
imp 4256 92
imp 4257 92
imp 4250 4258
imp 4259 92
= 7 3909
imp 4261 92
all 4262
imp 4263 92
+ 3915 5
= 3914 4265
imp 4266 92
all 4267
imp 4268 92
imp 4269 92
imp 4264 4270
imp 4271 92
imp 4272 2028
imp 4260 4273
imp 773 4274
all 4275
all 4276
* 6 3914
s 4278
= 755 4279
imp 4280 92
all 4281
imp 4282 92
* 1 4279
+ 4284 130
= 4087 4285
imp 4286 92
all 4287
imp 4288 92
imp 4289 92
imp 4283 4290
imp 4291 92
imp 4292 92
imp 2022 4293
imp 4294 92
imp 4295 92
all 4296
imp 4297 92
imp 4298 92
imp 4299 209
imp 4300 92
imp 4277 4301
imp 4302 92
imp 1757 4303
all 4304
all 4305
imp 4306 92
imp 210 4307
imp 4308 92
imp 284 4309
imp 4244 4310
all 4311
all 4312
imp 4240 4313
imp 265 4314
imp 4227 4315
imp 4188 4316
all 4317
all 4318
= 652 4251
imp 4320 92
all 4321
imp 4322 92
* 651 3914
s 4324
= 755 4325
imp 4326 92
all 4327
imp 4328 92
* 1 4325
+ 4330 130
= 4087 4331
imp 4332 92
all 4333
imp 4334 92
imp 4335 92
imp 4329 4336
imp 4337 92
imp 4035 2993
imp 4338 4339
imp 4323 4340
all 4341
all 4342
all 4343
all 4344
= 755 4251
imp 4346 92
all 4347
imp 4348 92
= 187 4325
imp 4350 92
all 4351
imp 4352 92
+ 4330 17
= 4087 4354
imp 4355 92
all 4356
imp 4357 92
imp 4358 92
imp 4353 4359
imp 4360 92
* 389 3914
s 4362
= 7 4363
imp 4364 92
all 4365
imp 4366 92
* 1 4363
+ 4368 5
= 4087 4369
imp 4370 92
all 4371
imp 4372 92
imp 4373 92
imp 4367 4374
imp 4375 92
imp 4376 3033
imp 4361 4377
imp 4349 4378
imp 4323 4379
all 4380
all 4381
all 4382
all 4383
imp 4323 3088
all 4385
all 4386
all 4387
all 4388
= 25 3914
imp 4390 92
all 4391
imp 4392 92
* 186 4251
s 4394
= 652 4395
imp 4396 92
all 4397
imp 4398 92
v n21
* 1 4395
+ 4401 145
= 4400 4402
imp 4403 92
all 4404
imp 4405 92
imp 4406 92
imp 4399 4407
imp 4408 92
= 7 4082
imp 4410 92
all 4411
imp 4412 92
+ 4088 5
= 4087 4414
imp 4415 92
all 4416
imp 4417 92
imp 4418 92
imp 4413 4419
imp 4420 92
imp 4421 2028
imp 4409 4422
imp 773 4423
all 4424
all 4425
* 6 4087
s 4427
= 755 4428
imp 4429 92
all 4430
imp 4431 92
* 1 4428
+ 4433 130
= 4251 4434
imp 4435 92
all 4436
imp 4437 92
imp 4438 92
imp 4432 4439
imp 4440 92
imp 4441 92
imp 2022 4442
imp 4443 92
imp 4444 92
all 4445
imp 4446 92
imp 4447 92
imp 4448 209
imp 4449 92
imp 4426 4450
imp 4451 92
imp 1757 4452
all 4453
all 4454
imp 4455 92
imp 210 4456
imp 4457 92
imp 284 4458
imp 4393 4459
all 4460
all 4461
imp 4389 4462
imp 265 4463
imp 4384 4464
imp 4345 4465
all 4466
all 4467
all 4468
= 652 4400
imp 4470 92
all 4471
imp 4472 92
* 651 4087
s 4474
= 755 4475
imp 4476 92
all 4477
imp 4478 92
* 1 4475
+ 4480 130
= 4251 4481
imp 4482 92
all 4483
imp 4484 92
imp 4485 92
imp 4479 4486
imp 4487 92
= 3914 2965
imp 4489 92
all 4490
imp 4491 92
imp 4492 92
imp 2963 4493
imp 4494 92
imp 4495 2993
imp 4488 4496
imp 4473 4497
all 4498
all 4499
all 4500
all 4501
= 755 4400
imp 4503 92
all 4504
imp 4505 92
= 187 4475
imp 4507 92
all 4508
imp 4509 92
+ 4480 17
= 4251 4511
imp 4512 92
all 4513
imp 4514 92
imp 4515 92
imp 4510 4516
imp 4517 92
* 389 4087
s 4519
= 7 4520
imp 4521 92
all 4522
imp 4523 92
* 1 4520
+ 4525 5
= 4251 4526
imp 4527 92
all 4528
imp 4529 92
imp 4530 92
imp 4524 4531
imp 4532 92
imp 4533 3033
imp 4518 4534
imp 4506 4535
imp 4473 4536
all 4537
all 4538
all 4539
all 4540
imp 4473 3088
all 4542
all 4543
all 4544
all 4545
= 25 4087
imp 4547 92
all 4548
imp 4549 92
* 186 4400
s 4551
= 652 4552
imp 4553 92
all 4554
imp 4555 92
v n22
* 1 4552
+ 4558 145
= 4557 4559
imp 4560 92
all 4561
imp 4562 92
imp 4563 92
imp 4556 4564
imp 4565 92
= 4251 3121
imp 4567 92
all 4568
imp 4569 92
imp 4570 92
imp 3119 4571
imp 4572 92
imp 4573 2028
imp 4566 4574
imp 773 4575
all 4576
all 4577
* 6 4251
s 4579
= 755 4580
imp 4581 92
all 4582
imp 4583 92
* 1 4580
+ 4585 130
= 4400 4586
imp 4587 92
all 4588
imp 4589 92
imp 4590 92
imp 4584 4591
imp 4592 92
imp 4593 92
imp 2022 4594
imp 4595 92
imp 4596 92
all 4597
imp 4598 92
imp 4599 92
imp 4600 209
imp 4601 92
imp 4578 4602
imp 4603 92
imp 1757 4604
all 4605
all 4606
imp 4607 92
imp 210 4608
imp 4609 92
imp 284 4610
imp 4550 4611
all 4612
all 4613
imp 4546 4614
imp 265 4615
imp 4541 4616
imp 4502 4617
all 4618
all 4619
all 4620
all 4621
= 652 4557
imp 4623 92
all 4624
imp 4625 92
* 651 4251
s 4627
= 755 4628
imp 4629 92
all 4630
imp 4631 92
* 1 4628
+ 4633 130
= 4400 4634
imp 4635 92
all 4636
imp 4637 92
imp 4638 92
imp 4632 4639
imp 4640 92
imp 4641 2994
imp 4626 4642
all 4643
all 4644
all 4645
all 4646
= 755 4557
imp 4648 92
all 4649
imp 4650 92
= 187 4628
imp 4652 92
all 4653
imp 4654 92
+ 4633 17
= 4400 4656
imp 4657 92
all 4658
imp 4659 92
imp 4660 92
imp 4655 4661
imp 4662 92
* 389 4251
s 4664
= 7 4665
imp 4666 92
all 4667
imp 4668 92
* 1 4665
+ 4670 5
= 4400 4671
imp 4672 92
all 4673
imp 4674 92
imp 4675 92
imp 4669 4676
imp 4677 92
imp 4678 3033
imp 4663 4679
imp 4651 4680
imp 4626 4681
all 4682
all 4683
all 4684
all 4685
imp 4626 3088
all 4687
all 4688
all 4689
all 4690
= 25 4251
imp 4692 92
all 4693
imp 4694 92
* 186 4557
s 4696
= 652 4697
imp 4698 92
all 4699
imp 4700 92
v n23
* 1 4697
+ 4703 145
= 4702 4704
imp 4705 92
all 4706
imp 4707 92
imp 4708 92
imp 4701 4709
imp 4710 92
imp 4711 3129
imp 773 4712
all 4713
all 4714
* 6 4400
s 4716
= 755 4717
imp 4718 92
all 4719
imp 4720 92
* 1 4717
+ 4722 130
= 4557 4723
imp 4724 92
all 4725
imp 4726 92
imp 4727 92
imp 4721 4728
imp 4729 92
imp 4730 92
imp 2022 4731
imp 4732 92
imp 4733 92
all 4734
imp 4735 92
imp 4736 92
imp 4737 209
imp 4738 92
imp 4715 4739
imp 4740 92
imp 1757 4741
all 4742
all 4743
imp 4744 92
imp 210 4745
imp 4746 92
imp 284 4747
imp 4695 4748
all 4749
all 4750
imp 4691 4751
imp 265 4752
imp 4686 4753
imp 4647 4754
all 4755
all 4756
all 4757
all 4758
all 4759
= 652 4702
imp 4761 92
all 4762
imp 4763 92
= 4557 2950
imp 4765 92
all 4766
imp 4767 92
imp 4768 92
imp 2948 4769
imp 4770 92
imp 4771 2994
imp 4764 4772
all 4773
all 4774
all 4775
all 4776
= 755 4702
imp 4778 92
all 4779
imp 4780 92
= 4557 3009
imp 4782 92
all 4783
imp 4784 92
imp 4785 92
imp 3008 4786
imp 4787 92
= 4557 3024
imp 4789 92
all 4790
imp 4791 92
imp 4792 92
imp 3022 4793
imp 4794 92
imp 4795 3033
imp 4788 4796
imp 4781 4797
imp 4764 4798
all 4799
all 4800
all 4801
all 4802
imp 4764 3088
all 4804
all 4805
all 4806
all 4807
= 25 4400
imp 4809 92
all 4810
imp 4811 92
v n24
= 4813 3106
imp 4814 92
all 4815
imp 4816 92
imp 4817 92
imp 3103 4818
imp 4819 92
imp 4820 3129
imp 773 4821
all 4822
all 4823
= 4702 3141
imp 4825 92
all 4826
imp 4827 92
imp 4828 92
imp 3139 4829
imp 4830 92
imp 4831 92
imp 2022 4832
imp 4833 92
imp 4834 92
all 4835
imp 4836 92
imp 4837 92
imp 4838 209
imp 4839 92
imp 4824 4840
imp 4841 92
imp 1757 4842
all 4843
all 4844
imp 4845 92
imp 210 4846
imp 4847 92
imp 284 4848
imp 4812 4849
all 4850
all 4851
imp 4808 4852
imp 265 4853
imp 4803 4854
imp 4777 4855
all 4856
all 4857
all 4858
all 4859
all 4860
all 4861
= 652 4813
imp 4863 92
all 4864
imp 4865 92
imp 4866 2995
all 4867
all 4868
all 4869
all 4870
= 755 4813
imp 4872 92
all 4873
imp 4874 92
imp 4875 3035
imp 4866 4876
all 4877
all 4878
all 4879
all 4880
imp 4866 3088
all 4882
all 4883
all 4884
all 4885
= 25 4557
imp 4887 92
all 4888
imp 4889 92
imp 4890 3166
all 4891
all 4892
imp 4886 4893
imp 265 4894
imp 4881 4895
imp 4871 4896
all 4897
all 4898
all 4899
all 4900
all 4901
all 4902
all 4903
spec 3181 1514 3452
spec 4904 1252 4905
spec 4862 813 4906
spec 4760 780 4907
spec 4622 609 4908
spec 4469 602 4909
spec 4319 285 4910
spec 4154 145 4911
spec 3980 130 4912
mp 3241 4913 3452
mp 3280 4914 3452
mp 3295 4915 3452
mp 3345 4916 3452
spec 3774 1514 4917
spec 3703 17 4918
spec 110 1514 3452
mp 3607 4919 4920
mp 3361 4921 3452
mp 3600 3452 3452
intro 4923
intro 4924
mp 3602 4922 4925
intro 4926
dne 4927
spec 3599 5 4928
spec 3508 1 4929
mp 1757 4930 3452
intro 4931
intro 4932
intro 4933
intro 4934
intro 4935
intro 4936
gen 4937
gen 4938
gen 4939
gen 4940
gen 4941
gen 4942
gen 4943
gen 4944
gen 4945
gen 4946
gen 4947
gen 4948
mp 3448 3459 4949
intro 4950
= 187 1514
imp 4952 92
all 4953
imp 4954 92
= 7 291
imp 4956 92
all 4957
imp 4958 92
+ 296 5
= 145 4960
imp 4961 92
all 4962
imp 4963 92
imp 4964 92
imp 4959 4965
imp 4966 92
imp 883 3130
all 4968
all 4969
= 7 653
imp 4971 92
all 4972
imp 4973 92
imp 4974 3149
imp 4975 92
imp 4976 92
all 4977
imp 4978 92
imp 4979 92
imp 4980 209
imp 4981 92
imp 4970 4982
imp 4983 92
imp 1757 4984
all 4985
all 4986
imp 4987 92
imp 210 4988
imp 4989 92
imp 4967 4990
imp 4955 4991
all 4992
imp 3168 4993
all 4994
= 2 1252
imp 4996 92
all 4997
imp 4998 92
* 54 17
s 5000
= 7 5001
imp 5002 92
all 5003
imp 5004 92
* 1 5001
+ 5006 5
= 130 5007
imp 5008 92
all 5009
imp 5010 92
imp 5011 92
imp 5005 5012
imp 5013 92
imp 269 3397
all 5015
all 5016
= 7 0
imp 5018 92
all 5019
imp 5020 92
imp 5021 3420
imp 5022 92
imp 5023 92
all 5024
imp 5025 92
imp 5026 92
imp 5027 209
imp 5028 92
imp 5017 5029
imp 5030 92
imp 1757 5031
all 5032
all 5033
imp 5034 92
imp 210 5035
imp 5036 92
imp 5014 5037
imp 4999 5038
all 5039
ind 3168
imp 269 3130
all 5042
all 5043
imp 5021 3149
imp 5045 92
imp 5046 92
all 5047
imp 5048 92
imp 5049 92
imp 5050 209
imp 5051 92
imp 5044 5052
imp 5053 92
imp 1757 5054
all 5055
all 5056
imp 5057 92
imp 210 5058
imp 5059 92
= 250 5001
imp 5061 92
all 5062
imp 5063 92
+ 5006 54
= 130 5065
imp 5066 92
all 5067
imp 5068 92
imp 5069 92
imp 5064 5070
imp 5071 92
* 54 130
s 5073
= 187 5074
imp 5075 92
all 5076
imp 5077 92
* 1 5074
+ 5079 17
= 145 5080
imp 5081 92
all 5082
imp 5083 92
imp 5084 92
imp 5078 5085
imp 5086 92
= 7 5074
imp 5088 92
all 5089
imp 5090 92
+ 5079 5
= 145 5092
imp 5093 92
all 5094
imp 5095 92
imp 5096 92
imp 5091 5097
imp 5098 92
imp 5099 122
imp 5087 5100
= 187 3282
imp 5102 92
all 5103
imp 5104 92
+ 3287 17
= 285 5106
imp 5107 92
all 5108
imp 5109 92
imp 5110 92
imp 5105 5111
imp 5112 92
= 7 3282
imp 5114 92
all 5115
imp 5116 92
+ 3287 5
= 285 5118
imp 5119 92
all 5120
imp 5121 92
imp 5122 92
imp 5117 5123
imp 5124 92
imp 5125 122
imp 5113 5126
all 5127
= 187 474
imp 5129 92
all 5130
imp 5131 92
* 1 474
+ 5133 17
= 602 5134
imp 5135 92
all 5136
imp 5137 92
imp 5138 92
imp 5132 5139
imp 5140 92
= 7 474
imp 5142 92
all 5143
imp 5144 92
+ 5133 5
= 602 5146
imp 5147 92
all 5148
imp 5149 92
imp 5150 92
imp 5145 5151
imp 5152 92
imp 5153 122
imp 5141 5154
all 5155
all 5156
= 609 552
imp 5158 92
all 5159
imp 5160 92
imp 5161 92
imp 550 5162
imp 5163 92
= 609 707
imp 5165 92
all 5166
imp 5167 92
imp 5168 92
imp 706 5169
imp 5170 92
imp 5171 122
imp 5164 5172
all 5173
all 5174
all 5175
spec 720 17 3452
spec 5176 5 5177
spec 5157 0 5178
spec 5128 1 5179
spec 5101 54 5180
mp 5014 5181 3452
mp 5072 5182 3452
refl 1
law 5184
subst 2758 1 54 5183 5185
imp 1702 5031
all 5187
all 5188
= 0 54
= 322 54
imp 5191 92
all 5192
imp 5193 92
= 0 1
imp 5195 92
imp 335 5196
spec 207 0 3452
spec 5197 54 5198
spec 326 0 3452
mp 5194 5199 5200
refl 54
law 5202
subst 983 54 0 3452 5203
mp 5190 5201 5204
intro 5205
mp 1667 3452 5206
= 187 17
imp 5208 92
all 5209
imp 5210 92
spec 199 5 3452
= 2 17
imp 5213 92
all 5214
imp 5215 92
= 755 0
imp 5217 92
all 5218
imp 5219 92
= 755 5
imp 5221 92
all 5222
imp 5223 92
imp 115 5224
imp 5220 5225
= 652 17
imp 5227 92
all 5228
imp 5229 92
= 652 5
imp 5231 92
all 5232
imp 5233 92
imp 126 5234
imp 5230 5235
all 5236
spec 143 6 3452
spec 5237 0 5238
spec 5226 5 5239
mp 269 5240 3452
spec 115 5 3452
mp 5216 5241 5242
mp 5211 5212 5243
intro 5244
dne 5245
intro 5246
intro 5247
intro 5248
gen 5249
gen 5250
mp 5017 3452 5251
imp 1227 1661
imp 5253 92
imp 5254 92
all 5255
imp 5256 92
imp 1667 1436
imp 1430 5258
imp 5259 92
imp 5257 5260
imp 5261 92
imp 5262 92
imp 1659 5263
imp 5264 92
imp 5265 92
imp 1419 5266
imp 5267 92
imp 5268 92
all 5269
imp 5270 92
imp 2209 5271
imp 5272 2903
imp 5273 92
imp 5274 209
spec 1704 5 3452
spec 5275 1 5276
mp 1702 5277 3452
intro 5278
mp 5028 5252 5279
intro 5280
intro 5281
gen 5282
gen 5283
mp 5189 5207 5284
intro 5285
subst 5060 54 1 5186 5286
intro 5287
intro 5288
gen 5289
mp 5040 5041 5290
imp 714 92
all 5292
= 7 471
imp 5294 92
all 5295
imp 5296 92
* 1 471
+ 5298 5
= 602 5299
imp 5300 92
all 5301
imp 5302 92
imp 5303 92
imp 5297 5304
imp 5305 92
imp 5306 92
all 5307
imp 5308 92
= 609 277
imp 5310 92
all 5311
imp 5312 92
imp 5313 92
imp 275 5314
imp 5315 92
imp 5316 92
all 5317
imp 5318 92
all 5319
spec 426 130 3452
spec 5320 17 5321
spec 5309 5 5322
imp 1060 1591
imp 5324 92
imp 5325 92
all 5326
imp 5327 92
imp 1556 1485
imp 1483 5329
imp 5330 92
imp 5328 5331
imp 5332 92
imp 5333 92
imp 1575 5334
imp 5335 92
imp 5336 92
imp 1470 5337
imp 5338 92
imp 5339 92
all 5340
imp 5341 92
imp 1696 5342
imp 5343 1700
imp 5344 92
= 187 1299
imp 5346 92
all 5347
imp 5348 92
imp 5349 3564
all 5350
all 5351
= 7 879
imp 5353 92
all 5354
imp 5355 92
imp 5356 3587
imp 5357 92
imp 5358 92
all 5359
imp 5360 92
imp 5361 92
imp 5362 209
imp 5363 92
imp 5352 5364
imp 5365 92
imp 5345 5366
all 5367
all 5368
imp 5369 92
imp 2415 5370
imp 5371 92
imp 3820 92
all 5373
imp 3562 92
all 5375
imp 5376 92
= 3104 277
imp 5378 92
all 5379
imp 5380 92
imp 5381 92
imp 275 5382
imp 5383 92
imp 5384 92
all 5385
imp 5386 92
all 5387
spec 426 1252 3452
spec 5388 813 5389
spec 5377 17 5390
s 780
= 187 5392
imp 5393 92
all 5394
imp 5395 92
imp 5396 3662
all 5397
all 5398
= 7 1299
imp 5400 92
all 5401
imp 5402 92
imp 5403 3685
imp 5404 92
imp 5405 92
all 5406
imp 5407 92
imp 5408 92
imp 5409 209
imp 5410 92
imp 5399 5411
imp 5412 92
imp 3531 5413
all 5414
all 5415
imp 5416 92
imp 1237 5417
imp 5418 92
* 653 1252
s 5420
= 7 5421
imp 5422 92
all 5423
imp 5424 92
* 1 5421
+ 5426 5
= 1514 5427
imp 5428 92
all 5429
imp 5430 92
imp 5431 92
imp 5425 5432
imp 5433 92
imp 5434 92
all 5435
imp 3128 92
all 5437
imp 5438 92
= 2938 277
imp 5440 92
all 5441
imp 5442 92
imp 5443 92
imp 275 5444
imp 5445 92
imp 5446 92
all 5447
imp 5448 92
all 5449
spec 426 813 3452
spec 5450 780 5451
spec 5439 130 5452
= 602 0
imp 5454 1418
= 67 609
imp 5456 92
imp 1060 5457
imp 5458 92
imp 5459 92
all 5460
imp 5461 92
imp 5454 92
imp 5463 1485
imp 1483 5464
imp 5465 92
imp 5462 5466
imp 5467 92
imp 5468 92
imp 5455 5469
imp 5470 92
imp 5471 92
imp 1470 5472
imp 5473 92
imp 5474 92
all 5475
imp 5476 92
imp 1696 5477
imp 5478 1700
imp 5479 92
s 813
= 187 5481
imp 5482 92
all 5483
imp 5484 92
imp 5485 3736
all 5486
all 5487
= 7 5392
imp 5489 92
all 5490
imp 5491 92
imp 5492 3755
imp 5493 92
imp 5494 92
all 5495
imp 5496 92
imp 5497 92
imp 5498 209
imp 5499 92
imp 5488 5500
imp 5501 92
imp 5480 5502
all 5503
all 5504
imp 5505 92
imp 1390 5506
imp 5507 92
* 879 813
s 5509
= 7 5510
imp 5511 92
all 5512
imp 5513 92
* 1 5510
+ 5515 5
= 1252 5516
imp 5517 92
all 5518
imp 5519 92
imp 5520 92
imp 5514 5521
imp 5522 92
imp 5523 92
all 5524
imp 3395 92
all 5526
imp 5527 92
= 2242 277
imp 5529 92
all 5530
imp 5531 92
imp 5532 92
imp 275 5533
imp 5534 92
imp 5535 92
all 5536
imp 5537 92
all 5538
spec 426 780 3452
spec 5539 609 5540
spec 5528 145 5541
= 609 0
imp 5543 1418
= 67 780
imp 5545 92
imp 1060 5546
imp 5547 92
imp 5548 92
all 5549
imp 5550 92
imp 5543 92
imp 5552 1485
imp 1483 5553
imp 5554 92
imp 5551 5555
imp 5556 92
imp 5557 92
imp 5544 5558
imp 5559 92
imp 5560 92
imp 1470 5561
imp 5562 92
imp 5563 92
all 5564
imp 5565 92
imp 1696 5566
imp 5567 1700
imp 5568 92
s 1252
= 187 5570
imp 5571 92
all 5572
imp 5573 92
imp 5574 3937
all 5575
all 5576
= 7 5481
imp 5578 92
all 5579
imp 5580 92
imp 5581 3956
imp 5582 92
imp 5583 92
all 5584
imp 5585 92
imp 5586 92
imp 5587 209
imp 5588 92
imp 5577 5589
imp 5590 92
imp 5569 5591
all 5592
all 5593
imp 5594 92
imp 1556 5595
imp 5596 92
= 187 1252
imp 5598 92
all 5599
imp 5600 92
imp 5601 3937
all 5602
all 5603
= 7 813
imp 5605 92
all 5606
imp 5607 92
imp 5608 3956
imp 5609 92
imp 5610 92
all 5611
imp 5612 92
imp 5613 92
imp 5614 209
imp 5615 92
imp 5604 5616
imp 5617 92
imp 5480 5618
all 5619
all 5620
imp 5621 92
imp 1390 5622
imp 5623 92
= 145 344
refl 145
law 5626
subst 2598 145 344 3452 5627
= 0 344
= 322 1919
imp 5630 92
all 5631
imp 5632 92
spec 5197 344 5198
= 322 285
imp 5635 92
all 5636
imp 5637 92
= 322 1887
imp 5639 92
all 5640
imp 5641 92
imp 335 5642
imp 5638 5643
spec 342 130 3452
spec 5644 1 5645
= 0 130
imp 5647 92
= 2 145
imp 5649 92
all 5650
imp 5651 92
imp 5196 335
imp 115 5653
spec 228 0 3452
spec 5654 130 5655
spec 115 130 3452
mp 5652 5656 5657
refl 0
law 5659
subst 209 0 130 3452 5660
mp 1353 3452 5661
intro 5662
mp 5648 5658 5663
mp 450 5646 5664
spec 5654 1 5655
spec 115 1 3452
mp 115 5666 5667
subst 209 0 1 3452 5660
mp 209 3452 5669
intro 5670
mp 5196 5668 5671
mp 335 5665 5672
mp 5633 5634 5673
= 1 1919
refl 344
law 5676
subst 5675 344 0 3452 5677
mp 5629 5674 5678
intro 5679
subst 210 344 145 5628 5680
mp 1556 3452 5681
imp 1227 5546
imp 5683 92
imp 5684 92
all 5685
imp 5686 92
imp 5552 1436
imp 1430 5688
imp 5689 92
imp 5687 5690
imp 5691 92
imp 5692 92
imp 5544 5693
imp 5694 92
imp 5695 92
imp 1419 5696
imp 5697 92
imp 5698 92
all 5699
imp 5700 92
imp 2209 5701
imp 5702 2903
imp 5703 92
imp 5704 92
all 5705
= 780 0
imp 5707 1418
= 67 813
imp 5709 92
imp 1060 5710
imp 5711 92
imp 5712 92
all 5713
imp 5714 92
imp 5707 92
imp 5716 1485
imp 1483 5717
imp 5718 92
imp 5715 5719
imp 5720 92
imp 5721 92
imp 5708 5722
imp 5723 92
imp 5724 92
imp 1470 5725
imp 5726 92
imp 5727 92
all 5728
imp 5729 92
imp 1696 5730
imp 5731 1700
imp 5732 92
imp 5733 92
all 5734
imp 5735 92
spec 1761 285 3452
spec 5736 5 5737
s 1514
= 187 5739
imp 5740 92
all 5741
imp 5742 92
= 3464 4082
imp 5744 92
all 5745
imp 5746 92
+ 4088 285
= 4087 5748
imp 5749 92
all 5750
imp 5751 92
imp 5752 92
imp 5747 5753
imp 5754 92
= 130 1
imp 4108 5756
imp 5755 5757
imp 5743 5758
all 5759
all 5760
= 7 5570
imp 5762 92
all 5763
imp 5764 92
= 652 4115
imp 5766 92
all 5767
imp 5768 92
+ 4120 145
= 3914 5770
imp 5771 92
all 5772
imp 5773 92
imp 5774 92
imp 5769 5775
imp 5776 92
imp 5777 92
imp 5765 5778
imp 5779 92
imp 5780 92
all 5781
imp 5782 92
imp 5783 92
imp 5784 1418
imp 5785 92
imp 5761 5786
imp 5787 92
= 1 145
imp 1689 5789
imp 458 5790
all 5791
imp 5792 92
imp 1430 5793
imp 5794 92
imp 1282 2440
imp 5796 92
imp 5797 92
all 5798
imp 5799 92
imp 2234 1291
imp 1251 5801
imp 5802 92
imp 5800 5803
imp 5804 92
imp 5805 92
imp 3509 5806
imp 5807 92
imp 5808 92
imp 2669 5809
imp 5810 92
imp 5811 92
all 5812
imp 5813 92
imp 5795 5814
imp 5795 92
imp 5816 209
imp 5817 92
imp 5815 5818
imp 5819 92
imp 5820 92
all 5821
imp 5480 92
all 5823
imp 5824 92
spec 1761 130 3452
spec 5825 17 5826
= 187 3346
imp 5828 92
all 5829
imp 5830 92
+ 879 1
= 5832 4246
imp 5833 92
all 5834
imp 5835 92
+ 4252 602
= 4251 5837
imp 5838 92
all 5839
imp 5840 92
imp 5841 92
imp 5836 5842
imp 5843 92
= 145 1
imp 4272 5845
imp 5844 5846
imp 5831 5847
all 5848
all 5849
= 7 5739
imp 5851 92
all 5852
imp 5853 92
= 3464 4279
imp 5855 92
all 5856
imp 5857 92
+ 4284 285
= 4087 5859
imp 5860 92
all 5861
imp 5862 92
imp 5863 92
imp 5858 5864
imp 5865 92
imp 5866 92
imp 5854 5867
imp 5868 92
imp 5869 92
all 5870
imp 5871 92
imp 5872 92
imp 5873 1236
imp 5874 92
imp 5850 5875
imp 5876 92
= 187 2242
imp 5878 92
all 5879
imp 5880 92
imp 4272 5756
imp 5844 5882
imp 5881 5883
all 5884
all 5885
= 7 1514
imp 5887 92
all 5888
imp 5889 92
imp 5890 5867
imp 5891 92
imp 5892 92
all 5893
imp 5894 92
imp 5895 92
imp 5896 1418
imp 5897 92
imp 5886 5898
imp 5899 92
= 130 602
imp 5901 2598
imp 5901 92
imp 5903 209
imp 5904 92
imp 5902 5905
imp 5906 92
= 5 1514
imp 5908 92
= 285 1
+ 145 130
= 5911 1
+ 5 130
= 5913 1
+ 1 0
add0 1
law 5916
= 5913 8
refl 42
law 5919
subst 5918 17 0 3452 5920
subst 5914 5915 1 5917 5921
+ 1 130
= 5911 5923
refl 2334
law 5925
subst 5924 130 1 3452 5926
subst 5912 42 1 5922 5927
subst 5910 2334 1 5928 3452
intro 5929
= 285 780
imp 5931 92
= 17 609
imp 5931 5933
imp 5932 1236
imp 5935 92
imp 5934 5936
mp 5935 3452 3452
intro 5938
intro 5939
mp 5937 3452 5940
intro 5941
dne 5942
+ 5481 1
* 3346 4087
s 5945
= 5944 5946
imp 5947 92
all 5948
imp 5949 92
* 1 5946
+ 5951 813
= 4251 5952
imp 5953 92
all 5954
imp 5955 92
imp 5956 92
imp 5950 5957
imp 5958 92
+ 3346 1
= 5960 4400
imp 5961 92
all 5962
imp 5963 92
= 187 4400
imp 5965 92
all 5966
imp 5967 92
+ 3613 1
= 5969 4557
imp 5970 92
all 5971
imp 5972 92
+ 1299 1
= 5974 4665
imp 5975 92
all 5976
imp 5977 92
+ 4670 609
= 4400 5979
imp 5980 92
all 5981
imp 5982 92
imp 5983 92
imp 5978 5984
imp 5985 92
* 3613 4251
s 5987
= 7 5988
imp 5989 92
all 5990
imp 5991 92
* 1 5988
+ 5993 5
= 4400 5994
imp 5995 92
all 5996
imp 5997 92
imp 5998 92
imp 5992 5999
imp 6000 92
= 602 1
= 17 2242
imp 6002 6003
imp 6001 6004
imp 5986 6005
imp 5973 6006
imp 4651 6007
s 3104
+ 6009 1
= 6010 4702
imp 6011 92
all 6012
imp 6013 92
* 651 4400
s 6015
= 187 6016
imp 6017 92
all 6018
imp 6019 92
* 1 6016
+ 6021 17
= 4557 6022
imp 6023 92
all 6024
imp 6025 92
imp 6026 92
imp 6020 6027
imp 6028 92
* 6009 4400
s 6030
= 7 6031
imp 6032 92
all 6033
imp 6034 92
* 1 6031
+ 6036 5
= 4557 6037
imp 6038 92
all 6039
imp 6040 92
imp 6041 92
imp 6035 6042
imp 6043 92
= 130 2938
imp 122 6045
imp 6044 6046
imp 6029 6047
imp 6014 6048
imp 4764 6049
all 6050
= 3464 4813
imp 6052 92
all 6053
imp 6054 92
* 653 4557
s 6056
= 187 6057
imp 6058 92
all 6059
imp 6060 92
* 1 6057
+ 6062 17
= 4702 6063
imp 6064 92
all 6065
imp 6066 92
imp 6067 92
imp 6061 6068
imp 6069 92
* 389 4557
s 6071
= 7 6072
imp 6073 92
all 6074
imp 6075 92
* 1 6072
+ 6077 5
= 4702 6078
imp 6079 92
all 6080
imp 6081 92
imp 6082 92
imp 6076 6083
imp 6084 92
= 145 17
imp 122 6086
imp 6085 6087
imp 6070 6088
imp 4875 6089
imp 6055 6090
all 6091
all 6092
v n25
= 652 6094
imp 6095 92
all 6096
imp 6097 92
= 755 6094
imp 6099 92
all 6100
imp 6101 92
* 651 4702
s 6103
= 187 6104
imp 6105 92
all 6106
imp 6107 92
* 1 6104
+ 6109 17
= 4813 6110
imp 6111 92
all 6112
imp 6113 92
imp 6114 92
imp 6108 6115
imp 6116 92
* 389 4702
s 6118
= 7 6119
imp 6120 92
all 6121
imp 6122 92
* 1 6119
+ 6124 5
= 4813 6125
imp 6126 92
all 6127
imp 6128 92
imp 6129 92
imp 6123 6130
imp 6131 92
imp 6132 3033
imp 6117 6133
imp 6102 6134
imp 6098 6135
all 6136
all 6137
all 6138
spec 6139 5 3452
spec 6093 1514 6140
spec 6051 285 6141
spec 6008 780 6142
= 3603 4400
imp 6144 92
all 6145
imp 6146 92
= 3608 5
imp 6148 92
all 6149
imp 6150 92
imp 6151 5224
imp 3004 6152
spec 5237 1514 5238
spec 6153 4251 6154
mp 5881 6155 3452
= 3603 3346
imp 6157 92
all 6158
imp 6159 92
= 3608 3613
imp 6161 92
all 6162
imp 6163 92
= 5969 5
imp 6165 92
all 6166
imp 6167 92
imp 6168 6151
imp 6164 6169
+ 3104 1
= 6171 17
imp 6172 92
all 6173
imp 6174 92
= 6171 5
imp 6176 92
all 6177
imp 6178 92
imp 126 6179
imp 6175 6180
all 6181
spec 143 1514 3452
spec 6182 5739 6183
spec 6170 4251 6184
spec 120 1514 3452
mp 6160 6185 6186
mp 5964 6187 3452
mp 6147 6156 6188
mp 5968 6143 6189
mp 5964 6190 3452
mp 5844 6191 3452
mp 5959 6192 3452
mp 5931 6193 3452
mp 5908 3452 6194
intro 6195
mp 5932 5943 6196
mp 1236 5930 6197
intro 6198
imp 4376 5845
imp 5986 6200
imp 3004 6201
+ 5392 1
= 6203 4552
imp 6204 92
all 6205
imp 6206 92
+ 4558 780
= 4557 6208
imp 6209 92
all 6210
imp 6211 92
imp 6212 92
imp 6207 6213
imp 6214 92
= 7 4246
imp 6216 92
all 6217
imp 6218 92
+ 4252 5
= 4251 6220
imp 6221 92
all 6222
imp 6223 92
imp 6224 92
imp 6219 6225
imp 6226 92
imp 6227 5910
imp 6215 6228
imp 3365 6229
all 6230
all 6231
= 5974 4580
imp 6233 92
all 6234
imp 6235 92
+ 4585 609
= 4400 6237
imp 6238 92
all 6239
imp 6240 92
imp 6241 92
imp 6236 6242
imp 6243 92
imp 6244 92
imp 3404 6245
imp 6246 92
imp 6247 92
all 6248
imp 6249 92
imp 6250 92
imp 6251 1353
imp 6252 92
imp 6232 6253
mp 6232 3452 3452
intro 6255
intro 6256
mp 6254 3452 6257
intro 6258
dne 6259
spec 6231 5 6260
spec 6202 1 6261
mp 5881 6262 3452
mp 5844 6263 3452
mp 4272 6264 3452
mp 5756 6199 6265
intro 6266
= 25 2242
imp 6268 92
all 6269
imp 6270 92
imp 2029 5224
imp 139 6272
spec 228 5 3452
spec 6273 1514 6274
= 755 6
imp 6276 92
all 6277
imp 6278 92
imp 6279 139
spec 358 5 3452
spec 6280 1514 6281
mp 5831 6282 3452
mp 6271 6275 6283
mp 5909 6284 3452
mp 5881 6267 6285
mp 5845 3452 6286
intro 6287
* 3346 3629
s 6289
= 6203 6290
imp 6291 92
all 6292
imp 6293 92
* 1 6290
+ 6295 780
= 3914 6296
imp 6297 92
all 6298
imp 6299 92
imp 6300 92
imp 6294 6301
imp 6302 92
= 7 6290
imp 6304 92
all 6305
imp 6306 92
+ 6295 5
= 3914 6308
imp 6309 92
all 6310
imp 6311 92
imp 6312 92
imp 6307 6313
imp 6314 92
* 3613 3914
s 6316
= 187 6317
imp 6318 92
all 6319
imp 6320 92
* 1 6317
+ 6322 17
= 4087 6323
imp 6324 92
all 6325
imp 6326 92
imp 6327 92
imp 6321 6328
imp 6329 92
= 7 6317
imp 6331 92
all 6332
imp 6333 92
+ 6322 5
= 4087 6335
imp 6336 92
all 6337
imp 6338 92
imp 6339 92
imp 6334 6340
imp 6341 92
imp 6342 122
imp 6330 6343
* 6009 4087
s 6345
= 187 6346
imp 6347 92
all 6348
imp 6349 92
* 1 6346
+ 6351 17
= 4251 6352
imp 6353 92
all 6354
imp 6355 92
imp 6356 92
imp 6350 6357
imp 6358 92
= 7 6346
imp 6360 92
all 6361
imp 6362 92
+ 6351 5
= 4251 6364
imp 6365 92
all 6366
imp 6367 92
imp 6368 92
imp 6363 6369
imp 6370 92
imp 6371 122
imp 6359 6372
all 6373
= 187 4665
imp 6375 92
all 6376
imp 6377 92
+ 4670 17
= 4400 6379
imp 6380 92
all 6381
imp 6382 92
imp 6383 92
imp 6378 6384
imp 6385 92
imp 4678 122
imp 6386 6387
all 6388
all 6389
= 4557 552
imp 6391 92
all 6392
imp 6393 92
imp 6394 92
imp 550 6395
imp 6396 92
= 4557 707
imp 6398 92
all 6399
imp 6400 92
imp 6401 92
imp 706 6402
imp 6403 92
imp 6404 122
imp 6397 6405
all 6406
all 6407
all 6408
spec 720 3629 3452
spec 6409 3183 6410
spec 6390 1514 6411
spec 6374 1 6412
spec 6344 609 6413
= 187 4279
imp 6415 92
all 6416
imp 6417 92
+ 4284 17
= 4087 6419
imp 6420 92
all 6421
imp 6422 92
imp 6423 92
imp 6418 6424
imp 6425 92
subst 6426 5 1514 3452 3452
mp 6315 6414 6427
mp 6303 6428 3452
subst 2758 1 609 6429 5185
+ 0 17
+ 0 130
= 6432 1
+ 0 609
spec 3 609 3452
= 6432 2
refl 6431
law 6437
subst 6436 17 609 3452 6438
subst 6433 6434 609 6435 6439
subst 5924 130 0 3452 5926
subst 5912 6431 609 6440 6441
subst 5910 2334 609 6442 3452
subst 5910 609 1 6430 6443
intro 6444
mp 5934 3452 3452
intro 6446
intro 6447
mp 5937 3452 6448
intro 6449
dne 6450
mp 5931 6451 3452
mp 5933 6445 6452
intro 6453
mp 6252 3452 3452
intro 6455
intro 6456
mp 6254 3452 6457
intro 6458
dne 6459
= 1 2242
spec 207 1 3452
spec 206 2242 6462
mp 3404 6463 3452
= 602 813
+ 5570 1
= 6466 5988
imp 6467 92
all 6468
imp 6469 92
+ 5993 1252
= 4400 6471
imp 6472 92
all 6473
imp 6474 92
imp 6475 92
imp 6470 6476
imp 6477 92
= 7 4557
imp 6479 92
all 6480
imp 6481 92
= 187 4702
imp 6483 92
all 6484
imp 6485 92
= 609 1
= 5 2938
imp 6487 6488
imp 6044 6489
imp 6215 6490
imp 6014 6491
imp 6486 6492
s 3194
+ 6494 1
= 6495 4813
imp 6496 92
all 6497
imp 6498 92
= 187 6072
imp 6500 92
all 6501
imp 6502 92
+ 6077 17
= 4702 6504
imp 6505 92
all 6506
imp 6507 92
imp 6508 92
imp 6503 6509
imp 6510 92
* 6494 4557
s 6512
= 7 6513
imp 6514 92
all 6515
imp 6516 92
* 1 6513
+ 6518 5
= 4702 6519
imp 6520 92
all 6521
imp 6522 92
imp 6523 92
imp 6517 6524
imp 6525 92
= 17 3104
imp 122 6527
imp 6526 6528
imp 6511 6529
imp 6499 6530
imp 4875 6531
all 6532
v n26
= 652 6534
imp 6535 92
all 6536
imp 6537 92
= 755 6534
imp 6539 92
all 6540
imp 6541 92
* 651 4813
s 6543
= 187 6544
imp 6545 92
all 6546
imp 6547 92
* 1 6544
+ 6549 17
= 6094 6550
imp 6551 92
all 6552
imp 6553 92
imp 6554 92
imp 6548 6555
imp 6556 92
* 389 4813
s 6558
= 7 6559
imp 6560 92
all 6561
imp 6562 92
* 1 6559
+ 6564 5
= 6094 6565
imp 6566 92
all 6567
imp 6568 92
imp 6569 92
imp 6563 6570
imp 6571 92
imp 6572 3033
imp 6557 6573
imp 6542 6574
imp 6538 6575
all 6576
all 6577
all 6578
spec 6579 1 3452
spec 6138 2242 6580
spec 6533 602 6581
spec 6493 813 6582
= 3608 4557
imp 6584 92
all 6585
imp 6586 92
imp 6179 204
imp 3365 6588
= 755 17
imp 6590 92
all 6591
imp 6592 92
imp 126 5224
imp 6593 6594
all 6595
spec 143 211 3452
spec 6596 2242 6597
spec 6589 4400 6598
mp 3404 6599 3452
= 6171 6009
imp 6601 92
all 6602
imp 6603 92
= 6010 5
imp 6605 92
all 6606
imp 6607 92
imp 6608 6179
imp 6604 6609
+ 3194 1
= 6611 17
imp 6612 92
all 6613
imp 6614 92
= 6611 5
imp 6616 92
all 6617
imp 6618 92
imp 126 6619
imp 6615 6620
all 6621
spec 143 2242 3452
spec 6622 3346 6623
spec 6610 4400 6624
spec 120 2242 3452
mp 6164 6625 6626
mp 5973 6627 3452
mp 6587 6600 6628
mp 6482 6583 6629
mp 5973 6630 3452
mp 6244 6631 3452
mp 6478 6632 3452
mp 6465 6633 3452
mp 6461 6464 6634
intro 6635
mp 6244 3452 3452
intro 6637
intro 6638
mp 6246 3452 6639
intro 6640
dne 6641
mp 6244 6636 6642
intro 6643
mp 3404 3452 3452
intro 6645
intro 6646
mp 6246 3452 6647
intro 6648
dne 6649
mp 3404 6644 6650
intro 6651
mp 6247 6652 3452
mp 92 3452 6653
intro 6654
gen 6655
mp 6249 3452 6656
intro 6657
dne 6658
intro 6659
mp 6251 6460 6660
mp 1353 6454 6661
intro 6662
= 5832 5946
imp 6664 92
all 6665
imp 6666 92
+ 5951 602
= 4251 6668
imp 6669 92
all 6670
imp 6671 92
imp 6672 92
imp 6667 6673
imp 6674 92
= 5974 5988
imp 6676 92
all 6677
imp 6678 92
+ 5993 609
= 4400 6680
imp 6681 92
all 6682
imp 6683 92
imp 6684 92
imp 6679 6685
imp 6686 92
imp 6001 6002
imp 6687 6688
= 187 6031
imp 6690 92
all 6691
imp 6692 92
+ 6036 17
= 4557 6694
imp 6695 92
all 6696
imp 6697 92
imp 6698 92
imp 6693 6699
imp 6700 92
imp 6044 122
imp 6701 6702
all 6703
imp 6085 122
imp 6511 6705
all 6706
all 6707
= 4813 552
imp 6709 92
all 6710
imp 6711 92
imp 6712 92
imp 550 6713
imp 6714 92
= 4813 707
imp 6716 92
all 6717
imp 6718 92
imp 6719 92
imp 706 6720
imp 6721 92
imp 6722 122
imp 6715 6723
all 6724
all 6725
all 6726
spec 720 4087 3452
spec 6727 3914 6728
spec 6708 1514 6729
spec 6704 285 6730
spec 6689 780 6731
subst 6244 5 1514 3452 3452
mp 6675 6732 6733
mp 5959 6734 3452
mp 5931 6663 6735
mp 5845 3452 6736
intro 6737
mp 5909 6288 6738
intro 6739
dne 6740
intro 6741
intro 6742
intro 6743
gen 6744
gen 6745
mp 5850 3452 6746
= 18 1
+ 0 5
= 6749 1
+ 0 0
add0 0
law 6752
= 6749 2
refl 2
law 6755
subst 6754 1 0 3452 6756
subst 6750 6751 0 6753 6757
= 18 13
refl 8
law 6760
subst 6759 5 0 3452 6761
subst 6748 2 0 6758 6762
subst 5756 8 0 6763 3452
intro 6764
mp 5904 3452 3452
intro 6766
intro 6767
mp 5906 3452 6768
intro 6769
dne 6770
= 6466 5570
imp 6772 92
all 6773
imp 6774 92
* 5570 3629
s 6776
= 652 6777
imp 6778 92
all 6779
imp 6780 92
* 1 6777
+ 6782 145
= 3914 6783
imp 6784 92
all 6785
imp 6786 92
imp 6787 92
imp 6781 6788
imp 6789 92
imp 6790 92
imp 6775 6791
imp 6792 92
spec 5870 813 3452
spec 110 5481 3452
mp 6775 3452 6795
* 5739 3914
s 6797
= 7 6798
imp 6799 92
all 6800
imp 6801 92
* 1 6798
+ 6803 5
= 4087 6804
imp 6805 92
all 6806
imp 6807 92
imp 6808 92
imp 6802 6809
imp 6810 92
refl 130
law 6812
subst 5789 130 602 3452 6813
subst 6811 602 130 6814 3452
mp 6790 6796 6815
intro 6816
mp 6793 6794 6817
intro 6818
mp 5872 3452 6819
intro 6820
mp 5903 6771 6821
mp 209 6765 6822
intro 6823
mp 5897 3452 3452
intro 6825
intro 6826
mp 5899 3452 6827
intro 6828
dne 6829
= 7 3346
imp 6831 92
all 6832
imp 6833 92
= 5832 4428
imp 6835 92
all 6836
imp 6837 92
+ 4433 602
= 4251 6839
imp 6840 92
all 6841
imp 6842 92
imp 6843 92
imp 6838 6844
imp 6845 92
imp 6846 92
imp 6834 6847
imp 6848 92
imp 6849 92
all 6850
imp 6851 92
spec 6850 1 3452
+ 1514 1
= 6854 5739
imp 6855 92
all 6856
imp 6857 92
= 3603 5
imp 6859 92
all 6860
imp 6861 92
imp 6862 204
imp 5881 6863
spec 6596 1252 6597
spec 6864 5570 6865
mp 5890 6866 3452
spec 120 1252 3452
mp 6858 6867 6868
mp 5854 3452 6869
mp 5866 6870 3452
intro 6871
mp 5869 6853 6872
intro 6873
mp 6852 3452 6874
intro 6875
mp 5866 3452 3452
intro 6877
intro 6878
mp 5891 3452 6879
intro 6880
dne 6881
mp 5866 6876 6882
intro 6883
mp 5890 3452 3452
intro 6885
intro 6886
mp 5891 3452 6887
intro 6888
dne 6889
mp 5890 6884 6890
intro 6891
mp 5892 6892 3452
mp 92 3452 6893
intro 6894
gen 6895
mp 5894 3452 6896
intro 6897
dne 6898
intro 6899
mp 5896 6830 6900
mp 1418 6824 6901
intro 6902
mp 5874 6747 6903
intro 6904
intro 6905
imp 5707 1236
imp 1381 5710
imp 6908 92
imp 6909 92
all 6910
imp 6911 92
imp 5716 1291
imp 1251 6913
imp 6914 92
imp 6912 6915
imp 6916 92
imp 6917 92
imp 6907 6918
imp 6919 92
imp 6920 92
imp 1352 6921
imp 6922 92
imp 6923 92
all 6924
imp 6925 92
imp 5795 6926
imp 5816 1418
imp 6928 92
imp 6927 6929
imp 6930 92
imp 1351 1353
* 780 285
= 6933 0
imp 6934 1353
* 813 602
= 67 6936
imp 6937 92
imp 1326 6938
imp 6939 92
imp 6940 92
all 6941
imp 6942 92
imp 6934 92
imp 6944 1291
imp 1251 6945
imp 6946 92
imp 6943 6947
imp 6948 92
imp 6949 92
imp 6935 6950
imp 6951 92
imp 6952 92
imp 6932 6953
imp 6954 92
imp 6955 92
all 6956
imp 6957 92
imp 5795 6958
imp 5816 1236
imp 6960 92
imp 6959 6961
imp 6962 92
imp 1510 1512
= 6936 0
imp 6965 1512
imp 5601 1530
all 6967
all 6968
* 5392 5
s 6970
= 755 6971
imp 6972 92
all 6973
imp 6974 92
* 1 6971
+ 6976 130
= 17 6977
imp 6978 92
all 6979
imp 6980 92
imp 6981 92
imp 6975 6982
imp 6983 92
imp 6984 92
imp 6969 6985
imp 6986 92
imp 6987 92
imp 265 6988
imp 6989 92
imp 6990 92
all 6991
imp 6992 92
imp 6993 92
all 6994
imp 6995 92
* 1252 609
= 67 6997
imp 6998 92
imp 6996 6999
imp 7000 92
imp 7001 92
all 7002
imp 7003 92
imp 6965 92
imp 7005 1601
imp 1555 7006
imp 7007 92
imp 7004 7008
imp 7009 92
imp 7010 92
imp 6966 7011
imp 7012 92
imp 7013 92
imp 6964 7014
imp 7015 92
imp 7016 92
all 7017
imp 7018 92
imp 2604 7019
imp 2625 1353
imp 7021 92
imp 7020 7022
imp 7023 92
= 813 0
imp 7025 1353
= 67 1252
imp 7027 92
imp 1544 7028
imp 7029 92
imp 7030 92
all 7031
imp 7032 92
imp 7025 92
imp 7034 1601
imp 1555 7035
imp 7036 92
imp 7033 7037
imp 7038 92
imp 7039 92
imp 7026 7040
imp 7041 92
imp 7042 92
imp 1511 7043
imp 7044 92
imp 7045 92
all 7046
imp 7047 92
imp 2604 7048
imp 2625 1236
imp 7050 92
imp 7049 7051
imp 7052 92
imp 1589 5457
imp 7054 92
imp 7055 92
all 7056
imp 7057 92
imp 5463 1601
imp 1555 7059
imp 7060 92
imp 7058 7061
imp 7062 92
imp 7063 92
imp 5455 7064
imp 7065 92
imp 7066 92
imp 1574 7067
imp 7068 92
imp 7069 92
all 7070
imp 7071 92
imp 2604 7072
imp 7073 2627
imp 7074 92
= 130 25
imp 7075 7076
imp 7053 7077
imp 7024 7078
imp 2239 2233
= 6997 0
imp 7081 2233
imp 4955 2258
all 7083
all 7084
* 5481 5
s 7086
= 755 7087
imp 7088 92
all 7089
imp 7090 92
* 1 7087
+ 7092 130
= 17 7093
imp 7094 92
all 7095
imp 7096 92
imp 7097 92
imp 7091 7098
imp 7099 92
imp 7100 92
imp 7085 7101
imp 7102 92
imp 7103 92
imp 265 7104
imp 7105 92
imp 7106 92
all 7107
imp 7108 92
imp 7109 92
all 7110
imp 7111 92
* 1514 780
= 67 7113
imp 7114 92
imp 7112 7115
imp 7116 92
imp 7117 92
all 7118
imp 7119 92
imp 7081 92
imp 7121 2322
imp 2221 7122
imp 7123 92
imp 7120 7124
imp 7125 92
imp 7126 92
imp 7082 7127
imp 7128 92
imp 7129 92
imp 7080 7130
imp 7131 92
imp 7132 92
all 7133
imp 7134 92
imp 2514 7135
imp 2516 1512
imp 7137 92
imp 7136 7138
imp 7139 92
= 1252 0
imp 7141 1236
= 67 1514
imp 7143 92
imp 2312 7144
imp 7145 92
imp 7146 92
all 7147
imp 7148 92
imp 7141 92
imp 7150 2322
imp 2221 7151
imp 7152 92
imp 7149 7153
imp 7154 92
imp 7155 92
imp 7142 7156
imp 7157 92
imp 7158 92
imp 2297 7159
imp 7160 92
imp 7161 92
all 7162
imp 7163 92
imp 2514 7164
imp 7165 2523
imp 7166 92
imp 2474 5546
imp 7168 92
imp 7169 92
all 7170
imp 7171 92
imp 5552 2322
imp 2221 7173
imp 7174 92
imp 7172 7175
imp 7176 92
imp 7177 92
imp 5544 7178
imp 7179 92
imp 7180 92
imp 2460 7181
imp 7182 92
imp 7183 92
all 7184
imp 7185 92
imp 2514 7186
imp 7187 2528
imp 7188 92
= 145 8
imp 7189 7190
imp 7167 7191
imp 7140 7192
all 7193
+ 780 1
= 7195 54
imp 7196 92
all 7197
imp 7198 92
imp 7199 1353
= 7113 0
imp 7201 1353
* 5 2938
s 7203
+ 7204 1
= 7205 291
imp 7206 92
all 7207
imp 7208 92
+ 296 7203
= 145 7210
imp 7211 92
all 7212
imp 7213 92
imp 7214 92
imp 7209 7215
imp 7216 92
imp 284 7217
imp 1295 7218
all 7219
all 7220
imp 7221 1315
imp 7222 92
imp 7223 92
imp 265 7224
imp 7225 92
imp 7226 92
all 7227
imp 7228 92
imp 7229 92
all 7230
imp 7231 92
* 2242 813
= 67 7233
imp 7234 92
imp 7232 7235
imp 7236 92
imp 7237 92
all 7238
imp 7239 92
= 250 780
imp 7241 92
all 7242
imp 7243 92
imp 7201 92
* 780 1
= 7246 5
imp 7247 92
all 7248
imp 7249 92
imp 7250 92
imp 7245 7251
imp 7244 7252
imp 7253 92
imp 7240 7254
imp 7255 92
imp 7256 92
imp 7202 7257
imp 7258 92
imp 7259 92
imp 7200 7260
imp 7261 92
imp 7262 92
all 7263
imp 7264 92
imp 2232 7265
imp 2232 92
imp 7267 1236
imp 7268 92
imp 7266 7269
imp 7270 92
imp 7199 1236
= 1514 0
imp 7273 1236
imp 1183 7218
all 7275
all 7276
imp 7277 1370
imp 7278 92
imp 7279 92
imp 265 7280
imp 7281 92
imp 7282 92
all 7283
imp 7284 92
imp 7285 92
all 7286
imp 7287 92
= 67 2242
imp 7289 92
imp 7288 7290
imp 7291 92
imp 7292 92
all 7293
imp 7294 92
imp 7273 92
imp 7296 7251
imp 7244 7297
imp 7298 92
imp 7295 7299
imp 7300 92
imp 7301 92
imp 7274 7302
imp 7303 92
imp 7304 92
imp 7272 7305
imp 7306 92
imp 7307 92
all 7308
imp 7309 92
imp 2232 7310
imp 7267 1418
imp 7312 92
imp 7311 7313
imp 7314 92
imp 7199 1418
imp 1014 7218
all 7317
all 7318
imp 7319 1049
imp 7320 92
imp 7321 92
imp 265 7322
imp 7323 92
imp 7324 92
all 7325
imp 7326 92
imp 7327 92
all 7328
imp 7329 92
imp 7330 5710
imp 7331 92
imp 7332 92
all 7333
imp 7334 92
imp 5716 7251
imp 7244 7336
imp 7337 92
imp 7335 7338
imp 7339 92
imp 7340 92
imp 5708 7341
imp 7342 92
imp 7343 92
imp 7316 7344
imp 7345 92
imp 7346 92
all 7347
imp 7348 92
imp 2232 7349
imp 7267 209
imp 7351 92
imp 7350 7352
imp 7353 92
imp 7354 2491
imp 7315 7355
imp 7271 7356
all 7357
all 7358
= 62 813
imp 7360 92
all 7361
imp 7362 92
= 1 780
imp 1689 7364
imp 7363 7365
all 7366
imp 7367 92
imp 7244 7368
imp 7369 92
+ 813 1
= 7371 54
imp 7372 92
all 7373
imp 7374 92
imp 7375 1353
* 2242 145
= 7377 0
imp 7378 1353
* 5 3104
s 7380
+ 7381 1
= 7382 291
imp 7383 92
all 7384
imp 7385 92
+ 296 7380
= 145 7387
imp 7388 92
all 7389
imp 7390 92
imp 7391 92
imp 7386 7392
imp 7393 92
imp 284 7394
imp 1295 7395
all 7396
all 7397
imp 7398 1315
imp 7399 92
imp 7400 92
imp 265 7401
imp 7402 92
imp 7403 92
all 7404
imp 7405 92
imp 7406 92
all 7407
imp 7408 92
* 2938 285
= 67 7410
imp 7411 92
imp 7409 7412
imp 7413 92
imp 7414 92
all 7415
imp 7416 92
= 250 813
imp 7418 92
all 7419
imp 7420 92
imp 7378 92
* 813 1
= 7423 5
imp 7424 92
all 7425
imp 7426 92
imp 7427 92
imp 7422 7428
imp 7421 7429
imp 7430 92
imp 7417 7431
imp 7432 92
imp 7433 92
imp 7379 7434
imp 7435 92
imp 7436 92
imp 7376 7437
imp 7438 92
imp 7439 92
all 7440
imp 7441 92
imp 7370 7442
imp 7370 92
imp 7444 1236
imp 7445 92
imp 7443 7446
imp 7447 92
imp 7375 1236
= 2242 0
imp 7450 1236
imp 1183 7395
all 7452
all 7453
imp 7454 1370
imp 7455 92
imp 7456 92
imp 265 7457
imp 7458 92
imp 7459 92
all 7460
imp 7461 92
imp 7462 92
all 7463
imp 7464 92
= 67 2938
imp 7466 92
imp 7465 7467
imp 7468 92
imp 7469 92
all 7470
imp 7471 92
imp 7450 92
imp 7473 7428
imp 7421 7474
imp 7475 92
imp 7472 7476
imp 7477 92
imp 7478 92
imp 7451 7479
imp 7480 92
imp 7481 92
imp 7449 7482
imp 7483 92
imp 7484 92
all 7485
imp 7486 92
imp 7370 7487
imp 7444 1418
imp 7489 92
imp 7488 7490
imp 7491 92
imp 7375 1418
imp 1014 7395
all 7494
all 7495
imp 7496 1049
imp 7497 92
imp 7498 92
imp 265 7499
imp 7500 92
imp 7501 92
all 7502
imp 7503 92
imp 7504 92
all 7505
imp 7506 92
imp 7507 1591
imp 7508 92
imp 7509 92
all 7510
imp 7511 92
imp 1556 7428
imp 7421 7513
imp 7514 92
imp 7512 7515
imp 7516 92
imp 7517 92
imp 1575 7518
imp 7519 92
imp 7520 92
imp 7493 7521
imp 7522 92
imp 7523 92
all 7524
imp 7525 92
imp 7370 7526
imp 7444 209
imp 7528 92
imp 7527 7529
imp 7530 92
imp 7531 2491
imp 7492 7532
imp 7448 7533
all 7534
all 7535
all 7536
imp 210 7537
imp 5716 7538
= 62 1252
imp 7540 92
all 7541
imp 7542 92
= 1 813
imp 1689 7544
imp 7543 7545
all 7546
imp 7547 92
imp 7421 7548
imp 7549 92
+ 1252 1
= 7551 54
imp 7552 92
all 7553
imp 7554 92
imp 7555 1353
* 5 3194
s 7557
+ 7558 1
= 7559 291
imp 7560 92
all 7561
imp 7562 92
+ 296 7557
= 145 7564
imp 7565 92
all 7566
imp 7567 92
imp 7568 92
imp 7563 7569
imp 7570 92
imp 284 7571
imp 1295 7572
all 7573
all 7574
imp 7575 1315
imp 7576 92
imp 7577 92
imp 265 7578
imp 7579 92
imp 7580 92
all 7581
imp 7582 92
imp 7583 92
all 7584
imp 7585 92
imp 7586 2418
imp 7587 92
imp 7588 92
all 7589
imp 7590 92
= 250 1252
imp 7592 92
all 7593
imp 7594 92
* 1252 1
= 7596 5
imp 7597 92
all 7598
imp 7599 92
imp 7600 92
imp 2386 7601
imp 7595 7602
imp 7603 92
imp 7591 7604
imp 7605 92
imp 7606 92
imp 2416 7607
imp 7608 92
imp 7609 92
imp 7556 7610
imp 7611 92
imp 7612 92
all 7613
imp 7614 92
imp 7550 7615
imp 7550 92
imp 7617 1236
imp 7618 92
imp 7616 7619
imp 7620 92
imp 7555 1236
imp 1183 7572
all 7623
all 7624
imp 7625 1370
imp 7626 92
imp 7627 92
imp 265 7628
imp 7629 92
imp 7630 92
all 7631
imp 7632 92
imp 7633 92
all 7634
imp 7635 92
imp 7636 2440
imp 7637 92
imp 7638 92
all 7639
imp 7640 92
imp 2234 7601
imp 7595 7642
imp 7643 92
imp 7641 7644
imp 7645 92
imp 7646 92
imp 2438 7647
imp 7648 92
imp 7649 92
imp 7622 7650
imp 7651 92
imp 7652 92
all 7653
imp 7654 92
imp 7550 7655
imp 7617 1418
imp 7657 92
imp 7656 7658
imp 7659 92
imp 7555 1418
imp 1014 7572
all 7662
all 7663
imp 7664 1049
imp 7665 92
imp 7666 92
imp 265 7667
imp 7668 92
imp 7669 92
all 7670
imp 7671 92
imp 7672 92
all 7673
imp 7674 92
imp 7675 1591
imp 7676 92
imp 7677 92
all 7678
imp 7679 92
imp 1556 7601
imp 7595 7681
imp 7682 92
imp 7680 7683
imp 7684 92
imp 7685 92
imp 1575 7686
imp 7687 92
imp 7688 92
imp 7661 7689
imp 7690 92
imp 7691 92
all 7692
imp 7693 92
imp 7550 7694
imp 7617 209
imp 7696 92
imp 7695 7697
imp 7698 92
imp 7699 2491
imp 7660 7700
imp 7621 7701
all 7702
all 7703
all 7704
imp 210 7705
imp 2415 7706
all 7707
spec 2540 130 3452
spec 7708 609 7709
spec 7539 145 7710
mp 5552 7711 3452
mp 1556 7712 3452
spec 7359 17 7713
spec 7194 5 7714
spec 7079 1 7715
imp 1418 1512
= 67 17
imp 7718 92
imp 6996 7719
imp 7720 92
imp 7721 92
all 7722
imp 7723 92
imp 2415 1601
imp 1555 7725
imp 7726 92
imp 7724 7727
imp 7728 92
imp 7729 92
imp 7717 7730
imp 7731 92
imp 7732 92
imp 6964 7733
imp 7734 92
imp 7735 92
all 7736
imp 7737 92
imp 2604 7738
imp 7739 7022
imp 7740 92
* 609 145
subst 7741 780 7742 3452 3452
mp 6963 7716 7743
mp 6931 7744 3452
mp 5820 7745 3452
mp 2491 6906 7746
intro 7747
= 145 609
imp 7749 2508
imp 7749 92
imp 7751 209
imp 7752 92
imp 7750 7753
imp 7754 92
imp 7075 7755
= 5 780
imp 7757 2226
imp 7757 92
imp 7759 209
imp 7760 92
imp 7758 7761
imp 7762 92
imp 5569 7763
all 7764
= 5974 6971
imp 7766 92
all 7767
imp 7768 92
+ 6976 609
= 17 7770
imp 7771 92
all 7772
imp 7773 92
imp 7774 92
imp 7769 7775
imp 7776 92
imp 7777 92
imp 6969 7778
imp 7779 92
imp 7780 92
imp 265 7781
imp 7782 92
imp 7783 92
all 7784
imp 7785 92
imp 7786 92
all 7787
imp 7788 92
= 5 813
imp 7790 7364
imp 7790 92
imp 7792 209
imp 7793 92
imp 7791 7794
imp 7795 92
imp 1757 7796
all 7797
all 7798
imp 7112 7799
imp 7370 7800
imp 773 7218
all 7802
all 7803
imp 7804 867
imp 7805 92
imp 7806 92
imp 265 7807
imp 7808 92
imp 7809 92
all 7810
imp 7811 92
imp 7812 92
all 7813
imp 7814 92
= 5 1252
imp 7816 1802
imp 7816 92
imp 7818 209
imp 7819 92
imp 7817 7820
imp 7821 92
imp 1757 7822
all 7823
all 7824
imp 7815 7825
imp 7550 7826
all 7827
spec 2936 602 3452
spec 7828 285 7829
spec 7801 145 7830
mp 2232 7831 3452
mp 7789 7832 3452
spec 7765 130 7833
spec 7756 1 7834
mp 5820 7835 3452
mp 5907 7748 7836
intro 7837
imp 7025 1418
imp 1589 7028
imp 7840 92
imp 7841 92
all 7842
imp 7843 92
imp 7844 7037
imp 7845 92
imp 7846 92
imp 7839 7847
imp 7848 92
imp 7849 92
imp 1574 7850
imp 7851 92
imp 7852 92
all 7853
imp 7854 92
imp 2604 7855
imp 7856 2627
imp 7857 92
= 187 2938
imp 7859 92
all 7860
imp 7861 92
= 5974 4395
imp 7863 92
all 7864
imp 7865 92
+ 4401 609
= 4400 7867
imp 7868 92
all 7869
imp 7870 92
imp 7871 92
imp 7866 7872
imp 7873 92
imp 7874 4422
imp 7862 7875
all 7876
all 7877
= 7 2242
imp 7879 92
all 7880
imp 7881 92
imp 7882 6847
imp 7883 92
imp 7884 92
all 7885
imp 7886 92
imp 7887 92
imp 7888 209
imp 7889 92
imp 7878 7890
imp 7891 92
imp 7858 7892
imp 7141 1418
imp 1060 7144
imp 7895 92
imp 7896 92
all 7897
imp 7898 92
imp 7150 1485
imp 1483 7900
imp 7901 92
imp 7899 7902
imp 7903 92
imp 7904 92
imp 7894 7905
imp 7906 92
imp 7907 92
imp 1470 7908
imp 7909 92
imp 7910 92
all 7911
imp 7912 92
imp 1696 7913
imp 7914 1700
imp 7915 92
imp 6227 2028
imp 4566 7917
imp 3365 7918
all 7919
all 7920
imp 3404 4594
imp 7922 92
imp 7923 92
all 7924
imp 7925 92
imp 7926 92
imp 7927 209
imp 7928 92
imp 7921 7929
imp 7930 92
imp 7916 7931
all 7932
spec 7933 130 3452
spec 7893 5 7934
mp 6931 7935 3452
mp 5900 7838 7936
mp 5877 3452 7937
intro 7938
gen 7939
mp 5822 5827 7940
intro 7941
dne 7942
mp 5788 3452 7943
intro 7944
gen 7945
mp 5706 5738 7946
intro 7947
dne 7948
intro 7949
gen 7950
gen 7951
mp 5594 5682 7952
intro 7953
intro 7954
s 879
* 7956 609
s 7957
= 3464 7958
imp 7959 92
all 7960
imp 7961 92
* 1 7958
+ 7963 285
= 780 7964
imp 7965 92
all 7966
imp 7967 92
imp 7968 92
imp 7962 7969
imp 7970 92
* 879 609
s 7972
= 652 7973
imp 7974 92
all 7975
imp 7976 92
* 1 7973
+ 7978 145
= 780 7979
imp 7980 92
all 7981
imp 7982 92
imp 7983 92
imp 7977 7984
imp 7985 92
= 5832 3194
imp 7987 92
all 7988
imp 7989 92
= 5974 3183
imp 7991 92
all 7992
imp 7993 92
* 1299 1252
s 7995
= 187 7996
imp 7997 92
all 7998
imp 7999 92
* 1 7996
+ 8001 17
= 1514 8002
imp 8003 92
all 8004
imp 8005 92
imp 8006 92
imp 8000 8007
imp 8008 92
* 1299 780
s 8010
= 3464 8011
imp 8012 92
all 8013
imp 8014 92
* 1 8011
+ 8016 285
= 813 8017
imp 8018 92
all 8019
imp 8020 92
imp 8021 92
imp 8015 8022
imp 8023 92
s 1299
* 8025 780
s 8026
= 7 8027
imp 8028 92
all 8029
imp 8030 92
* 1 8027
+ 8032 5
= 813 8033
imp 8034 92
all 8035
imp 8036 92
imp 8037 92
imp 8031 8038
imp 8039 92
imp 8040 5675
imp 8024 8041
imp 8009 8042
imp 7994 8043
= 6203 3629
imp 8045 92
all 8046
imp 8047 92
* 5392 1514
s 8049
= 755 8050
imp 8051 92
all 8052
imp 8053 92
* 1 8050
+ 8055 130
= 2242 8056
imp 8057 92
all 8058
imp 8059 92
imp 8060 92
imp 8054 8061
imp 8062 92
* 5392 813
s 8064
= 187 8065
imp 8066 92
all 8067
imp 8068 92
* 1 8065
+ 8070 17
= 1252 8071
imp 8072 92
all 8073
imp 8074 92
imp 8075 92
imp 8069 8076
imp 8077 92
s 5392
* 8079 813
s 8080
= 7 8081
imp 8082 92
all 8083
imp 8084 92
* 1 8081
+ 8086 5
= 1252 8087
imp 8088 92
all 8089
imp 8090 92
imp 8091 92
imp 8085 8092
imp 8093 92
imp 8094 3085
imp 8078 8095
imp 8063 8096
imp 8048 8097
all 8098
= 5944 3914
imp 8100 92
all 8101
imp 8102 92
* 5481 2242
s 8104
= 755 8105
imp 8106 92
all 8107
imp 8108 92
* 1 8105
+ 8110 130
= 2938 8111
imp 8112 92
all 8113
imp 8114 92
imp 8115 92
imp 8109 8116
imp 8117 92
* 5481 1252
s 8119
= 187 8120
imp 8121 92
all 8122
imp 8123 92
* 1 8120
+ 8125 17
= 1514 8126
imp 8127 92
all 8128
imp 8129 92
imp 8130 92
imp 8124 8131
imp 8132 92
s 5481
* 8134 1252
s 8135
= 7 8136
imp 8137 92
all 8138
imp 8139 92
* 1 8136
+ 8141 5
= 1514 8142
imp 8143 92
all 8144
imp 8145 92
imp 8146 92
imp 8140 8147
imp 8148 92
imp 8149 3085
imp 8133 8150
imp 8118 8151
imp 8103 8152
all 8153
all 8154
= 755 3795
imp 8156 92
all 8157
imp 8158 92
+ 3800 130
= 3104 8160
imp 8161 92
all 8162
imp 8163 92
imp 8164 92
imp 8159 8165
imp 8166 92
* 890 1514
s 8168
= 7 8169
imp 8170 92
all 8171
imp 8172 92
* 1 8169
+ 8174 5
= 2242 8175
imp 8176 92
all 8177
imp 8178 92
imp 8179 92
imp 8173 8180
imp 8181 92
imp 8182 3085
imp 3016 8183
imp 8167 8184
imp 4158 8185
all 8186
all 8187
all 8188
spec 8189 285 3452
spec 8155 1 8190
spec 8099 130 8191
spec 8044 145 8192
mp 7990 8193 3452
mp 5523 8194 3452
mp 7986 8195 3452
mp 7971 8196 3452
mp 5625 7955 8197
intro 8198
spec 5197 1 5198
imp 1060 335
imp 1132 335
all 8202
spec 1709 17 3452
= 322 249
imp 8205 92
all 8206
imp 8207 92
imp 2734 335
imp 8208 8209
imp 126 335
imp 331 8211
all 8212
spec 143 54 3452
spec 8213 249 8214
spec 8210 17 8215
spec 120 54 3452
mp 8208 8216 8217
mp 1483 3452 3452
intro 8219
intro 8220
mp 2208 3452 8221
intro 8222
dne 8223
mp 1483 8218 8224
mp 583 8204 8225
spec 8203 5 8226
spec 8201 1 8227
mp 878 8228 3452
mp 335 8200 8229
subst 2758 1 0 3452 5185
mp 5195 8230 8231
intro 8232
mp 210 8199 8233
intro 8234
mp 5621 3452 3452
intro 8236
intro 8237
mp 5623 3452 8238
intro 8239
dne 8240
mp 5621 8235 8241
intro 8242
mp 1390 3452 3452
intro 8244
intro 8245
mp 5623 3452 8246
intro 8247
dne 8248
mp 1390 8243 8249
intro 8250
= 1506 3194
imp 8252 92
all 8253
imp 8254 92
= 2235 3183
imp 8256 92
all 8257
imp 8258 92
= 7 8011
imp 8260 92
all 8261
imp 8262 92
+ 8016 5
= 813 8264
imp 8265 92
all 8266
imp 8267 92
imp 8268 92
imp 8263 8269
imp 8270 92
imp 4955 4110
all 8272
all 8273
= 7 1252
imp 8275 92
all 8276
imp 8277 92
imp 8278 4129
imp 8279 92
imp 8280 92
all 8281
imp 8282 92
imp 8283 92
imp 8284 209
imp 8285 92
imp 8274 8286
imp 8287 92
imp 1757 8288
all 8289
all 8290
imp 8291 92
imp 210 8292
imp 8293 92
imp 8271 8294
imp 8259 8295
spec 8296 130 3452
= 1506 879
imp 8298 92
all 8299
imp 8300 92
= 2235 1299
imp 8302 92
all 8303
imp 8304 92
= 5974 5
imp 8306 92
all 8307
imp 8308 92
= 2235 5
imp 8310 92
all 8311
imp 8312 92
imp 8309 8313
imp 8305 8314
= 7195 17
imp 8316 92
all 8317
imp 8318 92
= 7195 5
imp 8320 92
all 8321
imp 8322 92
imp 126 8323
imp 8319 8324
all 8325
spec 143 285 3452
spec 8326 653 8327
spec 8315 3104 8328
spec 120 285 3452
mp 8301 8329 8330
mp 7990 8331 3452
mp 8255 8297 8332
mp 7986 8333 3452
mp 5624 8251 8334
intro 8335
mp 878 3452 3452
intro 8337
intro 8338
mp 2988 3452 8339
intro 8340
dne 8341
mp 878 8336 8342
intro 8343
mp 331 3452 3452
intro 8345
intro 8346
mp 2988 3452 8347
intro 8348
dne 8349
mp 331 8344 8350
intro 8351
mp 2989 3452 3452
intro 8353
intro 8354
mp 2991 3452 8355
intro 8356
dne 8357
mp 2989 8352 8358
intro 8359
mp 2209 3452 3452
intro 8361
intro 8362
mp 2991 3452 8363
intro 8364
dne 8365
mp 2209 8360 8366
intro 8367
* 879 1514
s 8369
= 187 8370
imp 8371 92
all 8372
imp 8373 92
* 1 8370
+ 8375 17
= 2242 8376
imp 8377 92
all 8378
imp 8379 92
imp 8380 92
imp 8374 8381
imp 8382 92
* 879 2938
s 8384
= 755 8385
imp 8386 92
all 8387
imp 8388 92
* 1 8385
+ 8390 130
= 3104 8391
imp 8392 92
all 8393
imp 8394 92
imp 8395 92
imp 8389 8396
imp 8397 92
* 1299 3104
s 8399
= 652 8400
imp 8401 92
all 8402
imp 8403 92
* 1 8400
+ 8405 145
= 3194 8406
imp 8407 92
all 8408
imp 8409 92
imp 8410 92
imp 8404 8411
imp 8412 92
* 1299 2242
s 8414
= 755 8415
imp 8416 92
all 8417
imp 8418 92
* 1 8415
+ 8420 130
= 2938 8421
imp 8422 92
all 8423
imp 8424 92
imp 8425 92
imp 8419 8426
imp 8427 92
= 7 7996
imp 8429 92
all 8430
imp 8431 92
+ 8001 5
= 1514 8433
imp 8434 92
all 8435
imp 8436 92
imp 8437 92
imp 8432 8438
imp 8439 92
imp 1060 92
imp 583 8441
imp 8442 92
imp 8443 92
imp 5795 8444
imp 8445 92
imp 8440 8446
imp 8428 8447
imp 8413 8448
imp 7994 8449
* 5392 3194
s 8451
= 3464 8452
imp 8453 92
all 8454
imp 8455 92
* 1 8452
+ 8457 285
= 3183 8458
imp 8459 92
all 8460
imp 8461 92
imp 8462 92
imp 8456 8463
imp 8464 92
* 5392 2938
s 8466
= 187 8467
imp 8468 92
all 8469
imp 8470 92
* 1 8467
+ 8472 17
= 3104 8473
imp 8474 92
all 8475
imp 8476 92
imp 8477 92
imp 8471 8478
imp 8479 92
= 7 8050
imp 8481 92
all 8482
imp 8483 92
+ 8055 5
= 2242 8485
imp 8486 92
all 8487
imp 8488 92
imp 8489 92
imp 8484 8490
imp 8491 92
imp 1132 92
imp 331 8493
imp 8494 92
imp 8495 92
imp 2604 8496
imp 8497 92
imp 8492 8498
imp 8480 8499
imp 8465 8500
imp 8048 8501
all 8502
* 5481 3183
s 8504
= 755 8505
imp 8506 92
all 8507
imp 8508 92
* 1 8505
+ 8510 130
= 3629 8511
imp 8512 92
all 8513
imp 8514 92
imp 8515 92
imp 8509 8516
imp 8517 92
* 5481 3104
s 8519
= 187 8520
imp 8521 92
all 8522
imp 8523 92
* 1 8520
+ 8525 17
= 3194 8526
imp 8527 92
all 8528
imp 8529 92
imp 8530 92
imp 8524 8531
imp 8532 92
= 7 8105
imp 8534 92
all 8535
imp 8536 92
+ 8110 5
= 2938 8538
imp 8539 92
all 8540
imp 8541 92
imp 8542 92
imp 8537 8543
imp 8544 92
imp 8545 2992
imp 8533 8546
imp 8518 8547
imp 8103 8548
all 8549
all 8550
= 7 3795
imp 8552 92
all 8553
imp 8554 92
+ 3800 5
= 3104 8556
imp 8557 92
all 8558
imp 8559 92
imp 8560 92
imp 8555 8561
imp 8562 92
imp 8563 2992
imp 3844 8564
imp 4173 8565
imp 4158 8566
all 8567
all 8568
all 8569
spec 8570 285 3452
spec 8551 17 8571
spec 8503 5 8572
spec 8450 1 8573
mp 7990 8574 3452
mp 8398 8575 3452
mp 8383 8576 3452
mp 5523 8577 3452
mp 2992 8368 8578
mp 5597 3452 8579
intro 8580
gen 8581
mp 5525 5542 8582
intro 8583
dne 8584
mp 5508 3452 8585
intro 8586
gen 8587
mp 5436 5453 8588
intro 8589
dne 8590
mp 5419 3452 8591
intro 8592
gen 8593
mp 5374 5391 8594
intro 8595
dne 8596
mp 5372 3452 8597
intro 8598
gen 8599
mp 5293 5323 8600
intro 8601
dne 8602
intro 8603
mp 4955 8604 3452
intro 8605
intro 8606
gen 8607
intro 8608
gen 8609
mp 4995 5291 8610
intro 8611
intro 8612
intro 8613
intro 8614
gen 8615
gen 8616
gen 8617
gen 8618
gen 8619
gen 8620
gen 8621
gen 8622
gen 8623
mp 3182 4951 8624
intro 8625
imp 1227 5457
imp 8627 92
imp 8628 92
all 8629
imp 8630 92
imp 5463 1436
imp 1430 8632
imp 8633 92
imp 8631 8634
imp 8635 92
imp 8636 92
imp 5455 8637
imp 8638 92
imp 8639 92
imp 1419 8640
imp 8641 92
imp 8642 92
all 8643
imp 8644 92
imp 2209 8645
imp 8646 2903
imp 8647 92
imp 8648 92
all 8649
imp 5569 92
all 8651
imp 8652 92
spec 1761 145 3452
spec 8653 5 8654
= 17 285
imp 8656 2923
imp 8656 92
imp 8658 1418
imp 8659 92
imp 8657 8660
imp 8661 92
= 1887 1
* 145 54
spec 56 145 3452
= 1887 1286
imp 8656 983
imp 8658 209
imp 8668 92
imp 8667 8669
imp 1282 5546
imp 8671 92
imp 8672 92
all 8673
imp 8674 92
imp 5552 1291
imp 1251 8676
imp 8677 92
imp 8675 8678
imp 8679 92
imp 8680 92
imp 5544 8681
imp 8682 92
imp 8683 92
imp 2669 8684
imp 8685 92
imp 8686 92
all 8687
imp 8688 92
imp 5795 8689
imp 8690 5818
imp 8691 92
imp 5901 983
imp 8693 5905
imp 8694 92
imp 8692 8695
= 5 609
imp 8697 983
imp 8697 92
imp 8699 209
imp 8700 92
imp 8698 8701
imp 8702 92
imp 5733 8703
all 8704
spec 2921 285 3452
mp 2514 8706 3452
spec 8705 17 8707
spec 8696 1 8708
mp 8648 8709 3452
mp 8667 3452 3452
intro 8711
intro 8712
mp 8670 8710 8713
intro 8714
dne 8715
mp 8656 8716 3452
refl 1431
law 8718
subst 8666 1 54 8717 8719
subst 8663 8664 145 8665 8720
= 5832 1301
imp 8722 92
all 8723
imp 8724 92
+ 1306 602
= 17 8726
imp 8727 92
all 8728
imp 8729 92
imp 8730 92
imp 8725 8731
imp 8732 92
imp 8733 92
imp 1298 8734
imp 8735 92
imp 8736 92
imp 265 8737
imp 8738 92
imp 8739 92
all 8740
imp 8741 92
imp 8742 92
all 8743
imp 8744 92
= 1 1887
imp 5820 8746
imp 7789 8747
= 652 7087
imp 8749 92
all 8750
imp 8751 92
+ 7092 145
= 17 8753
imp 8754 92
all 8755
imp 8756 92
imp 8757 92
imp 8752 8758
imp 8759 92
imp 8760 92
imp 7085 8761
imp 8762 92
imp 8763 92
imp 265 8764
imp 8765 92
imp 8766 92
all 8767
imp 8768 92
imp 8769 92
all 8770
imp 8771 92
* 602 17
= 1 8773
imp 2629 8774
imp 8772 8775
all 8776
imp 7319 1085
imp 8778 92
imp 8779 92
imp 265 8780
imp 8781 92
imp 8782 92
all 8783
imp 8784 92
imp 8785 92
all 8786
imp 8787 92
imp 2474 1421
imp 8789 92
imp 8790 92
all 8791
imp 8792 92
imp 1237 2322
imp 2221 8794
imp 8795 92
imp 8793 8796
imp 8797 92
imp 8798 92
imp 1420 8799
imp 8800 92
imp 8801 92
imp 2460 8802
imp 8803 92
imp 8804 92
all 8805
imp 8806 92
imp 2514 8807
imp 8808 2528
imp 8809 92
imp 8810 2630
imp 8788 8811
all 8812
all 8813
imp 7496 1085
imp 8815 92
imp 8816 92
imp 265 8817
imp 8818 92
imp 8819 92
all 8820
imp 8821 92
imp 8822 92
all 8823
imp 8824 92
imp 7330 1421
imp 8826 92
imp 8827 92
all 8828
imp 8829 92
imp 1237 7251
imp 7244 8831
imp 8832 92
imp 8830 8833
imp 8834 92
imp 8835 92
imp 1420 8836
imp 8837 92
imp 8838 92
imp 7316 8839
imp 8840 92
imp 8841 92
all 8842
imp 8843 92
imp 2232 8844
imp 8845 7352
imp 8846 92
imp 8847 2630
imp 8825 8848
all 8849
all 8850
all 8851
imp 8692 8852
imp 7664 1085
imp 8854 92
imp 8855 92
imp 265 8856
imp 8857 92
imp 8858 92
all 8859
imp 8860 92
imp 8861 92
all 8862
imp 8863 92
imp 8864 2631
all 8865
all 8866
all 8867
imp 5733 8868
all 8869
spec 2638 285 3452
spec 8870 17 8871
spec 8853 1 8872
mp 8648 8873 3452
spec 8814 145 8874
spec 8777 130 8875
spec 8748 5 8876
mp 8745 8877 3452
mp 2884 8878 3452
subst 2028 1431 145 8721 8879
intro 8880
mp 8657 3452 8881
* 145 0
spec 49 145 3452
mp 8668 3452 3452
intro 8885
intro 8886
mp 8670 8710 8887
intro 8888
dne 8889
mp 8658 8890 3452
subst 8666 1 0 8891 8719
subst 8663 8883 0 8884 8892
subst 2028 1431 0 8893 8879
intro 8894
mp 8659 8882 8895
intro 8896
mp 8662 3452 8897
intro 8898
gen 8899
mp 8650 8655 8900
intro 8901
dne 8902
intro 8903
gen 8904
gen 8905
intro 8906
intro 8907
gen 8908
gen 8909
gen 8910
mp 2937 8626 8911
intro 8912
imp 1227 1735
imp 8914 92
imp 8915 92
all 8916
imp 8917 92
imp 1390 1436
imp 1430 8919
imp 8920 92
imp 8918 8921
imp 8922 92
imp 8923 92
imp 1733 8924
imp 8925 92
imp 8926 92
imp 1419 8927
imp 8928 92
imp 8929 92
all 8930
imp 8931 92
imp 2209 8932
imp 8933 2903
imp 8934 92
imp 1282 1591
imp 8936 92
imp 8937 92
all 8938
imp 8939 92
imp 1556 1291
imp 1251 8941
imp 8942 92
imp 8940 8943
imp 8944 92
imp 8945 92
imp 1575 8946
imp 8947 92
imp 8948 92
imp 2669 8949
imp 8950 92
imp 8951 92
all 8952
imp 8953 92
imp 5795 8954
imp 8955 5818
imp 8956 92
imp 8957 983
spec 2770 17 3452
mp 2209 8959 3452
spec 8958 1 8960
imp 1654 1236
imp 1183 863
all 8963
all 8964
imp 8965 1370
imp 8966 92
imp 8967 92
imp 265 8968
imp 8969 92
imp 8970 92
all 8971
imp 8972 92
imp 8973 92
all 8974
imp 8975 92
imp 8976 1591
imp 8977 92
imp 8978 92
all 8979
imp 8980 92
imp 1556 1622
imp 1688 8982
imp 8983 92
imp 8981 8984
imp 8985 92
imp 8986 92
imp 2298 8987
imp 8988 92
imp 8989 92
imp 8962 8990
imp 8991 92
imp 8992 92
all 8993
imp 8994 92
imp 2764 8995
imp 2780 1418
imp 8997 92
imp 8996 8998
imp 8999 92
subst 9000 5 17 3452 3452
mp 8935 8961 9001
intro 9002
mp 2912 3452 9003
imp 2905 210
all 9005
imp 3531 210
all 9007
imp 9008 5756
imp 5795 9009
spec 2805 17 3452
spec 9010 5 9011
mp 2209 9012 3452
imp 1326 2440
imp 9014 92
imp 9015 92
all 9016
imp 9017 92
imp 9018 5803
imp 9019 92
imp 9020 92
imp 2241 9021
imp 9022 92
imp 9023 92
imp 6932 9024
imp 9025 92
imp 9026 92
all 9027
imp 9028 92
imp 5795 9029
imp 9030 6961
imp 9031 92
imp 5820 2028
imp 9032 9033
imp 1510 1236
imp 5454 1236
imp 1183 1530
all 9037
all 9038
imp 9039 1370
imp 9040 92
imp 9041 92
imp 265 9042
imp 9043 92
imp 9044 92
all 9045
imp 9046 92
imp 9047 92
all 9048
imp 9049 92
imp 9050 5457
imp 9051 92
imp 9052 92
all 9053
imp 9054 92
imp 9055 7061
imp 9056 92
imp 9057 92
imp 9036 9058
imp 9059 92
imp 9060 92
imp 9035 9061
imp 9062 92
imp 9063 92
all 9064
imp 9065 92
imp 2604 9066
imp 2625 1418
imp 9068 92
imp 9067 9069
imp 9070 92
imp 7075 122
imp 9071 9072
all 9073
imp 5543 1236
imp 2859 5546
imp 9076 92
imp 9077 92
all 9078
imp 9079 92
imp 9080 5690
imp 9081 92
imp 9082 92
imp 9075 9083
imp 9084 92
imp 9085 92
imp 2848 9086
imp 9087 92
imp 9088 92
all 9089
imp 9090 92
imp 2209 9091
imp 9092 2882
imp 9093 92
imp 5704 122
imp 9094 9095
all 9096
all 9097
spec 2910 130 3452
spec 9098 17 9099
spec 9074 5 9100
spec 9034 1 9101
mp 2884 9102 3452
mp 2905 9103 3452
subst 210 5 1 9104 3452
intro 9105
gen 9106
mp 9006 9013 9107
refl 17
law 9109
subst 1802 17 5 9108 9110
mp 2065 3452 9111
intro 9112
dne 9113
intro 9114
mp 2914 9004 9115
intro 9116
intro 9117
gen 9118
gen 9119
intro 9120
gen 9121
mp 2922 8913 9122
intro 9123
mp 2902 3452 3452
intro 9125
intro 9126
mp 2904 3452 9127
intro 9128
dne 9129
mp 2880 9130 3452
subst 2758 1 0 9131 5185
mp 2881 3452 3452
intro 9133
intro 9134
mp 2883 3452 9135
intro 9136
dne 9137
mp 2880 9138 3452
subst 2028 0 1 9132 9139
mp 122 3452 9140
intro 9141
imp 5814 2028
imp 9029 9143
imp 7072 122
imp 9066 9145
all 9146
imp 2312 1735
imp 9148 92
imp 9149 92
all 9150
imp 9151 92
imp 1390 2322
imp 2221 9153
imp 9154 92
imp 9152 9155
imp 9156 92
imp 9157 92
imp 1354 9158
imp 9159 92
imp 9160 92
imp 2297 9161
imp 9162 92
imp 9163 92
all 9164
imp 9165 92
imp 2474 1735
imp 9167 92
imp 9168 92
all 9169
imp 9170 92
imp 9171 9155
imp 9172 92
imp 9173 92
imp 1733 9174
imp 9175 92
imp 9176 92
imp 2460 9177
imp 9178 92
imp 9179 92
all 9180
imp 9181 92
imp 9182 122
imp 9166 9183
all 9184
all 9185
spec 2846 17 3452
spec 9186 130 9187
spec 9147 5 9188
spec 9144 1 9189
mp 2879 3452 3452
intro 9191
intro 9192
mp 2883 3452 9193
intro 9194
dne 9195
mp 2209 9196 3452
mp 2878 9190 9197
mp 2901 3452 3452
intro 9199
intro 9200
mp 2904 3452 9201
intro 9202
dne 9203
mp 2209 9204 3452
mp 2900 9198 9205
mp 122 3452 9206
intro 9207
mp 2880 9142 9208
intro 9209
dne 9210
intro 9211
intro 9212
gen 9213
gen 9214
gen 9215
gen 9216
mp 2911 9124 9217
intro 9218
imp 9050 1591
imp 9220 92
imp 9221 92
all 9222
imp 9223 92
imp 9224 1604
imp 9225 92
imp 9226 92
imp 2298 9227
imp 9228 92
imp 9229 92
imp 9035 9230
imp 9231 92
imp 9232 92
all 9233
= 1382 285
imp 9235 92
imp 1544 9236
imp 9237 92
imp 9238 92
all 9239
imp 9240 92
= 1557 17
imp 9242 92
all 9243
imp 9244 92
imp 9245 92
imp 1556 9246
imp 1555 9247
imp 9248 92
imp 9241 9249
imp 9250 92
imp 9251 92
imp 1513 9252
imp 9253 92
imp 9254 92
imp 1511 9255
imp 9256 92
imp 2239 1512
imp 2233 1512
imp 5601 2258
all 9260
all 9261
imp 9262 6985
imp 9263 92
imp 9264 92
imp 265 9265
imp 9266 92
imp 9267 92
all 9268
imp 9269 92
imp 9270 92
all 9271
imp 9272 92
= 1061 602
imp 9274 92
imp 9273 9275
imp 9276 92
imp 9277 92
all 9278
imp 9279 92
= 2280 130
imp 9281 92
all 9282
imp 9283 92
imp 9284 92
imp 2234 9285
imp 2221 9286
imp 9287 92
imp 9280 9288
imp 9289 92
imp 9290 92
imp 9259 9291
imp 9292 92
imp 9293 92
imp 9258 9294
imp 9295 92
imp 2272 2440
imp 9297 92
imp 9298 92
all 9299
imp 9300 92
imp 9301 2448
imp 9302 92
imp 9303 92
imp 2241 9304
imp 9305 92
imp 9306 92
imp 2240 9307
imp 9308 92
= 145 130
imp 9309 9310
imp 9296 9311
imp 7199 2233
imp 5454 2233
imp 4955 7218
all 9315
all 9316
imp 9317 7101
imp 9318 92
imp 9319 92
imp 265 9320
imp 9321 92
imp 9322 92
all 9323
imp 9324 92
imp 9325 92
all 9326
imp 9327 92
* 1 145
= 9329 609
imp 9330 92
imp 9328 9331
imp 9332 92
imp 9333 92
all 9334
imp 9335 92
= 7246 145
imp 9337 92
all 9338
imp 9339 92
imp 9340 92
imp 5463 9341
imp 7244 9342
imp 9343 92
imp 9336 9344
imp 9345 92
imp 9346 92
imp 9314 9347
imp 9348 92
imp 9349 92
imp 9313 9350
imp 9351 92
imp 7330 5457
imp 9353 92
imp 9354 92
all 9355
imp 9356 92
imp 5463 7251
imp 7244 9358
imp 9359 92
imp 9357 9360
imp 9361 92
imp 9362 92
imp 5455 9363
imp 9364 92
imp 9365 92
imp 7316 9366
imp 9367 92
= 285 5
imp 9368 9369
imp 9352 9370
all 9371
imp 7375 5454
imp 5543 5454
imp 5881 7395
all 9375
all 9376
* 5570 5
s 9378
= 755 9379
imp 9380 92
all 9381
imp 9382 92
* 1 9379
+ 9384 130
= 17 9385
imp 9386 92
all 9387
imp 9388 92
imp 9389 92
imp 9383 9390
imp 9391 92
imp 9392 92
imp 9377 9393
imp 9394 92
imp 9395 92
imp 265 9396
imp 9397 92
imp 9398 92
all 9399
imp 9400 92
imp 9401 92
all 9402
imp 9403 92
= 1061 780
imp 9405 92
imp 9404 9406
imp 9407 92
imp 9408 92
all 9409
imp 9410 92
= 7423 130
imp 9412 92
all 9413
imp 9414 92
imp 9415 92
imp 5552 9416
imp 7421 9417
imp 9418 92
imp 9411 9419
imp 9420 92
imp 9421 92
imp 9374 9422
imp 9423 92
imp 9424 92
imp 9373 9425
imp 9426 92
imp 7507 5546
imp 9428 92
imp 9429 92
all 9430
imp 9431 92
imp 5552 7428
imp 7421 9433
imp 9434 92
imp 9432 9435
imp 9436 92
imp 9437 92
imp 5544 9438
imp 9439 92
imp 9440 92
imp 7493 9441
imp 9442 92
= 602 5
imp 9443 9444
imp 9427 9445
all 9446
all 9447
imp 5707 1353
= 1061 813
imp 9450 92
imp 7586 9451
imp 9452 92
imp 9453 92
all 9454
imp 9455 92
= 7596 130
imp 9457 92
all 9458
imp 9459 92
imp 9460 92
imp 5716 9461
imp 7595 9462
imp 9463 92
imp 9456 9464
imp 9465 92
imp 9466 92
imp 9449 9467
imp 9468 92
imp 9469 92
imp 7556 9470
imp 9471 92
imp 7675 5710
imp 9473 92
imp 9474 92
all 9475
imp 9476 92
imp 5716 7601
imp 7595 9478
imp 9479 92
imp 9477 9480
imp 9481 92
imp 9482 92
imp 5708 9483
imp 9484 92
imp 9485 92
imp 7661 9486
imp 9487 92
imp 9488 1613
imp 9472 9489
all 9490
all 9491
all 9492
= 6854 54
imp 9494 92
all 9495
imp 9496 92
imp 9497 1353
* 5 3183
s 9499
+ 9500 1
= 9501 291
imp 9502 92
all 9503
imp 9504 92
+ 296 9499
= 145 9506
imp 9507 92
all 9508
imp 9509 92
imp 9510 92
imp 9505 9511
imp 9512 92
imp 284 9513
imp 1295 9514
all 9515
all 9516
imp 9517 1315
imp 9518 92
imp 9519 92
imp 265 9520
imp 9521 92
imp 9522 92
all 9523
imp 9524 92
imp 9525 92
all 9526
imp 9527 92
imp 9528 1546
imp 9529 92
imp 9530 92
all 9531
imp 9532 92
= 250 1514
imp 9534 92
all 9535
imp 9536 92
* 1514 1
= 9538 130
imp 9539 92
all 9540
imp 9541 92
imp 9542 92
imp 1556 9543
imp 9537 9544
imp 9545 92
imp 9533 9546
imp 9547 92
imp 9548 92
imp 1513 9549
imp 9550 92
imp 9551 92
imp 9498 9552
imp 9553 92
imp 9497 1418
imp 1014 9514
all 9556
all 9557
imp 9558 1049
imp 9559 92
imp 9560 92
imp 265 9561
imp 9562 92
imp 9563 92
all 9564
imp 9565 92
imp 9566 92
all 9567
imp 9568 92
imp 9569 1591
imp 9570 92
imp 9571 92
all 9572
imp 9573 92
= 9538 5
imp 9575 92
all 9576
imp 9577 92
imp 9578 92
imp 1556 9579
imp 9537 9580
imp 9581 92
imp 9574 9582
imp 9583 92
imp 9584 92
imp 1575 9585
imp 9586 92
imp 9587 92
imp 9555 9588
imp 9589 92
imp 9590 1613
imp 9554 9591
all 9592
all 9593
all 9594
all 9595
spec 1620 285 3452
spec 9596 145 9597
spec 9493 130 9598
spec 9448 5 9599
spec 9372 17 9600
spec 9312 1 9601
mp 9257 9602 3452
mp 9232 9603 3452
mp 3032 3452 9604
intro 9605
gen 9606
mp 9234 3452 9607
intro 9608
dne 9609
mp 37 3452 9610
intro 9611
gen 9612
mp 2824 3452 9613
intro 9614
dne 9615
intro 9616
intro 9617
gen 9618
gen 9619
gen 9620
gen 9621
mp 2847 9219 9622
intro 9623
imp 374 2758
imp 2758 374
imp 9626 92
imp 9625 9627
spec 2778 1 3452
spec 2777 5 9629
imp 5345 335
all 9631
imp 9632 2764
spec 2789 5 3452
spec 9633 1 9634
spec 9005 1 3452
mp 1757 9636 3452
mp 209 9637 5669
intro 9638
mp 5196 5668 9639
intro 9640
gen 9641
mp 2787 9635 9642
mp 2764 9630 9643
mp 1696 9644 3452
mp 9625 3452 3452
intro 9646
intro 9647
mp 9628 9645 9648
intro 9649
dne 9650
imp 5345 210
all 9652
imp 9653 506
spec 2801 5 3452
spec 9654 1 9655
mp 2799 9656 3452
mp 374 9651 9657
subst 2758 1 5 9658 5185
intro 9659
intro 9660
gen 9661
gen 9662
mp 2806 9624 9663
intro 9664
imp 9632 506
spec 2796 5 3452
spec 9666 1 9667
mp 2787 9668 9642
intro 9669
gen 9670
gen 9671
mp 2802 9665 9672
intro 9673
imp 5345 92
all 9675
imp 9676 92
spec 1761 5 3452
spec 9677 1 9678
imp 2905 335
spec 9680 1 3452
mp 1757 9681 3452
mp 335 8200 9682
imp 2905 209
= 73 130
imp 9685 92
all 9686
imp 9687 92
imp 9688 92
imp 587 92
imp 3531 209
all 9691
imp 9690 9692
spec 2793 17 3452
spec 9693 5 9694
mp 9689 9695 3452
spec 9684 1 9696
mp 1757 9697 3452
subst 2758 1 0 9698 5185
mp 5195 9683 9699
mp 92 3452 9700
intro 9701
gen 9702
mp 1759 9679 9703
intro 9704
dne 9705
intro 9706
dne 9707
intro 9708
gen 9709
gen 9710
mp 2797 9674 9711
intro 9712
mp 1699 3452 3452
intro 9714
intro 9715
mp 1756 3452 9716
intro 9717
dne 9718
mp 1698 9719 3452
mp 209 3452 9720
intro 9721
imp 2900 209
imp 2688 209
all 9724
imp 1485 9725
spec 1629 5 3452
spec 9726 17 9727
mp 9689 9728 3452
spec 9723 1 9729
mp 1755 3452 3452
intro 9731
intro 9732
mp 1756 3452 9733
intro 9734
dne 9735
mp 1696 9736 3452
mp 1754 9730 9737
mp 209 3452 9738
intro 9739
mp 1698 9722 9740
intro 9741
dne 9742
intro 9743
gen 9744
intro 9745
gen 9746
gen 9747
mp 2794 9713 9748
intro 9749
imp 2780 9692
spec 2784 17 3452
spec 9751 5 9752
mp 1698 9753 3452
spec 9684 1 9754
mp 1757 9755 3452
subst 2758 1 0 9756 5185
mp 5195 9683 9757
mp 92 3452 9758
intro 9759
gen 9760
mp 1759 9679 9761
intro 9762
dne 9763
intro 9764
dne 9765
intro 9766
gen 9767
gen 9768
mp 2790 9750 9769
intro 9770
intro 9720
gen 9772
intro 9773
gen 9774
gen 9775
mp 2785 9771 9776
intro 9777
= 5 54
imp 9779 92
mp 2761 3452 3452
intro 9781
intro 9782
mp 2763 3452 9783
intro 9784
dne 9785
spec 2760 5 9786
mp 930 9787 3452
= 54 5
= 54 1
imp 9790 92
imp 2734 9791
spec 207 54 3452
spec 9792 5 9793
mp 1688 3452 3452
intro 9795
intro 9796
mp 1695 3452 9797
intro 9798
dne 9799
mp 1688 9794 9800
refl 5
law 9802
subst 1690 5 54 3452 9803
mp 9789 9801 9804
intro 9805
mp 9780 9788 9806
intro 9807
mp 2772 3452 9808
spec 95 5 3452
subst 934 5 1 3452 9810
intro 9811
mp 2154 9809 9812
intro 9813
intro 9814
intro 9815
gen 9816
gen 9817
mp 2779 9778 9818
intro 9819
imp 8932 983
spec 2756 5 3452
mp 1688 9822 9800
spec 9821 1 9823
mp 2765 3452 3452
intro 9825
intro 9826
mp 2766 3452 9827
intro 9828
dne 9829
mp 1696 9830 3452
mp 2753 9824 9831
intro 9832
gen 9833
intro 9834
gen 9835
mp 2771 9820 9836
intro 9837
imp 2699 955
all 9839
all 9840
= 652 2704
imp 9842 92
all 9843
imp 9844 92
+ 2709 145
= 17 9846
imp 9847 92
all 9848
imp 9849 92
imp 9850 92
imp 9845 9851
imp 9852 92
imp 9853 92
imp 9841 9854
imp 9855 92
imp 9856 92
imp 265 9857
imp 9858 92
imp 9859 92
all 9860
imp 9861 92
imp 9862 92
all 9863
imp 9864 92
imp 2699 863
all 9866
all 9867
= 3464 2704
imp 9869 92
all 9870
imp 9871 92
+ 2709 285
= 17 9873
imp 9874 92
all 9875
imp 9876 92
imp 9877 92
imp 9872 9878
imp 9879 92
imp 9880 92
imp 9868 9881
imp 9882 92
imp 9883 92
imp 265 9884
imp 9885 92
imp 9886 92
all 9887
imp 9888 92
imp 9889 92
all 9890
imp 9891 92
imp 9892 9821
imp 2699 1030
all 9894
all 9895
imp 9896 9854
imp 9897 92
imp 9898 92
imp 265 9899
imp 9900 92
imp 9901 92
all 9902
imp 9903 92
imp 9904 92
all 9905
imp 9906 92
imp 2688 983
imp 9907 9908
all 9909
imp 1216 1085
imp 9911 92
imp 9912 92
imp 265 9913
imp 9914 92
imp 9915 92
all 9916
imp 9917 92
imp 9918 92
all 9919
imp 9920 92
imp 2623 1690
imp 9921 9922
all 9923
all 9924
imp 1483 9925
spec 2694 5 3452
spec 9926 54 9927
mp 1688 9928 3452
spec 9910 5 9929
spec 9893 1 9930
spec 2729 5 3452
mp 9865 9931 9932
mp 2753 9933 3452
intro 9934
gen 9935
intro 9936
gen 9937
mp 2757 9838 9938
intro 9939
imp 9841 2718
imp 9941 92
imp 9942 92
imp 265 9943
imp 9944 92
imp 9945 92
all 9946
imp 9947 92
imp 9948 92
all 9949
imp 9950 92
spec 59 1 3452
* 130 145
s 9953
+ 9954 1
= 9955 2704
imp 9956 92
all 9957
imp 9958 92
+ 2709 9953
= 17 9960
imp 9961 92
all 9962
imp 9963 92
imp 9964 92
imp 9959 9965
imp 9966 92
imp 9967 92
imp 9841 9968
imp 9969 92
imp 9970 92
imp 265 9971
imp 9972 92
imp 9973 92
all 9974
imp 9975 92
imp 9976 92
all 9977
imp 9978 92
imp 982 9979
spec 920 1 3452
spec 919 0 9981
spec 9980 54 9982
spec 320 1 3452
mp 320 9983 9984
subst 9951 58 1 9952 9985
gen 9986
mp 2730 9940 9987
intro 9988
imp 1589 1735
imp 9990 92
imp 9991 92
all 9992
imp 9993 92
imp 1390 1601
imp 1555 9995
imp 9996 92
imp 9994 9997
imp 9998 92
imp 9999 92
imp 1733 10000
imp 10001 92
imp 10002 92
imp 1574 10003
imp 10004 92
imp 10005 92
all 10006
imp 10007 92
imp 10008 1802
imp 1418 1236
= 55 17
imp 10011 92
imp 2859 10012
imp 10013 92
imp 10014 92
all 10015
imp 10016 92
= 1431 54
imp 10018 92
all 10019
imp 10020 92
imp 10021 92
imp 2415 10022
imp 1430 10023
imp 10024 92
imp 10017 10025
imp 10026 92
imp 10027 92
imp 10010 10028
imp 10029 92
imp 10030 92
imp 2848 10031
imp 10032 92
imp 1236 1353
imp 1326 1421
imp 10035 92
imp 10036 92
all 10037
imp 10038 92
imp 10039 2677
imp 10040 92
imp 10041 92
imp 10034 10042
imp 10043 92
imp 10044 92
imp 6932 10045
imp 10046 92
imp 2490 5789
all 10048
imp 10047 10049
imp 7330 2440
imp 10051 92
imp 10052 92
all 10053
imp 10054 92
imp 2234 7251
imp 7244 10056
imp 10057 92
imp 10055 10058
imp 10059 92
imp 10060 92
imp 3509 10061
imp 10062 92
imp 10063 92
imp 7316 10064
imp 10065 92
imp 10066 92
all 10067
imp 10068 92
imp 10069 1690
all 10070
imp 10005 10071
all 10072
imp 7526 1690
all 10074
imp 8804 10075
all 10076
all 10077
spec 1771 130 3452
spec 10078 5 10079
spec 10073 17 10080
spec 10050 54 10081
imp 209 1353
imp 1326 2642
imp 10084 92
imp 10085 92
all 10086
imp 10087 92
= 1286 54
imp 10089 92
all 10090
imp 10091 92
imp 10092 92
imp 210 10093
imp 1251 10094
imp 10095 92
imp 10088 10096
imp 10097 92
imp 10098 92
imp 10083 10099
imp 10100 92
imp 10101 92
imp 6932 10102
imp 10103 92
imp 2859 10104
imp 1251 10105
imp 773 1268
all 10107
all 10108
imp 10109 867
imp 10110 92
imp 10111 92
imp 265 10112
imp 10113 92
imp 10114 92
all 10115
imp 10116 92
imp 10117 92
all 10118
imp 10119 92
imp 1589 2642
imp 10121 92
imp 10122 92
all 10123
imp 10124 92
= 1557 54
imp 10126 92
all 10127
imp 10128 92
imp 10129 92
imp 210 10130
imp 1555 10131
imp 10132 92
imp 10125 10133
imp 10134 92
imp 10135 92
imp 2640 10136
imp 10137 92
imp 10138 92
imp 1574 10139
imp 10140 92
imp 10120 10141
imp 1555 10142
all 10143
spec 2667 130 3452
spec 10144 17 10145
spec 10106 5 10146
mp 1430 10147 3452
mp 1096 10148 3452
mp 10033 10082 10149
spec 10009 1 10150
mp 2688 10151 3452
intro 10152
intro 10153
gen 10154
gen 10155
intro 10156
gen 10157
gen 10158
mp 2695 9989 10159
intro 10160
= 250 54
imp 10162 92
all 10163
imp 10164 92
spec 199 54 3452
imp 725 2734
imp 1430 10167
imp 126 2734
imp 1688 10169
all 10170
spec 143 249 3452
spec 10171 17 10172
spec 10168 54 10173
mp 1483 10174 3452
mp 1469 10175 3452
mp 10165 10166 10176
intro 10177
dne 10178
intro 10179
mp 1470 3452 10180
mp 1483 8218 3452
mp 583 8204 10182
spec 8203 5 10183
spec 8201 1 10184
mp 878 10185 3452
mp 335 8200 10186
mp 5195 10187 8231
intro 10188
mp 209 10189 3452
intro 10190
dne 10191
intro 10192
mp 2640 3452 10193
imp 56 92
imp 878 10195
imp 10196 92
spec 2645 1 3452
spec 56 1 3452
mp 56 8337 10199
intro 10200
mp 10197 10198 10201
intro 10202
mp 2647 3452 10203
= 17 54
= 54 17
spec 9792 17 9793
mp 1483 10207 3452
subst 1802 17 54 3452 9110
mp 10206 10208 10209
intro 10210
spec 1649 17 3452
mp 2651 10212 3452
mp 10205 10211 10213
intro 10214
intro 10215
intro 10216
mp 2654 10204 10217
intro 10218
mp 2657 10194 10219
intro 10220
mp 2660 10181 10221
intro 10222
intro 10223
intro 10224
gen 10225
gen 10226
gen 10227
mp 2668 10161 10228
intro 10229
imp 5349 1268
all 10231
all 10232
s 653
* 10234 5
s 10235
= 652 10236
imp 10237 92
all 10238
imp 10239 92
* 1 10236
+ 10241 145
= 17 10242
imp 10243 92
all 10244
imp 10245 92
imp 10246 92
imp 10240 10247
imp 10248 92
imp 10249 92
imp 10233 10250
imp 10251 92
imp 10252 92
imp 265 10253
imp 10254 92
imp 10255 92
all 10256
imp 10257 92
imp 10258 92
all 10259
imp 10260 92
= 1 270
imp 2629 10262
imp 10261 10263
all 10264
all 10265
imp 2634 10266
all 10267
imp 269 1118
all 10269
all 10270
= 652 252
imp 10272 92
all 10273
imp 10274 92
+ 257 145
= 17 10276
imp 10277 92
all 10278
imp 10279 92
imp 10280 92
imp 10275 10281
imp 10282 92
imp 10283 92
imp 10271 10284
imp 10285 92
imp 10286 92
imp 265 10287
imp 10288 92
imp 10289 92
all 10290
imp 10291 92
imp 10292 92
all 10293
imp 10294 92
imp 5795 2688
imp 10296 5818
imp 10297 92
* 0 17
= 1 10299
imp 10298 10300
imp 10295 10301
all 10302
all 10303
ind 2634
* 0 130
= 1 10306
spec 52 17 3452
refl 10299
law 10309
subst 10307 10299 0 10308 10310
imp 1282 1661
imp 10312 92
imp 10313 92
all 10314
imp 10315 92
imp 1667 1291
imp 1251 10317
imp 10318 92
imp 10316 10319
imp 10320 92
imp 10321 92
imp 1659 10322
imp 10323 92
imp 10324 92
imp 2669 10325
imp 10326 92
imp 10327 92
all 10328
imp 10329 92
imp 5795 10330
imp 10331 5818
imp 10332 92
imp 1589 1661
imp 10334 92
imp 10335 92
all 10336
imp 10337 92
imp 1667 1601
imp 1555 10339
imp 10340 92
imp 10338 10341
imp 10342 92
imp 10343 92
imp 1659 10344
imp 10345 92
imp 10346 92
imp 1574 10347
imp 10348 92
imp 10349 92
all 10350
imp 10351 92
imp 2604 10352
imp 10353 2627
imp 10354 92
imp 10355 209
spec 1704 130 3452
spec 10356 1 10357
imp 9050 7719
imp 10359 92
imp 10360 92
all 10361
imp 10362 92
imp 10363 7727
imp 10364 92
imp 10365 92
imp 10010 10366
imp 10367 92
imp 10368 92
imp 9035 10369
imp 10370 92
imp 10371 92
all 10372
imp 10373 92
imp 2604 10374
imp 10375 9069
imp 10376 92
imp 269 1268
all 10378
all 10379
imp 10380 971
imp 10381 92
imp 10382 92
imp 265 10383
imp 10384 92
imp 10385 92
all 10386
imp 10387 92
imp 10388 92
all 10389
imp 10390 92
imp 10391 983
spec 985 145 3452
spec 10392 5 10393
mp 10295 10394 3452
subst 10377 5 54 10395 3452
mp 10333 10358 10396
subst 122 0 10299 10311 10397
intro 10398
intro 10399
gen 10400
gen 10401
mp 10304 10305 10402
* 1 602
= 17 10404
imp 10405 92
imp 9050 10406
imp 10407 92
imp 10408 92
all 10409
imp 5396 1530
all 10411
all 10412
* 7956 5
s 10414
= 755 10415
imp 10416 92
all 10417
imp 10418 92
* 1 10415
+ 10420 130
= 17 10421
imp 10422 92
all 10423
imp 10424 92
imp 10425 92
imp 10419 10426
imp 10427 92
imp 10428 92
imp 10413 10429
imp 10430 92
imp 10431 92
imp 265 10432
imp 10433 92
imp 10434 92
all 10435
imp 10436 92
imp 10437 92
all 10438
imp 10439 92
* 1 609
= 5 10441
imp 10442 92
imp 2272 10443
imp 10444 92
imp 10445 92
all 10446
imp 10447 92
imp 10440 10448
imp 883 2258
all 10450
all 10451
imp 10452 999
imp 10453 92
imp 10454 92
imp 265 10455
imp 10456 92
imp 10457 92
all 10458
imp 10459 92
imp 10460 92
all 10461
imp 10462 92
* 1 780
= 5 10464
imp 10465 92
imp 7330 10466
imp 10467 92
imp 10468 92
all 10469
imp 10470 92
imp 10463 10471
all 10472
spec 1071 285 3452
spec 10473 17 10474
spec 10449 5 10475
mp 10261 10476 3452
= 5 517
imp 8847 92
all 10479
spec 1761 1 3452
spec 1760 285 10481
= 17 3054
+ 1 285
+ 5 602
= 10485 1
* 145 285
+ 10487 285
* 653 602
= 1 10489
= 10489 1
+ 54 145
* 10492 285
+ 54 285
* 10494 602
= 10495 1
+ 285 10487
+ 1 602
= 1506 10498
spec 15 285 3452
spec 10499 10487 10500
* 54 285
+ 10502 10487
* 54 602
* 285 602
+ 10504 10505
+ 1 10505
= 10506 10507
spec 59 285 3452
refl 10503
law 10510
subst 10508 10502 285 10509 10511
* 10494 1
+ 58 1286
= 10513 10514
+ 54 5
* 10516 1
+ 58 62
= 10517 10518
all 10519
spec 83 54 3452
spec 10520 145 10521
spec 10515 285 10522
subst 10496 10503 10497 10512 10523
subst 10496 10497 10488 10501 10524
= 10489 10404
= 653 1
+ 145 54
= 1347 10484
spec 15 145 3452
spec 10529 54 10530
+ 285 54
= 1 10532
= 10532 1
+ 145 0
s 10535
+ 285 0
s 10537
= 10538 211
add0 145
law 10540
refl 10536
law 10542
subst 10539 10535 145 10541 10543
addS 145 0
law 10545
subst 10534 10536 651 10544 10546
refl 10528
law 10548
subst 10533 10528 651 10547 10549
subst 10527 10528 10492 10531 10550
refl 3054
law 10552
subst 10526 651 10492 10551 10553
subst 10491 10493 10488 10525 10554
subst 10490 3054 10488 10555 10553
= 10485 10498
= 652 1301
imp 10558 92
all 10559
imp 10560 92
+ 1306 145
= 17 10562
imp 10563 92
all 10564
imp 10565 92
imp 10566 92
imp 10561 10567
imp 10568 92
imp 10569 92
imp 2261 10570
imp 10571 92
imp 10572 92
imp 265 10573
imp 10574 92
imp 10575 92
all 10576
imp 10577 92
imp 10578 92
all 10579
imp 10580 92
imp 5601 7218
all 10582
all 10583
= 3464 6971
imp 10585 92
all 10586
imp 10587 92
+ 6976 285
= 17 10589
imp 10590 92
all 10591
imp 10592 92
imp 10593 92
imp 10588 10594
imp 10595 92
imp 10596 92
imp 10584 10597
imp 10598 92
imp 10599 92
imp 265 10600
imp 10601 92
imp 10602 92
all 10603
imp 10604 92
imp 10605 92
all 10606
imp 10607 92
imp 7507 1735
imp 10609 92
imp 10610 92
all 10611
imp 10612 92
imp 1390 7428
imp 7421 10614
imp 10615 92
imp 10613 10616
imp 10617 92
imp 10618 92
imp 1733 10619
imp 10620 92
imp 10621 92
imp 7493 10622
imp 10623 92
imp 10624 92
all 10625
imp 10626 92
imp 7370 10627
imp 10628 7529
imp 10629 92
= 1 10505
imp 10630 10631
imp 10608 10632
imp 4955 7395
all 10634
all 10635
imp 10636 8761
imp 10637 92
imp 10638 92
imp 265 10639
imp 10640 92
imp 10641 92
all 10642
imp 10643 92
imp 10644 92
all 10645
imp 10646 92
imp 7675 1421
imp 10648 92
imp 10649 92
all 10650
imp 10651 92
imp 1237 7601
imp 7595 10653
imp 10654 92
imp 10652 10655
imp 10656 92
imp 10657 92
imp 1420 10658
imp 10659 92
imp 10660 92
imp 7661 10661
imp 10662 92
imp 10663 92
all 10664
imp 10665 92
imp 7550 10666
imp 10667 7697
imp 10668 92
* 602 609
= 1 10670
imp 10669 10671
imp 10647 10672
all 10673
spec 10674 5 3452
spec 10633 1 10675
mp 10581 10676 3452
mp 8847 10677 3452
refl 10484
law 10679
subst 10557 1 10487 10678 10680
subst 10486 10488 3054 10556 10681
imp 7199 5454
imp 5707 5454
imp 5881 7218
all 10685
all 10686
imp 10687 9393
imp 10688 92
imp 10689 92
imp 265 10690
imp 10691 92
imp 10692 92
all 10693
imp 10694 92
imp 10695 92
all 10696
imp 10697 92
imp 10698 5710
imp 10699 92
imp 10700 92
all 10701
imp 10702 92
imp 10703 7338
imp 10704 92
imp 10705 92
imp 10684 10706
imp 10707 92
imp 10708 92
imp 10683 10709
imp 10710 92
imp 10711 92
all 10712
imp 10713 92
imp 2232 10714
imp 7267 2233
imp 10716 92
imp 10715 10717
imp 10718 92
* 17 780
= 10720 0
imp 10721 1353
* 130 813
= 67 10723
imp 10724 92
imp 7232 10725
imp 10726 92
imp 10727 92
all 10728
imp 10729 92
imp 10721 92
imp 10731 7251
imp 7244 10732
imp 10733 92
imp 10730 10734
imp 10735 92
imp 10736 92
imp 10722 10737
imp 10738 92
imp 10739 92
imp 7200 10740
imp 10741 92
imp 10742 92
all 10743
imp 10744 92
imp 2232 10745
imp 10746 7269
imp 10747 92
imp 7375 1512
= 10723 0
imp 10750 1512
imp 5601 7395
all 10752
all 10753
imp 10754 6985
imp 10755 92
imp 10756 92
imp 265 10757
imp 10758 92
imp 10759 92
all 10760
imp 10761 92
imp 10762 92
all 10763
imp 10764 92
* 145 1252
= 67 10766
imp 10767 92
imp 10765 10768
imp 10769 92
imp 10770 92
all 10771
imp 10772 92
imp 10750 92
imp 10774 7428
imp 7421 10775
imp 10776 92
imp 10773 10777
imp 10778 92
imp 10779 92
imp 10751 10780
imp 10781 92
imp 10782 92
imp 10749 10783
imp 10784 92
imp 10785 92
all 10786
imp 10787 92
imp 7370 10788
imp 7444 1353
imp 10790 92
imp 10789 10791
imp 10792 92
imp 7465 1735
imp 10794 92
imp 10795 92
all 10796
imp 10797 92
imp 10798 10616
imp 10799 92
imp 10800 92
imp 1354 10801
imp 10802 92
imp 10803 92
imp 7449 10804
imp 10805 92
imp 10806 92
all 10807
imp 10808 92
imp 7370 10809
imp 10810 7490
imp 10811 92
imp 7507 7028
imp 10813 92
imp 10814 92
all 10815
imp 10816 92
imp 7034 7428
imp 7421 10818
imp 10819 92
imp 10817 10820
imp 10821 92
imp 10822 92
imp 7839 10823
imp 10824 92
imp 10825 92
imp 7493 10826
imp 10827 92
imp 10828 92
all 10829
imp 10830 92
imp 7370 10831
imp 10832 7529
imp 10833 92
= 130 8
imp 10834 10835
imp 10812 10836
imp 10793 10837
imp 7555 2233
= 10766 0
imp 10840 2233
imp 4955 7572
all 10842
all 10843
imp 10844 7101
imp 10845 92
imp 10846 92
imp 265 10847
imp 10848 92
imp 10849 92
all 10850
imp 10851 92
imp 10852 92
all 10853
imp 10854 92
* 285 1514
= 67 10856
imp 10857 92
imp 10855 10858
imp 10859 92
imp 10860 92
all 10861
imp 10862 92
imp 10840 92
imp 10864 7601
imp 7595 10865
imp 10866 92
imp 10863 10867
imp 10868 92
imp 10869 92
imp 10841 10870
imp 10871 92
imp 10872 92
imp 10839 10873
imp 10874 92
imp 10875 92
all 10876
imp 10877 92
imp 7550 10878
imp 7617 1512
imp 10880 92
imp 10879 10881
imp 10882 92
imp 7636 1591
imp 10884 92
imp 10885 92
all 10886
imp 10887 92
imp 10888 7683
imp 10889 92
imp 10890 92
imp 2298 10891
imp 10892 92
imp 10893 92
imp 7622 10894
imp 10895 92
imp 10896 92
all 10897
imp 10898 92
imp 7550 10899
imp 10900 7658
imp 10901 92
imp 7675 7144
imp 10903 92
imp 10904 92
all 10905
imp 10906 92
imp 7150 7601
imp 7595 10908
imp 10909 92
imp 10907 10910
imp 10911 92
imp 10912 92
imp 7894 10913
imp 10914 92
imp 10915 92
imp 7661 10916
imp 10917 92
imp 10918 92
all 10919
imp 10920 92
imp 7550 10921
imp 10922 7697
imp 10923 92
imp 10924 7190
imp 10902 10925
imp 10883 10926
all 10927
= 62 1514
imp 10929 92
all 10930
imp 10931 92
= 1 1252
imp 1689 10933
imp 10932 10934
all 10935
imp 10936 92
imp 7595 10937
imp 10938 92
= 10856 0
imp 10940 1353
* 602 2242
= 67 10942
imp 10943 92
imp 9528 10944
imp 10945 92
imp 10946 92
all 10947
imp 10948 92
imp 10940 92
imp 10950 9579
imp 9537 10951
imp 10952 92
imp 10949 10953
imp 10954 92
imp 10955 92
imp 10941 10956
imp 10957 92
imp 10958 92
imp 9498 10959
imp 10960 92
imp 10961 92
all 10962
imp 10963 92
imp 10939 10964
imp 10939 92
imp 10966 1236
imp 10967 92
imp 10965 10968
imp 10969 92
imp 9497 1236
imp 1183 9514
all 10972
all 10973
imp 10974 1370
imp 10975 92
imp 10976 92
imp 265 10977
imp 10978 92
imp 10979 92
all 10980
imp 10981 92
imp 10982 92
all 10983
imp 10984 92
imp 10985 2440
imp 10986 92
imp 10987 92
all 10988
imp 10989 92
imp 2234 9579
imp 9537 10991
imp 10992 92
imp 10990 10993
imp 10994 92
imp 10995 92
imp 2438 10996
imp 10997 92
imp 10998 92
imp 10971 10999
imp 11000 92
imp 11001 92
all 11002
imp 11003 92
imp 10939 11004
imp 10966 1418
imp 11006 92
imp 11005 11007
imp 11008 92
imp 7273 1418
imp 9569 7290
imp 11011 92
imp 11012 92
all 11013
imp 11014 92
imp 7296 9579
imp 9537 11016
imp 11017 92
imp 11015 11018
imp 11019 92
imp 11020 92
imp 11010 11021
imp 11022 92
imp 11023 92
imp 9555 11024
imp 11025 92
imp 11026 92
all 11027
imp 11028 92
imp 10939 11029
imp 10966 209
imp 11031 92
imp 11030 11032
imp 11033 92
imp 11034 2491
imp 11009 11035
imp 10970 11036
all 11037
all 11038
= 62 2242
imp 11040 92
all 11041
imp 11042 92
= 1 1514
imp 1689 11044
imp 11043 11045
all 11046
imp 11047 92
imp 9537 11048
imp 11049 92
= 3603 54
imp 11051 92
all 11052
imp 11053 92
imp 11054 1353
* 602 145
= 11056 0
imp 11057 1353
* 5 3629
s 11059
+ 11060 1
= 11061 291
imp 11062 92
all 11063
imp 11064 92
+ 296 11059
= 145 11066
imp 11067 92
all 11068
imp 11069 92
imp 11070 92
imp 11065 11071
imp 11072 92
imp 284 11073
imp 1295 11074
all 11075
all 11076
imp 11077 1315
imp 11078 92
imp 11079 92
imp 265 11080
imp 11081 92
imp 11082 92
all 11083
imp 11084 92
imp 11085 92
all 11086
imp 11087 92
* 609 285
= 67 11089
imp 11090 92
imp 11088 11091
imp 11092 92
imp 11093 92
all 11094
imp 11095 92
= 250 2242
imp 11097 92
all 11098
imp 11099 92
imp 11057 92
* 2242 1
= 11102 5
imp 11103 92
all 11104
imp 11105 92
imp 11106 92
imp 11101 11107
imp 11100 11108
imp 11109 92
imp 11096 11110
imp 11111 92
imp 11112 92
imp 11058 11113
imp 11114 92
imp 11115 92
imp 11055 11116
imp 11117 92
imp 11118 92
all 11119
imp 11120 92
imp 11050 11121
imp 11050 92
imp 11123 1236
imp 11124 92
imp 11122 11125
imp 11126 92
imp 11054 1236
imp 1183 11074
all 11129
all 11130
imp 11131 1370
imp 11132 92
imp 11133 92
imp 265 11134
imp 11135 92
imp 11136 92
all 11137
imp 11138 92
imp 11139 92
all 11140
imp 11141 92
imp 11142 5457
imp 11143 92
imp 11144 92
all 11145
imp 11146 92
imp 5463 11107
imp 11100 11148
imp 11149 92
imp 11147 11150
imp 11151 92
imp 11152 92
imp 9036 11153
imp 11154 92
imp 11155 92
imp 11128 11156
imp 11157 92
imp 11158 92
all 11159
imp 11160 92
imp 11050 11161
imp 11123 1418
imp 11163 92
imp 11162 11164
imp 11165 92
imp 11054 1418
imp 1014 11074
all 11168
all 11169
imp 11170 1049
imp 11171 92
imp 11172 92
imp 265 11173
imp 11174 92
imp 11175 92
all 11176
imp 11177 92
imp 11178 92
all 11179
imp 11180 92
imp 11181 1591
imp 11182 92
imp 11183 92
all 11184
imp 11185 92
imp 1556 11107
imp 11100 11187
imp 11188 92
imp 11186 11189
imp 11190 92
imp 11191 92
imp 1575 11192
imp 11193 92
imp 11194 92
imp 11167 11195
imp 11196 92
imp 11197 92
all 11198
imp 11199 92
imp 11050 11200
imp 11123 209
imp 11202 92
imp 11201 11203
imp 11204 92
imp 11205 2491
imp 11166 11206
imp 11127 11207
all 11208
all 11209
all 11210
imp 210 11211
imp 1237 11212
= 62 2938
imp 11214 92
all 11215
imp 11216 92
imp 1689 6461
imp 11217 11218
all 11219
imp 11220 92
imp 11100 11221
imp 11222 92
= 3608 54
imp 11224 92
all 11225
imp 11226 92
imp 11227 1353
* 5 3914
s 11229
+ 11230 1
= 11231 291
imp 11232 92
all 11233
imp 11234 92
+ 296 11229
= 145 11236
imp 11237 92
all 11238
imp 11239 92
imp 11240 92
imp 11235 11241
imp 11242 92
imp 284 11243
imp 1295 11244
all 11245
all 11246
imp 11247 1315
imp 11248 92
imp 11249 92
imp 265 11250
imp 11251 92
imp 11252 92
all 11253
imp 11254 92
imp 11255 92
all 11256
imp 11257 92
imp 11258 2418
imp 11259 92
imp 11260 92
all 11261
imp 11262 92
= 250 2938
imp 11264 92
all 11265
imp 11266 92
* 2938 1
= 11268 5
imp 11269 92
all 11270
imp 11271 92
imp 11272 92
imp 2386 11273
imp 11267 11274
imp 11275 92
imp 11263 11276
imp 11277 92
imp 11278 92
imp 2416 11279
imp 11280 92
imp 11281 92
imp 11228 11282
imp 11283 92
imp 11284 92
all 11285
imp 11286 92
imp 11223 11287
imp 11223 92
imp 11289 1236
imp 11290 92
imp 11288 11291
imp 11292 92
imp 11227 1236
imp 1183 11244
all 11295
all 11296
imp 11297 1370
imp 11298 92
imp 11299 92
imp 265 11300
imp 11301 92
imp 11302 92
all 11303
imp 11304 92
imp 11305 92
all 11306
imp 11307 92
imp 11308 2440
imp 11309 92
imp 11310 92
all 11311
imp 11312 92
imp 2234 11273
imp 11267 11314
imp 11315 92
imp 11313 11316
imp 11317 92
imp 11318 92
imp 2438 11319
imp 11320 92
imp 11321 92
imp 11294 11322
imp 11323 92
imp 11324 92
all 11325
imp 11326 92
imp 11223 11327
imp 11289 1418
imp 11329 92
imp 11328 11330
imp 11331 92
imp 11227 1418
imp 1014 11244
all 11334
all 11335
imp 11336 1049
imp 11337 92
imp 11338 92
imp 265 11339
imp 11340 92
imp 11341 92
all 11342
imp 11343 92
imp 11344 92
all 11345
imp 11346 92
imp 11347 1591
imp 11348 92
imp 11349 92
all 11350
imp 11351 92
imp 1556 11273
imp 11267 11353
imp 11354 92
imp 11352 11355
imp 11356 92
imp 11357 92
imp 1575 11358
imp 11359 92
imp 11360 92
imp 11333 11361
imp 11362 92
imp 11363 92
all 11364
imp 11365 92
imp 11223 11366
imp 11289 209
imp 11368 92
imp 11367 11369
imp 11370 92
imp 11371 2491
imp 11332 11372
imp 11293 11373
all 11374
all 11375
all 11376
imp 210 11377
imp 2415 11378
all 11379
spec 2540 602 3452
spec 11380 5 11381
spec 11213 609 11382
= 0 5
spec 5197 5 5198
imp 10584 6985
imp 11386 92
imp 11387 92
imp 265 11388
imp 11389 92
imp 11390 92
all 11391
imp 11392 92
imp 11393 92
all 11394
imp 11395 92
imp 11396 335
imp 773 7395
all 11398
all 11399
imp 11400 867
imp 11401 92
imp 11402 92
imp 265 11403
imp 11404 92
imp 11405 92
all 11406
imp 11407 92
imp 11408 92
all 11409
imp 11410 92
imp 11411 335
all 11412
= 322 780
imp 11414 92
all 11415
imp 11416 92
spec 1709 609 3452
= 0 609
imp 11419 92
= 2 780
imp 11421 92
all 11422
imp 11423 92
spec 5654 609 5655
spec 115 609 3452
mp 11424 11425 11426
subst 209 0 609 3452 5660
mp 5543 3452 11428
intro 11429
mp 11420 11427 11430
mp 11417 11418 11431
spec 11413 145 11432
spec 11397 5 11433
mp 10581 11434 3452
mp 331 11385 11435
subst 1690 5 0 3452 9803
mp 11384 11436 11437
intro 11438
mp 2415 11383 11439
mp 5552 11440 3452
spec 11039 17 11441
spec 10928 1 11442
spec 10838 285 11443
imp 10765 7719
imp 11445 92
imp 11446 92
all 11447
imp 11448 92
imp 2415 7428
imp 7421 11450
imp 11451 92
imp 11449 11452
imp 11453 92
imp 11454 92
imp 7717 11455
imp 11456 92
imp 11457 92
imp 10749 11458
imp 11459 92
imp 11460 92
all 11461
imp 11462 92
imp 7370 11463
imp 11464 10791
imp 11465 92
subst 11466 130 848 3452 3452
mp 10748 11444 11467
mp 8847 11468 3452
mp 10719 11469 3452
subst 5756 10484 3054 10682 11470
mp 10483 3452 11471
intro 11472
gen 11473
mp 10480 10482 11474
intro 11475
dne 11476
intro 11477
mp 10405 3452 3452
intro 11479
intro 11480
mp 10407 3452 11481
intro 11482
dne 11483
mp 10405 11478 11484
intro 11485
mp 9050 3452 3452
intro 11487
intro 11488
mp 10407 3452 11489
intro 11490
dne 11491
mp 9050 11486 11492
intro 11493
mp 10408 11494 3452
mp 10478 3452 11495
intro 11496
gen 11497
mp 10410 10477 11498
intro 11499
dne 11500
mp 10262 3452 11501
intro 11502
* 186 0
* 389 0
= 11505 394
imp 1471 1512
imp 6996 1474
imp 11508 92
imp 11509 92
all 11510
imp 11511 92
imp 1484 1601
imp 1555 11513
imp 11514 92
imp 11512 11515
imp 11516 92
imp 11517 92
imp 11507 11518
imp 11519 92
imp 11520 92
imp 6964 11521
imp 11522 92
imp 11523 92
all 11524
imp 11525 92
imp 2604 11526
imp 11527 7022
imp 11528 92
imp 2474 1474
imp 11530 92
imp 11531 92
all 11532
imp 11533 92
imp 1484 2322
imp 2221 11535
imp 11536 92
imp 11534 11537
imp 11538 92
imp 11539 92
imp 1472 11540
imp 11541 92
imp 11542 92
imp 2460 11543
imp 11544 92
imp 11545 92
all 11546
imp 11547 92
imp 2514 11548
imp 11549 2528
imp 11550 92
imp 11551 209
spec 2552 145 3452
spec 11552 130 11553
imp 1418 2233
imp 7112 7719
imp 11556 92
imp 11557 92
all 11558
imp 11559 92
imp 2415 2322
imp 2221 11561
imp 11562 92
imp 11560 11563
imp 11564 92
imp 11565 92
imp 11555 11566
imp 11567 92
imp 11568 92
imp 7080 11569
imp 11570 92
imp 11571 92
all 11572
imp 11573 92
imp 2514 11574
imp 11575 7138
imp 11576 92
subst 11577 285 0 3452 3452
mp 11529 11554 11578
subst 5789 130 0 11579 6813
refl 11504
law 11581
subst 11506 0 130 11580 11582
= 1 11505
= 11505 1
+ 54 17
* 11586 0
mul0 11586
law 11588
= 11505 48
= 389 1
+ 17 54
= 131 5923
spec 15 17 3452
spec 11593 54 11594
+ 130 54
= 1 11596
= 11596 1
+ 17 0
s 11599
+ 130 0
s 11601
= 11602 211
add0 17
law 11604
refl 11600
law 11606
subst 11603 11599 17 11605 11607
addS 17 0
law 11609
subst 11598 11600 186 11608 11610
refl 11592
law 11612
subst 11597 11592 186 11611 11613
subst 11591 11592 11586 11595 11614
subst 11590 186 11586 11615 11582
subst 11585 11587 0 11589 11616
subst 11584 11504 0 11617 11582
subst 5195 11504 270 11583 11618
imp 1589 1474
imp 11620 92
imp 11621 92
all 11622
imp 11623 92
imp 11624 11515
imp 11625 92
imp 11626 92
imp 1472 11627
imp 11628 92
imp 11629 92
imp 1574 11630
imp 11631 92
imp 11632 92
all 11633
imp 11634 92
imp 2604 11635
imp 11636 2627
imp 11637 92
spec 11552 1 11553
imp 2312 7719
imp 11640 92
imp 11641 92
all 11642
imp 11643 92
imp 11644 11563
imp 11645 92
imp 11646 92
imp 10010 11647
imp 11648 92
imp 11649 92
imp 2297 11650
imp 11651 92
imp 11652 92
all 11653
imp 11654 92
imp 2514 11655
imp 11656 2523
imp 11657 92
imp 5349 2569
all 11659
all 11660
imp 11661 10250
imp 11662 92
imp 11663 92
imp 265 11664
imp 11665 92
imp 11666 92
all 11667
imp 11668 92
imp 11669 92
all 11670
imp 11671 92
imp 5396 2569
all 11673
all 11674
imp 11675 10429
imp 11676 92
imp 11677 92
imp 265 11678
imp 11679 92
imp 11680 92
all 11681
imp 11682 92
imp 11683 92
all 11684
imp 11685 92
imp 11686 209
spec 2585 17 3452
spec 11687 5 11688
imp 5396 305
all 11690
all 11691
= 3464 10415
imp 11693 92
all 11694
imp 11695 92
+ 10420 285
= 17 11697
imp 11698 92
all 11699
imp 11700 92
imp 11701 92
imp 11696 11702
imp 11703 92
imp 11704 92
imp 11692 11705
imp 11706 92
imp 11707 92
imp 265 11708
imp 11709 92
imp 11710 92
all 11711
imp 11712 92
imp 11713 92
all 11714
imp 11715 92
subst 11716 285 0 3452 3452
mp 11672 11689 11717
subst 11658 5 0 11718 3452
mp 11638 11639 11719
subst 122 0 270 11619 11720
mp 10262 3452 11721
intro 11722
mp 2234 11503 11723
intro 11724
dne 11725
intro 11726
intro 11727
gen 11728
gen 11729
intro 11730
gen 11731
mp 10268 10403 11732
intro 11733
gen 11734
gen 11735
gen 11736
mp 2639 10230 11737
intro 11738
imp 1014 2569
all 11740
all 11741
imp 11742 1049
imp 11743 92
imp 11744 92
imp 265 11745
imp 11746 92
imp 11747 92
all 11748
imp 11749 92
imp 11750 92
all 11751
imp 11752 92
= 5 48
imp 11754 92
imp 11753 11755
imp 11756 92
imp 11757 92
all 11758
= 755 10236
imp 11760 92
all 11761
imp 11762 92
+ 10241 130
= 17 11764
imp 11765 92
all 11766
imp 11767 92
imp 11768 92
imp 11763 11769
imp 11770 92
imp 11771 92
imp 11661 11772
imp 11773 92
imp 11774 92
imp 265 11775
imp 11776 92
imp 11777 92
all 11778
imp 11779 92
imp 11780 92
all 11781
imp 11782 92
imp 1183 2569
all 11784
all 11785
imp 11786 1370
imp 11787 92
imp 11788 92
imp 265 11789
imp 11790 92
imp 11791 92
all 11792
imp 11793 92
imp 11794 92
all 11795
imp 11796 92
imp 11797 11755
imp 11798 92
imp 11799 92
all 11800
imp 11801 92
imp 11783 11802
imp 11759 92
imp 2583 11804
all 11805
spec 1071 0 3452
spec 11806 5 11807
spec 11803 1 11808
mp 2583 11809 3452
mul0 1
law 11811
subst 2028 48 0 11812 3452
intro 11813
mp 11754 3452 3452
intro 11815
intro 11816
mp 11756 3452 11817
intro 11818
dne 11819
mp 11754 11814 11820
intro 11821
mp 11753 3452 3452
intro 11823
intro 11824
mp 11756 3452 11825
intro 11826
dne 11827
mp 11753 11822 11828
intro 11829
mp 11757 11830 3452
mp 1418 3452 11831
intro 11832
gen 11833
mp 11759 11810 11834
intro 11835
dne 11836
intro 11837
gen 11838
gen 11839
mp 2586 11739 11840
intro 11841
mp 2549 3452 9716
intro 11843
dne 11844
mp 1698 11845 3452
mp 209 3452 11846
intro 11847
imp 1227 1474
imp 11849 92
imp 11850 92
all 11851
imp 11852 92
imp 1484 1436
imp 1430 11854
imp 11855 92
imp 11853 11856
imp 11857 92
imp 11858 92
imp 1472 11859
imp 11860 92
imp 11861 92
imp 1419 11862
imp 11863 92
imp 11864 92
all 11865
imp 11866 92
imp 11867 209
spec 2546 5 3452
spec 11868 1 11869
mp 2548 3452 3452
intro 11871
intro 11872
mp 2549 3452 11873
intro 11874
dne 11875
mp 1696 11876 3452
mp 2544 11870 11877
mp 209 3452 11878
intro 11879
mp 1698 11848 11880
intro 11881
dne 11882
intro 11883
gen 11884
gen 11885
mp 2553 11842 11886
intro 11887
imp 1471 1236
imp 2859 1474
imp 11890 92
imp 11891 92
all 11892
imp 11893 92
imp 11894 11856
imp 11895 92
imp 11896 92
imp 11889 11897
imp 11898 92
imp 11899 92
imp 2848 11900
imp 11901 92
imp 11902 1236
imp 1282 1474
imp 11904 92
imp 11905 92
all 11906
imp 11907 92
imp 1484 1291
imp 1251 11909
imp 11910 92
imp 11908 11911
imp 11912 92
imp 11913 92
imp 1472 11914
imp 11915 92
imp 11916 92
imp 2669 11917
imp 11918 92
imp 11919 1418
all 11920
spec 1499 17 3452
spec 11921 5 11922
spec 11903 1 11923
mp 1496 11924 3452
mp 1418 3452 11925
intro 11926
gen 11927
mp 2543 3452 11928
intro 11929
dne 11930
intro 11931
gen 11932
gen 11933
mp 2547 11888 11934
intro 11935
= 1 18
= 13 0
mp 2522 3452 3452
intro 11939
intro 11940
mp 2524 3452 11941
intro 11942
dne 11943
mp 2516 11944 3452
subst 1690 5 0 11945 9803
= 2 0
mp 2527 3452 3452
intro 11948
intro 11949
mp 2529 3452 11950
intro 11951
dne 11952
mp 2516 11953 3452
subst 2758 1 0 11954 5185
subst 11947 0 1 11955 6753
subst 11938 0 5 11946 11956
subst 11937 8 0 11957 6761
mp 2517 3452 3452
intro 11959
intro 11960
mp 2519 3452 11961
intro 11962
dne 11963
mp 2516 11964 3452
subst 5756 0 8 11958 11965
mp 2491 3452 11966
intro 11967
imp 7199 1512
= 2378 0
imp 11970 1512
* 609 602
= 67 11972
imp 11973 92
imp 11396 11974
imp 11975 92
imp 11976 92
all 11977
imp 11978 92
imp 11970 92
imp 11980 7251
imp 7244 11981
imp 11982 92
imp 11979 11983
imp 11984 92
imp 11985 92
imp 11971 11986
imp 11987 92
imp 11988 92
imp 11969 11989
imp 11990 92
imp 11991 92
all 11992
imp 11993 92
imp 5454 1353
imp 7232 5457
imp 11996 92
imp 11997 92
all 11998
imp 11999 92
imp 12000 9360
imp 12001 92
imp 12002 92
imp 11995 12003
imp 12004 92
imp 12005 92
imp 7200 12006
imp 12007 92
imp 12008 92
all 12009
imp 12010 92
imp 10069 7076
imp 12011 12012
imp 11994 12013
imp 7375 2233
= 11972 0
imp 12016 2233
imp 10636 7101
imp 12018 92
imp 12019 92
imp 265 12020
imp 12021 92
imp 12022 92
all 12023
imp 12024 92
imp 12025 92
all 12026
imp 12027 92
* 780 609
= 67 12029
imp 12030 92
imp 12028 12031
imp 12032 92
imp 12033 92
all 12034
imp 12035 92
imp 12016 92
imp 12037 7428
imp 7421 12038
imp 12039 92
imp 12036 12040
imp 12041 92
imp 12042 92
imp 12017 12043
imp 12044 92
imp 12045 92
imp 12015 12046
imp 12047 92
imp 12048 92
all 12049
imp 12050 92
imp 7465 5546
imp 12052 92
imp 12053 92
all 12054
imp 12055 92
imp 12056 9435
imp 12057 92
imp 12058 92
imp 9075 12059
imp 12060 92
imp 12061 92
imp 7449 12062
imp 12063 92
imp 12064 92
all 12065
imp 12066 92
imp 7507 5457
imp 12068 92
imp 12069 92
all 12070
imp 12071 92
imp 5463 7428
imp 7421 12073
imp 12074 92
imp 12072 12075
imp 12076 92
imp 12077 92
imp 5455 12078
imp 12079 92
imp 12080 92
imp 7493 12081
imp 12082 92
imp 12083 92
all 12084
imp 12085 92
imp 12086 7190
imp 12067 12087
imp 12051 12088
all 12089
= 12029 0
imp 12091 1353
* 813 780
= 67 12093
imp 12094 92
imp 7586 12095
imp 12096 92
imp 12097 92
all 12098
imp 12099 92
imp 12091 92
imp 12101 7601
imp 7595 12102
imp 12103 92
imp 12100 12104
imp 12105 92
imp 12106 92
imp 12092 12107
imp 12108 92
imp 12109 92
imp 7556 12110
imp 12111 92
imp 12112 92
all 12113
imp 12114 92
imp 7636 5710
imp 12116 92
imp 12117 92
all 12118
imp 12119 92
imp 12120 9480
imp 12121 92
imp 12122 92
imp 6907 12123
imp 12124 92
imp 12125 92
imp 7622 12126
imp 12127 92
imp 12128 92
all 12129
imp 12130 92
imp 7675 5546
imp 12132 92
imp 12133 92
all 12134
imp 12135 92
imp 5552 7601
imp 7595 12137
imp 12138 92
imp 12136 12139
imp 12140 92
imp 12141 92
imp 5544 12142
imp 12143 92
imp 12144 92
imp 7661 12145
imp 12146 92
imp 12147 92
all 12148
imp 12149 92
imp 12150 2491
imp 12131 12151
imp 12115 12152
all 12153
all 12154
* 813 145
= 12156 0
imp 12157 1353
* 1252 285
= 67 12159
imp 12160 92
imp 9528 12161
imp 12162 92
imp 12163 92
all 12164
imp 12165 92
imp 12157 92
imp 12167 9579
imp 9537 12168
imp 12169 92
imp 12166 12170
imp 12171 92
imp 12172 92
imp 12158 12173
imp 12174 92
imp 12175 92
imp 9498 12176
imp 12177 92
imp 12178 92
all 12179
imp 12180 92
imp 7025 1236
imp 10985 7028
imp 12183 92
imp 12184 92
all 12185
imp 12186 92
imp 7034 9579
imp 9537 12188
imp 12189 92
imp 12187 12190
imp 12191 92
imp 12192 92
imp 12182 12193
imp 12194 92
imp 12195 92
imp 10971 12196
imp 12197 92
imp 12198 92
all 12199
imp 12200 92
imp 9590 92
all 12202
imp 12203 92
imp 12204 2491
imp 12201 12205
imp 12181 12206
all 12207
all 12208
all 12209
imp 210 12210
imp 2234 12211
imp 2232 12212
imp 11088 2418
imp 12214 92
imp 12215 92
all 12216
imp 12217 92
imp 2386 11107
imp 11100 12219
imp 12220 92
imp 12218 12221
imp 12222 92
imp 12223 92
imp 2416 12224
imp 12225 92
imp 12226 92
imp 11055 12227
imp 12228 92
imp 12229 92
all 12230
imp 12231 92
imp 11142 2440
imp 12233 92
imp 12234 92
all 12235
imp 12236 92
imp 2234 11107
imp 11100 12238
imp 12239 92
imp 12237 12240
imp 12241 92
imp 12242 92
imp 2438 12243
imp 12244 92
imp 12245 92
imp 11128 12246
imp 12247 92
imp 12248 92
all 12249
imp 12250 92
imp 11200 2491
imp 12251 12252
imp 12232 12253
all 12254
all 12255
all 12256
imp 210 12257
imp 2415 12258
imp 7370 12259
all 12260
spec 2502 285 3452
spec 12261 145 12262
spec 12213 130 12263
mp 2514 12264 3452
mp 1556 12265 3452
mp 1390 12266 3452
spec 12155 17 12267
spec 12090 5 12268
spec 12014 1 12269
mp 2515 3452 3452
intro 12271
intro 12272
mp 2519 3452 12273
intro 12274
dne 12275
mp 2514 12276 3452
mp 2437 12270 12277
mp 2521 3452 3452
intro 12279
intro 12280
mp 2524 3452 12281
intro 12282
dne 12283
mp 2514 12284 3452
mp 2459 12278 12285
mp 2526 3452 3452
intro 12287
intro 12288
mp 2529 3452 12289
intro 12290
dne 12291
mp 2514 12292 3452
mp 2490 12286 12293
mp 2491 3452 12294
intro 12295
mp 2516 11968 12296
intro 12297
dne 12298
intro 12299
intro 12300
intro 12301
gen 12302
gen 12303
gen 12304
intro 12305
intro 12306
gen 12307
gen 12308
gen 12309
mp 2541 11936 12310
intro 12311
= 130 18
imp 7288 2440
imp 12314 92
imp 12315 92
all 12316
imp 12317 92
imp 12318 10058
imp 12319 92
imp 12320 92
imp 2438 12321
imp 12322 92
imp 12323 92
imp 7272 12324
imp 12325 92
imp 12326 92
all 12327
= 145 2334
imp 12091 1418
imp 7675 12095
imp 12331 92
imp 12332 92
all 12333
imp 12334 92
imp 12335 12104
imp 12336 92
imp 12337 92
imp 12330 12338
imp 12339 92
imp 12340 92
imp 7661 12341
imp 12342 92
imp 12343 92
all 12344
imp 12345 92
= 1 5911
imp 12346 12347
imp 7199 2335
imp 11970 2335
imp 2344 7218
all 12351
all 12352
imp 12353 2365
imp 12354 92
imp 12355 92
imp 265 12356
imp 12357 92
imp 12358 92
all 12359
imp 12360 92
imp 12361 92
all 12362
imp 12363 92
= 2377 11972
imp 12365 92
imp 12364 12366
imp 12367 92
imp 12368 92
all 12369
imp 12370 92
= 7246 72
imp 12372 92
all 12373
imp 12374 92
imp 12375 92
imp 11980 12376
imp 7244 12377
imp 12378 92
imp 12371 12379
imp 12380 92
imp 12381 92
imp 12350 12382
imp 12383 92
imp 12384 92
imp 12349 12385
imp 12386 92
= 5911 0
imp 7375 12388
imp 12016 12388
+ 1252 813
= 187 12391
imp 12392 92
all 12393
imp 12394 92
imp 12395 7395
all 12396
all 12397
+ 780 609
s 12399
* 12400 5
s 12401
= 755 12402
imp 12403 92
all 12404
imp 12405 92
* 1 12402
+ 12407 130
= 17 12408
imp 12409 92
all 12410
imp 12411 92
imp 12412 92
imp 12406 12413
imp 12414 92
imp 12415 92
imp 12398 12416
imp 12417 92
imp 12418 92
imp 265 12419
imp 12420 92
imp 12421 92
all 12422
imp 12423 92
imp 12424 92
all 12425
imp 12426 92
imp 12427 12031
imp 12428 92
imp 12429 92
all 12430
imp 12431 92
imp 12432 12040
imp 12433 92
imp 12434 92
imp 12390 12435
imp 12436 92
imp 12437 92
imp 12389 12438
imp 12439 92
= 12093 0
imp 12441 1418
* 1252 813
= 67 12443
imp 12444 92
imp 9569 12445
imp 12446 92
imp 12447 92
all 12448
imp 12449 92
imp 12441 92
imp 12451 9579
imp 9537 12452
imp 12453 92
imp 12450 12454
imp 12455 92
imp 12456 92
imp 12442 12457
imp 12458 92
imp 12459 92
imp 9555 12460
imp 12461 92
imp 12462 92
all 12463
imp 12464 92
+ 285 145
= 1 12466
imp 12465 12467
all 12468
imp 12440 12469
= 12443 0
imp 12471 1418
* 1514 1252
= 67 12473
imp 12474 92
imp 11181 12475
imp 12476 92
imp 12477 92
all 12478
imp 12479 92
imp 12471 92
imp 12481 11107
imp 11100 12482
imp 12483 92
imp 12480 12484
imp 12485 92
imp 12486 92
imp 12472 12487
imp 12488 92
imp 12489 92
imp 11167 12490
imp 12491 92
imp 12492 92
all 12493
imp 12494 92
imp 12495 1690
all 12496
imp 12343 12497
all 12498
imp 9569 1421
imp 12500 92
imp 12501 92
all 12502
imp 12503 92
imp 1237 9579
imp 9537 12505
imp 12506 92
imp 12504 12507
imp 12508 92
imp 12509 92
imp 1420 12510
imp 12511 92
imp 12512 92
imp 9555 12513
imp 12514 92
imp 11366 1690
all 12516
imp 12515 12517
all 12518
all 12519
spec 1771 609 3452
spec 12520 2378 12521
spec 12499 2334 12522
spec 12470 62 12523
= 1382 609
imp 12525 92
imp 7232 12526
imp 12527 92
imp 12528 92
all 12529
imp 12530 92
= 7246 17
imp 12532 92
all 12533
imp 12534 92
imp 12535 92
imp 5463 12536
imp 7244 12537
imp 12538 92
imp 12531 12539
imp 12540 92
imp 12541 92
imp 11995 12542
imp 12543 92
imp 12544 92
imp 7200 12545
imp 12546 92
imp 5543 1512
imp 10765 9406
imp 12549 92
imp 12550 92
all 12551
imp 12552 92
imp 12553 9419
imp 12554 92
imp 12555 92
imp 12548 12556
imp 12557 92
imp 12558 92
imp 10749 12559
imp 12560 92
imp 7409 5457
imp 12562 92
imp 12563 92
all 12564
imp 12565 92
imp 12566 12075
imp 12567 92
imp 12568 92
imp 11995 12569
imp 12570 92
imp 12571 92
imp 7376 12572
imp 12573 92
* 1 166
= 12575 12029
imp 12576 92
imp 12427 12577
imp 12578 92
imp 12579 92
all 12580
imp 12581 92
= 7423 166
imp 12583 92
all 12584
imp 12585 92
imp 12586 92
imp 12037 12587
imp 7421 12588
imp 12589 92
imp 12582 12590
imp 12591 92
imp 12592 92
imp 12390 12593
imp 12594 92
imp 12595 92
imp 12389 12596
imp 12597 92
imp 12574 12598
imp 12561 12599
imp 5463 12600
imp 5552 12601
imp 7550 12602
imp 5707 2233
= 1382 813
imp 12605 92
imp 10855 12606
imp 12607 92
imp 12608 92
all 12609
imp 12610 92
= 7596 17
imp 12612 92
all 12613
imp 12614 92
imp 12615 92
imp 5716 12616
imp 7595 12617
imp 12618 92
imp 12611 12619
imp 12620 92
imp 12621 92
imp 12604 12622
imp 12623 92
imp 12624 92
imp 10839 12625
imp 12626 92
imp 7555 1512
imp 5601 7572
all 12629
all 12630
imp 12631 6985
imp 12632 92
imp 12633 92
imp 265 12634
imp 12635 92
imp 12636 92
all 12637
imp 12638 92
imp 12639 92
all 12640
imp 12641 92
imp 12642 5546
imp 12643 92
imp 12644 92
all 12645
imp 12646 92
imp 12647 12139
imp 12648 92
imp 12649 92
imp 12548 12650
imp 12651 92
imp 12652 92
imp 12628 12653
imp 12654 92
= 12466 0
imp 7555 12656
imp 12091 12656
+ 1514 1252
= 187 12659
imp 12660 92
all 12661
imp 12662 92
imp 12663 7572
all 12664
all 12665
s 2340
* 12667 5
s 12668
= 755 12669
imp 12670 92
all 12671
imp 12672 92
* 1 12669
+ 12674 130
= 17 12675
imp 12676 92
all 12677
imp 12678 92
imp 12679 92
imp 12673 12680
imp 12681 92
imp 12682 92
imp 12666 12683
imp 12684 92
imp 12685 92
imp 265 12686
imp 12687 92
imp 12688 92
all 12689
imp 12690 92
imp 12691 92
all 12692
imp 12693 92
= 2377 12093
imp 12695 92
imp 12694 12696
imp 12697 92
imp 12698 92
all 12699
imp 12700 92
= 7596 72
imp 12702 92
all 12703
imp 12704 92
imp 12705 92
imp 12101 12706
imp 7595 12707
imp 12708 92
imp 12701 12709
imp 12710 92
imp 12711 92
imp 12658 12712
imp 12713 92
imp 12714 92
imp 12657 12715
imp 12716 92
imp 12655 12717
imp 12627 12718
imp 5552 12719
imp 5716 12720
imp 10939 12721
all 12722
imp 9497 5454
imp 7025 5454
imp 5881 9514
all 12726
all 12727
imp 12728 9393
imp 12729 92
imp 12730 92
imp 265 12731
imp 12732 92
imp 12733 92
all 12734
imp 12735 92
imp 12736 92
all 12737
imp 12738 92
= 1382 1252
imp 12740 92
imp 12739 12741
imp 12742 92
imp 12743 92
all 12744
imp 12745 92
= 9538 17
imp 12747 92
all 12748
imp 12749 92
imp 12750 92
imp 7034 12751
imp 9537 12752
imp 12753 92
imp 12746 12754
imp 12755 92
imp 12756 92
imp 12725 12757
imp 12758 92
imp 12759 92
imp 12724 12760
imp 12761 92
imp 10985 5710
imp 12763 92
imp 12764 92
all 12765
imp 12766 92
imp 5716 9579
imp 9537 12768
imp 12769 92
imp 12767 12770
imp 12771 92
imp 12772 92
imp 6907 12773
imp 12774 92
imp 12775 92
imp 10971 12776
imp 12777 92
+ 602 17
= 12779 0
imp 9497 12780
imp 12441 12780
+ 2242 780
= 187 12783
imp 12784 92
all 12785
imp 12786 92
imp 12787 9514
all 12788
all 12789
+ 1252 602
s 12791
* 12792 5
s 12793
= 755 12794
imp 12795 92
all 12796
imp 12797 92
* 1 12794
+ 12799 130
= 17 12800
imp 12801 92
all 12802
imp 12803 92
imp 12804 92
imp 12798 12805
imp 12806 92
imp 12807 92
imp 12790 12808
imp 12809 92
imp 12810 92
imp 265 12811
imp 12812 92
imp 12813 92
all 12814
imp 12815 92
imp 12816 92
all 12817
imp 12818 92
= 2377 12443
imp 12820 92
imp 12819 12821
imp 12822 92
imp 12823 92
all 12824
imp 12825 92
= 9538 72
imp 12827 92
all 12828
imp 12829 92
imp 12830 92
imp 12451 12831
imp 9537 12832
imp 12833 92
imp 12826 12834
imp 12835 92
imp 12836 92
imp 12782 12837
imp 12838 92
imp 12839 92
imp 12781 12840
imp 12841 92
imp 12778 12842
imp 12762 12843
imp 5716 12844
imp 7034 12845
imp 11050 12846
all 12847
all 12848
imp 7141 1353
= 1382 1514
imp 12851 92
imp 11088 12852
imp 12853 92
imp 12854 92
all 12855
imp 12856 92
= 11102 17
imp 12858 92
all 12859
imp 12860 92
imp 12861 92
imp 7150 12862
imp 11100 12863
imp 12864 92
imp 12857 12865
imp 12866 92
imp 12867 92
imp 12850 12868
imp 12869 92
imp 12870 92
imp 11055 12871
imp 12872 92
imp 11142 7028
imp 12874 92
imp 12875 92
all 12876
imp 12877 92
imp 7034 11107
imp 11100 12879
imp 12880 92
imp 12878 12881
imp 12882 92
imp 12883 92
imp 12182 12884
imp 12885 92
imp 12886 92
imp 11128 12887
imp 12888 92
imp 11054 2335
imp 12471 2335
imp 2344 11074
all 12892
all 12893
imp 12894 2365
imp 12895 92
imp 12896 92
imp 265 12897
imp 12898 92
imp 12899 92
all 12900
imp 12901 92
imp 12902 92
all 12903
imp 12904 92
= 2377 12473
imp 12906 92
imp 12905 12907
imp 12908 92
imp 12909 92
all 12910
imp 12911 92
= 11102 72
imp 12913 92
all 12914
imp 12915 92
imp 12916 92
imp 12481 12917
imp 11100 12918
imp 12919 92
imp 12912 12920
imp 12921 92
imp 12922 92
imp 12891 12923
imp 12924 92
imp 12925 92
imp 12890 12926
imp 12927 92
imp 12889 12928
imp 12873 12929
imp 7034 12930
imp 7150 12931
imp 11223 12932
all 12933
all 12934
all 12935
= 62 3104
imp 12937 92
all 12938
imp 12939 92
= 1 2938
imp 1689 12941
imp 12940 12942
all 12943
imp 12944 92
imp 11267 12945
imp 12946 92
imp 7273 1353
= 1382 2242
imp 12949 92
imp 11258 12950
imp 12951 92
imp 12952 92
all 12953
imp 12954 92
= 11268 17
imp 12956 92
all 12957
imp 12958 92
imp 12959 92
imp 7296 12960
imp 11267 12961
imp 12962 92
imp 12955 12963
imp 12964 92
imp 12965 92
imp 12948 12966
imp 12967 92
imp 12968 92
imp 11228 12969
imp 12970 92
imp 11308 1591
imp 12972 92
imp 12973 92
all 12974
imp 12975 92
imp 12976 11355
imp 12977 92
imp 12978 92
imp 2298 12979
imp 12980 92
imp 12981 92
imp 11294 12982
imp 12983 92
imp 11227 2335
* 1514 145
= 12986 0
imp 12987 2335
imp 2344 11244
all 12989
all 12990
imp 12991 2365
imp 12992 92
imp 12993 92
imp 265 12994
imp 12995 92
imp 12996 92
all 12997
imp 12998 92
imp 12999 92
all 13000
imp 13001 92
* 2242 285
= 2377 13003
imp 13004 92
imp 13002 13005
imp 13006 92
imp 13007 92
all 13008
imp 13009 92
imp 12987 92
= 11268 72
imp 13012 92
all 13013
imp 13014 92
imp 13015 92
imp 13011 13016
imp 11267 13017
imp 13018 92
imp 13010 13019
imp 13020 92
imp 13021 92
imp 12988 13022
imp 13023 92
imp 13024 92
imp 12985 13025
imp 13026 92
imp 12984 13027
imp 12971 13028
imp 1556 13029
imp 7296 13030
imp 12947 13031
all 13032
all 13033
all 13034
all 13035
= 250 3104
imp 13037 92
all 13038
imp 13039 92
= 62 3194
imp 13041 92
all 13042
imp 13043 92
= 1 3104
imp 1689 13045
imp 13044 13046
all 13047
imp 13048 92
imp 13040 13049
imp 13050 92
= 6171 54
imp 13052 92
all 13053
imp 13054 92
imp 13055 1353
* 5 4087
s 13057
+ 13058 1
= 13059 291
imp 13060 92
all 13061
imp 13062 92
+ 296 13057
= 145 13064
imp 13065 92
all 13066
imp 13067 92
imp 13068 92
imp 13063 13069
imp 13070 92
imp 284 13071
imp 1295 13072
all 13073
all 13074
imp 13075 1315
imp 13076 92
imp 13077 92
imp 265 13078
imp 13079 92
imp 13080 92
all 13081
imp 13082 92
imp 13083 92
all 13084
imp 13085 92
imp 13086 2274
imp 13087 92
imp 13088 92
all 13089
imp 13090 92
* 3104 1
= 13092 17
imp 13093 92
all 13094
imp 13095 92
imp 13096 92
imp 2234 13097
imp 13040 13098
imp 13099 92
imp 13091 13100
imp 13101 92
imp 13102 92
imp 2241 13103
imp 13104 92
imp 13105 92
imp 13056 13106
imp 13107 92
imp 13055 1236
imp 1183 13072
all 13110
all 13111
imp 13112 1370
imp 13113 92
imp 13114 92
imp 265 13115
imp 13116 92
imp 13117 92
all 13118
imp 13119 92
imp 13120 92
all 13121
imp 13122 92
imp 13123 1591
imp 13124 92
imp 13125 92
all 13126
imp 13127 92
= 13092 5
imp 13129 92
all 13130
imp 13131 92
imp 13132 92
imp 1556 13133
imp 13040 13134
imp 13135 92
imp 13128 13136
imp 13137 92
imp 13138 92
imp 2298 13139
imp 13140 92
imp 13141 92
imp 13109 13142
imp 13143 92
imp 13055 2335
imp 2344 13072
all 13146
all 13147
imp 13148 2365
imp 13149 92
imp 13150 92
imp 265 13151
imp 13152 92
imp 13153 92
all 13154
imp 13155 92
imp 13156 92
all 13157
imp 13158 92
imp 13159 2380
imp 13160 92
imp 13161 92
all 13162
imp 13163 92
= 13092 72
imp 13165 92
all 13166
imp 13167 92
imp 13168 92
imp 2386 13169
imp 13040 13170
imp 13171 92
imp 13164 13172
imp 13173 92
imp 13174 92
imp 2339 13175
imp 13176 92
imp 13177 92
imp 13145 13178
imp 13179 92
imp 13144 13180
imp 13108 13181
imp 1556 13182
imp 2234 13183
imp 13051 13184
all 13185
all 13186
all 13187
all 13188
all 13189
spec 2413 609 3452
spec 13190 602 13191
spec 13036 285 13192
spec 12936 130 13193
spec 12849 17 13194
spec 12723 5 13195
spec 12603 1 13196
mp 7370 13197 3452
mp 5463 13198 3452
mp 2234 13199 3452
mp 12547 13200 3452
mp 12326 13201 3452
mp 12387 12524 13202
spec 12348 145 13203
mp 12051 13204 3452
mp 12329 3452 13205
intro 13206
gen 13207
mp 12328 3452 13208
intro 13209
dne 13210
mp 12313 3452 13211
intro 13212
gen 13213
mp 2458 3452 13214
intro 13215
dne 13216
intro 13217
intro 13218
intro 13219
gen 13220
gen 13221
gen 13222
intro 13223
intro 13224
intro 13225
gen 13226
gen 13227
gen 13228
mp 2503 12312 13229
intro 13230
imp 7199 12388
imp 11970 12388
imp 12395 7218
all 13234
all 13235
imp 13236 12416
imp 13237 92
imp 13238 92
imp 265 13239
imp 13240 92
imp 13241 92
all 13242
imp 13243 92
imp 13244 92
all 13245
imp 13246 92
* 1 439
= 13248 11972
imp 13249 92
imp 13247 13250
imp 13251 92
imp 13252 92
all 13253
imp 13254 92
= 7246 439
imp 13256 92
all 13257
imp 13258 92
imp 13259 92
imp 11980 13260
imp 7244 13261
imp 13262 92
imp 13255 13263
imp 13264 92
imp 13265 92
imp 13233 13266
imp 13267 92
imp 13268 92
imp 13232 13269
imp 13270 92
imp 7232 2274
imp 13272 92
imp 13273 92
all 13274
imp 13275 92
imp 2234 12536
imp 7244 13277
imp 13278 92
imp 13276 13279
imp 13280 92
imp 13281 92
imp 2241 13282
imp 13283 92
imp 13284 92
imp 7200 13285
imp 13286 92
imp 7375 12656
imp 12016 12656
imp 12663 7395
all 13290
all 13291
imp 13292 12683
imp 13293 92
imp 13294 92
imp 265 13295
imp 13296 92
imp 13297 92
all 13298
imp 13299 92
imp 13300 92
all 13301
imp 13302 92
* 1 2013
= 13304 12029
imp 13305 92
imp 13303 13306
imp 13307 92
imp 13308 92
all 13309
imp 13310 92
= 7423 2013
imp 13312 92
all 13313
imp 13314 92
imp 13315 92
imp 12037 13316
imp 7421 13317
imp 13318 92
imp 13311 13319
imp 13320 92
imp 13321 92
imp 13289 13322
imp 13323 92
imp 13324 92
imp 13288 13325
imp 13326 92
= 7551 5
imp 13328 92
all 13329
imp 13330 92
imp 13331 2734
imp 7595 13332
spec 10171 780 10172
spec 13333 54 13334
mp 7421 3452 3452
intro 13336
intro 13337
mp 7549 3452 13338
intro 13339
dne 13340
mp 7421 13335 13341
mp 7375 13342 3452
mp 10165 10166 13343
intro 13344
dne 13345
intro 13346
mp 13288 3452 13347
= 0 11972
= 322 12029
imp 13350 92
all 13351
imp 13352 92
spec 5197 11972 5198
= 322 609
imp 13355 92
all 13356
imp 13357 92
= 322 813
imp 13359 92
all 13360
imp 13361 92
* 813 5
= 322 13363
imp 13364 92
all 13365
imp 13366 92
imp 335 13367
imp 13362 13368
spec 342 609 3452
spec 13369 602 13370
mp 11417 13371 11431
= 0 602
imp 13373 92
= 2 609
imp 13375 92
all 13376
imp 13377 92
spec 5654 602 5655
spec 115 602 3452
mp 13378 13379 13380
subst 209 0 602 3452 5660
mp 5454 3452 13382
intro 13383
mp 13374 13381 13384
mp 13358 13372 13385
mp 13353 13354 13386
= 1 12029
refl 11972
law 13389
subst 13388 11972 0 3452 13390
mp 13349 13387 13391
intro 13392
mp 12016 13393 3452
intro 13394
dne 13395
intro 13396
mp 13289 3452 13397
s 2013
+ 13399 1
= 13400 12402
imp 13401 92
all 13402
imp 13403 92
+ 12407 2013
= 17 13405
imp 13406 92
all 13407
imp 13408 92
imp 13409 92
imp 13404 13410
imp 13411 92
imp 13412 92
imp 13236 13413
imp 13414 92
imp 13415 92
imp 265 13416
imp 13417 92
imp 13418 92
all 13419
imp 13420 92
imp 13421 92
all 13422
imp 13423 92
* 62 439
= 13425 11972
imp 13426 92
imp 13424 13427
imp 13428 92
spec 13309 62 3452
= 1143 12669
imp 13431 92
all 13432
imp 13433 92
+ 12674 1141
= 17 13435
imp 13436 92
all 13437
imp 13438 92
imp 13439 92
imp 13434 13440
imp 13441 92
imp 13442 92
imp 13292 13443
imp 13444 92
imp 13445 92
imp 265 13446
imp 13447 92
imp 13448 92
all 13449
imp 13450 92
imp 13451 92
all 13452
imp 13453 92
imp 10765 13454
imp 773 7572
all 13456
all 13457
imp 13458 867
imp 13459 92
imp 13460 92
imp 265 13461
imp 13462 92
imp 13463 92
all 13464
imp 13465 92
imp 13466 92
all 13467
imp 13468 92
+ 2242 602
= 187 13470
imp 13471 92
all 13472
imp 13473 92
imp 13474 7572
all 13475
all 13476
* 602 130
s 13478
+ 13479 1
+ 1252 145
s 13481
* 13482 5
s 13483
= 13480 13484
imp 13485 92
all 13486
imp 13487 92
* 1 13484
+ 13489 13478
= 17 13490
imp 13491 92
all 13492
imp 13493 92
imp 13494 92
imp 13488 13495
imp 13496 92
imp 13497 92
imp 13477 13498
imp 13499 92
imp 13500 92
imp 265 13501
imp 13502 92
imp 13503 92
all 13504
imp 13505 92
imp 13506 92
all 13507
imp 13508 92
imp 13469 13509
all 13510
= 652 6971
imp 13512 92
all 13513
imp 13514 92
+ 6976 145
= 17 13516
imp 13517 92
all 13518
imp 13519 92
imp 13520 92
imp 13515 13521
imp 13522 92
imp 13523 92
imp 10584 13524
imp 13525 92
imp 13526 92
imp 265 13527
imp 13528 92
imp 13529 92
all 13530
imp 13531 92
imp 13532 92
all 13533
imp 13534 92
imp 773 9514
all 13536
all 13537
imp 13538 867
imp 13539 92
imp 13540 92
imp 265 13541
imp 13542 92
imp 13543 92
all 13544
imp 13545 92
imp 13546 92
all 13547
imp 13548 92
+ 2938 602
= 187 13550
imp 13551 92
all 13552
imp 13553 92
imp 13554 9514
all 13555
all 13556
+ 1514 145
s 13558
* 13559 5
s 13560
= 1143 13561
imp 13562 92
all 13563
imp 13564 92
* 1 13561
+ 13566 1141
= 17 13567
imp 13568 92
all 13569
imp 13570 92
imp 13571 92
imp 13565 13572
imp 13573 92
imp 13574 92
imp 13557 13575
imp 13576 92
imp 13577 92
imp 265 13578
imp 13579 92
imp 13580 92
all 13581
imp 13582 92
imp 13583 92
all 13584
imp 13585 92
imp 13549 13586
all 13587
all 13588
imp 12028 13589
imp 773 11074
all 13591
all 13592
imp 13593 867
imp 13594 92
imp 13595 92
imp 265 13596
imp 13597 92
imp 13598 92
all 13599
imp 13600 92
imp 13601 92
all 13602
imp 13603 92
imp 1137 11074
all 13605
all 13606
imp 13607 1161
imp 13608 92
imp 13609 92
imp 265 13610
imp 13611 92
imp 13612 92
all 13613
imp 13614 92
imp 13615 92
all 13616
imp 13617 92
imp 13604 13618
all 13619
all 13620
imp 13469 13621
all 13622
spec 1178 780 3452
spec 13623 285 13624
spec 13590 5 13625
mp 13535 13626 3452
spec 13511 145 13627
spec 13455 1 13628
mp 7232 13629 3452
mp 13424 3452 13630
* 72 2013
= 13632 1
* 5 130
* 13634 1382
* 2136 13634
= 13636 1
* 609 1382
* 780 13634
= 13639 7246
refl 13638
law 13641
subst 13640 1382 602 3452 13642
* 1 13634
= 13636 13644
refl 13635
law 13646
subst 13645 13634 609 3452 13647
subst 13637 13638 11972 13643 13648
* 5 2141
* 1 13650
= 1 13636
* 1 2141
* 5 13653
* 5 9953
* 17 13655
= 13656 1
* 67 2141
* 3084 1
* 5 73
= 13659 13660
spec 89 1 3452
spec 88 5 13662
spec 13661 2141 13663
* 62 2141
* 72 9953
* 1 9953
= 13666 13667
= 73 1382
spec 69 5 3452
spec 13669 1 13670
refl 13665
law 13672
subst 13668 62 67 13671 13673
= 1 13666
* 166 1
* 130 62
= 13676 13677
all 13678
spec 89 5 3452
spec 13679 1 13680
spec 87 2141 13681
subst 13675 13665 13654 13682 13673
subst 13657 13665 13658 13674 13683
subst 13657 13658 13651 13664 13684
* 130 1382
* 5 13686
* 145 13634
* 17 13688
= 13689 73
= 13688 1
* 5 2013
= 13692 62
= 1431 9329
spec 69 130 3452
spec 13694 17 13695
refl 13248
law 13697
subst 13693 439 2141 13696 13698
* 1061 17
* 5 145
* 13701 1
* 5 1431
= 13702 13703
spec 88 130 13662
spec 13704 17 13705
* 344 17
* 1919 130
= 13708 1061
spec 13694 1 13695
refl 13707
law 13711
subst 13709 344 1061 13710 13712
= 1 13708
* 1919 1
* 145 62
= 13715 13716
* 1887 1
* 285 62
= 13718 13719
all 13720
spec 89 130 3452
spec 13721 1 13722
spec 13717 17 13723
subst 13714 13707 13686 13724 13712
subst 13691 13707 13700 13713 13725
subst 13691 13700 13248 13706 13726
subst 13691 13248 13653 13699 13727
refl 13687
law 13729
subst 13690 13686 13653 13728 13730
* 2136 1
* 17 1431
= 13732 13733
spec 13679 130 13680
spec 13734 1382 13735
subst 13637 13687 13654 13731 13736
subst 13637 13654 13651 13685 13737
subst 13652 13635 13651 13738 13647
* 67 439
* 3084 2013
= 13741 13659
refl 13740
law 13743
subst 13742 439 2141 13696 13744
= 13632 13304
refl 13425
law 13747
subst 13746 62 67 13671 13748
subst 13633 13740 13658 13745 13749
subst 13633 13658 13651 13664 13750
subst 13633 13651 13635 13739 13751
subst 13633 13635 11972 13649 13752
mp 13426 13631 13753
intro 13754
mp 13429 13430 13755
intro 13756
mp 13311 3452 13757
= 7423 145
imp 13759 92
all 13760
imp 13761 92
imp 13762 92
= 7596 285
imp 13764 92
all 13765
imp 13766 92
imp 13767 92
= 7596 1887
imp 13769 92
all 13770
imp 13771 92
imp 13772 92
imp 7601 13773
imp 13768 13774
imp 10939 13775
imp 9579 12831
imp 12751 13777
imp 11050 13778
all 13779
spec 2216 780 3452
spec 13780 130 13781
spec 13776 17 13782
mp 7550 13783 3452
imp 5543 2233
= 9329 780
imp 13786 92
imp 12028 13787
imp 13788 92
imp 13789 92
all 13790
imp 13791 92
imp 5552 13763
imp 7421 13793
imp 13794 92
imp 13792 13795
imp 13796 92
imp 13797 92
imp 13785 13798
imp 13799 92
imp 13800 92
imp 12015 13801
imp 13802 92
imp 7555 5454
imp 5881 7572
all 13805
all 13806
imp 13807 9393
imp 13808 92
imp 13809 92
imp 265 13810
imp 13811 92
imp 13812 92
all 13813
imp 13814 92
imp 13815 92
all 13816
imp 13817 92
imp 13818 5710
imp 13819 92
imp 13820 92
all 13821
imp 13822 92
imp 13823 9480
imp 13824 92
imp 13825 92
imp 10684 13826
imp 13827 92
imp 13828 92
imp 13804 13829
imp 13830 92
imp 13831 9479
imp 9569 7028
imp 13833 92
imp 13834 92
all 13835
imp 13836 92
imp 13837 12190
imp 13838 92
imp 13839 92
imp 7839 13840
imp 13841 92
imp 13842 92
imp 9555 13843
imp 13844 92
imp 13845 12189
all 13846
imp 11181 1421
imp 13848 92
imp 13849 92
all 13850
imp 13851 92
imp 1237 11107
imp 11100 13853
imp 13854 92
imp 13852 13855
imp 13856 92
imp 13857 92
imp 1420 13858
imp 13859 92
imp 13860 92
imp 11167 13861
imp 13862 92
imp 13863 13854
all 13864
all 13865
spec 1457 780 3452
spec 13866 609 13867
spec 13847 285 13868
spec 13832 130 13869
mp 13803 13870 3452
mp 7421 13871 13341
mp 5552 13872 3452
mp 13763 13784 13873
imp 5454 1512
= 1061 609
imp 13876 92
imp 10765 13877
imp 13878 92
imp 13879 92
all 13880
imp 13881 92
imp 5463 9416
imp 7421 13883
imp 13884 92
imp 13882 13885
imp 13886 92
imp 13887 92
imp 13875 13888
imp 13889 92
imp 13890 92
imp 10749 13891
imp 13892 92
imp 10855 5546
imp 13894 92
imp 13895 92
all 13896
imp 13897 92
imp 13898 12139
imp 13899 92
imp 13900 92
imp 13785 13901
imp 13902 92
imp 13903 92
imp 10839 13904
imp 13905 92
imp 13906 12138
imp 9569 5710
imp 13908 92
imp 13909 92
all 13910
imp 13911 92
imp 13912 12770
imp 13913 92
imp 13914 92
imp 5708 13915
imp 13916 92
imp 13917 92
imp 9555 13918
imp 13919 92
imp 13920 12769
all 13921
spec 13866 602 13867
spec 13922 145 13923
spec 13907 17 13924
mp 13893 13925 3452
mp 7421 13926 13341
mp 5463 13927 3452
mp 9416 13874 13928
intro 13929
intro 13930
mp 13318 13758 13931
intro 13932
mp 13321 13398 13933
intro 13934
mp 13324 13348 13935
intro 13936
intro 13937
mp 2273 3452 3452
intro 13939
intro 13940
mp 13272 3452 13941
intro 13942
dne 13943
mp 2273 13938 13944
intro 13945
mp 7232 3452 3452
intro 13947
intro 13948
mp 13272 3452 13949
intro 13950
dne 13951
mp 7232 13946 13952
intro 13953
mp 13273 13954 3452
mp 13327 3452 13955
intro 13956
gen 13957
mp 13275 3452 13958
intro 13959
dne 13960
intro 13961
mp 13278 3452 3452
intro 13963
intro 13964
mp 13280 3452 13965
intro 13966
dne 13967
mp 13278 13962 13968
intro 13969
mp 13276 3452 3452
intro 13971
intro 13972
mp 13280 3452 13973
intro 13974
dne 13975
mp 13276 13970 13976
intro 13977
mp 13281 3452 3452
intro 13979
intro 13980
mp 13283 3452 13981
intro 13982
dne 13983
mp 13281 13978 13984
intro 13985
mp 2241 3452 3452
intro 13987
intro 13988
mp 13283 3452 13989
intro 13990
dne 13991
mp 2241 13986 13992
intro 13993
mp 13284 3452 3452
intro 13995
intro 13996
mp 13286 3452 13997
intro 13998
dne 13999
mp 13284 13994 14000
intro 14001
mp 7200 3452 3452
intro 14003
intro 14004
mp 13286 3452 14005
intro 14006
dne 14007
mp 7200 14002 14008
intro 14009
mp 13287 14010 3452
intro 14011
mp 2275 3452 13941
intro 14013
dne 14014
mp 2273 14012 14015
intro 14016
mp 2272 3452 3452
intro 14018
intro 14019
mp 2275 3452 14020
intro 14021
dne 14022
mp 2272 14017 14023
intro 14024
mp 2276 14025 3452
mp 13271 3452 14026
intro 14027
gen 14028
mp 2278 3452 14029
intro 14030
dne 14031
intro 14032
mp 2287 3452 3452
intro 14034
intro 14035
mp 2289 3452 14036
intro 14037
dne 14038
mp 2287 14033 14039
intro 14040
mp 2279 3452 3452
intro 14042
intro 14043
mp 2289 3452 14044
intro 14045
dne 14046
mp 2279 14041 14047
intro 14048
mp 2290 3452 3452
intro 14050
intro 14051
mp 2292 3452 14052
intro 14053
dne 14054
mp 2290 14049 14055
intro 14056
mp 2292 3452 13989
intro 14058
dne 14059
mp 2241 14057 14060
intro 14061
mp 2293 3452 3452
intro 14063
intro 14064
mp 2295 3452 14065
intro 14066
dne 14067
mp 2293 14062 14068
intro 14069
mp 2240 3452 3452
intro 14071
intro 14072
mp 2295 3452 14073
intro 14074
dne 14075
mp 2240 14070 14076
intro 14077
mp 2296 14078 3452
intro 14079
intro 14080
intro 14081
intro 14082
intro 14083
gen 14084
gen 14085
gen 14086
gen 14087
gen 14088
gen 14089
gen 14090
mp 2414 13231 14091
intro 14092
imp 352 934
imp 934 352
imp 14095 92
imp 14094 14096
imp 587 2176
all 14098
imp 458 983
imp 374 14100
all 14101
= 62 164
imp 14103 92
all 14104
imp 14105 92
imp 14106 374
imp 374 14106
imp 14108 92
imp 14107 14109
imp 14110 92
imp 14102 14111
all 14112
spec 2202 5 3452
spec 14113 1 14114
spec 2200 17 14115
mp 5792 3452 3452
intro 14117
intro 14118
mp 5794 3452 14119
intro 14120
dne 14121
spec 5791 1 14122
mp 587 14123 3452
mp 1689 14124 3452
subst 587 1 130 14125 3452
mp 1945 3452 14126
intro 14127
dne 14128
intro 14129
intro 14130
gen 14131
mp 14099 14116 14132
mp 14094 3452 3452
intro 14134
intro 14135
mp 14097 14133 14136
intro 14137
dne 14138
mp 352 14139 3452
mp 934 3452 14140
intro 14141
intro 14142
intro 14143
intro 14144
gen 14145
gen 14146
gen 14147
mp 2217 14093 14148
intro 14149
imp 2145 374
imp 374 2145
imp 14152 92
imp 14151 14153
= 62 9953
imp 14155 92
all 14156
imp 14157 92
imp 14158 506
imp 506 14158
imp 14160 92
imp 14159 14161
imp 14162 92
imp 14102 14163
imp 14106 587
imp 587 14106
imp 14166 92
imp 14165 14167
imp 14168 92
imp 2178 14169
all 14170
spec 2190 5 3452
spec 14171 17 14172
spec 14164 1 14173
mp 2194 14174 3452
mp 14151 3452 3452
intro 14176
intro 14177
mp 14154 14175 14178
intro 14179
dne 14180
= 344 1061
spec 69 17 3452
spec 14182 5 14183
subst 930 72 3084 14184 3452
mp 2145 14181 14185
intro 14186
mp 2195 3452 14187
= 1 439
refl 72
law 14190
subst 14189 72 3084 14184 14191
= 73 166
imp 14193 92
all 14194
imp 14195 92
imp 9688 14196
spec 355 1 3452
spec 354 5 14198
spec 14197 17 14199
mp 374 14200 3452
subst 930 3084 72 14192 14201
intro 14202
mp 2196 14188 14203
intro 14204
intro 14205
gen 14206
gen 14207
gen 14208
mp 2203 14150 14209
intro 14210
* 17 54
spec 56 17 3452
= 62 166
imp 14214 92
all 14215
imp 14216 92
imp 506 1648
imp 374 14218
all 14219
imp 14220 92
imp 2163 14221
imp 14222 92
imp 14223 92
imp 100 14224
imp 14225 92
= 58 130
imp 14227 92
all 14228
imp 14229 92
imp 587 1648
imp 506 14231
all 14232
imp 14233 92
imp 14230 14234
imp 14235 92
imp 14236 92
imp 2163 14237
imp 14238 92
= 62 2013
imp 14240 92
all 14241
imp 14242 92
= 62 8664
imp 14244 92
all 14245
imp 14246 92
imp 14243 14247
imp 14106 14248
imp 14239 14249
= 58 145
imp 14251 92
all 14252
imp 14253 92
imp 458 1648
imp 587 14255
all 14256
imp 14257 92
imp 14254 14258
imp 14259 92
imp 14260 92
imp 14230 14261
imp 14262 92
= 62 14212
imp 14264 92
all 14265
imp 14266 92
imp 2140 14267
imp 2145 14268
imp 14263 14269
all 14270
imp 2121 587
imp 458 14272
all 14273
imp 14274 92
imp 2113 14275
imp 14276 92
imp 14277 92
imp 2117 14278
imp 14279 92
imp 2135 2145
imp 2140 14281
imp 14280 14282
all 14283
all 14284
spec 2152 1 3452
spec 2151 5 14286
spec 14285 54 14287
spec 14271 17 14288
spec 14250 1 14289
spec 2174 1 3452
spec 2173 5 14291
mp 2178 14292 3452
mp 14226 14290 14293
= 1382 73
spec 14215 17 3452
= 1 166
spec 14182 1 14183
refl 73
law 14299
subst 14297 73 1382 14298 14300
mp 14295 14296 14301
intro 14302
mp 14217 14294 14303
mp 2182 14304 3452
subst 930 14212 17 14213 14305
intro 14306
mp 2183 3452 14307
= 73 145
imp 14309 92
all 14310
imp 14311 92
= 73 1919
imp 14313 92
all 14314
imp 14315 92
imp 14312 14316
spec 354 17 14198
spec 14317 5 14318
mp 506 14319 3452
intro 14320
mp 2184 14308 14321
intro 14322
intro 14323
gen 14324
gen 14325
gen 14326
mp 2191 14211 14327
intro 14328
spec 100 5 3452
mp 2163 3452 14330
spec 100 1 3452
mp 100 3452 14332
spec 2155 1 3452
spec 2154 54 14334
spec 14098 1 3452
mp 506 14336 3452
mp 374 14337 3452
mp 983 14335 14338
intro 14339
intro 14340
gen 14341
mp 2166 14333 14342
intro 14343
mp 2169 14331 14344
intro 14345
intro 14346
gen 14347
gen 14348
mp 2175 14329 14349
intro 14350
gen 9812
gen 14352
mp 2156 14351 14353
intro 14354
* 130 602
= 62 14356
imp 14357 92
all 14358
imp 14359 92
= 62 887
imp 14361 92
all 14362
imp 14363 92
* 145 609
= 62 14365
imp 14366 92
all 14367
imp 14368 92
* 145 602
= 62 14370
imp 14371 92
all 14372
imp 14373 92
imp 14374 374
imp 14369 14375
all 14376
imp 14377 92
imp 14364 14378
imp 14379 92
imp 14380 92
imp 14360 14381
imp 14382 92
imp 14383 92
all 14384
* 285 780
= 62 14386
imp 14387 92
all 14388
imp 14389 92
imp 14390 1839
all 14391
imp 14392 92
imp 374 14393
imp 14394 92
imp 14395 92
imp 14369 14396
imp 14397 92
imp 14398 92
all 14399
imp 14400 92
spec 2104 13701 3452
spec 14401 13634 14402
= 73 9953
imp 14404 92
all 14405
imp 14406 92
= 344 887
imp 14408 92
all 14409
imp 14410 92
= 344 14356
imp 14412 92
all 14413
imp 14414 92
mp 14380 3452 3452
intro 14416
intro 14417
mp 14382 3452 14418
intro 14419
dne 14420
mp 14377 3452 3452
intro 14422
intro 14423
mp 14379 14421 14424
intro 14425
dne 14426
spec 14376 17 14427
= 2131 2131
spec 14413 285 3452
refl 2131
law 14431
mp 14429 14430 14432
intro 14433
mp 14415 14428 14434
= 2136 2136
spec 14409 145 3452
refl 2136
law 14438
mp 14436 14437 14439
intro 14440
mp 14411 14435 14441
= 344 10487
imp 14443 92
all 14444
imp 14445 92
= 73 10487
imp 14447 92
all 14448
imp 14449 92
imp 934 1435
imp 1945 14451
imp 930 1290
imp 1394 14453
all 14454
spec 938 17 3452
spec 14455 5 14456
spec 14452 9953 14457
= 344 14370
imp 14459 92
all 14460
imp 14461 92
= 344 14365
imp 14463 92
all 14464
imp 14465 92
* 285 609
= 62 14467
imp 14468 92
all 14469
imp 14470 92
imp 14471 506
imp 14390 14472
= 73 14370
imp 14474 92
all 14475
imp 14476 92
all 14473
imp 14478 92
imp 14477 14479
= 73 14365
imp 14481 92
all 14482
imp 14483 92
imp 14480 92
imp 14485 92
imp 14484 14486
mp 14485 3452 3452
intro 14488
intro 14489
mp 14487 3452 14490
intro 14491
dne 14492
mp 14478 3452 3452
intro 14494
intro 14495
mp 14480 14493 14496
intro 14497
dne 14498
spec 14473 17 14499
mp 14466 14500 3452
mp 14462 14501 3452
mp 348 14458 14502
= 62 10505
imp 14504 92
all 14505
imp 14506 92
* 285 17
* 14508 1
= 14509 1887
imp 14510 92
all 14511
imp 14512 92
imp 930 14513
* 8773 1
* 602 5
= 14515 14516
imp 14517 92
all 14518
imp 14519 92
imp 930 14520
all 14521
spec 2108 130 3452
spec 14522 1 14523
spec 14514 145 14524
imp 2507 2121
imp 2225 14526
= 1286 602
imp 14528 92
all 14529
imp 14530 92
all 14527
imp 14532 92
imp 14531 14533
= 1286 609
imp 14535 92
all 14536
imp 14537 92
imp 14534 92
imp 14539 92
imp 14538 14540
mp 14539 3452 3452
intro 14542
intro 14543
mp 14541 3452 14544
intro 14545
dne 14546
mp 14532 3452 3452
intro 14548
intro 14549
mp 14534 14547 14550
intro 14551
dne 14552
spec 14527 1 14553
= 13715 14365
imp 14555 92
all 14556
imp 14557 92
imp 14513 930
imp 1556 14559
imp 14520 930
imp 2234 14561
all 14562
spec 1246 130 3452
spec 14563 1 14564
spec 14560 602 14565
mp 1390 14566 3452
subst 5675 344 5 3452 5677
mp 14484 3452 3452
intro 14569
intro 14570
mp 14487 3452 14571
intro 14572
dne 14573
subst 14390 5 344 14568 14574
mp 14558 14567 14575
mp 2507 14554 14576
= 13715 14370
imp 14578 92
all 14579
imp 14580 92
spec 14560 285 14565
mp 1390 14582 3452
mp 14477 3452 3452
intro 14584
intro 14585
mp 14480 14493 14586
intro 14587
dne 14588
subst 14471 5 344 14568 14589
mp 14581 14583 14590
mp 2121 14577 14591
mp 458 14525 14592
subst 14507 344 5 3452 14593
mp 14450 14503 14594
mp 14446 3452 14595
intro 14596
gen 14597
mp 933 14442 14598
intro 14599
dne 14600
mp 14407 3452 14601
intro 14602
gen 14603
mp 14385 14403 14604
intro 14605
dne 14606
mp 2145 3452 14607
intro 14608
= 1061 0
subst 14610 0 5 11437 10308
refl 3084
law 14612
subst 2630 3084 0 14611 14613
spec 105 1 3452
subst 930 0 3084 14614 14615
mp 2145 3452 14616
intro 14617
mp 2415 14609 14618
intro 14619
dne 14620
intro 14621
intro 14622
intro 14623
gen 14624
gen 14625
gen 14626
gen 14627
gen 14628
mp 2153 14355 14629
intro 14630
* 2013 1
= 14632 164
imp 14633 92
all 14634
imp 14635 92
spec 14634 1 3452
* 2013 5
= 14638 1
* 130 73
* 145 166
= 14641 1431
refl 14640
law 14643
subst 14642 73 5 3452 14644
= 1 14641
= 14641 1
subst 14642 73 1382 14298 14644
subst 14647 13686 13653 13728 14648
subst 14646 14640 13653 14649 14644
* 2141 1
* 9953 5
= 14652 1
* 17 1061
* 130 13701
= 14655 1
* 1382 130
* 13634 1
* 5 344
= 14658 14659
spec 88 17 13662
spec 14660 130 14661
* 73 130
* 166 145
= 14664 9329
refl 14663
law 14666
subst 14665 73 1382 14298 14667
= 1 14664
all 13717
spec 89 17 3452
spec 14670 1 14671
spec 13678 130 14672
subst 14669 14663 14654 14673 14667
subst 14656 14663 14657 14668 14674
subst 14656 14657 13653 14662 14675
* 17 344
* 130 1919
= 14678 344
refl 14677
law 14680
subst 14679 344 1061 13710 14681
* 9953 1
* 130 1431
= 14683 14684
spec 14670 130 14671
spec 14685 1 14686
subst 14653 14677 14654 14682 14687
subst 14653 14654 13653 14676 14688
= 14638 67
refl 1238
law 14691
subst 14690 439 2141 13696 14692
subst 14639 14651 13653 14689 14693
subst 14639 13653 14640 14650 14694
subst 14639 14640 166 14645 14695
mp 1239 14637 14696
intro 14697
mp 14636 3452 14698
intro 14699
gen 14700
mp 929 3452 14701
intro 14702
dne 14703
intro 14704
gen 14705
gen 14706
gen 14707
mp 2109 14631 14708
intro 14709
= 25 17
imp 14711 92
all 14712
imp 14713 92
= 131 130
imp 14715 92
all 14716
imp 14717 92
imp 458 1839
all 14719
imp 14720 92
imp 374 14721
imp 14722 92
imp 14723 92
imp 587 14724
imp 14725 92
imp 14726 92
all 14727
imp 14728 92
imp 14718 14729
= 25 145
imp 14731 92
all 14732
imp 14733 92
imp 14734 2099
all 14735
spec 2102 5 3452
spec 14736 5 14737
spec 14730 1 14738
spec 110 5 3452
mp 14714 14739 14740
gen 14741
gen 14742
mp 2105 14710 14743
intro 14744
= 25 389
imp 14746 92
all 14747
imp 14748 92
imp 14749 2099
all 14750
all 14751
imp 2102 14752
all 14753
= 25 0
imp 14755 92
all 14756
imp 14757 92
imp 14758 2099
all 14759
all 14760
ind 2102
imp 506 1778
all 14763
imp 14764 92
imp 95 14765
imp 14766 92
imp 14767 92
imp 374 14768
imp 14769 92
spec 2097 1 3452
= 73 17
imp 14772 92
all 14773
imp 14774 92
imp 506 506
imp 374 14776
all 14777
imp 14778 92
imp 14775 14779
imp 14780 92
imp 14781 92
imp 930 14782
imp 14783 92
spec 1776 5 3452
mp 14758 14785 3452
subst 1690 5 0 14786 9803
spec 1786 1 3452
subst 14784 0 5 14787 14788
mp 14770 14771 14789
intro 14790
intro 14791
gen 14792
gen 14793
mp 14761 14762 14794
imp 1236 2758
= 1804 17
imp 14797 92
all 14798
imp 14799 92
imp 14800 92
imp 513 14801
imp 14802 92
imp 583 14803
imp 14804 92
imp 14796 14805
imp 14806 92
imp 14807 92
all 14808
spec 1837 1 3452
spec 1836 5 14810
imp 2090 92
all 14812
imp 14813 92
imp 1971 92
all 14815
= 25 285
imp 14817 92
all 14818
imp 14819 92
imp 14820 2099
= 25 602
imp 14822 92
all 14823
imp 14824 92
imp 14825 2099
all 14826
spec 14827 1 3452
spec 14821 17 14828
= 7 651
imp 14830 92
all 14831
imp 14832 92
spec 358 1 3452
spec 357 130 14834
= 131 651
imp 14836 92
all 14837
imp 14838 92
imp 725 204
imp 2070 14840
spec 6596 17 6597
spec 14841 389 14842
mp 14804 3452 3452
intro 14844
intro 14845
mp 14806 3452 14846
intro 14847
dne 14848
= 0 17
imp 14850 92
= 2 130
imp 14852 92
all 14853
imp 14854 92
spec 5654 17 5655
spec 115 17 3452
mp 14855 14856 14857
subst 209 0 17 3452 5660
mp 1236 3452 14859
intro 14860
mp 14851 14858 14861
mp 583 14849 14862
mp 513 3452 3452
intro 14864
intro 14865
mp 14802 14863 14866
intro 14867
dne 14868
mp 513 14843 14869
mp 14839 14870 3452
mp 14833 14835 14871
mp 454 14829 14872
imp 2121 1955
all 14874
imp 14875 92
imp 587 14876
imp 14877 92
imp 14878 92
imp 458 14879
imp 14880 92
imp 14881 92
all 14882
imp 14883 92
spec 14882 1 3452
= 17 130
imp 1512 14886
+ 1286 130
= 14888 145
imp 14889 92
all 14890
imp 14891 92
imp 14892 92
imp 2012 14893
imp 14894 92
imp 5638 14895
imp 14896 92
imp 14887 14897
imp 14898 92
imp 2121 374
imp 587 14900
all 14901
imp 14902 92
imp 458 14903
imp 14904 92
imp 14905 92
imp 506 14906
imp 14907 92
imp 14908 14881
imp 14899 14909
imp 2233 2923
= 322 602
imp 14912 92
all 14913
imp 14914 92
+ 1557 17
= 14916 285
imp 14917 92
all 14918
imp 14919 92
imp 14920 92
imp 773 14921
imp 14922 92
imp 14915 14923
imp 14924 92
imp 14911 14925
imp 14926 92
imp 2507 374
imp 506 14928
all 14929
imp 14930 92
imp 2121 14931
imp 14932 92
imp 14933 92
imp 374 14934
imp 14935 92
imp 2507 14900
all 14937
imp 14938 92
imp 458 14939
imp 14940 92
imp 14941 92
imp 2121 14942
imp 14943 92
imp 14936 14944
imp 14927 14945
all 14946
imp 5454 2065
+ 2280 17
= 14949 130
imp 14950 92
all 14951
imp 14952 92
imp 14953 92
imp 1014 14954
imp 14955 92
imp 13358 14956
imp 14957 92
imp 14948 14958
imp 14959 92
imp 2225 374
imp 506 14961
all 14962
imp 14963 92
imp 2507 14964
imp 14965 92
imp 14966 92
imp 374 14967
imp 14968 92
imp 2225 1848
all 14970
imp 14971 92
imp 506 14972
imp 14973 92
imp 14974 92
imp 2507 14975
imp 14976 92
imp 14969 14977
imp 14960 14978
all 14979
all 14980
spec 2095 130 3452
spec 14981 17 14982
spec 14947 5 14983
spec 14910 1 14984
mp 2082 14985 3452
mp 1971 14986 3452
mp 2090 14885 14987
intro 14988
mp 14884 3452 14989
intro 14990
gen 14991
mp 14816 14873 14992
intro 14993
dne 14994
mp 14814 3452 14995
intro 14996
gen 14997
mp 14809 14811 14998
intro 14999
dne 15000
mp 2099 3452 15001
intro 15002
subst 14784 0 5 11437 14788
mp 14770 14771 15004
intro 15005
mp 2099 3452 15006
intro 15007
mp 2415 15003 15008
intro 15009
dne 15010
intro 15011
gen 15012
gen 15013
intro 15014
gen 15015
mp 14754 14795 15016
mp 2103 14745 15017
intro 15018
imp 458 14900
all 15020
imp 15021 92
imp 458 15022
imp 15023 92
imp 15024 92
imp 587 15025
imp 15026 92
imp 15027 14881
imp 2121 1839
all 15029
imp 15030 92
imp 374 15031
imp 15032 92
imp 15033 92
imp 458 15034
imp 15035 92
imp 506 14900
all 15037
imp 15038 92
imp 458 15039
imp 15040 92
imp 15041 92
imp 374 15042
imp 15043 92
imp 15036 15044
all 15045
spec 1859 17 3452
spec 15046 130 15047
spec 15028 1 15048
+ 145 1286
= 1897 15050
imp 15051 92
all 15052
imp 15053 92
imp 15054 92
all 15055
imp 15056 92
+ 145 14516
+ 285 1557
= 15058 15059
imp 15060 92
all 15061
imp 15062 92
imp 15063 92
all 15064
imp 15065 92
imp 14908 15027
imp 15066 15067
* 609 5
+ 285 15069
+ 130 2280
= 15070 15071
imp 15072 92
all 15073
imp 15074 92
imp 15075 92
all 15076
imp 15077 92
imp 458 14928
all 15079
imp 15080 92
imp 2121 15081
imp 15082 92
imp 15083 92
imp 587 15084
imp 15085 92
imp 15086 14936
imp 15078 15087
all 15088
* 780 5
+ 145 15090
+ 130 7246
= 15091 15092
imp 15093 92
all 15094
imp 15095 92
imp 15096 92
all 15097
imp 15098 92
imp 587 14961
all 15100
imp 15101 92
imp 2507 15102
imp 15103 92
imp 15104 92
imp 506 15105
imp 15106 92
imp 15107 14969
imp 15099 15108
all 15109
all 15110
spec 1976 130 3452
spec 15111 5 15112
spec 15089 17 15113
spec 15068 1 15114
imp 1512 1802
+ 1286 5
= 15117 145
imp 15118 92
all 15119
imp 15120 92
imp 15121 92
imp 2022 15122
imp 15123 92
imp 5638 15124
imp 15125 92
imp 15116 15126
imp 15127 92
+ 17 14516
= 15129 15059
imp 15130 92
all 15131
imp 15132 92
imp 15133 92
all 15134
imp 15135 92
imp 15128 15136
imp 1418 5789
= 1822 285
imp 15139 92
all 15140
imp 15141 92
imp 15142 92
imp 469 15143
imp 15144 92
imp 331 15145
imp 15146 92
imp 15138 15147
imp 15148 92
+ 602 344
= 1875 15150
imp 15151 92
all 15152
imp 15153 92
imp 15154 92
all 15155
imp 15156 92
imp 15149 15157
all 15158
spec 2063 17 3452
spec 15159 130 15160
spec 15137 5 15161
mp 2082 15162 3452
mp 15057 15115 15163
mp 1971 15164 3452
mp 1963 15049 15165
intro 15166
intro 15167
gen 15168
gen 15169
gen 15170
gen 15171
mp 2096 15019 15172
intro 15173
imp 1236 209
+ 166 1
= 15176 145
imp 15177 92
imp 1981 15178
imp 15179 92
imp 15180 92
all 15181
imp 15182 92
imp 583 15183
imp 15184 92
imp 15175 15185
imp 15186 92
imp 15187 92
all 15188
= 1788 285
imp 15190 92
imp 513 15191
imp 15192 92
imp 15193 92
all 15194
imp 15195 92
imp 331 15196
imp 15197 92
imp 1999 15198
imp 15199 92
imp 15200 92
all 15201
imp 15202 92
spec 2007 17 3452
spec 15203 5 15204
+ 285 1431
= 1920 15206
imp 15207 92
all 15208
imp 15209 92
imp 15210 92
all 15211
imp 15212 92
spec 15211 1 3452
+ 5 73
* 17 0
+ 130 15216
= 15215 15217
spec 2055 0 3452
= 1875 1
+ 166 17
= 15221 1
* 130 0
+ 145 15223
= 1 15224
= 15224 1
add0 130
law 15227
= 15224 146
mul0 17
law 15230
refl 15217
law 15232
subst 15229 15216 0 15231 15233
subst 15226 11601 130 15228 15234
subst 15225 15217 130 15235 15233
= 5 130
imp 1236 15237
+ 344 17
= 15239 145
imp 15240 92
all 15241
imp 15242 92
imp 15243 92
imp 830 15244
imp 15245 92
imp 583 15246
imp 15247 92
imp 15238 15248
imp 15249 92
= 165 285
imp 15251 92
imp 2022 15252
imp 15253 92
imp 15254 92
all 15255
imp 15256 92
imp 450 15257
imp 15258 92
imp 1733 15259
imp 15260 92
imp 1353 5789
+ 1431 5
= 15263 285
imp 15264 92
all 15265
imp 15266 92
imp 15267 92
imp 1981 15268
imp 15269 92
imp 450 15270
imp 15271 92
imp 15262 15272
imp 15273 92
imp 15274 15177
imp 15261 15275
= 7 602
imp 15277 92
all 15278
imp 15279 92
+ 14508 1
= 15281 602
imp 15282 92
imp 15280 15283
imp 15284 92
imp 15285 92
all 15286
imp 15287 92
imp 5638 15288
imp 15289 92
imp 1575 15290
imp 15291 92
imp 1512 2598
= 15117 602
imp 15294 92
all 15295
imp 15296 92
imp 15297 92
imp 2022 15298
imp 15299 92
imp 5638 15300
imp 15301 92
imp 15293 15302
imp 15303 92
imp 15304 2024
imp 15292 15305
all 15306
= 1982 609
imp 15308 92
imp 1981 15309
imp 15310 92
imp 15311 92
all 15312
imp 15313 92
imp 583 15314
imp 15315 92
imp 1420 15316
imp 15317 92
imp 1236 2508
= 1804 609
imp 15320 92
all 15321
imp 15322 92
imp 15323 92
imp 513 15324
imp 15325 92
imp 583 15326
imp 15327 92
imp 15319 15328
imp 15329 92
= 1788 602
imp 15330 15331
imp 15318 15332
all 15333
all 15334
spec 2051 130 3452
spec 15335 17 15336
spec 15307 1 15337
spec 15276 5 15338
mp 15187 15339 3452
mp 15250 15340 3452
subst 15222 130 15217 15236 15341
+ 1382 5
= 1 15221
= 15221 42
refl 1822
law 15346
subst 15345 73 1382 14298 15347
subst 15344 1822 15343 15348 15347
+ 5 1382
= 25 42
spec 15 5 3452
spec 15351 1382 15352
= 1875 25
refl 15215
law 15355
subst 15354 73 1382 14298 15356
subst 15220 15350 15343 15353 15357
subst 15220 15343 1822 15349 15358
subst 15220 1822 15217 15342 15359
mp 15218 15219 15360
intro 15361
mp 2057 15214 15362
intro 15363
mp 15213 3452 15364
intro 15365
gen 15366
mp 15189 15205 15367
intro 15368
dne 15369
intro 15370
gen 15371
gen 15372
gen 15373
mp 2064 15174 15374
intro 15375
+ 2013 1
= 15377 285
imp 15378 92
imp 2022 15379
imp 15380 92
imp 15381 92
all 15382
imp 15383 92
imp 450 15384
imp 15385 92
imp 1354 15386
imp 15387 92
imp 15274 1986
imp 15388 15389
imp 450 15390
imp 15304 2027
imp 15292 15392
imp 5638 15393
all 15394
imp 15331 92
imp 513 15396
imp 15397 92
imp 15330 15398
imp 15318 15399
imp 583 15400
all 15401
all 15402
spec 2045 130 3452
spec 15403 17 15404
spec 15395 5 15405
spec 15391 1 15406
mp 583 15407 14862
mp 1993 15408 3452
mp 1815 15409 3452
mp 1789 3452 3452
intro 15411
intro 15412
mp 1791 15410 15413
intro 15414
dne 15415
mp 1789 3452 15416
intro 15417
= 535 1
mp 1803 3452 3452
intro 15420
intro 15421
mp 1814 3452 15422
intro 15423
dne 15424
mp 1236 15425 3452
spec 3 1 3452
= 535 13
= 439 1
* 0 5
spec 52 5 3452
= 439 1382
subst 15432 17 0 3452 14191
subst 15429 15430 0 15431 15433
refl 1788
law 15435
subst 15428 72 0 15434 15436
subst 15419 2 1 15427 15437
subst 15419 1 130 15426 15438
mp 1789 3452 15439
intro 15440
mp 1237 15418 15441
intro 15442
dne 15443
intro 15444
intro 15445
gen 15446
gen 15447
gen 15448
gen 15449
mp 2052 15376 15450
intro 15451
mp 1990 3452 3452
intro 15453
intro 15454
mp 1992 3452 15455
intro 15456
dne 15457
mp 583 15458 3452
= 535 145
imp 15460 92
imp 2070 15461
imp 15462 92
= 2071 285
imp 15464 92
all 15465
imp 15466 92
imp 15467 92
imp 2070 15468
imp 15469 92
imp 2012 15465
imp 15471 92
+ 2337 1
= 15473 602
imp 15474 92
imp 15280 15475
imp 15476 92
imp 5756 2913
+ 2013 5
= 15479 285
imp 15480 92
imp 601 15481
imp 15482 92
= 755 602
imp 15484 92
all 15485
imp 15486 92
+ 2337 17
= 15488 602
imp 15489 92
imp 15487 15490
imp 15491 92
+ 1887 1
= 15493 602
imp 15494 92
imp 15280 15495
imp 15496 92
= 145 5
imp 15498 2029
imp 15499 92
imp 15497 15500
imp 15492 15501
= 652 609
imp 15503 92
all 15504
imp 15505 92
+ 2378 130
= 15507 609
imp 15508 92
imp 15506 15509
imp 15510 92
= 7 609
imp 15512 92
all 15513
imp 15514 92
+ 14516 1
= 15516 609
imp 15517 92
imp 15515 15518
imp 15519 92
imp 5756 92
imp 9369 15521
imp 15522 92
imp 15520 15523
imp 15511 15524
all 15525
= 755 780
imp 15527 92
all 15528
imp 15529 92
+ 11972 17
= 15531 780
imp 15532 92
imp 15530 15533
imp 15534 92
= 7 780
imp 15536 92
all 15537
imp 15538 92
+ 15069 1
= 15540 780
imp 15541 92
imp 15539 15542
imp 15543 92
imp 9444 2029
imp 15545 92
imp 15544 15546
imp 15535 15547
all 15548
all 15549
= 755 813
imp 15551 92
all 15552
imp 15553 92
* 780 130
+ 15555 17
= 15556 813
imp 15557 92
imp 15554 15558
imp 15559 92
+ 15090 1
= 15561 813
imp 15562 92
imp 5608 15563
imp 15564 92
imp 15565 2031
imp 15560 15566
all 15567
all 15568
all 15569
= 2014 1252
imp 15571 92
imp 2012 15572
imp 15573 92
= 2023 1252
imp 15575 92
imp 2022 15576
imp 15577 92
imp 15578 2031
imp 15574 15579
all 15580
all 15581
all 15582
all 15583
spec 2038 285 3452
spec 15584 145 15585
spec 15570 130 15586
spec 15550 5 15587
spec 15526 1 15588
spec 15502 17 15589
mp 15483 15590 3452
mp 15472 15591 3452
mp 2065 3452 3452
intro 15593
intro 15594
mp 15478 15592 15595
intro 15596
dne 15597
subst 15477 5 17 15598 3452
intro 15599
mp 2012 3452 3452
mp 15464 15601 3452
intro 15602
mp 15472 15600 15603
mp 2018 3452 15604
intro 15605
gen 15606
mp 15466 3452 15607
intro 15608
dne 15609
intro 15610
mp 15467 3452 3452
intro 15612
intro 15613
mp 15469 3452 15614
intro 15615
dne 15616
mp 15467 15611 15617
intro 15618
mp 2070 3452 3452
intro 15620
intro 15621
mp 15469 3452 15622
intro 15623
dne 15624
mp 2070 15619 15625
intro 15626
imp 1353 2923
imp 450 15470
imp 15629 92
imp 15628 15630
mp 15629 3452 3452
intro 15632
intro 15633
mp 15631 3452 15634
intro 15635
dne 15636
mp 450 15637 3452
mp 15470 15627 15638
intro 15639
mp 1983 3452 3452
intro 15641
intro 15642
mp 1985 3452 15643
intro 15644
dne 15645
mp 1983 15640 15646
intro 15647
mp 1981 3452 3452
intro 15649
intro 15650
mp 1985 3452 15651
intro 15652
dne 15653
mp 1981 15648 15654
intro 15655
mp 1986 15656 3452
mp 15463 3452 15657
intro 15658
gen 15659
mp 1988 15459 15660
intro 15661
dne 15662
intro 15663
intro 15664
intro 15665
gen 15666
gen 15667
gen 15668
gen 15669
mp 2046 15452 15670
intro 15671
= 285 211
imp 15673 92
all 15674
spec 428 145 3452
= 322 389
imp 15677 92
all 15678
imp 15679 92
= 322 651
imp 15681 92
all 15682
imp 15683 92
imp 5234 335
imp 15684 15685
spec 8213 186 8214
spec 15686 145 15687
imp 115 326
spec 193 0 3452
spec 15689 17 15690
mp 14855 15691 14857
mp 15680 15688 15692
intro 15601
intro 15694
mp 2017 3452 15695
intro 15696
dne 15697
mp 2012 15693 15698
mp 5638 15676 15699
imp 1613 92
imp 6086 15701
imp 15702 92
= 652 6
imp 15704 92
all 15705
imp 15706 92
* 211 145
+ 15708 130
= 15709 602
imp 15710 92
imp 15707 15711
imp 15712 92
* 211 17
+ 15714 5
= 15715 602
imp 15716 92
imp 191 15717
imp 15718 92
= 131 285
imp 15720 92
all 15721
imp 15722 92
= 1347 130
imp 15724 92
all 15725
imp 15726 92
= 1506 5
imp 15728 92
all 15729
imp 15730 92
= 8 602
imp 15732 92
all 15733
imp 15734 92
imp 15735 5910
imp 15731 15736
spec 232 145 3452
spec 15737 17 15738
= 755 186
imp 15740 92
all 15741
imp 15742 92
* 6 130
+ 15744 17
= 15745 609
+ 61 145
= 15747 609
imp 15748 454
imp 15746 15749
imp 15743 15750
= 652 389
imp 15752 92
all 15753
imp 15754 92
* 186 5
+ 15756 130
= 15757 780
* 186 1
+ 15759 285
= 15760 780
imp 15761 222
imp 15758 15762
imp 15755 15763
all 15764
= 3464 651
imp 15766 92
all 15767
imp 15768 92
* 389 5
+ 15770 145
= 15771 813
= 677 813
imp 15773 222
imp 15772 15774
imp 15769 15775
all 15776
all 15777
= 659 1252
= 662 1252
imp 15780 222
imp 15779 15781
imp 657 15782
all 15783
all 15784
all 15785
= 659 1514
= 662 1514
imp 15788 222
imp 15787 15789
imp 657 15790
all 15791
all 15792
all 15793
all 15794
spec 671 602 3452
spec 15795 1 15796
spec 15786 5 15797
spec 15778 130 15798
spec 15765 17 15799
spec 15751 145 15800
mp 191 15801 3452
mp 15716 15802 3452
mp 15710 15803 3452
mp 15727 15739 15804
= 3464 186
imp 15806 92
all 15807
imp 15808 92
* 6 285
+ 15810 145
= 15811 609
+ 61 17
= 15813 609
imp 15814 15735
imp 15812 15815
imp 15809 15816
= 5832 389
imp 15818 92
all 15819
imp 15820 92
+ 15756 285
= 15822 780
+ 15759 130
= 15824 780
imp 15825 222
imp 15823 15826
imp 15821 15827
all 15828
= 5974 651
imp 15830 92
all 15831
imp 15832 92
+ 15770 602
= 15834 813
imp 15835 15774
imp 15833 15836
all 15837
all 15838
spec 15786 130 15797
spec 15839 5 15840
spec 15829 145 15841
spec 15817 17 15842
mp 15707 15843 3452
mp 15710 15844 3452
mp 15716 15845 3452
mp 15723 15805 15846
mp 6086 3452 15847
+ 15708 5
= 15709 15849
+ 1 145
= 15851 42
imp 15852 6086
= 10484 13
imp 15854 9369
all 15855
spec 46 130 3452
spec 15856 5 15857
spec 15853 15708 15858
= 15811 1
= 15745 15813
subst 2598 145 17 15847 5627
refl 15715
law 15863
subst 15861 17 145 15862 15864
= 1 15745
subst 15866 15715 602 3452 15864
subst 6487 15715 15849 15865 15867
subst 15860 602 15849 15868 3452
mp 15850 15859 15869
mp 1613 15848 15870
intro 15871
intro 15872
mp 15716 3452 3452
intro 15874
intro 15875
mp 15718 3452 15876
intro 15877
dne 15878
mp 15716 15873 15879
intro 15880
mp 191 3452 3452
intro 15882
intro 15883
mp 15718 3452 15884
intro 15885
dne 15886
mp 191 15881 15887
intro 15888
+ 1061 17
= 15890 609
imp 15891 92
imp 5224 15892
imp 15893 92
subst 15894 285 211 3452 3452
mp 15719 15889 15895
intro 15896
mp 15710 3452 3452
intro 15898
intro 15899
mp 15712 3452 15900
intro 15901
dne 15902
mp 15710 15897 15903
intro 15904
mp 15707 3452 3452
intro 15906
intro 15907
mp 15712 3452 15908
intro 15909
dne 15910
mp 15707 15905 15911
intro 15912
= 3464 5
imp 15914 92
all 15915
imp 15916 92
* 1 285
+ 15918 145
= 15919 609
imp 15920 92
imp 15917 15921
imp 15922 92
subst 15923 285 211 3452 3452
mp 15713 15913 15924
mp 15703 3452 15925
intro 15926
gen 15927
mp 15675 15700 15928
intro 15929
dne 15930
intro 15931
intro 15932
gen 15933
gen 15934
gen 15935
gen 15936
gen 15937
gen 15938
mp 2039 15672 15939
intro 15940
= 1788 145
imp 15942 92
imp 513 15943
imp 15944 92
imp 15945 92
all 15946
imp 15947 92
imp 15948 92
all 15949
imp 15950 92
imp 335 15951
spec 1800 5 3452
spec 15952 1 15953
mp 335 15954 5672
imp 15189 92
imp 1353 209
imp 2027 92
all 15958
imp 15959 92
imp 450 15960
imp 15961 92
imp 15957 15962
imp 15963 92
imp 15964 92
all 15965
imp 15966 92
spec 15965 5 3452
imp 1986 15388
imp 2027 15292
all 15970
imp 15398 15318
all 15972
all 15973
spec 1997 130 3452
spec 15974 17 15975
spec 15971 5 15976
spec 15969 1 15977
mp 1792 15978 3452
mp 1993 15968 15979
intro 15980
mp 15967 3452 15981
intro 15982
gen 15983
mp 1794 3452 15984
intro 15985
dne 15986
mp 15956 3452 15987
intro 15988
gen 15989
mp 1797 15955 15990
intro 15991
dne 15992
mp 2006 3452 15993
intro 15994
imp 209 1471
+ 2554 1
= 15997 17
imp 15998 92
imp 469 15999
imp 16000 92
imp 16001 92
all 16002
imp 16003 92
imp 335 16004
imp 16005 92
imp 15996 16006
imp 16007 92
spec 2004 0 3452
intro 5660
mp 15996 3452 16010
mp 335 8200 3452
mp 5195 16012 8231
intro 16013
dne 16014
intro 16015
mp 16005 16011 16016
intro 16017
mp 16008 16009 16018
intro 16019
mp 2006 3452 16020
intro 16021
mp 210 15995 16022
intro 16023
dne 16024
gen 16025
gen 16026
mp 2008 15941 16027
intro 16028
spec 5197 17 5198
= 322 186
imp 16031 92
all 16032
imp 16033 92
imp 204 335
imp 16034 16035
spec 8213 211 8214
spec 16036 17 16037
spec 15689 1 15690
mp 115 16039 5667
mp 326 16038 16040
mp 1791 3452 14866
intro 16042
dne 16043
mp 513 16041 16044
mp 583 16030 16045
subst 1802 17 0 3452 9110
mp 14850 16046 16047
intro 16048
dne 16049
intro 16050
mp 1420 3452 16051
spec 1987 1 3452
mp 1792 16053 3452
intro 16054
intro 16055
mp 1990 16052 16056
intro 16057
intro 16058
gen 16059
gen 16060
gen 16061
gen 16062
mp 1998 16029 16063
intro 16064
+ 130 72
+ 0 73
= 16066 16067
imp 16068 92
all 16069
imp 16070 92
imp 16071 92
all 16072
imp 16073 92
spec 1885 1 3452
spec 1884 5 16075
+ 145 72
= 16077 16067
imp 16078 92
all 16079
imp 16080 92
imp 16081 92
all 16082
imp 16083 92
+ 145 73
= 16066 16085
imp 16086 92
all 16087
imp 16088 92
imp 16089 92
all 16090
imp 16091 92
+ 145 166
+ 285 344
= 16093 16094
imp 16095 92
all 16096
imp 16097 92
imp 16098 92
all 16099
imp 16100 92
+ 285 166
+ 17 344
= 16102 16103
imp 16104 92
all 16105
imp 16106 92
imp 16107 92
all 16108
imp 16109 92
= 16093 16103
imp 16111 92
all 16112
imp 16113 92
imp 16114 92
all 16115
imp 16116 92
imp 16110 16117
imp 16101 16118
+ 285 1919
= 16120 1930
imp 16121 92
all 16122
imp 16123 92
imp 16124 92
all 16125
imp 16126 92
= 16120 1921
imp 16128 92
all 16129
imp 16130 92
imp 16131 92
all 16132
imp 16133 92
imp 1928 16134
imp 16127 16135
all 16136
spec 1917 1 3452
spec 1916 5 16138
spec 16137 17 16139
spec 16119 0 16140
+ 130 73
= 16077 16142
imp 16143 92
all 16144
imp 16145 92
imp 16146 92
all 16147
imp 16148 92
= 1875 16094
imp 16150 92
all 16151
imp 16152 92
imp 16153 92
all 16154
imp 16155 92
imp 16110 16156
spec 1940 1 3452
spec 1939 17 16158
spec 16157 5 16159
= 73 285
imp 16161 92
all 16162
imp 16163 92
+ 285 14516
+ 17 1557
= 16165 16166
imp 16167 92
all 16168
imp 16169 92
imp 16170 92
all 16171
imp 16172 92
imp 16173 16110
imp 16164 16174
= 344 602
imp 16176 92
all 16177
imp 16178 92
+ 130 15069
+ 17 2280
= 16180 16181
imp 16182 92
all 16183
imp 16184 92
imp 16185 92
all 16186
imp 16187 92
imp 16188 1928
imp 16179 16189
all 16190
spec 1950 1 3452
spec 1949 130 16192
spec 16191 17 16193
spec 16175 5 16194
mp 1960 3452 3452
intro 16196
intro 16197
mp 1962 3452 16198
intro 16199
dne 16200
mp 587 3452 3452
intro 16202
intro 16203
mp 1959 16201 16204
intro 16205
dne 16206
mp 587 16195 16207
mp 1896 16208 3452
mp 16149 16160 16209
mp 16092 16141 16210
spec 1953 1 3452
spec 1952 17 16212
mp 506 3452 3452
intro 16214
intro 16215
mp 1962 3452 16216
intro 16217
dne 16218
mp 506 16213 16219
mp 16084 16211 16220
mp 16074 16076 16221
mp 374 3452 16222
mp 587 3452 16207
imp 2121 506
imp 458 16225
all 16226
imp 16227 92
imp 16164 16228
imp 16229 92
imp 16230 92
imp 14312 16231
mp 16230 3452 3452
intro 16233
intro 16234
mp 16232 3452 16235
intro 16236
dne 16237
mp 16227 3452 3452
intro 16239
intro 16240
mp 16229 16238 16241
intro 16242
dne 16243
spec 16226 1 16244
+ 285 72
= 16246 16067
imp 16247 92
all 16248
imp 16249 92
imp 16250 92
all 16251
imp 16252 92
spec 1884 130 16075
= 16246 16085
imp 16255 92
all 16256
imp 16257 92
imp 16258 92
all 16259
imp 16260 92
+ 602 166
= 16262 16094
imp 16263 92
all 16264
imp 16265 92
imp 16266 92
all 16267
imp 16268 92
= 16262 16103
imp 16270 92
all 16271
imp 16272 92
imp 16273 92
all 16274
imp 16275 92
imp 16110 16276
imp 16269 16277
+ 609 1919
= 16279 1930
imp 16280 92
all 16281
imp 16282 92
imp 16283 92
all 16284
imp 16285 92
= 16279 1921
imp 16287 92
all 16288
imp 16289 92
imp 16290 92
all 16291
imp 16292 92
imp 1928 16293
imp 16286 16294
all 16295
spec 1916 130 16138
spec 16296 17 16297
spec 16278 0 16298
+ 285 73
= 16077 16300
imp 16301 92
all 16302
imp 16303 92
imp 16304 92
all 16305
imp 16306 92
spec 16157 130 16159
= 73 602
imp 16309 92
all 16310
imp 16311 92
= 15070 16181
imp 16313 92
all 16314
imp 16315 92
imp 16316 92
all 16317
imp 16318 92
imp 16319 16110
imp 16312 16320
= 344 609
imp 16322 92
all 16323
imp 16324 92
+ 130 15090
+ 17 7246
= 16326 16327
imp 16328 92
all 16329
imp 16330 92
imp 16331 92
all 16332
imp 16333 92
imp 16334 1928
imp 16325 16335
all 16336
spec 1949 145 16192
spec 16337 17 16338
spec 16321 130 16339
mp 458 16340 3452
+ 145 1557
= 16165 16342
imp 16343 92
all 16344
imp 16345 92
imp 16346 92
all 16347
imp 16348 92
+ 602 15069
= 16350 16181
imp 16351 92
all 16352
imp 16353 92
imp 16354 92
all 16355
imp 16356 92
+ 17 15069
+ 602 2280
= 16358 16359
imp 16360 92
all 16361
imp 16362 92
imp 16363 92
all 16364
imp 16365 92
imp 16357 16366
+ 17 15090
= 16368 15092
imp 16369 92
all 16370
imp 16371 92
imp 16372 92
all 16373
imp 16374 92
imp 16334 16375
all 16376
spec 1940 145 3452
spec 16377 130 16378
spec 16367 17 16379
mp 16349 16380 3452
mp 15066 16341 16381
mp 16307 16308 16382
mp 16261 16299 16383
mp 506 16213 3452
mp 16084 16384 16385
mp 16253 16254 16386
mp 587 16245 16387
mp 458 16388 3452
intro 16389
intro 16390
gen 16391
mp 1965 16224 16392
intro 16393
mp 1968 16223 16394
intro 16395
intro 16396
intro 16397
gen 16398
gen 16399
gen 16400
gen 16401
mp 1977 16065 16402
intro 16403
+ 0 1431
= 1920 16405
imp 16406 92
all 16407
imp 16408 92
imp 16409 92
all 16410
imp 16411 92
+ 17 15223
= 16413 1876
imp 16414 92
all 16415
imp 16416 92
spec 16410 0 3452
+ 5 15216
= 16419 16067
spec 16415 1 3452
= 16413 1
= 166 1
+ 0 166
= 1 16424
= 16424 1
+ 0 1382
spec 3 1382 3452
= 16424 2
refl 16067
law 16430
subst 16429 73 1382 14298 16431
subst 16426 16427 1382 16428 16432
subst 16425 16067 1382 16433 16431
subst 16423 1382 16067 16434 14298
subst 14297 73 5 3452 14300
subst 2028 73 16067 16435 16436
+ 5 0
add0 5
law 16439
= 16413 25
refl 16419
law 16442
subst 16441 15216 0 15231 16443
subst 16422 16438 5 16440 16444
subst 16422 5 16067 16437 16445
mp 16420 16421 16446
intro 16447
mp 16417 16418 16448
intro 16449
mp 16412 3452 16450
intro 16451
gen 16452
mp 929 3452 16453
intro 16454
dne 16455
intro 16456
gen 16457
gen 16458
mp 1954 16404 16459
intro 16460
+ 130 1557
= 15058 16462
imp 16463 92
all 16464
imp 16465 92
imp 16466 92
all 16467
imp 16468 92
+ 145 2280
= 15070 16470
imp 16471 92
all 16472
imp 16473 92
imp 16474 92
all 16475
imp 16476 92
+ 602 15090
+ 285 7246
= 16478 16479
imp 16480 92
all 16481
imp 16482 92
imp 16483 92
all 16484
imp 16485 92
* 609 439
+ 285 16487
= 16488 16470
imp 16489 92
all 16490
imp 16491 92
spec 16484 72 3452
* 602 72
+ 145 16494
* 602 73
+ 130 16496
= 16495 16497
spec 16490 73 3452
= 16488 1
* 8773 5
+ 145 16501
* 609 130
* 16503 17
+ 285 16504
= 16505 1
+ 285 8773
= 16507 1
= 15058 1
+ 130 14515
* 16503 5
+ 145 16511
= 16512 1
* 17 602
* 1 16514
+ 16515 130
* 609 166
+ 145 16517
= 1 16518
= 16518 1
+ 130 16515
= 146 15851
spec 15 130 3452
spec 16522 16515 16523
= 16518 146
= 16517 1
* 602 1382
* 609 13634
= 16528 1
* 1 8773
* 5 16503
= 16531 62
= 2280 10441
spec 69 602 3452
spec 16533 17 16534
refl 16530
law 16536
subst 16532 8773 16514 16535 16537
* 10404 17
* 848 1
* 5 2280
= 16540 16541
spec 88 602 13662
spec 16542 17 16543
* 1557 17
* 15069 130
= 16546 1061
spec 16533 1 16534
refl 16545
law 16549
subst 16547 1557 10404 16548 16550
= 1 16546
* 15069 1
* 609 62
= 16553 16554
* 15090 1
* 780 62
= 16556 16557
all 16558
spec 89 602 3452
spec 16559 1 16560
spec 16555 17 16561
subst 16552 16545 16527 16562 16550
subst 16529 16545 16539 16551 16563
subst 16529 16539 16530 16544 16564
subst 16529 16530 16515 16538 16565
= 16517 2280
refl 16496
law 16568
subst 16567 73 1382 14298 16569
subst 16526 16527 16515 16566 16570
refl 16497
law 16572
subst 16525 16496 16515 16571 16573
subst 16520 16521 16516 16524 16574
subst 16519 16497 16516 16575 16573
= 16512 146
= 16511 1
* 16514 1
* 130 609
* 16580 5
= 16581 1
* 17 10404
* 130 848
= 16584 1
* 1382 602
spec 14660 602 14661
* 73 602
* 166 609
= 16589 10441
refl 16588
law 16591
subst 16590 73 1382 14298 16592
= 1 16589
spec 13678 602 14672
subst 16594 16588 16583 16595 16592
subst 16585 16588 16586 16593 16596
subst 16585 16586 16515 16587 16597
* 17 1557
* 130 15069
= 16600 344
refl 16599
law 16602
subst 16601 1557 10404 16548 16603
* 16580 1
* 130 2280
= 16605 16606
spec 14670 602 14671
spec 16607 1 16608
subst 16582 16599 16583 16604 16609
subst 16582 16583 16515 16598 16610
= 16511 67
refl 14515
law 16613
subst 16612 8773 16514 16535 16614
subst 16578 16579 16515 16611 16615
refl 16510
law 16617
subst 16577 14515 16515 16616 16618
subst 16513 16521 16516 16524 16619
subst 16513 16516 16497 16576 16620
+ 145 67
= 15058 16622
= 1 16503
refl 8773
law 16625
subst 16624 8773 285 3452 16626
refl 1889
law 16628
subst 16623 285 8773 16627 16629
subst 16509 16510 16497 16621 16630
subst 16508 1889 16497 16631 3452
+ 285 1382
= 16505 16633
refl 16502
law 16635
subst 16634 8773 285 3452 16636
subst 16506 1888 16497 16632 16637
* 5 16514
+ 16639 145
= 1 16505
+ 145 16639
spec 10529 16639 10530
= 16505 1347
= 16504 1
* 16514 5
* 16580 17
= 16647 1
* 17 940
* 17 609
* 130 16650
= 16651 1
* 3084 602
= 14651 14677
spec 13679 17 13680
spec 16654 602 16655
* 72 602
* 439 609
= 16658 10441
refl 16657
law 16660
subst 16659 72 3084 14184 16661
= 1 16658
= 1238 14640
spec 14670 5 14671
spec 16664 602 16665
subst 16663 16657 16649 16666 16661
subst 16652 16657 16653 16662 16667
subst 16652 16653 16639 16656 16668
* 17 14516
* 609 17
* 130 16671
= 16672 344
spec 16533 5 16534
refl 16670
law 16675
subst 16673 14516 940 16674 16676
spec 16607 5 16608
subst 16648 16670 16649 16677 16678
subst 16648 16649 16639 16669 16679
= 16504 1382
refl 16501
law 16682
subst 16681 8773 16514 16535 16683
subst 16645 16646 16639 16680 16684
subst 16644 16501 16639 16685 16636
subst 16506 16642 16640 16643 16686
subst 16641 16502 16640 16687 16636
= 16488 1347
= 16487 1
* 602 3084
* 609 2141
= 16692 1
* 5 8773
* 17 16503
= 16695 73
refl 16694
law 16697
subst 16696 8773 16514 16535 16698
* 940 17
* 16650 1
* 17 2280
= 16701 16702
spec 13679 602 13680
spec 16703 17 16704
* 14516 17
* 16671 130
= 16707 1061
refl 16706
law 16709
subst 16708 14516 940 16674 16710
= 1 16707
* 16671 1
* 609 73
= 16713 16714
spec 16559 5 16560
spec 16715 17 16716
subst 16712 16706 16691 16717 16710
subst 16693 16706 16700 16711 16718
subst 16693 16700 16694 16705 16719
subst 16693 16694 16639 16699 16720
= 16487 2280
refl 16494
law 16723
subst 16722 72 3084 14184 16724
subst 16690 16691 16639 16721 16725
refl 16495
law 16727
subst 16689 16494 16639 16726 16728
subst 16500 16642 16640 16643 16729
subst 16500 16640 16502 16688 16730
subst 16500 16502 16497 16638 16731
mp 16498 16499 16732
intro 16733
mp 16492 16493 16734
intro 16735
mp 16486 3452 16736
intro 16737
gen 16738
mp 1892 3452 16739
intro 16740
dne 16741
mp 16477 3452 16742
intro 16743
gen 16744
mp 1895 3452 16745
intro 16746
dne 16747
mp 16469 3452 16748
intro 16749
gen 16750
mp 1944 3452 16751
intro 16752
dne 16753
intro 16754
intro 16755
gen 16756
gen 16757
gen 16758
gen 16759
mp 1951 16461 16760
intro 16761
spec 15064 1 3452
= 1921 1920
spec 15052 5 3452
+ 145 14508
= 1 16766
refl 1920
law 16768
subst 16767 1920 1921 3452 16769
mp 16764 16765 16770
intro 16771
mp 15054 16763 16772
intro 16773
mp 15066 3452 16774
intro 16775
gen 16776
mp 1924 3452 16777
intro 16778
dne 16779
mp 15057 3452 16780
intro 16781
gen 16782
mp 1927 3452 16783
intro 16784
dne 16785
intro 16786
gen 16787
gen 16788
gen 16789
mp 1941 16762 16790
intro 16791
= 16165 16462
imp 16793 92
all 16794
imp 16795 92
imp 16796 92
all 16797
imp 16798 92
= 16350 16470
imp 16800 92
all 16801
imp 16802 92
imp 16803 92
all 16804
imp 16805 92
+ 609 15090
= 16807 16479
imp 16808 92
all 16809
imp 16810 92
imp 16811 92
all 16812
imp 16813 92
+ 780 13363
+ 602 7423
= 16815 16816
imp 16817 92
all 16818
imp 16819 92
imp 16820 92
all 16821
imp 16822 92
* 780 151
+ 609 16824
= 16825 16479
imp 16826 92
all 16827
imp 16828 92
spec 16821 153 3452
* 609 153
+ 602 16831
* 609 25
+ 145 16833
= 16832 16834
spec 16827 25 3452
= 16825 1
+ 602 16503
+ 16838 15069
* 780 145
+ 609 16840
* 780 17
+ 16841 16842
= 16843 1
+ 285 16671
+ 16845 15069
+ 602 15555
+ 16847 16842
= 16848 1
+ 15070 16671
+ 602 16842
+ 16851 15555
= 16852 1
+ 16470 16671
+ 285 15090
+ 16855 15555
= 16856 1
+ 16650 145
+ 10441 16858
* 780 153
+ 285 16860
= 1 16861
= 16861 1
+ 10441 16650
+ 145 16864
* 130 780
+ 1015 16866
+ 285 16867
= 16868 1
+ 145 16650
+ 10441 16870
+ 285 16866
+ 1015 16872
+ 1015 1
= 16873 16874
spec 10529 16650 10530
refl 16871
law 16877
subst 16875 16870 16858 16876 16878
+ 285 16874
+ 1015 1347
= 16880 16881
+ 602 8
+ 5 1506
= 16883 16884
all 16885
spec 34 145 3452
spec 16886 10441 16887
spec 16882 16650 16888
subst 16869 16871 16859 16879 16889
= 16861 1347
= 16860 1
* 609 42
* 780 5913
= 16894 1
+ 2280 16671
+ 15090 15555
= 16897 1
+ 10441 16671
+ 1015 15555
= 16900 16874
= 7246 10464
spec 69 609 3452
spec 16902 17 16903
refl 16899
law 16905
subst 16901 16671 16650 16904 16906
+ 1 15555
= 16897 16908
spec 16902 1 16903
refl 16896
law 16911
subst 16909 2280 10441 16910 16912
subst 16898 16899 16864 16907 16913
* 780 8
+ 15090 7246
= 16915 16916
* 813 8
+ 13363 7423
= 16918 16919
all 16920
spec 77 609 3452
spec 16921 1 16922
spec 16917 17 16923
subst 16895 16896 16864 16914 16924
= 16860 7246
spec 11593 1 11594
refl 16833
law 16928
subst 16926 25 42 16927 16929
subst 16892 16893 16864 16925 16930
refl 16834
law 16932
subst 16891 16833 16864 16931 16933
subst 16863 16865 16859 16890 16934
subst 16862 16834 16859 16935 16933
+ 10441 145
+ 16937 16650
+ 1015 285
+ 16939 16866
= 16940 1
+ 16939 1
= 16942 16881
* 17 813
+ 16944 5
+ 16945 1
+ 16944 8
= 16946 16947
all 16948
spec 23 10441 3452
spec 16949 145 16950
spec 16943 16650 16951
subst 16941 16871 16859 16879 16952
+ 16937 16671
+ 16939 15555
= 16955 16942
refl 16954
law 16957
subst 16956 16671 16650 16904 16958
= 16856 16908
= 16855 1
+ 145 10441
spec 10529 10441 10530
= 16855 1347
refl 16470
law 16965
subst 16964 2280 10441 16910 16966
subst 16961 16962 16937 16963 16967
refl 16854
law 16969
subst 16960 16470 16937 16968 16970
subst 16857 16954 16938 16959 16971
subst 16857 16938 16859 16953 16972
subst 16857 16859 16834 16936 16973
= 16852 16908
refl 16850
law 16976
subst 16975 15070 16470 3452 16977
subst 16853 16854 16834 16974 16978
+ 16650 285
+ 848 16980
= 1 16852
+ 848 285
+ 16983 16650
+ 10720 602
+ 16985 16866
= 16986 1
+ 285 16650
+ 848 16988
+ 602 16866
+ 10720 16990
+ 10720 1
= 16991 16992
spec 10499 16650 10500
refl 16989
law 16995
subst 16993 16988 16980 16994 16996
+ 16985 1
+ 10720 1506
= 16998 16999
+ 10723 5
+ 17001 1
+ 10723 8
= 17002 17003
all 17004
spec 23 848 3452
spec 17005 285 17006
spec 17000 16650 17007
subst 16987 16989 16981 16997 17008
+ 16983 16671
+ 16985 15555
= 17011 16998
refl 17010
law 17013
subst 17012 16671 16650 16904 17014
= 16851 1
+ 285 848
spec 10499 848 10500
= 16851 1506
spec 16902 5 16903
refl 15070
law 17021
subst 17019 15069 848 17020 17022
subst 17016 17017 16983 17018 17023
subst 16975 15070 16983 17024 16977
subst 16853 17010 16984 17015 17025
subst 16853 16984 16981 17009 17026
subst 16982 16850 16981 17027 16977
+ 16980 848
+ 16866 602
+ 17030 10720
= 17031 1
+ 16650 16983
+ 16866 16992
+ 16866 1
+ 10720 17035
= 17034 17036
* 145 813
+ 17038 8
+ 17038 1
+ 5 17040
= 17039 17041
all 17042
spec 34 16650 3452
spec 17043 848 17044
spec 17037 285 17045
+ 16650 17017
+ 602 10720
+ 16866 17048
= 17049 17035
refl 17047
law 17051
subst 17050 17017 16983 17018 17052
+ 17030 1
+ 16866 1506
= 17054 17055
+ 17038 5
+ 17057 1
= 17058 17039
all 17059
spec 23 16650 3452
spec 17060 285 17061
spec 17056 848 17062
subst 17032 17047 17033 17053 17063
subst 17032 17033 16981 17046 17064
+ 16980 15069
+ 17030 16842
= 17067 17054
refl 17066
law 17069
subst 17068 15069 848 17020 17070
+ 1 16842
= 16848 17072
= 16847 1
= 16847 1506
refl 16845
law 17076
subst 17075 16671 16650 16904 17077
subst 17074 16988 16980 16994 17078
refl 16846
law 17080
subst 17073 16845 16980 17079 17081
subst 16849 17066 17029 17071 17082
subst 16849 17029 16981 17065 17083
subst 16849 16981 16850 17028 17084
subst 16849 16850 16834 16979 17085
= 16843 17072
refl 16839
law 17088
subst 17087 16838 16845 3452 17089
subst 16844 16846 16834 17086 17090
+ 16580 602
+ 848 17092
= 1 16843
+ 17092 848
* 145 780
+ 17096 609
+ 17097 10720
= 17098 1
+ 848 602
+ 16580 17100
+ 17096 16992
+ 17096 1
+ 10720 17103
= 17102 17104
* 285 813
+ 17106 8
+ 17106 1
+ 5 17108
= 17107 17109
all 17110
spec 34 16580 3452
spec 17111 848 17112
spec 17105 602 17113
+ 602 848
+ 16580 17115
+ 609 10720
+ 17096 17117
= 17118 17103
+ 1 609
= 2235 17120
spec 15 602 3452
spec 17121 848 17122
refl 17116
law 17124
subst 17119 17115 17100 17123 17125
+ 17097 1
+ 17096 2235
= 17127 17128
+ 17106 5
+ 17130 1
= 17131 17107
all 17132
spec 23 16580 3452
spec 17133 602 17134
spec 17129 848 17135
subst 17099 17116 17101 17126 17136
subst 17099 17101 17093 17114 17137
+ 17092 15069
+ 17097 16842
= 17140 17127
refl 17139
law 17142
subst 17141 15069 848 17020 17143
= 16841 1
+ 602 16580
spec 17121 16580 17122
= 16841 2235
spec 16902 130 16903
refl 16838
law 17150
subst 17148 16503 16580 17149 17151
subst 17145 17146 17092 17147 17152
subst 17087 16838 17092 17153 17089
subst 16844 17139 17095 17144 17154
subst 16844 17095 17093 17138 17155
subst 17094 16839 17093 17156 17089
+ 848 16580
+ 602 17158
+ 10720 17096
+ 609 17160
= 17161 1
+ 848 17146
+ 609 17096
+ 10720 17164
= 17165 16992
refl 17163
law 17167
subst 17166 17146 17092 17147 17168
+ 609 16992
+ 10720 2235
= 17170 17171
+ 780 8
+ 5 7195
= 17173 17174
all 17175
spec 34 602 3452
spec 17176 848 17177
spec 17172 16580 17178
subst 17162 17163 17093 17169 17179
= 16825 2235
= 16824 1
* 609 5913
+ 17 145
* 780 17184
= 17185 1
+ 15069 16503
+ 16842 16840
= 17188 1
+ 848 16503
+ 10720 16840
= 17191 16992
refl 17190
law 17193
subst 17192 16503 16580 17149 17194
+ 1 16840
= 17188 17196
refl 17187
law 17198
subst 17197 15069 848 17020 17199
subst 17189 17190 17158 17195 17200
* 780 25
+ 16842 7246
= 17202 17203
spec 16921 5 16922
spec 17204 130 17205
subst 17186 17187 17158 17201 17206
= 16824 7246
spec 16522 5 16523
refl 16831
law 17210
subst 17208 153 5913 17209 17211
subst 17182 17183 17158 17207 17212
refl 16832
law 17214
subst 17181 16831 17158 17213 17215
subst 16837 17159 17093 17180 17216
subst 16837 17093 16839 17157 17217
subst 16837 16839 16834 17091 17218
mp 16835 16836 17219
intro 17220
mp 16829 16830 17221
intro 17222
mp 16823 3452 17223
intro 17224
gen 17225
mp 16473 3452 17226
intro 17227
dne 17228
mp 16814 3452 17229
intro 17230
gen 17231
mp 16476 3452 17232
intro 17233
dne 17234
mp 16806 3452 17235
intro 17236
gen 17237
mp 1892 3452 17238
intro 17239
dne 17240
mp 16799 3452 17241
intro 17242
gen 17243
mp 1895 3452 17244
intro 17245
dne 17246
intro 17247
intro 17248
gen 17249
gen 17250
gen 17251
gen 17252
mp 1918 16792 17253
intro 17254
+ 130 164
= 1431 17256
imp 17257 92
all 17258
imp 17259 92
= 1431 164
imp 17261 92
all 17262
imp 17263 92
+ 145 5
= 1286 17265
imp 17266 92
all 17267
imp 17268 92
= 1286 145
imp 17270 92
all 17271
imp 17272 92
imp 17269 17273
imp 1290 17274
= 1557 18
imp 17276 92
all 17277
imp 17278 92
imp 17279 9245
imp 1600 17280
all 17281
spec 1873 130 3452
spec 17282 17 17283
spec 17275 166 17284
= 166 166
spec 17262 5 3452
refl 166
law 17288
mp 17286 17287 17289
intro 17290
mp 17264 17285 17291
= 344 1875
spec 17258 1 3452
= 1919 1
= 1 17256
refl 1875
law 17297
subst 17296 1875 1876 3452 17298
+ 0 1919
= 1 17300
= 17300 1
+ 0 1061
spec 3 1061 3452
= 17300 2
refl 1876
law 17306
subst 17305 344 1061 13710 17307
subst 17302 17303 1061 17304 17308
subst 17301 1876 1061 17309 17307
subst 17295 1061 1876 17310 13710
subst 17295 1876 1875 17299 17311
mp 17293 17294 17312
intro 17313
mp 17260 17292 17314
mp 1945 3452 17315
intro 17316
gen 17317
mp 1879 3452 17318
intro 17319
dne 17320
mp 348 3452 17321
intro 17322
gen 17323
mp 1882 3452 17324
intro 17325
dne 17326
intro 17327
gen 17328
gen 17329
mp 1886 17255 17330
intro 17331
+ 5 17
= 344 17333
imp 17334 92
all 17335
imp 17336 92
= 1431 17
imp 17338 92
all 17339
imp 17340 92
= 1431 18
imp 17342 92
all 17343
imp 17344 92
imp 17345 1435
imp 17341 17346
= 1286 18
imp 17348 92
all 17349
imp 17350 92
imp 17351 1290
imp 1394 17352
all 17353
spec 1868 17 3452
spec 17354 1 17355
spec 17347 5 17356
mp 934 17357 3452
spec 15351 1 15352
subst 1435 8 13 17359 3452
mp 17337 17358 17360
intro 17361
intro 17362
gen 17363
gen 17364
gen 17365
mp 1874 17332 17366
intro 17367
= 1431 2334
imp 17369 92
all 17370
= 1286 130
imp 17372 92
all 17373
imp 17374 92
+ 5911 1
= 17376 145
imp 17377 92
all 17378
imp 17379 92
spec 105 145 3452
subst 1600 0 17 16047 17381
intro 17382
= 131 0
imp 17384 92
all 17385
imp 17386 92
spec 1776 17 3452
+ 130 145
+ 17389 1
+ 0 145
= 17390 17391
imp 17392 92
all 17393
imp 17394 92
+ 17265 1
= 17396 6749
imp 17397 92
all 17398
imp 17399 92
= 146 0
imp 17401 92
all 17402
imp 17403 92
imp 17400 17404
+ 565 1
= 17406 18
imp 17407 92
all 17408
imp 17409 92
= 1347 17
imp 17411 92
all 17412
imp 17413 92
imp 17410 17414
all 17415
spec 184 17 3452
spec 17416 0 17417
spec 17405 130 17418
= 17376 17391
imp 17420 92
all 17421
imp 17422 92
= 17390 5911
imp 17424 92
all 17425
imp 17426 92
+ 145 285
+ 17428 1
= 17429 12466
imp 17430 92
all 17431
imp 17432 92
+ 12466 1
= 17434 5
imp 17435 92
all 17436
imp 17437 92
= 17429 5
imp 17439 92
all 17440
imp 17441 92
imp 17438 17442
imp 17433 17443
+ 285 602
+ 17445 1
= 17446 17
imp 17447 92
all 17448
imp 17449 92
= 17446 5
imp 17451 92
all 17452
imp 17453 92
imp 126 17454
imp 17450 17455
all 17456
+ 17 130
spec 143 17458 3452
spec 17457 2334 17459
spec 17444 6432 17460
= 17458 2334
= 17389 1
imp 17463 17442
spec 128 17458 3452
spec 17464 2334 17465
spec 16522 17 16523
subst 12347 2334 17458 17467 5926
mp 17462 17466 17468
mp 17427 17461 17469
= 146 17391
imp 17471 92
all 17472
imp 17473 92
= 17434 285
imp 17475 92
all 17476
imp 17477 92
= 1347 5
imp 17479 92
all 17480
imp 17481 92
imp 17482 17438
imp 17478 17483
+ 602 285
+ 17485 1
= 17486 17
imp 17487 92
all 17488
imp 17489 92
= 17486 5
imp 17491 92
all 17492
imp 17493 92
imp 126 17494
imp 17490 17495
all 17496
spec 143 2334 3452
spec 17497 130 17498
spec 17484 6432 17499
mp 17380 17500 3452
= 130 6432
imp 5845 17482
spec 128 130 3452
spec 17503 6432 17504
= 1 17391
spec 3 130 3452
refl 6432
law 17508
subst 17506 6432 130 17507 17509
mp 17502 17505 17510
mp 17474 17501 17511
mp 17423 17470 17512
mp 17395 17419 17513
mp 17387 17388 17514
mp 1236 17383 17515
intro 17516
= 15493 145
imp 17518 92
all 17519
imp 17520 92
= 17376 1887
imp 17522 92
all 17523
imp 17524 92
= 17434 8773
imp 17526 92
all 17527
imp 17528 92
+ 8773 1
= 17530 5
imp 17531 92
all 17532
imp 17533 92
imp 17534 17438
imp 17529 17535
spec 17497 1431 17498
spec 17536 130 17537
= 2334 1431
imp 5912 17438
spec 128 2334 3452
spec 17540 1431 17541
subst 8746 1431 2334 3452 8719
mp 17539 17542 17543
mp 17525 17538 17544
= 15281 145
imp 17546 92
all 17547
imp 17548 92
= 15493 14508
imp 17550 92
all 17551
imp 17552 92
= 17530 13478
imp 17554 92
all 17555
imp 17556 92
+ 13478 1
= 17558 5
imp 17559 92
all 17560
imp 17561 92
imp 17562 17534
imp 17557 17563
+ 16503 1
= 17565 17
imp 17566 92
all 17567
imp 17568 92
= 17565 5
imp 17570 92
all 17571
imp 17572 92
imp 126 17573
imp 17569 17574
all 17575
spec 143 1431 3452
spec 17576 1919 17577
spec 17564 130 17578
= 1347 285
imp 17580 92
all 17581
imp 17582 92
= 1506 602
imp 17584 92
all 17585
imp 17586 92
= 17530 14516
imp 17588 92
all 17589
imp 17590 92
imp 126 17591
imp 17587 17592
= 2235 609
imp 17594 92
all 17595
imp 17596 92
+ 16671 1
= 17598 15069
imp 17599 92
all 17600
imp 17601 92
imp 126 17602
imp 17597 17603
all 17604
= 7195 130
imp 17606 92
all 17607
imp 17608 92
+ 16842 1
= 17610 166
imp 17611 92
all 17612
imp 17613 92
imp 126 17614
imp 17609 17615
all 17616
all 17617
spec 175 145 3452
spec 17618 145 17619
spec 17605 1 17620
spec 17593 5 17621
spec 110 145 3452
mp 17583 17622 17623
imp 378 370
spec 224 5 3452
spec 17625 1 17626
mp 218 17627 3452
mp 222 17624 17628
mp 17553 17579 17629
= 1919 130
= 14508 1
imp 17632 17562
spec 128 1919 3452
spec 17633 130 17634
mp 17631 17635 3452
mp 17549 17630 17636
mp 17521 17545 17637
mp 17380 17517 17638
mp 17375 3452 17639
intro 17640
= 1557 145
imp 17642 92
all 17643
imp 17644 92
spec 17643 1 3452
= 15050 5911
+ 1 14516
= 17648 15851
= 14516 145
imp 17649 17650
+ 1 16671
= 17652 13
= 16671 5
imp 17653 17654
all 17655
spec 46 1286 3452
spec 17656 130 17657
spec 17651 145 17658
= 16165 1
+ 14508 1286
+ 13478 14516
= 17662 1
* 285 25
* 602 153
= 17665 1
= 17665 1557
refl 17664
law 17668
subst 17667 25 5 3452 17669
subst 17666 1887 5911 3452 17670
= 1 17665
* 602 131
+ 13478 1557
= 17673 17674
* 609 8
+ 15069 2280
= 17676 17677
all 17678
spec 77 285 3452
spec 17679 17 17680
spec 17675 1 17681
subst 17672 17664 17661 17682 17669
subst 17663 17664 5911 17671 17683
= 16165 17648
= 1 13478
refl 14508
law 17687
subst 17686 14508 145 3452 17688
refl 15050
law 17690
subst 17685 145 14508 17689 17691
subst 17660 17661 5911 17684 17692
mp 17647 17659 17693
mp 17372 17646 17694
intro 17695
mp 17645 3452 17696
intro 17697
gen 17698
mp 125 3452 17699
intro 17700
dne 17701
mp 17375 3452 17702
intro 17703
mp 218 17641 17704
intro 17705
dne 17706
mp 17375 3452 17707
intro 17708
gen 17709
mp 17371 3452 17710
intro 17711
dne 17712
mp 17341 3452 17713
intro 17714
gen 17715
mp 347 3452 17716
intro 17717
dne 17718
intro 17719
intro 17720
gen 17721
gen 17722
gen 17723
mp 1869 17368 17724
intro 17725
mp 1844 3452 3452
intro 17727
intro 17728
mp 1846 3452 17729
intro 17730
dne 17731
mp 374 3452 3452
intro 17733
intro 17734
mp 1843 17732 17735
intro 17736
dne 17737
mp 374 3452 17738
mp 1846 3452 16216
intro 17740
dne 17741
mp 506 3452 17742
imp 587 506
imp 458 17744
all 17745
imp 17746 92
imp 9688 17747
imp 17748 92
imp 17749 92
imp 14312 17750
mp 17749 3452 3452
intro 17752
intro 17753
mp 17751 3452 17754
intro 17755
dne 17756
mp 17746 3452 3452
intro 17758
intro 17759
mp 17748 17757 17760
intro 17761
dne 17762
spec 17745 1 17763
mp 587 17764 3452
mp 506 17765 3452
intro 17766
intro 17767
gen 17768
mp 1850 17743 17769
intro 17770
mp 1853 17739 17771
intro 17772
intro 17773
gen 17774
gen 17775
gen 17776
mp 1860 17726 17777
intro 17778
imp 1815 92
all 17780
imp 17781 92
imp 15274 92
all 17783
imp 17784 92
spec 17783 1 3452
imp 1986 15274
imp 2027 15304
all 17788
imp 15398 15330
all 17790
all 17791
spec 1819 130 3452
spec 17792 17 17793
spec 17789 5 17794
spec 17787 1 17795
mp 1792 17796 3452
mp 1815 17786 17797
intro 17798
mp 17785 3452 17799
intro 17800
gen 17801
mp 1794 3452 17802
intro 17803
dne 17804
mp 17782 3452 17805
intro 17806
gen 17807
mp 1797 15955 17808
intro 17809
dne 17810
mp 1836 3452 17811
intro 17812
= 5 5
imp 209 17814
+ 62 17
= 17816 17
imp 17817 92
all 17818
imp 17819 92
imp 17820 92
imp 204 17821
imp 17822 92
imp 335 17823
imp 17824 92
imp 17815 17825
imp 17826 92
spec 1834 5 3452
intro 9803
mp 17815 3452 17829
mp 17824 17830 16016
intro 17831
mp 17827 17828 17832
intro 17833
mp 1836 3452 17834
intro 17835
mp 210 17813 17836
intro 17837
dne 17838
gen 17839
gen 17840
mp 1838 17779 17841
intro 17842
mp 1803 3452 16051
mp 513 3452 16044
spec 1806 5 3452
mp 1791 3452 15413
intro 17847
dne 17848
mp 1789 17846 17849
intro 17850
mp 1808 17845 17851
intro 17852
intro 17853
mp 1812 17844 17854
intro 17855
intro 17856
gen 17857
gen 17858
gen 17859
gen 17860
mp 1820 17843 17861
intro 17862
spec 428 1 3452
mp 335 17864 3452
imp 15183 92
all 17866
imp 17867 92
imp 15196 92
all 17869
imp 17870 92
subst 1690 5 211 3452 9803
= 7 186
imp 17873 92
all 17874
imp 17875 92
+ 15759 5
= 17877 145
imp 17878 92
all 17879
imp 17880 92
imp 17881 92
imp 17876 17882
imp 17883 92
imp 17884 92
all 17885
spec 406 1 3452
spec 405 17 17887
+ 15770 1
= 17889 285
imp 17890 92
imp 14833 17891
imp 17892 92
imp 17893 92
all 17894
imp 17895 92
imp 17896 92
all 17897
imp 17898 92
+ 658 1
= 17900 602
imp 17901 92
imp 4974 17902
imp 17903 92
imp 17904 92
all 17905
imp 17906 92
imp 17907 92
all 17908
imp 17909 92
spec 17908 1 3452
imp 676 17879
imp 17912 92
spec 17894 5 3452
mp 676 3452 3452
mp 17878 17915 3452
intro 17916
mp 17913 17914 17917
intro 17918
mp 17896 17911 17919
intro 17920
mp 17910 3452 17921
intro 17922
gen 17923
mp 17880 3452 17924
intro 17925
dne 17926
intro 17927
mp 17881 3452 3452
intro 17929
intro 17930
mp 17883 3452 17931
intro 17932
dne 17933
mp 17881 17928 17934
intro 17935
mp 17876 3452 3452
intro 17937
intro 17938
mp 17883 3452 17939
intro 17940
dne 17941
mp 17876 17936 17942
intro 17943
mp 17884 17944 3452
mp 17899 3452 17945
intro 17946
gen 17947
mp 17886 17888 17948
intro 17949
dne 17950
subst 17871 211 5 17872 17951
mp 17868 3452 17952
intro 17953
gen 17954
mp 214 17865 17955
intro 17956
dne 17957
intro 17958
gen 17959
gen 17960
mp 1801 17863 17961
intro 17962
mp 105 3452 14615
spec 95 1 3452
mp 95 3452 17965
intro 3452
intro 17967
gen 17968
mp 1780 17966 17969
intro 17970
mp 1783 17964 17971
intro 17972
gen 17973
mp 1787 17963 17974
intro 17975
spec 232 1 3452
spec 231 0 17977
mp 1775 17978 3452
mp 115 17979 5667
intro 17980
gen 17981
mp 1777 17976 17982
intro 17983
imp 2312 2274
imp 17985 92
imp 17986 92
all 17987
imp 17988 92
imp 17989 2288
imp 17990 92
imp 17991 92
imp 2438 17992
imp 17993 92
imp 17994 92
imp 2297 17995
imp 17996 92
imp 9273 2440
imp 17998 92
imp 17999 92
all 18000
imp 18001 92
imp 18002 2448
imp 18003 92
imp 18004 92
imp 9259 18005
imp 18006 92
imp 18007 92
imp 9258 18008
imp 18009 92
= 17 145
imp 18010 18011
imp 17997 18012
imp 7232 13877
imp 18014 92
imp 18015 92
all 18016
imp 18017 92
= 7246 130
imp 18019 92
all 18020
imp 18021 92
imp 18022 92
imp 5463 18023
imp 7244 18024
imp 18025 92
imp 18018 18026
imp 18027 92
imp 18028 92
imp 11995 18029
imp 18030 92
imp 18031 92
imp 7200 18032
imp 18033 92
imp 9368 1613
imp 18034 18035
all 18036
imp 9443 15498
imp 12561 18038
all 18039
all 18040
spec 9493 5 9598
spec 18041 1 18042
spec 18037 130 18043
spec 18013 17 18044
mp 1612 18045 3452
mp 1573 18046 3452
mp 15237 3452 18047
intro 18048
gen 18049
mp 1764 3452 18050
intro 18051
dne 18052
intro 18053
gen 18054
intro 18055
gen 18056
gen 18057
gen 18058
gen 18059
mp 1772 17984 18060
intro 18061
imp 1654 1471
imp 1236 1471
imp 269 863
all 18065
all 18066
imp 18067 971
imp 18068 92
imp 18069 92
imp 265 18070
imp 18071 92
imp 18072 92
all 18073
imp 18074 92
imp 18075 92
all 18076
imp 18077 92
imp 18078 1421
imp 18079 92
imp 18080 92
all 18081
imp 18082 92
imp 1237 1622
imp 1688 18084
imp 18085 92
imp 18083 18086
imp 18087 92
imp 18088 92
imp 18064 18089
imp 18090 92
imp 18091 92
imp 18063 18092
imp 18093 92
imp 18094 92
all 18095
imp 18096 92
imp 2764 18097
imp 2780 1471
imp 18099 92
imp 18098 18100
imp 18101 92
spec 1758 0 3452
mp 2764 3452 3452
intro 18104
dne 18105
intro 18106
mp 18098 3452 18107
mp 18099 18108 16010
intro 18109
mp 18102 18103 18110
intro 18111
mp 1760 3452 18112
intro 18113
imp 1754 92
all 18115
spec 1731 1 3452
spec 1730 5 18117
imp 2905 92
all 18119
imp 18120 92
spec 18119 1 3452
mp 1755 3452 17967
mp 1696 3452 3452
intro 18124
dne 18125
intro 18126
mp 1699 18123 18127
intro 18128
mp 1757 18122 18129
intro 18130
mp 18121 3452 18131
intro 18132
gen 18133
mp 18116 18118 18134
intro 18135
dne 18136
mp 1760 3452 18137
intro 18138
mp 2780 18114 18139
intro 18140
dne 18141
gen 18142
gen 18143
mp 1762 18062 18144
intro 18145
imp 2688 92
all 18147
imp 18148 92
spec 1731 5 3452
spec 18149 1 18150
imp 2841 92
all 18152
imp 18153 92
imp 1765 92
all 18155
imp 18156 92
spec 18155 5 3452
spec 2823 1 3452
mp 1447 18159 3452
intro 18160
mp 2825 18158 18161
intro 18162
mp 18157 3452 18163
intro 18164
gen 18165
mp 1624 3452 18166
intro 18167
dne 18168
mp 18154 3452 18169
intro 18170
gen 18171
mp 1729 18151 18172
intro 18173
dne 18174
gen 18175
gen 18176
mp 1732 18146 18177
intro 18178
imp 469 18149
all 18180
all 18181
= 7 6
imp 18183 92
all 18184
imp 18185 92
imp 17876 18149
imp 2623 92
all 18188
imp 18189 92
imp 469 18190
all 18191
spec 18192 211 3452
spec 18187 1 18193
spec 110 211 3452
mp 18186 18194 18195
gen 18196
intro 18197
all 18187
imp 18181 18199
all 18200
imp 5021 1730
all 18202
ind 18181
spec 199 1 3452
imp 115 204
imp 269 18206
spec 6596 0 6597
spec 18207 1 18208
mp 5021 18209 3452
mp 115 18210 5667
mp 198 18205 18211
intro 18212
dne 18213
intro 18214
gen 18215
mp 18203 18204 18216
imp 1469 92
imp 1417 1471
imp 1418 1471
imp 10271 971
imp 18221 92
imp 18222 92
imp 265 18223
imp 18224 92
imp 18225 92
all 18226
imp 18227 92
imp 18228 92
all 18229
imp 18230 92
imp 18231 7719
imp 18232 92
imp 18233 92
all 18234
imp 18235 92
imp 2415 1436
imp 1430 18237
imp 18238 92
imp 18236 18239
imp 18240 92
imp 18241 92
imp 18220 18242
imp 18243 92
imp 18244 92
imp 18219 18245
imp 18246 92
imp 18247 92
all 18248
imp 18249 92
spec 18147 0 3452
imp 1469 1471
imp 269 1030
all 18253
all 18254
imp 18255 971
imp 18256 92
imp 18257 92
imp 265 18258
imp 18259 92
imp 18260 92
all 18261
imp 18262 92
imp 18263 92
all 18264
imp 18265 92
= 67 5
imp 18267 92
imp 18266 18268
imp 18269 92
imp 18270 92
all 18271
imp 18272 92
imp 210 1485
imp 1483 18274
imp 18275 92
imp 18273 18276
imp 18277 92
imp 18278 92
imp 15996 18279
imp 18280 92
imp 18281 92
imp 18252 18282
imp 18283 92
spec 18248 1 3452
mp 18252 3452 16010
imp 18067 309
imp 18287 92
imp 18288 92
imp 265 18289
imp 18290 92
imp 18291 92
all 18292
imp 18293 92
imp 18294 92
all 18295
imp 18296 92
imp 59 92
imp 18297 18298
imp 18299 92
spec 18271 54 3452
spec 320 17 3452
mp 18297 3452 18302
mp 59 18303 9952
intro 18304
mp 18300 18301 18305
intro 18306
mp 18273 3452 18307
mp 18275 18308 17968
intro 18309
mp 18278 16011 18310
intro 18311
mp 18281 18286 18312
intro 18313
mp 18284 18285 18314
intro 18315
mp 18250 18251 18316
intro 18317
mp 18149 3452 18318
intro 18319
imp 10008 92
all 18321
imp 18322 92
imp 8807 92
all 18324
imp 18325 92
imp 513 18326
spec 18327 1 3452
+ 252 1
= 18329 17
imp 18330 92
all 18331
imp 18332 92
= 7 252
imp 18334 92
all 18335
imp 18336 92
= 187 5001
imp 18338 92
all 18339
imp 18340 92
+ 5001 1
= 18342 5
imp 18343 92
all 18344
imp 18345 92
imp 18346 204
imp 18341 18347
s 58
spec 6596 18349 6597
spec 18348 5 18350
= 211 18349
= 6 1
imp 18353 204
spec 128 211 3452
spec 18354 18349 18355
= 1 252
= 252 1
+ 1 54
spec 15 1 3452
spec 14 54 18360
+ 5 54
= 1 18362
= 18362 1
s 5915
s 16438
= 18366 211
refl 18365
law 18368
subst 18367 5915 1 5917 18369
addS 1 0
law 18371
subst 18364 18365 211 18370 18372
refl 18359
law 18374
subst 18363 18359 211 18373 18375
= 252 211
refl 18349
law 18378
subst 18377 58 1 9952 18379
subst 18358 211 18359 18376 18380
subst 18358 18359 322 18361 18381
subst 18357 18349 322 18382 18379
subst 18353 18359 322 18361 18376
subst 18353 322 18349 18383 18384
mp 18352 18356 18385
mp 18337 18351 18386
= 2023 17
imp 18388 92
all 18389
imp 18390 92
= 18329 1919
imp 18392 92
all 18393
imp 18394 92
= 18342 14508
imp 18396 92
all 18397
imp 18398 92
= 15281 5
imp 18400 92
all 18401
imp 18402 92
imp 18403 18346
imp 18399 18404
+ 5074 1
= 18406 17
imp 18407 92
all 18408
imp 18409 92
= 18406 5
imp 18411 92
all 18412
imp 18413 92
imp 126 18414
imp 18410 18415
all 18416
spec 143 18349 3452
spec 18417 344 18418
spec 18405 5 18419
= 18342 1887
imp 18421 92
all 18422
imp 18423 92
imp 126 18424
imp 331 18425
imp 1251 18426
= 18342 14516
imp 18428 92
all 18429
imp 18430 92
imp 126 18431
imp 331 18432
imp 1555 18433
all 18434
= 18342 166
imp 18436 92
all 18437
imp 18438 92
imp 126 18439
imp 331 18440
imp 1483 18441
all 18442
all 18443
spec 1726 54 3452
spec 18444 130 18445
spec 18435 1 18446
spec 18427 1 18447
imp 1417 92
imp 17482 92
imp 18450 2022
spec 649 130 3452
spec 18451 54 18452
mp 18449 18453 3452
mp 1430 18448 18454
= 1431 0
mul0 130
law 18457
subst 18456 0 1 8231 18458
subst 2028 344 0 18459 14568
mp 1418 3452 18460
intro 18461
mp 209 18462 5669
intro 18463
mp 5196 5668 18464
mp 335 18455 18465
spec 110 1 3452
mp 110 18466 18467
mp 18395 18420 18468
imp 17295 18403
spec 128 344 3452
spec 18470 5 18471
mp 931 18472 3452
mp 18391 18469 18473
mp 18333 18387 18474
mp 469 18328 18475
imp 2490 92
all 18477
imp 18478 92
imp 10069 92
all 18480
imp 18481 92
imp 12086 92
all 18483
imp 18484 92
= 389 0
imp 7199 18486
imp 2233 18486
imp 5485 7218
all 18489
all 18490
* 8025 5
s 18492
= 755 18493
imp 18494 92
all 18495
imp 18496 92
* 1 18493
+ 18498 130
= 17 18499
imp 18500 92
all 18501
imp 18502 92
imp 18503 92
imp 18497 18504
imp 18505 92
imp 18506 92
imp 18491 18507
imp 18508 92
imp 18509 92
imp 265 18510
imp 18511 92
imp 18512 92
all 18513
imp 18514 92
imp 18515 92
all 18516
imp 18517 92
imp 18518 2440
imp 18519 92
imp 18520 92
all 18521
imp 18522 92
imp 18523 10058
imp 18524 92
imp 18525 92
imp 18488 18526
imp 18527 92
imp 18528 92
imp 18487 18529
imp 18530 92
imp 18531 92
all 18532
imp 18533 92
spec 18483 186 3452
= 186 0
imp 2239 18536
imp 1512 18536
imp 5396 2258
all 18539
all 18540
imp 18541 10429
imp 18542 92
imp 18543 92
imp 265 18544
imp 18545 92
imp 18546 92
all 18547
imp 18548 92
imp 18549 92
all 18550
imp 18551 92
imp 18552 9236
imp 18553 92
imp 18554 92
all 18555
imp 18556 92
imp 1556 2285
imp 2221 18558
imp 18559 92
imp 18557 18560
imp 18561 92
imp 18562 92
imp 18538 18563
imp 18564 92
imp 18565 92
imp 18537 18566
imp 18567 92
spec 18532 5 3452
mp 2239 3452 3452
intro 18570
dne 18571
intro 18572
mp 18537 3452 18573
mp 1512 3452 3452
intro 18575
dne 18576
intro 18577
mp 18538 3452 18578
imp 5349 1530
all 18580
all 18581
s 10723
+ 18583 1
= 18584 10236
imp 18585 92
all 18586
imp 18587 92
+ 10241 10723
= 17 18589
imp 18590 92
all 18591
imp 18592 92
imp 18593 92
imp 18588 18594
imp 18595 92
imp 18596 92
imp 18582 18597
imp 18598 92
imp 18599 92
imp 265 18600
imp 18601 92
imp 18602 92
all 18603
imp 18604 92
imp 18605 92
all 18606
imp 18607 92
* 10404 5
= 18609 145
imp 18610 92
imp 18608 18611
imp 18612 92
spec 18555 10404 3452
* 130 1252
s 18615
+ 18616 1
= 18617 10415
imp 18618 92
all 18619
imp 18620 92
+ 10420 18615
= 17 18622
imp 18623 92
all 18624
imp 18625 92
imp 18626 92
imp 18621 18627
imp 18628 92
imp 18629 92
imp 18541 18630
imp 18631 92
imp 18632 92
imp 265 18633
imp 18634 92
imp 18635 92
all 18636
imp 18637 92
imp 18638 92
all 18639
imp 18640 92
imp 2312 18641
imp 883 7218
all 18643
all 18644
* 130 1514
s 18646
+ 18647 1
= 18648 892
imp 18649 92
all 18650
imp 18651 92
+ 897 18646
= 17 18653
imp 18654 92
all 18655
imp 18656 92
imp 18657 92
imp 18652 18658
imp 18659 92
imp 18660 92
imp 18645 18661
imp 18662 92
imp 18663 92
imp 265 18664
imp 18665 92
imp 18666 92
all 18667
imp 18668 92
imp 18669 92
all 18670
imp 18671 92
imp 7815 18672
all 18673
spec 920 602 3452
spec 18674 17 18675
spec 18642 1 18676
mp 1589 18677 3452
mp 18608 3452 18678
* 848 17
= 18680 1
* 602 67
* 609 3084
= 18683 1
= 18683 2280
refl 18682
law 18686
subst 18685 67 130 3452 18687
subst 18684 13478 145 3452 18688
* 1 940
= 1 18683
* 1 14516
* 5 16671
= 18693 62
refl 18692
law 18695
subst 18694 14516 940 16674 18696
spec 16542 5 16543
* 1557 5
* 15069 17
= 18700 1382
refl 18699
law 18702
subst 18701 1557 10404 16548 18703
= 1 18700
spec 16555 5 16561
subst 18705 18699 18682 18706 18703
subst 18684 18699 18609 18704 18707
subst 18684 18609 18692 18698 18708
subst 18684 18692 18690 18697 18709
subst 18691 18682 18690 18710 18687
subst 18681 18692 18690 18697 18698
subst 18681 18690 18682 18711 18712
subst 18681 18682 145 18689 18713
mp 18610 18679 18714
intro 18715
mp 18613 18614 18716
intro 18717
mp 18557 3452 18718
mp 2221 3452 3452
= 2280 0
subst 5789 130 0 3452 6813
mul0 602
law 18723
subst 18721 0 130 18722 18724
= 1 7742
refl 13478
law 18727
subst 18726 13478 145 3452 18728
subst 5910 13478 0 18725 18729
mp 1512 3452 18730
intro 18731
mp 1390 18720 18732
intro 18733
intro 18734
mp 18559 18719 18735
intro 18736
mp 18562 18579 18737
intro 18738
mp 18565 18574 18739
intro 18740
mp 18568 18569 18741
intro 18742
mp 18534 18535 18743
intro 18744
intro 18745
mp 1283 3452 3452
intro 18747
intro 18748
mp 2605 3452 18749
intro 18750
dne 18751
mp 1283 18746 18752
intro 18753
mp 1589 3452 3452
intro 18755
intro 18756
mp 2605 3452 18757
intro 18758
dne 18759
mp 1589 18754 18760
intro 18761
mp 2606 18762 3452
mp 18485 3452 18763
intro 18764
gen 18765
mp 2608 3452 18766
intro 18767
dne 18768
intro 18769
mp 2611 3452 3452
intro 18771
intro 18772
mp 2613 3452 18773
intro 18774
dne 18775
mp 2611 18770 18776
intro 18777
mp 2609 3452 3452
intro 18779
intro 18780
mp 2613 3452 18781
intro 18782
dne 18783
mp 2609 18778 18784
intro 18785
mp 2614 3452 3452
intro 18787
intro 18788
mp 2616 3452 18789
intro 18790
dne 18791
mp 2614 18786 18792
intro 18793
mp 1420 3452 3452
intro 18795
intro 18796
mp 2616 3452 18797
intro 18798
dne 18799
mp 1420 18794 18800
intro 18801
mp 2617 3452 3452
intro 18803
intro 18804
mp 2619 3452 18805
intro 18806
dne 18807
mp 2617 18802 18808
intro 18809
mp 1574 3452 3452
intro 18811
intro 18812
mp 2619 3452 18813
intro 18814
dne 18815
mp 1574 18810 18816
intro 18817
mp 2620 18818 3452
mp 18482 3452 18819
intro 18820
gen 18821
mp 2622 3452 18822
intro 18823
dne 18824
mp 18479 3452 18825
intro 18826
gen 18827
mp 18189 18476 18828
intro 18829
dne 18830
mp 18323 3452 18831
intro 18832
gen 18833
mp 933 3452 18834
intro 18835
dne 18836
mp 18149 3452 18837
intro 18838
mp 1485 18320 18839
intro 18840
dne 18841
mp 18149 3452 18842
intro 18843
mp 209 3452 3452
intro 18845
dne 18846
intro 18847
intro 18848
mp 18275 18308 18849
intro 18850
mp 18278 16011 18851
intro 18852
mp 18281 18286 18853
intro 18854
mp 18284 18285 18855
intro 18856
mp 18250 18251 18857
intro 18858
mp 18149 3452 18859
intro 18860
mp 210 18844 18861
intro 18862
dne 18863
mp 18149 3452 18864
intro 18865
intro 10180
mp 18275 18308 18867
intro 18868
mp 18278 16011 18869
intro 18870
mp 18281 18286 18871
intro 18872
mp 18284 18285 18873
intro 18874
mp 18250 18251 18875
intro 18876
mp 18149 3452 18877
intro 18878
mp 18218 18866 18879
intro 18880
dne 18881
intro 18882
imp 1981 18326
spec 18884 1 3452
imp 139 204
imp 830 18886
spec 6596 5 6597
spec 18887 17 18888
mp 469 18889 3452
spec 6280 17 6281
mp 676 18891 3452
mp 465 18890 18892
mp 513 18885 18893
intro 18894
gen 18895
mp 18192 18883 18896
intro 18897
gen 18898
intro 18899
gen 18900
mp 18201 18217 18901
mp 18182 18198 18902
gen 18903
mp 1732 18179 18904
intro 18905
* 651 17
+ 18907 1
= 18908 166
imp 18909 92
all 18910
imp 18911 92
= 1716 18907
imp 18913 92
all 18914
imp 18915 92
* 653 130
= 1143 18917
imp 18918 92
all 18919
imp 18920 92
+ 18917 1
= 18922 5
imp 18923 92
all 18924
imp 18925 92
= 1143 5
imp 18927 92
all 18928
imp 18929 92
imp 18926 18930
imp 18921 18931
s 11056
+ 18933 1
= 18934 17
imp 18935 92
all 18936
imp 18937 92
= 18934 5
imp 18939 92
all 18940
imp 18941 92
imp 126 18942
imp 18938 18943
all 18944
s 166
spec 143 18946 3452
spec 18945 15770 18947
spec 18932 73 18948
+ 164 54
+ 18950 1
= 18951 18907
imp 18952 92
all 18953
imp 18954 92
= 1716 18950
imp 18956 92
all 18957
imp 18958 92
+ 1141 54
= 1143 18960
imp 18961 92
all 18962
imp 18963 92
+ 18960 1
= 18965 5
imp 18966 92
all 18967
imp 18968 92
imp 18969 18930
imp 18964 18970
+ 166 54
spec 18945 18972 18947
spec 18971 15770 18973
= 18946 18972
= 1715 1
imp 18976 18930
spec 128 18946 3452
spec 18977 18972 18978
+ 54 13634
= 1 18950
= 18950 1
+ 13634 54
+ 2136 1
+ 1 2136
= 18984 18985
spec 15 13634 3452
spec 18986 54 18987
= 18950 18359
spec 13694 5 13695
refl 18972
law 18991
subst 18989 166 13634 18990 18992
subst 18982 18983 18980 18988 18993
subst 18981 18972 18980 18994 18992
s 13634
+ 2136 54
= 1 18997
= 18997 1
+ 13634 0
s 19000
+ 2136 0
s 19002
= 19003 211
add0 13634
law 19005
refl 19001
law 19007
subst 19004 19000 13634 19006 19008
addS 13634 0
law 19010
subst 18999 19001 18996 19009 19011
refl 18983
law 19013
subst 18998 18983 18996 19012 19014
= 1715 211
refl 18946
law 19017
subst 19016 166 13634 18990 19018
subst 18976 18996 18983 19015 19019
subst 18976 18983 18980 18988 19020
subst 18976 18980 18972 18995 19021
mp 18975 18979 19022
mp 18959 18974 19023
+ 164 17
+ 19025 1
= 19026 18907
imp 19027 92
all 19028
imp 19029 92
= 18951 19025
imp 19031 92
all 19032
imp 19033 92
+ 1141 130
= 18965 19035
imp 19036 92
all 19037
imp 19038 92
+ 19035 1
= 19040 5
imp 19041 92
all 19042
imp 19043 92
imp 19044 18969
imp 19039 19045
+ 11056 54
+ 19047 1
= 19048 17
imp 19049 92
all 19050
imp 19051 92
= 19048 5
imp 19053 92
all 19054
imp 19055 92
imp 126 19056
imp 19052 19057
all 19058
+ 166 5
spec 143 18972 3452
spec 19059 19060 19061
spec 19046 15770 19062
= 165 164
imp 19064 92
all 19065
imp 19066 92
+ 1141 1
= 19068 1141
imp 19069 92
all 19070
imp 19071 92
+ 1141 5
= 18965 19073
imp 19074 92
all 19075
imp 19076 92
imp 335 19077
imp 19072 19078
+ 11056 1
= 19080 11056
imp 19081 92
all 19082
imp 19083 92
+ 11056 17
+ 19085 1
+ 11056 5
= 19086 19087
imp 19088 92
all 19089
imp 19090 92
imp 126 19091
imp 19084 19092
all 19093
+ 11089 1
= 19095 130
imp 19096 92
all 19097
imp 19098 92
+ 11089 17
+ 19100 1
= 19101 153
imp 19102 92
all 19103
imp 19104 92
imp 126 19105
imp 19099 19106
all 19107
all 19108
spec 162 166 3452
spec 19109 166 19110
spec 19094 54 19111
spec 19079 5 19112
spec 110 166 3452
mp 19067 19113 19114
mp 331 19115 3452
mp 19034 19063 19116
= 19060 15770
= 19025 1
imp 19119 19044
spec 128 19060 3452
spec 19120 15770 19121
+ 5 13634
= 1 18907
= 18907 1
+ 54 130
* 19126 5
* 10492 17
= 19128 1
+ 251 166
+ 5000 164
= 19131 1
+ 5 166
+ 17 164
= 19134 25
refl 19133
law 19136
subst 19135 166 13634 18990 19137
+ 1 164
= 19131 19139
spec 59 5 3452
refl 19130
law 19142
subst 19140 251 5 19141 19143
subst 19132 19133 19123 19138 19144
* 10492 1
+ 58 1431
= 19146 19147
spec 10520 130 10521
spec 19148 5 19149
subst 19129 19130 19123 19145 19150
= 18907 1382
= 651 1
spec 16522 54 16523
= 1 10528
= 10528 1
= 10536 211
refl 11602
law 19158
subst 19157 11601 130 15228 19159
addS 130 0
law 19161
subst 19156 11602 389 19160 19162
refl 11596
law 19164
subst 19155 11596 389 19163 19165
subst 19153 11596 19126 19154 19166
refl 15770
law 19168
subst 19152 389 19126 19167 19169
subst 19125 19127 19123 19151 19170
subst 19124 15770 19123 19171 19169
+ 13634 5
spec 18986 5 18987
= 19025 42
refl 19060
law 19176
subst 19175 166 13634 18990 19177
subst 19119 19173 19123 19174 19178
subst 19119 19123 15770 19172 19179
mp 19118 19122 19180
mp 19030 19117 19181
mp 18955 19024 19182
mp 18916 18949 19183
= 3464 145
imp 19185 92
all 19186
imp 19187 92
= 18922 1919
imp 19189 92
all 19190
imp 19191 92
imp 139 19192
imp 19188 19193
= 5832 285
imp 19195 92
all 19196
imp 19197 92
* 879 17
+ 19199 1
= 19200 1887
imp 19201 92
all 19202
imp 19203 92
imp 126 19204
imp 19198 19205
all 19206
= 5974 130
imp 19208 92
all 19209
imp 19210 92
* 1299 17
+ 19212 1
= 19213 166
imp 19214 92
all 19215
imp 19216 92
imp 126 19217
imp 19211 19218
all 19219
all 19220
spec 175 389 3452
spec 19221 17 19222
spec 19207 5 19223
spec 19194 1 19224
mp 1714 19225 3452
mp 126 19226 3452
mp 18912 19184 19227
intro 19228
intro 19229
intro 19230
gen 19231
gen 19232
gen 19233
gen 19234
mp 1727 18906 19235
intro 19236
imp 1010 335
all 19238
imp 1707 19239
all 19240
imp 982 335
all 19242
ind 1707
imp 18078 983
spec 985 5 3452
spec 19245 1 19246
mp 982 19247 3452
subst 2758 1 54 19248 5185
spec 110 54 3452
subst 335 54 1 19249 19250
intro 19251
gen 19252
mp 19243 19244 19253
imp 5349 1030
all 19255
all 19256
imp 19257 11772
imp 19258 92
imp 19259 92
imp 265 19260
imp 19261 92
imp 19262 92
all 19263
imp 19264 92
imp 19265 92
all 19266
imp 19267 92
= 5 9329
imp 19269 92
imp 2859 19270
imp 19271 92
imp 19272 92
all 19273
imp 19274 92
imp 19268 19275
imp 883 1118
all 19277
all 19278
imp 19279 999
imp 19280 92
imp 19281 92
imp 265 19282
imp 19283 92
imp 19284 92
all 19285
imp 19286 92
imp 19287 92
all 19288
imp 19289 92
= 5 15918
imp 19291 92
imp 1282 19292
imp 19293 92
imp 19294 92
all 19295
imp 19296 92
imp 19290 19297
all 19298
spec 1071 17 3452
spec 19299 5 19300
spec 19276 1 19301
mp 1010 19302 3452
mp 1062 3452 3452
intro 19304
intro 19305
mp 1064 3452 19306
intro 19307
dne 19308
subst 1690 5 1061 19309 9803
spec 342 1 3452
spec 341 130 19311
imp 2859 335
spec 19313 1 3452
mp 1060 3452 3452
intro 19315
intro 19316
mp 1064 3452 19317
intro 19318
dne 19319
mp 1060 19314 19320
mp 335 19312 19321
mp 450 19322 3452
subst 335 1061 5 19310 19323
mp 331 3452 19324
intro 19325
gen 19326
mp 1067 19303 19327
intro 19328
dne 19329
intro 19330
gen 19331
intro 19332
gen 19333
mp 19241 19254 19334
intro 19335
gen 19336
mp 1710 19237 19337
intro 19338
mp 1701 3452 9716
intro 19340
dne 19341
mp 1698 19342 3452
mp 209 3452 19343
intro 19344
imp 5271 209
spec 1683 5 3452
spec 19346 1 19347
mp 1697 3452 3452
intro 19349
intro 19350
mp 1701 3452 19351
intro 19352
dne 19353
mp 1696 19354 3452
mp 1681 19348 19355
mp 209 3452 19356
intro 19357
mp 1698 19345 19358
intro 19359
dne 19360
intro 19361
gen 19362
gen 19363
mp 1705 19339 19364
intro 19365
= 8 54
imp 19367 92
all 19368
imp 19369 92
imp 19370 92
imp 1648 92
spec 1629 1 3452
spec 1628 54 19373
spec 128 1 3452
spec 127 54 19375
spec 1649 1 3452
mp 1648 19377 3452
mp 983 19376 19378
mp 19370 3452 19379
intro 19380
mp 19372 19374 19381
mp 1683 3452 19382
intro 19383
spec 1656 1 3452
spec 1655 54 19385
mp 19370 19386 3452
mp 1683 3452 19387
intro 19388
mp 19371 19384 19389
intro 19390
dne 19391
gen 19392
mp 1684 19366 19393
intro 19394
imp 2822 1352
imp 1612 1574
all 19397
imp 8804 2460
all 19399
all 19400
spec 1504 130 3452
spec 19401 17 19402
spec 19398 5 19403
spec 19396 1 19404
mp 1447 19405 3452
mp 1417 19406 3452
mp 1418 3452 19407
intro 19408
gen 19409
mp 1624 3452 19410
intro 19411
dne 19412
intro 19413
gen 19414
intro 19415
gen 19416
gen 19417
mp 1657 19395 19418
intro 19419
spec 1643 1 3452
spec 1642 54 19421
mp 1648 19422 3452
mp 100 19423 14332
intro 19424
gen 19425
mp 1650 19420 19426
intro 19427
imp 370 2028
imp 139 19429
spec 232 5 3452
spec 19430 1 19431
imp 210 139
imp 934 19433
spec 1633 5 3452
spec 19434 1 19435
mp 930 19436 3452
mp 210 19437 3452
mp 126 19432 19438
spec 1633 1 3452
spec 1632 5 19440
mp 374 19441 3452
mp 2415 19442 3452
mp 222 19439 19443
mp 122 3452 19444
intro 19445
subst 122 0 5 11437 3452
intro 19447
= 51 17
imp 19449 92
all 19450
imp 19451 92
spec 1639 5 3452
subst 506 1 0 3452 3452
mp 19452 19453 19454
mp 1418 19448 19455
subst 2758 1 5 19456 5185
mp 122 3452 19457
intro 19458
mp 210 19446 19459
intro 19460
dne 19461
mp 122 3452 19462
intro 19463
subst 2028 0 1 8231 3452
intro 19465
spec 1639 1 3452
subst 374 5 0 3452 3452
mp 1638 19467 19468
mp 209 19466 19469
mp 122 3452 19470
intro 19471
mp 2415 19464 19472
intro 19473
dne 19474
intro 19475
intro 19476
gen 19477
gen 19478
mp 1644 19428 19479
intro 19480
spec 52 1 3452
= 1 15430
refl 51
law 19484
subst 19483 51 5 3452 19485
subst 2028 51 0 19482 19486
mp 1418 3452 19487
intro 19488
gen 19489
mp 1637 3452 19490
intro 19491
dne 19492
intro 19493
gen 19494
mp 1640 19481 19495
intro 19496
= 15176 17
imp 19498 92
all 19499
imp 19500 92
= 131 166
imp 19502 92
all 19503
imp 19504 92
= 146 164
imp 19506 92
all 19507
imp 19508 92
= 165 5
imp 19510 92
all 19511
imp 19512 92
imp 19513 725
imp 19509 19514
imp 126 17482
imp 17414 19516
all 19517
spec 143 17 3452
spec 19518 73 19519
spec 19515 5 19520
= 146 1919
imp 19522 92
all 19523
imp 19524 92
imp 335 19525
spec 365 17 3452
spec 19526 1 19527
mp 335 19528 5672
mp 19505 19521 19529
imp 16423 19513
spec 128 73 3452
spec 19531 5 19532
mp 927 19533 3452
mp 19501 19530 19534
intro 19535
= 166 344
subst 19537 1 0 3452 14300
subst 16423 15216 0 15231 19538
subst 2028 73 0 19539 16436
mp 1418 3452 19540
intro 19541
mp 210 19536 19542
mp 135 3452 19543
intro 19544
gen 19545
mp 929 3452 19546
intro 19547
dne 19548
intro 19549
intro 19550
gen 19551
gen 19552
mp 1634 19497 19553
intro 19554
= 1061 130
imp 19556 92
imp 18231 19557
imp 19558 92
imp 19559 92
all 19560
imp 19561 92
imp 1945 92
imp 1237 19563
imp 1430 19564
imp 19565 92
imp 19562 19566
imp 19567 92
imp 19568 92
imp 18064 19569
imp 19570 92
imp 19571 92
imp 18219 19572
imp 19573 92
imp 1351 1471
imp 1353 1471
imp 10391 1735
imp 19577 92
imp 19578 92
all 19579
imp 19580 92
imp 19581 2814
imp 19582 92
imp 19583 92
imp 19576 19584
imp 19585 92
imp 19586 92
imp 19575 19587
imp 19588 92
imp 19589 1236
imp 1406 19590
imp 2474 2440
imp 19592 92
imp 19593 92
all 19594
imp 19595 92
imp 19596 2448
imp 19597 92
imp 19598 92
imp 3509 19599
imp 19600 92
imp 19601 92
imp 2460 19602
imp 19603 92
imp 19604 15498
imp 9296 19605
all 19606
all 19607
all 18037
all 19609
imp 7409 1546
imp 19611 92
imp 19612 92
all 19613
imp 19614 92
imp 1556 9416
imp 7421 19616
imp 19617 92
imp 19615 19618
imp 19619 92
imp 19620 92
imp 1513 19621
imp 19622 92
imp 19623 92
imp 7376 19624
imp 19625 92
imp 7523 1613
imp 19626 19627
all 19628
all 19629
all 19630
all 19631
spec 1620 130 3452
spec 19632 17 19633
spec 19610 5 19634
spec 19608 1 19635
spec 1616 0 19636
spec 19591 17 19637
mp 1447 19638 3452
mp 18219 3452 16010
mp 18064 3452 16010
imp 18255 309
imp 19642 92
imp 19643 92
imp 265 19644
imp 19645 92
imp 19646 92
all 19647
imp 19648 92
imp 19649 92
all 19650
imp 19651 92
= 5000 17
imp 19653 92
imp 19652 19654
imp 19655 92
spec 19560 54 3452
spec 320 130 3452
mp 19652 3452 19658
spec 59 17 3452
mp 19653 19659 19660
intro 19661
mp 19656 19657 19662
intro 19663
mp 19562 3452 19664
mp 19565 19665 17968
intro 19666
mp 19568 19641 19667
intro 19668
mp 19571 19640 19669
intro 19670
mp 19574 19639 19671
mp 1418 3452 19672
intro 19673
gen 19674
mp 1624 3452 19675
intro 19676
dne 19677
intro 19678
gen 19679
intro 19680
gen 19681
gen 19682
mp 1630 19555 19683
intro 19684
imp 1510 92
= 8 285
imp 19687 92
all 19688
imp 19689 92
imp 19690 5845
imp 17482 19691
spec 232 130 3452
spec 19692 5 19693
imp 1544 2121
all 19695
imp 19696 1332
imp 1332 19696
imp 19698 92
imp 19697 19699
imp 1589 1590
all 19701
imp 2312 2439
all 19703
imp 9273 2507
all 19705
imp 19706 15727
imp 15727 19706
imp 19708 92
imp 19707 19709
imp 19710 92
imp 2322 19711
imp 19704 19712
imp 2234 19713
imp 2221 19714
imp 7330 5456
all 19716
imp 9328 2225
all 19718
= 1506 17
imp 19720 92
all 19721
imp 19722 92
imp 19719 19723
imp 19723 19719
imp 19725 92
imp 19724 19726
imp 19727 92
imp 7251 19728
imp 19717 19729
imp 5463 19730
imp 7244 19731
all 19732
imp 7507 1283
all 19734
imp 9404 587
all 19736
= 2235 17
imp 19738 92
all 19739
imp 19740 92
imp 19737 19741
imp 19741 19737
imp 19743 92
imp 19742 19744
imp 19745 92
imp 7428 19746
imp 19735 19747
imp 1237 19748
imp 7421 19749
all 19750
all 19751
imp 7675 1283
all 19753
imp 7586 587
all 19755
imp 19756 1332
imp 1332 19756
imp 19758 92
imp 19757 19759
imp 19760 92
imp 7601 19761
imp 19754 19762
imp 1237 19763
imp 7595 19764
all 19765
all 19766
all 19767
spec 1345 285 3452
spec 19768 130 19769
spec 19752 145 19770
spec 19733 5 19771
spec 19715 1 19772
imp 8313 92
imp 19774 15515
spec 649 285 3452
spec 19775 54 19776
mp 19686 19777 3452
mp 1555 19773 19778
mp 1556 19779 3452
imp 2456 19704
imp 9368 19717
all 19782
imp 7507 1421
imp 19784 92
imp 19785 92
all 19786
imp 19787 92
imp 1237 7428
imp 7421 19789
imp 19790 92
imp 19788 19791
imp 19792 92
imp 19793 92
imp 1420 19794
imp 19795 92
imp 19796 92
imp 7493 19797
imp 19798 92
imp 19799 19735
all 19800
all 19801
spec 1452 285 3452
spec 19802 145 19803
spec 19783 5 19804
spec 19781 1 19805
mp 1612 19806 3452
mp 19702 19780 19807
imp 2456 2447
imp 9368 9359
all 19810
imp 19799 19790
all 19812
all 19813
spec 1457 285 3452
spec 19814 145 19815
spec 19811 5 19816
spec 19809 1 19817
mp 1612 19818 3452
mp 1555 19819 19778
mp 1556 19820 3452
mp 1601 19808 19821
mp 19697 3452 3452
intro 19823
intro 19824
mp 19700 19822 19825
intro 19826
dne 19827
imp 18010 19706
imp 7330 2225
all 19830
imp 9368 19831
all 19832
imp 7507 587
all 19834
imp 19799 19835
all 19836
all 19837
spec 1464 285 3452
spec 19838 145 19839
spec 19833 130 19840
spec 19829 17 19841
mp 1573 19842 3452
mp 19696 19828 19843
mp 1332 19694 19844
imp 1589 2121
all 19846
imp 19847 14734
imp 14734 19847
imp 19849 92
imp 19848 19850
imp 1544 1545
all 19852
imp 9273 2439
all 19854
imp 2312 2507
all 19856
imp 19857 15723
imp 15723 19857
imp 19859 92
imp 19858 19860
imp 19861 92
imp 2322 19862
imp 19855 19863
imp 2234 19864
imp 2221 19865
imp 7232 2225
all 19867
imp 19868 1332
imp 1332 19868
imp 19870 92
imp 19869 19871
imp 19872 92
imp 7251 19873
imp 19717 19874
imp 5463 19875
imp 7244 19876
all 19877
imp 10765 587
all 19879
imp 19880 17414
imp 17414 19880
imp 19882 92
imp 19881 19883
imp 19884 92
imp 7428 19885
imp 19735 19886
imp 1237 19887
imp 7421 19888
all 19889
all 19890
spec 19768 5 19769
spec 19891 145 19892
spec 19878 130 19893
spec 19866 17 19894
mp 1555 19895 19778
mp 1556 19896 3452
imp 18010 19855
spec 19783 130 19804
spec 19898 17 19899
mp 1573 19900 3452
mp 19853 19897 19901
imp 18010 2447
spec 19811 130 19816
spec 19903 17 19904
mp 1573 19905 3452
mp 1555 19906 19778
mp 1556 19907 3452
mp 1562 19902 19908
mp 19848 3452 3452
intro 19910
intro 19911
mp 19851 19909 19912
intro 19913
dne 19914
imp 2456 19857
spec 19833 5 19840
spec 19916 1 19917
mp 1612 19918 3452
mp 19847 19915 19919
mp 14734 19845 19920
mp 1613 3452 19921
intro 19922
imp 2312 1474
imp 19924 92
imp 19925 92
all 19926
imp 19927 92
imp 19928 11537
imp 19929 92
imp 19930 92
imp 11889 19931
imp 19932 92
imp 19933 92
imp 2297 19934
imp 19935 92
imp 19936 1236
imp 7330 1474
imp 19938 92
imp 19939 92
all 19940
imp 19941 92
imp 1484 7251
imp 7244 19943
imp 19944 92
imp 19942 19945
imp 19946 92
imp 19947 92
imp 1472 19948
imp 19949 92
imp 19950 92
imp 7316 19951
imp 19952 92
imp 19953 1418
all 19954
spec 1499 285 3452
spec 19955 5 19956
spec 19937 1 19957
imp 209 1236
= 1382 5
imp 19960 92
imp 2312 19961
imp 19962 92
imp 19963 92
all 19964
imp 19965 92
imp 210 2285
imp 2221 19967
imp 19968 92
imp 19966 19969
imp 19970 92
imp 19971 92
imp 19959 19972
imp 19973 92
imp 19974 92
imp 2297 19975
imp 19976 92
subst 19977 145 0 3452 3452
mp 11632 19958 19978
subst 1690 5 0 19979 9803
imp 1471 1353
imp 14610 92
imp 1544 19982
imp 19983 92
imp 19984 92
all 19985
imp 19986 92
imp 1484 1562
imp 1555 19988
imp 19989 92
imp 19987 19990
imp 19991 92
imp 19992 92
imp 19981 19993
imp 19994 92
imp 19995 92
imp 1511 19996
imp 19997 92
imp 9273 1474
imp 19999 92
imp 20000 92
all 20001
imp 20002 92
imp 20003 11537
imp 20004 92
imp 20005 92
imp 11507 20006
imp 20007 92
imp 20008 92
imp 9258 20009
imp 20010 92
imp 20011 1512
spec 19955 130 19956
spec 20012 17 20013
imp 209 1512
= 9329 5
imp 20016 92
imp 9273 20017
imp 20018 92
imp 20019 92
all 20020
imp 20021 92
= 2280 145
imp 20023 92
all 20024
imp 20025 92
imp 20026 92
imp 210 20027
imp 2221 20028
imp 20029 92
imp 20022 20030
imp 20031 92
imp 20032 92
imp 20015 20033
imp 20034 92
imp 20035 92
imp 9258 20036
imp 20037 92
subst 20038 145 0 3452 3452
mp 19998 20014 20039
subst 5845 0 5 19980 20040
mp 1613 3452 20041
intro 20042
mp 1556 19923 20043
intro 20044
dne 20045
mp 1613 3452 20046
intro 20047
imp 2456 2297
imp 9368 7316
all 20050
imp 19799 7493
all 20052
all 20053
spec 1504 285 3452
spec 20054 145 20055
spec 20051 5 20056
spec 20049 1 20057
mp 1612 20058 3452
mp 1510 20059 3452
subst 1690 5 0 20060 9803
imp 18010 9258
spec 20051 130 20056
spec 20062 17 20063
mp 1573 20064 3452
mp 1510 20065 3452
subst 5845 0 5 20061 20066
mp 1613 3452 20067
intro 20068
mp 19686 20048 20069
intro 20070
dne 20071
intro 20072
intro 20073
gen 20074
gen 20075
gen 20076
gen 20077
gen 20078
gen 20079
mp 1621 19685 20080
intro 20081
mp 1417 3452 3452
intro 20083
mp 1438 3452 3452
intro 20085
intro 20086
mp 1440 3452 20087
intro 20088
dne 20089
mp 1438 20084 20090
intro 20091
mp 1426 3452 3452
intro 20093
intro 20094
mp 1440 3452 20095
intro 20096
dne 20097
mp 1426 20092 20098
intro 20099
mp 1441 3452 3452
intro 20101
intro 20102
mp 1443 3452 20103
intro 20104
dne 20105
mp 1441 20100 20106
intro 20107
mp 1443 3452 18797
intro 20109
dne 20110
mp 1420 20108 20111
intro 20112
mp 1444 3452 3452
intro 20114
intro 20115
mp 1446 3452 20116
intro 20117
dne 20118
mp 1444 20113 20119
intro 20120
mp 1419 3452 3452
intro 20122
intro 20123
mp 1446 3452 20124
intro 20125
dne 20126
mp 1419 20121 20127
intro 20128
mp 1447 20129 3452
intro 20130
intro 20131
gen 20132
gen 20133
gen 20134
gen 20135
mp 1505 20082 20136
intro 20137
mp 1471 3452 5660
intro 20139
mp 1487 3452 3452
intro 20141
intro 20142
mp 1489 3452 20143
intro 20144
dne 20145
mp 1487 20140 20146
intro 20147
mp 1479 3452 3452
intro 20149
intro 20150
mp 1489 3452 20151
intro 20152
dne 20153
mp 1479 20148 20154
intro 20155
mp 1490 3452 3452
intro 20157
intro 20158
mp 1492 3452 20159
intro 20160
dne 20161
mp 1490 20156 20162
intro 20163
mp 1472 3452 3452
intro 20165
intro 20166
mp 1492 3452 20167
intro 20168
dne 20169
mp 1472 20164 20170
intro 20171
mp 1493 3452 3452
intro 20173
intro 20174
mp 1495 3452 20175
intro 20176
dne 20177
mp 1493 20172 20178
intro 20179
mp 1470 3452 3452
intro 20181
intro 20182
mp 1495 3452 20183
intro 20184
dne 20185
mp 1470 20180 20186
intro 20187
mp 1496 20188 3452
intro 20189
gen 20190
gen 20191
gen 20192
mp 1500 20138 20193
intro 20194
spec 585 5 3452
imp 1381 1383
imp 1573 20197
imp 9273 2274
imp 20199 92
imp 20200 92
all 20201
imp 20202 92
imp 20203 2288
imp 20204 92
imp 20205 92
imp 9259 20206
imp 20207 92
imp 20208 92
imp 9258 20209
imp 20210 92
imp 1544 1590
imp 20211 20212
all 20213
imp 7288 12526
imp 20215 92
imp 20216 92
all 20217
imp 20218 92
imp 20219 12539
imp 20220 92
imp 20221 92
imp 9036 20222
imp 20223 92
imp 20224 92
imp 7272 20225
imp 20226 92
imp 2474 2439
imp 20227 20228
all 20229
all 20230
imp 7465 1384
imp 20232 92
imp 20233 92
all 20234
imp 20235 92
= 7423 17
imp 20237 92
all 20238
imp 20239 92
imp 20240 92
imp 1390 20241
imp 7421 20242
imp 20243 92
imp 20236 20244
imp 20245 92
imp 20246 92
imp 1354 20247
imp 20248 92
imp 20249 92
imp 7449 20250
imp 20251 92
imp 7330 1283
imp 20252 20253
all 20254
all 20255
all 20256
spec 1412 145 3452
spec 20257 130 20258
spec 20231 17 20259
spec 20214 5 20260
spec 20198 1 20261
mp 1406 20262 3452
mp 1227 20263 3452
mp 1283 20196 20264
intro 20265
intro 20266
gen 20267
intro 20268
gen 20269
gen 20270
gen 20271
gen 20272
mp 1465 20195 20273
intro 20274
mp 1430 3452 3452
mp 1237 20276 3452
intro 20277
mp 1438 20278 20090
intro 20279
mp 1426 20280 20098
intro 20281
mp 1441 20282 20106
intro 20283
mp 1420 20284 20111
intro 20285
mp 1444 20286 20119
intro 20287
mp 1419 20288 20127
intro 20289
mp 1447 20290 3452
intro 20291
intro 20292
intro 20293
gen 20294
gen 20295
gen 20296
gen 20297
mp 1458 20275 20298
intro 20299
intro 20264
gen 20301
intro 20302
gen 20303
gen 20304
gen 20305
gen 20306
mp 1453 20300 20307
intro 20308
= 3084 145
imp 1357 1202
imp 20311 92
imp 20312 92
imp 265 20313
imp 20314 92
imp 20315 92
all 20316
imp 20317 92
imp 20318 92
all 20319
imp 20320 92
imp 1533 10570
imp 20322 92
imp 20323 92
imp 265 20324
imp 20325 92
imp 20326 92
all 20327
imp 20328 92
imp 20329 92
all 20330
imp 20331 92
imp 1544 122
imp 20332 20333
imp 9262 13524
imp 20335 92
imp 20336 92
imp 265 20337
imp 20338 92
imp 20339 92
all 20340
imp 20341 92
imp 20342 92
all 20343
imp 20344 92
imp 9273 122
imp 20345 20346
all 20347
imp 7330 122
imp 8788 20349
all 20350
all 20351
spec 1101 285 3452
spec 20352 130 20353
spec 20348 1 20354
spec 20334 5 20355
mp 1381 20356 3452
mp 20321 20357 3452
subst 1545 1 5 20358 3452
intro 20359
mp 1383 3452 3452
intro 20361
intro 20362
mp 1385 3452 20363
intro 20364
dne 20365
mp 1383 20360 20366
intro 20367
mp 1381 3452 3452
intro 20369
intro 20370
mp 1385 3452 20371
intro 20372
dne 20373
mp 1381 20368 20374
intro 20375
mp 1386 20376 3452
mp 20310 3452 20377
intro 20378
gen 20379
mp 1388 3452 20380
intro 20381
dne 20382
intro 20383
mp 1397 3452 3452
intro 20385
intro 20386
mp 1399 3452 20387
intro 20388
dne 20389
mp 1397 20384 20390
intro 20391
mp 1389 3452 3452
intro 20393
intro 20394
mp 1399 3452 20395
intro 20396
dne 20397
mp 1389 20392 20398
intro 20399
mp 1400 3452 3452
intro 20401
intro 20402
mp 1402 3452 20403
intro 20404
dne 20405
mp 1400 20400 20406
intro 20407
mp 1354 3452 3452
intro 20409
intro 20410
mp 1402 3452 20411
intro 20412
dne 20413
mp 1354 20408 20414
intro 20415
mp 1403 3452 3452
intro 20417
intro 20418
mp 1405 3452 20419
intro 20420
dne 20421
mp 1403 20416 20422
intro 20423
mp 1352 3452 3452
intro 20425
intro 20426
mp 1405 3452 20427
intro 20428
dne 20429
mp 1352 20424 20430
intro 20431
mp 1406 20432 3452
intro 20433
intro 20434
gen 20435
gen 20436
gen 20437
gen 20438
gen 20439
mp 1413 20309 20440
intro 20441
imp 1282 92
all 20443
imp 773 1530
all 20445
all 20446
imp 20447 867
imp 20448 92
imp 20449 92
imp 265 20450
imp 20451 92
imp 20452 92
all 20453
imp 20454 92
imp 20455 92
all 20456
imp 20457 92
imp 20458 92
all 20459
imp 20460 92
spec 925 145 3452
spec 20461 5 20462
imp 6996 92
all 20464
imp 773 2258
all 20466
all 20467
imp 20468 867
imp 20469 92
imp 20470 92
imp 265 20471
imp 20472 92
imp 20473 92
all 20474
imp 20475 92
imp 20476 92
all 20477
imp 20478 92
imp 20479 92
all 20480
imp 20481 92
spec 925 285 3452
spec 20482 145 20483
= 16701 285
imp 20485 92
all 20486
imp 20487 92
= 16701 2141
imp 20489 92
all 20490
imp 20491 92
* 16866 1
= 20493 166
imp 20494 92
all 20495
imp 20496 92
imp 20497 7250
imp 1237 20498
* 164 1
= 20500 1919
imp 20501 92
all 20502
imp 20503 92
imp 20504 930
imp 1390 20505
all 20506
spec 1246 5 3452
spec 20507 602 20508
spec 20499 17 20509
subst 2630 3084 145 3452 14613
subst 5910 3084 0 14611 20511
mp 1512 3452 20512
intro 20513
mp 2415 20510 20514
= 20493 5
imp 20516 92
all 20517
imp 20518 92
subst 20519 145 3084 20511 3452
mp 20492 20515 20520
mp 9284 3452 20521
intro 20522
= 16701 5
imp 20524 92
all 20525
imp 20526 92
= 20493 17
imp 20528 92
all 20529
imp 20530 92
imp 930 20519
imp 20531 20532
* 17038 1
= 20534 17
imp 20535 92
all 20536
imp 20537 92
= 20534 5
imp 20539 92
all 20540
imp 20541 92
imp 930 20542
imp 20538 20543
all 20544
spec 938 940 3452
spec 20545 1 20546
spec 20533 145 20547
s 17038
+ 20549 1
= 20550 10415
imp 20551 92
all 20552
imp 20553 92
+ 10420 17038
= 17 20555
imp 20556 92
all 20557
imp 20558 92
imp 20559 92
imp 20554 20560
imp 20561 92
imp 20562 92
imp 10413 20563
imp 20564 92
imp 20565 92
imp 265 20566
imp 20567 92
imp 20568 92
all 20569
imp 20570 92
imp 20571 92
all 20572
imp 20573 92
= 652 602
imp 20575 92
all 20576
imp 20577 92
= 3464 609
imp 20579 92
all 20580
imp 20581 92
imp 5485 2258
all 20583
all 20584
* 285 1252
s 20586
+ 20587 1
= 20588 18493
imp 20589 92
all 20590
imp 20591 92
+ 18498 20586
= 17 20593
imp 20594 92
all 20595
imp 20596 92
imp 20597 92
imp 20592 20598
imp 20599 92
imp 20600 92
imp 20585 20601
imp 20602 92
imp 20603 92
imp 265 20604
imp 20605 92
imp 20606 92
all 20607
imp 20608 92
imp 20609 92
all 20610
imp 20611 92
imp 7112 20519
imp 20612 20613
imp 20582 20614
= 5832 780
imp 20616 92
all 20617
imp 20618 92
imp 5574 7218
all 20620
all 20621
* 8079 5
s 20623
= 652 20624
imp 20625 92
all 20626
imp 20627 92
* 1 20624
+ 20629 145
= 17 20630
imp 20631 92
all 20632
imp 20633 92
imp 20634 92
imp 20628 20635
imp 20636 92
imp 20637 92
imp 20622 20638
imp 20639 92
imp 20640 92
imp 265 20641
imp 20642 92
imp 20643 92
all 20644
imp 20645 92
imp 20646 92
all 20647
imp 20648 92
imp 10698 930
imp 20649 20650
imp 20619 20651
all 20652
imp 5743 7395
all 20654
all 20655
* 8134 5
s 20657
= 652 20658
imp 20659 92
all 20660
imp 20661 92
* 1 20658
+ 20663 145
= 17 20664
imp 20665 92
all 20666
imp 20667 92
imp 20668 92
imp 20662 20669
imp 20670 92
imp 20671 92
imp 20656 20672
imp 20673 92
imp 20674 92
imp 265 20675
imp 20676 92
imp 20677 92
all 20678
imp 20679 92
imp 20680 92
all 20681
imp 20682 92
imp 7507 930
imp 20683 20684
imp 19211 20685
all 20686
all 20687
imp 7625 1202
imp 20689 92
imp 20690 92
imp 265 20691
imp 20692 92
imp 20693 92
all 20694
imp 20695 92
imp 20696 92
all 20697
imp 20698 92
imp 7675 930
imp 20699 20700
imp 150 20701
all 20702
all 20703
all 20704
spec 1234 602 3452
spec 20705 389 20706
spec 20688 285 20707
spec 20653 940 20708
spec 20615 1 20709
= 1506 145
imp 20711 92
all 20712
imp 20713 92
imp 20714 92
spec 19775 130 19776
mp 20715 20716 3452
mp 20578 20710 20717
imp 9039 1202
imp 20719 92
imp 20720 92
imp 265 20721
imp 20722 92
imp 20723 92
all 20724
imp 20725 92
imp 20726 92
all 20727
imp 20728 92
= 18617 18493
imp 20730 92
all 20731
imp 20732 92
+ 18498 18615
= 17 20734
imp 20735 92
all 20736
imp 20737 92
imp 20738 92
imp 20733 20739
imp 20740 92
imp 20741 92
imp 20585 20742
imp 20743 92
imp 20744 92
imp 265 20745
imp 20746 92
imp 20747 92
all 20748
imp 20749 92
imp 20750 92
all 20751
imp 20752 92
imp 2272 20753
spec 18674 130 18675
spec 20754 5 20755
mp 20729 20756 3452
mp 20574 20718 20757
mp 6996 20758 3452
mp 20527 20548 20759
imp 7112 2121
spec 20761 1 3452
mp 6996 20762 3452
mp 458 20760 20763
mp 20488 20523 20764
intro 20765
imp 2272 1545
spec 20767 5 3452
mp 20729 20768 3452
mp 20310 20766 20769
mp 92 3452 20770
intro 20771
gen 20772
mp 20465 20484 20773
intro 20774
dne 20775
mp 92 3452 20776
intro 20777
gen 20778
mp 20444 20463 20779
intro 20780
dne 20781
intro 20782
dne 20783
intro 20784
mp 1333 3452 20785
imp 9050 92
all 20787
spec 20482 17 20483
imp 930 1435
imp 17341 20790
all 20791
spec 938 5 3452
spec 20792 1 20793
spec 936 145 20794
imp 6969 13524
imp 20796 92
imp 20797 92
imp 265 20798
imp 20799 92
imp 20800 92
all 20801
imp 20802 92
imp 20803 92
all 20804
imp 20805 92
= 2235 285
imp 20807 92
all 20808
imp 20809 92
= 3464 7087
imp 20811 92
all 20812
imp 20813 92
+ 7092 285
= 17 20815
imp 20816 92
all 20817
imp 20818 92
imp 20819 92
imp 20814 20820
imp 20821 92
imp 20822 92
imp 7085 20823
imp 20824 92
imp 20825 92
imp 265 20826
imp 20827 92
imp 20828 92
all 20829
imp 20830 92
imp 20831 92
all 20832
imp 20833 92
imp 2272 934
imp 20834 20835
imp 20810 20836
= 7195 602
imp 20838 92
all 20839
imp 20840 92
= 652 9379
imp 20842 92
all 20843
imp 20844 92
+ 9384 145
= 17 20846
imp 20847 92
all 20848
imp 20849 92
imp 20850 92
imp 20845 20851
imp 20852 92
imp 20853 92
imp 10687 20854
imp 20855 92
imp 20856 92
imp 265 20857
imp 20858 92
imp 20859 92
all 20860
imp 20861 92
imp 20862 92
all 20863
imp 20864 92
imp 11396 930
imp 20865 20866
imp 20841 20867
all 20868
= 7371 130
imp 20870 92
all 20871
imp 20872 92
imp 7862 7395
all 20874
all 20875
* 5739 5
s 20877
= 652 20878
imp 20879 92
all 20880
imp 20881 92
* 1 20878
+ 20883 145
= 17 20884
imp 20885 92
all 20886
imp 20887 92
imp 20888 92
imp 20882 20889
imp 20890 92
imp 20891 92
imp 20876 20892
imp 20893 92
imp 20894 92
imp 265 20895
imp 20896 92
imp 20897 92
all 20898
imp 20899 92
imp 20900 92
all 20901
imp 20902 92
imp 20903 20684
imp 20873 20904
all 20905
all 20906
spec 20705 285 20706
spec 20907 130 20908
spec 20869 5 20909
spec 20837 1 20910
mp 20714 20911 3452
mp 20806 20912 3452
mp 9050 20913 3452
mp 930 20795 20914
spec 456 17 3452
spec 20767 1 3452
mp 9050 20917 3452
mp 1383 20916 20918
intro 20919
mp 458 20915 20920
mp 16164 3452 20921
intro 20922
gen 20923
mp 20788 20789 20924
intro 20925
dne 20926
intro 20927
gen 20928
intro 20929
mp 1334 20786 20930
intro 20931
intro 20932
intro 20933
intro 20934
intro 20935
gen 20936
gen 20937
gen 20938
gen 20939
gen 20940
mp 1346 20442 20941
intro 20942
spec 346 1 3452
= 145 211
imp 20945 92
all 20946
spec 216 130 3452
mp 1390 20948 3452
= 166 17
* 166 211
= 20951 238
* 164 211
* 130 211
= 20953 20954
= 164 130
imp 20955 20956
* 1141 211
= 20958 239
= 1141 5
imp 20959 20960
all 20961
spec 247 166 3452
spec 20962 17 20963
spec 20957 1 20964
= 20500 344
* 164 285
= 20967 1
* 2337 17
= 20969 1
= 1286 15918
spec 69 145 3452
spec 20971 17 20972
subst 20970 164 2136 20973 3452
= 1 20969
* 10487 17
= 20976 1
* 145 2131
= 20978 1
* 13634 145
spec 13734 145 13735
= 20967 15918
refl 14664
law 20983
subst 20982 166 13634 18990 20984
= 1 20967
* 145 73
= 20500 20987
spec 13721 5 13722
spec 20988 145 20989
subst 20986 14664 14655 20990 20984
subst 20979 14664 20980 20985 20991
subst 20979 20980 13655 20981 20992
* 145 14508
= 20994 1431
spec 20971 5 20972
refl 14678
law 20997
subst 20995 1919 13701 20996 20998
* 10487 1
* 145 1286
= 21000 21001
spec 13721 145 13722
spec 21002 5 21003
subst 20977 14678 14655 20999 21004
subst 20977 14655 13655 20993 21005
= 20969 1382
spec 20971 130 20972
refl 14638
law 21009
subst 21007 2013 9953 21008 21010
subst 20970 14652 13655 21006 21011
subst 20975 14638 13655 21012 21010
subst 20968 20980 13655 20981 20985
subst 20968 13655 14638 21013 21014
subst 20968 14638 2136 20974 21015
subst 20966 145 211 3452 21016
mp 20952 20965 21017
mp 20950 3452 21018
intro 21019
gen 21020
mp 20947 20949 21021
intro 21022
dne 21023
mp 927 20944 21024
intro 21025
mp 348 3452 21026
intro 21027
gen 21028
mp 1241 3452 21029
intro 21030
dne 21031
intro 21032
intro 21033
gen 21034
gen 21035
gen 21036
mp 1247 20943 21037
intro 21038
spec 20482 1 20483
= 3464 1301
imp 21041 92
all 21042
imp 21043 92
+ 1306 285
= 17 21045
imp 21046 92
all 21047
imp 21048 92
imp 21049 92
imp 21044 21050
imp 21051 92
imp 21052 92
imp 1533 21053
imp 21054 92
imp 21055 92
imp 265 21056
imp 21057 92
imp 21058 92
all 21059
imp 21060 92
imp 21061 92
all 21062
imp 21063 92
= 13480 1301
imp 21065 92
all 21066
imp 21067 92
+ 1306 13478
= 17 21069
imp 21070 92
all 21071
imp 21072 92
imp 21073 92
imp 21068 21074
imp 21075 92
imp 21076 92
imp 1533 21077
imp 21078 92
imp 21079 92
imp 265 21080
imp 21081 92
imp 21082 92
all 21083
imp 21084 92
imp 21085 92
all 21086
imp 21087 92
s 7742
+ 21089 1
= 21090 6971
imp 21091 92
all 21092
imp 21093 92
+ 6976 7742
= 17 21095
imp 21096 92
all 21097
imp 21098 92
imp 21099 92
imp 21094 21100
imp 21101 92
imp 21102 92
imp 9262 21103
imp 21104 92
imp 21105 92
imp 265 21106
imp 21107 92
imp 21108 92
all 21109
imp 21110 92
imp 21111 92
all 21112
imp 21113 92
imp 9273 17295
imp 21114 21115
imp 9317 8761
imp 21117 92
imp 21118 92
imp 265 21119
imp 21120 92
imp 21121 92
all 21122
imp 21123 92
imp 21124 92
all 21125
imp 21126 92
imp 9328 122
imp 21127 21128
all 21129
imp 7507 122
imp 8825 21131
all 21132
all 21133
spec 1101 602 3452
spec 21134 145 21135
spec 21130 344 21136
spec 21116 17 21137
imp 601 2258
all 21139
all 21140
s 15770
= 21090 21142
imp 21143 92
all 21144
imp 21145 92
* 1 21142
+ 21147 7742
= 17 21148
imp 21149 92
all 21150
imp 21151 92
imp 21152 92
imp 21146 21153
imp 21154 92
imp 21155 92
imp 21141 21156
imp 21157 92
imp 21158 92
imp 265 21159
imp 21160 92
imp 21161 92
all 21162
imp 21163 92
imp 21164 92
all 21165
imp 21166 92
+ 1514 609
= 187 21168
imp 21169 92
all 21170
imp 21171 92
imp 21172 2258
all 21173
all 21174
s 16503
+ 21176 1
+ 813 285
s 21178
* 21179 5
s 21180
= 21177 21181
imp 21182 92
all 21183
imp 21184 92
* 1 21181
+ 21186 16503
= 17 21187
imp 21188 92
all 21189
imp 21190 92
imp 21191 92
imp 21185 21192
imp 21193 92
imp 21194 92
imp 21175 21195
imp 21196 92
imp 21197 92
imp 265 21198
imp 21199 92
imp 21200 92
all 21201
imp 21202 92
imp 21203 92
all 21204
imp 21205 92
imp 2474 21206
imp 13474 7218
all 21208
all 21209
s 15555
+ 21211 1
= 21212 13484
imp 21213 92
all 21214
imp 21215 92
+ 13489 15555
= 17 21217
imp 21218 92
all 21219
imp 21220 92
imp 21221 92
imp 21216 21222
imp 21223 92
imp 21224 92
imp 21210 21225
imp 21226 92
imp 21227 92
imp 265 21228
imp 21229 92
imp 21230 92
all 21231
imp 21232 92
imp 21233 92
all 21234
imp 21235 92
imp 7815 21236
all 21237
= 5832 6971
imp 21239 92
all 21240
imp 21241 92
+ 6976 602
= 17 21243
imp 21244 92
all 21245
imp 21246 92
imp 21247 92
imp 21242 21248
imp 21249 92
imp 21250 92
imp 6969 21251
imp 21252 92
imp 21253 92
imp 265 21254
imp 21255 92
imp 21256 92
all 21257
imp 21258 92
imp 21259 92
all 21260
imp 21261 92
imp 13554 7395
all 21263
all 21264
imp 21265 13575
imp 21266 92
imp 21267 92
imp 265 21268
imp 21269 92
imp 21270 92
all 21271
imp 21272 92
imp 21273 92
all 21274
imp 21275 92
imp 11411 21276
all 21277
all 21278
imp 7112 21279
imp 1137 7572
all 21281
all 21282
imp 21283 1161
imp 21284 92
imp 21285 92
imp 265 21286
imp 21287 92
imp 21288 92
all 21289
imp 21290 92
imp 21291 92
all 21292
imp 21293 92
imp 13469 21294
all 21295
all 21296
imp 7815 21297
all 21298
spec 1178 602 3452
spec 21299 285 21300
spec 21280 130 21301
mp 21262 21302 3452
spec 21238 5 21303
spec 21207 1 21304
mp 20458 21305 3452
subst 21167 565 145 3452 21306
mp 21088 21138 21307
mp 21064 21308 3452
= 344 344
= 1431 1919
imp 21311 92
spec 21312 1 3452
mp 21310 21313 5677
intro 21314
subst 1290 344 17 21309 21315
mp 1945 3452 21316
intro 21317
gen 21318
mp 20460 21040 21319
intro 21320
dne 21321
mp 348 3452 21322
intro 21323
gen 21324
mp 149 3452 21325
intro 21326
dne 21327
intro 21328
intro 21329
intro 21330
gen 21331
gen 21332
gen 21333
gen 21334
gen 21335
mp 1235 21039 21336
intro 21337
+ 780 879
= 187 21339
imp 21340 92
all 21341
imp 21342 92
imp 21343 1118
all 21344
all 21345
+ 602 651
s 21347
* 21348 5
s 21349
= 1143 21350
imp 21351 92
all 21352
imp 21353 92
* 1 21350
+ 21355 1141
= 17 21356
imp 21357 92
all 21358
imp 21359 92
imp 21360 92
imp 21354 21361
imp 21362 92
imp 21363 92
imp 21346 21364
imp 21365 92
imp 21366 92
imp 265 21367
imp 21368 92
imp 21369 92
all 21370
imp 21371 92
imp 21372 92
all 21373
imp 21374 92
imp 19290 21375
all 21376
imp 1174 21377
all 21378
+ 609 0
= 187 21380
imp 21381 92
all 21382
imp 21383 92
imp 21384 1030
all 21385
all 21386
* 10538 5
s 21388
= 13400 21389
imp 21390 92
all 21391
imp 21392 92
* 1 21389
+ 21394 2013
= 17 21395
imp 21396 92
all 21397
imp 21398 92
imp 21399 92
imp 21393 21400
imp 21401 92
imp 21402 92
imp 21387 21403
imp 21404 92
imp 21405 92
imp 265 21406
imp 21407 92
imp 21408 92
all 21409
imp 21410 92
imp 21411 92
all 21412
imp 21413 92
imp 18266 21414
all 21415
ind 1174
+ 780 0
= 187 21418
imp 21419 92
all 21420
imp 21421 92
imp 21422 1118
all 21423
all 21424
+ 602 0
s 21426
* 21427 5
s 21428
= 755 21429
imp 21430 92
all 21431
imp 21432 92
* 1 21429
+ 21434 130
= 17 21435
imp 21436 92
all 21437
imp 21438 92
imp 21439 92
imp 21433 21440
imp 21441 92
imp 21442 92
imp 21425 21443
imp 21444 92
imp 21445 92
imp 265 21446
imp 21447 92
imp 21448 92
all 21449
imp 21450 92
imp 21451 92
all 21452
imp 21453 92
= 1 72
imp 18231 983
spec 985 130 3452
spec 21456 1 21457
mp 18266 21458 3452
subst 2758 1 54 21459 5185
spec 56 5 3452
subst 14772 54 1 21460 21461
refl 62
law 21463
subst 21455 62 5 21462 21464
imp 601 1118
all 21466
all 21467
= 3464 21142
imp 21469 92
all 21470
imp 21471 92
+ 21147 285
= 17 21473
imp 21474 92
all 21475
imp 21476 92
imp 21477 92
imp 21472 21478
imp 21479 92
imp 21480 92
imp 21468 21481
imp 21482 92
imp 21483 92
imp 265 21484
imp 21485 92
imp 21486 92
all 21487
imp 21488 92
imp 21489 92
all 21490
imp 21491 92
= 1 11601
refl 11599
law 21494
subst 21493 11599 17 11605 21495
subst 21492 17 11599 21496 3452
subst 21454 5 62 21465 21497
intro 21498
gen 21499
mp 21416 21417 21500
imp 10233 11772
imp 21502 92
imp 21503 92
imp 265 21504
imp 21505 92
imp 21506 92
all 21507
imp 21508 92
imp 21509 92
all 21510
imp 21511 92
= 5 10404
imp 21513 92
imp 9050 21514
imp 21515 92
imp 21516 92
all 21517
imp 21518 92
imp 21512 21519
imp 883 1530
all 21521
all 21522
imp 21523 999
imp 21524 92
imp 21525 92
imp 265 21526
imp 21527 92
imp 21528 92
all 21529
imp 21530 92
imp 21531 92
all 21532
imp 21533 92
imp 2474 10443
imp 21535 92
imp 21536 92
all 21537
imp 21538 92
imp 21534 21539
all 21540
spec 1071 145 3452
spec 21541 5 21542
spec 21520 1 21543
mp 19290 21544 3452
+ 813 1299
= 187 21546
imp 21547 92
all 21548
imp 21549 92
imp 21550 1268
all 21551
all 21552
+ 609 653
s 21554
* 21555 5
s 21556
= 18934 21557
imp 21558 92
all 21559
imp 21560 92
* 1 21557
+ 21562 11056
= 17 21563
imp 21564 92
all 21565
imp 21566 92
imp 21567 92
imp 21561 21568
imp 21569 92
imp 21570 92
imp 21553 21571
imp 21572 92
imp 21573 92
imp 265 21574
imp 21575 92
imp 21576 92
all 21577
imp 21578 92
imp 21579 92
all 21580
imp 21581 92
+ 1252 5392
= 187 21583
imp 21584 92
all 21585
imp 21586 92
imp 21587 1530
all 21588
all 21589
s 21339
* 21591 5
s 21592
= 755 21593
imp 21594 92
all 21595
imp 21596 92
* 1 21593
+ 21598 130
= 17 21599
imp 21600 92
all 21601
imp 21602 92
imp 21603 92
imp 21597 21604
imp 21605 92
imp 21606 92
imp 21590 21607
imp 21608 92
imp 21609 92
imp 265 21610
imp 21611 92
imp 21612 92
all 21613
imp 21614 92
imp 21615 92
all 21616
imp 21617 92
* 344 285
* 1919 602
= 21620 1
* 130 15918
* 145 940
= 21623 1431
subst 1690 5 15918 3452 9803
refl 21622
law 21626
subst 21624 15918 5 21625 21627
* 1 887
= 1 21623
= 21623 1
* 1061 285
spec 13704 285 13705
= 21620 10404
refl 21619
law 21635
subst 21634 344 1061 13710 21636
= 1 21620
spec 13717 285 13723
subst 21638 21619 21622 21639 21636
subst 21631 21619 21632 21637 21640
subst 21631 21632 21629 21633 21641
subst 21630 21622 21629 21642 21627
subst 21621 21632 21629 21633 21637
subst 21621 21629 21622 21643 21644
subst 21621 21622 166 21628 21645
imp 601 1530
all 21647
all 21648
* 7742 813
s 21650
+ 21651 1
= 21652 21142
imp 21653 92
all 21654
imp 21655 92
+ 21147 21650
= 17 21657
imp 21658 92
all 21659
imp 21660 92
imp 21661 92
imp 21656 21662
imp 21663 92
imp 21664 92
imp 21649 21665
imp 21666 92
imp 21667 92
imp 265 21668
imp 21669 92
imp 21670 92
all 21671
imp 21672 92
imp 21673 92
all 21674
imp 21675 92
s 151
+ 145 186
+ 285 130
s 21679
= 21680 1
+ 54 17184
+ 285 389
= 1 21683
= 21683 1
+ 145 11586
+ 285 19126
= 21687 1
+ 54 151
+ 54 21679
= 21690 322
spec 10529 17 10530
refl 21689
law 21693
subst 21691 151 17184 21692 21694
+ 285 322
+ 54 1347
= 21696 21697
spec 16886 54 16887
spec 21698 17 21699
subst 21688 21689 21682 21695 21700
= 21683 1347
refl 21678
law 21703
subst 21702 186 11586 11615 21704
subst 21685 21686 21682 21701 21705
subst 21684 21678 21682 21706 21704
+ 17184 54
+ 130 285
+ 21709 54
= 21710 1
+ 17 10492
+ 130 322
+ 54 131
= 21713 21714
+ 145 8
+ 5 146
= 21716 21717
all 21718
spec 34 17 3452
spec 21719 54 21720
spec 21715 145 21721
+ 17 10528
+ 130 10532
= 21724 131
refl 21723
law 21726
subst 21725 10528 10492 10531 21727
+ 21709 1
+ 130 1347
= 21729 21730
= 17396 21716
all 21732
spec 23 17 3452
spec 21733 145 21734
spec 21731 54 21735
subst 21711 21723 21712 21728 21736
subst 21711 21712 21682 21722 21737
s 17184
= 1 21710
+ 17184 0
s 21741
+ 21709 0
s 21743
= 21744 211
add0 17184
law 21746
refl 21742
law 21748
subst 21745 21741 17184 21747 21749
addS 17184 0
law 21751
subst 21711 21742 21739 21750 21752
refl 21708
law 21754
subst 21740 21708 21739 21753 21755
= 21680 211
refl 21677
law 21758
subst 21757 151 17184 21692 21759
subst 21681 21739 21708 21756 21760
subst 21681 21708 21682 21738 21761
subst 21681 21682 21678 21707 21762
+ 813 609
= 187 21764
imp 21765 92
all 21766
imp 21767 92
imp 21768 1268
all 21769
all 21770
+ 609 285
s 21772
* 21773 5
s 21774
= 13480 21775
imp 21776 92
all 21777
imp 21778 92
* 1 21775
+ 21780 13478
= 17 21781
imp 21782 92
all 21783
imp 21784 92
imp 21785 92
imp 21779 21786
imp 21787 92
imp 21788 92
imp 21771 21789
imp 21790 92
imp 21791 92
imp 265 21792
imp 21793 92
imp 21794 92
all 21795
imp 21796 92
imp 21797 92
all 21798
imp 21799 92
+ 1252 780
= 187 21801
imp 21802 92
all 21803
imp 21804 92
imp 21805 1530
all 21806
all 21807
s 1133
* 21809 5
s 21810
= 755 21811
imp 21812 92
all 21813
imp 21814 92
* 1 21811
+ 21816 130
= 17 21817
imp 21818 92
all 21819
imp 21820 92
imp 21821 92
imp 21815 21822
imp 21823 92
imp 21824 92
imp 21808 21825
imp 21826 92
imp 21827 92
imp 265 21828
imp 21829 92
imp 21830 92
all 21831
imp 21832 92
imp 21833 92
all 21834
imp 21835 92
s 21801
= 187 21837
imp 21838 92
all 21839
imp 21840 92
imp 21841 1530
all 21842
all 21843
s 21809
* 21845 5
s 21846
= 18584 21847
imp 21848 92
all 21849
imp 21850 92
* 1 21847
+ 21852 10723
= 17 21853
imp 21854 92
all 21855
imp 21856 92
imp 21857 92
imp 21851 21858
imp 21859 92
imp 21860 92
imp 21844 21861
imp 21862 92
imp 21863 92
imp 265 21864
imp 21865 92
imp 21866 92
all 21867
imp 21868 92
imp 21869 92
all 21870
imp 21871 92
imp 21836 21872
= 18617 892
imp 21874 92
all 21875
imp 21876 92
+ 897 18615
= 17 21878
imp 21879 92
all 21880
imp 21881 92
imp 21882 92
imp 21877 21883
imp 21884 92
imp 21885 92
imp 10452 21886
imp 21887 92
imp 21888 92
imp 265 21889
imp 21890 92
imp 21891 92
all 21892
imp 21893 92
imp 21894 92
all 21895
imp 21896 92
imp 20479 21897
all 21898
spec 920 285 3452
spec 21899 151 21900
spec 21873 344 21901
= 21177 21811
imp 21903 92
all 21904
imp 21905 92
+ 21816 16503
= 17 21907
imp 21908 92
all 21909
imp 21910 92
imp 21911 92
imp 21906 21912
imp 21913 92
imp 21914 92
imp 21808 21915
imp 21916 92
imp 21917 92
imp 265 21918
imp 21919 92
imp 21920 92
all 21921
imp 21922 92
imp 21923 92
all 21924
imp 21925 92
imp 9050 21926
spec 21927 1 3452
mp 1282 21928 3452
mp 21800 21902 21929
subst 21676 21677 21678 21763 21930
subst 21618 21619 166 21646 21931
intro 21932
mp 19291 3452 3452
intro 21934
intro 21935
mp 19293 3452 21936
intro 21937
dne 21938
mp 19291 21933 21939
intro 21940
mp 1282 3452 3452
intro 21942
intro 21943
mp 19293 3452 21944
intro 21945
dne 21946
mp 1282 21941 21947
intro 21948
mp 19294 21949 3452
mp 21582 3452 21950
intro 21951
gen 21952
mp 19296 21545 21953
intro 21954
dne 21955
intro 21956
gen 21957
intro 21958
gen 21959
mp 21379 21501 21960
intro 21961
gen 21962
gen 21963
gen 21964
mp 1179 21338 21965
intro 21966
imp 19257 10250
imp 21968 92
imp 21969 92
imp 265 21970
imp 21971 92
imp 21972 92
all 21973
imp 21974 92
imp 21975 92
all 21976
imp 21977 92
imp 19268 122
imp 21978 21979
all 21980
all 21981
imp 1100 21982
all 21983
imp 18067 10284
imp 21985 92
imp 21986 92
imp 265 21987
imp 21988 92
imp 21989 92
all 21990
imp 21991 92
imp 21992 92
all 21993
imp 21994 92
imp 18078 122
imp 21995 21996
all 21997
all 21998
ind 1100
imp 18266 983
spec 985 17 3452
spec 22001 1 22002
mp 18078 22003 3452
subst 2758 1 54 22004 5185
spec 22001 5 22002
mp 21995 22006 3452
subst 2028 54 1 22005 22007
intro 22008
intro 22009
gen 22010
gen 22011
mp 21999 22000 22012
= 17 9329
imp 22014 92
imp 2859 22015
imp 22016 92
imp 22017 92
all 22018
imp 5396 1118
all 22020
all 22021
imp 22022 10429
imp 22023 92
imp 22024 92
imp 265 22025
imp 22026 92
imp 22027 92
all 22028
imp 22029 92
imp 22030 92
all 22031
imp 22032 92
imp 1326 19292
imp 22034 92
imp 22035 92
all 22036
imp 22037 92
imp 22033 22038
imp 883 1268
all 22040
all 22041
imp 22042 999
imp 22043 92
imp 22044 92
imp 265 22045
imp 22046 92
imp 22047 92
all 22048
imp 22049 92
imp 22050 92
all 22051
imp 22052 92
imp 1589 21514
imp 22054 92
imp 22055 92
all 22056
imp 22057 92
imp 22053 22058
all 22059
spec 1071 130 3452
spec 22060 17 22061
spec 22039 5 22062
mp 21978 22063 3452
= 17 15918
imp 22065 92
imp 1326 22066
imp 22067 92
imp 22068 92
all 22069
= 652 10415
imp 22071 92
all 22072
imp 22073 92
+ 10420 145
= 17 22075
imp 22076 92
all 22077
imp 22078 92
imp 22079 92
imp 22074 22080
imp 22081 92
imp 22082 92
imp 22022 22083
imp 22084 92
imp 22085 92
imp 265 22086
imp 22087 92
imp 22088 92
all 22089
imp 22090 92
imp 22091 92
all 22092
imp 22093 92
imp 5485 1268
all 22095
all 22096
imp 22097 18507
imp 22098 92
imp 22099 92
imp 265 22100
imp 22101 92
imp 22102 92
all 22103
imp 22104 92
imp 22105 92
all 22106
imp 22107 92
imp 6996 21514
imp 22109 92
imp 22110 92
all 22111
imp 22112 92
imp 22108 22113
spec 21541 130 21542
spec 22114 5 22115
mp 22094 22116 3452
= 16514 1
mp 22065 3452 3452
intro 22119
intro 22120
mp 22067 3452 22121
intro 22122
dne 22123
subst 1802 17 15918 22124 9110
= 16514 10404
imp 1298 10570
imp 22127 92
imp 22128 92
imp 265 22129
imp 22130 92
imp 22131 92
all 22132
imp 22133 92
imp 22134 92
all 22135
imp 22136 92
imp 6969 10597
imp 22138 92
imp 22139 92
imp 265 22140
imp 22141 92
imp 22142 92
all 22143
imp 22144 92
imp 22145 92
all 22146
imp 22147 92
imp 6996 2028
imp 22148 22149
imp 7112 122
imp 8772 22151
all 22152
spec 22153 5 3452
spec 22150 1 22154
= 130 286
imp 22156 92
imp 22137 22157
mp 22137 3452 3452
intro 22159
intro 22160
mp 22158 3452 22161
intro 22162
dne 22163
mp 22137 22155 22164
mp 1326 3452 3452
intro 22166
intro 22167
mp 22067 3452 22168
intro 22169
dne 22170
mp 1326 22165 22171
refl 286
law 22173
subst 22126 5 1 22172 22174
subst 22118 15918 17 22125 22175
mp 22156 3452 3452
intro 22177
intro 22178
mp 22158 3452 22179
intro 22180
dne 22181
subst 5845 286 17 22176 22182
mp 3032 3452 22183
intro 22184
gen 22185
mp 22070 22117 22186
intro 22187
dne 22188
mp 37 3452 22189
intro 22190
gen 22191
mp 22019 22064 22192
intro 22193
dne 22194
intro 22195
intro 22196
gen 22197
gen 22198
intro 22199
gen 22200
mp 21984 22013 22201
gen 22202
mp 1102 21967 22203
intro 22204
imp 22019 92
= 130 15918
imp 22207 92
imp 1326 22208
imp 22209 92
imp 22210 92
all 22211
imp 22212 92
* 653 17
s 22214
= 7 22215
imp 22216 92
all 22217
imp 22218 92
* 1 22215
+ 22220 5
= 130 22221
imp 22222 92
all 22223
imp 22224 92
imp 22225 92
imp 22219 22226
imp 22227 92
imp 22228 92
all 22229
= 285 277
imp 22231 92
all 22232
imp 22233 92
imp 22234 92
imp 275 22235
imp 22236 92
imp 22237 92
all 22238
imp 22239 92
all 22240
spec 426 5 3452
spec 22241 1 22242
spec 424 130 22243
= 145 10404
imp 22245 92
imp 6996 22246
imp 22247 92
imp 22248 92
all 22249
imp 22250 92
spec 22249 1 3452
= 145 258
imp 22253 92
all 22254
imp 22255 92
imp 22256 92
imp 256 22257
imp 22258 92
= 602 277
imp 22260 92
all 22261
imp 22262 92
imp 22263 92
imp 275 22264
imp 22265 92
= 602 1110
imp 22267 92
all 22268
imp 22269 92
imp 22270 92
imp 1109 22271
imp 22272 92
imp 22266 22273
imp 1183 22274
all 22275
all 22276
= 187 1188
imp 22278 92
all 22279
imp 22280 92
+ 1193 17
= 145 22282
imp 22283 92
all 22284
imp 22285 92
imp 22286 92
imp 22281 22287
imp 22288 92
imp 22289 92
imp 22277 22290
imp 22291 92
imp 22292 92
imp 22259 22293
imp 22294 92
imp 22295 92
all 22296
imp 22297 92
spec 1324 17 3452
* 289 145
s 22300
= 1017 22301
imp 22302 92
all 22303
imp 22304 92
* 1 22301
+ 22306 1015
= 285 22307
imp 22308 92
all 22309
imp 22310 92
imp 22311 92
imp 22305 22312
imp 22313 92
imp 837 22314
imp 1014 22315
all 22316
all 22317
imp 22318 22229
imp 22319 92
imp 22320 92
imp 5072 22321
imp 22322 92
spec 22296 5 3452
mp 5072 3452 3452
= 755 5392
imp 22326 92
all 22327
imp 22328 92
s 389
* 22330 285
s 22331
= 1105 22332
imp 22333 92
all 22334
imp 22335 92
* 1 22332
+ 22337 1103
= 602 22338
imp 22339 92
all 22340
imp 22341 92
imp 22342 92
imp 22336 22343
imp 22344 92
imp 5153 22345
imp 22329 22346
* 289 602
s 22348
= 1255 22349
imp 22350 92
all 22351
imp 22352 92
* 1 22349
+ 22354 1253
= 609 22355
imp 22356 92
all 22357
imp 22358 92
imp 22359 92
imp 22353 22360
imp 22361 92
imp 618 22362
imp 5485 22363
all 22364
spec 22365 5 3452
spec 22347 1 22366
imp 8323 5224
imp 15530 22368
spec 5237 602 5238
spec 22369 879 22370
mp 1014 22371 3452
spec 120 602 3452
mp 8305 22372 22373
mp 5349 22367 22374
mp 837 22375 3452
intro 22376
intro 22377
gen 22378
gen 22379
mp 22318 3452 22380
mp 22228 22381 3452
intro 22382
mp 22320 22325 22383
intro 22384
mp 22323 22324 22385
intro 22386
mp 22298 22299 22387
intro 22388
mp 1326 3452 22389
* 10234 17
s 22391
= 942 22392
imp 22393 92
all 22394
imp 22395 92
* 1 22392
+ 22397 940
= 130 22398
imp 22399 92
all 22400
imp 22401 92
imp 22402 92
imp 22396 22403
imp 22404 92
= 652 22392
imp 22406 92
all 22407
imp 22408 92
+ 22397 145
= 130 22410
imp 22411 92
all 22412
imp 22413 92
imp 22414 92
imp 22409 22415
imp 22416 92
* 7956 130
s 22418
= 3464 22419
imp 22420 92
all 22421
imp 22422 92
* 1 22419
+ 22424 285
= 145 22425
imp 22426 92
all 22427
imp 22428 92
imp 22429 92
imp 22423 22430
imp 22431 92
= 7 22419
imp 22433 92
all 22434
imp 22435 92
+ 22424 5
= 145 22437
imp 22438 92
all 22439
imp 22440 92
imp 22441 92
imp 22436 22442
imp 22443 92
imp 22444 5845
imp 22432 22445
* 8025 145
s 22447
= 187 22448
imp 22449 92
all 22450
imp 22451 92
* 1 22448
+ 22453 17
= 285 22454
imp 22455 92
all 22456
imp 22457 92
imp 22458 92
imp 22452 22459
imp 22460 92
= 7 22448
imp 22462 92
all 22463
imp 22464 92
+ 22453 5
= 285 22466
imp 22467 92
all 22468
imp 22469 92
imp 22470 92
imp 22465 22471
imp 22472 92
imp 22473 122
imp 22461 22474
all 22475
spec 5157 651 5178
spec 22476 130 22477
spec 22446 15918 22478
mp 22417 22479 3452
= 3464 653
imp 22481 92
all 22482
imp 22483 92
= 5832 879
imp 22485 92
all 22486
imp 22487 92
* 879 130
s 22489
= 7 22490
imp 22491 92
all 22492
imp 22493 92
* 1 22490
+ 22495 5
= 145 22496
imp 22497 92
all 22498
imp 22499 92
imp 22500 92
imp 22494 22501
imp 22502 92
= 850 22419
imp 22504 92
all 22505
imp 22506 92
+ 22424 848
= 145 22508
imp 22509 92
all 22510
imp 22511 92
imp 22512 92
imp 22507 22513
imp 22514 92
imp 22503 22515
imp 22488 22516
imp 5349 22315
all 22518
spec 22519 145 3452
spec 22517 1 22520
spec 110 651 3452
mp 22484 22521 22522
mp 22228 22523 3452
mp 22405 22480 22524
mp 22207 22390 22525
intro 22526
mp 22210 22252 22527
intro 22528
mp 22251 3452 22529
intro 22530
gen 22531
mp 22230 22244 22532
intro 22533
dne 22534
intro 22535
mp 998 3452 3452
intro 22537
intro 22538
mp 1000 3452 22539
intro 22540
dne 22541
mp 998 22536 22542
intro 22543
mp 886 3452 3452
intro 22545
intro 22546
mp 1000 3452 22547
intro 22548
dne 22549
mp 886 22544 22550
intro 22551
mp 1001 3452 3452
intro 22553
intro 22554
mp 1003 3452 22555
intro 22556
dne 22557
mp 1001 22552 22558
intro 22559
mp 265 3452 3452
intro 22561
intro 22562
mp 1003 3452 22563
intro 22564
dne 22565
mp 265 22560 22566
intro 22567
mp 1004 22568 3452
mp 22213 3452 22569
intro 22570
gen 22571
mp 1006 3452 22572
intro 22573
dne 22574
mp 22206 3452 22575
intro 22576
gen 22577
mp 1009 3452 22578
intro 22579
dne 22580
intro 22581
gen 22582
gen 22583
gen 22584
mp 1072 22205 22585
intro 22586
= 652 5001
imp 22588 92
all 22589
imp 22590 92
+ 5006 145
= 130 22592
imp 22593 92
all 22594
imp 22595 92
imp 22596 92
imp 22591 22597
imp 22598 92
imp 5014 5756
imp 22599 22600
all 5101
= 602 552
imp 22603 92
all 22604
imp 22605 92
imp 22606 92
imp 550 22607
imp 22608 92
= 602 707
imp 22610 92
all 22611
imp 22612 92
imp 22613 92
imp 706 22614
imp 22615 92
imp 22616 122
imp 22609 22617
all 22618
all 22619
all 22620
spec 720 5 3452
spec 22621 1 22622
spec 718 0 22623
spec 22602 17 22624
spec 22601 54 22625
mp 970 22626 3452
mp 265 22627 3452
intro 22628
mp 970 3452 3452
intro 22630
intro 22631
mp 972 3452 22632
intro 22633
dne 22634
mp 970 22629 22635
intro 22636
mp 958 3452 3452
intro 22638
intro 22639
mp 972 3452 22640
intro 22641
dne 22642
mp 958 22637 22643
intro 22644
mp 973 3452 3452
intro 22646
intro 22647
mp 975 3452 22648
intro 22649
dne 22650
mp 973 22645 22651
intro 22652
mp 975 3452 22563
intro 22654
dne 22655
mp 265 22653 22656
intro 22657
mp 976 22658 3452
mp 10205 3452 22659
intro 22660
gen 22661
mp 978 3452 22662
intro 22663
dne 22664
mp 9779 3452 22665
intro 22666
gen 22667
mp 981 3452 22668
intro 22669
dne 22670
intro 22671
gen 22672
gen 22673
mp 986 22587 22674
intro 22675
= 13716 17
spec 17373 62 3452
* 285 72
= 22679 1
* 14508 5
= 22681 1
= 22681 67
refl 13715
law 22684
subst 22683 1919 130 3452 22685
subst 22682 344 17 3452 22686
= 1 22681
* 285 73
= 14509 22689
* 14516 1
* 602 62
= 22691 22692
all 22693
spec 89 145 3452
spec 22694 5 22695
spec 22690 1 22696
subst 22688 13715 13716 22697 22685
subst 22680 13715 17 22687 22698
mp 22677 22678 22699
intro 22700
mp 17375 3452 22701
intro 22702
gen 22703
mp 347 3452 22704
intro 22705
dne 22706
mp 17341 3452 22707
intro 22708
gen 22709
mp 347 3452 22710
intro 22711
dne 22712
intro 22713
intro 22714
gen 22715
gen 22716
gen 22717
mp 939 22676 22718
intro 22719
imp 1010 92
all 22721
imp 22722 92
imp 924 22723
all 22724
imp 982 92
all 22726
imp 22727 92
ind 924
spec 22726 54 3452
mp 320 22730 9984
intro 22731
mp 22728 22729 22732
imp 19268 92
all 22734
imp 22735 92
spec 22734 1382 3452
s 14356
+ 22738 1
= 22739 10236
imp 22740 92
all 22741
imp 22742 92
+ 10241 14356
= 17 22744
imp 22745 92
all 22746
imp 22747 92
imp 22748 92
imp 22743 22749
imp 22750 92
imp 22751 92
imp 19257 22752
imp 22753 92
imp 22754 92
imp 265 22755
imp 22756 92
imp 22757 92
all 22758
imp 22759 92
imp 22760 92
all 22761
imp 22762 92
imp 1060 22763
s 16580
+ 22765 1
= 22766 892
imp 22767 92
all 22768
imp 22769 92
+ 897 16580
= 17 22771
imp 22772 92
all 22773
imp 22774 92
imp 22775 92
imp 22770 22776
imp 22777 92
imp 22778 92
imp 19279 22779
imp 22780 92
imp 22781 92
imp 265 22782
imp 22783 92
imp 22784 92
all 22785
imp 22786 92
imp 22787 92
all 22788
imp 22789 92
imp 1132 22790
all 22791
spec 920 17 3452
spec 22792 5 22793
spec 22764 1 22794
mp 878 22795 3452
mp 917 22737 22796
intro 22797
mp 22736 3452 22798
intro 22799
gen 22800
mp 923 3452 22801
intro 22802
dne 22803
intro 22804
gen 22805
mp 22725 22733 22806
gen 22807
mp 926 22720 22808
intro 22809
s 14370
+ 22811 1
= 22812 10236
imp 22813 92
all 22814
imp 22815 92
+ 10241 14370
= 17 22817
imp 22818 92
all 22819
imp 22820 92
imp 22821 92
imp 22816 22822
imp 22823 92
imp 22824 92
imp 19257 22825
imp 22826 92
imp 22827 92
imp 265 22828
imp 22829 92
imp 22830 92
all 22831
imp 22832 92
imp 22833 92
all 22834
imp 22835 92
s 14467
+ 22837 1
= 22838 10415
imp 22839 92
all 22840
imp 22841 92
+ 10420 14467
= 17 22843
imp 22844 92
all 22845
imp 22846 92
imp 22847 92
imp 22842 22848
imp 22849 92
imp 22850 92
imp 22022 22851
imp 22852 92
imp 22853 92
imp 265 22854
imp 22855 92
imp 22856 92
all 22857
imp 22858 92
imp 22859 92
all 22860
imp 22861 92
imp 5306 284
imp 5396 22863
all 22864
all 22865
imp 22866 92
imp 22850 22867
imp 22868 92
imp 22869 92
all 22870
imp 22871 92
imp 22872 92
all 22873
imp 618 284
imp 5485 22875
all 22876
all 22877
imp 22878 92
imp 18506 22879
imp 22880 92
imp 22881 92
all 22882
imp 22883 92
imp 22884 92
all 22885
imp 22886 92
= 813 782
imp 22888 92
all 22889
imp 22890 92
imp 22891 92
imp 779 22892
imp 22893 92
imp 22894 284
imp 773 22895
all 22896
all 22897
imp 22898 92
imp 769 22899
imp 22900 92
imp 22901 92
all 22902
imp 22903 92
imp 22904 92
all 22905
imp 22906 92
all 22907
all 22908
spec 805 5 3452
spec 22909 1 22910
spec 803 389 22911
spec 22887 2136 22912
* 602 780
s 22914
+ 22915 1
= 22916 18493
imp 22917 92
all 22918
imp 22919 92
+ 18498 22914
= 17 22921
imp 22922 92
all 22923
imp 22924 92
imp 22925 92
imp 22920 22926
imp 22927 92
imp 22928 92
imp 22097 22929
imp 22930 92
imp 22931 92
imp 265 22932
imp 22933 92
imp 22934 92
all 22935
imp 22936 92
imp 22937 92
all 22938
imp 22939 92
imp 5574 1530
all 22941
all 22942
* 609 813
s 22944
+ 22945 1
= 22946 20624
imp 22947 92
all 22948
imp 22949 92
+ 20629 22944
= 17 22951
imp 22952 92
all 22953
imp 22954 92
imp 22955 92
imp 22950 22956
imp 22957 92
imp 22958 92
imp 22943 22959
imp 22960 92
imp 22961 92
imp 265 22962
imp 22963 92
imp 22964 92
all 22965
imp 22966 92
imp 22967 92
all 22968
imp 22969 92
= 130 258
imp 22971 92
all 22972
imp 22973 92
imp 22974 92
imp 256 22975
imp 22976 92
= 285 1260
imp 22978 92
all 22979
imp 22980 92
imp 22981 92
imp 1259 22982
imp 22983 92
imp 22237 22984
imp 5485 22985
all 22986
all 22987
= 130 22921
imp 22989 92
all 22990
imp 22991 92
imp 22992 92
imp 22920 22993
imp 22994 92
imp 22995 92
imp 22988 22996
imp 22997 92
imp 22998 92
imp 22977 22999
imp 23000 92
imp 23001 92
all 23002
imp 23003 92
spec 22968 5 3452
spec 23002 1 3452
= 250 5074
imp 23007 92
all 23008
imp 23009 92
+ 5079 54
= 145 23011
imp 23012 92
all 23013
imp 23014 92
imp 23015 92
imp 23010 23016
imp 23017 92
= 322 879
imp 23019 92
all 23020
imp 23021 92
= 322 1299
imp 23023 92
all 23024
imp 23025 92
imp 5125 5014
imp 23026 23027
spec 22865 0 3452
spec 23028 54 23029
spec 326 285 3452
mp 23022 23030 23031
mp 23018 23032 3452
mp 265 3452 23033
* 289 285
s 23035
= 1105 23036
imp 23037 92
all 23038
imp 23039 92
* 1 23036
+ 23041 1103
= 602 23042
imp 23043 92
all 23044
imp 23045 92
imp 23046 92
imp 23040 23047
imp 23048 92
+ 289 1
= 23050 5392
imp 23051 92
all 23052
imp 23053 92
+ 22330 1
= 23055 5481
imp 23056 92
all 23057
imp 23058 92
* 22330 602
s 23060
= 7 23061
imp 23062 92
all 23063
imp 23064 92
* 1 23061
+ 23066 5
= 609 23067
imp 23068 92
all 23069
imp 23070 92
imp 23071 92
imp 23065 23072
imp 23073 92
* 22330 145
s 23075
= 7 23076
imp 23077 92
all 23078
imp 23079 92
* 1 23076
+ 23081 5
= 285 23082
imp 23083 92
all 23084
imp 23085 92
imp 23086 92
imp 23080 23087
imp 23088 92
imp 23074 23089
imp 23059 23090
imp 789 5306
imp 5574 23092
all 23093
spec 23094 6 3452
spec 23091 10464 23095
= 23055 6
imp 23097 92
all 23098
imp 23099 92
imp 5224 23100
spec 193 6 3452
spec 23101 609 23102
mp 1183 23103 3452
mp 23054 23096 23104
* 389 602
s 23106
= 7 23107
imp 23108 92
all 23109
imp 23110 92
* 1 23107
+ 23112 5
= 609 23113
imp 23114 92
all 23115
imp 23116 92
imp 23117 92
imp 23111 23118
imp 23119 92
= 1255 23061
imp 23121 92
all 23122
imp 23123 92
+ 23066 1253
= 609 23125
imp 23126 92
all 23127
imp 23128 92
imp 23129 92
imp 23124 23130
imp 23131 92
imp 23120 23132
imp 15554 23133
* 289 609
s 23135
= 1517 23136
imp 23137 92
all 23138
imp 23139 92
* 1 23136
+ 23141 1515
= 780 23142
imp 23143 92
all 23144
imp 23145 92
imp 23146 92
imp 23140 23147
imp 23148 92
imp 789 23149
imp 5601 23150
all 23151
spec 23152 5 3452
spec 23134 1 23153
mp 1183 23154 3452
all 23094
imp 5743 823
all 23157
all 23158
= 755 5481
imp 23160 92
all 23161
imp 23162 92
imp 714 23120
imp 23163 23164
imp 23159 23165
* 186 813
s 23167
= 7 23168
imp 23169 92
all 23170
imp 23171 92
* 1 23168
+ 23173 5
= 1252 23174
imp 23175 92
all 23176
imp 23177 92
imp 23178 92
imp 23172 23179
imp 23180 92
imp 23181 789
imp 5831 23182
all 23183
all 23184
imp 5306 789
imp 5574 23186
imp 23185 23187
all 23188
imp 3395 822
imp 601 23190
all 23191
all 23192
imp 618 822
imp 830 23194
imp 23193 23195
all 23196
all 23197
= 1252 611
imp 23199 92
all 23200
imp 23201 92
imp 23202 92
imp 608 23203
imp 23204 92
imp 3128 23205
imp 601 23206
all 23207
all 23208
= 780 733
imp 23210 92
all 23211
imp 23212 92
imp 23213 92
imp 731 23214
imp 23215 92
imp 23216 23181
imp 830 23217
imp 23209 23218
all 23219
all 23220
all 23221
imp 3562 618
imp 601 23223
all 23224
all 23225
imp 837 3395
imp 830 23227
imp 23226 23228
all 23229
all 23230
all 23231
all 23232
= 3104 815
imp 23234 92
all 23235
imp 23236 92
imp 23237 92
imp 812 23238
imp 23239 92
imp 23240 618
imp 601 23241
all 23242
all 23243
= 2242 611
imp 23245 92
all 23246
imp 23247 92
imp 23248 92
imp 608 23249
imp 23250 92
imp 837 23251
imp 830 23252
imp 23244 23253
all 23254
all 23255
all 23256
all 23257
all 23258
spec 846 285 3452
spec 23259 145 23260
spec 23233 130 23261
spec 23222 17 23262
spec 23198 1299 23263
spec 23189 5 23264
spec 23166 1 23265
mp 23156 23266 3452
mp 5396 23267 3452
mp 284 23268 3452
mp 5306 23155 23269
mp 23049 23105 23270
intro 23271
= 25 780
imp 23273 92
all 23274
imp 23275 92
spec 6273 609 6274
spec 6280 609 6281
mp 5396 23278 3452
mp 23276 23277 23279
mp 8699 23280 3452
mp 1183 23272 23281
mp 1117 3452 23282
intro 23283
* 17 1252
s 23285
+ 23286 1
s 6
* 23288 145
s 23289
= 23287 23290
imp 23291 92
all 23292
imp 23293 92
* 1 23290
+ 23295 23285
= 285 23296
imp 23297 92
all 23298
imp 23299 92
imp 23300 92
imp 23294 23301
imp 23302 92
subst 1690 5 609 3452 9803
* 8134 145
s 23305
= 1255 23306
imp 23307 92
all 23308
imp 23309 92
* 1 23306
+ 23311 1253
= 285 23312
imp 23313 92
all 23314
imp 23315 92
imp 23316 92
imp 23310 23317
imp 23318 92
* 5392 130
s 23320
= 7 23321
imp 23322 92
all 23323
imp 23324 92
* 1 23321
+ 23326 5
= 145 23327
imp 23328 92
all 23329
imp 23330 92
imp 23331 92
imp 23325 23332
imp 23333 92
= 5974 23321
imp 23335 92
all 23336
imp 23337 92
+ 23326 609
= 145 23339
imp 23340 92
all 23341
imp 23342 92
imp 23343 92
imp 23338 23344
imp 23345 92
* 5481 145
s 23347
= 6203 23348
imp 23349 92
all 23350
imp 23351 92
* 1 23348
+ 23353 780
= 285 23354
imp 23355 92
all 23356
imp 23357 92
imp 23358 92
imp 23352 23359
imp 23360 92
= 7 23348
imp 23362 92
all 23363
imp 23364 92
+ 23353 5
= 285 23366
imp 23367 92
all 23368
imp 23369 92
imp 23370 92
imp 23365 23371
imp 23372 92
imp 23373 6487
imp 23361 23374
* 5570 285
s 23376
= 187 23377
imp 23378 92
all 23379
imp 23380 92
* 1 23377
+ 23382 17
= 602 23383
imp 23384 92
all 23385
imp 23386 92
imp 23387 92
imp 23381 23388
imp 23389 92
= 7 23377
imp 23391 92
all 23392
imp 23393 92
+ 23382 5
= 602 23395
imp 23396 92
all 23397
imp 23398 92
imp 23399 92
imp 23394 23400
imp 23401 92
imp 23402 122
imp 23390 23403
all 23404
= 187 23107
imp 23406 92
all 23407
imp 23408 92
+ 23112 17
= 609 23410
imp 23411 92
all 23412
imp 23413 92
imp 23414 92
imp 23409 23415
imp 23416 92
imp 23120 122
imp 23417 23418
all 23419
all 23420
= 780 552
imp 23422 92
all 23423
imp 23424 92
imp 23425 92
imp 550 23426
imp 23427 92
= 780 707
imp 23429 92
all 23430
imp 23431 92
imp 23432 92
imp 706 23433
imp 23434 92
imp 23435 122
imp 23428 23436
all 23437
all 23438
all 23439
spec 720 130 3452
spec 23440 17 23441
spec 23421 609 23442
spec 23405 602 23443
spec 23375 1 23444
* 5392 285
s 23446
= 5974 23447
imp 23448 92
all 23449
imp 23450 92
* 1 23447
+ 23452 609
= 602 23453
imp 23454 92
all 23455
imp 23456 92
imp 23457 92
imp 23451 23458
imp 23459 92
= 6203 5392
imp 23461 92
all 23462
imp 23463 92
= 5944 5481
imp 23465 92
all 23466
imp 23467 92
* 5481 602
s 23469
= 7 23470
imp 23471 92
all 23472
imp 23473 92
* 1 23470
+ 23475 5
= 609 23476
imp 23477 92
all 23478
imp 23479 92
imp 23480 92
imp 23474 23481
imp 23482 92
imp 23483 23373
imp 23468 23484
spec 23094 609 3452
spec 23485 602 23486
spec 110 1299 3452
mp 23464 23487 23488
mp 23460 23489 3452
mp 23346 23445 23490
= 187 515
imp 23492 92
all 23493
imp 23494 92
* 1 515
+ 23496 17
= 285 23497
imp 23498 92
all 23499
imp 23500 92
imp 23501 92
imp 23495 23502
imp 23503 92
subst 23504 5 609 3452 3452
mp 23334 23491 23505
subst 23319 602 1 23506 3452
subst 23303 609 5 23304 23507
mp 1117 3452 23508
intro 23509
mp 8699 23284 23510
intro 23511
dne 23512
intro 23513
intro 23514
gen 23515
gen 23516
mp 22022 3452 23517
mp 22850 23518 3452
intro 23519
mp 22853 23034 23520
intro 23521
mp 22856 23006 23522
intro 23523
mp 23004 23005 23524
intro 23525
intro 23526
mp 22866 3452 3452
intro 23528
intro 23529
mp 22868 3452 23530
intro 23531
dne 23532
mp 22866 23527 23533
intro 23534
mp 22850 3452 3452
intro 23536
intro 23537
mp 22868 3452 23538
intro 23539
dne 23540
mp 22850 23535 23541
intro 23542
mp 22869 23543 3452
mp 22970 3452 23544
intro 23545
gen 23546
mp 22871 3452 23547
intro 23548
dne 23549
mp 22940 3452 23550
intro 23551
gen 23552
mp 22874 22913 23553
intro 23554
dne 23555
intro 23556
mp 769 3452 3452
intro 23558
intro 23559
mp 868 3452 23560
intro 23561
dne 23562
mp 769 23557 23563
intro 23564
mp 866 3452 3452
intro 23566
intro 23567
mp 868 3452 23568
intro 23569
dne 23570
mp 866 23565 23571
intro 23572
mp 869 3452 3452
intro 23574
intro 23575
mp 871 3452 23576
intro 23577
dne 23578
mp 869 23573 23579
intro 23580
mp 871 3452 22563
intro 23582
dne 23583
mp 265 23581 23584
intro 23585
mp 872 23586 3452
mp 22862 3452 23587
intro 23588
gen 23589
mp 874 3452 23590
intro 23591
dne 23592
mp 22836 3452 23593
intro 23594
gen 23595
mp 877 3452 23596
intro 23597
dne 23598
intro 23599
gen 23600
gen 23601
gen 23602
mp 921 22810 23603
intro 23604
* 389 609
s 23606
= 7 23607
imp 23608 92
all 23609
imp 23610 92
* 1 23607
+ 23612 5
= 780 23613
imp 23614 92
all 23615
imp 23616 92
imp 23617 92
imp 23611 23618
imp 23619 92
imp 23620 92
all 23621
imp 822 92
all 23623
imp 23624 92
= 1252 277
imp 23626 92
all 23627
imp 23628 92
imp 23629 92
imp 275 23630
imp 23631 92
imp 23632 92
all 23633
imp 23634 92
all 23635
spec 426 602 3452
spec 23636 285 23637
spec 23625 5 23638
= 187 23607
imp 23640 92
all 23641
imp 23642 92
+ 23612 17
= 780 23644
imp 23645 92
all 23646
imp 23647 92
imp 23648 92
imp 23643 23649
imp 23650 92
= 7 3309
imp 23652 92
all 23653
imp 23654 92
+ 3314 5
= 813 23656
imp 23657 92
all 23658
imp 23659 92
imp 23660 92
imp 23655 23661
imp 23662 92
* 651 602
s 23664
= 187 23665
imp 23666 92
all 23667
imp 23668 92
* 1 23665
+ 23670 17
= 609 23671
imp 23672 92
all 23673
imp 23674 92
imp 23675 92
imp 23669 23676
imp 23677 92
= 7 23665
imp 23679 92
all 23680
imp 23681 92
+ 23670 5
= 609 23683
imp 23684 92
all 23685
imp 23686 92
imp 23687 92
imp 23682 23688
imp 23689 92
imp 23690 122
imp 23678 23691
* 653 609
s 23693
= 187 23694
imp 23695 92
all 23696
imp 23697 92
* 1 23694
+ 23699 17
= 780 23700
imp 23701 92
all 23702
imp 23703 92
imp 23704 92
imp 23698 23705
imp 23706 92
= 7 23694
imp 23708 92
all 23709
imp 23710 92
+ 23699 5
= 780 23712
imp 23713 92
all 23714
imp 23715 92
imp 23716 92
imp 23711 23717
imp 23718 92
imp 23719 122
imp 23707 23720
all 23721
* 389 780
s 23723
= 187 23724
imp 23725 92
all 23726
imp 23727 92
* 1 23724
+ 23729 17
= 813 23730
imp 23731 92
all 23732
imp 23733 92
imp 23734 92
imp 23728 23735
imp 23736 92
= 7 23724
imp 23738 92
all 23739
imp 23740 92
+ 23729 5
= 813 23742
imp 23743 92
all 23744
imp 23745 92
imp 23746 92
imp 23741 23747
imp 23748 92
imp 23749 122
imp 23737 23750
all 23751
all 23752
= 1252 552
imp 23754 92
all 23755
imp 23756 92
imp 23757 92
imp 550 23758
imp 23759 92
= 1252 707
imp 23761 92
all 23762
imp 23763 92
imp 23764 92
imp 706 23765
imp 23766 92
imp 23767 122
imp 23760 23768
all 23769
all 23770
all 23771
spec 720 285 3452
spec 23772 145 23773
spec 23753 17 23774
spec 23722 1 23775
spec 23692 5 23776
= 755 145
imp 23778 92
all 23779
imp 23780 92
= 652 285
imp 23782 92
all 23783
imp 23784 92
imp 23663 23690
imp 23785 23786
imp 773 23182
all 23788
spec 23789 17 3452
spec 23787 1 23790
mp 23781 23791 3452
mp 23620 23792 3452
mp 5153 23777 23793
mp 5141 23794 3452
subst 23663 1 5 23795 3452
mp 23651 3452 23796
intro 23797
gen 23798
mp 23622 23639 23799
intro 23800
dne 23801
intro 23802
intro 23803
intro 23804
gen 23805
gen 23806
gen 23807
gen 23808
gen 23809
gen 23810
gen 23811
mp 847 23605 23812
intro 23813
imp 454 374
imp 335 23815
all 23816
+ 285 17
+ 23818 1
= 23819 5
imp 23820 92
all 23821
imp 23822 92
imp 23823 92
imp 23817 23824
imp 23825 92
imp 23826 92
imp 335 23827
imp 23828 92
imp 23829 92
all 23830
+ 602 130
+ 23832 1
= 23833 5
imp 23834 92
all 23835
imp 23836 92
imp 23837 92
imp 377 23838
imp 23839 92
imp 23840 92
imp 335 23841
imp 23842 92
imp 23843 92
all 23844
imp 23845 92
spec 387 131 3452
spec 23846 5 23847
imp 822 284
imp 1014 23849
all 23850
all 23851
imp 23852 92
imp 1084 23853
imp 23854 92
imp 23855 92
all 23856
imp 23857 92
imp 23858 92
all 23859
imp 23860 92
imp 789 740
imp 773 23862
all 23863
all 23864
imp 23865 92
all 23866
imp 19690 374
imp 335 23868
all 23869
imp 822 740
imp 1014 23871
all 23872
all 23873
imp 23874 92
all 23875
imp 23876 92
imp 15731 23877
imp 23870 23878
imp 335 23879
imp 23181 740
imp 601 23881
all 23882
all 23883
imp 23884 92
all 23885
imp 23886 92
imp 8313 23887
imp 377 23888
imp 335 23889
all 23890
= 1514 611
imp 23892 92
all 23893
imp 23894 92
imp 23895 92
imp 608 23896
imp 23897 92
imp 23898 740
imp 601 23899
all 23900
all 23901
imp 23902 92
all 23903
imp 23904 92
imp 8323 23905
imp 377 23906
imp 335 23907
all 23908
all 23909
spec 753 145 3452
spec 23910 130 23911
spec 23891 17 23912
spec 23880 1 23913
mp 335 23914 3452
mp 23817 23915 3452
= 1347 23818
imp 23917 92
all 23918
imp 23919 92
= 1506 23832
imp 23921 92
all 23922
imp 23923 92
imp 23837 15731
imp 23924 23925
imp 126 8313
imp 19741 23927
all 23928
spec 143 145 3452
spec 23929 17265 23930
spec 23926 1 23931
= 17265 17265
spec 23918 5 3452
refl 17265
law 23935
mp 23933 23934 23936
intro 23937
mp 23920 23932 23938
mp 23823 23939 3452
mp 17482 23916 23940
= 3464 1188
imp 23942 92
all 23943
imp 23944 92
+ 1193 285
= 17 23946
imp 23947 92
all 23948
imp 23949 92
imp 23950 92
imp 23945 23951
imp 23952 92
imp 23181 284
imp 1183 23954
all 23955
all 23956
imp 23957 92
imp 23953 23958
imp 23959 92
imp 23960 92
all 23961
imp 23962 92
imp 23963 92
all 23964
imp 23965 92
s 18917
= 652 23967
imp 23968 92
all 23969
imp 23970 92
* 1 23967
+ 23972 145
= 5 23973
imp 23974 92
all 23975
imp 23976 92
imp 23977 92
imp 23971 23978
imp 23979 92
= 145 5299
imp 23981 92
all 23982
imp 23983 92
imp 23984 92
imp 5297 23985
imp 23986 92
= 130 5299
imp 23988 92
all 23989
imp 23990 92
imp 23991 92
imp 5297 23992
imp 23993 92
imp 23987 23994
imp 1014 23995
all 23996
all 23997
imp 23998 92
imp 23980 23999
imp 24000 92
imp 24001 92
all 24002
imp 19690 506
imp 335 24004
all 24005
imp 15735 587
imp 335 24007
all 24008
* 879 145
s 24010
= 187 24011
imp 24012 92
all 24013
imp 24014 92
* 1 24011
+ 24016 17
= 5 24017
imp 24018 92
all 24019
imp 24020 92
imp 24021 92
imp 24015 24022
imp 24023 92
= 285 611
imp 24025 92
all 24026
imp 24027 92
imp 24028 92
imp 608 24029
imp 24030 92
imp 24031 625
imp 1183 24032
all 24033
all 24034
imp 24035 92
imp 24024 24036
imp 24037 92
imp 24038 92
all 24039
imp 24040 92
imp 370 24041
imp 24009 24042
imp 583 24043
imp 370 458
imp 335 24045
all 24046
= 5 5134
imp 24048 92
all 24049
imp 24050 92
imp 24051 92
imp 5132 24052
imp 24053 92
= 602 782
imp 24055 92
all 24056
imp 24057 92
imp 24058 92
imp 779 24059
imp 24060 92
= 130 782
imp 24062 92
all 24063
imp 24064 92
imp 24065 92
imp 779 24066
imp 24067 92
imp 24061 24068
imp 601 24069
all 24070
all 24071
imp 24072 92
imp 24054 24073
imp 24074 92
imp 24075 92
all 24076
imp 24077 92
imp 454 24078
imp 24047 24079
imp 450 24080
all 24081
spec 641 1 3452
spec 640 5 24083
spec 24082 130 24084
spec 24044 17 24085
mp 331 24086 3452
mp 24006 24087 3452
= 23833 17
imp 24089 92
all 24090
imp 24091 92
= 131 23832
imp 24093 92
all 24094
imp 24095 92
+ 609 145
= 146 24097
imp 24098 92
all 24099
imp 24100 92
+ 24097 1
= 24102 5
imp 24103 92
all 24104
imp 24105 92
imp 24106 725
imp 24101 24107
spec 19518 23818 19519
spec 24108 5 24109
+ 17 285
= 24111 23818
spec 24094 285 3452
spec 11593 285 11594
mp 24112 24113 24114
intro 24115
mp 24096 24110 24116
mp 24092 24117 3452
mp 135 24088 24118
imp 3395 284
imp 1295 24120
all 24121
all 24122
imp 24123 92
imp 8733 24124
imp 24125 92
imp 24126 92
all 24127
imp 24128 92
imp 24129 92
all 24130
imp 24131 92
spec 24130 1 3452
imp 822 23994
imp 1014 24134
all 24135
all 24136
imp 24137 92
imp 23980 24138
imp 24139 92
spec 23961 17 3452
mp 23980 3452 3452
= 285 23113
imp 24143 92
all 24144
imp 24145 92
imp 24146 92
imp 23111 24147
imp 24148 92
= 145 23113
imp 24150 92
all 24151
imp 24152 92
imp 24153 92
imp 23111 24154
imp 24155 92
imp 24149 24156
imp 15530 24157
= 285 782
imp 24159 92
all 24160
imp 24161 92
imp 24162 92
imp 779 24163
imp 24164 92
imp 24061 24165
imp 1295 24166
all 24167
spec 24168 5 3452
spec 24158 1 24169
mp 1014 24170 3452
* 389 813
s 24172
= 7 24173
imp 24174 92
all 24175
imp 24176 92
* 1 24173
+ 24178 5
= 1252 24179
imp 24180 92
all 24181
imp 24182 92
imp 24183 92
imp 24177 24184
imp 24185 92
imp 24186 24149
imp 15530 24187
imp 3395 24061
imp 1295 24189
all 24190
spec 24191 5 3452
spec 24188 1 24192
mp 1014 24193 3452
mp 822 24194 3452
mp 23987 24171 24195
intro 24196
intro 24197
gen 24198
gen 24199
mp 24137 24142 24200
intro 24201
mp 24140 24141 24202
intro 24203
mp 23963 24133 24204
intro 24205
intro 24206
mp 23998 3452 3452
intro 24208
intro 24209
mp 24000 3452 24210
intro 24211
dne 24212
mp 23998 24207 24213
intro 24214
intro 24142
intro 24216
mp 24000 3452 24217
intro 24218
dne 24219
mp 23980 24215 24220
intro 24221
mp 24001 24222 3452
mp 24132 3452 24223
intro 24224
gen 24225
mp 24003 24119 24226
intro 24227
dne 24228
mp 23966 3452 24229
intro 24230
gen 24231
mp 23867 23941 24232
intro 24233
dne 24234
intro 24235
mp 23823 3452 3452
intro 24237
intro 24238
mp 23825 3452 24239
intro 24240
dne 24241
mp 23823 24236 24242
intro 24243
mp 23817 3452 3452
intro 24245
intro 24246
mp 23825 3452 24247
intro 24248
dne 24249
mp 23817 24244 24250
intro 24251
mp 23826 3452 3452
intro 24253
intro 24254
mp 23828 3452 24255
intro 24256
dne 24257
mp 23826 24252 24258
intro 24259
mp 335 3452 3452
intro 24261
intro 24262
mp 23828 3452 24263
intro 24264
dne 24265
mp 335 24260 24266
intro 24267
mp 23829 24268 3452
mp 23861 3452 24269
intro 24270
gen 24271
mp 23831 23848 24272
intro 24273
dne 24274
gen 24275
gen 24276
gen 24277
gen 24278
mp 806 23814 24279
intro 24280
imp 789 23994
imp 2070 24282
all 24283
all 24284
imp 24285 92
all 24286
imp 24287 92
imp 370 24288
all 24289
spec 24289 5 3452
mp 14714 24291 14740
intro 24292
= 187 651
imp 24294 92
all 24295
imp 24296 92
imp 24297 24282
all 24298
all 24299
imp 24300 92
all 24301
imp 24302 92
imp 513 24303
imp 24289 24304
all 24305
imp 269 741
all 24307
all 24308
imp 24309 92
all 24310
imp 24311 92
imp 5216 24312
ind 24289
= 0 277
imp 24315 92
all 24316
imp 24317 92
imp 24318 92
imp 275 24319
imp 24320 92
imp 5306 24321
imp 269 24322
all 24323
all 24324
spec 24310 0 3452
gen 5248
gen 24327
mp 24325 24326 24328
intro 24329
intro 24330
mp 24313 24314 24331
mp 370 3452 3452
= 187 653
imp 24334 92
all 24335
imp 24336 92
imp 822 625
imp 24337 24338
all 24339
all 24340
imp 24341 92
all 24342
imp 24343 92
imp 23120 92
all 24345
imp 789 92
all 24347
imp 24348 92
= 813 277
imp 24350 92
all 24351
imp 24352 92
imp 24353 92
imp 275 24354
imp 24355 92
imp 24356 92
all 24357
imp 24358 92
all 24359
spec 426 285 3452
spec 24360 145 24361
spec 24349 5 24362
imp 23181 24068
imp 883 24364
all 24365
all 24366
imp 24367 92
all 24368
imp 24369 92
= 5 3061
imp 24371 92
all 24372
imp 24373 92
imp 24374 92
imp 3059 24375
imp 24376 92
imp 24165 24068
imp 773 24378
all 24379
all 24380
imp 24381 92
imp 24377 24382
imp 24383 92
imp 24384 92
all 24385
imp 19690 2121
imp 335 24387
all 24388
s 10489
= 187 24390
imp 24391 92
all 24392
imp 24393 92
* 1 24390
+ 24395 17
= 5 24396
imp 24397 92
all 24398
imp 24399 92
imp 24400 92
imp 24394 24401
imp 24402 92
= 602 815
imp 24404 92
all 24405
imp 24406 92
imp 24407 92
imp 812 24408
imp 24409 92
= 130 815
imp 24411 92
all 24412
imp 24413 92
imp 24414 92
imp 812 24415
imp 24416 92
imp 24410 24417
imp 1014 24418
all 24419
all 24420
imp 24421 92
imp 24403 24422
imp 24423 92
imp 24424 92
all 24425
imp 24426 92
imp 19690 24427
imp 24389 24428
imp 5638 24429
imp 370 2507
imp 335 24431
all 24432
= 5 23644
imp 24434 92
all 24435
imp 24436 92
imp 24437 92
imp 23643 24438
imp 24439 92
= 609 23174
imp 24441 92
all 24442
imp 24443 92
imp 24444 92
imp 23172 24445
imp 24446 92
= 130 23174
imp 24448 92
all 24449
imp 24450 92
imp 24451 92
imp 23172 24452
imp 24453 92
imp 24447 24454
imp 601 24455
all 24456
all 24457
imp 24458 92
imp 24440 24459
imp 24460 92
imp 24461 92
all 24462
imp 24463 92
imp 15735 24464
imp 24433 24465
imp 14915 24466
all 24467
= 780 611
imp 24469 92
all 24470
imp 24471 92
imp 24472 92
imp 608 24473
imp 24474 92
imp 24475 625
imp 601 24476
all 24477
all 24478
imp 24479 92
imp 597 24480
imp 24481 92
imp 24482 92
all 24483
imp 24484 92
imp 370 24485
imp 590 24486
imp 583 24487
all 24488
all 24489
spec 641 5 3452
spec 24490 130 24491
spec 24468 17 24492
spec 24430 1 24493
mp 450 24494 3452
= 8 609
imp 24496 92
all 24497
imp 24498 92
imp 24499 2121
imp 335 24500
spec 24501 1 3452
mp 335 24502 3452
= 146 602
imp 24504 92
all 24505
imp 24506 92
imp 17482 126
imp 14820 24508
spec 143 1 3452
spec 142 130 24510
spec 24509 285 24511
mp 454 24512 3452
mp 24507 24513 3452
mp 15735 24503 24514
intro 24515
intro 24516
gen 24517
mp 461 24495 24518
= 2235 145
imp 24520 92
all 24521
imp 24522 92
imp 8323 126
imp 23276 24524
spec 142 602 24510
spec 24525 130 24526
= 8 780
imp 24528 92
all 24529
imp 24530 92
imp 2987 24531
= 8 813
imp 24533 92
all 24534
imp 24535 92
imp 822 24536
all 24537
= 8 1252
imp 24539 92
all 24540
imp 24541 92
imp 23632 24542
all 24543
all 24544
spec 646 602 3452
spec 24545 285 24546
spec 24538 17 24547
spec 24532 1 24548
mp 23120 24549 3452
mp 24499 24527 24550
mp 24523 24551 3452
mp 454 24519 24552
imp 3395 24417
imp 5349 24554
all 24555
all 24556
imp 24557 92
all 24558
imp 24559 92
spec 24558 1 3452
= 5 285
imp 24562 92
= 755 609
imp 24564 92
all 24565
imp 24566 92
= 602 23742
imp 24568 92
all 24569
imp 24570 92
imp 24571 92
imp 23741 24572
imp 24573 92
= 145 23742
imp 24575 92
all 24576
imp 24577 92
imp 24578 92
imp 23741 24579
imp 24580 92
imp 24574 24581
imp 24567 24582
= 285 23174
imp 24584 92
all 24585
imp 24586 92
imp 24587 92
imp 23172 24588
imp 24589 92
imp 24447 24590
imp 1183 24591
all 24592
spec 24593 5 3452
spec 24583 1 24594
mp 773 24595 3452
* 389 1252
s 24597
= 7 24598
imp 24599 92
all 24600
imp 24601 92
* 1 24598
+ 24603 5
= 1514 24604
imp 24605 92
all 24606
imp 24607 92
imp 24608 92
imp 24602 24609
imp 24610 92
imp 24611 24574
imp 24567 24612
imp 3128 24447
imp 1183 24614
all 24615
spec 24616 5 3452
spec 24613 1 24617
mp 773 24618 3452
mp 23181 24619 3452
mp 24165 24596 24620
intro 24621
spec 6273 285 6274
spec 6280 285 6281
mp 883 24624 3452
mp 14825 24623 24625
mp 24563 24626 3452
mp 773 24622 24627
mp 24068 3452 24628
intro 24629
* 6 780
s 24631
= 187 24632
imp 24633 92
all 24634
imp 24635 92
* 1 24632
+ 24637 17
= 145 24638
imp 24639 92
all 24640
imp 24641 92
imp 24642 92
imp 24636 24643
imp 24644 92
subst 1690 5 285 3452 9803
= 145 8264
imp 24647 92
all 24648
imp 24649 92
imp 24650 92
imp 8263 24651
imp 24652 92
= 652 5510
imp 24654 92
all 24655
imp 24656 92
+ 5515 145
= 1252 24658
imp 24659 92
all 24660
imp 24661 92
imp 24662 92
imp 24657 24663
imp 24664 92
= 3464 7996
imp 24666 92
all 24667
imp 24668 92
+ 8001 285
= 1514 24670
imp 24671 92
all 24672
imp 24673 92
imp 24674 92
imp 24669 24675
imp 24676 92
imp 8440 5845
imp 24677 24678
= 187 8050
imp 24680 92
all 24681
imp 24682 92
+ 8055 17
= 2242 24684
imp 24685 92
all 24686
imp 24687 92
imp 24688 92
imp 24683 24689
imp 24690 92
imp 8492 122
imp 24691 24692
all 24693
* 389 2242
s 24695
= 187 24696
imp 24697 92
all 24698
imp 24699 92
* 1 24696
+ 24701 17
= 2938 24702
imp 24703 92
all 24704
imp 24705 92
imp 24706 92
imp 24700 24707
imp 24708 92
= 7 24696
imp 24710 92
all 24711
imp 24712 92
+ 24701 5
= 2938 24714
imp 24715 92
all 24716
imp 24717 92
imp 24718 92
imp 24713 24719
imp 24720 92
imp 24721 122
imp 24709 24722
all 24723
all 24724
= 3104 552
imp 24726 92
all 24727
imp 24728 92
imp 24729 92
imp 550 24730
imp 24731 92
= 3104 707
imp 24733 92
all 24734
imp 24735 92
imp 24736 92
imp 706 24737
imp 24738 92
imp 24739 122
imp 24732 24740
all 24741
all 24742
all 24743
spec 720 813 3452
spec 24744 780 24745
spec 24725 285 24746
spec 24694 130 24747
spec 24679 1 24748
mp 24665 24749 3452
mp 5523 24750 3452
subst 24653 130 1 24751 3452
intro 24752
* 6 1252
s 24754
= 187 24755
imp 24756 92
all 24757
imp 24758 92
* 1 24755
+ 24760 17
= 1514 24761
imp 24762 92
all 24763
imp 24764 92
imp 24765 92
imp 24759 24766
imp 24767 92
refl 285
law 24769
subst 2508 285 5 24646 24770
subst 24768 5 285 24771 3452
mp 5523 24753 24772
subst 24645 285 5 24646 24773
mp 24068 3452 24774
intro 24775
mp 24563 24630 24776
intro 24777
dne 24778
intro 24779
intro 24780
gen 24781
gen 24782
mp 24367 24561 24783
intro 24784
intro 24785
mp 24381 3452 3452
intro 24787
intro 24788
mp 24383 3452 24789
intro 24790
dne 24791
mp 24381 24786 24792
intro 24793
mp 24377 3452 3452
intro 24795
intro 24796
mp 24383 3452 24797
intro 24798
dne 24799
mp 24377 24794 24800
intro 24801
mp 24384 24802 3452
mp 24560 3452 24803
intro 24804
gen 24805
mp 24386 24553 24806
intro 24807
dne 24808
mp 24370 3452 24809
intro 24810
gen 24811
mp 24346 24363 24812
intro 24813
dne 24814
mp 24344 3452 24815
intro 24816
gen 24817
mp 24287 24333 24818
intro 24819
dne 24820
intro 24821
= 25 186
imp 24823 92
all 24824
imp 24825 92
imp 204 126
imp 24826 24827
spec 142 211 24510
spec 24828 17 24829
spec 120 1 3452
mp 120 24830 24831
mp 513 24832 3452
mp 370 24822 24833
intro 24834
intro 24835
gen 24836
mp 24306 24332 24837
mp 24290 24293 24838
intro 24839
intro 24840
intro 24841
gen 24842
gen 24843
gen 24844
gen 24845
mp 754 24281 24846
intro 24847
+ 560 5
= 24849 285
imp 24850 92
all 24851
imp 24852 92
imp 24853 92
imp 706 24854
imp 24855 92
+ 560 17
= 24857 285
imp 24858 92
all 24859
imp 24860 92
imp 24861 92
imp 550 24862
imp 24863 92
= 755 3055
imp 24865 92
all 24866
imp 24867 92
* 3055 1
+ 24869 130
= 24870 602
imp 24871 92
all 24872
imp 24873 92
imp 24874 92
imp 24868 24875
imp 24876 92
= 7 3055
imp 24878 92
all 24879
imp 24880 92
+ 24869 5
= 24882 602
imp 24883 92
all 24884
imp 24885 92
imp 24886 92
imp 24881 24887
imp 24888 92
imp 24889 2028
imp 24877 24890
* 24390 1
+ 24892 17
= 24893 609
imp 24894 92
all 24895
imp 24896 92
imp 24897 92
imp 24394 24898
imp 24899 92
= 7 24390
imp 24901 92
all 24902
imp 24903 92
+ 24892 5
= 24905 609
imp 24906 92
all 24907
imp 24908 92
imp 24909 92
imp 24904 24910
imp 24911 92
imp 24912 122
imp 24900 24913
all 24914
= 677 780
imp 24916 92
all 24917
imp 24918 92
imp 24919 92
imp 676 24920
imp 24921 92
= 395 780
imp 24923 92
all 24924
imp 24925 92
imp 24926 92
imp 393 24927
imp 24928 92
imp 24929 122
imp 24922 24930
all 24931
all 24932
spec 696 145 3452
spec 24933 270 24934
spec 24915 5 24935
spec 24891 1 24936
+ 3060 5
= 602 24938
imp 24939 92
all 24940
imp 24941 92
imp 24942 92
imp 24881 24943
imp 24944 92
imp 24945 24889
* 604 1
+ 24947 5
= 24948 609
imp 24949 92
all 24950
imp 24951 92
imp 24952 92
imp 608 24953
imp 24954 92
imp 618 24955
all 24956
= 409 780
imp 24958 92
all 24959
imp 24960 92
imp 24961 92
imp 275 24962
imp 24963 92
imp 3907 24964
all 24965
all 24966
spec 701 145 3452
spec 24967 130 24968
spec 24957 17 24969
spec 24946 5 24970
mp 559 24971 3452
mp 24864 24937 24972
spec 24946 1 24970
mp 714 24974 3452
mp 24856 24973 24975
intro 24976
intro 24977
gen 24978
gen 24979
gen 24980
gen 24981
gen 24982
mp 721 24848 24983
intro 24984
mp 275 3452 3452
intro 24986
intro 24987
mp 283 3452 24988
intro 24989
dne 24990
mp 275 3452 24991
mp 281 3452 3452
intro 24993
intro 24994
mp 283 3452 24995
intro 24996
dne 24997
spec 24859 1 3452
* 518 5
+ 25000 17
= 25001 1
subst 2598 145 277 3452 5627
= 25001 42
= 560 551
spec 69 271 3452
spec 25005 1 25006
refl 409
law 25008
subst 25004 408 276 25007 25009
subst 25002 277 145 25003 25010
mp 410 24999 25011
intro 25012
mp 24861 3452 25013
intro 25014
gen 25015
mp 280 24998 25016
intro 25017
dne 25018
mp 413 24992 25019
intro 25020
intro 25021
gen 25022
gen 25023
gen 25024
gen 25025
mp 702 24985 25026
intro 25027
imp 663 92
all 25029
+ 658 17
= 659 25031
= 15851 5923
imp 25033 9310
spec 15856 17 15857
spec 25034 658 25035
+ 22214 145
= 25037 1
* 653 1
+ 25039 130
+ 22214 130
= 25040 25041
= 755 653
imp 25043 92
all 25044
imp 25045 92
= 652 879
imp 25047 92
all 25048
imp 25049 92
+ 1034 130
= 25051 602
+ 25039 145
= 25053 602
imp 25054 222
imp 25052 25055
imp 25050 25056
= 3464 1299
imp 25058 92
all 25059
imp 25060 92
+ 1187 145
= 25062 609
* 879 1
+ 25064 285
= 25065 609
imp 25066 222
imp 25063 25067
imp 25061 25068
all 25069
= 5832 5392
imp 25071 92
all 25072
imp 25073 92
+ 1300 285
= 25075 780
* 1299 1
+ 25077 17
= 25078 780
imp 25079 222
imp 25076 25080
imp 25074 25081
all 25082
all 25083
= 652 5481
imp 25085 92
all 25086
imp 25087 92
+ 6970 130
= 25089 813
* 5392 1
+ 25091 17
= 25092 813
imp 25093 222
imp 25090 25094
imp 25088 25095
all 25096
all 25097
all 25098
all 15786
spec 671 285 3452
spec 25100 145 25101
spec 25099 17 25102
spec 25084 130 25103
spec 25070 1 25104
spec 25057 5 25105
mp 25046 25106 3452
mp 663 25107 3452
mp 660 25108 3452
mp 126 19432 25109
= 3464 879
imp 25111 92
all 25112
imp 25113 92
= 25037 602
= 25040 602
imp 25116 370
imp 25115 25117
imp 25114 25118
= 5832 1299
imp 25120 92
all 25121
imp 25122 92
+ 1187 285
= 25124 609
+ 25064 145
= 25126 609
imp 25127 222
imp 25125 25128
imp 25123 25129
all 25130
= 5974 5392
imp 25132 92
all 25133
imp 25134 92
+ 1300 602
= 25136 780
imp 25137 25080
imp 25135 25138
all 25139
all 25140
spec 25099 130 25102
spec 25141 17 25142
spec 25131 5 25143
spec 25119 1 25144
mp 657 25145 3452
mp 660 25146 3452
mp 663 25147 3452
mp 222 25110 25148
subst 1690 5 1 25149 9803
subst 2758 1 5 25150 5185
refl 25031
law 25152
subst 25042 5 1 25151 25153
= 1 25051
refl 662
law 25156
subst 25155 662 285 3452 25157
subst 6002 662 25031 25154 25158
subst 25038 285 25031 25159 3452
mp 25032 25036 25160
mp 3032 3452 25161
intro 25162
gen 25163
mp 25030 3452 25164
intro 25165
dne 25166
mp 37 3452 25167
intro 25168
gen 25169
mp 680 3452 25170
intro 25171
dne 25172
intro 25173
mp 688 3452 3452
intro 25175
intro 25176
mp 690 3452 25177
intro 25178
dne 25179
mp 688 25174 25180
intro 25181
mp 393 3452 3452
intro 25183
intro 25184
mp 690 3452 25185
intro 25186
dne 25187
mp 393 25182 25188
intro 25189
mp 691 25190 3452
intro 25191
mp 681 3452 3452
intro 25193
intro 25194
mp 683 3452 25195
intro 25196
dne 25197
mp 681 25192 25198
intro 25199
intro 17915
intro 25201
mp 683 3452 25202
intro 25203
dne 25204
mp 676 25200 25205
intro 25206
mp 684 25207 3452
intro 25208
intro 25209
gen 25210
gen 25211
gen 25212
gen 25213
mp 697 25028 25214
intro 25215
s 25037
+ 25217 1
= 25218 25037
imp 25219 92
all 25220
imp 25221 92
spec 199 659 3452
+ 25051 1
= 25224 25037
imp 25225 92
all 25226
imp 25227 92
= 25218 25051
imp 25229 92
all 25230
imp 25231 92
+ 22489 285
s 25233
+ 25234 1
+ 19199 145
= 25235 25236
imp 25237 92
all 25238
imp 25239 92
+ 25236 1
= 25241 5
imp 25242 92
all 25243
imp 25244 92
= 25235 5
imp 25246 92
all 25247
imp 25248 92
imp 25245 25249
imp 25240 25250
* 1299 145
+ 25252 602
s 25253
+ 25254 1
= 25255 17
imp 25256 92
all 25257
imp 25258 92
= 25255 5
imp 25260 92
all 25261
imp 25262 92
imp 126 25263
imp 25259 25264
all 25265
s 659
spec 143 25267 3452
spec 25266 662 25268
spec 25251 659 25269
+ 22214 653
+ 25271 1
= 25272 25051
imp 25273 92
all 25274
imp 25275 92
= 25218 25271
imp 25277 92
all 25278
imp 25279 92
+ 22489 879
= 25235 25281
imp 25282 92
all 25283
imp 25284 92
+ 25281 1
= 25286 5
imp 25287 92
all 25288
imp 25289 92
imp 25290 25249
imp 25285 25291
+ 658 651
spec 25266 25293 25268
spec 25292 662 25294
+ 22214 651
+ 25296 1
= 25297 25271
imp 25298 92
all 25299
imp 25300 92
= 25218 25296
imp 25302 92
all 25303
imp 25304 92
+ 22489 653
= 25235 25306
imp 25307 92
all 25308
imp 25309 92
+ 25306 1
= 25311 5
imp 25312 92
all 25313
imp 25314 92
imp 25315 25249
imp 25310 25316
+ 658 389
spec 25266 25318 25268
spec 25317 25293 25319
= 25267 25318
= 25217 1
imp 25322 25249
spec 128 25267 3452
spec 25323 25318 25324
= 1 25296
addS 658 130
law 25327
refl 25318
law 25329
subst 25326 25318 25267 25328 25330
mp 25321 25325 25331
mp 25305 25320 25332
+ 22214 1
= 25334 22214
imp 25335 92
all 25336
imp 25337 92
+ 22489 1
= 25339 22489
imp 25340 92
all 25341
imp 25342 92
+ 22489 5
= 25311 25344
imp 25345 92
all 25346
imp 25347 92
imp 15917 25348
imp 25343 25349
+ 25252 1
= 25351 25252
imp 25352 92
all 25353
imp 25354 92
+ 25252 17
+ 25356 1
+ 25252 5
= 25357 25358
imp 25359 92
all 25360
imp 25361 92
imp 126 25362
imp 25355 25363
all 25364
+ 23446 1
= 25366 130
imp 25367 92
all 25368
imp 25369 92
+ 23446 17
+ 25371 1
= 25372 153
imp 25373 92
all 25374
imp 25375 92
imp 126 25376
imp 25370 25377
all 25378
all 25379
spec 162 658 3452
spec 25380 658 25381
spec 25365 389 25382
spec 25350 651 25383
spec 110 658 3452
mp 25338 25384 25385
mp 657 25386 3452
mp 25301 25333 25387
mp 25280 25295 25388
+ 1034 1
= 25390 25051
imp 25391 92
all 25392
imp 25393 92
= 25272 1034
imp 25395 92
all 25396
imp 25397 92
= 25286 19199
imp 25399 92
all 25400
imp 25401 92
= 19200 5
imp 25403 92
all 25404
imp 25405 92
imp 25406 25290
imp 25402 25407
+ 25252 1299
+ 25409 1
= 25410 17
imp 25411 92
all 25412
imp 25413 92
= 25410 5
imp 25415 92
all 25416
imp 25417 92
imp 126 25418
imp 25414 25419
all 25420
spec 143 25293 3452
spec 25421 661 25422
spec 25408 662 25423
* 653 186
+ 25425 1
= 25426 1034
imp 25427 92
all 25428
imp 25429 92
= 25272 25425
imp 25431 92
all 25432
imp 25433 92
* 879 389
= 25286 25435
imp 25436 92
all 25437
imp 25438 92
+ 25435 1
= 25440 5
imp 25441 92
all 25442
imp 25443 92
imp 25444 25290
imp 25439 25445
* 651 6
spec 25421 25447 25422
spec 25446 661 25448
= 25293 25447
= 25271 1
imp 25451 25290
spec 128 25293 3452
spec 25452 25447 25453
= 1 25425
mulS 651 5
law 25456
refl 25447
law 25458
subst 25455 25447 25293 25457 25459
mp 25450 25454 25460
mp 25434 25449 25461
= 25440 1187
imp 25463 92
all 25464
imp 25465 92
imp 5224 25466
imp 22488 25467
= 5974 1299
imp 25469 92
all 25470
imp 25471 92
= 19213 1300
imp 25473 92
all 25474
imp 25475 92
imp 126 25476
imp 25472 25477
all 25478
= 6203 130
imp 25480 92
all 25481
imp 25482 92
* 5392 17
+ 25484 1
= 25485 166
imp 25486 92
all 25487
imp 25488 92
imp 126 25489
imp 25483 25490
all 25491
all 25492
spec 175 651 3452
spec 25493 651 25494
spec 25479 6 25495
spec 25468 1 25496
mp 22484 25497 22522
mp 204 25498 3452
mp 25430 25462 25499
mp 25398 25424 25500
= 662 662
spec 25392 17 3452
mp 25502 25503 25157
intro 25504
mp 25394 25501 25505
mp 25276 25389 25506
mp 25232 25270 25507
= 662 659
= 25051 1
imp 25510 25245
spec 128 662 3452
spec 25511 659 25512
= 1 25037
refl 659
law 25515
subst 25514 659 285 3452 25516
subst 25510 285 659 25517 3452
mp 25509 25513 25518
mp 25228 25508 25519
mp 25222 25223 25520
intro 25521
imp 222 92
spec 649 1 3452
spec 648 5 25524
mp 25523 25525 3452
mp 204 25522 25526
intro 25527
dne 25528
intro 25529
intro 25530
intro 25531
gen 25532
gen 25533
gen 25534
gen 25535
gen 25536
gen 25537
mp 672 25216 25538
intro 25539
imp 2758 92
spec 228 1 3452
spec 227 5 25542
mp 222 25543 17628
imp 2028 139
spec 128 5 3452
spec 25545 1 25546
subst 2758 1 5 3452 5185
mp 122 25547 25548
mp 126 3452 25549
intro 25550
mp 25541 25544 25551
intro 25552
gen 25553
gen 25554
mp 650 25540 25555
intro 25556
+ 5 276
= 25558 145
spec 14818 276 3452
* 5 518
+ 17 25561
= 25562 1
spec 15351 276 15352
subst 25563 277 145 25003 25564
mp 25559 25560 25565
intro 25566
mp 14820 3452 25567
intro 25568
gen 25569
mp 280 24998 25570
intro 25571
dne 25572
intro 25573
gen 25574
gen 25575
gen 25576
gen 25577
mp 647 25557 25578
intro 25579
s 15810
* 25581 1
* 3055 17
s 25583
= 25582 25584
imp 25585 92
all 25586
imp 25587 92
imp 1981 25588
all 25589
imp 25590 92
all 25591
imp 222 458
imp 335 25593
all 25594
* 6 602
s 25596
* 25597 1
* 23107 17
s 25599
= 25598 25600
imp 25601 92
all 25602
imp 25603 92
imp 513 25604
all 25605
imp 25606 92
all 25607
imp 25608 92
imp 25595 25609
imp 450 25610
spec 532 17 3452
spec 25611 5 25612
mp 583 25613 3452
mp 590 25614 3452
+ 3060 130
= 5 25616
imp 25617 92
all 25618
imp 25619 92
imp 25620 92
imp 24868 25621
imp 25622 92
imp 789 24068
imp 773 25624
all 25625
all 25626
imp 25627 92
imp 25623 25628
imp 25629 92
imp 25630 92
all 25631
imp 25632 92
s 25000
* 517 285
+ 25635 17
* 25634 25636
+ 285 25637
= 25638 552
imp 25639 92
all 25640
imp 25641 92
imp 25642 92
imp 550 25643
imp 25644 92
* 24390 130
s 25646
* 10489 609
+ 25648 145
* 25647 25649
+ 609 25650
= 25651 611
imp 25652 92
all 25653
imp 25654 92
imp 25655 92
imp 608 25656
imp 25657 92
imp 618 25658
imp 601 25659
all 25660
all 25661
imp 25662 92
imp 25645 25663
imp 25664 92
s 408
* 270 145
+ 25667 5
* 25666 25668
+ 145 25669
spec 25631 25670 3452
= 25 517
imp 25672 92
all 25673
imp 25674 92
imp 139 6279
spec 193 5 3452
spec 25676 270 25677
= 146 517
imp 25679 92
all 25680
imp 25681 92
imp 17482 139
imp 15723 25683
imp 126 725
imp 1332 25685
all 25686
spec 143 5 3452
spec 25687 130 25688
spec 25684 270 25689
mp 14734 25690 3452
+ 3281 1
= 25692 517
imp 25693 92
all 25694
imp 25695 92
= 146 3281
imp 25697 92
all 25698
imp 25699 92
= 1347 10502
imp 25701 92
all 25702
imp 25703 92
+ 10502 1
= 25705 5
imp 25706 92
all 25707
imp 25708 92
imp 25709 17482
imp 25704 25710
imp 126 15731
imp 19723 25712
all 25713
spec 143 130 3452
spec 25714 5073 25715
spec 25711 270 25716
= 130 5073
spec 17503 5073 17504
= 1 3281
spec 59 130 3452
refl 5073
law 25722
subst 25720 5073 130 25721 25723
mp 25718 25719 25724
mp 25700 25717 25725
= 146 145
imp 25727 92
all 25728
imp 25729 92
= 25705 658
imp 25731 92
all 25732
imp 25733 92
imp 17482 25734
imp 15684 25735
= 322 653
imp 25737 92
all 25738
imp 25739 92
+ 5000 1
= 25741 1034
imp 25742 92
all 25743
imp 25744 92
imp 126 25745
imp 25740 25746
all 25747
= 25741 166
imp 25749 92
all 25750
imp 25751 92
imp 126 25752
imp 583 25753
all 25754
all 25755
spec 175 54 3452
spec 25756 186 25757
spec 25748 130 25758
spec 25736 130 25759
spec 326 17 3452
mp 15680 25760 25761
spec 110 130 3452
mp 25730 25762 25763
mp 25696 25726 25764
mp 25682 25691 25765
mp 25675 25678 25766
mp 550 3452 25767
* 1 25668
+ 25769 145
* 25770 271
+ 25771 5
= 25670 25772
spec 25640 25770 3452
s 560
* 25775 25636
+ 285 25776
* 1 25636
+ 25778 285
* 25779 518
+ 25780 17
= 25777 25781
s 24869
* 3054 602
+ 25784 5
* 25783 25785
+ 602 25786
* 1 25785
+ 25788 602
* 25789 3055
+ 25790 5
= 25787 25791
all 25792
s 24892
* 10489 17
+ 25795 5
* 25794 25796
+ 17 25797
* 1 25796
+ 25799 17
* 25800 24390
+ 25801 5
= 25798 25802
all 25803
all 25804
spec 545 270 3452
spec 25805 145 25806
spec 25793 5 25807
spec 25782 1 25808
mp 25773 25774 25809
intro 25810
mp 25642 25768 25811
intro 25812
mp 25645 3452 25813
= 24947 25650
imp 25815 92
all 25816
imp 25817 92
* 23607 1
= 25819 5
imp 25820 92
all 25821
imp 25822 92
+ 780 5
= 25824 23644
imp 25825 92
all 25826
imp 25827 92
imp 25828 92
imp 23643 25829
imp 25830 92
imp 25823 25831
imp 23651 25832
+ 25784 130
* 25584 25834
* 3309 1
= 25836 5
imp 25837 92
all 25838
imp 25839 92
+ 813 5
= 25841 3315
imp 25842 92
all 25843
imp 25844 92
imp 25845 92
imp 3313 25846
imp 25847 92
imp 25840 25848
imp 3322 25849
all 25850
= 187 24173
imp 25852 92
all 25853
imp 25854 92
+ 24178 17
= 1252 25856
imp 25857 92
all 25858
imp 25859 92
imp 25860 92
imp 25855 25861
imp 25862 92
* 24173 1
= 25864 5
imp 25865 92
all 25866
imp 25867 92
+ 1252 5
= 25869 25856
imp 25870 92
all 25871
imp 25872 92
imp 25873 92
imp 25855 25874
imp 25875 92
imp 25868 25876
imp 25863 25877
all 25878
all 25879
= 1514 552
imp 25881 92
all 25882
imp 25883 92
imp 25884 92
imp 550 25885
imp 25886 92
+ 1514 5
= 25888 552
imp 25889 92
all 25890
imp 25891 92
imp 25892 92
imp 550 25893
imp 25894 92
imp 564 25895
imp 25887 25896
all 25897
all 25898
all 25899
spec 578 602 3452
spec 25900 285 25901
spec 25880 5 25902
spec 25851 1 25903
spec 25833 25835 25904
mp 618 25905 3452
= 24947 25647
imp 25907 92
all 25908
imp 25909 92
* 7973 145
s 25911
= 25819 25912
imp 25913 92
all 25914
imp 25915 92
* 25912 5
= 25819 25917
imp 25918 92
all 25919
imp 25920 92
imp 25916 25921
= 25836 17
imp 25923 92
all 25924
imp 25925 92
= 25836 72
imp 25927 92
all 25928
imp 25929 92
imp 25926 25930
all 25931
spec 355 25581 3452
spec 25932 25584 25933
spec 25922 25834 25934
* 6 609
s 25936
* 25937 1
= 25938 25912
imp 25939 92
all 25940
imp 25941 92
imp 15280 25942
spec 25943 5 3452
mp 601 25944 3452
mp 25910 25935 25945
mp 25818 25906 25946
intro 25947
intro 25948
gen 25949
gen 25950
mp 25662 25814 25951
intro 25952
mp 25665 25671 25953
intro 25954
mp 25633 3452 25955
intro 25956
gen 25957
mp 25592 25615 25958
intro 25959
dne 25960
intro 25961
intro 25962
intro 25963
gen 25964
gen 25965
gen 25966
gen 25967
mp 642 25580 25968
intro 25969
mp 550 3452 3452
intro 25971
intro 25972
mp 558 3452 25973
intro 25974
dne 25975
mp 550 3452 25976
mp 556 3452 3452
intro 25978
intro 25979
mp 558 3452 25980
intro 25981
dne 25982
= 12779 25616
imp 25984 92
all 25985
imp 25986 92
= 24869 17
imp 25988 92
all 25989
+ 609 130
+ 24395 145
= 25991 25992
imp 25993 92
all 25994
imp 25995 92
* 8 3055
+ 25997 130
= 12779 25998
spec 25994 8 3452
* 18 24390
+ 26001 145
= 5923 26002
* 5 3055
+ 26004 130
refl 602
law 26006
subst 2226 602 26005 3452 26007
* 17 24390
+ 26009 145
+ 26010 1
= 26011 26002
* 24390 5
= 1 26013
refl 24869
law 26015
subst 26014 24869 17 3452 26016
subst 1802 17 24869 26017 9110
+ 26010 26013
= 26019 1
* 1 10487
* 5 10487
+ 286 130
+ 26022 26023
+ 5 26024
+ 15918 26025
+ 26021 26026
+ 1 26027
= 1 26002
= 26002 1
+ 26022 286
+ 5 26031
+ 15918 26032
+ 26021 26033
+ 1 26034
+ 26035 130
* 5 10505
* 17 10505
+ 26038 16514
+ 17 26039
+ 940 26040
+ 26037 26041
+ 5 26042
+ 26043 145
= 26044 1
+ 26034 130
+ 1 26046
+ 26042 145
+ 5 26048
= 26049 8
= 26048 1
+ 26033 130
+ 26021 26052
+ 26041 145
+ 26037 26054
+ 26037 1
= 26055 26056
= 26054 1
+ 26032 130
+ 15918 26059
+ 26040 145
+ 940 26061
+ 940 1
= 26062 26063
= 26061 1
+ 26031 130
+ 5 26066
+ 26039 145
+ 17 26068
= 26069 25
+ 26039 1
+ 16514 1
+ 26038 26072
= 26071 26073
* 130 10670
+ 26075 5
+ 26076 1
+ 26075 8
= 26077 26078
all 26079
spec 23 26022 3452
spec 26080 286 26081
spec 26074 130 26082
refl 26067
law 26084
subst 26070 26066 26024 26083 26085
+ 26040 1
+ 17 26071
= 26087 26088
+ 130 8
= 177 26090
all 26091
spec 23 5 3452
spec 26092 26031 26093
spec 26089 130 26094
subst 26065 26067 26025 26086 26095
refl 26060
law 26097
subst 26064 26059 26025 26096 26098
+ 26041 1
+ 940 26087
= 26100 26101
+ 16650 5
+ 26103 1
+ 16650 8
= 26104 26105
all 26106
spec 23 15918 3452
spec 26107 26032 26108
spec 26102 130 26109
subst 26058 26060 26026 26099 26110
refl 26053
law 26112
subst 26057 26052 26026 26111 26113
+ 26042 1
+ 26037 26100
= 26115 26116
* 17 10670
+ 26118 5
+ 26119 1
+ 26118 8
= 26120 26121
all 26122
spec 23 26021 3452
spec 26123 26033 26124
spec 26117 130 26125
subst 26051 26053 26027 26114 26126
refl 26047
law 26128
subst 26050 26046 26027 26127 26129
+ 26043 1
+ 5 26115
= 26131 26132
spec 23 1 3452
spec 22 26034 26134
spec 26133 130 26135
subst 26045 26047 26028 26130 26136
= 26002 15851
= 26001 1
+ 54 10488
* 13 26140
+ 10505 602
+ 54 26142
* 17333 26143
= 26144 1
+ 26021 15918
+ 1 26146
+ 26147 26032
+ 26037 940
+ 5 26149
+ 26150 26040
= 26151 1
+ 26146 26032
+ 1 26153
+ 26149 26040
+ 5 26155
= 26156 8
+ 26149 1
+ 26037 26063
= 26158 26159
spec 26123 15918 26124
spec 26160 26032 26161
refl 26154
law 26163
subst 26157 26153 26034 26162 26164
+ 26150 1
+ 5 26158
= 26166 26167
spec 22 26146 26134
spec 26168 26032 26169
subst 26152 26154 26035 26165 26170
* 1 26140
* 5 26140
+ 26172 26173
* 5 26143
* 17 26143
+ 26175 26176
= 26177 1
+ 26147 26173
+ 26150 26176
= 26180 26166
= 26176 1
* 5 54
* 5 10488
+ 26183 26184
* 17 26142
+ 14212 26186
= 26187 1
+ 5 26184
+ 17 26186
= 26190 25
+ 10505 1
* 17 26192
+ 26038 73
= 26193 26194
* 130 8
+ 166 344
= 26196 26197
all 26198
spec 77 5 3452
spec 26199 10487 26200
spec 26195 285 26201
refl 26189
law 26203
subst 26191 26184 26031 26202 26204
+ 1 26186
= 26187 26206
refl 26185
law 26208
subst 26207 26183 5 21461 26209
subst 26188 26189 26032 26205 26210
* 17 322
+ 14212 73
= 26212 26213
spec 26199 54 26200
spec 26214 10488 26215
subst 26182 26185 26032 26211 26216
refl 26179
law 26218
subst 26181 26173 26032 26217 26219
+ 1 26176
= 26177 26221
= 26175 1
* 1 10488
+ 55 26224
* 5 26142
+ 26183 26226
= 26227 1
+ 1 26224
+ 5 26226
= 26230 8
* 5 26192
+ 26037 62
= 26232 26233
spec 77 1 3452
spec 76 10487 26235
spec 26234 285 26236
refl 26229
law 26238
subst 26231 26224 26146 26237 26239
+ 1 26226
= 26227 26241
refl 26225
law 26243
subst 26242 55 1 10199 26244
subst 26228 26229 26147 26240 26245
* 5 322
+ 26183 62
= 26247 26248
spec 76 54 26235
spec 26249 10488 26250
subst 26223 26225 26147 26246 26251
refl 26174
law 26253
subst 26222 26172 26147 26252 26254
subst 26178 26179 26148 26220 26255
* 17333 1
+ 62 73
= 26257 26258
spec 83 1 3452
spec 82 5 26260
spec 26259 26140 26261
subst 26145 26174 26148 26256 26262
subst 26145 26148 26035 26171 26263
* 13 3055
* 17333 24390
= 26266 26257
= 24390 1
+ 10488 54
+ 26142 54
= 26270 1
+ 10487 10494
+ 10505 322
+ 54 26192
= 26273 26274
+ 10670 8
+ 10670 1
+ 5 26277
= 26276 26278
all 26279
spec 34 10487 3452
spec 26280 54 26281
spec 26275 285 26282
+ 10487 10532
+ 602 54
+ 10505 26285
= 26286 26192
spec 10499 54 10500
refl 26284
law 26289
subst 26287 10532 10494 26288 26290
+ 26142 1
+ 10505 1506
= 26292 26293
+ 10670 5
+ 26295 1
= 26296 26276
all 26297
spec 23 10487 3452
spec 26298 285 26299
spec 26294 54 26300
subst 26271 26284 26272 26291 26301
subst 26271 26272 26140 26283 26302
s 10488
= 1 26270
+ 10488 0
s 26306
+ 26142 0
s 26308
= 26309 211
add0 10488
law 26311
refl 26307
law 26313
subst 26310 26306 10488 26312 26314
addS 10488 0
law 26316
subst 26271 26307 26304 26315 26317
refl 26269
law 26319
subst 26305 26269 26304 26318 26320
= 24390 211
refl 3055
law 26323
subst 26322 3054 10488 10555 26324
subst 26268 26304 26269 26321 26325
subst 26268 26269 26140 26303 26326
refl 26265
law 26328
subst 26267 3055 26140 26327 26329
= 26001 24395
refl 25997
law 26332
subst 26331 8 13 17359 26333
subst 26139 26265 26141 26330 26334
subst 26139 26141 26035 26264 26335
refl 25998
law 26337
subst 26138 25997 26035 26336 26338
subst 26030 26036 26028 26137 26339
subst 26029 25998 26028 26340 26338
+ 26025 26147
+ 16514 145
+ 26038 26343
+ 17 26344
+ 26345 26150
= 26346 1
+ 15918 26024
+ 26021 26348
+ 1 26349
+ 5 26350
+ 940 26344
+ 26037 26352
+ 5 26353
+ 17 26354
= 26355 1
+ 5 26349
+ 1 26357
+ 17 26353
+ 5 26359
= 26360 8
= 26359 1
+ 5 26348
+ 26021 26363
+ 17 26352
+ 26037 26365
= 26366 26056
+ 17 26063
+ 940 25
= 26368 26369
+ 5 131
= 26090 26371
all 26372
spec 34 5 3452
spec 26373 15918 26374
spec 26370 26024 26375
refl 26364
law 26377
subst 26367 26363 26026 26376 26378
+ 17 26056
+ 26037 25
= 26380 26381
spec 26373 26021 26374
spec 26382 26348 26383
subst 26362 26364 26027 26379 26384
refl 26358
law 26386
subst 26361 26357 26027 26385 26387
spec 26373 1 26374
spec 32 26349 26389
subst 26356 26358 26028 26388 26390
+ 26024 26147
+ 5 26392
+ 26344 26150
+ 17 26394
= 26395 25
= 26394 1
+ 15918 26023
+ 26021 26398
+ 1 26399
+ 26022 26400
+ 940 26343
+ 26037 26402
+ 5 26403
+ 26038 26404
= 26405 1
+ 26022 26399
+ 1 26407
+ 26038 26403
+ 5 26409
= 26410 8
= 26409 1
+ 26022 26398
+ 26021 26413
+ 26038 26402
+ 26037 26415
= 26416 26056
+ 26038 26063
+ 26038 1
+ 940 26419
= 26418 26420
+ 26075 1
+ 5 26422
= 26078 26423
all 26424
spec 34 26022 3452
spec 26425 15918 26426
spec 26421 26023 26427
refl 26414
law 26429
subst 26417 26413 26348 26428 26430
+ 26038 26056
+ 26037 26419
= 26432 26433
spec 26425 26021 26426
spec 26434 26398 26435
subst 26412 26414 26349 26431 26436
refl 26408
law 26438
subst 26411 26407 26349 26437 26439
+ 26038 8
+ 5 26419
= 26441 26442
spec 26425 1 26426
spec 26443 26399 26444
subst 26406 26408 26350 26440 26445
+ 26023 26147
+ 26022 26447
+ 26343 26150
+ 26038 26449
= 26450 26419
= 26449 1
+ 15918 130
+ 26021 26453
+ 1 26454
+ 286 26455
+ 940 145
+ 26037 26457
+ 5 26458
+ 16514 26459
= 26460 1
+ 286 26454
+ 1 26462
+ 16514 26458
+ 5 26464
= 26465 8
= 26464 1
+ 286 26453
+ 26021 26468
+ 16514 26457
+ 26037 26470
= 26471 26056
+ 16514 26063
+ 940 26072
= 26473 26474
+ 16580 8
+ 16580 1
+ 5 26477
= 26476 26478
all 26479
spec 34 286 3452
spec 26480 15918 26481
spec 26475 130 26482
refl 26469
law 26484
subst 26472 26468 26398 26483 26485
+ 16514 26056
+ 26037 26072
= 26487 26488
spec 26480 26021 26481
spec 26489 26453 26490
subst 26467 26469 26399 26486 26491
refl 26463
law 26493
subst 26466 26462 26399 26492 26494
+ 16514 8
+ 5 26072
= 26496 26497
spec 26480 1 26481
spec 26498 26454 26499
subst 26461 26463 26400 26495 26500
+ 130 26147
+ 286 26502
+ 145 26150
+ 16514 26504
= 26505 26072
= 26504 1
+ 130 26146
+ 1 26508
+ 145 26149
+ 5 26510
= 26511 8
= 26510 1
+ 130 15918
+ 26021 26514
+ 145 940
+ 26037 26516
= 26517 26056
spec 16522 15918 16523
refl 26515
law 26520
subst 26518 26514 26453 26519 26521
+ 145 26056
+ 26037 146
= 26523 26524
+ 285 8
+ 5 1347
= 26526 26527
all 26528
spec 34 130 3452
spec 26529 26021 26530
spec 26525 15918 26531
subst 26513 26515 26454 26522 26532
refl 26509
law 26534
subst 26512 26508 26454 26533 26535
spec 26529 1 26530
spec 21718 26146 26537
subst 26507 26509 26455 26536 26538
refl 26503
law 26540
subst 26506 26502 26455 26539 26541
+ 26343 1
+ 16514 146
= 26543 26544
+ 16580 5
+ 26546 1
= 26547 26476
all 26548
spec 23 286 3452
spec 26549 130 26550
spec 26545 26147 26551
subst 26452 26503 26456 26542 26552
subst 26452 26456 26400 26501 26553
refl 26448
law 26555
subst 26451 26447 26400 26554 26556
+ 26344 1
+ 26038 26543
= 26558 26559
spec 26080 26023 26081
spec 26560 26147 26561
subst 26397 26448 26401 26557 26562
subst 26397 26401 26350 26446 26563
refl 26393
law 26565
subst 26396 26392 26350 26564 26566
+ 26345 1
+ 17 26558
= 26568 26569
spec 26092 26024 26093
spec 26570 26147 26571
subst 26347 26393 26351 26567 26572
subst 26347 26351 26028 26391 26573
+ 26025 24869
+ 26345 26013
= 26576 26568
= 26013 1
* 26140 1
* 26143 5
= 26580 1
* 10488 1
+ 58 26582
* 26142 5
+ 251 26584
= 26585 1
+ 1 26582
+ 5 26584
= 26588 8
= 26584 1
+ 21000 1286
* 10505 5
+ 26592 14516
= 26593 1
+ 26021 1286
+ 26037 14516
= 26596 26056
= 1557 10404
spec 69 285 3452
spec 26598 1 26599
refl 26595
law 26601
subst 26597 1286 15918 26600 26602
= 26593 17648
= 26592 1
* 145 15918
* 285 940
= 26607 1
* 9329 285
* 286 1
* 5 1286
= 26610 26611
spec 88 145 13662
spec 26612 285 26613
* 1431 285
* 1887 602
= 26616 10404
spec 20971 1 20972
refl 26615
law 26619
subst 26617 1431 9329 26618 26620
= 1 26616
spec 22694 1 22695
spec 13720 285 26623
subst 26622 26615 26606 26624 26620
subst 26608 26615 26609 26621 26625
subst 26608 26609 26021 26614 26626
* 285 14516
= 26628 1286
refl 21001
law 26630
subst 26629 1286 15918 26600 26631
* 10505 1
* 285 1557
= 26633 26634
spec 22694 285 22695
spec 26635 1 26636
subst 26605 21001 26606 26632 26637
subst 26605 26606 26021 26627 26638
refl 26591
law 26640
subst 26604 21000 26021 26639 26641
subst 26594 26595 26146 26603 26642
* 26142 1
+ 26633 1557
= 26644 26645
* 26295 1
* 10670 1
+ 26648 62
= 26647 26649
all 26650
spec 83 10487 3452
spec 26651 285 26652
spec 26646 1 26653
subst 26590 26591 26146 26643 26654
refl 26587
law 26656
subst 26589 26582 26146 26655 26657
+ 1 26584
= 26585 26659
refl 26583
law 26661
subst 26660 58 1 9952 26662
subst 26586 26587 26147 26658 26663
* 26143 1
+ 58 26644
= 26665 26666
spec 10520 10488 10521
spec 26667 1 26668
subst 26581 26583 26147 26664 26669
= 26013 67
subst 26671 3055 26140 26327 26016
subst 26578 26579 26147 26670 26672
refl 26575
law 26674
subst 26577 24869 26147 26673 26675
+ 1 26013
= 26019 26677
= 26010 1
= 26010 15851
= 26009 1
= 26009 73
refl 26004
law 26683
subst 26682 3055 26140 26327 26684
subst 26681 26173 26032 26217 26685
refl 26005
law 26687
subst 26680 26004 26032 26686 26688
subst 26679 26059 26025 26096 26689
+ 26005 24869
refl 26691
law 26692
subst 26678 26005 26025 26690 26693
subst 26020 26575 26342 26676 26694
subst 26020 26342 26028 26574 26695
subst 26020 26028 25998 26341 26696
subst 26012 24869 17 26018 26697
subst 26003 26005 602 26008 26698
mp 25999 26000 26699
intro 26700
mp 25996 3452 26701
intro 26702
gen 26703
mp 25990 3452 26704
intro 26705
dne 26706
mp 25987 3452 26707
intro 26708
gen 26709
mp 555 25983 26710
intro 26711
dne 26712
mp 569 25977 26713
intro 26714
intro 26715
intro 26716
gen 26717
gen 26718
gen 26719
gen 26720
gen 26721
mp 579 25970 26722
intro 26723
* 756 2014
+ 130 26725
= 26726 1
* 130 130
* 17 26728
* 1 26729
+ 17 2141
+ 5 26731
+ 26730 26732
+ 13653 26733
+ 13644 26734
+ 67 26735
* 5 2014
+ 26737 130
* 26738 651
+ 26739 17
= 1 26740
= 26740 1
+ 26730 26731
+ 13653 26743
+ 13644 26744
+ 67 26745
+ 26746 5
* 5 2136
* 145 145
* 130 26749
* 5 26750
+ 130 9953
+ 26751 26752
+ 13655 26753
+ 26748 26754
+ 3084 26755
+ 26756 17
= 26757 1
+ 26745 5
+ 67 26759
+ 26755 17
+ 3084 26761
+ 3084 1
= 26762 26763
= 26761 1
+ 26744 5
+ 13644 26766
+ 26754 17
+ 26748 26768
+ 26748 1
= 26769 26770
= 26768 1
+ 26743 5
+ 13653 26773
+ 26753 17
+ 13655 26775
+ 13655 1
= 26776 26777
= 26775 1
+ 26731 5
+ 26730 26780
+ 26752 17
+ 26751 26782
+ 26751 1
= 26783 26784
= 26782 1
+ 5 2141
+ 17 26787
+ 130 25
+ 17 131
= 26789 26790
spec 21719 5 21720
spec 26791 2141 26792
+ 2141 5
+ 17 26794
+ 9953 17
+ 130 26796
= 26797 131
+ 9953 1
+ 1 9953
= 26799 26800
spec 15 2141 3452
spec 26801 5 26802
refl 26795
law 26804
subst 26798 26794 26787 26803 26805
+ 26752 1
+ 130 26799
= 26807 26808
spec 21733 2141 21734
spec 26809 5 26810
subst 26786 26795 26788 26806 26811
subst 26786 26788 26732 26793 26812
refl 26781
law 26814
subst 26785 26780 26732 26813 26815
+ 26753 1
+ 26751 26807
= 26817 26818
* 285 285
* 145 26820
* 17 26821
+ 26822 5
+ 26823 1
+ 26822 8
= 26824 26825
all 26826
spec 23 26730 3452
spec 26827 26731 26828
spec 26819 5 26829
subst 26779 26781 26733 26816 26830
refl 26774
law 26832
subst 26778 26773 26733 26831 26833
+ 26754 1
+ 13655 26817
= 26835 26836
* 17 10487
+ 26838 5
+ 26839 1
+ 26838 8
= 26840 26841
all 26842
spec 23 13653 3452
spec 26843 26743 26844
spec 26837 5 26845
subst 26772 26774 26734 26834 26846
refl 26767
law 26848
subst 26771 26766 26734 26847 26849
+ 26755 1
+ 26748 26835
= 26851 26852
* 17 887
+ 26854 5
+ 26855 1
+ 26854 8
= 26856 26857
all 26858
spec 23 13644 3452
spec 26859 26744 26860
spec 26853 5 26861
subst 26765 26767 26735 26850 26862
refl 26760
law 26864
subst 26764 26759 26735 26863 26865
+ 26756 1
+ 3084 26851
= 26867 26868
+ 26794 1
+ 2141 8
= 26870 26871
all 26872
spec 23 67 3452
spec 26873 26745 26874
spec 26869 5 26875
subst 26758 26760 26736 26866 26876
= 26740 42
= 26739 1
+ 13653 17
+ 67 26880
* 26881 19126
+ 13655 130
+ 3084 26883
* 26884 10492
= 26885 1
+ 67 13644
+ 26887 26744
+ 3084 26748
+ 26889 1
+ 3084 26770
= 26890 26891
spec 26873 13644 26874
spec 26892 26744 26893
* 67 19126
* 26880 19126
+ 26895 26896
* 3084 10492
* 26883 10492
+ 26898 26899
= 26900 1
+ 26887 26896
+ 26889 26899
= 26903 26890
= 26899 1
+ 13653 26730
+ 26906 26731
+ 13655 26751
+ 26908 1
+ 13655 26784
= 26909 26910
spec 26843 26730 26844
spec 26911 26731 26912
* 13653 19126
* 17 19126
+ 26914 26915
* 13655 10492
* 130 10492
+ 26917 26918
= 26919 1
+ 26906 26915
+ 26908 26918
= 26922 26909
= 26918 1
+ 14212 2141
* 130 54
+ 26926 9953
= 26927 26800
refl 26925
law 26929
subst 26928 14212 17 14213 26930
* 130 322
+ 26926 344
= 26932 26933
* 145 8
+ 1919 1431
= 26935 26936
all 26937
spec 77 17 3452
spec 26938 54 26939
spec 26934 130 26940
subst 26924 26925 26731 26931 26941
refl 26921
law 26943
subst 26923 26915 26731 26942 26944
+ 1 26918
= 26919 26946
= 26917 1
* 13653 54
* 13653 130
+ 26949 26950
* 13655 54
* 13655 145
+ 26952 26953
= 26954 1
+ 13653 26950
+ 13655 26953
= 26957 26777
= 26953 1
* 2141 130
* 1 26960
* 9953 145
* 5 26962
= 26963 62
spec 14685 130 14686
refl 26961
law 26966
subst 26964 26960 26729 26965 26967
* 13655 1
* 5 14683
= 26969 26970
spec 88 2141 13662
spec 26971 130 26972
subst 26959 26961 26730 26968 26973
refl 26956
law 26975
subst 26958 26950 26730 26974 26976
+ 1 26953
= 26954 26978
spec 56 13653 3452
refl 26951
law 26981
subst 26979 26949 13653 26980 26982
subst 26955 26956 26906 26977 26983
* 13655 322
+ 26952 26969
= 26985 26986
* 26838 8
* 26838 5
* 26838 1
+ 26989 26990
= 26988 26991
all 26992
spec 77 13653 3452
spec 26993 54 26994
spec 26987 130 26995
subst 26948 26951 26906 26984 26996
refl 26916
law 26998
subst 26947 26914 26906 26997 26999
subst 26920 26921 26907 26945 27000
* 26883 1
+ 26969 344
= 27002 27003
* 26839 1
+ 26990 62
= 27005 27006
all 27007
spec 83 13653 3452
spec 27008 17 27009
spec 27004 19126 27010
subst 26905 26916 26907 27001 27011
subst 26905 26907 26744 26913 27012
refl 26902
law 27014
subst 26904 26896 26744 27013 27015
+ 1 26899
= 26900 27017
= 26898 1
* 67 54
* 67 130
+ 27020 27021
* 3084 54
* 3084 145
+ 27023 27024
= 27025 1
+ 67 27021
+ 3084 27024
= 27028 26763
spec 13661 130 13663
refl 27027
law 27031
subst 27029 27021 13644 27030 27032
+ 1 27024
= 27025 27034
spec 56 67 3452
refl 27022
law 27037
subst 27035 27020 67 27036 27038
subst 27026 27027 26887 27033 27039
* 3084 322
+ 27023 13659
= 27041 27042
* 2141 8
* 2141 5
+ 27045 14651
= 27044 27046
all 27047
spec 77 67 3452
spec 27048 54 27049
spec 27043 130 27050
subst 27019 27022 26887 27040 27051
refl 26897
law 27053
subst 27018 26895 26887 27052 27054
subst 26901 26902 26888 27016 27055
* 26884 1
+ 13659 27002
= 27057 27058
* 26794 1
+ 14651 62
= 27060 27061
all 27062
spec 83 67 3452
spec 27063 26880 27064
spec 27059 19126 27065
subst 26886 26897 26888 27056 27066
subst 26886 26888 26746 26894 27067
* 26881 389
* 26884 651
= 27070 27057
refl 27069
law 27072
subst 27071 389 19126 19167 27073
* 1 651
= 26739 27075
= 26738 1
+ 67 13653
+ 27078 17
+ 3084 13655
+ 27080 1
+ 3084 26777
= 27081 27082
spec 26873 13653 26874
spec 27083 17 27084
= 26738 5923
= 26737 1
* 1 26787
* 5 25
+ 3084 62
= 27089 27090
spec 76 5 26235
spec 27091 2141 27092
= 26737 62
= 2014 1
= 2014 42
refl 535
law 27097
subst 27096 439 2141 13696 27098
subst 27095 26794 26787 26803 27099
refl 538
law 27101
subst 27094 535 26787 27100 27102
subst 27087 27088 27078 27093 27103
refl 539
law 27105
subst 27086 538 27078 27104 27106
subst 27077 27079 26881 27085 27107
refl 540
law 27109
subst 27076 539 26881 27108 27110
subst 26879 27069 26882 27074 27111
subst 26879 26882 26746 27068 27112
refl 541
law 27114
subst 26878 540 26746 27113 27115
subst 26742 26747 26736 26877 27116
subst 26741 541 26736 27117 27115
+ 26730 26787
+ 13653 27119
+ 13644 27120
+ 67 27121
+ 17 27122
+ 17 9953
+ 26751 27124
+ 13655 27125
+ 26748 27126
+ 3084 27127
+ 130 27128
= 27129 1
+ 17 27121
+ 67 27131
+ 130 27127
+ 3084 27133
= 27134 26763
= 27133 1
+ 17 27120
+ 13644 27137
+ 130 27126
+ 26748 27139
= 27140 26770
= 27139 1
+ 17 27119
+ 13653 27143
+ 130 27125
+ 13655 27145
= 27146 26777
= 27145 1
+ 26730 26788
+ 130 27124
+ 26751 27150
= 27151 26784
refl 27149
law 27153
subst 27152 26788 26732 26793 27154
+ 130 26784
+ 26751 131
= 27156 27157
spec 21719 26730 21720
spec 27158 26787 27159
subst 27148 27149 26733 27155 27160
refl 27144
law 27162
subst 27147 27143 26733 27161 27163
+ 130 26777
+ 13655 131
= 27165 27166
spec 21719 13653 21720
spec 27167 27119 27168
subst 27142 27144 26734 27164 27169
refl 27138
law 27171
subst 27141 27137 26734 27170 27172
+ 130 26770
+ 26748 131
= 27174 27175
spec 21719 13644 21720
spec 27176 27120 27177
subst 27136 27138 26735 27173 27178
refl 27132
law 27180
subst 27135 27131 26735 27179 27181
+ 130 26763
+ 3084 131
= 27183 27184
spec 21719 67 21720
spec 27185 27121 27186
subst 27130 27132 26736 27182 27187
= 26726 131
= 26725 1
+ 1 1061
+ 54 27191
* 27192 26787
+ 5 13701
+ 54 27194
* 27195 27124
= 27196 1
+ 13644 26906
+ 67 27198
+ 26787 27199
+ 26748 26908
+ 3084 27201
+ 27124 27202
= 27203 1
+ 26730 2141
+ 13653 27205
+ 13644 27206
+ 67 27207
+ 5 27208
+ 26751 9953
+ 13655 27210
+ 26748 27211
+ 3084 27212
+ 17 27213
= 27214 1
+ 5 27207
+ 67 27216
+ 17 27212
+ 3084 27218
= 27219 26763
= 27218 1
+ 5 27206
+ 13644 27222
+ 17 27211
+ 26748 27224
= 27225 26770
= 27224 1
+ 5 27205
+ 13653 27228
+ 17 27210
+ 13655 27230
= 27231 26777
+ 17 26784
+ 26751 25
= 27233 27234
spec 26373 26730 26374
spec 27235 2141 27236
refl 27229
law 27238
subst 27232 27228 27119 27237 27239
+ 17 26777
+ 13655 25
= 27241 27242
spec 26373 13653 26374
spec 27243 27205 27244
subst 27227 27229 27120 27240 27245
refl 27223
law 27247
subst 27226 27222 27120 27246 27248
+ 17 26770
+ 26748 25
= 27250 27251
spec 26373 13644 26374
spec 27252 27206 27253
subst 27221 27223 27121 27249 27254
refl 27217
law 27256
subst 27220 27216 27121 27255 27257
+ 17 26763
+ 3084 25
= 27259 27260
spec 26373 67 26374
spec 27261 27207 27262
subst 27215 27217 27122 27258 27263
+ 2141 27199
+ 5 27265
+ 9953 27202
+ 17 27267
= 27268 25
= 27267 1
+ 2141 27198
+ 67 27271
+ 9953 27201
+ 3084 27273
= 27274 26763
= 27273 1
+ 2141 26906
+ 13644 27277
+ 9953 26908
+ 26748 27279
= 27280 26770
= 27279 1
+ 2141 26730
+ 13653 27283
+ 9953 26751
+ 13655 27285
= 27286 26777
spec 26801 26730 26802
refl 27284
law 27289
subst 27287 27283 27205 27288 27290
+ 9953 26777
+ 13655 26799
= 27292 27293
+ 10487 8
+ 10487 1
+ 5 27296
= 27295 27297
all 27298
spec 34 2141 3452
spec 27299 13653 27300
spec 27294 26730 27301
subst 27282 27284 27206 27291 27302
refl 27278
law 27304
subst 27281 27277 27206 27303 27305
+ 9953 26770
+ 26748 26799
= 27307 27308
spec 27299 13644 27300
spec 27309 26906 27310
subst 27276 27278 27207 27306 27311
refl 27272
law 27313
subst 27275 27271 27207 27312 27314
+ 9953 26763
+ 3084 26799
= 27316 27317
spec 27299 67 27300
spec 27318 27198 27319
subst 27270 27272 27208 27315 27320
refl 27266
law 27322
subst 27269 27265 27208 27321 27323
+ 27124 1
+ 17 26799
= 27325 27326
spec 26092 2141 26093
spec 27327 27199 27328
subst 27204 27266 27209 27324 27329
subst 27204 27209 27122 27264 27330
* 54 26787
* 27191 26787
+ 27332 27333
* 54 27124
* 27194 27124
+ 27335 27336
= 27337 1
+ 26787 27333
+ 27124 27336
= 27340 27325
= 27336 1
+ 13644 26730
+ 27078 27343
+ 26748 26751
+ 27080 27345
= 27346 1
+ 13653 27343
+ 67 27348
+ 13655 27345
+ 3084 27350
= 27351 26763
+ 13655 26770
+ 26748 26777
= 27353 27354
+ 26838 1
+ 5 27356
= 26841 27357
all 27358
spec 34 13653 3452
spec 27359 13644 27360
spec 27355 26730 27361
refl 27349
law 27363
subst 27352 27348 27198 27362 27364
spec 27083 27343 27084
subst 27347 27349 27199 27365 27366
* 1061 26787
+ 27088 27368
* 5 27124
* 13701 27124
+ 27370 27371
= 27372 1
+ 27078 27368
+ 27080 27371
= 27375 27081
= 27371 1
* 1061 5
* 1061 2141
+ 27378 27379
* 13701 17
* 13701 9953
+ 27381 27382
= 27383 1
+ 13644 27379
+ 26748 27382
= 27386 26770
= 27382 1
* 130 2141
* 1 27389
* 145 9953
* 5 27391
= 27392 62
= 27391 1
* 439 130
* 2013 145
= 27396 9329
refl 27395
law 27398
subst 27397 439 2141 13696 27399
= 1 27396
* 145 344
= 14632 27402
spec 13721 17 13722
spec 27403 130 27404
subst 27401 27395 27389 27405 27399
subst 27394 27395 26960 27400 27406
subst 27394 26960 26729 26965 27407
refl 27390
law 27409
subst 27393 27389 26729 27408 27410
spec 13704 2141 13705
subst 27388 27390 26730 27411 27412
refl 27385
law 27414
subst 27387 27379 26730 27413 27415
+ 1 27382
= 27383 27417
= 27381 1
* 5 164
= 27420 62
refl 12575
law 27422
subst 27421 166 13634 18990 27423
spec 13704 5 13705
subst 27419 12575 13644 27424 27425
refl 27380
law 27427
subst 27418 27378 13644 27426 27428
subst 27384 27385 27343 27416 27429
* 13701 25
+ 27381 13702
= 27431 27432
* 2131 8
* 2131 5
* 2131 1
+ 27435 27436
= 27434 27437
all 27438
spec 77 1061 3452
spec 27439 5 27440
spec 27433 2141 27441
subst 27377 27380 27343 27430 27442
refl 27374
law 27444
subst 27376 27368 27343 27443 27445
+ 1 27371
= 27372 27447
refl 27369
law 27449
subst 27448 27088 27078 27093 27450
subst 27373 27374 27344 27446 27451
* 27194 1
+ 62 13702
= 27453 27454
spec 82 1061 26260
spec 27455 26787 27456
subst 27342 27369 27344 27452 27457
subst 27342 27344 27199 27367 27458
refl 27339
law 27460
subst 27341 27333 27199 27459 27461
+ 1 27336
= 27337 27463
= 27335 1
* 54 2141
+ 251 27466
* 54 9953
+ 5000 27468
= 27469 1
+ 5 27466
+ 17 27468
= 27472 25
spec 59 2141 3452
refl 27471
law 27475
subst 27473 27466 2141 27474 27476
+ 1 27468
= 27469 27478
refl 27467
law 27480
subst 27479 251 5 19141 27481
subst 27470 27471 26787 27477 27482
* 54 25
+ 5000 58
= 27484 27485
* 54 8
+ 251 58
= 27487 27488
all 27489
spec 77 54 3452
spec 27490 5 27491
spec 27486 2141 27492
subst 27465 27467 26787 27483 27493
refl 27334
law 27495
subst 27464 27332 26787 27494 27496
subst 27338 27339 27200 27462 27497
* 27195 1
+ 58 27453
= 27499 27500
spec 10520 27191 10521
spec 27501 26787 27502
subst 27197 27334 27200 27498 27503
subst 27197 27200 27122 27331 27504
* 27192 535
* 27195 2014
= 27507 27499
refl 27506
law 27509
subst 27508 535 26787 27100 27510
* 1 2014
= 26725 27512
= 756 1
+ 27191 54
+ 27194 54
= 27516 1
+ 54 1061
+ 1 27518
+ 5 322
+ 54 8
= 27520 27521
spec 34 1 3452
spec 33 54 27523
spec 27522 1061 27524
+ 1061 54
+ 1 27526
+ 13701 54
+ 5 27528
= 27529 8
+ 13701 1
+ 1 13701
= 27531 27532
spec 15 1061 3452
spec 27533 54 27534
refl 27527
law 27536
subst 27530 27526 27518 27535 27537
+ 27194 1
+ 5 27531
= 27539 27540
spec 22 1061 26134
spec 27541 54 27542
subst 27517 27527 27519 27538 27543
subst 27517 27519 27192 27525 27544
s 27191
= 1 27516
+ 27191 0
s 27548
+ 27194 0
s 27550
= 27551 211
add0 27191
law 27553
refl 27549
law 27555
subst 27552 27548 27191 27554 27556
addS 27191 0
law 27558
subst 27517 27549 27546 27557 27559
refl 27515
law 27561
subst 27547 27515 27546 27560 27562
= 756 211
= 658 1
* 19126 1
* 10492 5
= 27567 1
+ 58 344
+ 251 1919
= 27570 1
+ 1 344
+ 5 1919
= 27573 8
refl 27572
law 27575
subst 27574 344 1061 13710 27576
+ 1 1919
= 27570 27578
refl 27569
law 27580
subst 27579 58 1 9952 27581
subst 27571 27572 27191 27577 27582
spec 19148 1 19149
subst 27568 27569 27191 27583 27584
= 658 67
refl 394
law 27587
subst 27586 389 19126 19167 27588
subst 27565 27566 27191 27585 27589
refl 534
law 27591
subst 27564 394 27191 27590 27592
subst 27514 27546 27515 27563 27593
subst 27514 27515 27192 27545 27594
refl 536
law 27596
subst 27513 534 27192 27595 27597
subst 27190 27506 27193 27511 27598
subst 27190 27193 27122 27505 27599
refl 537
law 27601
subst 27189 536 27122 27600 27602
subst 26727 27123 26736 27188 27603
subst 26727 26736 541 27118 27604
gen 27605
gen 27606
gen 27607
gen 27608
mp 546 26724 27609
intro 27610
imp 513 25588
all 27612
imp 27613 92
all 27614
imp 27615 92
imp 222 27616
all 27617
spec 27617 1 3452
mp 110 27619 18467
intro 27620
imp 393 25588
all 27622
imp 27623 92
all 27624
imp 27625 92
imp 469 27626
imp 27617 27627
all 27628
imp 5021 524
all 27630
imp 27631 92
all 27632
imp 27633 92
imp 115 27634
ind 27617
s 15744
* 27637 1
* 271 0
s 27639
= 27638 27640
imp 27641 92
all 27642
imp 27643 92
imp 5021 27644
all 27645
spec 27632 0 3452
mp 27646 27647 18216
intro 27648
intro 27649
mp 27635 27636 27650
spec 24828 5 24829
mp 120 27652 24831
mp 469 27653 3452
mp 222 3452 27654
* 24390 17
s 27656
= 25598 27657
imp 27658 92
all 27659
imp 27660 92
imp 14833 27661
all 27662
imp 27663 92
all 27664
imp 27665 92
* 474 5
= 27667 25783
imp 27668 92
all 27669
imp 27670 92
imp 27671 92
all 27672
* 604 5
= 27674 25794
imp 27675 92
all 27676
imp 27677 92
imp 27678 92
all 27679
imp 27680 92
imp 1981 27681
imp 25730 27682
imp 24389 27683
imp 5638 27684
imp 15735 2507
imp 335 27686
all 27687
* 775 5
s 25819
= 27689 27690
imp 27691 92
all 27692
imp 27693 92
imp 27694 92
all 27695
imp 27696 92
imp 469 27697
imp 14820 27698
imp 27688 27699
imp 14915 27700
all 27701
imp 454 2225
imp 335 27703
all 27704
* 808 5
* 23724 1
s 27707
= 27706 27708
imp 27709 92
all 27710
imp 27711 92
imp 27712 92
all 27713
imp 27714 92
imp 469 27715
imp 465 27716
imp 27705 27717
imp 13358 27718
all 27719
all 27720
spec 490 130 3452
spec 27721 17 27722
spec 27702 17 27723
spec 27685 5 27724
mp 450 27725 3452
mp 461 27726 3452
spec 110 17 3452
mp 14718 27727 27728
mp 830 27729 3452
* 7973 17
s 27731
= 25938 27732
imp 27733 92
all 27734
imp 27735 92
imp 4974 27736
all 27737
imp 27738 92
all 27739
imp 27740 92
* 24632 1
* 8011 17
s 27743
= 27742 27744
imp 27745 92
all 27746
imp 27747 92
imp 5356 27748
all 27749
imp 27750 92
all 27751
imp 27752 92
* 145 27732
+ 27754 17
* 7973 27755
s 27756
= 25938 27757
imp 27758 92
all 27759
imp 27760 92
imp 4974 27761
all 27762
* 17 25783
+ 27764 1
spec 27751 27765 3452
* 808 1
= 27767 5
imp 27768 92
all 27769
imp 27770 92
s 26013
* 25647 27772
* 130 27772
+ 27774 5
* 24390 27775
s 27776
= 1 27757
* 7973 1
s 27779
* 145 27780
+ 27781 1
* 7973 27782
s 27783
* 25912 27780
= 27784 27785
* 8011 1
s 27787
* 5 27788
+ 27789 1
* 8011 27790
s 27791
* 8011 5
s 27793
* 27794 27788
= 27792 27795
all 27796
spec 501 24390 3452
spec 27797 130 27798
spec 27786 5 27799
refl 27777
law 27801
subst 27778 27777 27773 27800 27802
imp 5789 92
* 25912 27732
= 25938 27805
imp 27806 92
all 27807
imp 27808 92
* 8011 285
s 27810
= 27767 27811
imp 27812 92
all 27813
imp 27814 92
* 27811 5
= 27767 27816
imp 27817 92
all 27818
imp 27819 92
imp 27815 27820
= 25864 17
imp 27822 92
all 27823
imp 27824 92
= 25864 72
imp 27826 92
all 27827
imp 27828 92
imp 27825 27829
all 27830
* 211 602
s 27832
spec 355 27833 3452
spec 27831 25647 27834
spec 27821 27772 27835
= 27742 27811
imp 27837 92
all 27838
imp 27839 92
imp 15280 27840
spec 27841 1 3452
spec 227 145 25542
spec 357 145 14834
mp 4974 27844 3452
mp 19690 27843 27845
mp 27804 27846 3452
mp 2022 27842 27847
mp 25942 27836 27848
mp 27809 3452 27849
intro 27850
* 8011 130
s 27852
* 27811 27853
= 27742 27854
imp 27855 92
all 27856
imp 27857 92
subst 2758 1 145 3452 5185
* 879 780
s 27860
* 27861 1
= 27862 5
imp 27863 92
all 27864
imp 27865 92
* 27772 25647
= 1 27805
* 25912 1
* 1 25912
= 27869 27870
spec 69 25647 3452
spec 27871 27772 27872
refl 27773
law 27874
subst 27868 27773 27867 27873 27875
* 23694 1
= 27877 27732
imp 27878 92
all 27879
imp 27880 92
= 27862 27853
imp 27882 92
all 27883
imp 27884 92
* 27853 5
= 27862 27886
imp 27887 92
all 27888
imp 27889 92
imp 27885 27890
* 1299 813
s 27892
* 27893 1
= 27894 17
imp 27895 92
all 27896
imp 27897 92
= 27894 72
imp 27899 92
all 27900
imp 27901 92
imp 27898 27902
all 27903
spec 355 23665 3452
spec 27904 27772 27905
spec 27891 25647 27906
* 23665 17
= 27908 27772
spec 27879 17 3452
mp 27909 27910 3452
intro 27911
mp 27881 27907 27912
subst 27866 27867 27773 27876 27913
subst 27858 145 1 27859 27914
mp 27809 3452 27915
intro 27916
mp 27804 27851 27917
intro 27918
dne 27919
subst 27771 27773 27777 27803 27920
intro 27921
gen 27922
mp 27763 27766 27923
intro 27924
mp 27753 3452 27925
intro 27926
gen 27927
mp 27670 3452 27928
intro 27929
dne 27930
mp 27741 3452 27931
intro 27932
gen 27933
mp 27673 27730 27934
intro 27935
dne 27936
mp 27666 3452 27937
intro 27938
gen 27939
mp 27615 27655 27940
intro 27941
dne 27942
intro 27943
intro 27944
gen 27945
mp 27629 27651 27946
mp 27618 27621 27947
intro 27948
intro 27949
gen 27950
gen 27951
mp 533 27611 27952
intro 27953
* 17 18946
+ 27955 5
* 130 27956
s 27957
= 27958 1
* 17 17
* 5 27960
* 1 27961
+ 1382 3084
+ 27962 27963
+ 54 27964
s 439
* 27966 18946
= 1 27967
= 27967 1
+ 54 3084
+ 54 1382
* 27970 27971
+ 54 2141
* 27973 18980
= 27974 1
+ 27962 3084
+ 27971 27976
* 5 26729
+ 27978 2141
+ 18980 27979
= 27980 1
+ 1382 27976
+ 54 27982
+ 13634 27979
+ 54 27984
= 27985 322
+ 27978 1
+ 13634 27987
+ 13634 1
+ 27978 27989
= 27988 27990
+ 2136 8
+ 5 18984
= 27992 27993
all 27994
spec 34 1382 3452
spec 27995 27962 27996
spec 27991 3084 27997
refl 27983
law 27999
subst 27986 27982 27964 27998 28000
+ 18980 1
+ 54 27989
= 28002 28003
+ 10516 1
= 28005 27521
all 28006
spec 23 54 3452
spec 28007 1382 28008
spec 28004 27976 28009
subst 27981 27983 27965 28001 28010
* 54 27971
* 3084 27971
+ 28012 28013
* 54 18980
* 2141 18980
+ 28015 28016
= 28017 1
+ 27971 28013
+ 18980 28016
= 28020 28002
= 28016 1
+ 3084 27962
+ 2141 1
+ 1 2141
= 28024 28025
spec 15 3084 3452
spec 28026 27962 28027
* 3084 1382
+ 27023 28029
* 2141 54
* 2141 13634
+ 28031 28032
= 28033 1
+ 3084 28029
+ 2141 28032
= 28036 28024
= 28032 1
* 1 27960
* 5 28039
* 5 26728
* 17 28041
= 28042 1
* 67 27960
spec 13661 27960 13663
* 62 27960
* 72 26728
* 1 26728
= 28047 28048
refl 28046
law 28050
subst 28049 62 67 13671 28051
= 1 28047
spec 87 27960 13681
subst 28053 28046 28040 28054 28051
subst 28043 28046 28044 28052 28055
subst 28043 28044 27962 28045 28056
* 17 1382
* 5 28058
* 130 13634
* 17 28060
= 28061 73
= 28060 1
* 1382 17
spec 14660 17 14661
* 73 17
* 166 130
= 28067 1061
refl 28066
law 28069
subst 28068 73 1382 14298 28070
= 1 28067
spec 13678 17 14672
subst 28072 28066 28058 28073 28070
subst 28063 28066 28064 28071 28074
subst 28063 28064 28039 28065 28075
refl 28059
law 28077
subst 28062 28058 28039 28076 28078
spec 16654 1382 16655
subst 28038 28059 28040 28079 28080
subst 28038 28040 27962 28057 28081
refl 28035
law 28083
subst 28037 28029 27962 28082 28084
+ 1 28032
= 28033 28086
spec 56 3084 3452
refl 28030
law 28089
subst 28087 27023 3084 28088 28090
subst 28034 28035 28023 28085 28091
* 2141 322
+ 28031 14651
= 28093 28094
* 9953 8
+ 14652 14683
= 28096 28097
all 28098
spec 77 3084 3452
spec 28099 54 28100
spec 28095 1382 28101
subst 28022 28030 28023 28092 28102
subst 28022 28023 27976 28028 28103
refl 28019
law 28105
subst 28021 28013 27976 28104 28106
+ 1 28016
= 28017 28108
= 28015 1
* 54 54
* 54 1382
+ 28111 28112
* 54 13634
+ 28111 28114
= 28115 1
+ 54 28112
+ 54 28114
= 28118 322
spec 59 1382 3452
refl 28117
law 28121
subst 28119 28112 1382 28120 28122
+ 1 28114
= 28115 28124
spec 59 54 3452
refl 28113
law 28127
subst 28125 28111 54 28126 28128
subst 28116 28117 27971 28123 28129
* 54 322
+ 28111 58
= 28131 28132
spec 27490 54 27491
spec 28133 1382 28134
subst 28110 28113 27971 28130 28135
refl 28014
law 28137
subst 28109 28012 27971 28136 28138
subst 28018 28019 27977 28107 28139
* 27973 1
+ 58 14651
= 28141 28142
spec 10520 3084 10521
spec 28143 27971 28144
subst 27975 28014 27977 28140 28145
subst 27975 27977 27965 28011 28146
* 27970 492
* 27973 18946
= 28149 28141
= 18946 1
+ 1382 54
+ 1 13634
= 27989 28153
spec 15 1382 3452
spec 28154 54 28155
s 1382
= 1 18983
= 18983 1
+ 1382 0
s 28160
= 19001 211
add0 1382
law 28163
refl 28161
law 28165
subst 28162 28160 1382 28164 28166
addS 1382 0
law 28168
subst 28159 28161 28157 28167 28169
refl 28152
law 28171
subst 28158 28152 28157 28170 28172
= 18946 211
refl 492
law 28175
subst 28174 73 1382 14298 28176
subst 28151 28157 28152 28173 28177
subst 28151 28152 27971 28156 28178
refl 28148
law 28180
subst 28150 492 27971 28179 28181
* 1 18946
= 27967 28183
= 27966 1
+ 3084 54
spec 28026 54 28027
s 3084
+ 2141 54
= 1 28189
= 28189 1
+ 3084 0
s 28192
+ 2141 0
s 28194
= 28195 211
add0 3084
law 28197
refl 28193
law 28199
subst 28196 28192 3084 28198 28200
addS 3084 0
law 28202
subst 28191 28193 28188 28201 28203
refl 28186
law 28205
subst 28190 28186 28188 28204 28206
= 27966 211
refl 497
law 28209
subst 28208 72 3084 14184 28210
subst 28185 28188 28186 28207 28211
subst 28185 28186 27970 28187 28212
refl 498
law 28214
subst 28184 497 27970 28213 28215
subst 27969 28148 27972 28182 28216
subst 27969 27972 27965 28147 28217
subst 27968 498 27965 28218 28215
+ 27964 54
+ 13634 2141
+ 27978 28221
+ 28222 54
= 28223 1
+ 54 27963
+ 27962 28225
+ 27978 322
+ 54 27987
= 28227 28228
* 17 26750
+ 28230 8
+ 28230 1
+ 5 28232
= 28231 28233
all 28234
spec 34 27962 3452
spec 28235 54 28236
spec 28229 27963 28237
+ 27963 54
+ 27962 28239
+ 28221 54
+ 27978 28241
= 28242 27987
= 28241 1
+ 1382 27970
+ 13634 322
= 28246 28003
spec 27995 54 27996
spec 28247 3084 28248
+ 1382 28186
+ 13634 28189
= 28251 27989
refl 28250
law 28253
subst 28252 28186 27970 28187 28254
+ 28221 1
+ 13634 28024
= 28256 28257
+ 2136 5
+ 28259 1
= 28260 27992
all 28261
spec 23 1382 3452
spec 28262 3084 28263
spec 28258 54 28264
subst 28244 28250 28245 28255 28265
subst 28244 28245 28225 28249 28266
refl 28240
law 28268
subst 28243 28239 28225 28267 28269
+ 28222 1
+ 27978 28256
= 28271 28272
+ 28230 5
+ 28274 1
= 28275 28231
all 28276
spec 23 27962 3452
spec 28277 27963 28278
spec 28273 54 28279
subst 28224 28240 28226 28270 28280
subst 28224 28226 27965 28238 28281
s 27964
= 1 28223
+ 27964 0
s 28285
+ 28222 0
s 28287
= 28288 211
add0 27964
law 28290
refl 28286
law 28292
subst 28289 28285 27964 28291 28293
addS 27964 0
law 28295
subst 28224 28286 28283 28294 28296
refl 28220
law 28298
subst 28284 28220 28283 28297 28299
= 27958 211
= 27957 1
* 1 3084
+ 28303 5
+ 1 28304
* 17 28305
+ 13650 17
+ 5 28307
* 130 28308
= 28309 1
* 17 28304
+ 73 28311
* 130 28307
+ 166 28313
= 28314 1
+ 1382 28311
+ 13634 28313
= 28317 27989
= 28313 1
* 17 28303
+ 28320 72
* 130 13650
+ 28322 439
= 28323 1
+ 27962 72
+ 27978 439
= 28326 27987
refl 28325
law 28328
subst 28327 72 3084 14184 28329
+ 1 439
= 28323 28331
= 28322 1
* 17 3084
* 1 28334
* 5 27389
= 28336 62
= 27389 1
* 3084 17
spec 16654 17 16655
* 72 17
= 27395 1061
refl 28341
law 28343
subst 28342 72 3084 14184 28344
= 1 27395
spec 16664 17 16665
subst 28346 28341 28334 28347 28344
subst 28338 28341 28339 28345 28348
subst 28338 28339 27961 28340 28349
refl 28335
law 28351
subst 28337 28334 27961 28350 28352
* 1382 3084
spec 14660 3084 14661
* 73 3084
* 166 2141
= 28357 13653
refl 28356
law 28359
subst 28358 73 1382 14298 28360
= 1 28357
spec 13678 3084 14672
subst 28362 28356 28320 28363 28360
subst 28333 28356 28354 28361 28364
subst 28333 28354 28335 28355 28365
subst 28333 28335 27962 28353 28366
refl 28321
law 28368
subst 28332 28320 27962 28367 28369
subst 28324 28325 27976 28330 28370
+ 13650 1
* 130 28372
+ 28322 344
= 28373 28374
spec 26938 28303 26939
spec 28375 5 28376
subst 28319 28321 27976 28371 28377
refl 28316
law 28379
subst 28318 28311 27976 28378 28380
+ 1 28313
= 28314 28382
refl 28312
law 28384
subst 28383 73 1382 14298 28385
subst 28315 28316 27982 28381 28386
spec 26938 1 26939
spec 26198 28304 28388
subst 28310 28312 27982 28387 28389
subst 28310 27982 27964 27998 28390
= 27957 344
= 27956 1
+ 28304 1
+ 28307 5
= 28395 1
+ 28303 13
+ 13650 8
+ 5 28372
= 28398 28399
* 17 9953
+ 28401 8
+ 28401 1
+ 5 28403
= 28402 28404
all 28405
spec 34 28303 3452
spec 28406 1 28407
spec 28400 5 28408
+ 28303 8
+ 13650 18
= 28411 28372
refl 28410
law 28413
subst 28412 8 13 17359 28414
+ 28307 1
+ 13650 25
= 28416 28417
+ 28401 5
+ 28419 1
= 28420 28402
all 28421
spec 23 28303 3452
spec 28422 5 28423
spec 28418 1 28424
subst 28396 28410 28397 28415 28425
subst 28396 28397 28305 28409 28426
= 27956 13
= 27955 1
* 5 27971
* 17 18980
= 28431 1
+ 5 28303
spec 15351 28303 15352
* 5 1382
+ 26183 28435
* 17 13634
+ 14212 28437
= 28438 1
+ 5 28435
+ 17 28437
= 28441 25
= 28437 1
* 67 17
spec 13661 17 13663
* 62 17
* 72 130
= 28447 1061
refl 28446
law 28449
subst 28448 62 67 13671 28450
= 1 28447
spec 87 17 13681
subst 28452 28446 28435 28453 28450
subst 28443 28446 28444 28451 28454
subst 28443 28444 28303 28445 28455
refl 28440
law 28457
subst 28442 28435 28303 28456 28458
+ 1 28437
= 28438 28460
refl 28436
law 28462
subst 28461 26183 5 21461 28463
subst 28439 28440 28433 28459 28464
spec 26214 1382 26215
subst 28432 28436 28433 28465 28466
subst 28432 28433 28304 28434 28467
= 27955 73
refl 493
law 28470
subst 28469 492 27971 28179 28471
subst 28429 28430 28304 28468 28472
refl 494
law 28474
subst 28428 493 28304 28473 28475
subst 28393 28394 28305 28427 28476
refl 495
law 28478
subst 28392 494 28305 28477 28479
subst 28302 28306 27964 28391 28480
refl 496
law 28482
subst 28301 495 27964 28481 28483
subst 27959 28283 28220 28300 28484
subst 27959 28220 27965 28282 28485
subst 27959 27965 498 28219 28486
gen 28487
gen 28488
gen 28489
mp 502 27954 28490
intro 28491
* 23107 5
* 23665 1
s 28494
= 28493 28495
imp 28496 92
all 28497
imp 28498 92
imp 28499 92
all 28500
imp 28501 92
= 61 285
imp 28503 92
all 28504
spec 24388 211 3452
spec 326 1 3452
mp 326 28506 28507
= 131 145
imp 28509 92
all 28510
imp 28511 92
spec 14841 130 14842
+ 211 5
= 28514 17
spec 511 5 3452
+ 6 17
= 28517 1
+ 54 13
+ 186 5
= 1 28520
= 28520 1
+ 11586 5
= 28523 1
+ 54 18
= 28525 322
refl 27521
law 28527
subst 28526 8 13 17359 28528
+ 11586 1
+ 54 25
= 28530 28531
spec 28007 5 28008
spec 28532 1 28533
subst 28524 27521 28519 28529 28534
= 28520 13
= 186 1
spec 15351 54 15352
= 1 11592
= 11592 1
= 11600 211
refl 18366
law 28542
subst 28541 16438 5 16440 28543
addS 5 0
law 28545
subst 28540 18366 6 28544 28546
refl 18362
law 28548
subst 28539 18362 6 28547 28549
subst 28537 18362 10516 28538 28550
refl 7
law 28552
subst 28536 6 10516 28551 28553
subst 28522 28005 28519 28535 28554
subst 28521 7 28519 28555 28553
+ 322 5
spec 28007 1 28008
spec 28006 5 28558
= 28517 42
refl 28514
law 28561
subst 28560 211 322 18384 28562
subst 28518 28557 28519 28559 28563
subst 28518 28519 7 28556 28564
subst 28518 7 17 3452 28565
mp 28515 28516 28566
intro 28567
mp 513 28513 28568
mp 28512 28569 3452
mp 1981 28508 28570
* 2974 5
s 27877
= 28572 28573
imp 28574 92
all 28575
imp 28576 92
imp 28577 92
all 28578
imp 28579 92
* 23107 1
* 23106 23106
* 23106 28582
s 28583
= 28581 28584
imp 28585 92
all 28586
= 322 23106
imp 28588 92
all 28589
imp 28590 92
spec 437 470 3452
= 322 658
imp 28593 92
all 28594
imp 28595 92
imp 335 28596
imp 15684 28597
spec 342 186 3452
spec 28598 285 28599
mp 15680 28600 25761
mp 14915 28601 3452
mp 28591 28592 28602
* 653 780
s 28604
* 28605 5
s 27862
= 28606 28607
imp 28608 92
all 28609
imp 28610 92
imp 28611 92
all 28612
imp 28613 92
* 651 2973
* 18907 28615
+ 28616 5
* 2974 28617
= 28618 28573
imp 28619 92
all 28620
imp 28621 92
* 389 23106
* 15770 28623
+ 28624 1
spec 28612 28625 3452
* 23107 28625
* 23665 28624
s 28628
= 28627 28629
spec 28620 28624 3452
= 28618 1
* 23107 28624
+ 28633 28581
* 2974 28616
+ 28635 28572
= 28636 1
+ 28633 28584
* 2973 2973
* 2973 28639
s 28640
+ 28635 28641
= 28642 1
* 603 28624
s 28644
+ 28633 28645
* 23606 28616
s 28647
+ 28635 28648
= 28649 1
+ 23107 603
* 28651 28624
s 28652
+ 2974 23606
* 28654 28616
s 28655
* 1 28616
s 28657
= 28656 28658
= 1 23694
= 23694 1
+ 389 186
* 28662 602
s 28663
+ 651 389
* 28665 609
s 28666
= 28667 1
+ 23106 603
s 28669
= 1 28654
+ 2974 1
+ 2973 1
s 28673
= 28672 28674
spec 11 23106 3452
spec 28675 603 28676
refl 28651
law 28678
subst 28671 28651 28670 28677 28679
= 28667 211
* 28665 1
+ 661 394
= 28682 28683
+ 653 5
* 28685 1
+ 25039 62
= 28686 28687
all 28688
spec 83 389 3452
spec 28689 186 28690
spec 28684 602 28691
refl 28664
law 28693
subst 28681 28663 28669 28692 28694
subst 28668 28670 28651 28680 28695
s 10441
= 23694 28697
+ 389 17
s 28699
= 1 28665
addS 389 17
law 28702
refl 28662
law 28704
subst 28701 28662 28700 28703 28705
= 653 211
+ 651 130
= 1 28708
refl 28699
law 28710
subst 28709 28699 145 3452 28711
refl 651
law 28713
subst 28707 145 28699 28712 28714
subst 10527 28700 28662 28706 28715
refl 23665
law 28717
subst 28698 651 28662 28716 28718
subst 28661 28664 28651 28696 28719
subst 28660 23665 28651 28720 28718
refl 28653
law 28722
subst 28659 28651 23665 28721 28723
+ 28633 28644
s 28725
+ 28635 28647
s 28727
= 28728 211
= 1 28655
* 28654 1
* 2974 1
* 23606 1
+ 28732 28733
= 28731 28734
+ 28605 5
* 28736 1
* 28605 1
+ 28738 62
= 28737 28739
all 28740
spec 83 23107 3452
spec 28741 603 28742
spec 28735 28624 28743
refl 28652
law 28745
subst 28730 28652 28725 28744 28746
refl 28726
law 28748
subst 28729 28725 28652 28747 28749
addS 28633 28644
law 28751
subst 28650 28726 28653 28750 28752
subst 28650 28653 28629 28724 28753
+ 28635 211
= 28642 28755
= 1 28647
= 28647 1
* 186 15770
* 602 28623
* 28759 28760
* 609 28615
* 1 28762
= 28763 28640
* 389 18907
= 1 28765
= 28765 1
* 389 15756
* 389 17
* 651 28769
= 28770 661
refl 28768
law 28772
subst 28771 15756 602 3452 28773
+ 13650 13634
+ 3084 28775
+ 5 28776
= 1 28770
= 28770 1
+ 5 3084
* 19126 28780
* 10492 26731
= 28782 1
+ 28780 28775
+ 26731 1
+ 17 28024
= 28785 28786
spec 26092 3084 26093
spec 28787 28775 28788
* 54 28780
* 130 28780
+ 28790 28791
* 54 26731
* 145 26731
+ 28793 28794
= 28795 1
+ 28780 28791
+ 26731 28794
= 28798 28785
= 28794 1
+ 13634 13650
spec 18986 13650 18987
* 130 3084
+ 166 28803
* 145 2141
+ 164 28805
= 28806 1
+ 13634 28803
+ 2136 28805
= 28809 18984
= 28805 1
* 5 439
* 17 2013
= 28813 73
refl 28812
law 28815
subst 28814 439 2141 13696 28816
* 13634 17
spec 13734 17 13735
* 166 17
* 164 130
= 28821 1061
refl 28820
law 28823
subst 28822 166 13634 18990 28824
= 1 28821
spec 20988 17 20989
subst 28826 28820 28803 28827 28824
subst 28811 28820 28818 28825 28828
subst 28811 28818 28812 28819 28829
subst 28811 28812 13650 28817 28830
refl 28808
law 28832
subst 28810 28803 13650 28831 28833
+ 1 28805
= 28806 28835
refl 28804
law 28837
subst 28836 166 13634 18990 28838
subst 28807 28808 28801 28834 28839
* 145 25
+ 164 1431
= 28841 28842
* 285 8
+ 1887 1286
= 28844 28845
all 28846
spec 77 130 3452
spec 28847 5 28848
spec 28843 3084 28849
subst 28800 28804 28801 28840 28850
subst 28800 28801 28775 28802 28851
refl 28797
law 28853
subst 28799 28791 28775 28852 28854
+ 1 28794
= 28795 28856
= 28793 1
* 54 3084
+ 251 28859
+ 5000 27466
= 28861 1
+ 5 28859
+ 17 27466
= 28864 25
spec 59 3084 3452
refl 28863
law 28867
subst 28865 28859 3084 28866 28868
+ 1 27466
= 28861 28870
refl 28860
law 28872
subst 28871 251 5 19141 28873
subst 28862 28863 28780 28869 28874
spec 27486 3084 27492
subst 28858 28860 28780 28875 28876
refl 28792
law 28878
subst 28857 28790 28780 28877 28879
subst 28796 28797 28784 28855 28880
spec 19148 28780 19149
subst 28783 28792 28784 28881 28882
subst 28783 28784 28777 28789 28883
* 19126 15756
* 10492 28769
= 28886 19146
= 28769 1
* 11586 5
* 19126 17
= 28890 1
+ 251 72
+ 5000 439
= 28893 1
+ 5 72
+ 17 439
= 28896 25
refl 28895
law 28898
subst 28897 72 3084 14184 28899
= 28893 28331
refl 28892
law 28902
subst 28901 251 5 19141 28903
subst 28894 28895 28780 28900 28904
= 27566 27569
spec 10520 17 10521
spec 28906 5 28907
subst 28891 28892 28780 28905 28908
= 28769 1382
refl 15756
law 28911
subst 28910 186 11586 11615 28912
subst 28888 28889 28780 28909 28913
refl 28885
law 28915
subst 28887 15756 28780 28914 28916
* 1 28769
= 28770 28918
subst 28919 389 19126 19167 28773
subst 28779 28885 28781 28917 28920
subst 28779 28781 28777 28884 28921
subst 28778 28768 28777 28922 28773
* 11586 19123
+ 17 2136
* 19126 28925
= 28926 1
+ 3084 13650
+ 19123 28928
+ 2141 28401
+ 28925 28930
= 28931 1
+ 13634 28928
+ 5 28933
+ 2136 28930
+ 17 28935
= 28936 25
= 28935 1
+ 3084 28801
+ 2136 28401
+ 2141 28940
= 28941 28024
refl 28939
law 28943
subst 28942 28801 28775 28802 28944
+ 2136 28024
+ 2141 18984
= 28946 28947
+ 887 8
+ 887 1
+ 5 28950
= 28949 28951
all 28952
spec 34 13634 3452
spec 28953 3084 28954
spec 28948 13650 28955
subst 28938 28939 28776 28945 28956
refl 28934
law 28958
subst 28937 28933 28776 28957 28959
+ 28925 1
+ 17 18984
= 28961 28962
spec 26092 13634 26093
spec 28963 28928 28964
subst 28932 28934 28777 28960 28965
* 54 19123
* 17 19123
+ 28967 28968
* 54 28925
* 130 28925
+ 28970 28971
= 28972 1
+ 19123 28968
+ 28925 28971
= 28975 28961
= 28971 1
+ 72 28437
* 130 2136
+ 439 28979
= 28980 1
+ 3084 28437
+ 2141 28979
= 28983 28024
= 28979 1
* 3084 130
spec 16654 130 16655
* 439 145
= 28988 9329
refl 28447
law 28990
subst 28989 72 3084 14184 28991
= 1 28988
spec 16664 130 16665
subst 28993 28447 28437 28994 28991
subst 28985 28447 28986 28992 28995
subst 28985 28986 13650 28987 28996
refl 28982
law 28998
subst 28984 28437 13650 28997 28999
+ 1 28979
= 28980 29001
refl 28978
law 29003
subst 29002 72 3084 14184 29004
subst 28981 28982 28928 29000 29005
* 130 25
+ 439 344
= 29007 29008
spec 26938 5 26939
spec 29009 13634 29010
subst 28977 28978 28928 29006 29011
refl 28974
law 29013
subst 28976 28968 28928 29012 29014
+ 1 28971
= 28972 29016
= 28970 1
+ 251 28114
* 54 2136
+ 5000 29020
= 29021 1
+ 5 28114
+ 17 29020
= 29024 25
spec 59 13634 3452
refl 29023
law 29027
subst 29025 28114 13634 29026 29028
+ 1 29020
= 29021 29030
refl 29019
law 29032
subst 29031 251 5 19141 29033
subst 29022 29023 19123 29029 29034
spec 27486 13634 27492
subst 29018 29019 19123 29035 29036
refl 28969
law 29038
subst 29017 28967 19123 29037 29039
subst 28973 28974 28929 29015 29040
spec 28906 19123 28907
subst 28927 28969 28929 29041 29042
subst 28927 28929 28777 28966 29043
* 11586 15770
* 19126 18907
= 29046 27566
refl 29045
law 29048
subst 29047 15770 19123 19171 29049
* 1 18907
= 28765 29051
refl 28759
law 29053
subst 29052 186 11586 11615 29054
subst 28767 29045 28924 29050 29055
subst 28767 28924 28777 29044 29056
subst 28767 28777 28768 28923 29057
subst 28767 28768 23106 28774 29058
subst 28766 28759 23106 29059 29054
* 2973 1
= 29061 28640
= 1 28762
= 28762 1
* 602 389
* 29065 23106
* 609 651
* 29067 2973
* 1 2973
= 29068 29069
spec 16533 389 16534
refl 29066
law 29072
subst 29070 29065 23106 29071 29073
= 1 29068
* 29067 1
* 609 661
= 29076 29077
spec 16559 389 16560
spec 29078 23106 29079
subst 29075 29066 28760 29080 29073
subst 29064 29066 28582 29074 29081
refl 28760
law 29083
subst 29063 28760 28582 29082 29084
refl 28583
law 29086
subst 29062 28582 28760 29085 29087
subst 28764 23106 28759 29060 29088
* 18907 1
* 23606 29090
* 28765 2280
= 29091 29092
* 3308 62
* 658 7246
= 29094 29095
all 29096
* 22214 62
* 1034 73
= 29098 29099
all 29100
all 29101
spec 445 186 3452
spec 29102 602 29103
spec 29097 15770 29104
spec 29093 28623 29105
subst 28758 28761 28583 29089 29106
refl 28644
law 29108
subst 28757 28644 28583 29107 29109
refl 28638
law 29111
subst 28756 28583 28644 29110 29112
subst 28643 28646 28629 28754 29113
+ 28635 1
= 28636 29115
refl 28634
law 29117
subst 29116 28581 28584 3452 29118
subst 28637 28638 28629 29114 29119
+ 28616 1
* 2974 29121
+ 28635 28732
= 29122 29123
* 28605 8
+ 28606 28738
= 29125 29126
all 29127
spec 77 23107 3452
spec 29128 28624 29129
spec 29124 1 29130
subst 28632 28634 28629 29120 29131
mp 28630 28631 29132
intro 29133
mp 28622 28626 29134
intro 29135
mp 28614 3452 29136
intro 29137
gen 29138
mp 28587 28603 29139
intro 29140
dne 29141
mp 28580 3452 29142
intro 29143
gen 29144
mp 28505 28571 29145
intro 29146
dne 29147
mp 28502 3452 29148
intro 29149
gen 29150
mp 468 3452 29151
intro 29152
dne 29153
intro 29154
intro 29155
intro 29156
intro 29157
gen 29158
gen 29159
gen 29160
gen 29161
mp 491 28492 29162
intro 29163
* 2013 72
= 29165 1
* 130 86
* 130 72
* 145 29168
= 29169 1
* 130 13660
* 164 166
= 1 29172
spec 20988 73 20989
refl 441
law 29175
subst 29173 441 29171 29174 29176
= 29169 1431
= 29168 1
* 17 166
= 1 29180
= 29180 1
= 29180 73
refl 13660
law 29184
subst 29183 73 1382 14298 29185
subst 29182 28435 28303 28456 29186
subst 29181 13660 28303 29187 29185
* 17 67
= 28803 1
= 28812 62
refl 2377
law 29192
subst 29191 72 3084 14184 29193
* 1382 5
spec 14660 5 14661
* 73 5
= 28820 1382
refl 29197
law 29199
subst 29198 73 1382 14298 29200
= 1 28820
spec 13678 5 14672
subst 29202 29197 29189 29203 29200
subst 29190 29197 29195 29201 29204
subst 29190 29195 2377 29196 29205
subst 29190 2377 28303 29194 29206
= 29168 344
refl 86
law 29209
subst 29208 62 67 13671 29210
subst 29179 29189 28303 29207 29211
subst 29179 28303 13660 29188 29212
refl 29167
law 29214
subst 29178 86 13660 29213 29215
subst 29170 29171 441 29177 29216
spec 27403 62 27404
subst 29166 29167 441 29217 29218
gen 29219
gen 29220
gen 29221
gen 29222
mp 446 29164 29223
intro 29224
* 17 27960
s 29226
= 15759 29227
imp 29228 92
all 29229
imp 29230 92
s 62
* 6 29232
= 29233 432
spec 29229 29232 3452
s 67
* 211 29236
* 1 1
* 1 29238
s 29239
= 29237 29240
* 6 5
s 29242
* 23288 29243
= 29244 1
+ 29238 29239
+ 29238 29246
+ 29238 29247
+ 1 29248
+ 1 29249
+ 1 29250
+ 54 29251
+ 54 29252
* 211 211
* 211 29254
s 29255
* 6 6
* 6 29257
s 29258
= 1 29259
= 29259 1
+ 29252 54
+ 430 431
+ 430 29263
+ 430 29264
+ 5 29265
+ 5 29266
+ 5 29267
+ 54 29268
+ 29269 54
= 29270 1
+ 29251 54
+ 54 29272
+ 29268 54
+ 54 29274
= 29275 322
= 29274 1
+ 54 29250
+ 1 29278
spec 27522 29250 27524
+ 29250 54
+ 1 29281
+ 29267 54
+ 5 29283
= 29284 8
= 29283 1
+ 54 29249
+ 1 29287
spec 27522 29249 27524
+ 29249 54
+ 1 29290
+ 29266 54
+ 5 29292
= 29293 8
= 29292 1
+ 54 29248
+ 1 29296
spec 27522 29248 27524
+ 29248 54
+ 1 29299
+ 29265 54
+ 5 29301
= 29302 8
= 29301 1
+ 54 29247
+ 29238 29305
+ 430 322
+ 430 1
+ 54 29308
= 29307 29309
+ 27960 8
+ 27960 1
+ 5 29312
= 29311 29313
all 29314
spec 34 29238 3452
spec 29315 54 29316
spec 29310 29247 29317
+ 29247 54
+ 29238 29319
+ 29264 54
+ 430 29321
= 29322 29308
= 29321 1
+ 54 29246
+ 29238 29325
spec 29310 29246 29317
+ 29246 54
+ 29238 29328
+ 29263 54
+ 430 29330
= 29331 29308
= 29330 1
+ 54 29239
+ 29238 29334
spec 29310 29239 29317
+ 29239 54
+ 29238 29337
+ 431 54
+ 430 29339
= 29340 29308
+ 431 1
+ 1 431
= 29342 29343
spec 15 29239 3452
spec 29344 54 29345
refl 29338
law 29347
subst 29341 29337 29334 29346 29348
+ 29263 1
+ 430 29342
= 29350 29351
+ 27960 5
+ 29353 1
= 29354 29311
all 29355
spec 23 29238 3452
spec 29356 29239 29357
spec 29352 54 29358
subst 29333 29338 29335 29349 29359
subst 29333 29335 29325 29336 29360
refl 29329
law 29362
subst 29332 29328 29325 29361 29363
+ 29264 1
+ 430 29350
= 29365 29366
spec 29356 29246 29357
spec 29367 54 29368
subst 29324 29329 29326 29364 29369
subst 29324 29326 29305 29327 29370
refl 29320
law 29372
subst 29323 29319 29305 29371 29373
+ 29265 1
+ 430 29365
= 29375 29376
spec 29356 29247 29357
spec 29377 54 29378
subst 29304 29320 29306 29374 29379
subst 29304 29306 29296 29318 29380
refl 29300
law 29382
subst 29303 29299 29296 29381 29383
+ 29266 1
+ 5 29375
= 29385 29386
spec 22 29248 26134
spec 29387 54 29388
subst 29295 29300 29297 29384 29389
subst 29295 29297 29287 29298 29390
refl 29291
law 29392
subst 29294 29290 29287 29391 29393
+ 29267 1
+ 5 29385
= 29395 29396
spec 22 29249 26134
spec 29397 54 29398
subst 29286 29291 29288 29394 29399
subst 29286 29288 29278 29289 29400
refl 29282
law 29402
subst 29285 29281 29278 29401 29403
+ 29268 1
+ 5 29395
= 29405 29406
spec 22 29250 26134
spec 29407 54 29408
subst 29277 29282 29279 29404 29409
subst 29277 29279 29252 29280 29410
refl 29273
law 29412
subst 29276 29272 29252 29411 29413
+ 29269 1
+ 54 29405
= 29415 29416
spec 28007 29251 28008
spec 29417 54 29418
subst 29271 29273 29253 29414 29419
s 29252
= 1 29270
+ 29252 0
s 29423
+ 29269 0
s 29425
= 29426 211
add0 29252
law 29428
refl 29424
law 29430
subst 29427 29423 29252 29429 29431
addS 29252 0
law 29433
subst 29271 29424 29421 29432 29434
refl 29262
law 29436
subst 29422 29262 29421 29435 29437
= 29259 211
= 29258 1
+ 1 29238
+ 1 29441
+ 54 29442
* 322 29443
+ 5 430
+ 5 29445
+ 54 29446
* 10516 29447
= 29448 1
+ 1 29247
+ 29443 29450
+ 5 29264
+ 29447 29452
= 29453 1
+ 29442 29450
+ 54 29455
+ 29446 29452
+ 54 29457
= 29458 322
= 29457 1
+ 29441 29450
+ 1 29461
+ 29445 29452
+ 5 29463
= 29464 8
= 29463 1
+ 29238 29450
+ 1 29467
+ 430 29452
+ 5 29469
= 29470 8
+ 430 8
+ 5 29308
= 29472 29473
spec 29315 1 29316
spec 29474 29247 29475
refl 29468
law 29477
subst 29471 29467 29249 29476 29478
+ 29445 1
= 29480 29473
spec 22 29238 26134
spec 29481 29450 29482
subst 29466 29468 29250 29479 29483
refl 29462
law 29485
subst 29465 29461 29250 29484 29486
+ 29446 1
+ 5 29480
= 29488 29489
spec 22 29441 26134
spec 29490 29450 29491
subst 29460 29462 29251 29487 29492
refl 29456
law 29494
subst 29459 29455 29251 29493 29495
+ 29447 1
+ 54 29488
= 29497 29498
spec 28007 29442 28008
spec 29499 29450 29500
subst 29454 29456 29252 29496 29501
* 54 29443
* 1 29443
+ 29503 29504
* 54 29447
* 5 29447
+ 29506 29507
= 29508 1
+ 29443 29504
+ 29447 29507
= 29511 29497
= 29507 1
* 1 29442
+ 55 29514
* 5 29446
+ 26183 29516
= 29517 1
+ 1 29514
+ 5 29516
= 29520 8
= 29516 1
* 1 29441
+ 29238 29523
* 5 29445
+ 430 29525
= 29526 29308
* 5 8
+ 430 62
= 29528 29529
spec 76 1 26235
spec 29530 29238 29531
refl 29524
law 29533
subst 29527 29523 29246 29532 29534
spec 29530 29441 29531
subst 29522 29524 29247 29535 29536
refl 29519
law 29538
subst 29521 29514 29247 29537 29539
+ 1 29516
= 29517 29541
refl 29515
law 29543
subst 29542 55 1 10199 29544
subst 29518 29519 29450 29540 29545
spec 26249 29442 26250
subst 29513 29515 29450 29546 29547
refl 29510
law 29549
subst 29512 29504 29450 29548 29550
+ 1 29507
= 29508 29552
= 29506 1
* 54 29442
+ 28111 29555
* 54 29446
+ 28111 29557
= 29558 1
+ 54 29555
+ 54 29557
= 29561 322
= 29557 1
* 54 29441
+ 58 29564
* 54 29445
+ 251 29566
= 29567 1
+ 1 29564
+ 5 29566
= 29570 8
= 29566 1
* 54 29238
+ 58 29573
* 54 430
+ 251 29575
= 29576 1
+ 1 29573
+ 5 29575
= 29579 8
spec 59 29238 3452
refl 29578
law 29582
subst 29580 29573 29238 29581 29583
+ 1 29575
= 29576 29585
refl 29574
law 29587
subst 29586 58 1 9952 29588
subst 29577 29578 29441 29584 29589
spec 27490 1 27491
spec 27489 29238 29591
subst 29572 29574 29441 29590 29592
refl 29569
law 29594
subst 29571 29564 29441 29593 29595
+ 1 29566
= 29567 29597
refl 29565
law 29599
subst 29598 58 1 9952 29600
subst 29568 29569 29442 29596 29601
spec 27489 29441 29591
subst 29563 29565 29442 29602 29603
refl 29560
law 29605
subst 29562 29555 29442 29604 29606
+ 1 29557
= 29558 29608
refl 29556
law 29610
subst 29609 28111 54 28126 29611
subst 29559 29560 29443 29607 29612
spec 28133 29442 28134
subst 29554 29556 29443 29613 29614
refl 29505
law 29616
subst 29553 29503 29443 29615 29617
subst 29509 29510 29451 29551 29618
spec 10520 1 10521
spec 10519 29443 29620
subst 29449 29505 29451 29619 29621
subst 29449 29451 29252 29502 29622
* 322 29254
* 10516 29257
= 29625 10517
= 29257 1
* 322 322
* 10516 10516
= 29629 1
+ 322 29441
spec 28006 29441 28558
* 1 322
+ 28131 29633
* 54 10516
* 5 10516
+ 29635 29636
= 29637 1
+ 322 29633
+ 10516 29636
= 29640 28005
= 29636 1
+ 55 29238
+ 26183 430
+ 1 430
= 29644 29645
refl 29643
law 29647
subst 29646 55 1 10199 29648
spec 26249 1 26250
subst 29642 29643 29441 29649 29650
refl 29639
law 29652
subst 29641 29633 29441 29651 29653
+ 1 29636
= 29637 29655
= 29635 1
+ 28111 251
= 29658 1
+ 54 58
+ 54 251
= 29661 322
refl 29660
law 29663
subst 29662 58 1 9952 29664
+ 1 251
= 29658 29666
refl 28132
law 29668
subst 29667 28111 54 28126 29669
subst 29659 29660 322 29665 29670
spec 28133 1 28134
subst 29657 28132 322 29671 29672
refl 29634
law 29674
subst 29656 28131 322 29673 29675
subst 29638 29639 29631 29654 29676
spec 10519 322 29620
subst 29630 29634 29631 29677 29678
subst 29630 29631 29443 29632 29679
* 322 211
* 10516 6
= 29682 10517
refl 29681
law 29684
subst 29683 211 322 18384 29685
* 1 6
= 29257 29687
refl 29254
law 29689
subst 29688 211 322 18384 29690
subst 29627 29681 29628 29686 29691
subst 29627 29628 29443 29680 29692
refl 29624
law 29694
subst 29626 29254 29443 29693 29695
* 1 29257
= 29258 29697
refl 29255
law 29699
subst 29698 211 322 18384 29700
subst 29440 29624 29444 29696 29701
subst 29440 29444 29252 29623 29702
refl 29256
law 29704
subst 29439 29255 29252 29703 29705
subst 29261 29421 29262 29438 29706
subst 29261 29262 29253 29420 29707
subst 29260 29256 29253 29708 29705
+ 54 322
+ 54 29441
* 29710 29711
+ 54 10516
+ 54 29445
* 29713 29714
= 29715 1
+ 1 29450
+ 54 29717
+ 29711 29718
+ 5 29452
+ 54 29720
+ 29714 29721
= 29722 1
+ 29441 29718
+ 54 29724
+ 29445 29721
+ 54 29726
= 29727 322
= 29726 1
+ 29238 29718
+ 1 29730
+ 430 29721
+ 5 29732
= 29733 8
= 29732 1
+ 29238 29717
+ 54 29736
+ 430 29720
+ 54 29738
= 29739 322
= 29738 1
spec 29474 29450 29475
subst 29741 29468 29250 29479 29742
refl 29737
law 29744
subst 29740 29736 29250 29743 29745
spec 29310 29717 29317
subst 29735 29737 29278 29746 29747
refl 29731
law 29749
subst 29734 29730 29278 29748 29750
spec 29481 29718 29482
subst 29729 29731 29279 29751 29752
subst 29729 29279 29252 29280 29753
refl 29725
law 29755
subst 29728 29724 29252 29754 29756
+ 29714 1
+ 54 29480
= 29758 29759
spec 28007 29441 28008
spec 29760 29718 29761
subst 29723 29725 29253 29757 29762
* 54 29711
* 322 29711
+ 29764 29765
* 54 29714
* 10516 29714
+ 29767 29768
= 29769 1
+ 29711 29765
+ 29714 29768
= 29772 29758
= 29768 1
+ 1 29246
+ 29711 29775
+ 5 29263
+ 29714 29777
= 29778 1
+ 29441 29775
+ 54 29780
+ 29445 29777
+ 54 29782
= 29783 322
= 29782 1
+ 29238 29775
+ 1 29786
+ 430 29777
+ 5 29788
= 29789 8
spec 29474 29246 29475
refl 29787
law 29792
subst 29790 29786 29450 29791 29793
spec 29481 29775 29482
subst 29785 29787 29717 29794 29795
refl 29781
law 29797
subst 29784 29780 29717 29796 29798
spec 29760 29775 29761
subst 29779 29781 29718 29799 29800
* 1 29711
+ 29764 29802
* 5 29714
+ 29767 29804
= 29805 1
+ 29711 29802
+ 29714 29804
= 29808 29758
= 29804 1
+ 55 29523
+ 26183 29525
= 29812 1
+ 1 29523
+ 5 29525
= 29815 8
refl 29814
law 29817
subst 29816 29523 29246 29532 29818
+ 1 29525
= 29812 29820
refl 29811
law 29822
subst 29821 55 1 10199 29823
subst 29813 29814 29775 29819 29824
spec 26249 29441 26250
subst 29810 29811 29775 29825 29826
refl 29807
law 29828
subst 29809 29802 29775 29827 29829
+ 1 29804
= 29805 29831
= 29767 1
+ 28111 29564
+ 28111 29566
= 29835 1
+ 54 29564
+ 54 29566
= 29838 322
refl 29837
law 29840
subst 29839 29564 29441 29593 29841
= 29835 29597
refl 29834
law 29844
subst 29843 28111 54 28126 29845
subst 29836 29837 29711 29842 29846
spec 28133 29441 28134
subst 29833 29834 29711 29847 29848
refl 29803
law 29850
subst 29832 29764 29711 29849 29851
subst 29806 29807 29776 29830 29852
spec 10519 29711 29620
subst 29774 29803 29776 29853 29854
subst 29774 29776 29718 29801 29855
refl 29771
law 29857
subst 29773 29765 29718 29856 29858
+ 1 29768
= 29769 29860
refl 29766
law 29862
subst 29861 29764 29711 29849 29863
subst 29770 29771 29719 29859 29864
* 29713 1
+ 58 10517
= 29866 29867
spec 10520 322 10521
spec 29868 29711 29869
subst 29716 29766 29719 29865 29870
subst 29716 29719 29253 29763 29871
* 211 1
s 29873
* 29710 29874
* 29713 29243
= 29876 29866
= 29243 1
+ 29441 54
+ 29445 54
= 29880 1
+ 54 29238
+ 1 29882
spec 27522 29238 27524
+ 29238 54
+ 1 29885
+ 430 54
+ 5 29887
= 29888 8
= 29308 29645
spec 15 29238 3452
spec 29890 54 29891
refl 29886
law 29893
subst 29889 29885 29882 29892 29894
spec 29481 54 29482
subst 29881 29886 29883 29895 29896
subst 29881 29883 29711 29884 29897
s 29441
= 1 29880
+ 29441 0
s 29901
+ 29445 0
s 29903
= 29904 211
add0 29441
law 29906
refl 29902
law 29908
subst 29905 29901 29441 29907 29909
addS 29441 0
law 29911
subst 29881 29902 29899 29910 29912
refl 29879
law 29914
subst 29900 29879 29899 29913 29915
= 29243 211
= 29242 1
* 322 1
* 10516 5
= 29920 1
+ 58 29238
+ 251 430
= 29923 29645
refl 29922
law 29925
subst 29924 58 1 9952 29926
spec 10519 1 29620
subst 29921 29922 29441 29927 29928
= 29242 67
refl 29873
law 29931
subst 29930 211 322 18384 29932
subst 29918 29919 29441 29929 29933
refl 29874
law 29935
subst 29917 29873 29441 29934 29936
subst 29878 29899 29879 29916 29937
subst 29878 29879 29711 29898 29938
refl 29875
law 29940
subst 29877 29874 29711 29939 29941
* 1 29243
= 29244 29943
s 211
= 23288 1
+ 322 54
+ 10516 54
= 29948 1
+ 54 18359
+ 54 18362
= 29951 322
refl 29950
law 29953
subst 29952 18359 322 18361 29954
spec 28006 54 28558
subst 29949 29950 29710 29955 29956
s 322
= 1 29948
+ 322 0
s 29960
+ 10516 0
s 29962
= 29963 211
add0 322
law 29965
refl 29961
law 29967
subst 29964 29960 322 29966 29968
addS 322 0
law 29970
subst 29949 29961 29958 29969 29971
refl 29947
law 29973
subst 29959 29947 29958 29972 29974
= 23288 211
refl 29945
law 29977
subst 29976 211 322 18384 29978
subst 29946 29958 29947 29975 29979
subst 29946 29947 29710 29957 29980
* 29945 29874
refl 29982
law 29983
subst 29944 29945 29710 29981 29984
subst 29245 29875 29712 29942 29985
subst 29245 29712 29253 29872 29986
subst 29245 29253 29256 29709 29987
subst 29241 211 5 17872 29988
mp 29234 29235 29989
intro 29990
mp 29231 3452 29991
intro 29992
gen 29993
mp 214 17865 29994
intro 29995
dne 29996
intro 29997
gen 29998
mp 438 29225 29999
intro 30000
spec 216 1 3452
mp 210 30002 16014
intro 30003
gen 30004
mp 429 30001 30005
intro 30006
imp 416 92
all 30008
= 24849 17
imp 30010 92
all 30011
imp 30012 92
imp 30013 92
imp 706 30014
imp 30015 92
imp 30016 92
all 30017
imp 30018 92
* 211 5
spec 406 30020 3452
spec 30019 17 30021
imp 5293 92
spec 5292 1 3452
imp 24856 714
* 471 1
+ 30026 5
= 30027 602
imp 30028 92
all 30029
imp 30030 92
imp 30031 92
imp 5297 30032
imp 30033 92
imp 30034 5306
all 30035
= 409 609
imp 30037 92
all 30038
imp 30039 92
imp 30040 92
imp 275 30041
imp 30042 92
imp 30043 5316
all 30044
all 30045
spec 420 130 3452
spec 30046 17 30047
spec 30036 5 30048
spec 30025 1 30049
mp 416 30050 3452
mp 284 30024 30051
intro 30052
mp 30023 3452 30053
intro 30054
gen 30055
mp 30009 30022 30056
intro 30057
dne 30058
gen 30059
gen 30060
gen 30061
mp 427 30007 30062
intro 30063
mp 415 3452 24988
intro 30065
dne 30066
mp 275 3452 30067
mp 413 3452 3452
intro 30069
intro 30070
mp 415 3452 30071
intro 30072
dne 30073
spec 554 1 3452
= 1 25001
subst 30076 409 145 3452 25009
subst 5910 409 277 25010 30077
mp 278 30075 30078
intro 30079
mp 556 3452 30080
intro 30081
gen 30082
mp 412 30074 30083
intro 30084
dne 30085
mp 281 30068 30086
intro 30087
intro 30088
gen 30089
gen 30090
gen 30091
gen 30092
mp 421 30064 30093
intro 30094
= 395 186
imp 30096 92
all 30097
imp 30098 92
imp 30099 92
imp 393 30100
imp 30101 92
imp 30102 92
all 30103
imp 30104 92
imp 405 30105
all 30106
= 17877 0
imp 30108 92
all 30109
imp 30110 92
imp 30111 92
imp 17876 30112
imp 30113 92
imp 30114 92
all 30115
imp 30116 92
ind 405
+ 61 0
= 30119 0
imp 30120 92
all 30121
imp 30122 92
imp 30123 92
imp 326 30124
imp 30125 92
spec 30115 0 3452
mp 326 3452 28507
* 211 0
+ 30129 0
= 30130 0
spec 30121 0 3452
* 6 0
+ 30133 0
= 30134 1
mul0 211
law 30136
add0 30129
law 30138
subst 30135 30129 0 30137 30139
mp 30131 30132 30140
intro 30141
mp 30123 30128 30142
intro 30143
mp 30126 30127 30144
intro 30145
mp 30117 30118 30146
+ 661 5
= 30148 389
imp 30149 92
all 30150
imp 30151 92
imp 30152 92
imp 14833 30153
imp 30154 92
imp 30155 92
all 30156
imp 30157 92
mp 399 3452 3452
intro 30159
intro 30160
mp 401 3452 30161
intro 30162
dne 30163
+ 25039 5
= 30165 651
imp 30166 92
all 30167
imp 30168 92
imp 30169 92
imp 4974 30170
imp 30171 92
imp 30172 92
all 30173
imp 30174 92
= 6 389
imp 30176 92
= 23050 651
imp 30178 92
all 30179
imp 30180 92
+ 661 186
= 30182 389
imp 30183 92
all 30184
imp 30185 92
imp 30186 92
imp 30181 30187
imp 30188 92
spec 30173 6 3452
imp 28537 92
= 23055 5
imp 30192 92
all 30193
imp 30194 92
imp 30191 30195
imp 5224 30196
spec 228 6 3452
spec 30197 389 30198
mp 24297 30199 3452
mp 30177 30200 3452
mp 30181 3452 30201
+ 394 6
= 30203 186
spec 30184 1 3452
+ 658 186
= 30206 1
s 395
s 25031
= 30209 211
refl 30208
law 30211
subst 30210 395 17 3452 30212
addS 394 5
law 30214
subst 30207 30208 186 30213 30215
mp 30204 30205 30216
intro 30217
mp 30186 30202 30218
intro 30219
mp 30189 30190 30220
intro 30221
mp 30175 3452 30222
intro 30223
+ 661 0
= 30225 389
imp 30226 92
all 30227
imp 30228 92
imp 30229 92
imp 15684 30230
imp 30231 92
spec 30173 0 3452
spec 326 130 3452
mp 15684 3452 30234
* 389 211
+ 30236 0
= 30237 186
spec 30227 211 3452
+ 25447 0
= 30240 1
+ 394 389
= 25293 1
+ 67 1
+ 67 186
= 30244 30245
= 1 651
= 1 186
refl 6
law 30249
subst 30248 6 389 3452 30250
refl 389
law 30252
subst 30247 389 6 30251 30253
+ 61 6
refl 30255
law 30256
subst 30246 6 389 30254 30257
subst 30243 30203 186 30216 30258
mulS 389 1
law 30260
add0 30236
law 30262
subst 30241 30236 30242 30261 30263
subst 30241 30242 186 30259 30264
mp 30238 30239 30265
intro 30266
mp 30229 30235 30267
intro 30268
mp 30232 30233 30269
intro 30270
mp 30175 3452 30271
intro 30272
mp 30177 30224 30273
intro 30274
dne 30275
mp 30175 3452 30276
intro 30277
gen 30278
mp 398 30164 30279
intro 30280
dne 30281
intro 30282
mp 401 3452 25185
intro 30284
dne 30285
mp 393 30283 30286
mp 30158 3452 30287
intro 30288
gen 30289
mp 404 3452 30290
intro 30291
dne 30292
intro 30293
gen 30294
mp 30107 30147 30295
gen 30296
mp 407 30095 30297
intro 30298
= 8 389
imp 30300 92
all 30301
imp 30302 92
imp 30303 374
imp 335 30304
all 30305
imp 30306 378
imp 30307 92
imp 30308 92
imp 335 30309
imp 30310 92
imp 30311 92
all 30312
imp 30313 92
imp 386 30314
all 30315
imp 1775 374
imp 335 30317
all 30318
imp 30319 218
imp 30320 92
imp 30321 92
imp 335 30322
imp 30323 92
imp 30324 92
all 30325
imp 30326 92
ind 386
= 62 186
imp 30329 92
all 30330
imp 30331 92
imp 1775 30332
imp 335 30333
all 30334
imp 120 92
imp 30335 30336
imp 30337 92
imp 30338 92
imp 326 30339
imp 30340 92
spec 30325 211 3452
= 322 0
imp 30343 92
all 30344
imp 30345 92
spec 199 0 3452
spec 8213 1 8214
spec 8212 0 30348
mp 335 30349 3452
mp 1775 30350 3452
mp 30346 30347 30351
intro 30352
dne 30353
intro 30354
intro 30355
gen 30356
mp 30335 3452 30357
mp 120 30358 24831
intro 30359
mp 30338 30128 30360
intro 30361
mp 30341 30342 30362
intro 30363
mp 30327 30328 30364
= 8 651
imp 30366 92
all 30367
imp 30368 92
imp 30369 374
imp 335 30370
all 30371
imp 725 92
imp 30372 30373
imp 30374 92
imp 30375 92
imp 335 30376
imp 30377 92
imp 30378 92
all 30379
imp 30380 92
* 5 186
= 322 30382
imp 30383 92
all 30384
imp 30385 92
* 17 389
= 62 30387
imp 30388 92
all 30389
imp 30390 92
imp 30303 30391
imp 335 30392
all 30393
= 131 30382
imp 30395 92
all 30396
imp 30397 92
imp 30398 92
imp 30394 30399
imp 30400 92
imp 30401 92
imp 30386 30402
imp 30403 92
spec 30379 29687 3452
spec 341 6 19311
mp 335 30406 3452
spec 326 5 3452
mp 16034 30407 30408
mp 30386 3452 30409
imp 30248 92
spec 14197 186 14199
imp 454 506
imp 335 30413
spec 30414 1 3452
mp 335 30415 3452
spec 357 17 14834
spec 227 186 25542
mp 30303 30418 3452
mp 30411 30419 3452
mp 393 30417 30420
mp 370 30416 30421
mp 374 30412 30422
mp 30391 3452 30423
intro 30424
= 67 30382
spec 30389 5 3452
= 1382 30387
subst 2758 1 186 3452 5185
* 1 389
= 394 30430
spec 69 186 3452
spec 30431 5 30432
subst 30428 186 1 30429 30433
mp 30426 30427 30434
intro 30435
mp 30391 3452 30436
intro 30437
mp 30411 30425 30438
intro 30439
dne 30440
intro 30441
intro 30442
gen 30443
mp 30394 3452 30444
= 8 30382
imp 30446 92
all 30447
imp 30448 92
spec 19518 1 19519
spec 25686 29687 30450
mp 139 30451 3452
spec 365 1 3452
spec 364 6 30453
mp 16034 30454 30408
mp 30449 30452 30455
mp 30398 30445 30456
intro 30457
mp 30401 30410 30458
intro 30459
mp 30404 30405 30460
intro 30461
intro 30462
mp 139 3452 3452
intro 30464
intro 30465
mp 379 3452 30466
intro 30467
dne 30468
mp 139 30463 30469
intro 30470
mp 377 3452 3452
intro 30472
intro 30473
mp 379 3452 30474
intro 30475
dne 30476
mp 377 30471 30477
intro 30478
mp 380 3452 3452
intro 30480
intro 30481
mp 382 3452 30482
intro 30483
dne 30484
mp 380 30479 30485
intro 30486
mp 382 3452 24263
intro 30488
dne 30489
mp 335 30487 30490
intro 30491
mp 383 30492 3452
mp 30381 3452 30493
intro 30494
gen 30495
mp 385 3452 30496
intro 30497
dne 30498
intro 30499
gen 30500
mp 30316 30365 30501
gen 30502
mp 388 30299 30503
intro 30504
+ 14212 1
= 30506 72
imp 30507 92
all 30508
imp 30509 92
= 25 14212
imp 30511 92
all 30512
imp 30513 92
= 131 26926
imp 30515 92
all 30516
imp 30517 92
+ 26926 1
= 30519 5
imp 30520 92
all 30521
imp 30522 92
imp 30523 139
imp 30518 30524
spec 25687 26183 25688
spec 30525 62 30526
= 5 26183
spec 25545 26183 25546
= 1 14212
refl 26183
law 30531
subst 30530 26183 5 21461 30532
mp 30528 30529 30533
mp 30514 30527 30534
= 30519 166
imp 30536 92
all 30537
imp 30538 92
imp 335 30539
imp 14718 30540
= 165 1919
imp 30542 92
all 30543
imp 30544 92
imp 126 30545
imp 25730 30546
all 30547
= 15281 166
imp 30549 92
all 30550
imp 30551 92
imp 126 30552
imp 15727 30553
all 30554
all 30555
spec 175 5 3452
spec 30556 5 30557
spec 30548 54 30558
spec 30541 1 30559
mp 14714 30560 14740
mp 335 30561 3452
mp 30510 30535 30562
intro 30563
gen 30564
gen 30565
mp 366 30505 30566
intro 30567
+ 11592 1
= 30569 18362
imp 30570 92
all 30571
imp 30572 92
= 17396 18
imp 30574 92
all 30575
imp 30576 92
imp 30577 1332
all 30578
spec 184 5 3452
spec 30579 1 30580
spec 182 54 30581
= 187 18362
imp 30583 92
all 30584
imp 30585 92
= 30569 186
imp 30587 92
all 30588
imp 30589 92
+ 11596 1
= 30591 389
imp 30592 92
all 30593
imp 30594 92
= 30591 5
imp 30596 92
all 30597
imp 30598 92
imp 5224 30599
imp 30595 30600
+ 10528 1
= 30602 17
imp 30603 92
all 30604
imp 30605 92
= 30602 5
imp 30607 92
all 30608
imp 30609 92
imp 126 30610
imp 30606 30611
all 30612
spec 143 18362 3452
spec 30613 6 30614
spec 30601 18359 30615
= 18362 6
imp 28540 30599
spec 128 18362 3452
spec 30618 6 30619
subst 30248 6 10516 28551 30250
subst 28540 10516 6 30621 28538
mp 30617 30620 30622
mp 30590 30616 30623
= 7 18362
imp 30625 92
all 30626
imp 30627 92
imp 204 5224
imp 15743 30629
spec 5237 211 5238
spec 30630 18359 30631
mp 191 30632 3452
= 211 18359
spec 18354 18359 18355
subst 18363 18359 322 18361 18375
subst 18353 322 18359 30636 18384
mp 30634 30635 30637
mp 30628 30633 30638
mp 30586 30624 30639
mp 30573 30582 30640
intro 30641
gen 30642
gen 30643
mp 359 30568 30644
intro 30645
= 1431 439
imp 30647 92
all 30648
imp 30649 92
* 130 67
= 30651 72
spec 30648 67 3452
* 145 3084
= 30654 1
* 344 5
* 1919 17
= 30657 1382
refl 30656
law 30659
subst 30658 344 17 3452 30660
= 1 30657
spec 13717 5 13723
subst 30662 30656 30651 30663 30660
subst 30655 30656 72 30661 30664
mp 30652 30653 30665
intro 30666
mp 30650 3452 30667
intro 30668
gen 30669
mp 347 3452 30670
intro 30671
dne 30672
intro 30673
gen 30674
gen 30675
gen 30676
mp 356 30646 30677
intro 30678
+ 28111 1
= 30680 72
imp 30681 92
all 30682
imp 30683 92
= 322 28111
imp 30685 92
all 30686
imp 30687 92
= 30680 5
imp 30689 92
all 30690
imp 30691 92
imp 30692 335
imp 30688 30693
spec 8213 28111 8214
spec 30694 62 30695
= 54 28111
imp 9790 335
spec 128 54 3452
spec 30698 28111 30699
= 1 28111
refl 28111
law 30702
subst 30701 28111 54 28126 30703
mp 30697 30700 30704
mp 30688 30696 30705
= 30680 166
imp 30707 92
all 30708
imp 30709 92
imp 335 30710
imp 583 30711
= 25741 1919
imp 30713 92
all 30714
imp 30715 92
imp 126 30716
imp 450 30717
all 30718
spec 25756 5 25757
spec 30719 54 30720
spec 30712 1 30721
mp 331 30722 3452
mp 335 30723 3452
mp 30684 30706 30724
intro 30725
intro 30726
gen 30727
gen 30728
mp 343 30679 30729
intro 30730
gen 16040
mp 327 30731 30732
intro 30733
= 54 258
imp 30735 92
all 30736
imp 30737 92
imp 30738 92
imp 256 30739
imp 30740 92
= 54 277
imp 30742 92
all 30743
imp 30744 92
imp 30745 92
imp 275 30746
imp 30747 92
s 13701
+ 30749 1
= 30750 291
imp 30751 92
all 30752
imp 30753 92
+ 296 13701
= 54 30755
imp 30756 92
all 30757
imp 30758 92
imp 30759 92
imp 30754 30760
imp 30761 92
imp 30748 30762
imp 269 30763
all 30764
all 30765
imp 30741 92
imp 30766 30767
imp 30768 92
imp 30769 92
imp 30741 30770
imp 30771 92
imp 30772 92
all 30773
imp 30774 92
spec 318 54 3452
s 28111
= 250 30777
imp 30778 92
all 30779
imp 30780 92
* 1 30777
+ 30782 54
= 54 30783
imp 30784 92
all 30785
imp 30786 92
imp 30787 92
imp 30781 30788
imp 30789 92
* 186 54
s 30791
= 7 30792
imp 30793 92
all 30794
imp 30795 92
* 1 30792
+ 30797 5
= 54 30798
imp 30799 92
all 30800
imp 30801 92
imp 30802 92
imp 30796 30803
imp 30804 92
+ 18996 1
* 289 54
s 30807
= 30806 30808
imp 30809 92
all 30810
imp 30811 92
* 1 30808
+ 30813 13634
= 54 30814
imp 30815 92
all 30816
imp 30817 92
imp 30818 92
imp 30812 30819
imp 30820 92
imp 30805 30821
imp 269 30822
all 30823
all 30824
imp 30790 92
imp 30825 30826
imp 30827 92
imp 30828 92
imp 30790 30829
imp 30830 92
spec 30773 54 3452
+ 249 0
= 30833 30777
spec 30779 0 3452
= 30833 1
+ 54 54
= 1 30777
= 30777 1
= 1 30837
= 30837 1
+ 54 0
s 30842
= 30843 211
add0 54
law 30845
refl 30843
law 30847
subst 30844 30842 54 30846 30848
addS 54 0
law 30850
subst 30841 30843 249 30849 30851
refl 30837
law 30853
subst 30840 30837 249 30852 30854
= 30777 211
refl 30777
law 30857
subst 30856 28111 54 28126 30858
subst 30839 249 30837 30855 30859
subst 30838 30777 30837 30860 30858
+ 30837 0
add0 30837
law 30863
= 30833 5915
refl 30833
law 30866
subst 30865 249 30837 30855 30867
subst 30836 30862 30837 30864 30868
subst 30836 30837 30777 30861 30869
mp 30834 30835 30870
intro 30871
mp 30781 3452 30872
* 0 30777
+ 30874 54
= 54 30875
spec 30785 0 3452
= 1 30875
= 30875 1
+ 0 54
spec 3 54 3452
= 30875 18359
= 30874 1
* 0 30837
spec 52 30837 3452
= 30874 51
refl 30874
law 30887
subst 30886 30777 30837 30860 30888
subst 30883 30884 0 30885 30889
refl 30875
law 30891
subst 30882 30874 0 30890 30892
subst 30879 30880 54 30881 30893
subst 30878 30875 54 30894 30892
mp 30876 30877 30895
intro 30896
mp 30787 30873 30897
intro 30898
mp 30790 3452 30899
mp 30825 3452 24328
mp 30790 30901 30899
intro 30902
mp 30828 30900 30903
intro 30904
mp 30831 30832 30905
intro 30906
mp 30775 30776 30907
intro 30908
gen 30909
mp 321 30734 30910
intro 30911
imp 135 92
= 239 238
= 238 20954
imp 30915 14886
imp 28512 30916
= 20954 239
imp 30918 1613
imp 1332 30919
all 30920
spec 244 5 3452
spec 30921 17 30922
spec 30917 1 30923
imp 30373 454
spec 224 17 3452
spec 30925 5 30926
mp 30913 30927 3452
mp 465 30924 30928
* 130 6
= 1 30930
refl 238
law 30932
subst 30931 238 239 3452 30933
mp 30914 30929 30934
subst 1690 5 17 30935 9803
mp 37 3452 30936
intro 30937
= 20954 238
imp 30939 3032
imp 150 30940
* 145 211
= 30942 239
imp 30943 15498
imp 17414 30944
all 30945
spec 244 17 3452
spec 30946 5 30947
spec 30941 1 30948
mp 135 30949 3452
mp 240 30950 3452
mp 37 3452 30951
intro 30952
mp 30913 30938 30953
intro 30954
dne 30955
intro 30956
gen 30957
gen 30958
gen 30959
mp 248 30912 30960
intro 30961
= 29687 0
= 145 146
= 1 10535
refl 11601
law 30966
subst 30965 11601 130 15228 30967
subst 30964 0 1 8231 30968
subst 5845 131 17 3452 30969
intro 30970
= 30244 0
= 26763 0
imp 30973 209
spec 236 67 3452
spec 30974 1 30975
+ 3084 5
= 30977 1
= 1 30382
mulS 1 5
law 30980
refl 29687
law 30982
subst 30979 29687 30244 30981 30983
subst 30978 29687 0 3452 30984
mp 30972 30976 30985
mp 209 30971 30986
intro 30987
+ 30930 29687
+ 30930 0
= 30989 30990
+ 1 30382
= 30992 5915
= 30382 0
imp 30993 30994
+ 1 30387
= 30996 13
= 30387 5
imp 30997 30998
all 30999
spec 46 29687 3452
spec 31000 0 31001
spec 30995 30930 31002
* 145 186
+ 31004 30382
= 31005 1
* 131 6
* 17265 186
= 31008 1
* 17 6
* 130 186
= 31011 1
+ 31004 0
= 1 31013
add0 30930
law 31015
refl 30990
law 31017
subst 31014 30990 30930 31016 31018
= 1 31004
refl 30930
law 31021
subst 31020 30930 31010 3452 31022
subst 31012 30930 30990 31019 31023
* 1 186
= 31008 31025
refl 31007
law 31027
subst 31026 131 17 3452 31028
subst 31009 31010 30990 31024 31029
+ 13634 130
+ 67 31031
+ 1 31032
= 1 31008
* 5923 10516
+ 5 145
* 31036 11586
= 31037 1
+ 1 67
+ 31039 31031
+ 28780 1
+ 5 26763
= 31041 31042
spec 22 67 26134
spec 31043 31031 31044
* 1 10516
* 130 10516
+ 31046 31047
* 5 11586
* 145 11586
+ 31049 31050
= 31051 1
+ 31039 31047
+ 28780 31050
= 31054 31041
= 31050 1
+ 130 13634
spec 16522 13634 16523
+ 26926 166
+ 8664 164
= 31060 1
+ 130 166
+ 145 164
= 31063 146
refl 31062
law 31065
subst 31064 166 13634 18990 31066
= 31060 19139
spec 56 130 3452
refl 31059
law 31070
subst 31068 26926 130 31069 31071
subst 31061 31062 31057 31067 31072
* 145 322
+ 8664 1431
= 31074 31075
spec 28847 54 28848
spec 31076 5 31077
subst 31056 31059 31057 31073 31078
subst 31056 31057 31031 31058 31079
refl 31053
law 31081
subst 31055 31047 31031 31080 31082
+ 1 31050
= 31051 31084
= 31049 1
+ 55 67
+ 26183 3084
+ 1 3084
= 31088 31089
refl 31087
law 31091
subst 31090 55 1 10199 31092
spec 26249 5 26250
subst 31086 31087 31039 31093 31094
refl 31048
law 31096
subst 31085 31046 31039 31095 31097
subst 31052 31053 31040 31083 31098
* 31036 1
+ 62 1431
= 31100 31101
spec 82 130 26260
spec 31102 10516 31103
subst 31038 31048 31040 31099 31104
subst 31038 31040 31033 31045 31105
* 5923 6
* 31036 186
= 31108 31100
refl 31107
law 31110
subst 31109 6 10516 28551 31111
spec 16522 1 16523
subst 31026 131 5923 31113 31028
subst 31009 31107 31035 31112 31114
subst 31009 31035 31033 31106 31115
subst 31034 31007 31033 31116 31028
+ 31031 31039
+ 2136 145
+ 31119 28780
= 31120 1
+ 67 130
+ 1 31122
+ 13634 31123
+ 3084 145
+ 5 31125
+ 2136 31126
= 31127 1
+ 13634 31122
+ 1 31129
+ 2136 31125
+ 5 31131
= 31132 8
+ 2136 26763
+ 3084 18984
= 31134 31135
spec 28953 67 28954
spec 31136 130 31137
refl 31130
law 31139
subst 31133 31129 31032 31138 31140
spec 28953 1 28954
spec 27994 31122 31142
subst 31128 31130 31033 31141 31143
+ 130 31039
+ 13634 31145
+ 145 28780
+ 2136 31147
= 31148 18984
= 31147 1
+ 130 67
+ 1 31151
+ 145 3084
+ 5 31153
= 31154 8
spec 16522 67 16523
refl 31152
law 31157
subst 31155 31151 31122 31156 31158
spec 21718 67 26537
subst 31150 31152 31123 31159 31160
refl 31146
law 31162
subst 31149 31145 31123 31161 31163
+ 31119 1
+ 2136 146
= 31165 31166
+ 887 5
+ 31168 1
= 31169 28949
all 31170
spec 23 13634 3452
spec 31171 130 31172
spec 31167 31039 31173
subst 31121 31146 31124 31164 31174
subst 31121 31124 31033 31144 31175
+ 31031 29687
+ 31119 30382
= 31178 31165
= 30382 1
= 30382 62
subst 31181 6 10516 28551 30983
subst 31180 31046 31039 31095 31182
refl 31177
law 31184
subst 31179 29687 31039 31183 31185
= 31005 30992
= 31004 1
= 31004 1431
subst 31189 6 10516 28551 31022
subst 31188 31047 31031 31080 31190
refl 30989
law 31192
subst 31187 30930 31031 31191 31193
subst 31006 31177 31118 31186 31194
subst 31006 31118 31033 31176 31195
subst 31006 31033 31007 31117 31196
subst 31006 31007 30990 31030 31197
mp 30991 31003 31198
mp 30963 30988 31199
mp 3032 3452 31200
intro 31201
gen 31202
mp 134 3452 31203
intro 31204
dne 31205
intro 31206
intro 31207
gen 31208
gen 31209
gen 31210
mp 245 30962 31211
intro 31212
+ 5 211
= 31214 0
= 211 0
imp 31215 31216
imp 235 31217
all 31218
= 5915 0
imp 31220 1471
ind 235
mp 31221 31222 16010
= 9 0
nz 8
law 31225
s 18
= 31227 1
+ 17 6
= 1 31229
addS 5 1
law 31231
refl 31214
law 31233
subst 31230 31214 9 31232 31234
subst 31228 31214 0 3452 31235
mp 31224 31226 31236
intro 31237
dne 31238
intro 31239
intro 31240
gen 31241
mp 31219 31223 31242
gen 31243
mp 237 31213 31244
intro 31245
spec 5237 1 5238
spec 6595 5 31247
spec 6273 1 6274
mp 126 31249 3452
mp 205 31250 3452
mp 204 31248 31251
mp 222 31252 3452
mp 5211 5212 31253
intro 31254
dne 31255
intro 31256
intro 31257
gen 31258
gen 31259
mp 233 31246 31260
intro 31261
mp 210 30002 3452
spec 1712 1 3452
+ 651 5
= 31265 1
= 1 151
refl 153
law 31268
subst 31267 153 17 3452 31269
subst 1802 17 153 31270 9110
= 31265 146
+ 54 5923
+ 130 211
+ 145 6
= 1 31275
= 31275 1
+ 145 10516
= 31278 1
+ 54 17265
= 31280 322
refl 21714
law 31282
subst 31281 131 5923 31113 31283
+ 145 322
+ 54 146
= 31285 31286
spec 26529 54 26530
spec 31287 1 31288
subst 31279 21714 31273 31284 31289
= 31275 146
refl 31274
law 31292
subst 31291 211 322 18384 31293
subst 31277 21713 31273 31290 31294
subst 31276 31274 31273 31295 31293
+ 19126 1
+ 10492 5
= 31298 1
+ 10492 1
= 31300 31286
spec 28007 130 28008
spec 31301 1 31302
subst 31299 21714 31273 31284 31303
= 31265 13
refl 755
law 31306
subst 31305 389 19126 19167 31307
subst 31266 31297 31273 31304 31308
subst 31266 31273 31274 31296 31309
subst 31272 211 5 17872 31310
subst 31266 153 17 31271 31311
mp 6590 31264 31312
intro 31313
mp 1714 3452 31314
intro 31315
gen 31316
mp 214 31263 31317
intro 31318
dne 31319
mp 6593 3452 31320
intro 31321
= 130 131
subst 31323 0 1 8231 21496
subst 5756 25 5 3452 31324
mp 37 3452 31325
intro 31326
dne 31327
mp 6593 3452 31328
intro 31329
mp 210 31322 31330
intro 31331
dne 31332
mp 6593 3452 31333
intro 31334
gen 31335
mp 125 3452 31336
intro 31337
dne 31338
intro 31339
intro 31340
gen 31341
gen 31342
mp 229 31262 31343
intro 31344
imp 204 92
= 8 186
imp 31347 92
all 31348
imp 31349 92
imp 31346 31350
all 31351
imp 224 31352
all 31353
imp 115 92
imp 31355 1775
all 31356
ind 224
mp 115 3452 5667
intro 31359
dne 31360
intro 31361
gen 31362
mp 31357 31358 31363
spec 193 1 3452
spec 192 17 31365
spec 30925 1 3452
imp 725 15707
spec 193 17 3452
spec 31368 1 31369
mp 139 31370 3452
subst 5234 211 5 17872 31371
mp 6593 3452 31372
intro 31373
mp 378 31367 31374
mp 370 31366 31375
subst 30369 211 5 17872 31376
mp 14749 3452 31377
intro 31378
gen 31379
mp 214 31263 31380
intro 31381
dne 31382
mp 31350 3452 31383
intro 31384
spec 115 6 3452
subst 30303 0 1 8231 31386
mp 31350 3452 31387
intro 31388
mp 210 31385 31389
intro 31390
dne 31391
intro 31392
gen 31393
intro 31394
gen 31395
mp 31354 31364 31396
mp 225 31345 31397
intro 31398
imp 31216 92
= 6 211
imp 31401 92
all 31402
imp 31403 92
imp 31400 31404
imp 216 31405
all 31406
= 0 211
imp 31408 92
all 31409
imp 31410 92
imp 1484 31411
ind 216
dne 20140
intro 31414
mp 31412 31413 31415
= 211 211
spec 31402 1 3452
refl 211
law 31419
mp 31417 31418 31420
intro 31421
intro 31422
intro 31423
gen 31424
mp 31407 31416 31425
mp 217 31399 31426
intro 31427
mp 204 31248 3452
spec 127 5 19375
subst 1690 5 1 3452 9803
mp 2758 31430 31431
mp 222 31429 31432
mp 5211 5212 31433
intro 31434
intro 31435
gen 31436
gen 31437
mp 208 31428 31438
intro 31439
nz 1
law 31441
= 31214 16438
+ 1 6
= 31444 5915
= 6 0
imp 31445 31446
+ 1 186
= 31448 13
= 186 5
imp 31449 31450
all 31451
spec 46 211 3452
spec 31452 0 31453
spec 31447 5 31454
= 31229 1
= 1 11599
refl 16438
law 31458
subst 31457 16438 5 16440 31459
subst 28522 5 16438 31460 3452
+ 17 10516
= 31462 1
+ 17 322
= 31464 28531
spec 26373 54 26374
spec 31465 1 31466
subst 31463 27521 28519 28529 31467
= 31229 25
subst 31469 211 322 18384 31234
subst 31456 27520 28519 31468 31470
subst 31456 28519 7 28556 31471
subst 31456 7 16438 31461 31472
mp 31443 31455 31473
mp 31216 31442 31474
mp 92 3452 31475
intro 31476
gen 31477
mp 197 3452 31478
intro 31479
dne 31480
intro 31481
gen 31482
mp 200 31440 31483
intro 31484
spec 15741 1 3452
+ 389 5
= 31487 211
= 1 153
refl 25
law 31490
subst 31489 25 5 3452 31491
subst 1690 5 25 31492 9803
= 31487 1
+ 54 42
s 25
s 153
= 1 31497
= 31497 1
+ 42 54
+ 5913 54
= 31501 1
+ 1 11586
spec 27522 17 27524
+ 1 11592
+ 5 11596
= 31506 8
refl 31505
law 31508
subst 31507 11592 11586 11595 31509
+ 5913 1
= 31511 26371
spec 22 17 26134
spec 31512 54 31513
subst 31502 31505 31503 31510 31514
subst 31502 31503 31495 31504 31515
s 42
= 1 31501
+ 42 0
s 31519
+ 5913 0
s 31521
= 31522 211
add0 42
law 31524
refl 31520
law 31526
subst 31523 31519 42 31525 31527
addS 42 0
law 31529
subst 31502 31520 31517 31528 31530
refl 31500
law 31532
subst 31518 31500 31517 31531 31533
= 31497 211
refl 31496
law 31536
subst 31535 25 42 16927 31537
subst 31499 31517 31500 31534 31538
subst 31499 31500 31495 31516 31539
subst 31498 31496 31495 31540 31537
+ 19126 5
= 31542 1
+ 54 153
= 31544 322
refl 28531
law 31546
subst 31545 25 42 16927 31547
= 31297 21714
spec 28007 17 28008
spec 31549 1 31550
subst 31543 28531 31495 31548 31551
= 31487 13
refl 187
law 31554
subst 31553 186 11586 11615 31555
subst 31494 28530 31495 31552 31556
subst 31494 31495 31496 31541 31557
subst 31488 25 5 31493 31558
mp 188 31486 31559
intro 31560
mp 15743 3452 31561
intro 31562
gen 31563
mp 125 3452 31564
intro 31565
dne 31566
intro 31567
gen 31568
gen 31569
mp 194 31485 31570
intro 31571
spec 148 1 3452
+ 131 5
= 31574 18
= 17396 131
= 17265 130
imp 31576 31577
= 23819 8
= 23818 5
imp 31579 31580
all 31581
spec 40 131 3452
spec 31582 17 31583
spec 31578 5 31584
+ 17265 17
= 31586 1
+ 1 5913
+ 151 5
= 1 31589
= 31589 1
+ 17184 5
= 31592 1
+ 5 5923
spec 32 130 26389
+ 17 17265
= 31596 25
refl 26371
law 31598
subst 31597 131 5923 31113 31599
+ 17184 1
+ 17 146
= 31601 31602
spec 26092 130 26093
spec 31603 1 31604
subst 31593 26371 31594 31600 31605
subst 31593 31594 31588 31595 31606
= 31589 13
refl 177
law 31609
subst 31608 153 5913 17209 31610
subst 31591 31511 31588 31607 31611
subst 31590 177 31588 31612 31610
+ 5923 5
+ 31036 17
= 31615 1
+ 1 153
+ 5 151
= 31618 8
refl 31617
law 31620
subst 31619 153 5913 17209 31621
+ 31036 1
= 31623 21717
spec 22 130 26134
spec 31624 5 31625
subst 31616 31617 31588 31622 31626
= 31586 42
refl 31574
law 31629
subst 31628 131 5923 31113 31630
subst 31587 31614 31588 31627 31631
subst 31587 31588 177 31613 31632
subst 31587 177 18 3452 31633
mp 31575 31585 31634
mp 132 31573 31635
intro 31636
mp 150 3452 31637
intro 31638
gen 31639
mp 180 3452 31640
intro 31641
dne 31642
intro 31643
gen 31644
gen 31645
gen 31646
mp 185 31572 31647
intro 31648
= 19068 164
imp 31650 92
all 31651
imp 31652 92
= 19080 1141
imp 31654 92
all 31655
imp 31656 92
+ 13634 1431
+ 1141 31658
= 31659 164
spec 31655 31658 3452
+ 2136 67
+ 11056 31662
= 31663 1061
= 1 12779
refl 565
law 31666
subst 31665 565 145 3452 31667
subst 2598 145 565 31668 5627
* 12779 5
+ 2136 31670
+ 11056 31671
* 12779 1
= 31672 31673
= 1 17265
refl 131
law 31676
subst 31675 131 17 3452 31677
subst 1802 17 131 31678 9110
= 31672 1
+ 13634 887
+ 15918 31681
+ 67 31682
* 565 131
* 12779 17265
= 1 31685
= 31685 1
+ 5 285
* 31688 5923
+ 17 602
* 31690 31036
= 31691 1
+ 67 13634
+ 15918 887
+ 31693 31694
+ 3084 2136
+ 940 14370
+ 31696 31697
= 31698 1
+ 13634 31694
+ 67 31700
+ 2136 31697
+ 3084 31702
= 31703 26763
+ 2136 26063
+ 940 18984
= 31705 31706
spec 28953 15918 28954
spec 31707 887 31708
refl 31701
law 31710
subst 31704 31700 31682 31709 31711
+ 31696 1
= 31713 31135
spec 26873 13634 26874
spec 31714 31694 31715
subst 31699 31701 31683 31712 31716
* 5 5923
* 285 5923
+ 31718 31719
* 17 31036
* 602 31036
+ 31721 31722
= 31723 1
+ 31693 31719
+ 31696 31722
= 31726 31713
= 31722 1
+ 1286 1141
+ 14516 11056
= 31730 1
+ 15918 1141
+ 940 11056
= 31733 26063
spec 26598 130 26599
refl 31732
law 31736
subst 31734 1141 887 31735 31737
+ 1 11056
= 31730 31739
refl 31729
law 31741
subst 31740 1286 15918 26600 31742
subst 31731 31732 31694 31738 31743
* 602 8
+ 14516 1557
= 31745 31746
spec 17679 1 17680
spec 31747 130 31748
subst 31728 31729 31694 31744 31749
refl 31725
law 31751
subst 31727 31719 31694 31750 31752
+ 1 31722
= 31723 31754
= 31721 1
+ 62 13634
+ 72 2136
= 31758 18985
refl 31757
law 31760
subst 31759 62 67 13671 31761
spec 26199 1 26200
spec 75 130 31763
subst 31756 31757 31693 31762 31764
refl 31720
law 31766
subst 31755 31718 31693 31765 31767
subst 31724 31725 31695 31753 31768
* 31690 1
+ 73 1557
= 31770 31771
* 153 1
+ 344 62
= 31773 31774
all 31775
spec 83 5 3452
spec 31776 285 31777
spec 31772 5923 31778
subst 31692 31720 31695 31769 31779
subst 31692 31695 31683 31717 31780
* 31688 131
* 31690 17265
= 31783 31770
refl 31782
law 31785
subst 31784 131 5923 31113 31786
* 1 17265
= 31685 31788
spec 10499 5 10500
refl 31684
law 31791
subst 31789 565 31688 31790 31792
subst 31687 31782 31689 31787 31793
subst 31687 31689 31683 31781 31794
subst 31686 31684 31683 31795 31792
+ 15918 13634
+ 67 31797
+ 887 31798
+ 940 2136
+ 3084 31800
+ 14370 31801
= 31802 1
+ 887 31797
+ 67 31804
+ 14370 31800
+ 3084 31806
= 31807 26763
= 31806 1
+ 887 13634
+ 15918 31810
+ 14370 2136
+ 940 31812
= 31813 26063
+ 14370 1
+ 1 14370
= 31815 31816
spec 15 887 3452
spec 31817 13634 31818
refl 31811
law 31820
subst 31814 31810 31681 31819 31821
+ 14370 26063
+ 940 31815
= 31823 31824
+ 14467 8
+ 14467 1
+ 5 31827
= 31826 31828
all 31829
spec 34 887 3452
spec 31830 15918 31831
spec 31825 13634 31832
subst 31809 31811 31682 31822 31833
refl 31805
law 31835
subst 31808 31804 31682 31834 31836
+ 14370 26763
+ 3084 31815
= 31838 31839
spec 31830 67 31831
spec 31840 31797 31841
subst 31803 31805 31683 31837 31842
* 565 1
+ 13634 31844
+ 887 31845
+ 14370 31671
= 31847 31815
= 31671 1
+ 67 15918
+ 13634 31850
+ 3084 940
+ 2136 31852
= 31853 1
+ 13634 15918
+ 67 31855
+ 2136 940
+ 3084 31857
= 31858 26763
spec 18986 15918 18987
refl 31856
law 31861
subst 31859 31855 31797 31860 31862
spec 31136 15918 31137
subst 31854 31856 31798 31863 31864
= 31671 18984
= 31670 1
* 31688 1
* 31690 5
= 31869 1
+ 62 1286
+ 72 14516
= 31872 1
+ 67 1286
+ 3084 14516
= 31875 26763
refl 31874
law 31877
subst 31876 1286 15918 26600 31878
= 31872 17648
refl 31871
law 31881
subst 31880 62 67 13671 31882
subst 31873 31874 31850 31879 31883
spec 31772 1 31778
subst 31870 31871 31850 31884 31885
= 31670 67
refl 31844
law 31888
subst 31887 565 31688 31790 31889
subst 31867 31868 31850 31886 31890
refl 31845
law 31892
subst 31866 31844 31850 31891 31893
subst 31849 31851 31798 31865 31894
refl 31846
law 31896
subst 31848 31845 31798 31895 31897
+ 1 31671
= 31672 31899
+ 1141 31845
refl 31901
law 31902
subst 31900 1141 887 31735 31903
subst 31680 31846 31799 31898 31904
subst 31680 31799 31683 31843 31905
subst 31680 31683 31684 31796 31906
subst 31674 131 17 31679 31907
subst 31664 565 145 31669 31908
mp 31660 31661 31909
intro 31910
mp 31657 3452 31911
intro 31912
gen 31913
mp 134 3452 31914
intro 31915
dne 31916
mp 31653 3452 31917
intro 31918
gen 31919
mp 149 3452 31920
intro 31921
dne 31922
intro 31923
intro 31924
gen 31925
gen 31926
gen 31927
gen 31928
mp 176 31649 31929
intro 31930
+ 21679 1
= 31932 151
imp 31933 92
all 31934
imp 31935 92
+ 1144 1
= 31937 21679
imp 31938 92
all 31939
imp 31940 92
+ 21679 8
= 31942 151
spec 31939 8 3452
+ 1144 18
= 31945 5923
+ 12779 1
= 31945 31947
= 31945 1
+ 5 21709
+ 1 31950
+ 565 131
+ 12779 17265
= 1 31953
= 31953 1
+ 31688 5923
+ 31690 31036
= 31957 1
+ 1 21709
+ 5 31959
spec 32 21709 26389
+ 285 5923
+ 5 31962
+ 602 31036
+ 17 31964
= 31965 25
= 31964 1
+ 1 21679
+ 5 1144
= 31969 8
spec 10499 130 10500
refl 31968
law 31972
subst 31970 21679 21709 31971 31973
+ 609 8
+ 5 2235
= 31975 31976
all 31977
spec 34 285 3452
spec 31978 1 31979
spec 16885 130 31980
subst 31967 31968 31959 31974 31981
refl 31963
law 31983
subst 31966 31962 31959 31982 31984
+ 31690 1
+ 17 1506
= 31986 31987
spec 26092 285 26093
spec 31988 5923 31989
subst 31958 31963 31960 31985 31990
subst 31958 31960 31951 31961 31991
+ 31688 131
+ 31690 17265
= 31994 31986
refl 31993
law 31996
subst 31995 131 5923 31113 31997
+ 1 17265
= 31953 31999
refl 31952
law 32001
subst 32000 565 31688 31790 32002
subst 31955 31993 31956 31998 32003
subst 31955 31956 31951 31992 32004
subst 31954 31952 31951 32005 32002
+ 21709 13
+ 145 602
+ 32008 17333
= 32009 1
+ 1 31688
+ 130 32011
+ 5 31690
+ 145 32013
= 32014 1
+ 130 31688
+ 1 32016
+ 145 31690
+ 5 32018
= 32019 8
+ 145 25
= 32021 31602
spec 26529 5 26530
spec 32022 285 32023
refl 32017
law 32025
subst 32020 32016 31950 32024 32026
spec 21718 31688 26537
subst 32015 32017 31951 32027 32028
+ 285 13
+ 130 32030
+ 602 17333
+ 145 32032
= 32033 146
= 32032 1
+ 1 565
+ 5 12779
= 32037 8
refl 32036
law 32039
subst 32038 565 31688 31790 32040
spec 16885 5 31980
subst 32035 32036 32011 32041 32042
refl 32031
law 32044
subst 32034 32030 32011 32043 32045
+ 32008 1
+ 145 1506
= 32047 32048
= 17406 26526
all 32050
spec 23 130 3452
spec 32051 285 32052
spec 32049 13 32053
subst 32010 32031 32012 32046 32054
subst 32010 32012 31951 32029 32055
+ 21709 8
+ 32008 18
= 32058 32047
refl 32057
law 32060
subst 32059 8 13 17359 32061
+ 1 18
= 31945 32063
refl 31942
law 32065
subst 32064 21679 21709 31971 32066
subst 31949 32057 32007 32062 32067
subst 31949 32007 31951 32056 32068
subst 31949 31951 31952 32006 32069
subst 31948 131 17 31679 32070
subst 31946 565 145 31669 32071
mp 31943 31944 32072
intro 32073
mp 31941 3452 32074
intro 32075
gen 32076
mp 134 3452 32077
intro 32078
dne 32079
mp 31936 3452 32080
intro 32081
gen 32082
mp 149 3452 32083
intro 32084
dne 32085
intro 32086
intro 32087
gen 32088
gen 32089
gen 32090
gen 32091
mp 163 31931 32092
intro 32093
= 21716 17
spec 15725 8 3452
+ 285 18
= 32097 1
= 32097 13
= 1 23818
subst 32100 17265 130 3452 23936
subst 5789 130 17265 32101 6813
+ 1 31036
+ 23818 5
= 1 32104
= 32104 1
+ 24111 5
= 32107 1
+ 5 15851
spec 32 145 26389
+ 17 565
= 32111 25
spec 10529 1 10530
refl 21717
law 32114
subst 32112 146 15851 32113 32115
+ 24111 1
+ 17 1347
= 32117 32118
spec 26092 145 26093
spec 32119 1 32120
subst 32108 21717 32109 32116 32121
subst 32108 32109 32103 32110 32122
= 32104 13
spec 10529 5 10530
refl 17396
law 32126
subst 32124 17265 31036 32125 32127
subst 32106 31623 32103 32123 32128
subst 32105 17396 32103 32129 32127
+ 145 13
+ 285 17333
= 32132 1
+ 5 23818
= 32134 8
refl 31999
law 32136
subst 32135 17265 31036 32125 32137
spec 16886 1 16887
spec 26528 5 32139
subst 32133 31999 32103 32138 32140
= 32097 1347
refl 21716
law 32143
subst 32142 8 13 17359 32144
subst 32098 32131 32103 32141 32145
subst 32098 32103 17396 32130 32146
subst 32099 17265 130 32102 32147
subst 32098 131 17 31679 32148
mp 32095 32096 32149
intro 32150
mp 15727 3452 32151
intro 32152
gen 32153
mp 134 3452 32154
intro 32155
dne 32156
mp 1332 3452 32157
intro 32158
gen 32159
mp 134 3452 32160
intro 32161
dne 32162
intro 32163
intro 32164
gen 32165
gen 32166
gen 32167
mp 144 32094 32168
intro 32169
= 16438 1
spec 124 0 3452
= 11599 1
subst 32173 5 1 3452 16440
mp 32171 32172 32174
intro 32175
intro 32176
gen 32177
gen 32178
mp 129 32170 32179
intro 32180
= 18359 211
spec 118 54 3452
= 1 6
subst 32184 211 322 18384 31420
subst 18364 322 211 32185 18361
mp 32182 32183 32186
intro 32187
gen 32188
mp 121 32181 32189
intro 32190
spec 113 1 3452
mp 3 32192 15427
intro 32193
gen 32194
mp 116 32191 32195
intro 32196
= 5915 1
spec 108 0 3452
mp 32198 32199 5917
intro 32200
gen 32201
mp 111 32197 32202
intro 32203
spec 103 0 3452
mp 49 32205 11812
intro 32206
gen 32207
mp 106 32204 32208
intro 32209
spec 98 1 3452
mp 59 32211 9952
intro 32212
gen 32213
mp 101 32210 32214
intro 32215
spec 93 54 3452
mp 56 32217 10199
intro 32218
gen 32219
mp 96 32216 32220
intro 32221
* 72 211
* 17 239
= 32223 32224
imp 87 32225
all 32226
* 62 0
* 5 48
= 32228 32229
ind 87
* 72 0
= 32232 1
= 15216 73
= 1 2554
refl 48
law 32236
subst 32235 48 0 11812 32237
refl 2554
law 32239
subst 32234 0 48 32238 32240
= 1 15216
mul0 5
law 32243
subst 32242 2554 0 32244 32240
subst 5195 2554 32229 32241 32245
mul0 62
law 32247
subst 32233 0 32229 32246 32248
mp 32230 32231 32249
* 439 6
= 32251 1
+ 85 72
* 439 5
+ 32254 439
= 32255 1
+ 86 72
+ 29168 439
= 32258 1
+ 62 5
* 17 32260
+ 72 17
* 130 32262
= 32263 344
= 1 31010
mulS 5 1
law 32266
refl 239
law 32268
subst 32265 239 32260 32267 32269
refl 32261
law 32271
subst 32264 32260 239 32270 32272
= 1 32263
* 130 1788
+ 29168 344
= 32275 32276
spec 26938 62 26939
spec 32277 5 32278
subst 32274 32261 32257 32279 32272
subst 32259 32261 32224 32273 32280
= 32255 28331
refl 32253
law 32283
subst 32282 85 86 3452 32284
subst 32256 32257 32224 32281 32285
mulS 72 1
law 32287
subst 32252 32253 32224 32286 32288
intro 32289
gen 32290
mp 32227 32250 32291
gen 32292
gen 32293
mp 90 32222 32294
intro 32295
* 2334 5
= 32297 1
* 1 18
* 5 2334
= 32300 1
+ 1382 67
+ 13634 3084
= 32303 1
+ 73 67
+ 166 3084
= 32306 15176
spec 69 1 3452
spec 68 5 32308
refl 32305
law 32310
subst 32307 67 62 32309 32311
= 32303 31089
spec 68 17 32308
refl 32302
law 32315
subst 32313 1382 73 32314 32316
subst 32304 32305 80 32312 32317
* 5 131
+ 13634 62
= 32319 32320
spec 76 17 26235
spec 32321 5 32322
subst 32301 32302 80 32318 32323
* 2334 1
* 1 2334
= 32325 32326
spec 69 18 3452
spec 32327 1 32328
subst 32298 32299 80 32324 32329
gen 32330
gen 32331
gen 32332
mp 84 32296 32333
intro 32334
* 17 31214
+ 72 238
= 32336 32337
imp 75 32338
all 32339
* 5 5915
+ 62 2554
= 32341 32342
ind 75
* 17 16438
= 32345 1
= 72 1
+ 62 0
+ 72 0
= 32349 1788
refl 32348
law 32351
subst 32350 0 2554 32245 32352
= 1 32349
add0 62
law 32355
subst 32354 32348 62 32356 32352
subst 32347 32348 32342 32353 32357
= 32345 73
refl 32341
law 32360
subst 32359 5915 1 5917 32361
subst 32346 62 32342 32358 32362
mp 32343 32344 32363
* 130 31229
= 32365 1
* 17 9
* 130 31227
= 32368 1
+ 71 17
* 130 18
+ 32371 130
= 32372 1
+ 74 17
+ 439 166
+ 32375 130
= 32376 1
+ 73 17
+ 72 32378
+ 166 130
+ 439 32380
= 32381 1982
mulS 17 1
law 32383
subst 30931 238 32378 32384 30933
refl 32379
law 32386
subst 32382 32378 238 32385 32387
+ 32375 1
+ 439 15176
= 32389 32390
+ 15479 1
+ 2013 8
= 32392 32393
all 32394
spec 23 72 3452
spec 32395 73 32396
spec 32391 17 32397
subst 32377 32379 32337 32388 32398
= 32372 5923
refl 32370
law 32401
subst 32400 71 74 3452 32402
subst 32373 32374 32337 32399 32403
mulS 17 8
law 32405
subst 32369 32370 32337 32404 32406
= 32365 344
refl 32336
law 32409
subst 32408 31214 9 31232 32410
subst 32366 32367 32337 32407 32411
intro 32412
gen 32413
mp 32340 32364 32414
gen 32415
gen 32416
mp 78 32335 32417
intro 32418
= 239 30020
imp 68 32420
all 32421
= 48 51
ind 68
= 2554 1
subst 19483 51 0 19482 19485
subst 32425 0 51 32426 11812
mp 32423 32424 32427
= 31010 1
= 32262 1
+ 67 5
* 6 17
= 1 32432
spec 65 1 3452
spec 64 5 32434
refl 30020
law 32436
subst 32433 30020 32431 32435 32437
= 32262 42
refl 32260
law 32440
subst 32439 62 67 3452 32441
subst 32430 32431 30020 32438 32442
subst 32429 32260 30020 32443 32267
intro 32444
gen 32445
mp 32422 32428 32446
gen 32447
mp 70 32419 32448
intro 32449
* 6 211
+ 239 211
= 32451 32452
imp 64 32453
all 32454
+ 48 0
= 30129 32456
ind 64
= 30133 1
+ 2554 0
= 1 32460
add0 48
law 32462
refl 32456
law 32464
subst 32461 32456 48 32463 32465
subst 5195 48 32456 32466 32238
subst 32459 0 32456 32467 30137
mp 32457 32458 32468
* 186 6
= 32470 1
+ 15756 186
= 32472 1
+ 63 6
+ 72 5
+ 32475 186
= 32476 1
+ 63 5
s 32478
+ 32475 17
s 32480
= 32481 1
+ 32260 1
s 32483
+ 32262 5
s 32485
= 32486 1
+ 32260 211
+ 32262 6
= 32489 31444
refl 32488
law 32491
subst 32490 32260 239 32270 32492
= 1 32489
addS 32260 1
law 32495
subst 32494 32488 32484 32496 32492
subst 32487 32488 32452 32493 32497
= 32481 211
+ 32475 1
+ 1788 5
= 32500 32501
+ 535 1
+ 1982 5
= 32503 32504
all 32505
spec 29 62 3452
spec 32506 1 32507
spec 32502 5 32508
refl 32479
law 32510
subst 32499 32478 32483 32509 32511
subst 32482 32484 32452 32498 32512
addS 63 5
law 32514
subst 32477 32479 32452 32513 32515
= 32472 31448
subst 32517 61 63 3452 30257
subst 32473 32474 32452 32516 32518
mulS 6 1
law 32520
subst 32471 30255 32452 32519 32521
intro 32522
gen 32523
mp 32455 32469 32524
gen 32525
mp 66 32450 32526
intro 32527
* 54 211
= 32529 211
imp 59 32530
all 32531
* 54 0
= 32533 0
ind 59
mul0 54
law 32536
mp 32534 32535 32537
* 54 6
= 32539 1
+ 58 54
+ 251 54
= 32542 1
+ 58 0
s 32544
+ 251 0
s 32546
= 32547 1
subst 18377 58 1 3452 18379
= 32547 211
add0 58
law 32551
refl 32545
law 32553
subst 32550 32544 58 32552 32554
subst 32548 18349 211 32549 32555
addS 58 0
law 32557
subst 32543 32545 211 32556 32558
mulS 54 1
law 32560
subst 32540 32541 211 32559 32561
intro 32562
gen 32563
mp 32532 32538 32564
mp 60 32528 32565
intro 32566
= 26183 1
+ 48 1
+ 2554 5
= 32570 1
= 32570 13
refl 32569
law 32573
subst 32572 48 0 11812 32574
subst 32571 2 1 15427 32575
mulS 1 0
law 32577
subst 32568 32569 1 32576 32578
gen 32579
mp 57 32567 32580
intro 32581
* 0 211
= 32583 0
imp 52 32584
all 32585
* 0 0
= 32587 0
ind 52
mul0 0
law 32590
mp 32588 32589 32591
* 0 6
= 32593 1
+ 51 0
+ 15430 0
= 32596 1
add0 51
law 32598
subst 32597 51 0 3452 32599
mulS 0 1
law 32601
subst 32594 32595 0 32600 32602
intro 32603
gen 32604
mp 32586 32592 32605
mp 53 32582 32606
intro 32607
gen 11812
mp 50 32608 32609
intro 32610
= 131 25
imp 32612 3032
= 146 8
imp 32614 15498
all 32615
spec 40 17 3452
spec 32616 5 32617
spec 32613 1 32618
= 153 1
spec 14 5 18360
subst 5914 13 8 32621 3452
subst 32620 42 8 32622 16927
mp 36 32619 32623
intro 32624
gen 32625
gen 32626
gen 32627
mp 47 32611 32628
intro 32629
+ 17 211
= 32631 31214
imp 32632 37
imp 38 32633
all 32634
= 16438 5915
imp 32636 122
ind 38
subst 32173 5915 1 5917 3452
subst 2028 16438 1 32639 31460
intro 32640
mp 32637 32638 32641
= 31496 9
inj 25 8
law 32644
+ 130 6
= 32646 1
subst 32647 31214 9 31232 3452
= 1 32646
addS 17 1
law 32650
refl 32631
law 32652
subst 32649 32631 31496 32651 32653
subst 31499 32631 9 32648 32654
mp 32643 32645 32655
mp 36 3452 32656
intro 32657
intro 32658
gen 32659
mp 32635 32642 32660
gen 32661
gen 32662
mp 41 32630 32663
intro 32664
+ 130 18
= 32666 1
+ 2334 5
= 32668 1
+ 17333 1
+ 17458 1
= 32671 26790
spec 26092 17 26093
spec 32672 1 32673
= 32668 13
spec 11593 5 11594
refl 19
law 32677
subst 32675 18 17333 32676 32678
subst 32669 32670 31 32674 32679
= 1 32668
+ 2334 1
= 32682 26789
spec 21733 5 21734
spec 32683 1 32684
subst 32681 19 20 32685 32678
subst 32667 19 31 32680 32686
gen 32687
gen 32688
gen 32689
mp 35 32665 32690
intro 32691
+ 17 13
+ 153 17
= 1 32694
spec 21733 1 21734
spec 26091 5 32696
refl 26
law 32698
subst 32695 26 32693 32697 32699
= 32666 131
refl 20
law 32702
subst 32701 8 13 17359 32703
subst 32667 32693 26 32700 32704
subst 32669 20 26 32705 32685
gen 32706
gen 32707
gen 32708
mp 30 32692 32709
intro 32710
+ 18 211
+ 17 31214
= 32712 32713
imp 21 32714
all 32715
+ 8 0
+ 5 5915
= 32717 32718
ind 21
+ 18 0
= 32721 1
= 18 25
= 1 16438
refl 5915
law 32725
subst 32724 5915 1 5917 32726
subst 32723 1 5915 32727 6761
add0 8
law 32729
subst 32722 8 32718 32728 32730
mp 32719 32720 32731
+ 2334 6
= 32733 1
s 19
s 32668
= 32736 1
s 20
s 32666
= 32739 1
+ 17 9
+ 130 31227
= 32742 131
refl 32741
law 32744
subst 32743 9 31214 31235 32745
= 1 32742
addS 17 8
law 32748
subst 32747 32741 32738 32749 32745
subst 32740 32741 32713 32746 32750
= 32736 211
refl 32735
law 32753
subst 32752 19 20 3452 32754
subst 32737 32738 32713 32751 32755
addS 18 1
law 32757
subst 32734 32735 32713 32756 32758
intro 32759
gen 32760
mp 32716 32732 32761
gen 32762
gen 32763
mp 24 32711 32764
intro 32765
= 31214 28514
imp 14 32767
all 32768
= 5915 2
ind 14
= 1 6749
subst 32772 2 1 15427 6756
subst 32171 1 2 32773 5917
mp 32770 32771 32774
s 13
= 1 28517
spec 11 1 3452
spec 10 5 32778
subst 32777 28514 32776 32779 28562
= 31227 211
refl 9
law 32782
subst 32781 8 13 3452 32783
subst 31228 32776 28514 32780 32784
subst 31456 9 28514 32785 31232
intro 32786
gen 32787
mp 32769 32775 32788
gen 32789
mp 16 32766 32790
intro 32791
+ 6 211
s 31214
= 32793 32794
imp 10 32795
all 32796
+ 211 0
= 32798 18365
ind 10
+ 6 0
= 32801 1
subst 31401 1 5915 32727 31420
add0 211
law 32804
subst 32802 211 18365 32803 32805
mp 32799 32800 32806
+ 186 6
= 32808 1
s 7
s 28520
= 32811 1
s 9
s 31227
= 32814 211
refl 32813
law 32816
subst 32815 9 31214 31235 32817
= 32811 211
refl 32810
law 32820
subst 32819 7 9 3452 32821
subst 32812 32813 32794 32818 32822
addS 6 1
law 32824
subst 32809 32810 32794 32823 32825
intro 32826
gen 32827
mp 32797 32807 32828
gen 32829
mp 12 32792 32830
intro 32831
+ 0 211
= 32833 211
imp 3 32834
all 32835
= 6751 0
ind 3
mp 32837 32838 6753
+ 0 6
= 32840 1
s 2
s 6749
= 32843 211
refl 32842
law 32845
subst 32844 2 1 3452 32846
addS 0 1
law 32848
subst 32841 32842 211 32847 32849
intro 32850
gen 32851
mp 32836 32839 32852
mp 4 32832 32853"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n12) + n16) = n0) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n2))) → False)) → False) → (((∀ n16 : Nat, ((n1 = ((n16 * (Nat.succ ((Nat.succ n12) * n2))) + n13)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n4))) → False)) → False) → (((∀ n16 : Nat, ((n3 = ((n16 * (Nat.succ ((Nat.succ n12) * n4))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n12) * n6))) → False)) → False) → (((∀ n16 : Nat, ((n5 = ((n16 * (Nat.succ ((Nat.succ n12) * n6))) + n15)) → False)) → False) → False)) → False) → ((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = n13) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((n16 * n17) = n13) → False)) → False) → (((n16 = (Nat.succ 0)) → False) → (n16 = n13)))) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n14) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n14) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ (n19 * n13)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * n13))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n14) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n14) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n12) + n16) = n0) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n0) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n2))) → False)) → False) → (((∀ n16 : Nat, ((n1 = ((n16 * (Nat.succ ((Nat.succ n12) * n2))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n13) * n2))) → False)) → False) → (((∀ n16 : Nat, ((n1 = ((n16 * (Nat.succ ((Nat.succ n13) * n2))) + n15)) → False)) → False) → False)) → False) → ((n14 = n15) → (n12 = n13)))))))))) → (((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n12) + n16) = n0) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n6))) → False)) → False) → (((∀ n16 : Nat, ((n5 = ((n16 * (Nat.succ ((Nat.succ n12) * n6))) + n13)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n8))) → False)) → False) → (((∀ n16 : Nat, ((n7 = ((n16 * (Nat.succ ((Nat.succ n12) * n8))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n8))) → False)) → False) → (((∀ n16 : Nat, ((n7 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n8))) + n15)) → False)) → False) → False)) → False) → (n15 = (n14 * n13)))))))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n0) * n8))) + n9)) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n10) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = n10)))) → False)) → False) → ((∀ n12 : Nat, ((((((∀ n13 : Nat, (((n10 + n13) = (Nat.succ 0)) → False)) → False) → (n11 = 0)) → (((((n9 = 0) → (n11 = 0)) → (((((∀ n13 : Nat, (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n11) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * n10)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n10))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n11) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n11) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n13 * n12) = n9) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = n10) → False)) → False) → (((n9 = 0) → False) → (((∀ n13 : Nat, (((n10 * n13) = n12) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n10) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = n10)))) → False)) → False) → False) → (n11 = 0)) → False)) → False) → (((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n12) * n2))) → False)) → False) → (((∀ n14 : Nat, ((n1 = ((n14 * (Nat.succ ((Nat.succ n12) * n2))) + n10)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n4))) → False)) → False) → (((∀ n14 : Nat, ((n3 = ((n14 * (Nat.succ ((Nat.succ n12) * n4))) + n13)) → False)) → False) → False)) → False) → (n11 = n13)))))) → (((((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n12) * n2))) → False)) → False) → (((∀ n13 : Nat, ((n1 = ((n13 * (Nat.succ ((Nat.succ n12) * n2))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (n11 = 0)) → False)) → False))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n12) + n16) = n0)) → (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n2)))) ∧ (∃ n16 : Nat, (n1 = ((n16 * (Nat.succ ((Nat.succ n12) * n2))) + n13)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n4)))) ∧ (∃ n16 : Nat, (n3 = ((n16 * (Nat.succ ((Nat.succ n12) * n4))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n12) * n6)))) ∧ (∃ n16 : Nat, (n5 = ((n16 * (Nat.succ ((Nat.succ n12) * n6))) + n15)))) → (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = n13)) ∧ (∀ n16 : Nat, ((∃ n17 : Nat, ((n16 * n17) = n13)) → (((n16 = (Nat.succ 0)) → False) → (n16 = n13))))) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n14)) ∧ (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n14)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ (n19 * n13)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * n13))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n14) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n14) * n17))) + n15)))))))))))))))))) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n12) + n16) = n0)) → ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n0)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n2)))) ∧ (∃ n16 : Nat, (n1 = ((n16 * (Nat.succ ((Nat.succ n12) * n2))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n13) * n2)))) ∧ (∃ n16 : Nat, (n1 = ((n16 * (Nat.succ ((Nat.succ n13) * n2))) + n15)))) → ((n14 = n15) → (n12 = n13)))))))))) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n12) + n16) = n0)) → (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n6)))) ∧ (∃ n16 : Nat, (n5 = ((n16 * (Nat.succ ((Nat.succ n12) * n6))) + n13)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n8)))) ∧ (∃ n16 : Nat, (n7 = ((n16 * (Nat.succ ((Nat.succ n12) * n8))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n8)))) ∧ (∃ n16 : Nat, (n7 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n8))) + n15)))) → (n15 = (n14 * n13)))))))))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n0) * n8))) + n9)))) → (((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = n10)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n10)) → (((n12 = (Nat.succ 0)) → False) → (n12 = n10))))) → (∃ n12 : Nat, (((∃ n13 : Nat, ((n10 + n13) = (Nat.succ 0))) → (n11 = 0)) ∧ (((n9 = 0) → (n11 = 0)) ∧ ((∃ n13 : Nat, ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n11)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * n10)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n10))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n11) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n11) * n15))) + n13)))))))) ∧ ((n13 * n12) = n9))) ∧ ((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = n10)) → (((n9 = 0) → False) → ((∃ n13 : Nat, ((n10 * n13) = n12)) → False)))))))) ∧ ((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = n10)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n10)) → (((n12 = (Nat.succ 0)) → False) → (n12 = n10))))) → False) → (n11 = 0))) → ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n12) * n2)))) ∧ (∃ n14 : Nat, (n1 = ((n14 * (Nat.succ ((Nat.succ n12) * n2))) + n10)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n4)))) ∧ (∃ n14 : Nat, (n3 = ((n14 * (Nat.succ ((Nat.succ n12) * n4))) + n13)))) → (n11 = n13)))))) ∧ (((∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n0)) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n12) * n2)))) ∧ (∃ n13 : Nat, (n1 = ((n13 * (Nat.succ ((Nat.succ n12) * n2))) + n10)))))) → False) → (n11 = 0))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))))) :=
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
