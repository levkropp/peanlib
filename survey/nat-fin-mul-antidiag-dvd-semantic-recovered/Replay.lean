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
* 83 6
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 14 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
v n5
s 101
+ 102 2
s 26
* 104 6
s 105
= 103 106
imp 107 10
all 108
imp 109 10
* 2 106
+ 111 101
= 14 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 110 117
imp 118 10
= 32 33
imp 120 10
all 121
imp 122 10
* 1 4
s 124
= 25 125
imp 126 10
all 127
imp 128 10
* 2 125
+ 130 14
= 101 131
imp 132 10
all 133
imp 134 10
imp 135 10
imp 129 136
imp 137 10
v n10
* 1 139
s 140
= 32 141
imp 142 10
all 143
imp 144 10
v n11
* 2 141
+ 147 6
= 146 148
imp 149 10
all 150
imp 151 10
imp 152 10
imp 145 153
imp 154 10
* 14 6
s 156
+ 157 2
s 1
* 159 4
s 160
= 158 161
imp 162 10
all 163
imp 164 10
* 2 161
+ 166 156
= 101 167
imp 168 10
all 169
imp 170 10
imp 171 10
imp 165 172
imp 173 10
imp 174 10
imp 155 175
imp 176 10
imp 177 10
imp 138 178
imp 179 10
imp 180 10
all 181
imp 182 10
imp 183 10
all 184
imp 185 10
imp 123 186
all 187
imp 188 10
imp 119 189
imp 190 10
imp 191 10
imp 100 192
imp 193 10
imp 194 10
all 195
imp 196 10
imp 197 10
all 198
imp 199 10
= 14 82
imp 201 10
= 25 4
imp 203 10
all 204
imp 205 10
* 24 101
s 207
= 32 208
imp 209 10
all 210
imp 211 10
* 2 208
+ 213 6
= 26 214
imp 215 10
all 216
imp 217 10
imp 218 10
imp 212 219
imp 220 10
* 6 2
= 222 0
imp 223 10
all 224
imp 225 10
imp 221 226
imp 206 227
imp 202 228
imp 200 229
all 230
all 231
all 232
all 233
all 234
all 235
imp 236 10
imp 81 237
imp 238 10"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
s 51
+ 717 1
* 51 5
s 719
= 718 720
imp 721 89
all 722
imp 723 89
* 1 720
+ 725 51
= 17 726
imp 727 89
all 728
imp 729 89
imp 730 89
imp 724 731
imp 732 89
s 561
* 734 5
s 735
= 665 736
imp 737 89
all 738
imp 739 89
* 1 736
+ 741 112
= 17 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 740 747
imp 748 89
= 7 563
imp 750 89
all 751
imp 752 89
* 283 690
s 754
= 7 755
imp 756 89
all 757
imp 758 89
v n9
* 1 755
+ 761 5
= 760 762
imp 763 89
all 764
imp 765 89
imp 766 89
imp 759 767
imp 768 89
+ 407 1
s 283
* 771 127
s 772
= 770 773
imp 774 89
all 775
imp 776 89
* 1 773
+ 778 69
= 364 779
imp 780 89
all 781
imp 782 89
imp 783 89
imp 777 784
imp 785 89
imp 786 89
imp 769 787
imp 788 89
imp 789 89
imp 469 790
imp 791 89
imp 792 89
all 793
imp 794 89
imp 795 89
all 796
imp 797 89
imp 753 798
all 799
imp 800 89
imp 749 801
imp 802 89
imp 803 89
imp 733 804
imp 805 89
imp 806 89
all 807
imp 808 89
imp 809 89
all 810
imp 811 89
s 512
* 813 5
s 814
= 562 815
imp 816 89
all 817
imp 818 89
* 1 815
+ 820 127
= 17 821
imp 822 89
all 823
imp 824 89
imp 825 89
imp 819 826
imp 827 89
= 7 519
imp 829 89
all 830
imp 831 89
v n10
* 283 833
s 834
= 7 835
imp 836 89
all 837
imp 838 89
v n11
* 1 835
+ 841 5
= 840 842
imp 843 89
all 844
imp 845 89
imp 846 89
imp 839 847
imp 848 89
imp 849 787
imp 850 89
imp 851 89
imp 469 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
imp 832 860
all 861
imp 862 89
imp 828 863
imp 864 89
imp 865 89
imp 733 866
imp 867 89
imp 868 89
all 869
imp 870 89
imp 871 89
all 872
imp 873 89
* 561 364
s 875
= 7 876
imp 877 89
all 878
imp 879 89
* 1 876
+ 881 5
= 512 882
imp 883 89
all 884
imp 885 89
imp 886 89
imp 880 887
imp 888 89
= 17 59
imp 890 89
imp 889 891
imp 892 89
imp 893 89
imp 874 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 899 89
all 900
imp 901 89
imp 812 902
all 903
all 904
all 905
all 906
= 70 5
imp 908 89
all 909
imp 910 89
= 238 5
imp 912 89
all 913
imp 914 89
imp 911 915
imp 242 916
all 917
all 918
all 919
+ 563 1
= 921 815
imp 922 89
all 923
imp 924 89
+ 820 364
= 17 926
imp 927 89
all 928
imp 929 89
imp 930 89
imp 925 931
imp 932 89
imp 933 863
imp 934 89
imp 935 89
imp 733 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
= 169 127
imp 945 89
all 946
imp 947 89
= 7 381
imp 949 89
all 950
imp 951 89
* 1 381
+ 953 5
= 512 954
imp 955 89
all 956
imp 957 89
imp 958 89
imp 952 959
imp 960 89
imp 961 416
imp 948 962
imp 944 963
all 964
all 965
all 966
all 967
all 968
all 969
= 17 0
imp 971 89
imp 972 963
imp 944 973
all 974
all 975
all 976
all 977
all 978
all 979
hyp
mp 716 981 981
mp 980 982 981
intro 983
intro 984
+ 813 1
s 519
* 987 5
s 988
= 986 989
imp 990 89
all 991
imp 992 89
* 1 989
+ 994 512
= 17 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 993 1000
imp 1001 89
= 7 690
imp 1003 89
all 1004
imp 1005 89
* 283 840
s 1007
= 7 1008
imp 1009 89
all 1010
imp 1011 89
v n12
* 1 1008
+ 1014 5
= 1013 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
imp 1012 1020
imp 1021 89
imp 1022 787
imp 1023 89
imp 1024 89
imp 469 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
all 1031
imp 1032 89
imp 1006 1033
all 1034
imp 1035 89
imp 1002 1036
imp 1037 89
imp 1038 89
imp 733 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
= 665 364
imp 1048 89
all 1049
imp 1050 89
* 283 512
s 1052
= 7 1053
imp 1054 89
all 1055
imp 1056 89
* 1 1053
+ 1058 5
= 519 1059
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
imp 1057 1064
imp 1065 89
imp 1066 497
imp 1051 1067
imp 1047 1068
+ 987 1
s 690
* 1071 5
s 1072
= 1070 1073
imp 1074 89
all 1075
imp 1076 89
* 1 1073
+ 1078 519
= 17 1079
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
imp 1077 1084
imp 1085 89
= 7 760
imp 1087 89
all 1088
imp 1089 89
* 283 1013
s 1091
= 7 1092
imp 1093 89
all 1094
imp 1095 89
v n13
* 1 1092
+ 1098 5
= 1097 1099
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
imp 1096 1104
imp 1105 89
imp 1106 787
imp 1107 89
imp 1108 89
imp 469 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1090 1117
all 1118
imp 1119 89
imp 1086 1120
imp 1121 89
imp 1122 89
imp 733 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 699 368
imp 683 1132
imp 1131 1133
all 1134
s 760
* 1136 5
s 1137
= 921 1138
imp 1139 89
all 1140
imp 1141 89
* 1 1138
+ 1143 364
= 17 1144
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
imp 1142 1149
imp 1150 89
= 7 833
imp 1152 89
all 1153
imp 1154 89
* 283 1097
s 1156
= 7 1157
imp 1158 89
all 1159
imp 1160 89
v n14
* 1 1157
+ 1163 5
= 1162 1164
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
imp 1161 1169
imp 1170 89
imp 1171 787
imp 1172 89
imp 1173 89
imp 469 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
imp 1155 1182
all 1183
imp 1184 89
imp 1151 1185
imp 1186 89
imp 1187 89
imp 733 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
= 169 519
imp 1197 89
all 1198
imp 1199 89
* 168 690
s 1201
= 7 1202
imp 1203 89
all 1204
imp 1205 89
* 1 1202
+ 1207 5
= 760 1208
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
imp 1206 1213
imp 1214 89
imp 1215 416
imp 1200 1216
imp 1196 1217
all 1218
all 1219
* 283 1162
s 1221
= 7 1222
imp 1223 89
all 1224
imp 1225 89
v n15
* 1 1222
+ 1228 5
= 1227 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1226 1234
imp 1235 89
imp 1236 787
imp 1237 89
imp 1238 89
imp 469 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 832 1247
all 1248
imp 1249 89
imp 933 1250
imp 1251 89
imp 1252 89
imp 733 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
* 168 760
s 1262
= 7 1263
imp 1264 89
all 1265
imp 1266 89
* 1 1263
+ 1268 5
= 833 1269
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
imp 1267 1274
imp 1275 89
imp 1276 416
imp 948 1277
imp 1261 1278
all 1279
all 1280
all 1281
v n16
= 1283 842
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
imp 839 1288
imp 1289 89
imp 1290 787
imp 1291 89
imp 1292 89
imp 469 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 832 1301
all 1302
imp 1303 89
imp 933 1304
imp 1305 89
imp 1306 89
imp 733 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
= 840 954
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
imp 952 1320
imp 1321 89
imp 1322 416
imp 948 1323
imp 1315 1324
all 1325
all 1326
all 1327
all 1328
spec 969 364 981
spec 1329 127 1330
spec 1282 112 1331
spec 1220 17 1332
spec 1135 5 1333
spec 1069 1 1334
mp 944 1335 981
mp 948 1336 981
mp 961 1337 981
intro 1338
intro 1339
intro 1340
intro 1341
gen 1342
gen 1343
gen 1344
gen 1345
gen 1346
gen 1347
mp 980 985 1348
intro 1349
s 813
* 1351 5
s 1352
= 921 1353
imp 1354 89
all 1355
imp 1356 89
* 1 1353
+ 1358 364
= 17 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1357 1364
imp 1365 89
= 7 987
imp 1367 89
all 1368
imp 1369 89
imp 1370 860
all 1371
imp 1372 89
imp 1366 1373
imp 1374 89
imp 1375 89
imp 733 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
= 169 561
imp 1385 89
all 1386
imp 1387 89
imp 1388 962
imp 1384 1389
all 1390
all 1391
all 1392
imp 967 1393
all 1394
= 921 720
imp 1396 89
all 1397
imp 1398 89
+ 725 364
= 17 1400
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
imp 1399 1405
imp 1406 89
= 7 0
imp 1408 89
all 1409
imp 1410 89
* 283 760
s 1412
= 7 1413
imp 1414 89
all 1415
imp 1416 89
* 1 1413
+ 1418 5
= 833 1419
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
imp 1417 1424
imp 1425 89
imp 1426 787
imp 1427 89
imp 1428 89
imp 469 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1411 1437
all 1438
imp 1439 89
imp 1407 1440
imp 1441 89
imp 1442 89
imp 733 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
= 169 0
imp 1452 89
all 1453
imp 1454 89
= 364 643
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
imp 641 1460
imp 1461 89
imp 1462 416
imp 1455 1463
imp 1451 1464
all 1465
all 1466
all 1467
ind 967
= 169 17
imp 1470 89
all 1471
imp 1472 89
spec 181 5 981
= 2 17
imp 1475 89
all 1476
imp 1477 89
= 665 0
imp 1479 89
all 1480
imp 1481 89
= 665 5
imp 1483 89
all 1484
imp 1485 89
imp 97 1486
imp 1482 1487
= 562 17
imp 1489 89
all 1490
imp 1491 89
= 562 5
imp 1493 89
all 1494
imp 1495 89
imp 108 1496
imp 1492 1497
all 1498
spec 125 6 981
spec 1499 0 1500
spec 1488 5 1501
mp 1455 1502 981
spec 97 5 981
mp 1478 1503 1504
mp 1473 1474 1505
intro 1506
dne 1507
intro 1508
intro 1509
intro 1510
gen 1511
gen 1512
gen 1513
mp 1468 1469 1514
= 562 1073
imp 1516 89
all 1517
imp 1518 89
+ 1078 127
= 17 1520
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
imp 1519 1525
imp 1526 89
imp 1527 1120
imp 1528 89
imp 1529 89
imp 733 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 813 519
s 1539
= 7 1540
imp 1541 89
all 1542
imp 1543 89
* 1 1540
+ 1545 5
= 690 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1544 1551
imp 1552 89
= 127 59
imp 1554 89
imp 1553 1555
imp 1556 89
imp 1557 89
imp 1538 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
s 987
* 1566 5
s 1567
= 665 1568
imp 1569 89
all 1570
imp 1571 89
* 1 1568
+ 1573 112
= 17 1574
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
imp 1572 1579
imp 1580 89
= 7 1071
imp 1582 89
all 1583
imp 1584 89
imp 1585 1033
all 1586
imp 1587 89
imp 1581 1588
imp 1589 89
imp 1590 89
imp 733 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
= 562 1138
imp 1600 89
all 1601
imp 1602 89
+ 1143 127
= 17 1604
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
imp 1603 1609
imp 1610 89
imp 1611 1185
imp 1612 89
imp 1613 89
imp 733 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
* 987 690
s 1623
= 7 1624
imp 1625 89
all 1626
imp 1627 89
* 1 1624
+ 1629 5
= 760 1630
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
imp 1628 1635
imp 1636 89
imp 1637 891
imp 1638 89
imp 1639 89
imp 1622 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1599 1648
imp 753 1117
all 1650
imp 1651 89
imp 749 1652
imp 1653 89
imp 1654 89
imp 733 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 828 1250
imp 1664 89
imp 1665 89
imp 733 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
* 561 760
s 1675
= 7 1676
imp 1677 89
all 1678
imp 1679 89
* 1 1676
+ 1681 5
= 833 1682
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
imp 1680 1687
imp 1688 89
imp 1689 891
imp 1690 89
imp 1691 89
imp 1674 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1663 1700
all 1701
= 1162 762
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 759 1707
imp 1708 89
imp 1709 787
imp 1710 89
imp 1711 89
imp 469 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 753 1720
all 1721
imp 1722 89
imp 749 1723
imp 1724 89
imp 1725 89
imp 733 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 828 1304
imp 1735 89
imp 1736 89
imp 733 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
= 840 882
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 880 1750
imp 1751 89
imp 1752 891
imp 1753 89
imp 1754 89
imp 1745 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 1734 1763
all 1764
all 1765
spec 906 364 981
spec 1766 127 1767
spec 1702 112 1768
spec 1649 17 1769
mp 1384 1770 981
= 70 127
imp 1772 89
all 1773
imp 1774 89
= 238 364
imp 1776 89
all 1777
imp 1778 89
* 127 1
= 1780 5
imp 1781 89
all 1782
imp 1783 89
= 1 364
refl 127
law 1786
subst 1785 127 59 981 1787
= 112 364
imp 1789 89
= 70 69
imp 1791 89
all 1792
imp 1793 89
= 1780 112
imp 1795 89
all 1796
imp 1797 89
imp 915 1784
imp 1798 1799
* 364 1
= 1801 17
imp 1802 89
all 1803
imp 1804 89
= 1801 5
imp 1806 89
all 1807
imp 1808 89
imp 911 1809
imp 1805 1810
all 1811
spec 919 17 981
spec 1812 5 1813
spec 1800 59 1814
* 561 519
s 1816
= 665 1817
imp 1818 89
all 1819
imp 1820 89
* 1 1817
+ 1822 112
= 690 1823
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
imp 1821 1828
imp 1829 89
= 562 512
imp 1831 89
all 1832
imp 1833 89
= 921 519
imp 1835 89
all 1836
imp 1837 89
* 563 690
s 1839
= 7 1840
imp 1841 89
all 1842
imp 1843 89
* 1 1840
+ 1845 5
= 760 1846
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
imp 1844 1851
imp 1852 89
imp 1853 416
imp 1838 1854
imp 1196 1855
s 833
* 1857 5
s 1858
= 986 1859
imp 1860 89
all 1861
imp 1862 89
* 1 1859
+ 1864 512
= 17 1865
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
imp 1863 1870
imp 1871 89
= 7 840
imp 1873 89
all 1874
imp 1875 89
imp 1876 1247
all 1877
imp 1878 89
imp 1872 1879
imp 1880 89
imp 1881 89
imp 733 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
= 169 690
imp 1891 89
all 1892
imp 1893 89
imp 1276 497
imp 1894 1895
imp 1890 1896
all 1897
s 840
* 1899 5
s 1900
= 921 1901
imp 1902 89
all 1903
imp 1904 89
* 1 1901
+ 1906 364
= 17 1907
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
imp 1905 1912
imp 1913 89
= 7 1013
imp 1915 89
all 1916
imp 1917 89
* 283 1227
s 1919
= 7 1920
imp 1921 89
all 1922
imp 1923 89
* 1 1920
+ 1925 5
= 1283 1926
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
imp 1924 1931
imp 1932 89
imp 1933 787
imp 1934 89
imp 1935 89
imp 469 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1918 1944
all 1945
imp 1946 89
imp 1914 1947
imp 1948 89
imp 1949 89
imp 733 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
= 169 760
imp 1959 89
all 1960
imp 1961 89
* 168 833
s 1963
= 7 1964
imp 1965 89
all 1966
imp 1967 89
* 1 1964
+ 1969 5
= 840 1970
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
imp 1968 1975
imp 1976 89
imp 1977 416
imp 1962 1978
imp 1958 1979
all 1980
all 1981
spec 1982 5 981
spec 1898 112 1983
spec 1856 17 1984
mp 1538 1985 981
= 128 512
imp 1987 89
all 1988
imp 1989 89
+ 364 1
= 1991 5
imp 1992 89
all 1993
imp 1994 89
= 127 1
imp 1996 89
= 921 5
imp 1998 89
all 1999
imp 2000 89
imp 1997 2001
imp 1995 2002
spec 210 112 981
spec 2003 364 2004
= 562 813
imp 2006 89
all 2007
imp 2008 89
= 921 6
imp 2010 89
all 2011
imp 2012 89
imp 2013 1995
spec 252 112 981
spec 2014 364 2015
mp 2009 2016 981
mp 1990 2005 2017
mp 1790 2018 981
mp 1834 1986 2019
mp 1830 2020 981
mp 242 1815 2021
= 59 59
spec 1792 1 981
refl 59
law 2025
mp 2023 2024 2026
intro 2027
mp 1794 2022 2028
mp 246 981 2029
intro 2030
= 59 348
imp 2032 89
all 2033
imp 2034 89
= 1 112
= 665 1540
imp 2037 89
all 2038
imp 2039 89
+ 1545 112
= 690 2041
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
imp 2040 2046
imp 2047 89
= 562 1624
imp 2049 89
all 2050
imp 2051 89
+ 1629 127
= 760 2053
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
imp 2052 2058
imp 2059 89
= 112 1
imp 1637 2061
imp 2060 2062
* 1071 760
s 2064
= 169 2065
imp 2066 89
all 2067
imp 2068 89
* 1 2065
+ 2070 17
= 833 2071
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
imp 2069 2076
imp 2077 89
= 7 2065
imp 2079 89
all 2080
imp 2081 89
+ 2070 5
= 833 2083
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
imp 2082 2088
imp 2089 89
imp 2090 104
imp 2078 2091
all 2092
= 169 835
imp 2094 89
all 2095
imp 2096 89
+ 841 17
= 840 2098
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
imp 2097 2103
imp 2104 89
imp 849 104
imp 2105 2106
all 2107
all 2108
= 1013 462
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
imp 460 2114
imp 2115 89
= 1013 617
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 616 2121
imp 2122 89
imp 2123 104
imp 2116 2124
all 2125
all 2126
all 2127
spec 630 519 981
spec 2128 512 2129
spec 2109 364 2130
spec 2093 17 2131
spec 2063 1 2132
* 6 690
s 2134
= 562 2135
imp 2136 89
all 2137
imp 2138 89
* 1 2135
+ 2140 127
= 760 2141
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
imp 2139 2146
imp 2147 89
subst 2148 112 364 981 981
mp 2048 2133 2149
mp 1553 2150 981
refl 17
law 2152
subst 2036 17 1 2151 2153
= 64 59
= 59 69
imp 2156 89
spec 2157 5 981
= 1 69
* 1 17
= 70 2160
spec 66 5 981
spec 2161 1 2162
subst 2159 59 64 2163 2026
mp 2155 2158 2164
intro 2165
subst 2035 1 17 2154 2166
mp 246 981 2167
intro 2168
mp 1790 2031 2169
intro 2170
dne 2171
subst 1784 59 127 1788 2172
intro 2173
mp 1554 981 981
intro 2175
intro 2176
mp 1556 981 2177
intro 2178
dne 2179
mp 1554 2174 2180
intro 2181
mp 1553 981 981
intro 2183
intro 2184
mp 1556 981 2185
intro 2186
dne 2187
mp 1553 2182 2188
intro 2189
mp 1557 981 981
intro 2191
intro 2192
mp 1559 981 2193
intro 2194
dne 2195
mp 1557 2190 2196
intro 2197
mp 1538 981 981
intro 2199
intro 2200
mp 1559 981 2201
intro 2202
dne 2203
mp 1538 2198 2204
intro 2205
mp 1560 2206 981
mp 1779 981 2207
intro 2208
gen 2209
mp 1562 981 2210
intro 2211
dne 2212
mp 1775 981 2213
intro 2214
gen 2215
mp 1565 1771 2216
intro 2217
dne 2218
intro 2219
intro 2220
intro 2221
gen 2222
gen 2223
gen 2224
intro 2225
gen 2226
mp 1395 1515 2227
gen 2228
gen 2229
mp 970 1350 2230
intro 2231
= 1780 17
imp 2233 89
all 2234
imp 2235 89
= 1801 112
imp 2237 89
all 2238
imp 2239 89
* 127 59
= 2241 17
spec 2238 59 981
* 364 69
= 2244 1
* 127 5
* 2246 1
* 364 17
* 2248 5
= 2249 1
= 2249 64
refl 2247
law 2252
subst 2251 2246 112 981 2253
subst 2250 238 17 981 2254
= 1 2249
* 2248 1
* 364 70
= 2257 2258
* 512 5
* 2260 1
* 512 59
= 2261 2262
all 2263
spec 86 127 981
spec 2264 5 2265
spec 2259 1 2266
subst 2256 2247 2241 2267 2253
subst 2245 2247 17 2255 2268
mp 2242 2243 2269
intro 2270
mp 2240 981 2271
intro 2272
gen 2273
mp 241 981 2274
intro 2275
dne 2276
mp 2236 981 2277
intro 2278
gen 2279
mp 241 981 2280
intro 2281
dne 2282
intro 2283
intro 2284
gen 2285
gen 2286
gen 2287
mp 920 2232 2288
intro 2289
= 562 989
imp 2291 89
all 2292
imp 2293 89
+ 994 127
= 17 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2294 2300
imp 2301 89
imp 2302 1036
imp 2303 89
imp 2304 89
imp 733 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
* 563 512
s 2314
= 7 2315
imp 2316 89
all 2317
imp 2318 89
* 1 2315
+ 2320 5
= 519 2321
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
imp 2319 2326
imp 2327 89
= 112 59
imp 2329 89
imp 2328 2330
imp 2331 89
imp 2332 89
imp 2313 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 1565 89
* 813 112
s 2343
= 169 2344
imp 2345 89
all 2346
imp 2347 89
* 1 2344
+ 2349 17
= 127 2350
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
imp 2348 2355
imp 2356 89
* 1351 112
s 2358
= 770 2359
imp 2360 89
all 2361
imp 2362 89
* 1 2359
+ 2364 69
= 127 2365
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
imp 2363 2370
imp 2371 89
imp 2372 89
imp 1553 2373
imp 2374 89
imp 2375 89
imp 2357 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
all 2382
= 562 561
imp 2384 89
all 2385
imp 2386 89
spec 799 112 981
spec 92 283 981
mp 2387 2388 2389
= 364 59
imp 2391 89
imp 1637 2392
imp 2393 89
imp 2394 89
imp 1622 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
= 562 1859
imp 2404 89
all 2405
imp 2406 89
+ 1864 127
= 17 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
imp 2407 2413
imp 2414 89
imp 2415 1879
imp 2416 89
imp 2417 89
imp 733 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
= 512 59
imp 2427 89
imp 2090 2428
imp 2429 89
imp 2430 89
imp 2426 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
= 364 70
imp 2440 89
imp 1637 2441
imp 2442 89
imp 2443 89
imp 1196 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
spec 2437 5 981
spec 2447 1 981
= 364 726
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
imp 724 2456
imp 2457 89
= 665 989
imp 2459 89
all 2460
imp 2461 89
+ 994 112
= 364 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
imp 2462 2468
imp 2469 89
= 690 462
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
imp 460 2475
imp 2476 89
= 690 779
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 777 2482
imp 2483 89
imp 2484 89
imp 1022 2485
imp 2486 89
imp 2487 89
imp 2477 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 1006 2496
all 2497
imp 2498 89
imp 2470 2499
imp 2500 89
imp 2501 89
imp 2458 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
spec 1536 112 981
* 51 112
s 2509
= 718 2510
imp 2511 89
all 2512
imp 2513 89
* 1 2510
+ 2515 51
= 127 2516
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
imp 2514 2521
imp 2522 89
= 169 1053
imp 2524 89
all 2525
imp 2526 89
+ 1058 17
= 519 2528
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
imp 2527 2533
imp 2534 89
* 771 512
s 2536
= 770 2537
imp 2538 89
all 2539
imp 2540 89
* 1 2537
+ 2542 69
= 519 2543
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
imp 2541 2548
imp 2549 89
imp 2550 89
imp 849 2551
imp 2552 89
imp 2553 89
imp 2535 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 832 2562
all 2563
imp 2564 89
imp 2357 2565
imp 2566 89
imp 2567 89
imp 2523 2568
imp 2569 89
spec 2505 17 981
mp 2523 981 981
mp 2357 981 981
* 283 519
s 2574
= 169 2575
imp 2576 89
all 2577
imp 2578 89
* 1 2575
+ 2580 17
= 690 2581
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
imp 2579 2586
imp 2587 89
* 771 519
s 2589
= 770 2590
imp 2591 89
all 2592
imp 2593 89
* 1 2590
+ 2595 69
= 690 2596
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
imp 2594 2601
imp 2602 89
imp 2603 89
imp 1022 2604
imp 2605 89
imp 2606 89
imp 2588 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 1585 2615
spec 2616 1 981
+ 519 1
= 2618 987
imp 2619 89
all 2620
imp 2621 89
+ 690 1
= 2623 5
imp 2624 89
all 2625
imp 2626 89
imp 2627 186
imp 1894 2628
= 665 17
imp 2630 89
all 2631
imp 2632 89
imp 108 1486
imp 2633 2634
all 2635
spec 125 193 981
spec 2636 512 2637
spec 2629 813 2638
mp 832 2639 981
spec 102 512 981
mp 2622 2640 2641
mp 1370 2617 2642
intro 2643
gen 2644
mp 2564 2573 2645
intro 2646
mp 2567 2572 2647
intro 2648
mp 2570 2571 2649
intro 2650
mp 2507 2508 2651
intro 2652
mp 1538 981 2653
= 921 2359
imp 2655 89
all 2656
imp 2657 89
+ 2364 364
= 127 2659
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
imp 2658 2664
imp 2665 89
* 1566 127
s 2667
= 986 2668
imp 2669 89
all 2670
imp 2671 89
* 1 2668
+ 2673 512
= 364 2674
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
imp 2672 2679
imp 2680 89
= 7 2668
imp 2682 89
all 2683
imp 2684 89
+ 2673 5
= 364 2686
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
imp 2685 2691
imp 2692 89
= 364 1
imp 2693 2694
imp 2681 2695
s 1071
* 2697 364
s 2698
= 169 2699
imp 2700 89
all 2701
imp 2702 89
* 1 2699
+ 2704 17
= 512 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 2703 2710
imp 2711 89
= 7 2699
imp 2713 89
all 2714
imp 2715 89
+ 2704 5
= 512 2717
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
imp 2716 2722
imp 2723 89
imp 2724 104
imp 2712 2725
all 2726
imp 1066 104
imp 2535 2728
all 2729
all 2730
= 690 617
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
imp 616 2736
imp 2737 89
imp 2738 104
imp 2477 2739
all 2740
all 2741
all 2742
spec 630 112 981
spec 2743 17 2744
spec 2731 563 2745
spec 2727 127 2746
spec 2696 59 2747
mp 2666 2748 981
mp 2372 2749 981
mp 1554 2183 2750
intro 2751
mp 1557 2654 2752
intro 2753
mp 1560 2451 2754
intro 2755
mp 2449 2450 2756
intro 2757
intro 2758
mp 2372 981 981
intro 2760
intro 2761
mp 2374 981 2762
intro 2763
dne 2764
mp 2372 2759 2765
intro 2766
mp 2374 981 2185
intro 2768
dne 2769
mp 1553 2767 2770
intro 2771
mp 2375 981 981
intro 2773
intro 2774
mp 2377 981 2775
intro 2776
dne 2777
mp 2375 2772 2778
intro 2779
intro 2573
intro 2781
mp 2377 981 2782
intro 2783
dne 2784
mp 2357 2780 2785
intro 2786
mp 2378 2787 981
mp 2439 981 2788
intro 2789
gen 2790
mp 2380 981 2791
intro 2792
dne 2793
mp 2403 981 2794
intro 2795
gen 2796
mp 2383 2390 2797
intro 2798
dne 2799
intro 2800
mp 800 981 981
intro 2802
intro 2803
mp 802 981 2804
intro 2805
dne 2806
mp 800 2801 2807
intro 2808
mp 749 981 981
intro 2810
intro 2811
mp 802 981 2812
intro 2813
dne 2814
mp 749 2809 2815
intro 2816
mp 803 981 981
intro 2818
intro 2819
mp 805 981 2820
intro 2821
dne 2822
mp 803 2817 2823
intro 2824
mp 733 981 981
intro 2826
intro 2827
mp 805 981 2828
intro 2829
dne 2830
mp 733 2825 2831
intro 2832
mp 806 2833 981
mp 2342 981 2834
intro 2835
gen 2836
mp 808 981 2837
intro 2838
dne 2839
mp 2341 981 2840
intro 2841
gen 2842
mp 811 981 2843
intro 2844
dne 2845
intro 2846
gen 2847
gen 2848
gen 2849
gen 2850
mp 907 2290 2851
intro 2852
imp 363 268
imp 229 2854
all 2855
+ 364 17
+ 2857 1
= 2858 5
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
imp 2856 2863
imp 2864 89
imp 2865 89
imp 229 2866
imp 2867 89
imp 2868 89
all 2869
+ 512 112
+ 2871 1
= 2872 5
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
imp 271 2877
imp 2878 89
imp 2879 89
imp 229 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
spec 281 113 981
spec 2885 5 2886
* 563 5
s 2888
= 562 2889
imp 2890 89
all 2891
imp 2892 89
* 1 2889
+ 2894 127
= 17 2895
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
imp 2893 2900
imp 2901 89
imp 1215 325
imp 1200 2903
all 2904
all 2905
imp 2906 89
imp 2902 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 699 650
imp 683 2916
all 2917
all 2918
imp 2919 89
all 2920
= 8 364
imp 2922 89
all 2923
imp 2924 89
imp 2925 268
imp 229 2926
all 2927
+ 512 1
= 2929 5
imp 2930 89
all 2931
imp 2932 89
imp 1215 650
imp 1200 2934
all 2935
all 2936
imp 2937 89
all 2938
imp 2939 89
imp 2933 2940
imp 2928 2941
imp 229 2942
= 2618 5
imp 2944 89
all 2945
imp 2946 89
imp 1276 650
imp 511 2948
all 2949
all 2950
imp 2951 89
all 2952
imp 2953 89
imp 2947 2954
imp 271 2955
imp 229 2956
all 2957
= 840 521
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 518 2963
imp 2964 89
imp 2965 650
imp 511 2966
all 2967
all 2968
imp 2969 89
all 2970
imp 2971 89
imp 2627 2972
imp 271 2973
imp 229 2974
all 2975
all 2976
spec 663 127 981
spec 2977 112 2978
spec 2958 17 2979
spec 2943 1 2980
mp 229 2981 981
mp 2856 2982 981
= 1991 2857
imp 2984 89
all 2985
imp 2986 89
= 2929 2871
imp 2988 89
all 2989
imp 2990 89
imp 2876 2933
imp 2991 2992
= 2618 17
imp 2994 89
all 2995
imp 2996 89
imp 108 2947
imp 2997 2998
all 2999
+ 127 5
spec 125 127 981
spec 3000 3001 3002
spec 2993 1 3003
= 3001 3001
spec 2985 5 981
refl 3001
law 3007
mp 3005 3006 3008
intro 3009
mp 2987 3004 3010
mp 2862 3011 981
mp 1995 2983 3012
imp 1276 325
imp 1894 3014
all 3015
all 3016
imp 3017 89
imp 933 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
* 563 112
s 3027
= 562 3028
imp 3029 89
all 3030
imp 3031 89
* 1 3028
+ 3033 127
= 5 3034
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
imp 3032 3039
imp 3040 89
= 127 954
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
imp 952 3046
imp 3047 89
= 112 954
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
imp 952 3053
imp 3054 89
imp 3048 3055
imp 1200 3056
all 3057
all 3058
imp 3059 89
imp 3041 3060
imp 3061 89
imp 3062 89
all 3063
imp 2925 416
imp 229 3065
all 3066
= 8 512
imp 3068 89
all 3069
imp 3070 89
imp 3071 497
imp 229 3072
all 3073
* 813 127
s 3075
= 169 3076
imp 3077 89
all 3078
imp 3079 89
* 1 3076
+ 3081 17
= 5 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 3080 3087
imp 3088 89
= 364 521
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
imp 518 3094
imp 3095 89
imp 3096 535
imp 1894 3097
all 3098
all 3099
imp 3100 89
imp 3089 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 264 3106
imp 3074 3107
imp 493 3108
imp 264 368
imp 229 3110
all 3111
= 169 384
imp 3113 89
all 3114
imp 3115 89
* 1 384
+ 3117 17
= 5 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 3116 3123
imp 3124 89
= 512 692
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
imp 689 3130
imp 3131 89
= 112 692
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
imp 689 3137
imp 3138 89
imp 3132 3139
imp 511 3140
all 3141
all 3142
imp 3143 89
imp 3125 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 363 3149
imp 3112 3150
imp 359 3151
all 3152
spec 551 1 981
spec 550 5 3154
spec 3153 112 3155
spec 3109 17 3156
mp 225 3157 981
mp 3067 3158 981
= 2872 17
imp 3160 89
all 3161
imp 3162 89
= 113 2871
imp 3164 89
all 3165
imp 3166 89
+ 519 127
= 128 3168
imp 3169 89
all 3170
imp 3171 89
+ 3168 1
= 3173 5
imp 3174 89
all 3175
imp 3176 89
imp 3177 635
imp 3172 3178
= 1991 17
imp 3180 89
all 3181
imp 3182 89
imp 108 1995
imp 3183 3184
all 3185
spec 125 17 981
spec 3186 2857 3187
spec 3179 5 3188
+ 17 364
= 3190 2857
spec 3165 364 981
+ 1 112
= 113 3193
spec 15 17 981
spec 3194 364 3195
mp 3191 3192 3196
intro 3197
mp 3167 3189 3198
mp 3163 3199 981
mp 117 3159 3200
imp 1977 325
imp 1962 3202
all 3203
all 3204
imp 3205 89
imp 1002 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
spec 3212 1 981
imp 1215 3055
imp 1200 3216
all 3217
all 3218
imp 3219 89
imp 3041 3220
imp 3221 89
spec 3021 17 981
mp 3041 981 981
= 665 690
imp 3225 89
all 3226
imp 3227 89
= 364 1059
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
imp 1057 3233
imp 3234 89
= 127 1059
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
imp 1057 3240
imp 3241 89
imp 3235 3242
imp 3228 3243
= 364 692
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
imp 689 3249
imp 3250 89
imp 3132 3251
imp 1962 3252
all 3253
spec 3254 5 981
spec 3244 1 3255
mp 1200 3256 981
imp 1426 3235
imp 3228 3258
imp 1977 3132
imp 1962 3260
all 3261
spec 3262 5 981
spec 3259 1 3263
mp 1200 3264 981
mp 1215 3265 981
mp 3048 3257 3266
intro 3267
intro 3268
gen 3269
gen 3270
mp 3219 3224 3271
intro 3272
mp 3222 3223 3273
intro 3274
mp 3023 3215 3275
intro 3276
intro 3277
mp 3059 981 981
intro 3279
intro 3280
mp 3061 981 3281
intro 3282
dne 3283
mp 3059 3278 3284
intro 3285
intro 3224
intro 3287
mp 3061 981 3288
intro 3289
dne 3290
mp 3041 3286 3291
intro 3292
mp 3062 3293 981
mp 3214 981 3294
intro 3295
gen 3296
mp 3064 3201 3297
intro 3298
dne 3299
mp 3026 981 3300
intro 3301
gen 3302
mp 2921 3013 3303
intro 3304
dne 3305
intro 3306
mp 2862 981 981
intro 3308
intro 3309
mp 2864 981 3310
intro 3311
dne 3312
mp 2862 3307 3313
intro 3314
mp 2856 981 981
intro 3316
intro 3317
mp 2864 981 3318
intro 3319
dne 3320
mp 2856 3315 3321
intro 3322
mp 2865 981 981
intro 3324
intro 3325
mp 2867 981 3326
intro 3327
dne 3328
mp 2865 3323 3329
intro 3330
mp 229 981 981
intro 3332
intro 3333
mp 2867 981 3334
intro 3335
dne 3336
mp 229 3331 3337
intro 3338
mp 2868 3339 981
mp 2915 981 3340
intro 3341
gen 3342
mp 2870 2887 3343
intro 3344
dne 3345
gen 3346
gen 3347
gen 3348
gen 3349
mp 716 2853 3350
intro 3351
imp 699 3055
imp 948 3353
all 3354
all 3355
imp 3356 89
all 3357
imp 3358 89
imp 264 3359
all 3360
= 25 17
imp 3362 89
all 3363
imp 3364 89
spec 3360 5 981
spec 92 5 981
mp 3365 3366 3367
intro 3368
imp 1388 3353
all 3370
all 3371
imp 3372 89
all 3373
imp 3374 89
imp 423 3375
imp 3360 3376
all 3377
imp 1455 651
all 3379
all 3380
imp 3381 89
all 3382
imp 3383 89
imp 1478 3384
ind 3360
= 0 318
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
imp 307 3391
imp 3392 89
imp 961 3393
imp 1455 3394
all 3395
all 3396
spec 3382 0 981
gen 1510
gen 3399
mp 3397 3398 3400
intro 3401
intro 3402
mp 3385 3386 3403
mp 264 981 981
= 169 563
imp 3406 89
all 3407
imp 3408 89
imp 1215 535
imp 3409 3410
all 3411
all 3412
imp 3413 89
all 3414
imp 3415 89
imp 1066 89
all 3417
imp 699 89
all 3419
imp 3420 89
= 760 318
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
imp 307 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
all 3431
spec 335 364 981
spec 3432 127 3433
spec 3421 5 3434
= 169 813
imp 3436 89
all 3437
imp 3438 89
imp 1276 3139
imp 3439 3440
all 3441
all 3442
imp 3443 89
all 3444
imp 3445 89
= 169 876
imp 3447 89
all 3448
imp 3449 89
+ 881 17
= 5 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
imp 3450 3456
imp 3457 89
imp 3251 3139
imp 683 3459
all 3460
all 3461
imp 3462 89
imp 3458 3463
imp 3464 89
imp 3465 89
all 3466
= 216 364
imp 3468 89
all 3469
imp 3470 89
= 59 512
imp 3472 89
all 3473
imp 3474 89
imp 2925 3475
imp 229 3476
all 3477
= 169 2315
imp 3479 89
all 3480
imp 3481 89
+ 2320 17
= 5 3483
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
imp 3482 3488
imp 3489 89
= 512 1208
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
imp 1206 3495
imp 3496 89
= 112 1208
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
imp 1206 3502
imp 3503 89
imp 3497 3504
imp 1200 3505
all 3506
all 3507
imp 3508 89
imp 3490 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 2925 3514
imp 3478 3515
imp 3471 3516
= 216 512
imp 3518 89
all 3519
imp 3520 89
= 59 519
imp 3522 89
all 3523
imp 3524 89
imp 264 3525
imp 229 3526
all 3527
= 5 2581
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
imp 2579 3533
imp 3534 89
= 519 1269
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
imp 1267 3540
imp 3541 89
= 112 1269
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 1267 3547
imp 3548 89
imp 3542 3549
imp 511 3550
all 3551
all 3552
imp 3553 89
imp 3535 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3071 3559
imp 3528 3560
imp 3521 3561
all 3562
= 690 521
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
imp 518 3568
imp 3569 89
imp 3570 535
imp 511 3571
all 3572
all 3573
imp 3574 89
imp 507 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 264 3580
imp 500 3581
imp 493 3582
all 3583
all 3584
spec 551 5 981
spec 3585 112 3586
spec 3563 17 3587
spec 3517 1 3588
mp 359 3589 981
= 8 519
imp 3591 89
all 3592
imp 3593 89
imp 3594 3475
imp 229 3595
spec 3596 1 981
mp 229 3597 981
= 25 364
imp 3599 89
all 3600
imp 3601 89
imp 1995 108
imp 3602 3603
spec 125 1 981
spec 124 112 3605
spec 3604 364 3606
mp 363 3607 981
mp 1990 3608 981
mp 3071 3598 3609
intro 3610
intro 3611
gen 3612
mp 371 3590 3613
= 2618 127
imp 3615 89
all 3616
imp 3617 89
= 25 690
imp 3619 89
all 3620
imp 3621 89
imp 2627 108
imp 3622 3623
spec 124 512 3605
spec 3624 112 3625
= 7 1817
imp 3627 89
all 3628
imp 3629 89
+ 1822 5
= 690 3631
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
imp 3630 3636
imp 3637 89
= 8 690
imp 3639 89
all 3640
imp 3641 89
imp 3638 3642
= 8 760
imp 3644 89
all 3645
imp 3646 89
imp 1215 3647
all 3648
= 833 318
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
imp 307 3654
imp 3655 89
= 8 833
imp 3657 89
all 3658
imp 3659 89
imp 3656 3660
all 3661
all 3662
spec 556 512 981
spec 3663 364 3664
spec 3649 17 3665
spec 3643 1 3666
mp 1066 3667 981
mp 3594 3626 3668
mp 3618 3669 981
mp 363 3614 3670
= 169 987
imp 3672 89
all 3673
imp 3674 89
imp 1977 3504
imp 3675 3676
all 3677
all 3678
imp 3679 89
all 3680
imp 3681 89
spec 3680 1 981
= 5 364
imp 3684 89
= 665 519
imp 3686 89
all 3687
imp 3688 89
= 512 762
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
imp 759 3694
imp 3695 89
= 127 762
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
imp 759 3701
imp 3702 89
imp 3696 3703
imp 3689 3704
= 364 1269
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
imp 1267 3710
imp 3711 89
imp 3542 3712
imp 1894 3713
all 3714
spec 3715 5 981
spec 3705 1 3716
mp 683 3717 981
imp 849 3696
imp 3689 3719
* 168 840
s 3721
= 7 3722
imp 3723 89
all 3724
imp 3725 89
* 1 3722
+ 3727 5
= 1013 3728
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
imp 3726 3733
imp 3734 89
imp 3735 3542
imp 1894 3736
all 3737
spec 3738 5 981
spec 3720 1 3739
mp 683 3740 981
mp 1276 3741 981
mp 3251 3718 3742
intro 3743
= 25 512
imp 3745 89
all 3746
imp 3747 89
= 17 1
imp 3749 89
imp 3750 1486
imp 121 3751
spec 210 5 981
spec 3752 364 3753
= 665 6
imp 3755 89
all 3756
imp 3757 89
imp 3758 121
spec 252 5 981
spec 3759 364 3760
mp 3439 3761 981
mp 3748 3754 3762
mp 3685 3763 981
mp 683 3744 3764
mp 3139 981 3765
intro 3766
= 169 2135
imp 3768 89
all 3769
imp 3770 89
+ 2140 17
= 127 3772
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
imp 3771 3777
imp 3778 89
= 1 17
refl 5
law 3781
subst 3780 5 364 981 3782
* 813 760
s 3784
= 7 3785
imp 3786 89
all 3787
imp 3788 89
* 1 3785
+ 3790 5
= 833 3791
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
imp 3789 3796
imp 3797 89
= 127 1630
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
imp 1628 3803
imp 3804 89
= 562 3785
imp 3806 89
all 3807
imp 3808 89
+ 3790 127
= 833 3810
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
imp 3809 3815
imp 3816 89
* 987 833
s 3818
= 921 3819
imp 3820 89
all 3821
imp 3822 89
* 1 3819
+ 3824 364
= 840 3825
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
imp 3823 3830
imp 3831 89
= 7 3819
imp 3833 89
all 3834
imp 3835 89
+ 3824 5
= 840 3837
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
imp 3836 3842
imp 3843 89
imp 3844 1996
imp 3832 3845
* 1071 840
s 3847
= 169 3848
imp 3849 89
all 3850
imp 3851 89
* 1 3848
+ 3853 17
= 1013 3854
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
imp 3852 3859
imp 3860 89
= 7 3848
imp 3862 89
all 3863
imp 3864 89
+ 3853 5
= 1013 3866
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
imp 3865 3871
imp 3872 89
imp 3873 104
imp 3861 3874
all 3875
= 169 1092
imp 3877 89
all 3878
imp 3879 89
+ 1098 17
= 1097 3881
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
imp 3880 3886
imp 3887 89
imp 1106 104
imp 3888 3889
all 3890
all 3891
= 1162 462
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
imp 460 3897
imp 3898 89
= 1162 617
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
imp 616 3904
imp 3905 89
imp 3906 104
imp 3899 3907
all 3908
all 3909
all 3910
spec 630 760 981
spec 3911 690 3912
spec 3892 364 3913
spec 3876 112 3914
spec 3846 1 3915
mp 3817 3916 981
mp 3798 3917 981
subst 3805 112 1 3918 981
intro 3919
* 6 833
s 3921
= 169 3922
imp 3923 89
all 3924
imp 3925 89
* 1 3922
+ 3927 17
= 840 3928
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
imp 3926 3933
imp 3934 89
= 1 512
refl 364
law 3937
subst 3936 364 5 3783 3938
subst 3935 5 364 3939 981
mp 3798 3920 3940
subst 3779 364 5 3783 3941
mp 3139 981 3942
intro 3943
mp 3685 3767 3944
intro 3945
dne 3946
intro 3947
intro 3948
gen 3949
gen 3950
mp 3443 3683 3951
intro 3952
intro 3953
mp 3462 981 981
intro 3955
intro 3956
mp 3464 981 3957
intro 3958
dne 3959
mp 3462 3954 3960
intro 3961
mp 3458 981 981
intro 3963
intro 3964
mp 3464 981 3965
intro 3966
dne 3967
mp 3458 3962 3968
intro 3969
mp 3465 3970 981
mp 3682 981 3971
intro 3972
gen 3973
mp 3467 3671 3974
intro 3975
dne 3976
mp 3446 981 3977
intro 3978
gen 3979
mp 3418 3435 3980
intro 3981
dne 3982
mp 3416 981 3983
intro 3984
gen 3985
mp 3358 3405 3986
intro 3987
dne 3988
intro 3989
= 25 168
imp 3991 89
all 3992
imp 3993 89
imp 186 108
imp 3994 3995
spec 124 193 3605
spec 3996 17 3997
spec 102 1 981
mp 102 3998 3999
mp 423 4000 981
mp 264 3990 4001
intro 4002
intro 4003
gen 4004
mp 3378 3404 4005
mp 3361 3369 4006
intro 4007
intro 4008
intro 4009
gen 4010
gen 4011
gen 4012
gen 4013
mp 664 3352 4014
intro 4015
+ 470 5
= 4017 364
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
imp 616 4022
imp 4023 89
+ 470 17
= 4025 364
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
imp 460 4030
imp 4031 89
= 665 876
imp 4033 89
all 4034
imp 4035 89
* 876 1
+ 4037 112
= 4038 512
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
imp 4036 4043
imp 4044 89
+ 4037 5
= 4046 512
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 880 4051
imp 4052 89
imp 4053 3749
imp 4045 4054
* 2315 1
+ 4056 17
= 4057 519
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
imp 3482 4062
imp 4063 89
+ 4056 5
= 4065 519
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
imp 2319 4070
imp 4071 89
imp 4072 104
imp 4064 4073
all 4074
= 587 690
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
imp 586 4080
imp 4081 89
= 289 690
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
imp 287 4087
imp 4088 89
imp 4089 104
imp 4082 4090
all 4091
all 4092
spec 606 127 981
spec 4093 302 4094
spec 4075 5 4095
spec 4055 1 4096
imp 889 4053
* 514 1
+ 4099 5
= 4100 519
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
imp 518 4105
imp 4106 89
imp 528 4107
all 4108
= 690 318
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
imp 307 4114
imp 4115 89
= 309 690
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
imp 307 4121
imp 4122 89
imp 4116 4123
all 4124
all 4125
spec 611 127 981
spec 4126 112 4127
spec 4109 17 4128
spec 4098 5 4129
mp 469 4130 981
mp 4032 4097 4131
spec 4098 1 4129
mp 624 4133 981
mp 4024 4132 4134
intro 4135
intro 4136
gen 4137
gen 4138
gen 4139
gen 4140
gen 4141
mp 631 4016 4142
intro 4143
mp 307 981 981
intro 4145
intro 4146
mp 324 981 4147
intro 4148
dne 4149
mp 307 981 4150
mp 322 981 981
intro 4152
intro 4153
mp 324 981 4154
intro 4155
dne 4156
spec 4027 1 981
* 428 5
+ 4159 17
= 4160 1
subst 1785 127 318 981 1787
= 4160 42
= 470 461
spec 66 303 981
spec 4164 1 4165
refl 309
law 4167
subst 4163 308 317 4166 4168
subst 4161 318 127 4162 4169
mp 310 4158 4170
intro 4171
mp 4029 981 4172
intro 4173
gen 4174
mp 321 4157 4175
intro 4176
dne 4177
mp 313 4151 4178
intro 4179
intro 4180
gen 4181
gen 4182
gen 4183
gen 4184
mp 612 4144 4185
intro 4186
imp 573 89
all 4188
= 112 17
+ 568 17
= 569 4191
+ 1 127
= 4193 3193
= 127 112
imp 4194 4195
+ 1 364
= 4197 13
= 364 5
imp 4198 4199
all 4200
spec 46 112 981
spec 4201 17 4202
spec 4196 568 4203
* 563 17
+ 4205 127
= 4206 1
= 512 1
* 563 1
+ 4209 112
+ 4205 112
= 4210 4211
= 1 5
imp 264 3749
imp 121 4214
spec 214 5 981
spec 4215 1 4216
= 665 563
imp 4218 89
all 4219
imp 4220 89
+ 2888 112
= 4222 512
+ 4209 127
= 4224 512
imp 4225 204
imp 4223 4226
imp 2009 4227
= 921 987
imp 4229 89
all 4230
imp 4231 89
+ 814 127
= 4233 519
* 813 1
+ 4235 364
= 4236 519
imp 4237 204
imp 4234 4238
imp 4232 4239
all 4240
= 986 1071
imp 4242 89
all 4243
imp 4244 89
+ 988 364
= 4246 690
* 987 1
+ 4248 17
= 4249 690
imp 4250 204
imp 4247 4251
imp 4245 4252
all 4253
all 4254
= 562 1136
imp 4256 89
all 4257
imp 4258 89
+ 1072 112
= 4260 760
* 1071 1
+ 4262 17
= 4263 760
imp 4264 204
imp 4261 4265
imp 4259 4266
all 4267
all 4268
all 4269
= 569 833
= 572 833
imp 4272 204
imp 4271 4273
imp 567 4274
all 4275
all 4276
all 4277
all 4278
spec 581 364 981
spec 4279 127 4280
spec 4270 17 4281
spec 4255 112 4282
spec 4241 1 4283
spec 4228 5 4284
mp 4221 4285 981
mp 573 4286 981
mp 570 4287 981
mp 108 4217 4288
= 921 813
imp 4290 89
all 4291
imp 4292 89
= 4206 512
= 4210 512
imp 4295 264
imp 4294 4296
imp 4293 4297
= 986 987
imp 4299 89
all 4300
imp 4301 89
+ 814 364
= 4303 519
+ 4235 127
= 4305 519
imp 4306 204
imp 4304 4307
imp 4302 4308
all 4309
= 1070 1071
imp 4311 89
all 4312
imp 4313 89
+ 988 512
= 4315 690
imp 4316 4251
imp 4314 4317
all 4318
all 4319
spec 4270 112 4281
spec 4320 17 4321
spec 4310 5 4322
spec 4298 1 4323
mp 567 4324 981
mp 570 4325 981
mp 573 4326 981
mp 204 4289 4327
subst 3780 5 1 4328 3782
refl 1
law 4330
subst 4213 1 5 4329 4331
refl 4191
law 4333
subst 4212 5 1 4332 4334
= 1 4222
refl 572
law 4337
subst 4336 572 364 981 4338
subst 4208 572 4191 4335 4339
subst 4207 364 4191 4340 981
mp 4192 4204 4341
mp 4190 981 4342
intro 4343
gen 4344
mp 4189 981 4345
intro 4346
dne 4347
mp 37 981 4348
intro 4349
gen 4350
mp 590 981 4351
intro 4352
dne 4353
intro 4354
mp 598 981 981
intro 4356
intro 4357
mp 600 981 4358
intro 4359
dne 4360
mp 598 4355 4361
intro 4362
mp 287 981 981
intro 4364
intro 4365
mp 600 981 4366
intro 4367
dne 4368
mp 287 4363 4369
intro 4370
mp 601 4371 981
intro 4372
mp 591 981 981
intro 4374
intro 4375
mp 593 981 4376
intro 4377
dne 4378
mp 591 4373 4379
intro 4380
mp 586 981 981
intro 4382
intro 4383
mp 593 981 4384
intro 4385
dne 4386
mp 586 4381 4387
intro 4388
mp 594 4389 981
intro 4390
intro 4391
gen 4392
gen 4393
gen 4394
gen 4395
mp 607 4187 4396
intro 4397
s 4206
+ 4399 1
= 4400 4206
imp 4401 89
all 4402
imp 4403 89
spec 181 569 981
+ 4222 1
= 4406 4206
imp 4407 89
all 4408
imp 4409 89
= 4400 4222
imp 4411 89
all 4412
imp 4413 89
+ 2343 364
s 4415
+ 4416 1
* 813 17
+ 4418 127
= 4417 4419
imp 4420 89
all 4421
imp 4422 89
+ 4419 1
= 4424 5
imp 4425 89
all 4426
imp 4427 89
= 4417 5
imp 4429 89
all 4430
imp 4431 89
imp 4428 4432
imp 4423 4433
* 987 127
+ 4435 512
s 4436
+ 4437 1
= 4438 17
imp 4439 89
all 4440
imp 4441 89
= 4438 5
imp 4443 89
all 4444
imp 4445 89
imp 108 4446
imp 4442 4447
all 4448
s 569
spec 125 4450 981
spec 4449 572 4451
spec 4434 569 4452
+ 4205 563
+ 4454 1
= 4455 4222
imp 4456 89
all 4457
imp 4458 89
= 4400 4454
imp 4460 89
all 4461
imp 4462 89
+ 2343 813
= 4417 4464
imp 4465 89
all 4466
imp 4467 89
+ 4464 1
= 4469 5
imp 4470 89
all 4471
imp 4472 89
imp 4473 4432
imp 4468 4474
+ 568 561
spec 4449 4476 4451
spec 4475 572 4477
+ 4205 561
+ 4479 1
= 4480 4454
imp 4481 89
all 4482
imp 4483 89
= 4400 4479
imp 4485 89
all 4486
imp 4487 89
+ 2343 563
= 4417 4489
imp 4490 89
all 4491
imp 4492 89
+ 4489 1
= 4494 5
imp 4495 89
all 4496
imp 4497 89
imp 4498 4432
imp 4493 4499
+ 568 283
spec 4449 4501 4451
spec 4500 4476 4502
= 4450 4501
= 4399 1
imp 4505 4432
spec 110 4450 981
spec 4506 4501 4507
= 1 4479
addS 568 112
law 4510
refl 4501
law 4512
subst 4509 4501 4450 4511 4513
mp 4504 4508 4514
mp 4488 4503 4515
+ 4205 1
= 4517 4205
imp 4518 89
all 4519
imp 4520 89
+ 2343 1
= 4522 2343
imp 4523 89
all 4524
imp 4525 89
+ 2343 5
= 4494 4527
imp 4528 89
all 4529
imp 4530 89
imp 2001 4531
imp 4526 4532
+ 4435 1
= 4534 4435
imp 4535 89
all 4536
imp 4537 89
+ 4435 17
+ 4539 1
+ 4435 5
= 4540 4541
imp 4542 89
all 4543
imp 4544 89
imp 108 4545
imp 4538 4546
all 4547
* 1071 364
+ 4549 1
= 4550 112
imp 4551 89
all 4552
imp 4553 89
+ 4549 17
+ 4555 1
= 4556 135
imp 4557 89
all 4558
imp 4559 89
imp 108 4560
imp 4554 4561
all 4562
all 4563
spec 144 568 981
spec 4564 568 4565
spec 4548 283 4566
spec 4533 561 4567
spec 92 568 981
mp 4521 4568 4569
mp 567 4570 981
mp 4484 4516 4571
mp 4463 4478 4572
+ 2888 1
= 4574 4222
imp 4575 89
all 4576
imp 4577 89
= 4455 2888
imp 4579 89
all 4580
imp 4581 89
= 4469 4418
imp 4583 89
all 4584
imp 4585 89
+ 4418 1
= 4587 5
imp 4588 89
all 4589
imp 4590 89
imp 4591 4473
imp 4586 4592
+ 4435 987
+ 4594 1
= 4595 17
imp 4596 89
all 4597
imp 4598 89
= 4595 5
imp 4600 89
all 4601
imp 4602 89
imp 108 4603
imp 4599 4604
all 4605
spec 125 4476 981
spec 4606 571 4607
spec 4593 572 4608
* 563 168
+ 4610 1
= 4611 2888
imp 4612 89
all 4613
imp 4614 89
= 4455 4610
imp 4616 89
all 4617
imp 4618 89
* 813 283
= 4469 4620
imp 4621 89
all 4622
imp 4623 89
+ 4620 1
= 4625 5
imp 4626 89
all 4627
imp 4628 89
imp 4629 4473
imp 4624 4630
* 561 6
spec 4606 4632 4607
spec 4631 571 4633
= 4476 4632
= 4454 1
imp 4636 4473
spec 110 4476 981
spec 4637 4632 4638
= 1 4610
mulS 561 5
law 4641
refl 4632
law 4643
subst 4640 4632 4476 4642 4644
mp 4635 4639 4645
mp 4619 4634 4646
= 921 563
imp 4648 89
all 4649
imp 4650 89
= 986 813
imp 4652 89
all 4653
imp 4654 89
= 4625 814
imp 4656 89
all 4657
imp 4658 89
imp 1486 4659
imp 4655 4660
= 1070 987
imp 4662 89
all 4663
imp 4664 89
* 987 17
+ 4666 1
= 4667 988
imp 4668 89
all 4669
imp 4670 89
imp 108 4671
imp 4665 4672
all 4673
+ 1071 1
= 4675 112
imp 4676 89
all 4677
imp 4678 89
* 1071 17
+ 4680 1
= 4681 148
imp 4682 89
all 4683
imp 4684 89
imp 108 4685
imp 4679 4686
all 4687
all 4688
spec 157 561 981
spec 4689 561 4690
spec 4674 6 4691
spec 4661 1 4692
spec 92 561 981
mp 4651 4693 4694
mp 186 4695 981
mp 4615 4647 4696
mp 4582 4609 4697
= 572 572
spec 4576 17 981
mp 4699 4700 4338
intro 4701
mp 4578 4698 4702
mp 4459 4573 4703
mp 4414 4453 4704
= 572 569
= 4222 1
imp 4707 4428
spec 110 572 981
spec 4708 569 4709
= 1 4206
refl 569
law 4712
subst 4711 569 364 981 4713
subst 4707 364 569 4714 981
mp 4706 4710 4715
mp 4410 4705 4716
mp 4404 4405 4717
intro 4718
imp 204 89
spec 559 1 981
spec 558 5 4721
mp 4720 4722 981
mp 186 4719 4723
intro 4724
dne 4725
intro 4726
intro 4727
intro 4728
gen 4729
gen 4730
gen 4731
gen 4732
gen 4733
gen 4734
mp 582 4398 4735
intro 4736
imp 4213 89
spec 210 1 981
spec 209 5 4739
imp 272 264
spec 206 5 981
spec 4741 1 4742
mp 200 4743 981
mp 204 4740 4744
imp 3749 121
spec 110 5 981
spec 4746 1 4747
subst 4213 1 5 981 4331
mp 104 4748 4749
mp 108 981 4750
intro 4751
mp 4738 4745 4752
intro 4753
gen 4754
gen 4755
mp 560 4737 4756
intro 4757
+ 5 317
= 4759 127
spec 3600 317 981
* 5 428
+ 17 4762
= 4763 1
= 25 42
spec 15 5 981
spec 4765 317 4766
subst 4764 318 127 4162 4767
mp 4760 4761 4768
intro 4769
mp 3602 981 4770
intro 4771
gen 4772
mp 321 4157 4773
intro 4774
dne 4775
intro 4776
gen 4777
gen 4778
gen 4779
gen 4780
mp 557 4758 4781
intro 4782
= 7 127
imp 4784 89
all 4785
imp 4786 89
* 6 364
s 4788
* 4789 1
* 876 17
s 4791
= 4790 4792
imp 4793 89
all 4794
imp 4795 89
imp 4787 4796
all 4797
imp 4798 89
all 4799
imp 204 368
imp 229 4801
all 4802
* 6 512
s 4804
* 4805 1
* 1053 17
s 4807
= 4806 4808
imp 4809 89
all 4810
imp 4811 89
imp 423 4812
all 4813
imp 4814 89
all 4815
imp 4816 89
imp 4803 4817
imp 359 4818
spec 442 17 981
spec 4819 5 4820
mp 493 4821 981
mp 500 4822 981
+ 881 112
= 5 4824
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
imp 4036 4829
imp 4830 89
imp 699 3139
imp 683 4832
all 4833
all 4834
imp 4835 89
imp 4831 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
s 4159
* 427 364
+ 4843 17
* 4842 4844
+ 364 4845
= 4846 462
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
imp 460 4851
imp 4852 89
* 2315 112
s 4854
* 2314 519
+ 4856 127
* 4855 4857
+ 519 4858
= 4859 521
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
imp 518 4864
imp 4865 89
imp 528 4866
imp 511 4867
all 4868
all 4869
imp 4870 89
imp 4853 4871
imp 4872 89
s 308
* 302 127
+ 4875 5
* 4874 4876
+ 127 4877
spec 4839 4878 981
= 25 427
imp 4880 89
all 4881
imp 4882 89
imp 121 3758
spec 175 5 981
spec 4884 302 4885
= 128 427
imp 4887 89
all 4888
imp 4889 89
= 25 127
imp 4891 89
all 4892
imp 4893 89
= 113 364
imp 4895 89
all 4896
imp 4897 89
imp 1995 121
imp 4898 4899
= 128 17
imp 4901 89
all 4902
imp 4903 89
imp 108 635
imp 4904 4905
all 4906
spec 125 5 981
spec 4907 112 4908
spec 4900 302 4909
mp 4894 4910 981
* 51 127
+ 4912 1
= 4913 427
imp 4914 89
all 4915
imp 4916 89
= 128 4912
imp 4918 89
all 4919
imp 4920 89
* 51 364
= 1991 4922
imp 4923 89
all 4924
imp 4925 89
+ 4922 1
= 4927 5
imp 4928 89
all 4929
imp 4930 89
imp 4931 1995
imp 4926 4932
= 2929 17
imp 4934 89
all 4935
imp 4936 89
imp 108 2933
imp 4937 4938
all 4939
spec 125 112 981
spec 4940 2509 4941
spec 4933 302 4942
= 112 2509
imp 1996 1995
spec 110 112 981
spec 4945 2509 4946
= 1 4912
spec 56 112 981
refl 2509
law 4950
subst 4948 2509 112 4949 4951
mp 4944 4947 4952
mp 4921 4943 4953
= 128 127
imp 4955 89
all 4956
imp 4957 89
= 216 283
imp 4959 89
all 4960
imp 4961 89
= 216 561
imp 4963 89
all 4964
imp 4965 89
= 4927 568
imp 4967 89
all 4968
imp 4969 89
imp 1995 4970
imp 4966 4971
= 216 563
imp 4973 89
all 4974
imp 4975 89
* 51 17
+ 4977 1
= 4978 2888
imp 4979 89
all 4980
imp 4981 89
imp 108 4982
imp 4976 4983
all 4984
= 4978 148
imp 4986 89
all 4987
imp 4988 89
imp 108 4989
imp 493 4990
all 4991
all 4992
spec 157 51 981
spec 4993 168 4994
spec 4985 112 4995
spec 4972 112 4996
spec 220 17 981
mp 4962 4997 4998
spec 92 112 981
mp 4958 4999 5000
mp 4917 4954 5001
mp 4890 4911 5002
mp 4883 4886 5003
mp 460 981 5004
* 1 4876
+ 5006 127
* 5007 303
+ 5008 5
= 4878 5009
spec 4848 5007 981
s 470
* 5012 4844
+ 364 5013
* 1 4844
+ 5015 364
* 5016 428
+ 5017 17
= 5014 5018
s 4037
* 875 512
+ 5021 5
* 5020 5022
+ 512 5023
* 1 5022
+ 5025 512
* 5026 876
+ 5027 5
= 5024 5028
all 5029
s 4056
* 2314 17
+ 5032 5
* 5031 5033
+ 17 5034
* 1 5033
+ 5036 17
* 5037 2315
+ 5038 5
= 5035 5039
all 5040
all 5041
spec 455 302 981
spec 5042 127 5043
spec 5030 5 5044
spec 5019 1 5045
mp 5010 5011 5046
intro 5047
mp 4850 5005 5048
intro 5049
mp 4853 981 5050
= 4099 4858
imp 5052 89
all 5053
imp 5054 89
* 2575 1
= 5056 5
imp 5057 89
all 5058
imp 5059 89
+ 690 5
= 5061 2581
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
imp 2579 5066
imp 5067 89
imp 5060 5068
imp 2588 5069
+ 5021 112
* 4792 5071
* 561 690
s 5073
= 169 5074
imp 5075 89
all 5076
imp 5077 89
* 1 5074
+ 5079 17
= 760 5080
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
imp 5078 5085
imp 5086 89
* 5074 1
= 5088 5
imp 5089 89
all 5090
imp 5091 89
+ 760 5
= 5093 5080
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
imp 5078 5098
imp 5099 89
imp 5092 5100
imp 5087 5101
all 5102
= 169 1413
imp 5104 89
all 5105
imp 5106 89
+ 1418 17
= 833 5108
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
imp 5107 5113
imp 5114 89
* 1413 1
= 5116 5
imp 5117 89
all 5118
imp 5119 89
+ 833 5
= 5121 5108
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
imp 5107 5126
imp 5127 89
imp 5120 5128
imp 5115 5129
all 5130
all 5131
= 840 462
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 460 5137
imp 5138 89
+ 840 5
= 5140 462
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
imp 460 5145
imp 5146 89
imp 474 5147
imp 5139 5148
all 5149
all 5150
all 5151
spec 488 512 981
spec 5152 364 5153
spec 5132 5 5154
spec 5103 1 5155
spec 5070 5072 5156
mp 528 5157 981
= 4099 4855
imp 5159 89
all 5160
imp 5161 89
* 1540 127
s 5163
= 5056 5164
imp 5165 89
all 5166
imp 5167 89
* 5164 5
= 5056 5169
imp 5170 89
all 5171
imp 5172 89
imp 5168 5173
= 5088 17
imp 5175 89
all 5176
imp 5177 89
= 5088 69
imp 5179 89
all 5180
imp 5181 89
imp 5178 5182
all 5183
spec 249 4789 981
spec 5184 4792 5185
spec 5174 5071 5186
= 7 512
imp 5188 89
all 5189
imp 5190 89
* 6 519
s 5192
* 5193 1
= 5194 5164
imp 5195 89
all 5196
imp 5197 89
imp 5191 5198
spec 5199 5 981
mp 511 5200 981
mp 5162 5187 5201
mp 5055 5158 5202
intro 5203
intro 5204
gen 5205
gen 5206
mp 4870 5051 5207
intro 5208
mp 4873 4879 5209
intro 5210
mp 4841 981 5211
intro 5212
gen 5213
mp 4800 4823 5214
intro 5215
dne 5216
intro 5217
intro 5218
intro 5219
gen 5220
gen 5221
gen 5222
gen 5223
mp 552 4783 5224
intro 5225
mp 460 981 981
intro 5227
intro 5228
mp 468 981 5229
intro 5230
dne 5231
mp 460 981 5232
mp 466 981 981
intro 5234
intro 5235
mp 468 981 5236
intro 5237
dne 5238
+ 512 17
= 5240 4824
imp 5241 89
all 5242
imp 5243 89
= 4037 17
imp 5245 89
all 5246
+ 519 112
+ 2320 127
= 5248 5249
imp 5250 89
all 5251
imp 5252 89
* 8 876
+ 5254 112
= 5240 5255
spec 5251 8 981
* 18 2315
+ 5258 127
= 3193 5259
* 5 876
+ 5261 112
= 1 519
refl 512
law 5264
subst 5263 512 5262 981 5265
* 17 2315
+ 5267 127
+ 5268 1
= 5269 5259
* 2315 5
= 1 5271
refl 4037
law 5273
subst 5272 4037 17 981 5274
subst 2036 17 4037 5275 2153
+ 5268 5271
= 5277 1
* 127 364
* 1 5279
* 1 364
* 5 5279
* 5 364
+ 5283 112
+ 5282 5284
+ 5 5285
+ 5281 5286
+ 5280 5287
+ 1 5288
= 1 5259
= 5259 1
+ 5282 5283
+ 5 5292
+ 5281 5293
+ 5280 5294
+ 1 5295
+ 5296 112
* 364 512
* 5 5298
* 5 512
* 17 5298
* 17 512
+ 5301 5302
+ 17 5303
+ 5300 5304
+ 5299 5305
+ 5 5306
+ 5307 127
= 5308 1
+ 5295 112
+ 1 5310
+ 5306 127
+ 5 5312
= 5313 8
= 5312 1
+ 5294 112
+ 5280 5316
+ 5305 127
+ 5299 5318
+ 5299 1
= 5319 5320
= 5318 1
+ 5293 112
+ 5281 5323
+ 5304 127
+ 5300 5325
+ 5300 1
= 5326 5327
= 5325 1
+ 5292 112
+ 5 5330
+ 5303 127
+ 17 5332
= 5333 25
+ 5303 1
+ 5302 1
+ 5301 5336
= 5335 5337
* 512 519
* 112 5339
+ 5340 5
+ 5341 1
+ 5340 8
= 5342 5343
all 5344
spec 23 5282 981
spec 5345 5283 5346
spec 5338 112 5347
refl 5331
law 5349
subst 5334 5330 5285 5348 5350
+ 5304 1
+ 17 5335
= 5352 5353
+ 112 8
= 159 5355
all 5356
spec 23 5 981
spec 5357 5292 5358
spec 5354 112 5359
subst 5329 5331 5286 5351 5360
refl 5324
law 5362
subst 5328 5323 5286 5361 5363
+ 5305 1
+ 5300 5352
= 5365 5366
* 17 519
+ 5368 5
+ 5369 1
+ 5368 8
= 5370 5371
all 5372
spec 23 5281 981
spec 5373 5293 5374
spec 5367 112 5375
subst 5322 5324 5287 5364 5376
refl 5317
law 5378
subst 5321 5316 5287 5377 5379
+ 5306 1
+ 5299 5365
= 5381 5382
* 17 5339
+ 5384 5
+ 5385 1
+ 5384 8
= 5386 5387
all 5388
spec 23 5280 981
spec 5389 5294 5390
spec 5383 112 5391
subst 5315 5317 5288 5380 5392
refl 5311
law 5394
subst 5314 5310 5288 5393 5395
+ 5307 1
+ 5 5381
= 5397 5398
spec 23 1 981
spec 22 5295 5400
spec 5399 112 5401
subst 5309 5311 5289 5396 5402
= 5259 4193
= 5258 1
+ 5279 364
+ 51 5406
* 13 5407
+ 5 17
+ 5298 512
+ 51 5410
* 5409 5411
= 5412 1
+ 5280 5281
+ 1 5414
+ 5415 5293
+ 5299 5300
+ 5 5417
+ 5418 5304
= 5419 1
+ 5414 5293
+ 1 5421
+ 5417 5304
+ 5 5423
= 5424 8
+ 5417 1
+ 5299 5327
= 5426 5427
spec 5389 5281 5390
spec 5428 5293 5429
refl 5422
law 5431
subst 5425 5421 5295 5430 5432
+ 5418 1
+ 5 5426
= 5434 5435
spec 22 5414 5400
spec 5436 5293 5437
subst 5420 5422 5296 5433 5438
* 1 5407
* 5 5407
+ 5440 5441
* 5 5411
* 17 5411
+ 5443 5444
= 5445 1
+ 5415 5441
+ 5418 5444
= 5448 5434
= 5444 1
* 5 51
* 5 5406
+ 5451 5452
* 17 51
* 17 5410
+ 5454 5455
= 5456 1
+ 5 5452
+ 17 5455
= 5459 25
+ 5298 1
* 17 5461
+ 5301 70
= 5462 5463
* 112 8
+ 148 238
= 5465 5466
all 5467
spec 74 5 981
spec 5468 5279 5469
spec 5464 364 5470
refl 5458
law 5472
subst 5460 5452 5292 5471 5473
+ 1 5455
= 5456 5475
spec 53 5 981
refl 5453
law 5478
subst 5476 5451 5 5477 5479
subst 5457 5458 5293 5474 5480
* 17 216
+ 5454 70
= 5482 5483
spec 5468 51 5469
spec 5484 5406 5485
subst 5450 5453 5293 5481 5486
refl 5447
law 5488
subst 5449 5441 5293 5487 5489
+ 1 5444
= 5445 5491
= 5443 1
* 1 5406
+ 52 5494
* 5 5410
+ 5451 5496
= 5497 1
+ 1 5494
+ 5 5496
= 5500 8
* 5 5461
+ 5299 59
= 5502 5503
spec 74 1 981
spec 73 5279 5505
spec 5504 364 5506
refl 5499
law 5508
subst 5501 5494 5414 5507 5509
+ 1 5496
= 5497 5511
spec 53 1 981
refl 5495
law 5514
subst 5512 52 1 5513 5515
subst 5498 5499 5415 5510 5516
* 5 216
+ 5451 59
= 5518 5519
spec 73 51 5505
spec 5520 5406 5521
subst 5493 5495 5415 5517 5522
refl 5442
law 5524
subst 5492 5440 5415 5523 5525
subst 5446 5447 5416 5490 5526
* 5409 1
+ 59 70
= 5528 5529
spec 80 1 981
spec 79 5 5531
spec 5530 5407 5532
subst 5413 5442 5416 5527 5533
subst 5413 5416 5296 5439 5534
* 13 876
* 5409 2315
= 5537 5528
= 2315 1
+ 5406 51
+ 5410 51
= 5541 1
+ 51 364
+ 5279 5543
+ 5298 216
+ 51 5461
= 5545 5546
+ 5339 8
+ 5339 1
+ 5 5549
= 5548 5550
all 5551
spec 34 5279 981
spec 5552 51 5553
spec 5547 364 5554
+ 364 51
+ 5279 5556
+ 512 51
+ 5298 5558
= 5559 5461
+ 1 512
= 2929 5561
spec 15 364 981
spec 5562 51 5563
refl 5557
law 5565
subst 5560 5556 5543 5564 5566
+ 5410 1
+ 5298 2929
= 5568 5569
+ 5339 5
+ 5571 1
= 5572 5548
all 5573
spec 23 5279 981
spec 5574 364 5575
spec 5570 51 5576
subst 5542 5557 5544 5567 5577
subst 5542 5544 5407 5555 5578
s 5406
= 1 5541
+ 5406 0
s 5582
+ 5410 0
s 5584
= 5585 193
add0 5406
law 5587
refl 5583
law 5589
subst 5586 5582 5406 5588 5590
addS 5406 0
law 5592
subst 5542 5583 5580 5591 5593
refl 5540
law 5595
subst 5581 5540 5580 5594 5596
= 2315 193
= 2314 1
+ 51 127
* 5600 364
* 5543 512
= 5602 1
+ 364 5279
spec 5562 5279 5563
+ 4922 5279
* 51 512
+ 5607 5298
+ 1 5298
= 5608 5609
spec 56 364 981
refl 5606
law 5612
subst 5610 4922 364 5611 5613
* 5543 1
+ 55 1801
= 5615 5616
+ 51 5
* 5618 1
+ 55 59
= 5619 5620
all 5621
spec 80 51 981
spec 5622 127 5623
spec 5617 364 5624
subst 5603 5606 5604 5614 5625
subst 5603 5604 5406 5605 5626
* 1 512
= 2314 5628
= 563 1
+ 127 51
= 1991 4197
spec 15 127 981
spec 5632 51 5633
= 1 5556
= 5556 1
+ 127 0
s 5637
+ 364 0
s 5639
= 5640 193
add0 127
law 5642
refl 5638
law 5644
subst 5641 5637 127 5643 5645
addS 127 0
law 5647
subst 5636 5638 561 5646 5648
refl 5631
law 5650
subst 5635 5631 561 5649 5651
subst 5630 5631 5600 5634 5652
refl 875
law 5654
subst 5629 561 5600 5653 5655
subst 5599 5601 5406 5627 5656
refl 876
law 5658
subst 5598 875 5406 5657 5659
subst 5539 5580 5540 5597 5660
subst 5539 5540 5407 5579 5661
refl 5536
law 5663
subst 5538 876 5407 5662 5664
= 5258 2320
spec 4765 1 4766
refl 5254
law 5668
subst 5666 8 13 5667 5669
subst 5405 5536 5408 5665 5670
subst 5405 5408 5296 5535 5671
refl 5255
law 5673
subst 5404 5254 5296 5672 5674
subst 5291 5297 5289 5403 5675
subst 5290 5255 5289 5676 5674
+ 5286 5415
+ 5302 127
+ 5301 5679
+ 17 5680
+ 5681 5418
= 5682 1
+ 5281 5285
+ 5280 5684
+ 1 5685
+ 5 5686
+ 5300 5680
+ 5299 5688
+ 5 5689
+ 17 5690
= 5691 1
+ 5 5685
+ 1 5693
+ 17 5689
+ 5 5695
= 5696 8
= 5695 1
+ 5 5684
+ 5280 5699
+ 17 5688
+ 5299 5701
= 5702 5320
+ 17 5327
+ 5300 25
= 5704 5705
+ 5 113
= 5355 5707
all 5708
spec 34 5 981
spec 5709 5281 5710
spec 5706 5285 5711
refl 5700
law 5713
subst 5703 5699 5287 5712 5714
+ 17 5320
+ 5299 25
= 5716 5717
spec 5709 5280 5710
spec 5718 5684 5719
subst 5698 5700 5288 5715 5720
refl 5694
law 5722
subst 5697 5693 5288 5721 5723
spec 5709 1 5710
spec 32 5685 5725
subst 5692 5694 5289 5724 5726
+ 5285 5415
+ 5 5728
+ 5680 5418
+ 17 5730
= 5731 25
= 5730 1
+ 5281 5284
+ 5280 5734
+ 1 5735
+ 5282 5736
+ 5300 5679
+ 5299 5738
+ 5 5739
+ 5301 5740
= 5741 1
+ 5282 5735
+ 1 5743
+ 5301 5739
+ 5 5745
= 5746 8
= 5745 1
+ 5282 5734
+ 5280 5749
+ 5301 5738
+ 5299 5751
= 5752 5320
+ 5301 5327
+ 5301 1
+ 5300 5755
= 5754 5756
+ 5340 1
+ 5 5758
= 5343 5759
all 5760
spec 34 5282 981
spec 5761 5281 5762
spec 5757 5284 5763
refl 5750
law 5765
subst 5753 5749 5684 5764 5766
+ 5301 5320
+ 5299 5755
= 5768 5769
spec 5761 5280 5762
spec 5770 5734 5771
subst 5748 5750 5685 5767 5772
refl 5744
law 5774
subst 5747 5743 5685 5773 5775
+ 5301 8
+ 5 5755
= 5777 5778
spec 5761 1 5762
spec 5779 5735 5780
subst 5742 5744 5686 5776 5781
+ 5284 5415
+ 5282 5783
+ 5679 5418
+ 5301 5785
= 5786 5755
= 5785 1
+ 5281 112
+ 5280 5789
+ 1 5790
+ 5283 5791
+ 5300 127
+ 5299 5793
+ 5 5794
+ 5302 5795
= 5796 1
+ 5283 5790
+ 1 5798
+ 5302 5794
+ 5 5800
= 5801 8
= 5800 1
+ 5283 5789
+ 5280 5804
+ 5302 5793
+ 5299 5806
= 5807 5320
+ 5302 5327
+ 5300 5336
= 5809 5810
* 112 519
+ 5812 8
+ 5812 1
+ 5 5814
= 5813 5815
all 5816
spec 34 5283 981
spec 5817 5281 5818
spec 5811 112 5819
refl 5805
law 5821
subst 5808 5804 5734 5820 5822
+ 5302 5320
+ 5299 5336
= 5824 5825
spec 5817 5280 5818
spec 5826 5789 5827
subst 5803 5805 5735 5823 5828
refl 5799
law 5830
subst 5802 5798 5735 5829 5831
+ 5302 8
+ 5 5336
= 5833 5834
spec 5817 1 5818
spec 5835 5790 5836
subst 5797 5799 5736 5832 5837
+ 112 5415
+ 5283 5839
+ 127 5418
+ 5302 5841
= 5842 5336
= 5841 1
+ 112 5414
+ 1 5845
+ 127 5417
+ 5 5847
= 5848 8
= 5847 1
+ 112 5281
+ 5280 5851
+ 127 5300
+ 5299 5853
= 5854 5320
= 128 4193
spec 15 112 981
spec 5856 5281 5857
refl 5852
law 5859
subst 5855 5851 5789 5858 5860
+ 127 5320
+ 5299 128
= 5862 5863
+ 364 8
+ 5 1991
= 5865 5866
all 5867
spec 34 112 981
spec 5868 5280 5869
spec 5864 5281 5870
subst 5850 5852 5790 5861 5871
refl 5846
law 5873
subst 5849 5845 5790 5872 5874
+ 127 8
+ 5 128
= 5876 5877
spec 5868 1 5869
spec 5878 5414 5879
subst 5844 5846 5791 5875 5880
refl 5840
law 5882
subst 5843 5839 5791 5881 5883
+ 5679 1
+ 5302 128
= 5885 5886
+ 5812 5
+ 5888 1
= 5889 5813
all 5890
spec 23 5283 981
spec 5891 112 5892
spec 5887 5415 5893
subst 5788 5840 5792 5884 5894
subst 5788 5792 5736 5838 5895
refl 5784
law 5897
subst 5787 5783 5736 5896 5898
+ 5680 1
+ 5301 5885
= 5900 5901
spec 5345 5284 5346
spec 5902 5415 5903
subst 5733 5784 5737 5899 5904
subst 5733 5737 5686 5782 5905
refl 5729
law 5907
subst 5732 5728 5686 5906 5908
+ 5681 1
+ 17 5900
= 5910 5911
spec 5357 5285 5358
spec 5912 5415 5913
subst 5683 5729 5687 5909 5914
subst 5683 5687 5289 5727 5915
+ 5286 4037
+ 5681 5271
= 5918 5910
= 5271 1
* 5407 1
* 5411 5
= 5922 1
* 5406 1
+ 55 5924
* 5410 5
+ 719 5926
= 5927 1
+ 1 5924
+ 5 5926
= 5930 8
= 5926 1
* 5279 1
+ 5933 1801
* 5298 5
+ 5935 2260
= 5936 1
+ 5280 1801
+ 5299 2260
= 5939 5320
* 512 1
= 5941 5628
spec 66 364 981
spec 5942 1 5943
refl 5938
law 5945
subst 5940 1801 5281 5944 5946
+ 1 2260
= 5936 5948
= 5935 1
* 127 5281
* 364 5300
= 5952 1
* 1 127
* 5954 364
* 5283 1
* 5 1801
= 5956 5957
spec 86 1 981
spec 85 127 5959
spec 5958 364 5960
* 1780 364
* 364 5
* 5963 512
= 5964 5628
= 1801 5281
spec 66 127 981
spec 5966 1 5967
refl 5962
law 5969
subst 5965 1780 5954 5968 5970
= 1 5964
* 5963 1
* 364 59
= 5973 5974
spec 2264 1 2265
spec 5975 364 5976
subst 5972 5962 5951 5977 5970
subst 5953 5962 5955 5971 5978
subst 5953 5955 5280 5961 5979
* 127 1801
* 364 2260
= 5982 1801
refl 5981
law 5984
subst 5983 1801 5281 5944 5985
* 5298 1
* 364 5941
= 5987 5988
spec 2264 364 2265
spec 5989 1 5990
subst 5950 5981 5951 5986 5991
subst 5950 5951 5280 5980 5992
refl 5934
law 5994
subst 5949 5933 5280 5993 5995
subst 5937 5938 5414 5947 5996
* 5410 1
+ 5987 5941
= 5998 5999
* 5571 1
* 5339 1
+ 6002 59
= 6001 6003
all 6004
spec 80 5279 981
spec 6005 364 6006
spec 6000 1 6007
subst 5932 5934 5414 5997 6008
refl 5929
law 6010
subst 5931 5924 5414 6009 6011
+ 1 5926
= 5927 6013
spec 56 1 981
refl 5925
law 6016
subst 6014 55 1 6015 6017
subst 5928 5929 5415 6012 6018
* 5411 1
+ 55 5998
= 6020 6021
spec 5622 5406 5623
spec 6022 1 6023
subst 5923 5925 5415 6019 6024
= 5271 64
subst 6026 876 5407 5662 5274
subst 5920 5921 5415 6025 6027
refl 5917
law 6029
subst 5919 4037 5415 6028 6030
+ 1 5271
= 5277 6032
= 5268 1
= 5268 4193
= 5267 1
= 5267 70
refl 5261
law 6038
subst 6037 876 5407 5662 6039
subst 6036 5441 5293 5487 6040
refl 5262
law 6042
subst 6035 5261 5293 6041 6043
subst 6034 5323 5286 5361 6044
+ 5262 4037
refl 6046
law 6047
subst 6033 5262 5286 6045 6048
subst 5278 5917 5678 6031 6049
subst 5278 5678 5289 5916 6050
subst 5278 5289 5255 5677 6051
subst 5270 4037 17 5276 6052
subst 5260 5262 512 5266 6053
mp 5256 5257 6054
intro 6055
mp 5253 981 6056
intro 6057
gen 6058
mp 5247 981 6059
intro 6060
dne 6061
mp 5244 981 6062
intro 6063
gen 6064
mp 465 5239 6065
intro 6066
dne 6067
mp 479 5233 6068
intro 6069
intro 6070
intro 6071
gen 6072
gen 6073
gen 6074
gen 6075
gen 6076
mp 489 5226 6077
intro 6078
* 127 112
+ 6080 17
* 666 6081
+ 112 6082
= 6083 1
* 5 112
* 1 6085
* 17 112
* 1 6087
* 112 112
* 17 6089
* 1 6090
+ 17 6087
+ 5 6092
+ 6091 6093
+ 6088 6094
+ 6086 6095
+ 64 6096
* 5 6081
+ 6098 112
* 6099 561
+ 6100 17
= 1 6101
= 6101 1
+ 6091 6092
+ 6088 6104
+ 6086 6105
+ 64 6106
+ 6107 5
* 5 17
* 17 127
* 5 6110
* 112 127
* 5 6112
* 127 127
* 112 6114
* 5 6115
+ 112 6112
+ 6116 6117
+ 6113 6118
+ 6111 6119
+ 6109 6120
+ 6121 17
= 6122 1
+ 6106 5
+ 64 6124
+ 6120 17
+ 6109 6126
+ 6109 1
= 6127 6128
= 6126 1
+ 6105 5
+ 6086 6131
+ 6119 17
+ 6111 6133
+ 6111 1
= 6134 6135
= 6133 1
+ 6104 5
+ 6088 6138
+ 6118 17
+ 6113 6140
+ 6113 1
= 6141 6142
= 6140 1
+ 6092 5
+ 6091 6145
+ 6117 17
+ 6116 6147
+ 6116 1
= 6148 6149
= 6147 1
+ 5 6087
+ 17 6152
+ 112 25
+ 17 113
= 6154 6155
all 5878
spec 34 17 981
spec 6157 5 6158
spec 6156 6087 6159
+ 6087 5
+ 17 6161
+ 6112 17
+ 112 6163
= 6164 113
+ 6112 1
+ 1 6112
= 6166 6167
spec 15 6087 981
spec 6168 5 6169
refl 6162
law 6171
subst 6165 6161 6152 6170 6172
+ 6117 1
+ 112 6166
= 6174 6175
+ 3001 1
= 6177 5876
all 6178
spec 23 17 981
spec 6179 6087 6180
spec 6176 5 6181
subst 6151 6162 6153 6173 6182
subst 6151 6153 6093 6160 6183
refl 6146
law 6185
subst 6150 6145 6093 6184 6186
+ 6118 1
+ 6116 6174
= 6188 6189
* 364 364
* 127 6191
* 17 6192
+ 6193 5
+ 6194 1
+ 6193 8
= 6195 6196
all 6197
spec 23 6091 981
spec 6198 6092 6199
spec 6190 5 6200
subst 6144 6146 6094 6187 6201
refl 6139
law 6203
subst 6143 6138 6094 6202 6204
+ 6119 1
+ 6113 6188
= 6206 6207
* 17 5279
+ 6209 5
+ 6210 1
+ 6209 8
= 6211 6212
all 6213
spec 23 6088 981
spec 6214 6104 6215
spec 6208 5 6216
subst 6137 6139 6095 6205 6217
refl 6132
law 6219
subst 6136 6131 6095 6218 6220
+ 6120 1
+ 6111 6206
= 6222 6223
* 112 364
* 17 6225
+ 6226 5
+ 6227 1
+ 6226 8
= 6228 6229
all 6230
spec 23 6086 981
spec 6231 6105 6232
spec 6224 5 6233
subst 6130 6132 6096 6221 6234
refl 6125
law 6236
subst 6129 6124 6096 6235 6237
+ 6121 1
+ 6109 6222
= 6239 6240
+ 6161 1
+ 6087 8
= 6242 6243
all 6244
spec 23 64 981
spec 6245 6106 6246
spec 6241 5 6247
subst 6123 6125 6097 6238 6248
= 6101 42
= 6100 1
+ 6088 17
+ 64 6252
+ 51 112
* 6253 6254
+ 6113 112
+ 6109 6256
* 6257 5600
= 6258 1
+ 64 6086
+ 6260 6105
+ 6109 6111
+ 6262 1
+ 6109 6135
= 6263 6264
spec 6245 6086 6246
spec 6265 6105 6266
* 64 6254
* 6252 6254
+ 6268 6269
* 6109 5600
* 6256 5600
+ 6271 6272
= 6273 1
+ 6260 6269
+ 6262 6272
= 6276 6263
= 6272 1
+ 6088 6091
+ 6279 6092
+ 6113 6116
+ 6281 1
+ 6113 6149
= 6282 6283
spec 6214 6091 6215
spec 6284 6092 6285
* 6088 6254
* 17 6254
+ 6287 6288
* 6113 5600
* 112 5600
+ 6290 6291
= 6292 1
+ 6279 6288
+ 6281 6291
= 6295 6282
= 6291 1
+ 5454 6087
* 112 51
+ 6299 6112
= 6300 6167
spec 53 17 981
refl 6298
law 6303
subst 6301 5454 17 6302 6304
* 112 216
+ 6299 238
= 6306 6307
* 127 8
+ 2246 1780
= 6309 6310
all 6311
spec 74 17 981
spec 6312 51 6313
spec 6308 112 6314
subst 6297 6298 6092 6305 6315
refl 6294
law 6317
subst 6296 6288 6092 6316 6318
+ 1 6291
= 6292 6320
= 6290 1
* 6088 51
* 6088 112
+ 6323 6324
* 6113 51
* 6113 127
+ 6326 6327
= 6328 1
+ 6088 6324
+ 6113 6327
= 6331 6142
= 6327 1
* 6087 112
* 1 6334
* 6112 127
* 5 6336
= 6337 59
* 6112 1
* 112 1780
= 6339 6340
= 2247 2241
all 6342
spec 86 17 981
spec 6343 112 6344
spec 6341 112 6345
refl 6335
law 6347
subst 6338 6334 6090 6346 6348
* 6113 1
* 5 6339
= 6350 6351
spec 85 6087 5959
spec 6352 112 6353
subst 6333 6335 6091 6349 6354
refl 6330
law 6356
subst 6332 6324 6091 6355 6357
+ 1 6327
= 6328 6359
spec 53 6088 981
refl 6325
law 6362
subst 6360 6323 6088 6361 6363
subst 6329 6330 6279 6358 6364
* 6113 216
+ 6326 6350
= 6366 6367
* 6209 8
* 6209 5
* 6209 1
+ 6370 6371
= 6369 6372
all 6373
spec 74 6088 981
spec 6374 51 6375
spec 6368 112 6376
subst 6322 6325 6279 6365 6377
refl 6289
law 6379
subst 6321 6287 6279 6378 6380
subst 6293 6294 6280 6319 6381
* 6256 1
+ 6350 238
= 6383 6384
* 6210 1
+ 6371 59
= 6386 6387
all 6388
spec 80 6088 981
spec 6389 17 6390
spec 6385 6254 6391
subst 6278 6289 6280 6382 6392
subst 6278 6280 6105 6286 6393
refl 6275
law 6395
subst 6277 6269 6105 6394 6396
+ 1 6272
= 6273 6398
= 6271 1
* 64 51
* 64 112
+ 6401 6402
* 6109 51
* 6109 127
+ 6404 6405
= 6406 1
+ 64 6402
+ 6109 6405
= 6409 6128
* 6109 1
* 5 70
= 6411 6412
spec 85 5 5959
spec 6413 112 6414
refl 6408
law 6416
subst 6410 6402 6086 6415 6417
+ 1 6405
= 6406 6419
spec 53 64 981
refl 6403
law 6422
subst 6420 6401 64 6421 6423
subst 6407 6408 6260 6418 6424
* 6109 216
+ 6404 6411
= 6426 6427
* 6087 8
* 6087 5
* 6087 1
+ 6430 6431
= 6429 6432
all 6433
spec 74 64 981
spec 6434 51 6435
spec 6428 112 6436
subst 6400 6403 6260 6425 6437
refl 6270
law 6439
subst 6399 6268 6260 6438 6440
subst 6274 6275 6261 6397 6441
* 6257 1
+ 6411 6383
= 6443 6444
* 6161 1
+ 6431 59
= 6446 6447
all 6448
spec 80 64 981
spec 6449 6252 6450
spec 6445 6254 6451
subst 6259 6270 6261 6442 6452
subst 6259 6261 6107 6267 6453
* 6253 283
* 6257 561
= 6456 6443
= 561 1
+ 112 51
spec 5856 51 5857
= 1 5631
= 5631 1
+ 112 0
s 6463
= 5638 193
add0 112
law 6466
refl 6464
law 6468
subst 6465 6463 112 6467 6469
addS 112 0
law 6471
subst 6462 6464 283 6470 6472
refl 6459
law 6474
subst 6461 6459 283 6473 6475
subst 6458 6459 6254 6460 6476
refl 6455
law 6478
subst 6457 283 6254 6477 6479
* 1 561
= 6100 6481
= 6099 1
+ 64 6088
+ 6484 17
+ 6109 6113
+ 6486 1
+ 6109 6142
= 6487 6488
spec 6245 6088 6246
spec 6489 17 6490
= 6099 3193
= 6098 1
* 1 6152
* 5 25
+ 6109 59
= 6495 6496
spec 73 5 5505
spec 6497 6087 6498
= 6098 59
= 6081 1
= 6081 42
= 1780 5954
spec 66 112 981
spec 6503 17 6504
refl 445
law 6506
subst 6502 348 6087 6505 6507
subst 6501 6161 6152 6170 6508
refl 448
law 6510
subst 6500 445 6152 6509 6511
subst 6493 6494 6484 6499 6512
refl 449
law 6514
subst 6492 448 6484 6513 6515
subst 6483 6485 6253 6491 6516
refl 450
law 6518
subst 6482 449 6253 6517 6519
subst 6251 6455 6255 6480 6520
subst 6251 6255 6107 6454 6521
refl 451
law 6523
subst 6250 450 6107 6522 6524
subst 6103 6108 6097 6249 6525
subst 6102 451 6097 6526 6524
+ 6091 6152
+ 6088 6528
+ 6086 6529
+ 64 6530
+ 17 6531
+ 17 6112
+ 6116 6533
+ 6113 6534
+ 6111 6535
+ 6109 6536
+ 112 6537
= 6538 1
+ 17 6530
+ 64 6540
+ 112 6536
+ 6109 6542
= 6543 6128
= 6542 1
+ 17 6529
+ 6086 6546
+ 112 6535
+ 6111 6548
= 6549 6135
= 6548 1
+ 17 6528
+ 6088 6552
+ 112 6534
+ 6113 6554
= 6555 6142
= 6554 1
+ 6091 6153
+ 112 6533
+ 6116 6559
= 6560 6149
refl 6558
law 6562
subst 6561 6153 6093 6160 6563
+ 112 6149
+ 6116 113
= 6565 6566
spec 6157 6091 6158
spec 6567 6152 6568
subst 6557 6558 6094 6564 6569
refl 6553
law 6571
subst 6556 6552 6094 6570 6572
+ 112 6142
+ 6113 113
= 6574 6575
spec 6157 6088 6158
spec 6576 6528 6577
subst 6551 6553 6095 6573 6578
refl 6547
law 6580
subst 6550 6546 6095 6579 6581
+ 112 6135
+ 6111 113
= 6583 6584
spec 6157 6086 6158
spec 6585 6529 6586
subst 6545 6547 6096 6582 6587
refl 6541
law 6589
subst 6544 6540 6096 6588 6590
+ 112 6128
+ 6109 113
= 6592 6593
spec 6157 64 6158
spec 6594 6530 6595
subst 6539 6541 6097 6591 6596
= 6083 113
= 6082 1
* 1 112
+ 1 6600
+ 51 6601
* 6602 6152
* 5 127
+ 5 6604
+ 51 6605
* 6606 6533
= 6607 1
+ 6086 6279
+ 64 6609
+ 6152 6610
+ 6111 6281
+ 6109 6612
+ 6533 6613
= 6614 1
+ 6091 6087
+ 6088 6616
+ 6086 6617
+ 64 6618
+ 5 6619
+ 6116 6112
+ 6113 6621
+ 6111 6622
+ 6109 6623
+ 17 6624
= 6625 1
+ 5 6618
+ 64 6627
+ 17 6623
+ 6109 6629
= 6630 6128
= 6629 1
+ 5 6617
+ 6086 6633
+ 17 6622
+ 6111 6635
= 6636 6135
= 6635 1
+ 5 6616
+ 6088 6639
+ 17 6621
+ 6113 6641
= 6642 6142
+ 17 6149
+ 6116 25
= 6644 6645
spec 5709 6091 5710
spec 6646 6087 6647
refl 6640
law 6649
subst 6643 6639 6528 6648 6650
+ 17 6142
+ 6113 25
= 6652 6653
spec 5709 6088 5710
spec 6654 6616 6655
subst 6638 6640 6529 6651 6656
refl 6634
law 6658
subst 6637 6633 6529 6657 6659
+ 17 6135
+ 6111 25
= 6661 6662
spec 5709 6086 5710
spec 6663 6617 6664
subst 6632 6634 6530 6660 6665
refl 6628
law 6667
subst 6631 6627 6530 6666 6668
+ 17 6128
+ 6109 25
= 6670 6671
spec 5709 64 5710
spec 6672 6618 6673
subst 6626 6628 6531 6669 6674
+ 6087 6610
+ 5 6676
+ 6112 6613
+ 17 6678
= 6679 25
= 6678 1
+ 6087 6609
+ 64 6682
+ 6112 6612
+ 6109 6684
= 6685 6128
= 6684 1
+ 6087 6279
+ 6086 6688
+ 6112 6281
+ 6111 6690
= 6691 6135
= 6690 1
+ 6087 6091
+ 6088 6694
+ 6112 6116
+ 6113 6696
= 6697 6142
spec 6168 6091 6169
refl 6695
law 6700
subst 6698 6694 6616 6699 6701
+ 6112 6142
+ 6113 6166
= 6703 6704
+ 5279 8
+ 5279 1
+ 5 6707
= 6706 6708
all 6709
spec 34 6087 981
spec 6710 6088 6711
spec 6705 6091 6712
subst 6693 6695 6617 6702 6713
refl 6689
law 6715
subst 6692 6688 6617 6714 6716
+ 6112 6135
+ 6111 6166
= 6718 6719
spec 6710 6086 6711
spec 6720 6279 6721
subst 6687 6689 6618 6717 6722
refl 6683
law 6724
subst 6686 6682 6618 6723 6725
+ 6112 6128
+ 6109 6166
= 6727 6728
spec 6710 64 6711
spec 6729 6609 6730
subst 6681 6683 6619 6726 6731
refl 6677
law 6733
subst 6680 6676 6619 6732 6734
+ 6533 1
+ 17 6166
= 6736 6737
spec 5357 6087 5358
spec 6738 6610 6739
subst 6615 6677 6620 6735 6740
subst 6615 6620 6531 6675 6741
* 51 6152
* 6601 6152
+ 6743 6744
* 51 6533
* 6605 6533
+ 6746 6747
= 6748 1
+ 6152 6744
+ 6533 6747
= 6751 6736
= 6747 1
+ 6086 6091
+ 6484 6754
+ 6111 6116
+ 6486 6756
= 6757 1
+ 6088 6754
+ 64 6759
+ 6113 6756
+ 6109 6761
= 6762 6128
+ 6113 6135
+ 6111 6142
= 6764 6765
+ 6209 1
+ 5 6767
= 6212 6768
all 6769
spec 34 6088 981
spec 6770 6086 6771
spec 6766 6091 6772
refl 6760
law 6774
subst 6763 6759 6609 6773 6775
spec 6489 6754 6490
subst 6758 6760 6610 6776 6777
* 6600 6152
+ 6494 6779
* 5 6533
* 6604 6533
+ 6781 6782
= 6783 1
+ 6484 6779
+ 6486 6782
= 6786 6487
= 6782 1
* 6600 5
* 6600 6087
+ 6789 6790
* 6604 17
* 6604 6112
+ 6792 6793
= 6794 1
+ 6086 6790
+ 6111 6793
= 6797 6135
= 6793 1
* 112 6087
* 1 6800
* 127 6112
* 5 6802
= 6803 59
= 6802 1
* 348 112
* 6080 127
= 6807 5954
refl 6806
law 6809
subst 6808 348 6087 6505 6810
= 1 6807
* 6080 1
* 127 238
= 6813 6814
all 5975
spec 86 112 981
spec 6816 17 6817
spec 6815 112 6818
subst 6812 6806 6800 6819 6810
subst 6805 6806 6334 6811 6820
subst 6805 6334 6090 6346 6821
refl 6801
law 6823
subst 6804 6800 6090 6822 6824
* 6604 1
* 5 1780
= 6826 6827
spec 85 112 5959
spec 6828 6087 6829
subst 6799 6801 6091 6825 6830
refl 6796
law 6832
subst 6798 6790 6091 6831 6833
+ 1 6793
= 6794 6835
= 6792 1
* 1 148
* 5 146
= 6839 59
spec 6503 5 6504
refl 6838
law 6842
subst 6840 148 6085 6841 6843
spec 6828 5 6829
subst 6837 6838 6086 6844 6845
refl 6791
law 6847
subst 6836 6789 6086 6846 6848
subst 6795 6796 6754 6834 6849
* 6604 25
+ 6792 6826
= 6851 6852
* 17 364
* 6854 8
* 6854 5
* 6854 1
+ 6856 6857
= 6855 6858
all 6859
spec 74 6600 981
spec 6860 5 6861
spec 6853 6087 6862
subst 6788 6791 6754 6850 6863
refl 6785
law 6865
subst 6787 6779 6754 6864 6866
+ 1 6782
= 6783 6868
refl 6780
law 6870
subst 6869 6494 6484 6499 6871
subst 6784 6785 6755 6867 6872
* 6605 1
+ 59 6826
= 6874 6875
spec 79 6600 5531
spec 6876 6152 6877
subst 6753 6780 6755 6873 6878
subst 6753 6755 6610 6778 6879
refl 6750
law 6881
subst 6752 6744 6610 6880 6882
+ 1 6747
= 6748 6884
= 6746 1
* 51 6087
+ 719 6887
* 51 6112
+ 4977 6889
= 6890 1
+ 5 6887
+ 17 6889
= 6893 25
spec 56 6087 981
refl 6892
law 6896
subst 6894 6887 6087 6895 6897
+ 1 6889
= 6890 6899
spec 56 5 981
refl 6888
law 6902
subst 6900 719 5 6901 6903
subst 6891 6892 6152 6898 6904
* 51 25
+ 4977 55
= 6906 6907
* 51 8
+ 719 55
= 6909 6910
all 6911
spec 74 51 981
spec 6912 5 6913
spec 6908 6087 6914
subst 6886 6888 6152 6905 6915
refl 6745
law 6917
subst 6885 6743 6152 6916 6918
subst 6749 6750 6611 6883 6919
* 6606 1
+ 55 6874
= 6921 6922
spec 5622 6601 5623
spec 6923 6152 6924
subst 6608 6745 6611 6920 6925
subst 6608 6611 6531 6742 6926
* 6602 445
* 6606 6081
= 6929 6921
refl 6928
law 6931
subst 6930 445 6152 6509 6932
* 1 6081
= 6082 6934
= 666 1
+ 6601 51
+ 6605 51
= 6938 1
+ 51 6600
+ 1 6940
+ 5 216
+ 51 8
= 6942 6943
spec 34 1 981
spec 33 51 6945
spec 6944 6600 6946
+ 6600 51
+ 1 6948
+ 6604 51
+ 5 6950
= 6951 8
+ 6604 1
+ 1 6604
= 6953 6954
spec 15 6600 981
spec 6955 51 6956
refl 6949
law 6958
subst 6952 6948 6940 6957 6959
+ 6605 1
+ 5 6953
= 6961 6962
spec 22 6600 5400
spec 6963 51 6964
subst 6939 6949 6941 6960 6965
subst 6939 6941 6602 6947 6966
s 6601
= 1 6938
+ 6601 0
s 6970
+ 6605 0
s 6972
= 6973 193
add0 6601
law 6975
refl 6971
law 6977
subst 6974 6970 6601 6976 6978
addS 6601 0
law 6980
subst 6939 6971 6968 6979 6981
refl 6937
law 6983
subst 6969 6937 6968 6982 6984
= 666 193
= 568 1
* 6254 1
* 5600 5
= 6989 1
+ 55 238
+ 719 2246
= 6992 1
+ 1 238
+ 5 2246
= 6995 8
spec 6503 1 6504
refl 6994
law 6998
subst 6996 238 6600 6997 6999
+ 1 2246
= 6992 7001
refl 6991
law 7003
subst 7002 55 1 6015 7004
subst 6993 6994 6601 7000 7005
* 5600 1
+ 55 1780
= 7007 7008
spec 5622 112 5623
spec 7009 1 7010
subst 6990 6991 6601 7006 7011
= 568 64
refl 288
law 7014
subst 7013 283 6254 6477 7015
subst 6987 6988 6601 7012 7016
refl 444
law 7018
subst 6986 288 6601 7017 7019
subst 6936 6968 6937 6985 7020
subst 6936 6937 6602 6967 7021
refl 446
law 7023
subst 6935 444 6602 7022 7024
subst 6599 6928 6603 6933 7025
subst 6599 6603 6531 6927 7026
refl 447
law 7028
subst 6598 446 6531 7027 7029
subst 6084 6532 6097 6597 7030
subst 6084 6097 451 6527 7031
gen 7032
gen 7033
gen 7034
gen 7035
mp 456 6079 7036
intro 7037
imp 423 4796
all 7039
imp 7040 89
all 7041
imp 7042 89
imp 204 7043
all 7044
spec 7044 1 981
spec 92 1 981
mp 92 7046 7047
intro 7048
imp 287 4796
all 7050
imp 7051 89
all 7052
imp 7053 89
imp 379 7054
imp 7044 7055
all 7056
imp 1411 434
all 7058
imp 7059 89
all 7060
imp 7061 89
imp 97 7062
ind 7044
* 6 112
s 7065
* 7066 1
* 303 0
s 7068
= 7067 7069
imp 7070 89
all 7071
imp 7072 89
imp 1411 7073
all 7074
spec 7060 0 981
spec 181 1 981
imp 97 186
imp 1455 7078
spec 2636 0 2637
spec 7079 1 7080
mp 1411 7081 981
spec 97 1 981
mp 97 7082 7083
mp 180 7077 7084
intro 7085
dne 7086
intro 7087
gen 7088
mp 7075 7076 7089
intro 7090
intro 7091
mp 7063 7064 7092
spec 3996 5 3997
mp 102 7094 3999
mp 379 7095 981
mp 204 981 7096
= 7 561
imp 7098 89
all 7099
imp 7100 89
* 2315 17
s 7102
= 4806 7103
imp 7104 89
all 7105
imp 7106 89
imp 7101 7107
all 7108
imp 7109 89
all 7110
imp 7111 89
* 384 5
= 7113 5020
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
all 7118
= 169 112
imp 7120 89
all 7121
imp 7122 89
= 113 112
imp 7124 89
all 7125
imp 7126 89
* 514 5
= 7128 5031
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
imp 4787 7135
imp 4958 7136
imp 3478 7137
imp 3471 7138
imp 3071 3525
imp 229 7140
all 7141
* 685 5
s 5056
= 7143 7144
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
imp 379 7151
imp 3602 7152
imp 7142 7153
imp 3521 7154
all 7155
= 216 519
imp 7157 89
all 7158
imp 7159 89
= 59 690
imp 7161 89
all 7162
imp 7163 89
imp 363 7164
imp 229 7165
all 7166
* 1202 5
* 755 1
s 7169
= 7168 7170
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 379 7177
imp 375 7178
imp 7167 7179
imp 7160 7180
all 7181
all 7182
spec 400 112 981
spec 7183 17 7184
spec 7156 17 7185
spec 7139 5 7186
mp 359 7187 981
mp 371 7188 981
spec 92 17 981
mp 7127 7189 7190
mp 7123 7191 981
* 1540 17
s 7193
= 5194 7194
imp 7195 89
all 7196
imp 7197 89
imp 753 7198
all 7199
imp 7200 89
all 7201
imp 7202 89
= 7 813
imp 7204 89
all 7205
imp 7206 89
* 2135 1
* 1624 17
s 7209
= 7208 7210
imp 7211 89
all 7212
imp 7213 89
imp 7207 7214
all 7215
imp 7216 89
all 7217
imp 7218 89
* 127 7194
+ 7220 17
* 1540 7221
s 7222
= 5194 7223
imp 7224 89
all 7225
imp 7226 89
imp 753 7227
all 7228
* 17 5020
+ 7230 1
spec 7217 7231 981
* 1202 1
= 7233 5
imp 7234 89
all 7235
imp 7236 89
s 5271
* 4855 7238
* 112 7238
+ 7240 5
* 2315 7241
s 7242
= 1 7223
* 1540 1
s 7245
* 127 7246
+ 7247 1
* 1540 7248
s 7249
* 5164 7246
= 7250 7251
* 1624 1
s 7253
* 5 7254
+ 7255 1
* 1624 7256
s 7257
* 1624 5
s 7259
* 7260 7254
= 7258 7261
all 7262
spec 411 2315 981
spec 7263 112 7264
spec 7252 5 7265
refl 7243
law 7267
subst 7244 7243 7239 7266 7268
= 1 127
imp 7270 89
* 5164 7194
= 5194 7272
imp 7273 89
all 7274
imp 7275 89
* 1624 364
s 7277
= 7233 7278
imp 7279 89
all 7280
imp 7281 89
* 7278 5
= 7233 7283
imp 7284 89
all 7285
imp 7286 89
imp 7282 7287
= 5116 17
imp 7289 89
all 7290
imp 7291 89
= 5116 69
imp 7293 89
all 7294
imp 7295 89
imp 7292 7296
all 7297
* 193 512
s 7299
spec 249 7300 981
spec 7298 4855 7301
spec 7288 7238 7302
= 7 364
imp 7304 89
all 7305
imp 7306 89
= 7208 7278
imp 7308 89
all 7309
imp 7310 89
imp 5191 7311
spec 7312 1 981
spec 209 127 4739
spec 252 1 981
spec 251 127 7315
mp 753 7316 981
mp 2925 7314 7317
mp 7271 7318 981
mp 7307 7313 7319
mp 5198 7303 7320
mp 7276 981 7321
intro 7322
* 1624 112
s 7324
* 7278 7325
= 7208 7326
imp 7327 89
all 7328
imp 7329 89
subst 4213 1 127 981 4331
* 813 690
s 7332
* 7333 1
= 7334 5
imp 7335 89
all 7336
imp 7337 89
* 7238 4855
= 1 7272
* 5164 1
* 1 5164
= 7341 7342
spec 66 4855 981
spec 7343 7238 7344
refl 7239
law 7346
subst 7340 7239 7339 7345 7347
* 563 519
s 7349
* 7350 1
= 7351 7194
imp 7352 89
all 7353
imp 7354 89
= 7334 7325
imp 7356 89
all 7357
imp 7358 89
* 7325 5
= 7334 7360
imp 7361 89
all 7362
imp 7363 89
imp 7359 7364
* 987 760
s 7366
* 7367 1
= 7368 17
imp 7369 89
all 7370
imp 7371 89
= 7368 69
imp 7373 89
all 7374
imp 7375 89
imp 7372 7376
all 7377
* 561 512
s 7379
spec 249 7380 981
spec 7378 7238 7381
spec 7365 4855 7382
* 7380 17
= 7384 7238
spec 7353 17 981
mp 7385 7386 981
intro 7387
mp 7355 7383 7388
subst 7338 7339 7239 7348 7389
subst 7330 127 1 7331 7390
mp 7276 981 7391
intro 7392
mp 7271 7323 7393
intro 7394
dne 7395
subst 7237 7239 7243 7269 7396
intro 7397
gen 7398
mp 7229 7232 7399
intro 7400
mp 7219 981 7401
intro 7402
gen 7403
mp 7116 981 7404
intro 7405
dne 7406
mp 7203 981 7407
intro 7408
gen 7409
mp 7119 7192 7410
intro 7411
dne 7412
mp 7112 981 7413
intro 7414
gen 7415
mp 7042 7097 7416
intro 7417
dne 7418
intro 7419
intro 7420
gen 7421
mp 7057 7093 7422
mp 7045 7049 7423
intro 7424
intro 7425
gen 7426
gen 7427
mp 443 7038 7428
intro 7429
s 148
* 17 7431
+ 7432 5
* 112 7433
s 7434
= 7435 1
* 17 17
* 5 7437
* 1 7438
+ 2160 6109
+ 7439 7440
+ 51 7441
s 348
* 7443 7431
= 1 7444
= 7444 1
+ 51 6109
+ 51 2160
* 7447 7448
+ 51 6087
+ 51 6085
* 7450 7451
= 7452 1
+ 7439 6109
+ 7448 7454
* 5 6090
+ 7456 6087
+ 7451 7457
= 7458 1
+ 2160 7454
+ 51 7460
+ 6085 7457
+ 51 7462
= 7463 216
+ 7456 1
+ 6085 7465
+ 6085 1
+ 7456 7467
= 7466 7468
+ 6110 8
+ 6110 1
+ 5 7471
= 7470 7472
all 7473
spec 34 2160 981
spec 7474 7439 7475
spec 7469 6109 7476
refl 7461
law 7478
subst 7464 7460 7441 7477 7479
+ 7451 1
+ 51 7467
= 7481 7482
+ 5618 1
= 7484 6943
all 7485
spec 23 51 981
spec 7486 2160 7487
spec 7483 7454 7488
subst 7459 7461 7442 7480 7489
* 51 7448
* 6109 7448
+ 7491 7492
* 51 7451
* 6087 7451
+ 7494 7495
= 7496 1
+ 7448 7492
+ 7451 7495
= 7499 7481
= 7495 1
+ 6109 7439
+ 6087 1
+ 1 6087
= 7503 7504
spec 15 6109 981
spec 7505 7439 7506
* 6109 2160
+ 6404 7508
* 6087 51
* 6087 6085
+ 7510 7511
= 7512 1
+ 6109 7508
+ 6087 7511
= 7515 7503
= 7511 1
* 1 7437
* 5 7518
* 5 6089
* 17 7520
= 7521 1
* 64 7437
spec 6413 7437 6414
* 59 7437
* 69 6089
* 1 6089
= 7526 7527
refl 7525
law 7529
subst 7528 59 64 2163 7530
= 1 7526
* 148 1
* 112 59
= 7533 7534
all 7535
spec 86 5 981
spec 7536 1 7537
spec 84 7437 7538
subst 7532 7525 7519 7539 7530
subst 7522 7525 7523 7531 7540
subst 7522 7523 7439 7524 7541
* 17 2160
* 5 7543
* 112 6085
* 17 7545
= 7546 70
= 7545 1
* 2160 17
* 6085 1
* 5 238
= 7550 7551
spec 85 17 5959
spec 7552 17 7553
* 70 17
* 148 112
= 7556 6600
= 238 6600
spec 66 17 981
spec 7558 1 7559
refl 7555
law 7561
subst 7557 70 2160 7560 7562
= 1 7556
spec 6343 1 6344
spec 7535 17 7565
subst 7564 7555 7543 7566 7562
subst 7548 7555 7549 7563 7567
subst 7548 7549 7518 7554 7568
refl 7544
law 7570
subst 7547 7543 7518 7569 7571
* 17 238
= 6431 7573
spec 7536 17 7537
spec 7574 2160 7575
subst 7517 7544 7519 7572 7576
subst 7517 7519 7439 7542 7577
refl 7514
law 7579
subst 7516 7508 7439 7578 7580
+ 1 7511
= 7512 7582
spec 53 6109 981
refl 7509
law 7585
subst 7583 6404 6109 7584 7586
subst 7513 7514 7502 7581 7587
* 6087 216
+ 7510 6431
= 7589 7590
* 6112 8
* 6112 5
+ 7593 6339
= 7592 7594
all 7595
spec 74 6109 981
spec 7596 51 7597
spec 7591 2160 7598
subst 7501 7509 7502 7588 7599
subst 7501 7502 7454 7507 7600
refl 7498
law 7602
subst 7500 7492 7454 7601 7603
+ 1 7495
= 7496 7605
= 7494 1
* 51 51
* 51 2160
+ 7608 7609
* 51 6085
+ 7608 7611
= 7612 1
+ 51 7609
+ 51 7611
= 7615 216
spec 56 2160 981
refl 7614
law 7618
subst 7616 7609 2160 7617 7619
+ 1 7611
= 7612 7621
spec 56 51 981
refl 7610
law 7624
subst 7622 7608 51 7623 7625
subst 7613 7614 7448 7620 7626
* 51 216
+ 7608 55
= 7628 7629
spec 6912 51 6913
spec 7630 2160 7631
subst 7607 7610 7448 7627 7632
refl 7493
law 7634
subst 7606 7491 7448 7633 7635
subst 7497 7498 7455 7604 7636
* 7450 1
+ 55 6431
= 7638 7639
spec 5622 6109 5623
spec 7640 7448 7641
subst 7453 7493 7455 7637 7642
subst 7453 7455 7442 7490 7643
* 7447 402
* 7450 7431
= 7646 7638
= 7431 1
+ 2160 51
+ 1 6085
= 7467 7650
spec 15 2160 981
spec 7651 51 7652
s 2160
+ 6085 51
= 1 7655
= 7655 1
+ 2160 0
s 7658
+ 6085 0
s 7660
= 7661 193
add0 2160
law 7663
refl 7659
law 7665
subst 7662 7658 2160 7664 7666
addS 2160 0
law 7668
subst 7657 7659 7654 7667 7669
refl 7649
law 7671
subst 7656 7649 7654 7670 7672
= 7431 193
refl 402
law 7675
subst 7674 70 2160 7560 7676
subst 7648 7654 7649 7673 7677
subst 7648 7649 7448 7653 7678
refl 7645
law 7680
subst 7647 402 7448 7679 7681
* 1 7431
= 7444 7683
= 7443 1
+ 6109 51
spec 7505 51 7506
s 6109
+ 6087 51
= 1 7689
= 7689 1
+ 6109 0
s 7692
+ 6087 0
s 7694
= 7695 193
add0 6109
law 7697
refl 7693
law 7699
subst 7696 7692 6109 7698 7700
addS 6109 0
law 7702
subst 7691 7693 7688 7701 7703
refl 7686
law 7705
subst 7690 7686 7688 7704 7706
= 7443 193
spec 7558 5 7559
refl 407
law 7710
subst 7708 69 6109 7709 7711
subst 7685 7688 7686 7707 7712
subst 7685 7686 7447 7687 7713
refl 408
law 7715
subst 7684 407 7447 7714 7716
subst 7446 7645 7449 7682 7717
subst 7446 7449 7442 7644 7718
subst 7445 408 7442 7719 7716
+ 7441 51
+ 6085 6087
+ 7456 7722
+ 7723 51
= 7724 1
+ 51 7440
+ 7439 7726
+ 7456 216
+ 51 7465
= 7728 7729
* 17 6115
+ 7731 8
+ 7731 1
+ 5 7733
= 7732 7734
all 7735
spec 34 7439 981
spec 7736 51 7737
spec 7730 7440 7738
+ 7440 51
+ 7439 7740
+ 7722 51
+ 7456 7742
= 7743 7465
= 7742 1
+ 2160 7447
+ 6085 216
= 7747 7482
spec 7474 51 7475
spec 7748 6109 7749
+ 2160 7686
+ 6085 7689
= 7752 7467
refl 7751
law 7754
subst 7753 7686 7447 7687 7755
+ 7722 1
+ 6085 7503
= 7757 7758
+ 6110 5
+ 7760 1
= 7761 7470
all 7762
spec 23 2160 981
spec 7763 6109 7764
spec 7759 51 7765
subst 7745 7751 7746 7756 7766
subst 7745 7746 7726 7750 7767
refl 7741
law 7769
subst 7744 7740 7726 7768 7770
+ 7723 1
+ 7456 7757
= 7772 7773
+ 7731 5
+ 7775 1
= 7776 7732
all 7777
spec 23 7439 981
spec 7778 7440 7779
spec 7774 51 7780
subst 7725 7741 7727 7771 7781
subst 7725 7727 7442 7739 7782
s 7441
= 1 7724
+ 7441 0
s 7786
+ 7723 0
s 7788
= 7789 193
add0 7441
law 7791
refl 7787
law 7793
subst 7790 7786 7441 7792 7794
addS 7441 0
law 7796
subst 7725 7787 7784 7795 7797
refl 7721
law 7799
subst 7785 7721 7784 7798 7800
= 7435 193
= 7434 1
* 1 6109
+ 7804 5
+ 1 7805
* 17 7806
* 5 6087
+ 7808 17
+ 5 7809
* 112 7810
= 7811 1
* 17 7805
+ 70 7813
* 112 7809
+ 148 7815
= 7816 1
+ 2160 7813
+ 6085 7815
= 7819 7467
= 7815 1
* 17 7804
+ 7822 69
* 112 7808
+ 7824 348
= 7825 1
+ 7439 69
+ 7456 348
= 7828 7465
refl 7827
law 7830
subst 7829 69 6109 7709 7831
+ 1 348
= 7825 7833
= 7824 1
* 17 6109
* 1 7836
* 5 6800
= 7838 59
= 6800 1
* 6109 17
spec 7574 17 7575
* 69 17
= 6806 6600
refl 7843
law 7845
subst 7844 69 6109 7709 7846
= 1 6806
* 348 1
* 112 70
= 7849 7850
spec 6343 5 6344
spec 7851 17 7852
subst 7848 7843 7836 7853 7846
subst 7840 7843 7841 7847 7854
subst 7840 7841 7438 7842 7855
refl 7837
law 7857
subst 7839 7836 7438 7856 7858
* 2160 6109
spec 7552 6109 7553
* 70 6109
* 148 6087
= 7863 6088
refl 7862
law 7865
subst 7864 70 2160 7560 7866
= 1 7863
spec 7535 6109 7565
subst 7868 7862 7822 7869 7866
subst 7835 7862 7860 7867 7870
subst 7835 7860 7837 7861 7871
subst 7835 7837 7439 7859 7872
refl 7823
law 7874
subst 7834 7822 7439 7873 7875
subst 7826 7827 7454 7832 7876
+ 7808 1
* 112 7878
+ 7824 238
= 7879 7880
spec 6312 7804 6313
spec 7881 5 7882
subst 7821 7823 7454 7877 7883
refl 7818
law 7885
subst 7820 7813 7454 7884 7886
+ 1 7815
= 7816 7888
refl 7814
law 7890
subst 7889 70 2160 7560 7891
subst 7817 7818 7460 7887 7892
spec 6312 1 6313
spec 5467 7805 7894
subst 7812 7814 7460 7893 7895
subst 7812 7460 7441 7477 7896
= 7434 238
= 7433 1
+ 7805 1
+ 7809 5
= 7901 1
+ 7804 13
+ 7808 8
+ 5 7878
= 7904 7905
* 17 6112
+ 7907 8
+ 7907 1
+ 5 7909
= 7908 7910
all 7911
spec 34 7804 981
spec 7912 1 7913
spec 7906 5 7914
+ 7804 8
+ 7808 18
= 7917 7878
refl 7916
law 7919
subst 7918 8 13 5667 7920
+ 7809 1
+ 7808 25
= 7922 7923
+ 7907 5
+ 7925 1
= 7926 7908
all 7927
spec 23 7804 981
spec 7928 5 7929
spec 7924 1 7930
subst 7902 7916 7903 7921 7931
subst 7902 7903 7806 7915 7932
= 7433 13
= 7432 1
* 5 7448
* 17 7451
= 7937 1
+ 5 7804
spec 4765 7804 4766
* 5 2160
+ 5451 7941
* 17 6085
+ 5454 7943
= 7944 1
+ 5 7941
+ 17 7943
= 7947 25
= 7943 1
* 64 17
spec 6413 17 6414
* 59 17
* 69 112
= 7953 6600
refl 7952
law 7955
subst 7954 59 64 2163 7956
= 1 7953
spec 84 17 7538
subst 7958 7952 7941 7959 7956
subst 7949 7952 7950 7957 7960
subst 7949 7950 7804 7951 7961
refl 7946
law 7963
subst 7948 7941 7804 7962 7964
+ 1 7943
= 7944 7966
refl 7942
law 7968
subst 7967 5451 5 5477 7969
subst 7945 7946 7939 7965 7970
spec 5484 2160 5485
subst 7938 7942 7939 7971 7972
subst 7938 7939 7805 7940 7973
= 7432 70
refl 403
law 7976
subst 7975 402 7448 7679 7977
subst 7935 7936 7805 7974 7978
refl 404
law 7980
subst 7934 403 7805 7979 7981
subst 7899 7900 7806 7933 7982
refl 405
law 7984
subst 7898 404 7806 7983 7985
subst 7803 7807 7441 7897 7986
refl 406
law 7988
subst 7802 405 7441 7987 7989
subst 7436 7784 7721 7801 7990
subst 7436 7721 7442 7783 7991
subst 7436 7442 408 7720 7992
gen 7993
gen 7994
gen 7995
mp 412 7430 7996
intro 7997
* 1053 5
* 7380 1
s 8000
= 7999 8001
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
all 8006
imp 8007 89
= 58 364
imp 8009 89
all 8010
spec 3477 193 981
spec 220 1 981
mp 220 8012 8013
= 113 127
imp 8015 89
all 8016
imp 8017 89
imp 635 186
imp 948 8019
spec 2636 17 2637
spec 8020 112 8021
+ 193 5
= 8023 17
spec 421 5 981
+ 6 17
= 8026 1
+ 51 13
+ 168 5
= 1 8029
= 8029 1
+ 51 17
+ 8032 5
= 8033 1
+ 51 18
= 8035 216
refl 6943
law 8037
subst 8036 8 13 5667 8038
+ 8032 1
+ 51 25
= 8040 8041
spec 7486 5 7487
spec 8042 1 8043
subst 8034 6943 8028 8039 8044
= 8029 13
= 168 1
+ 5 51
spec 4765 51 4766
+ 17 51
= 1 8050
= 8050 1
+ 5 0
s 8053
+ 17 0
s 8055
= 8056 193
add0 5
law 8058
refl 8054
law 8060
subst 8057 8053 5 8059 8061
addS 5 0
law 8063
subst 8052 8054 6 8062 8064
refl 8048
law 8066
subst 8051 8048 6 8065 8067
subst 8047 8048 5618 8049 8068
refl 7
law 8070
subst 8046 6 5618 8069 8071
subst 8031 7484 8028 8045 8072
subst 8030 7 8028 8073 8071
+ 216 5
spec 7486 1 7487
spec 7485 5 8076
= 8026 42
= 6 1
+ 1 51
spec 15 1 981
spec 14 51 8081
= 1 8048
= 8048 1
+ 1 0
s 8085
= 8054 193
add0 1
law 8088
refl 8086
law 8090
subst 8087 8085 1 8089 8091
addS 1 0
law 8093
subst 8084 8086 193 8092 8094
refl 8080
law 8096
subst 8083 8080 193 8095 8097
subst 8079 8080 216 8082 8098
refl 8023
law 8100
subst 8078 193 216 8099 8101
subst 8027 8075 8028 8077 8102
subst 8027 8028 7 8074 8103
subst 8027 7 17 981 8104
mp 8024 8025 8105
intro 8106
mp 423 8022 8107
mp 8018 8108 981
mp 4787 8014 8109
* 1817 5
s 7351
= 8111 8112
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
all 8117
imp 8118 89
* 1053 1
* 1052 1052
* 1052 8121
s 8122
= 8120 8123
imp 8124 89
all 8125
= 216 1052
imp 8127 89
all 8128
imp 8129 89
spec 346 380 981
= 216 568
imp 8132 89
all 8133
imp 8134 89
imp 229 8135
imp 4966 8136
spec 236 168 981
spec 8137 364 8138
mp 4962 8139 4998
mp 3521 8140 981
mp 8130 8131 8141
* 1840 5
s 7334
= 8143 8144
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
all 8149
imp 8150 89
* 561 17
* 561 1816
* 8152 8153
+ 8154 5
* 1817 8155
= 8156 8112
imp 8157 89
all 8158
imp 8159 89
* 283 5
* 283 1052
* 8161 8162
+ 8163 1
spec 8149 8164 981
* 1053 8164
* 7380 8163
s 8167
= 8166 8168
spec 8158 8163 981
= 8156 1
* 1053 8163
+ 8172 8120
* 1817 8154
+ 8174 8111
= 8175 1
+ 8172 8123
* 1816 1816
* 1816 8178
s 8179
+ 8174 8180
= 8181 1
* 513 8163
s 8183
+ 8172 8184
* 2574 8154
s 8186
+ 8174 8187
= 8188 1
+ 1053 513
* 8190 8163
s 8191
+ 1817 2574
* 8193 8154
s 8194
* 1 8154
s 8196
= 8195 8197
= 1 7350
= 7350 1
+ 283 168
* 8201 512
s 8202
+ 561 283
* 8204 519
s 8205
= 8206 1
+ 1052 513
s 8208
= 1 8193
+ 1817 1
+ 1816 1
s 8212
= 8211 8213
spec 11 1052 981
spec 8214 513 8215
refl 8190
law 8217
subst 8210 8190 8209 8216 8218
= 8206 193
* 8204 1
+ 571 288
= 8221 8222
+ 563 5
* 8224 1
+ 4209 59
= 8225 8226
all 8227
spec 80 283 981
spec 8228 168 8229
spec 8223 512 8230
refl 8203
law 8232
subst 8220 8202 8208 8231 8233
subst 8207 8209 8190 8219 8234
* 1 519
s 8236
= 7350 8237
+ 283 17
s 8239
= 1 8204
addS 283 17
law 8242
refl 8201
law 8244
subst 8241 8201 8240 8243 8245
= 563 193
+ 561 112
= 1 8248
refl 8239
law 8250
subst 8249 8239 127 981 8251
refl 561
law 8253
subst 8247 127 8239 8252 8254
subst 5630 8240 8201 8246 8255
refl 7380
law 8257
subst 8238 561 8201 8256 8258
subst 8200 8203 8190 8235 8259
subst 8199 7380 8190 8260 8258
refl 8192
law 8262
subst 8198 8190 7380 8261 8263
+ 8172 8183
s 8265
+ 8174 8186
s 8267
= 8268 193
= 1 8194
* 8193 1
* 1817 1
* 2574 1
+ 8272 8273
= 8271 8274
+ 1840 5
* 8276 1
* 1840 1
+ 8278 59
= 8277 8279
all 8280
spec 80 1053 981
spec 8281 513 8282
spec 8275 8163 8283
refl 8191
law 8285
subst 8270 8191 8265 8284 8286
refl 8266
law 8288
subst 8269 8265 8191 8287 8289
addS 8172 8183
law 8291
subst 8189 8266 8192 8290 8292
subst 8189 8192 8168 8264 8293
+ 8174 193
= 8181 8295
= 1 8186
= 8186 1
* 168 8161
* 512 8162
* 8299 8300
* 519 8153
* 1 8302
= 8303 8179
* 283 8152
= 1 8305
= 8305 1
* 168 5
* 283 8308
* 283 17
* 561 8310
= 8311 571
refl 8309
law 8313
subst 8312 8308 512 981 8314
+ 7808 6085
+ 6109 8316
+ 5 8317
= 1 8311
= 8311 1
+ 5 6109
* 6254 8321
* 5600 6092
= 8323 1
+ 8321 8316
+ 6092 1
+ 17 7503
= 8326 8327
spec 5357 6109 5358
spec 8328 8316 8329
* 51 8321
* 112 8321
+ 8331 8332
* 51 6092
* 127 6092
+ 8334 8335
= 8336 1
+ 8321 8332
+ 6092 8335
= 8339 8326
= 8335 1
+ 6085 7808
+ 1 6110
= 7471 8343
spec 15 6085 981
spec 8344 7808 8345
* 112 6109
+ 148 8347
* 127 6087
+ 146 8349
= 8350 1
+ 6085 8347
+ 6110 8349
= 8353 7471
= 8349 1
* 5 348
* 17 6080
= 8357 70
refl 8356
law 8359
subst 8358 348 6087 6505 8360
* 6085 17
* 6110 1
* 17 1780
= 8363 8364
spec 7536 112 7537
spec 8365 17 8366
* 148 17
* 146 112
= 8369 6600
refl 8368
law 8371
subst 8370 148 6085 6841 8372
= 1 8369
* 146 1
* 127 70
= 8375 8376
spec 6816 5 6817
spec 8377 17 8378
subst 8374 8368 8347 8379 8372
subst 8355 8368 8362 8373 8380
subst 8355 8362 8356 8367 8381
subst 8355 8356 7808 8361 8382
refl 8352
law 8384
subst 8354 8347 7808 8383 8385
+ 1 8349
= 8350 8387
refl 8348
law 8389
subst 8388 148 6085 6841 8390
subst 8351 8352 8342 8386 8391
* 127 25
+ 146 1780
= 8393 8394
* 364 8
+ 5963 1801
= 8396 8397
all 8398
spec 74 112 981
spec 8399 5 8400
spec 8395 6109 8401
subst 8341 8348 8342 8392 8402
subst 8341 8342 8316 8346 8403
refl 8338
law 8405
subst 8340 8332 8316 8404 8406
+ 1 8335
= 8336 8408
= 8334 1
* 51 6109
+ 719 8411
+ 4977 6887
= 8413 1
+ 5 8411
+ 17 6887
= 8416 25
spec 56 6109 981
refl 8415
law 8419
subst 8417 8411 6109 8418 8420
+ 1 6887
= 8413 8422
refl 8412
law 8424
subst 8423 719 5 6901 8425
subst 8414 8415 8321 8421 8426
spec 6908 6109 6914
subst 8410 8412 8321 8427 8428
refl 8333
law 8430
subst 8409 8331 8321 8429 8431
subst 8337 8338 8325 8407 8432
spec 7009 8321 7010
subst 8324 8333 8325 8433 8434
subst 8324 8325 8318 8330 8435
* 6254 8308
* 5600 8310
= 8438 7007
= 8310 1
* 8032 5
* 6254 17
= 8442 1
+ 719 69
+ 4977 348
= 8445 1
+ 5 69
+ 17 348
= 8448 25
refl 8447
law 8450
subst 8449 69 6109 7709 8451
= 8445 7833
refl 8444
law 8454
subst 8453 719 5 6901 8455
subst 8446 8447 8321 8452 8456
= 6988 6991
spec 5622 17 5623
spec 8458 5 8459
subst 8443 8444 8321 8457 8460
= 8310 2160
= 283 1
spec 3194 51 3195
= 1 6459
= 6459 1
= 6464 193
add0 17
law 8468
refl 8056
law 8470
subst 8467 8055 17 8469 8471
addS 17 0
law 8473
subst 8466 8056 168 8472 8474
refl 8050
law 8476
subst 8465 8050 168 8475 8477
subst 8463 8050 8032 8464 8478
refl 8308
law 8480
subst 8462 168 8032 8479 8481
subst 8440 8441 8321 8461 8482
refl 8437
law 8484
subst 8439 8308 8321 8483 8485
* 1 8310
= 8311 8487
subst 8488 283 6254 6477 8314
subst 8320 8437 8322 8486 8489
subst 8320 8322 8318 8436 8490
subst 8319 8309 8318 8491 8314
+ 5 6085
* 8032 8493
+ 17 6110
* 6254 8495
= 8496 1
+ 6109 7808
+ 8493 8498
+ 6087 7907
+ 8495 8500
= 8501 1
+ 6085 8498
+ 5 8503
+ 6110 8500
+ 17 8505
= 8506 25
= 8505 1
+ 6109 8342
+ 6110 7907
+ 6087 8510
= 8511 7503
refl 8509
law 8513
subst 8512 8342 8316 8346 8514
+ 6110 7503
+ 6087 7471
= 8516 8517
+ 6225 8
+ 6225 1
+ 5 8520
= 8519 8521
all 8522
spec 34 6085 981
spec 8523 6109 8524
spec 8518 7808 8525
subst 8508 8509 8317 8515 8526
refl 8504
law 8528
subst 8507 8503 8317 8527 8529
+ 8495 1
+ 17 7471
= 8531 8532
spec 5357 6085 5358
spec 8533 8498 8534
subst 8502 8504 8318 8530 8535
* 51 8493
* 17 8493
+ 8537 8538
* 51 8495
* 112 8495
+ 8540 8541
= 8542 1
+ 8493 8538
+ 8495 8541
= 8545 8531
= 8541 1
+ 69 7943
* 112 6110
+ 348 8549
= 8550 1
+ 6109 7943
+ 6087 8549
= 8553 7503
= 8549 1
* 6109 112
spec 7574 112 7575
* 348 127
= 8558 5954
refl 7953
law 8560
subst 8559 69 6109 7709 8561
= 1 8558
spec 7851 112 7852
subst 8563 7953 7943 8564 8561
subst 8555 7953 8556 8562 8565
subst 8555 8556 7808 8557 8566
refl 8552
law 8568
subst 8554 7943 7808 8567 8569
+ 1 8549
= 8550 8571
refl 8548
law 8573
subst 8572 69 6109 7709 8574
subst 8551 8552 8498 8570 8575
* 112 25
+ 348 238
= 8577 8578
spec 6312 5 6313
spec 8579 6085 8580
subst 8547 8548 8498 8576 8581
refl 8544
law 8583
subst 8546 8538 8498 8582 8584
+ 1 8541
= 8542 8586
= 8540 1
+ 719 7611
* 51 6110
+ 4977 8590
= 8591 1
+ 5 7611
+ 17 8590
= 8594 25
spec 56 6085 981
refl 8593
law 8597
subst 8595 7611 6085 8596 8598
+ 1 8590
= 8591 8600
refl 8589
law 8602
subst 8601 719 5 6901 8603
subst 8592 8593 8493 8599 8604
spec 6908 6085 6914
subst 8588 8589 8493 8605 8606
refl 8539
law 8608
subst 8587 8537 8493 8607 8609
subst 8543 8544 8499 8585 8610
spec 8458 8493 8459
subst 8497 8539 8499 8611 8612
subst 8497 8499 8318 8536 8613
* 8032 8161
* 6254 8152
= 8616 6988
= 8152 1
* 6254 5
* 5600 17
= 8620 1
+ 719 148
+ 4977 146
= 8623 1
+ 5 148
+ 17 146
= 8626 25
refl 8625
law 8628
subst 8627 148 6085 6841 8629
+ 1 146
= 8623 8631
refl 8622
law 8633
subst 8632 719 5 6901 8634
subst 8624 8625 8493 8630 8635
spec 7009 5 7010
subst 8621 8622 8493 8636 8637
= 8152 2160
refl 8161
law 8640
subst 8639 283 6254 6477 8641
subst 8618 8619 8493 8638 8642
refl 8615
law 8644
subst 8617 8161 8493 8643 8645
* 1 8152
= 8305 8647
refl 8299
law 8649
subst 8648 168 8032 8479 8650
subst 8307 8615 8494 8646 8651
subst 8307 8494 8318 8614 8652
subst 8307 8318 8309 8492 8653
subst 8307 8309 1052 8315 8654
subst 8306 8299 1052 8655 8650
* 1816 1
= 8657 8179
= 1 8302
= 8302 1
* 512 283
* 8661 1052
* 519 561
* 8663 1816
* 1 1816
= 8664 8665
* 519 1
= 8667 8236
spec 66 512 981
spec 8668 283 8669
refl 8662
law 8671
subst 8666 8661 1052 8670 8672
= 1 8664
* 8663 1
* 519 571
= 8675 8676
* 690 5
* 8678 1
* 690 59
= 8679 8680
all 8681
spec 86 512 981
spec 8682 283 8683
spec 8677 1052 8684
subst 8674 8662 8300 8685 8672
subst 8660 8662 8121 8673 8686
refl 8300
law 8688
subst 8659 8300 8121 8687 8689
refl 8122
law 8691
subst 8658 8121 8300 8690 8692
subst 8304 1052 8299 8656 8693
* 8152 1
* 2574 8695
* 8305 8667
= 8696 8697
* 5073 59
* 690 1
* 568 8700
= 8699 8701
all 8702
* 4205 59
* 2888 70
= 8704 8705
all 8706
all 8707
spec 354 168 981
spec 8708 512 8709
spec 8703 8161 8710
spec 8698 8162 8711
subst 8298 8301 8122 8694 8712
refl 8183
law 8714
subst 8297 8183 8122 8713 8715
refl 8177
law 8717
subst 8296 8122 8183 8716 8718
subst 8182 8185 8168 8294 8719
+ 8174 1
= 8175 8721
refl 8173
law 8723
subst 8722 8120 8123 981 8724
subst 8176 8177 8168 8720 8725
+ 8154 1
* 1817 8727
+ 8174 8272
= 8728 8729
* 1840 8
+ 8143 8278
= 8731 8732
all 8733
spec 74 1053 981
spec 8734 8163 8735
spec 8730 1 8736
subst 8171 8173 8168 8726 8737
mp 8169 8170 8738
intro 8739
mp 8160 8165 8740
intro 8741
mp 8151 981 8742
intro 8743
gen 8744
mp 8126 8142 8745
intro 8746
dne 8747
mp 8119 981 8748
intro 8749
gen 8750
mp 8011 8110 8751
intro 8752
dne 8753
mp 8008 981 8754
intro 8755
gen 8756
mp 378 981 8757
intro 8758
dne 8759
intro 8760
intro 8761
intro 8762
intro 8763
gen 8764
gen 8765
gen 8766
gen 8767
mp 401 7998 8768
intro 8769
* 6080 69
= 8771 1
* 112 83
* 112 69
* 127 8774
= 8775 1
* 112 6412
* 146 148
= 1 8778
spec 8377 70 8378
refl 350
law 8781
subst 8779 350 8777 8780 8782
= 8775 1780
= 8774 1
* 17 148
= 1 8786
= 8786 1
= 8786 70
refl 6412
law 8790
subst 8789 70 2160 7560 8791
subst 8788 7941 7804 7962 8792
subst 8787 6412 7804 8793 8791
* 17 64
= 8347 1
* 1 69
= 8356 59
refl 8797
law 8799
subst 8798 69 6109 7709 8800
* 2160 5
spec 7552 5 7553
* 70 5
= 8368 2160
refl 8804
law 8806
subst 8805 70 2160 7560 8807
= 1 8368
spec 7535 5 7565
subst 8809 8804 8795 8810 8807
subst 8796 8804 8802 8808 8811
subst 8796 8802 8797 8803 8812
subst 8796 8797 7804 8801 8813
= 8774 238
refl 83
law 8816
subst 8815 59 64 2163 8817
subst 8785 8795 7804 8814 8818
subst 8785 7804 6412 8794 8819
refl 8773
law 8821
subst 8784 83 6412 8820 8822
subst 8776 8777 350 8783 8823
spec 6815 59 6818
subst 8772 8773 350 8824 8825
gen 8826
gen 8827
gen 8828
gen 8829
mp 355 8770 8830
intro 8831
spec 337 1 981
mp 229 8833 981
* 168 1
* 17 7437
s 8836
= 8835 8837
imp 8838 89
all 8839
imp 8840 89
s 59
* 6 8842
= 8843 341
spec 8839 8842 981
s 64
* 193 8846
* 1 1
* 1 8848
s 8849
= 8847 8850
subst 3780 5 193 981 3782
s 6
* 6 5
s 8854
* 8853 8855
= 8856 1
+ 8848 8849
+ 8848 8858
+ 8848 8859
+ 1 8860
+ 1 8861
+ 1 8862
+ 51 8863
+ 51 8864
* 193 193
* 193 8866
s 8867
* 6 6
* 6 8869
s 8870
= 1 8871
= 8871 1
+ 8864 51
+ 339 340
+ 339 8875
+ 339 8876
+ 5 8877
+ 5 8878
+ 5 8879
+ 51 8880
+ 8881 51
= 8882 1
+ 8863 51
+ 51 8884
+ 8880 51
+ 51 8886
= 8887 216
= 8886 1
+ 51 8862
+ 1 8890
spec 6944 8862 6946
+ 8862 51
+ 1 8893
+ 8879 51
+ 5 8895
= 8896 8
= 8895 1
+ 51 8861
+ 1 8899
spec 6944 8861 6946
+ 8861 51
+ 1 8902
+ 8878 51
+ 5 8904
= 8905 8
= 8904 1
+ 51 8860
+ 1 8908
spec 6944 8860 6946
+ 8860 51
+ 1 8911
+ 8877 51
+ 5 8913
= 8914 8
= 8913 1
+ 51 8859
+ 8848 8917
+ 339 216
+ 339 1
+ 51 8920
= 8919 8921
+ 7437 8
+ 7437 1
+ 5 8924
= 8923 8925
all 8926
spec 34 8848 981
spec 8927 51 8928
spec 8922 8859 8929
+ 8859 51
+ 8848 8931
+ 8876 51
+ 339 8933
= 8934 8920
= 8933 1
+ 51 8858
+ 8848 8937
spec 8922 8858 8929
+ 8858 51
+ 8848 8940
+ 8875 51
+ 339 8942
= 8943 8920
= 8942 1
+ 51 8849
+ 8848 8946
spec 8922 8849 8929
+ 8849 51
+ 8848 8949
+ 340 51
+ 339 8951
= 8952 8920
+ 340 1
+ 1 340
= 8954 8955
spec 15 8849 981
spec 8956 51 8957
refl 8950
law 8959
subst 8953 8949 8946 8958 8960
+ 8875 1
+ 339 8954
= 8962 8963
+ 7437 5
+ 8965 1
= 8966 8923
all 8967
spec 23 8848 981
spec 8968 8849 8969
spec 8964 51 8970
subst 8945 8950 8947 8961 8971
subst 8945 8947 8937 8948 8972
refl 8941
law 8974
subst 8944 8940 8937 8973 8975
+ 8876 1
+ 339 8962
= 8977 8978
spec 8968 8858 8969
spec 8979 51 8980
subst 8936 8941 8938 8976 8981
subst 8936 8938 8917 8939 8982
refl 8932
law 8984
subst 8935 8931 8917 8983 8985
+ 8877 1
+ 339 8977
= 8987 8988
spec 8968 8859 8969
spec 8989 51 8990
subst 8916 8932 8918 8986 8991
subst 8916 8918 8908 8930 8992
refl 8912
law 8994
subst 8915 8911 8908 8993 8995
+ 8878 1
+ 5 8987
= 8997 8998
spec 22 8860 5400
spec 8999 51 9000
subst 8907 8912 8909 8996 9001
subst 8907 8909 8899 8910 9002
refl 8903
law 9004
subst 8906 8902 8899 9003 9005
+ 8879 1
+ 5 8997
= 9007 9008
spec 22 8861 5400
spec 9009 51 9010
subst 8898 8903 8900 9006 9011
subst 8898 8900 8890 8901 9012
refl 8894
law 9014
subst 8897 8893 8890 9013 9015
+ 8880 1
+ 5 9007
= 9017 9018
spec 22 8862 5400
spec 9019 51 9020
subst 8889 8894 8891 9016 9021
subst 8889 8891 8864 8892 9022
refl 8885
law 9024
subst 8888 8884 8864 9023 9025
+ 8881 1
+ 51 9017
= 9027 9028
spec 7486 8863 7487
spec 9029 51 9030
subst 8883 8885 8865 9026 9031
s 8864
= 1 8882
+ 8864 0
s 9035
+ 8881 0
s 9037
= 9038 193
add0 8864
law 9040
refl 9036
law 9042
subst 9039 9035 8864 9041 9043
addS 8864 0
law 9045
subst 8883 9036 9033 9044 9046
refl 8874
law 9048
subst 9034 8874 9033 9047 9049
= 8871 193
= 8870 1
+ 1 8848
+ 1 9053
+ 51 9054
* 216 9055
+ 5 339
+ 5 9057
+ 51 9058
* 5618 9059
= 9060 1
+ 1 8859
+ 9055 9062
+ 5 8876
+ 9059 9064
= 9065 1
+ 9054 9062
+ 51 9067
+ 9058 9064
+ 51 9069
= 9070 216
= 9069 1
+ 9053 9062
+ 1 9073
+ 9057 9064
+ 5 9075
= 9076 8
= 9075 1
+ 8848 9062
+ 1 9079
+ 339 9064
+ 5 9081
= 9082 8
+ 339 8
+ 5 8920
= 9084 9085
spec 8927 1 8928
spec 9086 8859 9087
refl 9080
law 9089
subst 9083 9079 8861 9088 9090
+ 9057 1
= 9092 9085
spec 22 8848 5400
spec 9093 9062 9094
subst 9078 9080 8862 9091 9095
refl 9074
law 9097
subst 9077 9073 8862 9096 9098
+ 9058 1
+ 5 9092
= 9100 9101
spec 22 9053 5400
spec 9102 9062 9103
subst 9072 9074 8863 9099 9104
refl 9068
law 9106
subst 9071 9067 8863 9105 9107
+ 9059 1
+ 51 9100
= 9109 9110
spec 7486 9054 7487
spec 9111 9062 9112
subst 9066 9068 8864 9108 9113
* 51 9055
* 1 9055
+ 9115 9116
* 51 9059
* 5 9059
+ 9118 9119
= 9120 1
+ 9055 9116
+ 9059 9119
= 9123 9109
= 9119 1
* 1 9054
+ 52 9126
* 5 9058
+ 5451 9128
= 9129 1
+ 1 9126
+ 5 9128
= 9132 8
= 9128 1
* 1 9053
+ 8848 9135
* 5 9057
+ 339 9137
= 9138 8920
* 5 8
+ 339 59
= 9140 9141
spec 73 1 5505
spec 9142 8848 9143
refl 9136
law 9145
subst 9139 9135 8858 9144 9146
spec 9142 9053 9143
subst 9134 9136 8859 9147 9148
refl 9131
law 9150
subst 9133 9126 8859 9149 9151
+ 1 9128
= 9129 9153
refl 9127
law 9155
subst 9154 52 1 5513 9156
subst 9130 9131 9062 9152 9157
spec 5520 9054 5521
subst 9125 9127 9062 9158 9159
refl 9122
law 9161
subst 9124 9116 9062 9160 9162
+ 1 9119
= 9120 9164
= 9118 1
* 51 9054
+ 7608 9167
* 51 9058
+ 7608 9169
= 9170 1
+ 51 9167
+ 51 9169
= 9173 216
= 9169 1
* 51 9053
+ 55 9176
* 51 9057
+ 719 9178
= 9179 1
+ 1 9176
+ 5 9178
= 9182 8
= 9178 1
* 51 8848
+ 55 9185
* 51 339
+ 719 9187
= 9188 1
+ 1 9185
+ 5 9187
= 9191 8
spec 56 8848 981
refl 9190
law 9194
subst 9192 9185 8848 9193 9195
+ 1 9187
= 9188 9197
refl 9186
law 9199
subst 9198 55 1 6015 9200
subst 9189 9190 9053 9196 9201
spec 6912 1 6913
spec 6911 8848 9203
subst 9184 9186 9053 9202 9204
refl 9181
law 9206
subst 9183 9176 9053 9205 9207
+ 1 9178
= 9179 9209
refl 9177
law 9211
subst 9210 55 1 6015 9212
subst 9180 9181 9054 9208 9213
spec 6911 9053 9203
subst 9175 9177 9054 9214 9215
refl 9172
law 9217
subst 9174 9167 9054 9216 9218
+ 1 9169
= 9170 9220
refl 9168
law 9222
subst 9221 7608 51 7623 9223
subst 9171 9172 9055 9219 9224
spec 7630 9054 7631
subst 9166 9168 9055 9225 9226
refl 9117
law 9228
subst 9165 9115 9055 9227 9229
subst 9121 9122 9063 9163 9230
spec 5622 1 5623
spec 5621 9055 9232
subst 9061 9117 9063 9231 9233
subst 9061 9063 8864 9114 9234
* 216 8866
* 5618 8869
= 9237 5619
= 8869 1
* 216 216
* 5618 5618
= 9241 1
+ 216 9053
spec 7485 9053 8076
* 1 216
+ 7628 9245
* 51 5618
* 5 5618
+ 9247 9248
= 9249 1
+ 216 9245
+ 5618 9248
= 9252 7484
= 9248 1
+ 52 8848
+ 5451 339
+ 1 339
= 9256 9257
refl 9255
law 9259
subst 9258 52 1 5513 9260
spec 5520 1 5521
subst 9254 9255 9053 9261 9262
refl 9251
law 9264
subst 9253 9245 9053 9263 9265
+ 1 9248
= 9249 9267
= 9247 1
+ 7608 719
= 9270 1
+ 51 55
+ 51 719
= 9273 216
refl 9272
law 9275
subst 9274 55 1 6015 9276
+ 1 719
= 9270 9278
refl 7629
law 9280
subst 9279 7608 51 7623 9281
subst 9271 9272 216 9277 9282
spec 7630 1 7631
subst 9269 7629 216 9283 9284
refl 9246
law 9286
subst 9268 7628 216 9285 9287
subst 9250 9251 9243 9266 9288
spec 5621 216 9232
subst 9242 9246 9243 9289 9290
subst 9242 9243 9055 9244 9291
* 216 193
* 5618 6
= 9294 5619
refl 9293
law 9296
subst 9295 193 216 8099 9297
* 1 6
= 8869 9299
refl 8866
law 9301
subst 9300 193 216 8099 9302
subst 9239 9293 9240 9298 9303
subst 9239 9240 9055 9292 9304
refl 9236
law 9306
subst 9238 8866 9055 9305 9307
* 1 8869
= 8870 9309
refl 8867
law 9311
subst 9310 193 216 8099 9312
subst 9052 9236 9056 9308 9313
subst 9052 9056 8864 9235 9314
refl 8868
law 9316
subst 9051 8867 8864 9315 9317
subst 8873 9033 8874 9050 9318
subst 8873 8874 8865 9032 9319
subst 8872 8868 8865 9320 9317
+ 51 216
+ 51 9053
* 9322 9323
+ 51 5618
+ 51 9057
* 9325 9326
= 9327 1
+ 1 9062
+ 51 9329
+ 9323 9330
+ 5 9064
+ 51 9332
+ 9326 9333
= 9334 1
+ 9053 9330
+ 51 9336
+ 9057 9333
+ 51 9338
= 9339 216
= 9338 1
+ 8848 9330
+ 1 9342
+ 339 9333
+ 5 9344
= 9345 8
= 9344 1
+ 8848 9329
+ 51 9348
+ 339 9332
+ 51 9350
= 9351 216
= 9350 1
spec 9086 9062 9087
subst 9353 9080 8862 9091 9354
refl 9349
law 9356
subst 9352 9348 8862 9355 9357
spec 8922 9329 8929
subst 9347 9349 8890 9358 9359
refl 9343
law 9361
subst 9346 9342 8890 9360 9362
spec 9093 9330 9094
subst 9341 9343 8891 9363 9364
subst 9341 8891 8864 8892 9365
refl 9337
law 9367
subst 9340 9336 8864 9366 9368
+ 9326 1
+ 51 9092
= 9370 9371
spec 7486 9053 7487
spec 9372 9330 9373
subst 9335 9337 8865 9369 9374
* 51 9323
* 216 9323
+ 9376 9377
* 51 9326
* 5618 9326
+ 9379 9380
= 9381 1
+ 9323 9377
+ 9326 9380
= 9384 9370
= 9380 1
+ 1 8858
+ 9323 9387
+ 5 8875
+ 9326 9389
= 9390 1
+ 9053 9387
+ 51 9392
+ 9057 9389
+ 51 9394
= 9395 216
= 9394 1
+ 8848 9387
+ 1 9398
+ 339 9389
+ 5 9400
= 9401 8
spec 9086 8858 9087
refl 9399
law 9404
subst 9402 9398 9062 9403 9405
spec 9093 9387 9094
subst 9397 9399 9329 9406 9407
refl 9393
law 9409
subst 9396 9392 9329 9408 9410
spec 9372 9387 9373
subst 9391 9393 9330 9411 9412
* 1 9323
+ 9376 9414
* 5 9326
+ 9379 9416
= 9417 1
+ 9323 9414
+ 9326 9416
= 9420 9370
= 9416 1
+ 52 9135
+ 5451 9137
= 9424 1
+ 1 9135
+ 5 9137
= 9427 8
refl 9426
law 9429
subst 9428 9135 8858 9144 9430
+ 1 9137
= 9424 9432
refl 9423
law 9434
subst 9433 52 1 5513 9435
subst 9425 9426 9387 9431 9436
spec 5520 9053 5521
subst 9422 9423 9387 9437 9438
refl 9419
law 9440
subst 9421 9414 9387 9439 9441
+ 1 9416
= 9417 9443
= 9379 1
+ 7608 9176
+ 7608 9178
= 9447 1
+ 51 9176
+ 51 9178
= 9450 216
refl 9449
law 9452
subst 9451 9176 9053 9205 9453
= 9447 9209
refl 9446
law 9456
subst 9455 7608 51 7623 9457
subst 9448 9449 9323 9454 9458
spec 7630 9053 7631
subst 9445 9446 9323 9459 9460
refl 9415
law 9462
subst 9444 9376 9323 9461 9463
subst 9418 9419 9388 9442 9464
spec 5621 9323 9232
subst 9386 9415 9388 9465 9466
subst 9386 9388 9330 9413 9467
refl 9383
law 9469
subst 9385 9377 9330 9468 9470
+ 1 9380
= 9381 9472
refl 9378
law 9474
subst 9473 9376 9323 9461 9475
subst 9382 9383 9331 9471 9476
* 9325 1
+ 55 5619
= 9478 9479
spec 5622 216 5623
spec 9480 9323 9481
subst 9328 9378 9331 9477 9482
subst 9328 9331 8865 9375 9483
* 193 1
s 9485
* 9322 9486
* 9325 8855
= 9488 9478
= 8855 1
+ 9053 51
+ 9057 51
= 9492 1
+ 51 8848
+ 1 9494
spec 6944 8848 6946
+ 8848 51
+ 1 9497
+ 339 51
+ 5 9499
= 9500 8
= 8920 9257
spec 15 8848 981
spec 9502 51 9503
refl 9498
law 9505
subst 9501 9497 9494 9504 9506
spec 9093 51 9094
subst 9493 9498 9495 9507 9508
subst 9493 9495 9323 9496 9509
s 9053
= 1 9492
+ 9053 0
s 9513
+ 9057 0
s 9515
= 9516 193
add0 9053
law 9518
refl 9514
law 9520
subst 9517 9513 9053 9519 9521
addS 9053 0
law 9523
subst 9493 9514 9511 9522 9524
refl 9491
law 9526
subst 9512 9491 9511 9525 9527
= 8855 193
= 8854 1
* 216 1
* 5618 5
= 9532 1
+ 55 8848
+ 719 339
= 9535 9257
refl 9534
law 9537
subst 9536 55 1 6015 9538
spec 5621 1 9232
subst 9533 9534 9053 9539 9540
= 8854 64
refl 9485
law 9543
subst 9542 193 216 8099 9544
subst 9530 9531 9053 9541 9545
refl 9486
law 9547
subst 9529 9485 9053 9546 9548
subst 9490 9511 9491 9528 9549
subst 9490 9491 9323 9510 9550
refl 9487
law 9552
subst 9489 9486 9323 9551 9553
* 1 8855
= 8856 9555
s 193
= 8853 1
+ 216 51
+ 5618 51
= 9560 1
+ 51 8080
+ 51 8048
= 9563 216
refl 9562
law 9565
subst 9564 8080 216 8082 9566
spec 7485 51 8076
subst 9561 9562 9322 9567 9568
s 216
= 1 9560
+ 216 0
s 9572
+ 5618 0
s 9574
= 9575 193
add0 216
law 9577
refl 9573
law 9579
subst 9576 9572 216 9578 9580
addS 216 0
law 9582
subst 9561 9573 9570 9581 9583
refl 9559
law 9585
subst 9571 9559 9570 9584 9586
= 8853 193
refl 9557
law 9589
subst 9588 193 216 8099 9590
subst 9558 9570 9559 9587 9591
subst 9558 9559 9322 9569 9592
* 9557 9486
refl 9594
law 9595
subst 9556 9557 9322 9593 9596
subst 8857 9487 9324 9554 9597
subst 8857 9324 8865 9484 9598
subst 8857 8865 8868 9321 9599
subst 8851 193 5 8852 9600
mp 8844 8845 9601
intro 9602
mp 8841 981 9603
intro 9604
gen 9605
mp 196 8834 9606
intro 9607
dne 9608
intro 9609
gen 9610
mp 347 8832 9611
intro 9612
spec 198 1 981
= 0 1
imp 9615 89
imp 229 9616
spec 189 0 981
spec 9617 1 9618
mp 229 9619 981
subst 4213 1 0 981 4331
mp 9615 9620 9621
intro 9622
mp 192 9614 9623
intro 9624
gen 9625
mp 338 9613 9626
intro 9627
imp 316 89
all 9629
= 4017 17
imp 9631 89
all 9632
imp 9633 89
imp 9634 89
imp 616 9635
imp 9636 89
imp 9637 89
all 9638
imp 9639 89
* 193 5
spec 300 9641 981
spec 9640 17 9642
imp 624 89
all 9644
imp 9645 89
spec 9644 1 981
imp 4024 624
* 381 1
+ 9649 5
= 9650 512
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
imp 952 9655
imp 9656 89
imp 9657 961
all 9658
= 309 519
imp 9660 89
all 9661
imp 9662 89
imp 9663 89
imp 307 9664
imp 9665 89
= 519 318
imp 9667 89
all 9668
imp 9669 89
imp 9670 89
imp 307 9671
imp 9672 89
imp 9666 9673
all 9674
all 9675
spec 329 112 981
spec 9676 17 9677
spec 9659 5 9678
spec 9648 1 9679
mp 316 9680 981
mp 325 9647 9681
intro 9682
mp 9646 981 9683
intro 9684
gen 9685
mp 9630 9643 9686
intro 9687
dne 9688
gen 9689
gen 9690
gen 9691
mp 336 9628 9692
intro 9693
mp 315 981 4147
intro 9695
dne 9696
mp 307 981 9697
mp 313 981 981
intro 9699
intro 9700
mp 315 981 9701
intro 9702
dne 9703
spec 464 1 981
= 1 4160
subst 9706 309 127 981 4168
subst 2694 309 318 4169 9707
mp 319 9705 9708
intro 9709
mp 466 981 9710
intro 9711
gen 9712
mp 312 9704 9713
intro 9714
dne 9715
mp 322 9698 9716
intro 9717
intro 9718
gen 9719
gen 9720
gen 9721
gen 9722
mp 330 9694 9723
intro 9724
= 289 168
imp 9726 89
all 9727
imp 9728 89
imp 9729 89
imp 287 9730
imp 9731 89
imp 9732 89
all 9733
imp 9734 89
imp 299 9735
all 9736
= 7 168
imp 9738 89
all 9739
imp 9740 89
+ 8835 5
= 9742 0
imp 9743 89
all 9744
imp 9745 89
imp 9746 89
imp 9741 9747
imp 9748 89
imp 9749 89
all 9750
imp 9751 89
ind 299
+ 58 0
= 9754 0
imp 9755 89
all 9756
imp 9757 89
imp 9758 89
imp 220 9759
imp 9760 89
spec 9750 0 981
mp 220 981 8013
* 193 0
+ 9764 0
= 9765 0
spec 9756 0 981
* 6 0
+ 9768 0
= 9769 1
mul0 193
law 9771
add0 9764
law 9773
subst 9770 9764 0 9772 9774
mp 9766 9767 9775
intro 9776
mp 9758 9763 9777
intro 9778
mp 9761 9762 9779
intro 9780
mp 9752 9753 9781
+ 571 5
= 9783 283
imp 9784 89
all 9785
imp 9786 89
imp 9787 89
imp 7101 9788
imp 9789 89
imp 9790 89
all 9791
imp 9792 89
mp 293 981 981
intro 9794
intro 9795
mp 295 981 9796
intro 9797
dne 9798
+ 4209 5
= 9800 561
imp 9801 89
all 9802
imp 9803 89
imp 9804 89
imp 753 9805
imp 9806 89
imp 9807 89
all 9808
imp 9809 89
= 6 283
imp 9811 89
s 168
+ 9813 1
= 9814 561
imp 9815 89
all 9816
imp 9817 89
+ 571 168
= 9819 283
imp 9820 89
all 9821
imp 9822 89
imp 9823 89
imp 9818 9824
imp 9825 89
spec 9808 6 981
imp 8047 89
+ 771 1
= 9829 5
imp 9830 89
all 9831
imp 9832 89
imp 9828 9833
imp 1486 9834
spec 210 6 981
spec 9835 283 9836
mp 1388 9837 981
mp 9812 9838 981
mp 9818 981 9839
+ 288 6
= 9841 168
spec 9821 1 981
+ 568 168
= 9844 1
s 289
s 4191
= 9847 193
refl 9846
law 9849
subst 9848 289 17 981 9850
addS 288 5
law 9852
subst 9845 9846 168 9851 9853
mp 9842 9843 9854
intro 9855
mp 9823 9840 9856
intro 9857
mp 9826 9827 9858
intro 9859
mp 9810 981 9860
intro 9861
+ 571 0
= 9863 283
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
imp 4966 9868
imp 9869 89
spec 9808 0 981
spec 220 112 981
mp 4966 981 9872
* 283 193
+ 9874 0
= 9875 168
spec 9865 193 981
+ 4632 0
= 9878 1
+ 288 283
= 4476 1
+ 64 1
+ 64 168
= 9882 9883
= 1 561
= 1 168
refl 6
law 9887
subst 9886 6 283 981 9888
refl 283
law 9890
subst 9885 283 6 9889 9891
+ 58 6
refl 9893
law 9894
subst 9884 6 283 9892 9895
subst 9881 9841 168 9854 9896
mulS 283 1
law 9898
add0 9874
law 9900
subst 9879 9874 9880 9899 9901
subst 9879 9880 168 9897 9902
mp 9876 9877 9903
intro 9904
mp 9867 9873 9905
intro 9906
mp 9870 9871 9907
intro 9908
mp 9810 981 9909
intro 9910
mp 9812 9862 9911
intro 9912
dne 9913
mp 9810 981 9914
intro 9915
gen 9916
mp 292 9799 9917
intro 9918
dne 9919
intro 9920
mp 295 981 4366
intro 9922
dne 9923
mp 287 9921 9924
mp 9793 981 9925
intro 9926
gen 9927
mp 298 981 9928
intro 9929
dne 9930
intro 9931
gen 9932
mp 9737 9782 9933
gen 9934
mp 301 9725 9935
intro 9936
= 8 283
imp 9938 89
all 9939
imp 9940 89
imp 9941 268
imp 229 9942
all 9943
imp 9944 272
imp 9945 89
imp 9946 89
imp 229 9947
imp 9948 89
imp 9949 89
all 9950
imp 9951 89
imp 280 9952
all 9953
= 8 0
imp 9955 89
all 9956
imp 9957 89
imp 9958 268
imp 229 9959
all 9960
imp 9961 200
imp 9962 89
imp 9963 89
imp 229 9964
imp 9965 89
imp 9966 89
all 9967
imp 9968 89
ind 280
= 59 168
imp 9971 89
all 9972
imp 9973 89
imp 9958 9974
imp 229 9975
all 9976
imp 102 89
imp 9977 9978
imp 9979 89
imp 9980 89
imp 220 9981
imp 9982 89
spec 9967 193 981
= 216 0
imp 9985 89
all 9986
imp 9987 89
spec 181 0 981
imp 108 229
imp 225 9990
all 9991
spec 125 51 981
spec 9992 1 9993
spec 9991 0 9994
mp 229 9995 981
mp 9958 9996 981
mp 9988 9989 9997
intro 9998
dne 9999
intro 10000
intro 10001
gen 10002
mp 9977 981 10003
mp 102 10004 3999
intro 10005
mp 9980 9763 10006
intro 10007
mp 9983 9984 10008
intro 10009
mp 9969 9970 10010
= 8 561
imp 10012 89
all 10013
imp 10014 89
imp 10015 268
imp 229 10016
all 10017
imp 635 89
imp 10018 10019
imp 10020 89
imp 10021 89
imp 229 10022
imp 10023 89
imp 10024 89
all 10025
imp 10026 89
* 5 168
= 216 10028
imp 10029 89
all 10030
imp 10031 89
* 17 283
= 59 10033
imp 10034 89
all 10035
imp 10036 89
imp 9941 10037
imp 229 10038
all 10039
= 113 10028
imp 10041 89
all 10042
imp 10043 89
imp 10044 89
imp 10040 10045
imp 10046 89
imp 10047 89
imp 10032 10048
imp 10049 89
spec 10025 9299 981
= 216 168
imp 10052 89
all 10053
imp 10054 89
spec 236 1 981
spec 235 6 10056
mp 229 10057 981
spec 220 5 981
mp 10055 10058 10059
mp 10032 981 10060
imp 9886 89
= 70 112
imp 10063 89
all 10064
imp 10065 89
= 70 148
imp 10067 89
all 10068
imp 10069 89
imp 10066 10070
spec 249 1 981
spec 248 5 10072
spec 10071 168 10073
imp 363 416
imp 229 10075
spec 10076 1 981
mp 229 10077 981
spec 251 17 7315
spec 209 168 4739
mp 9941 10080 981
mp 10062 10081 981
mp 287 10079 10082
mp 264 10078 10083
mp 268 10074 10084
mp 10037 981 10085
intro 10086
= 64 10028
spec 10035 5 981
= 2160 10033
subst 4213 1 168 981 4331
* 1 283
= 288 10092
spec 66 168 981
spec 10093 5 10094
subst 10090 168 1 10091 10095
mp 10088 10089 10096
intro 10097
mp 10037 981 10098
intro 10099
mp 10062 10087 10100
intro 10101
dne 10102
intro 10103
intro 10104
gen 10105
mp 10040 981 10106
= 8 10028
imp 10108 89
all 10109
imp 10110 89
spec 3186 1 3187
spec 4906 9299 10112
mp 121 10113 981
spec 259 1 981
spec 258 6 10115
mp 10055 10116 10059
mp 10111 10114 10117
mp 10044 10107 10118
intro 10119
mp 10047 10061 10120
intro 10121
mp 10050 10051 10122
intro 10123
intro 10124
mp 121 981 981
intro 10126
intro 10127
mp 273 981 10128
intro 10129
dne 10130
mp 121 10125 10131
intro 10132
mp 271 981 981
intro 10134
intro 10135
mp 273 981 10136
intro 10137
dne 10138
mp 271 10133 10139
intro 10140
mp 274 981 981
intro 10142
intro 10143
mp 276 981 10144
intro 10145
dne 10146
mp 274 10141 10147
intro 10148
mp 276 981 3334
intro 10150
dne 10151
mp 229 10149 10152
intro 10153
mp 277 10154 981
mp 10027 981 10155
intro 10156
gen 10157
mp 279 981 10158
intro 10159
dne 10160
intro 10161
gen 10162
mp 9954 10011 10163
gen 10164
mp 282 9937 10165
intro 10166
+ 5454 1
= 10168 69
imp 10169 89
all 10170
imp 10171 89
= 25 5454
imp 10173 89
all 10174
imp 10175 89
= 113 6299
imp 10177 89
all 10178
imp 10179 89
+ 6299 1
= 10181 5
imp 10182 89
all 10183
imp 10184 89
imp 10185 121
imp 10180 10186
spec 4907 5451 4908
spec 10187 59 10188
= 5 5451
spec 4746 5451 4747
= 1 5454
refl 5451
law 10193
subst 10192 5451 5 5477 10194
mp 10190 10191 10195
mp 10176 10189 10196
= 10181 148
imp 10198 89
all 10199
imp 10200 89
imp 229 10201
imp 7127 10202
= 147 2246
imp 10204 89
all 10205
imp 10206 89
imp 108 10207
imp 4958 10208
all 10209
= 1991 112
imp 10211 89
all 10212
imp 10213 89
+ 2248 1
= 10215 148
imp 10216 89
all 10217
imp 10218 89
imp 108 10219
imp 10214 10220
all 10221
all 10222
spec 157 5 981
spec 10223 5 10224
spec 10210 51 10225
spec 10203 1 10226
mp 3365 10227 3367
mp 229 10228 981
mp 10172 10197 10229
intro 10230
gen 10231
gen 10232
mp 260 10167 10233
intro 10234
+ 8050 1
= 10236 8048
imp 10237 89
all 10238
imp 10239 89
= 6177 18
imp 10241 89
all 10242
imp 10243 89
imp 10244 4904
all 10245
spec 166 5 981
spec 10246 1 10247
spec 164 51 10248
= 169 8048
imp 10250 89
all 10251
imp 10252 89
= 10236 168
imp 10254 89
all 10255
imp 10256 89
+ 6459 1
= 10258 283
imp 10259 89
all 10260
imp 10261 89
= 10258 5
imp 10263 89
all 10264
imp 10265 89
imp 1486 10266
imp 10262 10267
+ 5631 1
= 10269 17
imp 10270 89
all 10271
imp 10272 89
= 10269 5
imp 10274 89
all 10275
imp 10276 89
imp 108 10277
imp 10273 10278
all 10279
spec 125 8048 981
spec 10280 6 10281
spec 10268 8080 10282
= 8048 6
imp 8052 10266
spec 110 8048 981
spec 10285 6 10286
subst 9886 6 5618 8069 9888
subst 8052 5618 6 10288 8049
mp 10284 10287 10289
mp 10257 10283 10290
= 7 8048
imp 10292 89
all 10293
imp 10294 89
= 665 168
imp 10296 89
all 10297
imp 10298 89
imp 186 1486
imp 10299 10300
spec 1499 193 1500
spec 10301 8080 10302
mp 173 10303 981
= 193 8080
imp 8079 186
spec 110 193 981
spec 10306 8080 10307
subst 8083 8080 216 8082 8097
subst 8079 216 8080 10309 8099
mp 10305 10308 10310
mp 10295 10304 10311
mp 10253 10291 10312
mp 10240 10249 10313
intro 10314
gen 10315
gen 10316
mp 253 10235 10317
intro 10318
= 1780 348
imp 10320 89
all 10321
imp 10322 89
* 112 64
= 10324 69
spec 10321 64 981
* 127 6109
= 10327 1
* 238 5
* 2246 17
= 10330 2160
refl 10329
law 10332
subst 10331 238 17 981 10333
= 1 10330
spec 6816 1 6817
spec 6342 5 10336
subst 10335 10329 10324 10337 10333
subst 10328 10329 69 10334 10338
mp 10325 10326 10339
intro 10340
mp 10323 981 10341
intro 10342
gen 10343
mp 241 981 10344
intro 10345
dne 10346
intro 10347
gen 10348
gen 10349
gen 10350
mp 250 10319 10351
intro 10352
+ 7608 1
= 10354 69
imp 10355 89
all 10356
imp 10357 89
= 216 7608
imp 10359 89
all 10360
imp 10361 89
= 10354 5
imp 10363 89
all 10364
imp 10365 89
imp 10366 229
imp 10362 10367
spec 9992 7608 9993
spec 10368 59 10369
= 51 7608
= 51 1
imp 10372 229
spec 110 51 981
spec 10373 7608 10374
= 1 7608
refl 7608
law 10377
subst 10376 7608 51 7623 10378
mp 10371 10375 10379
mp 10362 10370 10380
= 10354 148
imp 10382 89
all 10383
imp 10384 89
imp 229 10385
imp 493 10386
= 4978 2246
imp 10388 89
all 10389
imp 10390 89
imp 108 10391
imp 359 10392
all 10393
spec 4993 5 4994
spec 10394 51 10395
spec 10387 1 10396
mp 225 10397 981
mp 229 10398 981
mp 10358 10381 10399
intro 10400
intro 10401
gen 10402
gen 10403
mp 237 10353 10404
intro 10405
imp 97 220
spec 175 0 981
spec 10407 1 10408
mp 97 10409 7083
gen 10410
mp 221 10406 10411
intro 10412
spec 1499 1 1500
spec 2635 5 10414
spec 3752 1 3753
mp 108 10416 981
mp 187 10417 981
mp 186 10415 10418
mp 204 10419 981
mp 1473 1474 10420
intro 10421
dne 10422
intro 10423
intro 10424
gen 10425
gen 10426
mp 215 10413 10427
intro 10428
mp 192 9614 981
= 562 112
imp 10431 89
all 10432
imp 10433 89
spec 10432 1 981
+ 561 5
= 10436 1
= 1 133
refl 135
law 10439
subst 10438 135 17 981 10440
subst 2036 17 135 10441 2153
= 10436 128
+ 51 3193
+ 112 193
+ 127 6
= 1 10446
= 10446 1
+ 112 216
+ 127 5618
= 10450 1
+ 51 113
+ 51 3001
= 10453 216
spec 5856 1 5857
refl 10452
law 10456
subst 10454 113 3193 10455 10457
+ 127 216
+ 51 128
= 10459 10460
spec 5868 51 5869
spec 10461 1 10462
subst 10451 10452 10444 10458 10463
= 10446 128
refl 10445
law 10466
subst 10465 193 216 8099 10467
subst 10448 10449 10444 10464 10468
subst 10447 10445 10444 10469 10467
+ 6254 1
+ 5600 5
= 10472 1
+ 5600 1
= 10474 10460
spec 7486 112 7487
spec 10475 1 10476
subst 10473 10452 10444 10458 10477
= 10436 13
refl 665
law 10480
subst 10479 283 6254 6477 10481
subst 10437 10471 10444 10478 10482
subst 10437 10444 10445 10470 10483
subst 10443 193 5 8852 10484
subst 10437 135 17 10442 10485
mp 2630 10435 10486
intro 10487
mp 10434 981 10488
intro 10489
gen 10490
mp 196 10430 10491
intro 10492
dne 10493
mp 2633 981 10494
intro 10495
= 112 113
= 1 6463
refl 8055
law 10499
subst 10498 8055 17 8469 10500
subst 10497 0 1 9621 10501
subst 2061 25 5 981 10502
mp 37 981 10503
intro 10504
dne 10505
mp 2633 981 10506
intro 10507
mp 192 10496 10508
intro 10509
dne 10510
mp 2633 981 10511
intro 10512
gen 10513
mp 107 981 10514
intro 10515
dne 10516
intro 10517
intro 10518
gen 10519
gen 10520
mp 211 10429 10521
intro 10522
imp 186 89
= 8 168
imp 10525 89
all 10526
imp 10527 89
imp 10524 10528
all 10529
imp 206 10530
all 10531
imp 97 89
imp 10533 9958
all 10534
ind 206
mp 97 981 7083
intro 10537
dne 10538
intro 10539
gen 10540
mp 10535 10536 10541
= 25 283
imp 10543 89
all 10544
imp 10545 89
spec 175 1 981
spec 174 17 10547
imp 10019 363
spec 10549 1 981
= 562 6
imp 10551 89
all 10552
imp 10553 89
imp 635 10554
spec 175 17 981
spec 10555 1 10556
mp 121 10557 981
subst 1496 193 5 8852 10558
mp 2633 981 10559
intro 10560
mp 272 10550 10561
mp 264 10548 10562
subst 10015 193 5 8852 10563
mp 10546 981 10564
intro 10565
gen 10566
mp 196 10430 10567
intro 10568
dne 10569
mp 10528 981 10570
intro 10571
spec 97 6 981
subst 9941 0 1 9621 10573
mp 10528 981 10574
intro 10575
mp 192 10572 10576
intro 10577
dne 10578
intro 10579
gen 10580
intro 10581
gen 10582
mp 10532 10542 10583
mp 207 10523 10584
intro 10585
= 193 0
imp 10587 89
= 6 193
imp 10589 89
all 10590
imp 10591 89
imp 10588 10592
imp 198 10593
all 10594
= 0 0
imp 10596 89
= 0 193
imp 10598 89
all 10599
imp 10600 89
imp 10597 10601
ind 198
refl 0
law 10604
mp 10596 981 10605
intro 10606
dne 10607
intro 10608
mp 10602 10603 10609
= 193 193
spec 10590 1 981
refl 193
law 10613
mp 10611 10612 10614
intro 10615
intro 10616
intro 10617
gen 10618
mp 10595 10610 10619
mp 199 10586 10620
intro 10621
mp 186 10415 981
spec 110 1 981
spec 109 5 10624
subst 3780 5 1 981 3782
mp 4213 10625 10626
mp 204 10623 10627
mp 1473 1474 10628
intro 10629
intro 10630
gen 10631
gen 10632
mp 190 10622 10633
intro 10634
nz 1
law 10636
+ 5 193
= 10638 8053
+ 1 6
= 10640 8085
= 6 0
imp 10641 10642
+ 1 168
= 10644 13
= 168 5
imp 10645 10646
all 10647
spec 46 193 981
spec 10648 0 10649
spec 10643 5 10650
+ 17 6
= 10652 1
= 1 8055
refl 8053
law 10655
subst 10654 8053 5 8059 10656
subst 8031 5 8053 10657 981
+ 17 5618
= 10659 1
+ 17 216
= 10661 8041
spec 5709 51 5710
spec 10662 1 10663
subst 10660 6943 8028 8039 10664
= 10652 25
refl 10638
law 10667
subst 10666 193 216 8099 10668
subst 10653 6942 8028 10665 10669
subst 10653 8028 7 8074 10670
subst 10653 7 8053 10658 10671
mp 10639 10651 10672
mp 10587 10637 10673
mp 89 981 10674
intro 10675
gen 10676
mp 179 981 10677
intro 10678
dne 10679
intro 10680
gen 10681
mp 182 10635 10682
intro 10683
spec 10297 1 981
+ 283 5
= 10686 193
= 1 135
refl 25
law 10689
subst 10688 25 5 981 10690
subst 3780 5 25 10691 3782
= 10686 1
+ 51 42
s 25
s 135
= 1 10696
= 10696 1
+ 42 51
+ 5 112
+ 10700 51
= 10701 1
+ 1 8032
spec 6944 17 6946
+ 1 8050
+ 5 6459
= 10706 8
refl 10705
law 10708
subst 10707 8050 8032 8464 10709
+ 10700 1
= 10711 5707
spec 22 17 5400
spec 10712 51 10713
subst 10702 10705 10703 10710 10714
subst 10702 10703 10694 10704 10715
s 42
= 1 10701
+ 42 0
s 10719
+ 10700 0
s 10721
= 10722 193
add0 42
law 10724
refl 10720
law 10726
subst 10723 10719 42 10725 10727
addS 42 0
law 10729
subst 10702 10720 10717 10728 10730
refl 10699
law 10732
subst 10718 10699 10717 10731 10733
= 10696 193
spec 3194 1 3195
refl 10695
law 10737
subst 10735 25 42 10736 10738
subst 10698 10717 10699 10734 10739
subst 10698 10699 10694 10716 10740
subst 10697 10695 10694 10741 10738
+ 6254 5
= 10743 1
+ 51 135
= 10745 216
refl 8041
law 10747
subst 10746 25 42 10736 10748
= 10471 10452
spec 7486 17 7487
spec 10750 1 10751
subst 10744 8041 10694 10749 10752
= 10686 13
refl 169
law 10755
subst 10754 168 8032 8479 10756
subst 10693 8040 10694 10753 10757
subst 10693 10694 10695 10742 10758
subst 10687 25 5 10692 10759
mp 170 10685 10760
intro 10761
mp 10299 981 10762
intro 10763
gen 10764
mp 107 981 10765
intro 10766
dne 10767
intro 10768
gen 10769
gen 10770
mp 176 10684 10771
intro 10772
spec 130 1 981
+ 113 5
= 10775 18
= 6177 113
= 3001 112
imp 10777 10778
= 2858 8
= 2857 5
imp 10780 10781
all 10782
spec 40 113 981
spec 10783 17 10784
spec 10779 5 10785
+ 3001 17
= 10787 1
+ 1 10700
+ 133 5
= 1 10790
= 10790 1
+ 17 127
+ 10793 5
= 10794 1
+ 5 3193
spec 32 112 5725
+ 17 3001
= 10798 25
refl 5707
law 10800
subst 10799 113 3193 10455 10801
+ 10793 1
+ 17 128
= 10803 10804
spec 5357 112 5358
spec 10805 1 10806
subst 10795 5707 10796 10802 10807
subst 10795 10796 10789 10797 10808
= 10790 13
spec 5856 5 5857
refl 159
law 10812
subst 10810 135 10700 10811 10813
subst 10792 10711 10789 10809 10814
subst 10791 159 10789 10815 10813
+ 3193 5
+ 5 127
+ 10818 17
= 10819 1
+ 1 135
+ 5 133
= 10822 8
refl 10821
law 10824
subst 10823 135 10700 10811 10825
+ 10818 1
= 10827 5877
spec 22 112 5400
spec 10828 5 10829
subst 10820 10821 10789 10826 10830
= 10787 42
refl 10775
law 10833
subst 10832 113 3193 10455 10834
subst 10788 10817 10789 10831 10835
subst 10788 10789 159 10816 10836
subst 10788 159 18 981 10837
mp 10776 10786 10838
mp 114 10774 10839
intro 10840
mp 132 981 10841
intro 10842
gen 10843
mp 162 981 10844
intro 10845
dne 10846
intro 10847
gen 10848
gen 10849
gen 10850
mp 167 10773 10851
intro 10852
* 364 112
+ 10854 1
= 10855 146
imp 10856 89
all 10857
imp 10858 89
* 512 127
+ 10860 1
= 10861 10854
imp 10862 89
all 10863
imp 10864 89
+ 6085 1780
+ 10854 10866
= 10867 146
spec 10863 10866 981
+ 6110 64
+ 10860 10870
= 10871 6600
= 1 5240
refl 475
law 10874
subst 10873 475 127 981 10875
subst 1785 127 475 10876 1787
* 5240 5
+ 6110 10878
+ 10860 10879
* 5240 1
= 10880 10881
= 1 3001
refl 113
law 10884
subst 10883 113 17 981 10885
subst 2036 17 113 10886 2153
= 10880 1
+ 6085 6225
+ 5281 10889
+ 64 10890
* 475 113
* 5240 3001
= 1 10893
= 10893 1
+ 5 364
* 10896 3193
+ 17 512
* 10898 10818
= 10899 1
+ 64 6085
+ 5281 6225
+ 10901 10902
+ 6109 6110
* 127 512
+ 5300 10905
+ 10904 10906
= 10907 1
+ 6085 10902
+ 64 10909
+ 6110 10906
+ 6109 10911
= 10912 6128
+ 6110 5327
+ 5300 7471
= 10914 10915
spec 8523 5281 8524
spec 10916 6225 10917
refl 10910
law 10919
subst 10913 10909 10890 10918 10920
+ 10904 1
+ 6109 7471
= 10922 10923
spec 6245 6085 6246
spec 10924 10902 10925
subst 10908 10910 10891 10921 10926
* 5 3193
* 364 3193
+ 10928 10929
* 17 10818
* 512 10818
+ 10931 10932
= 10933 1
+ 10901 10929
+ 10904 10932
= 10936 10922
= 10932 1
+ 1801 10854
+ 2260 10860
= 10940 1
+ 5281 10854
+ 5300 10860
= 10943 5327
spec 5942 112 5943
refl 10942
law 10946
subst 10944 10854 6225 10945 10947
+ 1 10860
= 10940 10949
refl 10939
law 10951
subst 10950 1801 5281 5944 10952
subst 10941 10942 10902 10948 10953
* 512 8
+ 2260 5941
= 10955 10956
* 519 8
* 519 5
+ 10959 8667
= 10958 10960
all 10961
spec 74 364 981
spec 10962 1 10963
spec 10957 112 10964
subst 10938 10939 10902 10954 10965
refl 10935
law 10967
subst 10937 10929 10902 10966 10968
+ 1 10932
= 10933 10970
= 10931 1
+ 59 6085
+ 69 6110
= 10974 8343
refl 10973
law 10976
subst 10975 59 64 2163 10977
spec 5468 1 5469
spec 72 112 10979
subst 10972 10973 10901 10978 10980
refl 10930
law 10982
subst 10971 10928 10901 10981 10983
subst 10934 10935 10903 10969 10984
* 10898 1
+ 70 5941
= 10986 10987
* 135 1
+ 238 59
= 10989 10990
all 10991
spec 80 5 981
spec 10992 364 10993
spec 10988 3193 10994
subst 10900 10930 10903 10985 10995
subst 10900 10903 10891 10927 10996
* 10896 113
* 10898 3001
= 10999 10986
refl 10998
law 11001
subst 11000 113 3193 10455 11002
* 1 3001
= 10893 11004
spec 5562 5 5563
refl 10892
law 11007
subst 11005 475 10896 11006 11008
subst 10895 10998 10897 11003 11009
subst 10895 10897 10891 10997 11010
subst 10894 10892 10891 11011 11008
+ 5281 6085
+ 64 11013
+ 6225 11014
+ 5300 6110
+ 6109 11016
+ 10905 11017
= 11018 1
+ 6225 11013
+ 64 11020
+ 10905 11016
+ 6109 11022
= 11023 6128
= 11022 1
+ 6225 6085
+ 5281 11026
+ 10905 6110
+ 5300 11028
= 11029 5327
+ 10905 1
+ 1 10905
= 11031 11032
spec 15 6225 981
spec 11033 6085 11034
refl 11027
law 11036
subst 11030 11026 10889 11035 11037
+ 10905 5327
+ 5300 11031
= 11039 11040
* 364 519
+ 11042 8
+ 11042 1
+ 5 11044
= 11043 11045
all 11046
spec 34 6225 981
spec 11047 5281 11048
spec 11041 6085 11049
subst 11025 11027 10890 11038 11050
refl 11021
law 11052
subst 11024 11020 10890 11051 11053
+ 10905 6128
+ 6109 11031
= 11055 11056
spec 11047 64 11048
spec 11057 11013 11058
subst 11019 11021 10891 11054 11059
* 475 1
+ 6085 11061
+ 6225 11062
+ 10905 10879
= 11064 11031
= 10879 1
+ 64 5281
+ 6085 11067
+ 6109 5300
+ 6110 11069
= 11070 1
+ 6085 5281
+ 64 11072
+ 6110 5300
+ 6109 11074
= 11075 6128
spec 8344 5281 8345
refl 11073
law 11078
subst 11076 11072 11013 11077 11079
+ 6110 6128
= 11081 10923
spec 8523 64 8524
spec 11082 5281 11083
subst 11071 11073 11014 11080 11084
= 10879 7471
= 10878 1
* 10896 1
* 10898 5
= 11089 1
+ 59 1801
+ 69 2260
= 11092 1
+ 64 1801
+ 6109 2260
= 11095 6128
refl 11094
law 11097
subst 11096 1801 5281 5944 11098
= 11092 5948
refl 11091
law 11101
subst 11100 59 64 2163 11102
subst 11093 11094 11067 11099 11103
spec 10988 1 10994
subst 11090 11091 11067 11104 11105
= 10878 64
refl 11061
law 11108
subst 11107 475 10896 11006 11109
subst 11087 11088 11067 11106 11110
refl 11062
law 11112
subst 11086 11061 11067 11111 11113
subst 11066 11068 11014 11085 11114
refl 11063
law 11116
subst 11065 11062 11014 11115 11117
+ 1 10879
= 10880 11119
+ 10854 11062
refl 11121
law 11122
subst 11120 10854 6225 10945 11123
subst 10888 11063 11015 11118 11124
subst 10888 11015 10891 11060 11125
subst 10888 10891 10892 11012 11126
subst 10882 113 17 10887 11127
subst 10872 475 127 10877 11128
mp 10868 10869 11129
intro 11130
mp 10865 981 11131
intro 11132
gen 11133
mp 116 981 11134
intro 11135
dne 11136
mp 10859 981 11137
intro 11138
gen 11139
mp 131 981 11140
intro 11141
dne 11142
intro 11143
intro 11144
gen 11145
gen 11146
gen 11147
gen 11148
mp 158 10853 11149
intro 11150
+ 364 112
+ 11152 1
= 11153 133
imp 11154 89
all 11155
imp 11156 89
+ 512 127
+ 11158 1
= 11159 11152
imp 11160 89
all 11161
imp 11162 89
+ 11152 8
= 11164 133
spec 11161 8 981
+ 11158 18
= 11167 3193
+ 5240 1
= 11167 11169
= 11167 1
+ 112 364
+ 5 11172
+ 1 11173
+ 475 113
+ 5240 3001
= 1 11176
= 11176 1
+ 10896 3193
+ 10898 10818
= 11180 1
+ 1 11172
+ 5 11182
spec 32 11172 5725
+ 364 3193
+ 5 11185
+ 512 10818
+ 17 11187
= 11188 25
= 11187 1
+ 1 11152
+ 5 11158
= 11192 8
spec 5562 112 5563
refl 11191
law 11195
subst 11193 11152 11172 11194 11196
+ 512 8
+ 5 2929
= 11198 11199
+ 519 8
+ 5 2618
= 11201 11202
all 11203
spec 34 364 981
spec 11204 1 11205
spec 11200 112 11206
subst 11190 11191 11182 11197 11207
refl 11186
law 11209
subst 11189 11185 11182 11208 11210
+ 10898 1
+ 17 2929
= 11212 11213
spec 5357 364 5358
spec 11214 3193 11215
subst 11181 11186 11183 11211 11216
subst 11181 11183 11174 11184 11217
+ 10896 113
+ 10898 3001
= 11220 11212
refl 11219
law 11222
subst 11221 113 3193 10455 11223
+ 1 3001
= 11176 11225
refl 11175
law 11227
subst 11226 475 10896 11006 11228
subst 11178 11219 11179 11224 11229
subst 11178 11179 11174 11218 11230
subst 11177 11175 11174 11231 11228
+ 11172 13
+ 127 512
+ 11234 5409
= 11235 1
+ 1 10896
+ 112 11237
+ 5 10898
+ 127 11239
= 11240 1
+ 112 10896
+ 1 11242
+ 127 10898
+ 5 11244
= 11245 8
+ 127 25
= 11247 10804
spec 5868 5 5869
spec 11248 364 11249
refl 11243
law 11251
subst 11246 11242 11173 11250 11252
spec 5878 10896 5879
subst 11241 11243 11174 11253 11254
+ 364 13
+ 112 11256
+ 512 5409
+ 127 11258
= 11259 128
= 11258 1
+ 1 475
+ 5 5240
= 11263 8
refl 11262
law 11265
subst 11264 475 10896 11006 11266
spec 11200 5 11206
subst 11261 11262 11237 11267 11268
refl 11257
law 11270
subst 11260 11256 11237 11269 11271
+ 11234 1
+ 127 2929
= 11273 11274
+ 475 1
= 11276 5865
all 11277
spec 23 112 981
spec 11278 364 11279
spec 11275 13 11280
subst 11236 11257 11238 11272 11281
subst 11236 11238 11174 11255 11282
+ 11172 8
+ 11234 18
= 11285 11273
refl 11284
law 11287
subst 11286 8 13 5667 11288
+ 1 18
= 11167 11290
refl 11164
law 11292
subst 11291 11152 11172 11194 11293
subst 11171 11284 11233 11289 11294
subst 11171 11233 11174 11283 11295
subst 11171 11174 11175 11232 11296
subst 11170 113 17 10887 11297
subst 11168 475 127 10877 11298
mp 11165 11166 11299
intro 11300
mp 11163 981 11301
intro 11302
gen 11303
mp 116 981 11304
intro 11305
dne 11306
mp 11157 981 11307
intro 11308
gen 11309
mp 131 981 11310
intro 11311
dne 11312
intro 11313
intro 11314
gen 11315
gen 11316
gen 11317
gen 11318
mp 145 11151 11319
intro 11320
= 5876 17
spec 10212 8 981
+ 364 18
= 11324 1
= 11324 13
= 1 2857
subst 11327 3001 112 981 3008
refl 112
law 11329
subst 7270 112 3001 11328 11330
+ 1 10818
+ 2857 5
= 1 11333
= 11333 1
+ 3190 5
= 11336 1
+ 5 4193
spec 32 127 5725
+ 17 475
= 11340 25
spec 5632 1 5633
refl 5877
law 11343
subst 11341 128 4193 11342 11344
+ 3190 1
+ 17 1991
= 11346 11347
spec 5357 127 5358
spec 11348 1 11349
subst 11337 5877 11338 11345 11350
subst 11337 11338 11332 11339 11351
= 11333 13
spec 5632 5 5633
refl 6177
law 11355
subst 11353 3001 10818 11354 11356
subst 11335 10827 11332 11352 11357
subst 11334 6177 11332 11358 11356
+ 127 13
+ 364 5409
= 11361 1
+ 5 2857
= 11363 8
refl 11225
law 11365
subst 11364 3001 10818 11354 11366
all 11200
spec 34 127 981
spec 11368 1 11369
spec 5867 5 11370
subst 11362 11225 11332 11367 11371
= 11324 1991
refl 5876
law 11374
subst 11373 8 13 5667 11375
subst 11325 11360 11332 11372 11376
subst 11325 11332 6177 11359 11377
subst 11326 3001 112 11331 11378
subst 11325 113 17 10887 11379
mp 11322 11323 11380
intro 11381
mp 10214 981 11382
intro 11383
gen 11384
mp 116 981 11385
intro 11386
dne 11387
mp 4904 981 11388
intro 11389
gen 11390
mp 116 981 11391
intro 11392
dne 11393
intro 11394
intro 11395
gen 11396
gen 11397
gen 11398
mp 126 11321 11399
intro 11400
= 8053 1
spec 106 0 981
= 8055 1
subst 11404 5 1 981 8059
mp 11402 11403 11405
intro 11406
intro 11407
gen 11408
gen 11409
mp 111 11401 11410
intro 11411
= 8080 193
spec 100 51 981
= 1 6
subst 11415 193 216 8099 10614
subst 8084 216 193 11416 8082
mp 11413 11414 11417
intro 11418
gen 11419
mp 103 11412 11420
intro 11421
spec 95 1 981
spec 3 1 981
mp 3 11423 11424
intro 11425
gen 11426
mp 98 11422 11427
intro 11428
= 8085 1
spec 90 0 981
mp 11430 11431 8089
intro 11432
gen 11433
mp 93 11429 11434
intro 11435
* 69 193
* 5 193
* 17 11438
= 11437 11439
imp 84 11440
all 11441
* 59 0
* 1 0
* 5 11444
= 11443 11445
ind 84
* 69 0
= 11448 1
* 5 0
* 17 0
= 11451 70
= 1 11450
mul0 1
law 11454
refl 11444
law 11456
subst 11453 11444 0 11455 11457
refl 11450
law 11459
subst 11452 0 11444 11458 11460
= 1 11451
mul0 5
law 11463
subst 11462 11450 0 11464 11460
subst 9615 11450 11445 11461 11465
mul0 59
law 11467
subst 11449 0 11445 11466 11468
mp 11446 11447 11469
* 348 6
= 11471 1
+ 82 69
* 348 5
+ 11474 348
= 11475 1
+ 83 69
+ 8774 348
= 11478 1
+ 59 5
* 17 11480
+ 69 17
* 112 11482
= 11483 238
* 17 6
= 1 11485
mulS 5 1
law 11487
refl 11438
law 11489
subst 11486 11438 11480 11488 11490
refl 11481
law 11492
subst 11484 11480 11438 11491 11493
= 1 11483
+ 69 1
* 112 11496
+ 8774 238
= 11497 11498
spec 6312 59 6313
spec 11499 5 11500
subst 11495 11481 11477 11501 11493
subst 11479 11481 11439 11494 11502
= 11475 7833
refl 11473
law 11505
subst 11504 82 83 981 11506
subst 11476 11477 11439 11503 11507
mulS 69 1
law 11509
subst 11472 11473 11439 11508 11510
intro 11511
gen 11512
mp 11442 11470 11513
gen 11514
gen 11515
mp 87 11436 11516
intro 11517
+ 112 17
* 11519 5
= 11520 1
* 1 18
* 5 11519
= 11523 1
+ 2160 64
+ 6085 6109
= 11526 1
+ 70 64
+ 148 6109
+ 148 1
= 11529 11530
spec 66 1 981
spec 65 5 11532
refl 11528
law 11534
subst 11531 64 59 11533 11535
+ 1 6109
= 11526 11537
spec 65 17 11532
refl 11525
law 11540
subst 11538 2160 70 11539 11541
subst 11527 11528 77 11536 11542
* 5 113
+ 6085 59
= 11544 11545
spec 73 17 5505
spec 11546 5 11547
subst 11524 11525 77 11543 11548
* 11519 1
* 1 11519
= 11550 11551
spec 66 18 981
spec 11552 1 11553
subst 11521 11522 77 11549 11554
gen 11555
gen 11556
gen 11557
mp 81 11518 11558
intro 11559
* 17 10638
* 17 193
+ 69 11562
= 11561 11563
imp 72 11564
all 11565
* 5 8085
+ 59 11450
= 11567 11568
ind 72
* 17 8053
= 11571 1
= 69 1
+ 59 0
+ 69 0
= 11575 11496
refl 11574
law 11577
subst 11576 0 11450 11465 11578
= 1 11575
add0 59
law 11581
subst 11580 11574 59 11582 11578
subst 11573 11574 11568 11579 11583
= 11571 70
refl 11567
law 11586
subst 11585 8085 1 8089 11587
subst 11572 59 11568 11584 11588
mp 11569 11570 11589
* 112 10652
= 11591 1
* 17 9
s 18
* 112 11594
= 11595 1
+ 68 17
* 112 18
+ 11598 112
= 11599 1
+ 71 17
+ 348 148
+ 11602 112
= 11603 1
+ 70 17
+ 69 11605
+ 148 112
+ 348 11607
+ 348 1
= 11608 11609
* 112 6
= 1 11611
mulS 17 1
law 11613
refl 11562
law 11615
subst 11612 11562 11605 11614 11616
refl 11606
law 11618
subst 11610 11605 11562 11617 11619
+ 11602 1
+ 348 11530
= 11621 11622
+ 6080 5
+ 11624 1
+ 6080 8
= 11625 11626
all 11627
spec 23 69 981
spec 11628 70 11629
spec 11623 17 11630
subst 11604 11606 11563 11620 11631
= 11599 3193
refl 11597
law 11634
subst 11633 68 71 981 11635
subst 11600 11601 11563 11632 11636
mulS 17 8
law 11638
subst 11596 11597 11563 11637 11639
= 11591 238
addS 5 1
law 11642
refl 11561
law 11644
subst 11641 10638 9 11643 11645
subst 11592 11593 11563 11640 11646
intro 11647
gen 11648
mp 11566 11590 11649
gen 11650
gen 11651
mp 75 11560 11652
intro 11653
= 11438 9641
imp 65 11655
all 11656
= 11444 48
ind 65
= 11450 1
* 0 5
= 1 11661
spec 49 1 981
refl 48
law 11664
subst 11662 48 0 11663 11665
subst 11660 0 48 11666 11455
mp 11658 11659 11667
= 11485 1
= 11482 1
+ 64 5
* 6 17
= 1 11672
spec 62 1 981
spec 61 5 11674
refl 9641
law 11676
subst 11673 9641 11671 11675 11677
= 11482 42
refl 11480
law 11680
subst 11679 59 64 981 11681
subst 11670 11671 9641 11678 11682
subst 11669 11480 9641 11683 11488
intro 11684
gen 11685
mp 11657 11668 11686
gen 11687
mp 67 11654 11688
intro 11689
* 6 193
+ 11438 193
= 11691 11692
imp 61 11693
all 11694
+ 11444 0
= 9764 11696
ind 61
= 9768 1
+ 11450 0
= 1 11700
add0 11444
law 11702
refl 11696
law 11704
subst 11701 11696 11444 11703 11705
subst 9615 11444 11696 11706 11458
subst 11699 0 11696 11707 9772
mp 11697 11698 11708
* 168 6
= 11710 1
+ 8308 168
= 11712 1
+ 60 6
+ 69 5
+ 11715 168
= 11716 1
+ 60 5
s 11718
+ 11715 17
s 11720
= 11721 1
+ 11480 1
s 11723
+ 11482 5
s 11725
= 11726 1
+ 11480 193
+ 11482 6
= 11729 10640
refl 11728
law 11731
subst 11730 11480 11438 11491 11732
= 1 11729
addS 11480 1
law 11735
subst 11734 11728 11724 11736 11732
subst 11727 11728 11692 11733 11737
= 11721 193
+ 11715 1
+ 11496 5
= 11740 11741
+ 445 1
+ 11609 5
= 11743 11744
all 11745
spec 29 59 981
spec 11746 1 11747
spec 11742 5 11748
refl 11719
law 11750
subst 11739 11718 11723 11749 11751
subst 11722 11724 11692 11738 11752
addS 60 5
law 11754
subst 11717 11719 11692 11753 11755
= 11712 10644
subst 11757 58 60 981 9895
subst 11713 11714 11692 11756 11758
mulS 6 1
law 11760
subst 11711 9893 11692 11759 11761
intro 11762
gen 11763
mp 11695 11709 11764
gen 11765
mp 63 11690 11766
intro 11767
* 51 193
= 11769 193
imp 56 11770
all 11771
* 51 0
= 11773 0
ind 56
mul0 51
law 11776
mp 11774 11775 11777
* 51 6
= 11779 1
+ 55 51
+ 719 51
= 11782 1
+ 55 0
s 11784
+ 719 0
s 11786
= 11787 1
s 55
= 720 193
refl 11789
law 11791
subst 11790 55 1 981 11792
= 11787 193
add0 55
law 11795
refl 11785
law 11797
subst 11794 11784 55 11796 11798
subst 11788 11789 193 11793 11799
addS 55 0
law 11801
subst 11783 11785 193 11800 11802
mulS 51 1
law 11804
subst 11780 11781 193 11803 11805
intro 11806
gen 11807
mp 11772 11778 11808
mp 57 11768 11809
intro 11810
= 5451 1
+ 11444 1
+ 11450 5
= 11814 1
= 11814 13
refl 11813
law 11817
subst 11816 11444 0 11455 11818
subst 11815 2 1 11424 11819
mulS 1 0
law 11821
subst 11812 11813 1 11820 11822
gen 11823
mp 54 11811 11824
intro 11825
* 0 193
= 11827 0
imp 49 11828
all 11829
* 0 0
= 11831 0
ind 49
mul0 0
law 11834
mp 11832 11833 11835
* 0 6
= 11837 1
+ 48 0
+ 11661 0
= 11840 1
add0 48
law 11842
subst 11841 48 0 981 11843
mulS 0 1
law 11845
subst 11838 11839 0 11844 11846
intro 11847
gen 11848
mp 11830 11836 11849
mp 50 11826 11850
intro 11851
= 113 25
imp 11853 4190
= 128 8
= 127 5
imp 11855 11856
all 11857
spec 40 17 981
spec 11858 5 11859
spec 11854 1 11860
= 135 1
= 10700 1
spec 14 5 8081
subst 11863 13 8 11864 981
subst 11862 42 8 11865 10736
mp 36 11861 11866
intro 11867
gen 11868
gen 11869
gen 11870
mp 47 11852 11871
intro 11872
+ 17 193
= 11874 10638
imp 11875 37
imp 38 11876
all 11877
= 8053 8085
imp 11879 104
ind 38
subst 11404 8085 1 8089 981
subst 3749 8053 1 11882 10657
intro 11883
mp 11880 11881 11884
= 10695 9
inj 25 8
law 11887
+ 112 6
= 11889 1
subst 11890 10638 9 11643 981
= 1 11889
addS 17 1
law 11893
refl 11874
law 11895
subst 11892 11874 10695 11894 11896
subst 10698 11874 9 11891 11897
mp 11886 11888 11898
mp 36 981 11899
intro 11900
intro 11901
gen 11902
mp 11878 11885 11903
gen 11904
gen 11905
mp 41 11873 11906
intro 11907
+ 112 18
= 11909 1
+ 11519 5
= 11911 1
+ 5409 1
+ 17 112
+ 11914 1
= 11915 6155
spec 5357 17 5358
spec 11916 1 11917
= 11911 13
spec 3194 5 3195
refl 19
law 11921
subst 11919 18 5409 11920 11922
subst 11912 11913 31 11918 11923
= 1 11911
+ 11519 1
= 11926 6154
spec 6179 5 6180
spec 11927 1 11928
subst 11925 19 20 11929 11922
subst 11910 19 31 11924 11930
gen 11931
gen 11932
gen 11933
mp 35 11908 11934
intro 11935
+ 17 13
+ 135 17
= 1 11938
spec 6179 1 6180
spec 5356 5 11940
refl 26
law 11942
subst 11939 26 11937 11941 11943
= 11909 113
refl 20
law 11946
subst 11945 8 13 5667 11947
subst 11910 11937 26 11944 11948
subst 11912 20 26 11949 11929
gen 11950
gen 11951
gen 11952
mp 30 11936 11953
intro 11954
+ 18 193
+ 17 10638
= 11956 11957
imp 21 11958
all 11959
+ 8 0
+ 5 8085
= 11961 11962
ind 21
+ 18 0
= 11965 1
= 18 25
= 1 8053
refl 8085
law 11969
subst 11968 8085 1 8089 11970
refl 8
law 11972
subst 11967 1 8085 11971 11973
add0 8
law 11975
subst 11966 8 11962 11974 11976
mp 11963 11964 11977
+ 11519 6
= 11979 1
s 19
s 11911
= 11982 1
s 20
s 11909
= 11985 1
+ 17 9
+ 112 11594
= 11988 113
= 1 10652
subst 11990 10638 9 11643 10668
refl 11987
law 11992
subst 11989 9 10638 11991 11993
= 1 11988
addS 17 8
law 11996
subst 11995 11987 11984 11997 11993
subst 11986 11987 11957 11994 11998
= 11982 193
refl 11981
law 12001
subst 12000 19 20 981 12002
subst 11983 11984 11957 11999 12003
addS 18 1
law 12005
subst 11980 11981 11957 12004 12006
intro 12007
gen 12008
mp 11960 11978 12009
gen 12010
gen 12011
mp 24 11955 12012
intro 12013
= 10638 8023
imp 14 12015
all 12016
= 8085 2
ind 14
+ 0 5
= 1 12020
refl 2
law 12022
subst 12021 2 1 11424 12023
subst 11402 1 2 12024 8089
mp 12018 12019 12025
= 11594 1
s 13
= 1 8026
spec 11 1 981
spec 10 5 12030
subst 12029 8023 12028 12031 8101
= 11594 193
refl 9
law 12034
subst 12033 8 13 981 12035
subst 12027 12028 8023 12032 12036
subst 10653 9 8023 12037 11643
intro 12038
gen 12039
mp 12017 12026 12040
gen 12041
mp 16 12014 12042
intro 12043
+ 6 193
s 10638
= 12045 12046
imp 10 12047
all 12048
+ 193 0
= 12050 8086
ind 10
+ 6 0
= 12053 1
subst 10589 1 8085 11971 10614
add0 193
law 12056
subst 12054 193 8086 12055 12057
mp 12051 12052 12058
+ 168 6
= 12060 1
s 7
s 8029
= 12063 1
s 9
s 11594
= 12066 193
refl 12065
law 12068
subst 12067 9 10638 11991 12069
= 12063 193
refl 12062
law 12072
subst 12071 7 9 981 12073
subst 12064 12065 12046 12070 12074
addS 6 1
law 12076
subst 12061 12062 12046 12075 12077
intro 12078
gen 12079
mp 12049 12059 12080
gen 12081
mp 12 12044 12082
intro 12083
+ 0 193
= 12085 193
imp 3 12086
all 12087
+ 0 0
= 12089 0
ind 3
add0 0
law 12092
mp 12090 12091 12093
+ 0 6
= 12095 1
s 2
s 12020
= 12098 193
refl 12097
law 12100
subst 12099 2 1 981 12101
addS 0 1
law 12103
subst 12096 12097 193 12102 12104
intro 12105
gen 12106
mp 12088 12094 12107
mp 4 12084 12108"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 = 0) → False) → (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n10)))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))))))))))))))) → (((n3 = 0) → False) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (∃ n6 : Nat, ((n5 * n6) = n3))))))))))))) :=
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
