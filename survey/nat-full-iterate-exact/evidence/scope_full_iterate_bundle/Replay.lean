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
  peanis_table% "v n5
s 0
v n0
+ 1 2
z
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
v n3
s 24
+ 25 2
v n7
= 26 27
imp 28 10
all 29
imp 30 10
s 14
+ 32 2
v n4
* 25 34
s 35
= 33 36
imp 37 10
all 38
imp 39 10
* 2 36
+ 41 14
= 0 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 40 47
imp 48 10
s 6
= 2 50
+ 50 2
s 25
* 53 34
s 54
= 52 55
imp 56 10
all 57
imp 58 10
* 2 55
+ 60 6
= 0 61
imp 62 10
all 63
imp 64 10
imp 65 10
imp 59 66
imp 67 10
imp 51 68
imp 49 69
imp 31 70
all 71
all 72
all 73
s 34
* 75 6
s 76
= 26 77
imp 78 10
all 79
imp 80 10
* 2 77
+ 82 24
= 14 83
imp 84 10
all 85
imp 86 10
imp 87 10
imp 81 88
imp 89 10
imp 90 10
imp 74 91
imp 92 10
imp 93 10
imp 23 94
imp 95 10
imp 96 10
all 97
imp 98 10
imp 99 10
all 100
imp 101 10
+ 14 6
= 2 103
imp 102 104
all 105
all 106
all 107
imp 102 10
all 109
imp 110 10
all 111
all 112
+ 5 2
= 114 14
imp 115 10
all 116
imp 117 10
= 114 6
imp 118 119
+ 14 2
= 121 5
imp 122 10
all 123
imp 124 10
= 2 4
imp 125 126
imp 127 10
imp 120 128
imp 129 10
imp 130 68
imp 49 131
imp 31 132
all 133
all 134
all 135
imp 136 91
imp 137 10
imp 138 10
imp 23 139
imp 140 10
imp 141 10
all 142
imp 143 10
imp 144 10
all 145
imp 146 10
= 121 24
imp 148 10
all 149
imp 150 10
+ 6 2
= 152 14
imp 151 153
+ 24 2
= 155 14
imp 156 10
all 157
imp 158 10
imp 159 126
imp 160 10
imp 154 161
imp 162 10
imp 147 163
all 164
all 165
all 166
imp 147 10
all 168
imp 169 10
all 170
all 171
imp 172 10
imp 167 173
imp 174 10
imp 175 10
imp 113 176
imp 177 10
imp 178 10
imp 108 179
imp 180 10"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
+ 51 1
= 341 6
imp 342 89
all 343
imp 344 89
all 345
= 264 17
imp 347 89
all 348
imp 349 89
imp 350 89
imp 263 351
imp 352 89
imp 353 89
all 354
imp 355 89
all 356
all 357
imp 301 292
all 359
all 360
all 361
all 362
imp 292 89
all 364
imp 365 89
all 366
all 367
all 368
= 1 18
+ 17 6
= 193 371
imp 370 372
all 373
all 374
all 375
* 51 5
s 377
= 224 378
imp 379 89
all 380
imp 381 89
* 1 378
+ 383 127
= 17 384
imp 385 89
all 386
imp 387 89
imp 388 89
imp 382 389
imp 390 89
+ 246 1
v n6
= 392 393
imp 394 89
all 395
imp 396 89
= 1 6
s 246
* 399 127
s 400
= 7 401
imp 402 89
all 403
imp 404 89
* 1 401
+ 406 5
= 225 407
imp 408 89
all 409
imp 410 89
imp 411 89
imp 405 412
imp 413 89
imp 398 414
imp 321 415
imp 397 416
all 417
all 418
all 419
= 8 127
imp 421 89
all 422
imp 423 89
+ 225 5
= 1 425
imp 292 426
all 427
imp 424 428
all 429
imp 420 430
imp 391 431
all 432
all 433
all 434
all 435
+ 226 1
= 437 378
imp 438 89
all 439
imp 440 89
+ 383 225
= 17 442
imp 443 89
all 444
imp 445 89
imp 446 89
imp 441 447
imp 448 89
v n7
= 392 450
imp 451 89
all 452
imp 453 89
imp 454 416
all 455
all 456
all 457
s 231
= 392 459
imp 460 89
all 461
imp 462 89
* 1 459
+ 464 112
= 17 465
imp 466 89
all 467
imp 468 89
imp 469 89
imp 463 470
imp 471 89
imp 472 89
imp 458 473
imp 474 89
imp 475 89
imp 449 476
imp 477 89
imp 478 89
all 479
imp 480 89
imp 481 89
all 482
imp 483 89
imp 484 370
all 485
all 486
all 487
= 341 17
imp 489 89
all 490
imp 491 89
= 341 5
imp 493 89
all 494
imp 495 89
= 341 69
imp 497 89
all 498
imp 499 89
imp 496 500
imp 492 501
all 502
all 503
* 112 1
= 505 17
imp 506 89
all 507
imp 508 89
= 505 69
imp 510 89
all 511
imp 512 89
imp 509 513
all 514
all 515
all 516
imp 173 108
all 518
all 519
= 25 69
imp 521 89
all 522
imp 523 89
imp 496 524
all 525
all 526
= 8 112
imp 528 89
all 529
imp 530 89
= 59 17
imp 532 89
all 533
imp 534 89
imp 531 535
imp 496 536
all 537
imp 121 89
imp 538 539
imp 540 89
imp 541 89
imp 496 542
imp 543 89
imp 544 89
all 545
imp 546 89
all 547
all 548
imp 496 197
all 550
* 5 5
* 5 552
s 553
= 58 554
imp 555 89
all 556
imp 557 89
imp 496 558
all 559
* 112 17
* 561 59
* 148 70
= 562 563
all 564
all 565
all 566
all 567
= 341 127
imp 569 89
all 570
imp 571 89
= 59 225
imp 573 89
all 574
imp 575 89
imp 424 576
imp 496 577
all 578
= 25 112
imp 580 89
all 581
imp 582 89
* 168 225
s 584
* 585 5
* 246 225
s 587
* 588 1
s 589
= 586 590
imp 591 89
all 592
imp 593 89
imp 594 89
all 595
imp 596 89
imp 219 597
imp 583 598
imp 579 599
imp 572 600
all 601
all 602
all 603
all 604
s 70
* 5 606
+ 607 1
* 17 608
s 609
s 69
* 611 606
= 610 612
all 613
all 614
all 615
= 59 112
imp 617 89
all 618
imp 619 89
imp 204 620
imp 496 621
all 622
= 7 112
imp 624 89
all 625
imp 626 89
* 6 127
s 628
* 629 1
* 308 17
s 631
= 630 632
imp 633 89
all 634
imp 635 89
imp 627 636
all 637
imp 638 89
all 639
imp 640 89
imp 623 641
imp 492 642
all 643
all 644
s 251
+ 561 5
* 646 647
+ 17 648
* 1 647
+ 650 17
* 651 246
+ 652 5
= 649 653
all 654
all 655
all 656
all 657
* 308 1
= 659 5
imp 660 89
all 661
imp 662 89
= 425 314
imp 664 89
all 665
imp 666 89
imp 667 89
imp 312 668
imp 669 89
imp 663 670
imp 321 671
all 672
all 673
all 674
all 675
all 676
= 341 112
imp 678 89
all 679
imp 680 89
= 59 127
imp 682 89
all 683
imp 684 89
imp 531 685
imp 496 686
all 687
= 5 314
imp 689 89
all 690
imp 691 89
imp 692 89
imp 312 693
imp 694 89
= 169 225
imp 696 89
all 697
imp 698 89
* 168 393
s 700
= 7 701
imp 702 89
all 703
imp 704 89
* 1 701
+ 706 5
= 450 707
imp 708 89
all 709
imp 710 89
imp 711 89
imp 705 712
imp 713 89
= 112 707
imp 715 89
all 716
imp 717 89
imp 718 89
imp 705 719
imp 720 89
imp 714 721
imp 699 722
all 723
all 724
imp 725 89
imp 695 726
imp 727 89
imp 728 89
all 729
imp 730 89
imp 531 731
imp 688 732
imp 681 733
all 734
all 735
all 736
all 737
imp 292 424
all 739
all 740
all 741
all 742
= 128 5
imp 744 89
all 745
imp 746 89
* 168 127
s 748
= 7 749
imp 750 89
all 751
imp 752 89
* 1 749
+ 754 5
= 112 755
imp 756 89
all 757
imp 758 89
imp 759 89
imp 753 760
imp 761 89
imp 714 762
imp 699 763
all 764
all 765
imp 766 89
all 767
imp 768 89
imp 747 769
imp 538 770
imp 496 771
all 772
all 773
all 774
all 775
= 169 393
imp 777 89
all 778
imp 779 89
* 168 450
s 781
= 7 782
imp 783 89
all 784
imp 785 89
v n8
* 1 782
+ 788 5
= 787 789
imp 790 89
all 791
imp 792 89
imp 793 89
imp 786 794
imp 795 89
imp 796 292
imp 780 797
all 798
all 799
imp 800 89
imp 472 801
imp 802 89
imp 803 89
all 804
imp 805 89
imp 806 89
all 807
imp 808 89
all 809
all 810
all 811
all 812
* 168 787
s 814
= 7 815
imp 816 89
all 817
imp 818 89
v n9
* 1 815
+ 821 5
= 820 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 819 827
imp 828 89
imp 829 714
imp 699 830
all 831
all 832
= 169 112
imp 834 89
all 835
imp 836 89
= 225 755
imp 838 89
all 839
imp 840 89
imp 841 89
imp 753 842
imp 843 89
imp 844 714
imp 837 845
imp 833 846
all 847
all 848
all 849
all 850
all 851
all 852
all 853
= 1 135
imp 855 89
all 856
imp 857 89
imp 219 858
all 859
imp 699 427
all 861
all 862
imp 863 89
all 864
imp 865 89
imp 866 89
all 867
imp 868 89
imp 860 869
all 870
all 871
imp 484 89
all 873
imp 874 89
all 875
all 876
imp 583 201
imp 117 191
imp 879 89
imp 878 880
imp 881 89
imp 882 89
all 883
imp 884 89
all 885
all 886
= 2 17
imp 888 89
all 889
imp 890 89
imp 891 94
= 25 0
imp 893 89
all 894
imp 895 89
imp 896 191
imp 897 89
imp 892 898
imp 899 89
= 1 5
imp 900 901
all 902
all 903
= 113 127
imp 905 89
all 906
imp 907 89
= 18 112
imp 908 909
= 5 0
imp 132 911
imp 912 89
imp 910 913
imp 914 89
imp 492 493
= 25 51
imp 917 89
all 918
imp 919 89
imp 920 191
imp 921 89
imp 916 922
imp 923 89
= 392 127
imp 925 89
all 926
imp 927 89
imp 928 834
= 128 246
imp 930 89
all 931
imp 932 89
imp 933 191
imp 934 89
imp 929 935
imp 936 89
imp 924 937
imp 915 938
all 939
all 940
all 941
all 942
imp 924 414
imp 321 944
imp 397 945
all 946
all 947
all 948
= 25 393
imp 950 89
all 951
imp 952 89
= 8 225
imp 953 954
+ 393 1
= 956 17
imp 957 89
all 958
imp 959 89
imp 960 191
imp 961 89
imp 955 962
imp 963 89
imp 292 964
all 965
imp 424 966
all 967
imp 949 968
imp 391 969
all 970
all 971
all 972
all 973
imp 454 945
all 975
all 976
all 977
imp 978 473
imp 979 89
imp 980 89
imp 449 981
imp 982 89
imp 983 89
all 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 882
all 990
all 991
all 992
= 25 127
imp 994 89
all 995
imp 996 89
imp 997 528
= 128 17
imp 999 89
all 1000
imp 1001 89
imp 1002 191
imp 1003 89
imp 998 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
imp 219 1009
all 1010
imp 699 965
all 1012
all 1013
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
imp 1011 1020
all 1021
all 1022
imp 908 580
imp 132 191
imp 1025 89
imp 1024 1026
imp 1027 89
imp 1028 104
imp 915 1029
all 1030
all 1031
all 1032
all 1033
imp 989 89
all 1035
imp 1036 89
all 1037
all 1038
imp 1039 89
imp 993 1040
imp 1041 89
imp 1042 89
imp 877 1043
imp 1044 89
hyp
mp 488 1046 1046
mp 877 1046 1046
mp 993 1046 1046
mp 1039 1049 1046
intro 1050
mp 1042 1048 1051
intro 1052
mp 1045 1047 1053
intro 1054
intro 1055
= 169 226
imp 1057 89
all 1058
imp 1059 89
imp 1060 965
all 1061
all 1062
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
all 1067
= 7 168
imp 1069 89
all 1070
imp 1071 89
imp 1072 1009
all 1073
= 25 225
imp 1075 89
all 1076
imp 1077 89
imp 1078 421
+ 225 1
= 1080 17
imp 1081 89
all 1082
imp 1083 89
imp 1084 191
imp 1085 89
imp 1079 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 219 1091
all 1092
= 25 450
imp 1094 89
all 1095
imp 1096 89
= 8 393
imp 1097 1098
+ 450 1
= 1100 17
imp 1101 89
all 1102
imp 1103 89
imp 1104 191
imp 1105 89
imp 1099 1106
imp 1107 89
imp 292 1108
imp 699 1109
all 1110
all 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
imp 1093 1118
spec 1022 5 1046
spec 1119 193 1120
spec 886 17 1046
spec 1091 1 1122
intro 1123
gen 1124
mp 1074 1121 1125
s 393
+ 1127 1
= 1128 378
imp 1129 89
all 1130
imp 1131 89
+ 383 393
= 17 1133
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
imp 1132 1138
imp 1139 89
= 392 787
imp 1141 89
all 1142
imp 1143 89
imp 1144 945
all 1145
all 1146
all 1147
* 226 5
s 1149
= 392 1150
imp 1151 89
all 1152
imp 1153 89
* 1 1150
+ 1155 112
= 17 1156
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1154 1161
imp 1162 89
imp 1163 89
imp 1148 1164
imp 1165 89
imp 1166 89
imp 1140 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
s 450
+ 1179 1
= 1180 378
imp 1181 89
all 1182
imp 1183 89
+ 383 450
= 17 1185
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
imp 1184 1190
imp 1191 89
= 392 820
imp 1193 89
all 1194
imp 1195 89
imp 1196 945
all 1197
all 1198
all 1199
* 1127 5
s 1201
= 392 1202
imp 1203 89
all 1204
imp 1205 89
* 1 1202
+ 1207 112
= 17 1208
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
imp 1206 1213
imp 1214 89
imp 1215 89
imp 1200 1216
imp 1217 89
imp 1218 89
imp 1192 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
* 223 17
s 1231
= 7 1232
imp 1233 89
all 1234
imp 1235 89
* 1 1232
+ 1237 5
= 112 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1236 1243
imp 1244 89
imp 1245 89
all 1246
= 225 285
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
imp 283 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
all 1257
spec 368 5 1046
spec 1258 1 1259
spec 366 17 1260
s 787
+ 1262 1
= 1263 378
imp 1264 89
all 1265
imp 1266 89
+ 383 787
= 17 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1267 1273
imp 1274 89
v n10
= 392 1276
imp 1277 89
all 1278
imp 1279 89
imp 1280 945
all 1281
all 1282
all 1283
* 1179 5
s 1285
= 392 1286
imp 1287 89
all 1288
imp 1289 89
* 1 1286
+ 1291 112
= 17 1292
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
imp 1290 1297
imp 1298 89
imp 1299 89
imp 1284 1300
imp 1301 89
imp 1302 89
imp 1275 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
spec 1312 1 1046
= 127 1133
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
imp 1132 1320
imp 1321 89
= 450 314
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 312 1327
imp 1328 89
= 450 407
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 405 1334
imp 1335 89
imp 924 1336
imp 1329 1337
imp 1144 1338
all 1339
all 1340
all 1341
= 169 1150
imp 1343 89
all 1344
imp 1345 89
+ 1155 17
= 127 1347
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
imp 1346 1352
imp 1353 89
imp 1354 89
imp 1342 1355
imp 1356 89
imp 1357 89
imp 1322 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
spec 1225 17 1046
* 51 17
s 1365
= 437 1366
imp 1367 89
all 1368
imp 1369 89
* 1 1366
+ 1371 225
= 112 1372
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1370 1377
imp 1378 89
= 169 588
imp 1380 89
all 1381
imp 1382 89
* 1 588
+ 1384 17
= 393 1385
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
imp 1383 1390
imp 1391 89
* 399 225
s 1393
= 7 1394
imp 1395 89
all 1396
imp 1397 89
* 1 1394
+ 1399 5
= 393 1400
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
imp 1398 1405
imp 1406 89
imp 924 1407
imp 1392 1408
imp 454 1409
all 1410
all 1411
all 1412
imp 1413 1246
imp 1414 89
imp 1415 89
imp 1379 1416
imp 1417 89
spec 1361 5 1046
* 51 112
s 1420
= 7 1421
imp 1422 89
all 1423
imp 1424 89
* 1 1421
+ 1426 5
= 127 1427
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
imp 1425 1432
imp 1433 89
imp 1434 89
all 1435
imp 844 89
all 1437
imp 1438 89
= 393 285
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
imp 283 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
all 1449
spec 368 17 1046
spec 1450 5 1451
spec 1439 0 1452
= 1128 1421
imp 1454 89
all 1455
imp 1456 89
+ 1426 393
= 127 1458
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 1457 1463
imp 1464 89
* 51 127
s 1466
= 7 1467
imp 1468 89
all 1469
imp 1470 89
* 1 1467
+ 1472 5
= 225 1473
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
imp 1471 1478
imp 1479 89
= 2 393
imp 1481 89
all 1482
imp 1483 89
= 2 225
imp 1484 1485
= 956 0
imp 1487 89
all 1488
imp 1489 89
imp 1490 191
imp 1491 89
imp 1486 1492
imp 1493 89
= 2 450
imp 1495 89
all 1496
imp 1497 89
imp 1498 1481
= 1100 0
imp 1500 89
all 1501
imp 1502 89
imp 1503 191
imp 1504 89
imp 1499 1505
imp 1506 89
= 1 393
imp 1507 1508
spec 903 225 1046
spec 1509 1 1510
= 341 226
imp 1512 89
all 1513
imp 1514 89
= 341 1127
imp 1516 89
all 1517
imp 1518 89
imp 1480 1507
imp 1519 1520
= 169 1179
imp 1522 89
all 1523
imp 1524 89
= 7 585
imp 1526 89
all 1527
imp 1528 89
* 1 585
+ 1530 5
= 393 1531
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
imp 1529 1536
imp 1537 89
= 25 787
imp 1539 89
all 1540
imp 1541 89
= 8 450
imp 1542 1543
+ 787 1
= 1545 17
imp 1546 89
all 1547
imp 1548 89
imp 1549 191
imp 1550 89
imp 1544 1551
imp 1552 89
imp 1538 1553
imp 1525 1554
all 1555
spec 1556 0 1046
spec 1521 1 1557
spec 345 127 1046
mp 1515 1558 1559
mp 1434 1560 1046
mp 1494 1511 1561
subst 1480 1 225 1562 1046
mp 1465 1046 1563
intro 1564
gen 1565
mp 1436 1453 1566
intro 1567
dne 1568
mp 1379 1046 1569
s 223
* 1571 393
s 1572
= 7 1573
imp 1574 89
all 1575
imp 1576 89
* 1 1573
+ 1578 5
= 450 1579
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
imp 1577 1584
imp 1585 89
imp 1586 89
all 1587
imp 796 89
all 1589
imp 1590 89
= 820 285
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
imp 283 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
all 1601
spec 368 225 1046
spec 1602 127 1603
spec 1591 168 1604
= 169 1573
imp 1606 89
all 1607
imp 1608 89
+ 1578 17
= 450 1610
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
imp 1609 1615
imp 1616 89
s 226
* 1618 450
s 1619
= 7 1620
imp 1621 89
all 1622
imp 1623 89
* 1 1620
+ 1625 5
= 787 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1624 1631
imp 1632 89
= 224 820
imp 1634 89
all 1635
imp 1636 89
+ 246 5
= 1638 787
imp 1637 1639
+ 820 1
= 1641 223
imp 1642 89
all 1643
imp 1644 89
imp 1645 911
imp 1646 89
imp 1640 1647
imp 1648 89
imp 1637 1141
imp 1645 191
imp 1651 89
imp 1650 1652
imp 1653 89
= 437 1276
imp 1655 89
all 1656
imp 1657 89
+ 223 5
= 1659 820
imp 1658 1660
+ 1276 1
= 1662 226
imp 1663 89
all 1664
imp 1665 89
imp 1666 911
imp 1667 89
imp 1661 1668
imp 1669 89
imp 1658 1634
imp 1666 191
imp 1672 89
imp 1671 1673
imp 1674 89
imp 1675 104
imp 1670 1676
v n11
= 1128 1678
imp 1679 89
all 1680
imp 1681 89
+ 226 5
= 1683 1276
imp 1682 1684
+ 1678 1
= 1686 1127
imp 1687 89
all 1688
imp 1689 89
imp 1690 911
imp 1691 89
imp 1685 1692
imp 1693 89
imp 1682 1655
imp 1690 191
imp 1696 89
imp 1695 1697
imp 1698 89
imp 1699 104
imp 1694 1700
all 1701
v n12
= 113 1703
imp 1704 89
all 1705
imp 1706 89
= 18 1678
imp 1707 1708
+ 1703 1
= 1710 112
imp 1711 89
all 1712
imp 1713 89
imp 1714 911
imp 1715 89
imp 1709 1716
imp 1717 89
= 25 1678
imp 1707 1719
imp 1714 191
imp 1721 89
imp 1720 1722
imp 1723 89
imp 1724 104
imp 1718 1725
all 1726
all 1727
spec 1033 787 1046
spec 1728 246 1729
spec 1702 1 1730
spec 1677 5 1731
+ 1571 1
= 1733 1262
imp 1734 89
all 1735
imp 1736 89
+ 1618 1
s 820
= 1738 1739
imp 1740 89
all 1741
imp 1742 89
imp 1633 1675
imp 1743 1744
s 1276
= 169 1746
imp 1747 89
all 1748
imp 1749 89
imp 1719 89
all 1751
imp 1752 89
= 8 1276
imp 1753 1754
= 1686 17
imp 1756 89
all 1757
imp 1758 89
imp 1759 191
imp 1760 89
imp 1755 1761
imp 1762 89
imp 829 1763
imp 1750 1764
all 1765
spec 1766 246 1046
spec 1745 1 1767
= 1263 1262
imp 1769 89
all 1770
imp 1771 89
+ 1739 1
= 1773 5
imp 1774 89
all 1775
imp 1776 89
= 1738 5
imp 1778 89
all 1779
imp 1780 89
imp 1777 1781
imp 1743 1782
s 1127
+ 1784 1
= 1785 17
imp 1786 89
all 1787
imp 1788 89
= 1785 5
imp 1790 89
all 1791
imp 1792 89
imp 108 1793
imp 1789 1794
all 1795
spec 125 399 1046
spec 1796 1179 1797
spec 1783 1179 1798
= 224 787
imp 1800 89
all 1801
imp 1802 89
= 437 5
imp 1804 89
all 1805
imp 1806 89
= 1738 6
imp 1808 89
all 1809
imp 1810 89
imp 1807 1811
spec 175 246 1046
spec 1812 450 1813
mp 1803 1814 1046
mp 1737 1799 1815
spec 92 1179 1046
mp 1772 1816 1817
mp 1737 1768 1818
mp 1586 1819 1046
mp 1654 1732 1820
+ 51 5
= 1822 17
imp 681 1823
= 113 51
imp 1825 89
all 1826
imp 1827 89
imp 1828 911
imp 1829 89
imp 1824 1830
imp 1831 89
= 128 820
imp 1833 89
all 1834
imp 1835 89
+ 112 17
= 1837 787
imp 1836 1838
= 1641 127
imp 1840 89
all 1841
imp 1842 89
= 17 0
imp 1843 1844
imp 1845 89
imp 1839 1846
imp 1847 89
= 1080 1276
imp 1849 89
all 1850
imp 1851 89
+ 127 112
= 1853 820
imp 1852 1854
= 1662 225
imp 1856 89
all 1857
imp 1858 89
= 112 0
imp 1859 1860
imp 1861 89
imp 1855 1862
imp 1863 89
imp 572 678
= 128 51
imp 1866 89
all 1867
imp 1868 89
imp 1869 191
imp 1870 89
imp 1865 1871
imp 1872 89
imp 1873 1675
imp 1864 1874
= 956 1678
imp 1876 89
all 1877
imp 1878 89
= 425 1276
imp 1879 1880
= 1686 393
imp 1882 89
all 1883
imp 1884 89
imp 1885 911
imp 1886 89
imp 1881 1887
imp 1888 89
imp 924 1699
imp 1889 1890
all 1891
= 392 1703
imp 1893 89
all 1894
imp 1895 89
= 169 1678
imp 1896 1897
= 1710 246
imp 1899 89
all 1900
imp 1901 89
imp 1902 191
imp 1903 89
imp 1898 1904
imp 1905 89
imp 924 1906
imp 1718 1907
all 1908
all 1909
spec 942 787 1046
spec 1910 112 1911
spec 1892 17 1912
spec 1875 5 1913
* 223 393
s 1915
= 392 1916
imp 1917 89
all 1918
imp 1919 89
* 1 1916
+ 1921 112
= 450 1922
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
imp 1920 1927
imp 1928 89
= 224 1262
imp 1930 89
all 1931
imp 1932 89
= 437 1739
imp 1934 89
all 1935
imp 1936 89
* 226 450
s 1938
= 7 1939
imp 1940 89
all 1941
imp 1942 89
* 1 1939
+ 1944 5
= 787 1945
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
imp 1943 1950
imp 1951 89
imp 1852 1833
imp 1859 191
imp 1954 89
imp 1953 1955
imp 1956 89
imp 1952 1957
imp 1937 1958
spec 1766 112 1046
spec 1959 17 1960
= 1545 1262
imp 1962 89
all 1963
imp 1964 89
= 437 820
imp 1966 89
all 1967
imp 1968 89
= 1641 5
imp 1970 89
all 1971
imp 1972 89
imp 1973 1807
imp 1969 1974
= 1128 17
imp 1976 89
all 1977
imp 1978 89
= 1128 5
imp 1980 89
all 1981
imp 1982 89
imp 108 1983
imp 1979 1984
all 1985
spec 125 246 1046
spec 1986 450 1987
spec 1975 1179 1988
mp 1803 1989 1046
spec 102 450 1046
mp 1965 1990 1991
mp 1933 1961 1992
mp 1929 1993 1046
mp 1848 1914 1994
mp 1832 1995 1046
mp 1649 1821 1996
subst 1633 1 5 1997 1046
mp 1617 1046 1998
intro 1999
gen 2000
mp 1588 1605 2001
intro 2002
dne 2003
intro 2004
intro 2005
intro 2006
gen 2007
gen 2008
gen 2009
mp 1413 1046 2010
mp 1245 2011 1046
intro 2012
mp 1415 1570 2013
intro 2014
mp 1418 1419 2015
intro 2016
mp 1363 1364 2017
intro 2018
mp 1227 1315 2019
intro 2020
mp 1314 1046 2021
intro 2022
gen 2023
mp 1247 1261 2024
intro 2025
dne 2026
mp 1230 1046 2027
intro 2028
gen 2029
mp 1065 1046 2030
intro 2031
dne 2032
mp 1178 1046 2033
intro 2034
gen 2035
mp 1068 1126 2036
intro 2037
dne 2038
gen 2039
gen 2040
mp 1039 1056 2041
intro 2042
imp 132 89
= 18 25
+ 1 112
= 2046 13
= 112 5
imp 2047 2048
all 2049
spec 46 5 1046
spec 2050 1 2051
spec 44 17 2052
= 1837 1
mp 1024 1046 1046
intro 2055
intro 2056
mp 1027 1046 2057
intro 2058
dne 2059
= 1080 5
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
imp 954 89
all 2066
imp 2067 89
imp 2065 2068
spec 206 112 1046
spec 2069 17 2070
mp 2044 2071 1046
mp 908 2060 2072
refl 25
law 2074
subst 855 25 112 2073 2075
mp 910 1046 1046
intro 2077
intro 2078
mp 914 1046 2079
intro 2080
dne 2081
mp 908 2082 2072
subst 2054 112 25 2076 2083
mp 2045 2053 2084
mp 104 1046 2085
intro 2086
= 17 1
mp 1025 1046 1046
intro 2089
intro 2090
mp 1027 1046 2091
intro 2092
dne 2093
mp 132 2094 1046
refl 1
law 2096
subst 901 1 0 2095 2097
mp 912 1046 1046
intro 2099
intro 2100
mp 914 1046 2101
intro 2102
dne 2103
mp 132 2104 1046
subst 2088 0 1 2098 2105
mp 104 1046 2106
intro 2107
mp 2044 2087 2108
intro 2109
dne 2110
intro 2111
intro 2112
gen 2113
gen 2114
gen 2115
gen 2116
mp 1034 2043 2117
intro 2118
imp 1068 89
imp 1074 2120
imp 1021 2121
all 2122
= 7 0
imp 2124 89
all 2125
imp 2126 89
imp 2127 885
all 2128
= 169 0
imp 2130 89
all 2131
imp 2132 89
imp 292 1088
imp 2133 2134
all 2135
all 2136
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2129 2143
ind 1021
= 0 285
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 283 2150
imp 2151 89
imp 2152 1006
imp 2133 2153
all 2154
all 2155
imp 2156 89
all 2157
imp 2158 89
spec 2141 0 1046
* 168 0
s 2161
= 7 2162
imp 2163 89
all 2164
imp 2165 89
* 1 2162
+ 2167 5
= 0 2168
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
imp 2166 2173
imp 2174 89
imp 2175 882
imp 2133 2176
all 2177
all 2178
spec 2157 0 1046
= 169 17
imp 2181 89
all 2182
imp 2183 89
spec 181 5 1046
= 392 0
imp 2186 89
all 2187
imp 2188 89
= 392 5
imp 2190 89
all 2191
imp 2192 89
imp 97 2193
imp 2189 2194
= 224 17
imp 2196 89
all 2197
imp 2198 89
= 224 5
imp 2200 89
all 2201
imp 2202 89
imp 108 2203
imp 2199 2204
all 2205
spec 125 6 1046
spec 2206 0 2207
spec 2195 5 2208
mp 2133 2209 1046
spec 97 5 1046
mp 891 2210 2211
mp 2184 2185 2212
intro 2213
dne 2214
intro 2215
intro 2216
gen 2217
gen 2218
mp 2179 2180 2219
intro 2220
mp 2159 2160 2221
intro 2222
intro 2223
mp 2144 2145 2224
imp 263 1091
spec 2226 1 1046
= 25 168
imp 2228 89
all 2229
imp 2230 89
imp 121 186
imp 837 2232
= 392 17
imp 2234 89
all 2235
imp 2236 89
imp 108 2193
imp 2237 2238
all 2239
spec 125 193 1046
spec 2240 5 2241
spec 2233 6 2242
mp 219 2243 1046
spec 102 5 1046
mp 2231 2244 2245
mp 1072 2227 2246
intro 2247
gen 2248
mp 1011 1046 2249
= 169 1127
imp 2251 89
all 2252
imp 2253 89
imp 2254 1109
all 2255
all 2256
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 292 1553
imp 1525 2264
all 2265
all 2266
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
= 128 225
imp 2274 89
all 2275
imp 2276 89
imp 2277 905
= 1080 127
imp 2279 89
all 2280
imp 2281 89
imp 2282 191
imp 2283 89
imp 2278 2284
imp 2285 89
imp 2286 89
all 2287
= 392 246
imp 2289 89
all 2290
imp 2291 89
= 7 223
imp 2293 89
all 2294
imp 2295 89
imp 964 89
all 2297
imp 2298 89
imp 2296 2299
spec 2300 17 1046
spec 92 168 1046
mp 2292 2301 2302
= 169 1262
imp 2304 89
all 2305
imp 2306 89
= 25 820
imp 2308 89
all 2309
imp 2310 89
= 8 787
imp 2311 2312
= 1641 17
imp 2314 89
all 2315
imp 2316 89
imp 2317 191
imp 2318 89
imp 2313 2319
imp 2320 89
imp 292 2321
imp 2307 2322
all 2323
all 2324
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
= 169 787
imp 2332 89
all 2333
imp 2334 89
imp 714 292
imp 2335 2336
all 2337
all 2338
imp 2339 89
imp 1215 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
all 2346
= 169 820
imp 2348 89
all 2349
imp 2350 89
imp 2351 797
all 2352
all 2353
imp 2354 89
imp 1299 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 829 292
imp 780 2364
all 2365
all 2366
imp 2367 89
imp 472 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
all 2376
= 1276 789
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
imp 786 2382
imp 2383 89
imp 2384 292
imp 780 2385
all 2386
all 2387
imp 2388 89
imp 472 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
all 2397
all 2398
spec 812 17 1046
spec 2399 5 2400
spec 2377 112 2401
spec 2363 1 2402
= 169 1739
imp 2404 89
all 2405
imp 2406 89
= 25 1276
imp 2408 89
all 2409
imp 2410 89
= 8 820
imp 2411 2412
= 1662 17
imp 2414 89
all 2415
imp 2416 89
imp 2417 191
imp 2418 89
imp 2413 2419
imp 2420 89
imp 292 2421
imp 2407 2422
all 2423
all 2424
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 292 1763
imp 1750 2432
all 2433
all 2434
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 1254 2421
imp 2407 2442
all 2443
all 2444
imp 2445 89
all 2446
imp 2447 89
spec 2439 5 1046
spec 2446 1 1046
= 5 450
imp 2451 89
* 246 450
s 2453
= 7 2454
imp 2455 89
all 2456
imp 2457 89
* 1 2454
+ 2459 5
= 787 2460
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 2458 2465
imp 2466 89
= 113 1276
imp 2468 89
all 2469
imp 2470 89
imp 2471 2308
= 1662 112
imp 2473 89
all 2474
imp 2475 89
imp 2476 191
imp 2477 89
imp 2472 2478
imp 2479 89
imp 2467 2480
imp 1196 2481
= 169 1276
imp 2483 89
all 2484
imp 2485 89
imp 2486 1764
all 2487
spec 2488 5 1046
spec 2482 1 2489
mp 2335 2490 1046
imp 829 1538
imp 2486 2492
all 2493
all 2494
imp 1897 89
all 2496
imp 2497 89
* 168 820
s 2499
= 7 2500
imp 2501 89
all 2502
imp 2503 89
* 1 2500
+ 2505 5
= 1276 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
imp 2504 2511
imp 2512 89
imp 2513 714
imp 2498 2514
all 2515
all 2516
imp 333 2467
imp 1196 2518
imp 2517 2519
= 169 1703
imp 2521 89
all 2522
imp 2523 89
* 168 1276
s 2525
= 7 2526
imp 2527 89
all 2528
imp 2529 89
* 1 2526
+ 2531 5
= 1678 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 2530 2537
imp 2538 89
imp 2539 796
imp 2524 2540
all 2541
all 2542
imp 1538 829
imp 2486 2544
imp 2543 2545
all 2546
* 168 1678
s 2548
= 7 2549
imp 2550 89
all 2551
imp 2552 89
* 1 2549
+ 2554 5
= 1703 2555
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 2553 2560
imp 2561 89
imp 2562 829
imp 699 2563
all 2564
all 2565
imp 714 2513
imp 837 2567
imp 2566 2568
all 2569
all 2570
* 168 1703
s 2572
= 7 2573
imp 2574 89
all 2575
imp 2576 89
v n13
* 1 2573
+ 2579 5
= 2578 2580
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
imp 2577 2585
imp 2586 89
= 1276 707
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
imp 705 2592
imp 2593 89
imp 2587 2594
imp 699 2595
all 2596
all 2597
= 787 755
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 753 2603
imp 2604 89
imp 2605 2539
imp 837 2606
imp 2598 2607
all 2608
all 2609
all 2610
* 168 2578
s 2612
= 7 2613
imp 2614 89
all 2615
imp 2616 89
v n14
* 1 2613
+ 2619 5
= 2618 2620
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
imp 2617 2625
imp 2626 89
imp 2627 714
imp 699 2628
all 2629
all 2630
imp 844 2562
imp 837 2632
imp 2631 2633
all 2634
all 2635
all 2636
all 2637
v n15
= 2639 822
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
imp 819 2644
imp 2645 89
imp 2646 714
imp 699 2647
all 2648
all 2649
= 2578 707
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
imp 705 2655
imp 2656 89
imp 844 2657
imp 837 2658
imp 2650 2659
all 2660
all 2661
all 2662
all 2663
all 2664
spec 853 393 1046
spec 2665 225 2666
spec 2638 112 2667
spec 2611 17 2668
spec 2571 450 2669
spec 2547 5 2670
spec 2520 1 2671
mp 2495 2672 1046
mp 2335 2673 1046
mp 292 2674 1046
mp 714 2491 2675
intro 2676
imp 2088 89
imp 2678 2193
imp 121 2679
spec 210 5 1046
spec 2680 450 2681
= 392 6
imp 2683 89
all 2684
imp 2685 89
imp 2686 121
spec 519 5 1046
spec 2687 450 2688
mp 2307 2689 1046
mp 1542 2682 2690
mp 2452 2691 1046
mp 2335 2677 2692
mp 2321 1046 2693
intro 2694
imp 1754 89
all 2696
imp 2697 89
= 13 820
imp 2698 2699
= 1662 5
imp 2701 89
all 2702
imp 2703 89
imp 2704 911
imp 2705 89
imp 2700 2706
imp 2707 89
= 1 17
refl 5
law 2710
subst 2709 5 450 1046 2711
= 1641 1276
imp 2713 89
all 2714
imp 2715 89
= 1545 820
imp 2716 2717
= 1662 820
imp 2719 89
all 2720
imp 2721 89
imp 2722 191
imp 2723 89
imp 2718 2724
imp 2725 89
* 1262 112
s 2727
= 7 2728
imp 2729 89
all 2730
imp 2731 89
* 1 2728
+ 2733 5
= 127 2734
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
imp 2732 2739
imp 2740 89
= 437 2728
imp 2742 89
all 2743
imp 2744 89
+ 2733 225
= 127 2746
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
imp 2745 2751
imp 2752 89
* 1739 127
s 2754
= 1128 2755
imp 2756 89
all 2757
imp 2758 89
* 1 2755
+ 2760 393
= 225 2761
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
imp 2759 2766
imp 2767 89
= 7 2755
imp 2769 89
all 2770
imp 2771 89
+ 2760 5
= 225 2773
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
imp 2772 2778
imp 2779 89
= 225 1
imp 2780 2781
imp 2768 2782
* 1746 225
s 2784
= 169 2785
imp 2786 89
all 2787
imp 2788 89
* 1 2785
+ 2790 17
= 393 2791
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
imp 2789 2796
imp 2797 89
= 7 2785
imp 2799 89
all 2800
imp 2801 89
+ 2790 5
= 393 2803
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
imp 2802 2808
imp 2809 89
imp 2810 104
imp 2798 2811
all 2812
* 246 393
s 2814
= 169 2815
imp 2816 89
all 2817
imp 2818 89
* 1 2815
+ 2820 17
= 450 2821
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
imp 2819 2826
imp 2827 89
= 7 2815
imp 2829 89
all 2830
imp 2831 89
+ 2820 5
= 450 2833
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 2832 2838
imp 2839 89
imp 2840 104
imp 2828 2841
all 2842
all 2843
= 787 314
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
imp 312 2849
imp 2850 89
= 787 326
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 325 2856
imp 2857 89
imp 2858 104
imp 2851 2859
all 2860
all 2861
all 2862
spec 339 112 1046
spec 2863 17 2864
spec 2844 450 2865
spec 2813 127 2866
spec 2783 1 2867
mp 2753 2868 1046
= 169 629
imp 2870 89
all 2871
imp 2872 89
* 1 629
+ 2874 17
= 225 2875
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
imp 2873 2880
imp 2881 89
subst 2882 5 450 1046 1046
mp 2741 2869 2883
subst 2726 127 1 2884 1046
subst 2708 450 5 2712 2885
mp 2321 1046 2886
intro 2887
mp 2452 2695 2888
intro 2889
dne 2890
intro 2891
intro 2892
gen 2893
gen 2894
mp 2325 2450 2895
intro 2896
mp 2448 2449 2897
intro 2898
intro 2899
mp 2339 1046 1046
intro 2901
intro 2902
mp 2341 1046 2903
intro 2904
dne 2905
mp 2339 2900 2906
intro 2907
mp 1215 1046 1046
intro 2909
intro 2910
mp 2341 1046 2911
intro 2912
dne 2913
mp 1215 2908 2914
intro 2915
mp 2342 2916 1046
mp 2441 1046 2917
intro 2918
gen 2919
mp 2344 1046 2920
intro 2921
dne 2922
mp 2431 1046 2923
intro 2924
gen 2925
mp 2347 2403 2926
intro 2927
dne 2928
mp 2331 1046 2929
intro 2930
gen 2931
mp 2288 2303 2932
intro 2933
dne 2934
mp 2273 1046 2935
intro 2936
gen 2937
mp 1016 1046 2938
intro 2939
dne 2940
mp 2263 1046 2941
intro 2942
gen 2943
mp 1019 2250 2944
intro 2945
dne 2946
intro 2947
intro 2948
gen 2949
mp 2123 2225 2950
gen 2951
mp 1023 2119 2952
intro 2953
= 1837 127
imp 2277 2955
imp 2282 1844
imp 2957 89
imp 2956 2958
imp 2959 89
* 226 17
s 2961
= 7 2962
imp 2963 89
all 2964
imp 2965 89
* 1 2962
+ 2967 5
= 112 2968
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
imp 2966 2973
imp 2974 89
= 1080 393
imp 2976 89
all 2977
imp 2978 89
imp 2979 2274
= 956 225
imp 2981 89
all 2982
imp 2983 89
imp 2984 191
imp 2985 89
imp 2980 2986
imp 2987 89
imp 2975 2988
= 128 127
imp 2990 89
all 2991
imp 2992 89
all 1109
imp 2068 2994
= 112 1133
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
imp 1132 3000
imp 3001 89
= 393 314
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
imp 312 3007
imp 3008 89
= 393 407
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
imp 405 3014
imp 3015 89
imp 924 3016
imp 3009 3017
imp 1144 3018
all 3019
all 3020
all 3021
imp 1098 89
all 3023
imp 3024 89
imp 1254 1553
all 3026
imp 3025 3027
all 3028
imp 3022 3029
imp 3002 3030
imp 1543 89
all 3032
imp 3033 89
all 2322
imp 3034 3035
all 3036
imp 1200 3037
imp 1192 3038
all 3039
all 2422
imp 424 3041
all 3042
imp 949 3043
imp 1275 3044
all 3045
all 3046
spec 973 127 1046
spec 3047 112 3048
spec 3040 5 3049
spec 3031 1 3050
mp 449 3051 1046
mp 978 3052 1046
spec 2995 112 3053
spec 92 112 1046
mp 2993 3054 3055
spec 2989 17 3056
mp 472 3057 1046
intro 3058
mp 472 1046 1046
intro 3060
intro 3061
mp 979 1046 3062
intro 3063
dne 3064
mp 472 3059 3065
intro 3066
mp 978 1046 1046
intro 3068
intro 3069
mp 979 1046 3070
intro 3071
dne 3072
mp 978 3067 3073
intro 3074
mp 980 1046 1046
intro 3076
intro 3077
mp 982 1046 3078
intro 3079
dne 3080
mp 980 3075 3081
intro 3082
mp 449 1046 1046
intro 3084
intro 3085
mp 982 1046 3086
intro 3087
dne 3088
mp 449 3083 3089
intro 3090
mp 983 3091 1046
mp 2960 1046 3092
intro 3093
gen 3094
mp 985 1046 3095
intro 3096
dne 3097
mp 915 1046 3098
intro 3099
gen 3100
mp 988 1046 3101
intro 3102
dne 3103
intro 3104
gen 3105
gen 3106
gen 3107
mp 993 2954 3108
intro 3109
= 7 127
imp 3111 89
all 3112
imp 3113 89
s 168
* 3115 112
s 3116
= 7 3117
imp 3118 89
all 3119
imp 3120 89
* 1 3117
+ 3122 5
= 127 3123
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
imp 3121 3128
imp 3129 89
= 7 225
imp 780 3131
= 956 168
imp 3133 89
all 3134
imp 3135 89
imp 3136 191
imp 3137 89
imp 3132 3138
imp 3139 89
imp 3130 3140
all 3141
imp 3114 3142
imp 967 3143
all 3144
= 2 112
imp 3146 89
all 3147
imp 3148 89
= 7 1366
imp 3150 89
all 3151
imp 3152 89
+ 1371 5
= 112 3154
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
imp 3153 3159
imp 3160 89
imp 1485 89
all 3162
imp 3163 89
= 2 127
imp 3164 3165
= 1080 0
imp 3167 89
all 3168
imp 3169 89
imp 3170 191
imp 3171 89
imp 3166 3172
imp 3173 89
imp 3161 3174
all 3175
imp 3149 3176
ind 967
imp 1494 89
all 3179
imp 1108 89
all 3181
imp 3182 89
spec 886 127 1046
spec 3183 0 3184
+ 0 5
= 3186 225
imp 1484 3187
imp 1490 911
imp 3189 89
imp 3188 3190
imp 3191 89
= 169 1421
imp 3193 89
all 3194
imp 3195 89
+ 1426 17
= 127 3197
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
imp 3196 3202
imp 3203 89
= 392 1467
imp 3205 89
all 3206
imp 3207 89
+ 1472 112
= 225 3209
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
imp 3208 3214
imp 3215 89
imp 1480 2088
imp 3216 3217
* 51 225
s 3219
= 169 3220
imp 3221 89
all 3222
imp 3223 89
* 1 3220
+ 3225 17
= 393 3226
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
imp 3224 3231
imp 3232 89
= 7 3220
imp 3234 89
all 3235
imp 3236 89
+ 3225 5
= 393 3238
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
imp 3237 3243
imp 3244 89
imp 3245 104
imp 3233 3246
all 3247
spec 2844 0 2865
spec 3248 5 3249
spec 3218 225 3250
mp 3204 3251 1046
mp 1465 3252 1046
subst 2709 5 225 3253 2711
mp 1494 1511 1046
subst 104 225 5 3254 3255
subst 1507 1 5 3256 1046
mp 3192 1046 3257
intro 3258
gen 3259
mp 3180 3185 3260
intro 3261
dne 3262
intro 3263
gen 3264
intro 3265
mp 3177 3178 3266
imp 333 89
all 3268
imp 1538 89
all 3270
imp 3271 89
= 450 285
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
imp 283 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
all 3282
spec 368 112 1046
spec 3283 17 3284
spec 3272 5 3285
+ 168 5
= 3287 393
imp 454 3288
= 1100 246
imp 3290 89
all 3291
imp 3292 89
imp 3293 911
imp 3294 89
imp 3289 3295
imp 3296 89
imp 924 89
all 3298
spec 886 1 1046
spec 885 51 3300
+ 246 17
= 3302 450
imp 1803 3303
= 1545 223
imp 3305 89
all 3306
imp 3307 89
imp 3308 1844
imp 3309 89
imp 3304 3310
imp 3311 89
imp 1969 1800
= 1641 226
imp 3314 89
all 3315
imp 3316 89
imp 3317 191
imp 3318 89
imp 3313 3319
imp 3320 89
* 1571 225
s 3322
= 392 3323
imp 3324 89
all 3325
imp 3326 89
* 1 3323
+ 3328 112
= 393 3329
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
imp 3327 3334
imp 3335 89
= 7 3323
imp 3337 89
all 3338
imp 3339 89
+ 3328 5
= 393 3341
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
imp 3340 3346
imp 3347 89
* 1618 393
s 3349
= 169 3350
imp 3351 89
all 3352
imp 3353 89
* 1 3350
+ 3355 17
= 450 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 3354 3361
imp 3362 89
= 7 3350
imp 3364 89
all 3365
imp 3366 89
+ 3355 5
= 450 3368
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
imp 3367 3373
imp 3374 89
imp 3375 104
imp 3363 3376
* 1784 450
s 3378
= 169 3379
imp 3380 89
all 3381
imp 3382 89
* 1 3379
+ 3384 17
= 787 3385
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
imp 3383 3390
imp 3391 89
= 7 3379
imp 3393 89
all 3394
imp 3395 89
+ 3384 5
= 787 3397
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
imp 3396 3402
imp 3403 89
imp 3404 104
imp 3392 3405
all 3406
* 246 787
s 3408
= 169 3409
imp 3410 89
all 3411
imp 3412 89
* 1 3409
+ 3414 17
= 820 3415
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
imp 3413 3420
imp 3421 89
= 7 3409
imp 3423 89
all 3424
imp 3425 89
+ 3414 5
= 820 3427
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 3426 3432
imp 3433 89
imp 3434 104
imp 3422 3435
all 3436
all 3437
= 1276 314
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
imp 312 3443
imp 3444 89
= 1276 326
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
imp 325 3450
imp 3451 89
imp 3452 104
imp 3445 3453
all 3454
all 3455
all 3456
spec 339 225 1046
spec 3457 127 3458
spec 3438 246 3459
spec 3407 1 3460
spec 3377 17 3461
* 223 225
s 3463
= 169 3464
imp 3465 89
all 3466
imp 3467 89
* 1 3464
+ 3469 17
= 393 3470
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
imp 3468 3475
imp 3476 89
= 224 450
imp 3478 89
all 3479
imp 3480 89
= 437 787
imp 3482 89
all 3483
imp 3484 89
* 226 393
s 3486
= 392 3487
imp 3488 89
all 3489
imp 3490 89
* 1 3487
+ 3492 112
= 450 3493
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
imp 3491 3498
imp 3499 89
imp 681 489
imp 1828 191
imp 3502 89
imp 3501 3503
imp 3504 89
imp 3505 3375
imp 3500 3506
imp 3485 3507
= 1128 820
imp 3509 89
all 3510
imp 3511 89
* 1127 450
s 3513
= 169 3514
imp 3515 89
all 3516
imp 3517 89
* 1 3514
+ 3519 17
= 787 3520
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
imp 3518 3525
imp 3526 89
imp 924 3404
imp 3527 3528
imp 3512 3529
all 3530
* 399 787
s 3532
= 7 3533
imp 3534 89
all 3535
imp 3536 89
* 1 3533
+ 3538 5
= 820 3539
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
imp 3537 3544
imp 3545 89
imp 924 3546
imp 3422 3547
imp 1280 3548
all 3549
all 3550
spec 3551 112 1046
spec 3531 5 3552
spec 3508 1 3553
mp 3481 3554 1046
mp 3477 3555 1046
mp 924 3556 1046
mp 3348 3462 3557
mp 3336 3558 1046
= 128 787
imp 3560 89
all 3561
imp 3562 89
= 135 450
imp 3563 3564
= 1545 127
imp 3566 89
all 3567
imp 3568 89
imp 3569 911
imp 3570 89
imp 3565 3571
imp 3572 89
= 1080 820
imp 3574 89
all 3575
imp 3576 89
= 133 787
imp 3577 3578
= 1641 225
imp 3580 89
all 3581
imp 3582 89
imp 3583 1844
imp 3584 89
imp 3579 3585
imp 3586 89
imp 3505 3321
imp 3587 3588
= 956 1276
imp 3590 89
all 3591
imp 3592 89
= 425 820
imp 3593 3594
= 1662 393
imp 3596 89
all 3597
imp 3598 89
imp 3599 911
imp 3600 89
imp 3595 3601
imp 3602 89
= 1128 1276
imp 3604 89
all 3605
imp 3606 89
imp 3607 1966
= 1662 1127
imp 3609 89
all 3610
imp 3611 89
imp 3612 191
imp 3613 89
imp 3608 3614
imp 3615 89
imp 924 3616
imp 3603 3617
all 3618
= 113 1678
imp 3620 89
all 3621
imp 3622 89
= 18 1276
imp 3623 3624
= 1686 112
imp 3626 89
all 3627
imp 3628 89
imp 3629 911
imp 3630 89
imp 3625 3631
imp 3632 89
= 392 1678
imp 3634 89
all 3635
imp 3636 89
imp 3637 2483
= 1686 246
imp 3639 89
all 3640
imp 3641 89
imp 3642 191
imp 3643 89
imp 3638 3644
imp 3645 89
imp 924 3646
imp 3633 3647
all 3648
all 3649
spec 942 450 1046
spec 3650 112 3651
spec 3619 5 3652
spec 3589 1 3653
= 7 3487
imp 3655 89
all 3656
imp 3657 89
+ 3492 5
= 450 3659
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 3658 3664
imp 3665 89
imp 3577 3560
imp 3583 191
imp 3668 89
imp 3667 3669
imp 3670 89
imp 3666 3671
= 128 450
imp 3673 89
all 3674
imp 3675 89
= 128 223
imp 3677 89
all 3678
imp 3679 89
= 1080 226
imp 3681 89
all 3682
imp 3683 89
imp 1807 2064
imp 3684 3685
= 956 5
imp 3687 89
all 3688
imp 3689 89
imp 108 3690
imp 960 3691
all 3692
spec 125 112 1046
spec 3693 246 3694
spec 3686 393 3695
spec 102 112 1046
mp 3680 3696 3697
mp 3481 3698 1046
mp 3676 1046 3699
spec 3672 5 3700
mp 3477 3701 1046
mp 3573 3654 3702
mp 924 3703 1046
subst 3321 1 17 3559 3704
mp 3312 1046 3705
intro 3706
gen 3707
mp 3299 3301 3708
intro 3709
dne 3710
mp 3297 1046 3711
intro 3712
gen 3713
mp 3269 3286 3714
intro 3715
dne 3716
intro 3717
gen 3718
intro 3719
intro 3720
gen 3721
mp 3145 3267 3722
intro 3723
intro 3724
gen 3725
gen 3726
gen 3727
gen 3728
mp 974 3110 3729
intro 3730
= 1638 1
+ 17 341
+ 112 1822
= 3734 1
= 113 246
imp 3736 89
all 3737
imp 3738 89
imp 2203 747
imp 3680 3740
imp 108 2064
imp 1084 3742
all 3743
spec 125 17 1046
spec 3744 168 3745
spec 3741 112 3746
spec 102 17 1046
mp 3739 3747 3748
mp 928 3749 1046
mp 908 2082 3750
= 3734 113
mp 916 1046 1046
intro 3753
intro 3754
mp 923 1046 3755
intro 3756
dne 3757
+ 51 112
+ 3759 1
+ 17 112
= 3760 3761
imp 3762 89
all 3763
imp 3764 89
+ 1822 1
= 3766 135
imp 3767 89
all 3768
imp 3769 89
imp 3770 681
= 3766 18
imp 3772 89
all 3773
imp 3774 89
imp 3775 492
all 3776
spec 166 51 1046
spec 3777 5 3778
spec 3771 17 3779
= 392 3761
imp 3781 89
all 3782
imp 3783 89
= 3760 246
imp 3785 89
all 3786
imp 3787 89
+ 51 127
+ 3789 1
= 3790 223
imp 3791 89
all 3792
imp 3793 89
= 3790 5
imp 3795 89
all 3796
imp 3797 89
imp 2203 3798
imp 3794 3799
+ 5 17
+ 51 225
+ 3802 1
= 3803 17
imp 3804 89
all 3805
imp 3806 89
= 3803 5
imp 3808 89
all 3809
imp 3810 89
imp 108 3811
imp 3807 3812
all 3813
+ 51 17
spec 125 3815 1046
spec 3814 168 3816
spec 3800 3801 3817
= 3815 168
= 3759 1
imp 3820 3798
spec 110 3815 1046
spec 3821 168 3822
= 1 246
= 246 1
+ 17 51
= 113 2046
spec 15 17 1046
spec 3827 51 3828
+ 112 51
= 1 3830
= 3830 1
+ 17 0
s 3833
+ 112 0
s 3835
= 3836 193
add0 17
law 3838
refl 3834
law 3840
subst 3837 3833 17 3839 3841
addS 17 0
law 3843
subst 3832 3834 168 3842 3844
refl 3826
law 3846
subst 3831 3826 168 3845 3847
subst 3825 3826 3815 3829 3848
refl 168
law 3850
subst 3824 168 3815 3849 3851
mp 3819 3823 3852
mp 3788 3818 3853
= 128 3761
imp 3855 89
all 3856
imp 3857 89
= 224 225
imp 3859 89
all 3860
imp 3861 89
imp 2064 2203
imp 3862 3863
= 437 17
imp 3865 89
all 3866
imp 3867 89
imp 108 1807
imp 3868 3869
all 3870
spec 125 168 1046
spec 3871 112 3872
spec 3864 3801 3873
mp 928 3874 1046
= 112 3801
= 127 1
imp 3877 2064
spec 110 112 1046
spec 3878 3801 3879
spec 3827 5 3828
= 1 1837
refl 18
law 3883
subst 3882 18 112 3751 3884
subst 3877 18 3801 3881 3885
mp 3876 3880 3886
mp 3858 3875 3887
mp 3784 3854 3888
mp 3765 3780 3889
mp 492 3758 3890
refl 3733
law 3892
subst 3752 341 5 3891 3893
subst 3735 18 112 3751 3894
+ 51 42
= 1 3734
+ 51 25
+ 51 135
= 3899 341
spec 3827 1 3828
refl 3898
law 3902
subst 3900 25 42 3901 3903
+ 112 341
+ 51 113
= 3905 3906
+ 127 8
+ 5 128
= 3908 3909
all 3910
spec 34 17 1046
spec 3911 51 3912
spec 3907 1 3913
subst 3735 3898 3896 3904 3914
subst 3897 3733 3896 3915 3893
+ 3815 1
+ 3759 5
= 3918 1
= 3760 3906
+ 51 8
= 3766 3921
all 3922
spec 23 51 1046
spec 3923 17 3924
spec 3920 1 3925
subst 3919 3898 3896 3904 3926
= 1638 13
refl 169
law 3929
subst 3928 168 3815 3849 3930
subst 3732 3917 3896 3927 3931
subst 3732 3896 3733 3916 3932
subst 3732 3733 112 3895 3933
intro 3934
mp 929 1046 3935
mp 921 1046 1046
intro 3937
intro 3938
mp 923 1046 3939
intro 3940
dne 3941
= 5 51
imp 2088 121
spec 110 5 1046
spec 3944 51 3945
= 18 3826
+ 1 51
= 42 3948
= 17 51
imp 3949 3950
spec 2050 51 2051
spec 3951 17 3952
subst 3831 3826 3815 3829 3847
subst 3825 3815 3826 3954 3849
imp 2068 3877
imp 2064 3956
spec 214 112 1046
spec 3957 168 3958
mp 933 3959 1046
imp 3131 89
all 3961
imp 3962 89
imp 2065 3963
spec 221 112 1046
spec 3964 17 3965
mp 2044 3966 1046
mp 928 3960 3967
subst 3877 168 3826 3955 3968
mp 928 3749 3967
mp 908 2082 3970
subst 2054 112 3826 3969 3971
mp 3947 3953 3972
mp 3943 3946 3973
mp 920 3942 3974
mp 191 1046 3975
intro 3976
= 2 51
imp 3978 89
all 3979
imp 3980 89
= 113 0
imp 3982 89
all 3983
imp 3984 89
imp 97 121
imp 3985 3986
imp 108 747
imp 1002 3988
all 3989
spec 125 5 1046
spec 3990 0 3991
spec 3987 51 3992
spec 3944 0 3945
mp 911 3994 2105
mp 896 3993 3995
= 341 51
imp 3997 89
all 3998
imp 3999 89
imp 496 97
imp 3981 4001
imp 108 97
imp 891 4003
all 4004
spec 125 0 1046
spec 4005 51 4006
spec 4002 51 4007
spec 97 51 1046
mp 3981 4008 4009
= 51 51
= 51 1
imp 4012 496
spec 110 51 1046
spec 4013 51 4014
refl 51
law 4016
mp 4011 4015 4017
mp 4000 4010 4018
mp 3981 3996 4019
mp 920 3942 4020
mp 191 1046 4021
intro 4022
mp 2044 3977 4023
intro 4024
dne 4025
intro 4026
mp 934 3936 4027
intro 4028
intro 4029
intro 4030
gen 4031
gen 4032
gen 4033
gen 4034
mp 943 3731 4035
intro 4036
mp 892 1046 1046
intro 4038
intro 4039
mp 899 1046 4040
intro 4041
dne 4042
mp 891 4043 2211
= 1 3186
spec 3 1 1046
refl 2
law 4047
subst 4045 2 1 4046 4048
subst 104 2 5 4044 4049
intro 4050
gen 4051
gen 4052
mp 904 4037 4053
intro 4054
imp 539 531
spec 206 5 1046
spec 4056 1 4057
mp 200 4058 1046
imp 1028 89
all 4060
imp 4061 89
spec 4060 1 1046
intro 1046
mp 878 1046 4064
mp 117 1046 1046
intro 4066
dne 4067
intro 4068
mp 879 4065 4069
intro 4070
mp 882 4063 4071
intro 4072
mp 4062 1046 4073
intro 4074
gen 4075
mp 203 4059 4076
intro 4077
dne 4078
mp 885 1046 4079
intro 4080
+ 1 0
= 4082 5
imp 204 4083
= 0 0
imp 108 4085
imp 4086 89
imp 4084 4087
imp 4088 89
spec 883 0 1046
+ 5 0
= 4091 1
spec 214 1 1046
spec 213 5 4093
mp 204 4094 1046
mp 108 4095 1046
add0 1
law 4097
subst 4092 1 5 4096 4098
intro 4099
mp 4084 1046 4100
refl 0
law 4102
intro 4103
mp 4086 4101 4104
intro 4105
mp 4089 4090 4106
intro 4107
mp 885 1046 4108
intro 4109
mp 200 4081 4110
intro 4111
dne 4112
gen 4113
gen 4114
mp 887 4055 4115
intro 4116
imp 1060 427
all 4118
all 4119
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
all 4124
imp 1072 858
all 4126
+ 127 5
= 1 4128
imp 4129 89
all 4130
imp 4131 89
imp 219 4132
all 4133
+ 393 5
= 1 4135
imp 292 4136
imp 699 4137
all 4138
all 4139
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4134 4146
spec 871 5 1046
spec 4147 193 4148
= 25 25
spec 856 25 1046
mp 4150 4151 2075
intro 4152
intro 4153
gen 4154
mp 4127 4149 4155
imp 1144 416
all 4157
all 4158
all 4159
imp 4160 1164
imp 4161 89
imp 4162 89
imp 1140 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 1196 416
all 4175
all 4176
all 4177
imp 4178 1216
imp 4179 89
imp 4180 89
imp 1192 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 1280 416
all 4193
all 4194
all 4195
imp 4196 1300
imp 4197 89
imp 4198 89
imp 1275 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
spec 4208 1 1046
imp 398 1336
imp 1329 4212
imp 1144 4213
all 4214
all 4215
all 4216
imp 4217 1355
imp 4218 89
imp 4219 89
imp 1322 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
spec 4187 17 1046
imp 398 1407
imp 1392 4227
imp 454 4228
all 4229
all 4230
all 4231
imp 4232 1246
imp 4233 89
imp 4234 89
imp 1379 4235
imp 4236 89
spec 4223 5 1046
+ 225 0
add0 225
law 4240
+ 393 0
= 1 4242
imp 1480 4243
imp 1519 4244
+ 450 5
= 1 4246
imp 1538 4247
imp 1525 4248
all 4249
spec 4250 0 1046
spec 4245 1 4251
mp 1515 4252 1559
mp 1434 4253 1046
subst 104 4239 225 4241 4254
subst 1480 1 225 4255 1046
mp 1465 1046 4256
intro 4257
gen 4258
mp 1436 1453 4259
intro 4260
dne 4261
mp 1379 1046 4262
+ 787 246
+ 787 112
= 17 4265
+ 820 127
= 1 4267
+ 820 223
= 193 4269
imp 4268 4270
+ 1276 5
= 1 4272
+ 1276 6
= 193 4274
imp 4273 4275
all 4276
spec 375 787 1046
spec 4277 112 4278
spec 4271 17 4279
imp 1952 4268
imp 1937 4281
imp 829 4273
imp 1750 4283
all 4284
spec 4285 112 1046
spec 4282 17 4286
mp 1933 4287 1992
mp 1929 4288 1046
mp 4266 4280 4289
subst 2088 168 4264 4290 1046
subst 2709 5 4264 4291 2711
= 1 4269
imp 1633 4293
imp 1743 4294
spec 4285 246 1046
spec 4295 1 4296
mp 1737 4297 1818
mp 1586 4298 1046
subst 104 4264 5 4292 4299
subst 1633 1 5 4300 1046
mp 1617 1046 4301
intro 4302
gen 4303
mp 1588 1605 4304
intro 4305
dne 4306
intro 4307
intro 4308
intro 4309
gen 4310
gen 4311
gen 4312
mp 4232 1046 4313
mp 1245 4314 1046
intro 4315
mp 4234 4263 4316
intro 4317
mp 4237 4238 4318
intro 4319
mp 4225 4226 4320
intro 4321
mp 4189 4211 4322
intro 4323
mp 4210 1046 4324
intro 4325
gen 4326
mp 1247 1261 4327
intro 4328
dne 4329
mp 4192 1046 4330
intro 4331
gen 4332
mp 4122 1046 4333
intro 4334
dne 4335
mp 4174 1046 4336
intro 4337
gen 4338
mp 4125 4156 4339
intro 4340
dne 4341
gen 4342
gen 4343
mp 877 4117 4344
intro 4345
imp 4125 89
imp 4127 4347
imp 870 4348
all 4349
imp 370 89
all 4351
imp 4352 89
imp 2127 4353
all 4354
imp 292 4129
imp 2133 4356
all 4357
all 4358
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4355 4365
ind 870
imp 2152 855
imp 2133 4368
all 4369
all 4370
imp 4371 89
all 4372
imp 4373 89
spec 4363 0 1046
imp 2175 370
imp 2133 4376
all 4377
all 4378
spec 4372 0 1046
mp 4379 4380 2219
intro 4381
mp 4374 4375 4382
intro 4383
intro 4384
mp 4366 4367 4385
imp 263 4132
spec 4387 1 1046
mp 1072 4388 2246
intro 4389
gen 4390
mp 860 1046 4391
imp 2254 4137
all 4393
all 4394
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 292 4247
imp 1525 4402
all 4403
all 4404
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
= 1 1853
imp 4412 89
all 4413
imp 426 89
all 4415
imp 4416 89
imp 2296 4417
spec 4418 17 1046
mp 2292 4419 2302
+ 787 5
= 1 4421
imp 292 4422
imp 2307 4423
all 4424
all 4425
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
+ 820 5
= 1 4433
imp 292 4434
imp 2407 4435
all 4436
all 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 292 4273
imp 1750 4445
all 4446
all 4447
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 1254 4434
imp 2407 4455
all 4456
all 4457
imp 4458 89
all 4459
imp 4460 89
spec 4452 5 1046
spec 4459 1 1046
+ 820 17
= 1 4464
imp 2467 4465
imp 1196 4466
imp 2486 4283
all 4468
spec 4469 5 1046
spec 4467 1 4470
mp 2335 4471 1046
mp 714 4472 2675
intro 4473
mp 2335 4474 2692
mp 4422 1046 4475
intro 4476
= 5 1641
+ 820 787
= 1 4479
subst 4480 127 1 2884 1046
subst 4478 450 5 2712 4481
mp 4422 1046 4482
intro 4483
mp 2452 4477 4484
intro 4485
dne 4486
intro 4487
intro 4488
gen 4489
gen 4490
mp 4426 4463 4491
intro 4492
mp 4461 4462 4493
intro 4494
intro 4495
mp 2339 4496 2906
intro 4497
mp 1215 4498 2914
intro 4499
mp 2342 4500 1046
mp 4454 1046 4501
intro 4502
gen 4503
mp 2344 1046 4504
intro 4505
dne 4506
mp 4444 1046 4507
intro 4508
gen 4509
mp 2347 2403 4510
intro 4511
dne 4512
mp 4432 1046 4513
intro 4514
gen 4515
mp 4414 4420 4516
intro 4517
dne 4518
mp 4411 1046 4519
intro 4520
gen 4521
mp 865 1046 4522
intro 4523
dne 4524
mp 4401 1046 4525
intro 4526
gen 4527
mp 868 4392 4528
intro 4529
dne 4530
intro 4531
intro 4532
gen 4533
mp 4350 4386 4534
gen 4535
mp 872 4346 4536
intro 4537
imp 2467 89
all 4539
imp 829 89
all 4541
imp 4542 89
= 1276 285
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
imp 283 4548
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
all 4553
spec 368 393 1046
spec 4554 225 4555
spec 4543 5 4556
= 169 2454
imp 4558 89
all 4559
imp 4560 89
+ 2459 17
= 787 4562
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
imp 4561 4567
imp 4568 89
* 223 787
s 4570
= 7 4571
imp 4572 89
all 4573
imp 4574 89
* 1 4571
+ 4576 5
= 820 4577
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
imp 4575 4582
imp 4583 89
= 7 588
imp 4585 89
all 4586
imp 4587 89
+ 1384 5
= 393 4589
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
imp 4588 4594
imp 4595 89
= 169 1916
imp 4597 89
all 4598
imp 4599 89
+ 1921 17
= 450 4601
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
imp 4600 4606
imp 4607 89
= 7 1916
imp 4609 89
all 4610
imp 4611 89
+ 1921 5
= 450 4613
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
imp 4612 4618
imp 4619 89
imp 4620 104
imp 4608 4621
= 169 1939
imp 4623 89
all 4624
imp 4625 89
+ 1944 17
= 787 4627
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 4626 4632
imp 4633 89
imp 1952 104
imp 4634 4635
all 4636
spec 3438 17 3459
spec 4637 1 4638
spec 4622 5 4639
imp 4584 4620
imp 3862 4641
imp 2513 796
imp 780 4643
all 4644
spec 4645 17 1046
spec 4642 1 4646
mp 928 4647 1046
mp 2467 4648 1046
mp 4596 4640 4649
mp 1392 4650 1046
subst 4584 1 5 4651 1046
mp 4569 1046 4652
intro 4653
gen 4654
mp 4540 4557 4655
intro 4656
dne 4657
intro 4658
intro 4659
intro 4660
gen 4661
gen 4662
gen 4663
gen 4664
gen 4665
gen 4666
gen 4667
mp 854 4538 4668
intro 4669
imp 424 535
imp 496 4671
all 4672
+ 225 17
+ 4674 1
= 4675 5
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
imp 4673 4680
imp 4681 89
imp 4682 89
imp 496 4683
imp 4684 89
imp 4685 89
all 4686
+ 393 112
+ 4688 1
= 4689 5
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
imp 538 4694
imp 4695 89
imp 4696 89
imp 496 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
spec 548 113 1046
spec 4702 5 4703
= 224 1150
imp 4705 89
all 4706
imp 4707 89
+ 1155 127
= 17 4709
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
imp 4708 4714
imp 4715 89
= 169 450
imp 4717 89
all 4718
imp 4719 89
imp 4720 2364
all 4721
all 4722
imp 4723 89
imp 4716 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 796 762
imp 780 4733
all 4734
all 4735
imp 4736 89
all 4737
imp 2068 535
imp 496 4739
all 4740
imp 829 762
imp 4720 4742
all 4743
all 4744
imp 4745 89
all 4746
imp 4747 89
imp 3690 4748
imp 4741 4749
imp 496 4750
= 1100 5
imp 4752 89
all 4753
imp 4754 89
imp 2513 762
imp 699 4756
all 4757
all 4758
imp 4759 89
all 4760
imp 4761 89
imp 4755 4762
imp 538 4763
imp 496 4764
all 4765
= 1545 5
imp 4767 89
all 4768
imp 4769 89
= 1678 707
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
imp 705 4775
imp 4776 89
imp 4777 762
imp 699 4778
all 4779
all 4780
imp 4781 89
all 4782
imp 4783 89
imp 4770 4784
imp 538 4785
imp 496 4786
all 4787
all 4788
spec 775 127 1046
spec 4789 112 4790
spec 4766 17 4791
spec 4751 1 4792
mp 496 4793 1046
mp 4673 4794 1046
= 1080 4674
imp 4796 89
all 4797
imp 4798 89
= 956 4688
imp 4800 89
all 4801
imp 4802 89
imp 4693 3690
imp 4803 4804
imp 108 4755
imp 1104 4806
all 4807
spec 125 127 1046
spec 4808 4128 4809
spec 4805 1 4810
= 4128 4128
spec 4797 5 1046
refl 4128
law 4814
mp 4812 4813 4815
intro 4816
mp 4799 4811 4817
mp 4679 4818 1046
mp 2064 4795 4819
= 437 1202
imp 4821 89
all 4822
imp 4823 89
+ 1207 225
= 17 4825
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
imp 4824 4830
imp 4831 89
imp 2513 292
imp 2335 4833
all 4834
all 4835
imp 4836 89
imp 4832 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
* 226 112
s 4846
= 224 4847
imp 4848 89
all 4849
imp 4850 89
* 1 4847
+ 4852 127
= 5 4853
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
imp 4851 4858
imp 4859 89
= 127 1531
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 1529 4865
imp 4866 89
= 112 1531
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
imp 1529 4872
imp 4873 89
imp 4867 4874
imp 4720 4875
all 4876
all 4877
imp 4878 89
imp 4860 4879
imp 4880 89
imp 4881 89
all 4882
imp 2068 620
imp 496 4884
all 4885
imp 3025 685
imp 496 4887
all 4888
* 1127 127
s 4890
= 169 4891
imp 4892 89
all 4893
imp 4894 89
* 1 4891
+ 4896 17
= 5 4897
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
imp 4895 4902
imp 4903 89
= 225 707
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
imp 705 4909
imp 4910 89
imp 4911 721
imp 2335 4912
all 4913
all 4914
imp 4915 89
imp 4904 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 531 4921
imp 4889 4922
imp 681 4923
imp 531 576
imp 496 4925
all 4926
= 5 1385
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
imp 1383 4932
imp 4933 89
= 393 789
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
imp 786 4939
imp 4940 89
= 112 789
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
imp 786 4946
imp 4947 89
imp 4941 4948
imp 699 4949
all 4950
all 4951
imp 4952 89
imp 4934 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 424 4958
imp 4927 4959
imp 572 4960
all 4961
spec 737 1 1046
spec 736 5 4963
spec 4962 112 4964
spec 4924 17 4965
mp 492 4966 1046
mp 4886 4967 1046
= 4689 17
imp 4969 89
all 4970
imp 4971 89
= 113 4688
imp 4973 89
all 4974
imp 4975 89
+ 450 127
= 128 4977
imp 4978 89
all 4979
imp 4980 89
+ 4977 1
= 4982 5
imp 4983 89
all 4984
imp 4985 89
imp 4986 747
imp 4981 4987
spec 3744 4674 3745
spec 4988 5 4989
+ 17 225
= 4991 4674
spec 4974 225 1046
spec 3827 225 3828
mp 4992 4993 4994
intro 4995
mp 4976 4990 4996
mp 4972 4997 1046
mp 117 4968 4998
= 1128 1286
imp 5000 89
all 5001
imp 5002 89
+ 1291 393
= 17 5004
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
imp 5003 5009
imp 5010 89
imp 2539 292
imp 2351 5012
all 5013
all 5014
imp 5015 89
imp 5011 5016
imp 5017 89
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
spec 5022 1 1046
imp 829 4874
imp 4720 5026
all 5027
all 5028
imp 5029 89
imp 4860 5030
imp 5031 89
spec 4840 17 1046
mp 4860 1046 1046
= 225 2833
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
imp 2832 5039
imp 5040 89
= 127 2833
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
imp 2832 5046
imp 5047 89
imp 5041 5048
imp 1144 5049
= 225 789
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
imp 786 5055
imp 5056 89
imp 4941 5057
imp 2351 5058
all 5059
spec 5060 5 1046
spec 5050 1 5061
mp 4720 5062 1046
* 246 820
s 5064
= 7 5065
imp 5066 89
all 5067
imp 5068 89
* 1 5065
+ 5070 5
= 1276 5071
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
imp 5069 5076
imp 5077 89
imp 5078 5041
imp 1144 5079
imp 2539 4941
imp 2351 5081
all 5082
spec 5083 5 1046
spec 5080 1 5084
mp 4720 5085 1046
mp 829 5086 1046
mp 4867 5063 5087
intro 5088
intro 5089
gen 5090
gen 5091
mp 5029 5034 5092
intro 5093
mp 5032 5033 5094
intro 5095
mp 4842 5025 5096
intro 5097
intro 5098
mp 4878 1046 1046
intro 5100
intro 5101
mp 4880 1046 5102
intro 5103
dne 5104
mp 4878 5099 5105
intro 5106
intro 5034
intro 5108
mp 4880 1046 5109
intro 5110
dne 5111
mp 4860 5107 5112
intro 5113
mp 4881 5114 1046
mp 5024 1046 5115
intro 5116
gen 5117
mp 4883 4999 5118
intro 5119
dne 5120
mp 4845 1046 5121
intro 5122
gen 5123
mp 4738 4820 5124
intro 5125
dne 5126
intro 5127
mp 4679 1046 1046
intro 5129
intro 5130
mp 4681 1046 5131
intro 5132
dne 5133
mp 4679 5128 5134
intro 5135
mp 4673 1046 1046
intro 5137
intro 5138
mp 4681 1046 5139
intro 5140
dne 5141
mp 4673 5136 5142
intro 5143
mp 4682 1046 1046
intro 5145
intro 5146
mp 4684 1046 5147
intro 5148
dne 5149
mp 4682 5144 5150
intro 5151
mp 496 1046 1046
intro 5153
intro 5154
mp 4684 1046 5155
intro 5156
dne 5157
mp 496 5152 5158
intro 5159
mp 4685 5160 1046
mp 4732 1046 5161
intro 5162
gen 5163
mp 4687 4704 5164
intro 5165
dne 5166
gen 5167
gen 5168
gen 5169
gen 5170
mp 813 4670 5171
intro 5172
= 169 127
imp 5174 89
all 5175
imp 5176 89
imp 796 4874
imp 5177 5178
all 5179
all 5180
imp 5181 89
all 5182
imp 5183 89
imp 531 5184
all 5185
= 25 17
imp 5187 89
all 5188
imp 5189 89
spec 5185 5 1046
spec 92 5 1046
mp 5190 5191 5192
intro 5193
= 169 223
imp 5195 89
all 5196
imp 5197 89
imp 5198 5178
all 5199
all 5200
imp 5201 89
all 5202
imp 5203 89
imp 627 5204
imp 5185 5205
all 5206
imp 2133 763
all 5208
all 5209
imp 5210 89
all 5211
imp 5212 89
imp 891 5213
ind 5185
imp 1538 2152
imp 2133 5216
all 5217
all 5218
spec 5211 0 1046
mp 5219 5220 2219
intro 5221
intro 5222
mp 5214 5215 5223
mp 531 1046 1046
imp 829 721
imp 1060 5226
all 5227
all 5228
imp 5229 89
all 5230
imp 5231 89
imp 2840 89
all 5233
spec 1591 5 1604
imp 2513 4948
imp 2254 5236
all 5237
all 5238
imp 5239 89
all 5240
imp 5241 89
= 5 3470
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
imp 3468 5247
imp 5248 89
imp 5057 4948
imp 780 5250
all 5251
all 5252
imp 5253 89
imp 5249 5254
imp 5255 89
imp 5256 89
all 5257
= 341 225
imp 5259 89
all 5260
imp 5261 89
= 59 393
imp 5263 89
all 5264
imp 5265 89
imp 2068 5266
imp 496 5267
all 5268
= 169 3487
imp 5270 89
all 5271
imp 5272 89
+ 3492 17
= 5 5274
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
imp 5273 5279
imp 5280 89
= 393 822
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
imp 819 5286
imp 5287 89
= 112 822
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
imp 819 5293
imp 5294 89
imp 5288 5295
imp 4720 5296
all 5297
all 5298
imp 5299 89
imp 5281 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 2068 5305
imp 5269 5306
imp 5262 5307
= 341 393
imp 5309 89
all 5310
imp 5311 89
= 59 450
imp 5313 89
all 5314
imp 5315 89
imp 531 5316
imp 496 5317
all 5318
= 5 4562
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
imp 4561 5324
imp 5325 89
= 450 2506
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
imp 2504 5331
imp 5332 89
= 112 2506
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
imp 2504 5338
imp 5339 89
imp 5333 5340
imp 699 5341
all 5342
all 5343
imp 5344 89
imp 5326 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 3025 5350
imp 5319 5351
imp 5312 5352
all 5353
= 787 707
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
imp 705 5359
imp 5360 89
imp 5361 721
imp 699 5362
all 5363
all 5364
imp 5365 89
imp 695 5366
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
imp 531 5371
imp 688 5372
imp 681 5373
all 5374
all 5375
spec 737 5 1046
spec 5376 112 5377
spec 5354 17 5378
spec 5308 1 5379
mp 572 5380 1046
imp 3034 5266
imp 496 5382
spec 5383 1 1046
mp 496 5384 1046
= 128 393
imp 5386 89
all 5387
imp 5388 89
imp 2064 108
imp 1078 5390
spec 125 1 1046
spec 124 112 5392
spec 5391 225 5393
mp 424 5394 1046
mp 5389 5395 1046
mp 3025 5385 5396
intro 5397
intro 5398
gen 5399
mp 579 5381 5400
= 1100 127
imp 5402 89
all 5403
imp 5404 89
imp 4770 108
imp 1542 5406
spec 124 393 5392
spec 5407 112 5408
* 223 450
s 5410
= 7 5411
imp 5412 89
all 5413
imp 5414 89
* 1 5411
+ 5416 5
= 787 5417
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
imp 5415 5422
imp 5423 89
imp 2312 89
all 5425
imp 5426 89
imp 5424 5427
imp 2412 89
all 5429
imp 5430 89
imp 829 5431
all 5432
imp 4550 2698
all 5434
all 5435
spec 742 393 1046
spec 5436 225 5437
spec 5433 17 5438
spec 5428 1 5439
mp 2840 5440 1046
mp 3034 5409 5441
mp 5405 5442 1046
mp 424 5401 5443
imp 2539 5295
imp 1525 5445
all 5446
all 5447
imp 5448 89
all 5449
imp 5450 89
spec 5449 1 1046
= 5 225
imp 5453 89
= 393 3427
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
imp 3426 5459
imp 5460 89
= 127 3427
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
imp 3426 5466
imp 5467 89
imp 5461 5468
imp 454 5469
= 225 2506
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
imp 2504 5475
imp 5476 89
imp 5333 5477
imp 2335 5478
all 5479
spec 5480 5 1046
spec 5470 1 5481
mp 780 5482 1046
* 246 1276
s 5484
= 7 5485
imp 5486 89
all 5487
imp 5488 89
* 1 5485
+ 5490 5
= 1678 5491
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
imp 5489 5496
imp 5497 89
imp 5498 5461
imp 454 5499
imp 2562 5333
imp 2335 5501
all 5502
spec 5503 5 1046
spec 5500 1 5504
mp 780 5505 1046
mp 2513 5506 1046
mp 5057 5483 5507
intro 5508
spec 2680 225 2681
spec 2687 225 2688
mp 2254 5511 1046
mp 953 5510 5512
mp 5454 5513 1046
mp 780 5509 5514
mp 4948 1046 5515
intro 5516
* 6 787
s 5518
= 169 5519
imp 5520 89
all 5521
imp 5522 89
* 1 5519
+ 5524 17
= 127 5525
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
imp 5523 5530
imp 5531 89
subst 2709 5 225 1046 2711
* 1127 820
s 5534
= 7 5535
imp 5536 89
all 5537
imp 5538 89
* 1 5535
+ 5540 5
= 1276 5541
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
imp 5539 5546
imp 5547 89
* 1179 787
s 5549
= 7 5550
imp 5551 89
all 5552
imp 5553 89
* 1 5550
+ 5555 5
= 127 5556
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
imp 5554 5561
imp 5562 89
= 224 5535
imp 5564 89
all 5565
imp 5566 89
+ 5540 127
= 1276 5568
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 5567 5573
imp 5574 89
* 1179 1276
s 5576
= 437 5577
imp 5578 89
all 5579
imp 5580 89
* 1 5577
+ 5582 225
= 1678 5583
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
imp 5581 5588
imp 5589 89
= 7 5577
imp 5591 89
all 5592
imp 5593 89
+ 5582 5
= 1678 5595
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
imp 5594 5600
imp 5601 89
imp 5602 3877
imp 5590 5603
* 1262 1678
s 5605
= 169 5606
imp 5607 89
all 5608
imp 5609 89
* 1 5606
+ 5611 17
= 1703 5612
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
imp 5610 5617
imp 5618 89
= 7 5606
imp 5620 89
all 5621
imp 5622 89
+ 5611 5
= 1703 5624
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
imp 5623 5629
imp 5630 89
imp 5631 104
imp 5619 5632
all 5633
* 246 1703
s 5635
= 169 5636
imp 5637 89
all 5638
imp 5639 89
* 1 5636
+ 5641 17
= 2578 5642
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 5640 5647
imp 5648 89
= 7 5636
imp 5650 89
all 5651
imp 5652 89
+ 5641 5
= 2578 5654
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
imp 5653 5659
imp 5660 89
imp 5661 104
imp 5649 5662
all 5663
all 5664
= 2618 314
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
imp 312 5670
imp 5671 89
= 2618 326
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
imp 325 5677
imp 5678 89
imp 5679 104
imp 5672 5680
all 5681
all 5682
all 5683
spec 339 820 1046
spec 5684 787 5685
spec 5665 225 5686
spec 5634 112 5687
spec 5604 1 5688
mp 5575 5689 1046
mp 5548 5690 1046
subst 5563 112 1 5691 1046
intro 5692
* 6 1276
s 5694
= 169 5695
imp 5696 89
all 5697
imp 5698 89
* 1 5695
+ 5700 17
= 1678 5701
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
imp 5699 5706
imp 5707 89
refl 225
law 5709
subst 1508 225 5 5533 5710
subst 5708 5 225 5711 1046
mp 5548 5693 5712
subst 5532 225 5 5533 5713
mp 4948 1046 5714
intro 5715
mp 5454 5517 5716
intro 5717
dne 5718
intro 5719
intro 5720
gen 5721
gen 5722
mp 5239 5452 5723
intro 5724
intro 5725
mp 5253 1046 1046
intro 5727
intro 5728
mp 5255 1046 5729
intro 5730
dne 5731
mp 5253 5726 5732
intro 5733
mp 5249 1046 1046
intro 5735
intro 5736
mp 5255 1046 5737
intro 5738
dne 5739
mp 5249 5734 5740
intro 5741
mp 5256 5742 1046
mp 5451 1046 5743
intro 5744
gen 5745
mp 5258 5444 5746
intro 5747
dne 5748
mp 5242 1046 5749
intro 5750
gen 5751
mp 5234 5235 5752
intro 5753
dne 5754
mp 5232 1046 5755
intro 5756
gen 5757
mp 5183 5225 5758
intro 5759
dne 5760
intro 5761
imp 186 108
imp 2231 5763
spec 124 193 5392
spec 5764 17 5765
spec 102 1 1046
mp 102 5766 5767
mp 627 5768 1046
mp 531 5762 5769
intro 5770
intro 5771
gen 5772
mp 5207 5224 5773
mp 5186 5194 5774
intro 5775
intro 5776
intro 5777
gen 5778
gen 5779
gen 5780
gen 5781
mp 776 5173 5782
intro 5783
mp 289 1046 1046
intro 5785
intro 5786
mp 291 1046 5787
intro 5788
dne 5789
+ 5 284
= 5791 127
spec 1076 284 1046
* 5 308
+ 17 5794
= 5795 1
= 1 225
refl 127
law 5798
subst 5797 127 285 1046 5799
= 25 42
spec 15 5 1046
spec 5801 284 5802
subst 5796 285 127 5800 5803
mp 5792 5793 5804
intro 5805
mp 1078 1046 5806
intro 5807
gen 5808
mp 288 5790 5809
intro 5810
dne 5811
intro 5812
gen 5813
gen 5814
gen 5815
gen 5816
mp 743 5784 5817
intro 5818
* 6 225
s 5820
* 5821 1
* 3464 17
s 5823
= 5822 5824
imp 5825 89
all 5826
imp 5827 89
imp 3114 5828
all 5829
imp 5830 89
all 5831
imp 204 576
imp 496 5833
all 5834
* 6 393
s 5836
* 5837 1
* 2815 17
s 5839
= 5838 5840
imp 5841 89
all 5842
imp 5843 89
imp 627 5844
all 5845
imp 5846 89
all 5847
imp 5848 89
imp 5835 5849
imp 572 5850
spec 644 17 1046
spec 5851 5 5852
mp 681 5853 1046
mp 688 5854 1046
= 392 3464
imp 5856 89
all 5857
imp 5858 89
+ 3469 112
= 5 5860
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
imp 5859 5865
imp 5866 89
imp 796 4948
imp 780 5868
all 5869
all 5870
imp 5871 89
imp 5867 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
* 308 5
s 5878
* 307 225
+ 5880 17
* 5879 5881
+ 225 5882
= 5883 314
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
imp 312 5888
imp 5889 89
* 3487 112
s 5891
* 3486 450
+ 5893 127
* 5892 5894
+ 450 5895
= 5896 707
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
imp 705 5901
imp 5902 89
imp 714 5903
imp 699 5904
all 5905
all 5906
imp 5907 89
imp 5890 5908
imp 5909 89
s 293
* 278 127
+ 5912 5
* 5911 5913
+ 127 5914
spec 5875 5915 1046
= 25 307
imp 5917 89
all 5918
imp 5919 89
imp 121 2686
spec 175 5 1046
spec 5921 278 5922
= 128 307
imp 5924 89
all 5925
imp 5926 89
= 113 225
imp 5928 89
all 5929
imp 5930 89
imp 2064 121
imp 5931 5932
spec 3990 112 3991
spec 5933 278 5934
mp 997 5935 1046
+ 1466 1
= 5937 307
imp 5938 89
all 5939
imp 5940 89
= 128 1466
imp 5942 89
all 5943
imp 5944 89
= 1080 3219
imp 5946 89
all 5947
imp 5948 89
+ 3219 1
= 5950 5
imp 5951 89
all 5952
imp 5953 89
imp 5954 2064
imp 5949 5955
spec 3693 1420 3694
spec 5956 278 5957
= 112 1420
spec 3878 1420 3879
= 1 1466
spec 56 112 1046
refl 1420
law 5963
subst 5961 1420 112 5962 5964
mp 5959 5960 5965
mp 5945 5958 5966
= 341 246
imp 5968 89
all 5969
imp 5970 89
= 341 223
imp 5972 89
all 5973
imp 5974 89
= 5950 231
imp 5976 89
all 5977
imp 5978 89
imp 2064 5979
imp 5975 5980
+ 1365 1
= 5982 1149
imp 5983 89
all 5984
imp 5985 89
imp 108 5986
imp 1515 5987
all 5988
= 5982 148
imp 5990 89
all 5991
imp 5992 89
imp 108 5993
imp 681 5994
all 5995
all 5996
spec 157 51 1046
spec 5997 168 5998
spec 5989 112 5999
spec 5981 112 6000
spec 345 17 1046
mp 5971 6001 6002
mp 2993 6003 3055
mp 5941 5967 6004
mp 5927 5936 6005
mp 5920 5923 6006
mp 312 1046 6007
* 1 5913
+ 6009 127
* 6010 279
+ 6011 5
= 5915 6012
spec 5885 6010 1046
s 659
* 6015 5881
+ 225 6016
* 1 5881
+ 6018 225
* 6019 308
+ 6020 17
= 6017 6021
* 3464 1
s 6023
* 3463 393
+ 6025 5
* 6024 6026
+ 393 6027
* 1 6026
+ 6029 393
* 6030 3464
+ 6031 5
= 6028 6032
all 6033
* 3487 1
s 6035
* 3486 17
+ 6037 5
* 6036 6038
+ 17 6039
* 1 6038
+ 6041 17
* 6042 3487
+ 6043 5
= 6040 6044
all 6045
all 6046
spec 657 278 1046
spec 6047 127 6048
spec 6034 5 6049
spec 6022 1 6050
mp 6013 6014 6051
intro 6052
mp 5887 6008 6053
intro 6054
mp 5890 1046 6055
* 701 1
= 6057 5895
imp 6058 89
all 6059
imp 6060 89
* 2454 1
= 6062 5
imp 6063 89
all 6064
imp 6065 89
= 4421 4562
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
imp 4561 6071
imp 6072 89
imp 6066 6073
imp 4569 6074
+ 6025 112
* 5824 6076
= 169 4571
imp 6078 89
all 6079
imp 6080 89
+ 4576 17
= 820 6082
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
imp 6081 6087
imp 6088 89
* 4571 1
= 6090 5
imp 6091 89
all 6092
imp 6093 89
= 4433 6082
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 6081 6099
imp 6100 89
imp 6094 6101
imp 6089 6102
all 6103
= 169 5065
imp 6105 89
all 6106
imp 6107 89
+ 5070 17
= 1276 6109
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
imp 6108 6114
imp 6115 89
* 5065 1
= 6117 5
imp 6118 89
all 6119
imp 6120 89
= 4272 6109
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
imp 6108 6126
imp 6127 89
imp 6121 6128
imp 6116 6129
all 6130
all 6131
= 1678 314
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
imp 312 6137
imp 6138 89
+ 1678 5
= 6140 314
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
imp 312 6145
imp 6146 89
imp 663 6147
imp 6139 6148
all 6149
all 6150
all 6151
spec 676 393 1046
spec 6152 225 6153
spec 6132 5 6154
spec 6104 1 6155
spec 6075 6077 6156
mp 714 6157 1046
= 6057 5892
imp 6159 89
all 6160
imp 6161 89
* 3514 127
s 6163
= 6062 6164
imp 6165 89
all 6166
imp 6167 89
* 6164 5
= 6062 6169
imp 6170 89
all 6171
imp 6172 89
imp 6168 6173
= 6090 17
imp 6175 89
all 6176
imp 6177 89
= 6090 69
imp 6179 89
all 6180
imp 6181 89
imp 6178 6182
all 6183
spec 516 5821 1046
spec 6184 5824 6185
spec 6174 6076 6186
= 7 393
imp 6188 89
all 6189
imp 6190 89
* 6 450
s 6192
* 6193 1
= 6194 6164
imp 6195 89
all 6196
imp 6197 89
imp 6191 6198
spec 6199 5 1046
mp 699 6200 1046
mp 6162 6187 6201
mp 6061 6158 6202
intro 6203
intro 6204
gen 6205
gen 6206
mp 5907 6056 6207
intro 6208
mp 5910 5916 6209
intro 6210
mp 5877 1046 6211
intro 6212
gen 6213
mp 5832 5855 6214
intro 6215
dne 6216
intro 6217
intro 6218
intro 6219
gen 6220
gen 6221
gen 6222
gen 6223
mp 738 5819 6224
intro 6225
mp 312 1046 1046
intro 6227
intro 6228
mp 320 1046 6229
intro 6230
dne 6231
mp 312 1046 6232
mp 318 1046 1046
intro 6234
intro 6235
mp 320 1046 6236
intro 6237
dne 6238
+ 393 17
= 6240 5860
imp 6241 89
all 6242
imp 6243 89
= 6023 17
imp 6245 89
all 6246
+ 450 112
+ 3492 127
= 6248 6249
imp 6250 89
all 6251
imp 6252 89
* 8 3464
+ 6254 112
= 6240 6255
spec 6251 8 1046
* 18 3487
+ 6258 127
= 2046 6259
* 5 3464
+ 6261 112
= 1 450
refl 393
law 6264
subst 6263 393 6262 1046 6265
* 17 3487
+ 6267 127
+ 6268 1
= 6269 6259
= 1 112
* 3487 5
= 1 6272
refl 6023
law 6274
subst 6273 6023 17 1046 6275
refl 17
law 6277
subst 6271 17 6023 6276 6278
+ 6268 6272
= 6280 1
* 127 225
* 1 6282
* 1 225
* 5 6282
* 5 225
+ 6286 112
+ 6285 6287
+ 5 6288
+ 6284 6289
+ 6283 6290
+ 1 6291
= 1 6259
= 6259 1
+ 6285 6286
+ 5 6295
+ 6284 6296
+ 6283 6297
+ 1 6298
+ 6299 112
* 225 393
* 5 6301
* 5 393
* 17 6301
* 17 393
+ 6304 6305
+ 17 6306
+ 6303 6307
+ 6302 6308
+ 5 6309
+ 6310 127
= 6311 1
+ 6298 112
+ 1 6313
+ 6309 127
+ 5 6315
= 6316 8
= 6315 1
+ 6297 112
+ 6283 6319
+ 6308 127
+ 6302 6321
+ 6302 1
= 6322 6323
= 6321 1
+ 6296 112
+ 6284 6326
+ 6307 127
+ 6303 6328
+ 6303 1
= 6329 6330
= 6328 1
+ 6295 112
+ 5 6333
+ 6306 127
+ 17 6335
= 6336 25
+ 6306 1
+ 6305 1
+ 6304 6339
= 6338 6340
* 393 450
* 112 6342
+ 6343 5
+ 6344 1
+ 6343 8
= 6345 6346
all 6347
spec 23 6285 1046
spec 6348 6286 6349
spec 6341 112 6350
refl 6334
law 6352
subst 6337 6333 6288 6351 6353
+ 6307 1
+ 17 6338
= 6355 6356
+ 112 8
= 159 6358
all 6359
spec 23 5 1046
spec 6360 6295 6361
spec 6357 112 6362
subst 6332 6334 6289 6354 6363
refl 6327
law 6365
subst 6331 6326 6289 6364 6366
+ 6308 1
+ 6303 6355
= 6368 6369
* 17 450
+ 6371 5
+ 6372 1
+ 6371 8
= 6373 6374
all 6375
spec 23 6284 1046
spec 6376 6296 6377
spec 6370 112 6378
subst 6325 6327 6290 6367 6379
refl 6320
law 6381
subst 6324 6319 6290 6380 6382
+ 6309 1
+ 6302 6368
= 6384 6385
* 17 6342
+ 6387 5
+ 6388 1
+ 6387 8
= 6389 6390
all 6391
spec 23 6283 1046
spec 6392 6297 6393
spec 6386 112 6394
subst 6318 6320 6291 6383 6395
refl 6314
law 6397
subst 6317 6313 6291 6396 6398
+ 6310 1
+ 5 6384
= 6400 6401
spec 23 1 1046
spec 22 6298 6403
spec 6402 112 6404
subst 6312 6314 6292 6399 6405
+ 1 127
= 6259 6407
= 6258 1
+ 6282 225
+ 51 6410
* 13 6411
+ 6301 393
+ 51 6413
* 3801 6414
= 6415 1
+ 6283 6284
+ 1 6417
+ 6418 6296
+ 6302 6303
+ 5 6420
+ 6421 6307
= 6422 1
+ 6417 6296
+ 1 6424
+ 6420 6307
+ 5 6426
= 6427 8
+ 6420 1
+ 6302 6330
= 6429 6430
spec 6392 6284 6393
spec 6431 6296 6432
refl 6425
law 6434
subst 6428 6424 6298 6433 6435
+ 6421 1
+ 5 6429
= 6437 6438
spec 22 6417 6403
spec 6439 6296 6440
subst 6423 6425 6299 6436 6441
* 1 6411
* 5 6411
+ 6443 6444
* 5 6414
* 17 6414
+ 6446 6447
= 6448 1
+ 6418 6444
+ 6421 6447
= 6451 6437
= 6447 1
* 5 51
* 5 6410
+ 6454 6455
* 17 51
* 17 6413
+ 6457 6458
= 6459 1
+ 5 6455
+ 17 6458
= 6462 25
+ 6301 1
* 17 6464
+ 6304 70
= 6465 6466
* 112 8
+ 148 505
= 6468 6469
all 6470
spec 74 5 1046
spec 6471 6282 6472
spec 6467 225 6473
refl 6461
law 6475
subst 6463 6455 6295 6474 6476
+ 1 6458
= 6459 6478
spec 53 5 1046
refl 6456
law 6481
subst 6479 6454 5 6480 6482
subst 6460 6461 6296 6477 6483
* 17 341
+ 6457 70
= 6485 6486
spec 6471 51 6472
spec 6487 6410 6488
subst 6453 6456 6296 6484 6489
refl 6450
law 6491
subst 6452 6444 6296 6490 6492
+ 1 6447
= 6448 6494
= 6446 1
* 1 6410
+ 52 6497
* 5 6413
+ 6454 6499
= 6500 1
+ 1 6497
+ 5 6499
= 6503 8
* 5 6464
+ 6302 59
= 6505 6506
spec 74 1 1046
spec 73 6282 6508
spec 6507 225 6509
refl 6502
law 6511
subst 6504 6497 6417 6510 6512
+ 1 6499
= 6500 6514
spec 53 1 1046
refl 6498
law 6517
subst 6515 52 1 6516 6518
subst 6501 6502 6418 6513 6519
* 5 341
+ 6454 59
= 6521 6522
spec 73 51 6508
spec 6523 6410 6524
subst 6496 6498 6418 6520 6525
refl 6445
law 6527
subst 6495 6443 6418 6526 6528
subst 6449 6450 6419 6493 6529
* 3801 1
+ 59 70
= 6531 6532
spec 80 1 1046
spec 79 5 6534
spec 6533 6411 6535
subst 6416 6445 6419 6530 6536
subst 6416 6419 6299 6442 6537
* 13 3464
* 3801 3487
= 6540 6531
= 3487 1
+ 6410 51
+ 6413 51
= 6544 1
+ 6282 3802
+ 6301 341
+ 51 6464
= 6547 6548
+ 6342 8
+ 6342 1
+ 5 6551
= 6550 6552
all 6553
spec 34 6282 1046
spec 6554 51 6555
spec 6549 225 6556
+ 225 51
+ 6282 6558
+ 393 51
+ 6301 6560
= 6561 6464
+ 1 393
= 956 6563
spec 15 225 1046
spec 6564 51 6565
refl 6559
law 6567
subst 6562 6558 3802 6566 6568
+ 6413 1
+ 6301 956
= 6570 6571
+ 6342 5
+ 6573 1
= 6574 6550
all 6575
spec 23 6282 1046
spec 6576 225 6577
spec 6572 51 6578
subst 6545 6559 6546 6569 6579
subst 6545 6546 6411 6557 6580
s 6410
= 1 6544
+ 6410 0
s 6584
+ 6413 0
s 6586
= 6587 193
add0 6410
law 6589
refl 6585
law 6591
subst 6588 6584 6410 6590 6592
addS 6410 0
law 6594
subst 6545 6585 6582 6593 6595
refl 6543
law 6597
subst 6583 6543 6582 6596 6598
= 3487 193
= 3486 1
* 3789 225
* 3802 393
= 6603 1
+ 225 6282
spec 6564 6282 6565
+ 3219 6282
* 51 393
+ 6608 6301
+ 1 6301
= 6609 6610
spec 56 225 1046
refl 6607
law 6613
subst 6611 3219 225 6612 6614
* 3802 1
* 225 1
+ 55 6617
= 6616 6618
* 1822 1
+ 55 59
= 6620 6621
all 6622
spec 80 51 1046
spec 6623 127 6624
spec 6619 225 6625
subst 6604 6607 6605 6615 6626
subst 6604 6605 6410 6606 6627
* 1 393
= 3486 6629
= 226 1
+ 127 51
+ 1 225
= 1080 6633
spec 15 127 1046
spec 6634 51 6635
= 1 6558
= 6558 1
+ 127 0
s 6639
s 4239
= 6641 193
add0 127
law 6643
refl 6640
law 6645
subst 6642 6639 127 6644 6646
addS 127 0
law 6648
subst 6638 6640 223 6647 6649
refl 6632
law 6651
subst 6637 6632 223 6650 6652
subst 6631 6632 3789 6636 6653
refl 3463
law 6655
subst 6630 223 3789 6654 6656
subst 6601 6602 6410 6628 6657
refl 3464
law 6659
subst 6600 3463 6410 6658 6660
subst 6542 6582 6543 6599 6661
subst 6542 6543 6411 6581 6662
refl 6539
law 6664
subst 6541 3464 6411 6663 6665
= 6258 3492
spec 5801 1 5802
refl 6254
law 6669
subst 6667 8 13 6668 6670
subst 6409 6539 6412 6666 6671
subst 6409 6412 6299 6538 6672
refl 6255
law 6674
subst 6408 6254 6299 6673 6675
subst 6294 6300 6292 6406 6676
subst 6293 6255 6292 6677 6675
+ 6289 6418
+ 6305 127
+ 6304 6680
+ 17 6681
+ 6682 6421
= 6683 1
+ 6284 6288
+ 6283 6685
+ 1 6686
+ 5 6687
+ 6303 6681
+ 6302 6689
+ 5 6690
+ 17 6691
= 6692 1
+ 5 6686
+ 1 6694
+ 17 6690
+ 5 6696
= 6697 8
= 6696 1
+ 5 6685
+ 6283 6700
+ 17 6689
+ 6302 6702
= 6703 6323
+ 17 6330
+ 6303 25
= 6705 6706
+ 5 113
= 6358 6708
all 6709
spec 34 5 1046
spec 6710 6284 6711
spec 6707 6288 6712
refl 6701
law 6714
subst 6704 6700 6290 6713 6715
+ 17 6323
+ 6302 25
= 6717 6718
spec 6710 6283 6711
spec 6719 6685 6720
subst 6699 6701 6291 6716 6721
refl 6695
law 6723
subst 6698 6694 6291 6722 6724
spec 6710 1 6711
spec 32 6686 6726
subst 6693 6695 6292 6725 6727
+ 6288 6418
+ 5 6729
+ 6681 6421
+ 17 6731
= 6732 25
= 6731 1
+ 6284 6287
+ 6283 6735
+ 1 6736
+ 6285 6737
+ 6303 6680
+ 6302 6739
+ 5 6740
+ 6304 6741
= 6742 1
+ 6285 6736
+ 1 6744
+ 6304 6740
+ 5 6746
= 6747 8
= 6746 1
+ 6285 6735
+ 6283 6750
+ 6304 6739
+ 6302 6752
= 6753 6323
+ 6304 6330
+ 6304 1
+ 6303 6756
= 6755 6757
+ 6343 1
+ 5 6759
= 6346 6760
all 6761
spec 34 6285 1046
spec 6762 6284 6763
spec 6758 6287 6764
refl 6751
law 6766
subst 6754 6750 6685 6765 6767
+ 6304 6323
+ 6302 6756
= 6769 6770
spec 6762 6283 6763
spec 6771 6735 6772
subst 6749 6751 6686 6768 6773
refl 6745
law 6775
subst 6748 6744 6686 6774 6776
+ 6304 8
+ 5 6756
= 6778 6779
spec 6762 1 6763
spec 6780 6736 6781
subst 6743 6745 6687 6777 6782
+ 6287 6418
+ 6285 6784
+ 6680 6421
+ 6304 6786
= 6787 6756
= 6786 1
+ 6284 112
+ 6283 6790
+ 1 6791
+ 6286 6792
+ 6303 127
+ 6302 6794
+ 5 6795
+ 6305 6796
= 6797 1
+ 6286 6791
+ 1 6799
+ 6305 6795
+ 5 6801
= 6802 8
= 6801 1
+ 6286 6790
+ 6283 6805
+ 6305 6794
+ 6302 6807
= 6808 6323
+ 6305 6330
+ 6303 6339
= 6810 6811
* 112 450
+ 6813 8
+ 6813 1
+ 5 6815
= 6814 6816
all 6817
spec 34 6286 1046
spec 6818 6284 6819
spec 6812 112 6820
refl 6806
law 6822
subst 6809 6805 6735 6821 6823
+ 6305 6323
+ 6302 6339
= 6825 6826
spec 6818 6283 6819
spec 6827 6790 6828
subst 6804 6806 6736 6824 6829
refl 6800
law 6831
subst 6803 6799 6736 6830 6832
+ 6305 8
+ 5 6339
= 6834 6835
spec 6818 1 6819
spec 6836 6791 6837
subst 6798 6800 6737 6833 6838
+ 112 6418
+ 6286 6840
+ 127 6421
+ 6305 6842
= 6843 6339
= 6842 1
+ 112 6417
+ 1 6846
+ 127 6420
+ 5 6848
= 6849 8
= 6848 1
+ 112 6284
+ 6283 6852
+ 127 6303
+ 6302 6854
= 6855 6323
= 128 6407
spec 15 112 1046
spec 6857 6284 6858
refl 6853
law 6860
subst 6856 6852 6790 6859 6861
+ 127 6323
+ 6302 128
= 6863 6864
+ 225 8
+ 5 1080
= 6866 6867
all 6868
spec 34 112 1046
spec 6869 6283 6870
spec 6865 6284 6871
subst 6851 6853 6791 6862 6872
refl 6847
law 6874
subst 6850 6846 6791 6873 6875
spec 6869 1 6870
spec 3910 6417 6877
subst 6845 6847 6792 6876 6878
refl 6841
law 6880
subst 6844 6840 6792 6879 6881
+ 6680 1
+ 6305 128
= 6883 6884
+ 6813 5
+ 6886 1
= 6887 6814
all 6888
spec 23 6286 1046
spec 6889 112 6890
spec 6885 6418 6891
subst 6789 6841 6793 6882 6892
subst 6789 6793 6737 6839 6893
refl 6785
law 6895
subst 6788 6784 6737 6894 6896
+ 6681 1
+ 6304 6883
= 6898 6899
spec 6348 6287 6349
spec 6900 6418 6901
subst 6734 6785 6738 6897 6902
subst 6734 6738 6687 6783 6903
refl 6730
law 6905
subst 6733 6729 6687 6904 6906
+ 6682 1
+ 17 6898
= 6908 6909
spec 6360 6288 6361
spec 6910 6418 6911
subst 6684 6730 6688 6907 6912
subst 6684 6688 6292 6728 6913
+ 6289 6023
+ 6682 6272
= 6916 6908
= 6272 1
* 6411 1
* 6414 5
= 6920 1
* 6410 1
+ 55 6922
* 6413 5
+ 377 6924
= 6925 1
+ 1 6922
+ 5 6924
= 6928 8
= 6924 1
* 6282 1
+ 6931 6617
* 6301 5
* 393 5
+ 6933 6934
= 6935 1
+ 6283 6617
+ 6302 6934
= 6938 6323
* 393 1
= 6940 6629
spec 66 225 1046
spec 6941 1 6942
refl 6937
law 6944
subst 6939 6617 6284 6943 6945
+ 1 6934
= 6935 6947
= 6933 1
* 127 6284
* 225 6303
= 6951 1
* 1 127
* 6953 225
* 6286 1
* 5 6617
= 6955 6956
spec 86 1 1046
spec 85 127 6958
spec 6957 225 6959
* 127 1
* 6961 225
* 225 5
* 6963 393
= 6964 6629
= 6617 6284
spec 66 127 1046
spec 6966 1 6967
refl 6962
law 6969
subst 6965 6961 6953 6968 6970
= 1 6964
* 6963 1
* 225 59
= 6973 6974
* 6934 1
* 393 59
= 6976 6977
all 6978
spec 86 127 1046
spec 6979 1 6980
spec 6975 225 6981
subst 6972 6962 6950 6982 6970
subst 6952 6962 6954 6971 6983
subst 6952 6954 6283 6960 6984
* 127 6617
* 225 6934
= 6987 6617
refl 6986
law 6989
subst 6988 6617 6284 6943 6990
* 6301 1
* 225 6940
= 6992 6993
spec 6979 225 6980
spec 6994 1 6995
subst 6949 6986 6950 6991 6996
subst 6949 6950 6283 6985 6997
refl 6932
law 6999
subst 6948 6931 6283 6998 7000
subst 6936 6937 6417 6946 7001
* 6413 1
+ 6992 6940
= 7003 7004
* 6573 1
* 6342 1
+ 7007 59
= 7006 7008
all 7009
spec 80 6282 1046
spec 7010 225 7011
spec 7005 1 7012
subst 6930 6932 6417 7002 7013
refl 6927
law 7015
subst 6929 6922 6417 7014 7016
+ 1 6924
= 6925 7018
spec 56 1 1046
refl 6923
law 7021
subst 7019 55 1 7020 7022
subst 6926 6927 6418 7017 7023
* 6414 1
+ 55 7003
= 7025 7026
spec 6623 6410 6624
spec 7027 1 7028
subst 6921 6923 6418 7024 7029
= 6272 64
subst 7031 3464 6411 6663 6275
subst 6918 6919 6418 7030 7032
refl 6915
law 7034
subst 6917 6023 6418 7033 7035
+ 1 6272
= 6280 7037
= 6268 1
= 6268 6407
= 6267 1
= 6267 70
refl 6261
law 7043
subst 7042 3464 6411 6663 7044
subst 7041 6444 6296 6490 7045
refl 6262
law 7047
subst 7040 6261 6296 7046 7048
subst 7039 6326 6289 6364 7049
+ 6262 6023
refl 7051
law 7052
subst 7038 6262 6289 7050 7053
subst 6281 6915 6679 7036 7054
subst 6281 6679 6292 6914 7055
subst 6281 6292 6255 6678 7056
subst 6270 6023 17 6279 7057
subst 6260 6262 393 6266 7058
mp 6256 6257 7059
intro 7060
mp 6253 1046 7061
intro 7062
gen 7063
mp 6247 1046 7064
intro 7065
dne 7066
mp 6244 1046 7067
intro 7068
gen 7069
mp 317 6239 7070
intro 7071
dne 7072
mp 667 6233 7073
intro 7074
intro 7075
intro 7076
gen 7077
gen 7078
gen 7079
gen 7080
gen 7081
mp 677 6226 7082
intro 7083
* 127 112
+ 7085 17
* 459 7086
+ 112 7087
= 7088 1
* 5 112
* 1 7090
* 17 112
* 1 7092
* 112 112
* 17 7094
* 1 7095
+ 17 7092
+ 5 7097
+ 7096 7098
+ 7093 7099
+ 7091 7100
+ 64 7101
* 5 7086
+ 7103 112
* 7104 223
+ 7105 17
= 1 7106
= 7106 1
+ 7096 7097
+ 7093 7109
+ 7091 7110
+ 64 7111
+ 7112 5
* 5 17
* 17 127
* 5 7115
* 112 127
* 5 7117
* 127 127
* 112 7119
* 5 7120
+ 112 7117
+ 7121 7122
+ 7118 7123
+ 7116 7124
+ 7114 7125
+ 7126 17
= 7127 1
+ 7111 5
+ 64 7129
+ 7125 17
+ 7114 7131
+ 7114 1
= 7132 7133
= 7131 1
+ 7110 5
+ 7091 7136
+ 7124 17
+ 7116 7138
+ 7116 1
= 7139 7140
= 7138 1
+ 7109 5
+ 7093 7143
+ 7123 17
+ 7118 7145
+ 7118 1
= 7146 7147
= 7145 1
+ 7097 5
+ 7096 7150
+ 7122 17
+ 7121 7152
+ 7121 1
= 7153 7154
= 7152 1
+ 5 7092
+ 17 7157
+ 112 25
+ 17 113
= 7159 7160
spec 3911 5 3912
spec 7161 7092 7162
+ 7092 5
+ 17 7164
+ 7117 17
+ 112 7166
= 7167 113
+ 7117 1
+ 1 7117
= 7169 7170
spec 15 7092 1046
spec 7171 5 7172
refl 7165
law 7174
subst 7168 7164 7157 7173 7175
+ 7122 1
+ 112 7169
= 7177 7178
+ 4128 1
= 7180 3908
all 7181
spec 23 17 1046
spec 7182 7092 7183
spec 7179 5 7184
subst 7156 7165 7158 7176 7185
subst 7156 7158 7098 7163 7186
refl 7151
law 7188
subst 7155 7150 7098 7187 7189
+ 7123 1
+ 7121 7177
= 7191 7192
* 225 225
* 127 7194
* 17 7195
+ 7196 5
+ 7197 1
+ 7196 8
= 7198 7199
all 7200
spec 23 7096 1046
spec 7201 7097 7202
spec 7193 5 7203
subst 7149 7151 7099 7190 7204
refl 7144
law 7206
subst 7148 7143 7099 7205 7207
+ 7124 1
+ 7118 7191
= 7209 7210
* 17 6282
+ 7212 5
+ 7213 1
+ 7212 8
= 7214 7215
all 7216
spec 23 7093 1046
spec 7217 7109 7218
spec 7211 5 7219
subst 7142 7144 7100 7208 7220
refl 7137
law 7222
subst 7141 7136 7100 7221 7223
+ 7125 1
+ 7116 7209
= 7225 7226
* 112 225
* 17 7228
+ 7229 5
+ 7230 1
+ 7229 8
= 7231 7232
all 7233
spec 23 7091 1046
spec 7234 7110 7235
spec 7227 5 7236
subst 7135 7137 7101 7224 7237
refl 7130
law 7239
subst 7134 7129 7101 7238 7240
+ 7126 1
+ 7114 7225
= 7242 7243
+ 7164 1
+ 7092 8
= 7245 7246
all 7247
spec 23 64 1046
spec 7248 7111 7249
spec 7244 5 7250
subst 7128 7130 7102 7241 7251
= 7106 42
= 7105 1
+ 7093 17
+ 64 7255
* 7256 3759
+ 7118 112
+ 7114 7258
* 7259 3789
= 7260 1
+ 64 7091
+ 7262 7110
+ 7114 7116
+ 7264 1
+ 7114 7140
= 7265 7266
spec 7248 7091 7249
spec 7267 7110 7268
* 64 3759
* 7255 3759
+ 7270 7271
* 7114 3789
* 7258 3789
+ 7273 7274
= 7275 1
+ 7262 7271
+ 7264 7274
= 7278 7265
= 7274 1
+ 7093 7096
+ 7281 7097
+ 7118 7121
+ 7283 1
+ 7118 7154
= 7284 7285
spec 7217 7096 7218
spec 7286 7097 7287
* 7093 3759
* 17 3759
+ 7289 7290
* 7118 3789
* 112 3789
+ 7292 7293
= 7294 1
+ 7281 7290
+ 7283 7293
= 7297 7284
= 7293 1
+ 6457 7092
* 112 51
+ 7301 7117
= 7302 7170
spec 53 17 1046
refl 7300
law 7305
subst 7303 6457 17 7304 7306
* 112 341
+ 7301 505
= 7308 7309
* 127 8
* 127 5
+ 7312 6961
= 7311 7313
all 7314
spec 74 17 1046
spec 7315 51 7316
spec 7310 112 7317
subst 7299 7300 7097 7307 7318
refl 7296
law 7320
subst 7298 7290 7097 7319 7321
+ 1 7293
= 7294 7323
= 7292 1
* 7093 51
* 7093 112
+ 7326 7327
* 7118 51
* 7118 127
+ 7329 7330
= 7331 1
+ 7093 7327
+ 7118 7330
= 7334 7147
= 7330 1
* 7092 112
* 1 7337
* 7117 127
* 5 7339
= 7340 59
* 7117 1
* 112 6961
= 7342 7343
* 7312 1
* 127 59
= 7345 7346
all 7347
spec 86 17 1046
spec 7348 112 7349
spec 7344 112 7350
refl 7338
law 7352
subst 7341 7337 7095 7351 7353
* 7118 1
* 5 7342
= 7355 7356
spec 85 7092 6958
spec 7357 112 7358
subst 7336 7338 7096 7354 7359
refl 7333
law 7361
subst 7335 7327 7096 7360 7362
+ 1 7330
= 7331 7364
spec 53 7093 1046
refl 7328
law 7367
subst 7365 7326 7093 7366 7368
subst 7332 7333 7281 7363 7369
* 7118 341
+ 7329 7355
= 7371 7372
* 7212 8
* 7212 5
* 7212 1
+ 7375 7376
= 7374 7377
all 7378
spec 74 7093 1046
spec 7379 51 7380
spec 7373 112 7381
subst 7325 7328 7281 7370 7382
refl 7291
law 7384
subst 7324 7289 7281 7383 7385
subst 7295 7296 7282 7322 7386
* 7258 1
+ 7355 505
= 7388 7389
* 7213 1
+ 7376 59
= 7391 7392
all 7393
spec 80 7093 1046
spec 7394 17 7395
spec 7390 3759 7396
subst 7280 7291 7282 7387 7397
subst 7280 7282 7110 7288 7398
refl 7277
law 7400
subst 7279 7271 7110 7399 7401
+ 1 7274
= 7275 7403
= 7273 1
* 64 51
* 64 112
+ 7406 7407
* 7114 51
* 7114 127
+ 7409 7410
= 7411 1
+ 64 7407
+ 7114 7410
= 7414 7133
* 7114 1
* 5 70
= 7416 7417
spec 85 5 6958
spec 7418 112 7419
refl 7413
law 7421
subst 7415 7407 7091 7420 7422
+ 1 7410
= 7411 7424
spec 53 64 1046
refl 7408
law 7427
subst 7425 7406 64 7426 7428
subst 7412 7413 7262 7423 7429
* 7114 341
+ 7409 7416
= 7431 7432
* 7092 8
* 7092 5
* 7092 1
+ 7435 7436
= 7434 7437
all 7438
spec 74 64 1046
spec 7439 51 7440
spec 7433 112 7441
subst 7405 7408 7262 7430 7442
refl 7272
law 7444
subst 7404 7270 7262 7443 7445
subst 7276 7277 7263 7402 7446
* 7259 1
+ 7416 7388
= 7448 7449
* 7164 1
+ 7436 59
= 7451 7452
all 7453
spec 80 64 1046
spec 7454 7255 7455
spec 7450 3759 7456
subst 7261 7272 7263 7447 7457
subst 7261 7263 7112 7269 7458
* 7256 246
* 7259 223
= 7461 7448
= 223 1
spec 6857 51 6858
= 1 6632
= 6632 1
= 6640 193
add0 112
law 7468
refl 3836
law 7470
subst 7467 3835 112 7469 7471
addS 112 0
law 7473
subst 7466 3836 246 7472 7474
refl 3830
law 7476
subst 7465 3830 246 7475 7477
subst 7463 3830 3759 7464 7478
refl 7460
law 7480
subst 7462 246 3759 7479 7481
* 1 223
= 7105 7483
= 7104 1
+ 64 7093
+ 7486 17
+ 7114 7118
+ 7488 1
+ 7114 7147
= 7489 7490
spec 7248 7093 7249
spec 7491 17 7492
= 7104 2046
= 7103 1
* 1 7157
* 5 25
+ 7114 59
= 7497 7498
spec 73 5 6508
spec 7499 7092 7500
= 7103 59
= 7086 1
= 7086 42
= 6961 6953
spec 66 112 1046
spec 7505 17 7506
refl 647
law 7508
subst 7504 561 7092 7507 7509
subst 7503 7164 7157 7173 7510
refl 650
law 7512
subst 7502 647 7157 7511 7513
subst 7495 7496 7486 7501 7514
refl 651
law 7516
subst 7494 650 7486 7515 7517
subst 7485 7487 7256 7493 7518
refl 652
law 7520
subst 7484 651 7256 7519 7521
subst 7254 7460 7257 7482 7522
subst 7254 7257 7112 7459 7523
refl 653
law 7525
subst 7253 652 7112 7524 7526
subst 7108 7113 7102 7252 7527
subst 7107 653 7102 7528 7526
+ 7096 7157
+ 7093 7530
+ 7091 7531
+ 64 7532
+ 17 7533
+ 17 7117
+ 7121 7535
+ 7118 7536
+ 7116 7537
+ 7114 7538
+ 112 7539
= 7540 1
+ 17 7532
+ 64 7542
+ 112 7538
+ 7114 7544
= 7545 7133
= 7544 1
+ 17 7531
+ 7091 7548
+ 112 7537
+ 7116 7550
= 7551 7140
= 7550 1
+ 17 7530
+ 7093 7554
+ 112 7536
+ 7118 7556
= 7557 7147
= 7556 1
+ 7096 7158
+ 112 7535
+ 7121 7561
= 7562 7154
refl 7560
law 7564
subst 7563 7158 7098 7163 7565
+ 112 7154
+ 7121 113
= 7567 7568
spec 3911 7096 3912
spec 7569 7157 7570
subst 7559 7560 7099 7566 7571
refl 7555
law 7573
subst 7558 7554 7099 7572 7574
+ 112 7147
+ 7118 113
= 7576 7577
spec 3911 7093 3912
spec 7578 7530 7579
subst 7553 7555 7100 7575 7580
refl 7549
law 7582
subst 7552 7548 7100 7581 7583
+ 112 7140
+ 7116 113
= 7585 7586
spec 3911 7091 3912
spec 7587 7531 7588
subst 7547 7549 7101 7584 7589
refl 7543
law 7591
subst 7546 7542 7101 7590 7592
+ 112 7133
+ 7114 113
= 7594 7595
spec 3911 64 3912
spec 7596 7532 7597
subst 7541 7543 7102 7593 7598
= 7088 113
= 7087 1
* 1 112
+ 1 7602
+ 51 7603
* 7604 7157
* 5 127
+ 5 7606
+ 51 7607
* 7608 7535
= 7609 1
+ 7091 7281
+ 64 7611
+ 7157 7612
+ 7116 7283
+ 7114 7614
+ 7535 7615
= 7616 1
+ 7096 7092
+ 7093 7618
+ 7091 7619
+ 64 7620
+ 5 7621
+ 7121 7117
+ 7118 7623
+ 7116 7624
+ 7114 7625
+ 17 7626
= 7627 1
+ 5 7620
+ 64 7629
+ 17 7625
+ 7114 7631
= 7632 7133
= 7631 1
+ 5 7619
+ 7091 7635
+ 17 7624
+ 7116 7637
= 7638 7140
= 7637 1
+ 5 7618
+ 7093 7641
+ 17 7623
+ 7118 7643
= 7644 7147
+ 17 7154
+ 7121 25
= 7646 7647
spec 6710 7096 6711
spec 7648 7092 7649
refl 7642
law 7651
subst 7645 7641 7530 7650 7652
+ 17 7147
+ 7118 25
= 7654 7655
spec 6710 7093 6711
spec 7656 7618 7657
subst 7640 7642 7531 7653 7658
refl 7636
law 7660
subst 7639 7635 7531 7659 7661
+ 17 7140
+ 7116 25
= 7663 7664
spec 6710 7091 6711
spec 7665 7619 7666
subst 7634 7636 7532 7662 7667
refl 7630
law 7669
subst 7633 7629 7532 7668 7670
+ 17 7133
+ 7114 25
= 7672 7673
spec 6710 64 6711
spec 7674 7620 7675
subst 7628 7630 7533 7671 7676
+ 7092 7612
+ 5 7678
+ 7117 7615
+ 17 7680
= 7681 25
= 7680 1
+ 7092 7611
+ 64 7684
+ 7117 7614
+ 7114 7686
= 7687 7133
= 7686 1
+ 7092 7281
+ 7091 7690
+ 7117 7283
+ 7116 7692
= 7693 7140
= 7692 1
+ 7092 7096
+ 7093 7696
+ 7117 7121
+ 7118 7698
= 7699 7147
spec 7171 7096 7172
refl 7697
law 7702
subst 7700 7696 7618 7701 7703
+ 7117 7147
+ 7118 7169
= 7705 7706
+ 6282 8
+ 6282 1
+ 5 7709
= 7708 7710
all 7711
spec 34 7092 1046
spec 7712 7093 7713
spec 7707 7096 7714
subst 7695 7697 7619 7704 7715
refl 7691
law 7717
subst 7694 7690 7619 7716 7718
+ 7117 7140
+ 7116 7169
= 7720 7721
spec 7712 7091 7713
spec 7722 7281 7723
subst 7689 7691 7620 7719 7724
refl 7685
law 7726
subst 7688 7684 7620 7725 7727
+ 7117 7133
+ 7114 7169
= 7729 7730
spec 7712 64 7713
spec 7731 7611 7732
subst 7683 7685 7621 7728 7733
refl 7679
law 7735
subst 7682 7678 7621 7734 7736
+ 7535 1
+ 17 7169
= 7738 7739
spec 6360 7092 6361
spec 7740 7612 7741
subst 7617 7679 7622 7737 7742
subst 7617 7622 7533 7677 7743
* 51 7157
* 7603 7157
+ 7745 7746
* 51 7535
* 7607 7535
+ 7748 7749
= 7750 1
+ 7157 7746
+ 7535 7749
= 7753 7738
= 7749 1
+ 7091 7096
+ 7486 7756
+ 7116 7121
+ 7488 7758
= 7759 1
+ 7093 7756
+ 64 7761
+ 7118 7758
+ 7114 7763
= 7764 7133
+ 7118 7140
+ 7116 7147
= 7766 7767
+ 7212 1
+ 5 7769
= 7215 7770
all 7771
spec 34 7093 1046
spec 7772 7091 7773
spec 7768 7096 7774
refl 7762
law 7776
subst 7765 7761 7611 7775 7777
spec 7491 7756 7492
subst 7760 7762 7612 7778 7779
* 7602 7157
+ 7496 7781
* 5 7535
* 7606 7535
+ 7783 7784
= 7785 1
+ 7486 7781
+ 7488 7784
= 7788 7489
= 7784 1
* 7602 5
* 7602 7092
+ 7791 7792
* 7606 17
* 7606 7117
+ 7794 7795
= 7796 1
+ 7091 7792
+ 7116 7795
= 7799 7140
= 7795 1
* 112 7092
* 1 7802
* 127 7117
* 5 7804
= 7805 59
= 7804 1
* 561 112
* 7085 127
= 7809 6953
refl 7808
law 7811
subst 7810 561 7092 7507 7812
= 1 7809
* 7085 1
* 127 505
= 7815 7816
all 6975
spec 86 112 1046
spec 7818 17 7819
spec 7817 112 7820
subst 7814 7808 7802 7821 7812
subst 7807 7808 7337 7813 7822
subst 7807 7337 7095 7351 7823
refl 7803
law 7825
subst 7806 7802 7095 7824 7826
* 7606 1
* 5 6961
= 7828 7829
spec 85 112 6958
spec 7830 7092 7831
subst 7801 7803 7096 7827 7832
refl 7798
law 7834
subst 7800 7792 7096 7833 7835
+ 1 7795
= 7796 7837
= 7794 1
* 1 148
* 5 146
= 7841 59
spec 7505 5 7506
refl 7840
law 7844
subst 7842 148 7090 7843 7845
spec 7830 5 7831
subst 7839 7840 7091 7846 7847
refl 7793
law 7849
subst 7838 7791 7091 7848 7850
subst 7797 7798 7756 7836 7851
* 7606 25
+ 7794 7828
= 7853 7854
* 17 225
* 7856 8
* 7856 5
* 7856 1
+ 7858 7859
= 7857 7860
all 7861
spec 74 7602 1046
spec 7862 5 7863
spec 7855 7092 7864
subst 7790 7793 7756 7852 7865
refl 7787
law 7867
subst 7789 7781 7756 7866 7868
+ 1 7784
= 7785 7870
refl 7782
law 7872
subst 7871 7496 7486 7501 7873
subst 7786 7787 7757 7869 7874
* 7607 1
+ 59 7828
= 7876 7877
spec 79 7602 6534
spec 7878 7157 7879
subst 7755 7782 7757 7875 7880
subst 7755 7757 7612 7780 7881
refl 7752
law 7883
subst 7754 7746 7612 7882 7884
+ 1 7749
= 7750 7886
= 7748 1
* 51 7092
+ 377 7889
* 51 7117
+ 1365 7891
= 7892 1
+ 5 7889
+ 17 7891
= 7895 25
spec 56 7092 1046
refl 7894
law 7898
subst 7896 7889 7092 7897 7899
+ 1 7891
= 7892 7901
spec 56 5 1046
refl 7890
law 7904
subst 7902 377 5 7903 7905
subst 7893 7894 7157 7900 7906
* 51 25
+ 1365 55
= 7908 7909
* 51 8
+ 377 55
= 7911 7912
all 7913
spec 74 51 1046
spec 7914 5 7915
spec 7910 7092 7916
subst 7888 7890 7157 7907 7917
refl 7747
law 7919
subst 7887 7745 7157 7918 7920
subst 7751 7752 7613 7885 7921
* 7608 1
+ 55 7876
= 7923 7924
spec 6623 7603 6624
spec 7925 7157 7926
subst 7610 7747 7613 7922 7927
subst 7610 7613 7533 7744 7928
* 7604 647
* 7608 7086
= 7931 7923
refl 7930
law 7933
subst 7932 647 7157 7511 7934
* 1 7086
= 7087 7936
= 459 1
+ 7603 51
+ 7607 51
= 7940 1
+ 51 7602
+ 1 7942
+ 5 341
= 7944 3921
spec 34 1 1046
spec 33 51 7946
spec 7945 7602 7947
+ 7602 51
+ 1 7949
+ 7606 51
+ 5 7951
= 7952 8
+ 7606 1
+ 1 7606
= 7954 7955
spec 15 7602 1046
spec 7956 51 7957
refl 7950
law 7959
subst 7953 7949 7942 7958 7960
+ 7607 1
+ 5 7954
= 7962 7963
spec 22 7602 6403
spec 7964 51 7965
subst 7941 7950 7943 7961 7966
subst 7941 7943 7604 7948 7967
s 7603
= 1 7940
+ 7603 0
s 7971
+ 7607 0
s 7973
= 7974 193
add0 7603
law 7976
refl 7972
law 7978
subst 7975 7971 7603 7977 7979
addS 7603 0
law 7981
subst 7941 7972 7969 7980 7982
refl 7939
law 7984
subst 7970 7939 7969 7983 7985
= 459 193
= 231 1
* 3759 1
* 3789 5
= 7990 1
+ 55 505
+ 377 7312
= 7993 1
+ 1 505
+ 5 7312
= 7996 8
spec 7505 1 7506
refl 7995
law 7999
subst 7997 505 7602 7998 8000
+ 1 7312
= 7993 8002
refl 7992
law 8004
subst 8003 55 1 7020 8005
subst 7994 7995 7603 8001 8006
* 3789 1
+ 55 6961
= 8008 8009
spec 6623 112 6624
spec 8010 1 8011
subst 7991 7992 7603 8007 8012
= 231 64
refl 251
law 8015
subst 8014 246 3759 7479 8016
subst 7988 7989 7603 8013 8017
refl 646
law 8019
subst 7987 251 7603 8018 8020
subst 7938 7969 7939 7986 8021
subst 7938 7939 7604 7968 8022
refl 648
law 8024
subst 7937 646 7604 8023 8025
subst 7601 7930 7605 7935 8026
subst 7601 7605 7533 7929 8027
refl 649
law 8029
subst 7600 648 7533 8028 8030
subst 7089 7534 7102 7599 8031
subst 7089 7102 653 7529 8032
gen 8033
gen 8034
gen 8035
gen 8036
mp 658 7084 8037
intro 8038
imp 627 5828
all 8040
imp 8041 89
all 8042
imp 8043 89
imp 204 8044
all 8045
spec 8045 1 1046
spec 92 1 1046
mp 92 8047 8048
intro 8049
imp 263 5828
all 8051
imp 8052 89
all 8053
imp 8054 89
imp 219 8055
imp 8045 8056
all 8057
imp 2127 636
all 8059
imp 8060 89
all 8061
imp 8062 89
imp 97 8063
ind 8045
* 6 112
s 8066
* 8067 1
* 279 0
s 8069
= 8068 8070
imp 8071 89
all 8072
imp 8073 89
imp 2127 8074
all 8075
spec 8061 0 1046
spec 181 1 1046
imp 97 186
imp 2133 8079
spec 2240 0 2241
spec 8080 1 8081
mp 2127 8082 1046
spec 97 1 1046
mp 97 8083 8084
mp 180 8078 8085
intro 8086
dne 8087
intro 8088
gen 8089
mp 8076 8077 8090
intro 8091
intro 8092
mp 8064 8065 8093
spec 5764 5 5765
mp 102 8095 5767
mp 219 8096 1046
mp 204 1046 8097
* 3487 17
s 8099
= 5838 8100
imp 8101 89
all 8102
imp 8103 89
imp 2296 8104
all 8105
imp 8106 89
all 8107
imp 8108 89
* 588 5
= 8110 6024
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
all 8115
= 113 112
imp 8117 89
all 8118
imp 8119 89
* 701 5
= 8121 6036
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 3114 8128
imp 2993 8129
imp 5269 8130
imp 5262 8131
imp 3025 5316
imp 496 8133
all 8134
* 782 5
s 6062
= 8136 8137
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
imp 219 8144
imp 1078 8145
imp 8135 8146
imp 5312 8147
all 8148
= 341 450
imp 8150 89
all 8151
imp 8152 89
= 59 787
imp 8154 89
all 8155
imp 8156 89
imp 424 8157
imp 496 8158
all 8159
* 815 5
* 3409 1
s 8162
= 8161 8163
imp 8164 89
all 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 219 8170
imp 583 8171
imp 8160 8172
imp 8153 8173
all 8174
all 8175
spec 604 112 1046
spec 8176 17 8177
spec 8149 17 8178
spec 8132 5 8179
mp 572 8180 1046
mp 579 8181 1046
spec 92 17 1046
mp 8120 8182 8183
mp 837 8184 1046
= 7 226
imp 8186 89
all 8187
imp 8188 89
* 3514 17
s 8190
= 6194 8191
imp 8192 89
all 8193
imp 8194 89
imp 8189 8195
all 8196
imp 8197 89
all 8198
imp 8199 89
= 7 1127
imp 8201 89
all 8202
imp 8203 89
* 5519 1
* 5550 17
s 8206
= 8205 8207
imp 8208 89
all 8209
imp 8210 89
imp 8204 8211
all 8212
imp 8213 89
all 8214
imp 8215 89
* 127 8191
+ 8217 17
* 3514 8218
s 8219
= 6194 8220
imp 8221 89
all 8222
imp 8223 89
imp 8189 8224
all 8225
* 17 6024
+ 8227 1
spec 8214 8228 1046
* 815 1
= 8230 5
imp 8231 89
all 8232
imp 8233 89
s 6272
* 5892 8235
* 112 8235
+ 8237 5
* 3487 8238
s 8239
= 1 8220
* 3514 1
s 8242
* 127 8243
+ 8244 1
* 3514 8245
s 8246
* 6164 8243
= 8247 8248
* 5550 1
s 8250
* 5 8251
+ 8252 1
* 5550 8253
s 8254
* 5550 5
s 8256
* 8257 8251
= 8255 8258
all 8259
spec 615 3487 1046
spec 8260 112 8261
spec 8249 5 8262
refl 8240
law 8264
subst 8241 8240 8236 8263 8265
= 1 127
imp 8267 89
* 6164 8191
= 6194 8269
imp 8270 89
all 8271
imp 8272 89
* 5550 225
s 8274
= 8230 8275
imp 8276 89
all 8277
imp 8278 89
* 8275 5
= 8230 8280
imp 8281 89
all 8282
imp 8283 89
imp 8279 8284
= 6117 17
imp 8286 89
all 8287
imp 8288 89
= 6117 69
imp 8290 89
all 8291
imp 8292 89
imp 8289 8293
all 8294
* 193 393
s 8296
spec 516 8297 1046
spec 8295 5892 8298
spec 8285 8235 8299
= 8205 8275
imp 8301 89
all 8302
imp 8303 89
imp 6191 8304
spec 8305 1 1046
spec 210 1 1046
spec 209 127 8307
spec 519 1 1046
spec 518 127 8309
mp 8189 8310 1046
mp 2068 8308 8311
mp 8268 8312 1046
mp 3963 8306 8313
mp 6198 8300 8314
mp 8273 1046 8315
intro 8316
* 5550 112
s 8318
* 8275 8319
= 8205 8320
imp 8321 89
all 8322
imp 8323 89
subst 901 1 127 1046 2097
* 1127 787
s 8326
* 8327 1
= 8328 5
imp 8329 89
all 8330
imp 8331 89
* 8235 5892
= 1 8269
* 6164 1
* 1 6164
= 8335 8336
spec 66 5892 1046
spec 8337 8235 8338
refl 8236
law 8340
subst 8334 8236 8333 8339 8341
* 1939 1
= 8343 8191
imp 8344 89
all 8345
imp 8346 89
= 8328 8319
imp 8348 89
all 8349
imp 8350 89
* 8319 5
= 8328 8352
imp 8353 89
all 8354
imp 8355 89
imp 8351 8356
* 1179 820
s 8358
* 8359 1
= 8360 17
imp 8361 89
all 8362
imp 8363 89
= 8360 69
imp 8365 89
all 8366
imp 8367 89
imp 8364 8368
all 8369
spec 516 1916 1046
spec 8370 8235 8371
spec 8357 5892 8372
* 1916 17
= 8374 8235
spec 8345 17 1046
mp 8375 8376 1046
intro 8377
mp 8347 8373 8378
subst 8332 8333 8236 8342 8379
subst 8324 127 1 8325 8380
mp 8273 1046 8381
intro 8382
mp 8268 8317 8383
intro 8384
dne 8385
subst 8234 8236 8240 8266 8386
intro 8387
gen 8388
mp 8226 8229 8389
intro 8390
mp 8216 1046 8391
intro 8392
gen 8393
mp 8113 1046 8394
intro 8395
dne 8396
mp 8200 1046 8397
intro 8398
gen 8399
mp 8116 8185 8400
intro 8401
dne 8402
mp 8109 1046 8403
intro 8404
gen 8405
mp 8043 8098 8406
intro 8407
dne 8408
intro 8409
intro 8410
gen 8411
mp 8058 8094 8412
mp 8046 8050 8413
intro 8414
intro 8415
gen 8416
gen 8417
mp 645 8039 8418
intro 8419
s 148
* 17 8421
+ 8422 5
* 112 8423
s 8424
= 8425 1
* 17 17
* 5 8427
* 1 8428
* 1 17
+ 8430 7114
+ 8429 8431
+ 51 8432
s 561
* 8434 8421
= 1 8435
= 8435 1
+ 51 7114
+ 51 8430
* 8438 8439
+ 51 7092
+ 51 7090
* 8441 8442
= 8443 1
+ 8429 7114
+ 8439 8445
* 5 7095
+ 8447 7092
+ 8442 8448
= 8449 1
+ 8430 8445
+ 51 8451
+ 7090 8448
+ 51 8453
= 8454 341
+ 8447 1
+ 7090 8456
+ 7090 1
+ 8447 8458
= 8457 8459
+ 7115 8
+ 7115 1
+ 5 8462
= 8461 8463
all 8464
spec 34 8430 1046
spec 8465 8429 8466
spec 8460 7114 8467
refl 8452
law 8469
subst 8455 8451 8432 8468 8470
+ 8442 1
+ 51 8458
= 8472 8473
spec 3923 8430 3924
spec 8474 8445 8475
subst 8450 8452 8433 8471 8476
* 51 8439
* 7114 8439
+ 8478 8479
* 51 8442
* 7092 8442
+ 8481 8482
= 8483 1
+ 8439 8479
+ 8442 8482
= 8486 8472
= 8482 1
+ 7114 8429
+ 7092 1
+ 1 7092
= 8490 8491
spec 15 7114 1046
spec 8492 8429 8493
* 7114 8430
+ 7409 8495
* 7092 51
* 7092 7090
+ 8497 8498
= 8499 1
+ 7114 8495
+ 7092 8498
= 8502 8490
= 8498 1
* 1 8427
* 5 8505
* 5 7094
* 17 8507
= 8508 1
* 64 8427
spec 7418 8427 7419
* 59 8427
* 69 7094
* 1 7094
= 8513 8514
= 70 8430
spec 66 5 1046
spec 8516 1 8517
refl 8512
law 8519
subst 8515 59 64 8518 8520
= 1 8513
* 148 1
* 112 59
= 8523 8524
all 8525
spec 86 5 1046
spec 8526 1 8527
spec 84 8427 8528
subst 8522 8512 8506 8529 8520
subst 8509 8512 8510 8521 8530
subst 8509 8510 8429 8511 8531
* 17 8430
* 5 8533
* 112 7090
* 17 8535
= 8536 70
= 8535 1
* 8430 17
* 7090 1
* 5 505
= 8540 8541
spec 85 17 6958
spec 8542 17 8543
* 70 17
* 148 112
= 8546 7602
= 505 7602
spec 66 17 1046
spec 8548 1 8549
refl 8545
law 8551
subst 8547 70 8430 8550 8552
= 1 8546
spec 7348 1 7349
spec 8525 17 8555
subst 8554 8545 8533 8556 8552
subst 8538 8545 8539 8553 8557
subst 8538 8539 8505 8544 8558
refl 8534
law 8560
subst 8537 8533 8505 8559 8561
* 17 505
= 7436 8563
spec 8526 17 8527
spec 8564 8430 8565
subst 8504 8534 8506 8562 8566
subst 8504 8506 8429 8532 8567
refl 8501
law 8569
subst 8503 8495 8429 8568 8570
+ 1 8498
= 8499 8572
spec 53 7114 1046
refl 8496
law 8575
subst 8573 7409 7114 8574 8576
subst 8500 8501 8489 8571 8577
* 7092 341
+ 8497 7436
= 8579 8580
* 7117 8
* 7117 5
+ 8583 7342
= 8582 8584
all 8585
spec 74 7114 1046
spec 8586 51 8587
spec 8581 8430 8588
subst 8488 8496 8489 8578 8589
subst 8488 8489 8445 8494 8590
refl 8485
law 8592
subst 8487 8479 8445 8591 8593
+ 1 8482
= 8483 8595
= 8481 1
* 51 51
* 51 8430
+ 8598 8599
* 51 7090
+ 8598 8601
= 8602 1
+ 51 8599
+ 51 8601
= 8605 341
spec 56 8430 1046
refl 8604
law 8608
subst 8606 8599 8430 8607 8609
+ 1 8601
= 8602 8611
spec 56 51 1046
refl 8600
law 8614
subst 8612 8598 51 8613 8615
subst 8603 8604 8439 8610 8616
* 51 341
+ 8598 55
= 8618 8619
spec 7914 51 7915
spec 8620 8430 8621
subst 8597 8600 8439 8617 8622
refl 8480
law 8624
subst 8596 8478 8439 8623 8625
subst 8484 8485 8446 8594 8626
* 8441 1
+ 55 7436
= 8628 8629
spec 6623 7114 6624
spec 8630 8439 8631
subst 8444 8480 8446 8627 8632
subst 8444 8446 8433 8477 8633
* 8438 606
* 8441 8421
= 8636 8628
= 8421 1
+ 8430 51
+ 1 7090
= 8458 8640
spec 15 8430 1046
spec 8641 51 8642
s 8430
+ 7090 51
= 1 8645
= 8645 1
+ 8430 0
s 8648
+ 7090 0
s 8650
= 8651 193
add0 8430
law 8653
refl 8649
law 8655
subst 8652 8648 8430 8654 8656
addS 8430 0
law 8658
subst 8647 8649 8644 8657 8659
refl 8639
law 8661
subst 8646 8639 8644 8660 8662
= 8421 193
refl 606
law 8665
subst 8664 70 8430 8550 8666
subst 8638 8644 8639 8663 8667
subst 8638 8639 8439 8643 8668
refl 8635
law 8670
subst 8637 606 8439 8669 8671
* 1 8421
= 8435 8673
= 8434 1
+ 7114 51
spec 8492 51 8493
s 7114
+ 7092 51
= 1 8679
= 8679 1
+ 7114 0
s 8682
+ 7092 0
s 8684
= 8685 193
add0 7114
law 8687
refl 8683
law 8689
subst 8686 8682 7114 8688 8690
addS 7114 0
law 8692
subst 8681 8683 8678 8691 8693
refl 8676
law 8695
subst 8680 8676 8678 8694 8696
= 8434 193
spec 8548 5 8549
refl 611
law 8700
subst 8698 69 7114 8699 8701
subst 8675 8678 8676 8697 8702
subst 8675 8676 8438 8677 8703
refl 612
law 8705
subst 8674 611 8438 8704 8706
subst 8437 8635 8440 8672 8707
subst 8437 8440 8433 8634 8708
subst 8436 612 8433 8709 8706
+ 8432 51
+ 7090 7092
+ 8447 8712
+ 8713 51
= 8714 1
+ 51 8431
+ 8429 8716
+ 8447 341
+ 51 8456
= 8718 8719
* 17 7120
+ 8721 8
+ 8721 1
+ 5 8723
= 8722 8724
all 8725
spec 34 8429 1046
spec 8726 51 8727
spec 8720 8431 8728
+ 8431 51
+ 8429 8730
+ 8712 51
+ 8447 8732
= 8733 8456
= 8732 1
+ 8430 8438
+ 7090 341
= 8737 8473
spec 8465 51 8466
spec 8738 7114 8739
+ 8430 8676
+ 7090 8679
= 8742 8458
refl 8741
law 8744
subst 8743 8676 8438 8677 8745
+ 8712 1
+ 7090 8490
= 8747 8748
+ 7115 5
+ 8750 1
= 8751 8461
all 8752
spec 23 8430 1046
spec 8753 7114 8754
spec 8749 51 8755
subst 8735 8741 8736 8746 8756
subst 8735 8736 8716 8740 8757
refl 8731
law 8759
subst 8734 8730 8716 8758 8760
+ 8713 1
+ 8447 8747
= 8762 8763
+ 8721 5
+ 8765 1
= 8766 8722
all 8767
spec 23 8429 1046
spec 8768 8431 8769
spec 8764 51 8770
subst 8715 8731 8717 8761 8771
subst 8715 8717 8433 8729 8772
s 8432
= 1 8714
+ 8432 0
s 8776
+ 8713 0
s 8778
= 8779 193
add0 8432
law 8781
refl 8777
law 8783
subst 8780 8776 8432 8782 8784
addS 8432 0
law 8786
subst 8715 8777 8774 8785 8787
refl 8711
law 8789
subst 8775 8711 8774 8788 8790
= 8425 193
= 8424 1
* 1 7114
+ 8794 5
+ 1 8795
* 17 8796
* 5 7092
+ 8798 17
+ 5 8799
* 112 8800
= 8801 1
* 17 8795
+ 70 8803
* 112 8799
+ 148 8805
= 8806 1
+ 8430 8803
+ 7090 8805
= 8809 8458
= 8805 1
* 17 8794
+ 8812 69
* 112 8798
+ 8814 561
= 8815 1
+ 8429 69
+ 8447 561
= 8818 8456
refl 8817
law 8820
subst 8819 69 7114 8699 8821
+ 1 561
= 8815 8823
= 8814 1
* 17 7114
* 1 8826
* 5 7802
= 8828 59
= 7802 1
* 7114 17
spec 8564 17 8565
* 69 17
= 7808 7602
refl 8833
law 8835
subst 8834 69 7114 8699 8836
= 1 7808
* 561 1
* 112 70
= 8839 8840
spec 7348 5 7349
spec 8841 17 8842
subst 8838 8833 8826 8843 8836
subst 8830 8833 8831 8837 8844
subst 8830 8831 8428 8832 8845
refl 8827
law 8847
subst 8829 8826 8428 8846 8848
* 8430 7114
spec 8542 7114 8543
* 70 7114
* 148 7092
= 8853 7093
refl 8852
law 8855
subst 8854 70 8430 8550 8856
= 1 8853
spec 8525 7114 8555
subst 8858 8852 8812 8859 8856
subst 8825 8852 8850 8857 8860
subst 8825 8850 8827 8851 8861
subst 8825 8827 8429 8849 8862
refl 8813
law 8864
subst 8824 8812 8429 8863 8865
subst 8816 8817 8445 8822 8866
+ 8798 1
* 112 8868
+ 8814 505
= 8869 8870
spec 7315 8794 7316
spec 8871 5 8872
subst 8811 8813 8445 8867 8873
refl 8808
law 8875
subst 8810 8803 8445 8874 8876
+ 1 8805
= 8806 8878
refl 8804
law 8880
subst 8879 70 8430 8550 8881
subst 8807 8808 8451 8877 8882
spec 7315 1 7316
spec 6470 8795 8884
subst 8802 8804 8451 8883 8885
subst 8802 8451 8432 8468 8886
= 8424 505
= 8423 1
+ 8795 1
+ 8799 5
= 8891 1
+ 8794 13
+ 8798 8
+ 5 8868
= 8894 8895
* 17 7117
+ 8897 8
+ 8897 1
+ 5 8899
= 8898 8900
all 8901
spec 34 8794 1046
spec 8902 1 8903
spec 8896 5 8904
+ 8794 8
+ 8798 18
= 8907 8868
refl 8906
law 8909
subst 8908 8 13 6668 8910
+ 8799 1
+ 8798 25
= 8912 8913
+ 8897 5
+ 8915 1
= 8916 8898
all 8917
spec 23 8794 1046
spec 8918 5 8919
spec 8914 1 8920
subst 8892 8906 8893 8911 8921
subst 8892 8893 8796 8905 8922
= 8423 13
= 8422 1
* 5 8439
* 17 8442
= 8927 1
+ 5 8794
spec 5801 8794 5802
* 5 8430
+ 6454 8931
* 17 7090
+ 6457 8933
= 8934 1
+ 5 8931
+ 17 8933
= 8937 25
= 8933 1
* 64 17
spec 7418 17 7419
* 59 17
* 69 112
= 8943 7602
refl 8942
law 8945
subst 8944 59 64 8518 8946
= 1 8943
spec 84 17 8528
subst 8948 8942 8931 8949 8946
subst 8939 8942 8940 8947 8950
subst 8939 8940 8794 8941 8951
refl 8936
law 8953
subst 8938 8931 8794 8952 8954
+ 1 8933
= 8934 8956
refl 8932
law 8958
subst 8957 6454 5 6480 8959
subst 8935 8936 8929 8955 8960
spec 6487 8430 6488
subst 8928 8932 8929 8961 8962
subst 8928 8929 8795 8930 8963
= 8422 70
refl 607
law 8966
subst 8965 606 8439 8669 8967
subst 8925 8926 8795 8964 8968
refl 608
law 8970
subst 8924 607 8795 8969 8971
subst 8889 8890 8796 8923 8972
refl 609
law 8974
subst 8888 608 8796 8973 8975
subst 8793 8797 8432 8887 8976
refl 610
law 8978
subst 8792 609 8432 8977 8979
subst 8426 8774 8711 8791 8980
subst 8426 8711 8433 8773 8981
subst 8426 8433 612 8710 8982
gen 8983
gen 8984
gen 8985
mp 616 8420 8986
intro 8987
* 2815 5
* 1916 1
s 8990
= 8989 8991
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
all 8996
imp 8997 89
= 58 225
imp 8999 89
all 9000
spec 5268 193 1046
spec 345 1 1046
mp 345 9002 9003
imp 747 186
imp 5177 9005
spec 2240 17 2241
spec 9006 112 9007
+ 193 5
= 9009 17
spec 625 5 1046
+ 6 17
= 9012 1
+ 51 13
= 1 3287
= 3287 1
+ 3815 5
= 9017 1
+ 51 18
= 9019 341
refl 3921
law 9021
subst 9020 8 13 6668 9022
= 3917 3898
spec 3923 5 3924
spec 9024 1 9025
subst 9018 3921 9014 9023 9026
= 3287 13
= 168 1
+ 5 51
spec 5801 51 5802
= 1 3826
= 3826 1
s 4091
= 3834 193
add0 5
law 9036
refl 9034
law 9038
subst 9035 4091 5 9037 9039
addS 5 0
law 9041
subst 9033 9034 6 9040 9042
refl 9030
law 9044
subst 9032 9030 6 9043 9045
subst 9029 9030 1822 9031 9046
refl 7
law 9048
subst 9028 6 1822 9047 9049
subst 9016 3766 9014 9027 9050
subst 9015 7 9014 9051 9049
+ 341 5
spec 3923 1 3924
spec 3922 5 9054
= 9012 42
= 6 1
spec 15 1 1046
spec 14 51 9058
= 1 9030
= 9030 1
s 4082
= 9034 193
refl 9062
law 9064
subst 9063 4082 1 4098 9065
addS 1 0
law 9067
subst 9061 9062 193 9066 9068
refl 3948
law 9070
subst 9060 3948 193 9069 9071
subst 9057 3948 341 9059 9072
refl 9009
law 9074
subst 9056 193 341 9073 9075
subst 9013 9053 9014 9055 9076
subst 9013 9014 7 9052 9077
subst 9013 7 17 1046 9078
mp 9010 9011 9079
intro 9080
mp 627 9008 9081
mp 908 9082 1046
mp 3114 9004 9083
* 5411 5
s 8343
= 9085 9086
imp 9087 89
all 9088
imp 9089 89
imp 9090 89
all 9091
imp 9092 89
* 2815 1
* 2814 2814
* 2814 9095
s 9096
= 9094 9097
imp 9098 89
all 9099
= 341 2814
imp 9101 89
all 9102
imp 9103 89
spec 559 584 1046
= 341 231
imp 9106 89
all 9107
imp 9108 89
imp 496 9109
imp 5975 9110
spec 503 168 1046
spec 9111 225 9112
mp 5971 9113 6002
mp 5312 9114 1046
mp 9104 9105 9115
* 226 787
s 9117
* 9118 5
s 8328
= 9119 9120
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
all 9125
imp 9126 89
* 223 5410
* 1231 9128
+ 9129 5
* 5411 9130
= 9131 9086
imp 9132 89
all 9133
imp 9134 89
* 246 5
* 246 2814
* 9136 9137
+ 9138 1
spec 9125 9139 1046
* 2815 9139
* 1916 9138
s 9142
= 9141 9143
spec 9133 9138 1046
= 9131 1
* 2815 9138
+ 9147 9094
* 5411 9129
+ 9149 9085
= 9150 1
+ 9147 9097
* 5410 5410
* 5410 9153
s 9154
+ 9149 9155
= 9156 1
* 700 9138
s 9158
+ 9147 9159
* 2453 9129
s 9161
+ 9149 9162
= 9163 1
+ 2815 700
* 9165 9138
s 9166
+ 5411 2453
* 9168 9129
s 9169
* 1 9129
s 9171
= 9170 9172
= 1 1939
= 1939 1
+ 246 168
* 9176 393
s 9177
+ 223 246
* 9179 450
s 9180
= 9181 1
+ 2814 700
s 9183
= 1 9168
+ 5411 1
+ 5410 1
s 9187
= 9186 9188
spec 11 2814 1046
spec 9189 700 9190
refl 9165
law 9192
subst 9185 9165 9184 9191 9193
= 9181 193
* 9179 1
+ 234 251
= 9196 9197
* 1683 1
* 226 1
+ 9200 59
= 9199 9201
all 9202
spec 80 246 1046
spec 9203 168 9204
spec 9198 393 9205
refl 9178
law 9207
subst 9195 9177 9183 9206 9208
subst 9182 9184 9165 9194 9209
* 1 450
s 9211
= 1939 9212
s 3302
= 1 9179
addS 246 17
law 9216
refl 9176
law 9218
subst 9215 9176 9214 9217 9219
= 226 193
+ 223 112
= 1 9222
refl 3302
law 9224
subst 9223 3302 127 1046 9225
refl 223
law 9227
subst 9221 127 3302 9226 9228
subst 6631 9214 9176 9220 9229
refl 1916
law 9231
subst 9213 223 9176 9230 9232
subst 9175 9178 9165 9210 9233
subst 9174 1916 9165 9234 9232
refl 9167
law 9236
subst 9173 9165 1916 9235 9237
+ 9147 9158
s 9239
+ 9149 9161
s 9241
= 9242 193
= 1 9169
* 9168 1
* 5411 1
* 2453 1
+ 9246 9247
= 9245 9248
+ 9118 5
* 9250 1
* 9118 1
+ 9252 59
= 9251 9253
all 9254
spec 80 2815 1046
spec 9255 700 9256
spec 9249 9138 9257
refl 9166
law 9259
subst 9244 9166 9239 9258 9260
refl 9240
law 9262
subst 9243 9239 9166 9261 9263
addS 9147 9158
law 9265
subst 9164 9240 9167 9264 9266
subst 9164 9167 9143 9238 9267
+ 9149 193
= 9156 9269
= 1 9161
= 9161 1
* 168 9136
* 393 9137
* 9273 9274
* 450 9128
* 1 9276
= 9277 9154
* 246 1231
= 1 9279
= 9279 1
* 168 5
* 246 9282
* 246 17
* 223 9284
= 9285 234
refl 9283
law 9287
subst 9286 9282 393 1046 9288
+ 8798 7090
+ 7114 9290
+ 5 9291
= 1 9285
= 9285 1
+ 5 7114
* 3759 9295
* 3789 7097
= 9297 1
+ 9295 9290
+ 7097 1
+ 17 8490
= 9300 9301
spec 6360 7114 6361
spec 9302 9290 9303
* 51 9295
* 112 9295
+ 9305 9306
* 51 7097
* 127 7097
+ 9308 9309
= 9310 1
+ 9295 9306
+ 7097 9309
= 9313 9300
= 9309 1
+ 7090 8798
+ 1 7115
= 8462 9317
spec 15 7090 1046
spec 9318 8798 9319
* 112 7114
+ 148 9321
* 127 7092
+ 146 9323
= 9324 1
+ 7090 9321
+ 7115 9323
= 9327 8462
= 9323 1
* 5 561
* 17 7085
= 9331 70
refl 9330
law 9333
subst 9332 561 7092 7507 9334
* 7090 17
* 7115 1
* 17 6961
= 9337 9338
spec 8526 112 8527
spec 9339 17 9340
* 148 17
* 146 112
= 9343 7602
refl 9342
law 9345
subst 9344 148 7090 7843 9346
= 1 9343
* 146 1
* 127 70
= 9349 9350
spec 7818 5 7819
spec 9351 17 9352
subst 9348 9342 9321 9353 9346
subst 9329 9342 9336 9347 9354
subst 9329 9336 9330 9341 9355
subst 9329 9330 8798 9335 9356
refl 9326
law 9358
subst 9328 9321 8798 9357 9359
+ 1 9323
= 9324 9361
refl 9322
law 9363
subst 9362 148 7090 7843 9364
subst 9325 9326 9316 9360 9365
* 127 25
+ 146 6961
= 9367 9368
* 225 8
+ 6963 6617
= 9370 9371
all 9372
spec 74 112 1046
spec 9373 5 9374
spec 9369 7114 9375
subst 9315 9322 9316 9366 9376
subst 9315 9316 9290 9320 9377
refl 9312
law 9379
subst 9314 9306 9290 9378 9380
+ 1 9309
= 9310 9382
= 9308 1
* 51 7114
+ 377 9385
+ 1365 7889
= 9387 1
+ 5 9385
+ 17 7889
= 9390 25
spec 56 7114 1046
refl 9389
law 9393
subst 9391 9385 7114 9392 9394
+ 1 7889
= 9387 9396
refl 9386
law 9398
subst 9397 377 5 7903 9399
subst 9388 9389 9295 9395 9400
spec 7910 7114 7916
subst 9384 9386 9295 9401 9402
refl 9307
law 9404
subst 9383 9305 9295 9403 9405
subst 9311 9312 9299 9381 9406
spec 8010 9295 8011
subst 9298 9307 9299 9407 9408
subst 9298 9299 9292 9304 9409
* 3759 9282
* 3789 9284
= 9412 8008
= 9284 1
* 3815 5
* 3759 17
= 9416 1
+ 377 69
+ 1365 561
= 9419 1
+ 5 69
+ 17 561
= 9422 25
refl 9421
law 9424
subst 9423 69 7114 8699 9425
= 9419 8823
refl 9418
law 9428
subst 9427 377 5 7903 9429
subst 9420 9421 9295 9426 9430
= 7989 7992
spec 6623 17 6624
spec 9432 5 9433
subst 9417 9418 9295 9431 9434
= 9284 8430
refl 9282
law 9437
subst 9436 168 3815 3849 9438
subst 9414 9415 9295 9435 9439
refl 9411
law 9441
subst 9413 9282 9295 9440 9442
* 1 9284
= 9285 9444
subst 9445 246 3759 7479 9288
subst 9294 9411 9296 9443 9446
subst 9294 9296 9292 9410 9447
subst 9293 9283 9292 9448 9288
+ 5 7090
* 3815 9450
+ 17 7115
* 3759 9452
= 9453 1
+ 7114 8798
+ 9450 9455
+ 7092 8897
+ 9452 9457
= 9458 1
+ 7090 9455
+ 5 9460
+ 7115 9457
+ 17 9462
= 9463 25
= 9462 1
+ 7114 9316
+ 7115 8897
+ 7092 9467
= 9468 8490
refl 9466
law 9470
subst 9469 9316 9290 9320 9471
+ 7115 8490
+ 7092 8462
= 9473 9474
+ 7228 8
+ 7228 1
+ 5 9477
= 9476 9478
all 9479
spec 34 7090 1046
spec 9480 7114 9481
spec 9475 8798 9482
subst 9465 9466 9291 9472 9483
refl 9461
law 9485
subst 9464 9460 9291 9484 9486
+ 9452 1
+ 17 8462
= 9488 9489
spec 6360 7090 6361
spec 9490 9455 9491
subst 9459 9461 9292 9487 9492
* 51 9450
* 17 9450
+ 9494 9495
* 51 9452
* 112 9452
+ 9497 9498
= 9499 1
+ 9450 9495
+ 9452 9498
= 9502 9488
= 9498 1
+ 69 8933
* 112 7115
+ 561 9506
= 9507 1
+ 7114 8933
+ 7092 9506
= 9510 8490
= 9506 1
* 7114 112
spec 8564 112 8565
* 561 127
= 9515 6953
refl 8943
law 9517
subst 9516 69 7114 8699 9518
= 1 9515
spec 8841 112 8842
subst 9520 8943 8933 9521 9518
subst 9512 8943 9513 9519 9522
subst 9512 9513 8798 9514 9523
refl 9509
law 9525
subst 9511 8933 8798 9524 9526
+ 1 9506
= 9507 9528
refl 9505
law 9530
subst 9529 69 7114 8699 9531
subst 9508 9509 9455 9527 9532
* 112 25
+ 561 505
= 9534 9535
spec 7315 5 7316
spec 9536 7090 9537
subst 9504 9505 9455 9533 9538
refl 9501
law 9540
subst 9503 9495 9455 9539 9541
+ 1 9498
= 9499 9543
= 9497 1
+ 377 8601
* 51 7115
+ 1365 9547
= 9548 1
+ 5 8601
+ 17 9547
= 9551 25
spec 56 7090 1046
refl 9550
law 9554
subst 9552 8601 7090 9553 9555
+ 1 9547
= 9548 9557
refl 9546
law 9559
subst 9558 377 5 7903 9560
subst 9549 9550 9450 9556 9561
spec 7910 7090 7916
subst 9545 9546 9450 9562 9563
refl 9496
law 9565
subst 9544 9494 9450 9564 9566
subst 9500 9501 9456 9542 9567
spec 9432 9450 9433
subst 9454 9496 9456 9568 9569
subst 9454 9456 9292 9493 9570
* 3815 9136
* 3759 1231
= 9573 7989
= 1231 1
* 3759 5
* 3789 17
= 9577 1
+ 377 148
+ 1365 146
= 9580 1
+ 5 148
+ 17 146
= 9583 25
refl 9582
law 9585
subst 9584 148 7090 7843 9586
+ 1 146
= 9580 9588
refl 9579
law 9590
subst 9589 377 5 7903 9591
subst 9581 9582 9450 9587 9592
spec 8010 5 8011
subst 9578 9579 9450 9593 9594
= 1231 8430
refl 9136
law 9597
subst 9596 246 3759 7479 9598
subst 9575 9576 9450 9595 9599
refl 9572
law 9601
subst 9574 9136 9450 9600 9602
* 1 1231
= 9279 9604
refl 9273
law 9606
subst 9605 168 3815 3849 9607
subst 9281 9572 9451 9603 9608
subst 9281 9451 9292 9571 9609
subst 9281 9292 9283 9449 9610
subst 9281 9283 2814 9289 9611
subst 9280 9273 2814 9612 9607
* 5410 1
= 9614 9154
= 1 9276
= 9276 1
* 393 246
* 9618 2814
* 450 223
* 9620 5410
* 1 5410
= 9621 9622
* 450 1
= 9624 9211
spec 66 393 1046
spec 9625 246 9626
refl 9619
law 9628
subst 9623 9618 2814 9627 9629
= 1 9621
* 9620 1
* 450 234
= 9632 9633
* 787 5
* 9635 1
* 787 59
= 9636 9637
all 9638
spec 86 393 1046
spec 9639 246 9640
spec 9634 2814 9641
subst 9631 9619 9274 9642 9629
subst 9617 9619 9095 9630 9643
refl 9274
law 9645
subst 9616 9274 9095 9644 9646
refl 9096
law 9648
subst 9615 9095 9274 9647 9649
subst 9278 2814 9273 9613 9650
* 1231 1
* 2453 9652
* 9279 9624
= 9653 9654
* 4570 59
* 787 1
* 231 9657
= 9656 9658
all 9659
* 2961 59
* 1149 70
= 9661 9662
all 9663
all 9664
spec 567 168 1046
spec 9665 393 9666
spec 9660 9136 9667
spec 9655 9137 9668
subst 9272 9275 9096 9651 9669
refl 9158
law 9671
subst 9271 9158 9096 9670 9672
refl 9152
law 9674
subst 9270 9096 9158 9673 9675
subst 9157 9160 9143 9268 9676
+ 9149 1
= 9150 9678
refl 9148
law 9680
subst 9679 9094 9097 1046 9681
subst 9151 9152 9143 9677 9682
+ 9129 1
* 5411 9684
+ 9149 9246
= 9685 9686
* 9118 8
+ 9119 9252
= 9688 9689
all 9690
spec 74 2815 1046
spec 9691 9138 9692
spec 9687 1 9693
subst 9146 9148 9143 9683 9694
mp 9144 9145 9695
intro 9696
mp 9135 9140 9697
intro 9698
mp 9127 1046 9699
intro 9700
gen 9701
mp 9100 9116 9702
intro 9703
dne 9704
mp 9093 1046 9705
intro 9706
gen 9707
mp 9001 9084 9708
intro 9709
dne 9710
mp 8998 1046 9711
intro 9712
gen 9713
mp 218 1046 9714
intro 9715
dne 9716
intro 9717
intro 9718
intro 9719
intro 9720
gen 9721
gen 9722
gen 9723
gen 9724
mp 605 8988 9725
intro 9726
* 7085 69
= 9728 1
* 112 83
* 112 69
* 127 9731
= 9732 1
* 112 7417
* 146 148
= 1 9735
spec 9351 70 9352
refl 563
law 9738
subst 9736 563 9734 9737 9739
= 9732 6961
= 9731 1
* 17 148
= 1 9743
= 9743 1
= 9743 70
refl 7417
law 9747
subst 9746 70 8430 8550 9748
subst 9745 8931 8794 8952 9749
subst 9744 7417 8794 9750 9748
* 17 64
= 9321 1
* 1 69
= 9330 59
refl 9754
law 9756
subst 9755 69 7114 8699 9757
* 8430 5
spec 8542 5 8543
* 70 5
= 9342 8430
refl 9761
law 9763
subst 9762 70 8430 8550 9764
= 1 9342
spec 8525 5 8555
subst 9766 9761 9752 9767 9764
subst 9753 9761 9759 9765 9768
subst 9753 9759 9754 9760 9769
subst 9753 9754 8794 9758 9770
= 9731 505
refl 83
law 9773
subst 9772 59 64 8518 9774
subst 9742 9752 8794 9771 9775
subst 9742 8794 7417 9751 9776
refl 9730
law 9778
subst 9741 83 7417 9777 9779
subst 9733 9734 563 9740 9780
spec 7817 59 7820
subst 9729 9730 563 9781 9782
gen 9783
gen 9784
gen 9785
gen 9786
mp 568 9727 9787
intro 9788
spec 550 1 1046
mp 496 9790 1046
* 168 1
* 17 8427
s 9793
= 9792 9794
imp 9795 89
all 9796
imp 9797 89
s 59
* 6 9799
= 9800 554
spec 9796 9799 1046
s 64
* 193 9803
* 1 1
* 1 9805
s 9806
= 9804 9807
subst 2709 5 193 1046 2711
s 6
* 6 5
s 9811
* 9810 9812
= 9813 1
+ 9805 9806
+ 9805 9815
+ 9805 9816
+ 1 9817
+ 1 9818
+ 1 9819
+ 51 9820
+ 51 9821
* 193 193
* 193 9823
s 9824
* 6 6
* 6 9826
s 9827
= 1 9828
= 9828 1
+ 9821 51
+ 552 553
+ 552 9832
+ 552 9833
+ 5 9834
+ 5 9835
+ 5 9836
+ 51 9837
+ 9838 51
= 9839 1
+ 9820 51
+ 51 9841
+ 9837 51
+ 51 9843
= 9844 341
= 9843 1
+ 51 9819
+ 1 9847
spec 7945 9819 7947
+ 9819 51
+ 1 9850
+ 9836 51
+ 5 9852
= 9853 8
= 9852 1
+ 51 9818
+ 1 9856
spec 7945 9818 7947
+ 9818 51
+ 1 9859
+ 9835 51
+ 5 9861
= 9862 8
= 9861 1
+ 51 9817
+ 1 9865
spec 7945 9817 7947
+ 9817 51
+ 1 9868
+ 9834 51
+ 5 9870
= 9871 8
= 9870 1
+ 51 9816
+ 9805 9874
+ 552 341
+ 552 1
+ 51 9877
= 9876 9878
+ 8427 8
+ 8427 1
+ 5 9881
= 9880 9882
all 9883
spec 34 9805 1046
spec 9884 51 9885
spec 9879 9816 9886
+ 9816 51
+ 9805 9888
+ 9833 51
+ 552 9890
= 9891 9877
= 9890 1
+ 51 9815
+ 9805 9894
spec 9879 9815 9886
+ 9815 51
+ 9805 9897
+ 9832 51
+ 552 9899
= 9900 9877
= 9899 1
+ 51 9806
+ 9805 9903
spec 9879 9806 9886
+ 9806 51
+ 9805 9906
+ 553 51
+ 552 9908
= 9909 9877
+ 553 1
+ 1 553
= 9911 9912
spec 15 9806 1046
spec 9913 51 9914
refl 9907
law 9916
subst 9910 9906 9903 9915 9917
+ 9832 1
+ 552 9911
= 9919 9920
+ 8427 5
+ 9922 1
= 9923 9880
all 9924
spec 23 9805 1046
spec 9925 9806 9926
spec 9921 51 9927
subst 9902 9907 9904 9918 9928
subst 9902 9904 9894 9905 9929
refl 9898
law 9931
subst 9901 9897 9894 9930 9932
+ 9833 1
+ 552 9919
= 9934 9935
spec 9925 9815 9926
spec 9936 51 9937
subst 9893 9898 9895 9933 9938
subst 9893 9895 9874 9896 9939
refl 9889
law 9941
subst 9892 9888 9874 9940 9942
+ 9834 1
+ 552 9934
= 9944 9945
spec 9925 9816 9926
spec 9946 51 9947
subst 9873 9889 9875 9943 9948
subst 9873 9875 9865 9887 9949
refl 9869
law 9951
subst 9872 9868 9865 9950 9952
+ 9835 1
+ 5 9944
= 9954 9955
spec 22 9817 6403
spec 9956 51 9957
subst 9864 9869 9866 9953 9958
subst 9864 9866 9856 9867 9959
refl 9860
law 9961
subst 9863 9859 9856 9960 9962
+ 9836 1
+ 5 9954
= 9964 9965
spec 22 9818 6403
spec 9966 51 9967
subst 9855 9860 9857 9963 9968
subst 9855 9857 9847 9858 9969
refl 9851
law 9971
subst 9854 9850 9847 9970 9972
+ 9837 1
+ 5 9964
= 9974 9975
spec 22 9819 6403
spec 9976 51 9977
subst 9846 9851 9848 9973 9978
subst 9846 9848 9821 9849 9979
refl 9842
law 9981
subst 9845 9841 9821 9980 9982
+ 9838 1
+ 51 9974
= 9984 9985
spec 3923 9820 3924
spec 9986 51 9987
subst 9840 9842 9822 9983 9988
s 9821
= 1 9839
+ 9821 0
s 9992
+ 9838 0
s 9994
= 9995 193
add0 9821
law 9997
refl 9993
law 9999
subst 9996 9992 9821 9998 10000
addS 9821 0
law 10002
subst 9840 9993 9990 10001 10003
refl 9831
law 10005
subst 9991 9831 9990 10004 10006
= 9828 193
= 9827 1
+ 1 9805
+ 1 10010
+ 51 10011
* 341 10012
+ 5 552
+ 5 10014
+ 51 10015
* 1822 10016
= 10017 1
+ 1 9816
+ 10012 10019
+ 5 9833
+ 10016 10021
= 10022 1
+ 10011 10019
+ 51 10024
+ 10015 10021
+ 51 10026
= 10027 341
= 10026 1
+ 10010 10019
+ 1 10030
+ 10014 10021
+ 5 10032
= 10033 8
= 10032 1
+ 9805 10019
+ 1 10036
+ 552 10021
+ 5 10038
= 10039 8
+ 552 8
+ 5 9877
= 10041 10042
spec 9884 1 9885
spec 10043 9816 10044
refl 10037
law 10046
subst 10040 10036 9818 10045 10047
+ 10014 1
= 10049 10042
spec 22 9805 6403
spec 10050 10019 10051
subst 10035 10037 9819 10048 10052
refl 10031
law 10054
subst 10034 10030 9819 10053 10055
+ 10015 1
+ 5 10049
= 10057 10058
spec 22 10010 6403
spec 10059 10019 10060
subst 10029 10031 9820 10056 10061
refl 10025
law 10063
subst 10028 10024 9820 10062 10064
+ 10016 1
+ 51 10057
= 10066 10067
spec 3923 10011 3924
spec 10068 10019 10069
subst 10023 10025 9821 10065 10070
* 51 10012
* 1 10012
+ 10072 10073
* 51 10016
* 5 10016
+ 10075 10076
= 10077 1
+ 10012 10073
+ 10016 10076
= 10080 10066
= 10076 1
* 1 10011
+ 52 10083
* 5 10015
+ 6454 10085
= 10086 1
+ 1 10083
+ 5 10085
= 10089 8
= 10085 1
* 1 10010
+ 9805 10092
* 5 10014
+ 552 10094
= 10095 9877
* 5 8
+ 552 59
= 10097 10098
spec 73 1 6508
spec 10099 9805 10100
refl 10093
law 10102
subst 10096 10092 9815 10101 10103
spec 10099 10010 10100
subst 10091 10093 9816 10104 10105
refl 10088
law 10107
subst 10090 10083 9816 10106 10108
+ 1 10085
= 10086 10110
refl 10084
law 10112
subst 10111 52 1 6516 10113
subst 10087 10088 10019 10109 10114
spec 6523 10011 6524
subst 10082 10084 10019 10115 10116
refl 10079
law 10118
subst 10081 10073 10019 10117 10119
+ 1 10076
= 10077 10121
= 10075 1
* 51 10011
+ 8598 10124
* 51 10015
+ 8598 10126
= 10127 1
+ 51 10124
+ 51 10126
= 10130 341
= 10126 1
* 51 10010
+ 55 10133
* 51 10014
+ 377 10135
= 10136 1
+ 1 10133
+ 5 10135
= 10139 8
= 10135 1
* 51 9805
+ 55 10142
* 51 552
+ 377 10144
= 10145 1
+ 1 10142
+ 5 10144
= 10148 8
spec 56 9805 1046
refl 10147
law 10151
subst 10149 10142 9805 10150 10152
+ 1 10144
= 10145 10154
refl 10143
law 10156
subst 10155 55 1 7020 10157
subst 10146 10147 10010 10153 10158
spec 7914 1 7915
spec 7913 9805 10160
subst 10141 10143 10010 10159 10161
refl 10138
law 10163
subst 10140 10133 10010 10162 10164
+ 1 10135
= 10136 10166
refl 10134
law 10168
subst 10167 55 1 7020 10169
subst 10137 10138 10011 10165 10170
spec 7913 10010 10160
subst 10132 10134 10011 10171 10172
refl 10129
law 10174
subst 10131 10124 10011 10173 10175
+ 1 10126
= 10127 10177
refl 10125
law 10179
subst 10178 8598 51 8613 10180
subst 10128 10129 10012 10176 10181
spec 8620 10011 8621
subst 10123 10125 10012 10182 10183
refl 10074
law 10185
subst 10122 10072 10012 10184 10186
subst 10078 10079 10020 10120 10187
spec 6623 1 6624
spec 6622 10012 10189
subst 10018 10074 10020 10188 10190
subst 10018 10020 9821 10071 10191
* 341 9823
* 1822 9826
= 10194 6620
= 9826 1
* 341 341
* 1822 1822
= 10198 1
+ 341 10010
spec 3922 10010 9054
* 1 341
+ 8618 10202
* 51 1822
* 5 1822
+ 10204 10205
= 10206 1
+ 341 10202
+ 1822 10205
= 10209 3766
= 10205 1
+ 52 9805
+ 6454 552
+ 1 552
= 10213 10214
refl 10212
law 10216
subst 10215 52 1 6516 10217
spec 6523 1 6524
subst 10211 10212 10010 10218 10219
refl 10208
law 10221
subst 10210 10202 10010 10220 10222
+ 1 10205
= 10206 10224
= 10204 1
+ 8598 377
= 10227 1
+ 51 55
+ 51 377
= 10230 341
refl 10229
law 10232
subst 10231 55 1 7020 10233
+ 1 377
= 10227 10235
refl 8619
law 10237
subst 10236 8598 51 8613 10238
subst 10228 10229 341 10234 10239
spec 8620 1 8621
subst 10226 8619 341 10240 10241
refl 10203
law 10243
subst 10225 8618 341 10242 10244
subst 10207 10208 10200 10223 10245
spec 6622 341 10189
subst 10199 10203 10200 10246 10247
subst 10199 10200 10012 10201 10248
* 341 193
* 1822 6
= 10251 6620
refl 10250
law 10253
subst 10252 193 341 9073 10254
* 1 6
= 9826 10256
refl 9823
law 10258
subst 10257 193 341 9073 10259
subst 10196 10250 10197 10255 10260
subst 10196 10197 10012 10249 10261
refl 10193
law 10263
subst 10195 9823 10012 10262 10264
* 1 9826
= 9827 10266
refl 9824
law 10268
subst 10267 193 341 9073 10269
subst 10009 10193 10013 10265 10270
subst 10009 10013 9821 10192 10271
refl 9825
law 10273
subst 10008 9824 9821 10272 10274
subst 9830 9990 9831 10007 10275
subst 9830 9831 9822 9989 10276
subst 9829 9825 9822 10277 10274
+ 51 341
+ 51 10010
* 10279 10280
+ 51 1822
+ 51 10014
* 10282 10283
= 10284 1
+ 1 10019
+ 51 10286
+ 10280 10287
+ 5 10021
+ 51 10289
+ 10283 10290
= 10291 1
+ 10010 10287
+ 51 10293
+ 10014 10290
+ 51 10295
= 10296 341
= 10295 1
+ 9805 10287
+ 1 10299
+ 552 10290
+ 5 10301
= 10302 8
= 10301 1
+ 9805 10286
+ 51 10305
+ 552 10289
+ 51 10307
= 10308 341
= 10307 1
spec 10043 10019 10044
subst 10310 10037 9819 10048 10311
refl 10306
law 10313
subst 10309 10305 9819 10312 10314
spec 9879 10286 9886
subst 10304 10306 9847 10315 10316
refl 10300
law 10318
subst 10303 10299 9847 10317 10319
spec 10050 10287 10051
subst 10298 10300 9848 10320 10321
subst 10298 9848 9821 9849 10322
refl 10294
law 10324
subst 10297 10293 9821 10323 10325
+ 10283 1
+ 51 10049
= 10327 10328
spec 3923 10010 3924
spec 10329 10287 10330
subst 10292 10294 9822 10326 10331
* 51 10280
* 341 10280
+ 10333 10334
* 51 10283
* 1822 10283
+ 10336 10337
= 10338 1
+ 10280 10334
+ 10283 10337
= 10341 10327
= 10337 1
+ 1 9815
+ 10280 10344
+ 5 9832
+ 10283 10346
= 10347 1
+ 10010 10344
+ 51 10349
+ 10014 10346
+ 51 10351
= 10352 341
= 10351 1
+ 9805 10344
+ 1 10355
+ 552 10346
+ 5 10357
= 10358 8
spec 10043 9815 10044
refl 10356
law 10361
subst 10359 10355 10019 10360 10362
spec 10050 10344 10051
subst 10354 10356 10286 10363 10364
refl 10350
law 10366
subst 10353 10349 10286 10365 10367
spec 10329 10344 10330
subst 10348 10350 10287 10368 10369
* 1 10280
+ 10333 10371
* 5 10283
+ 10336 10373
= 10374 1
+ 10280 10371
+ 10283 10373
= 10377 10327
= 10373 1
+ 52 10092
+ 6454 10094
= 10381 1
+ 1 10092
+ 5 10094
= 10384 8
refl 10383
law 10386
subst 10385 10092 9815 10101 10387
+ 1 10094
= 10381 10389
refl 10380
law 10391
subst 10390 52 1 6516 10392
subst 10382 10383 10344 10388 10393
spec 6523 10010 6524
subst 10379 10380 10344 10394 10395
refl 10376
law 10397
subst 10378 10371 10344 10396 10398
+ 1 10373
= 10374 10400
= 10336 1
+ 8598 10133
+ 8598 10135
= 10404 1
+ 51 10133
+ 51 10135
= 10407 341
refl 10406
law 10409
subst 10408 10133 10010 10162 10410
= 10404 10166
refl 10403
law 10413
subst 10412 8598 51 8613 10414
subst 10405 10406 10280 10411 10415
spec 8620 10010 8621
subst 10402 10403 10280 10416 10417
refl 10372
law 10419
subst 10401 10333 10280 10418 10420
subst 10375 10376 10345 10399 10421
spec 6622 10280 10189
subst 10343 10372 10345 10422 10423
subst 10343 10345 10287 10370 10424
refl 10340
law 10426
subst 10342 10334 10287 10425 10427
+ 1 10337
= 10338 10429
refl 10335
law 10431
subst 10430 10333 10280 10418 10432
subst 10339 10340 10288 10428 10433
* 10282 1
+ 55 6620
= 10435 10436
spec 6623 341 6624
spec 10437 10280 10438
subst 10285 10335 10288 10434 10439
subst 10285 10288 9822 10332 10440
* 193 1
s 10442
* 10279 10443
* 10282 9812
= 10445 10435
= 9812 1
+ 10010 51
+ 10014 51
= 10449 1
+ 51 9805
+ 1 10451
spec 7945 9805 7947
+ 9805 51
+ 1 10454
+ 552 51
+ 5 10456
= 10457 8
= 9877 10214
spec 15 9805 1046
spec 10459 51 10460
refl 10455
law 10462
subst 10458 10454 10451 10461 10463
spec 10050 51 10051
subst 10450 10455 10452 10464 10465
subst 10450 10452 10280 10453 10466
s 10010
= 1 10449
+ 10010 0
s 10470
+ 10014 0
s 10472
= 10473 193
add0 10010
law 10475
refl 10471
law 10477
subst 10474 10470 10010 10476 10478
addS 10010 0
law 10480
subst 10450 10471 10468 10479 10481
refl 10448
law 10483
subst 10469 10448 10468 10482 10484
= 9812 193
= 9811 1
* 341 1
* 1822 5
= 10489 1
+ 55 9805
+ 377 552
= 10492 10214
refl 10491
law 10494
subst 10493 55 1 7020 10495
spec 6622 1 10189
subst 10490 10491 10010 10496 10497
= 9811 64
refl 10442
law 10500
subst 10499 193 341 9073 10501
subst 10487 10488 10010 10498 10502
refl 10443
law 10504
subst 10486 10442 10010 10503 10505
subst 10447 10468 10448 10485 10506
subst 10447 10448 10280 10467 10507
refl 10444
law 10509
subst 10446 10443 10280 10508 10510
* 1 9812
= 9813 10512
s 193
= 9810 1
+ 341 51
+ 1822 51
= 10517 1
+ 51 3948
+ 51 9030
= 10520 341
refl 10519
law 10522
subst 10521 3948 341 9059 10523
spec 3922 51 9054
subst 10518 10519 10279 10524 10525
s 341
= 1 10517
+ 341 0
s 10529
+ 1822 0
s 10531
= 10532 193
add0 341
law 10534
refl 10530
law 10536
subst 10533 10529 341 10535 10537
addS 341 0
law 10539
subst 10518 10530 10527 10538 10540
refl 10516
law 10542
subst 10528 10516 10527 10541 10543
= 9810 193
refl 10514
law 10546
subst 10545 193 341 9073 10547
subst 10515 10527 10516 10544 10548
subst 10515 10516 10279 10526 10549
* 10514 10443
refl 10551
law 10552
subst 10513 10514 10279 10550 10553
subst 9814 10444 10281 10511 10554
subst 9814 10281 9822 10441 10555
subst 9814 9822 9825 10278 10556
subst 9808 193 5 9809 10557
mp 9801 9802 10558
intro 10559
mp 9798 1046 10560
intro 10561
gen 10562
mp 196 9791 10563
intro 10564
dne 10565
intro 10566
gen 10567
mp 560 9789 10568
intro 10569
spec 198 1 1046
= 0 1
imp 10572 89
imp 496 10573
spec 189 0 1046
spec 10574 1 10575
mp 496 10576 1046
subst 901 1 0 1046 2097
mp 10572 10577 10578
intro 10579
mp 192 10571 10580
intro 10581
gen 10582
mp 551 10570 10583
intro 10584
= 8 246
imp 10586 89
all 10587
imp 10588 89
imp 10589 535
imp 496 10590
all 10591
imp 10592 539
imp 10593 89
imp 10594 89
imp 496 10595
imp 10596 89
imp 10597 89
all 10598
imp 10599 89
imp 547 10600
all 10601
= 8 0
imp 10603 89
all 10604
imp 10605 89
imp 10606 535
imp 496 10607
all 10608
imp 10609 200
imp 10610 89
imp 10611 89
imp 496 10612
imp 10613 89
imp 10614 89
all 10615
imp 10616 89
ind 547
= 59 168
imp 10619 89
all 10620
imp 10621 89
imp 10606 10622
imp 496 10623
all 10624
imp 102 89
imp 10625 10626
imp 10627 89
imp 10628 89
imp 345 10629
imp 10630 89
spec 10615 193 1046
mp 345 1046 9003
= 341 0
imp 10634 89
all 10635
imp 10636 89
spec 181 0 1046
imp 108 496
imp 492 10639
all 10640
spec 125 51 1046
spec 10641 1 10642
spec 10640 0 10643
mp 496 10644 1046
mp 10606 10645 1046
mp 10637 10638 10646
intro 10647
dne 10648
intro 10649
intro 10650
gen 10651
mp 10625 1046 10652
mp 102 10653 5767
intro 10654
mp 10628 10633 10655
intro 10656
mp 10631 10632 10657
intro 10658
mp 10617 10618 10659
= 8 223
imp 10661 89
all 10662
imp 10663 89
imp 10664 535
imp 496 10665
all 10666
imp 747 89
imp 10667 10668
imp 10669 89
imp 10670 89
imp 496 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
* 5 168
= 341 10677
imp 10678 89
all 10679
imp 10680 89
* 17 246
= 59 10682
imp 10683 89
all 10684
imp 10685 89
imp 10589 10686
imp 496 10687
all 10688
= 113 10677
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
imp 10689 10694
imp 10695 89
imp 10696 89
imp 10681 10697
imp 10698 89
spec 10674 10256 1046
= 341 168
imp 10701 89
all 10702
imp 10703 89
spec 503 1 1046
spec 502 6 10705
mp 496 10706 1046
spec 345 5 1046
mp 10704 10707 10708
mp 10681 1046 10709
= 1 168
imp 10711 89
= 70 112
imp 10713 89
all 10714
imp 10715 89
= 70 148
imp 10717 89
all 10718
imp 10719 89
imp 10716 10720
spec 516 1 1046
spec 515 5 10722
spec 10721 168 10723
imp 424 620
imp 496 10725
spec 10726 1 1046
mp 496 10727 1046
spec 518 17 8309
spec 209 168 8307
mp 10589 10730 1046
mp 10712 10731 1046
mp 263 10729 10732
mp 531 10728 10733
mp 535 10724 10734
mp 10686 1046 10735
intro 10736
= 64 10677
spec 10684 5 1046
= 8430 10682
subst 901 1 168 1046 2097
* 1 246
= 251 10742
spec 66 168 1046
spec 10743 5 10744
subst 10740 168 1 10741 10745
mp 10738 10739 10746
intro 10747
mp 10686 1046 10748
intro 10749
mp 10712 10737 10750
intro 10751
dne 10752
intro 10753
intro 10754
gen 10755
mp 10689 1046 10756
= 8 10677
imp 10758 89
all 10759
imp 10760 89
spec 3744 1 3745
spec 3989 10256 10762
mp 121 10763 1046
spec 526 1 1046
spec 525 6 10765
mp 10704 10766 10708
mp 10761 10764 10767
mp 10693 10757 10768
intro 10769
mp 10696 10710 10770
intro 10771
mp 10699 10700 10772
intro 10773
intro 10774
mp 121 1046 1046
intro 10776
intro 10777
mp 540 1046 10778
intro 10779
dne 10780
mp 121 10775 10781
intro 10782
mp 538 1046 1046
intro 10784
intro 10785
mp 540 1046 10786
intro 10787
dne 10788
mp 538 10783 10789
intro 10790
mp 541 1046 1046
intro 10792
intro 10793
mp 543 1046 10794
intro 10795
dne 10796
mp 541 10791 10797
intro 10798
mp 543 1046 5155
intro 10800
dne 10801
mp 496 10799 10802
intro 10803
mp 544 10804 1046
mp 10676 1046 10805
intro 10806
gen 10807
mp 546 1046 10808
intro 10809
dne 10810
intro 10811
gen 10812
mp 10602 10660 10813
gen 10814
mp 549 10585 10815
intro 10816
+ 6457 1
= 10818 69
imp 10819 89
all 10820
imp 10821 89
= 25 6457
imp 10823 89
all 10824
imp 10825 89
= 113 7301
imp 10827 89
all 10828
imp 10829 89
+ 7301 1
= 10831 5
imp 10832 89
all 10833
imp 10834 89
imp 10835 121
imp 10830 10836
spec 3990 6454 3991
spec 10837 59 10838
= 5 6454
spec 3944 6454 3945
= 1 6457
refl 6454
law 10843
subst 10842 6454 5 6480 10844
mp 10840 10841 10845
mp 10826 10839 10846
= 10831 148
imp 10848 89
all 10849
imp 10850 89
imp 496 10851
imp 8120 10852
= 147 7312
imp 10854 89
all 10855
imp 10856 89
imp 108 10857
imp 2993 10858
all 10859
= 1080 112
imp 10861 89
all 10862
imp 10863 89
* 225 17
+ 10865 1
= 10866 148
imp 10867 89
all 10868
imp 10869 89
imp 108 10870
imp 10864 10871
all 10872
all 10873
spec 157 5 1046
spec 10874 5 10875
spec 10860 51 10876
spec 10853 1 10877
mp 5190 10878 5192
mp 496 10879 1046
mp 10822 10847 10880
intro 10881
gen 10882
gen 10883
mp 527 10817 10884
intro 10885
+ 3826 1
= 10887 9030
imp 10888 89
all 10889
imp 10890 89
= 7180 18
imp 10892 89
all 10893
imp 10894 89
imp 10895 1002
all 10896
spec 166 5 1046
spec 10897 1 10898
spec 164 51 10899
= 169 9030
imp 10901 89
all 10902
imp 10903 89
= 10887 168
imp 10905 89
all 10906
imp 10907 89
+ 3830 1
= 10909 246
imp 10910 89
all 10911
imp 10912 89
= 10909 5
imp 10914 89
all 10915
imp 10916 89
imp 2193 10917
imp 10913 10918
+ 6632 1
= 10920 17
imp 10921 89
all 10922
imp 10923 89
= 10920 5
imp 10925 89
all 10926
imp 10927 89
imp 108 10928
imp 10924 10929
all 10930
spec 125 9030 1046
spec 10931 6 10932
spec 10919 3948 10933
= 9030 6
imp 9033 10917
spec 110 9030 1046
spec 10936 6 10937
refl 6
law 10939
subst 10711 6 1822 9047 10940
subst 9033 1822 6 10941 9031
mp 10935 10938 10942
mp 10908 10934 10943
= 7 9030
imp 10945 89
all 10946
imp 10947 89
= 392 168
imp 10949 89
all 10950
imp 10951 89
imp 186 2193
imp 10952 10953
spec 2206 193 2207
spec 10954 3948 10955
mp 173 10956 1046
= 193 3948
imp 9057 186
spec 110 193 1046
spec 10959 3948 10960
subst 9060 3948 341 9059 9071
subst 9057 341 3948 10962 9073
mp 10958 10961 10963
mp 10948 10957 10964
mp 10904 10944 10965
mp 10891 10900 10966
intro 10967
gen 10968
gen 10969
mp 520 10886 10970
intro 10971
= 6961 561
imp 10973 89
all 10974
imp 10975 89
* 112 64
= 10977 69
spec 10974 64 1046
* 127 7114
= 10980 1
* 505 5
* 7312 17
= 10983 8430
refl 10982
law 10985
subst 10984 505 17 1046 10986
= 1 10983
spec 7818 1 7819
spec 7347 5 10989
subst 10988 10982 10977 10990 10986
subst 10981 10982 69 10987 10991
mp 10978 10979 10992
intro 10993
mp 10976 1046 10994
intro 10995
gen 10996
mp 508 1046 10997
intro 10998
dne 10999
intro 11000
gen 11001
gen 11002
gen 11003
mp 517 10972 11004
intro 11005
+ 8598 1
= 11007 69
imp 11008 89
all 11009
imp 11010 89
= 341 8598
imp 11012 89
all 11013
imp 11014 89
= 11007 5
imp 11016 89
all 11017
imp 11018 89
imp 11019 496
imp 11015 11020
spec 10641 8598 10642
spec 11021 59 11022
= 51 8598
spec 4013 8598 4014
= 1 8598
refl 8598
law 11027
subst 11026 8598 51 8613 11028
mp 11024 11025 11029
mp 11015 11023 11030
= 11007 148
imp 11032 89
all 11033
imp 11034 89
imp 496 11035
imp 681 11036
= 5982 7312
imp 11038 89
all 11039
imp 11040 89
imp 108 11041
imp 572 11042
all 11043
spec 5997 5 5998
spec 11044 51 11045
spec 11037 1 11046
mp 492 11047 1046
mp 496 11048 1046
mp 11011 11031 11049
intro 11050
intro 11051
gen 11052
gen 11053
mp 504 11006 11054
intro 11055
= 5 1837
= 17 1853
+ 225 127
= 1 11059
imp 2975 11060
all 4137
imp 2068 11062
imp 398 3016
imp 3009 11064
imp 1144 11065
all 11066
all 11067
all 11068
imp 1254 4247
all 11070
imp 3025 11071
all 11072
imp 11069 11073
imp 3002 11074
all 4423
imp 3034 11076
all 11077
imp 4178 11078
imp 1192 11079
all 11080
all 4435
imp 424 11082
all 11083
imp 420 11084
imp 1275 11085
all 11086
all 11087
spec 435 127 1046
spec 11088 112 11089
spec 11081 5 11090
spec 11075 1 11091
mp 449 11092 1046
mp 458 11093 1046
spec 11063 112 11094
mp 2993 11095 3055
spec 11061 17 11096
mp 472 11097 1046
intro 11098
mp 474 1046 3062
intro 11100
dne 11101
mp 472 11099 11102
intro 11103
mp 458 1046 1046
intro 11105
intro 11106
mp 474 1046 11107
intro 11108
dne 11109
mp 458 11104 11110
intro 11111
mp 475 1046 1046
intro 11113
intro 11114
mp 477 1046 11115
intro 11116
dne 11117
mp 475 11112 11118
intro 11119
mp 477 1046 3086
intro 11121
dne 11122
mp 449 11120 11123
intro 11124
mp 478 11125 1046
mp 11058 1046 11126
intro 11127
gen 11128
mp 480 1046 11129
intro 11130
dne 11131
mp 11057 1046 11132
intro 11133
gen 11134
mp 483 1046 11135
intro 11136
dne 11137
intro 11138
gen 11139
gen 11140
gen 11141
mp 488 11056 11142
intro 11143
+ 225 6
= 1 11145
imp 3130 11146
all 11147
imp 3114 11148
imp 429 11149
all 11150
= 1 6639
imp 3161 11152
all 11153
imp 3149 11154
ind 429
= 1 4239
refl 6639
law 11158
subst 11157 6639 127 6644 11159
imp 1434 104
imp 3204 11161
= 169 1467
imp 11163 89
all 11164
imp 11165 89
+ 1472 17
= 225 11167
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
imp 11166 11172
imp 11173 89
imp 1480 104
imp 11174 11175
all 11176
imp 4596 104
imp 1392 11178
all 11179
all 11180
= 450 326
imp 11182 89
all 11183
imp 11184 89
imp 11185 89
imp 325 11186
imp 11187 89
imp 11188 104
imp 1329 11189
all 11190
all 11191
all 11192
spec 339 17 1046
spec 11193 5 11194
spec 11181 0 11195
spec 11177 1 11196
spec 11162 127 11197
mp 3161 11198 1046
mp 1379 11199 1046
subst 104 127 6639 11160 11200
intro 11201
gen 11202
intro 11203
mp 11155 11156 11204
+ 393 168
= 5 11206
+ 450 246
= 1 11208
= 169 401
imp 11210 89
all 11211
imp 11212 89
+ 406 17
= 225 11214
imp 11215 89
all 11216
imp 11217 89
imp 11218 89
imp 11213 11219
imp 11220 89
+ 9810 1
= 11222 401
imp 11223 89
all 11224
imp 11225 89
+ 406 6
= 225 11227
imp 11228 89
all 11229
imp 11230 89
imp 11231 89
imp 11226 11232
imp 11233 89
+ 3115 1
= 11235 3323
imp 11236 89
all 11237
imp 11238 89
+ 3328 168
= 393 11240
imp 11241 89
all 11242
imp 11243 89
imp 11244 89
imp 11239 11245
imp 11246 89
imp 3348 9057
imp 11247 11248
all 3377
imp 2467 104
imp 4569 11251
all 11252
all 11253
= 820 314
imp 11255 89
all 11256
imp 11257 89
imp 11258 89
imp 312 11259
imp 11260 89
= 820 326
imp 11262 89
all 11263
imp 11264 89
imp 11265 89
imp 325 11266
imp 11267 89
imp 11268 104
imp 11261 11269
all 11270
all 11271
all 11272
spec 339 127 1046
spec 11273 112 11274
spec 11254 168 11275
spec 11250 193 11276
spec 11249 5 11277
= 193 193
imp 398 3348
imp 3477 11280
imp 3481 11281
= 450 5274
imp 11283 89
all 11284
imp 11285 89
imp 11286 89
imp 5273 11287
imp 11288 89
imp 398 3375
imp 11289 11290
imp 3485 11291
all 11292
* 399 450
s 11294
= 7 11295
imp 11296 89
all 11297
imp 11298 89
* 1 11295
+ 11300 5
= 787 11301
imp 11302 89
all 11303
imp 11304 89
imp 11305 89
imp 11299 11306
imp 11307 89
imp 398 11308
imp 4569 11309
imp 1196 11310
all 11311
all 11312
spec 11313 17 1046
spec 11293 1 11314
spec 11282 193 11315
mp 397 11316 1046
mp 333 11317 1046
refl 193
law 11319
mp 11279 11318 11320
mp 11234 11278 11321
mp 11221 11322 1046
= 1 6240
= 1 6248
= 193 11208
imp 11325 11326
+ 787 6
= 193 11328
imp 4422 11329
all 11330
spec 375 393 1046
spec 11331 17 11332
spec 11327 1 11333
= 7 3464
imp 11335 89
all 11336
imp 11337 89
+ 3469 5
= 393 11339
imp 11340 89
all 11341
imp 11342 89
imp 11343 89
imp 11338 11344
imp 11345 89
imp 11346 11325
= 113 393
imp 11348 89
all 11349
imp 11350 89
spec 3741 225 3746
mp 3739 11352 3748
mp 397 11353 1046
mp 11351 1046 11354
spec 11347 1 11355
mp 333 11356 1046
mp 11324 11334 11357
subst 9057 193 11206 11358 11320
subst 11209 193 5 11323 11359
mp 11207 1046 11360
intro 11361
gen 11362
mp 3269 3286 11363
intro 11364
dne 11365
intro 11366
gen 11367
intro 11368
intro 11369
gen 11370
mp 11151 11205 11371
intro 11372
intro 11373
gen 11374
gen 11375
gen 11376
gen 11377
mp 436 11144 11378
intro 11379
s 18
s 1837
= 11382 1
+ 51 3801
+ 112 168
= 1 11385
= 11385 1
+ 17 1822
+ 112 3815
= 11389 1
+ 51 1837
= 11391 341
refl 9019
law 11393
subst 11392 18 3801 3881 11394
spec 3907 5 3913
subst 11390 9019 11384 11395 11396
= 11385 113
refl 371
law 11399
subst 11398 6 1822 9047 11400
subst 11387 11388 11384 11397 11401
subst 11386 371 11384 11402 11400
+ 3801 51
+ 3761 51
= 11405 1
+ 5 3815
= 3733 3898
spec 6710 51 6711
spec 11408 17 11409
+ 5 3826
+ 17 3830
= 11412 25
refl 11411
law 11414
subst 11413 3826 3815 3829 11415
+ 3761 1
= 11417 7160
spec 6360 17 6361
spec 11418 51 11419
subst 11406 11411 11407 11416 11420
subst 11406 11407 11384 11410 11421
s 3801
= 1 11405
+ 3801 0
s 11425
+ 3761 0
s 11427
= 11428 193
add0 3801
law 11430
refl 11426
law 11432
subst 11429 11425 3801 11431 11433
addS 3801 0
law 11435
subst 11406 11426 11423 11434 11436
refl 11404
law 11438
subst 11424 11404 11423 11437 11439
= 11382 193
refl 11381
law 11442
subst 11441 18 3801 3881 11443
subst 11383 11423 11404 11440 11444
subst 11383 11404 11384 11422 11445
subst 11383 11384 371 11403 11446
= 6 193
subst 11448 1 18 1046 11320
subst 9057 11381 371 11447 11449
intro 11450
gen 11451
gen 11452
gen 11453
mp 376 11380 11454
intro 11455
imp 301 89
all 11457
+ 659 5
= 11459 17
imp 11460 89
all 11461
imp 11462 89
imp 11463 89
imp 325 11464
imp 11465 89
imp 11466 89
all 11467
imp 11468 89
* 193 5
spec 357 11470 1046
spec 11469 17 11471
imp 3269 89
spec 3268 1 1046
= 11459 225
imp 11475 89
all 11476
imp 11477 89
imp 11478 89
imp 325 11479
imp 11480 89
imp 11481 333
* 585 1
+ 11483 5
= 11484 393
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
imp 1529 11489
imp 11490 89
imp 11491 1538
all 11492
= 294 450
imp 11494 89
all 11495
imp 11496 89
imp 11497 89
imp 283 11498
imp 11499 89
imp 11500 3279
all 11501
all 11502
spec 362 112 1046
spec 11503 17 11504
spec 11493 5 11505
spec 11482 1 11506
mp 301 11507 1046
mp 292 11474 11508
intro 11509
mp 11473 1046 11510
intro 11511
gen 11512
mp 11458 11472 11513
intro 11514
dne 11515
gen 11516
gen 11517
gen 11518
mp 369 11456 11519
intro 11520
mp 283 1046 1046
intro 11522
intro 11523
mp 300 1046 11524
intro 11525
dne 11526
mp 283 1046 11527
mp 298 1046 1046
intro 11529
intro 11530
mp 300 1046 11531
intro 11532
dne 11533
spec 316 1 1046
+ 5878 17
= 11536 42
= 659 313
spec 66 279 1046
spec 11538 1 11539
refl 294
law 11541
subst 11537 293 284 11540 11542
= 1 11536
subst 11544 294 127 1046 11542
subst 2781 294 285 11543 11545
mp 286 11535 11546
intro 11547
mp 318 1046 11548
intro 11549
gen 11550
mp 297 11534 11551
intro 11552
dne 11553
mp 289 11528 11554
intro 11555
intro 11556
gen 11557
gen 11558
gen 11559
gen 11560
mp 363 11521 11561
intro 11562
= 264 168
imp 11564 89
all 11565
imp 11566 89
imp 11567 89
imp 263 11568
imp 11569 89
imp 11570 89
all 11571
imp 11572 89
imp 356 11573
all 11574
+ 9792 5
= 11576 0
imp 11577 89
all 11578
imp 11579 89
imp 11580 89
imp 1072 11581
imp 11582 89
imp 11583 89
all 11584
imp 11585 89
ind 356
+ 58 0
= 11588 0
imp 11589 89
all 11590
imp 11591 89
imp 11592 89
imp 345 11593
imp 11594 89
spec 11584 0 1046
* 193 0
+ 11597 0
= 11598 0
spec 11590 0 1046
* 6 0
+ 11601 0
= 11602 1
mul0 193
law 11604
add0 11597
law 11606
subst 11603 11597 0 11605 11607
mp 11599 11600 11608
intro 11609
mp 11592 10633 11610
intro 11611
mp 11595 11596 11612
intro 11613
mp 11586 11587 11614
+ 234 5
= 11616 246
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
imp 2296 11621
imp 11622 89
imp 11623 89
all 11624
imp 11625 89
mp 350 1046 1046
intro 11627
intro 11628
mp 352 1046 11629
intro 11630
dne 11631
+ 9200 5
= 11633 223
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
imp 8189 11638
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
= 6 246
imp 11644 89
= 11235 223
imp 11646 89
all 11647
imp 11648 89
+ 234 168
= 11650 246
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
imp 11649 11655
imp 11656 89
spec 11641 6 1046
imp 9029 89
+ 399 1
= 11660 5
imp 11661 89
all 11662
imp 11663 89
imp 11659 11664
imp 2193 11665
spec 210 6 1046
spec 11666 246 11667
mp 5198 11668 1046
mp 11645 11669 1046
mp 11649 1046 11670
+ 251 6
= 11672 168
spec 11652 1 1046
+ 231 168
= 11675 1
s 264
+ 231 17
s 11678
= 11679 193
refl 11677
law 11681
subst 11680 264 17 1046 11682
addS 251 5
law 11684
subst 11676 11677 168 11683 11685
mp 11673 11674 11686
intro 11687
mp 11654 11671 11688
intro 11689
mp 11657 11658 11690
intro 11691
mp 11643 1046 11692
intro 11693
+ 234 0
= 11695 246
imp 11696 89
all 11697
imp 11698 89
imp 11699 89
imp 5975 11700
imp 11701 89
spec 11641 0 1046
spec 345 112 1046
mp 5975 1046 11704
* 246 193
+ 11706 0
= 11707 168
spec 11697 193 1046
* 223 6
+ 11710 0
= 11711 1
+ 251 246
+ 231 223
= 11714 1
+ 64 1
+ 64 168
= 11716 11717
= 1 223
subst 10711 6 246 1046 10940
refl 246
law 11721
subst 11719 246 6 11720 11722
+ 58 6
refl 11724
law 11725
subst 11718 6 246 11723 11726
subst 11715 11672 168 11686 11727
mulS 246 1
law 11729
add0 11706
law 11731
subst 11712 11706 11713 11730 11732
subst 11712 11713 168 11728 11733
mp 11708 11709 11734
intro 11735
mp 11699 11705 11736
intro 11737
mp 11702 11703 11738
intro 11739
mp 11643 1046 11740
intro 11741
mp 11645 11694 11742
intro 11743
dne 11744
mp 11643 1046 11745
intro 11746
gen 11747
mp 349 11632 11748
intro 11749
dne 11750
intro 11751
mp 263 1046 1046
intro 11753
intro 11754
mp 352 1046 11755
intro 11756
dne 11757
mp 263 11752 11758
mp 11626 1046 11759
intro 11760
gen 11761
mp 355 1046 11762
intro 11763
dne 11764
intro 11765
gen 11766
mp 11575 11615 11767
gen 11768
mp 358 11563 11769
intro 11770
imp 97 345
spec 175 0 1046
spec 11772 1 11773
mp 97 11774 8084
gen 11775
mp 346 11771 11776
intro 11777
+ 659 17
= 11779 225
imp 11780 89
all 11781
imp 11782 89
imp 11783 89
imp 312 11784
imp 11785 89
+ 6023 112
= 11787 393
imp 11788 89
all 11789
imp 11790 89
imp 11791 89
imp 5859 11792
imp 11793 89
+ 6023 5
= 11795 393
imp 11796 89
all 11797
imp 11798 89
imp 11799 89
imp 11338 11800
imp 11801 89
imp 11802 2088
imp 11794 11803
+ 6035 17
= 11805 450
imp 11806 89
all 11807
imp 11808 89
imp 11809 89
imp 5273 11810
imp 11811 89
+ 6035 5
= 11813 450
imp 11814 89
all 11815
imp 11816 89
imp 11817 89
imp 3658 11818
imp 11819 89
imp 11820 104
imp 11812 11821
all 11822
= 252 787
imp 11824 89
all 11825
imp 11826 89
imp 11827 89
imp 250 11828
imp 11829 89
= 264 787
imp 11831 89
all 11832
imp 11833 89
imp 11834 89
imp 263 11835
imp 11836 89
imp 11837 104
imp 11830 11838
all 11839
all 11840
spec 276 127 1046
spec 11841 278 11842
spec 11823 5 11843
spec 11804 1 11844
imp 11346 11802
+ 6057 5
= 11847 450
imp 11848 89
all 11849
imp 11850 89
imp 11851 89
imp 705 11852
imp 11853 89
imp 714 11854
all 11855
= 787 285
imp 11857 89
all 11858
imp 11859 89
imp 11860 89
imp 283 11861
imp 11862 89
= 294 787
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
imp 283 11868
imp 11869 89
imp 11863 11870
all 11871
all 11872
spec 305 127 1046
spec 11873 112 11874
spec 11856 17 11875
spec 11846 5 11876
mp 321 11877 1046
mp 11786 11845 11878
spec 11846 1 11876
mp 333 11880 1046
mp 11481 11879 11881
intro 11882
intro 11883
gen 11884
gen 11885
gen 11886
gen 11887
gen 11888
mp 340 11778 11889
intro 11890
mp 291 1046 11524
intro 11892
dne 11893
mp 283 1046 11894
spec 11781 1 1046
= 11536 1
subst 11897 285 127 5800 11543
mp 295 11896 11898
intro 11899
mp 11783 1046 11900
intro 11901
gen 11902
mp 288 5790 11903
intro 11904
dne 11905
mp 298 11895 11906
intro 11907
intro 11908
gen 11909
gen 11910
gen 11911
gen 11912
mp 306 11891 11913
intro 11914
imp 236 89
all 11916
= 112 17
= 232 11678
= 6407 2046
= 127 112
imp 11920 11921
= 6633 13
= 225 5
imp 11923 11924
all 11925
spec 46 112 1046
spec 11926 17 11927
spec 11922 231 11928
+ 2961 127
= 11930 1
= 393 1
+ 9200 112
+ 2961 112
= 11933 11934
imp 531 2088
imp 121 11936
spec 214 5 1046
spec 11937 1 11938
= 392 226
imp 11940 89
all 11941
imp 11942 89
= 224 1127
imp 11944 89
all 11945
imp 11946 89
+ 1149 112
= 11948 393
+ 9200 127
= 11950 393
imp 11951 204
imp 11949 11952
imp 11947 11953
= 437 1179
imp 11955 89
all 11956
imp 11957 89
+ 1201 127
= 11959 450
* 1127 1
+ 11961 225
= 11962 450
imp 11963 204
imp 11960 11964
imp 11958 11965
all 11966
= 1128 1262
imp 11968 89
all 11969
imp 11970 89
+ 1285 225
= 11972 787
* 1179 1
+ 11974 17
= 11975 787
imp 11976 204
imp 11973 11977
imp 11971 11978
all 11979
all 11980
= 224 1739
imp 11982 89
all 11983
imp 11984 89
* 1262 5
+ 11986 112
= 11987 820
* 1262 1
+ 11989 17
= 11990 820
imp 11991 204
imp 11988 11992
imp 11985 11993
all 11994
all 11995
all 11996
= 232 1276
= 235 1276
imp 11999 204
imp 11998 12000
imp 230 12001
all 12002
all 12003
all 12004
all 12005
spec 244 225 1046
spec 12006 127 12007
spec 11997 17 12008
spec 11981 112 12009
spec 11967 1 12010
spec 11954 5 12011
mp 11943 12012 1046
mp 236 12013 1046
mp 233 12014 1046
mp 108 11939 12015
= 437 1127
imp 12017 89
all 12018
imp 12019 89
= 11930 393
= 11933 393
imp 12022 531
imp 12021 12023
imp 12020 12024
= 1128 1179
imp 12026 89
all 12027
imp 12028 89
+ 1201 225
= 12030 450
+ 11961 127
= 12032 450
imp 12033 204
imp 12031 12034
imp 12029 12035
all 12036
= 1180 1262
imp 12038 89
all 12039
imp 12040 89
+ 1285 393
= 12042 787
imp 12043 11977
imp 12041 12044
all 12045
all 12046
spec 11997 112 12008
spec 12047 17 12048
spec 12037 5 12049
spec 12025 1 12050
mp 230 12051 1046
mp 233 12052 1046
mp 236 12053 1046
mp 204 12016 12054
subst 2709 5 1 12055 2711
subst 901 1 5 12056 2097
refl 11678
law 12058
subst 11935 5 1 12057 12059
= 1 11948
refl 235
law 12062
subst 12061 235 225 1046 12063
subst 11932 235 11678 12060 12064
subst 11931 225 11678 12065 1046
mp 11919 11929 12066
mp 11918 1046 12067
intro 12068
gen 12069
mp 11917 1046 12070
intro 12071
dne 12072
mp 37 1046 12073
intro 12074
gen 12075
mp 255 1046 12076
intro 12077
dne 12078
intro 12079
mp 268 1046 1046
intro 12081
intro 12082
mp 270 1046 12083
intro 12084
dne 12085
mp 268 12080 12086
intro 12087
mp 270 1046 11755
intro 12089
dne 12090
mp 263 12088 12091
intro 12092
mp 271 12093 1046
intro 12094
mp 256 1046 1046
intro 12096
intro 12097
mp 258 1046 12098
intro 12099
dne 12100
mp 256 12095 12101
intro 12102
mp 250 1046 1046
intro 12104
intro 12105
mp 258 1046 12106
intro 12107
dne 12108
mp 250 12103 12109
intro 12110
mp 259 12111 1046
intro 12112
intro 12113
gen 12114
gen 12115
gen 12116
gen 12117
mp 277 11915 12118
intro 12119
s 11930
+ 12121 1
= 12122 11930
imp 12123 89
all 12124
imp 12125 89
spec 181 232 1046
+ 11948 1
= 12128 11930
imp 12129 89
all 12130
imp 12131 89
= 12122 11948
imp 12133 89
all 12134
imp 12135 89
* 1127 112
+ 12137 225
s 12138
+ 12139 1
* 1127 17
+ 12141 127
= 12140 12142
imp 12143 89
all 12144
imp 12145 89
+ 12142 1
= 12147 5
imp 12148 89
all 12149
imp 12150 89
= 12140 5
imp 12152 89
all 12153
imp 12154 89
imp 12151 12155
imp 12146 12156
* 1179 127
+ 12158 393
s 12159
+ 12160 1
= 12161 17
imp 12162 89
all 12163
imp 12164 89
= 12161 5
imp 12166 89
all 12167
imp 12168 89
imp 108 12169
imp 12165 12170
all 12171
s 232
spec 125 12173 1046
spec 12172 235 12174
spec 12157 232 12175
+ 2961 226
+ 12177 1
= 12178 11948
imp 12179 89
all 12180
imp 12181 89
= 12122 12177
imp 12183 89
all 12184
imp 12185 89
+ 12137 1127
= 12140 12187
imp 12188 89
all 12189
imp 12190 89
+ 12187 1
= 12192 5
imp 12193 89
all 12194
imp 12195 89
imp 12196 12155
imp 12191 12197
spec 12172 11714 12174
spec 12198 235 12199
+ 2961 223
+ 12201 1
= 12202 12177
imp 12203 89
all 12204
imp 12205 89
= 12122 12201
imp 12207 89
all 12208
imp 12209 89
+ 12137 226
= 12140 12211
imp 12212 89
all 12213
imp 12214 89
+ 12211 1
= 12216 5
imp 12217 89
all 12218
imp 12219 89
imp 12220 12155
imp 12215 12221
+ 231 246
spec 12172 12223 12174
spec 12222 11714 12224
= 12173 12223
= 12121 1
imp 12227 12155
spec 110 12173 1046
spec 12228 12223 12229
= 1 12201
addS 231 112
law 12232
refl 12223
law 12234
subst 12231 12223 12173 12233 12235
mp 12226 12230 12236
mp 12210 12225 12237
+ 2961 1
= 12239 2961
imp 12240 89
all 12241
imp 12242 89
+ 12137 1
= 12244 12137
imp 12245 89
all 12246
imp 12247 89
+ 12137 5
= 12216 12249
imp 12250 89
all 12251
imp 12252 89
imp 1807 12253
imp 12248 12254
+ 12158 1
= 12256 12158
imp 12257 89
all 12258
imp 12259 89
+ 12158 17
+ 12261 1
+ 12158 5
= 12262 12263
imp 12264 89
all 12265
imp 12266 89
imp 108 12267
imp 12260 12268
all 12269
* 1262 225
+ 12271 1
= 12272 112
imp 12273 89
all 12274
imp 12275 89
+ 12271 17
+ 12277 1
= 12278 135
imp 12279 89
all 12280
imp 12281 89
imp 108 12282
imp 12276 12283
all 12284
all 12285
spec 144 231 1046
spec 12286 231 12287
spec 12270 246 12288
spec 12255 223 12289
spec 92 231 1046
mp 12243 12290 12291
mp 230 12292 1046
mp 12206 12238 12293
mp 12186 12200 12294
+ 1149 1
= 12296 11948
imp 12297 89
all 12298
imp 12299 89
= 12178 1149
imp 12301 89
all 12302
imp 12303 89
= 12192 12141
imp 12305 89
all 12306
imp 12307 89
+ 12141 1
= 12309 5
imp 12310 89
all 12311
imp 12312 89
imp 12313 12196
imp 12308 12314
+ 12158 1179
+ 12316 1
= 12317 17
imp 12318 89
all 12319
imp 12320 89
= 12317 5
imp 12322 89
all 12323
imp 12324 89
imp 108 12325
imp 12321 12326
all 12327
spec 125 11714 1046
spec 12328 234 12329
spec 12315 235 12330
* 226 168
+ 12332 1
= 12333 1149
imp 12334 89
all 12335
imp 12336 89
= 12178 12332
imp 12338 89
all 12339
imp 12340 89
* 1127 246
= 12192 12342
imp 12343 89
all 12344
imp 12345 89
+ 12342 1
= 12347 5
imp 12348 89
all 12349
imp 12350 89
imp 12351 12196
imp 12346 12352
spec 12328 11710 12329
spec 12353 234 12354
= 11714 11710
= 12177 1
imp 12357 12196
spec 110 11714 1046
spec 12358 11710 12359
= 1 12332
mulS 223 5
law 12362
refl 11710
law 12364
subst 12361 11710 11714 12363 12365
mp 12356 12360 12366
mp 12341 12355 12367
= 437 226
imp 12369 89
all 12370
imp 12371 89
= 1128 1127
imp 12373 89
all 12374
imp 12375 89
= 12347 1201
imp 12377 89
all 12378
imp 12379 89
imp 2193 12380
imp 12376 12381
= 1180 1179
imp 12383 89
all 12384
imp 12385 89
* 1179 17
+ 12387 1
= 12388 1285
imp 12389 89
all 12390
imp 12391 89
imp 108 12392
imp 12386 12393
all 12394
= 1263 112
imp 12396 89
all 12397
imp 12398 89
* 1262 17
+ 12400 1
= 12401 148
imp 12402 89
all 12403
imp 12404 89
imp 108 12405
imp 12399 12406
all 12407
all 12408
spec 157 223 1046
spec 12409 223 12410
spec 12395 6 12411
spec 12382 1 12412
spec 92 223 1046
mp 12372 12413 12414
mp 186 12415 1046
mp 12337 12368 12416
mp 12304 12331 12417
= 235 235
spec 12298 17 1046
mp 12419 12420 12063
intro 12421
mp 12300 12418 12422
mp 12182 12295 12423
mp 12136 12176 12424
= 235 232
= 11948 1
imp 12427 12151
spec 110 235 1046
spec 12428 232 12429
= 1 11930
refl 232
law 12432
subst 12431 232 225 1046 12433
subst 12427 225 232 12434 1046
mp 12426 12430 12435
mp 12132 12425 12436
mp 12126 12127 12437
intro 12438
imp 204 89
spec 221 1 1046
spec 220 5 12441
mp 12440 12442 1046
mp 186 12439 12443
intro 12444
dne 12445
intro 12446
intro 12447
intro 12448
gen 12449
gen 12450
gen 12451
gen 12452
gen 12453
gen 12454
mp 245 12120 12455
intro 12456
imp 901 89
spec 209 5 8307
mp 204 12459 4059
spec 3944 1 3945
subst 901 1 5 1046 2097
mp 104 12461 12462
mp 108 1046 12463
intro 12464
mp 12458 12460 12465
intro 12466
gen 12467
gen 12468
mp 222 12457 12469
intro 12470
spec 2206 1 2207
spec 2239 5 12472
spec 2680 1 2681
mp 108 12474 1046
mp 187 12475 1046
mp 186 12473 12476
mp 204 12477 1046
mp 2184 2185 12478
intro 12479
dne 12480
intro 12481
intro 12482
gen 12483
gen 12484
mp 215 12471 12485
intro 12486
mp 192 10571 1046
= 224 112
imp 12489 89
all 12490
imp 12491 89
spec 12490 1 1046
= 1659 1
= 1 133
refl 135
law 12496
subst 12495 135 17 1046 12497
subst 6271 17 135 12498 6278
= 1659 128
+ 51 2046
+ 112 193
+ 127 6
= 1 12503
= 12503 1
+ 127 1822
= 12506 1
+ 51 4128
= 12508 341
spec 6857 1 6858
refl 3906
law 12511
subst 12509 113 2046 12510 12512
+ 127 341
+ 51 128
= 12514 12515
spec 6869 51 6870
spec 12516 1 12517
subst 12507 3906 12501 12513 12518
= 12503 128
refl 12502
law 12521
subst 12520 193 341 9073 12522
subst 12505 3905 12501 12519 12523
subst 12504 12502 12501 12524 12522
+ 3789 5
= 12526 1
= 3790 12515
spec 3923 112 3924
spec 12528 1 12529
subst 12527 3906 12501 12513 12530
= 1659 13
refl 392
law 12533
subst 12532 246 3759 7479 12534
subst 12494 3760 12501 12531 12535
subst 12494 12501 12502 12525 12536
subst 12500 193 5 9809 12537
subst 12494 135 17 12499 12538
mp 2234 12493 12539
intro 12540
mp 12492 1046 12541
intro 12542
gen 12543
mp 196 12488 12544
intro 12545
dne 12546
mp 2237 1046 12547
intro 12548
= 112 1
= 112 113
= 1 3835
refl 3833
law 12553
subst 12552 3833 17 3839 12554
subst 12551 0 1 10578 12555
subst 12550 25 5 1046 12556
mp 37 1046 12557
intro 12558
dne 12559
mp 2237 1046 12560
intro 12561
mp 192 12549 12562
intro 12563
dne 12564
mp 2237 1046 12565
intro 12566
gen 12567
mp 107 1046 12568
intro 12569
dne 12570
intro 12571
intro 12572
gen 12573
gen 12574
mp 211 12487 12575
intro 12576
imp 186 89
= 8 168
imp 12579 89
all 12580
imp 12581 89
imp 12578 12582
all 12583
imp 206 12584
all 12585
imp 97 89
imp 12587 10606
all 12588
ind 206
mp 97 1046 8084
intro 12591
dne 12592
intro 12593
gen 12594
mp 12589 12590 12595
= 25 246
imp 12597 89
all 12598
imp 12599 89
spec 175 1 1046
spec 174 17 12601
imp 10668 424
spec 12603 1 1046
= 224 6
imp 12605 89
all 12606
imp 12607 89
imp 747 12608
spec 175 17 1046
spec 12609 1 12610
mp 121 12611 1046
subst 2203 193 5 9809 12612
mp 2237 1046 12613
intro 12614
mp 539 12604 12615
mp 531 12602 12616
subst 10664 193 5 9809 12617
mp 12600 1046 12618
intro 12619
gen 12620
mp 196 12488 12621
intro 12622
dne 12623
mp 12582 1046 12624
intro 12625
spec 97 6 1046
subst 10589 0 1 10578 12627
mp 12582 1046 12628
intro 12629
mp 192 12626 12630
intro 12631
dne 12632
intro 12633
gen 12634
intro 12635
gen 12636
mp 12586 12596 12637
mp 207 12577 12638
intro 12639
= 193 0
imp 12641 89
imp 11448 89
all 12643
imp 12644 89
imp 12642 12645
imp 198 12646
all 12647
imp 4085 89
= 0 193
imp 12650 89
all 12651
imp 12652 89
imp 12649 12653
ind 198
mp 4085 1046 4103
intro 12656
dne 12657
intro 12658
mp 12654 12655 12659
spec 12643 1 1046
mp 11279 12661 11320
intro 12662
intro 12663
intro 12664
gen 12665
mp 12648 12660 12666
mp 199 12640 12667
intro 12668
mp 186 12473 1046
spec 110 1 1046
spec 109 5 12671
subst 2709 5 1 1046 2711
mp 901 12672 12673
mp 204 12670 12674
mp 2184 2185 12675
intro 12676
intro 12677
gen 12678
gen 12679
mp 190 12669 12680
intro 12681
nz 1
law 12683
+ 5 193
= 12685 4091
+ 1 6
= 12687 4082
= 6 0
imp 12688 12689
+ 1 168
= 12691 13
= 168 5
imp 12692 12693
all 12694
spec 46 193 1046
spec 12695 0 12696
spec 12690 5 12697
= 371 1
= 1 3833
refl 4091
law 12701
subst 12700 4091 5 9037 12702
subst 9016 5 4091 12703 1046
= 11388 1
spec 11408 1 11409
subst 12705 3921 9014 9023 12706
= 371 25
refl 12685
law 12709
subst 12708 193 341 9073 12710
subst 12699 7944 9014 12707 12711
subst 12699 9014 7 9052 12712
subst 12699 7 4091 12704 12713
mp 12686 12698 12714
mp 12641 12684 12715
mp 89 1046 12716
intro 12717
gen 12718
mp 179 1046 12719
intro 12720
dne 12721
intro 12722
gen 12723
mp 182 12682 12724
intro 12725
spec 10950 1 1046
= 1638 193
subst 855 25 5 1046 2075
subst 2709 5 25 12729 2711
s 25
s 135
= 1 12732
= 12732 1
+ 42 51
+ 5 112
+ 12736 51
= 12737 1
+ 1 3815
spec 7945 17 7947
+ 1 3826
+ 5 3830
= 12742 8
refl 12741
law 12744
subst 12743 3826 3815 3829 12745
+ 12736 1
= 12747 6708
spec 22 17 6403
spec 12748 51 12749
subst 12738 12741 12739 12746 12750
subst 12738 12739 3896 12740 12751
s 42
= 1 12737
+ 42 0
s 12755
+ 12736 0
s 12757
= 12758 193
add0 42
law 12760
refl 12756
law 12762
subst 12759 12755 42 12761 12763
addS 42 0
law 12765
subst 12738 12756 12753 12764 12766
refl 12735
law 12768
subst 12754 12735 12753 12767 12769
= 12732 193
refl 12731
law 12772
subst 12771 25 42 3901 12773
subst 12734 12753 12735 12770 12774
subst 12734 12735 3896 12752 12775
subst 12733 12731 3896 12776 12773
subst 3732 3896 12731 12777 3932
subst 12728 25 5 12730 12778
mp 170 12727 12779
intro 12780
mp 10952 1046 12781
intro 12782
gen 12783
mp 107 1046 12784
intro 12785
dne 12786
intro 12787
gen 12788
gen 12789
mp 176 12726 12790
intro 12791
spec 130 1 1046
+ 113 5
= 12794 18
= 7180 113
= 4128 112
imp 12796 12797
= 4675 8
= 4674 5
imp 12799 12800
all 12801
spec 40 113 1046
spec 12802 17 12803
spec 12798 5 12804
+ 4128 17
= 12806 1
+ 1 12736
+ 133 5
= 1 12809
= 12809 1
+ 17 127
+ 12812 5
= 12813 1
+ 5 2046
spec 32 112 6726
+ 17 4128
= 12817 25
refl 6708
law 12819
subst 12818 113 2046 12510 12820
+ 12812 1
+ 17 128
= 12822 12823
spec 6360 112 6361
spec 12824 1 12825
subst 12814 6708 12815 12821 12826
subst 12814 12815 12808 12816 12827
= 12809 13
spec 6857 5 6858
refl 159
law 12831
subst 12829 135 12736 12830 12832
subst 12811 12747 12808 12828 12833
subst 12810 159 12808 12834 12832
+ 2046 5
+ 5 127
+ 12837 17
= 12838 1
+ 1 135
+ 5 133
= 12841 8
refl 12840
law 12843
subst 12842 135 12736 12830 12844
+ 12837 1
= 12846 3909
spec 22 112 6403
spec 12847 5 12848
subst 12839 12840 12808 12845 12849
= 12806 42
refl 12794
law 12852
subst 12851 113 2046 12510 12853
subst 12807 12836 12808 12850 12854
subst 12807 12808 159 12835 12855
subst 12807 159 18 1046 12856
mp 12795 12805 12857
mp 114 12793 12858
intro 12859
mp 132 1046 12860
intro 12861
gen 12862
mp 162 1046 12863
intro 12864
dne 12865
intro 12866
gen 12867
gen 12868
gen 12869
mp 167 12792 12870
intro 12871
* 225 112
+ 12873 1
= 12874 146
imp 12875 89
all 12876
imp 12877 89
* 393 127
+ 12879 1
= 12880 12873
imp 12881 89
all 12882
imp 12883 89
+ 7090 6961
+ 12873 12885
= 12886 146
spec 12882 12885 1046
+ 7115 64
+ 12879 12889
= 12890 7602
refl 425
law 12892
subst 11324 425 127 1046 12893
subst 5797 127 425 12894 5799
* 6240 5
+ 7115 12896
+ 12879 12897
* 6240 1
= 12898 12899
refl 113
law 12901
subst 4129 113 17 1046 12902
subst 6271 17 113 12903 6278
= 12898 1
+ 7090 7228
+ 6284 12906
+ 64 12907
* 425 113
* 6240 4128
= 1 12910
= 12910 1
+ 5 225
* 12913 2046
+ 17 393
* 12915 12837
= 12916 1
+ 64 7090
+ 6284 7228
+ 12918 12919
+ 7114 7115
* 127 393
+ 6303 12922
+ 12921 12923
= 12924 1
+ 7090 12919
+ 64 12926
+ 7115 12923
+ 7114 12928
= 12929 7133
+ 7115 6330
+ 6303 8462
= 12931 12932
spec 9480 6284 9481
spec 12933 7228 12934
refl 12927
law 12936
subst 12930 12926 12907 12935 12937
+ 12921 1
+ 7114 8462
= 12939 12940
spec 7248 7090 7249
spec 12941 12919 12942
subst 12925 12927 12908 12938 12943
* 5 2046
* 225 2046
+ 12945 12946
* 17 12837
* 393 12837
+ 12948 12949
= 12950 1
+ 12918 12946
+ 12921 12949
= 12953 12939
= 12949 1
+ 6617 12873
+ 6934 12879
= 12957 1
+ 6284 12873
+ 6303 12879
= 12960 6330
spec 6941 112 6942
refl 12959
law 12963
subst 12961 12873 7228 12962 12964
+ 1 12879
= 12957 12966
refl 12956
law 12968
subst 12967 6617 6284 6943 12969
subst 12958 12959 12919 12965 12970
* 393 8
+ 6934 6940
= 12972 12973
* 450 8
* 450 5
+ 12976 9624
= 12975 12977
all 12978
spec 74 225 1046
spec 12979 1 12980
spec 12974 112 12981
subst 12955 12956 12919 12971 12982
refl 12952
law 12984
subst 12954 12946 12919 12983 12985
+ 1 12949
= 12950 12987
= 12948 1
+ 59 7090
+ 69 7115
= 12991 9317
refl 12990
law 12993
subst 12992 59 64 8518 12994
spec 6471 1 6472
spec 72 112 12996
subst 12989 12990 12918 12995 12997
refl 12947
law 12999
subst 12988 12945 12918 12998 13000
subst 12951 12952 12920 12986 13001
* 12915 1
+ 70 6940
= 13003 13004
* 135 1
+ 505 59
= 13006 13007
all 13008
spec 80 5 1046
spec 13009 225 13010
spec 13005 2046 13011
subst 12917 12947 12920 13002 13012
subst 12917 12920 12908 12944 13013
* 12913 113
* 12915 4128
= 13016 13003
refl 13015
law 13018
subst 13017 113 2046 12510 13019
* 1 4128
= 12910 13021
spec 6564 5 6565
refl 12909
law 13024
subst 13022 425 12913 13023 13025
subst 12912 13015 12914 13020 13026
subst 12912 12914 12908 13014 13027
subst 12911 12909 12908 13028 13025
+ 6284 7090
+ 64 13030
+ 7228 13031
+ 6303 7115
+ 7114 13033
+ 12922 13034
= 13035 1
+ 7228 13030
+ 64 13037
+ 12922 13033
+ 7114 13039
= 13040 7133
= 13039 1
+ 7228 7090
+ 6284 13043
+ 12922 7115
+ 6303 13045
= 13046 6330
+ 12922 1
+ 1 12922
= 13048 13049
spec 15 7228 1046
spec 13050 7090 13051
refl 13044
law 13053
subst 13047 13043 12906 13052 13054
+ 12922 6330
+ 6303 13048
= 13056 13057
* 225 450
+ 13059 8
+ 13059 1
+ 5 13061
= 13060 13062
all 13063
spec 34 7228 1046
spec 13064 6284 13065
spec 13058 7090 13066
subst 13042 13044 12907 13055 13067
refl 13038
law 13069
subst 13041 13037 12907 13068 13070
+ 12922 7133
+ 7114 13048
= 13072 13073
spec 13064 64 13065
spec 13074 13030 13075
subst 13036 13038 12908 13071 13076
* 425 1
+ 7090 13078
+ 7228 13079
+ 12922 12897
= 13081 13048
= 12897 1
+ 64 6284
+ 7090 13084
+ 7114 6303
+ 7115 13086
= 13087 1
+ 7090 6284
+ 64 13089
+ 7115 6303
+ 7114 13091
= 13092 7133
spec 9318 6284 9319
refl 13090
law 13095
subst 13093 13089 13030 13094 13096
+ 7115 7133
= 13098 12940
spec 9480 64 9481
spec 13099 6284 13100
subst 13088 13090 13031 13097 13101
= 12897 8462
= 12896 1
* 12913 1
* 12915 5
= 13106 1
+ 59 6617
+ 69 6934
= 13109 1
+ 64 6617
+ 7114 6934
= 13112 7133
refl 13111
law 13114
subst 13113 6617 6284 6943 13115
= 13109 6947
refl 13108
law 13118
subst 13117 59 64 8518 13119
subst 13110 13111 13084 13116 13120
spec 13005 1 13011
subst 13107 13108 13084 13121 13122
= 12896 64
refl 13078
law 13125
subst 13124 425 12913 13023 13126
subst 13104 13105 13084 13123 13127
refl 13079
law 13129
subst 13103 13078 13084 13128 13130
subst 13083 13085 13031 13102 13131
refl 13080
law 13133
subst 13082 13079 13031 13132 13134
+ 1 12897
= 12898 13136
+ 12873 13079
refl 13138
law 13139
subst 13137 12873 7228 12962 13140
subst 12905 13080 13032 13135 13141
subst 12905 13032 12908 13077 13142
subst 12905 12908 12909 13029 13143
subst 12900 113 17 12904 13144
subst 12891 425 127 12895 13145
mp 12887 12888 13146
intro 13147
mp 12884 1046 13148
intro 13149
gen 13150
mp 116 1046 13151
intro 13152
dne 13153
mp 12878 1046 13154
intro 13155
gen 13156
mp 131 1046 13157
intro 13158
dne 13159
intro 13160
intro 13161
gen 13162
gen 13163
gen 13164
gen 13165
mp 158 12872 13166
intro 13167
+ 225 112
+ 13169 1
= 13170 133
imp 13171 89
all 13172
imp 13173 89
+ 393 127
+ 13175 1
= 13176 13169
imp 13177 89
all 13178
imp 13179 89
+ 13169 8
= 13181 133
spec 13178 8 1046
+ 13175 18
= 13184 2046
+ 6240 1
= 13184 13186
= 13184 1
+ 112 225
+ 5 13189
+ 1 13190
+ 425 113
+ 6240 4128
= 1 13193
= 13193 1
+ 12913 2046
+ 12915 12837
= 13197 1
+ 1 13189
+ 5 13199
spec 32 13189 6726
+ 225 2046
+ 5 13202
+ 393 12837
+ 17 13204
= 13205 25
= 13204 1
+ 1 13169
+ 5 13175
= 13209 8
spec 6564 112 6565
refl 13208
law 13212
subst 13210 13169 13189 13211 13213
+ 393 8
+ 5 956
= 13215 13216
+ 450 8
+ 5 1100
= 13218 13219
all 13220
spec 34 225 1046
spec 13221 1 13222
spec 13217 112 13223
subst 13207 13208 13199 13214 13224
refl 13203
law 13226
subst 13206 13202 13199 13225 13227
+ 12915 1
+ 17 956
= 13229 13230
spec 6360 225 6361
spec 13231 2046 13232
subst 13198 13203 13200 13228 13233
subst 13198 13200 13191 13201 13234
+ 12913 113
+ 12915 4128
= 13237 13229
refl 13236
law 13239
subst 13238 113 2046 12510 13240
+ 1 4128
= 13193 13242
refl 13192
law 13244
subst 13243 425 12913 13023 13245
subst 13195 13236 13196 13241 13246
subst 13195 13196 13191 13235 13247
subst 13194 13192 13191 13248 13245
+ 13189 13
+ 127 393
+ 13251 3801
= 13252 1
+ 1 12913
+ 112 13254
+ 5 12915
+ 127 13256
= 13257 1
+ 112 12913
+ 1 13259
+ 127 12915
+ 5 13261
= 13262 8
+ 127 25
= 13264 12823
spec 6869 5 6870
spec 13265 225 13266
refl 13260
law 13268
subst 13263 13259 13190 13267 13269
spec 3910 12913 6877
subst 13258 13260 13191 13270 13271
+ 225 13
+ 112 13273
+ 393 3801
+ 127 13275
= 13276 128
= 13275 1
+ 1 425
+ 5 6240
= 13280 8
refl 13279
law 13282
subst 13281 425 12913 13023 13283
spec 13217 5 13223
subst 13278 13279 13254 13284 13285
refl 13274
law 13287
subst 13277 13273 13254 13286 13288
+ 13251 1
+ 127 956
= 13290 13291
+ 425 1
= 13293 6866
all 13294
spec 23 112 1046
spec 13295 225 13296
spec 13292 13 13297
subst 13253 13274 13255 13289 13298
subst 13253 13255 13191 13272 13299
+ 13189 8
+ 13251 18
= 13302 13290
refl 13301
law 13304
subst 13303 8 13 6668 13305
+ 1 18
= 13184 13307
refl 13181
law 13309
subst 13308 13169 13189 13211 13310
subst 13188 13301 13250 13306 13311
subst 13188 13250 13191 13300 13312
subst 13188 13191 13192 13249 13313
subst 13187 113 17 12904 13314
subst 13185 425 127 12895 13315
mp 13182 13183 13316
intro 13317
mp 13180 1046 13318
intro 13319
gen 13320
mp 116 1046 13321
intro 13322
dne 13323
mp 13174 1046 13324
intro 13325
gen 13326
mp 131 1046 13327
intro 13328
dne 13329
intro 13330
intro 13331
gen 13332
gen 13333
gen 13334
gen 13335
mp 145 13168 13336
intro 13337
= 3908 17
spec 10862 8 1046
+ 225 18
= 13341 1
= 13341 13
= 1 4674
subst 13344 4128 112 1046 4815
refl 112
law 13346
subst 8267 112 4128 13345 13347
+ 1 12837
+ 4674 5
= 1 13350
= 13350 1
+ 4991 5
= 13353 1
+ 5 6407
spec 32 127 6726
+ 17 425
= 13357 25
spec 6634 1 6635
refl 3909
law 13360
subst 13358 128 6407 13359 13361
+ 4991 1
+ 17 1080
= 13363 13364
spec 6360 127 6361
spec 13365 1 13366
subst 13354 3909 13355 13362 13367
subst 13354 13355 13349 13356 13368
= 13350 13
spec 6634 5 6635
refl 7180
law 13372
subst 13370 4128 12837 13371 13373
subst 13352 12846 13349 13369 13374
subst 13351 7180 13349 13375 13373
+ 127 13
+ 225 3801
= 13378 1
+ 5 4674
= 13380 8
refl 13242
law 13382
subst 13381 4128 12837 13371 13383
all 13217
spec 34 127 1046
spec 13385 1 13386
spec 6868 5 13387
subst 13379 13242 13349 13384 13388
= 13341 1080
refl 3908
law 13391
subst 13390 8 13 6668 13392
subst 13342 13377 13349 13389 13393
subst 13342 13349 7180 13376 13394
subst 13343 4128 112 13348 13395
subst 13342 113 17 12904 13396
mp 13339 13340 13397
intro 13398
mp 10864 1046 13399
intro 13400
gen 13401
mp 116 1046 13402
intro 13403
dne 13404
mp 1002 1046 13405
intro 13406
gen 13407
mp 116 1046 13408
intro 13409
dne 13410
intro 13411
intro 13412
gen 13413
gen 13414
gen 13415
mp 126 13338 13416
intro 13417
spec 106 0 1046
= 3833 1
subst 13420 5 1 1046 9037
mp 4092 13419 13421
intro 13422
intro 13423
gen 13424
gen 13425
mp 111 13418 13426
intro 13427
= 3948 193
spec 100 51 1046
subst 398 193 341 9073 11320
subst 9061 341 193 13431 9059
mp 13429 13430 13432
intro 13433
gen 13434
mp 103 13428 13435
intro 13436
spec 95 1 1046
mp 3 13438 4046
intro 13439
gen 13440
mp 98 13437 13441
intro 13442
= 4082 1
spec 90 0 1046
mp 13444 13445 4098
intro 13446
gen 13447
mp 93 13443 13448
intro 13449
* 69 193
* 5 193
* 17 13452
= 13451 13453
imp 84 13454
all 13455
* 59 0
* 1 0
* 5 13458
= 13457 13459
ind 84
* 69 0
= 13462 1
* 5 0
* 17 0
= 13465 70
= 1 13464
mul0 1
law 13468
refl 13458
law 13470
subst 13467 13458 0 13469 13471
refl 13464
law 13473
subst 13466 0 13458 13472 13474
= 1 13465
mul0 5
law 13477
subst 13476 13464 0 13478 13474
subst 10572 13464 13459 13475 13479
mul0 59
law 13481
subst 13463 0 13459 13480 13482
mp 13460 13461 13483
* 561 6
= 13485 1
+ 82 69
* 561 5
+ 13488 561
= 13489 1
+ 83 69
+ 9731 561
= 13492 1
+ 59 5
* 17 13494
+ 69 17
* 112 13496
= 13497 505
* 17 6
= 1 13499
mulS 5 1
law 13501
refl 13452
law 13503
subst 13500 13452 13494 13502 13504
refl 13495
law 13506
subst 13498 13494 13452 13505 13507
= 1 13497
+ 69 1
* 112 13510
+ 9731 505
= 13511 13512
spec 7315 59 7316
spec 13513 5 13514
subst 13509 13495 13491 13515 13507
subst 13493 13495 13453 13508 13516
= 13489 8823
refl 13487
law 13519
subst 13518 82 83 1046 13520
subst 13490 13491 13453 13517 13521
mulS 69 1
law 13523
subst 13486 13487 13453 13522 13524
intro 13525
gen 13526
mp 13456 13484 13527
gen 13528
gen 13529
mp 87 13450 13530
intro 13531
* 1837 5
= 13533 1
* 1 18
* 5 1837
= 13536 1
+ 8430 64
+ 7090 7114
= 13539 1
+ 70 64
+ 148 7114
+ 148 1
= 13542 13543
spec 66 1 1046
spec 65 5 13545
refl 13541
law 13547
subst 13544 64 59 13546 13548
+ 1 7114
= 13539 13550
spec 65 17 13545
refl 13538
law 13553
subst 13551 8430 70 13552 13554
subst 13540 13541 77 13549 13555
* 5 113
+ 7090 59
= 13557 13558
spec 73 17 6508
spec 13559 5 13560
subst 13537 13538 77 13556 13561
* 1837 1
* 1 1837
= 13563 13564
spec 66 18 1046
spec 13565 1 13566
subst 13534 13535 77 13562 13567
gen 13568
gen 13569
gen 13570
mp 81 13532 13571
intro 13572
* 17 12685
* 17 193
+ 69 13575
= 13574 13576
imp 72 13577
all 13578
* 5 4082
+ 59 13464
= 13580 13581
ind 72
* 17 4091
= 13584 1
= 69 1
+ 59 0
+ 69 0
= 13588 13510
refl 13587
law 13590
subst 13589 0 13464 13479 13591
= 1 13588
add0 59
law 13594
subst 13593 13587 59 13595 13591
subst 13586 13587 13581 13592 13596
= 13584 70
refl 13580
law 13599
subst 13598 4082 1 4098 13600
subst 13585 59 13581 13597 13601
mp 13582 13583 13602
* 112 371
= 13604 1
* 17 9
* 112 11381
= 13607 1
+ 68 17
* 112 18
+ 13610 112
= 13611 1
+ 71 17
+ 561 148
+ 13614 112
= 13615 1
+ 70 17
+ 69 13617
+ 148 112
+ 561 13619
+ 561 1
= 13620 13621
* 112 6
= 1 13623
mulS 17 1
law 13625
refl 13575
law 13627
subst 13624 13575 13617 13626 13628
refl 13618
law 13630
subst 13622 13617 13575 13629 13631
+ 13614 1
+ 561 13543
= 13633 13634
+ 7085 5
+ 13636 1
+ 7085 8
= 13637 13638
all 13639
spec 23 69 1046
spec 13640 70 13641
spec 13635 17 13642
subst 13616 13618 13576 13632 13643
= 13611 2046
refl 13609
law 13646
subst 13645 68 71 1046 13647
subst 13612 13613 13576 13644 13648
mulS 17 8
law 13650
subst 13608 13609 13576 13649 13651
= 13604 505
addS 5 1
law 13654
refl 13574
law 13656
subst 13653 12685 9 13655 13657
subst 13605 13606 13576 13652 13658
intro 13659
gen 13660
mp 13579 13603 13661
gen 13662
gen 13663
mp 75 13573 13664
intro 13665
= 13452 11470
imp 65 13667
all 13668
= 13458 48
ind 65
= 13464 1
* 0 5
= 1 13673
spec 49 1 1046
refl 48
law 13676
subst 13674 48 0 13675 13677
subst 13672 0 48 13678 13469
mp 13670 13671 13679
= 13499 1
= 13496 1
+ 64 5
* 6 17
= 1 13684
spec 62 1 1046
spec 61 5 13686
refl 11470
law 13688
subst 13685 11470 13683 13687 13689
= 13496 42
refl 13494
law 13692
subst 13691 59 64 1046 13693
subst 13682 13683 11470 13690 13694
subst 13681 13494 11470 13695 13502
intro 13696
gen 13697
mp 13669 13680 13698
gen 13699
mp 67 13666 13700
intro 13701
* 6 193
+ 13452 193
= 13703 13704
imp 61 13705
all 13706
+ 13458 0
= 11597 13708
ind 61
= 11601 1
+ 13464 0
= 1 13712
add0 13458
law 13714
refl 13708
law 13716
subst 13713 13708 13458 13715 13717
subst 10572 13458 13708 13718 13472
subst 13711 0 13708 13719 11605
mp 13709 13710 13720
* 168 6
= 13722 1
+ 9282 168
= 13724 1
+ 60 6
+ 69 5
+ 13727 168
= 13728 1
+ 60 5
s 13730
+ 13727 17
s 13732
= 13733 1
+ 13494 1
s 13735
+ 13496 5
s 13737
= 13738 1
+ 13494 193
+ 13496 6
= 13741 12687
refl 13740
law 13743
subst 13742 13494 13452 13505 13744
= 1 13741
addS 13494 1
law 13747
subst 13746 13740 13736 13748 13744
subst 13739 13740 13704 13745 13749
= 13733 193
+ 13727 1
+ 13510 5
= 13752 13753
+ 647 1
+ 13621 5
= 13755 13756
all 13757
spec 29 59 1046
spec 13758 1 13759
spec 13754 5 13760
refl 13731
law 13762
subst 13751 13730 13735 13761 13763
subst 13734 13736 13704 13750 13764
addS 60 5
law 13766
subst 13729 13731 13704 13765 13767
= 13724 12691
subst 13769 58 60 1046 11726
subst 13725 13726 13704 13768 13770
mulS 6 1
law 13772
subst 13723 11724 13704 13771 13773
intro 13774
gen 13775
mp 13707 13721 13776
gen 13777
mp 63 13702 13778
intro 13779
* 51 193
= 13781 193
imp 56 13782
all 13783
* 51 0
= 13785 0
ind 56
mul0 51
law 13788
mp 13786 13787 13789
* 51 6
= 13791 1
+ 55 51
+ 377 51
= 13794 1
+ 55 0
s 13796
+ 377 0
s 13798
= 13799 1
s 55
= 378 193
refl 13801
law 13803
subst 13802 55 1 1046 13804
= 13799 193
add0 55
law 13807
refl 13797
law 13809
subst 13806 13796 55 13808 13810
subst 13800 13801 193 13805 13811
addS 55 0
law 13813
subst 13795 13797 193 13812 13814
mulS 51 1
law 13816
subst 13792 13793 193 13815 13817
intro 13818
gen 13819
mp 13784 13790 13820
mp 57 13780 13821
intro 13822
= 6454 1
+ 13458 1
+ 13464 5
= 13826 1
= 13826 13
refl 13825
law 13829
subst 13828 13458 0 13469 13830
subst 13827 2 1 4046 13831
mulS 1 0
law 13833
subst 13824 13825 1 13832 13834
gen 13835
mp 54 13823 13836
intro 13837
* 0 193
= 13839 0
imp 49 13840
all 13841
* 0 0
= 13843 0
ind 49
mul0 0
law 13846
mp 13844 13845 13847
* 0 6
= 13849 1
+ 48 0
+ 13673 0
= 13852 1
add0 48
law 13854
subst 13853 48 0 1046 13855
mulS 0 1
law 13857
subst 13850 13851 0 13856 13858
intro 13859
gen 13860
mp 13842 13848 13861
mp 50 13838 13862
intro 13863
= 113 25
imp 13865 11918
= 128 8
= 127 5
imp 13867 13868
all 13869
spec 40 17 1046
spec 13870 5 13871
spec 13866 1 13872
= 135 1
= 12736 1
spec 14 5 9058
subst 13875 13 8 13876 1046
subst 13874 42 8 13877 3901
mp 36 13873 13878
intro 13879
gen 13880
gen 13881
gen 13882
mp 47 13864 13883
intro 13884
+ 17 193
= 13886 12685
imp 13887 37
imp 38 13888
all 13889
= 4091 4082
imp 13891 104
ind 38
subst 13420 4082 1 4098 1046
subst 2088 4091 1 13894 12703
intro 13895
mp 13892 13893 13896
= 12731 9
inj 25 8
law 13899
+ 112 6
= 13901 1
subst 13902 12685 9 13655 1046
= 1 13901
addS 17 1
law 13905
refl 13886
law 13907
subst 13904 13886 12731 13906 13908
subst 12734 13886 9 13903 13909
mp 13898 13900 13910
mp 36 1046 13911
intro 13912
intro 13913
gen 13914
mp 13890 13897 13915
gen 13916
gen 13917
mp 41 13885 13918
intro 13919
+ 112 18
= 13921 1
+ 1837 5
= 13923 1
+ 3801 1
spec 11418 1 11419
= 13923 13
refl 19
law 13928
subst 13927 18 3801 3881 13929
subst 13924 13925 31 13926 13930
= 1 13923
+ 1837 1
= 13933 7159
spec 7182 5 7183
spec 13934 1 13935
subst 13932 19 20 13936 13929
subst 13922 19 31 13931 13937
gen 13938
gen 13939
gen 13940
mp 35 13920 13941
intro 13942
+ 17 13
+ 135 17
= 1 13945
spec 7182 1 7183
spec 6359 5 13947
refl 26
law 13949
subst 13946 26 13944 13948 13950
= 13921 113
refl 20
law 13953
subst 13952 8 13 6668 13954
subst 13922 13944 26 13951 13955
subst 13924 20 26 13956 13936
gen 13957
gen 13958
gen 13959
mp 30 13943 13960
intro 13961
+ 18 193
+ 17 12685
= 13963 13964
imp 21 13965
all 13966
+ 8 0
+ 5 4082
= 13968 13969
ind 21
+ 18 0
= 13972 1
= 1 4091
refl 4082
law 13975
subst 13974 4082 1 4098 13976
refl 8
law 13978
subst 2045 1 4082 13977 13979
add0 8
law 13981
subst 13973 8 13969 13980 13982
mp 13970 13971 13983
+ 1837 6
= 13985 1
s 19
s 13923
= 13988 1
s 20
s 13921
= 13991 1
+ 17 9
+ 112 11381
= 13994 113
= 1 371
subst 13996 12685 9 13655 12710
refl 13993
law 13998
subst 13995 9 12685 13997 13999
= 1 13994
addS 17 8
law 14002
subst 14001 13993 13990 14003 13999
subst 13992 13993 13964 14000 14004
= 13988 193
refl 13987
law 14007
subst 14006 19 20 1046 14008
subst 13989 13990 13964 14005 14009
addS 18 1
law 14011
subst 13986 13987 13964 14010 14012
intro 14013
gen 14014
mp 13967 13984 14015
gen 14016
gen 14017
mp 24 13962 14018
intro 14019
= 12685 9009
imp 14 14021
all 14022
= 4082 2
ind 14
subst 4092 1 2 4049 4098
mp 14024 14025 14026
= 11381 1
s 13
= 1 9012
spec 11 1 1046
spec 10 5 14031
subst 14030 9009 14029 14032 9075
= 11381 193
refl 9
law 14035
subst 14034 8 13 1046 14036
subst 14028 14029 9009 14033 14037
subst 12699 9 9009 14038 13655
intro 14039
gen 14040
mp 14023 14027 14041
gen 14042
mp 16 14020 14043
intro 14044
+ 6 193
s 12685
= 14046 14047
imp 10 14048
all 14049
+ 193 0
= 14051 9062
ind 10
+ 6 0
= 14054 1
subst 11448 1 4082 13977 11320
add0 193
law 14057
subst 14055 193 9062 14056 14058
mp 14052 14053 14059
+ 168 6
= 14061 1
s 7
s 3287
= 14064 1
s 9
s 11381
= 14067 193
refl 14066
law 14069
subst 14068 9 12685 13997 14070
= 14064 193
refl 14063
law 14073
subst 14072 7 9 1046 14074
subst 14065 14066 14047 14071 14075
addS 6 1
law 14077
subst 14062 14063 14047 14076 14078
intro 14079
gen 14080
mp 14050 14060 14081
gen 14082
mp 12 14045 14083
intro 14084
+ 0 193
= 14086 193
imp 3 14087
all 14088
+ 0 0
= 14090 0
ind 3
add0 0
law 14093
mp 14091 14092 14094
+ 0 6
= 14096 1
s 2
s 3186
= 14099 193
refl 14098
law 14101
subst 14100 2 1 1046 14102
addS 0 1
law 14104
subst 14097 14098 193 14103 14105
intro 14106
gen 14107
mp 14089 14095 14108
mp 4 14085 14109"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + n0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((n7 = (Nat.succ n6)) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = (n0 + n1)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + n0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((n7 = (Nat.succ n6)) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + n0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n6) → False)) → False) → (((Nat.succ 0) + n7) = n6)) → ((((∀ n8 : Nat, (((n6 + n8) = (Nat.succ 0)) → False)) → False) → (n7 = 0)) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + n0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n6) → False)) → False) → (((Nat.succ 0) + n7) = n6)) → ((((∀ n8 : Nat, (((n6 + n8) = (Nat.succ 0)) → False)) → False) → (n7 = 0)) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + n0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((n7 = (Nat.succ n6)) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (n2 = (n0 + n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + n0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((n7 = (Nat.succ n6)) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + n0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = n6)) → (((Nat.succ 0) + n7) = n6)) ∧ ((∃ n8 : Nat, ((n6 + n8) = (Nat.succ 0))) → (n7 = 0))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + n0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = n6)) → (((Nat.succ 0) + n7) = n6)) ∧ ((∃ n8 : Nat, ((n6 + n8) = (Nat.succ 0))) → (n7 = 0))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))))))))) :=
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
