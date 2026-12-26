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
= 13 5
= 30 3
= 23 3
imp 109 110
imp 108 111
all 112
all 113
all 114
= 39 13
= 32 5
+ 13 3
= 118 32
imp 119 9
all 120
imp 121 9
+ 5 3
= 123 13
imp 122 124
+ 32 3
= 126 13
imp 127 9
all 128
imp 129 9
= 3 0
imp 130 131
imp 132 9
imp 125 133
imp 134 9
+ 39 3
v n5
= 136 137
imp 138 9
all 139
imp 140 9
= 126 39
imp 141 142
+ 137 3
= 144 39
imp 145 9
all 146
imp 147 9
imp 148 131
imp 149 9
imp 143 150
imp 151 9
imp 135 152
imp 117 153
imp 116 154
all 155
all 156
all 157
all 158
all 159
= 5 0
= 3 13
imp 161 162
+ 1 3
= 164 13
imp 165 9
all 166
imp 167 9
= 31 13
imp 169 9
all 170
imp 171 9
* 13 3
+ 173 5
= 174 32
imp 175 9
all 176
imp 177 9
imp 178 9
imp 172 179
imp 180 9
imp 168 181
imp 182 9
imp 163 183
imp 184 9
= 32 0
= 3 39
imp 186 187
= 164 39
imp 189 9
all 190
imp 191 9
= 31 39
imp 193 9
all 194
imp 195 9
* 39 3
+ 197 5
= 198 137
imp 199 9
all 200
imp 201 9
imp 202 9
imp 196 203
imp 204 9
imp 192 205
imp 206 9
imp 188 207
imp 208 9
imp 185 209
imp 117 210
imp 116 211
all 212
all 213
all 214
all 215
all 216
imp 161 131
= 31 32
imp 219 9
all 220
imp 221 9
* 13 5
+ 223 3
= 224 32
imp 225 9
imp 222 226
imp 227 9
imp 228 9
all 229
imp 230 9
imp 168 231
imp 232 9
imp 218 233
imp 234 9
imp 186 131
= 31 137
imp 237 9
all 238
imp 239 9
* 39 5
+ 241 3
= 242 137
imp 243 9
imp 240 244
imp 245 9
imp 246 9
all 247
imp 248 9
imp 192 249
imp 250 9
imp 236 251
imp 252 9
imp 235 253
imp 117 254
imp 116 255
all 256
all 257
all 258
all 259
all 260
* 5 3
= 262 32
imp 263 9
all 264
imp 265 9
= 262 13
imp 267 9
all 268
imp 269 9
= 262 39
imp 271 9
all 272
imp 273 9
imp 266 270
imp 274 275
all 276
imp 277 9
imp 270 278
imp 279 9
imp 280 9
imp 266 281
imp 282 9
= 262 137
imp 284 9
all 285
imp 286 9
= 262 25
imp 288 9
all 289
imp 290 9
imp 287 270
imp 291 292
all 293
imp 294 9
imp 274 295
imp 296 9
imp 297 9
imp 287 298
imp 299 9
imp 283 300
imp 117 301
imp 116 302
all 303
all 304
all 305
all 306
all 307
* 32 3
= 309 5
imp 310 9
all 311
imp 312 9
= 173 5
imp 314 9
all 315
imp 316 9
= 197 5
imp 318 9
all 319
imp 320 9
imp 313 317
imp 321 322
all 323
imp 324 9
imp 317 325
imp 326 9
imp 327 9
imp 313 328
imp 329 9
* 137 3
= 331 5
imp 332 9
all 333
imp 334 9
* 25 3
= 336 5
imp 337 9
all 338
imp 339 9
imp 335 317
imp 340 341
all 342
imp 343 9
imp 321 344
imp 345 9
imp 346 9
imp 335 347
imp 348 9
imp 330 349
imp 117 350
imp 116 351
all 352
all 353
all 354
all 355
all 356
* 5 5
+ 358 3
= 359 13
imp 360 9
all 361
imp 362 9
* 30 30
= 24 364
imp 365 9
all 366
imp 367 9
imp 368 9
imp 363 369
imp 370 9
= 359 32
imp 372 9
all 373
imp 374 9
= 74 364
imp 376 9
all 377
imp 378 9
imp 379 9
imp 375 380
imp 381 9
imp 371 382
imp 108 383
all 384
all 385
all 386
= 126 1
imp 388 9
all 389
imp 390 9
imp 391 131
= 4 32
imp 393 9
all 394
imp 395 9
v n8
* 5 397
s 398
+ 399 3
= 400 55
imp 401 9
all 402
imp 403 9
+ 60 398
= 39 405
imp 406 9
all 407
imp 408 9
imp 409 9
imp 404 410
imp 411 9
imp 48 412
imp 29 413
all 414
all 415
imp 416 91
imp 417 9
imp 418 9
imp 22 419
imp 420 9
imp 421 9
all 422
imp 423 9
imp 424 9
all 425
imp 426 9
= 123 32
imp 428 9
all 429
imp 430 9
* 5 39
= 74 432
imp 433 9
all 434
imp 435 9
imp 436 9
imp 431 437
imp 438 9
imp 439 9
imp 427 440
imp 441 9
imp 442 9
all 443
imp 444 9
imp 168 445
imp 396 446
imp 447 9
imp 218 448
imp 449 9
imp 450 9
imp 392 451
imp 452 9
= 144 1
imp 454 9
all 455
imp 456 9
imp 457 131
= 4 137
imp 459 9
all 460
imp 461 9
v n10
* 5 463
s 464
+ 465 3
= 466 55
imp 467 9
all 468
imp 469 9
+ 60 464
= 39 471
imp 472 9
all 473
imp 474 9
imp 475 9
imp 470 476
imp 477 9
imp 48 478
imp 29 479
all 480
all 481
imp 482 91
imp 483 9
imp 484 9
imp 22 485
imp 486 9
imp 487 9
all 488
imp 489 9
imp 490 9
all 491
imp 492 9
= 123 137
imp 494 9
all 495
imp 496 9
s 137
+ 498 3
* 5 25
= 499 500
imp 501 9
all 502
imp 503 9
imp 504 9
imp 497 505
imp 506 9
imp 507 9
imp 493 508
imp 509 9
imp 510 9
all 511
imp 512 9
imp 192 513
imp 462 514
imp 515 9
imp 236 516
imp 517 9
imp 518 9
imp 458 519
imp 520 9
imp 453 521
imp 117 522
imp 116 523
all 524
all 525
all 526
all 527
all 528
= 118 1
imp 530 9
all 531
imp 532 9
imp 533 131
= 4 13
imp 535 9
all 536
imp 537 9
= 30 13
v n9
* 5 540
s 541
+ 542 3
= 543 55
imp 544 9
all 545
imp 546 9
+ 60 541
= 39 548
imp 549 9
all 550
imp 551 9
imp 552 9
imp 547 553
imp 554 9
imp 48 555
imp 29 556
all 557
all 558
imp 559 91
imp 560 9
imp 561 9
imp 22 562
imp 563 9
imp 564 9
all 565
imp 566 9
imp 567 9
all 568
imp 569 9
* 5 137
= 136 571
imp 572 9
all 573
imp 574 9
imp 575 9
imp 196 576
imp 577 9
imp 578 9
imp 570 579
imp 580 9
imp 581 9
imp 539 582
imp 583 9
imp 584 9
all 585
imp 586 9
imp 587 9
all 588
imp 589 9
imp 538 590
imp 396 591
imp 592 9
imp 534 593
imp 594 9
imp 595 9
imp 392 596
imp 597 9
= 136 1
imp 599 9
all 600
imp 601 9
imp 602 131
= 4 39
imp 604 9
all 605
imp 606 9
v n11
* 5 608
s 609
+ 610 3
= 611 55
imp 612 9
all 613
imp 614 9
+ 60 609
= 39 616
imp 617 9
all 618
imp 619 9
imp 620 9
imp 615 621
imp 622 9
imp 48 623
imp 29 624
all 625
all 626
imp 627 91
imp 628 9
imp 629 9
imp 22 630
imp 631 9
imp 632 9
all 633
imp 634 9
imp 635 9
all 636
imp 637 9
= 31 25
imp 639 9
all 640
imp 641 9
+ 25 3
= 643 50
imp 644 9
all 645
imp 646 9
imp 647 9
imp 642 648
imp 649 9
imp 650 9
imp 638 651
imp 652 9
imp 653 9
imp 539 654
imp 655 9
imp 656 9
all 657
imp 658 9
imp 659 9
all 660
imp 661 9
imp 607 662
imp 462 663
imp 664 9
imp 603 665
imp 666 9
imp 667 9
imp 458 668
imp 669 9
imp 598 670
imp 117 671
imp 116 672
all 673
all 674
all 675
all 676
all 677
= 13 3
= 0 3
imp 161 680
+ 173 0
= 682 5
imp 683 9
all 684
imp 685 9
imp 686 9
imp 168 687
imp 688 9
imp 168 689
imp 690 9
imp 681 691
imp 692 9
= 197 32
imp 694 9
all 695
imp 696 9
imp 693 697
imp 679 698
imp 117 699
all 700
all 701
all 702
all 703
= 13 0
s 3
= 706 5
imp 705 707
= 164 32
imp 709 9
all 710
imp 711 9
s 30
+ 713 3
= 714 32
imp 715 9
all 716
imp 717 9
+ 309 30
= 719 13
imp 720 9
all 721
imp 722 9
imp 723 9
imp 718 724
imp 725 9
imp 712 726
imp 727 9
imp 708 728
imp 729 9
= 331 39
imp 731 9
all 732
imp 733 9
imp 734 9
imp 730 735
imp 117 736
imp 116 737
all 738
all 739
all 740
all 741
all 742
* 3 3
= 744 5
= 744 32
imp 746 9
all 747
imp 748 9
imp 745 749
imp 108 750
all 751
all 752
all 753
= 32 13
= 358 3
* 2 13
+ 5 757
= 126 758
imp 759 9
all 760
imp 761 9
= 744 39
imp 763 9
all 764
imp 765 9
imp 766 9
imp 762 767
imp 222 768
imp 756 769
imp 755 770
all 771
all 772
all 773
all 774
= 24 0
imp 776 9
all 777
imp 778 9
imp 779 69
all 780
all 781
+ 75 3
= 783 7
imp 784 9
all 785
imp 786 9
+ 14 39
= 13 788
imp 789 9
all 790
imp 791 9
imp 792 9
imp 787 793
imp 794 9
imp 795 9
imp 782 796
imp 797 9
imp 798 9
imp 22 799
imp 800 9
imp 801 9
all 802
imp 803 9
imp 804 9
all 805
imp 806 9
= 0 0
= 3 5
imp 808 809
= 164 0
imp 811 9
all 812
imp 813 9
= 31 0
imp 815 9
all 816
imp 817 9
* 0 3
+ 819 5
= 820 13
imp 821 9
all 822
imp 823 9
imp 824 9
imp 818 825
imp 826 9
imp 814 827
imp 828 9
imp 810 829
imp 830 9
= 3 1
imp 831 832
imp 807 833
all 834
all 835
all 836
= 1 0
imp 838 809
= 164 1
imp 840 9
all 841
imp 842 9
= 31 1
imp 844 9
all 845
imp 846 9
* 1 3
+ 848 5
= 849 13
imp 850 9
all 851
imp 852 9
imp 853 9
imp 847 854
imp 855 9
imp 843 856
imp 857 9
imp 839 858
imp 859 9
imp 860 131
imp 807 861
all 862
all 863
all 864
imp 779 413
all 866
all 867
imp 868 796
imp 869 9
imp 870 9
imp 22 871
imp 872 9
imp 873 9
all 874
imp 875 9
imp 876 9
all 877
imp 878 9
= 53 0
imp 880 809
s 73
= 164 882
imp 883 9
all 884
imp 885 9
= 31 882
imp 887 9
all 888
imp 889 9
* 882 3
+ 891 5
= 892 13
imp 893 9
all 894
imp 895 9
imp 896 9
imp 890 897
imp 898 9
imp 886 899
imp 900 9
imp 881 901
imp 902 9
imp 903 832
imp 879 904
all 905
all 906
all 907
all 908
= 24 1
imp 910 9
all 911
imp 912 9
imp 913 413
all 914
all 915
* 2 5
s 917
= 783 918
imp 919 9
all 920
imp 921 9
* 3 918
+ 923 39
= 13 924
imp 925 9
all 926
imp 927 9
imp 928 9
imp 922 929
imp 930 9
imp 931 9
imp 916 932
imp 933 9
imp 934 9
imp 22 935
imp 936 9
imp 937 9
all 938
imp 939 9
imp 940 9
all 941
imp 942 9
imp 705 809
+ 309 5
= 945 13
imp 946 9
all 947
imp 948 9
imp 949 9
imp 222 950
imp 951 9
imp 712 952
imp 953 9
imp 944 954
imp 955 9
= 3 32
imp 705 957
= 945 39
imp 959 9
all 960
imp 961 9
imp 962 9
imp 222 963
imp 964 9
imp 712 965
imp 966 9
imp 958 967
imp 968 9
imp 956 969
imp 943 970
all 971
all 972
all 973
all 974
imp 975 9
imp 909 976
imp 977 9
imp 978 9
imp 865 979
imp 980 9
imp 981 9
imp 837 982
imp 983 9
imp 984 9
imp 775 985
imp 986 9
imp 987 9
imp 754 988
imp 989 9
imp 990 9
imp 743 991
imp 992 9
imp 993 9
imp 704 994
imp 995 9
imp 996 9
imp 678 997
imp 998 9
imp 999 9
imp 529 1000
imp 1001 9
imp 1002 9
imp 387 1003
imp 1004 9
imp 1005 9
imp 357 1006
imp 1007 9
imp 1008 9
imp 308 1009
imp 1010 9
imp 1011 9
imp 261 1012
imp 1013 9
imp 1014 9
imp 217 1015
imp 1016 9
imp 1017 9
imp 160 1018
imp 1019 9
imp 1020 9
imp 115 1021
imp 1022 9
imp 1023 9
imp 107 1024
imp 1025 9"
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
s 51
+ 221 1
* 51 5
s 223
= 222 224
imp 225 89
all 226
imp 227 89
* 1 224
+ 229 51
= 17 230
imp 231 89
all 232
imp 233 89
imp 234 89
imp 228 235
imp 236 89
= 174 0
imp 238 89
all 239
imp 240 89
* 173 117
s 242
= 7 243
imp 244 89
all 245
imp 246 89
* 1 243
+ 248 5
= 132 249
imp 250 89
all 251
imp 252 89
imp 253 89
imp 247 254
imp 255 89
v n5
* 5 257
s 258
+ 259 1
s 173
* 261 117
s 262
= 260 263
imp 264 89
all 265
imp 266 89
* 1 263
+ 268 258
= 132 269
imp 270 89
all 271
imp 272 89
imp 273 89
imp 267 274
imp 275 89
imp 256 276
imp 241 277
all 278
all 279
imp 237 89
imp 280 281
imp 282 89
imp 283 89
imp 237 284
imp 285 89
imp 286 89
all 287
imp 288 89
imp 289 89
all 290
imp 291 89
all 292
+ 51 1
= 294 6
imp 295 89
all 296
imp 297 89
all 298
= 294 17
imp 300 89
all 301
imp 302 89
= 294 5
imp 304 89
all 305
imp 306 89
= 294 69
imp 308 89
all 309
imp 310 89
imp 307 311
imp 303 312
all 313
all 314
* 117 1
= 316 17
imp 317 89
all 318
imp 319 89
= 316 69
imp 321 89
all 322
imp 323 89
imp 320 324
all 325
all 326
all 327
imp 178 113
all 329
all 330
= 25 69
imp 332 89
all 333
imp 334 89
imp 307 335
all 336
all 337
= 8 117
imp 339 89
all 340
imp 341 89
= 59 17
imp 343 89
all 344
imp 345 89
imp 342 346
imp 307 347
all 348
imp 126 89
imp 349 350
imp 351 89
imp 352 89
imp 307 353
imp 354 89
imp 355 89
all 356
imp 357 89
all 358
all 359
s 117
= 7 361
imp 362 89
all 363
imp 364 89
* 361 1
+ 366 5
= 367 17
imp 368 89
all 369
imp 370 89
imp 371 89
imp 365 372
imp 373 89
imp 374 89
all 375
imp 376 89
all 377
all 378
* 243 1
+ 380 5
= 381 132
imp 382 89
all 383
imp 384 89
imp 385 89
imp 247 386
imp 387 89
imp 388 256
all 389
all 390
all 391
all 392
imp 256 89
all 394
imp 395 89
all 396
all 397
all 398
imp 307 202
all 400
* 5 5
* 5 402
s 403
= 58 404
imp 405 89
all 406
imp 407 89
imp 307 408
all 409
* 117 17
* 411 59
* 153 70
= 412 413
all 414
all 415
all 416
all 417
= 294 132
imp 419 89
all 420
imp 421 89
= 8 132
imp 423 89
all 424
imp 425 89
= 59 257
imp 427 89
all 428
imp 429 89
imp 426 430
imp 307 431
all 432
= 25 117
imp 434 89
all 435
imp 436 89
= 7 17
imp 438 89
all 439
imp 440 89
* 173 257
s 442
* 443 5
* 361 257
s 445
* 446 1
s 447
= 444 448
imp 449 89
all 450
imp 451 89
imp 452 89
all 453
imp 454 89
imp 441 455
imp 437 456
imp 433 457
imp 422 458
all 459
all 460
all 461
all 462
s 70
* 5 464
+ 465 1
* 17 466
s 467
s 69
* 469 464
= 468 470
all 471
all 472
all 473
= 59 117
imp 475 89
all 476
imp 477 89
imp 209 478
imp 307 479
all 480
= 7 117
imp 482 89
all 483
imp 484 89
* 6 132
s 486
* 487 1
* 361 132
s 489
* 490 17
s 491
= 488 492
imp 493 89
all 494
imp 495 89
imp 485 496
all 497
imp 498 89
all 499
imp 500 89
imp 481 501
imp 303 502
all 503
all 504
s 366
+ 411 5
* 506 507
+ 17 508
* 1 507
+ 510 17
* 511 361
+ 512 5
= 509 513
all 514
all 515
all 516
all 517
= 174 490
imp 519 89
all 520
imp 521 89
* 1 490
+ 523 17
= 257 524
imp 525 89
all 526
imp 527 89
imp 528 89
imp 522 529
imp 530 89
* 490 1
= 532 5
imp 533 89
all 534
imp 535 89
+ 257 5
= 537 524
imp 538 89
all 539
imp 540 89
imp 541 89
imp 522 542
imp 543 89
imp 536 544
imp 531 545
all 546
all 547
all 548
all 549
all 550
= 294 117
imp 552 89
all 553
imp 554 89
= 59 132
imp 556 89
all 557
imp 558 89
imp 342 559
imp 307 560
all 561
= 5 524
imp 563 89
all 564
imp 565 89
imp 566 89
imp 522 567
imp 568 89
= 174 257
imp 570 89
all 571
imp 572 89
v n6
* 173 574
s 575
= 7 576
imp 577 89
all 578
imp 579 89
v n7
* 1 576
+ 582 5
= 581 583
imp 584 89
all 585
imp 586 89
imp 587 89
imp 580 588
imp 589 89
= 117 583
imp 591 89
all 592
imp 593 89
imp 594 89
imp 580 595
imp 596 89
imp 590 597
imp 573 598
all 599
all 600
imp 601 89
imp 569 602
imp 603 89
imp 604 89
all 605
imp 606 89
imp 342 607
imp 562 608
imp 555 609
all 610
all 611
all 612
all 613
imp 256 426
all 615
all 616
all 617
all 618
imp 205 441
all 620
all 621
s 132
+ 623 1
s 257
= 624 625
imp 626 89
all 627
imp 628 89
* 623 5
+ 630 117
= 631 257
* 623 1
+ 633 17
= 634 257
imp 635 209
imp 632 636
imp 629 637
all 638
all 639
all 640
all 641
all 642
all 643
= 174 361
imp 645 89
all 646
imp 647 89
+ 366 17
= 649 132
imp 650 89
all 651
imp 652 89
imp 653 89
imp 648 654
imp 655 89
= 367 132
imp 657 89
all 658
imp 659 89
imp 660 89
imp 365 661
imp 662 89
imp 663 109
imp 656 664
all 665
all 666
all 667
all 668
imp 256 388
all 670
all 671
all 672
all 673
= 7 490
imp 675 89
all 676
imp 677 89
+ 523 5
= 257 679
imp 680 89
all 681
imp 682 89
imp 683 89
imp 678 684
imp 685 89
imp 686 109
imp 531 687
all 688
all 689
all 690
all 691
all 692
= 133 5
imp 694 89
all 695
imp 696 89
* 173 132
s 698
= 7 699
imp 700 89
all 701
imp 702 89
* 1 699
+ 704 5
= 117 705
imp 706 89
all 707
imp 708 89
imp 709 89
imp 703 710
imp 711 89
imp 590 712
imp 573 713
all 714
all 715
imp 716 89
all 717
imp 718 89
imp 697 719
imp 349 720
imp 307 721
all 722
all 723
all 724
all 725
+ 361 1
s 630
= 727 728
imp 729 89
all 730
imp 731 89
* 1 728
+ 733 117
= 17 734
imp 735 89
all 736
imp 737 89
imp 738 89
imp 732 739
imp 740 89
= 174 574
imp 742 89
all 743
imp 744 89
* 173 581
s 746
= 7 747
imp 748 89
all 749
imp 750 89
v n8
* 1 747
+ 753 5
= 752 754
imp 755 89
all 756
imp 757 89
imp 758 89
imp 751 759
imp 760 89
imp 761 256
imp 745 762
all 763
all 764
imp 765 89
imp 741 766
imp 767 89
imp 768 89
all 769
imp 770 89
imp 771 89
all 772
imp 773 89
all 774
all 775
all 776
all 777
* 173 752
s 779
= 7 780
imp 781 89
all 782
imp 783 89
v n9
* 1 780
+ 786 5
= 785 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 784 792
imp 793 89
imp 794 590
imp 573 795
all 796
all 797
= 174 117
imp 799 89
all 800
imp 801 89
= 257 705
imp 803 89
all 804
imp 805 89
imp 806 89
imp 703 807
imp 808 89
imp 809 590
imp 802 810
imp 798 811
all 812
all 813
all 814
all 815
all 816
all 817
all 818
* 5 581
s 820
+ 821 1
= 822 263
imp 823 89
all 824
imp 825 89
+ 268 820
= 132 827
imp 828 89
all 829
imp 830 89
imp 831 89
imp 826 832
imp 833 89
imp 256 834
imp 745 835
all 836
all 837
imp 741 89
imp 838 839
imp 840 89
imp 841 89
imp 237 842
imp 843 89
imp 844 89
all 845
imp 846 89
imp 847 89
all 848
imp 849 89
s 574
= 174 851
imp 852 89
all 853
imp 854 89
imp 855 835
all 856
all 857
* 117 257
s 859
+ 860 1
s 623
* 862 5
s 863
= 861 864
imp 865 89
all 866
imp 867 89
* 1 864
+ 869 859
= 17 870
imp 871 89
all 872
imp 873 89
imp 874 89
imp 868 875
imp 876 89
imp 877 89
imp 858 878
imp 879 89
imp 880 89
imp 237 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 850 889
all 890
all 891
all 892
imp 850 89
all 894
imp 895 89
all 896
all 897
= 6 1
= 173 1
imp 899 900
imp 37 901
all 902
all 903
all 904
= 132 17
= 117 5
imp 437 206
imp 122 196
imp 909 89
imp 908 910
imp 911 89
= 133 257
imp 913 89
all 914
imp 915 89
= 118 132
imp 916 917
+ 257 1
= 919 132
imp 920 89
all 921
imp 922 89
imp 923 196
imp 924 89
imp 918 925
imp 926 89
imp 912 927
imp 907 928
imp 906 929
all 930
all 931
all 932
all 933
all 934
= 5 0
= 1 17
imp 936 937
+ 70 5
= 939 117
imp 940 89
all 941
imp 942 89
imp 943 89
imp 441 944
imp 945 89
imp 303 946
imp 947 89
imp 938 948
imp 949 89
= 117 0
= 1 132
imp 951 952
= 7 132
imp 954 89
all 955
imp 956 89
* 132 1
+ 958 5
= 959 257
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 422 966
imp 967 89
imp 953 968
imp 969 89
imp 950 970
imp 907 971
imp 906 972
all 973
all 974
all 975
all 976
all 977
imp 936 196
+ 69 1
= 980 117
imp 981 89
imp 485 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 303 987
imp 988 89
imp 979 989
imp 990 89
imp 951 196
= 7 257
imp 993 89
all 994
imp 995 89
* 132 5
+ 997 1
= 998 257
imp 999 89
imp 996 1000
imp 1001 89
imp 1002 89
all 1003
imp 1004 89
imp 422 1005
imp 1006 89
imp 992 1007
imp 1008 89
imp 991 1009
imp 907 1010
imp 906 1011
all 1012
all 1013
all 1014
all 1015
all 1016
imp 478 346
imp 559 1018
all 1019
imp 1020 89
imp 346 1021
imp 1022 89
imp 1023 89
imp 478 1024
imp 1025 89
= 59 574
imp 1027 89
all 1028
imp 1029 89
imp 430 346
imp 1030 1031
all 1032
imp 1033 89
imp 559 1034
imp 1035 89
imp 1036 89
imp 430 1037
imp 1038 89
imp 1026 1039
imp 907 1040
imp 906 1041
all 1042
all 1043
all 1044
all 1045
all 1046
= 316 5
imp 1048 89
all 1049
imp 1050 89
= 70 5
imp 1052 89
all 1053
imp 1054 89
= 958 5
imp 1056 89
all 1057
imp 1058 89
imp 1051 1055
imp 1059 1060
all 1061
imp 1062 89
imp 1055 1063
imp 1064 89
imp 1065 89
imp 1051 1066
imp 1067 89
* 257 1
= 1069 5
imp 1070 89
all 1071
imp 1072 89
* 574 1
= 1074 5
imp 1075 89
all 1076
imp 1077 89
imp 1073 1055
imp 1078 1079
all 1080
imp 1081 89
imp 1059 1082
imp 1083 89
imp 1084 89
imp 1073 1085
imp 1086 89
imp 1068 1087
imp 907 1088
imp 906 1089
all 1090
all 1091
all 1092
all 1093
all 1094
+ 402 1
= 1096 17
imp 1097 89
all 1098
imp 1099 89
* 6 6
= 174 1101
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
imp 1100 1106
imp 1107 89
= 1096 117
imp 1109 89
all 1110
imp 1111 89
= 727 1101
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
imp 1112 1117
imp 1118 89
imp 1108 1119
imp 37 1120
all 1121
all 1122
all 1123
= 118 51
imp 1125 89
all 1126
imp 1127 89
imp 1128 196
= 222 117
imp 1130 89
all 1131
imp 1132 89
* 5 752
s 1134
+ 1135 1
= 1136 263
imp 1137 89
all 1138
imp 1139 89
+ 268 1134
= 132 1141
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
imp 1140 1146
imp 1147 89
imp 256 1148
imp 745 1149
all 1150
all 1151
imp 1152 839
imp 1153 89
imp 1154 89
imp 237 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
* 5 132
= 727 1164
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
imp 342 1169
imp 1170 89
imp 1171 89
imp 1163 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
imp 303 1177
imp 1133 1178
imp 1179 89
imp 979 1180
imp 1181 89
imp 1182 89
imp 1129 1183
imp 1184 89
= 919 51
imp 1186 89
all 1187
imp 1188 89
imp 1189 196
= 222 257
imp 1191 89
all 1192
imp 1193 89
v n10
* 5 1195
s 1196
+ 1197 1
= 1198 263
imp 1199 89
all 1200
imp 1201 89
+ 268 1196
= 132 1203
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
imp 1202 1208
imp 1209 89
imp 256 1210
imp 745 1211
all 1212
all 1213
imp 1214 839
imp 1215 89
imp 1216 89
imp 237 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
= 8 257
imp 1226 89
all 1227
imp 1228 89
+ 625 1
* 5 574
= 1230 1231
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
imp 1229 1236
imp 1237 89
imp 1238 89
imp 1225 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 422 1244
imp 1194 1245
imp 1246 89
imp 992 1247
imp 1248 89
imp 1249 89
imp 1190 1250
imp 1251 89
imp 1185 1252
imp 907 1253
imp 906 1254
all 1255
all 1256
all 1257
all 1258
all 1259
= 25 51
imp 1261 89
all 1262
imp 1263 89
imp 1264 196
= 222 17
imp 1266 89
all 1267
imp 1268 89
= 6 17
* 5 785
s 1271
+ 1272 1
= 1273 263
imp 1274 89
all 1275
imp 1276 89
+ 268 1271
= 132 1278
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 1277 1283
imp 1284 89
imp 256 1285
imp 745 1286
all 1287
all 1288
imp 1289 839
imp 1290 89
imp 1291 89
imp 237 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
= 133 258
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
imp 957 1305
imp 1306 89
imp 1307 89
imp 1300 1308
imp 1309 89
imp 1310 89
imp 1270 1311
imp 1312 89
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
imp 1269 1319
imp 1133 1320
imp 1321 89
imp 1265 1322
imp 1323 89
imp 1324 89
imp 1129 1325
imp 1326 89
= 133 51
imp 1328 89
all 1329
imp 1330 89
imp 1331 196
= 222 132
imp 1333 89
all 1334
imp 1335 89
v n11
* 5 1337
s 1338
+ 1339 1
= 1340 263
imp 1341 89
all 1342
imp 1343 89
+ 268 1338
= 132 1345
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
imp 1344 1350
imp 1351 89
imp 256 1352
imp 745 1353
all 1354
all 1355
imp 1356 839
imp 1357 89
imp 1358 89
imp 237 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
= 7 574
imp 1368 89
all 1369
imp 1370 89
+ 574 1
= 1372 820
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1371 1377
imp 1378 89
imp 1379 89
imp 1367 1380
imp 1381 89
imp 1382 89
imp 1270 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
imp 1336 1391
imp 1194 1392
imp 1393 89
imp 1332 1394
imp 1395 89
imp 1396 89
imp 1190 1397
imp 1398 89
imp 1327 1399
imp 907 1400
imp 906 1401
all 1402
all 1403
all 1404
all 1405
all 1406
= 8 0
imp 1408 89
all 1409
imp 1410 89
imp 1411 196
all 1412
= 316 18
imp 1414 89
all 1415
imp 1416 89
imp 1417 1051
imp 320 1418
all 1419
all 1420
all 1421
imp 1417 320
imp 1051 1423
all 1424
all 1425
all 1426
+ 17 153
+ 0 316
= 1428 1429
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
imp 1436 1055
all 1437
all 1438
+ 117 997
+ 17 958
= 1440 1441
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
+ 17 997
+ 117 958
= 1449 1450
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
imp 1448 1457
all 1458
all 1459
all 1460
imp 987 89
all 1462
imp 1463 89
imp 307 1464
all 1465
all 1466
= 17 0
imp 1468 936
+ 411 1
= 1470 132
imp 1471 89
imp 957 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 555 1477
imp 1478 89
imp 1469 1479
imp 1480 89
imp 984 1481
all 1482
all 1483
all 1484
all 1485
imp 991 89
all 1487
imp 1488 89
all 1489
all 1490
= 727 257
imp 1492 89
all 1493
imp 1494 89
* 132 117
+ 1496 17
= 1497 257
imp 1498 89
imp 1495 1499
imp 1500 89
= 17 1
imp 1502 89
imp 907 1503
imp 1504 89
imp 1002 1505
imp 1501 1506
all 1507
all 1508
all 1509
all 1510
all 1511
all 1512
= 1 117
imp 1468 1514
+ 316 5
= 1516 132
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
imp 485 1521
imp 1522 89
imp 555 1523
imp 1524 89
imp 1515 1525
imp 1526 89
imp 1527 984
imp 1481 1528
imp 555 1529
all 1530
all 1531
all 1532
all 1533
imp 1527 981
imp 1481 1535
all 1536
all 1537
all 1538
all 1539
+ 132 316
= 1428 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 950 1548
all 1549
all 1550
all 1551
imp 984 1527
all 1553
all 1554
all 1555
all 1556
imp 950 89
all 1558
imp 1559 89
all 1560
all 1561
imp 197 113
imp 1055 1563
all 1564
all 1565
+ 17 132
* 257 5
+ 1567 1568
+ 17 117
+ 1570 1069
= 1569 1571
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
+ 132 1568
+ 117 1069
= 1579 1580
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 1578 1587
all 1588
all 1589
all 1590
all 1591
imp 1587 1578
all 1593
all 1594
all 1595
all 1596
imp 1055 1436
all 1598
all 1599
+ 117 17
+ 1601 958
= 1440 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1609 1051
imp 1051 1609
imp 1611 89
imp 1610 1612
imp 1613 89
all 1614
all 1615
all 1616
+ 1570 1
= 1618 5
imp 1619 89
all 1620
imp 1621 89
imp 191 1622
imp 1448 1623
all 1624
all 1625
all 1626
+ 5 117
= 174 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 113
imp 1448 1633
all 1634
all 1635
all 1636
imp 485 109
imp 802 1638
imp 1448 1639
all 1640
all 1641
all 1642
+ 117 1568
+ 17 1069
= 1644 1645
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
= 1579 1645
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1652 1659
imp 1587 1660
all 1661
all 1662
all 1663
all 1664
+ 17 316
= 1428 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
all 1673
all 1674
* 0 5
+ 117 1676
+ 17 48
= 1677 1678
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 109
imp 109 1685
imp 1687 89
imp 1686 1688
imp 1689 89
all 1690
all 1691
= 132 0
= 5 117
imp 1693 1694
= 294 257
imp 1696 89
all 1697
imp 1698 89
+ 1069 17
= 1700 132
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
imp 573 1705
imp 1706 89
imp 1699 1707
imp 1708 89
imp 1695 1709
imp 1710 89
imp 1693 937
+ 1069 5
= 1713 117
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
imp 996 1718
imp 1719 89
imp 1699 1720
imp 1721 89
imp 1712 1722
imp 1723 89
* 574 5
+ 257 1725
+ 132 1074
= 1726 1727
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1734 109
imp 109 1734
imp 1736 89
imp 1735 1737
imp 1738 89
imp 1724 1739
imp 1711 1740
all 1741
all 1742
all 1743
all 1744
all 1745
imp 1468 1694
+ 316 17
= 1748 132
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 802 1753
imp 1754 89
imp 555 1755
imp 1756 89
imp 1747 1757
imp 1758 89
imp 1527 109
imp 1759 1760
all 1761
all 1762
all 1763
all 1764
= 939 0
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
imp 441 1770
imp 1771 89
imp 303 1772
imp 1773 89
imp 979 1774
imp 1775 89
imp 1776 196
all 1777
all 1778
= 70 117
imp 1780 89
all 1781
imp 1782 89
imp 196 1783
imp 1783 196
imp 1785 89
imp 1784 1786
imp 1787 89
imp 950 1788
all 1789
all 1790
all 1791
= 0 1
imp 936 1793
+ 70 0
= 1795 5
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 303 1800
imp 1801 89
imp 303 1802
imp 1803 89
imp 1794 1804
imp 1805 89
= 958 117
imp 1807 89
all 1808
imp 1809 89
imp 1806 1810
imp 1502 1811
imp 907 1812
all 1813
all 1814
all 1815
all 1816
= 198 5
imp 1468 1818
s 6
+ 1820 1
= 1821 117
imp 1822 89
all 1823
imp 1824 89
+ 316 6
= 1826 17
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
imp 1825 1831
imp 1832 89
imp 555 1833
imp 1834 89
imp 1819 1835
imp 1836 89
= 1069 132
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
imp 1837 1842
imp 907 1843
imp 906 1844
all 1845
all 1846
all 1847
all 1848
all 1849
* 1 1
= 1851 5
= 1851 117
imp 1853 89
all 1854
imp 1855 89
imp 1852 1856
imp 37 1857
all 1858
all 1859
all 1860
imp 191 89
imp 1862 209
all 1863
all 1864
* 17 17
+ 1866 1
= 1867 117
imp 1868 89
all 1869
imp 1870 89
imp 1119 113
imp 1871 1872
all 1873
all 1874
all 1875
* 173 173
= 727 1877
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1871 1882
imp 1883 89
imp 1119 109
imp 1884 1885
all 1886
all 1887
all 1888
s 402
+ 1890 1
= 1891 1101
imp 1892 89
all 1893
imp 1894 89
all 1895
= 1096 402
imp 1897 89
all 1898
imp 1899 89
imp 1895 89
imp 1900 1901
imp 1902 89
all 1903
= 1096 1866
imp 1905 89
all 1906
imp 1907 89
s 1866
+ 1909 1
= 1910 1101
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
imp 1908 1915
imp 1916 89
= 1 5
imp 1917 1918
all 1919
all 1920
= 402 17
imp 1119 1918
imp 1922 1923
all 1924
all 1925
all 1926
= 1910 5
imp 1928 89
all 1929
imp 1930 89
+ 17 51
* 1932 1932
= 7 1933
imp 1934 89
all 1935
imp 1936 89
imp 1852 89
all 1938
imp 1939 89
imp 1940 89
imp 1937 1941
imp 1931 1942
all 1943
all 1944
= 117 17
= 402 1
* 221 17
+ 5 1948
= 118 1949
imp 1950 89
all 1951
imp 1952 89
= 1851 132
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
imp 1953 1958
imp 485 1959
imp 1947 1960
imp 1946 1961
all 1962
all 1963
all 1964
all 1965
= 0 0
imp 1967 1918
= 294 0
imp 1969 89
all 1970
imp 1971 89
= 7 0
imp 1973 89
all 1974
imp 1975 89
+ 48 5
= 1977 17
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
imp 1976 1982
imp 1983 89
imp 1972 1984
imp 1985 89
imp 1968 1986
imp 1987 89
imp 1988 1918
all 1989
all 1990
s 1231
+ 1992 1
= 1993 263
imp 1994 89
all 1995
imp 1996 89
+ 268 1231
= 132 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
imp 1997 2003
imp 2004 89
imp 256 2005
imp 241 2006
all 2007
all 2008
= 727 224
imp 2010 89
all 2011
imp 2012 89
+ 229 117
= 17 2014
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 2013 2019
imp 2020 89
imp 2021 89
imp 2009 2022
imp 2023 89
imp 2024 89
imp 237 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
= 1 51
imp 2033 2034
all 2035
all 2036
imp 241 835
all 2038
all 2039
= 624 224
imp 2041 89
all 2042
imp 2043 89
+ 229 132
= 17 2045
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
imp 2044 2050
imp 2051 89
imp 2052 89
imp 2040 2053
imp 2054 89
imp 2055 89
imp 237 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 1988 2034
imp 2064 2065
all 2066
all 2067
all 2068
= 51 0
imp 2070 1918
= 294 51
imp 2072 89
all 2073
imp 2074 89
= 7 51
imp 2076 89
all 2077
imp 2078 89
+ 55 5
= 2080 17
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
imp 2079 2085
imp 2086 89
imp 2075 2087
imp 2088 89
imp 2071 2089
imp 2090 89
imp 2091 196
imp 2064 2092
all 2093
all 2094
all 2095
imp 241 1149
all 2097
all 2098
imp 2099 2053
imp 2100 89
imp 2101 89
imp 237 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
= 261 0
imp 2111 1918
s 361
= 294 2113
imp 2114 89
all 2115
imp 2116 89
= 7 2113
imp 2118 89
all 2119
imp 2120 89
* 2113 1
+ 2122 5
= 2123 17
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
imp 2121 2128
imp 2129 89
imp 2117 2130
imp 2131 89
imp 2112 2132
imp 2133 89
imp 2134 2034
imp 2110 2135
all 2136
all 2137
all 2138
all 2139
= 727 864
imp 2141 89
all 2142
imp 2143 89
+ 869 117
= 17 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 2144 2150
imp 2151 89
imp 2152 89
imp 858 2153
imp 2154 89
imp 2155 89
imp 237 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
= 174 581
imp 2165 89
all 2166
imp 2167 89
imp 2168 1149
all 2169
all 2170
* 625 5
s 2172
= 727 2173
imp 2174 89
all 2175
imp 2176 89
* 1 2173
+ 2178 117
= 17 2179
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
imp 2177 2184
imp 2185 89
imp 2186 89
imp 2171 2187
imp 2188 89
imp 2189 89
imp 237 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
* 1 117
= 5 2199
imp 2200 89
imp 2198 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2164 2206
all 2207
all 2208
all 2209
= 624 2173
imp 2211 89
all 2212
imp 2213 89
+ 2178 132
= 17 2215
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
imp 2214 2220
imp 2221 89
imp 2222 89
imp 2171 2223
imp 2224 89
imp 2225 89
imp 237 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2198 109
imp 2234 2235
all 2236
all 2237
all 2238
all 2239
= 174 51
imp 2241 89
all 2242
imp 2243 89
imp 2244 277
all 2245
all 2246
* 221 5
s 2248
= 727 2249
imp 2250 89
all 2251
imp 2252 89
* 1 2249
+ 2254 117
= 17 2255
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
imp 2253 2260
imp 2261 89
imp 2262 89
imp 2247 2263
imp 2264 89
imp 2265 89
imp 237 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
all 2274
imp 2244 2006
all 2276
all 2277
imp 2278 2263
imp 2279 89
imp 2280 89
imp 237 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 1918
all 2290
all 2291
imp 2244 1149
all 2293
all 2294
= 624 2249
imp 2296 89
all 2297
imp 2298 89
+ 2254 132
= 17 2300
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
imp 2299 2305
imp 2306 89
imp 2307 89
imp 2295 2308
imp 2309 89
imp 2310 89
imp 237 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 1468 1918
= 1516 17
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
imp 485 2325
imp 2326 89
imp 555 2327
imp 2328 89
imp 2320 2329
imp 2330 89
imp 2331 1527
imp 2319 2332
all 2333
all 2334
all 2335
all 2336
imp 2337 89
imp 2140 2338
imp 2339 89
imp 2340 89
imp 2096 2341
imp 2342 89
imp 2343 89
imp 2069 2344
imp 2345 89
imp 2346 89
imp 1966 2347
imp 2348 89
imp 2349 89
imp 1861 2350
imp 2351 89
imp 2352 89
imp 1850 2353
imp 2354 89
imp 2355 89
imp 1817 2356
imp 2357 89
imp 2358 89
imp 1407 2359
imp 2360 89
imp 2361 89
imp 1260 2362
imp 2363 89
imp 2364 89
imp 1124 2365
imp 2366 89
imp 2367 89
imp 1095 2368
imp 2369 89
imp 2370 89
imp 1047 2371
imp 2372 89
imp 2373 89
imp 1017 2374
imp 2375 89
imp 2376 89
imp 978 2377
imp 2378 89
imp 2379 89
imp 935 2380
imp 2381 89
imp 2382 89
imp 905 2383
imp 2384 89
hyp
mp 898 2386 2386
mp 905 2386 2386
mp 935 2386 2386
mp 978 2386 2386
mp 1017 2386 2386
mp 1047 2386 2386
mp 1095 2386 2386
mp 1124 2386 2386
mp 1260 2386 2386
mp 1407 2386 2386
mp 1817 2386 2386
mp 1850 2386 2386
mp 1861 2386 2386
mp 1966 2386 2386
mp 2069 2386 2386
mp 2096 2386 2386
mp 2140 2386 2386
mp 2337 2403 2386
intro 2404
mp 2340 2402 2405
intro 2406
mp 2343 2401 2407
intro 2408
mp 2346 2400 2409
intro 2410
mp 2349 2399 2411
intro 2412
mp 2352 2398 2413
intro 2414
mp 2355 2397 2415
intro 2416
mp 2358 2396 2417
intro 2418
mp 2361 2395 2419
intro 2420
mp 2364 2394 2421
intro 2422
mp 2367 2393 2423
intro 2424
mp 2370 2392 2425
intro 2426
mp 2373 2391 2427
intro 2428
mp 2376 2390 2429
intro 2430
mp 2379 2389 2431
intro 2432
mp 2382 2388 2433
intro 2434
mp 2385 2387 2435
intro 2436
intro 2437
imp 951 109
= 174 132
imp 2440 89
all 2441
imp 2442 89
+ 958 17
= 2444 5
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 2443 2449
imp 2450 89
imp 422 2451
imp 2452 89
imp 2439 2453
imp 2454 89
imp 2244 1286
all 2456
all 2457
imp 2458 2263
imp 2459 89
imp 2460 89
imp 237 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 952
spec 2291 117 2386
spec 2470 5 2471
mp 2319 2472 2386
subst 2455 5 117 2473 2386
intro 2474
intro 2475
gen 2476
gen 2477
gen 2478
gen 2479
mp 2337 2438 2480
intro 2481
imp 2278 2308
imp 2483 89
imp 2484 89
imp 237 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2244 835
all 2494
all 2495
imp 2496 2308
imp 2497 89
imp 2498 89
imp 237 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2496 2263
imp 2508 89
imp 2509 89
imp 237 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2518 109
imp 2507 2519
imp 2295 2263
imp 2521 89
imp 2522 89
imp 237 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 2531 109
imp 2319 2532
all 2533
imp 2168 1286
all 2535
all 2536
imp 2537 2223
imp 2538 89
imp 2539 89
imp 237 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2537 2187
imp 2549 89
imp 2550 89
imp 237 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 109
imp 2548 2560
all 2561
all 2562
spec 2239 5 2386
spec 2563 51 2564
spec 2534 1 2565
spec 2520 5 2566
mp 2289 2567 2386
spec 2274 5 2386
mp 2493 2568 2569
intro 2570
gen 2571
gen 2572
mp 2292 2482 2573
intro 2574
spec 56 1 2386
* 117 132
s 2577
+ 2578 1
= 2579 2249
imp 2580 89
all 2581
imp 2582 89
+ 2254 2577
= 17 2584
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
imp 2583 2589
imp 2590 89
imp 2591 89
imp 2278 2592
imp 2593 89
imp 2594 89
imp 237 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2033 2603
spec 892 1 2386
spec 891 0 2605
spec 2604 51 2606
spec 292 1 2386
mp 292 2607 2608
subst 2289 55 1 2576 2609
gen 2610
mp 2275 2575 2611
intro 2612
s 581
= 174 2614
imp 2615 89
all 2616
imp 2617 89
imp 2618 1149
all 2619
all 2620
s 625
* 2622 5
s 2623
= 624 2624
imp 2625 89
all 2626
imp 2627 89
* 1 2624
+ 2629 132
= 17 2630
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
imp 2628 2635
imp 2636 89
imp 2637 89
imp 2621 2638
imp 2639 89
imp 2640 89
imp 237 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
= 727 2624
imp 2650 89
all 2651
imp 2652 89
+ 2629 117
= 17 2654
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
imp 2653 2659
imp 2660 89
imp 2661 89
imp 2621 2662
imp 2663 89
imp 2664 89
imp 237 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 109
imp 2649 2674
all 2675
all 2676
imp 2238 2677
all 2678
imp 2040 2022
imp 2680 89
imp 2681 89
imp 237 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2690 109
imp 2064 2691
all 2692
all 2693
ind 2238
imp 2099 2022
imp 2696 89
imp 2697 89
imp 237 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2706 2034
spec 2036 17 2386
spec 2707 1 2708
mp 2690 2709 2386
refl 1
law 2711
subst 1918 1 51 2710 2712
spec 2707 5 2708
mp 2064 2714 2386
subst 1502 51 1 2713 2715
intro 2716
intro 2717
gen 2718
gen 2719
mp 2694 2695 2720
= 174 752
imp 2722 89
all 2723
imp 2724 89
imp 2725 1286
all 2726
all 2727
* 851 5
s 2729
= 727 2730
imp 2731 89
all 2732
imp 2733 89
* 1 2730
+ 2735 117
= 17 2736
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 2734 2741
imp 2742 89
imp 2743 89
imp 2728 2744
imp 2745 89
imp 2746 89
imp 237 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
* 1 132
= 17 2756
imp 2757 89
imp 2755 2758
imp 2759 89
imp 2760 89
all 2761
s 752
= 174 2763
imp 2764 89
all 2765
imp 2766 89
imp 2767 1286
all 2768
all 2769
s 851
* 2771 5
s 2772
= 727 2773
imp 2774 89
all 2775
imp 2776 89
* 1 2773
+ 2778 117
= 17 2779
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
imp 2777 2784
imp 2785 89
imp 2786 89
imp 2770 2787
imp 2788 89
imp 2789 89
imp 237 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
= 174 785
imp 2799 89
all 2800
imp 2801 89
imp 2802 1211
all 2803
all 2804
* 2614 5
s 2806
= 727 2807
imp 2808 89
all 2809
imp 2810 89
* 1 2807
+ 2812 117
= 17 2813
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
imp 2811 2818
imp 2819 89
imp 2820 89
imp 2805 2821
imp 2822 89
imp 2823 89
imp 237 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
* 1 257
= 5 2833
imp 2834 89
imp 2832 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2798 2840
imp 855 1211
all 2842
all 2843
imp 2844 2153
imp 2845 89
imp 2846 89
imp 237 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2168 1353
all 2856
all 2857
imp 2858 2187
imp 2859 89
imp 2860 89
imp 237 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
* 1 574
= 5 2870
imp 2871 89
imp 2869 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2855 2877
all 2878
spec 2209 117 2386
spec 2879 17 2880
spec 2841 5 2881
mp 2649 2882 2386
= 17 2833
imp 2884 89
imp 2832 2885
imp 2886 89
imp 2887 89
all 2888
= 624 2773
imp 2890 89
all 2891
imp 2892 89
+ 2778 132
= 17 2894
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
imp 2893 2899
imp 2900 89
imp 2901 89
imp 2770 2902
imp 2903 89
imp 2904 89
imp 237 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
s 785
= 174 2914
imp 2915 89
all 2916
imp 2917 89
imp 2918 1211
all 2919
all 2920
s 2614
* 2922 5
s 2923
= 727 2924
imp 2925 89
all 2926
imp 2927 89
* 1 2924
+ 2929 117
= 17 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 2928 2935
imp 2936 89
imp 2937 89
imp 2921 2938
imp 2939 89
imp 2940 89
imp 237 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
= 174 1195
imp 2950 89
all 2951
imp 2952 89
imp 2953 1353
all 2954
all 2955
* 2763 5
s 2957
= 727 2958
imp 2959 89
all 2960
imp 2961 89
* 1 2958
+ 2963 117
= 17 2964
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
imp 2962 2969
imp 2970 89
imp 2971 89
imp 2956 2972
imp 2973 89
imp 2974 89
imp 237 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 2872
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2949 2988
imp 855 1353
all 2990
all 2991
imp 2992 2153
imp 2993 89
imp 2994 89
imp 237 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
v n12
* 5 3004
s 3005
+ 3006 1
= 3007 263
imp 3008 89
all 3009
imp 3010 89
+ 268 3005
= 132 3012
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
imp 3011 3017
imp 3018 89
imp 256 3019
imp 2168 3020
all 3021
all 3022
imp 3023 2187
imp 3024 89
imp 3025 89
imp 237 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
* 1 581
= 5 3035
imp 3036 89
imp 3034 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3003 3042
all 3043
spec 2209 132 2386
spec 3044 117 3045
spec 2989 5 3046
mp 2913 3047 2386
= 132 1
* 17 574
= 3050 1
mp 2884 2386 2386
intro 3052
intro 3053
mp 2886 2386 3054
intro 3055
dne 3056
refl 17
law 3058
subst 1514 17 2833 3057 3059
= 3050 2870
= 624 2807
imp 3062 89
all 3063
imp 3064 89
+ 2812 132
= 17 3066
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
imp 3065 3071
imp 3072 89
imp 3073 89
imp 2805 3074
imp 3075 89
imp 3076 89
imp 237 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
= 1230 2958
imp 3086 89
all 3087
imp 3088 89
+ 2963 257
= 17 3090
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
imp 3089 3095
imp 3096 89
imp 3097 89
imp 2956 3098
imp 3099 89
imp 3100 89
imp 237 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 2983 1502
imp 3109 3110
= 174 1337
imp 3112 89
all 3113
imp 3114 89
imp 3115 3020
all 3116
all 3117
* 2914 5
s 3119
= 624 3120
imp 3121 89
all 3122
imp 3123 89
* 1 3120
+ 3125 132
= 17 3126
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
imp 3124 3131
imp 3132 89
imp 3133 89
imp 3118 3134
imp 3135 89
imp 3136 89
imp 237 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
= 727 3120
imp 3146 89
all 3147
imp 3148 89
+ 3125 117
= 17 3150
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
imp 3149 3155
imp 3156 89
imp 3157 89
imp 3118 3158
imp 3159 89
imp 3160 89
imp 237 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3169 109
imp 3145 3170
all 3171
spec 3172 5 2386
spec 3111 1 3173
= 117 258
imp 3175 89
imp 3085 3176
mp 3085 2386 2386
intro 3178
intro 3179
mp 3177 2386 3180
intro 3181
dne 3182
mp 3085 3174 3183
mp 2832 2386 2386
intro 3185
intro 3186
mp 2886 2386 3187
intro 3188
dne 3189
mp 2832 3184 3190
refl 258
law 3192
subst 3061 5 1 3191 3193
subst 3051 2833 17 3060 3194
mp 3175 2386 2386
intro 3196
intro 3197
mp 3177 2386 3198
intro 3199
dne 3200
subst 3049 258 17 3195 3201
mp 1946 2386 3202
intro 3203
gen 3204
mp 2889 3048 3205
intro 3206
dne 3207
mp 37 2386 3208
intro 3209
gen 3210
mp 2762 2883 3211
intro 3212
dne 3213
intro 3214
intro 3215
gen 3216
gen 3217
intro 3218
gen 3219
mp 2679 2721 3220
gen 3221
mp 2240 2613 3222
intro 3223
imp 2762 89
= 117 2833
imp 3226 89
imp 2832 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
* 625 17
s 3233
= 7 3234
imp 3235 89
all 3236
imp 3237 89
* 1 3234
+ 3239 5
= 117 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 3238 3245
imp 3246 89
imp 3247 89
all 3248
= 257 249
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
imp 247 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
all 3259
spec 398 5 2386
spec 3260 1 3261
spec 396 117 3262
= 132 2870
imp 3264 89
imp 2983 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
spec 3268 1 2386
= 132 230
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
imp 228 3276
imp 3277 89
= 574 249
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
imp 247 3283
imp 3284 89
= 574 1278
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
imp 1277 3290
imp 3291 89
imp 3285 3292
imp 2725 3293
all 3294
all 3295
= 174 2730
imp 3297 89
all 3298
imp 3299 89
+ 2735 17
= 132 3301
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 3300 3306
imp 3307 89
imp 3308 89
imp 3296 3309
imp 3310 89
imp 3311 89
imp 3278 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
spec 2830 17 2386
* 51 17
s 3319
= 222 3320
imp 3321 89
all 3322
imp 3323 89
* 1 3320
+ 3325 51
= 117 3326
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
imp 3324 3331
imp 3332 89
* 261 132
s 3334
= 1136 3335
imp 3336 89
all 3337
imp 3338 89
* 1 3335
+ 3340 1134
= 257 3341
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
imp 3339 3346
imp 3347 89
imp 809 3348
imp 2168 3349
all 3350
all 3351
imp 3352 3248
imp 3353 89
imp 3354 89
imp 3333 3355
imp 3356 89
spec 3315 5 2386
mp 3333 2386 2386
= 727 2763
imp 3360 89
all 3361
imp 3362 89
= 7 446
imp 3364 89
all 3365
imp 3366 89
* 1 446
+ 3368 5
= 574 3369
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
imp 3367 3374
imp 3375 89
* 2113 257
s 3377
= 1273 3378
imp 3379 89
all 3380
imp 3381 89
* 1 3378
+ 3383 1271
= 574 3384
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 3382 3389
imp 3390 89
imp 3376 3391
imp 3363 3392
* 261 574
s 3394
= 1198 3395
imp 3396 89
all 3397
imp 3398 89
* 1 3395
+ 3400 1196
= 581 3401
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
imp 3399 3406
imp 3407 89
imp 590 3408
imp 2918 3409
all 3410
spec 3411 5 2386
spec 3393 1 3412
+ 581 1
= 3414 2614
imp 3415 89
all 3416
imp 3417 89
= 727 752
imp 3419 89
all 3420
imp 3421 89
+ 752 1
= 3423 5
imp 3424 89
all 3425
imp 3426 89
= 727 5
imp 3428 89
all 3429
imp 3430 89
imp 3427 3431
imp 3422 3432
= 624 17
imp 3434 89
all 3435
imp 3436 89
= 624 5
imp 3438 89
all 3439
imp 3440 89
imp 113 3441
imp 3437 3442
all 3443
spec 130 6 2386
spec 3444 574 3445
spec 3433 851 3446
mp 2168 3447 2386
spec 107 574 2386
mp 3418 3448 3449
mp 2618 3413 3450
mp 809 3451 2386
intro 3452
intro 3453
gen 3454
gen 3455
mp 3352 2386 3456
mp 3247 3457 2386
intro 3458
mp 3354 3359 3459
intro 3460
mp 3357 3358 3461
intro 3462
mp 3317 3318 3463
intro 3464
mp 2832 2386 3465
* 2622 17
s 3467
= 1993 3468
imp 3469 89
all 3470
imp 3471 89
* 1 3468
+ 3473 1231
= 117 3474
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 3472 3479
imp 3480 89
= 624 3468
imp 3482 89
all 3483
imp 3484 89
+ 3473 132
= 117 3486
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
imp 3485 3491
imp 3492 89
* 2771 117
s 3494
= 1230 3495
imp 3496 89
all 3497
imp 3498 89
* 1 3495
+ 3500 257
= 132 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 3499 3506
imp 3507 89
= 7 3495
imp 3509 89
all 3510
imp 3511 89
+ 3500 5
= 132 3513
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
imp 3512 3518
imp 3519 89
imp 3520 3049
imp 3508 3521
* 2922 132
s 3523
= 174 3524
imp 3525 89
all 3526
imp 3527 89
* 1 3524
+ 3529 17
= 257 3530
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
imp 3528 3535
imp 3536 89
= 7 3524
imp 3538 89
all 3539
imp 3540 89
+ 3529 5
= 257 3542
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 3541 3547
imp 3548 89
imp 3549 109
imp 3537 3550
all 3551
= 174 446
imp 3553 89
all 3554
imp 3555 89
+ 3368 17
= 574 3557
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
imp 3556 3562
imp 3563 89
imp 3376 109
imp 3564 3565
all 3566
all 3567
= 581 524
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
imp 522 3573
imp 3574 89
= 581 679
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
imp 678 3580
imp 3581 89
imp 3582 109
imp 3575 3583
all 3584
all 3585
all 3586
spec 692 17 2386
spec 3587 5 3588
spec 3568 623 3589
spec 3552 117 3590
spec 3522 2833 3591
mp 3493 3592 2386
= 1230 625
imp 3594 89
all 3595
imp 3596 89
+ 851 1
= 3598 851
imp 3599 89
all 3600
imp 3601 89
* 851 117
s 3603
= 7 3604
imp 3605 89
all 3606
imp 3607 89
* 1 3604
+ 3609 5
= 132 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3608 3615
imp 3616 89
= 822 3495
imp 3618 89
all 3619
imp 3620 89
+ 3500 820
= 132 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 3621 3627
imp 3628 89
imp 3617 3629
imp 3602 3630
imp 2618 3349
all 3632
spec 3633 132 2386
spec 3631 1 3634
spec 97 623 2386
mp 3597 3635 3636
mp 3247 3637 2386
mp 3481 3593 3638
mp 3226 3466 3639
intro 3640
mp 3229 3271 3641
intro 3642
mp 3270 2386 3643
intro 3644
gen 3645
mp 3249 3263 3646
intro 3647
dne 3648
intro 3649
mp 2152 2386 2386
intro 3651
intro 3652
mp 2154 2386 3653
intro 3654
dne 3655
mp 2152 3650 3656
intro 3657
mp 858 2386 2386
intro 3659
intro 3660
mp 2154 2386 3661
intro 3662
dne 3663
mp 858 3658 3664
intro 3665
mp 2155 2386 2386
intro 3667
intro 3668
mp 2157 2386 3669
intro 3670
dne 3671
mp 2155 3666 3672
intro 3673
mp 237 2386 2386
intro 3675
intro 3676
mp 2157 2386 3677
intro 3678
dne 3679
mp 237 3674 3680
intro 3681
mp 2158 3682 2386
mp 3232 2386 3683
intro 3684
gen 3685
mp 2160 2386 3686
intro 3687
dne 3688
mp 3225 2386 3689
intro 3690
gen 3691
mp 2163 2386 3692
intro 3693
dne 3694
intro 3695
gen 3696
gen 3697
gen 3698
mp 2210 3224 3699
intro 3700
= 51 51
imp 2111 3702
= 222 2113
imp 3704 89
all 3705
imp 3706 89
+ 2122 51
= 3708 51
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
imp 3707 3713
imp 3714 89
imp 2117 3715
imp 3716 89
imp 3703 3717
imp 3718 89
imp 2111 2034
= 2123 51
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
imp 2121 3725
imp 3726 89
imp 2117 3727
imp 3728 89
imp 3720 3729
imp 3730 89
= 2113 0
= 5 51
imp 3732 3733
= 294 862
imp 3735 89
all 3736
imp 3737 89
= 174 862
imp 3739 89
all 3740
imp 3741 89
* 862 1
+ 3743 17
= 3744 51
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
imp 3742 3749
imp 3750 89
imp 3738 3751
imp 3752 89
imp 3734 3753
imp 3754 89
imp 3732 2034
= 7 862
imp 3757 89
all 3758
imp 3759 89
+ 3743 5
= 3761 51
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
imp 3760 3766
imp 3767 89
imp 3738 3768
imp 3769 89
imp 3756 3770
imp 3771 89
imp 3772 109
imp 3755 3773
= 862 0
imp 3775 3733
= 294 2622
imp 3777 89
all 3778
imp 3779 89
= 174 2622
imp 3781 89
all 3782
imp 3783 89
* 2622 1
+ 3785 17
= 3786 51
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
imp 3784 3791
imp 3792 89
imp 3780 3793
imp 3794 89
imp 3776 3795
imp 3796 89
imp 3775 2034
= 7 2622
imp 3799 89
all 3800
imp 3801 89
+ 3785 5
= 3803 51
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
imp 3802 3808
imp 3809 89
imp 3780 3810
imp 3811 89
imp 3798 3812
imp 3813 89
imp 3814 109
imp 3797 3815
all 3816
imp 1468 3733
= 1748 51
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
imp 802 3823
imp 3824 89
imp 555 3825
imp 3826 89
imp 3818 3827
imp 3828 89
imp 1468 2034
= 1516 51
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 485 3835
imp 3836 89
imp 555 3837
imp 3838 89
imp 3830 3839
imp 3840 89
imp 3841 109
imp 3829 3842
all 3843
all 3844
spec 1764 51 2386
spec 3845 261 3846
spec 3817 1 3847
spec 3774 51 3848
imp 3732 109
= 3744 5
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
imp 3742 3855
imp 3856 89
imp 3738 3857
imp 3858 89
imp 3850 3859
imp 3860 89
imp 241 1286
all 3862
all 3863
imp 3864 2022
imp 3865 89
imp 3866 89
imp 237 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3875 2034
spec 2036 117 2386
spec 3876 5 3877
mp 2110 3878 2386
subst 3861 5 51 3879 2386
mp 3731 3849 3880
* 261 0
+ 3882 51
= 3883 51
imp 3884 89
imp 3707 3885
imp 3886 89
* 2113 0
+ 3888 1
= 3889 51
imp 3890 89
imp 3760 3891
imp 3892 89
imp 3893 3772
+ 863 1
= 3895 51
imp 3896 89
imp 3802 3897
imp 3898 89
imp 3899 3814
all 3900
= 980 51
imp 3902 89
imp 485 3903
imp 3904 89
imp 3905 3841
all 3906
all 3907
spec 1556 51 2386
spec 3908 261 3909
spec 3901 0 3910
spec 3894 51 3911
+ 221 17
= 3913 261
spec 3705 17 2386
+ 221 117
= 3916 1
+ 51 17
+ 51 3918
= 1 2113
= 2113 1
+ 3918 51
+ 51 117
+ 3923 51
= 3924 1
+ 51 1932
+ 117 51
+ 51 3927
= 3928 294
+ 1 117
= 118 3930
spec 15 17 2386
spec 3931 51 3932
refl 3926
law 3934
subst 3929 1932 3918 3933 3935
+ 3923 1
+ 51 118
= 3937 3938
+ 51 5
+ 3940 1
+ 51 8
= 3941 3942
all 3943
spec 23 51 2386
spec 3944 17 3945
spec 3939 51 3946
subst 3925 3926 3919 3936 3947
s 3918
= 1 3924
+ 3918 0
s 3951
+ 3923 0
s 3953
= 3954 198
add0 3918
law 3956
refl 3952
law 3958
subst 3955 3951 3918 3957 3959
addS 3918 0
law 3961
subst 3925 3952 3949 3960 3962
refl 3922
law 3964
subst 3950 3922 3949 3963 3965
= 2113 198
= 361 1
= 1 3927
= 3927 1
+ 17 0
s 3971
+ 117 0
s 3973
= 3974 198
add0 17
law 3976
refl 3972
law 3978
subst 3975 3971 17 3977 3979
addS 17 0
law 3981
subst 3970 3972 173 3980 3982
refl 1932
law 3984
subst 3969 1932 173 3983 3985
subst 3968 1932 3918 3933 3986
refl 261
law 3988
subst 3967 173 3918 3987 3989
subst 3921 3949 3922 3966 3990
subst 3921 3922 3919 3948 3991
subst 3920 261 3919 3992 3989
+ 51 51
+ 3994 17
+ 3994 1
+ 51 294
= 3996 3997
spec 3944 51 3945
spec 3998 17 3999
= 3916 3930
= 1 3994
= 3994 1
+ 51 0
s 4004
= 4005 198
add0 51
law 4007
refl 4005
law 4009
subst 4006 4004 51 4008 4010
addS 51 0
law 4012
subst 4003 4005 221 4011 4013
refl 3994
law 4015
subst 4002 3994 221 4014 4016
refl 3913
law 4018
subst 4001 221 3994 4017 4019
subst 3917 3995 3919 4000 4020
subst 3917 3919 261 3993 4021
mp 3914 3915 4022
intro 4023
mp 3707 2386 4024
+ 3888 51
= 4026 1
+ 0 51
spec 3 51 2386
+ 1 51
= 4026 4030
= 3888 1
* 3919 0
mul0 3919
law 4034
* 1 0
= 3888 4036
refl 3882
law 4038
subst 4037 261 3919 3992 4039
subst 4032 4033 0 4035 4040
refl 3883
law 4042
subst 4031 3882 0 4041 4043
subst 4027 4028 51 4029 4044
mp 3884 4025 4045
intro 4046
mp 3887 3912 4047
mp 3719 3881 4048
intro 4049
intro 4050
gen 4051
gen 4052
gen 4053
gen 4054
mp 2140 3701 4055
intro 4056
= 0 51
imp 2070 4058
+ 55 0
= 4060 51
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
imp 2075 4065
imp 4066 89
imp 2075 4067
imp 4068 89
imp 4059 4069
imp 4070 89
imp 2070 2034
= 2080 51
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
imp 2079 4077
imp 4078 89
imp 2075 4079
imp 4080 89
imp 4072 4081
imp 4082 89
imp 2070 3733
+ 55 17
= 4085 51
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
imp 2244 4090
imp 4091 89
imp 2075 4092
imp 4093 89
imp 4084 4094
imp 4095 89
imp 4083 109
imp 4096 4097
all 4098
spec 3845 51 3846
spec 4099 1 4100
spec 4098 0 4101
imp 2070 109
= 4085 5
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
imp 2244 4108
imp 4109 89
imp 2075 4110
imp 4111 89
imp 4103 4112
imp 4113 89
subst 4114 5 51 2715 2386
mp 4083 4102 4115
* 51 51
+ 4117 0
= 4118 51
imp 4119 89
imp 2075 4120
imp 4121 89
+ 4117 1
= 4123 51
imp 4124 89
imp 2079 4125
imp 4126 89
imp 4127 4083
+ 223 1
= 4129 51
imp 4130 89
imp 2079 4131
imp 4132 89
imp 4133 4083
all 4134
spec 3908 51 3909
spec 4135 51 4136
spec 4128 0 4137
spec 298 0 2386
mp 2075 2386 4139
= 4118 1
+ 1 0
= 4118 4142
spec 56 51 2386
refl 4118
law 4145
subst 4143 4117 51 4144 4146
subst 4141 4004 51 4008 4147
mp 4119 4140 4148
intro 4149
mp 4122 4138 4150
mp 4071 4116 4151
intro 4152
intro 4153
gen 4154
gen 4155
gen 4156
mp 2096 4057 4157
intro 4158
imp 1967 2034
= 1977 51
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
imp 1976 4165
imp 4166 89
imp 1972 4167
imp 4168 89
imp 4160 4169
imp 4170 89
imp 4171 2034
spec 1990 51 2386
spec 4172 1 4173
imp 1967 109
+ 48 17
= 4176 5
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
imp 241 4181
imp 4182 89
imp 1972 4183
imp 4184 89
imp 4175 4185
imp 4186 89
subst 4187 5 51 2715 2386
mp 4171 4174 4188
intro 4189
intro 4190
gen 4191
gen 4192
gen 4193
mp 2069 4159 4194
intro 4195
imp 2690 2034
spec 2036 5 2386
spec 4197 1 4198
mp 2033 4199 2386
intro 4200
gen 4201
gen 4202
mp 2037 4196 4203
intro 4204
= 17 51
= 624 3320
imp 4207 89
all 4208
imp 4209 89
+ 3325 132
= 117 4211
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
imp 4210 4216
imp 4217 89
= 7 3320
imp 4219 89
all 4220
imp 4221 89
+ 3325 5
= 117 4223
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
imp 4222 4228
imp 4229 89
= 117 1
imp 4230 4231
imp 4218 4232
* 51 117
s 4234
= 174 4235
imp 4236 89
all 4237
imp 4238 89
* 1 4235
+ 4240 17
= 132 4241
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
imp 4239 4246
imp 4247 89
= 7 4235
imp 4249 89
all 4250
imp 4251 89
+ 4240 5
= 132 4253
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
imp 4252 4258
imp 4259 89
imp 4260 109
imp 4248 4261
all 4262
= 574 524
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
imp 522 4268
imp 4269 89
= 574 679
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
imp 678 4275
imp 4276 89
imp 4277 109
imp 4270 4278
all 4279
all 4280
all 4281
spec 692 5 2386
spec 4282 1 4283
spec 690 0 4284
spec 4263 17 4285
spec 4233 51 4286
mp 2021 4287 2386
mp 237 4288 2386
intro 4289
mp 2021 2386 2386
intro 4291
intro 4292
mp 2023 2386 4293
intro 4294
dne 4295
mp 2021 4290 4296
intro 4297
mp 2009 2386 2386
intro 4299
intro 4300
mp 2023 2386 4301
intro 4302
dne 4303
mp 2009 4298 4304
intro 4305
mp 2024 2386 2386
intro 4307
intro 4308
mp 2026 2386 4309
intro 4310
dne 4311
mp 2024 4306 4312
intro 4313
mp 2026 2386 3677
intro 4315
dne 4316
mp 237 4314 4317
intro 4318
mp 2027 4319 2386
mp 4206 2386 4320
intro 4321
gen 4322
mp 2029 2386 4323
intro 4324
dne 4325
mp 3733 2386 4326
intro 4327
gen 4328
mp 2032 2386 4329
intro 4330
dne 4331
intro 4332
gen 4333
gen 4334
mp 2037 4205 4335
intro 4336
mp 1968 2386 2386
intro 4338
intro 4339
mp 1987 2386 4340
intro 4341
dne 4342
refl 0
law 4344
mp 1967 4343 4345
intro 4346
gen 4347
gen 4348
mp 1991 4337 4349
intro 4350
= 624 1933
imp 4352 89
all 4353
imp 4354 89
= 1910 132
imp 4356 89
all 4357
imp 4358 89
* 117 117
s 4360
+ 4361 1
= 4362 5
imp 4363 89
all 4364
imp 4365 89
* 3927 3927
= 7 4367
imp 4368 89
all 4369
imp 4370 89
imp 4371 1941
imp 4366 4372
spec 1944 5 2386
spec 4373 117 4374
refl 117
law 4376
subst 952 117 17 2386 4377
= 1 1866
refl 402
law 4380
subst 4379 402 1 2386 4381
subst 957 1 402 4382 2386
subst 4366 17 117 4378 4383
mp 4359 4375 4384
= 727 1933
imp 4386 89
all 4387
imp 4388 89
= 727 361
imp 4390 89
all 4391
imp 4392 89
= 624 623
imp 4394 89
all 4395
imp 4396 89
imp 3441 3441
imp 4397 4398
+ 5 51
* 4400 4400
= 1230 17
imp 4402 89
all 4403
imp 4404 89
= 1230 5
imp 4406 89
all 4407
imp 4408 89
imp 113 4409
imp 4405 4410
all 4411
spec 130 173 2386
spec 4412 173 4413
spec 4399 4401 4414
= 173 173
imp 3968 3441
spec 115 173 2386
spec 4417 173 4418
refl 173
law 4420
mp 4416 4419 4421
mp 4393 4415 4422
s 1949
+ 4424 1
= 4425 1933
imp 4426 89
all 4427
imp 4428 89
= 727 4424
imp 4430 89
all 4431
imp 4432 89
* 221 117
+ 17 4434
s 4435
= 624 4436
imp 4437 89
all 4438
imp 4439 89
+ 4436 1
= 4441 5
imp 4442 89
all 4443
imp 4444 89
imp 4445 3441
imp 4440 4446
+ 1 2248
s 4448
spec 4412 4449 4413
spec 4447 4401 4450
= 624 6
imp 4452 89
all 4453
imp 4454 89
imp 697 4455
spec 180 17 2386
spec 4456 4448 4457
mp 1953 4458 2386
mp 4433 4451 4459
= 4449 4401
= 4424 1
imp 4462 4445
spec 115 4449 2386
spec 4463 4401 4464
+ 402 2248
s 4466
+ 1866 1948
s 4468
= 4469 1
+ 5 402
+ 5 4471
+ 51 4472
= 1 1933
= 1933 1
* 3940 3940
* 3918 3918
= 4477 1
+ 3940 4471
+ 3918 1
+ 51 25
= 4480 4481
spec 3944 5 3945
spec 4482 4471 4483
* 51 3940
* 5 3940
+ 4485 4486
* 51 3918
* 17 3918
+ 4488 4489
= 4490 1
+ 3940 4486
+ 3918 4489
= 4493 4480
= 4489 1
* 5 51
+ 4496 402
* 17 51
+ 4498 1866
+ 1 1866
= 4499 4500
spec 53 5 2386
refl 4497
law 4503
subst 4501 4496 5 4502 4504
* 17 294
+ 4498 70
= 4506 4507
* 117 8
+ 153 316
= 4509 4510
all 4511
spec 74 5 2386
spec 4512 51 4513
spec 4508 5 4514
subst 4495 4497 4471 4505 4515
refl 4492
law 4517
subst 4494 4486 4471 4516 4518
+ 1 4489
= 4490 4520
= 4488 1
+ 4117 223
+ 4117 3319
= 4524 1
+ 51 223
+ 51 3319
= 4527 294
spec 56 5 2386
refl 4526
law 4530
subst 4528 223 5 4529 4531
+ 1 3319
= 4524 4533
refl 4523
law 4535
subst 4534 4117 51 4144 4536
subst 4525 4526 3940 4532 4537
* 51 294
+ 4117 55
= 4539 4540
* 51 8
+ 223 55
= 4542 4543
all 4544
spec 74 51 2386
spec 4545 51 4546
spec 4541 5 4547
subst 4522 4523 3940 4538 4548
refl 4487
law 4550
subst 4521 4485 3940 4549 4551
subst 4491 4492 4479 4519 4552
* 3918 1
+ 55 70
= 4554 4555
* 3940 1
+ 55 59
= 4557 4558
all 4559
spec 80 51 2386
spec 4560 5 4561
spec 4556 3940 4562
subst 4478 4487 4479 4553 4563
subst 4478 4479 4473 4484 4564
* 3940 4400
* 3918 1932
= 4567 4554
= 25 42
spec 15 5 2386
spec 4569 51 4570
refl 4566
law 4572
subst 4568 4400 3940 4571 4573
* 1 1932
= 1933 4575
refl 4401
law 4577
subst 4576 4400 3940 4571 4578
subst 4475 4566 4476 4574 4579
subst 4475 4476 4473 4565 4580
subst 4474 4401 4473 4581 4578
+ 4472 51
+ 17 1866
+ 17 4584
+ 4585 51
= 4586 1
+ 51 4471
+ 5 4588
+ 17 294
= 4590 4481
+ 117 8
+ 5 118
= 4592 4593
all 4594
spec 34 5 2386
spec 4595 51 4596
spec 4591 4471 4597
+ 4471 51
+ 5 4599
+ 4584 51
+ 17 4601
= 4602 25
= 4601 1
+ 51 402
+ 5 4605
spec 4591 402 4597
+ 402 51
+ 5 4608
+ 1866 51
+ 17 4610
= 4611 25
= 1867 4500
spec 15 402 2386
spec 4613 51 4614
refl 4609
law 4616
subst 4612 4608 4605 4615 4617
+ 4584 1
+ 17 1867
= 4619 4620
= 164 4592
all 4622
spec 23 5 2386
spec 4623 402 4624
spec 4621 51 4625
subst 4604 4609 4606 4618 4626
subst 4604 4606 4588 4607 4627
refl 4600
law 4629
subst 4603 4599 4588 4628 4630
+ 4585 1
+ 17 4619
= 4632 4633
spec 4623 4471 4624
spec 4634 51 4635
subst 4587 4600 4589 4631 4636
subst 4587 4589 4473 4598 4637
s 4472
= 1 4586
+ 4472 0
s 4641
+ 4585 0
s 4643
= 4644 198
add0 4472
law 4646
refl 4642
law 4648
subst 4645 4641 4472 4647 4649
addS 4472 0
law 4651
subst 4587 4642 4639 4650 4652
refl 4583
law 4654
subst 4640 4583 4639 4653 4655
= 4469 198
= 4468 1
+ 5 5
+ 402 4659
+ 17 17
+ 1866 4661
= 4662 1
+ 402 5
+ 5 4664
+ 1866 17
+ 17 4666
= 4667 25
spec 4613 5 4614
refl 4665
law 4670
subst 4668 4664 4471 4669 4671
+ 1866 25
= 4673 4620
+ 4360 8
+ 4360 1
+ 5 4676
= 4675 4677
all 4678
spec 34 402 2386
spec 4679 5 4680
spec 4674 5 4681
subst 4663 4665 4472 4672 4682
= 4468 1867
= 1948 1
* 3994 5
* 3994 17
= 4687 1
+ 223 223
+ 3319 3319
= 4690 1
+ 5 223
+ 17 3319
= 4693 25
refl 4692
law 4695
subst 4694 223 5 4529 4696
= 4690 4533
refl 4689
law 4699
subst 4698 223 5 4529 4700
subst 4691 4692 4659 4697 4701
* 3994 1
+ 55 55
= 4703 4704
spec 4560 51 4561
spec 4705 5 4706
subst 4688 4689 4659 4702 4707
* 1 17
= 1948 4709
refl 2248
law 4711
subst 4710 221 3994 4017 4712
subst 4685 4686 4659 4708 4713
refl 4466
law 4715
subst 4684 2248 4659 4714 4716
subst 4658 4660 4472 4683 4717
refl 4467
law 4719
subst 4657 4466 4472 4718 4720
subst 4470 4639 4583 4656 4721
subst 4470 4583 4473 4638 4722
subst 4470 4473 4401 4582 4723
+ 1 1948
s 4725
= 4424 4726
refl 4449
law 4728
subst 4727 1 402 4382 4729
subst 4462 4467 4401 4724 4730
mp 4461 4465 4731
mp 4429 4460 4732
mp 4389 4423 4733
subst 4371 17 117 4378 4734
mp 4355 4385 4735
intro 4736
intro 4737
intro 4738
intro 4739
gen 4740
gen 4741
gen 4742
gen 4743
mp 1966 4351 4744
intro 4745
= 4676 17
imp 4747 89
all 4748
imp 4749 89
* 361 361
= 174 4751
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
imp 4750 4756
imp 4757 89
= 4362 4360
imp 4759 89
all 4760
imp 4761 89
spec 186 1866 2386
= 25 4360
imp 4764 89
all 4765
imp 4766 89
= 4362 17
imp 4768 89
all 4769
imp 4770 89
* 132 132
s 4772
+ 4773 1
= 4774 117
imp 4775 89
all 4776
imp 4777 89
= 4774 5
imp 4779 89
all 4780
imp 4781 89
imp 126 4782
imp 4778 4783
* 257 257
s 4785
+ 4786 1
= 4787 17
imp 4788 89
all 4789
imp 4790 89
= 4787 5
imp 4792 89
all 4793
imp 4794 89
imp 113 4795
imp 4791 4796
all 4797
spec 130 1909 2386
spec 4798 5 4799
spec 4784 1866 4800
mp 4771 4801 2386
= 5 1866
imp 1502 126
spec 115 5 2386
spec 4804 1866 4805
= 402 1851
= 402 117
= 1096 132
imp 4809 89
all 4810
imp 4811 89
= 624 1101
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
imp 4812 4817
imp 4818 89
imp 4819 1918
imp 4808 4820
all 4821
spec 1926 5 2386
spec 4822 1 4823
spec 1924 17 4824
mp 1852 4825 2386
mp 4758 4826 2386
subst 1514 17 1 4827 3059
refl 1851
law 4829
subst 4807 1 17 4828 4830
= 1 402
subst 4832 1851 5 2386 4830
subst 1502 1851 1866 4831 4833
mp 4803 4806 4834
mp 4767 4802 4835
mp 4762 4763 4836
intro 4837
= 4676 4361
imp 4839 89
all 4840
imp 4841 89
+ 4772 1
= 4843 4773
imp 4844 89
all 4845
imp 4846 89
= 4843 5
imp 4848 89
all 4849
imp 4850 89
imp 4782 4851
imp 4847 4852
+ 4785 1
= 4854 17
imp 4855 89
all 4856
imp 4857 89
= 4854 5
imp 4859 89
all 4860
imp 4861 89
imp 113 4862
imp 4858 4863
all 4864
spec 130 1866 2386
spec 4865 1909 4866
spec 4853 5 4867
spec 107 1866 2386
mp 4842 4868 4869
mp 4771 4870 2386
mp 4750 2386 4871
= 4367 1
+ 51 4585
= 1 4751
= 4751 1
* 3923 3923
= 4877 1
+ 3918 4584
spec 3939 4584 3946
* 51 3923
* 117 3923
+ 4881 4882
= 4883 1
+ 3923 4882
= 4885 3937
= 4882 1
* 117 51
+ 4888 4360
+ 1 4360
= 4889 4890
spec 53 17 2386
refl 4499
law 4893
subst 4891 4498 17 4892 4894
* 117 294
+ 4888 316
= 4896 4897
* 132 8
+ 997 958
= 4899 4900
all 4901
spec 74 17 2386
spec 4902 51 4903
spec 4898 17 4904
subst 4887 4499 4584 4895 4905
refl 4493
law 4907
subst 4886 4489 4584 4906 4908
+ 1 4882
= 4883 4910
= 4881 1
+ 4117 4234
= 4913 1
+ 51 4234
= 4915 294
spec 56 17 2386
refl 4527
law 4918
subst 4916 3319 17 4917 4919
+ 1 4234
= 4913 4921
refl 4524
law 4923
subst 4922 4117 51 4144 4924
subst 4914 4527 3918 4920 4925
spec 4541 17 4547
subst 4912 4524 3918 4926 4927
refl 4490
law 4929
subst 4911 4488 3918 4928 4930
subst 4884 4493 4879 4909 4931
* 3923 1
+ 55 316
= 4933 4934
spec 4560 17 4561
spec 4935 3918 4936
subst 4878 4490 4879 4932 4937
subst 4878 4879 4874 4880 4938
* 3918 173
* 3923 361
= 4941 4933
refl 4940
law 4943
subst 4942 173 3918 3987 4944
* 1 361
= 4751 4946
refl 1877
law 4948
subst 4947 173 3918 3987 4949
subst 4876 4940 4477 4945 4950
subst 4876 4477 4874 4939 4951
subst 4875 1877 4874 4952 4949
* 3923 3927
= 4954 4933
refl 4567
law 4956
subst 4955 1932 3918 3933 4957
* 1 3927
= 4367 4959
refl 1933
law 4961
subst 4960 1932 3918 3933 4962
subst 4873 4567 4477 4958 4963
subst 4873 4477 4874 4939 4964
subst 4873 4874 1877 4953 4965
subst 3431 1933 1877 4966 2386
mp 4755 4872 4967
intro 4968
mp 4758 4838 4969
mp 89 2386 4970
intro 4971
gen 4972
mp 1939 2386 4973
intro 4974
dne 4975
intro 4976
intro 4977
intro 4978
gen 4979
gen 4980
mp 1945 4746 4981
intro 4982
= 1096 4360
imp 4984 89
all 4985
imp 4986 89
= 4362 1101
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
imp 4987 4992
imp 4993 89
imp 4994 937
spec 1920 5 2386
spec 4995 1 4996
= 1867 5
imp 4998 89
all 4999
imp 5000 89
= 7 1877
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
imp 5001 5006
imp 5007 89
subst 4379 402 17 2386 4381
subst 5008 17 402 5009 2386
mp 1917 4997 5010
intro 5011
intro 5012
gen 5013
gen 5014
gen 5015
mp 1927 4983 5016
intro 5017
= 1867 1866
imp 5019 89
all 5020
imp 5021 89
= 1910 1877
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
imp 5022 5027
imp 5028 89
= 1867 4360
imp 5030 89
all 5031
imp 5032 89
= 4362 1877
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
imp 5033 5038
imp 5039 89
imp 4994 109
imp 5040 5041
= 1867 4772
imp 5043 89
all 5044
imp 5045 89
= 4774 1877
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
imp 5046 5051
imp 5052 89
= 1096 4772
imp 5054 89
all 5055
imp 5056 89
= 4774 1101
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
imp 5057 5062
imp 5063 89
imp 5064 109
imp 5053 5065
all 5066
spec 1888 402 2386
spec 5067 1 5068
spec 5042 5 5069
mp 1917 5070 2386
spec 1903 5 2386
mp 5029 5071 5072
intro 5073
gen 5074
gen 5075
mp 1921 5018 5076
intro 5077
spec 97 1851 2386
mp 1900 2386 5079
spec 1895 1 2386
mp 1895 5080 5081
intro 5082
gen 5083
mp 1904 5078 5084
intro 5085
s 1851
+ 1 1
+ 5087 5088
* 198 198
= 5089 5090
spec 1893 5088 2386
+ 1890 4659
= 5093 1
+ 1 1851
+ 1 5095
+ 51 5096
= 1 1101
= 1101 1
* 294 294
= 4476 1
+ 294 5095
spec 3944 1 3945
spec 3943 5095 5103
* 1 294
+ 4539 5105
= 4487 1
+ 294 5105
= 4492 3941
= 4486 1
+ 52 1851
+ 1 402
= 4497 5112
spec 53 1 2386
refl 5111
law 5115
subst 5113 52 1 5114 5116
* 5 294
+ 4496 59
= 5118 5119
spec 74 1 2386
spec 73 51 5121
spec 5120 1 5122
subst 5110 5111 5095 5117 5123
refl 5108
law 5125
subst 5109 5105 5095 5124 5126
+ 1 4486
= 4487 5128
= 4485 1
= 4523 1
+ 51 55
= 4526 294
refl 5132
law 5134
subst 5133 55 1 2576 5135
+ 1 223
= 4523 5137
refl 4540
law 5139
subst 5138 4117 51 4144 5140
subst 5131 5132 294 5136 5141
spec 4541 1 4547
subst 5130 4540 294 5142 5143
refl 5106
law 5145
subst 5129 4539 294 5144 5146
subst 5107 5108 5102 5127 5147
spec 4560 1 4561
spec 4559 294 5149
subst 5101 5106 5102 5148 5150
subst 5101 5102 5097 5104 5151
* 294 198
* 3940 6
= 5154 4557
spec 15 1 2386
spec 14 51 5156
= 1 4400
= 4400 1
s 4142
+ 5 0
s 5161
= 5162 198
add0 1
law 5164
refl 5160
law 5166
subst 5163 4142 1 5165 5167
addS 1 0
law 5169
subst 5159 5160 198 5168 5170
refl 4030
law 5172
subst 5158 4030 198 5171 5173
subst 899 4030 294 5157 5174
refl 5153
law 5176
subst 5155 198 294 5175 5177
* 1 6
= 1101 5179
refl 5090
law 5181
subst 5180 198 294 5175 5182
subst 5099 5153 5100 5178 5183
subst 5099 5100 5097 5152 5184
subst 5098 5090 5097 5185 5182
+ 51 1851
+ 5187 5088
+ 4605 4659
= 5189 1
+ 1851 5088
+ 51 5191
+ 51 4660
= 5193 294
= 4660 1
+ 1851 1
+ 1 5196
= 4665 8
= 1096 5112
spec 15 1851 2386
spec 5199 1 5200
refl 5197
law 5202
subst 5198 5196 5095 5201 5203
+ 402 8
+ 5 1096
= 5205 5206
+ 1866 8
+ 5 1867
= 5208 5209
all 5210
spec 34 1851 2386
spec 5211 1 5212
spec 5207 1 5213
subst 5195 5197 5096 5204 5214
refl 5192
law 5216
subst 5194 5191 5096 5215 5217
+ 4605 1
+ 51 1096
= 5219 5220
spec 3944 1851 3945
spec 5221 5088 5222
subst 5190 5192 5097 5218 5223
+ 1 4659
= 5093 5225
= 1890 1
+ 1851 51
spec 5199 51 5200
= 1 4608
= 4608 1
+ 1851 0
s 5232
+ 402 0
s 5234
= 5235 198
add0 1851
law 5237
refl 5233
law 5239
subst 5236 5232 1851 5238 5240
addS 1851 0
law 5242
subst 5231 5233 5087 5241 5243
refl 5228
law 5245
subst 5230 5228 5087 5244 5246
subst 5227 5228 5187 5229 5247
refl 5089
law 5249
subst 5226 5087 5187 5248 5250
subst 5094 5188 5097 5224 5251
subst 5094 5097 5090 5186 5252
mp 5091 5092 5253
intro 5254
gen 5255
mp 1896 5086 5256
intro 5257
imp 342 1502
imp 126 5259
spec 219 5 2386
spec 5260 1 5261
= 4676 132
imp 5263 89
all 5264
imp 5265 89
imp 4819 126
imp 5266 5267
= 1867 257
imp 5269 89
all 5270
imp 5271 89
= 1096 257
imp 5273 89
all 5274
imp 5275 89
= 1230 1101
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
imp 5276 5281
imp 5282 89
imp 5283 113
imp 5272 5284
all 5285
spec 1875 17 2386
spec 5286 5 5287
spec 5268 1 5288
mp 1871 2386 2386
intro 5290
intro 5291
mp 1883 2386 5292
intro 5293
dne 5294
mp 1871 5289 5295
mp 1119 5296 2386
mp 113 5262 5297
= 1867 132
imp 5299 89
all 5300
imp 5301 89
imp 4819 113
imp 5302 5303
spec 5286 1 5287
spec 5304 5 5305
mp 1112 2386 2386
intro 5307
intro 5308
mp 1118 2386 5309
intro 5310
dne 5311
mp 1112 5306 5312
mp 1884 5313 2386
mp 209 5298 5314
intro 5315
intro 5316
gen 5317
gen 5318
gen 5319
mp 1889 5258 5320
intro 5321
imp 441 89
spec 1864 1 2386
spec 1863 5 5324
= 727 117
imp 5326 89
all 5327
imp 5328 89
spec 186 17 2386
+ 1101 1
= 5331 117
imp 5332 89
all 5333
imp 5334 89
= 624 1877
imp 5336 89
all 5337
imp 5338 89
+ 1877 1
= 5340 5
imp 5341 89
all 5342
imp 5343 89
imp 5344 3441
imp 5339 5345
spec 4412 5090 4413
spec 5346 17 5347
mp 1116 2386 2386
intro 5349
intro 5350
mp 1118 2386 5351
intro 5352
dne 5353
mp 1116 5348 5354
= 5331 1866
imp 5356 89
all 5357
imp 5358 89
= 5340 4360
imp 5360 89
all 5361
imp 5362 89
= 4676 5
imp 5364 89
all 5365
imp 5366 89
imp 5367 5344
imp 5363 5368
+ 4751 1
= 5370 17
imp 5371 89
all 5372
imp 5373 89
= 5370 5
imp 5375 89
all 5376
imp 5377 89
imp 113 5378
imp 5374 5379
all 5380
spec 130 5090 2386
spec 5381 402 5382
spec 5369 17 5383
= 5340 153
imp 5385 89
all 5386
imp 5387 89
imp 191 5388
imp 802 5389
= 727 132
imp 5391 89
all 5392
imp 5393 89
* 361 17
+ 5395 1
= 5396 997
imp 5397 89
all 5398
imp 5399 89
imp 113 5400
imp 5394 5401
all 5402
= 624 117
imp 5404 89
all 5405
imp 5406 89
* 623 17
+ 5408 1
= 5409 153
imp 5410 89
all 5411
imp 5412 89
imp 113 5413
imp 5407 5414
all 5415
all 5416
spec 162 198 2386
spec 5417 5 5418
spec 5403 198 5419
spec 5390 5 5420
mp 441 5421 2386
mp 441 5422 2386
mp 5359 5384 5423
mp 1871 5424 2386
mp 5335 5355 5425
mp 5329 5330 5426
intro 5427
mp 5323 5325 5428
intro 5429
intro 5430
gen 5431
gen 5432
gen 5433
mp 1876 5322 5434
intro 5435
imp 209 89
spec 621 1 2386
spec 620 5 5438
mp 5437 5439 2386
mp 191 2386 5440
intro 5441
dne 5442
intro 5443
gen 5444
gen 5445
mp 1865 5436 5446
intro 5447
= 1851 17
spec 1854 1 2386
subst 1514 17 5 2386 3059
subst 1947 5 17 5451 2386
mp 5449 5450 5452
intro 5453
intro 5454
intro 5455
gen 5456
gen 5457
gen 5458
mp 1861 5448 5459
intro 5460
= 198 0
= 0 198
imp 1793 89
imp 307 5464
spec 194 0 2386
spec 5465 198 5466
spec 298 1 2386
mp 298 5467 5468
= 1 6
refl 198
law 5471
subst 5470 198 0 2386 5472
mp 5463 5469 5473
intro 5474
imp 5462 1841
imp 1841 5462
imp 5477 89
imp 5476 5478
= 198 117
imp 1693 5480
= 1821 257
imp 5482 89
all 5483
imp 5484 89
+ 1069 6
= 5486 132
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
imp 5485 5491
imp 5492 89
imp 1699 5493
imp 5494 89
imp 5481 5495
imp 5496 89
= 257 0
imp 5498 952
= 294 574
imp 5500 89
all 5501
imp 5502 89
+ 1074 5
= 5504 257
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
imp 1371 5509
imp 5510 89
imp 5503 5511
imp 5512 89
imp 5499 5513
imp 5514 89
= 1074 257
imp 5516 89
all 5517
imp 5518 89
imp 196 5519
imp 5519 196
imp 5521 89
imp 5520 5522
imp 5523 89
imp 5515 5524
= 1 257
imp 936 5526
= 939 574
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
imp 441 5532
imp 5533 89
imp 303 5534
imp 5535 89
imp 5527 5536
imp 5537 89
= 70 574
imp 5539 89
all 5540
imp 5541 89
imp 196 5542
imp 5542 196
imp 5544 89
imp 5543 5545
imp 5546 89
imp 5538 5547
all 5548
spec 1791 117 2386
spec 5549 132 5550
spec 5525 198 5551
imp 5498 899
+ 261 1
= 5554 574
imp 5555 89
all 5556
imp 5557 89
+ 1074 173
= 5559 5
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 5558 5564
imp 5565 89
imp 5503 5566
imp 5567 89
imp 5553 5568
imp 5569 89
subst 952 117 5 2386 4377
imp 196 1270
= 5554 5
imp 5573 89
all 5574
imp 5575 89
+ 59 173
= 5577 117
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
imp 5576 5582
imp 5583 89
imp 307 5584
imp 5585 89
imp 5572 5586
imp 5587 89
refl 132
law 5589
subst 5526 132 17 2386 5590
subst 5588 17 132 5591 2386
subst 5570 5 117 5571 5592
mp 5497 5552 5593
mp 5477 2386 2386
intro 5595
intro 5596
mp 5479 5594 5597
intro 5598
dne 5599
mp 1841 5600 2386
mp 5462 5475 5601
intro 5602
intro 5603
intro 5604
intro 5605
gen 5606
gen 5607
gen 5608
gen 5609
gen 5610
mp 1850 5461 5611
intro 5612
imp 1967 1810
imp 1810 1967
imp 5615 89
imp 5614 5616
= 0 17
imp 951 5618
+ 958 0
= 5620 117
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
imp 422 5625
imp 5626 89
imp 422 5627
imp 5628 89
imp 5619 5629
imp 5630 89
imp 1693 1514
= 1713 132
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
imp 996 5637
imp 5638 89
imp 1699 5639
imp 5640 89
imp 5632 5641
imp 5642 89
imp 196 1841
imp 1841 196
imp 5645 89
imp 5644 5646
imp 5647 89
imp 5643 5648
imp 936 952
= 939 257
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
imp 441 5655
imp 5656 89
imp 303 5657
imp 5658 89
imp 5650 5659
imp 5660 89
= 70 257
imp 5662 89
all 5663
imp 5664 89
imp 196 5665
imp 5665 196
imp 5667 89
imp 5666 5668
imp 5669 89
imp 5661 5670
all 5671
spec 1791 17 2386
spec 5672 117 5673
spec 5649 0 5674
imp 1693 1793
+ 1069 0
= 5677 5
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
imp 1699 5682
imp 5683 89
imp 1699 5684
imp 5685 89
imp 5676 5686
imp 5687 89
subst 1514 17 1 2386 3059
= 0 5
imp 196 5690
+ 59 0
= 5692 17
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 307 5697
imp 5698 89
imp 307 5699
imp 5700 89
imp 5691 5701
imp 5702 89
subst 5703 5 117 5571 2386
subst 5688 1 17 5689 5704
mp 5631 5675 5705
mp 5614 2386 2386
intro 5707
intro 5708
mp 5617 5706 5709
intro 5710
dne 5711
mp 1967 5712 4345
intro 5713
intro 5714
intro 5715
gen 5716
gen 5717
gen 5718
gen 5719
mp 1817 5613 5720
intro 5721
+ 132 153
= 5723 1429
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
+ 0 958
= 1449 5731
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 5738 1051
spec 1438 5 2386
spec 5739 17 5740
+ 257 997
= 5742 1441
imp 5743 89
all 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
+ 17 1568
= 5750 1580
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 1652 5757
all 5758
spec 1460 5 2386
spec 5759 1 5760
spec 1458 17 5761
+ 257 958
= 1449 5763
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 1527 5770
+ 574 316
= 1428 5772
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 5661 5779
all 5780
spec 1551 17 2386
spec 5781 5 5782
spec 5771 1 5783
mp 950 5784 2386
mp 1548 5762 5785
subst 5749 1 0 2386 5786
mp 5730 5741 5787
intro 5788
mp 1784 2386 5789
imp 1468 196
= 1516 0
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
imp 485 5796
imp 5797 89
imp 555 5798
imp 5799 89
imp 5791 5800
imp 5801 89
imp 5802 89
all 5803
imp 1776 89
all 5805
imp 5806 89
spec 1561 0 2386
spec 5807 5 5808
= 959 0
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
imp 957 5814
imp 5815 89
imp 422 5816
imp 5817 89
imp 992 5818
imp 5819 89
imp 5820 196
spec 1778 17 2386
spec 5821 1 5822
mp 5802 5823 2386
= 5742 5731
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5831 109
imp 109 5831
imp 5833 89
imp 5832 5834
= 17 132
imp 951 5836
+ 958 117
= 5838 257
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
imp 5394 5843
imp 5844 89
imp 422 5845
imp 5846 89
imp 5837 5847
imp 5848 89
+ 574 1568
+ 0 1069
= 5850 5851
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 5858 1502
imp 1502 5858
imp 5860 89
imp 5859 5861
imp 5862 89
imp 5820 5863
imp 5849 5864
= 5 257
imp 1693 5866
= 1700 574
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
imp 573 5872
imp 5873 89
imp 1699 5874
imp 5875 89
imp 5867 5876
imp 5877 89
imp 1693 196
= 1713 0
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
imp 996 5884
imp 5885 89
imp 1699 5886
imp 5887 89
imp 5879 5888
imp 5889 89
+ 581 1725
+ 0 1074
= 5891 5892
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 109
imp 109 5899
imp 5901 89
imp 5900 5902
imp 5903 89
imp 5890 5904
imp 5878 5905
all 5906
= 5 574
imp 5498 5908
+ 1074 17
= 5910 581
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
imp 745 5915
imp 5916 89
imp 5503 5917
imp 5918 89
imp 5909 5919
imp 5920 89
imp 5498 937
= 5504 117
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
imp 1371 5927
imp 5928 89
imp 5503 5929
imp 5930 89
imp 5922 5931
imp 5932 89
* 581 5
+ 752 5934
* 581 1
+ 132 5936
= 5935 5937
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5944 109
imp 109 5944
imp 5946 89
imp 5945 5947
imp 5948 89
imp 5933 5949
imp 5921 5950
all 5951
all 5952
= 574 0
imp 5954 1694
= 294 581
imp 5956 89
all 5957
imp 5958 89
+ 5936 17
= 5960 132
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
imp 2168 5965
imp 5966 89
imp 5959 5967
imp 5968 89
imp 5955 5969
imp 5970 89
imp 5954 937
= 7 581
imp 5973 89
all 5974
imp 5975 89
+ 5936 5
= 5977 117
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
imp 5976 5982
imp 5983 89
imp 5959 5984
imp 5985 89
imp 5972 5986
imp 5987 89
* 752 5
+ 257 5989
* 752 1
+ 132 5991
= 5990 5992
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
imp 5999 109
imp 109 5999
imp 6001 89
imp 6000 6002
imp 6003 89
imp 5988 6004
imp 5971 6005
all 6006
all 6007
all 6008
spec 1745 17 2386
spec 6009 117 6010
spec 5953 0 6011
spec 5907 5 6012
spec 5865 1 6013
mp 1759 6014 2386
mp 5802 6015 2386
mp 5832 2386 2386
intro 6017
intro 6018
mp 5835 6016 6019
intro 6020
dne 6021
= 316 132
imp 6023 89
all 6024
imp 6025 89
= 5750 5851
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
imp 1059 6033
spec 1599 17 2386
spec 6034 117 6035
mp 6026 6036 2386
mp 5831 6022 6037
subst 1502 1 0 5824 6038
mp 936 2386 6039
intro 6040
gen 6041
mp 5804 5809 6042
intro 6043
dne 6044
intro 6045
mp 1785 5790 6046
intro 6047
intro 6048
gen 6049
gen 6050
gen 6051
mp 1792 5722 6052
intro 6053
imp 936 1967
= 1795 0
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
imp 303 6060
imp 6061 89
imp 303 6062
imp 6063 89
imp 6055 6064
imp 6065 89
= 1748 0
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
imp 802 6071
imp 6072 89
imp 555 6073
imp 6074 89
imp 1469 6075
imp 6076 89
imp 5802 109
imp 6077 6078
imp 951 936
= 2444 0
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
imp 2443 6085
imp 6086 89
imp 422 6087
imp 6088 89
imp 6080 6089
imp 6090 89
imp 5820 109
imp 6091 6092
all 6093
all 6079
all 6095
spec 1764 0 2386
spec 6096 5 6097
spec 6094 1 6098
spec 6079 0 6099
mp 1776 6100 2386
intro 4345
mp 6055 2386 6102
mp 303 2386 2386
* 5 0
+ 6105 0
= 6106 0
spec 6057 0 2386
* 17 0
+ 6109 0
= 6110 1
+ 0 0
add0 0
law 6113
= 6110 4142
mul0 5
law 6116
refl 6106
law 6118
subst 6115 6105 0 6117 6119
subst 6111 6112 0 6114 6120
mp 6107 6108 6121
intro 6122
mp 6059 6104 6123
intro 6124
intro 6125
mp 6063 6103 6126
intro 6127
mp 6066 6101 6128
intro 6129
gen 6130
gen 6131
mp 1779 6054 6132
intro 6133
imp 1468 89
imp 5394 1750
imp 6136 89
= 2444 257
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
imp 2443 6142
imp 6143 89
imp 1495 6139
imp 6145 89
imp 1946 89
imp 109 6147
= 624 257
imp 6149 89
all 6150
imp 6151 89
+ 997 117
= 6153 257
imp 6154 89
imp 6152 6155
imp 6156 89
= 1230 574
imp 6158 89
all 6159
imp 6160 89
* 257 17
+ 6162 132
= 6163 574
imp 6164 89
imp 6161 6165
imp 6166 89
+ 1568 1
= 6168 574
imp 6169 89
imp 1371 6170
imp 6171 89
imp 3049 89
imp 37 6173
imp 6174 89
imp 6172 6175
imp 6167 6176
= 3598 581
imp 6178 89
all 6179
imp 6180 89
* 574 117
+ 6182 257
= 6183 581
imp 6184 89
imp 6181 6185
imp 6186 89
+ 1725 1
= 6188 581
imp 6189 89
imp 5976 6190
imp 6191 89
= 257 1
imp 6193 89
imp 907 6194
imp 6195 89
imp 6192 6196
imp 6187 6197
all 6198
* 581 132
+ 6200 17
= 6201 752
imp 6202 89
imp 3422 6203
imp 6204 89
= 7 752
imp 6206 89
all 6207
imp 6208 89
+ 5934 1
= 6210 752
imp 6211 89
imp 6209 6212
imp 6213 89
= 132 5
imp 6215 1503
imp 6216 89
imp 6214 6217
imp 6205 6218
all 6219
all 6220
= 727 785
imp 6222 89
all 6223
imp 6224 89
* 752 117
+ 6226 17
= 6227 785
imp 6228 89
imp 6225 6229
imp 6230 89
= 7 785
imp 6232 89
all 6233
imp 6234 89
+ 5989 1
= 6236 785
imp 6237 89
imp 6235 6238
imp 6239 89
imp 6240 1505
imp 6231 6241
all 6242
all 6243
all 6244
= 1497 1195
imp 6246 89
imp 1495 6247
imp 6248 89
= 998 1195
imp 6250 89
imp 996 6251
imp 6252 89
imp 6253 1505
imp 6249 6254
all 6255
all 6256
all 6257
all 6258
spec 1512 257 2386
spec 6259 132 6260
spec 6245 5 6261
spec 6221 117 6262
spec 6199 1 6263
spec 6177 17 6264
mp 6157 6265 2386
mp 6146 6266 2386
mp 1946 2386 2386
intro 6268
intro 6269
mp 6148 6267 6270
intro 6271
dne 6272
intro 6273
mp 1495 2386 2386
mp 6138 6275 2386
intro 6276
mp 6146 6274 6277
mp 1946 2386 6278
intro 6279
gen 6280
mp 6140 2386 6281
intro 6282
dne 6283
intro 6284
mp 6141 2386 2386
intro 6286
intro 6287
mp 6143 2386 6288
intro 6289
dne 6290
mp 6141 6285 6291
intro 6292
mp 2443 2386 2386
intro 6294
intro 6295
mp 6143 2386 6296
intro 6297
dne 6298
mp 2443 6293 6299
intro 6300
= 5 132
imp 951 6302
imp 422 6144
imp 6304 89
imp 6303 6305
mp 6304 2386 2386
intro 6307
intro 6308
mp 6306 2386 6309
intro 6310
dne 6311
= 0 117
imp 6313 89
= 2 132
imp 6315 89
all 6316
imp 6317 89
imp 5464 307
imp 102 6319
spec 215 0 2386
spec 6320 117 6321
spec 102 117 2386
mp 6318 6322 6323
subst 196 0 117 2386 4345
mp 951 2386 6325
intro 6326
mp 6314 6324 6327
mp 422 6312 6328
mp 6144 6301 6329
intro 6330
mp 5394 2386 2386
mp 1749 6332 2386
intro 6333
mp 6137 6331 6334
mp 37 2386 6335
intro 6336
gen 6337
mp 1751 2386 6338
intro 6339
dne 6340
intro 6341
mp 1752 2386 2386
intro 6343
intro 6344
mp 1754 2386 6345
intro 6346
dne 6347
mp 1752 6342 6348
intro 6349
mp 802 2386 2386
intro 6351
intro 6352
mp 1754 2386 6353
intro 6354
dne 6355
mp 802 6350 6356
intro 6357
mp 1756 2386 2386
intro 6359
intro 6360
mp 1758 2386 6361
intro 6362
dne 6363
imp 5618 89
= 2 117
imp 6366 89
all 6367
imp 6368 89
spec 6320 17 6321
spec 102 17 2386
mp 6369 6370 6371
subst 196 0 17 2386 4345
mp 1468 2386 6373
intro 6374
mp 6365 6372 6375
mp 555 6364 6376
mp 1755 6358 6377
mp 109 2386 6378
intro 6379
mp 1515 2386 2386
intro 6381
intro 6382
mp 1526 2386 6383
intro 6384
dne 6385
mp 1468 6386 2386
subst 1918 1 117 6387 2712
mp 1747 2386 2386
intro 6389
intro 6390
mp 1758 2386 6391
intro 6392
dne 6393
mp 1468 6394 2386
subst 1502 117 1 6388 6395
mp 109 2386 6396
intro 6397
mp 6135 6380 6398
intro 6399
dne 6400
intro 6401
intro 6402
gen 6403
gen 6404
gen 6405
gen 6406
mp 1765 6134 6407
intro 6408
imp 1693 89
+ 117 1725
+ 17 1074
= 6411 6412
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
+ 132 5934
+ 17 5936
= 6420 6421
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
= 727 574
imp 6429 89
all 6430
imp 6431 89
imp 1371 1502
imp 6432 6433
imp 6428 6434
+ 117 5989
+ 17 5991
= 6436 6437
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 5976 109
imp 2168 6445
imp 6444 6446
all 6447
spec 1642 132 2386
spec 6448 5 6449
spec 6435 1 6450
= 1726 6412
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
+ 257 1074
= 6411 6459
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
+ 574 5936
= 6420 6467
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
+ 574 5934
= 6475 6421
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 6482 6428
imp 6474 6483
+ 117 5991
= 5990 6485
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
= 5990 6437
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 6444 6499
imp 6492 6500
all 6501
* 785 5
+ 132 6503
* 785 1
+ 117 6505
= 6504 6506
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
+ 117 6503
+ 17 6505
= 6514 6515
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
= 6504 6515
imp 6523 89
all 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 6522 6529
imp 6513 6530
all 6531
all 6532
spec 1664 132 2386
spec 6533 5 6534
spec 6502 117 6535
spec 6484 1 6536
+ 17 5934
= 6538 6467
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 5515 6545
+ 581 316
= 1428 6547
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
imp 5538 6554
all 6555
spec 1551 117 2386
spec 6556 132 6557
spec 6546 5 6558
mp 1711 6559 2386
mp 6466 6537 6560
+ 132 1725
= 6562 6412
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
+ 257 5936
= 6475 6570
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
+ 257 5934
= 6578 6421
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
all 6583
imp 6584 89
imp 6585 6482
imp 6577 6586
+ 581 5989
= 6588 6485
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
= 6588 6437
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 6444 6602
imp 6595 6603
all 6604
spec 6533 117 6534
spec 6605 17 6606
spec 6587 1 6607
mp 1734 6608 2386
+ 17 1725
= 6610 1727
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
+ 117 5934
= 6618 6421
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
+ 117 5936
= 6538 6626
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 6625 6633
+ 17 5989
= 6635 6485
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
imp 6444 6642
all 6643
spec 1460 132 2386
spec 6644 1 6645
spec 6634 17 6646
imp 5498 1514
= 5504 132
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
imp 1371 6653
imp 6654 89
imp 5503 6655
imp 6656 89
imp 6648 6657
imp 6658 89
= 6538 6570
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 6659 6666
spec 5781 132 5782
spec 6667 1 6668
mp 1724 6669 2386
mp 6617 6647 6670
mp 6569 6609 6671
mp 6458 6561 6672
mp 6419 6451 6673
mp 1708 2386 2386
intro 6675
intro 6676
mp 1710 2386 6677
intro 6678
dne 6679
= 0 132
imp 6681 89
= 2 257
imp 6683 89
all 6684
imp 6685 89
spec 6320 132 6321
spec 102 132 2386
mp 6686 6687 6688
subst 196 0 132 2386 4345
mp 1693 2386 6690
intro 6691
mp 6682 6689 6692
mp 1699 6680 6693
mp 573 2386 2386
intro 6695
intro 6696
mp 1706 6694 6697
intro 6698
dne 6699
mp 573 6674 6700
mp 1721 2386 2386
intro 6702
intro 6703
mp 1723 2386 6704
intro 6705
dne 6706
mp 1699 6707 6693
mp 996 2386 2386
intro 6709
intro 6710
mp 1719 6708 6711
intro 6712
dne 6713
mp 996 6701 6714
mp 109 2386 6715
intro 6716
mp 1712 2386 2386
intro 6718
intro 6719
mp 1723 2386 6720
intro 6721
dne 6722
mp 1693 6723 2386
subst 1918 1 17 6724 2712
+ 257 1676
+ 132 48
= 6726 6727
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
imp 6734 1946
imp 1946 6734
imp 6736 89
imp 6735 6737
+ 574 1676
= 6739 1678
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
imp 6746 3049
imp 3049 6746
imp 6748 89
imp 6747 6749
imp 6750 89
spec 1691 117 2386
spec 6751 17 6752
mp 6735 2386 2386
intro 6754
intro 6755
mp 6738 6753 6756
intro 6757
dne 6758
+ 574 69
+ 257 70
= 6760 6761
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
subst 6768 132 0 2386 2386
mp 6734 6759 6769
subst 3049 17 1 6725 6770
mp 1695 2386 2386
intro 6772
intro 6773
mp 1710 2386 6774
intro 6775
dne 6776
mp 1693 6777 2386
subst 1502 117 1 6771 6778
mp 109 2386 6779
intro 6780
mp 6410 6717 6781
intro 6782
dne 6783
intro 6784
mp 1735 2386 6785
= 6411 1727
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
+ 117 1074
= 1726 6794
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
= 6475 5937
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
all 6806
imp 6807 89
imp 6428 6482
imp 6808 6809
spec 6605 5 6606
spec 6810 17 6811
= 6538 5937
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
imp 6428 6819
spec 6644 5 6645
spec 6820 117 6821
mp 6466 6822 6560
mp 6801 6812 6823
refl 5
law 6825
subst 937 5 1 2386 6826
subst 6666 1 5 6827 6670
mp 6793 6824 6828
intro 6829
mp 1736 6786 6830
intro 6831
intro 6832
intro 6833
gen 6834
gen 6835
gen 6836
gen 6837
gen 6838
mp 1746 6409 6839
intro 6840
* 0 17
+ 132 6842
= 6843 1
= 1677 1
= 1677 118
spec 49 1 2386
refl 1678
law 6848
subst 6846 48 0 6847 6849
subst 6845 3971 17 3977 6850
subst 6844 1678 17 6851 2386
= 1 6843
add0 117
law 6854
= 6843 133
spec 49 5 2386
refl 1677
law 6858
subst 6856 1676 0 6857 6859
subst 6844 3973 117 6855 6860
subst 6853 1677 117 6861 6859
subst 3049 1677 17 6852 6862
mp 1946 2386 6863
intro 6864
gen 6865
mp 1681 2386 6866
intro 6867
dne 6868
mp 37 2386 6869
intro 6870
gen 6871
mp 1684 2386 6872
intro 6873
dne 6874
intro 6875
mp 1686 2386 6876
+ 132 1676
= 6878 1678
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
+ 17 1676
= 6886 1678
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
spec 1674 0 2386
spec 6893 5 6894
subst 6885 5 1 2386 6895
intro 6896
mp 1687 6877 6897
intro 6898
gen 6899
gen 6900
mp 1692 6841 6901
intro 6902
+ 5 6109
+ 5 70
= 6904 6905
imp 6906 89
all 6907
imp 6908 89
spec 1671 0 2386
+ 1 6105
= 6911 6911
spec 6907 0 2386
refl 6911
law 6914
mp 6912 6913 6915
intro 6916
mp 6909 6910 6917
intro 6918
gen 6919
gen 6920
mp 1675 6903 6921
intro 6922
= 6578 5937
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
all 6928
+ 257 5991
= 6588 6930
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
+ 752 6503
+ 574 6505
= 6938 6939
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
* 752 138
+ 581 6947
= 6948 6930
imp 6949 89
all 6950
imp 6951 89
spec 6944 140 2386
* 581 140
+ 574 6954
* 581 25
+ 132 6956
= 6955 6957
spec 6950 25 2386
= 6948 1
* 581 117
+ 574 6961
+ 6962 5934
* 752 132
+ 581 6964
* 752 17
+ 6965 6966
= 6967 1
* 581 17
+ 257 6969
+ 6970 5934
+ 574 6226
+ 6972 6966
= 6973 1
+ 6578 6969
+ 574 6966
+ 6976 6226
= 6977 1
+ 5937 6969
+ 5990 6226
= 6980 1
* 17 581
+ 6982 132
+ 3035 6983
* 752 140
+ 257 6985
= 1 6986
= 6986 1
+ 3035 6982
+ 132 6989
* 117 752
+ 1134 6991
+ 257 6992
= 6993 1
+ 132 6982
+ 3035 6995
+ 257 6991
+ 1134 6997
+ 1134 1
= 6998 6999
+ 1 257
= 919 7001
spec 15 132 2386
spec 7002 6982 7003
refl 6996
law 7005
subst 7000 6995 6983 7004 7006
+ 257 6999
+ 1134 919
= 7008 7009
+ 574 8
+ 5 1372
= 7011 7012
all 7013
spec 34 132 2386
spec 7014 3035 7015
spec 7010 6982 7016
subst 6994 6996 6984 7007 7017
= 6986 919
= 6985 1
* 581 42
* 752 1628
= 7022 1
+ 5936 6969
+ 5989 6226
= 7025 1
+ 3035 6969
+ 1134 6226
= 7028 6999
* 1 752
= 5991 7030
spec 66 581 2386
spec 7031 17 7032
refl 7027
law 7034
subst 7029 6969 6982 7033 7035
+ 1 6226
= 7025 7037
spec 7031 1 7032
refl 7024
law 7040
subst 7038 5936 3035 7039 7041
subst 7026 7027 6989 7036 7042
* 752 8
+ 5989 5991
= 7044 7045
* 785 8
+ 6503 6505
= 7047 7048
all 7049
spec 74 581 2386
spec 7050 1 7051
spec 7046 17 7052
subst 7023 7024 6989 7043 7053
= 6985 5991
spec 3931 1 3932
refl 6956
law 7057
subst 7055 25 42 7056 7058
subst 7020 7021 6989 7054 7059
refl 6957
law 7061
subst 7019 6956 6989 7060 7062
subst 6988 6990 6984 7018 7063
subst 6987 6957 6984 7064 7062
+ 3035 132
+ 7066 6982
+ 1134 257
+ 7068 6991
= 7069 1
+ 7068 1
= 7071 7009
* 17 785
+ 7073 5
+ 7074 1
+ 7073 8
= 7075 7076
all 7077
spec 23 3035 2386
spec 7078 132 7079
spec 7072 6982 7080
subst 7070 6996 6984 7007 7081
+ 7066 6969
+ 7068 6226
= 7084 7071
refl 7083
law 7086
subst 7085 6969 6982 7033 7087
= 6980 7037
= 5990 1
+ 132 3035
spec 7002 3035 7003
= 5990 919
refl 5937
law 7094
subst 7093 5936 3035 7039 7095
subst 7090 7091 7066 7092 7096
refl 6979
law 7098
subst 7089 5937 7066 7097 7099
subst 6981 7083 7067 7088 7100
subst 6981 7067 6984 7082 7101
subst 6981 6984 6957 7065 7102
= 6977 7037
refl 6975
law 7105
subst 7104 6578 5937 2386 7106
subst 6978 6979 6957 7103 7107
+ 6982 257
+ 820 7109
= 1 6977
+ 820 257
+ 7112 6982
* 17 752
+ 7114 574
+ 7115 6991
= 7116 1
+ 257 6982
+ 820 7118
+ 574 6991
+ 7114 7120
+ 7114 1
= 7121 7122
+ 1 574
= 1372 7124
spec 15 257 2386
spec 7125 6982 7126
refl 7119
law 7128
subst 7123 7118 7109 7127 7129
+ 7115 1
+ 7114 1372
= 7131 7132
* 117 785
+ 7134 5
+ 7135 1
+ 7134 8
= 7136 7137
all 7138
spec 23 820 2386
spec 7139 257 7140
spec 7133 6982 7141
subst 7117 7119 7110 7130 7142
+ 7112 6969
+ 7115 6226
= 7145 7131
refl 7144
law 7147
subst 7146 6969 6982 7033 7148
= 6976 1
+ 257 820
spec 7125 820 7126
= 6976 1372
spec 7031 5 7032
refl 6578
law 7155
subst 7153 5934 820 7154 7156
subst 7150 7151 7112 7152 7157
subst 7104 6578 7112 7158 7106
subst 6978 7144 7113 7149 7159
subst 6978 7113 7110 7143 7160
subst 7111 6975 7110 7161 7106
+ 7109 820
+ 6991 574
+ 7164 7114
= 7165 1
+ 6982 7112
+ 6991 7122
+ 6991 1
+ 7114 7169
= 7168 7170
* 132 785
+ 7172 8
+ 7172 1
+ 5 7174
= 7173 7175
all 7176
spec 34 6982 2386
spec 7177 820 7178
spec 7171 257 7179
+ 6982 7151
+ 574 7114
+ 6991 7182
= 7183 7169
refl 7181
law 7185
subst 7184 7151 7112 7152 7186
+ 7164 1
+ 6991 1372
= 7188 7189
+ 7172 5
+ 7191 1
= 7192 7173
all 7193
spec 23 6982 2386
spec 7194 257 7195
spec 7190 820 7196
subst 7166 7181 7167 7187 7197
subst 7166 7167 7110 7180 7198
+ 7109 5934
+ 7164 6966
= 7201 7188
refl 7200
law 7203
subst 7202 5934 820 7154 7204
+ 1 6966
= 6973 7206
= 6972 1
= 6972 1372
refl 6970
law 7210
subst 7209 6969 6982 7033 7211
subst 7208 7118 7109 7127 7212
refl 6971
law 7214
subst 7207 6970 7109 7213 7215
subst 6974 7200 7163 7205 7216
subst 6974 7163 7110 7199 7217
subst 6974 7110 6975 7162 7218
subst 6974 6975 6957 7108 7219
= 6967 7206
refl 6963
law 7222
subst 7221 6962 6970 2386 7223
subst 6968 6971 6957 7220 7224
* 117 581
+ 7226 574
+ 820 7227
= 1 6967
+ 7227 820
* 132 752
+ 7231 581
+ 7232 7114
= 7233 1
+ 820 574
+ 7226 7235
+ 7231 7122
+ 7231 1
+ 7114 7238
= 7237 7239
* 257 785
+ 7241 8
+ 7241 1
+ 5 7243
= 7242 7244
all 7245
spec 34 7226 2386
spec 7246 820 7247
spec 7240 574 7248
+ 574 820
+ 7226 7250
+ 581 7114
+ 7231 7252
= 7253 7238
+ 1 581
= 3414 7255
spec 15 574 2386
spec 7256 820 7257
refl 7251
law 7259
subst 7254 7250 7235 7258 7260
+ 7232 1
+ 7231 3414
= 7262 7263
+ 7241 5
+ 7265 1
= 7266 7242
all 7267
spec 23 7226 2386
spec 7268 574 7269
spec 7264 820 7270
subst 7234 7251 7236 7261 7271
subst 7234 7236 7228 7249 7272
+ 7227 5934
+ 7232 6966
= 7275 7262
refl 7274
law 7277
subst 7276 5934 820 7154 7278
= 6965 1
+ 574 7226
spec 7256 7226 7257
= 6965 3414
spec 7031 117 7032
refl 6962
law 7285
subst 7283 6961 7226 7284 7286
subst 7280 7281 7227 7282 7287
subst 7221 6962 7227 7288 7223
subst 6968 7274 7230 7279 7289
subst 6968 7230 7228 7273 7290
subst 7229 6963 7228 7291 7223
+ 820 7226
+ 574 7293
+ 7114 7231
+ 581 7295
= 7296 1
+ 820 7281
+ 581 7231
+ 7114 7299
= 7300 7122
refl 7298
law 7302
subst 7301 7281 7227 7282 7303
+ 581 7122
+ 7114 3414
= 7305 7306
+ 752 8
+ 5 3423
= 7308 7309
all 7310
spec 34 574 2386
spec 7311 820 7312
spec 7307 7226 7313
subst 7297 7298 7228 7304 7314
= 6948 3414
= 6947 1
* 581 1628
* 752 1567
= 7319 1
+ 5934 6961
+ 6966 6964
= 7322 1
+ 820 6961
+ 7114 6964
= 7325 7122
refl 7324
law 7327
subst 7326 6961 7226 7284 7328
+ 1 6964
= 7322 7330
refl 7321
law 7332
subst 7331 5934 820 7154 7333
subst 7323 7324 7293 7329 7334
* 752 25
+ 6966 5991
= 7336 7337
spec 7050 5 7051
spec 7338 117 7339
subst 7320 7321 7293 7335 7340
= 6947 5991
+ 1 132
= 133 7343
spec 15 117 2386
spec 7344 5 7345
refl 6954
law 7347
subst 7342 140 1628 7346 7348
subst 7317 7318 7293 7341 7349
refl 6955
law 7351
subst 7316 6954 7293 7350 7352
subst 6960 7294 7228 7315 7353
subst 6960 7228 6963 7292 7354
subst 6960 6963 6957 7225 7355
mp 6958 6959 7356
intro 7357
mp 6952 6953 7358
intro 7359
mp 6946 2386 7360
intro 7361
gen 7362
mp 6926 2386 7363
intro 7364
dne 7365
mp 6937 2386 7366
intro 7367
gen 7368
mp 6929 2386 7369
intro 7370
dne 7371
mp 6808 2386 7372
intro 7373
gen 7374
mp 1583 2386 7375
intro 7376
dne 7377
mp 6801 2386 7378
intro 7379
gen 7380
mp 1586 2386 7381
intro 7382
dne 7383
intro 7384
intro 7385
gen 7386
gen 7387
gen 7388
gen 7389
mp 1665 6923 7390
intro 7391
+ 5 132
= 727 7393
imp 7394 89
all 7395
imp 7396 89
imp 7397 126
imp 1659 7398
+ 5 257
= 174 7400
imp 7401 89
all 7402
imp 7403 89
imp 7404 113
imp 6419 7405
all 7406
spec 1636 17 2386
spec 7407 5 7408
spec 7399 1 7409
mp 1448 7410 2386
= 118 1628
imp 7412 89
all 7413
imp 7414 89
imp 697 3431
imp 5394 7416
spec 3444 17 3445
spec 7417 42 7418
mp 802 7419 2386
spec 7413 1 2386
mp 4569 7421 7056
intro 7422
mp 7415 7420 7423
mp 1632 7411 7424
mp 113 5262 7425
= 7 1570
imp 7427 89
all 7428
imp 7429 89
= 174 7393
imp 7431 89
all 7432
imp 7433 89
imp 7434 113
imp 1652 7435
spec 7407 1 7408
spec 7436 5 7437
+ 132 1069
= 5750 7439
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
imp 1659 7446
= 6610 6794
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 6419 7454
all 7455
spec 1460 17 2386
spec 7456 5 7457
spec 7447 1 7458
mp 1448 7459 2386
mp 1457 7438 7460
= 118 1570
imp 7462 89
all 7463
imp 7464 89
imp 697 191
imp 2443 7466
+ 5 17
= 727 17
imp 7469 89
all 7470
imp 7471 89
imp 113 3431
imp 7472 7473
all 7474
spec 130 198 2386
spec 7475 17 7476
spec 7467 7468 7477
mp 485 7478 2386
= 18 7468
spec 7463 5 2386
spec 3931 5 3932
mp 7480 7481 7482
intro 7483
mp 7465 7479 7484
mp 7430 7461 7485
mp 209 7426 7486
intro 7487
intro 7488
intro 7489
gen 7490
gen 7491
gen 7492
mp 1643 7392 7493
intro 7494
= 174 17
imp 7496 89
all 7497
imp 7498 89
spec 186 5 2386
+ 1628 1
= 7501 17
imp 7502 89
all 7503
imp 7504 89
= 727 1567
imp 7506 89
all 7507
imp 7508 89
+ 1567 1
= 7510 5
imp 7511 89
all 7512
imp 7513 89
imp 7514 3431
imp 7509 7515
spec 3444 42 3445
spec 7516 5 7517
mp 1632 7518 2386
imp 191 7514
imp 1652 7520
+ 17 257
+ 7522 1
= 7523 5
imp 7524 89
all 7525
imp 7526 89
imp 191 7527
imp 6419 7528
all 7529
spec 1626 17 2386
spec 7530 1 7531
spec 7521 5 7532
mp 1457 7533 7460
imp 350 485
spec 621 5 2386
spec 7535 1 7536
mp 205 7537 2386
mp 441 7534 7538
mp 7505 7519 7539
mp 7499 7500 7540
intro 7541
dne 7542
intro 7543
intro 7544
gen 7545
gen 7546
gen 7547
mp 1637 7495 7548
intro 7549
= 25 173
imp 7551 89
all 7552
imp 7553 89
= 118 361
imp 7555 89
all 7556
imp 7557 89
imp 3431 126
imp 7558 7559
= 133 17
imp 7561 89
all 7562
imp 7563 89
imp 113 697
imp 7564 7565
all 7566
spec 130 5 2386
spec 7567 6 7568
spec 7560 1 7569
spec 107 5 2386
mp 7554 7570 7571
mp 191 7572 2386
+ 117 132
+ 7574 1
= 7575 17
imp 7576 89
all 7577
imp 7578 89
= 164 17
imp 7580 89
all 7581
imp 7582 89
= 7575 140
imp 7584 89
all 7585
imp 7586 89
+ 132 257
+ 7588 1
= 7589 138
imp 7590 89
all 7591
imp 7592 89
= 139 5
imp 7594 89
all 7595
imp 7596 89
= 7589 5
imp 7598 89
all 7599
imp 7600 89
imp 7597 7601
imp 7593 7602
+ 257 574
+ 7604 1
= 7605 17
imp 7606 89
all 7607
imp 7608 89
= 7605 5
imp 7610 89
all 7611
imp 7612 89
imp 113 7613
imp 7609 7614
all 7615
spec 130 1570 2386
spec 7616 25 7617
spec 7603 5 7618
= 118 117
imp 7620 89
all 7621
imp 7622 89
= 133 132
imp 7624 89
all 7625
imp 7626 89
= 919 5
imp 7628 89
all 7629
imp 7630 89
+ 132 5
= 7589 7632
imp 7633 89
all 7634
imp 7635 89
imp 7631 7636
imp 7627 7637
= 919 257
imp 7639 89
all 7640
imp 7641 89
+ 257 17
+ 7643 1
= 7644 537
imp 7645 89
all 7646
imp 7647 89
imp 113 7648
imp 7642 7649
all 7650
= 1372 117
imp 7652 89
all 7653
imp 7654 89
+ 574 17
+ 7656 1
= 7657 140
imp 7658 89
all 7659
imp 7660 89
imp 113 7661
imp 7655 7662
all 7663
all 7664
spec 149 17 2386
spec 7665 17 7666
spec 7651 117 7667
spec 7638 1 7668
spec 97 17 2386
mp 7623 7669 7670
imp 197 7631
imp 1073 7672
spec 1565 117 2386
spec 7673 1 7674
+ 138 1069
= 1579 7676
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
imp 7683 1059
imp 1059 7683
imp 7685 89
imp 7684 7686
+ 7643 1074
= 1726 7688
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 7695 1073
imp 1073 7695
imp 7697 89
imp 7696 7698
imp 7699 89
+ 1601 5936
= 6618 7701
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
all 7706
imp 7707 89
imp 7708 1078
imp 1078 7708
imp 7710 89
imp 7709 7711
imp 7712 89
all 7713
spec 1616 117 2386
spec 7714 17 7715
spec 7700 1 7716
mp 7684 2386 2386
intro 7718
intro 7719
mp 7687 7717 7720
intro 7721
dne 7722
= 1 140
refl 25
law 7725
subst 7724 25 5 2386 7726
subst 6458 5 25 7727 2386
mp 7683 7723 7728
mp 1059 7675 7729
mp 197 7730 2386
mp 697 7671 7731
mp 7587 7619 7732
= 140 1
imp 7734 7597
spec 115 25 2386
spec 7735 5 7736
mp 110 7737 2386
mp 7583 7733 7738
intro 7739
imp 4231 89
imp 3441 7741
spec 194 17 2386
spec 7742 5 7743
mp 7472 7744 2386
= 3973 1
= 3973 118
subst 1918 1 0 2386 2712
refl 3971
law 7749
subst 7747 0 1 7748 7750
subst 7746 25 5 2386 7751
= 1 3973
subst 7753 3971 17 3977 7750
subst 4231 3971 5 7752 7754
mp 37 7745 7755
intro 7756
mp 197 7740 7757
mp 7579 2386 7758
intro 7759
gen 7760
mp 112 7573 7761
intro 7762
dne 7763
intro 7764
intro 7765
gen 7766
gen 7767
gen 7768
mp 1627 7550 7769
intro 7770
imp 6033 1059
spec 1438 17 2386
spec 7772 1 7773
+ 1601 997
+ 3973 958
= 7775 7776
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
+ 1570 1568
+ 3971 1069
= 7784 7785
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
= 1644 5851
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
imp 7792 7799
+ 1567 1725
+ 1570 1074
= 7801 7802
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
all 7807
imp 7808 89
= 6562 6794
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
all 7814
imp 7815 89
imp 7809 7816
all 7817
+ 1567 5934
+ 1570 5936
= 7819 7820
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
all 7825
imp 7826 89
= 6420 6626
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
imp 7827 7834
all 7835
all 7836
spec 1591 17 2386
spec 7837 1 7838
spec 7818 0 7839
spec 7800 5 7840
+ 132 117
+ 7842 1568
= 7843 1645
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
all 7848
imp 7849 89
= 1 3971
add0 5
law 7852
refl 5161
law 7854
subst 7851 5161 5 7853 7855
refl 8
law 7857
spec 7447 8 7458
mp 1609 7859 2386
subst 7446 8 8 7858 7860
subst 7850 5 5161 7856 7861
mp 7783 7841 7862
mp 5738 7774 7863
intro 7864
mp 1610 2386 7865
= 7775 1450
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
all 7871
imp 7872 89
+ 7842 1069
= 5750 7874
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
all 7879
imp 7880 89
imp 7850 7881
spec 7456 8 7457
spec 7882 5 7883
+ 132 0
+ 7885 1069
= 5750 7886
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 7799 7792
imp 7816 7809
all 7895
imp 7834 7827
all 7897
all 7898
spec 1596 17 2386
spec 7899 1 7900
spec 7896 0 7901
spec 7894 5 7902
spec 6034 1 6035
mp 1051 7904 2386
mp 5738 7903 7905
subst 7893 8 8 7858 7906
subst 7850 5161 5 7853 7907
mp 7873 7884 7908
intro 7909
mp 1611 7866 7910
intro 7911
gen 7912
gen 7913
gen 7914
mp 1617 7771 7915
intro 7916
= 1440 5731
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
* 117 0
+ 17 7925
= 7926 1429
imp 7927 89
all 7928
imp 7929 89
spec 7922 0 2386
+ 0 70
= 6904 7932
spec 7928 1 2386
= 7926 1
= 153 1
+ 0 153
= 1 7937
= 7937 1
+ 0 4709
spec 3 4709 2386
= 7937 2
= 316 2199
spec 66 17 2386
spec 7943 1 7944
refl 7932
law 7946
subst 7942 70 4709 7945 7947
subst 7939 7940 4709 7941 7948
subst 7938 7932 4709 7949 7947
subst 7936 4709 7932 7950 7945
= 1 153
refl 70
law 7953
subst 7952 70 5 2386 7954
subst 1502 70 7932 7951 7955
= 7926 25
mul0 17
law 7958
refl 6904
law 7960
subst 7957 6109 0 7959 7961
subst 7935 5161 5 7853 7962
subst 7935 5 7932 7956 7963
mp 7933 7934 7964
intro 7965
mp 7930 7931 7966
intro 7967
mp 7924 2386 7968
intro 7969
gen 7970
mp 1054 2386 7971
intro 7972
dne 7973
intro 7974
gen 7975
gen 7976
mp 1600 7917 7977
intro 7978
+ 117 257
+ 7980 1725
+ 7574 1074
= 7981 7982
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
+ 132 574
+ 7990 5934
+ 7588 5936
= 7991 7992
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
* 574 17
+ 7980 8000
= 8001 7982
imp 8002 89
all 8003
imp 8004 89
spec 7997 5 2386
spec 8003 1 2386
= 8001 1
+ 17 1579
+ 257 8000
+ 117 8010
= 8011 1
+ 17 1580
+ 117 6562
= 8014 1
+ 2833 1570
+ 7574 1725
= 1 8017
= 8017 1
+ 1570 2833
+ 7574 1231
= 8021 1
+ 2833 117
+ 17 8023
+ 1231 1
+ 117 8025
+ 1231 118
= 8026 8027
+ 132 8
+ 5 133
= 8029 8030
all 8031
spec 34 17 2386
spec 8032 2833 8033
spec 8028 117 8034
+ 117 2833
+ 17 8036
+ 132 1231
+ 117 8038
= 8039 118
spec 7344 2833 7345
refl 8037
law 8042
subst 8040 8036 8023 8041 8043
+ 117 133
= 7575 8045
+ 7632 1
= 8047 8029
all 8048
spec 23 17 2386
spec 8049 117 8050
spec 8046 2833 8051
subst 8022 8037 8024 8044 8052
subst 8022 8024 8016 8035 8053
= 8017 7575
= 1074 2870
spec 66 257 2386
spec 8056 1 8057
refl 1571
law 8059
subst 8055 1069 2833 8058 8060
subst 8019 8020 8016 8054 8061
subst 8018 1571 8016 8062 8060
= 8014 118
= 6562 1
= 6562 133
refl 1580
law 8067
subst 8066 1069 2833 8058 8068
subst 8065 8036 8023 8041 8069
refl 8013
law 8071
subst 8064 1580 8023 8070 8072
subst 8015 8024 8016 8035 8073
subst 8015 8016 1571 8063 8074
= 8011 118
refl 8009
law 8077
subst 8076 1579 1580 2386 8078
subst 8012 8013 1571 8075 8079
+ 258 1567
= 1 8011
+ 258 132
+ 17 8083
+ 3050 1
+ 117 8085
+ 3050 118
= 8086 8087
spec 8032 258 8033
spec 8088 132 8089
= 8010 1
+ 132 258
spec 7002 258 7003
= 8010 919
spec 8056 5 8057
refl 1579
law 8096
subst 8094 1568 258 8095 8097
subst 8091 8092 8083 8093 8098
subst 8076 1579 8083 8099 8078
subst 8012 8084 8081 8090 8100
subst 8082 8009 8081 8101 8078
+ 1567 258
+ 7980 3050
= 8104 1
+ 17 8092
+ 257 3050
+ 117 8107
= 8108 118
refl 8106
law 8110
subst 8109 8092 8083 8093 8111
+ 7980 1
+ 117 919
= 8113 8114
spec 8049 132 8050
spec 8115 258 8116
subst 8105 8106 8084 8112 8117
subst 8105 8084 8081 8090 8118
= 8001 8113
refl 1569
law 8121
subst 8120 1568 258 8095 8122
subst 8008 8103 8081 8119 8123
subst 8008 8081 8009 8102 8124
subst 8008 8009 1571 8080 8125
mp 1572 8007 8126
intro 8127
mp 8005 8006 8128
intro 8129
mp 7999 2386 8130
intro 8131
gen 8132
mp 1583 2386 8133
intro 8134
dne 8135
mp 7989 2386 8136
intro 8137
gen 8138
mp 1586 2386 8139
intro 8140
dne 8141
intro 8142
gen 8143
gen 8144
gen 8145
gen 8146
mp 1597 7979 8147
intro 8148
= 8010 1727
imp 8150 89
all 8151
imp 8152 89
spec 6575 5 2386
spec 8151 1 2386
= 8009 8013
+ 1 8010
+ 1 6562
= 8157 8158
= 8010 6562
imp 8159 8160
+ 1 6962
= 8162 13
= 6962 5
imp 8163 8164
all 8165
spec 46 1579 2386
spec 8166 1580 8167
spec 8161 17 8168
= 1 8014
subst 8170 8013 8016 8074 8072
subst 8019 8016 8013 8171 8062
subst 8008 1571 8013 8172 2386
= 1 8001
subst 8174 1569 8081 8124 8122
subst 8012 8081 1569 8175 8101
subst 8012 1569 8013 8173 8176
mp 8156 8169 8177
mp 1581 8155 8178
intro 8179
mp 8153 8154 8180
intro 8181
mp 6577 2386 8182
intro 8183
gen 8184
mp 1574 2386 8185
intro 8186
dne 8187
mp 1734 2386 8188
intro 8189
gen 8190
mp 1577 2386 8191
intro 8192
dne 8193
intro 8194
gen 8195
gen 8196
gen 8197
gen 8198
mp 1592 8149 8199
intro 8200
+ 153 1
= 8202 17
imp 8203 89
all 8204
imp 8205 89
= 118 153
imp 8207 89
all 8208
imp 8209 89
= 133 151
imp 8211 89
all 8212
imp 8213 89
= 152 5
imp 8215 89
all 8216
imp 8217 89
imp 8218 697
imp 8214 8219
= 919 17
imp 8221 89
all 8222
imp 8223 89
imp 113 7631
imp 8224 8225
all 8226
spec 130 17 2386
spec 8227 70 8228
spec 8220 5 8229
= 133 997
imp 8231 89
all 8232
imp 8233 89
imp 307 8234
spec 337 17 2386
spec 8235 1 8236
spec 6320 1 6321
spec 102 1 2386
mp 102 8238 8239
subst 196 0 1 2386 4345
mp 196 2386 8241
intro 8242
mp 5464 8240 8243
mp 307 8237 8244
mp 8210 8230 8245
imp 7936 8218
spec 115 70 2386
spec 8247 5 8248
mp 1052 8249 2386
mp 8206 8246 8250
intro 8251
= 153 316
subst 8253 1 0 2386 7954
subst 7936 6109 0 7959 8254
subst 1502 70 0 8255 7955
mp 936 2386 8256
intro 8257
mp 197 8252 8258
mp 122 2386 8259
intro 8260
gen 8261
mp 1054 2386 8262
intro 8263
dne 8264
intro 8265
intro 8266
gen 8267
gen 8268
mp 1566 8201 8269
intro 8270
= 980 132
imp 8272 89
imp 485 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
imp 307 8281
spec 1466 5 2386
spec 8282 1 8283
mp 307 8284 8244
imp 1527 89
all 8286
imp 8287 89
imp 970 89
all 8289
imp 8290 89
spec 8289 1 2386
imp 1474 970
imp 1693 5526
= 1713 574
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
imp 996 8299
imp 8300 89
imp 1699 8301
imp 8302 89
imp 8294 8303
imp 8304 89
imp 1002 8305
all 8306
= 980 574
imp 8308 89
imp 485 8309
imp 8310 89
= 1 574
imp 1468 8312
= 1516 581
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
imp 485 8318
imp 8319 89
imp 555 8320
imp 8321 89
imp 8313 8322
imp 8323 89
imp 8311 8324
all 8325
all 8326
spec 1556 117 2386
spec 8327 17 8328
spec 8307 5 8329
spec 8293 1 8330
mp 984 8331 2386
mp 1527 8292 8332
intro 8333
mp 8291 2386 8334
intro 8335
gen 8336
mp 986 2386 8337
intro 8338
dne 8339
mp 8288 2386 8340
intro 8341
gen 8342
mp 1463 8285 8343
intro 8344
dne 8345
mp 1560 2386 8346
intro 8347
= 5 5
imp 196 8349
+ 59 17
= 8351 17
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
imp 191 8356
imp 8357 89
imp 307 8358
imp 8359 89
imp 8350 8360
imp 8361 89
spec 1558 5 2386
intro 6826
mp 8350 2386 8364
spec 5465 1 5466
mp 307 8366 2386
mp 1793 8367 7748
intro 8368
dne 8369
intro 8370
mp 8359 8365 8371
intro 8372
mp 8362 8363 8373
intro 8374
mp 1560 2386 8375
intro 8376
mp 197 8348 8377
intro 8378
dne 8379
gen 8380
gen 8381
mp 1562 8271 8382
intro 8383
spec 5465 17 5466
= 294 173
imp 8386 89
all 8387
imp 8388 89
imp 191 307
imp 8389 8390
imp 113 307
imp 303 8392
all 8393
spec 130 51 2386
spec 8394 198 8395
spec 8391 17 8396
imp 102 298
spec 180 0 2386
spec 8398 1 8399
mp 102 8400 8239
mp 298 8397 8401
mp 485 2386 2386
intro 8403
intro 8404
mp 983 2386 8405
intro 8406
dne 8407
mp 485 8402 8408
mp 555 8385 8409
subst 1514 17 0 2386 3059
mp 5618 8410 8411
intro 8412
dne 8413
intro 8414
mp 1515 2386 8415
mp 485 2386 8408
spec 1518 5 2386
mp 981 2386 2386
intro 8419
intro 8420
mp 983 2386 8421
intro 8422
dne 8423
mp 981 8418 8424
intro 8425
mp 1520 8417 8426
intro 8427
intro 8428
mp 1524 8416 8429
intro 8430
intro 8431
gen 8432
gen 8433
gen 8434
gen 8435
mp 1557 8384 8436
intro 8437
= 8202 132
imp 8439 89
imp 957 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
imp 555 8445
imp 8446 89
imp 5791 8447
imp 8448 89
imp 8449 89
all 8450
= 980 257
imp 8452 89
imp 485 8453
imp 8454 89
imp 8455 89
all 8456
imp 8457 89
imp 303 8458
imp 8459 89
imp 979 8460
imp 8461 89
imp 8462 89
all 8463
imp 8464 89
spec 1490 17 2386
spec 8465 5 8466
= 1440 5763
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
spec 8472 1 2386
+ 117 6109
= 6905 8476
spec 1543 0 2386
= 1428 1
+ 153 17
= 8480 1
+ 132 7925
= 1 8482
= 8482 1
= 8482 133
refl 8476
law 8486
subst 8485 6109 0 7959 8487
subst 8484 3973 117 6855 8488
subst 8483 8476 117 8489 8487
= 152 257
imp 8491 89
imp 996 8492
imp 8493 89
imp 8494 89
all 8495
imp 8496 89
imp 422 8497
imp 8498 89
imp 6080 8499
imp 8500 89
imp 970 8439
imp 8501 8502
imp 1693 936
+ 6162 1
= 8505 574
imp 8506 89
imp 1371 8507
imp 8508 89
imp 8509 89
all 8510
imp 8511 89
imp 1699 8512
imp 8513 89
imp 8504 8514
imp 8515 89
imp 8305 999
imp 8516 8517
all 8518
= 1470 581
imp 8520 89
imp 957 8521
imp 8522 89
imp 8523 89
all 8524
imp 8525 89
imp 555 8526
imp 8527 89
imp 1469 8528
imp 8529 89
imp 8324 8308
imp 8530 8531
all 8532
all 8533
spec 1539 117 2386
spec 8534 17 8535
spec 8519 1 8536
spec 8503 5 8537
mp 8449 8538 2386
mp 1759 8539 2386
subst 8481 117 8476 8490 8540
+ 4709 5
= 1 8480
= 8480 42
refl 939
law 8545
subst 8544 70 4709 7945 8546
subst 8543 939 8542 8547 8546
+ 5 4709
spec 4569 4709 4570
= 1428 25
refl 6905
law 8552
subst 8551 70 4709 7945 8553
subst 8479 8549 8542 8550 8554
subst 8479 8542 939 8548 8555
subst 8479 939 8476 8541 8556
mp 8477 8478 8557
intro 8558
mp 1545 8475 8559
intro 8560
mp 8474 2386 8561
intro 8562
gen 8563
mp 8451 8467 8564
intro 8565
dne 8566
intro 8567
gen 8568
gen 8569
gen 8570
mp 1552 8438 8571
intro 8572
imp 951 1468
+ 1496 1
= 8575 257
imp 8576 89
imp 996 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 422 8582
imp 8583 89
imp 8574 8584
imp 8585 89
imp 970 1474
imp 8586 8587
imp 422 8588
imp 8305 1002
imp 8516 8590
imp 1699 8591
all 8592
imp 8324 8311
imp 8530 8594
imp 555 8595
all 8596
all 8597
spec 1533 117 2386
spec 8598 17 8599
spec 8593 5 8600
spec 8589 1 8601
mp 555 8602 6376
mp 1481 8603 2386
mp 1527 8604 2386
mp 983 8605 8421
intro 8606
dne 8607
mp 981 2386 8608
intro 8609
= 507 1
spec 3 1 2386
= 507 13
= 411 1
= 411 4709
refl 69
law 8616
subst 8615 17 0 2386 8617
subst 8614 1676 0 6857 8618
refl 980
law 8620
subst 8613 69 0 8619 8621
subst 8611 2 1 8612 8622
subst 8611 1 117 6387 8623
mp 981 2386 8624
intro 8625
mp 6135 8610 8626
intro 8627
dne 8628
intro 8629
intro 8630
gen 8631
gen 8632
gen 8633
gen 8634
mp 1540 8573 8635
intro 8636
mp 1478 2386 2386
intro 8638
intro 8639
mp 1480 2386 8640
intro 8641
dne 8642
mp 555 8643 2386
= 507 132
imp 8645 89
imp 2443 8646
imp 8647 89
* 257 132
+ 8649 1
= 8650 574
imp 8651 89
imp 1371 8652
imp 8653 89
= 5 17
imp 8655 89
imp 4231 8656
+ 1496 5
= 8658 257
imp 8659 89
imp 573 8660
imp 8661 89
+ 8649 17
= 8663 574
imp 8664 89
imp 6432 8665
imp 8666 89
imp 6172 6217
imp 8667 8668
= 624 581
imp 8670 89
all 8671
imp 8672 89
* 574 257
+ 8674 117
= 8675 581
imp 8676 89
imp 8673 8677
imp 8678 89
= 257 5
imp 8680 7741
imp 8681 89
imp 6192 8682
imp 8679 8683
all 8684
* 581 574
+ 8686 17
= 8687 752
imp 8688 89
imp 3422 8689
imp 8690 89
= 574 5
imp 8692 1503
imp 8693 89
imp 6214 8694
imp 8691 8695
all 8696
all 8697
spec 6245 117 6261
spec 8698 5 8699
spec 8685 1 8700
spec 8669 17 8701
mp 8662 8702 2386
mp 6146 8703 2386
mp 8655 2386 2386
intro 8705
intro 8706
mp 8657 8704 8707
intro 8708
dne 8709
subst 8654 5 17 8710 2386
intro 8711
mp 6146 8712 6277
mp 1501 2386 8713
intro 8714
gen 8715
mp 6140 2386 8716
intro 8717
dne 8718
intro 8719
mp 6141 8720 6291
intro 8721
mp 2443 8722 6299
intro 8723
mp 422 6312 2386
mp 6144 8724 8725
intro 8726
mp 1471 2386 2386
intro 8728
intro 8729
mp 1473 2386 8730
intro 8731
dne 8732
mp 1471 8727 8733
intro 8734
mp 957 2386 2386
intro 8736
intro 8737
mp 1473 2386 8738
intro 8739
dne 8740
mp 957 8735 8741
intro 8742
mp 1474 8743 2386
mp 8648 2386 8744
intro 8745
gen 8746
mp 1476 8644 8747
intro 8748
dne 8749
intro 8750
intro 8751
intro 8752
gen 8753
gen 8754
gen 8755
gen 8756
mp 1534 8637 8757
intro 8758
= 257 198
imp 8760 89
all 8761
spec 400 132 2386
= 294 361
imp 8764 89
all 8765
imp 8766 89
= 294 623
imp 8768 89
all 8769
imp 8770 89
imp 3441 307
imp 8771 8772
spec 8394 173 8395
spec 8773 132 8774
spec 8398 17 8399
mp 6369 8776 6371
mp 8767 8775 8777
intro 6275
intro 8779
mp 1500 2386 8780
intro 8781
dne 8782
mp 1495 8778 8783
mp 1699 8763 8784
imp 907 89
imp 906 8786
imp 8787 89
* 198 132
+ 8789 117
= 8790 574
imp 8791 89
imp 4455 8792
imp 8793 89
* 198 17
+ 8795 5
= 8796 574
imp 8797 89
imp 178 8798
imp 8799 89
= 118 257
imp 8801 89
all 8802
imp 8803 89
= 919 117
imp 8805 89
all 8806
imp 8807 89
= 1372 5
imp 8809 89
all 8810
imp 8811 89
= 8 574
imp 8813 89
all 8814
imp 8815 89
imp 8816 6193
imp 8812 8817
spec 219 132 2386
spec 8818 17 8819
= 727 173
imp 8821 89
all 8822
imp 8823 89
* 6 117
+ 8825 17
= 8826 581
+ 58 132
= 8828 581
imp 8829 426
imp 8827 8830
imp 8824 8831
= 624 361
imp 8833 89
all 8834
imp 8835 89
* 173 5
+ 8837 117
= 8838 752
* 173 1
+ 8840 257
= 8841 752
imp 8842 209
imp 8839 8843
imp 8836 8844
all 8845
= 1230 623
imp 8847 89
all 8848
imp 8849 89
* 361 5
+ 8851 132
= 8852 785
= 649 785
imp 8854 209
imp 8853 8855
imp 8850 8856
all 8857
all 8858
= 631 1195
= 634 1195
imp 8861 209
imp 8860 8862
imp 629 8863
all 8864
all 8865
all 8866
= 631 1337
= 634 1337
imp 8869 209
imp 8868 8870
imp 629 8871
all 8872
all 8873
all 8874
all 8875
spec 643 574 2386
spec 8876 1 8877
spec 8867 5 8878
spec 8859 117 8879
spec 8846 17 8880
spec 8832 132 8881
mp 178 8882 2386
mp 8797 8883 2386
mp 8791 8884 2386
mp 8808 8820 8885
= 1230 173
imp 8887 89
all 8888
imp 8889 89
* 6 257
+ 8891 132
= 8892 581
+ 58 17
= 8894 581
imp 8895 8816
imp 8893 8896
imp 8890 8897
= 3598 361
imp 8899 89
all 8900
imp 8901 89
+ 8837 257
= 8903 752
+ 8840 117
= 8905 752
imp 8906 209
imp 8904 8907
imp 8902 8908
all 8909
+ 2614 1
= 8911 623
imp 8912 89
all 8913
imp 8914 89
+ 8851 574
= 8916 785
imp 8917 8855
imp 8915 8918
all 8919
all 8920
spec 8867 117 8878
spec 8921 5 8922
spec 8910 132 8923
spec 8898 17 8924
mp 4455 8925 2386
mp 8791 8926 2386
mp 8797 8927 2386
mp 8804 8886 8928
mp 906 2386 8929
+ 8789 5
= 8790 8931
= 7343 42
imp 8933 906
= 7001 13
imp 8935 8680
all 8936
spec 46 117 2386
spec 8937 5 8938
spec 8934 8789 8939
= 8892 1
= 581 1
= 8826 8894
subst 5526 132 17 8929 5590
refl 8796
law 8945
subst 8943 17 132 8944 8946
= 1 8826
subst 8948 8796 574 2386 8946
subst 8942 8796 8931 8947 8949
subst 8941 574 8931 8950 2386
mp 8932 8940 8951
mp 907 8930 8952
intro 8953
intro 8954
mp 8797 2386 2386
intro 8956
intro 8957
mp 8799 2386 8958
intro 8959
dne 8960
mp 8797 8955 8961
intro 8962
mp 178 2386 2386
intro 8964
intro 8965
mp 8799 2386 8966
intro 8967
dne 8968
mp 178 8963 8969
intro 8970
+ 2199 17
= 8972 581
imp 8973 89
imp 3431 8974
imp 8975 89
subst 8976 257 198 2386 2386
mp 8800 8971 8977
intro 8978
mp 8791 2386 2386
intro 8980
intro 8981
mp 8793 2386 8982
intro 8983
dne 8984
mp 8791 8979 8985
intro 8986
mp 4455 2386 2386
intro 8988
intro 8989
mp 8793 2386 8990
intro 8991
dne 8992
mp 4455 8987 8993
intro 8994
+ 2833 132
= 8996 581
imp 8997 89
imp 4409 8998
imp 8999 89
subst 9000 257 198 2386 2386
mp 8794 8995 9001
mp 8788 2386 9002
intro 9003
gen 9004
mp 8762 8785 9005
intro 9006
dne 9007
intro 9008
intro 9009
gen 9010
gen 9011
gen 9012
gen 9013
gen 9014
gen 9015
mp 1513 8759 9016
intro 9017
imp 8451 89
imp 1009 89
all 9020
imp 9021 89
spec 9020 5 2386
imp 1474 8586
imp 1002 8516
all 9025
imp 8311 8530
all 9027
all 9028
spec 1485 117 2386
spec 9029 17 9030
spec 9026 5 9031
spec 9024 1 9032
mp 984 9033 2386
mp 1481 9023 9034
intro 9035
mp 9022 2386 9036
intro 9037
gen 9038
mp 986 2386 9039
intro 9040
dne 9041
mp 9019 2386 9042
intro 9043
gen 9044
mp 1463 8285 9045
intro 9046
dne 9047
mp 1489 2386 9048
intro 9049
imp 196 1967
+ 6105 1
= 9052 17
imp 9053 89
imp 441 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 307 9059
imp 9060 89
imp 9051 9061
imp 9062 89
spec 1487 0 2386
mp 9051 2386 6102
mp 9060 9065 8371
intro 9066
mp 9063 9064 9067
intro 9068
mp 1489 2386 9069
intro 9070
mp 197 9050 9071
intro 9072
dne 9073
gen 9074
gen 9075
mp 1491 9018 9076
intro 9077
mp 1469 2386 8415
spec 1475 1 2386
mp 984 9080 2386
intro 9081
intro 9082
mp 1478 9079 9083
intro 9084
intro 9085
gen 9086
gen 9087
gen 9088
gen 9089
mp 1486 9078 9090
intro 9091
spec 400 1 2386
mp 307 9093 2386
imp 8445 89
all 9095
imp 9096 89
imp 8458 89
all 9098
imp 9099 89
subst 937 5 198 2386 6826
= 7 173
imp 9102 89
all 9103
imp 9104 89
+ 8840 5
= 9106 132
imp 9107 89
all 9108
imp 9109 89
imp 9110 89
imp 9105 9111
imp 9112 89
imp 9113 89
all 9114
spec 378 1 2386
spec 377 17 9116
= 7 623
imp 9118 89
all 9119
imp 9120 89
+ 8851 1
= 9122 257
imp 9123 89
imp 9121 9124
imp 9125 89
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
all 9130
imp 9131 89
= 7 625
imp 9133 89
all 9134
imp 9135 89
+ 630 1
= 9137 574
imp 9138 89
imp 9136 9139
imp 9140 89
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
spec 9145 1 2386
imp 648 9108
imp 9149 89
spec 9127 5 2386
mp 648 2386 2386
mp 9107 9152 2386
intro 9153
mp 9150 9151 9154
intro 9155
mp 9129 9148 9156
intro 9157
mp 9147 2386 9158
intro 9159
gen 9160
mp 9109 2386 9161
intro 9162
dne 9163
intro 9164
mp 9110 2386 2386
intro 9166
intro 9167
mp 9112 2386 9168
intro 9169
dne 9170
mp 9110 9165 9171
intro 9172
mp 9105 2386 2386
intro 9174
intro 9175
mp 9112 2386 9176
intro 9177
dne 9178
mp 9105 9173 9179
intro 9180
mp 9113 9181 2386
mp 9132 2386 9182
intro 9183
gen 9184
mp 9115 9117 9185
intro 9186
dne 9187
subst 9100 198 5 9101 9188
mp 9097 2386 9189
intro 9190
gen 9191
mp 201 9094 9192
intro 9193
dne 9194
intro 9195
gen 9196
gen 9197
mp 1467 9092 9198
intro 9199
= 1644 7439
imp 9201 89
all 9202
imp 9203 89
imp 9204 89
all 9205
imp 9206 89
= 6562 6459
imp 9208 89
all 9209
imp 9210 89
imp 9211 89
all 9212
imp 9213 89
spec 9212 1 2386
= 1441 1440
spec 9202 5 2386
+ 132 6162
= 1 9218
refl 1440
law 9220
subst 9219 1440 1441 2386 9221
mp 9216 9217 9222
intro 9223
mp 9204 9215 9224
intro 9225
mp 9214 2386 9226
intro 9227
gen 9228
mp 1444 2386 9229
intro 9230
dne 9231
mp 9207 2386 9232
intro 9233
gen 9234
mp 1447 2386 9235
intro 9236
dne 9237
intro 9238
gen 9239
gen 9240
gen 9241
mp 1461 9200 9242
intro 9243
+ 117 151
= 958 9245
imp 9246 89
all 9247
imp 9248 89
= 958 151
imp 9250 89
all 9251
imp 9252 89
= 1069 7632
imp 9254 89
all 9255
imp 9256 89
imp 9257 1841
imp 1073 9258
= 1074 18
imp 9260 89
all 9261
imp 9262 89
= 1074 17
imp 9264 89
all 9265
imp 9266 89
imp 9263 9267
imp 1078 9268
all 9269
spec 1426 117 2386
spec 9270 17 9271
spec 9259 153 9272
= 153 153
spec 9251 5 2386
refl 153
law 9276
mp 9274 9275 9277
intro 9278
mp 9253 9273 9279
= 316 1428
spec 9247 1 2386
= 997 1
= 1 9245
refl 1428
law 9285
subst 9284 1428 1429 2386 9286
+ 0 997
= 1 9288
= 9288 1
+ 0 2199
spec 3 2199 2386
= 9288 2
= 958 2756
spec 66 117 2386
spec 9294 1 9295
refl 1429
law 9297
subst 9293 316 2199 9296 9298
subst 9290 9291 2199 9292 9299
subst 9289 1429 2199 9300 9298
subst 9283 2199 1429 9301 9296
subst 9283 1429 1428 9287 9302
mp 9281 9282 9303
intro 9304
mp 9249 9280 9305
mp 1810 2386 9306
intro 9307
gen 9308
mp 1432 2386 9309
intro 9310
dne 9311
mp 320 2386 9312
intro 9313
gen 9314
mp 1435 2386 9315
intro 9316
dne 9317
intro 9318
gen 9319
gen 9320
mp 1439 9244 9321
intro 9322
= 316 7468
imp 9324 89
all 9325
imp 9326 89
= 958 17
imp 9328 89
all 9329
imp 9330 89
= 958 18
imp 9332 89
all 9333
imp 9334 89
imp 9335 1059
imp 9331 9336
= 1069 17
imp 9338 89
all 9339
imp 9340 89
= 1069 18
imp 9342 89
all 9343
imp 9344 89
imp 9345 1073
imp 9341 9346
all 9347
spec 1421 17 2386
spec 9348 1 9349
spec 9337 5 9350
mp 1051 9351 2386
spec 4569 1 4570
subst 1059 8 13 9353 2386
mp 9327 9352 9354
intro 9355
intro 9356
gen 9357
gen 9358
gen 9359
mp 1427 9323 9360
intro 9361
= 958 1601
imp 9363 89
all 9364
= 1069 117
imp 9366 89
all 9367
imp 9368 89
+ 7842 1
= 9370 132
imp 9371 89
all 9372
imp 9373 89
spec 92 132 2386
subst 1078 0 17 8411 9375
intro 9376
= 118 0
imp 9378 89
all 9379
imp 9380 89
spec 1412 17 2386
+ 0 132
= 7575 9383
imp 9384 89
all 9385
imp 9386 89
+ 0 5
= 8047 9388
imp 9389 89
all 9390
imp 9391 89
= 133 0
imp 9393 89
all 9394
imp 9395 89
imp 9392 9396
+ 537 1
= 9398 18
imp 9399 89
all 9400
imp 9401 89
imp 9402 8224
all 9403
spec 171 17 2386
spec 9404 0 9405
spec 9397 117 9406
= 9370 9383
imp 9408 89
all 9409
imp 9410 89
= 7575 7842
imp 9412 89
all 9413
imp 9414 89
+ 257 132
= 7589 9416
imp 9417 89
all 9418
imp 9419 89
+ 9416 1
= 9421 5
imp 9422 89
all 9423
imp 9424 89
imp 9425 7601
imp 9420 9426
+ 0 117
spec 7616 1601 7617
spec 9427 9428 9429
= 1570 1601
= 7574 1
imp 9432 7601
spec 115 1570 2386
spec 9433 1601 9434
= 1 7842
spec 7344 17 7345
refl 1601
law 9438
subst 9436 1601 1570 9437 9439
mp 9431 9435 9440
mp 9415 9430 9441
= 133 9383
imp 9443 89
all 9444
imp 9445 89
= 9421 257
imp 9447 89
all 9448
imp 9449 89
imp 7631 9425
imp 9450 9451
+ 574 257
+ 9453 1
= 9454 17
imp 9455 89
all 9456
imp 9457 89
= 9454 5
imp 9459 89
all 9460
imp 9461 89
imp 113 9462
imp 9458 9463
all 9464
spec 130 1601 2386
spec 9465 117 9466
spec 9452 9428 9467
mp 9374 9468 2386
= 117 9428
imp 3049 7631
spec 115 117 2386
spec 9471 9428 9472
= 1 9383
spec 3 117 2386
refl 9428
law 9476
subst 9474 9428 117 9475 9477
mp 9470 9473 9478
mp 9446 9469 9479
mp 9411 9442 9480
mp 9387 9407 9481
mp 9381 9382 9482
mp 1468 9377 9483
intro 9484
= 6168 132
imp 9486 89
all 9487
imp 9488 89
= 9370 1568
imp 9490 89
all 9491
imp 9492 89
= 9421 8000
imp 9494 89
all 9495
imp 9496 89
+ 8000 1
= 9498 5
imp 9499 89
all 9500
imp 9501 89
imp 9502 9425
imp 9497 9503
spec 9465 958 9466
spec 9504 117 9505
= 1601 958
= 7842 1
imp 9508 9425
spec 115 1601 2386
spec 9509 958 9510
= 1 1568
refl 958
law 9513
subst 9512 958 1601 2386 9514
mp 9507 9511 9515
mp 9493 9506 9516
= 8505 132
imp 9518 89
all 9519
imp 9520 89
= 6168 6162
imp 9522 89
all 9523
imp 9524 89
= 9498 6182
imp 9526 89
all 9527
imp 9528 89
+ 6182 1
= 9530 5
imp 9531 89
all 9532
imp 9533 89
imp 9534 9502
imp 9529 9535
+ 6961 1
= 9537 17
imp 9538 89
all 9539
imp 9540 89
= 9537 5
imp 9542 89
all 9543
imp 9544 89
imp 113 9545
imp 9541 9546
all 9547
spec 130 958 2386
spec 9548 997 9549
spec 9536 117 9550
= 1372 574
imp 9552 89
all 9553
imp 9554 89
= 9498 1725
imp 9556 89
all 9557
imp 9558 89
imp 113 9559
imp 9555 9560
= 3414 581
imp 9562 89
all 9563
imp 9564 89
+ 6969 1
= 9566 5934
imp 9567 89
all 9568
imp 9569 89
imp 113 9570
imp 9565 9571
all 9572
= 3423 117
imp 9574 89
all 9575
imp 9576 89
+ 6966 1
= 9578 153
imp 9579 89
all 9580
imp 9581 89
imp 113 9582
imp 9577 9583
all 9584
all 9585
spec 162 132 2386
spec 9586 132 9587
spec 9573 1 9588
spec 9561 5 9589
spec 97 132 2386
mp 7642 9590 9591
imp 350 342
spec 211 5 2386
spec 9593 1 9594
mp 205 9595 2386
mp 209 9592 9596
mp 9525 9551 9597
= 997 117
= 6162 1
imp 9600 9534
spec 115 997 2386
spec 9601 117 9602
mp 9599 9603 2386
mp 9521 9598 9604
mp 9489 9517 9605
mp 9374 9485 9606
mp 9369 2386 9607
intro 9608
= 1074 132
imp 9610 89
all 9611
imp 9612 89
spec 9611 1 2386
= 7439 7842
+ 1 1725
= 9616 7343
= 1725 132
imp 9617 9618
+ 1 6969
= 9620 13
= 6969 5
imp 9621 9622
all 9623
spec 46 1069 2386
spec 9624 117 9625
spec 9619 132 9626
= 1726 1
+ 6162 1069
+ 6182 1725
= 9630 1
* 257 25
* 574 140
= 9633 1
= 9633 1074
refl 9632
law 9636
subst 9635 25 5 2386 9637
subst 9634 1568 7842 2386 9638
= 1 9633
* 574 118
+ 6182 1074
= 9641 9642
* 581 8
+ 5934 5936
= 9644 9645
all 9646
spec 74 257 2386
spec 9647 17 9648
spec 9643 1 9649
subst 9640 9632 9629 9650 9637
subst 9631 9632 7842 9639 9651
= 1726 9616
= 1 6182
refl 6162
law 9655
subst 9654 6162 132 2386 9656
refl 7439
law 9658
subst 9653 132 6162 9657 9659
subst 9628 9629 7842 9652 9660
mp 9615 9627 9661
mp 9366 9614 9662
intro 9663
mp 9613 2386 9664
intro 9665
gen 9666
mp 112 2386 9667
intro 9668
dne 9669
mp 9369 2386 9670
intro 9671
mp 205 9609 9672
intro 9673
dne 9674
mp 9369 2386 9675
intro 9676
gen 9677
mp 9365 2386 9678
intro 9679
dne 9680
mp 9331 2386 9681
intro 9682
gen 9683
mp 319 2386 9684
intro 9685
dne 9686
intro 9687
intro 9688
gen 9689
gen 9690
gen 9691
mp 1422 9362 9692
intro 9693
spec 219 1 2386
spec 218 0 9695
mp 1411 9696 2386
mp 102 9697 8239
intro 9698
gen 9699
mp 1413 9694 9700
intro 9701
= 8 51
imp 9703 89
all 9704
imp 9705 89
imp 9706 936
imp 1189 936
= 222 5
imp 9709 89
all 9710
imp 9711 89
= 6 117
* 5 117
= 3414 9714
imp 9715 89
all 9716
imp 9717 89
imp 9718 89
imp 5976 9719
imp 9720 89
imp 9721 89
imp 850 9722
imp 9723 89
imp 9724 89
imp 9713 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
imp 1194 9733
imp 9712 9734
imp 9735 89
imp 9708 9736
imp 9737 89
imp 9738 89
imp 9707 9739
imp 9740 89
imp 1331 936
= 118 1231
imp 9743 89
all 9744
imp 9745 89
imp 9746 89
imp 485 9747
imp 9748 89
imp 9749 89
imp 1225 9750
imp 9751 89
imp 9752 89
imp 9713 9753
imp 9754 89
imp 9755 89
all 9756
imp 9757 89
imp 9758 89
all 9759
imp 9760 89
imp 9712 9761
imp 1336 9762
imp 9763 89
imp 9707 9764
imp 9765 89
imp 9766 89
imp 9742 9767
imp 9768 89
subst 9769 5 117 5571 2386
subst 9741 17 132 5591 9770
intro 9771
intro 9772
intro 9773
gen 9774
gen 9775
gen 9776
gen 9777
gen 9778
mp 1407 9702 9779
intro 9780
imp 2168 2006
all 9782
all 9783
imp 9784 2187
imp 9785 89
imp 9786 89
imp 237 9787
imp 9788 89
imp 9789 89
all 9790
imp 9791 89
imp 9792 89
all 9793
imp 9794 89
* 5 17
= 3598 9796
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
imp 8816 9801
imp 9802 89
imp 9803 89
imp 9795 9804
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
imp 1699 9809
imp 9712 9810
imp 9811 89
imp 8504 9812
imp 9813 89
imp 9814 89
imp 9707 9815
imp 9816 89
imp 196 936
= 174 258
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
imp 209 9823
imp 9824 89
imp 9825 89
imp 2559 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
imp 307 9831
imp 1336 9832
imp 9833 89
imp 9818 9834
imp 9835 89
imp 9836 89
imp 9742 9837
imp 9838 89
subst 9839 5 117 5571 2386
subst 9817 17 132 5591 9840
intro 9841
intro 9842
intro 9843
gen 9844
gen 9845
gen 9846
gen 9847
gen 9848
mp 1260 9781 9849
intro 9850
subst 5008 5 17 5451 2386
intro 9852
intro 9853
gen 9854
gen 9855
gen 9856
mp 1124 9851 9857
intro 9858
imp 1078 1051
imp 1055 9860
all 9861
imp 9862 89
imp 9341 9863
imp 9864 89
imp 9865 89
imp 346 9866
imp 9867 89
imp 1055 1051
imp 1073 9869
all 9870
imp 9871 89
imp 346 9872
imp 9873 89
imp 9874 89
imp 9331 9875
imp 9876 89
subst 9877 5 117 5571 2386
subst 9868 17 132 5591 9878
intro 9879
intro 9880
intro 9881
gen 9882
gen 9883
gen 9884
gen 9885
gen 9886
mp 1095 9859 9887
intro 9888
imp 1030 478
imp 346 9890
all 9891
imp 9892 89
imp 5665 9893
imp 9894 89
imp 9895 89
imp 1055 9896
imp 9897 89
= 70 132
imp 9899 89
all 9900
imp 9901 89
imp 346 478
imp 430 9903
all 9904
imp 9905 89
imp 1055 9906
imp 9907 89
imp 9908 89
imp 9902 9909
imp 9910 89
subst 9911 5 117 5571 2386
subst 9898 17 132 5591 9912
intro 9913
intro 9914
intro 9915
gen 9916
gen 9917
gen 9918
gen 9919
gen 9920
mp 1047 9889 9921
intro 9922
= 8505 5
imp 9924 89
imp 1371 9925
imp 9926 89
imp 9927 89
all 9928
imp 9929 89
imp 1699 9930
imp 9931 89
imp 8504 9932
imp 9933 89
+ 9796 1
= 9935 132
imp 9936 89
imp 441 9937
imp 9938 89
imp 9939 89
all 9940
imp 9941 89
imp 307 9942
imp 9943 89
imp 9818 9944
imp 9945 89
subst 9946 5 117 5571 2386
subst 9934 17 132 5591 9947
intro 9948
intro 9949
intro 9950
gen 9951
gen 9952
gen 9953
gen 9954
gen 9955
mp 1017 9923 9956
intro 9957
imp 1693 109
= 1700 5
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
imp 573 9964
imp 9965 89
imp 1699 9966
imp 9967 89
imp 9959 9968
imp 9969 89
imp 196 1694
= 8351 132
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
imp 191 9976
imp 9977 89
imp 307 9978
imp 9979 89
imp 9971 9980
imp 9981 89
subst 9982 5 117 5571 2386
subst 9970 17 132 5591 9983
intro 9984
intro 9985
intro 9986
gen 9987
gen 9988
gen 9989
gen 9990
gen 9991
mp 978 9958 9992
intro 9993
= 7632 1
imp 7631 9995
imp 1229 936
imp 9997 89
imp 9996 9998
imp 9999 89
= 13 117
imp 426 10001
imp 697 936
imp 10003 89
imp 10002 10004
imp 10005 89
subst 10006 5 117 5571 2386
subst 10000 17 132 5591 10007
intro 10008
intro 10009
intro 10010
gen 10011
gen 10012
gen 10013
gen 10014
gen 10015
mp 935 9994 10016
intro 10017
subst 1818 5 17 5451 2386
intro 10019
intro 10020
gen 10021
gen 10022
gen 10023
mp 905 10018 10024
intro 10025
imp 2164 89
all 10027
imp 10028 89
imp 896 10029
all 10030
imp 2033 89
all 10032
imp 10033 89
ind 896
spec 10032 51 2386
mp 292 10036 2608
intro 10037
mp 10034 10035 10038
imp 2673 89
all 10040
imp 10041 89
spec 10040 4709 2386
* 117 574
s 10044
+ 10045 1
= 10046 2624
imp 10047 89
all 10048
imp 10049 89
+ 2629 10044
= 17 10051
imp 10052 89
all 10053
imp 10054 89
imp 10055 89
imp 10050 10056
imp 10057 89
imp 10058 89
imp 2621 10059
imp 10060 89
imp 10061 89
imp 237 10062
imp 10063 89
imp 10064 89
all 10065
imp 10066 89
imp 10067 89
all 10068
imp 10069 89
imp 2198 10070
imp 855 1286
all 10072
all 10073
s 7226
+ 10075 1
= 10076 864
imp 10077 89
all 10078
imp 10079 89
+ 869 7226
= 17 10081
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
imp 10080 10086
imp 10087 89
imp 10088 89
imp 10074 10089
imp 10090 89
imp 10091 89
imp 237 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 10097 89
all 10098
imp 10099 89
imp 1300 10100
all 10101
spec 892 17 2386
spec 10102 5 10103
spec 10071 1 10104
mp 850 10105 2386
mp 889 10043 10106
intro 10107
mp 10042 2386 10108
intro 10109
gen 10110
mp 895 2386 10111
intro 10112
dne 10113
intro 10114
gen 10115
mp 10031 10039 10116
gen 10117
mp 898 10026 10118
intro 10119
* 132 574
s 10121
+ 10122 1
= 10123 2624
imp 10124 89
all 10125
imp 10126 89
+ 2629 10121
= 17 10128
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
imp 10127 10133
imp 10134 89
imp 10135 89
imp 2621 10136
imp 10137 89
imp 10138 89
imp 237 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
* 257 581
s 10148
+ 10149 1
= 10150 2773
imp 10151 89
all 10152
imp 10153 89
+ 2778 10148
= 17 10155
imp 10156 89
all 10157
imp 10158 89
imp 10159 89
imp 10154 10160
imp 10161 89
imp 10162 89
imp 2770 10163
imp 10164 89
imp 10165 89
imp 237 10166
imp 10167 89
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
= 7 443
imp 10175 89
all 10176
imp 10177 89
* 1 443
+ 10179 5
= 574 10180
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
imp 10178 10185
imp 10186 89
imp 10187 256
imp 2767 10188
all 10189
all 10190
imp 10191 89
imp 10162 10192
imp 10193 89
imp 10194 89
all 10195
imp 10196 89
imp 10197 89
all 10198
imp 590 256
imp 2918 10200
all 10201
all 10202
imp 10203 89
imp 2937 10204
imp 10205 89
imp 10206 89
all 10207
imp 10208 89
imp 10209 89
all 10210
imp 10211 89
* 17 132
= 785 754
imp 10214 89
all 10215
imp 10216 89
imp 10217 89
imp 751 10218
imp 10219 89
imp 10220 256
imp 745 10221
all 10222
all 10223
imp 10224 89
imp 741 10225
imp 10226 89
imp 10227 89
all 10228
imp 10229 89
imp 10230 89
all 10231
imp 10232 89
all 10233
all 10234
spec 777 5 2386
spec 10235 1 10236
spec 775 361 10237
spec 10212 10213 10238
* 574 752
s 10240
+ 10241 1
= 10242 2924
imp 10243 89
all 10244
imp 10245 89
+ 2929 10240
= 17 10247
imp 10248 89
all 10249
imp 10250 89
imp 10251 89
imp 10246 10252
imp 10253 89
imp 10254 89
imp 2921 10255
imp 10256 89
imp 10257 89
imp 237 10258
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
imp 10263 89
all 10264
imp 10265 89
s 1195
= 174 10267
imp 10268 89
all 10269
imp 10270 89
imp 10271 1353
all 10272
all 10273
* 581 785
s 10275
+ 10276 1
s 2763
* 10278 5
s 10279
= 10277 10280
imp 10281 89
all 10282
imp 10283 89
* 1 10280
+ 10285 10275
= 17 10286
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
imp 10284 10291
imp 10292 89
imp 10293 89
imp 10274 10294
imp 10295 89
imp 10296 89
imp 237 10297
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
= 117 230
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
imp 228 10310
imp 10311 89
= 257 1203
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
imp 1202 10317
imp 10318 89
imp 3256 10319
imp 2918 10320
all 10321
all 10322
= 117 10247
imp 10324 89
all 10325
imp 10326 89
imp 10327 89
imp 10246 10328
imp 10329 89
imp 10330 89
imp 10323 10331
imp 10332 89
imp 10333 89
imp 10312 10334
imp 10335 89
imp 10336 89
all 10337
imp 10338 89
spec 10303 5 2386
spec 10337 1 2386
= 222 4235
imp 10342 89
all 10343
imp 10344 89
+ 4240 51
= 132 10346
imp 10347 89
all 10348
imp 10349 89
imp 10350 89
imp 10345 10351
imp 10352 89
= 294 851
imp 10354 89
all 10355
imp 10356 89
= 294 2614
imp 10358 89
all 10359
imp 10360 89
* 51 132
s 10362
= 7 10363
imp 10364 89
all 10365
imp 10366 89
* 1 10363
+ 10368 5
= 257 10369
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
imp 10367 10374
imp 10375 89
imp 10376 4230
imp 10361 10377
spec 10190 0 2386
spec 10378 51 10379
spec 298 257 2386
mp 10357 10380 10381
mp 10353 10382 2386
mp 237 2386 10383
= 5 581
imp 10385 89
* 261 257
s 10387
= 1273 10388
imp 10389 89
all 10390
imp 10391 89
* 1 10388
+ 10393 1271
= 574 10394
imp 10395 89
all 10396
imp 10397 89
imp 10398 89
imp 10392 10399
imp 10400 89
= 5554 2763
imp 10402 89
all 10403
imp 10404 89
+ 2113 1
= 10406 2914
imp 10407 89
all 10408
imp 10409 89
* 2113 574
s 10411
= 7 10412
imp 10413 89
all 10414
imp 10415 89
* 1 10412
+ 10417 5
= 581 10418
imp 10419 89
all 10420
imp 10421 89
imp 10422 89
imp 10416 10423
imp 10424 89
* 2113 132
s 10426
= 7 10427
imp 10428 89
all 10429
imp 10430 89
* 1 10427
+ 10432 5
= 257 10433
imp 10434 89
all 10435
imp 10436 89
imp 10437 89
imp 10431 10438
imp 10439 89
imp 10425 10440
imp 10410 10441
imp 761 10187
imp 10271 10443
all 10444
spec 10445 6 2386
spec 10442 7030 10446
= 10406 6
imp 10448 89
all 10449
imp 10450 89
imp 3431 10451
spec 180 6 2386
spec 10452 581 10453
mp 2725 10454 2386
mp 10405 10447 10455
* 361 574
s 10457
= 7 10458
imp 10459 89
all 10460
imp 10461 89
* 1 10458
+ 10463 5
= 581 10464
imp 10465 89
all 10466
imp 10467 89
imp 10468 89
imp 10462 10469
imp 10470 89
= 1198 10412
imp 10472 89
all 10473
imp 10474 89
+ 10417 1196
= 581 10476
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
imp 10475 10481
imp 10482 89
imp 10471 10483
imp 6225 10484
* 261 581
s 10486
= 1340 10487
imp 10488 89
all 10489
imp 10490 89
* 1 10487
+ 10492 1338
= 752 10493
imp 10494 89
all 10495
imp 10496 89
imp 10497 89
imp 10491 10498
imp 10499 89
imp 761 10500
imp 2953 10501
all 10502
spec 10503 5 2386
spec 10485 1 10504
mp 2725 10505 2386
all 10445
s 1337
= 174 10508
imp 10509 89
all 10510
imp 10511 89
imp 10512 795
all 10513
all 10514
= 727 2914
imp 10516 89
all 10517
imp 10518 89
imp 686 10471
imp 10519 10520
imp 10515 10521
s 3004
= 174 10523
imp 10524 89
all 10525
imp 10526 89
* 173 785
s 10528
= 7 10529
imp 10530 89
all 10531
imp 10532 89
* 1 10529
+ 10534 5
= 1195 10535
imp 10536 89
all 10537
imp 10538 89
imp 10539 89
imp 10533 10540
imp 10541 89
imp 10542 761
imp 10527 10543
all 10544
all 10545
imp 10187 761
imp 10271 10547
imp 10546 10548
all 10549
* 173 1195
s 10551
= 7 10552
imp 10553 89
all 10554
imp 10555 89
* 1 10552
+ 10557 5
= 1337 10558
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
imp 10556 10563
imp 10564 89
imp 10565 794
imp 573 10566
all 10567
all 10568
imp 590 794
imp 802 10570
imp 10569 10571
all 10572
all 10573
* 173 1337
s 10575
= 7 10576
imp 10577 89
all 10578
imp 10579 89
* 1 10576
+ 10581 5
= 3004 10582
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
imp 10580 10587
imp 10588 89
= 1195 583
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
imp 580 10594
imp 10595 89
imp 10589 10596
imp 573 10597
all 10598
all 10599
= 752 705
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
imp 703 10605
imp 10606 89
imp 10607 10542
imp 802 10608
imp 10600 10609
all 10610
all 10611
all 10612
* 173 3004
s 10614
= 7 10615
imp 10616 89
all 10617
imp 10618 89
v n13
* 1 10615
+ 10621 5
= 10620 10622
imp 10623 89
all 10624
imp 10625 89
imp 10626 89
imp 10619 10627
imp 10628 89
imp 10629 590
imp 573 10630
all 10631
all 10632
imp 809 10565
imp 802 10634
imp 10633 10635
all 10636
all 10637
all 10638
all 10639
v n14
= 10641 787
imp 10642 89
all 10643
imp 10644 89
imp 10645 89
imp 784 10646
imp 10647 89
imp 10648 590
imp 573 10649
all 10650
all 10651
= 3004 583
imp 10653 89
all 10654
imp 10655 89
imp 10656 89
imp 580 10657
imp 10658 89
imp 809 10659
imp 802 10660
imp 10652 10661
all 10662
all 10663
all 10664
all 10665
all 10666
spec 818 257 2386
spec 10667 132 10668
spec 10640 117 10669
spec 10613 17 10670
spec 10574 2614 10671
spec 10550 5 10672
spec 10522 1 10673
mp 10507 10674 2386
mp 2767 10675 2386
mp 256 10676 2386
mp 10187 10506 10677
mp 10401 10456 10678
intro 10679
= 25 752
imp 10681 89
all 10682
imp 10683 89
imp 1503 3431
imp 126 10685
spec 215 5 2386
spec 10686 581 10687
= 727 6
imp 10689 89
all 10690
imp 10691 89
imp 10692 126
spec 330 5 2386
spec 10693 581 10694
mp 2767 10695 2386
mp 10684 10688 10696
mp 10386 10697 2386
mp 2725 10680 10698
mp 1285 2386 10699
intro 10700
* 17 1195
s 10702
+ 10703 1
* 1820 132
s 10705
= 10704 10706
imp 10707 89
all 10708
imp 10709 89
* 1 10706
+ 10711 10702
= 257 10712
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
imp 10710 10717
imp 10718 89
subst 937 5 581 2386 6826
s 2914
* 10721 132
s 10722
= 1198 10723
imp 10724 89
all 10725
imp 10726 89
* 1 10723
+ 10728 1196
= 257 10729
imp 10730 89
all 10731
imp 10732 89
imp 10733 89
imp 10727 10734
imp 10735 89
* 2763 117
s 10737
= 7 10738
imp 10739 89
all 10740
imp 10741 89
* 1 10738
+ 10743 5
= 132 10744
imp 10745 89
all 10746
imp 10747 89
imp 10748 89
imp 10742 10749
imp 10750 89
= 8911 10738
imp 10752 89
all 10753
imp 10754 89
+ 10743 581
= 132 10756
imp 10757 89
all 10758
imp 10759 89
imp 10760 89
imp 10755 10761
imp 10762 89
+ 2763 1
* 2914 132
s 10765
= 10764 10766
imp 10767 89
all 10768
imp 10769 89
* 1 10766
+ 10771 752
= 257 10772
imp 10773 89
all 10774
imp 10775 89
imp 10776 89
imp 10770 10777
imp 10778 89
= 7 10766
imp 10780 89
all 10781
imp 10782 89
+ 10771 5
= 257 10784
imp 10785 89
all 10786
imp 10787 89
imp 10788 89
imp 10783 10789
imp 10790 89
imp 10791 8942
imp 10779 10792
* 10267 257
s 10794
= 174 10795
imp 10796 89
all 10797
imp 10798 89
* 1 10795
+ 10800 17
= 574 10801
imp 10802 89
all 10803
imp 10804 89
imp 10805 89
imp 10799 10806
imp 10807 89
= 7 10795
imp 10809 89
all 10810
imp 10811 89
+ 10800 5
= 574 10813
imp 10814 89
all 10815
imp 10816 89
imp 10817 89
imp 10812 10818
imp 10819 89
imp 10820 109
imp 10808 10821
all 10822
= 174 10458
imp 10824 89
all 10825
imp 10826 89
+ 10463 17
= 581 10828
imp 10829 89
all 10830
imp 10831 89
imp 10832 89
imp 10827 10833
imp 10834 89
imp 10471 109
imp 10835 10836
all 10837
all 10838
= 752 524
imp 10840 89
all 10841
imp 10842 89
imp 10843 89
imp 522 10844
imp 10845 89
= 752 679
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
imp 678 10851
imp 10852 89
imp 10853 109
imp 10846 10854
all 10855
all 10856
all 10857
spec 692 117 2386
spec 10858 17 10859
spec 10839 581 10860
spec 10823 574 10861
spec 10793 1 10862
* 2763 257
s 10864
= 8911 10865
imp 10866 89
all 10867
imp 10868 89
* 1 10865
+ 10870 581
= 574 10871
imp 10872 89
all 10873
imp 10874 89
imp 10875 89
imp 10869 10876
imp 10877 89
= 10764 2763
imp 10879 89
all 10880
imp 10881 89
+ 2914 1
= 10883 2914
imp 10884 89
all 10885
imp 10886 89
* 2914 574
s 10888
= 7 10889
imp 10890 89
all 10891
imp 10892 89
* 1 10889
+ 10894 5
= 581 10895
imp 10896 89
all 10897
imp 10898 89
imp 10899 89
imp 10893 10900
imp 10901 89
imp 10902 10791
imp 10887 10903
spec 10445 581 2386
spec 10904 574 10905
spec 97 2614 2386
mp 10882 10906 10907
mp 10878 10908 2386
mp 10763 10863 10909
= 174 487
imp 10911 89
all 10912
imp 10913 89
* 1 487
+ 10915 17
= 257 10916
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
imp 10914 10921
imp 10922 89
subst 10923 5 581 2386 2386
mp 10751 10910 10924
subst 10736 574 1 10925 2386
subst 10719 581 5 10720 10926
mp 1285 2386 10927
intro 10928
mp 10386 10701 10929
intro 10930
dne 10931
intro 10932
intro 10933
gen 10934
gen 10935
mp 2770 2386 10936
mp 10162 10937 2386
intro 10938
mp 10165 10384 10939
intro 10940
mp 10168 10341 10941
intro 10942
mp 10339 10340 10943
intro 10944
intro 10945
mp 10191 2386 2386
intro 10947
intro 10948
mp 10193 2386 10949
intro 10950
dne 10951
mp 10191 10946 10952
intro 10953
mp 10162 2386 2386
intro 10955
intro 10956
mp 10193 2386 10957
intro 10958
dne 10959
mp 10162 10954 10960
intro 10961
mp 10194 10962 2386
mp 10305 2386 10963
intro 10964
gen 10965
mp 10196 2386 10966
intro 10967
dne 10968
mp 10266 2386 10969
intro 10970
gen 10971
mp 10199 10239 10972
intro 10973
dne 10974
intro 10975
mp 741 2386 2386
intro 10977
intro 10978
mp 840 2386 10979
intro 10980
dne 10981
mp 741 10976 10982
intro 10983
mp 838 2386 2386
intro 10985
intro 10986
mp 840 2386 10987
intro 10988
dne 10989
mp 838 10984 10990
intro 10991
mp 841 2386 2386
intro 10993
intro 10994
mp 843 2386 10995
intro 10996
dne 10997
mp 841 10992 10998
intro 10999
mp 843 2386 3677
intro 11001
dne 11002
mp 237 11000 11003
intro 11004
mp 844 11005 2386
mp 10174 2386 11006
intro 11007
gen 11008
mp 846 2386 11009
intro 11010
dne 11011
mp 10147 2386 11012
intro 11013
gen 11014
mp 849 2386 11015
intro 11016
dne 11017
intro 11018
gen 11019
gen 11020
gen 11021
mp 893 10120 11022
intro 11023
* 361 581
s 11025
= 7 11026
imp 11027 89
all 11028
imp 11029 89
* 1 11026
+ 11031 5
= 752 11032
imp 11033 89
all 11034
imp 11035 89
imp 11036 89
imp 11030 11037
imp 11038 89
imp 11039 89
all 11040
imp 794 89
all 11042
imp 11043 89
= 1195 249
imp 11045 89
all 11046
imp 11047 89
imp 11048 89
imp 247 11049
imp 11050 89
imp 11051 89
all 11052
imp 11053 89
all 11054
spec 398 574 2386
spec 11055 257 11056
spec 11044 5 11057
= 174 11026
imp 11059 89
all 11060
imp 11061 89
+ 11031 17
= 752 11063
imp 11064 89
all 11065
imp 11066 89
imp 11067 89
imp 11062 11068
imp 11069 89
* 623 752
s 11071
= 7 11072
imp 11073 89
all 11074
imp 11075 89
* 1 11072
+ 11077 5
= 785 11078
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
imp 11076 11083
imp 11084 89
* 623 574
s 11086
= 174 11087
imp 11088 89
all 11089
imp 11090 89
* 1 11087
+ 11092 17
= 581 11093
imp 11094 89
all 11095
imp 11096 89
imp 11097 89
imp 11091 11098
imp 11099 89
= 7 11087
imp 11101 89
all 11102
imp 11103 89
+ 11092 5
= 581 11105
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
imp 11104 11110
imp 11111 89
imp 11112 109
imp 11100 11113
* 625 581
s 11115
= 174 11116
imp 11117 89
all 11118
imp 11119 89
* 1 11116
+ 11121 17
= 752 11122
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
imp 11120 11127
imp 11128 89
= 7 11116
imp 11130 89
all 11131
imp 11132 89
+ 11121 5
= 752 11134
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
imp 11133 11139
imp 11140 89
imp 11141 109
imp 11129 11142
all 11143
* 361 752
s 11145
= 174 11146
imp 11147 89
all 11148
imp 11149 89
* 1 11146
+ 11151 17
= 785 11152
imp 11153 89
all 11154
imp 11155 89
imp 11156 89
imp 11150 11157
imp 11158 89
= 7 11146
imp 11160 89
all 11161
imp 11162 89
+ 11151 5
= 785 11164
imp 11165 89
all 11166
imp 11167 89
imp 11168 89
imp 11163 11169
imp 11170 89
imp 11171 109
imp 11159 11172
all 11173
all 11174
= 1195 524
imp 11176 89
all 11177
imp 11178 89
imp 11179 89
imp 522 11180
imp 11181 89
= 1195 679
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
imp 678 11187
imp 11188 89
imp 11189 109
imp 11182 11190
all 11191
all 11192
all 11193
spec 692 257 2386
spec 11194 132 11195
spec 11175 17 11196
spec 11144 1 11197
spec 11114 5 11198
imp 11085 11112
imp 6152 11200
imp 745 10543
all 11202
spec 11203 17 2386
spec 11201 1 11204
mp 5394 11205 2386
mp 11039 11206 2386
mp 3376 11199 11207
mp 3564 11208 2386
subst 11085 1 5 11209 2386
mp 11070 2386 11210
intro 11211
gen 11212
mp 11041 11058 11213
intro 11214
dne 11215
intro 11216
intro 11217
intro 11218
gen 11219
gen 11220
gen 11221
gen 11222
gen 11223
gen 11224
gen 11225
mp 819 11024 11226
intro 11227
imp 426 346
imp 307 11229
all 11230
= 7644 5
imp 11232 89
all 11233
imp 11234 89
imp 11235 89
imp 11231 11236
imp 11237 89
imp 11238 89
imp 307 11239
imp 11240 89
imp 11241 89
all 11242
+ 574 117
+ 11244 1
= 11245 5
imp 11246 89
all 11247
imp 11248 89
imp 11249 89
imp 349 11250
imp 11251 89
imp 11252 89
imp 307 11253
imp 11254 89
imp 11255 89
all 11256
imp 11257 89
spec 359 118 2386
spec 11258 5 11259
imp 794 256
imp 2168 11261
all 11262
all 11263
imp 11264 89
imp 2222 11265
imp 11266 89
imp 11267 89
all 11268
imp 11269 89
imp 11270 89
all 11271
imp 11272 89
imp 761 712
imp 745 11274
all 11275
all 11276
imp 11277 89
all 11278
imp 1229 346
imp 307 11280
all 11281
imp 794 712
imp 2168 11283
all 11284
all 11285
imp 11286 89
all 11287
imp 11288 89
imp 8812 11289
imp 11282 11290
imp 307 11291
= 3414 5
imp 11293 89
all 11294
imp 11295 89
imp 10542 712
imp 573 11297
all 11298
all 11299
imp 11300 89
all 11301
imp 11302 89
imp 11296 11303
imp 349 11304
imp 307 11305
all 11306
= 1337 583
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
imp 580 11312
imp 11313 89
imp 11314 712
imp 573 11315
all 11316
all 11317
imp 11318 89
all 11319
imp 11320 89
imp 3427 11321
imp 349 11322
imp 307 11323
all 11324
all 11325
spec 725 132 2386
spec 11326 117 11327
spec 11307 17 11328
spec 11292 1 11329
mp 307 11330 2386
mp 11231 11331 2386
= 919 7643
imp 11333 89
all 11334
imp 11335 89
= 1372 11244
imp 11337 89
all 11338
imp 11339 89
imp 11249 8812
imp 11340 11341
= 3414 17
imp 11343 89
all 11344
imp 11345 89
imp 113 11296
imp 11346 11347
all 11348
spec 130 132 2386
spec 11349 7632 11350
spec 11342 1 11351
= 7632 7632
spec 11334 5 2386
refl 7632
law 11355
mp 11353 11354 11356
intro 11357
mp 11336 11352 11358
mp 11235 11359 2386
mp 7631 11332 11360
= 1230 2730
imp 11362 89
all 11363
imp 11364 89
+ 2735 257
= 17 11366
imp 11367 89
all 11368
imp 11369 89
imp 11370 89
imp 11365 11371
imp 11372 89
imp 10542 256
imp 2725 11374
all 11375
all 11376
imp 11377 89
imp 11373 11378
imp 11379 89
imp 11380 89
all 11381
imp 11382 89
imp 11383 89
all 11384
imp 11385 89
* 625 117
s 11387
= 624 11388
imp 11389 89
all 11390
imp 11391 89
* 1 11388
+ 11393 132
= 5 11394
imp 11395 89
all 11396
imp 11397 89
imp 11398 89
imp 11392 11399
imp 11400 89
= 132 10180
imp 11402 89
all 11403
imp 11404 89
imp 11405 89
imp 10178 11406
imp 11407 89
= 117 10180
imp 11409 89
all 11410
imp 11411 89
imp 11412 89
imp 10178 11413
imp 11414 89
imp 11408 11415
imp 2168 11416
all 11417
all 11418
imp 11419 89
imp 11401 11420
imp 11421 89
imp 11422 89
all 11423
imp 1229 478
imp 307 11425
all 11426
imp 8816 559
imp 307 11428
all 11429
* 851 132
s 11431
= 174 11432
imp 11433 89
all 11434
imp 11435 89
* 1 11432
+ 11437 17
= 5 11438
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
imp 11436 11443
imp 11444 89
= 257 583
imp 11446 89
all 11447
imp 11448 89
imp 11449 89
imp 580 11450
imp 11451 89
imp 11452 597
imp 2725 11453
all 11454
all 11455
imp 11456 89
imp 11445 11457
imp 11458 89
imp 11459 89
all 11460
imp 11461 89
imp 342 11462
imp 11430 11463
imp 555 11464
imp 342 430
imp 307 11466
all 11467
= 5 3557
imp 11469 89
all 11470
imp 11471 89
imp 11472 89
imp 3556 11473
imp 11474 89
= 574 754
imp 11476 89
all 11477
imp 11478 89
imp 11479 89
imp 751 11480
imp 11481 89
= 117 754
imp 11483 89
all 11484
imp 11485 89
imp 11486 89
imp 751 11487
imp 11488 89
imp 11482 11489
imp 573 11490
all 11491
all 11492
imp 11493 89
imp 11475 11494
imp 11495 89
imp 11496 89
all 11497
imp 11498 89
imp 426 11499
imp 11468 11500
imp 422 11501
all 11502
spec 613 1 2386
spec 612 5 11504
spec 11503 117 11505
spec 11465 17 11506
mp 303 11507 2386
mp 11427 11508 2386
= 11245 17
imp 11510 89
all 11511
imp 11512 89
= 118 11244
imp 11514 89
all 11515
imp 11516 89
+ 581 132
= 133 11518
imp 11519 89
all 11520
imp 11521 89
+ 11518 1
= 11523 5
imp 11524 89
all 11525
imp 11526 89
imp 11527 697
imp 11522 11528
spec 8227 7643 8228
spec 11529 5 11530
= 7522 7643
spec 11515 257 2386
spec 3931 257 3932
mp 11532 11533 11534
intro 11535
mp 11517 11531 11536
mp 11513 11537 2386
mp 122 11509 11538
= 3598 2807
imp 11540 89
all 11541
imp 11542 89
+ 2812 574
= 17 11544
imp 11545 89
all 11546
imp 11547 89
imp 11548 89
imp 11543 11549
imp 11550 89
imp 10565 256
imp 2802 11552
all 11553
all 11554
imp 11555 89
imp 11551 11556
imp 11557 89
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
spec 11562 1 2386
imp 794 11415
imp 2168 11566
all 11567
all 11568
imp 11569 89
imp 11401 11570
imp 11571 89
spec 11381 17 2386
mp 11401 2386 2386
= 257 10464
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
imp 10462 11579
imp 11580 89
= 132 10464
imp 11582 89
all 11583
imp 11584 89
imp 11585 89
imp 10462 11586
imp 11587 89
imp 11581 11588
imp 3422 11589
= 257 754
imp 11591 89
all 11592
imp 11593 89
imp 11594 89
imp 751 11595
imp 11596 89
imp 11482 11597
imp 2802 11598
all 11599
spec 11600 5 2386
spec 11590 1 11601
mp 2168 11602 2386
* 361 785
s 11604
= 7 11605
imp 11606 89
all 11607
imp 11608 89
* 1 11605
+ 11610 5
= 1195 11611
imp 11612 89
all 11613
imp 11614 89
imp 11615 89
imp 11609 11616
imp 11617 89
imp 11618 11581
imp 3422 11619
imp 10565 11482
imp 2802 11621
all 11622
spec 11623 5 2386
spec 11620 1 11624
mp 2168 11625 2386
mp 794 11626 2386
mp 11408 11603 11627
intro 11628
intro 11629
gen 11630
gen 11631
mp 11569 11574 11632
intro 11633
mp 11572 11573 11634
intro 11635
mp 11383 11565 11636
intro 11637
intro 11638
mp 11419 2386 2386
intro 11640
intro 11641
mp 11421 2386 11642
intro 11643
dne 11644
mp 11419 11639 11645
intro 11646
intro 11574
intro 11648
mp 11421 2386 11649
intro 11650
dne 11651
mp 11401 11647 11652
intro 11653
mp 11422 11654 2386
mp 11564 2386 11655
intro 11656
gen 11657
mp 11424 11539 11658
intro 11659
dne 11660
mp 11386 2386 11661
intro 11662
gen 11663
mp 11279 11361 11664
intro 11665
dne 11666
intro 11667
mp 11235 2386 2386
intro 11669
intro 11670
mp 11237 2386 11671
intro 11672
dne 11673
mp 11235 11668 11674
intro 11675
mp 11231 2386 2386
intro 11677
intro 11678
mp 11237 2386 11679
intro 11680
dne 11681
mp 11231 11676 11682
intro 11683
mp 11238 2386 2386
intro 11685
intro 11686
mp 11240 2386 11687
intro 11688
dne 11689
mp 11238 11684 11690
intro 11691
mp 307 2386 2386
intro 11693
intro 11694
mp 11240 2386 11695
intro 11696
dne 11697
mp 307 11692 11698
intro 11699
mp 11241 11700 2386
mp 11273 2386 11701
intro 11702
gen 11703
mp 11243 11260 11704
intro 11705
dne 11706
gen 11707
gen 11708
gen 11709
gen 11710
mp 778 11228 11711
intro 11712
imp 761 11415
imp 2443 11714
all 11715
all 11716
imp 11717 89
all 11718
imp 11719 89
imp 342 11720
all 11721
= 25 17
imp 11723 89
all 11724
imp 11725 89
spec 11721 5 2386
spec 97 5 2386
mp 11726 11727 11728
intro 11729
= 174 623
imp 11731 89
all 11732
imp 11733 89
imp 11734 11714
all 11735
all 11736
imp 11737 89
all 11738
imp 11739 89
imp 485 11740
imp 11721 11741
all 11742
= 2 17
imp 11744 89
all 11745
imp 11746 89
imp 241 713
all 11748
all 11749
imp 11750 89
all 11751
imp 11752 89
imp 11747 11753
ind 11721
= 0 249
imp 11756 89
all 11757
imp 11758 89
imp 11759 89
imp 247 11760
imp 11761 89
imp 10187 11762
imp 241 11763
all 11764
all 11765
spec 11751 0 2386
= 727 0
imp 11768 89
all 11769
imp 11770 89
imp 102 3431
imp 11771 11772
spec 3444 0 3445
spec 11773 5 11774
mp 241 11775 2386
spec 102 5 2386
mp 11747 11776 11777
mp 7499 7500 11778
intro 11779
dne 11780
intro 11781
intro 11782
gen 11783
gen 11784
mp 11766 11767 11785
intro 11786
intro 11787
mp 11754 11755 11788
mp 342 2386 2386
= 174 625
imp 11791 89
all 11792
imp 11793 89
imp 794 597
imp 11794 11795
all 11796
all 11797
imp 11798 89
all 11799
imp 11800 89
imp 10471 89
all 11802
imp 761 89
all 11804
imp 11805 89
= 785 249
imp 11807 89
all 11808
imp 11809 89
imp 11810 89
imp 247 11811
imp 11812 89
imp 11813 89
all 11814
imp 11815 89
all 11816
spec 398 257 2386
spec 11817 132 11818
spec 11806 5 11819
imp 10542 11489
imp 855 11821
all 11822
all 11823
imp 11824 89
all 11825
imp 11826 89
* 623 257
s 11828
= 174 11829
imp 11830 89
all 11831
imp 11832 89
* 1 11829
+ 11834 17
= 5 11835
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
imp 11833 11840
imp 11841 89
imp 11597 11489
imp 745 11843
all 11844
all 11845
imp 11846 89
imp 11842 11847
imp 11848 89
imp 11849 89
all 11850
imp 1229 1030
imp 307 11852
all 11853
* 625 574
s 11855
= 174 11856
imp 11857 89
all 11858
imp 11859 89
* 1 11856
+ 11861 17
= 5 11862
imp 11863 89
all 11864
imp 11865 89
imp 11866 89
imp 11860 11867
imp 11868 89
= 574 787
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
imp 784 11874
imp 11875 89
= 117 787
imp 11877 89
all 11878
imp 11879 89
imp 11880 89
imp 784 11881
imp 11882 89
imp 11876 11883
imp 2168 11884
all 11885
all 11886
imp 11887 89
imp 11869 11888
imp 11889 89
imp 11890 89
all 11891
imp 11892 89
imp 1229 11893
imp 11854 11894
imp 1699 11895
= 59 581
imp 11897 89
all 11898
imp 11899 89
imp 342 11900
imp 307 11901
all 11902
= 5 11063
imp 11904 89
all 11905
imp 11906 89
imp 11907 89
imp 11062 11908
imp 11909 89
= 581 10535
imp 11911 89
all 11912
imp 11913 89
imp 11914 89
imp 10533 11915
imp 11916 89
= 117 10535
imp 11918 89
all 11919
imp 11920 89
imp 11921 89
imp 10533 11922
imp 11923 89
imp 11917 11924
imp 573 11925
all 11926
all 11927
imp 11928 89
imp 11910 11929
imp 11930 89
imp 11931 89
all 11932
imp 11933 89
imp 8816 11934
imp 11903 11935
imp 5503 11936
all 11937
= 752 583
imp 11939 89
all 11940
imp 11941 89
imp 11942 89
imp 580 11943
imp 11944 89
imp 11945 597
imp 573 11946
all 11947
all 11948
imp 11949 89
imp 569 11950
imp 11951 89
imp 11952 89
all 11953
imp 11954 89
imp 342 11955
imp 562 11956
imp 555 11957
all 11958
all 11959
spec 613 5 2386
spec 11960 117 11961
spec 11938 17 11962
spec 11896 1 11963
mp 422 11964 2386
= 8 581
imp 11966 89
all 11967
imp 11968 89
imp 11969 1030
imp 307 11970
spec 11971 1 2386
mp 307 11972 2386
= 133 574
imp 11974 89
all 11975
imp 11976 89
= 25 257
imp 11978 89
all 11979
imp 11980 89
imp 7631 113
imp 11981 11982
spec 130 1 2386
spec 129 117 11984
spec 11983 257 11985
mp 426 11986 2386
mp 11977 11987 2386
mp 8816 11973 11988
intro 11989
intro 11990
gen 11991
mp 433 11965 11992
= 3414 132
imp 11994 89
all 11995
imp 11996 89
imp 3427 113
imp 10684 11998
spec 129 574 11984
spec 11999 117 12000
* 623 581
s 12002
= 7 12003
imp 12004 89
all 12005
imp 12006 89
* 1 12003
+ 12008 5
= 752 12009
imp 12010 89
all 12011
imp 12012 89
imp 12013 89
imp 12007 12014
imp 12015 89
= 8 752
imp 12017 89
all 12018
imp 12019 89
imp 12016 12020
= 8 785
imp 12022 89
all 12023
imp 12024 89
imp 794 12025
all 12026
= 8 1195
imp 12028 89
all 12029
imp 12030 89
imp 11051 12031
all 12032
all 12033
spec 618 574 2386
spec 12034 257 12035
spec 12027 17 12036
spec 12021 1 12037
mp 10471 12038 2386
mp 11969 12001 12039
mp 11997 12040 2386
mp 426 11993 12041
imp 10565 11883
imp 2618 12043
all 12044
all 12045
imp 12046 89
all 12047
imp 12048 89
spec 12047 1 2386
imp 5866 89
= 727 581
imp 12052 89
all 12053
imp 12054 89
= 574 11164
imp 12056 89
all 12057
imp 12058 89
imp 12059 89
imp 11163 12060
imp 12061 89
= 132 11164
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
imp 11163 12067
imp 12068 89
imp 12062 12069
imp 12055 12070
= 257 10535
imp 12072 89
all 12073
imp 12074 89
imp 12075 89
imp 10533 12076
imp 12077 89
imp 11917 12078
imp 2725 12079
all 12080
spec 12081 5 2386
spec 12071 1 12082
mp 745 12083 2386
* 361 1195
s 12085
= 7 12086
imp 12087 89
all 12088
imp 12089 89
* 1 12086
+ 12091 5
= 1337 12092
imp 12093 89
all 12094
imp 12095 89
imp 12096 89
imp 12090 12097
imp 12098 89
imp 12099 12062
imp 12055 12100
imp 10589 11917
imp 2725 12102
all 12103
spec 12104 5 2386
spec 12101 1 12105
mp 745 12106 2386
mp 10542 12107 2386
mp 11597 12084 12108
intro 12109
= 25 574
imp 12111 89
all 12112
imp 12113 89
spec 10686 257 10687
spec 10693 257 10694
mp 855 12116 2386
mp 12114 12115 12117
mp 12051 12118 2386
mp 745 12110 12119
mp 11489 2386 12120
intro 12121
* 6 752
s 12123
= 174 12124
imp 12125 89
all 12126
imp 12127 89
* 1 12124
+ 12129 17
= 132 12130
imp 12131 89
all 12132
imp 12133 89
imp 12134 89
imp 12128 12135
imp 12136 89
subst 937 5 257 2386 6826
* 851 785
s 12139
= 7 12140
imp 12141 89
all 12142
imp 12143 89
* 1 12140
+ 12145 5
= 1195 12146
imp 12147 89
all 12148
imp 12149 89
imp 12150 89
imp 12144 12151
imp 12152 89
* 2614 752
s 12154
= 7 12155
imp 12156 89
all 12157
imp 12158 89
* 1 12155
+ 12160 5
= 132 12161
imp 12162 89
all 12163
imp 12164 89
imp 12165 89
imp 12159 12166
imp 12167 89
= 624 12140
imp 12169 89
all 12170
imp 12171 89
+ 12145 132
= 1195 12173
imp 12174 89
all 12175
imp 12176 89
imp 12177 89
imp 12172 12178
imp 12179 89
* 2614 1195
s 12181
= 1230 12182
imp 12183 89
all 12184
imp 12185 89
* 1 12182
+ 12187 257
= 1337 12188
imp 12189 89
all 12190
imp 12191 89
imp 12192 89
imp 12186 12193
imp 12194 89
= 7 12182
imp 12196 89
all 12197
imp 12198 89
+ 12187 5
= 1337 12200
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
imp 12199 12205
imp 12206 89
imp 12207 3049
imp 12195 12208
* 2763 1337
s 12210
= 174 12211
imp 12212 89
all 12213
imp 12214 89
* 1 12211
+ 12216 17
= 3004 12217
imp 12218 89
all 12219
imp 12220 89
imp 12221 89
imp 12215 12222
imp 12223 89
= 7 12211
imp 12225 89
all 12226
imp 12227 89
+ 12216 5
= 3004 12229
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
imp 12228 12234
imp 12235 89
imp 12236 109
imp 12224 12237
all 12238
* 361 3004
s 12240
= 174 12241
imp 12242 89
all 12243
imp 12244 89
* 1 12241
+ 12246 17
= 10620 12247
imp 12248 89
all 12249
imp 12250 89
imp 12251 89
imp 12245 12252
imp 12253 89
= 7 12241
imp 12255 89
all 12256
imp 12257 89
+ 12246 5
= 10620 12259
imp 12260 89
all 12261
imp 12262 89
imp 12263 89
imp 12258 12264
imp 12265 89
imp 12266 109
imp 12254 12267
all 12268
all 12269
= 10641 524
imp 12271 89
all 12272
imp 12273 89
imp 12274 89
imp 522 12275
imp 12276 89
= 10641 679
imp 12278 89
all 12279
imp 12280 89
imp 12281 89
imp 678 12282
imp 12283 89
imp 12284 109
imp 12277 12285
all 12286
all 12287
all 12288
spec 692 785 2386
spec 12289 752 12290
spec 12270 257 12291
spec 12239 117 12292
spec 12209 1 12293
mp 12180 12294 2386
mp 12153 12295 2386
subst 12168 117 1 12296 2386
intro 12297
* 6 1195
s 12299
= 174 12300
imp 12301 89
all 12302
imp 12303 89
* 1 12300
+ 12305 17
= 1337 12306
imp 12307 89
all 12308
imp 12309 89
imp 12310 89
imp 12304 12311
imp 12312 89
refl 257
law 12314
subst 8312 257 5 12138 12315
subst 12313 5 257 12316 2386
mp 12153 12298 12317
subst 12137 257 5 12138 12318
mp 11489 2386 12319
intro 12320
mp 12051 12122 12321
intro 12322
dne 12323
intro 12324
intro 12325
gen 12326
gen 12327
mp 11824 12050 12328
intro 12329
intro 12330
mp 11846 2386 2386
intro 12332
intro 12333
mp 11848 2386 12334
intro 12335
dne 12336
mp 11846 12331 12337
intro 12338
mp 11842 2386 2386
intro 12340
intro 12341
mp 11848 2386 12342
intro 12343
dne 12344
mp 11842 12339 12345
intro 12346
mp 11849 12347 2386
mp 12049 2386 12348
intro 12349
gen 12350
mp 11851 12042 12351
intro 12352
dne 12353
mp 11827 2386 12354
intro 12355
gen 12356
mp 11803 11820 12357
intro 12358
dne 12359
mp 11801 2386 12360
intro 12361
gen 12362
mp 11719 11790 12363
intro 12364
dne 12365
intro 12366
imp 191 113
imp 7554 12368
spec 129 198 11984
spec 12369 17 12370
spec 107 1 2386
mp 107 12371 12372
mp 485 12373 2386
mp 342 12367 12374
intro 12375
intro 12376
gen 12377
mp 11743 11789 12378
mp 11722 11730 12379
intro 12380
intro 12381
intro 12382
gen 12383
gen 12384
gen 12385
gen 12386
mp 726 11713 12387
intro 12388
+ 532 5
= 12390 257
imp 12391 89
all 12392
imp 12393 89
imp 12394 89
imp 678 12395
imp 12396 89
+ 532 17
= 12398 257
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
imp 522 12403
imp 12404 89
= 727 11829
imp 12406 89
all 12407
imp 12408 89
* 11829 1
+ 12410 117
= 12411 574
imp 12412 89
all 12413
imp 12414 89
imp 12415 89
imp 12409 12416
imp 12417 89
= 7 11829
imp 12419 89
all 12420
imp 12421 89
+ 12410 5
= 12423 574
imp 12424 89
all 12425
imp 12426 89
imp 12427 89
imp 12422 12428
imp 12429 89
imp 12430 1502
imp 12418 12431
* 11856 1
+ 12433 17
= 12434 581
imp 12435 89
all 12436
imp 12437 89
imp 12438 89
imp 11860 12439
imp 12440 89
= 7 11856
imp 12442 89
all 12443
imp 12444 89
+ 12433 5
= 12446 581
imp 12447 89
all 12448
imp 12449 89
imp 12450 89
imp 12445 12451
imp 12452 89
imp 12453 109
imp 12441 12454
all 12455
= 649 752
imp 12457 89
all 12458
imp 12459 89
imp 12460 89
imp 648 12461
imp 12462 89
= 367 752
imp 12464 89
all 12465
imp 12466 89
imp 12467 89
imp 365 12468
imp 12469 89
imp 12470 109
imp 12463 12471
all 12472
all 12473
spec 668 132 2386
spec 12474 242 12475
spec 12456 5 12476
spec 12432 1 12477
+ 11834 5
= 574 12479
imp 12480 89
all 12481
imp 12482 89
imp 12483 89
imp 12422 12484
imp 12485 89
imp 12486 12430
* 576 1
+ 12488 5
= 12489 581
imp 12490 89
all 12491
imp 12492 89
imp 12493 89
imp 580 12494
imp 12495 89
imp 590 12496
all 12497
= 752 249
imp 12499 89
all 12500
imp 12501 89
imp 12502 89
imp 247 12503
imp 12504 89
= 381 752
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
imp 247 12510
imp 12511 89
imp 12505 12512
all 12513
all 12514
spec 673 132 2386
spec 12515 117 12516
spec 12498 17 12517
spec 12487 5 12518
mp 531 12519 2386
mp 12405 12478 12520
spec 12487 1 12518
mp 686 12522 2386
mp 12397 12521 12523
intro 12524
intro 12525
gen 12526
gen 12527
gen 12528
gen 12529
gen 12530
mp 693 12389 12531
intro 12532
mp 247 2386 2386
intro 12534
intro 12535
mp 255 2386 12536
intro 12537
dne 12538
mp 247 2386 12539
mp 253 2386 2386
intro 12541
intro 12542
mp 255 2386 12543
intro 12544
dne 12545
spec 12400 1 2386
* 490 5
+ 12548 17
= 12549 1
subst 5526 132 249 2386 5590
= 12549 42
= 532 523
spec 66 243 2386
spec 12553 1 12554
refl 381
law 12556
subst 12552 380 248 12555 12557
subst 12550 249 132 12551 12558
mp 382 12547 12559
intro 12560
mp 12402 2386 12561
intro 12562
gen 12563
mp 252 12546 12564
intro 12565
dne 12566
mp 385 12540 12567
intro 12568
intro 12569
gen 12570
gen 12571
gen 12572
gen 12573
mp 674 12533 12574
intro 12575
imp 635 89
all 12577
+ 630 17
= 631 12579
= 7343 3930
= 132 117
imp 12581 12582
spec 8937 17 8938
spec 12583 630 12584
+ 3233 132
= 12586 1
= 574 1
* 625 1
+ 12589 117
+ 3233 117
= 12590 12591
= 727 625
imp 12593 89
all 12594
imp 12595 89
= 624 851
imp 12597 89
all 12598
imp 12599 89
+ 2172 117
= 12601 574
+ 12589 132
= 12603 574
imp 12604 209
imp 12602 12605
imp 12600 12606
= 1230 2614
imp 12608 89
all 12609
imp 12610 89
+ 2729 132
= 12612 581
* 851 1
+ 12614 257
= 12615 581
imp 12616 209
imp 12613 12617
imp 12611 12618
all 12619
= 3598 2763
imp 12621 89
all 12622
imp 12623 89
+ 2806 257
= 12625 752
* 2614 1
+ 12627 17
= 12628 752
imp 12629 209
imp 12626 12630
imp 12624 12631
all 12632
all 12633
= 624 2914
imp 12635 89
all 12636
imp 12637 89
+ 2957 117
= 12639 785
* 2763 1
+ 12641 17
= 12642 785
imp 12643 209
imp 12640 12644
imp 12638 12645
all 12646
all 12647
all 12648
all 8867
spec 643 257 2386
spec 12650 132 12651
spec 12649 17 12652
spec 12634 117 12653
spec 12620 1 12654
spec 12607 5 12655
mp 12596 12656 2386
mp 635 12657 2386
mp 632 12658 2386
mp 113 5262 12659
= 1230 851
imp 12661 89
all 12662
imp 12663 89
= 12586 574
= 12590 574
imp 12666 342
imp 12665 12667
imp 12664 12668
= 3598 2614
imp 12670 89
all 12671
imp 12672 89
+ 2729 257
= 12674 581
+ 12614 132
= 12676 581
imp 12677 209
imp 12675 12678
imp 12673 12679
all 12680
= 8911 2763
imp 12682 89
all 12683
imp 12684 89
+ 2806 574
= 12686 752
imp 12687 12630
imp 12685 12688
all 12689
all 12690
spec 12649 117 12652
spec 12691 17 12692
spec 12681 5 12693
spec 12669 1 12694
mp 629 12695 2386
mp 632 12696 2386
mp 635 12697 2386
mp 209 12660 12698
subst 937 5 1 12699 6826
subst 1918 1 5 12700 2712
refl 12579
law 12702
subst 12592 5 1 12701 12703
= 1 12601
refl 634
law 12706
subst 12705 634 257 2386 12707
subst 12588 634 12579 12704 12708
subst 12587 257 12579 12709 2386
mp 12580 12585 12710
mp 1946 2386 12711
intro 12712
gen 12713
mp 12578 2386 12714
intro 12715
dne 12716
mp 37 2386 12717
intro 12718
gen 12719
mp 652 2386 12720
intro 12721
dne 12722
intro 12723
mp 660 2386 2386
intro 12725
intro 12726
mp 662 2386 12727
intro 12728
dne 12729
mp 660 12724 12730
intro 12731
mp 365 2386 2386
intro 12733
intro 12734
mp 662 2386 12735
intro 12736
dne 12737
mp 365 12732 12738
intro 12739
mp 663 12740 2386
intro 12741
mp 653 2386 2386
intro 12743
intro 12744
mp 655 2386 12745
intro 12746
dne 12747
mp 653 12742 12748
intro 12749
intro 9152
intro 12751
mp 655 2386 12752
intro 12753
dne 12754
mp 648 12750 12755
intro 12756
mp 656 12757 2386
intro 12758
intro 12759
gen 12760
gen 12761
gen 12762
gen 12763
mp 669 12576 12764
intro 12765
s 12586
+ 12767 1
= 12768 12586
imp 12769 89
all 12770
imp 12771 89
spec 186 631 2386
+ 12601 1
= 12774 12586
imp 12775 89
all 12776
imp 12777 89
= 12768 12601
imp 12779 89
all 12780
imp 12781 89
+ 3603 257
s 12783
+ 12784 1
* 851 17
+ 12786 132
= 12785 12787
imp 12788 89
all 12789
imp 12790 89
+ 12787 1
= 12792 5
imp 12793 89
all 12794
imp 12795 89
= 12785 5
imp 12797 89
all 12798
imp 12799 89
imp 12796 12800
imp 12791 12801
* 2614 132
+ 12803 574
s 12804
+ 12805 1
= 12806 17
imp 12807 89
all 12808
imp 12809 89
= 12806 5
imp 12811 89
all 12812
imp 12813 89
imp 113 12814
imp 12810 12815
all 12816
s 631
spec 130 12818 2386
spec 12817 634 12819
spec 12802 631 12820
+ 3233 625
+ 12822 1
= 12823 12601
imp 12824 89
all 12825
imp 12826 89
= 12768 12822
imp 12828 89
all 12829
imp 12830 89
+ 3603 851
= 12785 12832
imp 12833 89
all 12834
imp 12835 89
+ 12832 1
= 12837 5
imp 12838 89
all 12839
imp 12840 89
imp 12841 12800
imp 12836 12842
+ 630 623
spec 12817 12844 12819
spec 12843 634 12845
+ 3233 623
+ 12847 1
= 12848 12822
imp 12849 89
all 12850
imp 12851 89
= 12768 12847
imp 12853 89
all 12854
imp 12855 89
+ 3603 625
= 12785 12857
imp 12858 89
all 12859
imp 12860 89
+ 12857 1
= 12862 5
imp 12863 89
all 12864
imp 12865 89
imp 12866 12800
imp 12861 12867
+ 630 361
spec 12817 12869 12819
spec 12868 12844 12870
= 12818 12869
= 12767 1
imp 12873 12800
spec 115 12818 2386
spec 12874 12869 12875
= 1 12847
addS 630 117
law 12878
refl 12869
law 12880
subst 12877 12869 12818 12879 12881
mp 12872 12876 12882
mp 12856 12871 12883
+ 3233 1
= 12885 3233
imp 12886 89
all 12887
imp 12888 89
+ 3603 1
= 12890 3603
imp 12891 89
all 12892
imp 12893 89
+ 3603 5
= 12862 12895
imp 12896 89
all 12897
imp 12898 89
imp 4409 12899
imp 12894 12900
+ 12803 1
= 12902 12803
imp 12903 89
all 12904
imp 12905 89
+ 12803 17
+ 12907 1
+ 12803 5
= 12908 12909
imp 12910 89
all 12911
imp 12912 89
imp 113 12913
imp 12906 12914
all 12915
+ 10864 1
= 12917 117
imp 12918 89
all 12919
imp 12920 89
+ 10864 17
+ 12922 1
= 12923 140
imp 12924 89
all 12925
imp 12926 89
imp 113 12927
imp 12921 12928
all 12929
all 12930
spec 149 630 2386
spec 12931 630 12932
spec 12916 361 12933
spec 12901 623 12934
spec 97 630 2386
mp 12889 12935 12936
mp 629 12937 2386
mp 12852 12884 12938
mp 12831 12846 12939
+ 2172 1
= 12941 12601
imp 12942 89
all 12943
imp 12944 89
= 12823 2172
imp 12946 89
all 12947
imp 12948 89
= 12837 12786
imp 12950 89
all 12951
imp 12952 89
+ 12786 1
= 12954 5
imp 12955 89
all 12956
imp 12957 89
imp 12958 12841
imp 12953 12959
+ 12803 2614
+ 12961 1
= 12962 17
imp 12963 89
all 12964
imp 12965 89
= 12962 5
imp 12967 89
all 12968
imp 12969 89
imp 113 12970
imp 12966 12971
all 12972
spec 130 12844 2386
spec 12973 633 12974
spec 12960 634 12975
* 625 173
+ 12977 1
= 12978 2172
imp 12979 89
all 12980
imp 12981 89
= 12823 12977
imp 12983 89
all 12984
imp 12985 89
* 851 361
= 12837 12987
imp 12988 89
all 12989
imp 12990 89
+ 12987 1
= 12992 5
imp 12993 89
all 12994
imp 12995 89
imp 12996 12841
imp 12991 12997
* 623 6
spec 12973 12999 12974
spec 12998 633 13000
= 12844 12999
= 12822 1
imp 13003 12841
spec 115 12844 2386
spec 13004 12999 13005
= 1 12977
mulS 623 5
law 13008
refl 12999
law 13010
subst 13007 12999 12844 13009 13011
mp 13002 13006 13012
mp 12986 13001 13013
= 12992 2729
imp 13015 89
all 13016
imp 13017 89
imp 3431 13018
imp 3602 13019
= 8911 2614
imp 13021 89
all 13022
imp 13023 89
* 2614 17
+ 13025 1
= 13026 2806
imp 13027 89
all 13028
imp 13029 89
imp 113 13030
imp 13024 13031
all 13032
= 10764 117
imp 13034 89
all 13035
imp 13036 89
* 2763 17
+ 13038 1
= 13039 153
imp 13040 89
all 13041
imp 13042 89
imp 113 13043
imp 13037 13044
all 13045
all 13046
spec 162 623 2386
spec 13047 623 13048
spec 13033 6 13049
spec 13020 1 13050
mp 3597 13051 3636
mp 191 13052 2386
mp 12982 13014 13053
mp 12949 12976 13054
= 634 634
spec 12943 17 2386
mp 13056 13057 12707
intro 13058
mp 12945 13055 13059
mp 12827 12940 13060
mp 12782 12821 13061
= 634 631
= 12601 1
imp 13064 12796
spec 115 634 2386
spec 13065 631 13066
= 1 12586
refl 631
law 13069
subst 13068 631 257 2386 13070
subst 13064 257 631 13071 2386
mp 13063 13067 13072
mp 12778 13062 13073
mp 12772 12773 13074
intro 13075
mp 191 13076 5440
intro 13077
dne 13078
intro 13079
intro 13080
intro 13081
gen 13082
gen 13083
gen 13084
gen 13085
gen 13086
gen 13087
mp 644 12766 13088
intro 13089
imp 1918 89
spec 215 1 2386
spec 214 5 13092
mp 209 13093 9596
spec 4804 1 4805
subst 1918 1 5 2386 2712
mp 109 13095 13096
mp 113 2386 13097
intro 13098
mp 13091 13094 13099
intro 13100
gen 13101
gen 13102
mp 622 13090 13103
intro 13104
+ 5 248
= 13106 132
spec 11979 248 2386
* 5 490
+ 17 13109
= 13110 1
spec 4569 248 4570
subst 13111 249 132 12551 13112
mp 13107 13108 13113
intro 13114
mp 11981 2386 13115
intro 13116
gen 13117
mp 252 12546 13118
intro 13119
dne 13120
intro 13121
gen 13122
gen 13123
gen 13124
gen 13125
mp 619 13105 13126
intro 13127
s 8891
* 13129 1
* 11829 17
s 13131
= 13130 13132
imp 13133 89
all 13134
imp 13135 89
imp 957 13136
all 13137
imp 13138 89
all 13139
imp 209 430
imp 307 13141
all 13142
* 6 574
s 13144
* 13145 1
* 10458 17
s 13147
= 13146 13148
imp 13149 89
all 13150
imp 13151 89
imp 485 13152
all 13153
imp 13154 89
all 13155
imp 13156 89
imp 13143 13157
imp 422 13158
spec 504 17 2386
spec 13159 5 13160
mp 555 13161 2386
mp 562 13162 2386
+ 11834 117
= 5 13164
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
imp 12409 13169
imp 13170 89
imp 761 11489
imp 745 13172
all 13173
all 13174
imp 13175 89
imp 13171 13176
imp 13177 89
imp 13178 89
all 13179
imp 13180 89
s 12548
* 489 257
+ 13183 17
* 13182 13184
+ 257 13185
= 13186 524
imp 13187 89
all 13188
imp 13189 89
imp 13190 89
imp 522 13191
imp 13192 89
* 11856 117
s 13194
* 11855 581
+ 13196 132
* 13195 13197
+ 581 13198
= 13199 583
imp 13200 89
all 13201
imp 13202 89
imp 13203 89
imp 580 13204
imp 13205 89
imp 590 13206
imp 573 13207
all 13208
all 13209
imp 13210 89
imp 13193 13211
imp 13212 89
s 380
* 242 132
+ 13215 5
* 13214 13216
+ 132 13217
spec 13179 13218 2386
= 25 489
imp 13220 89
all 13221
imp 13222 89
imp 126 10692
spec 180 5 2386
spec 13224 242 13225
= 133 489
imp 13227 89
all 13228
imp 13229 89
= 25 132
imp 13231 89
all 13232
imp 13233 89
imp 7631 126
imp 8804 13235
spec 7567 117 7568
spec 13236 242 13237
mp 13234 13238 2386
+ 10362 1
= 13240 489
imp 13241 89
all 13242
imp 13243 89
= 133 10362
imp 13245 89
all 13246
imp 13247 89
* 51 257
= 919 13249
imp 13250 89
all 13251
imp 13252 89
+ 13249 1
= 13254 5
imp 13255 89
all 13256
imp 13257 89
imp 13258 7631
imp 13253 13259
= 1372 17
imp 13261 89
all 13262
imp 13263 89
imp 113 8812
imp 13264 13265
all 13266
spec 130 117 2386
spec 13267 4234 13268
spec 13260 242 13269
= 117 4234
spec 9471 4234 9472
= 1 10362
spec 56 117 2386
refl 4234
law 13275
subst 13273 4234 117 13274 13276
mp 13271 13272 13277
mp 13248 13270 13278
= 13254 630
imp 13280 89
all 13281
imp 13282 89
imp 7631 13283
imp 8771 13284
= 294 625
imp 13286 89
all 13287
imp 13288 89
+ 3319 1
= 13290 2172
imp 13291 89
all 13292
imp 13293 89
imp 113 13294
imp 13289 13295
all 13296
= 13290 153
imp 13298 89
all 13299
imp 13300 89
imp 113 13301
imp 555 13302
all 13303
all 13304
spec 162 51 2386
spec 13305 173 13306
spec 13297 117 13307
spec 13285 117 13308
spec 298 17 2386
mp 8767 13309 13310
spec 97 117 2386
mp 7627 13311 13312
mp 13244 13279 13313
mp 13230 13239 13314
mp 13223 13226 13315
mp 522 2386 13316
* 1 13216
+ 13318 132
* 13319 243
+ 13320 5
= 13218 13321
spec 13188 13319 2386
s 532
* 13324 13184
+ 257 13325
* 1 13184
+ 13327 257
* 13328 490
+ 13329 17
= 13326 13330
s 12410
* 11828 574
+ 13333 5
* 13332 13334
+ 574 13335
* 1 13334
+ 13337 574
* 13338 11829
+ 13339 5
= 13336 13340
all 13341
s 12433
* 11855 17
+ 13344 5
* 13343 13345
+ 17 13346
* 1 13345
+ 13348 17
* 13349 11856
+ 13350 5
= 13347 13351
all 13352
all 13353
spec 517 242 2386
spec 13354 132 13355
spec 13342 5 13356
spec 13331 1 13357
mp 13322 13323 13358
intro 13359
mp 13190 13317 13360
intro 13361
mp 13193 2386 13362
= 12488 13198
imp 13364 89
all 13365
imp 13366 89
* 11026 1
= 13368 5
imp 13369 89
all 13370
imp 13371 89
+ 752 5
= 13373 11063
imp 13374 89
all 13375
imp 13376 89
imp 13377 89
imp 11062 13378
imp 13379 89
imp 13372 13380
imp 11070 13381
+ 13333 117
* 13132 13383
= 174 11072
imp 13385 89
all 13386
imp 13387 89
+ 11077 17
= 785 13389
imp 13390 89
all 13391
imp 13392 89
imp 13393 89
imp 13388 13394
imp 13395 89
* 11072 1
= 13397 5
imp 13398 89
all 13399
imp 13400 89
+ 785 5
= 13402 13389
imp 13403 89
all 13404
imp 13405 89
imp 13406 89
imp 13388 13407
imp 13408 89
imp 13401 13409
imp 13396 13410
all 13411
= 174 11605
imp 13413 89
all 13414
imp 13415 89
+ 11610 17
= 1195 13417
imp 13418 89
all 13419
imp 13420 89
imp 13421 89
imp 13416 13422
imp 13423 89
* 11605 1
= 13425 5
imp 13426 89
all 13427
imp 13428 89
+ 1195 5
= 13430 13417
imp 13431 89
all 13432
imp 13433 89
imp 13434 89
imp 13416 13435
imp 13436 89
imp 13429 13437
imp 13424 13438
all 13439
all 13440
= 1337 524
imp 13442 89
all 13443
imp 13444 89
imp 13445 89
imp 522 13446
imp 13447 89
+ 1337 5
= 13449 524
imp 13450 89
all 13451
imp 13452 89
imp 13453 89
imp 522 13454
imp 13455 89
imp 536 13456
imp 13448 13457
all 13458
all 13459
all 13460
spec 550 574 2386
spec 13461 257 13462
spec 13441 5 13463
spec 13412 1 13464
spec 13382 13384 13465
mp 590 13466 2386
= 12488 13195
imp 13468 89
all 13469
imp 13470 89
* 851 581
s 13472
* 13473 132
s 13474
= 13368 13475
imp 13476 89
all 13477
imp 13478 89
* 13475 5
= 13368 13480
imp 13481 89
all 13482
imp 13483 89
imp 13479 13484
= 13397 17
imp 13486 89
all 13487
imp 13488 89
= 13397 69
imp 13490 89
all 13491
imp 13492 89
imp 13489 13493
all 13494
spec 327 13129 2386
spec 13495 13132 13496
spec 13485 13383 13497
* 6 581
s 13499
* 13500 1
= 13501 13475
imp 13502 89
all 13503
imp 13504 89
imp 1371 13505
spec 13506 5 2386
mp 573 13507 2386
mp 13471 13498 13508
mp 13367 13467 13509
intro 13510
intro 13511
gen 13512
gen 13513
mp 13210 13363 13514
intro 13515
mp 13213 13219 13516
intro 13517
mp 13181 2386 13518
intro 13519
gen 13520
mp 13140 13163 13521
intro 13522
dne 13523
intro 13524
intro 13525
intro 13526
gen 13527
gen 13528
gen 13529
gen 13530
mp 614 13128 13531
intro 13532
mp 522 2386 2386
intro 13534
intro 13535
mp 530 2386 13536
intro 13537
dne 13538
mp 522 2386 13539
mp 528 2386 2386
intro 13541
intro 13542
mp 530 2386 13543
intro 13544
dne 13545
= 7656 13164
imp 13547 89
all 13548
imp 13549 89
= 12410 17
imp 13551 89
all 13552
+ 581 117
+ 11861 132
= 13554 13555
imp 13556 89
all 13557
imp 13558 89
* 8 11829
+ 13560 117
= 7656 13561
spec 13557 8 2386
* 18 11856
+ 13564 132
= 3930 13565
* 5 11829
+ 13567 117
= 1 581
refl 574
law 13570
subst 13569 574 13568 2386 13571
* 17 11856
+ 13573 132
+ 13574 1
= 13575 13565
* 11856 5
= 1 13577
refl 12410
law 13579
subst 13578 12410 17 2386 13580
subst 1514 17 12410 13581 3059
+ 13574 13577
= 13583 1
* 132 257
* 1 13585
* 5 13585
+ 258 117
+ 13587 13588
+ 5 13589
+ 2833 13590
+ 13586 13591
+ 1 13592
= 1 13565
= 13565 1
+ 13587 258
+ 5 13596
+ 2833 13597
+ 13586 13598
+ 1 13599
+ 13600 117
* 257 574
* 5 13602
* 17 13602
+ 13604 3050
+ 17 13605
+ 1231 13606
+ 13603 13607
+ 5 13608
+ 13609 132
= 13610 1
+ 13599 117
+ 1 13612
+ 13608 132
+ 5 13614
= 13615 8
= 13614 1
+ 13598 117
+ 13586 13618
+ 13607 132
+ 13603 13620
+ 13603 1
= 13621 13622
= 13620 1
+ 13597 117
+ 2833 13625
+ 13606 132
+ 1231 13627
= 13628 8025
= 13627 1
+ 13596 117
+ 5 13631
+ 13605 132
+ 17 13633
= 13634 25
+ 13605 1
+ 13604 8085
= 13636 13637
* 574 581
* 117 13639
+ 13640 5
+ 13641 1
+ 13640 8
= 13642 13643
all 13644
spec 23 13587 2386
spec 13645 258 13646
spec 13638 117 13647
refl 13632
law 13649
subst 13635 13631 13589 13648 13650
+ 13606 1
+ 17 13636
= 13652 13653
spec 4623 13596 4624
spec 13654 117 13655
subst 13630 13632 13590 13651 13656
refl 13626
law 13658
subst 13629 13625 13590 13657 13659
+ 13607 1
+ 1231 13652
= 13661 13662
+ 6982 5
+ 13664 1
+ 6982 8
= 13665 13666
all 13667
spec 23 2833 2386
spec 13668 13597 13669
spec 13663 117 13670
subst 13624 13626 13591 13660 13671
refl 13619
law 13673
subst 13623 13618 13591 13672 13674
+ 13608 1
+ 13603 13661
= 13676 13677
* 17 13639
+ 13679 5
+ 13680 1
+ 13679 8
= 13681 13682
all 13683
spec 23 13586 2386
spec 13684 13598 13685
spec 13678 117 13686
subst 13617 13619 13592 13675 13687
refl 13613
law 13689
subst 13616 13612 13592 13688 13690
+ 13609 1
+ 5 13676
= 13692 13693
spec 23 1 2386
spec 22 13599 13695
spec 13694 117 13696
subst 13611 13613 13593 13691 13697
= 13565 7343
= 13564 1
+ 13585 257
+ 51 13701
* 13 13702
+ 13602 574
+ 51 13704
* 7468 13705
= 13706 1
+ 13586 2833
+ 1 13708
+ 13709 13597
+ 13603 1231
+ 5 13711
+ 13712 13606
= 13713 1
+ 13708 13597
+ 1 13715
+ 13711 13606
+ 5 13717
= 13718 8
+ 13711 1
+ 13603 8025
= 13720 13721
spec 13684 2833 13685
spec 13722 13597 13723
refl 13716
law 13725
subst 13719 13715 13599 13724 13726
+ 13712 1
+ 5 13720
= 13728 13729
spec 22 13708 13695
spec 13730 13597 13731
subst 13714 13716 13600 13727 13732
* 1 13702
* 5 13702
+ 13734 13735
* 5 13705
* 17 13705
+ 13737 13738
= 13739 1
+ 13709 13735
+ 13712 13738
= 13742 13728
= 13738 1
* 5 13701
+ 4496 13745
* 17 13704
+ 4498 13747
= 13748 1
+ 5 13745
+ 17 13747
= 13751 25
+ 13602 1
* 17 13753
+ 13604 70
= 13754 13755
spec 4512 13585 4513
spec 13756 257 13757
refl 13750
law 13759
subst 13752 13745 13596 13758 13760
+ 1 13747
= 13748 13762
refl 13746
law 13764
subst 13763 4496 5 4502 13765
subst 13749 13750 13597 13761 13766
spec 4508 13701 4514
subst 13744 13746 13597 13767 13768
refl 13741
law 13770
subst 13743 13735 13597 13769 13771
+ 1 13738
= 13739 13773
= 13737 1
* 1 13701
+ 52 13776
* 5 13704
+ 4496 13778
= 13779 1
+ 1 13776
+ 5 13778
= 13782 8
* 5 13753
+ 13603 59
= 13784 13785
spec 73 13585 5121
spec 13786 257 13787
refl 13781
law 13789
subst 13783 13776 13708 13788 13790
+ 1 13778
= 13779 13792
refl 13777
law 13794
subst 13793 52 1 5114 13795
subst 13780 13781 13709 13791 13796
spec 5120 13701 5122
subst 13775 13777 13709 13797 13798
refl 13736
law 13800
subst 13774 13734 13709 13799 13801
subst 13740 13741 13710 13772 13802
* 7468 1
+ 59 70
= 13804 13805
spec 80 1 2386
spec 79 5 13807
spec 13806 13702 13808
subst 13707 13736 13710 13803 13809
subst 13707 13710 13600 13733 13810
* 13 11829
* 7468 11856
= 13813 13804
= 11856 1
+ 13701 51
+ 13704 51
= 13817 1
+ 51 257
+ 13585 13819
+ 13602 294
+ 51 13753
= 13821 13822
+ 13639 8
+ 13639 1
+ 5 13825
= 13824 13826
all 13827
spec 34 13585 2386
spec 13828 51 13829
spec 13823 257 13830
+ 257 51
+ 13585 13832
+ 574 51
+ 13602 13834
= 13835 13753
spec 7125 51 7126
refl 13833
law 13838
subst 13836 13832 13819 13837 13839
+ 13704 1
+ 13602 1372
= 13841 13842
+ 13639 5
+ 13844 1
= 13845 13824
all 13846
spec 23 13585 2386
spec 13847 257 13848
spec 13843 51 13849
subst 13818 13833 13820 13840 13850
subst 13818 13820 13702 13831 13851
s 13701
= 1 13817
+ 13701 0
s 13855
+ 13704 0
s 13857
= 13858 198
add0 13701
law 13860
refl 13856
law 13862
subst 13859 13855 13701 13861 13863
addS 13701 0
law 13865
subst 13818 13856 13853 13864 13866
refl 13816
law 13868
subst 13854 13816 13853 13867 13869
= 11856 198
= 11855 1
+ 51 132
* 13873 257
* 13819 574
= 13875 1
+ 257 13585
spec 7125 13585 7126
+ 13249 13585
* 51 574
+ 13880 13602
+ 1 13602
= 13881 13882
spec 56 257 2386
refl 13879
law 13885
subst 13883 13249 257 13884 13886
* 13819 1
+ 55 1069
= 13888 13889
spec 4560 132 4561
spec 13890 257 13891
subst 13876 13879 13877 13887 13892
subst 13876 13877 13701 13878 13893
= 11855 2870
= 625 1
+ 132 51
spec 7002 51 7003
= 1 13832
= 13832 1
s 7885
+ 257 0
s 13902
= 13903 198
add0 132
law 13905
refl 13901
law 13907
subst 13904 7885 132 13906 13908
addS 132 0
law 13910
subst 13900 13901 623 13909 13911
refl 13897
law 13913
subst 13899 13897 623 13912 13914
subst 13896 13897 13873 13898 13915
refl 11828
law 13917
subst 13895 623 13873 13916 13918
subst 13872 13874 13701 13894 13919
refl 11829
law 13921
subst 13871 11828 13701 13920 13922
subst 13815 13853 13816 13870 13923
subst 13815 13816 13702 13852 13924
refl 13812
law 13926
subst 13814 11829 13702 13925 13927
= 13564 11861
refl 13560
law 13930
subst 13929 8 13 9353 13931
subst 13700 13812 13703 13928 13932
subst 13700 13703 13600 13811 13933
refl 13561
law 13935
subst 13699 13560 13600 13934 13936
subst 13595 13601 13593 13698 13937
subst 13594 13561 13593 13938 13936
+ 13590 13709
+ 3050 132
+ 13604 13941
+ 17 13942
+ 13943 13712
= 13944 1
+ 2833 13589
+ 13586 13946
+ 1 13947
+ 5 13948
+ 1231 13942
+ 13603 13950
+ 5 13951
+ 17 13952
= 13953 1
+ 5 13947
+ 1 13955
+ 17 13951
+ 5 13957
= 13958 8
= 13957 1
+ 5 13946
+ 13586 13961
+ 17 13950
+ 13603 13963
= 13964 13622
+ 17 8025
+ 1231 25
= 13966 13967
spec 4595 2833 4596
spec 13968 13589 13969
refl 13962
law 13971
subst 13965 13961 13591 13970 13972
+ 17 13622
+ 13603 25
= 13974 13975
spec 4595 13586 4596
spec 13976 13946 13977
subst 13960 13962 13592 13973 13978
refl 13956
law 13980
subst 13959 13955 13592 13979 13981
spec 4595 1 4596
spec 32 13947 13983
subst 13954 13956 13593 13982 13984
+ 13589 13709
+ 5 13986
+ 13942 13712
+ 17 13988
= 13989 25
= 13988 1
+ 2833 13588
+ 13586 13992
+ 1 13993
+ 13587 13994
+ 1231 13941
+ 13603 13996
+ 5 13997
+ 13604 13998
= 13999 1
+ 13587 13993
+ 1 14001
+ 13604 13997
+ 5 14003
= 14004 8
= 14003 1
+ 13587 13992
+ 13586 14007
+ 13604 13996
+ 13603 14009
= 14010 13622
+ 13604 8025
+ 13604 1
+ 1231 14013
= 14012 14014
+ 13640 1
+ 5 14016
= 13643 14017
all 14018
spec 34 13587 2386
spec 14019 2833 14020
spec 14015 13588 14021
refl 14008
law 14023
subst 14011 14007 13946 14022 14024
+ 13604 13622
+ 13603 14013
= 14026 14027
spec 14019 13586 14020
spec 14028 13992 14029
subst 14006 14008 13947 14025 14030
refl 14002
law 14032
subst 14005 14001 13947 14031 14033
+ 13604 8
+ 5 14013
= 14035 14036
spec 14019 1 14020
spec 14037 13993 14038
subst 14000 14002 13948 14034 14039
+ 13588 13709
+ 13587 14041
+ 13941 13712
+ 13604 14043
= 14044 14013
= 14043 1
+ 13586 8023
+ 1 14047
+ 258 14048
+ 1231 132
+ 13603 14050
+ 5 14051
+ 3050 14052
= 14053 1
+ 258 14047
+ 1 14055
+ 3050 14051
+ 5 14057
= 14058 8
= 14057 1
+ 258 8023
+ 13586 14061
+ 3050 14050
+ 13603 14063
= 14064 13622
+ 3050 8025
+ 1231 8085
= 14066 14067
+ 7226 8
+ 7226 1
+ 5 14070
= 14069 14071
all 14072
spec 34 258 2386
spec 14073 2833 14074
spec 14068 117 14075
refl 14062
law 14077
subst 14065 14061 13992 14076 14078
+ 3050 13622
+ 13603 8085
= 14080 14081
spec 14073 13586 14074
spec 14082 8023 14083
subst 14060 14062 13993 14079 14084
refl 14056
law 14086
subst 14059 14055 13993 14085 14087
+ 3050 8
+ 5 8085
= 14089 14090
spec 14073 1 14074
spec 14091 14047 14092
subst 14054 14056 13994 14088 14093
+ 117 13709
+ 258 14095
+ 132 13712
+ 3050 14097
= 14098 8085
= 14097 1
+ 117 13708
+ 1 14101
+ 132 13711
+ 5 14103
= 14104 8
= 14103 1
+ 13586 8036
+ 13603 8038
= 14108 13622
refl 14107
law 14110
subst 14109 8036 8023 8041 14111
+ 132 13622
+ 13603 133
= 14113 14114
+ 257 8
+ 5 919
= 14116 14117
all 14118
spec 34 117 2386
spec 14119 13586 14120
spec 14115 2833 14121
subst 14106 14107 14047 14112 14122
refl 14102
law 14124
subst 14105 14101 14047 14123 14125
spec 14119 1 14120
spec 8031 13708 14127
subst 14100 14102 14048 14126 14128
refl 14096
law 14130
subst 14099 14095 14048 14129 14131
+ 13941 1
+ 3050 133
= 14133 14134
+ 7226 5
+ 14136 1
= 14137 14069
all 14138
spec 23 258 2386
spec 14139 117 14140
spec 14135 13709 14141
subst 14046 14096 14049 14132 14142
subst 14046 14049 13994 14094 14143
refl 14042
law 14145
subst 14045 14041 13994 14144 14146
+ 13942 1
+ 13604 14133
= 14148 14149
spec 13645 13588 13646
spec 14150 13709 14151
subst 13991 14042 13995 14147 14152
subst 13991 13995 13948 14040 14153
refl 13987
law 14155
subst 13990 13986 13948 14154 14156
+ 13943 1
+ 17 14148
= 14158 14159
spec 4623 13589 4624
spec 14160 13709 14161
subst 13945 13987 13949 14157 14162
subst 13945 13949 13593 13985 14163
+ 13590 12410
+ 13943 13577
= 14166 14158
= 13577 1
* 13702 1
* 13705 5
= 14170 1
* 13701 1
+ 55 14172
* 13704 5
+ 223 14174
= 14175 1
+ 1 14172
+ 5 14174
= 14178 8
= 14174 1
* 13585 1
+ 14181 1069
* 13602 5
+ 14183 1725
= 14184 1
+ 13586 1069
+ 13603 1725
= 14187 13622
refl 14186
law 14189
subst 14188 1069 2833 8058 14190
= 14184 9616
= 14183 1
* 132 2833
* 257 1231
= 14195 1
* 2756 257
* 258 1
* 5 1069
= 14198 14199
spec 86 1 2386
spec 85 132 14201
spec 14200 257 14202
* 958 257
* 1568 574
= 14205 2870
= 1069 2833
spec 66 132 2386
spec 14207 1 14208
refl 14204
law 14210
subst 14206 958 2756 14209 14211
= 1 14205
* 1568 1
* 257 59
= 14214 14215
* 1725 1
* 574 59
= 14217 14218
all 14219
spec 86 132 2386
spec 14220 1 14221
spec 14216 257 14222
subst 14213 14204 14194 14223 14211
subst 14196 14204 14197 14212 14224
subst 14196 14197 13586 14203 14225
* 132 1069
* 257 1725
= 14228 1069
refl 14227
law 14230
subst 14229 1069 2833 8058 14231
* 13602 1
* 257 1074
= 14233 14234
spec 14220 257 14221
spec 14235 1 14236
subst 14193 14227 14194 14232 14237
subst 14193 14194 13586 14226 14238
refl 14182
law 14240
subst 14192 14181 13586 14239 14241
subst 14185 14186 13708 14191 14242
* 13704 1
+ 14233 1074
= 14244 14245
* 13844 1
* 13639 1
+ 14248 59
= 14247 14249
all 14250
spec 80 13585 2386
spec 14251 257 14252
spec 14246 1 14253
subst 14180 14182 13708 14243 14254
refl 14177
law 14256
subst 14179 14172 13708 14255 14257
+ 1 14174
= 14175 14259
refl 14173
law 14261
subst 14260 55 1 2576 14262
subst 14176 14177 13709 14258 14263
* 13705 1
+ 55 14244
= 14265 14266
spec 4560 13701 4561
spec 14267 1 14268
subst 14171 14173 13709 14264 14269
= 13577 64
subst 14271 11829 13702 13925 13580
subst 14168 14169 13709 14270 14272
refl 14165
law 14274
subst 14167 12410 13709 14273 14275
+ 1 13577
= 13583 14277
= 13574 1
= 13574 7343
= 13573 1
= 13573 70
refl 13567
law 14283
subst 14282 11829 13702 13925 14284
subst 14281 13735 13597 13769 14285
refl 13568
law 14287
subst 14280 13567 13597 14286 14288
subst 14279 13625 13590 13657 14289
+ 13568 12410
refl 14291
law 14292
subst 14278 13568 13590 14290 14293
subst 13584 14165 13940 14276 14294
subst 13584 13940 13593 14164 14295
subst 13584 13593 13561 13939 14296
subst 13576 12410 17 13582 14297
subst 13566 13568 574 13572 14298
mp 13562 13563 14299
intro 14300
mp 13559 2386 14301
intro 14302
gen 14303
mp 13553 2386 14304
intro 14305
dne 14306
mp 13550 2386 14307
intro 14308
gen 14309
mp 527 13546 14310
intro 14311
dne 14312
mp 541 13540 14313
intro 14314
intro 14315
intro 14316
gen 14317
gen 14318
gen 14319
gen 14320
gen 14321
mp 551 13533 14322
intro 14323
* 728 1497
+ 117 14325
= 14326 1
* 1 9714
* 17 117
* 1 14329
* 17 4360
* 1 14331
+ 17 14329
+ 5 14333
+ 14332 14334
+ 14330 14335
+ 14328 14336
+ 64 14337
* 5 1497
+ 14339 117
* 14340 623
+ 14341 17
= 1 14342
= 14342 1
+ 14332 14333
+ 14330 14345
+ 14328 14346
+ 64 14347
+ 14348 5
* 5 10213
* 5 2577
* 117 4772
* 5 14352
+ 117 2577
+ 14353 14354
+ 14351 14355
+ 14350 14356
+ 9796 14357
+ 14358 17
= 14359 1
+ 14347 5
+ 64 14361
+ 14357 17
+ 9796 14363
= 14364 9935
= 14363 1
+ 14346 5
+ 14328 14367
+ 14356 17
+ 14350 14369
+ 14350 1
= 14370 14371
= 14369 1
+ 14345 5
+ 14330 14374
+ 14355 17
+ 14351 14376
+ 14351 1
= 14377 14378
= 14376 1
+ 14333 5
+ 14332 14381
+ 14354 17
+ 14353 14383
+ 14353 1
= 14384 14385
= 14383 1
+ 5 14329
+ 17 14388
+ 117 25
+ 17 118
= 14390 14391
spec 8032 5 8033
spec 14392 14329 14393
+ 14329 5
+ 17 14395
+ 2577 17
+ 117 14397
= 14398 118
+ 2577 1
+ 1 2577
= 14400 14401
spec 15 14329 2386
spec 14402 5 14403
refl 14396
law 14405
subst 14399 14395 14388 14404 14406
+ 14354 1
+ 117 14400
= 14408 14409
spec 8049 14329 8050
spec 14410 5 14411
subst 14387 14396 14389 14407 14412
subst 14387 14389 14334 14394 14413
refl 14382
law 14415
subst 14386 14381 14334 14414 14416
+ 14355 1
+ 14353 14408
= 14418 14419
* 132 4785
* 17 14421
+ 14422 5
+ 14423 1
+ 14422 8
= 14424 14425
all 14426
spec 23 14332 2386
spec 14427 14333 14428
spec 14420 5 14429
subst 14380 14382 14335 14417 14430
refl 14375
law 14432
subst 14379 14374 14335 14431 14433
+ 14356 1
+ 14351 14418
= 14435 14436
* 17 13585
+ 14438 5
+ 14439 1
+ 14438 8
= 14440 14441
all 14442
spec 23 14330 2386
spec 14443 14345 14444
spec 14437 5 14445
subst 14373 14375 14336 14434 14446
refl 14368
law 14448
subst 14372 14367 14336 14447 14449
+ 14357 1
+ 14350 14435
= 14451 14452
* 17 859
+ 14454 5
+ 14455 1
+ 14454 8
= 14456 14457
all 14458
spec 23 14328 2386
spec 14459 14346 14460
spec 14453 5 14461
subst 14366 14368 14337 14450 14462
refl 14362
law 14464
subst 14365 14361 14337 14463 14465
+ 14358 1
+ 9796 14451
= 14467 14468
+ 14395 1
+ 14329 8
= 14470 14471
all 14472
spec 23 64 2386
spec 14473 14347 14474
spec 14469 5 14475
subst 14360 14362 14338 14466 14476
= 14342 42
= 14341 1
+ 14330 17
+ 64 14480
* 14481 3923
+ 14351 117
+ 9796 14483
* 14484 13873
= 14485 1
+ 64 14328
+ 14487 14346
+ 9796 14350
+ 14489 1
+ 9796 14371
= 14490 14491
spec 14473 14328 14474
spec 14492 14346 14493
* 64 3923
* 14480 3923
+ 14495 14496
* 9796 13873
* 14483 13873
+ 14498 14499
= 14500 1
+ 14487 14496
+ 14489 14499
= 14503 14490
= 14499 1
+ 14330 14332
+ 14506 14333
+ 14351 14353
+ 14508 1
+ 14351 14385
= 14509 14510
spec 14443 14332 14444
spec 14511 14333 14512
* 14330 3923
* 17 3923
+ 14514 14515
* 14351 13873
* 117 13873
+ 14517 14518
= 14519 1
+ 14506 14515
+ 14508 14518
= 14522 14509
= 14518 1
+ 4498 14329
+ 4888 2577
= 14526 14401
refl 14525
law 14528
subst 14527 4498 17 4892 14529
spec 4898 117 4904
subst 14524 14525 14333 14530 14531
refl 14521
law 14533
subst 14523 14515 14333 14532 14534
+ 1 14518
= 14519 14536
= 14517 1
* 14330 51
* 14330 117
+ 14539 14540
* 14351 51
* 14351 132
+ 14542 14543
= 14544 1
+ 14330 14540
+ 14351 14543
= 14547 14378
= 14543 1
* 14329 117
* 1 14550
* 2577 132
* 5 14552
= 14553 59
* 2577 1
* 117 958
= 14555 14556
* 997 1
* 132 59
= 14558 14559
all 14560
spec 86 17 2386
spec 14561 117 14562
spec 14557 117 14563
refl 14551
law 14565
subst 14554 14550 14331 14564 14566
* 14351 1
* 5 14555
= 14568 14569
spec 85 14329 14201
spec 14570 117 14571
subst 14549 14551 14332 14567 14572
refl 14546
law 14574
subst 14548 14540 14332 14573 14575
+ 1 14543
= 14544 14577
spec 53 14330 2386
refl 14541
law 14580
subst 14578 14539 14330 14579 14581
subst 14545 14546 14506 14576 14582
* 14351 294
+ 14542 14568
= 14584 14585
* 14438 8
* 14438 5
* 14438 1
+ 14588 14589
= 14587 14590
all 14591
spec 74 14330 2386
spec 14592 51 14593
spec 14586 117 14594
subst 14538 14541 14506 14583 14595
refl 14516
law 14597
subst 14537 14514 14506 14596 14598
subst 14520 14521 14507 14535 14599
* 14483 1
+ 14568 316
= 14601 14602
* 14439 1
+ 14589 59
= 14604 14605
all 14606
spec 80 14330 2386
spec 14607 17 14608
spec 14603 3923 14609
subst 14505 14516 14507 14600 14610
subst 14505 14507 14346 14513 14611
refl 14502
law 14613
subst 14504 14496 14346 14612 14614
+ 1 14499
= 14500 14616
= 14498 1
* 64 51
* 64 117
+ 14619 14620
* 9796 51
* 9796 132
+ 14622 14623
= 14624 1
+ 64 14620
+ 9796 14623
= 14627 9935
* 9796 1
* 5 70
= 14629 14630
spec 85 5 14201
spec 14631 117 14632
refl 14626
law 14634
subst 14628 14620 14328 14633 14635
+ 1 14623
= 14624 14637
spec 53 64 2386
refl 14621
law 14640
subst 14638 14619 64 14639 14641
subst 14625 14626 14487 14636 14642
* 9796 294
+ 14622 14629
= 14644 14645
* 14329 8
* 14329 5
* 14329 1
+ 14648 14649
= 14647 14650
all 14651
spec 74 64 2386
spec 14652 51 14653
spec 14646 117 14654
subst 14618 14621 14487 14643 14655
refl 14497
law 14657
subst 14617 14495 14487 14656 14658
subst 14501 14502 14488 14615 14659
* 14484 1
+ 14629 14601
= 14661 14662
* 14395 1
+ 14649 59
= 14664 14665
all 14666
spec 80 64 2386
spec 14667 14480 14668
spec 14663 3923 14669
subst 14486 14497 14488 14660 14670
subst 14486 14488 14348 14494 14671
* 14481 361
* 14484 623
= 14674 14661
= 623 1
spec 7344 51 7345
= 1 13897
= 13897 1
= 13901 198
refl 3974
law 14681
subst 14680 3973 117 6855 14682
addS 117 0
law 14684
subst 14679 3974 361 14683 14685
refl 3927
law 14687
subst 14678 3927 361 14686 14688
subst 14676 3927 3923 14677 14689
refl 14673
law 14691
subst 14675 361 3923 14690 14692
* 1 623
= 14341 14694
= 14340 1
+ 64 14330
+ 14697 17
+ 9796 14351
+ 14699 1
+ 9796 14378
= 14700 14701
spec 14473 14330 14474
spec 14702 17 14703
= 14340 3930
= 14339 1
* 1 14388
* 5 25
+ 9796 59
= 14708 14709
spec 73 5 5121
spec 14710 14329 14711
= 14339 59
= 1497 1
= 1497 42
spec 9294 17 9295
refl 507
law 14717
subst 14715 411 14329 14716 14718
subst 14714 14395 14388 14404 14719
refl 510
law 14721
subst 14713 507 14388 14720 14722
subst 14706 14707 14697 14712 14723
refl 511
law 14725
subst 14705 510 14697 14724 14726
subst 14696 14698 14481 14704 14727
refl 512
law 14729
subst 14695 511 14481 14728 14730
subst 14479 14673 14482 14693 14731
subst 14479 14482 14348 14672 14732
refl 513
law 14734
subst 14478 512 14348 14733 14735
subst 14344 14349 14338 14477 14736
subst 14343 513 14338 14737 14735
+ 14332 14388
+ 14330 14739
+ 14328 14740
+ 64 14741
+ 17 14742
+ 17 2577
+ 14353 14744
+ 14351 14745
+ 14350 14746
+ 9796 14747
+ 117 14748
= 14749 1
+ 17 14741
+ 64 14751
+ 117 14747
+ 9796 14753
= 14754 9935
= 14753 1
+ 17 14740
+ 14328 14757
+ 117 14746
+ 14350 14759
= 14760 14371
= 14759 1
+ 17 14739
+ 14330 14763
+ 117 14745
+ 14351 14765
= 14766 14378
= 14765 1
+ 14332 14389
+ 117 14744
+ 14353 14770
= 14771 14385
refl 14769
law 14773
subst 14772 14389 14334 14394 14774
+ 117 14385
+ 14353 118
= 14776 14777
spec 8032 14332 8033
spec 14778 14388 14779
subst 14768 14769 14335 14775 14780
refl 14764
law 14782
subst 14767 14763 14335 14781 14783
+ 117 14378
+ 14351 118
= 14785 14786
spec 8032 14330 8033
spec 14787 14739 14788
subst 14762 14764 14336 14784 14789
refl 14758
law 14791
subst 14761 14757 14336 14790 14792
+ 117 14371
+ 14350 118
= 14794 14795
spec 8032 14328 8033
spec 14796 14740 14797
subst 14756 14758 14337 14793 14798
refl 14752
law 14800
subst 14755 14751 14337 14799 14801
+ 117 9935
+ 9796 118
= 14803 14804
spec 8032 64 8033
spec 14805 14741 14806
subst 14750 14752 14338 14802 14807
= 14326 118
= 14325 1
+ 1 2199
+ 51 14811
* 14812 14388
+ 5 1164
+ 51 14814
* 14815 14744
= 14816 1
+ 14328 14506
+ 64 14818
+ 14388 14819
+ 14350 14508
+ 9796 14821
+ 14744 14822
= 14823 1
+ 14332 14329
+ 14330 14825
+ 14328 14826
+ 64 14827
+ 5 14828
+ 14353 2577
+ 14351 14830
+ 14350 14831
+ 9796 14832
+ 17 14833
= 14834 1
+ 5 14827
+ 64 14836
+ 17 14832
+ 9796 14838
= 14839 9935
= 14838 1
+ 5 14826
+ 14328 14842
+ 17 14831
+ 14350 14844
= 14845 14371
= 14844 1
+ 5 14825
+ 14330 14848
+ 17 14830
+ 14351 14850
= 14851 14378
+ 17 14385
+ 14353 25
= 14853 14854
spec 4595 14332 4596
spec 14855 14329 14856
refl 14849
law 14858
subst 14852 14848 14739 14857 14859
+ 17 14378
+ 14351 25
= 14861 14862
spec 4595 14330 4596
spec 14863 14825 14864
subst 14847 14849 14740 14860 14865
refl 14843
law 14867
subst 14846 14842 14740 14866 14868
+ 17 14371
+ 14350 25
= 14870 14871
spec 4595 14328 4596
spec 14872 14826 14873
subst 14841 14843 14741 14869 14874
refl 14837
law 14876
subst 14840 14836 14741 14875 14877
+ 17 9935
+ 9796 25
= 14879 14880
spec 4595 64 4596
spec 14881 14827 14882
subst 14835 14837 14742 14878 14883
+ 14329 14819
+ 5 14885
+ 2577 14822
+ 17 14887
= 14888 25
= 14887 1
+ 14329 14818
+ 64 14891
+ 2577 14821
+ 9796 14893
= 14894 9935
= 14893 1
+ 14329 14506
+ 14328 14897
+ 2577 14508
+ 14350 14899
= 14900 14371
= 14899 1
+ 14329 14332
+ 14330 14903
+ 2577 14353
+ 14351 14905
= 14906 14378
spec 14402 14332 14403
refl 14904
law 14909
subst 14907 14903 14825 14908 14910
+ 2577 14378
+ 14351 14400
= 14912 14913
+ 13585 8
+ 13585 1
+ 5 14916
= 14915 14917
all 14918
spec 34 14329 2386
spec 14919 14330 14920
spec 14914 14332 14921
subst 14902 14904 14826 14911 14922
refl 14898
law 14924
subst 14901 14897 14826 14923 14925
+ 2577 14371
+ 14350 14400
= 14927 14928
spec 14919 14328 14920
spec 14929 14506 14930
subst 14896 14898 14827 14926 14931
refl 14892
law 14933
subst 14895 14891 14827 14932 14934
+ 2577 9935
+ 9796 14400
= 14936 14937
spec 14919 64 14920
spec 14938 14818 14939
subst 14890 14892 14828 14935 14940
refl 14886
law 14942
subst 14889 14885 14828 14941 14943
+ 14744 1
+ 17 14400
= 14945 14946
spec 4623 14329 4624
spec 14947 14819 14948
subst 14824 14886 14829 14944 14949
subst 14824 14829 14742 14884 14950
* 51 14388
* 14811 14388
+ 14952 14953
* 51 14744
* 14814 14744
+ 14955 14956
= 14957 1
+ 14388 14953
+ 14744 14956
= 14960 14945
= 14956 1
+ 14328 14332
+ 14697 14963
+ 14350 14353
+ 14699 14965
= 14966 1
+ 14330 14963
+ 64 14968
+ 14351 14965
+ 9796 14970
= 14971 9935
+ 14351 14371
+ 14350 14378
= 14973 14974
+ 14438 1
+ 5 14976
= 14441 14977
all 14978
spec 34 14330 2386
spec 14979 14328 14980
spec 14975 14332 14981
refl 14969
law 14983
subst 14972 14968 14818 14982 14984
spec 14702 14963 14703
subst 14967 14969 14819 14985 14986
* 2199 14388
+ 14707 14988
* 5 14744
* 1164 14744
+ 14990 14991
= 14992 1
+ 14697 14988
+ 14699 14991
= 14995 14700
= 14991 1
* 2199 5
* 2199 14329
+ 14998 14999
* 1164 17
* 1164 2577
+ 15001 15002
= 15003 1
+ 14328 14999
+ 14350 15002
= 15006 14371
= 15002 1
* 117 14329
* 1 15009
* 132 2577
* 5 15011
= 15012 59
= 15011 1
* 411 117
* 1496 132
= 15016 2756
refl 15015
law 15018
subst 15017 411 14329 14716 15019
= 1 15016
* 1496 1
* 132 316
= 15022 15023
all 14216
spec 86 117 2386
spec 15025 17 15026
spec 15024 117 15027
subst 15021 15015 15009 15028 15019
subst 15014 15015 14550 15020 15029
subst 15014 14550 14331 14564 15030
refl 15010
law 15032
subst 15013 15009 14331 15031 15033
* 1164 1
* 5 958
= 15035 15036
spec 85 117 14201
spec 15037 14329 15038
subst 15008 15010 14332 15034 15039
refl 15005
law 15041
subst 15007 14999 14332 15040 15042
+ 1 15002
= 15003 15044
= 15001 1
* 1 153
* 5 151
= 15048 59
spec 9294 5 9295
refl 15047
law 15051
subst 15049 153 9714 15050 15052
spec 15037 5 15038
subst 15046 15047 14328 15053 15054
refl 15000
law 15056
subst 15045 14998 14328 15055 15057
subst 15004 15005 14963 15043 15058
* 1164 25
+ 15001 15035
= 15060 15061
* 17 257
* 15063 8
* 15063 5
* 15063 1
+ 15065 15066
= 15064 15067
all 15068
spec 74 2199 2386
spec 15069 5 15070
spec 15062 14329 15071
subst 14997 15000 14963 15059 15072
refl 14994
law 15074
subst 14996 14988 14963 15073 15075
+ 1 14991
= 14992 15077
refl 14989
law 15079
subst 15078 14707 14697 14712 15080
subst 14993 14994 14964 15076 15081
* 14814 1
+ 59 15035
= 15083 15084
spec 79 2199 13807
spec 15085 14388 15086
subst 14962 14989 14964 15082 15087
subst 14962 14964 14819 14987 15088
refl 14959
law 15090
subst 14961 14953 14819 15089 15091
+ 1 14956
= 14957 15093
= 14955 1
* 51 14329
+ 223 15096
* 51 2577
+ 3319 15098
= 15099 1
+ 5 15096
+ 17 15098
= 15102 25
spec 56 14329 2386
refl 15101
law 15105
subst 15103 15096 14329 15104 15106
+ 1 15098
= 15099 15108
refl 15097
law 15110
subst 15109 223 5 4529 15111
subst 15100 15101 14388 15107 15112
* 51 25
+ 3319 55
= 15114 15115
spec 4545 5 4546
spec 15116 14329 15117
subst 15095 15097 14388 15113 15118
refl 14954
law 15120
subst 15094 14952 14388 15119 15121
subst 14958 14959 14820 15092 15122
* 14815 1
+ 55 15083
= 15124 15125
spec 4560 14811 4561
spec 15126 14388 15127
subst 14817 14954 14820 15123 15128
subst 14817 14820 14742 14951 15129
* 14812 507
* 14815 1497
= 15132 15124
refl 15131
law 15134
subst 15133 507 14388 14720 15135
* 1 1497
= 14325 15137
= 728 1
+ 14811 51
+ 14814 51
= 15141 1
+ 51 2199
+ 1 15143
+ 5 294
= 15145 3942
spec 34 1 2386
spec 33 51 15147
spec 15146 2199 15148
+ 2199 51
+ 1 15150
+ 1164 51
+ 5 15152
= 15153 8
+ 1164 1
+ 1 1164
= 15155 15156
spec 15 2199 2386
spec 15157 51 15158
refl 15151
law 15160
subst 15154 15150 15143 15159 15161
+ 14814 1
+ 5 15155
= 15163 15164
spec 22 2199 13695
spec 15165 51 15166
subst 15142 15151 15144 15162 15167
subst 15142 15144 14812 15149 15168
s 14811
= 1 15141
+ 14811 0
s 15172
+ 14814 0
s 15174
= 15175 198
add0 14811
law 15177
refl 15173
law 15179
subst 15176 15172 14811 15178 15180
addS 14811 0
law 15182
subst 15142 15173 15170 15181 15183
refl 15140
law 15185
subst 15171 15140 15170 15184 15186
= 728 198
= 630 1
* 13873 5
= 15190 1
+ 223 997
= 15192 1
+ 1 316
+ 5 997
= 15195 8
refl 15194
law 15197
subst 15196 316 2199 9296 15198
+ 1 997
= 15192 15200
refl 4934
law 15202
subst 15201 55 1 2576 15203
subst 15193 15194 14811 15199 15204
* 13873 1
+ 55 958
= 15206 15207
spec 4560 117 4561
spec 15208 1 15209
subst 15191 4934 14811 15205 15210
= 630 64
refl 366
law 15213
subst 15212 361 3923 14690 15214
subst 15189 4933 14811 15211 15215
refl 506
law 15217
subst 15188 366 14811 15216 15218
subst 15139 15170 15140 15187 15219
subst 15139 15140 14812 15169 15220
refl 508
law 15222
subst 15138 506 14812 15221 15223
subst 14810 15131 14813 15136 15224
subst 14810 14813 14742 15130 15225
refl 509
law 15227
subst 14809 508 14742 15226 15228
subst 14327 14743 14338 14808 15229
subst 14327 14338 513 14738 15230
gen 15231
gen 15232
gen 15233
gen 15234
mp 518 14324 15235
intro 15236
imp 485 13136
all 15238
imp 15239 89
all 15240
imp 15241 89
imp 209 15242
all 15243
spec 15243 1 2386
spec 97 1 2386
mp 97 15245 15246
intro 15247
imp 365 13136
all 15249
imp 15250 89
all 15251
imp 15252 89
imp 441 15253
imp 15243 15254
all 15255
imp 1976 496
all 15257
imp 15258 89
all 15259
imp 15260 89
imp 102 15261
ind 15243
s 8825
* 15264 1
* 243 0
s 15266
= 15265 15267
imp 15268 89
all 15269
imp 15270 89
imp 1976 15271
all 15272
spec 15259 0 2386
spec 186 1 2386
imp 102 191
imp 241 15276
spec 7475 0 7476
spec 15277 1 15278
mp 1976 15279 2386
mp 102 15280 8239
mp 185 15275 15281
intro 15282
dne 15283
intro 15284
gen 15285
mp 15273 15274 15286
intro 15287
intro 15288
mp 15262 15263 15289
spec 12369 5 12370
mp 107 15291 12372
mp 441 15292 2386
mp 209 2386 15293
* 11856 17
s 15295
= 13146 15296
imp 15297 89
all 15298
imp 15299 89
imp 9121 15300
all 15301
imp 15302 89
all 15303
imp 15304 89
* 446 5
= 15306 13332
imp 15307 89
all 15308
imp 15309 89
imp 15310 89
all 15311
* 576 5
= 15313 13343
imp 15314 89
all 15315
imp 15316 89
imp 15317 89
all 15318
imp 15319 89
imp 957 15320
imp 7627 15321
imp 11854 15322
imp 1699 15323
imp 8816 11900
imp 307 15325
all 15326
* 747 5
s 13368
= 15328 15329
imp 15330 89
all 15331
imp 15332 89
imp 15333 89
all 15334
imp 15335 89
imp 441 15336
imp 11981 15337
imp 15327 15338
imp 5503 15339
all 15340
= 59 752
imp 15342 89
all 15343
imp 15344 89
imp 426 15345
imp 307 15346
all 15347
* 780 5
* 11146 1
s 15350
= 15349 15351
imp 15352 89
all 15353
imp 15354 89
imp 15355 89
all 15356
imp 15357 89
imp 441 15358
imp 437 15359
imp 15348 15360
imp 5959 15361
all 15362
all 15363
spec 462 117 2386
spec 15364 17 15365
spec 15341 17 15366
spec 15324 5 15367
mp 422 15368 2386
mp 433 15369 2386
mp 7623 15370 7670
mp 802 15371 2386
* 13473 17
s 15373
= 13501 15374
imp 15375 89
all 15376
imp 15377 89
imp 9136 15378
all 15379
imp 15380 89
all 15381
imp 15382 89
= 7 851
imp 15384 89
all 15385
imp 15386 89
* 12124 1
* 12155 17
s 15389
= 15388 15390
imp 15391 89
all 15392
imp 15393 89
imp 15387 15394
all 15395
imp 15396 89
all 15397
imp 15398 89
* 132 15374
+ 15400 17
* 13473 15401
s 15402
= 13501 15403
imp 15404 89
all 15405
imp 15406 89
imp 9136 15407
all 15408
* 17 13332
+ 15410 1
spec 15397 15411 2386
* 780 1
= 15413 5
imp 15414 89
all 15415
imp 15416 89
s 13577
* 13195 15418
* 117 15418
+ 15420 5
* 11856 15421
s 15422
= 1 15403
* 13473 1
s 15425
* 132 15426
+ 15427 1
* 13473 15428
s 15429
* 13475 15426
= 15430 15431
* 12155 1
s 15433
* 5 15434
+ 15435 1
* 12155 15436
s 15437
* 12155 5
s 15439
* 15440 15434
= 15438 15441
all 15442
spec 473 11856 2386
spec 15443 117 15444
spec 15432 5 15445
refl 15423
law 15447
subst 15424 15423 15419 15446 15448
imp 952 89
* 13475 15374
= 13501 15451
imp 15452 89
all 15453
imp 15454 89
* 12155 257
s 15456
= 15413 15457
imp 15458 89
all 15459
imp 15460 89
* 15457 5
= 15413 15462
imp 15463 89
all 15464
imp 15465 89
imp 15461 15466
= 13425 17
imp 15468 89
all 15469
imp 15470 89
= 13425 69
imp 15472 89
all 15473
imp 15474 89
imp 15471 15475
all 15476
* 198 574
s 15478
spec 327 15479 2386
spec 15477 13195 15480
spec 15467 15418 15481
= 15388 15457
imp 15483 89
all 15484
imp 15485 89
imp 1371 15486
spec 15487 1 2386
spec 214 132 13092
spec 330 1 2386
spec 329 132 15490
mp 9136 15491 2386
mp 1229 15489 15492
mp 15450 15493 2386
mp 996 15488 15494
mp 13505 15482 15495
mp 15455 2386 15496
intro 15497
* 12155 117
s 15499
* 15457 15500
= 15388 15501
imp 15502 89
all 15503
imp 15504 89
subst 1918 1 132 2386 2712
* 851 752
s 15507
* 15508 1
= 15509 5
imp 15510 89
all 15511
imp 15512 89
* 15418 13195
= 1 15451
* 13475 1
* 1 13475
= 15516 15517
spec 66 13195 2386
spec 15518 15418 15519
refl 15419
law 15521
subst 15515 15419 15514 15520 15522
* 11116 1
= 15524 15374
imp 15525 89
all 15526
imp 15527 89
= 15509 15500
imp 15529 89
all 15530
imp 15531 89
* 15500 5
= 15509 15533
imp 15534 89
all 15535
imp 15536 89
imp 15532 15537
* 2614 785
s 15539
* 15540 1
= 15541 17
imp 15542 89
all 15543
imp 15544 89
= 15541 69
imp 15546 89
all 15547
imp 15548 89
imp 15545 15549
all 15550
spec 327 11087 2386
spec 15551 15418 15552
spec 15538 13195 15553
* 11087 17
= 15555 15418
spec 15526 17 2386
mp 15556 15557 2386
intro 15558
mp 15528 15554 15559
subst 15513 15514 15419 15523 15560
subst 15505 132 1 15506 15561
mp 15455 2386 15562
intro 15563
mp 15450 15498 15564
intro 15565
dne 15566
subst 15417 15419 15423 15449 15567
intro 15568
gen 15569
mp 15409 15412 15570
intro 15571
mp 15399 2386 15572
intro 15573
gen 15574
mp 15309 2386 15575
intro 15576
dne 15577
mp 15383 2386 15578
intro 15579
gen 15580
mp 15312 15372 15581
intro 15582
dne 15583
mp 15305 2386 15584
intro 15585
gen 15586
mp 15241 15294 15587
intro 15588
dne 15589
intro 15590
intro 15591
gen 15592
mp 15256 15290 15593
mp 15244 15248 15594
intro 15595
intro 15596
gen 15597
gen 15598
mp 505 15237 15599
intro 15600
s 153
* 17 15602
+ 15603 5
* 117 15604
s 15605
= 15606 1
* 5 1866
* 1 15608
+ 4709 9796
+ 15609 15610
+ 51 15611
s 411
* 15613 15602
= 1 15614
= 15614 1
+ 51 9796
+ 51 4709
* 15617 15618
+ 51 14329
+ 51 9714
* 15620 15621
= 15622 1
+ 15609 9796
+ 15618 15624
* 5 14331
+ 15626 14329
+ 15621 15627
= 15628 1
+ 4709 15624
+ 51 15630
+ 9714 15627
+ 51 15632
= 15633 294
+ 15626 1
+ 9714 15635
+ 9714 1
+ 15626 15637
= 15636 15638
+ 10213 8
+ 10213 1
+ 5 15641
= 15640 15642
all 15643
spec 34 4709 2386
spec 15644 15609 15645
spec 15639 9796 15646
refl 15631
law 15648
subst 15634 15630 15611 15647 15649
+ 15621 1
+ 51 15637
= 15651 15652
spec 3944 4709 3945
spec 15653 15624 15654
subst 15629 15631 15612 15650 15655
* 51 15618
* 9796 15618
+ 15657 15658
* 51 15621
* 14329 15621
+ 15660 15661
= 15662 1
+ 15618 15658
+ 15621 15661
= 15665 15651
= 15661 1
+ 9796 15609
+ 14329 1
+ 1 14329
= 15669 15670
spec 15 9796 2386
spec 15671 15609 15672
* 9796 4709
+ 14622 15674
* 14329 51
* 14329 9714
+ 15676 15677
= 15678 1
+ 9796 15674
+ 14329 15677
= 15681 15669
= 15677 1
* 1 1866
* 5 15684
* 5 4360
* 17 15686
= 15687 1
* 64 1866
spec 14631 1866 14632
* 59 1866
* 69 4360
* 1 4360
= 15692 15693
= 70 4709
spec 66 5 2386
spec 15695 1 15696
refl 15691
law 15698
subst 15694 59 64 15697 15699
= 1 15692
* 153 1
* 117 59
= 15702 15703
all 15704
spec 86 5 2386
spec 15705 1 15706
spec 84 1866 15707
subst 15701 15691 15685 15708 15699
subst 15688 15691 15689 15700 15709
subst 15688 15689 15609 15690 15710
* 17 4709
* 5 15712
* 117 9714
* 17 15714
= 15715 70
= 15714 1
* 4709 17
* 9714 1
* 5 316
= 15719 15720
spec 85 17 14201
spec 15721 17 15722
* 70 17
* 153 117
= 15725 2199
refl 15724
law 15727
subst 15726 70 4709 7945 15728
= 1 15725
spec 14561 1 14562
spec 15704 17 15731
subst 15730 15724 15712 15732 15728
subst 15717 15724 15718 15729 15733
subst 15717 15718 15684 15723 15734
refl 15713
law 15736
subst 15716 15712 15684 15735 15737
* 17 316
= 14649 15739
spec 15705 17 15706
spec 15740 4709 15741
subst 15683 15713 15685 15738 15742
subst 15683 15685 15609 15711 15743
refl 15680
law 15745
subst 15682 15674 15609 15744 15746
+ 1 15677
= 15678 15748
spec 53 9796 2386
refl 15675
law 15751
subst 15749 14622 9796 15750 15752
subst 15679 15680 15668 15747 15753
* 14329 294
+ 15676 14649
= 15755 15756
* 2577 8
* 2577 5
+ 15759 14555
= 15758 15760
all 15761
spec 74 9796 2386
spec 15762 51 15763
spec 15757 4709 15764
subst 15667 15675 15668 15754 15765
subst 15667 15668 15624 15673 15766
refl 15664
law 15768
subst 15666 15658 15624 15767 15769
+ 1 15661
= 15662 15771
= 15660 1
* 51 4709
+ 4117 15774
* 51 9714
+ 4117 15776
= 15777 1
+ 51 15774
+ 51 15776
= 15780 294
spec 56 4709 2386
refl 15779
law 15783
subst 15781 15774 4709 15782 15784
+ 1 15776
= 15777 15786
refl 15775
law 15788
subst 15787 4117 51 4144 15789
subst 15778 15779 15618 15785 15790
spec 4541 4709 4547
subst 15773 15775 15618 15791 15792
refl 15659
law 15794
subst 15772 15657 15618 15793 15795
subst 15663 15664 15625 15770 15796
* 15620 1
+ 55 14649
= 15798 15799
spec 4560 9796 4561
spec 15800 15618 15801
subst 15623 15659 15625 15797 15802
subst 15623 15625 15612 15656 15803
* 15617 464
* 15620 15602
= 15806 15798
= 15602 1
+ 4709 51
+ 1 9714
= 15637 15810
spec 15 4709 2386
spec 15811 51 15812
s 4709
+ 9714 51
= 1 15815
= 15815 1
+ 4709 0
s 15818
+ 9714 0
s 15820
= 15821 198
add0 4709
law 15823
refl 15819
law 15825
subst 15822 15818 4709 15824 15826
addS 4709 0
law 15828
subst 15817 15819 15814 15827 15829
refl 15809
law 15831
subst 15816 15809 15814 15830 15832
= 15602 198
refl 464
law 15835
subst 15834 70 4709 7945 15836
subst 15808 15814 15809 15833 15837
subst 15808 15809 15618 15813 15838
refl 15805
law 15840
subst 15807 464 15618 15839 15841
* 1 15602
= 15614 15843
= 15613 1
+ 9796 51
spec 15671 51 15672
s 9796
+ 14329 51
= 1 15849
= 15849 1
+ 9796 0
s 15852
+ 14329 0
s 15854
= 15855 198
add0 9796
law 15857
refl 15853
law 15859
subst 15856 15852 9796 15858 15860
addS 9796 0
law 15862
subst 15851 15853 15848 15861 15863
refl 15846
law 15865
subst 15850 15846 15848 15864 15866
= 15613 198
spec 7943 5 7944
refl 469
law 15870
subst 15868 69 9796 15869 15871
subst 15845 15848 15846 15867 15872
subst 15845 15846 15617 15847 15873
refl 470
law 15875
subst 15844 469 15617 15874 15876
subst 15616 15805 15619 15842 15877
subst 15616 15619 15612 15804 15878
subst 15615 470 15612 15879 15876
+ 15611 51
+ 9714 14329
+ 15626 15882
+ 15883 51
= 15884 1
+ 51 15610
+ 15609 15886
+ 15626 294
+ 51 15635
= 15888 15889
* 17 14352
+ 15891 8
+ 15891 1
+ 5 15893
= 15892 15894
all 15895
spec 34 15609 2386
spec 15896 51 15897
spec 15890 15610 15898
+ 15610 51
+ 15609 15900
+ 15882 51
+ 15626 15902
= 15903 15635
= 15902 1
+ 4709 15617
+ 9714 294
= 15907 15652
spec 15644 51 15645
spec 15908 9796 15909
+ 4709 15846
+ 9714 15849
= 15912 15637
refl 15911
law 15914
subst 15913 15846 15617 15847 15915
+ 15882 1
+ 9714 15669
= 15917 15918
+ 10213 5
+ 15920 1
= 15921 15640
all 15922
spec 23 4709 2386
spec 15923 9796 15924
spec 15919 51 15925
subst 15905 15911 15906 15916 15926
subst 15905 15906 15886 15910 15927
refl 15901
law 15929
subst 15904 15900 15886 15928 15930
+ 15883 1
+ 15626 15917
= 15932 15933
+ 15891 5
+ 15935 1
= 15936 15892
all 15937
spec 23 15609 2386
spec 15938 15610 15939
spec 15934 51 15940
subst 15885 15901 15887 15931 15941
subst 15885 15887 15612 15899 15942
s 15611
= 1 15884
+ 15611 0
s 15946
+ 15883 0
s 15948
= 15949 198
add0 15611
law 15951
refl 15947
law 15953
subst 15950 15946 15611 15952 15954
addS 15611 0
law 15956
subst 15885 15947 15944 15955 15957
refl 15881
law 15959
subst 15945 15881 15944 15958 15960
= 15606 198
= 15605 1
* 1 9796
+ 15964 5
+ 1 15965
* 17 15966
* 5 14329
+ 15968 17
+ 5 15969
* 117 15970
= 15971 1
* 17 15965
+ 70 15973
* 117 15969
+ 153 15975
= 15976 1
+ 4709 15973
+ 9714 15975
= 15979 15637
= 15975 1
* 17 15964
+ 15982 69
* 117 15968
+ 15984 411
= 15985 1
+ 15609 69
+ 15626 411
= 15988 15635
refl 15987
law 15990
subst 15989 69 9796 15869 15991
+ 1 411
= 15985 15993
= 15984 1
* 17 9796
* 1 15996
* 5 15009
= 15998 59
= 15009 1
* 9796 17
spec 15740 17 15741
* 69 17
= 15015 2199
refl 16003
law 16005
subst 16004 69 9796 15869 16006
= 1 15015
* 411 1
* 117 70
= 16009 16010
spec 14561 5 14562
spec 16011 17 16012
subst 16008 16003 15996 16013 16006
subst 16000 16003 16001 16007 16014
subst 16000 16001 15608 16002 16015
refl 15997
law 16017
subst 15999 15996 15608 16016 16018
* 4709 9796
spec 15721 9796 15722
* 70 9796
* 153 14329
= 16023 14330
refl 16022
law 16025
subst 16024 70 4709 7945 16026
= 1 16023
spec 15704 9796 15731
subst 16028 16022 15982 16029 16026
subst 15995 16022 16020 16027 16030
subst 15995 16020 15997 16021 16031
subst 15995 15997 15609 16019 16032
refl 15983
law 16034
subst 15994 15982 15609 16033 16035
subst 15986 15987 15624 15992 16036
+ 15968 1
* 117 16038
+ 15984 316
= 16039 16040
spec 4902 15964 4903
spec 16041 5 16042
subst 15981 15983 15624 16037 16043
refl 15978
law 16045
subst 15980 15973 15624 16044 16046
+ 1 15975
= 15976 16048
refl 15974
law 16050
subst 16049 70 4709 7945 16051
subst 15977 15978 15630 16047 16052
spec 4902 1 4903
spec 4511 15965 16054
subst 15972 15974 15630 16053 16055
subst 15972 15630 15611 15647 16056
= 15605 316
= 15604 1
+ 15965 1
+ 15969 5
= 16061 1
+ 15964 13
+ 15968 8
+ 5 16038
= 16064 16065
* 17 2577
+ 16067 8
+ 16067 1
+ 5 16069
= 16068 16070
all 16071
spec 34 15964 2386
spec 16072 1 16073
spec 16066 5 16074
+ 15964 8
+ 15968 18
= 16077 16038
refl 16076
law 16079
subst 16078 8 13 9353 16080
+ 15969 1
+ 15968 25
= 16082 16083
+ 16067 5
+ 16085 1
= 16086 16068
all 16087
spec 23 15964 2386
spec 16088 5 16089
spec 16084 1 16090
subst 16062 16076 16063 16081 16091
subst 16062 16063 15966 16075 16092
= 15604 13
= 15603 1
* 5 15618
* 17 15621
= 16097 1
+ 5 15964
spec 4569 15964 4570
* 5 4709
+ 4496 16101
* 17 9714
+ 4498 16103
= 16104 1
+ 5 16101
+ 17 16103
= 16107 25
= 16103 1
* 64 17
spec 14631 17 14632
* 59 17
* 69 117
= 16113 2199
refl 16112
law 16115
subst 16114 59 64 15697 16116
= 1 16113
spec 84 17 15707
subst 16118 16112 16101 16119 16116
subst 16109 16112 16110 16117 16120
subst 16109 16110 15964 16111 16121
refl 16106
law 16123
subst 16108 16101 15964 16122 16124
+ 1 16103
= 16104 16126
refl 16102
law 16128
subst 16127 4496 5 4502 16129
subst 16105 16106 16099 16125 16130
spec 4508 4709 4514
subst 16098 16102 16099 16131 16132
subst 16098 16099 15965 16100 16133
= 15603 70
refl 465
law 16136
subst 16135 464 15618 15839 16137
subst 16095 16096 15965 16134 16138
refl 466
law 16140
subst 16094 465 15965 16139 16141
subst 16059 16060 15966 16093 16142
refl 467
law 16144
subst 16058 466 15966 16143 16145
subst 15963 15967 15611 16057 16146
refl 468
law 16148
subst 15962 467 15611 16147 16149
subst 15607 15944 15881 15961 16150
subst 15607 15881 15612 15943 16151
subst 15607 15612 470 15880 16152
gen 16153
gen 16154
gen 16155
mp 474 15601 16156
intro 16157
* 10458 5
* 11087 1
s 16160
= 16159 16161
imp 16162 89
all 16163
imp 16164 89
imp 16165 89
all 16166
imp 16167 89
= 58 257
imp 16169 89
all 16170
spec 11853 198 2386
mp 298 16172 5468
imp 917 89
all 16174
imp 16175 89
spec 7467 117 7477
+ 198 5
= 16178 17
spec 483 5 2386
+ 6 17
= 16181 1
+ 51 13
+ 173 5
= 1 16184
= 16184 1
+ 3918 5
= 16187 1
+ 51 18
= 16189 294
refl 3942
law 16191
subst 16190 8 13 9353 16192
spec 4482 1 4483
subst 16188 3942 16183 16193 16194
= 16184 13
= 1 1932
= 1932 1
= 3972 198
refl 5162
law 16200
subst 16199 5161 5 7853 16201
addS 5 0
law 16203
subst 16198 5162 6 16202 16204
refl 4400
law 16206
subst 16197 4400 6 16205 16207
subst 900 4400 3940 4571 16208
refl 7
law 16210
subst 16196 6 3940 16209 16211
subst 16186 3941 16183 16195 16212
subst 16185 7 16183 16213 16211
+ 294 5
spec 3943 5 5103
= 16181 42
refl 16178
law 16218
subst 16217 198 294 5175 16219
subst 16182 16215 16183 16216 16220
subst 16182 16183 7 16214 16221
subst 16182 7 17 2386 16222
mp 16179 16180 16223
intro 16224
mp 485 16177 16225
mp 16176 16226 2386
mp 957 16173 16227
* 12003 5
s 15524
= 16229 16230
imp 16231 89
all 16232
imp 16233 89
imp 16234 89
all 16235
imp 16236 89
* 10458 1
* 10457 10457
* 10457 16239
s 16240
= 16238 16241
imp 16242 89
all 16243
= 294 10457
imp 16245 89
all 16246
imp 16247 89
spec 409 442 2386
= 294 630
imp 16250 89
all 16251
imp 16252 89
imp 307 16253
imp 8771 16254
spec 314 173 2386
spec 16255 257 16256
mp 8767 16257 13310
mp 5503 16258 2386
mp 16248 16249 16259
* 625 752
s 16261
* 16262 5
s 15509
= 16263 16264
imp 16265 89
all 16266
imp 16267 89
imp 16268 89
all 16269
imp 16270 89
* 623 12002
* 5408 16272
+ 16273 5
* 12003 16274
= 16275 16230
imp 16276 89
all 16277
imp 16278 89
* 361 10457
* 8851 16280
+ 16281 1
spec 16269 16282 2386
* 10458 16282
* 11087 16281
s 16285
= 16284 16286
spec 16277 16281 2386
= 16275 1
* 10458 16281
+ 16290 16238
* 12003 16273
+ 16292 16229
= 16293 1
+ 16290 16241
* 12002 12002
* 12002 16296
s 16297
+ 16292 16298
= 16299 1
* 575 16281
s 16301
+ 16290 16302
* 11025 16273
s 16304
+ 16292 16305
= 16306 1
+ 10458 575
* 16308 16281
s 16309
+ 12003 11025
* 16311 16273
s 16312
* 1 16273
s 16314
= 16313 16315
= 1 11116
= 11116 1
+ 361 173
* 16319 574
s 16320
+ 623 361
* 16322 581
s 16323
= 16324 1
+ 10457 575
s 16326
= 1 16311
+ 12003 1
+ 12002 1
s 16330
= 16329 16331
spec 11 10457 2386
spec 16332 575 16333
refl 16308
law 16335
subst 16328 16308 16327 16334 16336
= 16324 198
* 16322 1
+ 633 366
= 16339 16340
+ 625 5
* 16342 1
+ 12589 59
= 16343 16344
all 16345
spec 80 361 2386
spec 16346 173 16347
spec 16341 574 16348
refl 16321
law 16350
subst 16338 16320 16326 16349 16351
subst 16325 16327 16308 16337 16352
s 3035
= 11116 16354
+ 361 17
s 16356
= 1 16322
addS 361 17
law 16359
refl 16319
law 16361
subst 16358 16319 16357 16360 16362
= 625 198
+ 623 117
= 1 16365
refl 16356
law 16367
subst 16366 16356 132 2386 16368
refl 623
law 16370
subst 16364 132 16356 16369 16371
subst 13896 16357 16319 16363 16372
refl 11087
law 16374
subst 16355 623 16319 16373 16375
subst 16318 16321 16308 16353 16376
subst 16317 11087 16308 16377 16375
refl 16310
law 16379
subst 16316 16308 11087 16378 16380
+ 16290 16301
s 16382
+ 16292 16304
s 16384
= 16385 198
= 1 16312
* 16311 1
* 12003 1
* 11025 1
+ 16389 16390
= 16388 16391
+ 16262 5
* 16393 1
* 16262 1
+ 16395 59
= 16394 16396
all 16397
spec 80 10458 2386
spec 16398 575 16399
spec 16392 16281 16400
refl 16309
law 16402
subst 16387 16309 16382 16401 16403
refl 16383
law 16405
subst 16386 16382 16309 16404 16406
addS 16290 16301
law 16408
subst 16307 16383 16310 16407 16409
subst 16307 16310 16286 16381 16410
+ 16292 198
= 16299 16412
= 1 16304
= 16304 1
* 173 8851
* 574 16280
* 16416 16417
* 581 16272
* 1 16419
= 16420 16297
* 361 5408
= 1 16422
= 16422 1
* 361 8837
* 623 5395
= 16426 633
refl 16425
law 16428
subst 16427 8837 574 2386 16429
+ 15968 9714
+ 9796 16431
+ 5 16432
= 1 16426
= 16426 1
+ 5 9796
* 3923 16436
* 13873 14333
= 16438 1
+ 16436 16431
+ 14333 1
+ 17 15669
= 16441 16442
spec 4623 9796 4624
spec 16443 16431 16444
* 51 16436
* 117 16436
+ 16446 16447
* 51 14333
* 132 14333
+ 16449 16450
= 16451 1
+ 16436 16447
+ 14333 16450
= 16454 16441
= 16450 1
+ 9714 15968
+ 1 10213
= 15641 16458
spec 15 9714 2386
spec 16459 15968 16460
* 117 9796
+ 153 16462
* 132 14329
+ 151 16464
= 16465 1
+ 9714 16462
+ 10213 16464
= 16468 15641
= 16464 1
* 5 411
* 17 1496
= 16472 70
refl 16471
law 16474
subst 16473 411 14329 14716 16475
* 9714 17
* 10213 1
* 17 958
= 16478 16479
spec 15705 117 15706
spec 16480 17 16481
* 153 17
* 151 117
= 16484 2199
refl 16483
law 16486
subst 16485 153 9714 15050 16487
= 1 16484
* 151 1
* 132 70
= 16490 16491
spec 15025 5 15026
spec 16492 17 16493
subst 16489 16483 16462 16494 16487
subst 16470 16483 16477 16488 16495
subst 16470 16477 16471 16482 16496
subst 16470 16471 15968 16476 16497
refl 16467
law 16499
subst 16469 16462 15968 16498 16500
+ 1 16464
= 16465 16502
refl 16463
law 16504
subst 16503 153 9714 15050 16505
subst 16466 16467 16457 16501 16506
* 132 25
+ 151 958
= 16508 16509
* 257 8
+ 1568 1069
= 16511 16512
all 16513
spec 74 117 2386
spec 16514 5 16515
spec 16510 9796 16516
subst 16456 16463 16457 16507 16517
subst 16456 16457 16431 16461 16518
refl 16453
law 16520
subst 16455 16447 16431 16519 16521
+ 1 16450
= 16451 16523
= 16449 1
* 51 9796
+ 223 16526
+ 3319 15096
= 16528 1
+ 5 16526
+ 17 15096
= 16531 25
spec 56 9796 2386
refl 16530
law 16534
subst 16532 16526 9796 16533 16535
+ 1 15096
= 16528 16537
refl 16527
law 16539
subst 16538 223 5 4529 16540
subst 16529 16530 16436 16536 16541
spec 15116 9796 15117
subst 16525 16527 16436 16542 16543
refl 16448
law 16545
subst 16524 16446 16436 16544 16546
subst 16452 16453 16440 16522 16547
spec 15208 16436 15209
subst 16439 16448 16440 16548 16549
subst 16439 16440 16433 16445 16550
* 3923 8837
* 13873 5395
= 16553 15206
= 5395 1
* 3918 5
* 3923 17
= 16557 1
+ 223 69
+ 3319 411
= 16560 1
+ 5 69
+ 17 411
= 16563 25
refl 16562
law 16565
subst 16564 69 9796 15869 16566
= 16560 15993
refl 16559
law 16569
subst 16568 223 5 4529 16570
subst 16561 16562 16436 16567 16571
spec 4935 5 4936
subst 16558 16559 16436 16572 16573
= 5395 4709
refl 8837
law 16576
subst 16575 173 3918 3987 16577
subst 16555 16556 16436 16574 16578
refl 16552
law 16580
subst 16554 8837 16436 16579 16581
* 1 5395
= 16426 16583
subst 16584 361 3923 14690 16429
subst 16435 16552 16437 16582 16585
subst 16435 16437 16433 16551 16586
subst 16434 16425 16433 16587 16429
+ 5 9714
* 3918 16589
+ 17 10213
* 3923 16591
= 16592 1
+ 9796 15968
+ 16589 16594
+ 14329 16067
+ 16591 16596
= 16597 1
+ 9714 16594
+ 5 16599
+ 10213 16596
+ 17 16601
= 16602 25
= 16601 1
+ 9796 16457
+ 10213 16067
+ 14329 16606
= 16607 15669
refl 16605
law 16609
subst 16608 16457 16431 16461 16610
+ 10213 15669
+ 14329 15641
= 16612 16613
+ 859 8
+ 859 1
+ 5 16616
= 16615 16617
all 16618
spec 34 9714 2386
spec 16619 9796 16620
spec 16614 15968 16621
subst 16604 16605 16432 16611 16622
refl 16600
law 16624
subst 16603 16599 16432 16623 16625
+ 16591 1
+ 17 15641
= 16627 16628
spec 4623 9714 4624
spec 16629 16594 16630
subst 16598 16600 16433 16626 16631
* 51 16589
* 17 16589
+ 16633 16634
* 51 16591
* 117 16591
+ 16636 16637
= 16638 1
+ 16589 16634
+ 16591 16637
= 16641 16627
= 16637 1
+ 69 16103
* 117 10213
+ 411 16645
= 16646 1
+ 9796 16103
+ 14329 16645
= 16649 15669
= 16645 1
* 9796 117
spec 15740 117 15741
* 411 132
= 16654 2756
refl 16113
law 16656
subst 16655 69 9796 15869 16657
= 1 16654
spec 16011 117 16012
subst 16659 16113 16103 16660 16657
subst 16651 16113 16652 16658 16661
subst 16651 16652 15968 16653 16662
refl 16648
law 16664
subst 16650 16103 15968 16663 16665
+ 1 16645
= 16646 16667
refl 16644
law 16669
subst 16668 69 9796 15869 16670
subst 16647 16648 16594 16666 16671
* 117 25
+ 411 316
= 16673 16674
spec 4902 5 4903
spec 16675 9714 16676
subst 16643 16644 16594 16672 16677
refl 16640
law 16679
subst 16642 16634 16594 16678 16680
+ 1 16637
= 16638 16682
= 16636 1
+ 223 15776
* 51 10213
+ 3319 16686
= 16687 1
+ 5 15776
+ 17 16686
= 16690 25
spec 56 9714 2386
refl 16689
law 16693
subst 16691 15776 9714 16692 16694
+ 1 16686
= 16687 16696
refl 16685
law 16698
subst 16697 223 5 4529 16699
subst 16688 16689 16589 16695 16700
spec 15116 9714 15117
subst 16684 16685 16589 16701 16702
refl 16635
law 16704
subst 16683 16633 16589 16703 16705
subst 16639 16640 16595 16681 16706
spec 4935 16589 4936
subst 16593 16635 16595 16707 16708
subst 16593 16595 16433 16632 16709
* 3918 8851
* 3923 5408
= 16712 4933
= 5408 1
* 3923 5
* 13873 17
= 16716 1
+ 223 153
+ 3319 151
= 16719 1
+ 5 153
+ 17 151
= 16722 25
refl 16721
law 16724
subst 16723 153 9714 15050 16725
+ 1 151
= 16719 16727
refl 16718
law 16729
subst 16728 223 5 4529 16730
subst 16720 16721 16589 16726 16731
spec 15208 5 15209
subst 16717 16718 16589 16732 16733
= 5408 4709
refl 8851
law 16736
subst 16735 361 3923 14690 16737
subst 16714 16715 16589 16734 16738
refl 16711
law 16740
subst 16713 8851 16589 16739 16741
* 1 5408
= 16422 16743
refl 16416
law 16745
subst 16744 173 3918 3987 16746
subst 16424 16711 16590 16742 16747
subst 16424 16590 16433 16710 16748
subst 16424 16433 16425 16588 16749
subst 16424 16425 10457 16430 16750
subst 16423 16416 10457 16751 16746
* 12002 1
= 16753 16297
= 1 16419
= 16419 1
* 574 361
* 16757 10457
* 581 623
* 16759 12002
* 1 12002
= 16760 16761
= 5936 3035
spec 66 574 2386
spec 16763 361 16764
refl 16758
law 16766
subst 16762 16757 10457 16765 16767
= 1 16760
* 16759 1
* 581 633
= 16770 16771
* 5989 1
* 752 59
= 16773 16774
all 16775
spec 86 574 2386
spec 16776 361 16777
spec 16772 10457 16778
subst 16769 16758 16417 16779 16767
subst 16756 16758 16239 16768 16780
refl 16417
law 16782
subst 16755 16417 16239 16781 16783
refl 16240
law 16785
subst 16754 16239 16417 16784 16786
subst 16421 10457 16416 16752 16787
* 5408 1
* 11025 16789
* 16422 5936
= 16790 16791
* 11071 59
* 630 5991
= 16793 16794
all 16795
* 3233 59
* 2172 70
= 16797 16798
all 16799
all 16800
spec 417 173 2386
spec 16801 574 16802
spec 16796 8851 16803
spec 16792 16280 16804
subst 16415 16418 16240 16788 16805
refl 16301
law 16807
subst 16414 16301 16240 16806 16808
refl 16295
law 16810
subst 16413 16240 16301 16809 16811
subst 16300 16303 16286 16411 16812
+ 16292 1
= 16293 16814
refl 16291
law 16816
subst 16815 16238 16241 2386 16817
subst 16294 16295 16286 16813 16818
+ 16273 1
* 12003 16820
+ 16292 16389
= 16821 16822
* 16262 8
+ 16263 16395
= 16824 16825
all 16826
spec 74 10458 2386
spec 16827 16281 16828
spec 16823 1 16829
subst 16289 16291 16286 16819 16830
mp 16287 16288 16831
intro 16832
mp 16279 16283 16833
intro 16834
mp 16271 2386 16835
intro 16836
gen 16837
mp 16244 16260 16838
intro 16839
dne 16840
mp 16237 2386 16841
intro 16842
gen 16843
mp 16171 16228 16844
intro 16845
dne 16846
mp 16168 2386 16847
intro 16848
gen 16849
mp 440 2386 16850
intro 16851
dne 16852
intro 16853
intro 16854
intro 16855
intro 16856
gen 16857
gen 16858
gen 16859
gen 16860
mp 463 16158 16861
intro 16862
* 1496 69
= 16864 1
* 117 83
* 117 69
* 132 16867
= 16868 1
* 117 14630
* 151 153
= 1 16871
spec 16492 70 16493
refl 413
law 16874
subst 16872 413 16870 16873 16875
= 16868 958
= 16867 1
* 17 153
= 1 16879
= 16879 1
= 16879 70
refl 14630
law 16883
subst 16882 70 4709 7945 16884
subst 16881 16101 15964 16122 16885
subst 16880 14630 15964 16886 16884
* 17 64
= 16462 1
* 1 69
= 16471 59
refl 16890
law 16892
subst 16891 69 9796 15869 16893
* 4709 5
spec 15721 5 15722
* 70 5
= 16483 4709
refl 16897
law 16899
subst 16898 70 4709 7945 16900
= 1 16483
spec 15704 5 15731
subst 16902 16897 16888 16903 16900
subst 16889 16897 16895 16901 16904
subst 16889 16895 16890 16896 16905
subst 16889 16890 15964 16894 16906
= 16867 316
refl 83
law 16909
subst 16908 59 64 15697 16910
subst 16878 16888 15964 16907 16911
subst 16878 15964 14630 16887 16912
refl 16866
law 16914
subst 16877 83 14630 16913 16915
subst 16869 16870 413 16876 16916
spec 15024 59 15027
subst 16865 16866 413 16917 16918
gen 16919
gen 16920
gen 16921
gen 16922
mp 418 16863 16923
intro 16924
* 17 1866
s 16926
= 8840 16927
imp 16928 89
all 16929
imp 16930 89
s 59
* 6 16932
= 16933 404
spec 16929 16932 2386
s 64
* 198 16936
* 1 1851
s 16938
= 16937 16939
* 6 5
s 16941
* 1820 16942
= 16943 1
+ 1851 16938
+ 1851 16945
+ 1851 16946
+ 1 16947
+ 1 16948
+ 1 16949
+ 51 16950
+ 51 16951
* 198 5090
s 16953
* 6 1101
s 16955
= 1 16956
= 16956 1
+ 16951 51
+ 402 403
+ 402 16960
+ 402 16961
+ 5 16962
+ 5 16963
+ 5 16964
+ 51 16965
+ 16966 51
= 16967 1
+ 16950 51
+ 51 16969
+ 16965 51
+ 51 16971
= 16972 294
= 16971 1
+ 51 16949
+ 1 16975
spec 15146 16949 15148
+ 16949 51
+ 1 16978
+ 16964 51
+ 5 16980
= 16981 8
= 16980 1
+ 51 16948
+ 1 16984
spec 15146 16948 15148
+ 16948 51
+ 1 16987
+ 16963 51
+ 5 16989
= 16990 8
= 16989 1
+ 51 16947
+ 1 16993
spec 15146 16947 15148
+ 16947 51
+ 1 16996
+ 16962 51
+ 5 16998
= 16999 8
= 16998 1
+ 51 16946
+ 1851 17002
+ 402 294
= 17004 5220
spec 5211 51 5212
spec 17005 16946 17006
+ 16946 51
+ 1851 17008
+ 16961 51
+ 402 17010
= 17011 1096
= 17010 1
+ 51 16945
+ 1851 17014
spec 17005 16945 17006
+ 16945 51
+ 1851 17017
+ 16960 51
+ 402 17019
= 17020 1096
= 17019 1
+ 51 16938
+ 1851 17023
spec 17005 16938 17006
+ 16938 51
+ 1851 17026
+ 403 51
+ 402 17028
= 17029 1096
+ 403 1
+ 1 403
= 17031 17032
spec 15 16938 2386
spec 17033 51 17034
refl 17027
law 17036
subst 17030 17026 17023 17035 17037
+ 16960 1
+ 402 17031
= 17039 17040
+ 1866 5
+ 17042 1
= 17043 5208
all 17044
spec 23 1851 2386
spec 17045 16938 17046
spec 17041 51 17047
subst 17022 17027 17024 17038 17048
subst 17022 17024 17014 17025 17049
refl 17018
law 17051
subst 17021 17017 17014 17050 17052
+ 16961 1
+ 402 17039
= 17054 17055
spec 17045 16945 17046
spec 17056 51 17057
subst 17013 17018 17015 17053 17058
subst 17013 17015 17002 17016 17059
refl 17009
law 17061
subst 17012 17008 17002 17060 17062
+ 16962 1
+ 402 17054
= 17064 17065
spec 17045 16946 17046
spec 17066 51 17067
subst 17001 17009 17003 17063 17068
subst 17001 17003 16993 17007 17069
refl 16997
law 17071
subst 17000 16996 16993 17070 17072
+ 16963 1
+ 5 17064
= 17074 17075
spec 22 16947 13695
spec 17076 51 17077
subst 16992 16997 16994 17073 17078
subst 16992 16994 16984 16995 17079
refl 16988
law 17081
subst 16991 16987 16984 17080 17082
+ 16964 1
+ 5 17074
= 17084 17085
spec 22 16948 13695
spec 17086 51 17087
subst 16983 16988 16985 17083 17088
subst 16983 16985 16975 16986 17089
refl 16979
law 17091
subst 16982 16978 16975 17090 17092
+ 16965 1
+ 5 17084
= 17094 17095
spec 22 16949 13695
spec 17096 51 17097
subst 16974 16979 16976 17093 17098
subst 16974 16976 16951 16977 17099
refl 16970
law 17101
subst 16973 16969 16951 17100 17102
+ 16966 1
+ 51 17094
= 17104 17105
spec 3944 16950 3945
spec 17106 51 17107
subst 16968 16970 16952 17103 17108
s 16951
= 1 16967
+ 16951 0
s 17112
+ 16966 0
s 17114
= 17115 198
add0 16951
law 17117
refl 17113
law 17119
subst 17116 17112 16951 17118 17120
addS 16951 0
law 17122
subst 16968 17113 17110 17121 17123
refl 16959
law 17125
subst 17111 16959 17110 17124 17126
= 16956 198
= 16955 1
* 294 5097
* 3940 4473
= 17131 1
+ 1 16946
+ 5097 17133
+ 5 16961
+ 4473 17135
= 17136 1
+ 5096 17133
+ 51 17138
+ 4472 17135
+ 51 17140
= 17141 294
= 17140 1
+ 5095 17133
+ 1 17144
+ 4471 17135
+ 5 17146
= 17147 8
= 17146 1
+ 1851 17133
+ 1 17150
+ 402 17135
+ 5 17152
= 17153 8
spec 5207 16946 5213
refl 17151
law 17156
subst 17154 17150 16948 17155 17157
+ 4471 1
= 17159 5206
spec 22 1851 13695
spec 17160 17133 17161
subst 17149 17151 16949 17158 17162
refl 17145
law 17164
subst 17148 17144 16949 17163 17165
+ 4472 1
+ 5 17159
= 17167 17168
spec 22 5095 13695
spec 17169 17133 17170
subst 17143 17145 16950 17166 17171
refl 17139
law 17173
subst 17142 17138 16950 17172 17174
+ 4473 1
+ 51 17167
= 17176 17177
spec 3944 5096 3945
spec 17178 17133 17179
subst 17137 17139 16951 17175 17180
* 51 5097
* 1 5097
+ 17182 17183
* 51 4473
* 5 4473
+ 17185 17186
= 17187 1
+ 5097 17183
+ 4473 17186
= 17190 17176
= 17186 1
* 1 5096
+ 52 17193
* 5 4472
+ 4496 17195
= 17196 1
+ 1 17193
+ 5 17195
= 17199 8
= 17195 1
* 1 5095
+ 1851 17202
* 5 4471
+ 402 17204
= 17205 1096
* 5 8
+ 402 59
= 17207 17208
spec 73 1 5121
spec 17209 1851 17210
refl 17203
law 17212
subst 17206 17202 16945 17211 17213
spec 17209 5095 17210
subst 17201 17203 16946 17214 17215
refl 17198
law 17217
subst 17200 17193 16946 17216 17218
+ 1 17195
= 17196 17220
refl 17194
law 17222
subst 17221 52 1 5114 17223
subst 17197 17198 17133 17219 17224
spec 5120 5096 5122
subst 17192 17194 17133 17225 17226
refl 17189
law 17228
subst 17191 17183 17133 17227 17229
+ 1 17186
= 17187 17231
= 17185 1
* 51 5096
+ 4117 17234
* 51 4472
+ 4117 17236
= 17237 1
+ 51 17234
+ 51 17236
= 17240 294
= 17236 1
* 51 5095
+ 55 17243
* 51 4471
+ 223 17245
= 17246 1
+ 1 17243
+ 5 17245
= 17249 8
= 17245 1
* 51 1851
+ 55 17252
* 51 402
+ 223 17254
= 17255 1
+ 1 17252
+ 5 17254
= 17258 8
spec 56 1851 2386
refl 17257
law 17261
subst 17259 17252 1851 17260 17262
+ 1 17254
= 17255 17264
refl 17253
law 17266
subst 17265 55 1 2576 17267
subst 17256 17257 5095 17263 17268
spec 4545 1 4546
spec 4544 1851 17270
subst 17251 17253 5095 17269 17271
refl 17248
law 17273
subst 17250 17243 5095 17272 17274
+ 1 17245
= 17246 17276
refl 17244
law 17278
subst 17277 55 1 2576 17279
subst 17247 17248 5096 17275 17280
spec 4544 5095 17270
subst 17242 17244 5096 17281 17282
refl 17239
law 17284
subst 17241 17234 5096 17283 17285
+ 1 17236
= 17237 17287
refl 17235
law 17289
subst 17288 4117 51 4144 17290
subst 17238 17239 5097 17286 17291
spec 4541 5096 4547
subst 17233 17235 5097 17292 17293
refl 17184
law 17295
subst 17232 17182 5097 17294 17296
subst 17188 17189 17134 17230 17297
spec 4559 5097 5149
subst 17132 17184 17134 17298 17299
subst 17132 17134 16951 17181 17300
* 294 5090
* 3940 1101
= 17303 4557
refl 17302
law 17305
subst 17304 5090 5097 5185 17306
* 1 1101
= 16955 17308
refl 16953
law 17310
subst 17309 198 294 5175 17311
subst 17129 17302 17130 17307 17312
subst 17129 17130 16951 17301 17313
refl 16954
law 17315
subst 17128 16953 16951 17314 17316
subst 16958 17110 16959 17127 17317
subst 16958 16959 16952 17109 17318
subst 16957 16954 16952 17319 17316
+ 51 5095
* 3997 17321
+ 51 3940
* 17323 4588
= 17324 1
+ 1 17133
+ 51 17326
+ 17321 17327
+ 5 17135
+ 51 17329
+ 4588 17330
= 17331 1
+ 5095 17327
+ 51 17333
+ 4471 17330
+ 51 17335
= 17336 294
= 17335 1
+ 1851 17327
+ 1 17339
+ 402 17330
+ 5 17341
= 17342 8
= 17341 1
+ 1851 17326
+ 51 17345
+ 402 17329
+ 51 17347
= 17348 294
= 17347 1
spec 5207 17133 5213
subst 17350 17151 16949 17158 17351
refl 17346
law 17353
subst 17349 17345 16949 17352 17354
spec 17005 17326 17006
subst 17344 17346 16975 17355 17356
refl 17340
law 17358
subst 17343 17339 16975 17357 17359
spec 17160 17327 17161
subst 17338 17340 16976 17360 17361
subst 17338 16976 16951 16977 17362
refl 17334
law 17364
subst 17337 17333 16951 17363 17365
+ 4588 1
+ 51 17159
= 17367 17368
spec 3944 5095 3945
spec 17369 17327 17370
subst 17332 17334 16952 17366 17371
* 51 17321
* 294 17321
+ 17373 17374
* 51 4588
* 3940 4588
+ 17376 17377
= 17378 1
+ 17321 17374
+ 4588 17377
= 17381 17367
= 17377 1
+ 1 16945
+ 17321 17384
+ 5 16960
+ 4588 17386
= 17387 1
+ 5095 17384
+ 51 17389
+ 4471 17386
+ 51 17391
= 17392 294
= 17391 1
+ 1851 17384
+ 1 17395
+ 402 17386
+ 5 17397
= 17398 8
spec 5207 16945 5213
refl 17396
law 17401
subst 17399 17395 17133 17400 17402
spec 17160 17384 17161
subst 17394 17396 17326 17403 17404
refl 17390
law 17406
subst 17393 17389 17326 17405 17407
spec 17369 17384 17370
subst 17388 17390 17327 17408 17409
* 1 17321
+ 17373 17411
* 5 4588
+ 17376 17413
= 17414 1
+ 17321 17411
+ 4588 17413
= 17417 17367
= 17413 1
+ 52 17202
+ 4496 17204
= 17421 1
+ 1 17202
+ 5 17204
= 17424 8
refl 17423
law 17426
subst 17425 17202 16945 17211 17427
+ 1 17204
= 17421 17429
refl 17420
law 17431
subst 17430 52 1 5114 17432
subst 17422 17423 17384 17428 17433
spec 5120 5095 5122
subst 17419 17420 17384 17434 17435
refl 17416
law 17437
subst 17418 17411 17384 17436 17438
+ 1 17413
= 17414 17440
= 17376 1
+ 4117 17243
+ 4117 17245
= 17444 1
+ 51 17243
+ 51 17245
= 17447 294
refl 17446
law 17449
subst 17448 17243 5095 17272 17450
= 17444 17276
refl 17443
law 17453
subst 17452 4117 51 4144 17454
subst 17445 17446 17321 17451 17455
spec 4541 5095 4547
subst 17442 17443 17321 17456 17457
refl 17412
law 17459
subst 17441 17373 17321 17458 17460
subst 17415 17416 17385 17439 17461
spec 4559 17321 5149
subst 17383 17412 17385 17462 17463
subst 17383 17385 17327 17410 17464
refl 17380
law 17466
subst 17382 17374 17327 17465 17467
+ 1 17377
= 17378 17469
refl 17375
law 17471
subst 17470 17373 17321 17458 17472
subst 17379 17380 17328 17468 17473
* 17323 1
+ 55 4557
= 17475 17476
spec 4560 294 4561
spec 17477 17321 17478
subst 17325 17375 17328 17474 17479
subst 17325 17328 16952 17372 17480
* 198 1
s 17482
* 3997 17483
* 17323 16942
= 17485 17475
= 16942 1
+ 5095 51
= 4599 1
+ 1 5187
spec 15146 1851 15148
+ 1 5228
= 4609 8
refl 17492
law 17494
subst 17493 5228 5187 5229 17495
spec 17160 51 17161
subst 17489 17492 17490 17496 17497
subst 17489 17490 17321 17491 17498
s 5095
= 1 4599
+ 5095 0
s 17502
+ 4471 0
s 17504
= 17505 198
add0 5095
law 17507
refl 17503
law 17509
subst 17506 17502 5095 17508 17510
addS 5095 0
law 17512
subst 17489 17503 17500 17511 17513
refl 17488
law 17515
subst 17501 17488 17500 17514 17516
= 16942 198
= 16941 1
* 294 1
* 3940 5
= 17521 1
+ 55 1851
+ 223 402
= 17524 5112
refl 17523
law 17526
subst 17525 55 1 2576 17527
spec 4559 1 5149
subst 17522 17523 5095 17528 17529
= 16941 64
refl 17482
law 17532
subst 17531 198 294 5175 17533
subst 17519 17520 5095 17530 17534
refl 17483
law 17536
subst 17518 17482 5095 17535 17537
subst 17487 17500 17488 17517 17538
subst 17487 17488 17321 17499 17539
refl 17484
law 17541
subst 17486 17483 17321 17540 17542
* 1 16942
= 16943 17544
s 198
= 1820 1
+ 294 51
+ 3940 51
= 17549 1
+ 51 4030
+ 51 4400
= 17552 294
refl 17551
law 17554
subst 17553 4030 294 5157 17555
spec 3943 51 5103
subst 17550 17551 3997 17556 17557
s 294
= 1 17549
+ 294 0
s 17561
+ 3940 0
s 17563
= 17564 198
add0 294
law 17566
refl 17562
law 17568
subst 17565 17561 294 17567 17569
addS 294 0
law 17571
subst 17550 17562 17559 17570 17572
refl 17548
law 17574
subst 17560 17548 17559 17573 17575
= 1820 198
refl 17546
law 17578
subst 17577 198 294 5175 17579
subst 17547 17559 17548 17576 17580
subst 17547 17548 3997 17558 17581
* 17546 17483
refl 17583
law 17584
subst 17545 17546 3997 17582 17585
subst 16944 17484 17322 17543 17586
subst 16944 17322 16952 17481 17587
subst 16944 16952 16954 17320 17588
subst 16940 198 5 9101 17589
mp 16934 16935 17590
intro 17591
mp 16931 2386 17592
intro 17593
gen 17594
mp 201 9094 17595
intro 17596
dne 17597
intro 17598
gen 17599
mp 410 16925 17600
intro 17601
spec 203 1 2386
mp 197 17603 8369
intro 17604
gen 17605
mp 401 17602 17606
intro 17607
imp 388 89
all 17609
= 12390 17
imp 17611 89
all 17612
imp 17613 89
imp 17614 89
imp 678 17615
imp 17616 89
imp 17617 89
all 17618
imp 17619 89
* 198 5
spec 378 17621 2386
spec 17620 17 17622
imp 686 89
all 17624
imp 17625 89
spec 17624 1 2386
imp 12397 686
* 443 1
+ 17629 5
= 17630 574
imp 17631 89
all 17632
imp 17633 89
imp 17634 89
imp 10178 17635
imp 17636 89
imp 17637 10187
all 17638
= 381 581
imp 17640 89
all 17641
imp 17642 89
imp 17643 89
imp 247 17644
imp 17645 89
= 581 249
imp 17647 89
all 17648
imp 17649 89
imp 17650 89
imp 247 17651
imp 17652 89
imp 17646 17653
all 17654
all 17655
spec 392 117 2386
spec 17656 17 17657
spec 17639 5 17658
spec 17628 1 17659
mp 388 17660 2386
mp 256 17627 17661
intro 17662
mp 17626 2386 17663
intro 17664
gen 17665
mp 17610 17623 17666
intro 17667
dne 17668
gen 17669
gen 17670
gen 17671
mp 399 17608 17672
intro 17673
mp 387 2386 12536
intro 17675
dne 17676
mp 247 2386 17677
mp 385 2386 2386
intro 17679
intro 17680
mp 387 2386 17681
intro 17682
dne 17683
spec 526 1 2386
= 1 12549
subst 17686 381 132 2386 12557
subst 6193 381 249 12558 17687
mp 250 17685 17688
intro 17689
mp 528 2386 17690
intro 17691
gen 17692
mp 384 17684 17693
intro 17694
dne 17695
mp 253 17678 17696
intro 17697
intro 17698
gen 17699
gen 17700
gen 17701
gen 17702
mp 393 17674 17703
intro 17704
= 367 173
imp 17706 89
all 17707
imp 17708 89
imp 17709 89
imp 365 17710
imp 17711 89
imp 17712 89
all 17713
imp 17714 89
imp 377 17715
all 17716
= 9106 0
imp 17718 89
all 17719
imp 17720 89
imp 17721 89
imp 9105 17722
imp 17723 89
imp 17724 89
all 17725
imp 17726 89
ind 377
+ 58 0
= 17729 0
imp 17730 89
all 17731
imp 17732 89
imp 17733 89
imp 298 17734
imp 17735 89
spec 17725 0 2386
mp 298 2386 5468
* 198 0
+ 17739 0
= 17740 0
spec 17731 0 2386
* 6 0
+ 17743 0
= 17744 1
mul0 198
law 17746
add0 17739
law 17748
subst 17745 17739 0 17747 17749
mp 17741 17742 17750
intro 17751
mp 17733 17738 17752
intro 17753
mp 17736 17737 17754
intro 17755
mp 17727 17728 17756
+ 633 5
= 17758 361
imp 17759 89
all 17760
imp 17761 89
imp 17762 89
imp 9121 17763
imp 17764 89
imp 17765 89
all 17766
imp 17767 89
mp 371 2386 2386
intro 17769
intro 17770
mp 373 2386 17771
intro 17772
dne 17773
+ 12589 5
= 17775 623
imp 17776 89
all 17777
imp 17778 89
imp 17779 89
imp 9136 17780
imp 17781 89
imp 17782 89
all 17783
imp 17784 89
= 6 361
imp 17786 89
= 5554 623
imp 17788 89
all 17789
imp 17790 89
+ 633 173
= 17792 361
imp 17793 89
all 17794
imp 17795 89
imp 17796 89
imp 17791 17797
imp 17798 89
spec 17783 6 2386
imp 900 89
= 10406 5
imp 17802 89
all 17803
imp 17804 89
imp 17801 17805
imp 3431 17806
spec 215 6 2386
spec 17807 361 17808
mp 11734 17809 2386
mp 17787 17810 2386
mp 17791 2386 17811
+ 366 6
= 17813 173
spec 17794 1 2386
+ 630 173
= 17816 1
s 367
s 12579
= 17819 198
refl 17818
law 17821
subst 17820 367 17 2386 17822
addS 366 5
law 17824
subst 17817 17818 173 17823 17825
mp 17814 17815 17826
intro 17827
mp 17796 17812 17828
intro 17829
mp 17799 17800 17830
intro 17831
mp 17785 2386 17832
intro 17833
+ 633 0
= 17835 361
imp 17836 89
all 17837
imp 17838 89
imp 17839 89
imp 8771 17840
imp 17841 89
spec 17783 0 2386
spec 298 117 2386
mp 8771 2386 17844
* 361 198
+ 17846 0
= 17847 173
spec 17837 198 2386
+ 12999 0
= 17850 1
+ 366 361
= 12844 1
+ 64 1
+ 64 173
= 17854 17855
= 1 623
= 1 173
refl 6
law 17859
subst 17858 6 361 2386 17860
refl 361
law 17862
subst 17857 361 6 17861 17863
+ 58 6
refl 17865
law 17866
subst 17856 6 361 17864 17867
subst 17853 17813 173 17826 17868
mulS 361 1
law 17870
add0 17846
law 17872
subst 17851 17846 17852 17871 17873
subst 17851 17852 173 17869 17874
mp 17848 17849 17875
intro 17876
mp 17839 17845 17877
intro 17878
mp 17842 17843 17879
intro 17880
mp 17785 2386 17881
intro 17882
mp 17787 17834 17883
intro 17884
dne 17885
mp 17785 2386 17886
intro 17887
gen 17888
mp 370 17774 17889
intro 17890
dne 17891
intro 17892
mp 373 2386 12735
intro 17894
dne 17895
mp 365 17893 17896
mp 17768 2386 17897
intro 17898
gen 17899
mp 376 2386 17900
intro 17901
dne 17902
intro 17903
gen 17904
mp 17717 17757 17905
gen 17906
mp 379 17705 17907
intro 17908
= 8 361
imp 17910 89
all 17911
imp 17912 89
imp 17913 346
imp 307 17914
all 17915
imp 17916 350
imp 17917 89
imp 17918 89
imp 307 17919
imp 17920 89
imp 17921 89
all 17922
imp 17923 89
imp 358 17924
all 17925
imp 1411 346
imp 307 17927
all 17928
imp 17929 205
imp 17930 89
imp 17931 89
imp 307 17932
imp 17933 89
imp 17934 89
all 17935
imp 17936 89
ind 358
= 59 173
imp 17939 89
all 17940
imp 17941 89
imp 1411 17942
imp 307 17943
all 17944
imp 107 89
imp 17945 17946
imp 17947 89
imp 17948 89
imp 298 17949
imp 17950 89
spec 17935 198 2386
spec 186 0 2386
spec 8394 1 8395
spec 8393 0 17954
mp 307 17955 2386
mp 1411 17956 2386
mp 1972 17953 17957
intro 17958
dne 17959
intro 17960
intro 17961
gen 17962
mp 17945 2386 17963
mp 107 17964 12372
intro 17965
mp 17948 17738 17966
intro 17967
mp 17951 17952 17968
intro 17969
mp 17937 17938 17970
= 8 623
imp 17972 89
all 17973
imp 17974 89
imp 17975 346
imp 307 17976
all 17977
imp 697 89
imp 17978 17979
imp 17980 89
imp 17981 89
imp 307 17982
imp 17983 89
imp 17984 89
all 17985
imp 17986 89
* 5 173
= 294 17988
imp 17989 89
all 17990
imp 17991 89
* 17 361
= 59 17993
imp 17994 89
all 17995
imp 17996 89
imp 17913 17997
imp 307 17998
all 17999
= 118 17988
imp 18001 89
all 18002
imp 18003 89
imp 18004 89
imp 18000 18005
imp 18006 89
imp 18007 89
imp 17992 18008
imp 18009 89
spec 17985 5179 2386
spec 314 1 2386
spec 313 6 18012
mp 307 18013 2386
spec 298 5 2386
mp 8389 18014 18015
mp 17992 2386 18016
imp 17858 89
= 70 153
imp 18019 89
all 18020
imp 18021 89
imp 1783 18022
spec 327 1 2386
spec 326 5 18024
spec 18023 173 18025
imp 426 478
imp 307 18027
spec 18028 1 2386
mp 307 18029 2386
spec 329 17 15490
spec 214 173 13092
mp 17913 18032 2386
mp 18018 18033 2386
mp 365 18031 18034
mp 342 18030 18035
mp 346 18026 18036
mp 17997 2386 18037
intro 18038
= 64 17988
spec 17995 5 2386
= 4709 17993
subst 1918 1 173 2386 2712
= 366 4946
spec 66 173 2386
spec 18044 5 18045
subst 18042 173 1 18043 18046
mp 18040 18041 18047
intro 18048
mp 17997 2386 18049
intro 18050
mp 18018 18039 18051
intro 18052
dne 18053
intro 18054
intro 18055
gen 18056
mp 18000 2386 18057
= 8 17988
imp 18059 89
all 18060
imp 18061 89
spec 8227 1 8228
spec 7566 5179 18063
mp 126 18064 2386
spec 337 1 2386
spec 336 6 18066
mp 8389 18067 18015
mp 18062 18065 18068
mp 18004 18058 18069
intro 18070
mp 18007 18017 18071
intro 18072
mp 18010 18011 18073
intro 18074
intro 18075
mp 126 2386 2386
intro 18077
intro 18078
mp 351 2386 18079
intro 18080
dne 18081
mp 126 18076 18082
intro 18083
mp 349 2386 2386
intro 18085
intro 18086
mp 351 2386 18087
intro 18088
dne 18089
mp 349 18084 18090
intro 18091
mp 352 2386 2386
intro 18093
intro 18094
mp 354 2386 18095
intro 18096
dne 18097
mp 352 18092 18098
intro 18099
mp 354 2386 11695
intro 18101
dne 18102
mp 307 18100 18103
intro 18104
mp 355 18105 2386
mp 17987 2386 18106
intro 18107
gen 18108
mp 357 2386 18109
intro 18110
dne 18111
intro 18112
gen 18113
mp 17926 17971 18114
gen 18115
mp 360 17909 18116
intro 18117
+ 4498 1
= 18119 69
imp 18120 89
all 18121
imp 18122 89
= 25 4498
imp 18124 89
all 18125
imp 18126 89
= 118 4888
imp 18128 89
all 18129
imp 18130 89
+ 4888 1
= 18132 5
imp 18133 89
all 18134
imp 18135 89
imp 18136 126
imp 18131 18137
spec 7567 4496 7568
spec 18138 59 18139
= 5 4496
spec 4804 4496 4805
= 1 4498
refl 4496
law 18144
subst 18143 4496 5 4502 18145
mp 18141 18142 18146
mp 18127 18140 18147
= 18132 153
imp 18149 89
all 18150
imp 18151 89
imp 307 18152
imp 7623 18153
= 152 997
imp 18155 89
all 18156
imp 18157 89
imp 113 18158
imp 7627 18159
all 18160
= 8505 153
imp 18162 89
all 18163
imp 18164 89
imp 113 18165
imp 8808 18166
all 18167
all 18168
spec 162 5 2386
spec 18169 5 18170
spec 18161 51 18171
spec 18154 1 18172
mp 11726 18173 11728
mp 307 18174 2386
mp 18123 18148 18175
intro 18176
gen 18177
gen 18178
mp 338 18118 18179
intro 18180
+ 1932 1
= 18182 4400
imp 18183 89
all 18184
imp 18185 89
= 8047 18
imp 18187 89
all 18188
imp 18189 89
imp 18190 7564
all 18191
spec 171 5 2386
spec 18192 1 18193
spec 169 51 18194
= 174 4400
imp 18196 89
all 18197
imp 18198 89
= 18182 173
imp 18200 89
all 18201
imp 18202 89
+ 3927 1
= 18204 361
imp 18205 89
all 18206
imp 18207 89
= 18204 5
imp 18209 89
all 18210
imp 18211 89
imp 3431 18212
imp 18208 18213
+ 13897 1
= 18215 17
imp 18216 89
all 18217
imp 18218 89
= 18215 5
imp 18220 89
all 18221
imp 18222 89
imp 113 18223
imp 18219 18224
all 18225
spec 130 4400 2386
spec 18226 6 18227
spec 18214 4030 18228
= 4400 6
imp 16198 18212
spec 115 4400 2386
spec 18231 6 18232
subst 17858 6 3940 16209 17860
subst 16198 3940 6 18234 4571
mp 18230 18233 18235
mp 18203 18229 18236
= 7 4400
imp 18238 89
all 18239
imp 18240 89
imp 191 3431
imp 8824 18242
spec 3444 198 3445
spec 18243 4030 18244
mp 178 18245 2386
= 198 4030
imp 899 191
spec 115 198 2386
spec 18248 4030 18249
subst 5158 4030 294 5157 5173
subst 899 294 4030 18251 5175
mp 18247 18250 18252
mp 18241 18246 18253
mp 18199 18237 18254
mp 18186 18195 18255
intro 18256
gen 18257
gen 18258
mp 331 18181 18259
intro 18260
= 958 411
imp 18262 89
all 18263
imp 18264 89
* 117 64
= 18266 69
spec 18263 64 2386
* 132 9796
= 18269 1
* 316 5
* 997 17
= 18272 4709
refl 18271
law 18274
subst 18273 316 17 2386 18275
= 1 18272
spec 15025 1 15026
spec 14560 5 18278
subst 18277 18271 18266 18279 18275
subst 18270 18271 69 18276 18280
mp 18267 18268 18281
intro 18282
mp 18265 2386 18283
intro 18284
gen 18285
mp 319 2386 18286
intro 18287
dne 18288
intro 18289
gen 18290
gen 18291
gen 18292
mp 328 18261 18293
intro 18294
= 4123 69
imp 18296 89
all 18297
imp 18298 89
= 294 4117
imp 18300 89
all 18301
imp 18302 89
= 4123 5
imp 18304 89
all 18305
imp 18306 89
imp 18307 307
imp 18303 18308
spec 8394 4117 8395
spec 18309 59 18310
= 51 4117
= 51 1
imp 18313 307
spec 115 51 2386
spec 18314 4117 18315
= 1 4117
refl 4117
law 18318
subst 18317 4117 51 4144 18319
mp 18312 18316 18320
mp 18303 18311 18321
= 4123 153
imp 18323 89
all 18324
imp 18325 89
imp 307 18326
imp 555 18327
= 13290 997
imp 18329 89
all 18330
imp 18331 89
imp 113 18332
imp 422 18333
all 18334
spec 13305 5 13306
spec 18335 51 18336
spec 18328 1 18337
mp 303 18338 2386
mp 307 18339 2386
mp 18299 18322 18340
intro 18341
intro 18342
gen 18343
gen 18344
mp 315 18295 18345
intro 18346
gen 8401
mp 299 18347 18348
intro 18349
= 51 230
imp 18351 89
all 18352
imp 18353 89
imp 18354 89
imp 228 18355
imp 18356 89
= 51 249
imp 18358 89
all 18359
imp 18360 89
imp 18361 89
imp 247 18362
imp 18363 89
s 1164
+ 18365 1
= 18366 263
imp 18367 89
all 18368
imp 18369 89
+ 268 1164
= 51 18371
imp 18372 89
all 18373
imp 18374 89
imp 18375 89
imp 18370 18376
imp 18377 89
imp 18364 18378
imp 241 18379
all 18380
all 18381
imp 18357 89
imp 18382 18383
imp 18384 89
imp 18385 89
imp 18357 18386
imp 18387 89
imp 18388 89
all 18389
imp 18390 89
spec 290 51 2386
s 4117
= 222 18393
imp 18394 89
all 18395
imp 18396 89
* 1 18393
+ 18398 51
= 51 18399
imp 18400 89
all 18401
imp 18402 89
imp 18403 89
imp 18397 18404
imp 18405 89
* 173 51
s 18407
= 7 18408
imp 18409 89
all 18410
imp 18411 89
* 1 18408
+ 18413 5
= 51 18414
imp 18415 89
all 18416
imp 18417 89
imp 18418 89
imp 18412 18419
imp 18420 89
s 9714
+ 18422 1
* 261 51
s 18424
= 18423 18425
imp 18426 89
all 18427
imp 18428 89
* 1 18425
+ 18430 9714
= 51 18431
imp 18432 89
all 18433
imp 18434 89
imp 18435 89
imp 18429 18436
imp 18437 89
imp 18421 18438
imp 241 18439
all 18440
all 18441
imp 18406 89
imp 18442 18443
imp 18444 89
imp 18445 89
imp 18406 18446
imp 18447 89
spec 18389 51 2386
+ 221 0
= 18450 18393
spec 18395 0 2386
= 18450 1
= 1 18393
= 18393 1
= 18393 198
refl 18393
law 18457
subst 18456 4117 51 4144 18458
subst 18455 221 3994 4017 18459
subst 18454 18393 3994 18460 18458
+ 3994 0
add0 3994
law 18463
= 18450 4142
refl 18450
law 18466
subst 18465 221 3994 4017 18467
subst 18453 18462 3994 18464 18468
subst 18453 3994 18393 18461 18469
mp 18451 18452 18470
intro 18471
mp 18397 2386 18472
* 0 18393
+ 18474 51
= 51 18475
spec 18401 0 2386
= 1 18475
= 18475 1
= 18475 4030
= 18474 1
* 0 3994
spec 49 3994 2386
= 18474 48
refl 18474
law 18485
subst 18484 18393 3994 18460 18486
subst 18481 18482 0 18483 18487
refl 18475
law 18489
subst 18480 18474 0 18488 18490
subst 18479 4028 51 4029 18491
subst 18478 18475 51 18492 18490
mp 18476 18477 18493
intro 18494
mp 18403 18473 18495
intro 18496
mp 18406 2386 18497
mp 18442 2386 11785
mp 18406 18499 18497
intro 18500
mp 18445 18498 18501
intro 18502
mp 18448 18449 18503
intro 18504
mp 18391 18392 18505
intro 18506
gen 18507
mp 293 18350 18508
intro 18509
spec 3444 1 3445
spec 7474 5 18511
spec 10686 1 10687
mp 113 18513 2386
mp 192 18514 2386
mp 191 18512 18515
mp 209 18516 2386
mp 7499 7500 18517
intro 18518
dne 18519
intro 18520
intro 18521
gen 18522
gen 18523
mp 220 18510 18524
intro 18525
mp 197 17603 2386
spec 5405 1 2386
+ 623 5
= 18529 1
= 1 138
refl 140
law 18532
subst 18531 140 17 2386 18533
subst 1514 17 140 18534 3059
= 18529 133
+ 51 3930
+ 117 198
+ 132 6
= 1 18539
= 18539 1
+ 117 294
+ 132 3940
= 18543 1
+ 51 7632
= 18545 294
spec 7344 1 7345
refl 3938
law 18548
subst 18546 118 3930 18547 18549
+ 132 294
+ 51 133
= 18551 18552
spec 14119 51 14120
spec 18553 1 18554
subst 18544 3938 18537 18550 18555
= 18539 133
refl 18538
law 18558
subst 18557 198 294 5175 18559
subst 18541 18542 18537 18556 18560
subst 18540 18538 18537 18561 18559
+ 13873 5
= 18563 1
+ 13873 1
= 18565 18552
spec 3944 117 3945
spec 18566 1 18567
subst 18564 3938 18537 18550 18568
= 18529 13
refl 727
law 18571
subst 18570 361 3923 14690 18572
subst 18530 3937 18537 18569 18573
subst 18530 18537 18538 18562 18574
subst 18536 198 5 9101 18575
subst 18530 140 17 18535 18576
mp 7469 18528 18577
intro 18578
mp 5407 2386 18579
intro 18580
gen 18581
mp 201 18527 18582
intro 18583
dne 18584
mp 7472 2386 18585
intro 18586
= 117 118
subst 18588 0 1 7748 7754
subst 4231 25 5 2386 18589
mp 37 2386 18590
intro 18591
dne 18592
mp 7472 2386 18593
intro 18594
mp 197 18587 18595
intro 18596
dne 18597
mp 7472 2386 18598
intro 18599
gen 18600
mp 112 2386 18601
intro 18602
dne 18603
intro 18604
intro 18605
gen 18606
gen 18607
mp 216 18526 18608
intro 18609
= 8 173
imp 18611 89
all 18612
imp 18613 89
imp 1862 18614
all 18615
imp 211 18616
all 18617
imp 102 89
imp 18619 1411
all 18620
ind 211
mp 102 2386 8239
intro 18623
dne 18624
intro 18625
gen 18626
mp 18621 18622 18627
= 25 361
imp 18629 89
all 18630
imp 18631 89
spec 180 1 2386
spec 179 17 18633
imp 17979 426
spec 18635 1 2386
spec 4456 1 4457
mp 126 18637 2386
subst 3441 198 5 9101 18638
mp 7472 2386 18639
intro 18640
mp 350 18636 18641
mp 342 18634 18642
subst 17975 198 5 9101 18643
mp 18632 2386 18644
intro 18645
gen 18646
mp 201 18527 18647
intro 18648
dne 18649
mp 18614 2386 18650
intro 18651
spec 102 6 2386
subst 17913 0 1 7748 18653
mp 18614 2386 18654
intro 18655
mp 197 18652 18656
intro 18657
dne 18658
intro 18659
gen 18660
intro 18661
gen 18662
mp 18618 18628 18663
mp 212 18610 18664
intro 18665
imp 5462 89
= 6 198
imp 18668 89
all 18669
imp 18670 89
imp 18667 18671
imp 203 18672
all 18673
imp 1967 89
imp 5463 89
all 18676
imp 18677 89
imp 18675 18678
ind 203
mp 1967 2386 4345
intro 18681
dne 18682
intro 18683
mp 18679 18680 18684
= 198 198
spec 18669 1 2386
mp 18686 18687 5472
intro 18688
intro 18689
intro 18690
gen 18691
mp 18674 18685 18692
mp 204 18666 18693
intro 18694
mp 191 18512 2386
spec 115 1 2386
spec 114 5 18697
mp 1918 18698 6827
mp 209 18696 18699
mp 7499 7500 18700
intro 18701
intro 18702
gen 18703
gen 18704
mp 195 18695 18705
intro 18706
nz 1
law 18708
+ 5 198
= 18710 5161
+ 1 6
= 18712 4142
= 6 0
imp 18713 18714
+ 1 173
= 18716 13
= 173 5
imp 18717 18718
all 18719
spec 46 198 2386
spec 18720 0 18721
spec 18715 5 18722
+ 17 6
= 18724 1
subst 16186 5 5161 7856 2386
+ 17 3940
= 18727 1
spec 4591 1 4597
subst 18728 3942 16183 16193 18729
= 18724 25
refl 18710
law 18732
subst 18731 198 294 5175 18733
subst 18725 15145 16183 18730 18734
subst 18725 16183 7 16214 18735
subst 18725 7 5161 18726 18736
mp 18711 18723 18737
mp 5462 18709 18738
mp 89 2386 18739
intro 18740
gen 18741
mp 184 2386 18742
intro 18743
dne 18744
intro 18745
gen 18746
mp 187 18707 18747
intro 18748
spec 8822 1 2386
+ 361 5
= 18751 198
subst 937 5 25 7727 6826
= 18751 1
+ 51 42
s 25
s 140
= 1 18757
= 18757 1
+ 42 51
+ 1628 51
= 18761 1
+ 1 3918
spec 15146 17 15148
+ 1 1932
+ 5 3927
= 18766 8
refl 18765
law 18768
subst 18767 1932 3918 3933 18769
= 7501 4593
spec 22 17 13695
spec 18771 51 18772
subst 18762 18765 18763 18770 18773
subst 18762 18763 18755 18764 18774
s 42
= 1 18761
+ 42 0
s 18778
+ 1628 0
s 18780
= 18781 198
add0 42
law 18783
refl 18779
law 18785
subst 18782 18778 42 18784 18786
addS 42 0
law 18788
subst 18762 18779 18776 18787 18789
refl 18760
law 18791
subst 18777 18760 18776 18790 18792
= 18757 198
refl 18756
law 18795
subst 18794 25 42 7056 18796
subst 18759 18776 18760 18793 18797
subst 18759 18760 18755 18775 18798
subst 18758 18756 18755 18799 18796
+ 3923 5
= 18801 1
+ 51 140
= 18803 294
refl 4481
law 18805
subst 18804 25 42 7056 18806
spec 3939 1 3946
subst 18802 4481 18755 18807 18808
= 18751 13
refl 174
law 18811
subst 18810 173 3918 3987 18812
subst 18754 4480 18755 18809 18813
subst 18754 18755 18756 18800 18814
subst 18752 25 5 18753 18815
mp 175 18750 18816
intro 18817
mp 8824 2386 18818
intro 18819
gen 18820
mp 112 2386 18821
intro 18822
dne 18823
intro 18824
gen 18825
gen 18826
mp 181 18749 18827
intro 18828
spec 135 1 2386
+ 118 5
= 18831 18
= 8047 118
= 7632 117
imp 18833 18834
= 7644 8
= 7643 5
imp 18836 18837
all 18838
spec 40 118 2386
spec 18839 17 18840
spec 18835 5 18841
+ 7632 17
= 18843 1
+ 1 1628
+ 138 5
= 1 18846
= 18846 1
+ 1567 5
= 18849 1
+ 5 3930
spec 32 117 13983
+ 17 7632
= 18853 25
refl 4593
law 18855
subst 18854 118 3930 18547 18856
+ 17 133
= 7510 18858
spec 4623 117 4624
spec 18859 1 18860
subst 18850 4593 18851 18857 18861
subst 18850 18851 18845 18852 18862
= 18846 13
refl 164
law 18865
subst 18864 140 1628 7346 18866
subst 18848 7501 18845 18863 18867
subst 18847 164 18845 18868 18866
+ 3930 5
+ 7393 17
= 18871 1
+ 1 140
+ 5 138
= 18874 8
refl 18873
law 18876
subst 18875 140 1628 7346 18877
+ 7393 1
= 18879 8030
spec 22 117 13695
spec 18880 5 18881
subst 18872 18873 18845 18878 18882
= 18843 42
refl 18831
law 18885
subst 18884 118 3930 18547 18886
subst 18844 18870 18845 18883 18887
subst 18844 18845 164 18869 18888
subst 18844 164 18 2386 18889
mp 18832 18842 18890
mp 119 18830 18891
intro 18892
mp 137 2386 18893
intro 18894
gen 18895
mp 167 2386 18896
intro 18897
dne 18898
intro 18899
gen 18900
gen 18901
gen 18902
mp 172 18829 18903
intro 18904
* 257 117
+ 18906 1
= 18907 151
imp 18908 89
all 18909
imp 18910 89
* 574 132
+ 18912 1
= 18913 18906
imp 18914 89
all 18915
imp 18916 89
+ 9714 958
+ 18906 18918
= 18919 151
spec 18915 18918 2386
+ 10213 64
+ 18912 18922
= 18923 2199
= 1 7656
refl 537
law 18926
subst 18925 537 132 2386 18927
subst 5526 132 537 18928 5590
* 7656 5
+ 10213 18930
+ 18912 18931
* 7656 1
= 18932 18933
= 1 7632
refl 118
law 18936
subst 18935 118 17 2386 18937
subst 1514 17 118 18938 3059
= 18932 1
+ 9714 859
+ 2833 18941
+ 64 18942
* 537 118
* 7656 7632
= 1 18945
= 18945 1
* 7400 3930
+ 17 574
* 18949 7393
= 18950 1
+ 64 9714
+ 2833 859
+ 18952 18953
+ 9796 10213
+ 1231 10121
+ 18955 18956
= 18957 1
+ 9714 18953
+ 64 18959
+ 10213 18956
+ 9796 18961
= 18962 9935
+ 10213 8025
+ 1231 15641
= 18964 18965
spec 16619 2833 16620
spec 18966 859 18967
refl 18960
law 18969
subst 18963 18959 18942 18968 18970
+ 18955 1
+ 9796 15641
= 18972 18973
spec 14473 9714 14474
spec 18974 18953 18975
subst 18958 18960 18943 18971 18976
* 5 3930
* 257 3930
+ 18978 18979
* 17 7393
* 574 7393
+ 18981 18982
= 18983 1
+ 18952 18979
+ 18955 18982
= 18986 18972
= 18982 1
+ 1069 18906
+ 1725 18912
= 18990 1
+ 2833 18906
+ 1231 18912
= 18993 8025
spec 8056 117 8057
refl 18992
law 18996
subst 18994 18906 859 18995 18997
+ 1 18912
= 18990 18999
refl 18989
law 19001
subst 19000 1069 2833 8058 19002
subst 18991 18992 18953 18998 19003
* 574 8
+ 1725 1074
= 19005 19006
spec 9647 1 9648
spec 19007 117 19008
subst 18988 18989 18953 19004 19009
refl 18985
law 19011
subst 18987 18979 18953 19010 19012
+ 1 18982
= 18983 19014
= 18981 1
+ 59 9714
+ 69 10213
= 19018 16458
refl 19017
law 19020
subst 19019 59 64 15697 19021
spec 4512 1 4513
spec 72 117 19023
subst 19016 19017 18952 19022 19024
refl 18980
law 19026
subst 19015 18978 18952 19025 19027
subst 18984 18985 18954 19013 19028
* 18949 1
+ 70 1074
= 19030 19031
* 140 1
+ 316 59
= 19033 19034
all 19035
spec 80 5 2386
spec 19036 257 19037
spec 19032 3930 19038
subst 18951 18980 18954 19029 19039
subst 18951 18954 18943 18977 19040
* 7400 118
* 18949 7632
= 19043 19030
refl 19042
law 19045
subst 19044 118 3930 18547 19046
* 1 7632
= 18945 19048
spec 7125 5 7126
refl 18944
law 19051
subst 19049 537 7400 19050 19052
subst 18947 19042 18948 19047 19053
subst 18947 18948 18943 19041 19054
subst 18946 18944 18943 19055 19052
+ 2833 9714
+ 64 19057
+ 859 19058
+ 1231 10213
+ 9796 19060
+ 10121 19061
= 19062 1
+ 859 19057
+ 64 19064
+ 10121 19060
+ 9796 19066
= 19067 9935
= 19066 1
+ 859 9714
+ 2833 19070
+ 10121 10213
+ 1231 19072
= 19073 8025
+ 10121 1
+ 1 10121
= 19075 19076
spec 15 859 2386
spec 19077 9714 19078
refl 19071
law 19080
subst 19074 19070 18941 19079 19081
+ 10121 8025
+ 1231 19075
= 19083 19084
+ 10148 8
+ 10148 1
+ 5 19087
= 19086 19088
all 19089
spec 34 859 2386
spec 19090 2833 19091
spec 19085 9714 19092
subst 19069 19071 18942 19082 19093
refl 19065
law 19095
subst 19068 19064 18942 19094 19096
+ 10121 9935
+ 9796 19075
= 19098 19099
spec 19090 64 19091
spec 19100 19057 19101
subst 19063 19065 18943 19097 19102
* 537 1
+ 9714 19104
+ 859 19105
+ 10121 18931
= 19107 19075
= 18931 1
+ 64 2833
+ 9714 19110
+ 9796 1231
+ 10213 19112
= 19113 1
+ 9714 2833
+ 64 19115
+ 10213 1231
+ 9796 19117
= 19118 9935
spec 16459 2833 16460
refl 19116
law 19121
subst 19119 19115 19057 19120 19122
+ 10213 9935
= 19124 18973
spec 16619 64 16620
spec 19125 2833 19126
subst 19114 19116 19058 19123 19127
= 18931 15641
= 18930 1
* 7400 1
* 18949 5
= 19132 1
+ 59 1069
+ 69 1725
= 19135 1
+ 64 1069
+ 9796 1725
= 19138 9935
refl 19137
law 19140
subst 19139 1069 2833 8058 19141
= 19135 9616
refl 19134
law 19144
subst 19143 59 64 15697 19145
subst 19136 19137 19110 19142 19146
spec 19032 1 19038
subst 19133 19134 19110 19147 19148
= 18930 64
refl 19104
law 19151
subst 19150 537 7400 19050 19152
subst 19130 19131 19110 19149 19153
refl 19105
law 19155
subst 19129 19104 19110 19154 19156
subst 19109 19111 19058 19128 19157
refl 19106
law 19159
subst 19108 19105 19058 19158 19160
+ 1 18931
= 18932 19162
+ 18906 19105
refl 19164
law 19165
subst 19163 18906 859 18995 19166
subst 18940 19106 19059 19161 19167
subst 18940 19059 18943 19103 19168
subst 18940 18943 18944 19056 19169
subst 18934 118 17 18939 19170
subst 18924 537 132 18929 19171
mp 18920 18921 19172
intro 19173
mp 18917 2386 19174
intro 19175
gen 19176
mp 121 2386 19177
intro 19178
dne 19179
mp 18911 2386 19180
intro 19181
gen 19182
mp 136 2386 19183
intro 19184
dne 19185
intro 19186
intro 19187
gen 19188
gen 19189
gen 19190
gen 19191
mp 163 18905 19192
intro 19193
+ 257 117
+ 19195 1
= 19196 138
imp 19197 89
all 19198
imp 19199 89
+ 574 132
+ 19201 1
= 19202 19195
imp 19203 89
all 19204
imp 19205 89
+ 19195 8
= 19207 138
spec 19204 8 2386
+ 19201 18
= 19210 3930
= 19210 7657
= 19210 1
+ 5 7980
+ 1 19214
+ 537 118
+ 7656 7632
= 1 19217
= 19217 1
+ 7400 3930
+ 18949 7393
= 19221 1
+ 1 7980
+ 5 19223
spec 32 7980 13983
+ 257 3930
+ 5 19226
+ 574 7393
+ 17 19228
= 19229 25
= 19228 1
+ 1 19195
+ 5 19201
= 19233 8
spec 7125 117 7126
refl 19232
law 19236
subst 19234 19195 7980 19235 19237
+ 581 8
+ 5 3414
= 19239 19240
all 19241
spec 34 257 2386
spec 19242 1 19243
spec 7013 117 19244
subst 19231 19232 19223 19238 19245
refl 19227
law 19247
subst 19230 19226 19223 19246 19248
+ 18949 1
+ 17 1372
= 19250 19251
spec 4623 257 4624
spec 19252 3930 19253
subst 19222 19227 19224 19249 19254
subst 19222 19224 19215 19225 19255
+ 7400 118
+ 18949 7632
= 19258 19250
refl 19257
law 19260
subst 19259 118 3930 18547 19261
+ 1 7632
= 19217 19263
refl 19216
law 19265
subst 19264 537 7400 19050 19266
subst 19219 19257 19220 19262 19267
subst 19219 19220 19215 19256 19268
subst 19218 19216 19215 19269 19266
+ 7980 13
+ 7990 7468
= 19272 1
+ 1 7400
+ 117 19274
+ 5 18949
+ 132 19276
= 19277 1
+ 117 7400
+ 1 19279
+ 132 18949
+ 5 19281
= 19282 8
+ 132 25
= 19284 18858
spec 14119 5 14120
spec 19285 257 19286
refl 19280
law 19288
subst 19283 19279 19214 19287 19289
spec 8031 7400 14127
subst 19278 19280 19215 19290 19291
+ 257 13
+ 117 19293
+ 574 7468
+ 132 19295
= 19296 133
= 19295 1
+ 1 537
+ 5 7656
= 19300 8
refl 19299
law 19302
subst 19301 537 7400 19050 19303
spec 7013 5 19244
subst 19298 19299 19274 19304 19305
refl 19294
law 19307
subst 19297 19293 19274 19306 19308
+ 7990 1
+ 132 1372
= 19310 19311
= 9398 14116
all 19313
spec 23 117 2386
spec 19314 257 19315
spec 19312 13 19316
subst 19273 19294 19275 19309 19317
subst 19273 19275 19215 19292 19318
+ 7980 8
+ 7990 18
= 19321 19310
refl 19320
law 19323
subst 19322 8 13 9353 19324
+ 1 18
= 19210 19326
refl 19207
law 19328
subst 19327 19195 7980 19235 19329
subst 19213 19320 19271 19325 19330
subst 19213 19271 19215 19319 19331
subst 19213 19215 19216 19270 19332
subst 19212 118 17 18939 19333
subst 19211 537 132 18929 19334
mp 19208 19209 19335
intro 19336
mp 19206 2386 19337
intro 19338
gen 19339
mp 121 2386 19340
intro 19341
dne 19342
mp 19200 2386 19343
intro 19344
gen 19345
mp 136 2386 19346
intro 19347
dne 19348
intro 19349
intro 19350
gen 19351
gen 19352
gen 19353
gen 19354
mp 150 19194 19355
intro 19356
= 8029 17
spec 8806 8 2386
+ 257 18
= 19360 1
= 19360 13
= 1 7643
subst 19363 7632 117 2386 11356
subst 952 117 7632 19364 4377
+ 1 7393
+ 7643 5
= 1 19367
= 19367 1
+ 7522 5
= 19370 1
+ 5 7343
spec 32 132 13983
+ 17 537
= 19374 25
spec 7002 1 7003
refl 8030
law 19377
subst 19375 133 7343 19376 19378
+ 17 919
= 7523 19380
spec 4623 132 4624
spec 19381 1 19382
subst 19371 8030 19372 19379 19383
subst 19371 19372 19366 19373 19384
= 19367 13
spec 7002 5 7003
refl 8047
law 19388
subst 19386 7632 7393 19387 19389
subst 19369 18879 19366 19385 19390
subst 19368 8047 19366 19391 19389
+ 132 13
+ 257 7468
= 19394 1
+ 5 7643
= 19396 8
refl 19263
law 19398
subst 19397 7632 7393 19387 19399
spec 7014 1 7015
spec 14118 5 19401
subst 19395 19263 19366 19400 19402
= 19360 919
refl 8029
law 19405
subst 19404 8 13 9353 19406
subst 19361 19393 19366 19403 19407
subst 19361 19366 8047 19392 19408
subst 19362 7632 117 19365 19409
subst 19361 118 17 18939 19410
mp 19358 19359 19411
intro 19412
mp 8808 2386 19413
intro 19414
gen 19415
mp 121 2386 19416
intro 19417
dne 19418
mp 7564 2386 19419
intro 19420
gen 19421
mp 121 2386 19422
intro 19423
dne 19424
intro 19425
intro 19426
gen 19427
gen 19428
gen 19429
mp 131 19357 19430
intro 19431
= 5161 1
spec 111 0 2386
= 3971 1
subst 19435 5 1 2386 7853
mp 19433 19434 19436
intro 19437
intro 19438
gen 19439
gen 19440
mp 116 19432 19441
intro 19442
= 4030 198
spec 105 51 2386
subst 5470 198 294 5175 5472
subst 5159 294 198 19446 5157
mp 19444 19445 19447
intro 19448
gen 19449
mp 108 19443 19450
intro 19451
spec 100 1 2386
mp 3 19453 8612
intro 19454
gen 19455
mp 103 19452 19456
intro 19457
= 4142 1
spec 95 0 2386
mp 19459 19460 5165
intro 19461
gen 19462
mp 98 19458 19463
intro 19464
= 4036 0
spec 90 0 2386
mul0 1
law 19468
mp 19466 19467 19469
intro 19470
gen 19471
mp 93 19465 19472
intro 19473
* 69 198
* 5 198
* 17 19476
= 19475 19477
imp 84 19478
all 19479
* 59 0
* 5 4036
= 19481 19482
ind 84
* 69 0
= 19485 1
= 6109 70
= 1 6105
refl 4036
law 19489
subst 19488 4036 0 19469 19490
refl 6105
law 19492
subst 19487 0 4036 19491 19493
= 1 6109
subst 19495 6105 0 6117 19493
subst 1793 6105 19482 19494 19496
mul0 59
law 19498
subst 19486 0 19482 19497 19499
mp 19483 19484 19500
* 411 6
= 19502 1
+ 82 69
* 411 5
+ 19505 411
= 19506 1
+ 83 69
+ 16867 411
= 19509 1
+ 59 5
* 17 19511
+ 69 17
* 117 19513
= 19514 316
* 17 6
= 1 19516
mulS 5 1
law 19518
refl 19476
law 19520
subst 19517 19476 19511 19519 19521
refl 19512
law 19523
subst 19515 19511 19476 19522 19524
= 1 19514
* 117 980
+ 16867 316
= 19527 19528
spec 4902 59 4903
spec 19529 5 19530
subst 19526 19512 19508 19531 19524
subst 19510 19512 19477 19525 19532
= 19506 15993
refl 19504
law 19535
subst 19534 82 83 2386 19536
subst 19507 19508 19477 19533 19537
mulS 69 1
law 19539
subst 19503 19504 19477 19538 19540
intro 19541
gen 19542
mp 19480 19501 19543
gen 19544
gen 19545
mp 87 19474 19546
intro 19547
* 1601 5
= 19549 1
* 1 18
* 5 1601
= 19552 1
+ 4709 64
+ 9714 9796
= 19555 1
+ 70 64
+ 153 9796
= 19558 8202
spec 66 1 2386
spec 65 5 19560
refl 19557
law 19562
subst 19559 64 59 19561 19563
+ 1 9796
= 19555 19565
spec 65 17 19560
refl 19554
law 19568
subst 19566 4709 70 19567 19569
subst 19556 19557 77 19564 19570
* 5 118
+ 9714 59
= 19572 19573
spec 73 17 5121
spec 19574 5 19575
subst 19553 19554 77 19571 19576
* 1601 1
* 1 1601
= 19578 19579
spec 66 18 2386
spec 19580 1 19581
subst 19550 19551 77 19577 19582
gen 19583
gen 19584
gen 19585
mp 81 19548 19586
intro 19587
* 17 18710
* 17 198
+ 69 19590
= 19589 19591
imp 72 19592
all 19593
* 5 4142
+ 59 6105
= 19595 19596
ind 72
* 17 5161
= 19599 1
= 69 1
+ 69 0
= 19602 980
refl 5692
law 19604
subst 19603 0 6105 19496 19605
= 1 19602
add0 59
law 19608
subst 19607 5692 59 19609 19605
subst 19601 5692 19596 19606 19610
= 19599 70
refl 19595
law 19613
subst 19612 4142 1 5165 19614
subst 19600 59 19596 19611 19615
mp 19597 19598 19616
* 117 18724
= 19618 1
* 17 9
s 18
* 117 19621
= 19622 1
+ 68 17
* 117 18
+ 19625 117
= 19626 1
+ 71 17
+ 411 153
+ 19629 117
= 19630 1
+ 70 17
+ 69 19632
+ 153 117
+ 411 19634
= 19635 1470
* 117 6
= 1 19637
mulS 17 1
law 19639
refl 19590
law 19641
subst 19638 19590 19632 19640 19642
refl 19633
law 19644
subst 19636 19632 19590 19643 19645
+ 19629 1
+ 411 8202
= 19647 19648
+ 8658 1
+ 1496 8
= 19650 19651
all 19652
spec 23 69 2386
spec 19653 70 19654
spec 19649 17 19655
subst 19631 19633 19591 19646 19656
= 19626 3930
refl 19624
law 19659
subst 19658 68 71 2386 19660
subst 19627 19628 19591 19657 19661
mulS 17 8
law 19663
subst 19623 19624 19591 19662 19664
= 19618 316
addS 5 1
law 19667
refl 19589
law 19669
subst 19666 18710 9 19668 19670
subst 19619 19620 19591 19665 19671
intro 19672
gen 19673
mp 19594 19617 19674
gen 19675
gen 19676
mp 75 19588 19677
intro 19678
= 19476 17621
imp 65 19680
all 19681
= 4036 48
ind 65
= 6105 1
= 1 1676
refl 48
law 19687
subst 19686 48 0 6847 19688
subst 19685 0 48 19689 19469
mp 19683 19684 19690
= 19516 1
= 19513 1
+ 64 5
* 6 17
= 1 19695
spec 62 1 2386
spec 61 5 19697
refl 17621
law 19699
subst 19696 17621 19694 19698 19700
= 19513 42
refl 19511
law 19703
subst 19702 59 64 2386 19704
subst 19693 19694 17621 19701 19705
subst 19692 19511 17621 19706 19519
intro 19707
gen 19708
mp 19682 19691 19709
gen 19710
mp 67 19679 19711
intro 19712
* 6 198
+ 19476 198
= 19714 19715
imp 61 19716
all 19717
+ 4036 0
= 17739 19719
ind 61
= 17743 1
= 1 6106
add0 4036
law 19724
refl 19719
law 19726
subst 19723 19719 4036 19725 19727
subst 1793 4036 19719 19728 19491
subst 19722 0 19719 19729 17747
mp 19720 19721 19730
* 173 6
= 19732 1
+ 8837 173
= 19734 1
+ 60 6
+ 69 5
+ 19737 173
= 19738 1
+ 60 5
s 19740
+ 19737 17
s 19742
= 19743 1
+ 19511 1
s 19745
+ 19513 5
s 19747
= 19748 1
+ 19511 198
+ 19513 6
= 19751 18712
refl 19750
law 19753
subst 19752 19511 19476 19522 19754
= 1 19751
addS 19511 1
law 19757
subst 19756 19750 19746 19758 19754
subst 19749 19750 19715 19755 19759
= 19743 198
+ 19737 1
+ 980 5
= 19762 19763
+ 507 1
+ 1470 5
= 19765 19766
all 19767
spec 29 59 2386
spec 19768 1 19769
spec 19764 5 19770
refl 19741
law 19772
subst 19761 19740 19745 19771 19773
subst 19744 19746 19715 19760 19774
addS 60 5
law 19776
subst 19739 19741 19715 19775 19777
= 19734 18716
subst 19779 58 60 2386 17867
subst 19735 19736 19715 19778 19780
mulS 6 1
law 19782
subst 19733 17865 19715 19781 19783
intro 19784
gen 19785
mp 19718 19731 19786
gen 19787
mp 63 19713 19788
intro 19789
* 51 198
= 19791 198
imp 56 19792
all 19793
* 51 0
= 19795 0
ind 56
mul0 51
law 19798
mp 19796 19797 19799
* 51 6
= 19801 1
+ 55 51
+ 223 51
= 19804 1
s 4060
+ 223 0
s 19807
= 19808 1
s 55
= 224 198
refl 19810
law 19812
subst 19811 55 1 2386 19813
= 19808 198
add0 55
law 19816
refl 19806
law 19818
subst 19815 4060 55 19817 19819
subst 19809 19810 198 19814 19820
addS 55 0
law 19822
subst 19805 19806 198 19821 19823
mulS 51 1
law 19825
subst 19802 19803 198 19824 19826
intro 19827
gen 19828
mp 19794 19800 19829
mp 57 19790 19830
intro 19831
= 4496 1
+ 4036 1
+ 6105 5
= 19835 1
= 19835 13
refl 19834
law 19838
subst 19837 4036 0 19469 19839
subst 19836 2 1 8612 19840
mulS 1 0
law 19842
subst 19833 19834 1 19841 19843
gen 19844
mp 54 19832 19845
intro 19846
* 0 198
= 19848 0
imp 49 19849
all 19850
* 0 0
= 19852 0
ind 49
mul0 0
law 19855
mp 19853 19854 19856
* 0 6
= 19858 1
+ 48 0
+ 1676 0
= 19861 1
add0 48
law 19863
subst 19862 48 0 2386 19864
mulS 0 1
law 19866
subst 19859 19860 0 19865 19867
intro 19868
gen 19869
mp 19851 19857 19870
mp 50 19847 19871
intro 19872
= 118 25
imp 19874 1946
= 133 8
imp 19876 6215
all 19877
spec 40 17 2386
spec 19878 5 19879
spec 19875 1 19880
= 1628 1
spec 14 5 5156
subst 19882 13 8 19883 2386
subst 7734 42 8 19884 7056
mp 36 19881 19885
intro 19886
gen 19887
gen 19888
gen 19889
mp 47 19873 19890
intro 19891
+ 17 198
= 19893 18710
imp 19894 37
imp 38 19895
all 19896
= 5161 4142
imp 19898 109
ind 38
subst 19435 4142 1 5165 2386
subst 1502 5161 1 19901 7856
intro 19902
mp 19899 19900 19903
= 18756 9
inj 25 8
law 19906
+ 117 6
= 19908 1
subst 19909 18710 9 19668 2386
= 1 19908
addS 17 1
law 19912
refl 19893
law 19914
subst 19911 19893 18756 19913 19915
subst 18759 19893 9 19910 19916
mp 19905 19907 19917
mp 36 2386 19918
intro 19919
intro 19920
gen 19921
mp 19897 19904 19922
gen 19923
gen 19924
mp 41 19892 19925
intro 19926
+ 117 18
= 19928 1
+ 1601 5
= 19930 1
+ 7468 1
= 1618 14391
spec 4623 17 4624
spec 19933 1 19934
= 19930 13
refl 19
law 19937
subst 19936 18 7468 7482 19938
subst 19931 19932 31 19935 19939
= 1 19930
+ 1601 1
= 19942 14390
spec 8049 5 8050
spec 19943 1 19944
subst 19941 19 20 19945 19938
subst 19929 19 31 19940 19946
gen 19947
gen 19948
gen 19949
mp 35 19927 19950
intro 19951
+ 17 13
+ 140 17
= 1 19954
spec 8049 1 8050
spec 4622 5 19956
refl 26
law 19958
subst 19955 26 19953 19957 19959
= 19928 118
refl 20
law 19962
subst 19961 8 13 9353 19963
subst 19929 19953 26 19960 19964
subst 19931 20 26 19965 19945
gen 19966
gen 19967
gen 19968
mp 30 19952 19969
intro 19970
+ 18 198
+ 17 18710
= 19972 19973
imp 21 19974
all 19975
+ 8 0
+ 5 4142
= 19977 19978
ind 21
+ 18 0
= 19981 1
= 18 25
= 1 5161
refl 4142
law 19985
subst 19984 4142 1 5165 19986
subst 19983 1 4142 19987 7858
add0 8
law 19989
subst 19982 8 19978 19988 19990
mp 19979 19980 19991
+ 1601 6
= 19993 1
s 19
s 19930
= 19996 1
s 20
s 19928
= 19999 1
+ 17 9
+ 117 19621
= 20002 118
= 1 18724
subst 20004 18710 9 19668 18733
refl 20001
law 20006
subst 20003 9 18710 20005 20007
= 1 20002
addS 17 8
law 20010
subst 20009 20001 19998 20011 20007
subst 20000 20001 19973 20008 20012
= 19996 198
refl 19995
law 20015
subst 20014 19 20 2386 20016
subst 19997 19998 19973 20013 20017
addS 18 1
law 20019
subst 19994 19995 19973 20018 20020
intro 20021
gen 20022
mp 19976 19992 20023
gen 20024
gen 20025
mp 24 19971 20026
intro 20027
= 18710 16178
imp 14 20029
all 20030
= 4142 2
ind 14
= 1 9388
refl 2
law 20035
subst 20034 2 1 8612 20036
subst 19433 1 2 20037 5165
mp 20032 20033 20038
= 19621 1
s 13
= 1 16181
spec 11 1 2386
spec 10 5 20043
subst 20042 16178 20041 20044 16219
= 19621 198
refl 9
law 20047
subst 20046 8 13 2386 20048
subst 20040 20041 16178 20045 20049
subst 18725 9 16178 20050 19668
intro 20051
gen 20052
mp 20031 20039 20053
gen 20054
mp 16 20028 20055
intro 20056
+ 6 198
s 18710
= 20058 20059
imp 10 20060
all 20061
+ 198 0
= 20063 5160
ind 10
+ 6 0
= 20066 1
subst 18668 1 4142 19987 5472
add0 198
law 20069
subst 20067 198 5160 20068 20070
mp 20064 20065 20071
+ 173 6
= 20073 1
s 7
s 16184
= 20076 1
s 9
s 19621
= 20079 198
refl 20078
law 20081
subst 20080 9 18710 20005 20082
= 20076 198
refl 20075
law 20085
subst 20084 7 9 2386 20086
subst 20077 20078 20059 20083 20087
addS 6 1
law 20089
subst 20074 20075 20059 20088 20090
intro 20091
gen 20092
mp 20062 20072 20093
gen 20094
mp 12 20057 20095
intro 20096
+ 0 198
= 20098 198
imp 3 20099
all 20100
= 6112 0
ind 3
mp 20102 20103 6114
+ 0 6
= 20105 1
s 2
s 9388
= 20108 198
refl 20107
law 20110
subst 20109 2 1 2386 20111
addS 0 1
law 20113
subst 20106 20107 198 20112 20114
intro 20115
gen 20116
mp 20101 20104 20117
mp 4 20097 20118"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = n1) → (((Nat.succ n1) = n2) → ((Nat.succ n0) = n2)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = n2) → ((n1 = n3) → ((((((∀ n5 : Nat, (((n3 + n5) = n2) → False)) → False) → ((n3 + n4) = n2)) → ((((∀ n5 : Nat, (((n2 + n5) = n3) → False)) → False) → (n4 = 0)) → False)) → False) → (((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((n1 + n4) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → (n4 = 0)) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = n2) → ((n1 = n3) → (((((n3 = 0) → (n4 = n2)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (((∀ n5 : Nat, ((((n3 * n5) + n4) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((((n1 = 0) → (n4 = n0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((n1 * n5) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = n2) → ((n1 = n3) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False) → ((((n3 * n4) + n5) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((((n1 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → ((((n1 * n4) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = n2) → ((n1 = n3) → (((((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False)))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False)))) → False)) → False) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = n2) → ((n1 = n3) → (((((∀ n5 : Nat, (((n2 * n5) = n4) → False)) → False) → (((((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n2 * n6) = n5) → False)) → False) → (((∀ n6 : Nat, (((n3 * n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((n4 * n6) = n5) → False)) → False)))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → (((((∀ n5 : Nat, (((n1 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → (((∀ n6 : Nat, (((n1 * n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((n4 * n6) = n5) → False)) → False)))) → False)) → False) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = n1) → (((((∀ n3 : Nat, ((((n2 * n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((n2 * n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = n2) → ((n1 = n3) → ((((((∀ n5 : Nat, (((n2 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n2)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = n3) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (n5 * n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = n2) → ((n1 = n3) → ((((((∀ n5 : Nat, (((n2 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → ((((((∀ n5 : Nat, (((n3 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((Nat.succ n5) = n4) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n3) → False)) → False) → (((∀ n7 : Nat, (((n3 + n7) = (n6 * n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → ((((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((Nat.succ n5) = n4) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → (((∀ n7 : Nat, (((n1 + n7) = (n6 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = n2) → ((n1 = n3) → (((((n2 = 0) → (0 = n3)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, ((((n2 * n4) + 0) = n3) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, (((n0 * n4) = n1) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = n2) → ((n1 = n3) → (((((n2 = 0) → ((Nat.succ n4) = n3)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ n4)) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((n2 * n5) + (Nat.succ n4)) = n3) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((n0 * n5) = n1) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = n1) → (((n2 * n2) = n1) → ((∀ n3 : Nat, (((n3 * n3) = n0) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = n1) → (((n2 * n2) = n3) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n1 + n4) = (n3 + ((Nat.succ (Nat.succ 0)) * n2))) → False)) → False) → (((∀ n4 : Nat, (((n4 * n4) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = 0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((0 = 0) → (n2 = n1)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = 0) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = 0) → False)) → False) → (((∀ n3 : Nat, ((((0 * n3) + n2) = n1) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (Nat.succ 0))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = 0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((Nat.succ 0) = 0) → (n2 = n1)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ 0)) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ 0)) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ 0) * n3) + n2) = n1) → False)) → False) → False)) → False)) → False)) → False) → (n2 = 0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = 0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((Nat.succ (Nat.succ n1)) = 0) → (n3 = n2)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ n1))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ n1))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ n1)) * n4) + n3) = n2) → False)) → False) → False)) → False)) → False)) → False) → (n3 = (Nat.succ 0)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ 0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n1 = 0) → (n3 = n2)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((n1 * n4) + n3) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((((n1 = 0) → (n3 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((n1 * n4) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = n1) → (((Nat.succ n1) = n2) → ((Nat.succ n0) = n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = n2) → ((n1 = n3) → ((((∃ n5 : Nat, ((n3 + n5) = n2)) → ((n3 + n4) = n2)) ∧ ((∃ n5 : Nat, ((n2 + n5) = n3)) → (n4 = 0))) → (((∃ n5 : Nat, ((n1 + n5) = n0)) → ((n1 + n4) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n1)) → (n4 = 0))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = n2) → ((n1 = n3) → ((((n3 = 0) → (n4 = n2)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) ∧ (∃ n5 : Nat, (((n3 * n5) + n4) = n2))))) → (((n1 = 0) → (n4 = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (∃ n5 : Nat, (((n1 * n5) + n4) = n0))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = n2) → ((n1 = n3) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)) ∧ (((n3 * n4) + n5) = n2))))) → (((n1 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (((n1 * n4) + n5) = n0))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = n2) → ((n1 = n3) → (((∃ n5 : Nat, ((n4 * n5) = n2)) ∧ ((∃ n5 : Nat, ((n4 * n5) = n3)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (∃ n6 : Nat, ((n5 * n6) = n4))))))) → ((∃ n5 : Nat, ((n4 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n4 * n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (∃ n6 : Nat, ((n5 * n6) = n4))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = n2) → ((n1 = n3) → (((∃ n5 : Nat, ((n2 * n5) = n4)) ∧ ((∃ n5 : Nat, ((n3 * n5) = n4)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n2 * n6) = n5)) → ((∃ n6 : Nat, ((n3 * n6) = n5)) → (∃ n6 : Nat, ((n4 * n6) = n5))))))) → ((∃ n5 : Nat, ((n0 * n5) = n4)) ∧ ((∃ n5 : Nat, ((n1 * n5) = n4)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n0 * n6) = n5)) → ((∃ n6 : Nat, ((n1 * n6) = n5)) → (∃ n6 : Nat, ((n4 * n6) = n5))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = n1) → (((∃ n3 : Nat, (((n2 * n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((Nat.succ n1) + n3) = ((Nat.succ n2) * (Nat.succ n2))))) → ((∃ n3 : Nat, (((n2 * n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = n2) → ((n1 = n3) → ((((∃ n5 : Nat, ((n2 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n3 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n2)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n2))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = n3)) ∧ (∃ n6 : Nat, (((Nat.succ n3) + n6) = (n5 * n2)))))))))) → (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = n1)) ∧ (∃ n6 : Nat, (((Nat.succ n1) + n6) = (n5 * n0)))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = n2) → ((n1 = n3) → ((((∃ n5 : Nat, ((n2 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ (((∃ n5 : Nat, ((n3 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n3)) → (∃ n5 : Nat, (∃ n6 : Nat, (((Nat.succ n5) = n4) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n3)) ∧ (∃ n7 : Nat, ((n3 + n7) = (n6 * n2)))))))))))) → (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ (((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → (∃ n5 : Nat, (∃ n6 : Nat, (((Nat.succ n5) = n4) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) ∧ (∃ n7 : Nat, ((n1 + n7) = (n6 * n0)))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = n2) → ((n1 = n3) → ((((n2 = 0) → (0 = n3)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) ∧ (∃ n4 : Nat, (((n2 * n4) + 0) = n3))))) → (∃ n4 : Nat, ((n0 * n4) = n1))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = n2) → ((n1 = n3) → ((((n2 = 0) → ((Nat.succ n4) = n3)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ n4)) + n5) = n2)) ∧ (∃ n5 : Nat, (((n2 * n5) + (Nat.succ n4)) = n3))))) → ((∃ n5 : Nat, ((n0 * n5) = n1)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = n1) → (((n2 * n2) = n1) → (∃ n3 : Nat, ((n3 * n3) = n0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = n1) → (((n2 * n2) = n3) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) → ((∃ n4 : Nat, ((n1 + n4) = (n3 + ((Nat.succ (Nat.succ 0)) * n2)))) → ((∃ n4 : Nat, ((n4 * n4) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = 0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + n1)))))))) → ((((0 = 0) → (n2 = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = 0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = 0)) ∧ (∃ n3 : Nat, (((0 * n3) + n2) = n1))))) → (n2 = (Nat.succ 0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = 0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + n1)))))))) → (((((Nat.succ 0) = 0) → (n2 = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ 0))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ 0))) ∧ (∃ n3 : Nat, ((((Nat.succ 0) * n3) + n2) = n1))))) → (n2 = 0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = 0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + n2)))))))) → (((((Nat.succ (Nat.succ n1)) = 0) → (n3 = n2)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ n1)))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ (Nat.succ n1)))) ∧ (∃ n4 : Nat, ((((Nat.succ (Nat.succ n1)) * n4) + n3) = n2))))) → (n3 = (Nat.succ 0)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ 0))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + n2)))))))) → ((((n1 = 0) → (n3 = n2)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (∃ n4 : Nat, (((n1 * n4) + n3) = n2))))) → (((n1 = 0) → (n3 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (∃ n4 : Nat, (((n1 * n4) + n3) = n0)))))))))))))))))))))))))))) :=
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
