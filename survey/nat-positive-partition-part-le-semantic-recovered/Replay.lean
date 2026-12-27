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
+ 83 2
* 83 33
s 85
= 84 86
imp 87 10
all 88
imp 89 10
* 2 86
+ 91 82
= 40 92
imp 93 10
all 94
imp 95 10
imp 96 10
imp 90 97
imp 98 10
* 5 33
s 100
= 3 101
imp 102 10
all 103
imp 104 10
* 2 101
+ 106 0
= 40 107
imp 108 10
all 109
imp 110 10
imp 111 10
imp 105 112
imp 113 10
= 3 33
imp 115 10
all 116
imp 117 10
v n10
* 1 119
s 120
= 25 121
imp 122 10
all 123
imp 124 10
v n11
* 2 121
+ 127 14
= 126 128
imp 129 10
all 130
imp 131 10
imp 132 10
imp 125 133
imp 134 10
* 1 40
s 136
= 32 137
imp 138 10
all 139
imp 140 10
v n9
* 2 137
+ 143 6
= 142 144
imp 145 10
all 146
imp 147 10
imp 148 10
imp 141 149
imp 150 10
+ 14 6
s 152
+ 153 2
s 1
* 155 119
s 156
= 154 157
imp 158 10
all 159
imp 160 10
* 2 157
+ 162 152
= 126 163
imp 164 10
all 165
imp 166 10
imp 167 10
imp 161 168
imp 169 10
imp 151 170
imp 135 171
imp 118 172
all 173
all 174
all 175
= 25 4
imp 177 10
all 178
imp 179 10
v n5
* 24 181
s 182
= 32 183
imp 184 10
all 185
imp 186 10
* 2 183
+ 188 6
= 26 189
imp 190 10
all 191
imp 192 10
imp 193 10
imp 187 194
imp 195 10
+ 6 2
= 197 0
imp 198 10
all 199
imp 200 10
imp 196 201
imp 180 202
imp 176 203
imp 114 204
imp 99 205
all 206
all 207
all 208
all 209
all 210
all 211
all 212
all 213
imp 214 10
imp 81 215
imp 216 10"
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
* 51 519
s 717
= 216 718
imp 719 89
all 720
imp 721 89
* 1 718
+ 723 0
= 690 724
imp 725 89
all 726
imp 727 89
imp 728 89
imp 722 729
imp 730 89
* 561 519
s 732
= 665 733
imp 734 89
all 735
imp 736 89
* 1 733
+ 738 112
= 690 739
imp 740 89
all 741
imp 742 89
imp 743 89
imp 737 744
imp 745 89
= 665 519
imp 747 89
all 748
imp 749 89
v n10
* 283 751
s 752
= 169 753
imp 754 89
all 755
imp 756 89
v n11
* 1 753
+ 759 17
= 758 760
imp 761 89
all 762
imp 763 89
imp 764 89
imp 757 765
imp 766 89
* 283 690
s 768
= 7 769
imp 770 89
all 771
imp 772 89
v n9
* 1 769
+ 775 5
= 774 776
imp 777 89
all 778
imp 779 89
imp 780 89
imp 773 781
imp 782 89
s 18
+ 784 1
s 283
* 786 751
s 787
= 785 788
imp 789 89
all 790
imp 791 89
* 1 788
+ 793 18
= 758 794
imp 795 89
all 796
imp 797 89
imp 798 89
imp 792 799
imp 800 89
imp 783 801
imp 767 802
imp 750 803
all 804
all 805
all 806
= 169 127
imp 808 89
all 809
imp 810 89
= 7 381
imp 812 89
all 813
imp 814 89
* 1 381
+ 816 5
= 512 817
imp 818 89
all 819
imp 820 89
imp 821 89
imp 815 822
imp 823 89
imp 824 264
imp 811 825
imp 807 826
imp 746 827
imp 731 828
all 829
all 830
all 831
all 832
all 833
all 834
all 835
all 836
hyp
mp 716 838 838
mp 837 839 838
intro 840
intro 841
= 8 364
imp 843 89
all 844
imp 845 89
= 665 5
imp 847 89
all 848
imp 849 89
* 168 774
s 851
= 7 852
imp 853 89
all 854
imp 855 89
* 1 852
+ 857 5
= 751 858
imp 859 89
all 860
imp 861 89
imp 862 89
imp 856 863
imp 864 89
imp 865 121
all 866
imp 850 867
imp 846 868
all 869
* 563 690
s 871
= 7 872
imp 873 89
all 874
imp 875 89
* 1 872
+ 877 5
= 774 878
imp 879 89
all 880
imp 881 89
imp 882 89
imp 876 883
imp 884 89
imp 885 108
= 128 127
imp 887 89
all 888
imp 889 89
spec 869 112 838
spec 92 112 838
mp 890 891 892
mp 811 893 838
spec 886 17 894
mp 746 895 838
intro 896
= 7 364
imp 898 89
all 899
imp 900 89
= 665 6
imp 902 89
all 903
imp 904 89
s 168
* 906 774
s 907
= 7 908
imp 909 89
all 910
imp 911 89
* 1 908
+ 913 5
= 751 914
imp 915 89
all 916
imp 917 89
imp 918 89
imp 912 919
imp 920 89
imp 921 121
all 922
imp 905 923
imp 901 924
imp 869 925
all 926
= 2 127
imp 928 89
all 929
imp 930 89
= 169 0
imp 932 89
all 933
imp 934 89
* 51 690
s 936
= 7 937
imp 938 89
all 939
imp 940 89
* 1 937
+ 942 5
= 774 943
imp 944 89
all 945
imp 946 89
imp 947 89
imp 941 948
imp 949 89
imp 950 108
all 951
imp 935 952
imp 931 953
ind 869
= 665 112
imp 956 89
all 957
imp 958 89
spec 181 17 838
= 2 112
imp 961 89
all 962
imp 963 89
= 665 0
imp 965 89
all 966
imp 967 89
= 562 0
imp 969 89
all 970
imp 971 89
= 562 5
imp 973 89
all 974
imp 975 89
imp 97 976
imp 972 977
+ 563 1
= 979 17
imp 980 89
all 981
imp 982 89
= 979 5
imp 984 89
all 985
imp 986 89
imp 108 987
imp 983 988
all 989
spec 125 168 838
spec 990 0 991
spec 978 17 992
mp 968 993 838
spec 97 17 838
mp 964 994 995
mp 959 960 996
intro 997
dne 998
intro 999
gen 1000
intro 1001
intro 1002
mp 954 955 1003
= 7 753
imp 1005 89
all 1006
imp 1007 89
+ 759 5
= 758 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 1008 1014
imp 1015 89
imp 1016 89
all 1017
* 168 758
s 1019
= 7 1020
imp 1021 89
all 1022
imp 1023 89
v n12
* 1 1020
+ 1026 5
= 1025 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1024 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
v n13
= 1038 318
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
imp 307 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
all 1048
spec 335 774 838
spec 1049 690 1050
spec 1037 5 1051
= 128 17
imp 1053 89
all 1054
imp 1055 89
* 561 774
s 1057
= 7 1058
imp 1059 89
all 1060
imp 1061 89
* 1 1058
+ 1063 5
= 751 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1062 1069
imp 1070 89
imp 1071 89
all 1072
* 168 751
s 1074
= 7 1075
imp 1076 89
all 1077
imp 1078 89
* 1 1075
+ 1080 5
= 758 1081
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
imp 1079 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
= 1025 318
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
imp 307 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
all 1101
spec 335 690 838
spec 1102 519 1103
spec 1091 17 1104
+ 364 1
= 1106 112
imp 1107 89
all 1108
imp 1109 89
+ 512 1
= 1111 5
imp 1112 89
all 1113
imp 1114 89
s 561
* 1116 758
s 1117
= 665 1118
imp 1119 89
all 1120
imp 1121 89
* 1 1118
+ 1123 112
= 1025 1124
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
imp 1122 1129
imp 1130 89
= 785 1118
imp 1132 89
all 1133
imp 1134 89
+ 1123 18
= 1025 1136
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
imp 1135 1141
imp 1142 89
+ 112 17
s 1144
+ 1145 1
s 563
* 1147 1025
s 1148
= 1146 1149
imp 1150 89
all 1151
imp 1152 89
* 1 1149
+ 1154 1144
= 1038 1155
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
imp 1153 1160
imp 1161 89
= 7 1149
imp 1163 89
all 1164
imp 1165 89
+ 1154 5
= 1038 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 1166 1172
imp 1173 89
= 18 1
imp 1174 1175
imp 1162 1176
s 512
s 1178
* 1179 1038
s 1180
= 169 1181
imp 1182 89
all 1183
imp 1184 89
v n14
* 1 1181
+ 1187 17
= 1186 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
imp 1185 1193
imp 1194 89
= 7 1181
imp 1196 89
all 1197
imp 1198 89
+ 1187 5
= 1186 1200
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
imp 1199 1205
imp 1206 89
imp 1207 104
imp 1195 1208
all 1209
* 283 1186
s 1211
= 169 1212
imp 1213 89
all 1214
imp 1215 89
v n15
* 1 1212
+ 1218 17
= 1217 1219
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1216 1224
imp 1225 89
= 7 1212
imp 1227 89
all 1228
imp 1229 89
+ 1218 5
= 1217 1231
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
imp 1230 1236
imp 1237 89
imp 1238 104
imp 1226 1239
all 1240
all 1241
v n16
= 1243 462
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
imp 460 1248
imp 1249 89
= 1243 617
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
imp 616 1255
imp 1256 89
imp 1257 104
imp 1250 1258
all 1259
all 1260
all 1261
spec 630 758 838
spec 1262 751 1263
spec 1242 283 1264
spec 1210 8 1265
spec 1177 17 1266
* 561 758
s 1268
= 169 1269
imp 1270 89
all 1271
imp 1272 89
* 1 1269
+ 1274 17
= 1025 1275
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
imp 1273 1280
imp 1281 89
= 562 690
imp 1283 89
all 1284
imp 1285 89
= 979 774
imp 1287 89
all 1288
imp 1289 89
* 563 1025
s 1291
= 665 1292
imp 1293 89
all 1294
imp 1295 89
* 1 1292
+ 1297 112
= 1038 1298
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
imp 1296 1303
imp 1304 89
* 563 751
s 1306
= 7 1307
imp 1308 89
all 1309
imp 1310 89
* 1 1307
+ 1312 5
= 758 1313
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
imp 1311 1318
imp 1319 89
s 135
+ 1321 1
= 1322 1149
imp 1323 89
all 1324
imp 1325 89
+ 1154 135
= 1038 1327
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
imp 1326 1332
imp 1333 89
imp 1320 1334
imp 1305 1335
imp 1290 1336
+ 1178 1
= 1338 751
imp 1339 89
all 1340
imp 1341 89
* 1178 1038
s 1343
= 169 1344
imp 1345 89
all 1346
imp 1347 89
* 1 1344
+ 1349 17
= 1186 1350
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
imp 1348 1355
imp 1356 89
* 1178 758
s 1358
= 7 1359
imp 1360 89
all 1361
imp 1362 89
* 1 1359
+ 1364 5
= 1025 1365
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
imp 1363 1370
imp 1371 89
= 785 1181
imp 1373 89
all 1374
imp 1375 89
+ 1187 18
= 1186 1377
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
imp 1376 1382
imp 1383 89
imp 1372 1384
imp 1357 1385
imp 1342 1386
all 1387
= 665 758
imp 1389 89
all 1390
imp 1391 89
* 283 1025
s 1393
= 7 1394
imp 1395 89
all 1396
imp 1397 89
* 1 1394
+ 1399 5
= 1038 1400
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
imp 1398 1405
imp 1406 89
* 786 1186
s 1408
= 785 1409
imp 1410 89
all 1411
imp 1412 89
* 1 1409
+ 1414 18
= 1217 1415
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 1413 1420
imp 1421 89
imp 1407 1422
imp 1226 1423
imp 1392 1424
all 1425
all 1426
spec 1427 112 838
spec 1388 5 1428
spec 1337 1 1429
mp 1286 1430 838
mp 1282 1431 838
mp 1071 1432 838
mp 1143 1267 1433
mp 1131 1434 838
= 364 112
imp 1436 89
= 1106 18
imp 1438 89
all 1439
imp 1440 89
= 25 18
imp 1442 89
all 1443
imp 1444 89
= 1106 17
imp 1446 89
all 1447
imp 1448 89
= 1111 112
imp 1450 89
all 1451
imp 1452 89
imp 121 1115
imp 1453 1454
+ 519 1
= 1456 17
imp 1457 89
all 1458
imp 1459 89
= 1456 5
imp 1461 89
all 1462
imp 1463 89
imp 108 1464
imp 1460 1465
all 1466
spec 125 127 838
spec 1467 5 1468
spec 1455 8 1469
= 7 1292
imp 1471 89
all 1472
imp 1473 89
+ 1297 5
= 1038 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
imp 1474 1480
imp 1481 89
imp 1482 1115
= 1338 127
imp 1484 89
all 1485
imp 1486 89
= 128 690
imp 1488 89
all 1489
imp 1490 89
= 128 561
imp 1492 89
all 1493
imp 1494 89
= 1106 563
imp 1496 89
all 1497
imp 1498 89
= 1106 5
imp 1500 89
all 1501
imp 1502 89
imp 987 1503
imp 1499 1504
= 1111 17
imp 1506 89
all 1507
imp 1508 89
imp 108 1115
imp 1509 1510
all 1511
spec 125 112 838
spec 1512 283 1513
spec 1505 519 1514
spec 102 112 838
mp 1495 1515 1516
mp 1286 1517 838
mp 1491 838 1518
= 1111 127
imp 1520 89
all 1521
imp 1522 89
= 512 1
imp 1524 89
s 519
+ 1526 1
= 1527 5
imp 1528 89
all 1529
imp 1530 89
imp 1525 1531
imp 1464 1532
spec 210 364 838
spec 1533 112 1534
= 1338 561
imp 1536 89
all 1537
imp 1538 89
= 1527 6
imp 1540 89
all 1541
imp 1542 89
imp 1543 1464
spec 252 364 838
spec 1544 112 1545
mp 1539 1546 838
mp 1523 1535 1547
mp 1437 1548 838
mp 1487 1519 1549
spec 1483 5 1550
mp 1282 1551 838
mp 1449 1470 1552
+ 17 0
+ 1554 1
= 1555 18
imp 1556 89
all 1557
imp 1558 89
= 25 1554
imp 1560 89
all 1561
imp 1562 89
+ 112 0
= 113 1564
imp 1565 89
all 1566
imp 1567 89
+ 1564 1
= 1569 5
imp 1570 89
all 1571
imp 1572 89
imp 1573 121
imp 1568 1574
imp 108 635
imp 1056 1576
all 1577
+ 5 0
spec 125 5 838
spec 1578 1579 1580
spec 1575 8 1581
= 5 1579
= 17 1
imp 1584 121
spec 110 5 838
spec 1585 1579 1586
= 1 1554
add0 5
law 1589
refl 1579
law 1591
subst 1588 1579 5 1590 1592
mp 1583 1587 1593
mp 1563 1582 1594
= 19 18
imp 1596 89
all 1597
imp 1598 89
= 1569 1144
imp 1600 89
all 1601
imp 1602 89
+ 1144 1
= 1604 5
imp 1605 89
all 1606
imp 1607 89
imp 1608 1573
imp 1603 1609
+ 127 0
+ 1611 1
= 1612 17
imp 1613 89
all 1614
imp 1615 89
= 1612 5
imp 1617 89
all 1618
imp 1619 89
imp 108 1620
imp 1616 1621
all 1622
spec 125 1579 838
spec 1623 8 1624
spec 1610 8 1625
= 25 17
imp 1627 89
all 1628
imp 1629 89
= 113 112
imp 1631 89
all 1632
imp 1633 89
= 1569 135
imp 1635 89
all 1636
imp 1637 89
imp 97 1638
imp 1634 1639
+ 127 5
= 134 1641
imp 1642 89
all 1643
imp 1644 89
imp 108 1645
imp 890 1646
all 1647
+ 364 17
+ 1649 1
= 1650 135
imp 1651 89
all 1652
imp 1653 89
imp 108 1654
imp 1110 1655
all 1656
all 1657
spec 144 5 838
spec 1658 5 1659
spec 1648 0 1660
spec 1640 1 1661
spec 92 5 838
mp 1630 1662 1663
spec 97 1 838
mp 97 1664 1665
mp 1559 1626 1666
= 8 8
imp 1175 1608
spec 110 8 838
spec 1669 8 1670
refl 8
law 1672
mp 1668 1671 1673
mp 1599 1667 1674
mp 1559 1595 1675
mp 1445 1553 1676
mp 1441 838 1677
intro 1678
= 1111 135
imp 1680 89
all 1681
imp 1682 89
= 1 5
= 979 1058
imp 1685 89
all 1686
imp 1687 89
+ 1063 364
= 751 1689
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
imp 1688 1694
imp 1695 89
= 169 1307
imp 1697 89
all 1698
imp 1699 89
+ 1312 17
= 758 1701
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
imp 1700 1706
imp 1707 89
imp 1320 104
imp 1708 1709
= 169 1359
imp 1711 89
all 1712
imp 1713 89
+ 1364 17
= 1025 1715
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
imp 1714 1720
imp 1721 89
imp 1372 104
imp 1722 1723
all 1724
= 169 1394
imp 1726 89
all 1727
imp 1728 89
+ 1399 17
= 1038 1730
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 1729 1735
imp 1736 89
imp 1407 104
imp 1737 1738
all 1739
all 1740
= 1186 462
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
imp 460 1746
imp 1747 89
= 1186 617
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 616 1753
imp 1754 89
imp 1755 104
imp 1748 1756
all 1757
all 1758
all 1759
spec 630 774 838
spec 1760 690 1761
spec 1741 112 1762
spec 1725 1 1763
spec 1710 127 1764
mp 1071 1765 838
* 6 751
s 1767
= 1338 1768
imp 1769 89
all 1770
imp 1771 89
* 1 1768
+ 1773 512
= 758 1774
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
imp 1772 1779
imp 1780 89
subst 1781 364 112 838 838
mp 1696 1766 1782
refl 1
law 1784
subst 1684 1 127 1783 1785
+ 0 364
+ 1787 1
+ 17 364
= 1788 1789
imp 1790 89
all 1791
imp 1792 89
= 1106 1787
imp 1794 89
all 1795
imp 1796 89
+ 0 512
= 1111 1798
imp 1799 89
all 1800
imp 1801 89
+ 1798 1
= 1803 5
imp 1804 89
all 1805
imp 1806 89
imp 1807 1115
imp 1802 1808
+ 5 127
+ 0 127
spec 1467 1811 1468
spec 1809 1810 1812
= 127 1811
= 364 1
imp 1815 1115
spec 110 127 838
spec 1816 1811 1817
= 1 1787
spec 3 127 838
refl 1811
law 1821
subst 1819 1811 127 1820 1822
mp 1814 1818 1823
mp 1797 1813 1824
+ 1789 1
= 1826 1789
imp 1827 89
all 1828
imp 1829 89
+ 112 512
= 1803 1831
imp 1832 89
all 1833
imp 1834 89
+ 1831 1
= 1836 5
imp 1837 89
all 1838
imp 1839 89
imp 1840 1807
imp 1835 1841
+ 0 519
+ 1843 1
= 1844 17
imp 1845 89
all 1846
imp 1847 89
= 1844 5
imp 1849 89
all 1850
imp 1851 89
imp 108 1852
imp 1848 1853
all 1854
spec 125 1811 838
spec 1855 1810 1856
spec 1842 1810 1857
= 1106 364
imp 1859 89
all 1860
imp 1861 89
= 2 17
imp 1863 89
all 1864
imp 1865 89
= 1803 135
imp 1867 89
all 1868
imp 1869 89
imp 1115 1870
imp 964 1871
+ 0 17
+ 1873 1
= 1874 1641
imp 1875 89
all 1876
imp 1877 89
imp 108 1878
imp 931 1879
all 1880
= 1874 135
imp 1882 89
all 1883
imp 1884 89
imp 108 1885
imp 964 1886
all 1887
all 1888
spec 144 0 838
spec 1889 5 1890
spec 1881 127 1891
spec 1872 127 1892
spec 97 5 838
mp 1866 1893 1894
spec 92 127 838
mp 1862 1895 1896
mp 1793 1858 1897
= 1810 1810
= 1789 1
imp 1900 1840
spec 110 1810 838
spec 1901 1810 1902
refl 1810
law 1904
mp 1899 1903 1905
mp 1830 1898 1906
mp 1793 1825 1907
subst 1683 127 1 1786 1908
mp 1441 838 1909
intro 1910
mp 1437 1679 1911
intro 1912
dne 1913
subst 1115 8 17 1435 1914
mp 1110 838 1915
intro 1916
gen 1917
mp 1073 1105 1918
intro 1919
dne 1920
mp 1056 838 1921
intro 1922
gen 1923
mp 1018 1052 1924
intro 1925
dne 1926
intro 1927
gen 1928
intro 1929
intro 1930
intro 1931
gen 1932
mp 927 1004 1933
mp 870 897 1934
intro 1935
intro 1936
intro 1937
intro 1938
intro 1939
gen 1940
gen 1941
gen 1942
gen 1943
gen 1944
gen 1945
gen 1946
gen 1947
mp 837 842 1948
intro 1949
imp 363 268
imp 229 1951
all 1952
= 1650 5
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
imp 1953 1958
imp 1959 89
imp 1960 89
imp 229 1961
imp 1962 89
imp 1963 89
all 1964
+ 512 112
+ 1966 1
= 1967 5
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
imp 271 1972
imp 1973 89
imp 1974 89
imp 229 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
spec 281 113 838
spec 1980 5 1981
* 563 5
s 1983
= 562 1984
imp 1985 89
all 1986
imp 1987 89
* 1 1984
+ 1989 127
= 17 1990
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
imp 1988 1995
imp 1996 89
= 169 519
imp 1998 89
all 1999
imp 2000 89
* 168 690
s 2002
= 7 2003
imp 2004 89
all 2005
imp 2006 89
* 1 2003
+ 2008 5
= 774 2009
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
imp 2007 2014
imp 2015 89
imp 2016 325
imp 2001 2017
all 2018
all 2019
imp 2020 89
imp 1997 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 699 650
imp 683 2030
all 2031
all 2032
imp 2033 89
all 2034
imp 846 268
imp 229 2036
all 2037
imp 2016 650
imp 2001 2039
all 2040
all 2041
imp 2042 89
all 2043
imp 2044 89
imp 1115 2045
imp 2038 2046
imp 229 2047
imp 865 650
imp 511 2049
all 2050
all 2051
imp 2052 89
all 2053
imp 2054 89
imp 1464 2055
imp 271 2056
imp 229 2057
all 2058
+ 690 1
= 2060 5
imp 2061 89
all 2062
imp 2063 89
= 758 521
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
imp 518 2069
imp 2070 89
imp 2071 650
imp 511 2072
all 2073
all 2074
imp 2075 89
all 2076
imp 2077 89
imp 2064 2078
imp 271 2079
imp 229 2080
all 2081
all 2082
spec 663 127 838
spec 2083 112 2084
spec 2059 17 2085
spec 2048 1 2086
mp 229 2087 838
mp 1953 2088 838
= 1106 1649
imp 2090 89
all 2091
imp 2092 89
= 1111 1966
imp 2094 89
all 2095
imp 2096 89
imp 1971 1115
imp 2097 2098
spec 1467 1641 1468
spec 2099 1 2100
= 1641 1641
spec 2091 5 838
refl 1641
law 2104
mp 2102 2103 2105
intro 2106
mp 2093 2101 2107
mp 1957 2108 838
mp 1503 2089 2109
* 1178 5
s 2111
= 979 2112
imp 2113 89
all 2114
imp 2115 89
* 1 2112
+ 2117 364
= 17 2118
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
imp 2116 2123
imp 2124 89
= 169 690
imp 2126 89
all 2127
imp 2128 89
imp 865 325
imp 2129 2130
all 2131
all 2132
imp 2133 89
imp 2125 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
* 563 112
s 2143
= 562 2144
imp 2145 89
all 2146
imp 2147 89
* 1 2144
+ 2149 127
= 5 2150
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
imp 2148 2155
imp 2156 89
= 127 817
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 815 2162
imp 2163 89
= 112 817
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
imp 815 2169
imp 2170 89
imp 2164 2171
imp 2001 2172
all 2173
all 2174
imp 2175 89
imp 2157 2176
imp 2177 89
imp 2178 89
all 2179
imp 846 416
imp 229 2181
all 2182
= 8 512
imp 2184 89
all 2185
imp 2186 89
imp 2187 497
imp 229 2188
all 2189
* 1178 127
s 2191
= 169 2192
imp 2193 89
all 2194
imp 2195 89
* 1 2192
+ 2197 17
= 5 2198
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
imp 2196 2203
imp 2204 89
= 364 521
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 518 2210
imp 2211 89
imp 2212 535
imp 2129 2213
all 2214
all 2215
imp 2216 89
imp 2205 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 264 2222
imp 2190 2223
imp 493 2224
imp 264 368
imp 229 2226
all 2227
= 169 384
imp 2229 89
all 2230
imp 2231 89
* 1 384
+ 2233 17
= 5 2234
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
imp 2232 2239
imp 2240 89
= 512 692
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
imp 689 2246
imp 2247 89
= 112 692
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 689 2253
imp 2254 89
imp 2248 2255
imp 511 2256
all 2257
all 2258
imp 2259 89
imp 2241 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 363 2265
imp 2228 2266
imp 359 2267
all 2268
spec 551 1 838
spec 550 5 2270
spec 2269 112 2271
spec 2225 17 2272
mp 225 2273 838
mp 2183 2274 838
= 1967 17
imp 2276 89
all 2277
imp 2278 89
= 113 1966
imp 2280 89
all 2281
imp 2282 89
+ 519 127
= 128 2284
imp 2285 89
all 2286
imp 2287 89
+ 2284 1
= 2289 5
imp 2290 89
all 2291
imp 2292 89
imp 2293 635
imp 2288 2294
imp 108 1503
imp 1449 2296
all 2297
spec 125 17 838
spec 2298 1649 2299
spec 2295 5 2300
= 1789 1649
spec 2281 364 838
+ 1 112
= 113 2304
spec 15 17 838
spec 2305 364 2306
mp 2302 2303 2307
intro 2308
mp 2283 2301 2309
mp 2279 2310 838
mp 117 2275 2311
* 1526 5
s 2313
= 1338 2314
imp 2315 89
all 2316
imp 2317 89
* 1 2314
+ 2319 512
= 17 2320
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
imp 2318 2325
imp 2326 89
= 169 774
imp 2328 89
all 2329
imp 2330 89
imp 1088 325
imp 2331 2332
all 2333
all 2334
imp 2335 89
imp 2327 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
spec 2342 1 838
imp 2016 2171
imp 2001 2346
all 2347
all 2348
imp 2349 89
imp 2157 2350
imp 2351 89
spec 2137 17 838
mp 2157 838 838
= 665 690
imp 2355 89
all 2356
imp 2357 89
* 283 512
s 2359
= 7 2360
imp 2361 89
all 2362
imp 2363 89
* 1 2360
+ 2365 5
= 364 2366
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
imp 2364 2371
imp 2372 89
= 127 2366
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
imp 2364 2378
imp 2379 89
imp 2373 2380
imp 2358 2381
= 364 692
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 689 2387
imp 2388 89
imp 2248 2389
imp 2331 2390
all 2391
spec 2392 5 838
spec 2382 1 2393
mp 2001 2394 838
* 283 774
s 2396
= 7 2397
imp 2398 89
all 2399
imp 2400 89
* 1 2397
+ 2402 5
= 751 2403
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
imp 2401 2408
imp 2409 89
imp 2410 2373
imp 2358 2411
imp 1088 2248
imp 2331 2413
all 2414
spec 2415 5 838
spec 2412 1 2416
mp 2001 2417 838
mp 2016 2418 838
mp 2164 2395 2419
intro 2420
intro 2421
gen 2422
gen 2423
mp 2349 2354 2424
intro 2425
mp 2352 2353 2426
intro 2427
mp 2139 2345 2428
intro 2429
intro 2430
mp 2175 838 838
intro 2432
intro 2433
mp 2177 838 2434
intro 2435
dne 2436
mp 2175 2431 2437
intro 2438
intro 2354
intro 2440
mp 2177 838 2441
intro 2442
dne 2443
mp 2157 2439 2444
intro 2445
mp 2178 2446 838
mp 2344 838 2447
intro 2448
gen 2449
mp 2180 2312 2450
intro 2451
dne 2452
mp 2142 838 2453
intro 2454
gen 2455
mp 2035 2110 2456
intro 2457
dne 2458
intro 2459
mp 1957 838 838
intro 2461
intro 2462
mp 1959 838 2463
intro 2464
dne 2465
mp 1957 2460 2466
intro 2467
mp 1953 838 838
intro 2469
intro 2470
mp 1959 838 2471
intro 2472
dne 2473
mp 1953 2468 2474
intro 2475
mp 1960 838 838
intro 2477
intro 2478
mp 1962 838 2479
intro 2480
dne 2481
mp 1960 2476 2482
intro 2483
mp 229 838 838
intro 2485
intro 2486
mp 1962 838 2487
intro 2488
dne 2489
mp 229 2484 2490
intro 2491
mp 1963 2492 838
mp 2029 838 2493
intro 2494
gen 2495
mp 1965 1982 2496
intro 2497
dne 2498
gen 2499
gen 2500
gen 2501
gen 2502
mp 716 1950 2503
intro 2504
imp 699 2171
imp 811 2506
all 2507
all 2508
imp 2509 89
all 2510
imp 2511 89
imp 264 2512
all 2513
spec 2513 5 838
mp 1630 2515 1663
intro 2516
= 169 561
imp 2518 89
all 2519
imp 2520 89
imp 2521 2506
all 2522
all 2523
imp 2524 89
all 2525
imp 2526 89
imp 423 2527
imp 2513 2528
all 2529
imp 935 651
all 2531
all 2532
imp 2533 89
all 2534
imp 2535 89
imp 1866 2536
ind 2513
= 0 318
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
imp 307 2543
imp 2544 89
imp 824 2545
imp 935 2546
all 2547
all 2548
spec 2534 0 838
= 169 17
imp 2551 89
all 2552
imp 2553 89
spec 181 5 838
imp 97 850
imp 968 2556
= 562 17
imp 2558 89
all 2559
imp 2560 89
imp 108 976
imp 2561 2562
all 2563
spec 125 6 838
spec 2564 0 2565
spec 2557 5 2566
mp 935 2567 838
mp 1866 2568 1894
mp 2554 2555 2569
intro 2570
dne 2571
intro 2572
intro 2573
gen 2574
gen 2575
mp 2549 2550 2576
intro 2577
intro 2578
mp 2537 2538 2579
mp 264 838 838
= 169 563
imp 2582 89
all 2583
imp 2584 89
imp 2016 535
imp 2585 2586
all 2587
all 2588
imp 2589 89
all 2590
imp 2591 89
= 519 2366
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
imp 2364 2597
imp 2598 89
imp 2599 89
all 2600
imp 699 89
all 2602
imp 2603 89
= 774 318
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
imp 307 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
all 2614
spec 335 364 838
spec 2615 127 2616
spec 2604 5 2617
= 169 1178
imp 2619 89
all 2620
imp 2621 89
imp 865 2255
imp 2622 2623
all 2624
all 2625
imp 2626 89
all 2627
imp 2628 89
* 561 364
s 2630
= 169 2631
imp 2632 89
all 2633
imp 2634 89
* 1 2631
+ 2636 17
= 5 2637
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 2635 2642
imp 2643 89
imp 2389 2255
imp 683 2645
all 2646
all 2647
imp 2648 89
imp 2644 2649
imp 2650 89
imp 2651 89
all 2652
= 216 364
imp 2654 89
all 2655
imp 2656 89
= 59 512
imp 2658 89
all 2659
imp 2660 89
imp 846 2661
imp 229 2662
all 2663
* 563 512
s 2665
= 169 2666
imp 2667 89
all 2668
imp 2669 89
* 1 2666
+ 2671 17
= 5 2672
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
imp 2670 2677
imp 2678 89
= 512 2009
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
imp 2007 2684
imp 2685 89
= 112 2009
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
imp 2007 2691
imp 2692 89
imp 2686 2693
imp 2001 2694
all 2695
all 2696
imp 2697 89
imp 2679 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 846 2703
imp 2664 2704
imp 2657 2705
= 216 512
imp 2707 89
all 2708
imp 2709 89
= 59 519
imp 2711 89
all 2712
imp 2713 89
imp 264 2714
imp 229 2715
all 2716
* 283 519
s 2718
= 169 2719
imp 2720 89
all 2721
imp 2722 89
* 1 2719
+ 2724 17
= 5 2725
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
imp 2723 2730
imp 2731 89
= 519 858
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
imp 856 2737
imp 2738 89
= 112 858
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
imp 856 2744
imp 2745 89
imp 2739 2746
imp 511 2747
all 2748
all 2749
imp 2750 89
imp 2732 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2187 2756
imp 2717 2757
imp 2710 2758
all 2759
= 690 521
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
imp 518 2765
imp 2766 89
imp 2767 535
imp 511 2768
all 2769
all 2770
imp 2771 89
imp 507 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 264 2777
imp 500 2778
imp 493 2779
all 2780
all 2781
spec 551 5 838
spec 2782 112 2783
spec 2760 17 2784
spec 2706 1 2785
mp 359 2786 838
= 8 519
imp 2788 89
all 2789
imp 2790 89
imp 2791 2661
imp 229 2792
spec 2793 1 838
mp 229 2794 838
= 128 512
imp 2796 89
all 2797
imp 2798 89
= 25 364
imp 2800 89
all 2801
imp 2802 89
imp 1503 108
imp 2803 2804
spec 125 1 838
spec 124 112 2806
spec 2805 364 2807
mp 363 2808 838
mp 2799 2809 838
mp 2187 2795 2810
intro 2811
intro 2812
gen 2813
mp 371 2787 2814
= 1456 127
imp 2816 89
all 2817
imp 2818 89
= 25 690
imp 2820 89
all 2821
imp 2822 89
imp 2064 108
imp 2823 2824
spec 124 512 2806
spec 2825 112 2826
= 7 733
imp 2828 89
all 2829
imp 2830 89
+ 738 5
= 690 2832
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
imp 2831 2837
imp 2838 89
= 8 690
imp 2840 89
all 2841
imp 2842 89
imp 2839 2843
= 8 774
imp 2845 89
all 2846
imp 2847 89
imp 2016 2848
all 2849
= 751 318
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 307 2855
imp 2856 89
= 8 751
imp 2858 89
all 2859
imp 2860 89
imp 2857 2861
all 2862
all 2863
spec 556 512 838
spec 2864 364 2865
spec 2850 17 2866
spec 2844 1 2867
mp 2599 2868 838
mp 2791 2827 2869
mp 2819 2870 838
mp 363 2815 2871
= 169 1526
imp 2873 89
all 2874
imp 2875 89
imp 1088 2693
imp 2876 2877
all 2878
all 2879
imp 2880 89
all 2881
imp 2882 89
spec 2881 1 838
= 5 364
imp 2885 89
= 512 776
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
imp 773 2891
imp 2892 89
= 127 776
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
imp 773 2898
imp 2899 89
imp 2893 2900
imp 750 2901
= 364 858
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
imp 856 2907
imp 2908 89
imp 2739 2909
imp 2129 2910
all 2911
spec 2912 5 838
spec 2902 1 2913
mp 683 2914 838
imp 1016 2893
imp 750 2916
imp 1034 2739
imp 2129 2918
all 2919
spec 2920 5 838
spec 2917 1 2921
mp 683 2922 838
mp 865 2923 838
mp 2389 2915 2924
intro 2925
= 25 512
imp 2927 89
all 2928
imp 2929 89
imp 1584 89
imp 2931 850
imp 121 2932
spec 210 5 838
spec 2933 364 2934
imp 905 121
spec 252 5 838
spec 2936 364 2937
mp 2622 2938 838
mp 2930 2935 2939
mp 2886 2940 838
mp 683 2926 2941
mp 2255 838 2942
intro 2943
* 6 690
s 2945
= 169 2946
imp 2947 89
all 2948
imp 2949 89
* 1 2946
+ 2951 17
= 127 2952
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
imp 2950 2957
imp 2958 89
= 1 17
refl 5
law 2961
subst 2960 5 364 838 2962
* 1178 774
s 2964
= 7 2965
imp 2966 89
all 2967
imp 2968 89
* 1 2965
+ 2970 5
= 751 2971
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
imp 2969 2976
imp 2977 89
* 1526 690
s 2979
= 7 2980
imp 2981 89
all 2982
imp 2983 89
* 1 2980
+ 2985 5
= 127 2986
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
imp 2984 2991
imp 2992 89
= 562 2965
imp 2994 89
all 2995
imp 2996 89
+ 2970 127
= 751 2998
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
imp 2997 3003
imp 3004 89
* 1526 751
s 3006
= 979 3007
imp 3008 89
all 3009
imp 3010 89
* 1 3007
+ 3012 364
= 758 3013
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
imp 3011 3018
imp 3019 89
= 7 3007
imp 3021 89
all 3022
imp 3023 89
+ 3012 5
= 758 3025
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 3024 3030
imp 3031 89
= 127 1
imp 3032 3033
imp 3020 3034
s 690
* 3036 758
s 3037
= 169 3038
imp 3039 89
all 3040
imp 3041 89
* 1 3038
+ 3043 17
= 1025 3044
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 3042 3049
imp 3050 89
= 7 3038
imp 3052 89
all 3053
imp 3054 89
+ 3043 5
= 1025 3056
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
imp 3055 3061
imp 3062 89
imp 3063 104
imp 3051 3064
all 3065
spec 1741 364 1762
spec 3066 112 3067
spec 3035 1 3068
mp 3005 3069 838
mp 2978 3070 838
subst 2993 112 1 3071 838
intro 3072
= 169 1768
imp 3074 89
all 3075
imp 3076 89
+ 1773 17
= 758 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 3077 3083
imp 3084 89
= 1 512
refl 364
law 3087
subst 3086 364 5 2963 3088
subst 3085 5 364 3089 838
mp 2978 3073 3090
subst 2959 364 5 2963 3091
mp 2255 838 3092
intro 3093
mp 2886 2944 3094
intro 3095
dne 3096
intro 3097
intro 3098
gen 3099
gen 3100
mp 2626 2884 3101
intro 3102
intro 3103
mp 2648 838 838
intro 3105
intro 3106
mp 2650 838 3107
intro 3108
dne 3109
mp 2648 3104 3110
intro 3111
mp 2644 838 838
intro 3113
intro 3114
mp 2650 838 3115
intro 3116
dne 3117
mp 2644 3112 3118
intro 3119
mp 2651 3120 838
mp 2883 838 3121
intro 3122
gen 3123
mp 2653 2872 3124
intro 3125
dne 3126
mp 2629 838 3127
intro 3128
gen 3129
mp 2601 2618 3130
intro 3131
dne 3132
mp 2592 838 3133
intro 3134
gen 3135
mp 2511 2581 3136
intro 3137
dne 3138
intro 3139
= 25 168
imp 3141 89
all 3142
imp 3143 89
imp 186 108
imp 3144 3145
spec 124 193 2806
spec 3146 17 3147
spec 102 1 838
mp 102 3148 3149
mp 423 3150 838
mp 264 3140 3151
intro 3152
intro 3153
gen 3154
mp 2530 2580 3155
mp 2514 2517 3156
intro 3157
intro 3158
intro 3159
gen 3160
gen 3161
gen 3162
gen 3163
mp 664 2505 3164
intro 3165
+ 470 5
= 3167 364
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
imp 616 3172
imp 3173 89
+ 470 17
= 3175 364
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 460 3180
imp 3181 89
= 665 2631
imp 3183 89
all 3184
imp 3185 89
* 2631 1
+ 3187 112
= 3188 512
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
imp 3186 3193
imp 3194 89
= 7 2631
imp 3196 89
all 3197
imp 3198 89
+ 3187 5
= 3200 512
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
imp 3199 3205
imp 3206 89
imp 3207 1584
imp 3195 3208
* 2666 1
+ 3210 17
= 3211 519
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 2670 3216
imp 3217 89
= 7 2666
imp 3219 89
all 3220
imp 3221 89
+ 3210 5
= 3223 519
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
imp 3222 3228
imp 3229 89
imp 3230 104
imp 3218 3231
all 3232
= 587 690
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
imp 586 3238
imp 3239 89
= 289 690
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 287 3245
imp 3246 89
imp 3247 104
imp 3240 3248
all 3249
all 3250
spec 606 127 838
spec 3251 302 3252
spec 3233 5 3253
spec 3209 1 3254
+ 2636 5
= 512 3256
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 3199 3261
imp 3262 89
imp 3263 3207
* 514 1
+ 3265 5
= 3266 519
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 518 3271
imp 3272 89
imp 528 3273
all 3274
= 690 318
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 307 3280
imp 3281 89
= 309 690
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
imp 307 3287
imp 3288 89
imp 3282 3289
all 3290
all 3291
spec 611 127 838
spec 3292 112 3293
spec 3275 17 3294
spec 3264 5 3295
mp 469 3296 838
mp 3182 3255 3297
spec 3264 1 3295
mp 624 3299 838
mp 3174 3298 3300
intro 3301
intro 3302
gen 3303
gen 3304
gen 3305
gen 3306
gen 3307
mp 631 3166 3308
intro 3309
mp 307 838 838
intro 3311
intro 3312
mp 324 838 3313
intro 3314
dne 3315
mp 307 838 3316
mp 322 838 838
intro 3318
intro 3319
mp 324 838 3320
intro 3321
dne 3322
spec 3177 1 838
* 428 5
+ 3325 17
= 3326 1
= 1 364
refl 127
law 3329
subst 3328 127 318 838 3330
= 3326 42
= 470 461
spec 66 303 838
spec 3333 1 3334
refl 309
law 3336
subst 3332 308 317 3335 3337
subst 3327 318 127 3331 3338
mp 310 3324 3339
intro 3340
mp 3179 838 3341
intro 3342
gen 3343
mp 321 3323 3344
intro 3345
dne 3346
mp 313 3317 3347
intro 3348
intro 3349
gen 3350
gen 3351
gen 3352
gen 3353
mp 612 3310 3354
intro 3355
imp 573 89
all 3357
= 112 17
+ 568 17
= 569 3360
+ 1 127
= 3362 2304
= 127 112
imp 3363 3364
+ 1 364
= 3366 13
= 364 5
imp 3367 3368
all 3369
spec 46 112 838
spec 3370 17 3371
spec 3365 568 3372
* 563 17
+ 3374 127
= 3375 1
* 563 1
+ 3377 112
+ 3374 112
= 3378 3379
imp 264 1584
imp 121 3381
spec 214 5 838
spec 3382 1 3383
= 665 563
imp 3385 89
all 3386
imp 3387 89
= 562 1178
imp 3389 89
all 3390
imp 3391 89
+ 1983 112
= 3393 512
+ 3377 127
= 3395 512
imp 3396 204
imp 3394 3397
imp 3392 3398
= 979 1526
imp 3400 89
all 3401
imp 3402 89
+ 2111 127
= 3404 519
* 1178 1
+ 3406 364
= 3407 519
imp 3408 204
imp 3405 3409
imp 3403 3410
all 3411
= 1338 3036
imp 3413 89
all 3414
imp 3415 89
+ 2313 364
= 3417 690
* 1526 1
+ 3419 17
= 3420 690
imp 3421 204
imp 3418 3422
imp 3416 3423
all 3424
all 3425
s 774
= 562 3427
imp 3428 89
all 3429
imp 3430 89
* 3036 5
+ 3432 112
= 3433 774
* 3036 1
+ 3435 17
= 3436 774
imp 3437 204
imp 3434 3438
imp 3431 3439
all 3440
all 3441
all 3442
= 569 751
= 572 751
imp 3445 204
imp 3444 3446
imp 567 3447
all 3448
all 3449
all 3450
all 3451
spec 581 364 838
spec 3452 127 3453
spec 3443 17 3454
spec 3426 112 3455
spec 3412 1 3456
spec 3399 5 3457
mp 3388 3458 838
mp 573 3459 838
mp 570 3460 838
mp 108 3384 3461
= 979 1178
imp 3463 89
all 3464
imp 3465 89
= 3375 512
= 3378 512
imp 3468 264
imp 3467 3469
imp 3466 3470
= 1338 1526
imp 3472 89
all 3473
imp 3474 89
+ 2111 364
= 3476 519
+ 3406 127
= 3478 519
imp 3479 204
imp 3477 3480
imp 3475 3481
all 3482
= 1527 3036
imp 3484 89
all 3485
imp 3486 89
+ 2313 512
= 3488 690
imp 3489 3422
imp 3487 3490
all 3491
all 3492
spec 3443 112 3454
spec 3493 17 3494
spec 3483 5 3495
spec 3471 1 3496
mp 567 3497 838
mp 570 3498 838
mp 573 3499 838
mp 204 3462 3500
subst 2960 5 1 3501 2962
subst 1684 1 5 3502 1785
refl 3360
law 3504
subst 3380 5 1 3503 3505
= 1 3393
refl 572
law 3508
subst 3507 572 364 838 3509
subst 1524 572 3360 3506 3510
subst 3376 364 3360 3511 838
mp 3361 3373 3512
mp 3359 838 3513
intro 3514
gen 3515
mp 3358 838 3516
intro 3517
dne 3518
mp 37 838 3519
intro 3520
gen 3521
mp 590 838 3522
intro 3523
dne 3524
intro 3525
mp 598 838 838
intro 3527
intro 3528
mp 600 838 3529
intro 3530
dne 3531
mp 598 3526 3532
intro 3533
mp 287 838 838
intro 3535
intro 3536
mp 600 838 3537
intro 3538
dne 3539
mp 287 3534 3540
intro 3541
mp 601 3542 838
intro 3543
mp 591 838 838
intro 3545
intro 3546
mp 593 838 3547
intro 3548
dne 3549
mp 591 3544 3550
intro 3551
mp 586 838 838
intro 3553
intro 3554
mp 593 838 3555
intro 3556
dne 3557
mp 586 3552 3558
intro 3559
mp 594 3560 838
intro 3561
intro 3562
gen 3563
gen 3564
gen 3565
gen 3566
mp 607 3356 3567
intro 3568
s 3375
+ 3570 1
= 3571 3375
imp 3572 89
all 3573
imp 3574 89
spec 181 569 838
+ 3393 1
= 3577 3375
imp 3578 89
all 3579
imp 3580 89
= 3571 3393
imp 3582 89
all 3583
imp 3584 89
* 1178 112
+ 3586 364
s 3587
+ 3588 1
* 1178 17
+ 3590 127
= 3589 3591
imp 3592 89
all 3593
imp 3594 89
+ 3591 1
= 3596 5
imp 3597 89
all 3598
imp 3599 89
= 3589 5
imp 3601 89
all 3602
imp 3603 89
imp 3600 3604
imp 3595 3605
* 1526 127
+ 3607 512
s 3608
+ 3609 1
= 3610 17
imp 3611 89
all 3612
imp 3613 89
= 3610 5
imp 3615 89
all 3616
imp 3617 89
imp 108 3618
imp 3614 3619
all 3620
s 569
spec 125 3622 838
spec 3621 572 3623
spec 3606 569 3624
+ 3374 563
+ 3626 1
= 3627 3393
imp 3628 89
all 3629
imp 3630 89
= 3571 3626
imp 3632 89
all 3633
imp 3634 89
+ 3586 1178
= 3589 3636
imp 3637 89
all 3638
imp 3639 89
+ 3636 1
= 3641 5
imp 3642 89
all 3643
imp 3644 89
imp 3645 3604
imp 3640 3646
+ 568 561
spec 3621 3648 3623
spec 3647 572 3649
+ 3374 561
+ 3651 1
= 3652 3626
imp 3653 89
all 3654
imp 3655 89
= 3571 3651
imp 3657 89
all 3658
imp 3659 89
+ 3586 563
= 3589 3661
imp 3662 89
all 3663
imp 3664 89
+ 3661 1
= 3666 5
imp 3667 89
all 3668
imp 3669 89
imp 3670 3604
imp 3665 3671
+ 568 283
spec 3621 3673 3623
spec 3672 3648 3674
= 3622 3673
= 3570 1
imp 3677 3604
spec 110 3622 838
spec 3678 3673 3679
= 1 3651
addS 568 112
law 3682
refl 3673
law 3684
subst 3681 3673 3622 3683 3685
mp 3676 3680 3686
mp 3660 3675 3687
+ 3374 1
= 3689 3374
imp 3690 89
all 3691
imp 3692 89
+ 3586 1
= 3694 3586
imp 3695 89
all 3696
imp 3697 89
+ 3586 5
= 3666 3699
imp 3700 89
all 3701
imp 3702 89
imp 987 3703
imp 3698 3704
+ 3607 1
= 3706 3607
imp 3707 89
all 3708
imp 3709 89
+ 3607 17
+ 3711 1
+ 3607 5
= 3712 3713
imp 3714 89
all 3715
imp 3716 89
imp 108 3717
imp 3710 3718
all 3719
* 3036 364
+ 3721 1
= 3722 112
imp 3723 89
all 3724
imp 3725 89
+ 3721 17
+ 3727 1
= 3728 135
imp 3729 89
all 3730
imp 3731 89
imp 108 3732
imp 3726 3733
all 3734
all 3735
spec 144 568 838
spec 3736 568 3737
spec 3720 283 3738
spec 3705 561 3739
spec 92 568 838
mp 3693 3740 3741
mp 567 3742 838
mp 3656 3688 3743
mp 3635 3650 3744
+ 1983 1
= 3746 3393
imp 3747 89
all 3748
imp 3749 89
= 3627 1983
imp 3751 89
all 3752
imp 3753 89
= 3641 3590
imp 3755 89
all 3756
imp 3757 89
+ 3590 1
= 3759 5
imp 3760 89
all 3761
imp 3762 89
imp 3763 3645
imp 3758 3764
+ 3607 1526
+ 3766 1
= 3767 17
imp 3768 89
all 3769
imp 3770 89
= 3767 5
imp 3772 89
all 3773
imp 3774 89
imp 108 3775
imp 3771 3776
all 3777
spec 125 3648 838
spec 3778 571 3779
spec 3765 572 3780
* 563 168
+ 3782 1
= 3783 1983
imp 3784 89
all 3785
imp 3786 89
= 3627 3782
imp 3788 89
all 3789
imp 3790 89
* 1178 283
= 3641 3792
imp 3793 89
all 3794
imp 3795 89
+ 3792 1
= 3797 5
imp 3798 89
all 3799
imp 3800 89
imp 3801 3645
imp 3796 3802
* 561 6
spec 3778 3804 3779
spec 3803 571 3805
= 3648 3804
= 3626 1
imp 3808 3645
spec 110 3648 838
spec 3809 3804 3810
= 1 3782
mulS 561 5
law 3813
refl 3804
law 3815
subst 3812 3804 3648 3814 3816
mp 3807 3811 3817
mp 3791 3806 3818
= 979 563
imp 3820 89
all 3821
imp 3822 89
= 1338 1178
imp 3824 89
all 3825
imp 3826 89
= 3797 2111
imp 3828 89
all 3829
imp 3830 89
imp 850 3831
imp 3827 3832
= 1527 1526
imp 3834 89
all 3835
imp 3836 89
* 1526 17
+ 3838 1
= 3839 2313
imp 3840 89
all 3841
imp 3842 89
imp 108 3843
imp 3837 3844
all 3845
+ 3036 1
= 3847 112
imp 3848 89
all 3849
imp 3850 89
* 3036 17
+ 3852 1
= 3853 148
imp 3854 89
all 3855
imp 3856 89
imp 108 3857
imp 3851 3858
all 3859
all 3860
spec 157 561 838
spec 3861 561 3862
spec 3846 6 3863
spec 3833 1 3864
spec 92 561 838
mp 3823 3865 3866
mp 186 3867 838
mp 3787 3819 3868
mp 3754 3781 3869
= 572 572
spec 3748 17 838
mp 3871 3872 3509
intro 3873
mp 3750 3870 3874
mp 3631 3745 3875
mp 3585 3625 3876
= 572 569
= 3393 1
imp 3879 3600
spec 110 572 838
spec 3880 569 3881
= 1 3375
refl 569
law 3884
subst 3883 569 364 838 3885
subst 3879 364 569 3886 838
mp 3878 3882 3887
mp 3581 3877 3888
mp 3575 3576 3889
intro 3890
imp 204 89
spec 559 1 838
spec 558 5 3893
mp 3892 3894 838
mp 186 3891 3895
intro 3896
dne 3897
intro 3898
intro 3899
intro 3900
gen 3901
gen 3902
gen 3903
gen 3904
gen 3905
gen 3906
mp 582 3569 3907
intro 3908
imp 1684 89
spec 210 1 838
spec 209 5 3911
imp 272 264
spec 206 5 838
spec 3913 1 3914
mp 200 3915 838
mp 204 3912 3916
spec 1585 1 1586
subst 1684 1 5 838 1785
mp 104 3918 3919
mp 108 838 3920
intro 3921
mp 3910 3917 3922
intro 3923
gen 3924
gen 3925
mp 560 3909 3926
intro 3927
+ 5 317
= 3929 127
spec 2801 317 838
* 5 428
+ 17 3932
= 3933 1
= 25 42
spec 15 5 838
spec 3935 317 3936
subst 3934 318 127 3331 3937
mp 3930 3931 3938
intro 3939
mp 2803 838 3940
intro 3941
gen 3942
mp 321 3323 3943
intro 3944
dne 3945
intro 3946
gen 3947
gen 3948
gen 3949
gen 3950
mp 557 3928 3951
intro 3952
= 7 127
imp 3954 89
all 3955
imp 3956 89
* 6 364
s 3958
* 3959 1
* 2631 17
s 3961
= 3960 3962
imp 3963 89
all 3964
imp 3965 89
imp 3957 3966
all 3967
imp 3968 89
all 3969
imp 204 368
imp 229 3971
all 3972
* 6 512
s 3974
* 3975 1
* 2360 17
s 3977
= 3976 3978
imp 3979 89
all 3980
imp 3981 89
imp 423 3982
all 3983
imp 3984 89
all 3985
imp 3986 89
imp 3973 3987
imp 359 3988
spec 442 17 838
spec 3989 5 3990
mp 493 3991 838
mp 500 3992 838
+ 2636 112
= 5 3994
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
imp 3186 3999
imp 4000 89
imp 699 2255
imp 683 4002
all 4003
all 4004
imp 4005 89
imp 4001 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
s 3325
* 427 364
+ 4013 17
* 4012 4014
+ 364 4015
= 4016 462
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
imp 460 4021
imp 4022 89
* 2666 112
s 4024
* 2665 519
+ 4026 127
* 4025 4027
+ 519 4028
= 4029 521
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
imp 518 4034
imp 4035 89
imp 528 4036
imp 511 4037
all 4038
all 4039
imp 4040 89
imp 4023 4041
imp 4042 89
s 308
* 302 127
+ 4045 5
* 4044 4046
+ 127 4047
spec 4009 4048 838
= 25 427
imp 4050 89
all 4051
imp 4052 89
imp 121 905
spec 175 5 838
spec 4054 302 4055
= 128 427
imp 4057 89
all 4058
imp 4059 89
= 25 127
imp 4061 89
all 4062
imp 4063 89
= 113 364
imp 4065 89
all 4066
imp 4067 89
imp 1503 121
imp 4068 4069
spec 1578 112 1580
spec 4070 302 4071
mp 4064 4072 838
* 51 127
+ 4074 1
= 4075 427
imp 4076 89
all 4077
imp 4078 89
= 128 4074
imp 4080 89
all 4081
imp 4082 89
* 51 364
= 1106 4084
imp 4085 89
all 4086
imp 4087 89
+ 4084 1
= 4089 5
imp 4090 89
all 4091
imp 4092 89
imp 4093 1503
imp 4088 4094
* 51 112
spec 1512 4096 1513
spec 4095 302 4097
= 112 4096
imp 3033 1503
spec 110 112 838
spec 4100 4096 4101
= 1 4074
spec 56 112 838
refl 4096
law 4105
subst 4103 4096 112 4104 4106
mp 4099 4102 4107
mp 4083 4098 4108
= 216 283
imp 4110 89
all 4111
imp 4112 89
= 216 561
imp 4114 89
all 4115
imp 4116 89
= 4089 568
imp 4118 89
all 4119
imp 4120 89
imp 1503 4121
imp 4117 4122
= 216 563
imp 4124 89
all 4125
imp 4126 89
* 51 17
+ 4128 1
= 4129 1983
imp 4130 89
all 4131
imp 4132 89
imp 108 4133
imp 4127 4134
all 4135
= 4129 148
imp 4137 89
all 4138
imp 4139 89
imp 108 4140
imp 493 4141
all 4142
all 4143
spec 157 51 838
spec 4144 168 4145
spec 4136 112 4146
spec 4123 112 4147
spec 220 17 838
mp 4113 4148 4149
mp 890 4150 892
mp 4079 4109 4151
mp 4060 4073 4152
mp 4053 4056 4153
mp 460 838 4154
* 1 4046
+ 4156 127
* 4157 303
+ 4158 5
= 4048 4159
spec 4018 4157 838
s 470
* 4162 4014
+ 364 4163
* 1 4014
+ 4165 364
* 4166 428
+ 4167 17
= 4164 4168
s 3187
* 2630 512
+ 4171 5
* 4170 4172
+ 512 4173
* 1 4172
+ 4175 512
* 4176 2631
+ 4177 5
= 4174 4178
all 4179
s 3210
* 2665 17
+ 4182 5
* 4181 4183
+ 17 4184
* 1 4183
+ 4186 17
* 4187 2666
+ 4188 5
= 4185 4189
all 4190
all 4191
spec 455 302 838
spec 4192 127 4193
spec 4180 5 4194
spec 4169 1 4195
mp 4160 4161 4196
intro 4197
mp 4020 4155 4198
intro 4199
mp 4023 838 4200
= 3265 4028
imp 4202 89
all 4203
imp 4204 89
= 690 2725
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
imp 2723 4210
imp 4211 89
* 2719 1
= 4213 5
imp 4214 89
all 4215
imp 4216 89
+ 690 5
= 4218 2725
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
imp 2723 4223
imp 4224 89
imp 4217 4225
imp 4212 4226
+ 4171 112
* 3962 4228
* 561 690
s 4230
= 169 4231
imp 4232 89
all 4233
imp 4234 89
* 1 4231
+ 4236 17
= 774 4237
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
imp 4235 4242
imp 4243 89
* 4231 1
= 4245 5
imp 4246 89
all 4247
imp 4248 89
+ 774 5
= 4250 4237
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
imp 4235 4255
imp 4256 89
imp 4249 4257
imp 4244 4258
all 4259
= 169 2397
imp 4261 89
all 4262
imp 4263 89
+ 2402 17
= 751 4265
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
imp 4264 4270
imp 4271 89
* 2397 1
= 4273 5
imp 4274 89
all 4275
imp 4276 89
+ 751 5
= 4278 4265
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
imp 4264 4283
imp 4284 89
imp 4277 4285
imp 4272 4286
all 4287
all 4288
= 758 462
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
imp 460 4294
imp 4295 89
+ 758 5
= 4297 462
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
imp 460 4302
imp 4303 89
imp 474 4304
imp 4296 4305
all 4306
all 4307
all 4308
spec 488 512 838
spec 4309 364 4310
spec 4289 5 4311
spec 4260 1 4312
spec 4227 4229 4313
mp 528 4314 838
= 3265 4025
imp 4316 89
all 4317
imp 4318 89
* 1178 519
s 4320
* 4321 127
s 4322
= 4213 4323
imp 4324 89
all 4325
imp 4326 89
* 4323 5
= 4213 4328
imp 4329 89
all 4330
imp 4331 89
imp 4327 4332
= 4245 17
imp 4334 89
all 4335
imp 4336 89
= 4245 69
imp 4338 89
all 4339
imp 4340 89
imp 4337 4341
all 4342
spec 249 3959 838
spec 4343 3962 4344
spec 4333 4228 4345
= 7 512
imp 4347 89
all 4348
imp 4349 89
* 6 519
s 4351
* 4352 1
= 4353 4323
imp 4354 89
all 4355
imp 4356 89
imp 4350 4357
spec 4358 5 838
mp 511 4359 838
mp 4319 4346 4360
mp 4205 4315 4361
intro 4362
intro 4363
gen 4364
gen 4365
mp 4040 4201 4366
intro 4367
mp 4043 4049 4368
intro 4369
mp 4011 838 4370
intro 4371
gen 4372
mp 3970 3993 4373
intro 4374
dne 4375
intro 4376
intro 4377
intro 4378
gen 4379
gen 4380
gen 4381
gen 4382
mp 552 3953 4383
intro 4384
mp 460 838 838
intro 4386
intro 4387
mp 468 838 4388
intro 4389
dne 4390
mp 460 838 4391
mp 466 838 838
intro 4393
intro 4394
mp 468 838 4395
intro 4396
dne 4397
+ 512 17
= 4399 3994
imp 4400 89
all 4401
imp 4402 89
= 3187 17
imp 4404 89
all 4405
+ 519 112
+ 2671 127
= 4407 4408
imp 4409 89
all 4410
imp 4411 89
* 8 2631
+ 4413 112
= 4399 4414
spec 4410 8 838
* 18 2666
+ 4417 127
= 2304 4418
* 5 2631
+ 4420 112
= 1 519
refl 512
law 4423
subst 4422 512 4421 838 4424
* 17 2666
+ 4426 127
+ 4427 1
= 4428 4418
= 1 112
* 2666 5
= 1 4431
refl 3187
law 4433
subst 4432 3187 17 838 4434
refl 17
law 4436
subst 4430 17 3187 4435 4437
+ 4427 4431
= 4439 1
* 127 364
* 1 4441
* 1 364
* 5 4441
* 5 364
+ 4445 112
+ 4444 4446
+ 5 4447
+ 4443 4448
+ 4442 4449
+ 1 4450
= 1 4418
= 4418 1
+ 4444 4445
+ 5 4454
+ 4443 4455
+ 4442 4456
+ 1 4457
+ 4458 112
* 364 512
* 5 4460
* 5 512
* 17 4460
* 17 512
+ 4463 4464
+ 17 4465
+ 4462 4466
+ 4461 4467
+ 5 4468
+ 4469 127
= 4470 1
+ 4457 112
+ 1 4472
+ 4468 127
+ 5 4474
= 4475 8
= 4474 1
+ 4456 112
+ 4442 4478
+ 4467 127
+ 4461 4480
+ 4461 1
= 4481 4482
= 4480 1
+ 4455 112
+ 4443 4485
+ 4466 127
+ 4462 4487
+ 4462 1
= 4488 4489
= 4487 1
+ 4454 112
+ 5 4492
+ 4465 127
+ 17 4494
= 4495 25
+ 4465 1
+ 4464 1
+ 4463 4498
= 4497 4499
* 512 519
* 112 4501
+ 4502 5
+ 4503 1
+ 4502 8
= 4504 4505
all 4506
spec 23 4444 838
spec 4507 4445 4508
spec 4500 112 4509
refl 4493
law 4511
subst 4496 4492 4447 4510 4512
+ 4466 1
+ 17 4497
= 4514 4515
+ 112 8
= 159 4517
all 4518
spec 23 5 838
spec 4519 4454 4520
spec 4516 112 4521
subst 4491 4493 4448 4513 4522
refl 4486
law 4524
subst 4490 4485 4448 4523 4525
+ 4467 1
+ 4462 4514
= 4527 4528
* 17 519
+ 4530 5
+ 4531 1
+ 4530 8
= 4532 4533
all 4534
spec 23 4443 838
spec 4535 4455 4536
spec 4529 112 4537
subst 4484 4486 4449 4526 4538
refl 4479
law 4540
subst 4483 4478 4449 4539 4541
+ 4468 1
+ 4461 4527
= 4543 4544
* 17 4501
+ 4546 5
+ 4547 1
+ 4546 8
= 4548 4549
all 4550
spec 23 4442 838
spec 4551 4456 4552
spec 4545 112 4553
subst 4477 4479 4450 4542 4554
refl 4473
law 4556
subst 4476 4472 4450 4555 4557
+ 4469 1
+ 5 4543
= 4559 4560
spec 23 1 838
spec 22 4457 4562
spec 4561 112 4563
subst 4471 4473 4451 4558 4564
= 4418 3362
= 4417 1
+ 4441 364
+ 51 4568
* 13 4569
+ 5 17
+ 4460 512
+ 51 4572
* 4571 4573
= 4574 1
+ 4442 4443
+ 1 4576
+ 4577 4455
+ 4461 4462
+ 5 4579
+ 4580 4466
= 4581 1
+ 4576 4455
+ 1 4583
+ 4579 4466
+ 5 4585
= 4586 8
+ 4579 1
+ 4461 4489
= 4588 4589
spec 4551 4443 4552
spec 4590 4455 4591
refl 4584
law 4593
subst 4587 4583 4457 4592 4594
+ 4580 1
+ 5 4588
= 4596 4597
spec 22 4576 4562
spec 4598 4455 4599
subst 4582 4584 4458 4595 4600
* 1 4569
* 5 4569
+ 4602 4603
* 5 4573
* 17 4573
+ 4605 4606
= 4607 1
+ 4577 4603
+ 4580 4606
= 4610 4596
= 4606 1
* 5 51
* 5 4568
+ 4613 4614
* 17 51
* 17 4572
+ 4616 4617
= 4618 1
+ 5 4614
+ 17 4617
= 4621 25
+ 4460 1
* 17 4623
+ 4463 70
= 4624 4625
* 112 8
+ 148 238
= 4627 4628
all 4629
spec 74 5 838
spec 4630 4441 4631
spec 4626 364 4632
refl 4620
law 4634
subst 4622 4614 4454 4633 4635
+ 1 4617
= 4618 4637
spec 53 5 838
refl 4615
law 4640
subst 4638 4613 5 4639 4641
subst 4619 4620 4455 4636 4642
* 17 216
+ 4616 70
= 4644 4645
spec 4630 51 4631
spec 4646 4568 4647
subst 4612 4615 4455 4643 4648
refl 4609
law 4650
subst 4611 4603 4455 4649 4651
+ 1 4606
= 4607 4653
= 4605 1
* 1 4568
+ 52 4656
* 5 4572
+ 4613 4658
= 4659 1
+ 1 4656
+ 5 4658
= 4662 8
* 5 4623
+ 4461 59
= 4664 4665
spec 74 1 838
spec 73 4441 4667
spec 4666 364 4668
refl 4661
law 4670
subst 4663 4656 4576 4669 4671
+ 1 4658
= 4659 4673
spec 53 1 838
refl 4657
law 4676
subst 4674 52 1 4675 4677
subst 4660 4661 4577 4672 4678
* 5 216
+ 4613 59
= 4680 4681
spec 73 51 4667
spec 4682 4568 4683
subst 4655 4657 4577 4679 4684
refl 4604
law 4686
subst 4654 4602 4577 4685 4687
subst 4608 4609 4578 4652 4688
* 4571 1
+ 59 70
= 4690 4691
spec 80 1 838
spec 79 5 4693
spec 4692 4569 4694
subst 4575 4604 4578 4689 4695
subst 4575 4578 4458 4601 4696
* 13 2631
* 4571 2666
= 4699 4690
= 2666 1
+ 4568 51
+ 4572 51
= 4703 1
+ 51 364
+ 4441 4705
+ 4460 216
+ 51 4623
= 4707 4708
+ 4501 8
+ 4501 1
+ 5 4711
= 4710 4712
all 4713
spec 34 4441 838
spec 4714 51 4715
spec 4709 364 4716
+ 364 51
+ 4441 4718
+ 512 51
+ 4460 4720
= 4721 4623
+ 1 512
= 1111 4723
spec 15 364 838
spec 4724 51 4725
refl 4719
law 4727
subst 4722 4718 4705 4726 4728
+ 4572 1
+ 4460 1111
= 4730 4731
+ 4501 5
+ 4733 1
= 4734 4710
all 4735
spec 23 4441 838
spec 4736 364 4737
spec 4732 51 4738
subst 4704 4719 4706 4729 4739
subst 4704 4706 4569 4717 4740
s 4568
= 1 4703
+ 4568 0
s 4744
+ 4572 0
s 4746
= 4747 193
add0 4568
law 4749
refl 4745
law 4751
subst 4748 4744 4568 4750 4752
addS 4568 0
law 4754
subst 4704 4745 4742 4753 4755
refl 4702
law 4757
subst 4743 4702 4742 4756 4758
= 2666 193
= 2665 1
+ 51 127
* 4762 364
* 4705 512
= 4764 1
+ 364 4441
spec 4724 4441 4725
+ 4084 4441
* 51 512
+ 4769 4460
+ 1 4460
= 4770 4771
spec 56 364 838
refl 4768
law 4774
subst 4772 4084 364 4773 4775
* 4705 1
* 364 1
+ 55 4778
= 4777 4779
+ 51 5
* 4781 1
+ 55 59
= 4782 4783
all 4784
spec 80 51 838
spec 4785 127 4786
spec 4780 364 4787
subst 4765 4768 4766 4776 4788
subst 4765 4766 4568 4767 4789
* 1 512
= 2665 4791
= 563 1
+ 127 51
= 1106 3366
spec 15 127 838
spec 4795 51 4796
= 1 4718
= 4718 1
s 1611
+ 364 0
s 4801
= 4802 193
add0 127
law 4804
refl 4800
law 4806
subst 4803 1611 127 4805 4807
addS 127 0
law 4809
subst 4799 4800 561 4808 4810
refl 4794
law 4812
subst 4798 4794 561 4811 4813
subst 4793 4794 4762 4797 4814
refl 2630
law 4816
subst 4792 561 4762 4815 4817
subst 4761 4763 4568 4790 4818
refl 2631
law 4820
subst 4760 2630 4568 4819 4821
subst 4701 4742 4702 4759 4822
subst 4701 4702 4569 4741 4823
refl 4698
law 4825
subst 4700 2631 4569 4824 4826
= 4417 2671
spec 3935 1 3936
refl 4413
law 4830
subst 4828 8 13 4829 4831
subst 4567 4698 4570 4827 4832
subst 4567 4570 4458 4697 4833
refl 4414
law 4835
subst 4566 4413 4458 4834 4836
subst 4453 4459 4451 4565 4837
subst 4452 4414 4451 4838 4836
+ 4448 4577
+ 4464 127
+ 4463 4841
+ 17 4842
+ 4843 4580
= 4844 1
+ 4443 4447
+ 4442 4846
+ 1 4847
+ 5 4848
+ 4462 4842
+ 4461 4850
+ 5 4851
+ 17 4852
= 4853 1
+ 5 4847
+ 1 4855
+ 17 4851
+ 5 4857
= 4858 8
= 4857 1
+ 5 4846
+ 4442 4861
+ 17 4850
+ 4461 4863
= 4864 4482
+ 17 4489
+ 4462 25
= 4866 4867
+ 5 113
= 4517 4869
all 4870
spec 34 5 838
spec 4871 4443 4872
spec 4868 4447 4873
refl 4862
law 4875
subst 4865 4861 4449 4874 4876
+ 17 4482
+ 4461 25
= 4878 4879
spec 4871 4442 4872
spec 4880 4846 4881
subst 4860 4862 4450 4877 4882
refl 4856
law 4884
subst 4859 4855 4450 4883 4885
spec 4871 1 4872
spec 32 4847 4887
subst 4854 4856 4451 4886 4888
+ 4447 4577
+ 5 4890
+ 4842 4580
+ 17 4892
= 4893 25
= 4892 1
+ 4443 4446
+ 4442 4896
+ 1 4897
+ 4444 4898
+ 4462 4841
+ 4461 4900
+ 5 4901
+ 4463 4902
= 4903 1
+ 4444 4897
+ 1 4905
+ 4463 4901
+ 5 4907
= 4908 8
= 4907 1
+ 4444 4896
+ 4442 4911
+ 4463 4900
+ 4461 4913
= 4914 4482
+ 4463 4489
+ 4463 1
+ 4462 4917
= 4916 4918
+ 4502 1
+ 5 4920
= 4505 4921
all 4922
spec 34 4444 838
spec 4923 4443 4924
spec 4919 4446 4925
refl 4912
law 4927
subst 4915 4911 4846 4926 4928
+ 4463 4482
+ 4461 4917
= 4930 4931
spec 4923 4442 4924
spec 4932 4896 4933
subst 4910 4912 4847 4929 4934
refl 4906
law 4936
subst 4909 4905 4847 4935 4937
+ 4463 8
+ 5 4917
= 4939 4940
spec 4923 1 4924
spec 4941 4897 4942
subst 4904 4906 4848 4938 4943
+ 4446 4577
+ 4444 4945
+ 4841 4580
+ 4463 4947
= 4948 4917
= 4947 1
+ 4443 112
+ 4442 4951
+ 1 4952
+ 4445 4953
+ 4462 127
+ 4461 4955
+ 5 4956
+ 4464 4957
= 4958 1
+ 4445 4952
+ 1 4960
+ 4464 4956
+ 5 4962
= 4963 8
= 4962 1
+ 4445 4951
+ 4442 4966
+ 4464 4955
+ 4461 4968
= 4969 4482
+ 4464 4489
+ 4462 4498
= 4971 4972
* 112 519
+ 4974 8
+ 4974 1
+ 5 4976
= 4975 4977
all 4978
spec 34 4445 838
spec 4979 4443 4980
spec 4973 112 4981
refl 4967
law 4983
subst 4970 4966 4896 4982 4984
+ 4464 4482
+ 4461 4498
= 4986 4987
spec 4979 4442 4980
spec 4988 4951 4989
subst 4965 4967 4897 4985 4990
refl 4961
law 4992
subst 4964 4960 4897 4991 4993
+ 4464 8
+ 5 4498
= 4995 4996
spec 4979 1 4980
spec 4997 4952 4998
subst 4959 4961 4898 4994 4999
+ 112 4577
+ 4445 5001
+ 127 4580
+ 4464 5003
= 5004 4498
= 5003 1
+ 112 4576
+ 1 5007
+ 127 4579
+ 5 5009
= 5010 8
= 5009 1
+ 112 4443
+ 4442 5013
+ 127 4462
+ 4461 5015
= 5016 4482
= 128 3362
spec 15 112 838
spec 5018 4443 5019
refl 5014
law 5021
subst 5017 5013 4951 5020 5022
+ 127 4482
+ 4461 128
= 5024 5025
+ 364 8
+ 5 1106
= 5027 5028
all 5029
spec 34 112 838
spec 5030 4442 5031
spec 5026 4443 5032
subst 5012 5014 4952 5023 5033
refl 5008
law 5035
subst 5011 5007 4952 5034 5036
+ 127 8
+ 5 128
= 5038 5039
spec 5030 1 5031
spec 5040 4576 5041
subst 5006 5008 4953 5037 5042
refl 5002
law 5044
subst 5005 5001 4953 5043 5045
+ 4841 1
+ 4464 128
= 5047 5048
+ 4974 5
+ 5050 1
= 5051 4975
all 5052
spec 23 4445 838
spec 5053 112 5054
spec 5049 4577 5055
subst 4950 5002 4954 5046 5056
subst 4950 4954 4898 5000 5057
refl 4946
law 5059
subst 4949 4945 4898 5058 5060
+ 4842 1
+ 4463 5047
= 5062 5063
spec 4507 4446 4508
spec 5064 4577 5065
subst 4895 4946 4899 5061 5066
subst 4895 4899 4848 4944 5067
refl 4891
law 5069
subst 4894 4890 4848 5068 5070
+ 4843 1
+ 17 5062
= 5072 5073
spec 4519 4447 4520
spec 5074 4577 5075
subst 4845 4891 4849 5071 5076
subst 4845 4849 4451 4889 5077
+ 4448 3187
+ 4843 4431
= 5080 5072
= 4431 1
* 4569 1
* 4573 5
= 5084 1
* 4568 1
+ 55 5086
* 51 5
* 4572 5
+ 5088 5089
= 5090 1
+ 1 5086
+ 5 5089
= 5093 8
= 5089 1
* 4441 1
+ 5096 4778
* 4460 5
* 512 5
+ 5098 5099
= 5100 1
+ 4442 4778
+ 4461 5099
= 5103 4482
* 512 1
= 5105 4791
spec 66 364 838
spec 5106 1 5107
refl 5102
law 5109
subst 5104 4778 4443 5108 5110
+ 1 5099
= 5100 5112
= 5098 1
* 127 4443
* 364 4462
= 5116 1
* 1 127
* 5118 364
* 4445 1
* 5 4778
= 5120 5121
spec 86 1 838
spec 85 127 5123
spec 5122 364 5124
* 127 1
* 5126 364
* 364 5
* 5128 512
= 5129 4791
= 4778 4443
spec 66 127 838
spec 5131 1 5132
refl 5127
law 5134
subst 5130 5126 5118 5133 5135
= 1 5129
* 5128 1
* 364 59
= 5138 5139
* 5099 1
* 512 59
= 5141 5142
all 5143
spec 86 127 838
spec 5144 1 5145
spec 5140 364 5146
subst 5137 5127 5115 5147 5135
subst 5117 5127 5119 5136 5148
subst 5117 5119 4442 5125 5149
* 127 4778
* 364 5099
= 5152 4778
refl 5151
law 5154
subst 5153 4778 4443 5108 5155
* 4460 1
* 364 5105
= 5157 5158
spec 5144 364 5145
spec 5159 1 5160
subst 5114 5151 5115 5156 5161
subst 5114 5115 4442 5150 5162
refl 5097
law 5164
subst 5113 5096 4442 5163 5165
subst 5101 5102 4576 5111 5166
* 4572 1
+ 5157 5105
= 5168 5169
* 4733 1
* 4501 1
+ 5172 59
= 5171 5173
all 5174
spec 80 4441 838
spec 5175 364 5176
spec 5170 1 5177
subst 5095 5097 4576 5167 5178
refl 5092
law 5180
subst 5094 5086 4576 5179 5181
+ 1 5089
= 5090 5183
spec 56 1 838
refl 5087
law 5186
subst 5184 55 1 5185 5187
subst 5091 5092 4577 5182 5188
* 4573 1
+ 55 5168
= 5190 5191
spec 4785 4568 4786
spec 5192 1 5193
subst 5085 5087 4577 5189 5194
= 4431 64
subst 5196 2631 4569 4824 4434
subst 5082 5083 4577 5195 5197
refl 5079
law 5199
subst 5081 3187 4577 5198 5200
+ 1 4431
= 4439 5202
= 4427 1
= 4427 3362
= 4426 1
= 4426 70
refl 4420
law 5208
subst 5207 2631 4569 4824 5209
subst 5206 4603 4455 4649 5210
refl 4421
law 5212
subst 5205 4420 4455 5211 5213
subst 5204 4485 4448 4523 5214
+ 4421 3187
refl 5216
law 5217
subst 5203 4421 4448 5215 5218
subst 4440 5079 4840 5201 5219
subst 4440 4840 4451 5078 5220
subst 4440 4451 4414 4839 5221
subst 4429 3187 17 4438 5222
subst 4419 4421 512 4425 5223
mp 4415 4416 5224
intro 5225
mp 4412 838 5226
intro 5227
gen 5228
mp 4406 838 5229
intro 5230
dne 5231
mp 4403 838 5232
intro 5233
gen 5234
mp 465 4398 5235
intro 5236
dne 5237
mp 479 4392 5238
intro 5239
intro 5240
intro 5241
gen 5242
gen 5243
gen 5244
gen 5245
gen 5246
mp 489 4385 5247
intro 5248
* 127 112
+ 5250 17
* 666 5251
+ 112 5252
= 5253 1
* 5 112
* 1 5255
* 17 112
* 1 5257
* 112 112
* 17 5259
* 1 5260
+ 17 5257
+ 5 5262
+ 5261 5263
+ 5258 5264
+ 5256 5265
+ 64 5266
* 5 5251
+ 5268 112
* 5269 561
+ 5270 17
= 1 5271
= 5271 1
+ 5261 5262
+ 5258 5274
+ 5256 5275
+ 64 5276
+ 5277 5
* 5 17
* 17 127
* 5 5280
* 112 127
* 5 5282
* 127 127
* 112 5284
* 5 5285
+ 112 5282
+ 5286 5287
+ 5283 5288
+ 5281 5289
+ 5279 5290
+ 5291 17
= 5292 1
+ 5276 5
+ 64 5294
+ 5290 17
+ 5279 5296
+ 5279 1
= 5297 5298
= 5296 1
+ 5275 5
+ 5256 5301
+ 5289 17
+ 5281 5303
+ 5281 1
= 5304 5305
= 5303 1
+ 5274 5
+ 5258 5308
+ 5288 17
+ 5283 5310
+ 5283 1
= 5311 5312
= 5310 1
+ 5262 5
+ 5261 5315
+ 5287 17
+ 5286 5317
+ 5286 1
= 5318 5319
= 5317 1
+ 5 5257
+ 17 5322
+ 112 25
+ 17 113
= 5324 5325
all 5040
spec 34 17 838
spec 5327 5 5328
spec 5326 5257 5329
+ 5257 5
+ 17 5331
+ 5282 17
+ 112 5333
= 5334 113
+ 5282 1
+ 1 5282
= 5336 5337
spec 15 5257 838
spec 5338 5 5339
refl 5332
law 5341
subst 5335 5331 5322 5340 5342
+ 5287 1
+ 112 5336
= 5344 5345
+ 1641 1
= 5347 5038
all 5348
spec 23 17 838
spec 5349 5257 5350
spec 5346 5 5351
subst 5321 5332 5323 5343 5352
subst 5321 5323 5263 5330 5353
refl 5316
law 5355
subst 5320 5315 5263 5354 5356
+ 5288 1
+ 5286 5344
= 5358 5359
* 364 364
* 127 5361
* 17 5362
+ 5363 5
+ 5364 1
+ 5363 8
= 5365 5366
all 5367
spec 23 5261 838
spec 5368 5262 5369
spec 5360 5 5370
subst 5314 5316 5264 5357 5371
refl 5309
law 5373
subst 5313 5308 5264 5372 5374
+ 5289 1
+ 5283 5358
= 5376 5377
* 17 4441
+ 5379 5
+ 5380 1
+ 5379 8
= 5381 5382
all 5383
spec 23 5258 838
spec 5384 5274 5385
spec 5378 5 5386
subst 5307 5309 5265 5375 5387
refl 5302
law 5389
subst 5306 5301 5265 5388 5390
+ 5290 1
+ 5281 5376
= 5392 5393
* 112 364
* 17 5395
+ 5396 5
+ 5397 1
+ 5396 8
= 5398 5399
all 5400
spec 23 5256 838
spec 5401 5275 5402
spec 5394 5 5403
subst 5300 5302 5266 5391 5404
refl 5295
law 5406
subst 5299 5294 5266 5405 5407
+ 5291 1
+ 5279 5392
= 5409 5410
+ 5331 1
+ 5257 8
= 5412 5413
all 5414
spec 23 64 838
spec 5415 5276 5416
spec 5411 5 5417
subst 5293 5295 5267 5408 5418
= 5271 42
= 5270 1
+ 5258 17
+ 64 5422
+ 51 112
* 5423 5424
+ 5283 112
+ 5279 5426
* 5427 4762
= 5428 1
+ 64 5256
+ 5430 5275
+ 5279 5281
+ 5432 1
+ 5279 5305
= 5433 5434
spec 5415 5256 5416
spec 5435 5275 5436
* 64 5424
* 5422 5424
+ 5438 5439
* 5279 4762
* 5426 4762
+ 5441 5442
= 5443 1
+ 5430 5439
+ 5432 5442
= 5446 5433
= 5442 1
+ 5258 5261
+ 5449 5262
+ 5283 5286
+ 5451 1
+ 5283 5319
= 5452 5453
spec 5384 5261 5385
spec 5454 5262 5455
* 5258 5424
* 17 5424
+ 5457 5458
* 5283 4762
* 112 4762
+ 5460 5461
= 5462 1
+ 5449 5458
+ 5451 5461
= 5465 5452
= 5461 1
+ 4616 5257
* 112 51
+ 5469 5282
= 5470 5337
spec 53 17 838
refl 5468
law 5473
subst 5471 4616 17 5472 5474
* 112 216
+ 5469 238
= 5476 5477
* 127 8
* 127 5
+ 5480 5126
= 5479 5481
all 5482
spec 74 17 838
spec 5483 51 5484
spec 5478 112 5485
subst 5467 5468 5262 5475 5486
refl 5464
law 5488
subst 5466 5458 5262 5487 5489
+ 1 5461
= 5462 5491
= 5460 1
* 5258 51
* 5258 112
+ 5494 5495
* 5283 51
* 5283 127
+ 5497 5498
= 5499 1
+ 5258 5495
+ 5283 5498
= 5502 5312
= 5498 1
* 5257 112
* 1 5505
* 5282 127
* 5 5507
= 5508 59
* 5282 1
* 112 5126
= 5510 5511
* 5480 1
* 127 59
= 5513 5514
all 5515
spec 86 17 838
spec 5516 112 5517
spec 5512 112 5518
refl 5506
law 5520
subst 5509 5505 5260 5519 5521
* 5283 1
* 5 5510
= 5523 5524
spec 85 5257 5123
spec 5525 112 5526
subst 5504 5506 5261 5522 5527
refl 5501
law 5529
subst 5503 5495 5261 5528 5530
+ 1 5498
= 5499 5532
spec 53 5258 838
refl 5496
law 5535
subst 5533 5494 5258 5534 5536
subst 5500 5501 5449 5531 5537
* 5283 216
+ 5497 5523
= 5539 5540
* 5379 8
* 5379 5
* 5379 1
+ 5543 5544
= 5542 5545
all 5546
spec 74 5258 838
spec 5547 51 5548
spec 5541 112 5549
subst 5493 5496 5449 5538 5550
refl 5459
law 5552
subst 5492 5457 5449 5551 5553
subst 5463 5464 5450 5490 5554
* 5426 1
+ 5523 238
= 5556 5557
* 5380 1
+ 5544 59
= 5559 5560
all 5561
spec 80 5258 838
spec 5562 17 5563
spec 5558 5424 5564
subst 5448 5459 5450 5555 5565
subst 5448 5450 5275 5456 5566
refl 5445
law 5568
subst 5447 5439 5275 5567 5569
+ 1 5442
= 5443 5571
= 5441 1
* 64 51
* 64 112
+ 5574 5575
* 5279 51
* 5279 127
+ 5577 5578
= 5579 1
+ 64 5575
+ 5279 5578
= 5582 5298
* 5279 1
* 5 70
= 5584 5585
spec 85 5 5123
spec 5586 112 5587
refl 5581
law 5589
subst 5583 5575 5256 5588 5590
+ 1 5578
= 5579 5592
spec 53 64 838
refl 5576
law 5595
subst 5593 5574 64 5594 5596
subst 5580 5581 5430 5591 5597
* 5279 216
+ 5577 5584
= 5599 5600
* 5257 8
* 5257 5
* 5257 1
+ 5603 5604
= 5602 5605
all 5606
spec 74 64 838
spec 5607 51 5608
spec 5601 112 5609
subst 5573 5576 5430 5598 5610
refl 5440
law 5612
subst 5572 5438 5430 5611 5613
subst 5444 5445 5431 5570 5614
* 5427 1
+ 5584 5556
= 5616 5617
* 5331 1
+ 5604 59
= 5619 5620
all 5621
spec 80 64 838
spec 5622 5422 5623
spec 5618 5424 5624
subst 5429 5440 5431 5615 5625
subst 5429 5431 5277 5437 5626
* 5423 283
* 5427 561
= 5629 5616
= 561 1
+ 112 51
spec 5018 51 5019
= 1 4794
= 4794 1
s 1564
= 4800 193
add0 112
law 5638
refl 5636
law 5640
subst 5637 1564 112 5639 5641
addS 112 0
law 5643
subst 5635 5636 283 5642 5644
refl 5632
law 5646
subst 5634 5632 283 5645 5647
subst 5631 5632 5424 5633 5648
refl 5628
law 5650
subst 5630 283 5424 5649 5651
* 1 561
= 5270 5653
= 5269 1
+ 64 5258
+ 5656 17
+ 5279 5283
+ 5658 1
+ 5279 5312
= 5659 5660
spec 5415 5258 5416
spec 5661 17 5662
= 5269 2304
= 5268 1
* 1 5322
* 5 25
+ 5279 59
= 5667 5668
spec 73 5 4667
spec 5669 5257 5670
= 5268 59
= 5251 1
= 5251 42
= 5126 5118
spec 66 112 838
spec 5675 17 5676
refl 445
law 5678
subst 5674 348 5257 5677 5679
subst 5673 5331 5322 5340 5680
refl 448
law 5682
subst 5672 445 5322 5681 5683
subst 5665 5666 5656 5671 5684
refl 449
law 5686
subst 5664 448 5656 5685 5687
subst 5655 5657 5423 5663 5688
refl 450
law 5690
subst 5654 449 5423 5689 5691
subst 5421 5628 5425 5652 5692
subst 5421 5425 5277 5627 5693
refl 451
law 5695
subst 5420 450 5277 5694 5696
subst 5273 5278 5267 5419 5697
subst 5272 451 5267 5698 5696
+ 5261 5322
+ 5258 5700
+ 5256 5701
+ 64 5702
+ 17 5703
+ 17 5282
+ 5286 5705
+ 5283 5706
+ 5281 5707
+ 5279 5708
+ 112 5709
= 5710 1
+ 17 5702
+ 64 5712
+ 112 5708
+ 5279 5714
= 5715 5298
= 5714 1
+ 17 5701
+ 5256 5718
+ 112 5707
+ 5281 5720
= 5721 5305
= 5720 1
+ 17 5700
+ 5258 5724
+ 112 5706
+ 5283 5726
= 5727 5312
= 5726 1
+ 5261 5323
+ 112 5705
+ 5286 5731
= 5732 5319
refl 5730
law 5734
subst 5733 5323 5263 5330 5735
+ 112 5319
+ 5286 113
= 5737 5738
spec 5327 5261 5328
spec 5739 5322 5740
subst 5729 5730 5264 5736 5741
refl 5725
law 5743
subst 5728 5724 5264 5742 5744
+ 112 5312
+ 5283 113
= 5746 5747
spec 5327 5258 5328
spec 5748 5700 5749
subst 5723 5725 5265 5745 5750
refl 5719
law 5752
subst 5722 5718 5265 5751 5753
+ 112 5305
+ 5281 113
= 5755 5756
spec 5327 5256 5328
spec 5757 5701 5758
subst 5717 5719 5266 5754 5759
refl 5713
law 5761
subst 5716 5712 5266 5760 5762
+ 112 5298
+ 5279 113
= 5764 5765
spec 5327 64 5328
spec 5766 5702 5767
subst 5711 5713 5267 5763 5768
= 5253 113
= 5252 1
* 1 112
+ 1 5772
+ 51 5773
* 5774 5322
* 5 127
+ 5 5776
+ 51 5777
* 5778 5705
= 5779 1
+ 5256 5449
+ 64 5781
+ 5322 5782
+ 5281 5451
+ 5279 5784
+ 5705 5785
= 5786 1
+ 5261 5257
+ 5258 5788
+ 5256 5789
+ 64 5790
+ 5 5791
+ 5286 5282
+ 5283 5793
+ 5281 5794
+ 5279 5795
+ 17 5796
= 5797 1
+ 5 5790
+ 64 5799
+ 17 5795
+ 5279 5801
= 5802 5298
= 5801 1
+ 5 5789
+ 5256 5805
+ 17 5794
+ 5281 5807
= 5808 5305
= 5807 1
+ 5 5788
+ 5258 5811
+ 17 5793
+ 5283 5813
= 5814 5312
+ 17 5319
+ 5286 25
= 5816 5817
spec 4871 5261 4872
spec 5818 5257 5819
refl 5812
law 5821
subst 5815 5811 5700 5820 5822
+ 17 5312
+ 5283 25
= 5824 5825
spec 4871 5258 4872
spec 5826 5788 5827
subst 5810 5812 5701 5823 5828
refl 5806
law 5830
subst 5809 5805 5701 5829 5831
+ 17 5305
+ 5281 25
= 5833 5834
spec 4871 5256 4872
spec 5835 5789 5836
subst 5804 5806 5702 5832 5837
refl 5800
law 5839
subst 5803 5799 5702 5838 5840
+ 17 5298
+ 5279 25
= 5842 5843
spec 4871 64 4872
spec 5844 5790 5845
subst 5798 5800 5703 5841 5846
+ 5257 5782
+ 5 5848
+ 5282 5785
+ 17 5850
= 5851 25
= 5850 1
+ 5257 5781
+ 64 5854
+ 5282 5784
+ 5279 5856
= 5857 5298
= 5856 1
+ 5257 5449
+ 5256 5860
+ 5282 5451
+ 5281 5862
= 5863 5305
= 5862 1
+ 5257 5261
+ 5258 5866
+ 5282 5286
+ 5283 5868
= 5869 5312
spec 5338 5261 5339
refl 5867
law 5872
subst 5870 5866 5788 5871 5873
+ 5282 5312
+ 5283 5336
= 5875 5876
+ 4441 8
+ 4441 1
+ 5 5879
= 5878 5880
all 5881
spec 34 5257 838
spec 5882 5258 5883
spec 5877 5261 5884
subst 5865 5867 5789 5874 5885
refl 5861
law 5887
subst 5864 5860 5789 5886 5888
+ 5282 5305
+ 5281 5336
= 5890 5891
spec 5882 5256 5883
spec 5892 5449 5893
subst 5859 5861 5790 5889 5894
refl 5855
law 5896
subst 5858 5854 5790 5895 5897
+ 5282 5298
+ 5279 5336
= 5899 5900
spec 5882 64 5883
spec 5901 5781 5902
subst 5853 5855 5791 5898 5903
refl 5849
law 5905
subst 5852 5848 5791 5904 5906
+ 5705 1
+ 17 5336
= 5908 5909
spec 4519 5257 4520
spec 5910 5782 5911
subst 5787 5849 5792 5907 5912
subst 5787 5792 5703 5847 5913
* 51 5322
* 5773 5322
+ 5915 5916
* 51 5705
* 5777 5705
+ 5918 5919
= 5920 1
+ 5322 5916
+ 5705 5919
= 5923 5908
= 5919 1
+ 5256 5261
+ 5656 5926
+ 5281 5286
+ 5658 5928
= 5929 1
+ 5258 5926
+ 64 5931
+ 5283 5928
+ 5279 5933
= 5934 5298
+ 5283 5305
+ 5281 5312
= 5936 5937
+ 5379 1
+ 5 5939
= 5382 5940
all 5941
spec 34 5258 838
spec 5942 5256 5943
spec 5938 5261 5944
refl 5932
law 5946
subst 5935 5931 5781 5945 5947
spec 5661 5926 5662
subst 5930 5932 5782 5948 5949
* 5772 5322
+ 5666 5951
* 5 5705
* 5776 5705
+ 5953 5954
= 5955 1
+ 5656 5951
+ 5658 5954
= 5958 5659
= 5954 1
* 5772 5
* 5772 5257
+ 5961 5962
* 5776 17
* 5776 5282
+ 5964 5965
= 5966 1
+ 5256 5962
+ 5281 5965
= 5969 5305
= 5965 1
* 112 5257
* 1 5972
* 127 5282
* 5 5974
= 5975 59
= 5974 1
* 348 112
* 5250 127
= 5979 5118
refl 5978
law 5981
subst 5980 348 5257 5677 5982
= 1 5979
* 5250 1
* 127 238
= 5985 5986
all 5140
spec 86 112 838
spec 5988 17 5989
spec 5987 112 5990
subst 5984 5978 5972 5991 5982
subst 5977 5978 5505 5983 5992
subst 5977 5505 5260 5519 5993
refl 5973
law 5995
subst 5976 5972 5260 5994 5996
* 5776 1
* 5 5126
= 5998 5999
spec 85 112 5123
spec 6000 5257 6001
subst 5971 5973 5261 5997 6002
refl 5968
law 6004
subst 5970 5962 5261 6003 6005
+ 1 5965
= 5966 6007
= 5964 1
* 1 148
* 5 146
= 6011 59
spec 5675 5 5676
refl 6010
law 6014
subst 6012 148 5255 6013 6015
spec 6000 5 6001
subst 6009 6010 5256 6016 6017
refl 5963
law 6019
subst 6008 5961 5256 6018 6020
subst 5967 5968 5926 6006 6021
* 5776 25
+ 5964 5998
= 6023 6024
* 17 364
* 6026 8
* 6026 5
* 6026 1
+ 6028 6029
= 6027 6030
all 6031
spec 74 5772 838
spec 6032 5 6033
spec 6025 5257 6034
subst 5960 5963 5926 6022 6035
refl 5957
law 6037
subst 5959 5951 5926 6036 6038
+ 1 5954
= 5955 6040
refl 5952
law 6042
subst 6041 5666 5656 5671 6043
subst 5956 5957 5927 6039 6044
* 5777 1
+ 59 5998
= 6046 6047
spec 79 5772 4693
spec 6048 5322 6049
subst 5925 5952 5927 6045 6050
subst 5925 5927 5782 5950 6051
refl 5922
law 6053
subst 5924 5916 5782 6052 6054
+ 1 5919
= 5920 6056
= 5918 1
* 51 5257
+ 5088 6059
* 51 5282
+ 4128 6061
= 6062 1
+ 5 6059
+ 17 6061
= 6065 25
spec 56 5257 838
refl 6064
law 6068
subst 6066 6059 5257 6067 6069
+ 1 6061
= 6062 6071
spec 56 5 838
refl 6060
law 6074
subst 6072 5088 5 6073 6075
subst 6063 6064 5322 6070 6076
* 51 25
+ 4128 55
= 6078 6079
* 51 8
+ 5088 55
= 6081 6082
all 6083
spec 74 51 838
spec 6084 5 6085
spec 6080 5257 6086
subst 6058 6060 5322 6077 6087
refl 5917
law 6089
subst 6057 5915 5322 6088 6090
subst 5921 5922 5783 6055 6091
* 5778 1
+ 55 6046
= 6093 6094
spec 4785 5773 4786
spec 6095 5322 6096
subst 5780 5917 5783 6092 6097
subst 5780 5783 5703 5914 6098
* 5774 445
* 5778 5251
= 6101 6093
refl 6100
law 6103
subst 6102 445 5322 5681 6104
* 1 5251
= 5252 6106
= 666 1
+ 5773 51
+ 5777 51
= 6110 1
+ 51 5772
+ 1 6112
+ 5 216
+ 51 8
= 6114 6115
spec 34 1 838
spec 33 51 6117
spec 6116 5772 6118
+ 5772 51
+ 1 6120
+ 5776 51
+ 5 6122
= 6123 8
+ 5776 1
+ 1 5776
= 6125 6126
spec 15 5772 838
spec 6127 51 6128
refl 6121
law 6130
subst 6124 6120 6112 6129 6131
+ 5777 1
+ 5 6125
= 6133 6134
spec 22 5772 4562
spec 6135 51 6136
subst 6111 6121 6113 6132 6137
subst 6111 6113 5774 6119 6138
s 5773
= 1 6110
+ 5773 0
s 6142
+ 5777 0
s 6144
= 6145 193
add0 5773
law 6147
refl 6143
law 6149
subst 6146 6142 5773 6148 6150
addS 5773 0
law 6152
subst 6111 6143 6140 6151 6153
refl 6109
law 6155
subst 6141 6109 6140 6154 6156
= 666 193
= 568 1
* 5424 1
* 4762 5
= 6161 1
+ 55 238
+ 5088 5480
= 6164 1
+ 1 238
+ 5 5480
= 6167 8
spec 5675 1 5676
refl 6166
law 6170
subst 6168 238 5772 6169 6171
+ 1 5480
= 6164 6173
refl 6163
law 6175
subst 6174 55 1 5185 6176
subst 6165 6166 5773 6172 6177
* 4762 1
+ 55 5126
= 6179 6180
spec 4785 112 4786
spec 6181 1 6182
subst 6162 6163 5773 6178 6183
= 568 64
refl 288
law 6186
subst 6185 283 5424 5649 6187
subst 6159 6160 5773 6184 6188
refl 444
law 6190
subst 6158 288 5773 6189 6191
subst 6108 6140 6109 6157 6192
subst 6108 6109 5774 6139 6193
refl 446
law 6195
subst 6107 444 5774 6194 6196
subst 5771 6100 5775 6105 6197
subst 5771 5775 5703 6099 6198
refl 447
law 6200
subst 5770 446 5703 6199 6201
subst 5254 5704 5267 5769 6202
subst 5254 5267 451 5699 6203
gen 6204
gen 6205
gen 6206
gen 6207
mp 456 5249 6208
intro 6209
imp 423 3966
all 6211
imp 6212 89
all 6213
imp 6214 89
imp 204 6215
all 6216
spec 6216 1 838
spec 92 1 838
mp 92 6218 6219
intro 6220
imp 287 3966
all 6222
imp 6223 89
all 6224
imp 6225 89
imp 379 6226
imp 6216 6227
all 6228
= 7 0
imp 6230 89
all 6231
imp 6232 89
imp 6233 434
all 6234
imp 6235 89
all 6236
imp 6237 89
imp 97 6238
ind 6216
* 6 112
s 6241
* 6242 1
* 303 0
s 6244
= 6243 6245
imp 6246 89
all 6247
imp 6248 89
imp 6233 6249
all 6250
spec 6236 0 838
spec 181 1 838
imp 97 186
imp 935 6254
= 665 17
imp 6256 89
all 6257
imp 6258 89
imp 108 850
imp 6259 6260
all 6261
spec 125 193 838
spec 6262 0 6263
spec 6255 1 6264
mp 6233 6265 838
mp 97 6266 1665
mp 180 6253 6267
intro 6268
dne 6269
intro 6270
gen 6271
mp 6251 6252 6272
intro 6273
intro 6274
mp 6239 6240 6275
spec 3146 5 3147
mp 102 6277 3149
mp 379 6278 838
mp 204 838 6279
= 7 561
imp 6281 89
all 6282
imp 6283 89
* 2666 17
s 6285
= 3976 6286
imp 6287 89
all 6288
imp 6289 89
imp 6284 6290
all 6291
imp 6292 89
all 6293
imp 6294 89
* 384 5
= 6296 4170
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
all 6301
= 169 112
imp 6303 89
all 6304
imp 6305 89
* 514 5
= 6307 4181
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 3957 6314
imp 890 6315
imp 2664 6316
imp 2657 6317
imp 2187 2714
imp 229 6319
all 6320
* 685 5
s 4213
= 6322 6323
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
imp 379 6330
imp 2803 6331
imp 6321 6332
imp 2710 6333
all 6334
= 216 519
imp 6336 89
all 6337
imp 6338 89
= 59 690
imp 6340 89
all 6341
imp 6342 89
imp 363 6343
imp 229 6344
all 6345
* 2003 5
* 769 1
s 6348
= 6347 6349
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 379 6356
imp 375 6357
imp 6346 6358
imp 6339 6359
all 6360
all 6361
spec 400 112 838
spec 6362 17 6363
spec 6335 17 6364
spec 6318 5 6365
mp 359 6366 838
mp 371 6367 838
spec 92 17 838
mp 1634 6368 6369
mp 6306 6370 838
= 7 563
imp 6372 89
all 6373
imp 6374 89
* 4321 17
s 6376
= 4353 6377
imp 6378 89
all 6379
imp 6380 89
imp 6375 6381
all 6382
imp 6383 89
all 6384
imp 6385 89
= 7 1178
imp 6387 89
all 6388
imp 6389 89
* 2946 1
* 2980 17
s 6392
= 6391 6393
imp 6394 89
all 6395
imp 6396 89
imp 6390 6397
all 6398
imp 6399 89
all 6400
imp 6401 89
* 127 6377
+ 6403 17
* 4321 6404
s 6405
= 4353 6406
imp 6407 89
all 6408
imp 6409 89
imp 6375 6410
all 6411
* 17 4170
+ 6413 1
spec 6400 6414 838
* 2003 1
= 6416 5
imp 6417 89
all 6418
imp 6419 89
s 4431
* 4025 6421
* 112 6421
+ 6423 5
* 2666 6424
s 6425
= 1 6406
* 4321 1
s 6428
* 127 6429
+ 6430 1
* 4321 6431
s 6432
* 4323 6429
= 6433 6434
* 2980 1
s 6436
* 5 6437
+ 6438 1
* 2980 6439
s 6440
* 2980 5
s 6442
* 6443 6437
= 6441 6444
all 6445
spec 411 2666 838
spec 6446 112 6447
spec 6435 5 6448
refl 6426
law 6450
subst 6427 6426 6422 6449 6451
= 1 127
imp 6453 89
* 4323 6377
= 4353 6455
imp 6456 89
all 6457
imp 6458 89
* 2980 364
s 6460
= 6416 6461
imp 6462 89
all 6463
imp 6464 89
* 6461 5
= 6416 6466
imp 6467 89
all 6468
imp 6469 89
imp 6465 6470
= 4273 17
imp 6472 89
all 6473
imp 6474 89
= 4273 69
imp 6476 89
all 6477
imp 6478 89
imp 6475 6479
all 6480
* 193 512
s 6482
spec 249 6483 838
spec 6481 4025 6484
spec 6471 6421 6485
= 6391 6461
imp 6487 89
all 6488
imp 6489 89
imp 4350 6490
spec 6491 1 838
spec 209 127 3911
spec 252 1 838
spec 251 127 6494
mp 6375 6495 838
mp 846 6493 6496
mp 6454 6497 838
mp 901 6492 6498
mp 4357 6486 6499
mp 6459 838 6500
intro 6501
* 2980 112
s 6503
* 6461 6504
= 6391 6505
imp 6506 89
all 6507
imp 6508 89
subst 1684 1 127 838 1785
* 1178 690
s 6511
* 6512 1
= 6513 5
imp 6514 89
all 6515
imp 6516 89
* 6421 4025
= 1 6455
* 4323 1
* 1 4323
= 6520 6521
spec 66 4025 838
spec 6522 6421 6523
refl 6422
law 6525
subst 6519 6422 6518 6524 6526
* 563 519
s 6528
* 6529 1
= 6530 6377
imp 6531 89
all 6532
imp 6533 89
= 6513 6504
imp 6535 89
all 6536
imp 6537 89
* 6504 5
= 6513 6539
imp 6540 89
all 6541
imp 6542 89
imp 6538 6543
* 1526 774
s 6545
* 6546 1
= 6547 17
imp 6548 89
all 6549
imp 6550 89
= 6547 69
imp 6552 89
all 6553
imp 6554 89
imp 6551 6555
all 6556
* 561 512
s 6558
spec 249 6559 838
spec 6557 6421 6560
spec 6544 4025 6561
* 6559 17
= 6563 6421
spec 6532 17 838
mp 6564 6565 838
intro 6566
mp 6534 6562 6567
subst 6517 6518 6422 6527 6568
subst 6509 127 1 6510 6569
mp 6459 838 6570
intro 6571
mp 6454 6502 6572
intro 6573
dne 6574
subst 6420 6422 6426 6452 6575
intro 6576
gen 6577
mp 6412 6415 6578
intro 6579
mp 6402 838 6580
intro 6581
gen 6582
mp 6299 838 6583
intro 6584
dne 6585
mp 6386 838 6586
intro 6587
gen 6588
mp 6302 6371 6589
intro 6590
dne 6591
mp 6295 838 6592
intro 6593
gen 6594
mp 6214 6280 6595
intro 6596
dne 6597
intro 6598
intro 6599
gen 6600
mp 6229 6276 6601
mp 6217 6221 6602
intro 6603
intro 6604
gen 6605
gen 6606
mp 443 6210 6607
intro 6608
s 148
* 17 6610
+ 6611 5
* 112 6612
s 6613
= 6614 1
* 17 17
* 5 6616
* 1 6617
* 1 17
+ 6619 5279
+ 6618 6620
+ 51 6621
s 348
* 6623 6610
= 1 6624
= 6624 1
+ 51 5279
+ 51 6619
* 6627 6628
+ 51 5257
+ 51 5255
* 6630 6631
= 6632 1
+ 6618 5279
+ 6628 6634
* 5 5260
+ 6636 5257
+ 6631 6637
= 6638 1
+ 6619 6634
+ 51 6640
+ 5255 6637
+ 51 6642
= 6643 216
+ 6636 1
+ 5255 6645
+ 5255 1
+ 6636 6647
= 6646 6648
+ 5280 8
+ 5280 1
+ 5 6651
= 6650 6652
all 6653
spec 34 6619 838
spec 6654 6618 6655
spec 6649 5279 6656
refl 6641
law 6658
subst 6644 6640 6621 6657 6659
+ 6631 1
+ 51 6647
= 6661 6662
+ 4781 1
= 6664 6115
all 6665
spec 23 51 838
spec 6666 6619 6667
spec 6663 6634 6668
subst 6639 6641 6622 6660 6669
* 51 6628
* 5279 6628
+ 6671 6672
* 51 6631
* 5257 6631
+ 6674 6675
= 6676 1
+ 6628 6672
+ 6631 6675
= 6679 6661
= 6675 1
+ 5279 6618
+ 5257 1
+ 1 5257
= 6683 6684
spec 15 5279 838
spec 6685 6618 6686
* 5279 6619
+ 5577 6688
* 5257 51
* 5257 5255
+ 6690 6691
= 6692 1
+ 5279 6688
+ 5257 6691
= 6695 6683
= 6691 1
* 1 6616
* 5 6698
* 5 5259
* 17 6700
= 6701 1
* 64 6616
spec 5586 6616 5587
* 59 6616
* 69 5259
* 1 5259
= 6706 6707
= 70 6619
spec 66 5 838
spec 6709 1 6710
refl 6705
law 6712
subst 6708 59 64 6711 6713
= 1 6706
* 148 1
* 112 59
= 6716 6717
all 6718
spec 86 5 838
spec 6719 1 6720
spec 84 6616 6721
subst 6715 6705 6699 6722 6713
subst 6702 6705 6703 6714 6723
subst 6702 6703 6618 6704 6724
* 17 6619
* 5 6726
* 112 5255
* 17 6728
= 6729 70
= 6728 1
* 6619 17
* 5255 1
* 5 238
= 6733 6734
spec 85 17 5123
spec 6735 17 6736
* 70 17
* 148 112
= 6739 5772
= 238 5772
spec 66 17 838
spec 6741 1 6742
refl 6738
law 6744
subst 6740 70 6619 6743 6745
= 1 6739
spec 5516 1 5517
spec 6718 17 6748
subst 6747 6738 6726 6749 6745
subst 6731 6738 6732 6746 6750
subst 6731 6732 6698 6737 6751
refl 6727
law 6753
subst 6730 6726 6698 6752 6754
* 17 238
= 5604 6756
spec 6719 17 6720
spec 6757 6619 6758
subst 6697 6727 6699 6755 6759
subst 6697 6699 6618 6725 6760
refl 6694
law 6762
subst 6696 6688 6618 6761 6763
+ 1 6691
= 6692 6765
spec 53 5279 838
refl 6689
law 6768
subst 6766 5577 5279 6767 6769
subst 6693 6694 6682 6764 6770
* 5257 216
+ 6690 5604
= 6772 6773
* 5282 8
* 5282 5
+ 6776 5510
= 6775 6777
all 6778
spec 74 5279 838
spec 6779 51 6780
spec 6774 6619 6781
subst 6681 6689 6682 6771 6782
subst 6681 6682 6634 6687 6783
refl 6678
law 6785
subst 6680 6672 6634 6784 6786
+ 1 6675
= 6676 6788
= 6674 1
* 51 51
* 51 6619
+ 6791 6792
* 51 5255
+ 6791 6794
= 6795 1
+ 51 6792
+ 51 6794
= 6798 216
spec 56 6619 838
refl 6797
law 6801
subst 6799 6792 6619 6800 6802
+ 1 6794
= 6795 6804
spec 56 51 838
refl 6793
law 6807
subst 6805 6791 51 6806 6808
subst 6796 6797 6628 6803 6809
* 51 216
+ 6791 55
= 6811 6812
spec 6084 51 6085
spec 6813 6619 6814
subst 6790 6793 6628 6810 6815
refl 6673
law 6817
subst 6789 6671 6628 6816 6818
subst 6677 6678 6635 6787 6819
* 6630 1
+ 55 5604
= 6821 6822
spec 4785 5279 4786
spec 6823 6628 6824
subst 6633 6673 6635 6820 6825
subst 6633 6635 6622 6670 6826
* 6627 402
* 6630 6610
= 6829 6821
= 6610 1
+ 6619 51
+ 1 5255
= 6647 6833
spec 15 6619 838
spec 6834 51 6835
s 6619
+ 5255 51
= 1 6838
= 6838 1
+ 6619 0
s 6841
+ 5255 0
s 6843
= 6844 193
add0 6619
law 6846
refl 6842
law 6848
subst 6845 6841 6619 6847 6849
addS 6619 0
law 6851
subst 6840 6842 6837 6850 6852
refl 6832
law 6854
subst 6839 6832 6837 6853 6855
= 6610 193
refl 402
law 6858
subst 6857 70 6619 6743 6859
subst 6831 6837 6832 6856 6860
subst 6831 6832 6628 6836 6861
refl 6828
law 6863
subst 6830 402 6628 6862 6864
* 1 6610
= 6624 6866
= 6623 1
+ 5279 51
spec 6685 51 6686
s 5279
+ 5257 51
= 1 6872
= 6872 1
+ 5279 0
s 6875
+ 5257 0
s 6877
= 6878 193
add0 5279
law 6880
refl 6876
law 6882
subst 6879 6875 5279 6881 6883
addS 5279 0
law 6885
subst 6874 6876 6871 6884 6886
refl 6869
law 6888
subst 6873 6869 6871 6887 6889
= 6623 193
spec 6741 5 6742
refl 407
law 6893
subst 6891 69 5279 6892 6894
subst 6868 6871 6869 6890 6895
subst 6868 6869 6627 6870 6896
refl 408
law 6898
subst 6867 407 6627 6897 6899
subst 6626 6828 6629 6865 6900
subst 6626 6629 6622 6827 6901
subst 6625 408 6622 6902 6899
+ 6621 51
+ 5255 5257
+ 6636 6905
+ 6906 51
= 6907 1
+ 51 6620
+ 6618 6909
+ 6636 216
+ 51 6645
= 6911 6912
* 17 5285
+ 6914 8
+ 6914 1
+ 5 6916
= 6915 6917
all 6918
spec 34 6618 838
spec 6919 51 6920
spec 6913 6620 6921
+ 6620 51
+ 6618 6923
+ 6905 51
+ 6636 6925
= 6926 6645
= 6925 1
+ 6619 6627
+ 5255 216
= 6930 6662
spec 6654 51 6655
spec 6931 5279 6932
+ 6619 6869
+ 5255 6872
= 6935 6647
refl 6934
law 6937
subst 6936 6869 6627 6870 6938
+ 6905 1
+ 5255 6683
= 6940 6941
+ 5280 5
+ 6943 1
= 6944 6650
all 6945
spec 23 6619 838
spec 6946 5279 6947
spec 6942 51 6948
subst 6928 6934 6929 6939 6949
subst 6928 6929 6909 6933 6950
refl 6924
law 6952
subst 6927 6923 6909 6951 6953
+ 6906 1
+ 6636 6940
= 6955 6956
+ 6914 5
+ 6958 1
= 6959 6915
all 6960
spec 23 6618 838
spec 6961 6620 6962
spec 6957 51 6963
subst 6908 6924 6910 6954 6964
subst 6908 6910 6622 6922 6965
s 6621
= 1 6907
+ 6621 0
s 6969
+ 6906 0
s 6971
= 6972 193
add0 6621
law 6974
refl 6970
law 6976
subst 6973 6969 6621 6975 6977
addS 6621 0
law 6979
subst 6908 6970 6967 6978 6980
refl 6904
law 6982
subst 6968 6904 6967 6981 6983
= 6614 193
= 6613 1
* 1 5279
+ 6987 5
+ 1 6988
* 17 6989
* 5 5257
+ 6991 17
+ 5 6992
* 112 6993
= 6994 1
* 17 6988
+ 70 6996
* 112 6992
+ 148 6998
= 6999 1
+ 6619 6996
+ 5255 6998
= 7002 6647
= 6998 1
* 17 6987
+ 7005 69
* 112 6991
+ 7007 348
= 7008 1
+ 6618 69
+ 6636 348
= 7011 6645
refl 7010
law 7013
subst 7012 69 5279 6892 7014
+ 1 348
= 7008 7016
= 7007 1
* 17 5279
* 1 7019
* 5 5972
= 7021 59
= 5972 1
* 5279 17
spec 6757 17 6758
* 69 17
= 5978 5772
refl 7026
law 7028
subst 7027 69 5279 6892 7029
= 1 5978
* 348 1
* 112 70
= 7032 7033
spec 5516 5 5517
spec 7034 17 7035
subst 7031 7026 7019 7036 7029
subst 7023 7026 7024 7030 7037
subst 7023 7024 6617 7025 7038
refl 7020
law 7040
subst 7022 7019 6617 7039 7041
* 6619 5279
spec 6735 5279 6736
* 70 5279
* 148 5257
= 7046 5258
refl 7045
law 7048
subst 7047 70 6619 6743 7049
= 1 7046
spec 6718 5279 6748
subst 7051 7045 7005 7052 7049
subst 7018 7045 7043 7050 7053
subst 7018 7043 7020 7044 7054
subst 7018 7020 6618 7042 7055
refl 7006
law 7057
subst 7017 7005 6618 7056 7058
subst 7009 7010 6634 7015 7059
+ 6991 1
* 112 7061
+ 7007 238
= 7062 7063
spec 5483 6987 5484
spec 7064 5 7065
subst 7004 7006 6634 7060 7066
refl 7001
law 7068
subst 7003 6996 6634 7067 7069
+ 1 6998
= 6999 7071
refl 6997
law 7073
subst 7072 70 6619 6743 7074
subst 7000 7001 6640 7070 7075
spec 5483 1 5484
spec 4629 6988 7077
subst 6995 6997 6640 7076 7078
subst 6995 6640 6621 6657 7079
= 6613 238
= 6612 1
+ 6988 1
+ 6992 5
= 7084 1
+ 6987 13
+ 6991 8
+ 5 7061
= 7087 7088
* 17 5282
+ 7090 8
+ 7090 1
+ 5 7092
= 7091 7093
all 7094
spec 34 6987 838
spec 7095 1 7096
spec 7089 5 7097
+ 6987 8
+ 6991 18
= 7100 7061
refl 7099
law 7102
subst 7101 8 13 4829 7103
+ 6992 1
+ 6991 25
= 7105 7106
+ 7090 5
+ 7108 1
= 7109 7091
all 7110
spec 23 6987 838
spec 7111 5 7112
spec 7107 1 7113
subst 7085 7099 7086 7104 7114
subst 7085 7086 6989 7098 7115
= 6612 13
= 6611 1
* 5 6628
* 17 6631
= 7120 1
+ 5 6987
spec 3935 6987 3936
* 5 6619
+ 4613 7124
* 17 5255
+ 4616 7126
= 7127 1
+ 5 7124
+ 17 7126
= 7130 25
= 7126 1
* 64 17
spec 5586 17 5587
* 59 17
* 69 112
= 7136 5772
refl 7135
law 7138
subst 7137 59 64 6711 7139
= 1 7136
spec 84 17 6721
subst 7141 7135 7124 7142 7139
subst 7132 7135 7133 7140 7143
subst 7132 7133 6987 7134 7144
refl 7129
law 7146
subst 7131 7124 6987 7145 7147
+ 1 7126
= 7127 7149
refl 7125
law 7151
subst 7150 4613 5 4639 7152
subst 7128 7129 7122 7148 7153
spec 4646 6619 4647
subst 7121 7125 7122 7154 7155
subst 7121 7122 6988 7123 7156
= 6611 70
refl 403
law 7159
subst 7158 402 6628 6862 7160
subst 7118 7119 6988 7157 7161
refl 404
law 7163
subst 7117 403 6988 7162 7164
subst 7082 7083 6989 7116 7165
refl 405
law 7167
subst 7081 404 6989 7166 7168
subst 6986 6990 6621 7080 7169
refl 406
law 7171
subst 6985 405 6621 7170 7172
subst 6615 6967 6904 6984 7173
subst 6615 6904 6622 6966 7174
subst 6615 6622 408 6903 7175
gen 7176
gen 7177
gen 7178
mp 412 6609 7179
intro 7180
* 2360 5
* 6559 1
s 7183
= 7182 7184
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
= 58 364
imp 7192 89
all 7193
spec 2663 193 838
spec 220 1 838
mp 220 7195 7196
= 113 127
imp 7198 89
all 7199
imp 7200 89
imp 635 186
imp 811 7202
spec 6262 17 6263
spec 7203 112 7204
+ 193 5
= 7206 17
spec 421 5 838
+ 6 17
= 7209 1
+ 51 13
+ 168 5
= 1 7212
= 7212 1
+ 51 17
+ 7215 5
= 7216 1
+ 51 18
= 7218 216
refl 6115
law 7220
subst 7219 8 13 4829 7221
+ 7215 1
+ 51 25
= 7223 7224
spec 6666 5 6667
spec 7225 1 7226
subst 7217 6115 7211 7222 7227
= 7212 13
= 168 1
+ 5 51
spec 3935 51 3936
+ 17 51
= 1 7233
= 7233 1
s 1579
s 1554
= 7237 193
refl 7236
law 7239
subst 7238 1579 5 1590 7240
addS 5 0
law 7242
subst 7235 7236 6 7241 7243
refl 7231
law 7245
subst 7234 7231 6 7244 7246
subst 7230 7231 4781 7232 7247
refl 7
law 7249
subst 7229 6 4781 7248 7250
subst 7214 6664 7211 7228 7251
subst 7213 7 7211 7252 7250
+ 216 5
spec 6666 1 6667
spec 6665 5 7255
= 7209 42
= 6 1
+ 1 51
spec 15 1 838
spec 14 51 7260
= 1 7231
= 7231 1
+ 1 0
s 7264
= 7236 193
add0 1
law 7267
refl 7265
law 7269
subst 7266 7264 1 7268 7270
addS 1 0
law 7272
subst 7263 7265 193 7271 7273
refl 7259
law 7275
subst 7262 7259 193 7274 7276
subst 7258 7259 216 7261 7277
refl 7206
law 7279
subst 7257 193 216 7278 7280
subst 7210 7254 7211 7256 7281
subst 7210 7211 7 7253 7282
subst 7210 7 17 838 7283
mp 7207 7208 7284
intro 7285
mp 423 7205 7286
mp 7201 7287 838
mp 3957 7197 7288
* 733 5
s 6530
= 7290 7291
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
* 2360 1
* 2359 2359
* 2359 7300
s 7301
= 7299 7302
imp 7303 89
all 7304
= 216 2359
imp 7306 89
all 7307
imp 7308 89
spec 346 380 838
= 216 568
imp 7311 89
all 7312
imp 7313 89
imp 229 7314
imp 4117 7315
spec 236 168 838
spec 7316 364 7317
mp 4113 7318 4149
mp 2710 7319 838
mp 7309 7310 7320
* 872 5
s 6513
= 7322 7323
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
* 561 17
* 561 732
* 7331 7332
+ 7333 5
* 733 7334
= 7335 7291
imp 7336 89
all 7337
imp 7338 89
* 283 5
* 283 2359
* 7340 7341
+ 7342 1
spec 7328 7343 838
* 2360 7343
* 6559 7342
s 7346
= 7345 7347
spec 7337 7342 838
= 7335 1
* 2360 7342
+ 7351 7299
* 733 7333
+ 7353 7290
= 7354 1
+ 7351 7302
* 732 732
* 732 7357
s 7358
+ 7353 7359
= 7360 1
* 513 7342
s 7362
+ 7351 7363
* 2718 7333
s 7365
+ 7353 7366
= 7367 1
+ 2360 513
* 7369 7342
s 7370
+ 733 2718
* 7372 7333
s 7373
* 1 7333
s 7375
= 7374 7376
= 1 6529
= 6529 1
+ 283 168
* 7380 512
s 7381
+ 561 283
* 7383 519
s 7384
= 7385 1
+ 2359 513
s 7387
= 1 7372
+ 733 1
+ 732 1
s 7391
= 7390 7392
spec 11 2359 838
spec 7393 513 7394
refl 7369
law 7396
subst 7389 7369 7388 7395 7397
= 7385 193
* 7383 1
+ 571 288
= 7400 7401
+ 563 5
* 7403 1
+ 3377 59
= 7404 7405
all 7406
spec 80 283 838
spec 7407 168 7408
spec 7402 512 7409
refl 7382
law 7411
subst 7399 7381 7387 7410 7412
subst 7386 7388 7369 7398 7413
* 1 519
s 7415
= 6529 7416
+ 283 17
s 7418
= 1 7383
addS 283 17
law 7421
refl 7380
law 7423
subst 7420 7380 7419 7422 7424
= 563 193
+ 561 112
= 1 7427
refl 7418
law 7429
subst 7428 7418 127 838 7430
refl 561
law 7432
subst 7426 127 7418 7431 7433
subst 4793 7419 7380 7425 7434
refl 6559
law 7436
subst 7417 561 7380 7435 7437
subst 7379 7382 7369 7414 7438
subst 7378 6559 7369 7439 7437
refl 7371
law 7441
subst 7377 7369 6559 7440 7442
+ 7351 7362
s 7444
+ 7353 7365
s 7446
= 7447 193
= 1 7373
* 7372 1
* 733 1
* 2718 1
+ 7451 7452
= 7450 7453
+ 872 5
* 7455 1
* 872 1
+ 7457 59
= 7456 7458
all 7459
spec 80 2360 838
spec 7460 513 7461
spec 7454 7342 7462
refl 7370
law 7464
subst 7449 7370 7444 7463 7465
refl 7445
law 7467
subst 7448 7444 7370 7466 7468
addS 7351 7362
law 7470
subst 7368 7445 7371 7469 7471
subst 7368 7371 7347 7443 7472
+ 7353 193
= 7360 7474
= 1 7365
= 7365 1
* 168 7340
* 512 7341
* 7478 7479
* 519 7332
* 1 7481
= 7482 7358
* 283 7331
= 1 7484
= 7484 1
* 168 5
* 283 7487
* 283 17
* 561 7489
= 7490 571
refl 7488
law 7492
subst 7491 7487 512 838 7493
+ 6991 5255
+ 5279 7495
+ 5 7496
= 1 7490
= 7490 1
+ 5 5279
* 5424 7500
* 4762 5262
= 7502 1
+ 7500 7495
+ 5262 1
+ 17 6683
= 7505 7506
spec 4519 5279 4520
spec 7507 7495 7508
* 51 7500
* 112 7500
+ 7510 7511
* 51 5262
* 127 5262
+ 7513 7514
= 7515 1
+ 7500 7511
+ 5262 7514
= 7518 7505
= 7514 1
+ 5255 6991
+ 1 5280
= 6651 7522
spec 15 5255 838
spec 7523 6991 7524
* 112 5279
+ 148 7526
* 127 5257
+ 146 7528
= 7529 1
+ 5255 7526
+ 5280 7528
= 7532 6651
= 7528 1
* 5 348
* 17 5250
= 7536 70
refl 7535
law 7538
subst 7537 348 5257 5677 7539
* 5255 17
* 5280 1
* 17 5126
= 7542 7543
spec 6719 112 6720
spec 7544 17 7545
* 148 17
* 146 112
= 7548 5772
refl 7547
law 7550
subst 7549 148 5255 6013 7551
= 1 7548
* 146 1
* 127 70
= 7554 7555
spec 5988 5 5989
spec 7556 17 7557
subst 7553 7547 7526 7558 7551
subst 7534 7547 7541 7552 7559
subst 7534 7541 7535 7546 7560
subst 7534 7535 6991 7540 7561
refl 7531
law 7563
subst 7533 7526 6991 7562 7564
+ 1 7528
= 7529 7566
refl 7527
law 7568
subst 7567 148 5255 6013 7569
subst 7530 7531 7521 7565 7570
* 127 25
+ 146 5126
= 7572 7573
* 364 8
+ 5128 4778
= 7575 7576
all 7577
spec 74 112 838
spec 7578 5 7579
spec 7574 5279 7580
subst 7520 7527 7521 7571 7581
subst 7520 7521 7495 7525 7582
refl 7517
law 7584
subst 7519 7511 7495 7583 7585
+ 1 7514
= 7515 7587
= 7513 1
* 51 5279
+ 5088 7590
+ 4128 6059
= 7592 1
+ 5 7590
+ 17 6059
= 7595 25
spec 56 5279 838
refl 7594
law 7598
subst 7596 7590 5279 7597 7599
+ 1 6059
= 7592 7601
refl 7591
law 7603
subst 7602 5088 5 6073 7604
subst 7593 7594 7500 7600 7605
spec 6080 5279 6086
subst 7589 7591 7500 7606 7607
refl 7512
law 7609
subst 7588 7510 7500 7608 7610
subst 7516 7517 7504 7586 7611
spec 6181 7500 6182
subst 7503 7512 7504 7612 7613
subst 7503 7504 7497 7509 7614
* 5424 7487
* 4762 7489
= 7617 6179
= 7489 1
* 7215 5
* 5424 17
= 7621 1
+ 5088 69
+ 4128 348
= 7624 1
+ 5 69
+ 17 348
= 7627 25
refl 7626
law 7629
subst 7628 69 5279 6892 7630
= 7624 7016
refl 7623
law 7633
subst 7632 5088 5 6073 7634
subst 7625 7626 7500 7631 7635
= 6160 6163
spec 4785 17 4786
spec 7637 5 7638
subst 7622 7623 7500 7636 7639
= 7489 6619
= 283 1
spec 2305 51 2306
= 1 5632
= 5632 1
= 5636 193
add0 17
law 7647
refl 7237
law 7649
subst 7646 1554 17 7648 7650
addS 17 0
law 7652
subst 7645 7237 168 7651 7653
refl 7233
law 7655
subst 7644 7233 168 7654 7656
subst 7642 7233 7215 7643 7657
refl 7487
law 7659
subst 7641 168 7215 7658 7660
subst 7619 7620 7500 7640 7661
refl 7616
law 7663
subst 7618 7487 7500 7662 7664
* 1 7489
= 7490 7666
subst 7667 283 5424 5649 7493
subst 7499 7616 7501 7665 7668
subst 7499 7501 7497 7615 7669
subst 7498 7488 7497 7670 7493
+ 5 5255
* 7215 7672
+ 17 5280
* 5424 7674
= 7675 1
+ 5279 6991
+ 7672 7677
+ 5257 7090
+ 7674 7679
= 7680 1
+ 5255 7677
+ 5 7682
+ 5280 7679
+ 17 7684
= 7685 25
= 7684 1
+ 5279 7521
+ 5280 7090
+ 5257 7689
= 7690 6683
refl 7688
law 7692
subst 7691 7521 7495 7525 7693
+ 5280 6683
+ 5257 6651
= 7695 7696
+ 5395 8
+ 5395 1
+ 5 7699
= 7698 7700
all 7701
spec 34 5255 838
spec 7702 5279 7703
spec 7697 6991 7704
subst 7687 7688 7496 7694 7705
refl 7683
law 7707
subst 7686 7682 7496 7706 7708
+ 7674 1
+ 17 6651
= 7710 7711
spec 4519 5255 4520
spec 7712 7677 7713
subst 7681 7683 7497 7709 7714
* 51 7672
* 17 7672
+ 7716 7717
* 51 7674
* 112 7674
+ 7719 7720
= 7721 1
+ 7672 7717
+ 7674 7720
= 7724 7710
= 7720 1
+ 69 7126
* 112 5280
+ 348 7728
= 7729 1
+ 5279 7126
+ 5257 7728
= 7732 6683
= 7728 1
* 5279 112
spec 6757 112 6758
* 348 127
= 7737 5118
refl 7136
law 7739
subst 7738 69 5279 6892 7740
= 1 7737
spec 7034 112 7035
subst 7742 7136 7126 7743 7740
subst 7734 7136 7735 7741 7744
subst 7734 7735 6991 7736 7745
refl 7731
law 7747
subst 7733 7126 6991 7746 7748
+ 1 7728
= 7729 7750
refl 7727
law 7752
subst 7751 69 5279 6892 7753
subst 7730 7731 7677 7749 7754
* 112 25
+ 348 238
= 7756 7757
spec 5483 5 5484
spec 7758 5255 7759
subst 7726 7727 7677 7755 7760
refl 7723
law 7762
subst 7725 7717 7677 7761 7763
+ 1 7720
= 7721 7765
= 7719 1
+ 5088 6794
* 51 5280
+ 4128 7769
= 7770 1
+ 5 6794
+ 17 7769
= 7773 25
spec 56 5255 838
refl 7772
law 7776
subst 7774 6794 5255 7775 7777
+ 1 7769
= 7770 7779
refl 7768
law 7781
subst 7780 5088 5 6073 7782
subst 7771 7772 7672 7778 7783
spec 6080 5255 6086
subst 7767 7768 7672 7784 7785
refl 7718
law 7787
subst 7766 7716 7672 7786 7788
subst 7722 7723 7678 7764 7789
spec 7637 7672 7638
subst 7676 7718 7678 7790 7791
subst 7676 7678 7497 7715 7792
* 7215 7340
* 5424 7331
= 7795 6160
= 7331 1
* 5424 5
* 4762 17
= 7799 1
+ 5088 148
+ 4128 146
= 7802 1
+ 5 148
+ 17 146
= 7805 25
refl 7804
law 7807
subst 7806 148 5255 6013 7808
+ 1 146
= 7802 7810
refl 7801
law 7812
subst 7811 5088 5 6073 7813
subst 7803 7804 7672 7809 7814
spec 6181 5 6182
subst 7800 7801 7672 7815 7816
= 7331 6619
refl 7340
law 7819
subst 7818 283 5424 5649 7820
subst 7797 7798 7672 7817 7821
refl 7794
law 7823
subst 7796 7340 7672 7822 7824
* 1 7331
= 7484 7826
refl 7478
law 7828
subst 7827 168 7215 7658 7829
subst 7486 7794 7673 7825 7830
subst 7486 7673 7497 7793 7831
subst 7486 7497 7488 7671 7832
subst 7486 7488 2359 7494 7833
subst 7485 7478 2359 7834 7829
* 732 1
= 7836 7358
= 1 7481
= 7481 1
* 512 283
* 7840 2359
* 519 561
* 7842 732
* 1 732
= 7843 7844
* 519 1
= 7846 7415
spec 66 512 838
spec 7847 283 7848
refl 7841
law 7850
subst 7845 7840 2359 7849 7851
= 1 7843
* 7842 1
* 519 571
= 7854 7855
* 690 5
* 7857 1
* 690 59
= 7858 7859
all 7860
spec 86 512 838
spec 7861 283 7862
spec 7856 2359 7863
subst 7853 7841 7479 7864 7851
subst 7839 7841 7300 7852 7865
refl 7479
law 7867
subst 7838 7479 7300 7866 7868
refl 7301
law 7870
subst 7837 7300 7479 7869 7871
subst 7483 2359 7478 7835 7872
* 7331 1
* 2718 7874
* 7484 7846
= 7875 7876
* 4230 59
* 690 1
* 568 7879
= 7878 7880
all 7881
* 3374 59
* 1983 70
= 7883 7884
all 7885
all 7886
spec 354 168 838
spec 7887 512 7888
spec 7882 7340 7889
spec 7877 7341 7890
subst 7477 7480 7301 7873 7891
refl 7362
law 7893
subst 7476 7362 7301 7892 7894
refl 7356
law 7896
subst 7475 7301 7362 7895 7897
subst 7361 7364 7347 7473 7898
+ 7353 1
= 7354 7900
refl 7352
law 7902
subst 7901 7299 7302 838 7903
subst 7355 7356 7347 7899 7904
+ 7333 1
* 733 7906
+ 7353 7451
= 7907 7908
* 872 8
+ 7322 7457
= 7910 7911
all 7912
spec 74 2360 838
spec 7913 7342 7914
spec 7909 1 7915
subst 7350 7352 7347 7905 7916
mp 7348 7349 7917
intro 7918
mp 7339 7344 7919
intro 7920
mp 7330 838 7921
intro 7922
gen 7923
mp 7305 7321 7924
intro 7925
dne 7926
mp 7298 838 7927
intro 7928
gen 7929
mp 7194 7289 7930
intro 7931
dne 7932
mp 7191 838 7933
intro 7934
gen 7935
mp 378 838 7936
intro 7937
dne 7938
intro 7939
intro 7940
intro 7941
intro 7942
gen 7943
gen 7944
gen 7945
gen 7946
mp 401 7181 7947
intro 7948
* 5250 69
= 7950 1
* 112 83
* 112 69
* 127 7953
= 7954 1
* 112 5585
* 146 148
= 1 7957
spec 7556 70 7557
refl 350
law 7960
subst 7958 350 7956 7959 7961
= 7954 5126
= 7953 1
* 17 148
= 1 7965
= 7965 1
= 7965 70
refl 5585
law 7969
subst 7968 70 6619 6743 7970
subst 7967 7124 6987 7145 7971
subst 7966 5585 6987 7972 7970
* 17 64
= 7526 1
* 1 69
= 7535 59
refl 7976
law 7978
subst 7977 69 5279 6892 7979
* 6619 5
spec 6735 5 6736
* 70 5
= 7547 6619
refl 7983
law 7985
subst 7984 70 6619 6743 7986
= 1 7547
spec 6718 5 6748
subst 7988 7983 7974 7989 7986
subst 7975 7983 7981 7987 7990
subst 7975 7981 7976 7982 7991
subst 7975 7976 6987 7980 7992
= 7953 238
refl 83
law 7995
subst 7994 59 64 6711 7996
subst 7964 7974 6987 7993 7997
subst 7964 6987 5585 7973 7998
refl 7952
law 8000
subst 7963 83 5585 7999 8001
subst 7955 7956 350 7962 8002
spec 5987 59 5990
subst 7951 7952 350 8003 8004
gen 8005
gen 8006
gen 8007
gen 8008
mp 355 7949 8009
intro 8010
spec 337 1 838
mp 229 8012 838
* 168 1
* 17 6616
s 8015
= 8014 8016
imp 8017 89
all 8018
imp 8019 89
s 59
* 6 8021
= 8022 341
spec 8018 8021 838
s 64
* 193 8025
* 1 1
* 1 8027
s 8028
= 8026 8029
subst 2960 5 193 838 2962
s 6
* 6 5
s 8033
* 8032 8034
= 8035 1
+ 8027 8028
+ 8027 8037
+ 8027 8038
+ 1 8039
+ 1 8040
+ 1 8041
+ 51 8042
+ 51 8043
* 193 193
* 193 8045
s 8046
* 6 6
* 6 8048
s 8049
= 1 8050
= 8050 1
+ 8043 51
+ 339 340
+ 339 8054
+ 339 8055
+ 5 8056
+ 5 8057
+ 5 8058
+ 51 8059
+ 8060 51
= 8061 1
+ 8042 51
+ 51 8063
+ 8059 51
+ 51 8065
= 8066 216
= 8065 1
+ 51 8041
+ 1 8069
spec 6116 8041 6118
+ 8041 51
+ 1 8072
+ 8058 51
+ 5 8074
= 8075 8
= 8074 1
+ 51 8040
+ 1 8078
spec 6116 8040 6118
+ 8040 51
+ 1 8081
+ 8057 51
+ 5 8083
= 8084 8
= 8083 1
+ 51 8039
+ 1 8087
spec 6116 8039 6118
+ 8039 51
+ 1 8090
+ 8056 51
+ 5 8092
= 8093 8
= 8092 1
+ 51 8038
+ 8027 8096
+ 339 216
+ 339 1
+ 51 8099
= 8098 8100
+ 6616 8
+ 6616 1
+ 5 8103
= 8102 8104
all 8105
spec 34 8027 838
spec 8106 51 8107
spec 8101 8038 8108
+ 8038 51
+ 8027 8110
+ 8055 51
+ 339 8112
= 8113 8099
= 8112 1
+ 51 8037
+ 8027 8116
spec 8101 8037 8108
+ 8037 51
+ 8027 8119
+ 8054 51
+ 339 8121
= 8122 8099
= 8121 1
+ 51 8028
+ 8027 8125
spec 8101 8028 8108
+ 8028 51
+ 8027 8128
+ 340 51
+ 339 8130
= 8131 8099
+ 340 1
+ 1 340
= 8133 8134
spec 15 8028 838
spec 8135 51 8136
refl 8129
law 8138
subst 8132 8128 8125 8137 8139
+ 8054 1
+ 339 8133
= 8141 8142
+ 6616 5
+ 8144 1
= 8145 8102
all 8146
spec 23 8027 838
spec 8147 8028 8148
spec 8143 51 8149
subst 8124 8129 8126 8140 8150
subst 8124 8126 8116 8127 8151
refl 8120
law 8153
subst 8123 8119 8116 8152 8154
+ 8055 1
+ 339 8141
= 8156 8157
spec 8147 8037 8148
spec 8158 51 8159
subst 8115 8120 8117 8155 8160
subst 8115 8117 8096 8118 8161
refl 8111
law 8163
subst 8114 8110 8096 8162 8164
+ 8056 1
+ 339 8156
= 8166 8167
spec 8147 8038 8148
spec 8168 51 8169
subst 8095 8111 8097 8165 8170
subst 8095 8097 8087 8109 8171
refl 8091
law 8173
subst 8094 8090 8087 8172 8174
+ 8057 1
+ 5 8166
= 8176 8177
spec 22 8039 4562
spec 8178 51 8179
subst 8086 8091 8088 8175 8180
subst 8086 8088 8078 8089 8181
refl 8082
law 8183
subst 8085 8081 8078 8182 8184
+ 8058 1
+ 5 8176
= 8186 8187
spec 22 8040 4562
spec 8188 51 8189
subst 8077 8082 8079 8185 8190
subst 8077 8079 8069 8080 8191
refl 8073
law 8193
subst 8076 8072 8069 8192 8194
+ 8059 1
+ 5 8186
= 8196 8197
spec 22 8041 4562
spec 8198 51 8199
subst 8068 8073 8070 8195 8200
subst 8068 8070 8043 8071 8201
refl 8064
law 8203
subst 8067 8063 8043 8202 8204
+ 8060 1
+ 51 8196
= 8206 8207
spec 6666 8042 6667
spec 8208 51 8209
subst 8062 8064 8044 8205 8210
s 8043
= 1 8061
+ 8043 0
s 8214
+ 8060 0
s 8216
= 8217 193
add0 8043
law 8219
refl 8215
law 8221
subst 8218 8214 8043 8220 8222
addS 8043 0
law 8224
subst 8062 8215 8212 8223 8225
refl 8053
law 8227
subst 8213 8053 8212 8226 8228
= 8050 193
= 8049 1
+ 1 8027
+ 1 8232
+ 51 8233
* 216 8234
+ 5 339
+ 5 8236
+ 51 8237
* 4781 8238
= 8239 1
+ 1 8038
+ 8234 8241
+ 5 8055
+ 8238 8243
= 8244 1
+ 8233 8241
+ 51 8246
+ 8237 8243
+ 51 8248
= 8249 216
= 8248 1
+ 8232 8241
+ 1 8252
+ 8236 8243
+ 5 8254
= 8255 8
= 8254 1
+ 8027 8241
+ 1 8258
+ 339 8243
+ 5 8260
= 8261 8
+ 339 8
+ 5 8099
= 8263 8264
spec 8106 1 8107
spec 8265 8038 8266
refl 8259
law 8268
subst 8262 8258 8040 8267 8269
+ 8236 1
= 8271 8264
spec 22 8027 4562
spec 8272 8241 8273
subst 8257 8259 8041 8270 8274
refl 8253
law 8276
subst 8256 8252 8041 8275 8277
+ 8237 1
+ 5 8271
= 8279 8280
spec 22 8232 4562
spec 8281 8241 8282
subst 8251 8253 8042 8278 8283
refl 8247
law 8285
subst 8250 8246 8042 8284 8286
+ 8238 1
+ 51 8279
= 8288 8289
spec 6666 8233 6667
spec 8290 8241 8291
subst 8245 8247 8043 8287 8292
* 51 8234
* 1 8234
+ 8294 8295
* 51 8238
* 5 8238
+ 8297 8298
= 8299 1
+ 8234 8295
+ 8238 8298
= 8302 8288
= 8298 1
* 1 8233
+ 52 8305
* 5 8237
+ 4613 8307
= 8308 1
+ 1 8305
+ 5 8307
= 8311 8
= 8307 1
* 1 8232
+ 8027 8314
* 5 8236
+ 339 8316
= 8317 8099
* 5 8
+ 339 59
= 8319 8320
spec 73 1 4667
spec 8321 8027 8322
refl 8315
law 8324
subst 8318 8314 8037 8323 8325
spec 8321 8232 8322
subst 8313 8315 8038 8326 8327
refl 8310
law 8329
subst 8312 8305 8038 8328 8330
+ 1 8307
= 8308 8332
refl 8306
law 8334
subst 8333 52 1 4675 8335
subst 8309 8310 8241 8331 8336
spec 4682 8233 4683
subst 8304 8306 8241 8337 8338
refl 8301
law 8340
subst 8303 8295 8241 8339 8341
+ 1 8298
= 8299 8343
= 8297 1
* 51 8233
+ 6791 8346
* 51 8237
+ 6791 8348
= 8349 1
+ 51 8346
+ 51 8348
= 8352 216
= 8348 1
* 51 8232
+ 55 8355
* 51 8236
+ 5088 8357
= 8358 1
+ 1 8355
+ 5 8357
= 8361 8
= 8357 1
* 51 8027
+ 55 8364
* 51 339
+ 5088 8366
= 8367 1
+ 1 8364
+ 5 8366
= 8370 8
spec 56 8027 838
refl 8369
law 8373
subst 8371 8364 8027 8372 8374
+ 1 8366
= 8367 8376
refl 8365
law 8378
subst 8377 55 1 5185 8379
subst 8368 8369 8232 8375 8380
spec 6084 1 6085
spec 6083 8027 8382
subst 8363 8365 8232 8381 8383
refl 8360
law 8385
subst 8362 8355 8232 8384 8386
+ 1 8357
= 8358 8388
refl 8356
law 8390
subst 8389 55 1 5185 8391
subst 8359 8360 8233 8387 8392
spec 6083 8232 8382
subst 8354 8356 8233 8393 8394
refl 8351
law 8396
subst 8353 8346 8233 8395 8397
+ 1 8348
= 8349 8399
refl 8347
law 8401
subst 8400 6791 51 6806 8402
subst 8350 8351 8234 8398 8403
spec 6813 8233 6814
subst 8345 8347 8234 8404 8405
refl 8296
law 8407
subst 8344 8294 8234 8406 8408
subst 8300 8301 8242 8342 8409
spec 4785 1 4786
spec 4784 8234 8411
subst 8240 8296 8242 8410 8412
subst 8240 8242 8043 8293 8413
* 216 8045
* 4781 8048
= 8416 4782
= 8048 1
* 216 216
* 4781 4781
= 8420 1
+ 216 8232
spec 6665 8232 7255
* 1 216
+ 6811 8424
* 51 4781
* 5 4781
+ 8426 8427
= 8428 1
+ 216 8424
+ 4781 8427
= 8431 6664
= 8427 1
+ 52 8027
+ 4613 339
+ 1 339
= 8435 8436
refl 8434
law 8438
subst 8437 52 1 4675 8439
spec 4682 1 4683
subst 8433 8434 8232 8440 8441
refl 8430
law 8443
subst 8432 8424 8232 8442 8444
+ 1 8427
= 8428 8446
= 8426 1
+ 6791 5088
= 8449 1
+ 51 55
+ 51 5088
= 8452 216
refl 8451
law 8454
subst 8453 55 1 5185 8455
+ 1 5088
= 8449 8457
refl 6812
law 8459
subst 8458 6791 51 6806 8460
subst 8450 8451 216 8456 8461
spec 6813 1 6814
subst 8448 6812 216 8462 8463
refl 8425
law 8465
subst 8447 6811 216 8464 8466
subst 8429 8430 8422 8445 8467
spec 4784 216 8411
subst 8421 8425 8422 8468 8469
subst 8421 8422 8234 8423 8470
* 216 193
* 4781 6
= 8473 4782
refl 8472
law 8475
subst 8474 193 216 7278 8476
* 1 6
= 8048 8478
refl 8045
law 8480
subst 8479 193 216 7278 8481
subst 8418 8472 8419 8477 8482
subst 8418 8419 8234 8471 8483
refl 8415
law 8485
subst 8417 8045 8234 8484 8486
* 1 8048
= 8049 8488
refl 8046
law 8490
subst 8489 193 216 7278 8491
subst 8231 8415 8235 8487 8492
subst 8231 8235 8043 8414 8493
refl 8047
law 8495
subst 8230 8046 8043 8494 8496
subst 8052 8212 8053 8229 8497
subst 8052 8053 8044 8211 8498
subst 8051 8047 8044 8499 8496
+ 51 216
+ 51 8232
* 8501 8502
+ 51 4781
+ 51 8236
* 8504 8505
= 8506 1
+ 1 8241
+ 51 8508
+ 8502 8509
+ 5 8243
+ 51 8511
+ 8505 8512
= 8513 1
+ 8232 8509
+ 51 8515
+ 8236 8512
+ 51 8517
= 8518 216
= 8517 1
+ 8027 8509
+ 1 8521
+ 339 8512
+ 5 8523
= 8524 8
= 8523 1
+ 8027 8508
+ 51 8527
+ 339 8511
+ 51 8529
= 8530 216
= 8529 1
spec 8265 8241 8266
subst 8532 8259 8041 8270 8533
refl 8528
law 8535
subst 8531 8527 8041 8534 8536
spec 8101 8508 8108
subst 8526 8528 8069 8537 8538
refl 8522
law 8540
subst 8525 8521 8069 8539 8541
spec 8272 8509 8273
subst 8520 8522 8070 8542 8543
subst 8520 8070 8043 8071 8544
refl 8516
law 8546
subst 8519 8515 8043 8545 8547
+ 8505 1
+ 51 8271
= 8549 8550
spec 6666 8232 6667
spec 8551 8509 8552
subst 8514 8516 8044 8548 8553
* 51 8502
* 216 8502
+ 8555 8556
* 51 8505
* 4781 8505
+ 8558 8559
= 8560 1
+ 8502 8556
+ 8505 8559
= 8563 8549
= 8559 1
+ 1 8037
+ 8502 8566
+ 5 8054
+ 8505 8568
= 8569 1
+ 8232 8566
+ 51 8571
+ 8236 8568
+ 51 8573
= 8574 216
= 8573 1
+ 8027 8566
+ 1 8577
+ 339 8568
+ 5 8579
= 8580 8
spec 8265 8037 8266
refl 8578
law 8583
subst 8581 8577 8241 8582 8584
spec 8272 8566 8273
subst 8576 8578 8508 8585 8586
refl 8572
law 8588
subst 8575 8571 8508 8587 8589
spec 8551 8566 8552
subst 8570 8572 8509 8590 8591
* 1 8502
+ 8555 8593
* 5 8505
+ 8558 8595
= 8596 1
+ 8502 8593
+ 8505 8595
= 8599 8549
= 8595 1
+ 52 8314
+ 4613 8316
= 8603 1
+ 1 8314
+ 5 8316
= 8606 8
refl 8605
law 8608
subst 8607 8314 8037 8323 8609
+ 1 8316
= 8603 8611
refl 8602
law 8613
subst 8612 52 1 4675 8614
subst 8604 8605 8566 8610 8615
spec 4682 8232 4683
subst 8601 8602 8566 8616 8617
refl 8598
law 8619
subst 8600 8593 8566 8618 8620
+ 1 8595
= 8596 8622
= 8558 1
+ 6791 8355
+ 6791 8357
= 8626 1
+ 51 8355
+ 51 8357
= 8629 216
refl 8628
law 8631
subst 8630 8355 8232 8384 8632
= 8626 8388
refl 8625
law 8635
subst 8634 6791 51 6806 8636
subst 8627 8628 8502 8633 8637
spec 6813 8232 6814
subst 8624 8625 8502 8638 8639
refl 8594
law 8641
subst 8623 8555 8502 8640 8642
subst 8597 8598 8567 8621 8643
spec 4784 8502 8411
subst 8565 8594 8567 8644 8645
subst 8565 8567 8509 8592 8646
refl 8562
law 8648
subst 8564 8556 8509 8647 8649
+ 1 8559
= 8560 8651
refl 8557
law 8653
subst 8652 8555 8502 8640 8654
subst 8561 8562 8510 8650 8655
* 8504 1
+ 55 4782
= 8657 8658
spec 4785 216 4786
spec 8659 8502 8660
subst 8507 8557 8510 8656 8661
subst 8507 8510 8044 8554 8662
* 193 1
s 8664
* 8501 8665
* 8504 8034
= 8667 8657
= 8034 1
+ 8232 51
+ 8236 51
= 8671 1
+ 51 8027
+ 1 8673
spec 6116 8027 6118
+ 8027 51
+ 1 8676
+ 339 51
+ 5 8678
= 8679 8
= 8099 8436
spec 15 8027 838
spec 8681 51 8682
refl 8677
law 8684
subst 8680 8676 8673 8683 8685
spec 8272 51 8273
subst 8672 8677 8674 8686 8687
subst 8672 8674 8502 8675 8688
s 8232
= 1 8671
+ 8232 0
s 8692
+ 8236 0
s 8694
= 8695 193
add0 8232
law 8697
refl 8693
law 8699
subst 8696 8692 8232 8698 8700
addS 8232 0
law 8702
subst 8672 8693 8690 8701 8703
refl 8670
law 8705
subst 8691 8670 8690 8704 8706
= 8034 193
= 8033 1
* 216 1
* 4781 5
= 8711 1
+ 55 8027
+ 5088 339
= 8714 8436
refl 8713
law 8716
subst 8715 55 1 5185 8717
spec 4784 1 8411
subst 8712 8713 8232 8718 8719
= 8033 64
refl 8664
law 8722
subst 8721 193 216 7278 8723
subst 8709 8710 8232 8720 8724
refl 8665
law 8726
subst 8708 8664 8232 8725 8727
subst 8669 8690 8670 8707 8728
subst 8669 8670 8502 8689 8729
refl 8666
law 8731
subst 8668 8665 8502 8730 8732
* 1 8034
= 8035 8734
s 193
= 8032 1
+ 216 51
+ 4781 51
= 8739 1
+ 51 7259
+ 51 7231
= 8742 216
refl 8741
law 8744
subst 8743 7259 216 7261 8745
spec 6665 51 7255
subst 8740 8741 8501 8746 8747
s 216
= 1 8739
+ 216 0
s 8751
+ 4781 0
s 8753
= 8754 193
add0 216
law 8756
refl 8752
law 8758
subst 8755 8751 216 8757 8759
addS 216 0
law 8761
subst 8740 8752 8749 8760 8762
refl 8738
law 8764
subst 8750 8738 8749 8763 8765
= 8032 193
refl 8736
law 8768
subst 8767 193 216 7278 8769
subst 8737 8749 8738 8766 8770
subst 8737 8738 8501 8748 8771
* 8736 8665
refl 8773
law 8774
subst 8735 8736 8501 8772 8775
subst 8036 8666 8503 8733 8776
subst 8036 8503 8044 8663 8777
subst 8036 8044 8047 8500 8778
subst 8030 193 5 8031 8779
mp 8023 8024 8780
intro 8781
mp 8020 838 8782
intro 8783
gen 8784
mp 196 8013 8785
intro 8786
dne 8787
intro 8788
gen 8789
mp 347 8011 8790
intro 8791
spec 198 1 838
= 0 1
imp 8794 89
imp 229 8795
spec 189 0 838
spec 8796 1 8797
mp 229 8798 838
subst 1684 1 0 838 1785
mp 8794 8799 8800
intro 8801
mp 192 8793 8802
intro 8803
gen 8804
mp 338 8792 8805
intro 8806
imp 316 89
all 8808
= 3167 17
imp 8810 89
all 8811
imp 8812 89
imp 8813 89
imp 616 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
* 193 5
spec 300 8820 838
spec 8819 17 8821
imp 624 89
all 8823
imp 8824 89
spec 8823 1 838
imp 3174 624
* 381 1
+ 8828 5
= 8829 512
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
imp 815 8834
imp 8835 89
imp 8836 824
all 8837
= 309 519
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
imp 307 8843
imp 8844 89
= 519 318
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
imp 307 8850
imp 8851 89
imp 8845 8852
all 8853
all 8854
spec 329 112 838
spec 8855 17 8856
spec 8838 5 8857
spec 8827 1 8858
mp 316 8859 838
mp 325 8826 8860
intro 8861
mp 8825 838 8862
intro 8863
gen 8864
mp 8809 8822 8865
intro 8866
dne 8867
gen 8868
gen 8869
gen 8870
mp 336 8807 8871
intro 8872
mp 315 838 3313
intro 8874
dne 8875
mp 307 838 8876
mp 313 838 838
intro 8878
intro 8879
mp 315 838 8880
intro 8881
dne 8882
spec 464 1 838
= 1 3326
subst 8885 309 127 838 3337
subst 1815 309 318 3338 8886
mp 319 8884 8887
intro 8888
mp 466 838 8889
intro 8890
gen 8891
mp 312 8883 8892
intro 8893
dne 8894
mp 322 8877 8895
intro 8896
intro 8897
gen 8898
gen 8899
gen 8900
gen 8901
mp 330 8873 8902
intro 8903
= 289 168
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
imp 287 8909
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
imp 299 8914
all 8915
= 7 168
imp 8917 89
all 8918
imp 8919 89
+ 8014 5
= 8921 0
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
imp 8920 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
ind 299
+ 58 0
= 8933 0
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
imp 220 8938
imp 8939 89
spec 8929 0 838
mp 220 838 7196
* 193 0
+ 8943 0
= 8944 0
spec 8935 0 838
* 6 0
+ 8947 0
= 8948 1
mul0 193
law 8950
add0 8943
law 8952
subst 8949 8943 0 8951 8953
mp 8945 8946 8954
intro 8955
mp 8937 8942 8956
intro 8957
mp 8940 8941 8958
intro 8959
mp 8931 8932 8960
+ 571 5
= 8962 283
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
imp 6284 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
mp 293 838 838
intro 8973
intro 8974
mp 295 838 8975
intro 8976
dne 8977
+ 3377 5
= 8979 561
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
imp 6375 8984
imp 8985 89
imp 8986 89
all 8987
imp 8988 89
= 6 283
imp 8990 89
+ 906 1
= 8992 561
imp 8993 89
all 8994
imp 8995 89
+ 571 168
= 8997 283
imp 8998 89
all 8999
imp 9000 89
imp 9001 89
imp 8996 9002
imp 9003 89
spec 8987 6 838
imp 7230 89
+ 786 1
= 9007 5
imp 9008 89
all 9009
imp 9010 89
imp 9006 9011
imp 850 9012
spec 210 6 838
spec 9013 283 9014
mp 2521 9015 838
mp 8991 9016 838
mp 8996 838 9017
+ 288 6
= 9019 168
spec 8999 1 838
+ 568 168
= 9022 1
s 289
s 3360
= 9025 193
refl 9024
law 9027
subst 9026 289 17 838 9028
addS 288 5
law 9030
subst 9023 9024 168 9029 9031
mp 9020 9021 9032
intro 9033
mp 9001 9018 9034
intro 9035
mp 9004 9005 9036
intro 9037
mp 8989 838 9038
intro 9039
+ 571 0
= 9041 283
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
imp 4117 9046
imp 9047 89
spec 8987 0 838
spec 220 112 838
mp 4117 838 9050
* 283 193
+ 9052 0
= 9053 168
spec 9043 193 838
+ 3804 0
= 9056 1
+ 288 283
= 3648 1
+ 64 1
+ 64 168
= 9060 9061
= 1 561
= 1 168
refl 6
law 9065
subst 9064 6 283 838 9066
refl 283
law 9068
subst 9063 283 6 9067 9069
+ 58 6
refl 9071
law 9072
subst 9062 6 283 9070 9073
subst 9059 9019 168 9032 9074
mulS 283 1
law 9076
add0 9052
law 9078
subst 9057 9052 9058 9077 9079
subst 9057 9058 168 9075 9080
mp 9054 9055 9081
intro 9082
mp 9045 9051 9083
intro 9084
mp 9048 9049 9085
intro 9086
mp 8989 838 9087
intro 9088
mp 8991 9040 9089
intro 9090
dne 9091
mp 8989 838 9092
intro 9093
gen 9094
mp 292 8978 9095
intro 9096
dne 9097
intro 9098
mp 295 838 3537
intro 9100
dne 9101
mp 287 9099 9102
mp 8972 838 9103
intro 9104
gen 9105
mp 298 838 9106
intro 9107
dne 9108
intro 9109
gen 9110
mp 8916 8961 9111
gen 9112
mp 301 8904 9113
intro 9114
= 8 283
imp 9116 89
all 9117
imp 9118 89
imp 9119 268
imp 229 9120
all 9121
imp 9122 272
imp 9123 89
imp 9124 89
imp 229 9125
imp 9126 89
imp 9127 89
all 9128
imp 9129 89
imp 280 9130
all 9131
= 8 0
imp 9133 89
all 9134
imp 9135 89
imp 9136 268
imp 229 9137
all 9138
imp 9139 200
imp 9140 89
imp 9141 89
imp 229 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
ind 280
= 59 168
imp 9149 89
all 9150
imp 9151 89
imp 9136 9152
imp 229 9153
all 9154
imp 102 89
imp 9155 9156
imp 9157 89
imp 9158 89
imp 220 9159
imp 9160 89
spec 9145 193 838
= 216 0
imp 9163 89
all 9164
imp 9165 89
spec 181 0 838
imp 108 229
imp 225 9168
all 9169
spec 125 51 838
spec 9170 1 9171
spec 9169 0 9172
mp 229 9173 838
mp 9136 9174 838
mp 9166 9167 9175
intro 9176
dne 9177
intro 9178
intro 9179
gen 9180
mp 9155 838 9181
mp 102 9182 3149
intro 9183
mp 9158 8942 9184
intro 9185
mp 9161 9162 9186
intro 9187
mp 9147 9148 9188
= 8 561
imp 9190 89
all 9191
imp 9192 89
imp 9193 268
imp 229 9194
all 9195
imp 635 89
imp 9196 9197
imp 9198 89
imp 9199 89
imp 229 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
* 5 168
= 216 9206
imp 9207 89
all 9208
imp 9209 89
* 17 283
= 59 9211
imp 9212 89
all 9213
imp 9214 89
imp 9119 9215
imp 229 9216
all 9217
= 113 9206
imp 9219 89
all 9220
imp 9221 89
imp 9222 89
imp 9218 9223
imp 9224 89
imp 9225 89
imp 9210 9226
imp 9227 89
spec 9203 8478 838
= 216 168
imp 9230 89
all 9231
imp 9232 89
spec 236 1 838
spec 235 6 9234
mp 229 9235 838
spec 220 5 838
mp 9233 9236 9237
mp 9210 838 9238
imp 9064 89
= 70 112
imp 9241 89
all 9242
imp 9243 89
= 70 148
imp 9245 89
all 9246
imp 9247 89
imp 9244 9248
spec 249 1 838
spec 248 5 9250
spec 9249 168 9251
imp 363 416
imp 229 9253
spec 9254 1 838
mp 229 9255 838
spec 251 17 6494
spec 209 168 3911
mp 9119 9258 838
mp 9240 9259 838
mp 287 9257 9260
mp 264 9256 9261
mp 268 9252 9262
mp 9215 838 9263
intro 9264
= 64 9206
spec 9213 5 838
= 6619 9211
subst 1684 1 168 838 1785
* 1 283
= 288 9270
spec 66 168 838
spec 9271 5 9272
subst 9268 168 1 9269 9273
mp 9266 9267 9274
intro 9275
mp 9215 838 9276
intro 9277
mp 9240 9265 9278
intro 9279
dne 9280
intro 9281
intro 9282
gen 9283
mp 9218 838 9284
= 8 9206
imp 9286 89
all 9287
imp 9288 89
spec 2298 1 2299
spec 1577 8478 9290
mp 121 9291 838
spec 259 1 838
spec 258 6 9293
mp 9233 9294 9237
mp 9289 9292 9295
mp 9222 9285 9296
intro 9297
mp 9225 9239 9298
intro 9299
mp 9228 9229 9300
intro 9301
intro 9302
mp 121 838 838
intro 9304
intro 9305
mp 273 838 9306
intro 9307
dne 9308
mp 121 9303 9309
intro 9310
mp 271 838 838
intro 9312
intro 9313
mp 273 838 9314
intro 9315
dne 9316
mp 271 9311 9317
intro 9318
mp 274 838 838
intro 9320
intro 9321
mp 276 838 9322
intro 9323
dne 9324
mp 274 9319 9325
intro 9326
mp 276 838 2487
intro 9328
dne 9329
mp 229 9327 9330
intro 9331
mp 277 9332 838
mp 9205 838 9333
intro 9334
gen 9335
mp 279 838 9336
intro 9337
dne 9338
intro 9339
gen 9340
mp 9132 9189 9341
gen 9342
mp 282 9115 9343
intro 9344
+ 4616 1
= 9346 69
imp 9347 89
all 9348
imp 9349 89
= 25 4616
imp 9351 89
all 9352
imp 9353 89
= 113 5469
imp 9355 89
all 9356
imp 9357 89
+ 5469 1
= 9359 5
imp 9360 89
all 9361
imp 9362 89
imp 9363 121
imp 9358 9364
spec 1578 4613 1580
spec 9365 59 9366
= 5 4613
spec 1585 4613 1586
= 1 4616
refl 4613
law 9371
subst 9370 4613 5 4639 9372
mp 9368 9369 9373
mp 9354 9367 9374
= 9359 148
imp 9376 89
all 9377
imp 9378 89
imp 229 9379
imp 1634 9380
= 147 5480
imp 9382 89
all 9383
imp 9384 89
imp 108 9385
imp 890 9386
all 9387
* 364 17
+ 9389 1
= 9390 148
imp 9391 89
all 9392
imp 9393 89
imp 108 9394
imp 1110 9395
all 9396
all 9397
spec 157 5 838
spec 9398 5 9399
spec 9388 51 9400
spec 9381 1 9401
mp 1630 9402 1663
mp 229 9403 838
mp 9350 9375 9404
intro 9405
gen 9406
gen 9407
mp 260 9345 9408
intro 9409
+ 7233 1
= 9411 7231
imp 9412 89
all 9413
imp 9414 89
= 5347 18
imp 9416 89
all 9417
imp 9418 89
imp 9419 1056
all 9420
spec 166 5 838
spec 9421 1 9422
spec 164 51 9423
= 169 7231
imp 9425 89
all 9426
imp 9427 89
= 9411 168
imp 9429 89
all 9430
imp 9431 89
+ 5632 1
= 9433 283
imp 9434 89
all 9435
imp 9436 89
= 9433 5
imp 9438 89
all 9439
imp 9440 89
imp 850 9441
imp 9437 9442
+ 4794 1
= 9444 17
imp 9445 89
all 9446
imp 9447 89
= 9444 5
imp 9449 89
all 9450
imp 9451 89
imp 108 9452
imp 9448 9453
all 9454
spec 125 7231 838
spec 9455 6 9456
spec 9443 7259 9457
= 7231 6
imp 7235 9441
spec 110 7231 838
spec 9460 6 9461
subst 9064 6 4781 7248 9066
subst 7235 4781 6 9463 7232
mp 9459 9462 9464
mp 9432 9458 9465
= 7 7231
imp 9467 89
all 9468
imp 9469 89
= 665 168
imp 9471 89
all 9472
imp 9473 89
imp 186 850
imp 9474 9475
spec 2564 193 2565
spec 9476 7259 9477
mp 173 9478 838
= 193 7259
imp 7258 186
spec 110 193 838
spec 9481 7259 9482
subst 7262 7259 216 7261 7276
subst 7258 216 7259 9484 7278
mp 9480 9483 9485
mp 9470 9479 9486
mp 9428 9466 9487
mp 9415 9424 9488
intro 9489
gen 9490
gen 9491
mp 253 9410 9492
intro 9493
= 5126 348
imp 9495 89
all 9496
imp 9497 89
* 112 64
= 9499 69
spec 9496 64 838
* 127 5279
= 9502 1
* 238 5
* 5480 17
= 9505 6619
refl 9504
law 9507
subst 9506 238 17 838 9508
= 1 9505
spec 5988 1 5989
spec 5515 5 9511
subst 9510 9504 9499 9512 9508
subst 9503 9504 69 9509 9513
mp 9500 9501 9514
intro 9515
mp 9498 838 9516
intro 9517
gen 9518
mp 241 838 9519
intro 9520
dne 9521
intro 9522
gen 9523
gen 9524
gen 9525
mp 250 9494 9526
intro 9527
+ 6791 1
= 9529 69
imp 9530 89
all 9531
imp 9532 89
= 216 6791
imp 9534 89
all 9535
imp 9536 89
= 9529 5
imp 9538 89
all 9539
imp 9540 89
imp 9541 229
imp 9537 9542
spec 9170 6791 9171
spec 9543 59 9544
= 51 6791
= 51 1
imp 9547 229
spec 110 51 838
spec 9548 6791 9549
= 1 6791
refl 6791
law 9552
subst 9551 6791 51 6806 9553
mp 9546 9550 9554
mp 9537 9545 9555
= 9529 148
imp 9557 89
all 9558
imp 9559 89
imp 229 9560
imp 493 9561
= 4129 5480
imp 9563 89
all 9564
imp 9565 89
imp 108 9566
imp 359 9567
all 9568
spec 4144 5 4145
spec 9569 51 9570
spec 9562 1 9571
mp 225 9572 838
mp 229 9573 838
mp 9533 9556 9574
intro 9575
intro 9576
gen 9577
gen 9578
mp 237 9528 9579
intro 9580
imp 97 220
spec 175 0 838
spec 9582 1 9583
mp 97 9584 1665
gen 9585
mp 221 9581 9586
intro 9587
spec 2564 1 2565
spec 6261 5 9589
spec 2933 1 2934
mp 108 9591 838
mp 187 9592 838
mp 186 9590 9593
mp 204 9594 838
mp 2554 2555 9595
intro 9596
dne 9597
intro 9598
intro 9599
gen 9600
gen 9601
mp 215 9588 9602
intro 9603
mp 192 8793 838
= 562 112
imp 9606 89
all 9607
imp 9608 89
spec 9607 1 838
+ 561 5
= 9611 1
= 1 133
refl 135
law 9614
subst 9613 135 17 838 9615
subst 4430 17 135 9616 4437
= 9611 128
+ 51 2304
+ 112 193
+ 127 6
= 1 9621
= 9621 1
+ 112 216
+ 127 4781
= 9625 1
+ 51 113
+ 51 1641
= 9628 216
spec 5018 1 5019
refl 9627
law 9631
subst 9629 113 2304 9630 9632
+ 127 216
+ 51 128
= 9634 9635
spec 5030 51 5031
spec 9636 1 9637
subst 9626 9627 9619 9633 9638
= 9621 128
refl 9620
law 9641
subst 9640 193 216 7278 9642
subst 9623 9624 9619 9639 9643
subst 9622 9620 9619 9644 9642
+ 5424 1
+ 4762 5
= 9647 1
+ 4762 1
= 9649 9635
spec 6666 112 6667
spec 9650 1 9651
subst 9648 9627 9619 9633 9652
= 9611 13
refl 665
law 9655
subst 9654 283 5424 5649 9656
subst 9612 9646 9619 9653 9657
subst 9612 9619 9620 9645 9658
subst 9618 193 5 8031 9659
subst 9612 135 17 9617 9660
mp 6256 9610 9661
intro 9662
mp 9609 838 9663
intro 9664
gen 9665
mp 196 9605 9666
intro 9667
dne 9668
mp 6259 838 9669
intro 9670
= 112 1
= 112 113
= 1 1564
refl 1554
law 9675
subst 9674 1554 17 7648 9676
subst 9673 0 1 8800 9677
subst 9672 25 5 838 9678
mp 37 838 9679
intro 9680
dne 9681
mp 6259 838 9682
intro 9683
mp 192 9671 9684
intro 9685
dne 9686
mp 6259 838 9687
intro 9688
gen 9689
mp 107 838 9690
intro 9691
dne 9692
intro 9693
intro 9694
gen 9695
gen 9696
mp 211 9604 9697
intro 9698
imp 186 89
= 8 168
imp 9701 89
all 9702
imp 9703 89
imp 9700 9704
all 9705
imp 206 9706
all 9707
imp 97 89
imp 9709 9136
all 9710
ind 206
mp 97 838 1665
intro 9713
dne 9714
intro 9715
gen 9716
mp 9711 9712 9717
= 25 283
imp 9719 89
all 9720
imp 9721 89
spec 175 1 838
spec 174 17 9723
imp 9197 363
spec 9725 1 838
= 562 6
imp 9727 89
all 9728
imp 9729 89
imp 635 9730
spec 175 17 838
spec 9731 1 9732
mp 121 9733 838
subst 976 193 5 8031 9734
mp 6259 838 9735
intro 9736
mp 272 9726 9737
mp 264 9724 9738
subst 9193 193 5 8031 9739
mp 9722 838 9740
intro 9741
gen 9742
mp 196 9605 9743
intro 9744
dne 9745
mp 9704 838 9746
intro 9747
spec 97 6 838
subst 9119 0 1 8800 9749
mp 9704 838 9750
intro 9751
mp 192 9748 9752
intro 9753
dne 9754
intro 9755
gen 9756
intro 9757
gen 9758
mp 9708 9718 9759
mp 207 9699 9760
intro 9761
= 193 0
imp 9763 89
= 6 193
imp 9765 89
all 9766
imp 9767 89
imp 9764 9768
imp 198 9769
all 9770
= 0 0
imp 9772 89
= 0 193
imp 9774 89
all 9775
imp 9776 89
imp 9773 9777
ind 198
refl 0
law 9780
mp 9772 838 9781
intro 9782
dne 9783
intro 9784
mp 9778 9779 9785
= 193 193
spec 9766 1 838
refl 193
law 9789
mp 9787 9788 9790
intro 9791
intro 9792
intro 9793
gen 9794
mp 9771 9786 9795
mp 199 9762 9796
intro 9797
mp 186 9590 838
spec 110 1 838
spec 109 5 9800
subst 2960 5 1 838 2962
mp 1684 9801 9802
mp 204 9799 9803
mp 2554 2555 9804
intro 9805
intro 9806
gen 9807
gen 9808
mp 190 9798 9809
intro 9810
nz 1
law 9812
+ 5 193
= 9814 1579
+ 1 6
= 9816 7264
= 6 0
imp 9817 9818
+ 1 168
= 9820 13
= 168 5
imp 9821 9822
all 9823
spec 46 193 838
spec 9824 0 9825
spec 9819 5 9826
+ 17 6
= 9828 1
subst 7214 5 1579 1593 838
+ 17 4781
= 9831 1
+ 17 216
= 9833 7224
spec 4871 51 4872
spec 9834 1 9835
subst 9832 6115 7211 7222 9836
= 9828 25
refl 9814
law 9839
subst 9838 193 216 7278 9840
subst 9829 6114 7211 9837 9841
subst 9829 7211 7 7253 9842
subst 9829 7 1579 9830 9843
mp 9815 9827 9844
mp 9763 9813 9845
mp 89 838 9846
intro 9847
gen 9848
mp 179 838 9849
intro 9850
dne 9851
intro 9852
gen 9853
mp 182 9811 9854
intro 9855
spec 9472 1 838
+ 283 5
= 9858 193
= 1 135
refl 25
law 9861
subst 9860 25 5 838 9862
subst 2960 5 25 9863 2962
= 9858 1
+ 51 42
s 25
= 1 1321
= 1321 1
+ 42 51
+ 5 112
+ 9871 51
= 9872 1
+ 1 7215
spec 6116 17 6118
+ 1 7233
+ 5 5632
= 9877 8
refl 9876
law 9879
subst 9878 7233 7215 7643 9880
+ 9871 1
= 9882 4869
spec 22 17 4562
spec 9883 51 9884
subst 9873 9876 9874 9881 9885
subst 9873 9874 9866 9875 9886
s 42
= 1 9872
+ 42 0
s 9890
+ 9871 0
s 9892
= 9893 193
add0 42
law 9895
refl 9891
law 9897
subst 9894 9890 42 9896 9898
addS 42 0
law 9900
subst 9873 9891 9888 9899 9901
refl 9870
law 9903
subst 9889 9870 9888 9902 9904
= 1321 193
spec 2305 1 2306
refl 9867
law 9908
subst 9906 25 42 9907 9909
subst 9869 9888 9870 9905 9910
subst 9869 9870 9866 9887 9911
subst 9868 9867 9866 9912 9909
+ 5424 5
= 9914 1
+ 51 135
= 9916 216
refl 7224
law 9918
subst 9917 25 42 9907 9919
= 9646 9627
spec 6666 17 6667
spec 9921 1 9922
subst 9915 7224 9866 9920 9923
= 9858 13
refl 169
law 9926
subst 9925 168 7215 7658 9927
subst 9865 7223 9866 9924 9928
subst 9865 9866 9867 9913 9929
subst 9859 25 5 9864 9930
mp 170 9857 9931
intro 9932
mp 9474 838 9933
intro 9934
gen 9935
mp 107 838 9936
intro 9937
dne 9938
intro 9939
gen 9940
gen 9941
mp 176 9856 9942
intro 9943
spec 130 1 838
+ 113 5
= 9946 18
= 5347 113
= 1641 112
imp 9948 9949
= 1650 8
= 1649 5
imp 9951 9952
all 9953
spec 40 113 838
spec 9954 17 9955
spec 9950 5 9956
+ 1641 17
= 9958 1
+ 1 9871
+ 133 5
= 1 9961
= 9961 1
+ 17 127
+ 9964 5
= 9965 1
+ 5 2304
spec 32 112 4887
+ 17 1641
= 9969 25
refl 4869
law 9971
subst 9970 113 2304 9630 9972
+ 9964 1
+ 17 128
= 9974 9975
spec 4519 112 4520
spec 9976 1 9977
subst 9966 4869 9967 9973 9978
subst 9966 9967 9960 9968 9979
= 9961 13
spec 5018 5 5019
refl 159
law 9983
subst 9981 135 9871 9982 9984
subst 9963 9882 9960 9980 9985
subst 9962 159 9960 9986 9984
+ 2304 5
+ 1810 17
= 9989 1
+ 1 135
+ 5 133
= 9992 8
refl 9991
law 9994
subst 9993 135 9871 9982 9995
+ 1810 1
= 9997 5039
spec 22 112 4562
spec 9998 5 9999
subst 9990 9991 9960 9996 10000
= 9958 42
refl 9946
law 10003
subst 10002 113 2304 9630 10004
subst 9959 9988 9960 10001 10005
subst 9959 9960 159 9987 10006
subst 9959 159 18 838 10007
mp 9947 9957 10008
mp 114 9945 10009
intro 10010
mp 132 838 10011
intro 10012
gen 10013
mp 162 838 10014
intro 10015
dne 10016
intro 10017
gen 10018
gen 10019
gen 10020
mp 167 9944 10021
intro 10022
* 364 112
+ 10024 1
= 10025 146
imp 10026 89
all 10027
imp 10028 89
* 512 127
+ 10030 1
= 10031 10024
imp 10032 89
all 10033
imp 10034 89
+ 5255 5126
+ 10024 10036
= 10037 146
spec 10033 10036 838
+ 5280 64
+ 10030 10040
= 10041 5772
= 1 4399
refl 475
law 10044
subst 10043 475 127 838 10045
subst 3328 127 475 10046 3330
* 4399 5
+ 5280 10048
+ 10030 10049
* 4399 1
= 10050 10051
= 1 1641
refl 113
law 10054
subst 10053 113 17 838 10055
subst 4430 17 113 10056 4437
= 10050 1
+ 5255 5395
+ 4443 10059
+ 64 10060
* 475 113
* 4399 1641
= 1 10063
= 10063 1
+ 5 364
* 10066 2304
+ 17 512
* 10068 1810
= 10069 1
+ 64 5255
+ 4443 5395
+ 10071 10072
+ 5279 5280
* 127 512
+ 4462 10075
+ 10074 10076
= 10077 1
+ 5255 10072
+ 64 10079
+ 5280 10076
+ 5279 10081
= 10082 5298
+ 5280 4489
+ 4462 6651
= 10084 10085
spec 7702 4443 7703
spec 10086 5395 10087
refl 10080
law 10089
subst 10083 10079 10060 10088 10090
+ 10074 1
+ 5279 6651
= 10092 10093
spec 5415 5255 5416
spec 10094 10072 10095
subst 10078 10080 10061 10091 10096
* 5 2304
* 364 2304
+ 10098 10099
* 17 1810
* 512 1810
+ 10101 10102
= 10103 1
+ 10071 10099
+ 10074 10102
= 10106 10092
= 10102 1
+ 4778 10024
+ 5099 10030
= 10110 1
+ 4443 10024
+ 4462 10030
= 10113 4489
spec 5106 112 5107
refl 10112
law 10116
subst 10114 10024 5395 10115 10117
+ 1 10030
= 10110 10119
refl 10109
law 10121
subst 10120 4778 4443 5108 10122
subst 10111 10112 10072 10118 10123
* 512 8
+ 5099 5105
= 10125 10126
* 519 8
* 519 5
+ 10129 7846
= 10128 10130
all 10131
spec 74 364 838
spec 10132 1 10133
spec 10127 112 10134
subst 10108 10109 10072 10124 10135
refl 10105
law 10137
subst 10107 10099 10072 10136 10138
+ 1 10102
= 10103 10140
= 10101 1
+ 59 5255
+ 69 5280
= 10144 7522
refl 10143
law 10146
subst 10145 59 64 6711 10147
spec 4630 1 4631
spec 72 112 10149
subst 10142 10143 10071 10148 10150
refl 10100
law 10152
subst 10141 10098 10071 10151 10153
subst 10104 10105 10073 10139 10154
* 10068 1
+ 70 5105
= 10156 10157
* 135 1
+ 238 59
= 10159 10160
all 10161
spec 80 5 838
spec 10162 364 10163
spec 10158 2304 10164
subst 10070 10100 10073 10155 10165
subst 10070 10073 10061 10097 10166
* 10066 113
* 10068 1641
= 10169 10156
refl 10168
law 10171
subst 10170 113 2304 9630 10172
* 1 1641
= 10063 10174
spec 4724 5 4725
refl 10062
law 10177
subst 10175 475 10066 10176 10178
subst 10065 10168 10067 10173 10179
subst 10065 10067 10061 10167 10180
subst 10064 10062 10061 10181 10178
+ 4443 5255
+ 64 10183
+ 5395 10184
+ 4462 5280
+ 5279 10186
+ 10075 10187
= 10188 1
+ 5395 10183
+ 64 10190
+ 10075 10186
+ 5279 10192
= 10193 5298
= 10192 1
+ 5395 5255
+ 4443 10196
+ 10075 5280
+ 4462 10198
= 10199 4489
+ 10075 1
+ 1 10075
= 10201 10202
spec 15 5395 838
spec 10203 5255 10204
refl 10197
law 10206
subst 10200 10196 10059 10205 10207
+ 10075 4489
+ 4462 10201
= 10209 10210
* 364 519
+ 10212 8
+ 10212 1
+ 5 10214
= 10213 10215
all 10216
spec 34 5395 838
spec 10217 4443 10218
spec 10211 5255 10219
subst 10195 10197 10060 10208 10220
refl 10191
law 10222
subst 10194 10190 10060 10221 10223
+ 10075 5298
+ 5279 10201
= 10225 10226
spec 10217 64 10218
spec 10227 10183 10228
subst 10189 10191 10061 10224 10229
* 475 1
+ 5255 10231
+ 5395 10232
+ 10075 10049
= 10234 10201
= 10049 1
+ 64 4443
+ 5255 10237
+ 5279 4462
+ 5280 10239
= 10240 1
+ 5255 4443
+ 64 10242
+ 5280 4462
+ 5279 10244
= 10245 5298
spec 7523 4443 7524
refl 10243
law 10248
subst 10246 10242 10183 10247 10249
+ 5280 5298
= 10251 10093
spec 7702 64 7703
spec 10252 4443 10253
subst 10241 10243 10184 10250 10254
= 10049 6651
= 10048 1
* 10066 1
* 10068 5
= 10259 1
+ 59 4778
+ 69 5099
= 10262 1
+ 64 4778
+ 5279 5099
= 10265 5298
refl 10264
law 10267
subst 10266 4778 4443 5108 10268
= 10262 5112
refl 10261
law 10271
subst 10270 59 64 6711 10272
subst 10263 10264 10237 10269 10273
spec 10158 1 10164
subst 10260 10261 10237 10274 10275
= 10048 64
refl 10231
law 10278
subst 10277 475 10066 10176 10279
subst 10257 10258 10237 10276 10280
refl 10232
law 10282
subst 10256 10231 10237 10281 10283
subst 10236 10238 10184 10255 10284
refl 10233
law 10286
subst 10235 10232 10184 10285 10287
+ 1 10049
= 10050 10289
+ 10024 10232
refl 10291
law 10292
subst 10290 10024 5395 10115 10293
subst 10058 10233 10185 10288 10294
subst 10058 10185 10061 10230 10295
subst 10058 10061 10062 10182 10296
subst 10052 113 17 10057 10297
subst 10042 475 127 10047 10298
mp 10038 10039 10299
intro 10300
mp 10035 838 10301
intro 10302
gen 10303
mp 116 838 10304
intro 10305
dne 10306
mp 10029 838 10307
intro 10308
gen 10309
mp 131 838 10310
intro 10311
dne 10312
intro 10313
intro 10314
gen 10315
gen 10316
gen 10317
gen 10318
mp 158 10023 10319
intro 10320
+ 364 112
+ 10322 1
= 10323 133
imp 10324 89
all 10325
imp 10326 89
+ 512 127
+ 10328 1
= 10329 10322
imp 10330 89
all 10331
imp 10332 89
+ 10322 8
= 10334 133
spec 10331 8 838
+ 10328 18
= 10337 2304
+ 4399 1
= 10337 10339
= 10337 1
+ 112 364
+ 5 10342
+ 1 10343
+ 475 113
+ 4399 1641
= 1 10346
= 10346 1
+ 10066 2304
+ 10068 1810
= 10350 1
+ 1 10342
+ 5 10352
spec 32 10342 4887
+ 364 2304
+ 5 10355
+ 512 1810
+ 17 10357
= 10358 25
= 10357 1
+ 1 10322
+ 5 10328
= 10362 8
spec 4724 112 4725
refl 10361
law 10365
subst 10363 10322 10342 10364 10366
+ 512 8
+ 5 1111
= 10368 10369
+ 519 8
+ 5 1456
= 10371 10372
all 10373
spec 34 364 838
spec 10374 1 10375
spec 10370 112 10376
subst 10360 10361 10352 10367 10377
refl 10356
law 10379
subst 10359 10355 10352 10378 10380
+ 10068 1
+ 17 1111
= 10382 10383
spec 4519 364 4520
spec 10384 2304 10385
subst 10351 10356 10353 10381 10386
subst 10351 10353 10344 10354 10387
+ 10066 113
+ 10068 1641
= 10390 10382
refl 10389
law 10392
subst 10391 113 2304 9630 10393
+ 1 1641
= 10346 10395
refl 10345
law 10397
subst 10396 475 10066 10176 10398
subst 10348 10389 10349 10394 10399
subst 10348 10349 10344 10388 10400
subst 10347 10345 10344 10401 10398
+ 10342 13
+ 127 512
+ 10404 4571
= 10405 1
+ 1 10066
+ 112 10407
+ 5 10068
+ 127 10409
= 10410 1
+ 112 10066
+ 1 10412
+ 127 10068
+ 5 10414
= 10415 8
+ 127 25
= 10417 9975
spec 5030 5 5031
spec 10418 364 10419
refl 10413
law 10421
subst 10416 10412 10343 10420 10422
spec 5040 10066 5041
subst 10411 10413 10344 10423 10424
+ 364 13
+ 112 10426
+ 512 4571
+ 127 10428
= 10429 128
= 10428 1
+ 1 475
+ 5 4399
= 10433 8
refl 10432
law 10435
subst 10434 475 10066 10176 10436
spec 10370 5 10376
subst 10431 10432 10407 10437 10438
refl 10427
law 10440
subst 10430 10426 10407 10439 10441
+ 10404 1
+ 127 1111
= 10443 10444
+ 475 1
= 10446 5027
all 10447
spec 23 112 838
spec 10448 364 10449
spec 10445 13 10450
subst 10406 10427 10408 10442 10451
subst 10406 10408 10344 10425 10452
+ 10342 8
+ 10404 18
= 10455 10443
refl 10454
law 10457
subst 10456 8 13 4829 10458
+ 1 18
= 10337 10460
refl 10334
law 10462
subst 10461 10322 10342 10364 10463
subst 10341 10454 10403 10459 10464
subst 10341 10403 10344 10453 10465
subst 10341 10344 10345 10402 10466
subst 10340 113 17 10057 10467
subst 10338 475 127 10047 10468
mp 10335 10336 10469
intro 10470
mp 10333 838 10471
intro 10472
gen 10473
mp 116 838 10474
intro 10475
dne 10476
mp 10327 838 10477
intro 10478
gen 10479
mp 131 838 10480
intro 10481
dne 10482
intro 10483
intro 10484
gen 10485
gen 10486
gen 10487
gen 10488
mp 145 10321 10489
intro 10490
= 5038 17
spec 1108 8 838
+ 364 18
= 10494 1
= 10494 13
= 1 1649
subst 10497 1641 112 838 2105
refl 112
law 10499
subst 6453 112 1641 10498 10500
+ 1 1810
+ 1649 5
= 1 10503
= 10503 1
+ 1789 5
= 10506 1
+ 5 3362
spec 32 127 4887
+ 17 475
= 10510 25
spec 4795 1 4796
refl 5039
law 10513
subst 10511 128 3362 10512 10514
+ 17 1106
= 1826 10516
spec 4519 127 4520
spec 10517 1 10518
subst 10507 5039 10508 10515 10519
subst 10507 10508 10502 10509 10520
= 10503 13
spec 4795 5 4796
refl 5347
law 10524
subst 10522 1641 1810 10523 10525
subst 10505 9997 10502 10521 10526
subst 10504 5347 10502 10527 10525
+ 127 13
+ 364 4571
= 10530 1
+ 5 1649
= 10532 8
refl 10395
law 10534
subst 10533 1641 1810 10523 10535
all 10370
spec 34 127 838
spec 10537 1 10538
spec 5029 5 10539
subst 10531 10395 10502 10536 10540
= 10494 1106
refl 5038
law 10543
subst 10542 8 13 4829 10544
subst 10495 10529 10502 10541 10545
subst 10495 10502 5347 10528 10546
subst 10496 1641 112 10501 10547
subst 10495 113 17 10057 10548
mp 10492 10493 10549
intro 10550
mp 1110 838 10551
intro 10552
gen 10553
mp 116 838 10554
intro 10555
dne 10556
mp 1056 838 10557
intro 10558
gen 10559
mp 116 838 10560
intro 10561
dne 10562
intro 10563
intro 10564
gen 10565
gen 10566
gen 10567
mp 126 10491 10568
intro 10569
= 1579 1
spec 106 0 838
= 1554 1
subst 10573 5 1 838 1590
mp 10571 10572 10574
intro 10575
intro 10576
gen 10577
gen 10578
mp 111 10570 10579
intro 10580
= 7259 193
spec 100 51 838
= 1 6
subst 10584 193 216 7278 9790
subst 7263 216 193 10585 7261
mp 10582 10583 10586
intro 10587
gen 10588
mp 103 10581 10589
intro 10590
spec 95 1 838
spec 3 1 838
mp 3 10592 10593
intro 10594
gen 10595
mp 98 10591 10596
intro 10597
= 7264 1
spec 90 0 838
mp 10599 10600 7268
intro 10601
gen 10602
mp 93 10598 10603
intro 10604
* 69 193
* 5 193
* 17 10607
= 10606 10608
imp 84 10609
all 10610
* 59 0
* 1 0
* 5 10613
= 10612 10614
ind 84
* 69 0
= 10617 1
* 5 0
* 17 0
= 10620 70
= 1 10619
mul0 1
law 10623
refl 10613
law 10625
subst 10622 10613 0 10624 10626
refl 10619
law 10628
subst 10621 0 10613 10627 10629
= 1 10620
mul0 5
law 10632
subst 10631 10619 0 10633 10629
subst 8794 10619 10614 10630 10634
mul0 59
law 10636
subst 10618 0 10614 10635 10637
mp 10615 10616 10638
* 348 6
= 10640 1
+ 82 69
* 348 5
+ 10643 348
= 10644 1
+ 83 69
+ 7953 348
= 10647 1
+ 59 5
* 17 10649
+ 69 17
* 112 10651
= 10652 238
* 17 6
= 1 10654
mulS 5 1
law 10656
refl 10607
law 10658
subst 10655 10607 10649 10657 10659
refl 10650
law 10661
subst 10653 10649 10607 10660 10662
= 1 10652
+ 69 1
* 112 10665
+ 7953 238
= 10666 10667
spec 5483 59 5484
spec 10668 5 10669
subst 10664 10650 10646 10670 10662
subst 10648 10650 10608 10663 10671
= 10644 7016
refl 10642
law 10674
subst 10673 82 83 838 10675
subst 10645 10646 10608 10672 10676
mulS 69 1
law 10678
subst 10641 10642 10608 10677 10679
intro 10680
gen 10681
mp 10611 10639 10682
gen 10683
gen 10684
mp 87 10605 10685
intro 10686
* 1144 5
= 10688 1
* 1 18
* 5 1144
= 10691 1
+ 6619 64
+ 5255 5279
= 10694 1
+ 70 64
+ 148 5279
+ 148 1
= 10697 10698
spec 66 1 838
spec 65 5 10700
refl 10696
law 10702
subst 10699 64 59 10701 10703
+ 1 5279
= 10694 10705
spec 65 17 10700
refl 10693
law 10708
subst 10706 6619 70 10707 10709
subst 10695 10696 77 10704 10710
* 5 113
+ 5255 59
= 10712 10713
spec 73 17 4667
spec 10714 5 10715
subst 10692 10693 77 10711 10716
* 1144 1
* 1 1144
= 10718 10719
spec 66 18 838
spec 10720 1 10721
subst 10689 10690 77 10717 10722
gen 10723
gen 10724
gen 10725
mp 81 10687 10726
intro 10727
* 17 9814
* 17 193
+ 69 10730
= 10729 10731
imp 72 10732
all 10733
* 5 7264
+ 59 10619
= 10735 10736
ind 72
* 17 1579
= 10739 1
= 69 1
+ 59 0
+ 69 0
= 10743 10665
refl 10742
law 10745
subst 10744 0 10619 10634 10746
= 1 10743
add0 59
law 10749
subst 10748 10742 59 10750 10746
subst 10741 10742 10736 10747 10751
= 10739 70
refl 10735
law 10754
subst 10753 7264 1 7268 10755
subst 10740 59 10736 10752 10756
mp 10737 10738 10757
* 112 9828
= 10759 1
* 17 9
* 112 784
= 10762 1
+ 68 17
* 112 18
+ 10765 112
= 10766 1
+ 71 17
+ 348 148
+ 10769 112
= 10770 1
+ 70 17
+ 69 10772
+ 148 112
+ 348 10774
+ 348 1
= 10775 10776
* 112 6
= 1 10778
mulS 17 1
law 10780
refl 10730
law 10782
subst 10779 10730 10772 10781 10783
refl 10773
law 10785
subst 10777 10772 10730 10784 10786
+ 10769 1
+ 348 10698
= 10788 10789
+ 5250 5
+ 10791 1
+ 5250 8
= 10792 10793
all 10794
spec 23 69 838
spec 10795 70 10796
spec 10790 17 10797
subst 10771 10773 10731 10787 10798
= 10766 2304
refl 10764
law 10801
subst 10800 68 71 838 10802
subst 10767 10768 10731 10799 10803
mulS 17 8
law 10805
subst 10763 10764 10731 10804 10806
= 10759 238
addS 5 1
law 10809
refl 10729
law 10811
subst 10808 9814 9 10810 10812
subst 10760 10761 10731 10807 10813
intro 10814
gen 10815
mp 10734 10758 10816
gen 10817
gen 10818
mp 75 10728 10819
intro 10820
= 10607 8820
imp 65 10822
all 10823
= 10613 48
ind 65
= 10619 1
* 0 5
= 1 10828
spec 49 1 838
refl 48
law 10831
subst 10829 48 0 10830 10832
subst 10827 0 48 10833 10624
mp 10825 10826 10834
= 10654 1
= 10651 1
+ 64 5
* 6 17
= 1 10839
spec 62 1 838
spec 61 5 10841
refl 8820
law 10843
subst 10840 8820 10838 10842 10844
= 10651 42
refl 10649
law 10847
subst 10846 59 64 838 10848
subst 10837 10838 8820 10845 10849
subst 10836 10649 8820 10850 10657
intro 10851
gen 10852
mp 10824 10835 10853
gen 10854
mp 67 10821 10855
intro 10856
* 6 193
+ 10607 193
= 10858 10859
imp 61 10860
all 10861
+ 10613 0
= 8943 10863
ind 61
= 8947 1
+ 10619 0
= 1 10867
add0 10613
law 10869
refl 10863
law 10871
subst 10868 10863 10613 10870 10872
subst 8794 10613 10863 10873 10627
subst 10866 0 10863 10874 8951
mp 10864 10865 10875
* 168 6
= 10877 1
+ 7487 168
= 10879 1
+ 60 6
+ 69 5
+ 10882 168
= 10883 1
+ 60 5
s 10885
+ 10882 17
s 10887
= 10888 1
+ 10649 1
s 10890
+ 10651 5
s 10892
= 10893 1
+ 10649 193
+ 10651 6
= 10896 9816
refl 10895
law 10898
subst 10897 10649 10607 10660 10899
= 1 10896
addS 10649 1
law 10902
subst 10901 10895 10891 10903 10899
subst 10894 10895 10859 10900 10904
= 10888 193
+ 10882 1
+ 10665 5
= 10907 10908
+ 445 1
+ 10776 5
= 10910 10911
all 10912
spec 29 59 838
spec 10913 1 10914
spec 10909 5 10915
refl 10886
law 10917
subst 10906 10885 10890 10916 10918
subst 10889 10891 10859 10905 10919
addS 60 5
law 10921
subst 10884 10886 10859 10920 10922
= 10879 9820
subst 10924 58 60 838 9073
subst 10880 10881 10859 10923 10925
mulS 6 1
law 10927
subst 10878 9071 10859 10926 10928
intro 10929
gen 10930
mp 10862 10876 10931
gen 10932
mp 63 10857 10933
intro 10934
* 51 193
= 10936 193
imp 56 10937
all 10938
* 51 0
= 10940 0
ind 56
mul0 51
law 10943
mp 10941 10942 10944
* 51 6
= 10946 1
+ 55 51
+ 5088 51
= 10949 1
+ 55 0
s 10951
+ 5088 0
s 10953
= 10954 1
s 55
s 5088
= 10957 193
refl 10956
law 10959
subst 10958 55 1 838 10960
= 10954 193
add0 55
law 10963
refl 10952
law 10965
subst 10962 10951 55 10964 10966
subst 10955 10956 193 10961 10967
addS 55 0
law 10969
subst 10950 10952 193 10968 10970
mulS 51 1
law 10972
subst 10947 10948 193 10971 10973
intro 10974
gen 10975
mp 10939 10945 10976
mp 57 10935 10977
intro 10978
= 4613 1
+ 10613 1
+ 10619 5
= 10982 1
= 10982 13
refl 10981
law 10985
subst 10984 10613 0 10624 10986
subst 10983 2 1 10593 10987
mulS 1 0
law 10989
subst 10980 10981 1 10988 10990
gen 10991
mp 54 10979 10992
intro 10993
* 0 193
= 10995 0
imp 49 10996
all 10997
* 0 0
= 10999 0
ind 49
mul0 0
law 11002
mp 11000 11001 11003
* 0 6
= 11005 1
+ 48 0
+ 10828 0
= 11008 1
add0 48
law 11010
subst 11009 48 0 838 11011
mulS 0 1
law 11013
subst 11006 11007 0 11012 11014
intro 11015
gen 11016
mp 10998 11004 11017
mp 50 10994 11018
intro 11019
= 113 25
imp 11021 3359
= 128 8
= 127 5
imp 11023 11024
all 11025
spec 40 17 838
spec 11026 5 11027
spec 11022 1 11028
= 135 1
= 9871 1
spec 14 5 7260
subst 11031 13 8 11032 838
subst 11030 42 8 11033 9907
mp 36 11029 11034
intro 11035
gen 11036
gen 11037
gen 11038
mp 47 11020 11039
intro 11040
+ 17 193
= 11042 9814
imp 11043 37
imp 38 11044
all 11045
= 1579 7264
imp 11047 104
ind 38
subst 10573 7264 1 7268 838
subst 1584 1579 1 11050 1593
intro 11051
mp 11048 11049 11052
= 9867 9
inj 25 8
law 11055
+ 112 6
= 11057 1
subst 11058 9814 9 10810 838
= 1 11057
addS 17 1
law 11061
refl 11042
law 11063
subst 11060 11042 9867 11062 11064
subst 9869 11042 9 11059 11065
mp 11054 11056 11066
mp 36 838 11067
intro 11068
intro 11069
gen 11070
mp 11046 11053 11071
gen 11072
gen 11073
mp 41 11041 11074
intro 11075
+ 112 18
= 11077 1
+ 1144 5
= 11079 1
+ 4571 1
+ 17 112
+ 11082 1
= 11083 5325
spec 4519 17 4520
spec 11084 1 11085
= 11079 13
spec 2305 5 2306
refl 19
law 11089
subst 11087 18 4571 11088 11090
subst 11080 11081 31 11086 11091
= 1 11079
= 1604 5324
spec 5349 5 5350
spec 11094 1 11095
subst 11093 19 20 11096 11090
subst 11078 19 31 11092 11097
gen 11098
gen 11099
gen 11100
mp 35 11076 11101
intro 11102
+ 17 13
+ 135 17
= 1 11105
spec 5349 1 5350
spec 4518 5 11107
refl 26
law 11109
subst 11106 26 11104 11108 11110
= 11077 113
refl 20
law 11113
subst 11112 8 13 4829 11114
subst 11078 11104 26 11111 11115
subst 11080 20 26 11116 11096
gen 11117
gen 11118
gen 11119
mp 30 11103 11120
intro 11121
+ 18 193
+ 17 9814
= 11123 11124
imp 21 11125
all 11126
+ 8 0
+ 5 7264
= 11128 11129
ind 21
+ 18 0
= 11132 1
= 18 25
= 1 1579
refl 7264
law 11136
subst 11135 7264 1 7268 11137
subst 11134 1 7264 11138 1673
add0 8
law 11140
subst 11133 8 11129 11139 11141
mp 11130 11131 11142
+ 1144 6
= 11144 1
s 19
s 11079
= 11147 1
s 20
s 11077
= 11150 1
+ 17 9
+ 112 784
= 11153 113
= 1 9828
subst 11155 9814 9 10810 9840
refl 11152
law 11157
subst 11154 9 9814 11156 11158
= 1 11153
addS 17 8
law 11161
subst 11160 11152 11149 11162 11158
subst 11151 11152 11124 11159 11163
= 11147 193
refl 11146
law 11166
subst 11165 19 20 838 11167
subst 11148 11149 11124 11164 11168
addS 18 1
law 11170
subst 11145 11146 11124 11169 11171
intro 11172
gen 11173
mp 11127 11143 11174
gen 11175
gen 11176
mp 24 11122 11177
intro 11178
= 9814 7206
imp 14 11180
all 11181
= 7264 2
ind 14
+ 0 5
= 1 11185
refl 2
law 11187
subst 11186 2 1 10593 11188
subst 10571 1 2 11189 7268
mp 11183 11184 11190
= 784 1
s 13
= 1 7209
spec 11 1 838
spec 10 5 11195
subst 11194 7206 11193 11196 7280
= 784 193
refl 9
law 11199
subst 11198 8 13 838 11200
subst 11192 11193 7206 11197 11201
subst 9829 9 7206 11202 10810
intro 11203
gen 11204
mp 11182 11191 11205
gen 11206
mp 16 11179 11207
intro 11208
+ 6 193
s 9814
= 11210 11211
imp 10 11212
all 11213
+ 193 0
= 11215 7265
ind 10
+ 6 0
= 11218 1
subst 9765 1 7264 11138 9790
add0 193
law 11221
subst 11219 193 7265 11220 11222
mp 11216 11217 11223
+ 168 6
= 11225 1
s 7
s 7212
= 11228 1
s 9
s 784
= 11231 193
refl 11230
law 11233
subst 11232 9 9814 11156 11234
= 11228 193
refl 11227
law 11237
subst 11236 7 9 838 11238
subst 11229 11230 11211 11235 11239
addS 6 1
law 11241
subst 11226 11227 11211 11240 11242
intro 11243
gen 11244
mp 11214 11224 11245
gen 11246
mp 12 11209 11247
intro 11248
+ 0 193
= 11250 193
imp 3 11251
all 11252
+ 0 0
= 11254 0
ind 3
add0 0
law 11257
mp 11255 11256 11258
+ 0 6
= 11260 1
s 2
s 11185
= 11263 193
refl 11262
law 11265
subst 11264 2 1 838 11266
addS 0 1
law 11268
subst 11261 11262 193 11267 11269
intro 11270
gen 11271
mp 11253 11259 11272
mp 4 11249 11273"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n9 + n10))) → False)) → False) → False)) → False))))))) → (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 + n8) = n5) → False)) → False)))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n9 + n10))))))))))) → ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, ((n7 + n8) = n5)))))))))))))))) :=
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
