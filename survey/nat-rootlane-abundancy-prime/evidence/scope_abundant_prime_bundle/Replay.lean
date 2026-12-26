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
= 6 82
imp 83 10
* 6 2
= 85 14
imp 86 10
all 87
imp 88 10
s 82
+ 90 2
= 91 6
imp 92 10
all 93
imp 94 10
+ 6 2
= 96 14
imp 97 10
all 98
imp 99 10
imp 100 10
imp 95 101
imp 102 10
imp 89 103
imp 84 104
all 105
all 106
imp 100 84
imp 95 108
all 109
all 110
= 25 6
imp 112 10
all 113
imp 114 10
imp 115 115
all 116
all 117
s 90
+ 119 2
= 120 6
imp 121 10
all 122
imp 123 10
= 2 90
imp 125 10
= 2 6
imp 126 127
imp 89 128
all 129
imp 130 10
imp 124 131
imp 132 10
* 90 6
s 134
= 120 135
imp 136 10
all 137
imp 138 10
* 2 135
+ 140 90
= 14 141
imp 142 10
all 143
imp 144 10
imp 145 10
imp 139 146
imp 147 10
= 25 33
imp 149 10
all 150
imp 151 10
* 6 40
s 153
+ 154 2
s 24
* 156 0
s 157
= 155 158
imp 159 10
all 160
imp 161 10
* 2 158
+ 163 153
= 4 164
imp 165 10
all 166
imp 167 10
imp 168 10
imp 162 169
imp 170 10
imp 64 171
imp 152 172
all 173
all 174
+ 5 2
v n5
s 177
* 178 6
s 179
= 176 180
imp 181 10
all 182
imp 183 10
* 2 180
+ 185 4
= 14 186
imp 187 10
all 188
imp 189 10
imp 190 10
imp 184 191
imp 192 10
imp 193 10
imp 175 194
imp 195 10
imp 196 10
imp 148 197
imp 198 10
imp 199 10
all 200
imp 201 10
imp 202 10
all 203
imp 204 10
= 96 4
imp 206 10
all 207
imp 208 10
= 25 177
imp 210 10
all 211
imp 212 10
v n9
* 6 214
s 215
+ 216 2
= 217 158
imp 218 10
all 219
imp 220 10
+ 163 215
= 4 222
imp 223 10
all 224
imp 225 10
imp 226 10
imp 221 227
imp 228 10
imp 64 229
imp 213 230
all 231
all 232
* 1 6
s 234
= 176 235
imp 236 10
all 237
imp 238 10
* 2 235
+ 240 4
= 14 241
imp 242 10
all 243
imp 244 10
imp 245 10
imp 239 246
imp 247 10
imp 248 10
imp 233 249
imp 250 10
imp 251 10
imp 148 252
imp 253 10
imp 254 10
all 255
imp 256 10
imp 257 10
all 258
imp 259 10
imp 260 10
imp 209 261
imp 262 10
imp 263 10
all 264
imp 265 10
imp 89 266
imp 205 267
all 268
all 269
all 270
imp 133 271
all 272
* 6 33
s 274
+ 275 2
= 276 158
imp 277 10
all 278
imp 279 10
+ 163 274
= 4 281
imp 282 10
all 283
imp 284 10
imp 285 10
imp 280 286
imp 287 10
imp 64 288
imp 30 289
all 290
all 291
imp 23 10
imp 292 293
imp 294 10
imp 295 10
imp 148 296
imp 297 10
imp 298 10
all 299
imp 300 10
imp 301 10
all 302
imp 303 10
imp 304 95
all 305
all 306
imp 95 307
all 308
+ 4 2
= 310 0
imp 311 10
all 312
imp 313 10
= 25 40
imp 315 10
all 316
imp 317 10
imp 318 230
all 319
all 320
s 26
* 322 6
s 323
= 176 324
imp 325 10
all 326
imp 327 10
* 2 324
+ 329 4
= 14 330
imp 331 10
all 332
imp 333 10
imp 334 10
imp 328 335
imp 336 10
imp 337 10
imp 321 338
imp 339 10
imp 340 10
imp 148 341
imp 342 10
imp 343 10
all 344
imp 345 10
imp 346 10
all 347
imp 348 10
imp 152 230
all 350
all 351
= 3 180
imp 353 10
all 354
imp 355 10
+ 185 0
= 14 357
imp 358 10
all 359
imp 360 10
imp 361 10
imp 356 362
imp 363 10
imp 364 10
imp 352 365
imp 366 10
imp 367 10
imp 148 368
imp 369 10
imp 370 10
all 371
imp 372 10
imp 373 10
all 374
imp 375 10
* 14 2
= 377 6
imp 378 10
all 379
imp 380 10
imp 376 381
imp 349 382
imp 314 383
all 384
all 385
all 386
all 387
all 388
= 120 177
imp 390 10
all 391
imp 392 10
= 176 0
imp 394 10
all 395
imp 396 10
imp 376 115
imp 349 398
imp 397 399
imp 393 400
all 401
all 402
all 403
all 404
all 405
* 40 26
= 25 407
imp 408 10
all 409
imp 410 10
imp 411 230
all 412
all 413
* 26 4
s 415
* 416 6
s 417
= 3 418
imp 419 10
all 420
imp 421 10
* 2 418
+ 423 0
= 14 424
imp 425 10
all 426
imp 427 10
imp 428 10
imp 422 429
imp 430 10
imp 431 10
imp 414 432
imp 433 10
imp 434 10
imp 148 435
imp 436 10
imp 437 10
all 438
imp 439 10
imp 440 10
all 441
imp 442 10
imp 304 443
all 444
all 445
imp 304 446
all 447
all 448
all 449
= 25 82
imp 451 10
all 452
imp 453 10
* 6 26
s 455
+ 456 2
= 457 158
imp 458 10
all 459
imp 460 10
+ 163 455
= 4 462
imp 463 10
all 464
imp 465 10
imp 466 10
imp 461 467
imp 468 10
imp 64 469
imp 454 470
all 471
all 472
= 3 135
imp 474 10
all 475
imp 476 10
+ 140 0
= 14 478
imp 479 10
all 480
imp 481 10
imp 482 10
imp 477 483
imp 484 10
imp 485 10
imp 473 486
imp 487 10
imp 488 10
imp 148 489
imp 490 10
imp 491 10
all 492
imp 493 10
imp 494 10
all 495
imp 496 10
imp 497 125
all 498
all 499
= 25 90
imp 501 10
all 502
imp 503 10
* 6 177
s 505
+ 506 2
= 507 158
imp 508 10
all 509
imp 510 10
+ 163 505
= 4 512
imp 513 10
all 514
imp 515 10
imp 516 10
imp 511 517
imp 518 10
imp 64 519
imp 504 520
all 521
all 522
* 119 6
s 524
= 3 525
imp 526 10
all 527
imp 528 10
* 2 525
+ 530 0
= 14 531
imp 532 10
all 533
imp 534 10
imp 535 10
imp 529 536
imp 537 10
imp 538 10
imp 523 539
imp 540 10
imp 541 10
imp 148 542
imp 543 10
imp 544 10
all 545
imp 546 10
imp 547 10
all 548
imp 549 10
all 550
imp 551 10
imp 500 552
imp 553 10
imp 554 10
imp 450 555
imp 556 10
imp 557 10
imp 406 558
imp 559 10
imp 560 10
imp 389 561
imp 562 10
imp 563 10
imp 309 564
imp 565 10
imp 566 10
imp 273 567
imp 568 10
imp 569 10
imp 118 570
imp 571 10
imp 572 10
imp 111 573
imp 574 10
imp 575 10
imp 107 576
imp 577 10
imp 578 10
imp 81 579
imp 580 10
= 120 0
imp 582 10
all 583
imp 584 10
* 90 33
s 586
= 91 587
imp 588 10
all 589
imp 590 10
* 2 587
+ 592 82
= 40 593
imp 594 10
all 595
imp 596 10
imp 597 10
imp 591 598
imp 599 10
* 90 177
s 601
= 120 602
imp 603 10
all 604
imp 605 10
* 2 602
+ 607 90
= 26 608
imp 609 10
all 610
imp 611 10
imp 612 10
imp 606 613
imp 614 10
* 5 33
s 616
= 25 617
imp 618 10
all 619
imp 620 10
* 2 617
+ 622 14
= 40 623
imp 624 10
all 625
imp 626 10
imp 627 10
imp 621 628
imp 629 10
* 5 177
s 631
= 32 632
imp 633 10
all 634
imp 635 10
* 2 632
+ 637 6
= 26 638
imp 639 10
all 640
imp 641 10
imp 642 10
imp 636 643
imp 644 10
= 3 33
imp 646 10
all 647
imp 648 10
v n10
* 1 650
s 651
= 25 652
imp 653 10
all 654
imp 655 10
v n11
* 2 652
+ 658 14
= 657 659
imp 660 10
all 661
imp 662 10
imp 663 10
imp 656 664
imp 665 10
* 1 40
s 667
= 32 668
imp 669 10
all 670
imp 671 10
* 2 668
+ 673 6
= 214 674
imp 675 10
all 676
imp 677 10
imp 678 10
imp 672 679
imp 680 10
+ 14 6
s 682
+ 683 2
s 1
* 685 650
s 686
= 684 687
imp 688 10
all 689
imp 690 10
* 2 687
+ 692 682
= 657 693
imp 694 10
all 695
imp 696 10
imp 697 10
imp 691 698
imp 699 10
* 685 40
s 701
= 457 702
imp 703 10
all 704
imp 705 10
* 2 702
+ 707 455
= 214 708
imp 709 10
all 710
imp 711 10
imp 712 10
imp 706 713
imp 714 10
imp 715 10
imp 700 716
imp 717 10
imp 681 718
imp 666 719
imp 649 720
all 721
all 722
all 723
imp 724 115
imp 645 725
imp 630 726
imp 615 727
imp 600 728
imp 585 729
all 730
all 731
all 732
all 733
all 734
all 735
all 736
all 737
imp 738 10
imp 581 739
imp 740 10"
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
+ 51 1
= 246 6
imp 247 89
all 248
imp 249 89
all 250
= 246 17
imp 252 89
all 253
imp 254 89
= 246 5
imp 256 89
all 257
imp 258 89
= 246 69
imp 260 89
all 261
imp 262 89
imp 259 263
imp 255 264
all 265
all 266
* 127 1
= 268 17
imp 269 89
all 270
imp 271 89
= 268 69
imp 273 89
all 274
imp 275 89
imp 272 276
all 277
all 278
all 279
imp 188 123
all 281
all 282
= 25 69
imp 284 89
all 285
imp 286 89
imp 259 287
all 288
all 289
= 8 127
imp 291 89
all 292
imp 293 89
= 59 17
imp 295 89
all 296
imp 297 89
imp 294 298
imp 259 299
all 300
imp 136 89
imp 301 302
imp 303 89
imp 304 89
imp 259 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
s 127
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 17
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
imp 326 89
all 327
imp 328 89
all 329
all 330
* 183 127
s 332
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 142
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
* 1 333
+ 347 5
= 142 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 337 353
imp 354 89
imp 346 355
all 356
all 357
all 358
all 359
imp 355 89
all 361
imp 362 89
all 363
all 364
all 365
imp 259 212
all 367
* 5 5
* 5 369
s 370
= 58 371
imp 372 89
all 373
imp 374 89
imp 259 375
all 376
* 127 17
* 378 59
* 163 70
= 379 380
all 381
all 382
all 383
all 384
= 246 142
imp 386 89
all 387
imp 388 89
= 8 142
imp 390 89
all 391
imp 392 89
v n5
= 59 394
imp 395 89
all 396
imp 397 89
imp 393 398
imp 259 399
all 400
= 25 127
imp 402 89
all 403
imp 404 89
= 7 17
imp 406 89
all 407
imp 408 89
* 183 394
s 410
* 411 5
* 313 394
s 413
* 414 1
s 415
= 412 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 409 423
imp 405 424
imp 401 425
imp 389 426
all 427
all 428
all 429
all 430
s 70
* 5 432
+ 433 1
* 17 434
s 435
s 69
* 437 432
= 436 438
all 439
all 440
all 441
= 59 127
imp 443 89
all 444
imp 445 89
imp 219 446
imp 259 447
all 448
= 7 127
imp 450 89
all 451
imp 452 89
* 6 142
s 454
* 455 1
* 313 142
s 457
* 458 17
s 459
= 456 460
imp 461 89
all 462
imp 463 89
imp 453 464
all 465
imp 466 89
all 467
imp 468 89
imp 449 469
imp 255 470
all 471
all 472
s 318
+ 378 5
* 474 475
+ 17 476
* 1 475
+ 478 17
* 479 313
+ 480 5
= 477 481
all 482
all 483
all 484
all 485
= 184 458
imp 487 89
all 488
imp 489 89
* 1 458
+ 491 17
= 394 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
* 458 1
= 500 5
imp 501 89
all 502
imp 503 89
+ 394 5
= 505 492
imp 506 89
all 507
imp 508 89
imp 509 89
imp 490 510
imp 511 89
imp 504 512
imp 499 513
all 514
all 515
all 516
all 517
all 518
= 246 127
imp 520 89
all 521
imp 522 89
= 59 142
imp 524 89
all 525
imp 526 89
imp 294 527
imp 259 528
all 529
= 5 492
imp 531 89
all 532
imp 533 89
imp 534 89
imp 490 535
imp 536 89
= 184 394
imp 538 89
all 539
imp 540 89
v n6
* 183 542
s 543
= 7 544
imp 545 89
all 546
imp 547 89
v n7
* 1 544
+ 550 5
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 548 556
imp 557 89
= 127 551
imp 559 89
all 560
imp 561 89
imp 562 89
imp 548 563
imp 564 89
imp 558 565
imp 541 566
all 567
all 568
imp 569 89
imp 537 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 294 575
imp 530 576
imp 523 577
all 578
all 579
all 580
all 581
imp 355 393
all 583
all 584
all 585
all 586
imp 215 409
all 588
all 589
s 142
+ 591 1
s 394
= 592 593
imp 594 89
all 595
imp 596 89
* 591 5
+ 598 127
= 599 394
* 591 1
+ 601 17
= 602 394
imp 603 219
imp 600 604
imp 597 605
all 606
all 607
all 608
all 609
all 610
all 611
= 184 313
imp 613 89
all 614
imp 615 89
+ 318 17
= 617 142
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
= 319 142
imp 625 89
all 626
imp 627 89
imp 628 89
imp 317 629
imp 630 89
imp 631 119
imp 624 632
all 633
all 634
all 635
all 636
imp 355 346
all 638
all 639
all 640
all 641
= 7 458
imp 643 89
all 644
imp 645 89
+ 491 5
= 394 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 646 652
imp 653 89
imp 654 119
imp 499 655
all 656
all 657
all 658
all 659
all 660
= 143 5
imp 662 89
all 663
imp 664 89
* 183 142
s 666
= 7 667
imp 668 89
all 669
imp 670 89
* 1 667
+ 672 5
= 127 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 671 678
imp 679 89
imp 558 680
imp 541 681
all 682
all 683
imp 684 89
all 685
imp 686 89
imp 665 687
imp 301 688
imp 259 689
all 690
all 691
all 692
all 693
+ 313 1
s 598
= 695 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 127
= 17 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
= 184 542
imp 710 89
all 711
imp 712 89
* 183 549
s 714
= 7 715
imp 716 89
all 717
imp 718 89
v n8
* 1 715
+ 721 5
= 720 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 719 727
imp 728 89
imp 729 355
imp 713 730
all 731
all 732
imp 733 89
imp 709 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
all 742
all 743
all 744
all 745
= 48 5
imp 747 89
all 748
imp 749 89
imp 750 206
all 751
= 70 5
imp 753 89
all 754
imp 755 89
imp 207 123
imp 756 757
all 758
all 759
= 5 0
imp 761 89
imp 219 89
imp 259 763
imp 764 89
imp 298 765
imp 762 766
all 767
all 768
imp 219 762
imp 259 770
all 771
all 772
imp 201 201
all 774
all 775
imp 298 119
imp 756 777
all 778
all 779
= 59 51
imp 781 89
all 782
imp 783 89
= 1 51
imp 784 785
all 786
s 51
+ 788 1
* 51 5
s 790
= 789 791
imp 792 89
all 793
imp 794 89
* 1 791
+ 796 51
= 17 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 795 802
imp 803 89
= 184 0
imp 805 89
all 806
imp 807 89
* 5 542
s 809
+ 810 1
s 183
* 812 127
s 813
= 811 814
imp 815 89
all 816
imp 817 89
* 1 814
+ 819 809
= 142 820
imp 821 89
all 822
imp 823 89
imp 824 89
imp 818 825
imp 826 89
imp 355 827
imp 808 828
all 829
all 830
= 695 791
imp 832 89
all 833
imp 834 89
+ 796 127
= 17 836
imp 837 89
all 838
imp 839 89
imp 840 89
imp 835 841
imp 842 89
imp 843 89
imp 831 844
imp 845 89
imp 846 89
imp 804 847
imp 848 89
imp 849 89
all 850
imp 851 89
imp 852 89
all 853
imp 854 89
imp 855 785
all 856
all 857
* 5 394
s 859
+ 860 1
= 861 814
imp 862 89
all 863
imp 864 89
+ 819 859
= 142 866
imp 867 89
all 868
imp 869 89
imp 870 89
imp 865 871
imp 872 89
imp 355 873
imp 808 874
all 875
all 876
imp 804 89
imp 877 878
imp 879 89
imp 880 89
imp 804 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 886 89
all 887
imp 888 89
all 889
s 542
= 184 891
imp 892 89
all 893
imp 894 89
* 5 549
s 896
+ 897 1
= 898 814
imp 899 89
all 900
imp 901 89
+ 819 896
= 142 903
imp 904 89
all 905
imp 906 89
imp 907 89
imp 902 908
imp 909 89
imp 355 910
imp 895 911
all 912
all 913
s 591
* 915 5
s 916
= 695 917
imp 918 89
all 919
imp 920 89
* 1 917
+ 922 127
= 17 923
imp 924 89
all 925
imp 926 89
imp 927 89
imp 921 928
imp 929 89
imp 930 89
imp 914 931
imp 932 89
imp 933 89
imp 804 934
imp 935 89
imp 936 89
all 937
imp 938 89
imp 939 89
all 940
imp 941 89
= 184 549
imp 943 89
all 944
imp 945 89
* 5 720
s 947
+ 948 1
= 949 814
imp 950 89
all 951
imp 952 89
+ 819 947
= 142 954
imp 955 89
all 956
imp 957 89
imp 958 89
imp 953 959
imp 960 89
imp 355 961
imp 946 962
all 963
all 964
* 593 5
s 966
= 695 967
imp 968 89
all 969
imp 970 89
* 1 967
+ 972 127
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 971 978
imp 979 89
imp 980 89
imp 965 981
imp 982 89
imp 983 89
imp 804 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
* 1 127
= 5 993
imp 994 89
imp 992 995
imp 996 89
imp 997 89
all 998
imp 999 89
imp 942 1000
all 1001
all 1002
all 1003
imp 231 89
all 1005
imp 1006 89
imp 1007 206
all 1008
imp 298 298
imp 102 1010
all 1011
imp 1012 89
imp 92 1013
imp 1014 89
imp 1015 89
imp 102 1016
imp 1017 89
all 1018
+ 69 1
= 1020 127
imp 1021 89
imp 453 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 259 1030
all 1031
all 1032
= 17 0
= 1 127
imp 1034 1035
+ 268 5
= 1037 142
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 453 1042
imp 1043 89
imp 523 1044
imp 1045 89
imp 1036 1046
imp 1047 89
imp 1024 1048
all 1049
all 1050
all 1051
all 1052
= 1 17
imp 761 1054
+ 70 5
= 1056 127
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 409 1061
imp 1062 89
imp 255 1063
imp 1064 89
imp 1055 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
all 1070
all 1071
imp 446 298
imp 527 1073
all 1074
imp 1075 89
imp 298 1076
imp 1077 89
imp 1078 89
imp 446 1079
imp 1080 89
imp 527 298
imp 446 1082
all 1083
imp 1084 89
imp 446 1085
imp 1086 89
imp 1087 89
imp 298 1088
imp 1089 89
imp 1081 1090
all 1091
all 1092
all 1093
= 268 18
imp 1095 89
all 1096
imp 1097 89
= 268 5
imp 1099 89
all 1100
imp 1101 89
imp 1098 1102
imp 272 1103
all 1104
all 1105
all 1106
imp 1098 272
imp 1102 1108
all 1109
all 1110
all 1111
+ 17 163
+ 0 268
= 1113 1114
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1121 756
all 1122
all 1123
* 394 5
+ 142 1125
* 394 1
+ 127 1127
= 1126 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
+ 127 1125
+ 17 1127
= 1136 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
= 1126 1137
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1144 1151
imp 1135 1152
all 1153
all 1154
all 1155
all 1156
* 142 5
+ 127 1158
* 142 1
+ 17 1160
= 1159 1161
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
+ 17 1158
+ 127 1160
= 1169 1170
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
imp 1168 1177
all 1178
all 1179
all 1180
= 1160 127
imp 1182 89
all 1183
imp 1184 89
imp 1168 1144
imp 1185 1186
all 1187
all 1188
all 1189
all 1190
imp 756 1121
all 1192
all 1193
imp 398 298
imp 527 1195
all 1196
imp 1197 89
imp 527 1198
imp 1199 89
imp 1200 89
imp 446 1201
imp 1202 89
imp 446 1195
all 1204
imp 1205 89
imp 527 1206
imp 1207 89
imp 1208 89
imp 298 1209
imp 1210 89
imp 1203 1211
imp 1135 1212
all 1213
all 1214
all 1215
all 1216
imp 1034 761
= 7 142
imp 1219 89
all 1220
imp 1221 89
+ 378 1
= 1223 142
imp 1224 89
imp 1222 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 523 1230
imp 1231 89
imp 1218 1232
imp 1233 89
imp 1024 1234
all 1235
all 1236
all 1237
all 1238
imp 761 206
imp 255 1027
imp 1241 89
imp 1240 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
all 1247
all 1248
= 695 394
imp 1250 89
all 1251
imp 1252 89
* 142 127
+ 1254 17
= 1255 394
imp 1256 89
imp 1253 1257
imp 1258 89
= 7 394
imp 1260 89
all 1261
imp 1262 89
+ 1158 1
= 1264 394
imp 1265 89
imp 1263 1266
imp 1267 89
= 127 5
= 17 1
imp 1270 89
imp 1269 1271
imp 1272 89
imp 1268 1273
imp 1259 1274
all 1275
all 1276
all 1277
all 1278
all 1279
all 1280
imp 1048 1024
imp 1234 1282
imp 523 1283
all 1284
all 1285
all 1286
all 1287
imp 1048 1021
imp 1234 1289
all 1290
all 1291
all 1292
all 1293
+ 142 268
= 1113 1295
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1067 1302
all 1303
all 1304
all 1305
= 127 0
= 5 17
imp 1307 1308
= 184 142
imp 1310 89
all 1311
imp 1312 89
+ 1160 17
= 1314 127
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1313 1319
imp 1320 89
imp 389 1321
imp 1322 89
imp 1309 1323
imp 1324 89
imp 398 1082
all 1326
imp 1327 89
imp 446 1328
imp 1329 89
imp 1330 89
imp 527 1331
imp 1332 89
imp 1211 1333
imp 1325 1334
all 1335
all 1336
all 1337
all 1338
imp 1081 89
all 1340
imp 1341 89
imp 405 1342
all 1343
all 1344
all 1345
all 1342
all 1347
imp 756 1102
imp 272 1349
all 1350
all 1351
all 1352
* 378 1
= 1354 163
imp 1355 89
all 1356
imp 1357 89
imp 756 1358
all 1359
all 1360
all 1361
imp 1034 89
imp 1358 756
imp 1363 1364
all 1365
all 1366
all 1367
= 268 394
imp 1369 89
all 1370
imp 1371 89
= 268 142
imp 1373 89
all 1374
imp 1375 89
= 59 542
imp 1377 89
all 1378
imp 1379 89
imp 398 527
imp 1380 1381
all 1382
imp 1383 89
imp 1376 1384
imp 1385 89
imp 1386 89
imp 1372 1387
imp 1388 89
* 17 394
= 59 1390
imp 1391 89
all 1392
imp 1393 89
* 17 142
= 59 1395
imp 1396 89
all 1397
imp 1398 89
* 17 127
= 59 1400
imp 1401 89
all 1402
imp 1403 89
imp 1399 1404
imp 1394 1405
imp 1389 1406
all 1407
all 1408
all 1409
all 1410
all 1411
imp 119 756
all 1413
all 1414
imp 298 785
imp 446 1416
all 1417
= 55 17
imp 1419 89
all 1420
imp 1421 89
imp 298 784
imp 446 1423
all 1424
imp 1425 89
imp 97 1426
imp 1427 89
imp 1428 89
imp 1422 1429
imp 1430 89
imp 1418 1431
all 1432
all 1433
imp 446 785
imp 298 1435
all 1436
= 59 378
imp 1438 89
all 1439
imp 1440 89
imp 1441 446
imp 446 1441
imp 1443 89
imp 1442 1444
imp 1445 89
imp 1437 1446
all 1447
all 1448
all 1449
imp 1418 1437
all 1451
all 1452
= 789 17
imp 1454 89
all 1455
imp 1456 89
imp 785 89
imp 1458 1054
imp 446 1459
all 1460
imp 1461 89
imp 1457 1462
imp 1463 89
imp 756 89
imp 1418 1465
imp 1465 1418
imp 1467 89
imp 1466 1468
imp 1469 89
imp 1464 1470
all 1471
all 1472
* 183 720
s 1474
= 7 1475
imp 1476 89
all 1477
imp 1478 89
v n9
* 1 1475
+ 1481 5
= 1480 1482
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
imp 1479 1487
imp 1488 89
imp 1489 558
imp 541 1490
all 1491
all 1492
= 184 127
imp 1494 89
all 1495
imp 1496 89
= 394 673
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
imp 671 1502
imp 1503 89
imp 1504 558
imp 1497 1505
imp 1493 1506
all 1507
all 1508
all 1509
all 1510
all 1511
all 1512
all 1513
imp 713 911
all 1515
all 1516
imp 709 89
imp 1517 1518
imp 1519 89
imp 1520 89
imp 804 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
* 127 394
s 1530
+ 1531 1
= 1532 917
imp 1533 89
all 1534
imp 1535 89
+ 922 1530
= 17 1537
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
imp 1536 1542
imp 1543 89
imp 1544 89
imp 914 1545
imp 1546 89
imp 1547 89
imp 804 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 1529 1556
all 1557
all 1558
all 1559
= 789 5
imp 1561 89
all 1562
imp 1563 89
= 1 5
imp 1458 1565
imp 298 1566
all 1567
imp 1568 89
imp 1564 1569
imp 1570 89
= 592 967
imp 1572 89
all 1573
imp 1574 89
+ 972 142
= 17 1576
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
imp 1575 1581
imp 1582 89
imp 1583 89
imp 965 1584
imp 1585 89
imp 1586 89
imp 804 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
* 5 1480
s 1596
+ 1597 1
= 1598 814
imp 1599 89
all 1600
imp 1601 89
+ 819 1596
= 142 1603
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
imp 1602 1608
imp 1609 89
imp 355 1610
imp 541 1611
all 1612
all 1613
* 313 5
s 1615
= 592 1616
imp 1617 89
all 1618
imp 1619 89
* 1 1616
+ 1621 142
= 17 1622
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 1620 1627
imp 1628 89
imp 1629 89
imp 1614 1630
imp 1631 89
imp 1632 89
imp 804 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
imp 393 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
imp 298 1647
imp 1595 1648
all 1649
all 1650
all 1651
imp 1571 1652
all 1653
imp 1529 259
all 1655
all 1656
imp 259 1657
all 1658
imp 1529 89
all 1660
imp 1661 89
all 1662
all 1663
imp 992 119
imp 1595 1665
all 1666
all 1667
all 1668
all 1669
imp 713 1611
all 1671
all 1672
imp 1673 1518
imp 1674 89
imp 1675 89
imp 804 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
+ 720 542
= 184 1685
imp 1686 89
all 1687
imp 1688 89
imp 1689 1611
all 1690
all 1691
* 394 127
s 1693
+ 1694 1
+ 542 142
s 1696
* 1697 5
s 1698
= 1695 1699
imp 1700 89
all 1701
imp 1702 89
* 1 1699
+ 1704 1693
= 17 1705
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
imp 1703 1710
imp 1711 89
imp 1712 89
imp 1692 1713
imp 1714 89
imp 1715 89
imp 804 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1684 1724
all 1725
all 1726
imp 1529 1727
all 1728
all 1729
all 1730
= 184 720
imp 1732 89
all 1733
imp 1734 89
imp 1735 1611
all 1736
all 1737
* 891 5
s 1739
= 592 1740
imp 1741 89
all 1742
imp 1743 89
* 1 1740
+ 1745 142
= 17 1746
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 1744 1751
imp 1752 89
imp 1753 89
imp 1738 1754
imp 1755 89
imp 1756 89
imp 804 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 946 1611
all 1766
all 1767
imp 1768 981
imp 1769 89
imp 1770 89
imp 804 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 1779 756
imp 1765 1780
imp 147 1781
all 1782
all 1783
all 1784
all 1785
all 1786
= 592 127
imp 1788 89
all 1789
imp 1790 89
s 161
+ 1792 1
= 1793 163
imp 1794 89
all 1795
imp 1796 89
imp 123 1797
imp 255 1798
imp 1791 1799
all 1800
all 1801
all 1802
all 1803
= 246 394
imp 1805 89
all 1806
imp 1807 89
imp 1779 123
imp 1765 1809
imp 147 1810
imp 1808 1811
all 1812
all 1813
all 1814
all 1815
all 1816
= 789 394
imp 1818 89
all 1819
imp 1820 89
imp 1779 201
imp 1765 1822
imp 1791 1823
imp 1821 1824
all 1825
all 1826
all 1827
all 1828
all 1829
* 720 542
= 184 1831
imp 1832 89
all 1833
imp 1834 89
imp 1835 1611
all 1836
all 1837
* 542 142
s 1839
* 1840 5
s 1841
= 695 1842
imp 1843 89
all 1844
imp 1845 89
* 1 1842
+ 1847 127
= 17 1848
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
imp 1846 1853
imp 1854 89
imp 1855 89
imp 1838 1856
imp 1857 89
imp 1858 89
imp 804 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
imp 1529 1867
all 1868
all 1869
imp 1529 1870
all 1871
all 1872
all 1873
= 184 51
imp 1875 89
all 1876
imp 1877 89
imp 1878 874
all 1879
all 1880
* 788 5
s 1882
= 695 1883
imp 1884 89
all 1885
imp 1886 89
* 1 1883
+ 1888 127
= 17 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
imp 1887 1894
imp 1895 89
imp 1896 89
imp 1881 1897
imp 1898 89
imp 1899 89
imp 804 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
all 1908
imp 1909 89
imp 858 1910
imp 1911 89
imp 1912 89
imp 1874 1913
imp 1914 89
imp 1915 89
imp 1830 1916
imp 1917 89
imp 1918 89
imp 1787 1919
imp 1920 89
imp 1921 89
imp 1659 1922
imp 1923 89
imp 1924 89
imp 1654 1925
imp 1926 89
imp 1927 89
imp 776 1928
imp 1929 89
imp 1930 89
imp 773 1931
imp 1932 89
imp 1933 89
imp 769 1934
imp 1935 89
imp 1936 89
imp 746 1937
imp 1938 89
s 148
+ 1940 1
= 1941 150
imp 1942 89
all 1943
imp 1944 89
imp 123 1945
imp 1791 1946
all 1947
all 1948
all 1949
all 1950
= 789 127
imp 1952 89
all 1953
imp 1954 89
* 51 549
s 1956
= 246 1957
imp 1958 89
all 1959
imp 1960 89
* 1 1957
+ 1962 0
= 720 1963
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
imp 1961 1968
imp 1969 89
* 51 394
s 1971
= 789 1972
imp 1973 89
all 1974
imp 1975 89
* 1 1972
+ 1977 51
= 542 1978
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
imp 1976 1983
imp 1984 89
* 591 549
s 1986
= 184 1987
imp 1988 89
all 1989
imp 1990 89
* 1 1987
+ 1992 17
= 720 1993
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
imp 1991 1998
imp 1999 89
* 591 394
s 2001
= 7 2002
imp 2003 89
all 2004
imp 2005 89
* 1 2002
+ 2007 5
= 542 2008
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
imp 2006 2013
imp 2014 89
= 695 549
imp 2016 89
all 2017
imp 2018 89
v n10
* 313 2020
s 2021
= 184 2022
imp 2023 89
all 2024
imp 2025 89
v n11
* 1 2022
+ 2028 17
= 2027 2029
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 2026 2034
imp 2035 89
* 313 720
s 2037
= 7 2038
imp 2039 89
all 2040
imp 2041 89
* 1 2038
+ 2043 5
= 1480 2044
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 2042 2049
imp 2050 89
s 18
+ 2052 1
s 313
* 2054 2020
s 2055
= 2053 2056
imp 2057 89
all 2058
imp 2059 89
* 1 2056
+ 2061 18
= 2027 2062
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
imp 2060 2067
imp 2068 89
* 2054 720
s 2070
= 811 2071
imp 2072 89
all 2073
imp 2074 89
* 1 2071
+ 2076 809
= 1480 2077
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
imp 2075 2082
imp 2083 89
imp 2084 89
imp 2069 2085
imp 2086 89
imp 2051 2087
imp 2036 2088
imp 2019 2089
all 2090
all 2091
all 2092
imp 2093 201
imp 2015 2094
imp 2000 2095
imp 1985 2096
imp 1970 2097
imp 1955 2098
all 2099
all 2100
all 2101
all 2102
all 2103
all 2104
all 2105
all 2106
hyp
mp 1939 2108 2108
mp 2107 2109 2108
intro 2110
intro 2111
= 143 142
imp 2113 89
all 2114
imp 2115 89
+ 394 1
= 2117 394
imp 2118 89
all 2119
imp 2120 89
* 593 720
s 2122
= 695 2123
imp 2124 89
all 2125
imp 2126 89
* 1 2123
+ 2128 127
= 1480 2129
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
imp 2127 2134
imp 2135 89
* 593 542
s 2137
= 7 2138
imp 2139 89
all 2140
imp 2141 89
* 1 2138
+ 2143 5
= 549 2144
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
imp 2142 2149
imp 2150 89
= 695 5
imp 2152 89
all 2153
imp 2154 89
imp 2151 2155
imp 2136 2156
imp 2121 2157
+ 542 1
= 2159 542
imp 2160 89
all 2161
imp 2162 89
* 891 1480
s 2164
= 184 2165
imp 2166 89
all 2167
imp 2168 89
* 1 2165
+ 2170 17
= 2020 2171
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
imp 2169 2176
imp 2177 89
* 891 549
s 2179
= 7 2180
imp 2181 89
all 2182
imp 2183 89
* 1 2180
+ 2185 5
= 720 2186
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
imp 2184 2191
imp 2192 89
imp 2193 201
imp 2178 2194
imp 2163 2195
all 2196
= 128 549
imp 2198 89
all 2199
imp 2200 89
imp 2051 201
imp 2036 2202
imp 2201 2203
all 2204
all 2205
= 184 2056
imp 2207 89
all 2208
imp 2209 89
+ 2061 17
= 2027 2211
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
imp 2210 2216
imp 2217 89
= 7 2071
imp 2219 89
all 2220
imp 2221 89
+ 2076 5
= 1480 2223
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 2222 2228
imp 2229 89
imp 2230 201
imp 2218 2231
imp 2019 2232
all 2233
all 2234
imp 2206 2235
all 2236
= 2 542
imp 2238 89
all 2239
imp 2240 89
* 51 1480
s 2242
= 184 2243
imp 2244 89
all 2245
imp 2246 89
* 1 2243
+ 2248 17
= 2020 2249
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
imp 2247 2254
imp 2255 89
= 7 1957
imp 2257 89
all 2258
imp 2259 89
+ 1962 5
= 720 2261
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
imp 2260 2266
imp 2267 89
imp 2268 201
imp 2256 2269
imp 2241 2270
all 2271
all 2272
ind 2206
= 695 51
imp 2275 89
all 2276
imp 2277 89
imp 259 2155
imp 2278 2279
= 592 17
imp 2281 89
all 2282
imp 2283 89
= 592 5
imp 2285 89
all 2286
imp 2287 89
imp 123 2288
imp 2284 2289
all 2290
spec 140 6 2108
spec 2291 51 2292
spec 2280 1 2293
= 6 51
= 183 1
imp 2296 2155
spec 125 6 2108
spec 2297 51 2298
refl 51
law 2300
= 183 208
= 246 2243
imp 2303 89
all 2304
imp 2305 89
+ 2248 0
= 2020 2307
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 2306 2312
imp 2313 89
* 51 2020
s 2315
= 695 2316
imp 2317 89
all 2318
imp 2319 89
* 1 2316
+ 2321 127
= 2027 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2320 2327
imp 2328 89
= 7 2316
imp 2330 89
all 2331
imp 2332 89
+ 2321 5
= 2027 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2333 2339
imp 2340 89
imp 2341 1270
imp 2329 2342
* 51 2027
s 2344
= 184 2345
imp 2346 89
all 2347
imp 2348 89
v n12
* 1 2345
+ 2351 17
= 2350 2352
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 2349 2357
imp 2358 89
= 7 2345
imp 2360 89
all 2361
imp 2362 89
+ 2351 5
= 2350 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 2363 2369
imp 2370 89
imp 2371 119
imp 2359 2372
all 2373
* 313 2350
s 2375
= 184 2376
imp 2377 89
all 2378
imp 2379 89
v n13
* 1 2376
+ 2382 17
= 2381 2383
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
imp 2380 2388
imp 2389 89
= 7 2376
imp 2391 89
all 2392
imp 2393 89
+ 2382 5
= 2381 2395
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
imp 2394 2400
imp 2401 89
imp 2402 119
imp 2390 2403
all 2404
all 2405
v n14
= 2407 492
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
imp 490 2412
imp 2413 89
= 2407 647
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
imp 646 2419
imp 2420 89
imp 2421 119
imp 2414 2422
all 2423
all 2424
all 2425
spec 660 1480 2108
spec 2426 720 2427
spec 2406 0 2428
spec 2374 5 2429
spec 2343 0 2430
mp 2256 2431 2108
mp 2314 2432 2108
refl 6
law 2434
subst 2302 5 0 2433 2435
subst 2296 51 51 2301 2436
mp 2295 2299 2437
mp 1878 2294 2438
= 246 51
imp 2440 89
all 2441
imp 2442 89
imp 259 259
imp 2443 2444
imp 123 259
imp 255 2446
all 2447
spec 140 51 2108
spec 2448 51 2449
spec 2445 1 2450
spec 107 51 2108
mp 2443 2451 2452
= 51 1
imp 2454 259
spec 125 51 2108
spec 2455 1 2456
= 789 1957
imp 2458 89
all 2459
imp 2460 89
+ 1962 51
= 720 2462
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
imp 2461 2467
imp 2468 89
* 51 720
s 2470
= 184 2471
imp 2472 89
all 2473
imp 2474 89
* 1 2471
+ 2476 17
= 1480 2477
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 2475 2482
imp 2483 89
= 7 2471
imp 2485 89
all 2486
imp 2487 89
+ 2476 5
= 1480 2489
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
imp 2488 2494
imp 2495 89
imp 2496 119
imp 2484 2497
= 7 2243
imp 2499 89
all 2500
imp 2501 89
+ 2248 5
= 2020 2503
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
imp 2502 2508
imp 2509 89
imp 2510 119
imp 2256 2511
all 2512
= 7 2022
imp 2514 89
all 2515
imp 2516 89
+ 2028 5
= 2027 2518
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
imp 2517 2523
imp 2524 89
imp 2525 119
imp 2036 2526
all 2527
all 2528
= 2350 492
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
imp 490 2534
imp 2535 89
= 2350 647
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
imp 646 2541
imp 2542 89
imp 2543 119
imp 2536 2544
all 2545
all 2546
all 2547
spec 660 549 2108
spec 2548 542 2549
spec 2529 0 2550
spec 2513 1 2551
spec 2498 51 2552
mp 2268 2553 2108
mp 2469 2554 2108
refl 1
law 2556
subst 1565 1 51 2555 2557
mp 2454 2457 2558
mp 259 2453 2559
mp 259 2439 2560
intro 2561
intro 2562
intro 2563
gen 2564
gen 2565
mp 2273 2274 2566
* 591 2027
s 2568
= 7 2569
imp 2570 89
all 2571
imp 2572 89
* 1 2569
+ 2574 5
= 2350 2575
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
imp 2573 2580
imp 2581 89
imp 2582 89
all 2583
* 183 2350
s 2585
= 7 2586
imp 2587 89
all 2588
imp 2589 89
* 1 2586
+ 2591 5
= 2381 2592
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
imp 2590 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
= 2407 348
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
imp 337 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
all 2612
spec 365 2020 2108
spec 2613 1480 2614
spec 2602 17 2615
= 695 17
imp 2617 89
all 2618
imp 2619 89
* 593 2020
s 2621
= 7 2622
imp 2623 89
all 2624
imp 2625 89
* 1 2622
+ 2627 5
= 2027 2628
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
imp 2626 2633
imp 2634 89
imp 2635 89
all 2636
* 183 2027
s 2638
= 7 2639
imp 2640 89
all 2641
imp 2642 89
* 1 2639
+ 2644 5
= 2350 2645
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
imp 2643 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
= 2381 348
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
imp 337 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
all 2665
spec 365 1480 2108
spec 2666 720 2667
spec 2655 127 2668
+ 593 1
= 2670 5
imp 2671 89
all 2672
imp 2673 89
* 1 549
s 593
* 2676 2020
s 2677
= 949 2678
imp 2679 89
all 2680
imp 2681 89
* 1 2678
+ 2683 947
= 2027 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 2682 2689
imp 2690 89
= 695 2678
imp 2692 89
all 2693
imp 2694 89
+ 2683 127
= 2027 2696
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
imp 2695 2701
imp 2702 89
s 891
* 2704 2027
s 2705
= 592 2706
imp 2707 89
all 2708
imp 2709 89
* 1 2706
+ 2711 142
= 2350 2712
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
imp 2710 2717
imp 2718 89
= 7 2706
imp 2720 89
all 2721
imp 2722 89
+ 2711 5
= 2350 2724
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
imp 2723 2729
imp 2730 89
= 127 1
imp 2731 2732
imp 2719 2733
s 549
s 2735
* 2736 2350
s 2737
= 184 2738
imp 2739 89
all 2740
imp 2741 89
* 1 2738
+ 2743 17
= 2381 2744
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
imp 2742 2749
imp 2750 89
= 7 2738
imp 2752 89
all 2753
imp 2754 89
+ 2743 5
= 2381 2756
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
imp 2755 2761
imp 2762 89
imp 2763 119
imp 2751 2764
all 2765
* 313 2381
s 2767
= 184 2768
imp 2769 89
all 2770
imp 2771 89
* 1 2768
+ 2773 17
= 2407 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
imp 2772 2779
imp 2780 89
= 7 2768
imp 2782 89
all 2783
imp 2784 89
+ 2773 5
= 2407 2786
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
imp 2785 2791
imp 2792 89
imp 2793 119
imp 2781 2794
all 2795
all 2796
v n15
= 2798 492
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 490 2803
imp 2804 89
= 2798 647
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 646 2810
imp 2811 89
imp 2812 119
imp 2805 2813
all 2814
all 2815
all 2816
spec 660 2020 2108
spec 2817 1480 2818
spec 2797 591 2819
spec 2766 17 2820
spec 2734 2675 2821
mp 2703 2822 2108
* 2676 2350
s 2824
= 2053 2825
imp 2826 89
all 2827
imp 2828 89
* 1 2825
+ 2830 18
= 2381 2831
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
imp 2829 2836
imp 2837 89
imp 2691 89
imp 2838 2839
* 593 2350
s 2841
= 184 2842
imp 2843 89
all 2844
imp 2845 89
* 1 2842
+ 2847 17
= 2381 2848
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
imp 2846 2853
imp 2854 89
= 2670 1480
imp 2856 89
all 2857
imp 2858 89
+ 891 1
= 2860 2020
imp 2861 89
all 2862
imp 2863 89
* 891 2381
s 2865
= 695 2866
imp 2867 89
all 2868
imp 2869 89
* 1 2866
+ 2871 127
= 2407 2872
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
imp 2870 2877
imp 2878 89
* 891 2027
s 2880
= 7 2881
imp 2882 89
all 2883
imp 2884 89
* 1 2881
+ 2886 5
= 2350 2887
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
imp 2885 2892
imp 2893 89
s 150
+ 2895 1
* 2704 2381
s 2897
= 2896 2898
imp 2899 89
all 2900
imp 2901 89
* 1 2898
+ 2903 150
= 2407 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
imp 2902 2909
imp 2910 89
= 1598 2706
imp 2912 89
all 2913
imp 2914 89
+ 2711 1596
= 2350 2916
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
imp 2915 2921
imp 2922 89
imp 2923 89
imp 2911 2924
imp 2925 89
imp 2894 2926
imp 2879 2927
imp 2864 2928
+ 2735 1
= 2930 2027
imp 2931 89
all 2932
imp 2933 89
* 2735 2407
s 2935
= 184 2936
imp 2937 89
all 2938
imp 2939 89
* 1 2936
+ 2941 17
= 2798 2942
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
imp 2940 2947
imp 2948 89
* 2735 2350
s 2950
= 7 2951
imp 2952 89
all 2953
imp 2954 89
* 1 2951
+ 2956 5
= 2381 2957
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
imp 2955 2962
imp 2963 89
* 2736 2407
s 2965
= 2053 2966
imp 2967 89
all 2968
imp 2969 89
* 1 2966
+ 2971 18
= 2798 2972
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
imp 2970 2977
imp 2978 89
* 5 2020
s 2980
+ 2981 1
= 2982 2738
imp 2983 89
all 2984
imp 2985 89
+ 2743 2980
= 2381 2987
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
imp 2986 2992
imp 2993 89
imp 2994 89
imp 2979 2995
imp 2996 89
imp 2964 2997
imp 2949 2998
imp 2934 2999
all 3000
= 695 2350
imp 3002 89
all 3003
imp 3004 89
* 313 2798
s 3006
= 184 3007
imp 3008 89
all 3009
imp 3010 89
v n16
* 1 3007
+ 3013 17
= 3012 3014
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
imp 3011 3019
imp 3020 89
* 2054 2798
s 3022
= 2053 3023
imp 3024 89
all 3025
imp 3026 89
* 1 3023
+ 3028 18
= 3012 3029
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 3027 3034
imp 3035 89
* 5 2027
s 3037
+ 3038 1
* 2054 2381
s 3040
= 3039 3041
imp 3042 89
all 3043
imp 3044 89
* 1 3041
+ 3046 3037
= 2407 3047
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
imp 3045 3052
imp 3053 89
imp 3054 89
imp 3036 3055
imp 3056 89
imp 2793 3057
imp 3021 3058
imp 3005 3059
all 3060
all 3061
spec 3062 142 2108
spec 3001 5 3063
spec 2929 1 3064
mp 2859 3065 2108
mp 2855 3066 2108
mp 2635 3067 2108
mp 2691 2108 2108
intro 3069
intro 3070
mp 2840 3068 3071
intro 3072
dne 3073
mp 2691 2823 3074
refl 17
law 3076
subst 1035 17 2675 3075 3077
* 17 1480
= 7 3079
imp 3080 89
all 3081
imp 3082 89
= 1 142
= 592 2825
imp 3085 89
all 3086
imp 3087 89
+ 2830 142
= 2381 3089
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
imp 3088 3094
imp 3095 89
= 2670 2898
imp 3097 89
all 3098
imp 3099 89
+ 2903 394
= 2407 3101
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
imp 3100 3106
imp 3107 89
= 7 2898
imp 3109 89
all 3110
imp 3111 89
+ 2903 5
= 2407 3113
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
imp 3112 3118
imp 3119 89
= 142 1
imp 3120 3121
imp 3108 3122
= 184 2966
imp 3124 89
all 3125
imp 3126 89
+ 2971 17
= 2798 3128
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
imp 3127 3133
imp 3134 89
= 7 2966
imp 3136 89
all 3137
imp 3138 89
+ 2971 5
= 2798 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
imp 3139 3145
imp 3146 89
imp 3147 119
imp 3135 3148
all 3149
= 7 3007
imp 3151 89
all 3152
imp 3153 89
+ 3013 5
= 3012 3155
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
imp 3154 3160
imp 3161 89
imp 3162 119
imp 3021 3163
all 3164
all 3165
v n17
= 3167 492
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
imp 490 3172
imp 3173 89
= 3167 647
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
imp 646 3179
imp 3180 89
imp 3181 119
imp 3174 3182
all 3183
all 3184
all 3185
spec 660 2350 2108
spec 3186 2027 3187
spec 3166 591 3188
spec 3150 127 3189
spec 3123 8 3190
mp 3096 3191 2108
mp 2838 2108 2108
intro 3193
intro 3194
mp 2840 3068 3195
intro 3196
dne 3197
mp 2838 3192 3198
refl 127
law 3200
subst 3084 127 8 3199 3201
+ 5 5
+ 3203 1
= 3204 947
imp 3205 89
all 3206
imp 3207 89
= 2053 3203
imp 3209 89
all 3210
imp 3211 89
+ 127 17
s 3213
+ 3214 1
+ 17 17
= 3215 3216
imp 3217 89
all 3218
imp 3219 89
+ 3216 1
= 3221 5
imp 3222 89
all 3223
imp 3224 89
= 3215 5
imp 3226 89
all 3227
imp 3228 89
imp 3225 3229
imp 3220 3230
+ 142 127
s 3232
+ 3233 1
= 3234 17
imp 3235 89
all 3236
imp 3237 89
= 3234 5
imp 3239 89
all 3240
imp 3241 89
imp 123 3242
imp 3238 3243
all 3244
+ 1 1
spec 140 9 2108
spec 3245 3246 3247
spec 3231 2675 3248
= 3215 18
imp 3250 89
all 3251
imp 3252 89
imp 123 3253
imp 2620 3254
= 2670 127
imp 3256 89
all 3257
imp 3258 89
+ 394 17
s 3260
+ 3261 1
= 3262 150
imp 3263 89
all 3264
imp 3265 89
imp 123 3266
imp 3259 3267
all 3268
all 3269
spec 1950 5 2108
spec 3270 1 3271
spec 1948 1 3272
spec 3255 1 3273
= 2117 1480
imp 3275 89
all 3276
imp 3277 89
= 2159 2020
imp 3279 89
all 3280
imp 3281 89
imp 2894 2155
imp 2879 3283
imp 3282 3284
+ 549 1
= 3286 2027
imp 3287 89
all 3288
imp 3289 89
imp 2964 201
imp 2949 3291
imp 3290 3292
all 3293
spec 3294 5 2108
spec 3285 1 3295
= 2117 593
imp 3297 89
all 3298
imp 3299 89
= 2159 891
imp 3301 89
all 3302
imp 3303 89
= 2860 5
imp 3305 89
all 3306
imp 3307 89
= 2159 5
imp 3309 89
all 3310
imp 3311 89
imp 3308 3312
imp 3304 3313
= 3286 17
imp 3315 89
all 3316
imp 3317 89
= 3286 5
imp 3319 89
all 3320
imp 3321 89
imp 123 3322
imp 3318 3323
all 3324
spec 140 142 2108
spec 3325 591 3326
spec 3314 720 3327
spec 117 142 2108
mp 3300 3328 3329
mp 2859 3330 2108
mp 3278 3296 3331
mp 2855 3332 2108
mp 2635 3333 2108
mp 201 3274 3334
spec 107 1 2108
mp 107 3335 3336
mp 3212 3249 3337
* 5 788
+ 3339 1
= 3340 947
imp 3341 89
all 3342
imp 3343 89
= 3204 3339
imp 3345 89
all 3346
imp 3347 89
* 17 788
= 3221 3349
imp 3350 89
all 3351
imp 3352 89
+ 3349 1
= 3354 5
imp 3355 89
all 3356
imp 3357 89
imp 3358 3225
imp 3353 3359
+ 127 127
+ 3361 1
= 3362 17
imp 3363 89
all 3364
imp 3365 89
= 3362 5
imp 3367 89
all 3368
imp 3369 89
imp 123 3370
imp 3366 3371
all 3372
* 1 788
spec 140 3246 2108
spec 3373 3374 3375
spec 3360 2675 3376
= 3246 3374
= 3203 1
imp 3379 3225
spec 125 3246 2108
spec 3380 3374 3381
= 1 3339
= 3339 1
+ 51 51
* 1 3385
* 5 3385
= 3387 1
+ 52 52
* 5 51
+ 3390 3390
= 3391 1
+ 1 52
+ 5 3390
= 3394 8
spec 53 1 2108
refl 3393
law 3397
subst 3395 52 1 3396 3398
+ 1 3390
= 3391 3400
refl 3389
law 3402
subst 3401 52 1 3396 3403
subst 3392 3393 3246 3399 3404
* 5 246
+ 3390 59
= 3406 3407
spec 74 1 2108
spec 73 51 3409
spec 3408 51 3410
subst 3388 3389 3246 3405 3411
= 3339 59
= 1 3385
= 3385 1
+ 51 0
s 3416
= 3417 208
add0 51
law 3419
refl 3417
law 3421
subst 3418 3416 51 3420 3422
addS 51 0
law 3424
subst 3415 3417 788 3423 3425
refl 3385
law 3427
subst 3414 3385 788 3426 3428
refl 3374
law 3430
subst 3413 788 3385 3429 3431
subst 3384 3386 3246 3412 3432
subst 3383 3374 3246 3433 3431
mp 3378 3382 3434
mp 3348 3377 3435
+ 947 1
= 3437 947
imp 3438 89
all 3439
imp 3440 89
= 3354 3079
imp 3442 89
all 3443
imp 3444 89
+ 3079 1
= 3446 5
imp 3447 89
all 3448
imp 3449 89
imp 3450 3358
imp 3445 3451
* 127 788
+ 3453 1
= 3454 17
imp 3455 89
all 3456
imp 3457 89
= 3454 5
imp 3459 89
all 3460
imp 3461 89
imp 123 3462
imp 3458 3463
all 3464
spec 140 3374 2108
spec 3465 2675 3466
spec 3452 2675 3467
= 789 720
imp 3469 89
all 3470
imp 3471 89
= 25 17
imp 3473 89
all 3474
imp 3475 89
= 3354 69
imp 3477 89
all 3478
imp 3479 89
imp 1564 3480
imp 3476 3481
= 128 127
imp 3483 89
all 3484
imp 3485 89
= 1223 163
imp 3487 89
all 3488
imp 3489 89
imp 123 3490
imp 3486 3491
all 3492
spec 172 1 2108
spec 171 1 3494
spec 3493 788 3495
spec 3482 549 3496
mp 107 3497 3336
mp 3472 3498 2108
mp 3344 3468 3499
= 2675 2675
= 947 1
imp 3502 3450
spec 125 2675 2108
spec 3503 2675 3504
refl 2675
law 3506
mp 3501 3505 3507
mp 3441 3500 3508
mp 3344 3436 3509
mp 3208 3338 3510
subst 3083 8 127 3202 3511
subst 2674 2675 17 3078 3512
mp 1791 2108 3513
intro 3514
gen 3515
mp 2637 2669 3516
intro 3517
dne 3518
mp 2620 2108 3519
intro 3520
gen 3521
mp 2584 2616 3522
intro 3523
dne 3524
intro 3525
intro 3526
intro 3527
gen 3528
gen 3529
intro 3530
gen 3531
mp 2237 2567 3532
spec 2206 127 3533
spec 2197 5 3534
spec 2158 1 3535
spec 107 127 2108
mp 2116 3536 3537
mp 2000 3538 2108
mp 2015 3539 2108
intro 3540
intro 3541
intro 3542
intro 3543
intro 3544
intro 3545
gen 3546
gen 3547
gen 3548
gen 3549
gen 3550
gen 3551
gen 3552
gen 3553
mp 2107 2112 3554
intro 3555
+ 591 17
+ 3557 1
= 3558 150
imp 3559 89
all 3560
imp 3561 89
= 1941 3557
imp 3563 89
all 3564
imp 3565 89
+ 394 127
s 3567
+ 3568 1
+ 593 127
= 3569 3570
imp 3571 89
all 3572
imp 3573 89
+ 3570 1
= 3575 5
imp 3576 89
all 3577
imp 3578 89
= 3569 5
imp 3580 89
all 3581
imp 3582 89
imp 3579 3583
imp 3574 3584
+ 1697 1
= 3586 17
imp 3587 89
all 3588
imp 3589 89
= 3586 5
imp 3591 89
all 3592
imp 3593 89
imp 123 3594
imp 3590 3595
all 3596
+ 313 5
spec 140 2895 2108
spec 3597 3598 3599
spec 3585 25 3600
= 2895 3598
= 1940 1
imp 3603 3583
spec 125 2895 2108
spec 3604 3598 3605
= 1 3557
s 143
= 592 3608
spec 11 127 2108
spec 3609 5 3610
refl 3598
law 3612
subst 3607 3598 2895 3611 3613
mp 3602 3606 3614
mp 3566 3601 3615
= 2670 142
imp 3617 89
all 3618
imp 3619 89
+ 142 5
= 3575 3621
imp 3622 89
all 3623
imp 3624 89
imp 136 3625
imp 3620 3626
= 2860 394
imp 3628 89
all 3629
imp 3630 89
+ 891 17
+ 3632 1
= 3633 505
imp 3634 89
all 3635
imp 3636 89
imp 123 3637
imp 3631 3638
all 3639
= 2930 127
imp 3641 89
all 3642
imp 3643 89
+ 2735 17
+ 3645 1
= 3646 150
imp 3647 89
all 3648
imp 3649 89
imp 123 3650
imp 3644 3651
all 3652
all 3653
spec 159 313 2108
spec 3654 17 3655
spec 3640 5 3656
spec 3627 1 3657
mp 1791 3658 2108
mp 123 3659 2108
mp 3562 3616 3660
intro 3661
intro 3662
gen 3663
gen 3664
gen 3665
gen 3666
mp 1951 3556 3667
intro 3668
mp 746 2108 2108
mp 769 2108 2108
mp 773 2108 2108
mp 776 2108 2108
mp 1654 2108 2108
mp 1659 2108 2108
mp 1787 2108 2108
mp 1830 2108 2108
mp 1874 2108 2108
mp 858 2108 2108
mp 1909 3679 2108
intro 3680
mp 1912 3678 3681
intro 3682
mp 1915 3677 3683
intro 3684
mp 1918 3676 3685
intro 3686
mp 1921 3675 3687
intro 3688
mp 1924 3674 3689
intro 3690
mp 1927 3673 3691
intro 3692
mp 1930 3672 3693
intro 3694
mp 1933 3671 3695
intro 3696
mp 1936 3670 3697
intro 3698
mp 1939 3669 3699
intro 3700
imp 1878 828
all 3702
all 3703
imp 3704 1897
imp 3705 89
imp 3706 89
imp 804 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
spec 56 1 2108
* 127 142
s 3717
+ 3718 1
= 3719 1883
imp 3720 89
all 3721
imp 3722 89
+ 1888 3717
= 17 3724
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
imp 3723 3729
imp 3730 89
imp 3731 89
imp 3704 3732
imp 3733 89
imp 3734 89
imp 804 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 855 3743
spec 1559 1 2108
spec 1558 0 3745
spec 3744 51 3746
spec 889 1 2108
mp 889 3747 3748
subst 3715 55 1 3716 3749
gen 3750
mp 1909 3701 3751
intro 3752
* 720 891
= 184 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 1611
all 3759
all 3760
* 542 591
s 3762
* 3763 5
s 3764
= 695 3765
imp 3766 89
all 3767
imp 3768 89
* 1 3765
+ 3770 127
= 17 3771
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
imp 3769 3776
imp 3777 89
imp 3778 89
imp 3761 3779
imp 3780 89
imp 3781 89
imp 804 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 942 3790
all 3791
imp 1869 3792
all 3793
* 549 0
= 184 3795
imp 3796 89
all 3797
imp 3798 89
imp 3799 962
all 3800
all 3801
* 394 0
s 3803
* 3804 5
s 3805
= 695 3806
imp 3807 89
all 3808
imp 3809 89
* 1 3806
+ 3811 127
= 17 3812
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
imp 3810 3817
imp 3818 89
imp 3819 89
imp 3802 3820
imp 3821 89
imp 3822 89
imp 804 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 855 3831
all 3832
ind 1869
* 720 0
= 184 3835
imp 3836 89
all 3837
imp 3838 89
imp 3839 1611
all 3840
all 3841
* 542 0
s 3843
* 3844 5
s 3845
= 695 3846
imp 3847 89
all 3848
imp 3849 89
* 1 3846
+ 3851 127
= 17 3852
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
imp 3850 3857
imp 3858 89
imp 3859 89
imp 3842 3860
imp 3861 89
imp 3862 89
imp 804 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 808 911
all 3872
all 3873
imp 3874 844
imp 3875 89
imp 3876 89
imp 804 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3885 785
spec 857 5 2108
spec 3886 1 3887
mp 855 3888 2108
subst 1565 1 51 3889 2557
= 789 1616
imp 3891 89
all 3892
imp 3893 89
+ 1621 51
= 17 3895
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
imp 3894 3900
imp 3901 89
imp 3902 89
imp 1614 3903
imp 3904 89
imp 3905 89
imp 804 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
* 17 0
* 127 0
= 1 3916
mul0 17
law 3918
refl 3915
law 3920
subst 3917 3915 0 3919 3921
spec 889 127 2108
subst 3914 0 3915 3922 3923
subst 3871 51 1 3890 3924
intro 3925
gen 3926
mp 3833 3834 3927
= 184 2735
imp 3929 89
all 3930
imp 3931 89
imp 3932 962
all 3933
all 3934
* 2676 5
s 3936
= 695 3937
imp 3938 89
all 3939
imp 3940 89
* 1 3937
+ 3942 127
= 17 3943
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
imp 3941 3948
imp 3949 89
imp 3950 89
imp 3935 3951
imp 3952 89
imp 3953 89
imp 804 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
= 695 1740
imp 3963 89
all 3964
imp 3965 89
+ 1745 127
= 17 3967
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
imp 3966 3972
imp 3973 89
imp 3974 89
imp 1738 3975
imp 3976 89
imp 3977 89
imp 804 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
* 1 142
= 5 3987
imp 3988 89
imp 3986 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3962 3994
imp 895 1611
all 3996
all 3997
imp 3998 931
imp 3999 89
imp 4000 89
imp 804 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
= 2982 814
imp 4010 89
all 4011
imp 4012 89
+ 819 2980
= 142 4014
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
imp 4013 4019
imp 4020 89
imp 355 4021
imp 946 4022
all 4023
all 4024
imp 4025 981
imp 4026 89
imp 4027 89
imp 804 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
* 1 394
= 5 4037
imp 4038 89
imp 4036 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4009 4044
all 4045
spec 1003 17 2108
spec 4046 5 4047
spec 3995 1 4048
mp 942 4049 2108
* 1480 2735
= 184 4051
imp 4052 89
all 4053
imp 4054 89
imp 4055 4022
all 4056
all 4057
* 549 593
s 4059
* 4060 5
s 4061
= 592 4062
imp 4063 89
all 4064
imp 4065 89
* 1 4062
+ 4067 142
= 17 4068
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
imp 4066 4073
imp 4074 89
imp 4075 89
imp 4058 4076
imp 4077 89
imp 4078 89
imp 804 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
s 720
* 2020 4088
= 184 4089
imp 4090 89
all 4091
imp 4092 89
= 3039 814
imp 4094 89
all 4095
imp 4096 89
+ 819 3037
= 142 4098
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
imp 4097 4103
imp 4104 89
imp 355 4105
imp 4093 4106
all 4107
all 4108
s 3754
* 4110 5
s 4111
= 695 4112
imp 4113 89
all 4114
imp 4115 89
* 1 4112
+ 4117 127
= 17 4118
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
imp 4116 4123
imp 4124 89
imp 4125 89
imp 4109 4126
imp 4127 89
imp 4128 89
imp 804 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
refl 5
law 4138
subst 1054 5 993 2108 4139
imp 541 4106
all 4141
all 4142
* 142 549
s 4144
+ 4145 1
= 4146 1616
imp 4147 89
all 4148
imp 4149 89
+ 1621 4144
= 17 4151
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
imp 4150 4156
imp 4157 89
imp 4158 89
imp 4143 4159
imp 4160 89
imp 4161 89
imp 804 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
+ 161 142
* 142 183
+ 1693 394
= 4173 1
+ 1395 142
* 394 313
= 1 4176
= 4176 1
+ 51 17
* 142 4179
+ 51 127
* 394 4181
= 4182 1
+ 142 1395
+ 1 394
= 2117 4185
spec 15 142 2108
spec 4186 1395 4187
* 142 51
+ 4189 161
* 394 51
+ 4191 1693
= 4192 1
+ 142 161
+ 394 1693
= 4195 2117
= 1127 4037
spec 66 142 2108
spec 4197 17 4198
refl 4194
law 4200
subst 4196 161 1395 4199 4201
+ 1 1693
= 4192 4203
spec 53 142 2108
refl 4190
law 4206
subst 4204 4189 142 4205 4207
subst 4193 4194 4184 4202 4208
* 394 246
+ 4191 1127
= 4210 4211
* 542 8
* 542 5
* 542 1
+ 4214 4215
= 4213 4216
all 4217
spec 74 142 2108
spec 4218 51 4219
spec 4212 17 4220
subst 4183 4190 4184 4209 4221
subst 4183 4184 4175 4188 4222
= 4176 1127
= 313 1
+ 17 51
+ 1 127
= 128 4227
spec 15 17 2108
spec 4228 51 4229
+ 127 51
= 1 4231
= 4231 1
+ 17 0
s 4234
+ 127 0
s 4236
= 4237 208
add0 17
law 4239
refl 4235
law 4241
subst 4238 4234 17 4240 4242
addS 17 0
law 4244
subst 4233 4235 183 4243 4245
refl 4226
law 4247
subst 4232 4226 183 4246 4248
subst 4225 4226 4179 4230 4249
refl 4172
law 4251
subst 4224 183 4179 4250 4252
subst 4178 4180 4175 4223 4253
subst 4177 4172 4175 4254 4252
= 4173 4185
refl 4171
law 4257
subst 4256 161 1395 4199 4258
subst 4174 4175 4172 4255 4259
= 184 1480
imp 4261 89
all 4262
imp 4263 89
imp 4264 4022
all 4265
all 4266
* 2735 5
s 4268
= 2860 4269
imp 4270 89
all 4271
imp 4272 89
* 1 4269
+ 4274 542
= 17 4275
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
imp 4273 4280
imp 4281 89
imp 4282 89
imp 4267 4283
imp 4284 89
imp 4285 89
imp 804 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
= 184 2020
imp 4295 89
all 4296
imp 4297 89
imp 4298 4106
all 4299
all 4300
* 4088 5
s 4302
= 695 4303
imp 4304 89
all 4305
imp 4306 89
* 1 4303
+ 4308 127
= 17 4309
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
imp 4307 4314
imp 4315 89
imp 4316 89
imp 4301 4317
imp 4318 89
imp 4319 89
imp 804 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
* 2020 720
+ 4329 2020
= 184 4330
imp 4331 89
all 4332
imp 4333 89
imp 4334 4106
all 4335
all 4336
s 1254
+ 4338 1
+ 1831 720
s 4340
* 4341 5
s 4342
= 4339 4343
imp 4344 89
all 4345
imp 4346 89
* 1 4343
+ 4348 1254
= 17 4349
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
imp 4347 4354
imp 4355 89
imp 4356 89
imp 4337 4357
imp 4358 89
imp 4359 89
imp 804 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 4328 4368
* 5 2350
s 4370
+ 4371 1
= 4372 814
imp 4373 89
all 4374
imp 4375 89
+ 819 4370
= 142 4377
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
imp 4376 4382
imp 4383 89
imp 355 4384
imp 713 4385
all 4386
all 4387
imp 4388 1518
imp 4389 89
imp 4390 89
imp 804 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
* 2027 1480
+ 4400 542
= 184 4401
imp 4402 89
all 4403
imp 4404 89
imp 4405 4385
all 4406
all 4407
* 1480 549
+ 4409 142
s 4410
* 4411 5
s 4412
= 1695 4413
imp 4414 89
all 4415
imp 4416 89
* 1 4413
+ 4418 1693
= 17 4419
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
imp 4417 4424
imp 4425 89
imp 4426 89
imp 4408 4427
imp 4428 89
imp 4429 89
imp 804 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4399 4438
all 4439
= 184 4409
imp 4441 89
all 4442
imp 4443 89
imp 4444 4022
all 4445
all 4446
* 549 394
s 4448
* 4449 5
s 4450
= 695 4451
imp 4452 89
all 4453
imp 4454 89
* 1 4451
+ 4456 127
= 17 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 4455 4462
imp 4463 89
imp 4464 89
imp 4447 4465
imp 4466 89
imp 4467 89
imp 804 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
= 184 4329
imp 4477 89
all 4478
imp 4479 89
imp 4480 4106
all 4481
all 4482
s 1831
* 4484 5
s 4485
= 695 4486
imp 4487 89
all 4488
imp 4489 89
* 1 4486
+ 4491 127
= 17 4492
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
imp 4490 4497
imp 4498 89
imp 4499 89
imp 4483 4500
imp 4501 89
imp 4502 89
imp 804 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
* 5 2381
s 4512
+ 4513 1
= 4514 814
imp 4515 89
all 4516
imp 4517 89
+ 819 4512
= 142 4519
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
imp 4518 4524
imp 4525 89
imp 355 4526
imp 713 4527
all 4528
all 4529
imp 4530 1518
imp 4531 89
imp 4532 89
imp 804 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
* 2350 2020
+ 4542 542
= 184 4543
imp 4544 89
all 4545
imp 4546 89
imp 4547 4527
all 4548
all 4549
+ 4329 142
s 4551
* 4552 5
s 4553
= 1695 4554
imp 4555 89
all 4556
imp 4557 89
* 1 4554
+ 4559 1693
= 17 4560
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
imp 4558 4565
imp 4566 89
imp 4567 89
imp 4550 4568
imp 4569 89
imp 4570 89
imp 804 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 4541 4579
all 4580
all 4581
imp 4511 4582
* 5 2407
s 4584
+ 4585 1
= 4586 814
imp 4587 89
all 4588
imp 4589 89
+ 819 4584
= 142 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
imp 4590 4596
imp 4597 89
imp 355 4598
imp 713 4599
all 4600
all 4601
imp 4602 1518
imp 4603 89
imp 4604 89
imp 804 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 1689 4599
all 4614
all 4615
imp 4616 1713
imp 4617 89
imp 4618 89
imp 804 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4613 4627
all 4628
all 4629
imp 4399 4630
all 4631
spec 1730 394 2108
spec 4632 161 4633
spec 4583 1 4634
imp 3986 4511
spec 4636 1 2108
mp 992 4637 2108
mp 4476 4635 4638
spec 4440 142 4639
spec 4369 127 4640
mp 4294 4641 2108
subst 4170 4171 4172 4260 4642
subst 4137 993 5 4140 4643
intro 4644
mp 994 2108 2108
intro 4646
intro 4647
mp 996 2108 4648
intro 4649
dne 4650
mp 994 4645 4651
intro 4652
mp 992 2108 2108
intro 4654
intro 4655
mp 996 2108 4656
intro 4657
dne 4658
mp 992 4653 4659
intro 4660
mp 997 4661 2108
mp 4087 2108 4662
intro 4663
gen 4664
mp 999 4050 4665
intro 4666
dne 4667
intro 4668
gen 4669
intro 4670
gen 4671
mp 3794 3928 4672
intro 4673
gen 4674
gen 4675
gen 4676
mp 1874 3753 4677
intro 4678
+ 1390 1
= 4680 5
imp 4681 89
all 4682
imp 4683 89
= 184 1390
imp 4685 89
all 4686
imp 4687 89
* 127 542
= 695 4689
imp 4690 89
all 4691
imp 4692 89
+ 4689 1
= 4694 5
imp 4695 89
all 4696
imp 4697 89
imp 4698 2155
imp 4693 4699
* 5 142
spec 2291 4701 2292
spec 4700 1 4702
* 51 17
s 4704
+ 4705 1
= 4706 1390
imp 4707 89
all 4708
imp 4709 89
= 184 4705
imp 4711 89
all 4712
imp 4713 89
* 51 127
s 4715
= 695 4716
imp 4717 89
all 4718
imp 4719 89
+ 4716 1
= 4721 5
imp 4722 89
all 4723
imp 4724 89
imp 4725 2155
imp 4720 4726
spec 2291 791 2292
spec 4727 4701 4728
= 6 791
spec 2297 791 2298
+ 51 5
= 1 4705
= 4705 1
+ 5 51
= 25 42
spec 15 5 2108
spec 4736 51 4737
= 1 4226
= 4226 1
+ 5 0
s 4741
= 4235 208
add0 5
law 4744
refl 4742
law 4746
subst 4743 4741 5 4745 4747
addS 5 0
law 4749
subst 4740 4742 6 4748 4750
refl 4735
law 4752
subst 4739 4735 6 4751 4753
= 4705 208
spec 56 5 2108
refl 791
law 4757
subst 4755 790 5 4756 4758
subst 4734 6 4735 4754 4759
subst 4734 4735 4732 4738 4760
subst 4733 791 4732 4761 4758
subst 2296 4735 4732 4738 4754
subst 2296 4732 791 4762 4763
mp 4730 4731 4764
mp 4714 4729 4765
* 394 17
+ 4767 1
= 4768 1390
imp 4769 89
all 4770
imp 4771 89
= 4706 4767
imp 4773 89
all 4774
imp 4775 89
* 542 127
= 4721 4777
imp 4778 89
all 4779
imp 4780 89
+ 4777 1
= 4782 5
imp 4783 89
all 4784
imp 4785 89
imp 4786 4725
imp 4781 4787
* 51 142
s 4789
+ 4790 1
= 4791 17
imp 4792 89
all 4793
imp 4794 89
= 4791 5
imp 4796 89
all 4797
imp 4798 89
imp 123 4799
imp 4795 4800
all 4801
spec 140 791 2108
spec 4802 1158 4803
spec 4788 4701 4804
= 789 542
imp 4806 89
all 4807
imp 4808 89
= 4721 4214
imp 4810 89
all 4811
imp 4812 89
imp 136 4813
imp 523 4814
imp 4809 4815
= 789 549
imp 4817 89
all 4818
imp 4819 89
* 549 5
= 4706 4821
imp 4822 89
all 4823
imp 4824 89
imp 123 4825
imp 255 4826
imp 4820 4827
all 4828
= 4706 163
imp 4830 89
all 4831
imp 4832 89
imp 123 4833
imp 255 4834
imp 1955 4835
all 4836
all 4837
spec 1803 51 2108
spec 4838 142 4839
spec 4829 5 4840
spec 4816 5 4841
mp 1821 4842 2108
= 695 4269
imp 4844 89
all 4845
imp 4846 89
+ 4274 127
= 17 4848
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
imp 4847 4853
imp 4854 89
imp 4855 89
imp 4267 4856
imp 4857 89
imp 4858 89
imp 804 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 4867 259
imp 713 4106
all 4869
all 4870
imp 4871 1518
imp 4872 89
imp 4873 89
imp 804 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 259
all 4883
spec 1658 142 2108
= 246 788
imp 4886 89
all 4887
imp 4888 89
imp 1564 259
imp 4889 4890
spec 2448 788 2449
spec 4891 142 4892
spec 117 51 2108
mp 4889 4893 4894
mp 1821 4895 2108
mp 1808 4885 4896
spec 4884 127 4897
spec 4868 5 4898
mp 1765 4899 2108
mp 255 4843 4900
spec 107 5 2108
mp 3476 4901 4902
mp 4776 4805 4903
= 1158 4701
= 4767 1
imp 4906 4786
spec 125 1158 2108
spec 4907 4701 4908
spec 4197 5 4198
mp 4905 4909 4910
mp 4772 4904 4911
mp 4710 4766 4912
mp 4688 4703 4913
= 184 4088
imp 4915 89
all 4916
imp 4917 89
imp 4918 1611
all 4919
all 4920
* 2704 5
s 4922
= 4146 4923
imp 4924 89
all 4925
imp 4926 89
* 1 4923
+ 4928 4144
= 17 4929
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
imp 4927 4934
imp 4935 89
imp 4936 89
imp 4921 4937
imp 4938 89
imp 4939 89
imp 804 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
= 246 542
imp 4949 89
all 4950
imp 4951 89
s 1480
= 184 4953
imp 4954 89
all 4955
imp 4956 89
imp 4957 4022
all 4958
all 4959
* 394 720
s 4961
+ 4962 1
* 2736 5
s 4964
= 4963 4965
imp 4966 89
all 4967
imp 4968 89
* 1 4965
+ 4970 4961
= 17 4971
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
imp 4969 4976
imp 4977 89
imp 4978 89
imp 4960 4979
imp 4980 89
imp 4981 89
imp 804 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 1735 4022
all 4991
all 4992
imp 4993 3975
imp 4994 89
imp 4995 89
imp 804 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 5004 4698
imp 4990 5005
imp 3620 5006
imp 4952 5007
= 246 549
imp 5009 89
all 5010
imp 5011 89
s 2020
= 184 5013
imp 5014 89
all 5015
imp 5016 89
imp 5017 4106
all 5018
all 5019
s 4088
* 5021 5
s 5022
= 592 5023
imp 5024 89
all 5025
imp 5026 89
* 1 5023
+ 5028 142
= 17 5029
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
imp 5027 5034
imp 5035 89
imp 5036 89
imp 5020 5037
imp 5038 89
imp 5039 89
imp 804 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 4264 4106
all 5049
all 5050
imp 5051 4856
imp 5052 89
imp 5053 89
imp 804 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5062 123
imp 5048 5063
imp 3631 5064
imp 5012 5065
all 5066
= 246 720
imp 5068 89
all 5069
imp 5070 89
s 2027
= 184 5072
imp 5073 89
all 5074
imp 5075 89
imp 5076 4385
all 5077
all 5078
s 4953
* 5080 5
s 5081
= 592 5082
imp 5083 89
all 5084
imp 5085 89
* 1 5082
+ 5087 142
= 17 5088
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
imp 5086 5093
imp 5094 89
imp 5095 89
imp 5079 5096
imp 5097 89
imp 5098 89
imp 804 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 946 4385
all 5108
all 5109
imp 5110 981
imp 5111 89
imp 5112 89
imp 804 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 5121 123
imp 5107 5122
imp 3644 5123
imp 5071 5124
all 5125
all 5126
= 246 1480
imp 5128 89
all 5129
imp 5130 89
imp 1735 4527
all 5132
all 5133
imp 5134 1754
imp 5135 89
imp 5136 89
imp 804 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 946 4527
all 5146
all 5147
imp 5148 981
imp 5149 89
imp 5150 89
imp 804 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 5159 123
imp 5145 5160
imp 147 5161
imp 5131 5162
all 5163
all 5164
all 5165
spec 1816 142 2108
spec 5166 313 5167
spec 5127 17 5168
spec 5067 4701 5169
spec 5008 1 5170
mp 1808 5171 4896
mp 1791 5172 2108
* 127 720
s 5174
+ 5175 1
= 5176 4965
imp 5177 89
all 5178
imp 5179 89
+ 4970 5174
= 17 5181
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
imp 5180 5186
imp 5187 89
imp 5188 89
imp 4960 5189
imp 5190 89
imp 5191 89
imp 804 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 4867 5200
imp 895 4106
all 5202
all 5203
* 127 1480
s 5205
+ 5206 1
= 5207 917
imp 5208 89
all 5209
imp 5210 89
+ 922 5205
= 17 5212
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
imp 5211 5217
imp 5218 89
imp 5219 89
imp 5204 5220
imp 5221 89
imp 5222 89
imp 804 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 4882 5231
all 5232
spec 1559 142 2108
spec 5233 127 5234
spec 5201 5 5235
mp 1765 5236 2108
mp 4948 5173 5237
mp 1779 5238 2108
mp 4684 4914 5239
intro 5240
intro 5241
intro 5242
intro 5243
gen 5244
gen 5245
gen 5246
gen 5247
gen 5248
mp 1830 4679 5249
intro 5250
imp 207 136
imp 1102 5252
spec 759 5 2108
spec 5253 1 5254
= 2117 142
imp 5256 89
all 5257
imp 5258 89
= 2670 4269
imp 5260 89
all 5261
imp 5262 89
+ 4274 394
= 17 5264
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 5263 5269
imp 5270 89
imp 5271 89
imp 4267 5272
imp 5273 89
imp 5274 89
imp 804 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 5004 1102
imp 5283 5284
imp 5259 5285
= 2159 394
imp 5287 89
all 5288
imp 5289 89
= 592 4303
imp 5291 89
all 5292
imp 5293 89
+ 4308 142
= 17 5295
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
imp 5294 5300
imp 5301 89
imp 5302 89
imp 4301 5303
imp 5304 89
imp 5305 89
imp 804 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5062 756
imp 5314 5315
imp 5290 5316
all 5317
= 3286 127
imp 5319 89
all 5320
imp 5321 89
= 184 2027
imp 5323 89
all 5324
imp 5325 89
imp 5326 4385
all 5327
all 5328
* 4953 5
s 5330
= 592 5331
imp 5332 89
all 5333
imp 5334 89
* 1 5331
+ 5336 142
= 17 5337
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
imp 5335 5342
imp 5343 89
imp 5344 89
imp 5329 5345
imp 5346 89
imp 5347 89
imp 804 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 5121 756
imp 5356 5357
imp 5322 5358
all 5359
all 5360
imp 5159 756
imp 5145 5362
imp 147 5363
all 5364
all 5365
all 5366
spec 1786 142 2108
spec 5367 127 5368
spec 5361 17 5369
spec 5318 5 5370
spec 5286 1 5371
mp 147 5372 2108
mp 1765 5373 2108
mp 1779 5374 2108
mp 756 5255 5375
= 0 1
imp 5377 89
imp 259 5378
spec 204 0 2108
spec 5379 1 5380
imp 5004 259
mp 1808 4885 2108
spec 4884 17 5383
spec 5382 1 5384
mp 1779 5385 2108
mp 259 5381 5386
subst 1565 1 0 2108 2557
mp 5377 5387 5388
intro 5389
mp 207 5376 5390
intro 5391
intro 5392
intro 5393
intro 5394
gen 5395
gen 5396
gen 5397
gen 5398
gen 5399
mp 1817 5251 5400
intro 5401
* 591 17
+ 5403 1
= 5404 163
imp 5405 89
all 5406
imp 5407 89
= 1793 5403
imp 5409 89
all 5410
imp 5411 89
* 593 127
= 1695 5413
imp 5414 89
all 5415
imp 5416 89
+ 5413 1
= 5418 5
imp 5419 89
all 5420
imp 5421 89
= 1695 5
imp 5423 89
all 5424
imp 5425 89
imp 5422 5426
imp 5417 5427
+ 1840 1
= 5429 17
imp 5430 89
all 5431
imp 5432 89
= 5429 5
imp 5434 89
all 5435
imp 5436 89
imp 123 5437
imp 5433 5438
all 5439
s 163
spec 140 5441 2108
spec 5440 1615 5442
spec 5428 70 5443
+ 161 51
+ 5445 1
= 5446 5403
imp 5447 89
all 5448
imp 5449 89
= 1793 5445
imp 5451 89
all 5452
imp 5453 89
+ 1693 51
= 1695 5455
imp 5456 89
all 5457
imp 5458 89
+ 5455 1
= 5460 5
imp 5461 89
all 5462
imp 5463 89
imp 5464 5426
imp 5459 5465
+ 163 51
spec 5440 5467 5442
spec 5466 1615 5468
= 5441 5467
= 1792 1
imp 5471 5426
spec 125 5441 2108
spec 5472 5467 5473
* 5 127
+ 51 5475
= 1 5445
= 5445 1
+ 5475 51
+ 1395 1
+ 1 1395
= 5480 5481
spec 15 5475 2108
spec 5482 51 5483
+ 1 51
= 5445 5485
= 1160 3987
spec 66 127 2108
spec 5487 5 5488
refl 5467
law 5490
subst 5486 163 5475 5489 5491
subst 5478 5479 5476 5484 5492
subst 5477 5467 5476 5493 5491
s 5475
+ 1395 51
= 1 5496
= 5496 1
+ 5475 0
s 5499
+ 1395 0
s 5501
= 5502 208
add0 5475
law 5504
refl 5500
law 5506
subst 5503 5499 5475 5505 5507
addS 5475 0
law 5509
subst 5498 5500 5495 5508 5510
refl 5479
law 5512
subst 5497 5479 5495 5511 5513
= 1792 208
refl 5441
law 5516
subst 5515 163 5475 5489 5517
subst 5471 5495 5479 5514 5518
subst 5471 5479 5476 5484 5519
subst 5471 5476 5467 5494 5520
mp 5470 5474 5521
mp 5454 5469 5522
+ 161 17
+ 5524 1
= 5525 5403
imp 5526 89
all 5527
imp 5528 89
= 5446 5524
imp 5530 89
all 5531
imp 5532 89
+ 1693 127
= 5460 5534
imp 5535 89
all 5536
imp 5537 89
+ 5534 1
= 5539 5
imp 5540 89
all 5541
imp 5542 89
imp 5543 5464
imp 5538 5544
+ 1839 51
+ 5546 1
= 5547 17
imp 5548 89
all 5549
imp 5550 89
= 5547 5
imp 5552 89
all 5553
imp 5554 89
imp 123 5555
imp 5551 5556
all 5557
+ 163 5
spec 140 5467 2108
spec 5558 5559 5560
spec 5545 1615 5561
= 162 161
imp 5563 89
all 5564
imp 5565 89
+ 1693 1
= 5567 1693
imp 5568 89
all 5569
imp 5570 89
+ 1693 5
= 5460 5572
imp 5573 89
all 5574
imp 5575 89
imp 259 5576
imp 5571 5577
+ 1839 1
= 5579 1839
imp 5580 89
all 5581
imp 5582 89
+ 1839 17
+ 5584 1
+ 1839 5
= 5585 5586
imp 5587 89
all 5588
imp 5589 89
imp 123 5590
imp 5583 5591
all 5592
+ 4448 1
= 5594 127
imp 5595 89
all 5596
imp 5597 89
+ 4448 17
+ 5599 1
= 5600 150
imp 5601 89
all 5602
imp 5603 89
imp 123 5604
imp 5598 5605
all 5606
all 5607
spec 159 163 2108
spec 5608 163 5609
spec 5593 51 5610
spec 5578 5 5611
spec 107 163 2108
mp 5566 5612 5613
mp 255 5614 2108
mp 5533 5562 5615
= 5559 1615
= 5524 1
imp 5618 5543
spec 125 5559 2108
spec 5619 1615 5620
+ 5 5475
= 1 5403
= 5403 1
* 4181 5
+ 51 142
* 5626 17
= 5627 1
+ 790 163
+ 4704 161
= 5630 1
+ 5 163
+ 17 161
= 5633 25
refl 5632
law 5635
subst 5634 163 5475 5489 5636
+ 1 161
= 5630 5638
refl 5629
law 5640
subst 5639 790 5 4756 5641
subst 5631 5632 5622 5637 5642
* 5626 1
+ 55 1160
= 5644 5645
* 4732 1
+ 55 59
= 5647 5648
all 5649
spec 80 51 2108
spec 5650 127 5651
spec 5646 5 5652
subst 5628 5629 5622 5643 5653
* 1 17
= 5403 5655
= 591 1
+ 1 142
= 143 5658
spec 15 127 2108
spec 5659 51 5660
+ 142 51
= 1 5662
= 5662 1
+ 142 0
s 5665
= 5666 208
add0 127
law 5668
refl 4237
law 5670
subst 5667 4236 127 5669 5671
addS 127 0
law 5673
subst 5664 4237 313 5672 5674
refl 4231
law 5676
subst 5663 4231 313 5675 5677
subst 5657 4231 4181 5661 5678
refl 1615
law 5680
subst 5656 313 4181 5679 5681
subst 5624 5625 5622 5654 5682
subst 5623 1615 5622 5683 5681
+ 5475 5
spec 5482 5 5483
= 5524 42
refl 5559
law 5688
subst 5687 163 5475 5489 5689
subst 5618 5685 5622 5686 5690
subst 5618 5622 1615 5684 5691
mp 5617 5621 5692
mp 5529 5616 5693
mp 5450 5523 5694
mp 5412 5444 5695
= 5418 1158
imp 5697 89
all 5698
imp 5699 89
imp 136 5700
imp 3620 5701
* 891 17
+ 5703 1
= 5704 1125
imp 5705 89
all 5706
imp 5707 89
imp 123 5708
imp 3631 5709
all 5710
* 2735 17
+ 5712 1
= 5713 163
imp 5714 89
all 5715
imp 5716 89
imp 123 5717
imp 3644 5718
all 5719
all 5720
spec 172 313 2108
spec 5721 17 5722
spec 5711 5 5723
spec 5702 1 5724
mp 1791 5725 2108
mp 123 5726 2108
mp 5408 5696 5727
intro 5728
intro 5729
intro 5730
gen 5731
gen 5732
gen 5733
gen 5734
mp 1804 5402 5735
intro 5736
imp 4882 89
all 5738
imp 4399 89
all 5740
imp 5741 89
spec 1663 394 2108
spec 5742 1 5743
= 1127 5
imp 5745 89
all 5746
imp 5747 89
imp 5051 5272
imp 5749 89
imp 5750 89
imp 804 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
s 4777
+ 5760 1
= 5761 4269
imp 5762 89
all 5763
imp 5764 89
+ 4274 4777
= 17 5766
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5765 5771
imp 5772 89
imp 5773 89
imp 5051 5774
imp 5775 89
imp 5776 89
imp 804 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 4298 4385
all 5786
all 5787
* 549 142
s 5789
+ 5790 1
= 5791 4303
imp 5792 89
all 5793
imp 5794 89
+ 4308 5789
= 17 5796
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
imp 5795 5801
imp 5802 89
imp 5803 89
imp 5788 5804
imp 5805 89
imp 5806 89
imp 804 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5788 4317
imp 5816 89
imp 5817 89
imp 804 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
= 1158 1
imp 5826 5827
imp 5815 5828
imp 5326 4527
all 5830
all 5831
imp 5832 5345
imp 5833 89
imp 5834 89
imp 804 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
= 695 5331
imp 5844 89
all 5845
imp 5846 89
+ 5336 127
= 17 5848
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
imp 5847 5853
imp 5854 89
imp 5855 89
imp 5832 5856
imp 5857 89
imp 5858 89
imp 804 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 5867 119
imp 5843 5868
all 5869
imp 946 4599
all 5871
all 5872
imp 5873 1584
imp 5874 89
imp 5875 89
imp 804 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 5873 981
imp 5885 89
imp 5886 89
imp 804 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5895 119
imp 5884 5896
all 5897
all 5898
spec 1669 542 2108
spec 5899 142 5900
spec 5870 268 5901
spec 5829 17 5902
imp 541 4385
all 5904
all 5905
= 5791 1616
imp 5907 89
all 5908
imp 5909 89
+ 1621 5789
= 17 5911
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
imp 5910 5916
imp 5917 89
imp 5918 89
imp 5906 5919
imp 5920 89
imp 5921 89
imp 804 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
+ 2027 549
= 184 5931
imp 5932 89
all 5933
imp 5934 89
imp 5935 4385
all 5936
all 5937
* 549 127
s 5939
+ 5940 1
+ 1480 394
s 5942
* 5943 5
s 5944
= 5941 5945
imp 5946 89
all 5947
imp 5948 89
* 1 5945
+ 5950 5939
= 17 5951
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
imp 5949 5956
imp 5957 89
imp 5958 89
imp 5938 5959
imp 5960 89
imp 5961 89
imp 804 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 5121 5970
+ 2350 542
= 184 5972
imp 5973 89
all 5974
imp 5975 89
imp 5976 4527
all 5977
all 5978
* 720 127
s 5980
+ 5981 1
+ 2020 142
s 5983
* 5984 5
s 5985
= 5982 5986
imp 5987 89
all 5988
imp 5989 89
* 1 5986
+ 5991 5980
= 17 5992
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
imp 5990 5997
imp 5998 89
imp 5999 89
imp 5979 6000
imp 6001 89
imp 6002 89
imp 804 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
imp 4541 6011
all 6012
= 2860 4303
imp 6014 89
all 6015
imp 6016 89
+ 4308 542
= 17 6018
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
imp 6017 6023
imp 6024 89
imp 6025 89
imp 4301 6026
imp 6027 89
imp 6028 89
imp 804 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
imp 5329 5856
imp 6038 89
imp 6039 89
imp 804 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
+ 2381 542
= 184 6049
imp 6050 89
all 6051
imp 6052 89
imp 6053 4599
all 6054
all 6055
+ 2027 142
s 6057
* 6058 5
s 6059
= 1695 6060
imp 6061 89
all 6062
imp 6063 89
* 1 6060
+ 6065 1693
= 17 6066
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
imp 6064 6071
imp 6072 89
imp 6073 89
imp 6056 6074
imp 6075 89
imp 6076 89
imp 804 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
imp 4613 6085
all 6086
all 6087
imp 6048 6088
* 5 2798
s 6090
+ 6091 1
= 6092 814
imp 6093 89
all 6094
imp 6095 89
+ 819 6090
= 142 6097
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
imp 6096 6102
imp 6103 89
imp 355 6104
imp 713 6105
all 6106
all 6107
imp 6108 1518
imp 6109 89
imp 6110 89
imp 804 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
imp 1689 6105
all 6120
all 6121
imp 6122 1713
imp 6123 89
imp 6124 89
imp 804 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
imp 6119 6133
all 6134
all 6135
imp 4541 6136
all 6137
spec 1730 542 2108
spec 6138 394 6139
spec 6089 127 6140
mp 6037 6141 2108
spec 6013 5 6142
spec 5971 1 6143
mp 4882 6144 2108
subst 5930 505 142 2108 6145
mp 5785 5903 6146
mp 5759 6147 2108
= 268 268
= 1160 1158
imp 6150 89
spec 6151 1 2108
refl 268
law 6153
mp 6149 6152 6154
intro 6155
subst 5748 268 17 6148 6156
mp 1185 2108 6157
intro 6158
gen 6159
mp 5739 5744 6160
intro 6161
dne 6162
mp 272 2108 6163
intro 6164
gen 6165
mp 146 2108 6166
intro 6167
dne 6168
intro 6169
intro 6170
intro 6171
gen 6172
gen 6173
gen 6174
gen 6175
gen 6176
mp 1787 5737 6177
intro 6178
+ 720 891
= 184 6180
imp 6181 89
all 6182
imp 6183 89
imp 6184 1611
all 6185
all 6186
+ 542 591
s 6188
* 6189 5
s 6190
= 1695 6191
imp 6192 89
all 6193
imp 6194 89
* 1 6191
+ 6196 1693
= 17 6197
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
imp 6195 6202
imp 6203 89
imp 6204 89
imp 6187 6205
imp 6206 89
imp 6207 89
imp 804 6208
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
imp 4009 6216
all 6217
imp 1726 6218
all 6219
imp 808 962
all 6221
all 6222
imp 6223 844
imp 6224 89
imp 6225 89
imp 804 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
+ 549 0
= 184 6235
imp 6236 89
all 6237
imp 6238 89
imp 6239 962
all 6240
all 6241
+ 394 0
s 6243
* 6244 5
s 6245
= 4339 6246
imp 6247 89
all 6248
imp 6249 89
* 1 6246
+ 6251 1254
= 17 6252
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
imp 6250 6257
imp 6258 89
imp 6259 89
imp 6242 6260
imp 6261 89
imp 6262 89
imp 804 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6234 6271
all 6272
ind 1726
+ 720 0
= 184 6275
imp 6276 89
all 6277
imp 6278 89
imp 6279 1611
all 6280
all 6281
+ 542 0
s 6283
* 6284 5
s 6285
= 695 6286
imp 6287 89
all 6288
imp 6289 89
* 1 6286
+ 6291 127
= 17 6292
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
imp 6290 6297
imp 6298 89
imp 6299 89
imp 6282 6300
imp 6301 89
imp 6302 89
imp 804 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
= 1 69
= 70 17
imp 808 1611
all 6314
all 6315
imp 6316 844
imp 6317 89
imp 6318 89
imp 804 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 6327 785
spec 857 127 2108
spec 6328 1 6329
mp 6234 6330 2108
subst 1565 1 51 6331 2557
spec 53 5 2108
subst 6313 51 1 6332 6333
refl 59
law 6335
subst 6312 59 5 6334 6336
= 2670 1616
imp 6338 89
all 6339
imp 6340 89
+ 1621 394
= 17 6342
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
imp 6341 6347
imp 6348 89
imp 6349 89
imp 1614 6350
imp 6351 89
imp 6352 89
imp 804 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
= 1 4236
refl 4234
law 6363
subst 6362 4234 17 4240 6364
subst 6361 17 4234 6365 2108
subst 6311 5 59 6337 6366
intro 6367
gen 6368
mp 6273 6274 6369
imp 3932 4022
all 6371
all 6372
imp 6373 3951
imp 6374 89
imp 6375 89
imp 804 6376
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
imp 1735 4106
all 6385
all 6386
imp 6387 3975
imp 6388 89
imp 6389 89
imp 804 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
* 1 542
= 5 6399
imp 6400 89
imp 6398 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 6384 6406
imp 5204 931
imp 6408 89
imp 6409 89
imp 804 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
= 5 2675
imp 6419 89
imp 5121 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
imp 6418 6425
all 6426
spec 1003 142 2108
spec 6427 5 6428
spec 6407 1 6429
mp 4009 6430 2108
+ 1480 2735
= 184 6432
imp 6433 89
all 6434
imp 6435 89
imp 6436 4022
all 6437
all 6438
+ 549 593
s 6440
* 6441 5
s 6442
= 5429 6443
imp 6444 89
all 6445
imp 6446 89
* 1 6443
+ 6448 1839
= 17 6449
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
imp 6447 6454
imp 6455 89
imp 6456 89
imp 6439 6457
imp 6458 89
imp 6459 89
imp 804 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
+ 2020 4088
= 184 6469
imp 6470 89
all 6471
imp 6472 89
imp 6473 4106
all 6474
all 6475
s 6180
* 6477 5
s 6478
= 695 6479
imp 6480 89
all 6481
imp 6482 89
* 1 6479
+ 6484 127
= 17 6485
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
imp 6483 6490
imp 6491 89
imp 6492 89
imp 6476 6493
imp 6494 89
imp 6495 89
imp 804 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
* 268 394
* 1158 542
= 6506 1
* 127 4037
* 142 809
= 6509 1160
subst 1054 5 4037 2108 4139
refl 6508
law 6512
subst 6510 4037 5 6511 6513
* 1 1530
= 1 6509
= 6509 1
* 993 394
* 4701 1
* 5 1160
= 6519 6520
spec 86 1 2108
spec 85 127 6522
spec 6521 394 6523
= 6506 6399
spec 5487 1 5488
refl 6505
law 6527
subst 6525 268 993 6526 6528
= 1 6506
* 1158 1
* 142 59
= 6531 6532
* 1125 1
* 394 59
= 6534 6535
all 6536
spec 86 127 2108
spec 6537 1 6538
spec 6533 394 6539
subst 6530 6505 6508 6540 6528
subst 6517 6505 6518 6529 6541
subst 6517 6518 6515 6524 6542
subst 6516 6508 6515 6543 6513
subst 6507 6518 6515 6524 6529
subst 6507 6515 6508 6544 6545
subst 6507 6508 163 6514 6546
* 5789 1480
s 6548
+ 6549 1
= 6550 1616
imp 6551 89
all 6552
imp 6553 89
+ 1621 6548
= 17 6555
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
imp 6554 6560
imp 6561 89
imp 6562 89
imp 4143 6563
imp 6564 89
imp 6565 89
imp 804 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
+ 142 183
= 3568 1
+ 17 142
+ 51 6577
+ 394 313
= 1 6579
= 6579 1
+ 142 4179
+ 394 4181
= 6583 1
+ 51 148
+ 51 3567
= 6586 246
spec 4186 17 4187
refl 6585
law 6589
subst 6587 148 6577 6588 6590
+ 394 246
+ 51 2117
= 6592 6593
+ 542 8
+ 5 2159
= 6595 6596
all 6597
spec 34 142 2108
spec 6598 51 6599
spec 6594 17 6600
subst 6584 6585 6578 6591 6601
= 6579 2117
refl 6575
law 6604
subst 6603 183 4179 4250 6605
subst 6581 6582 6578 6602 6606
subst 6580 6575 6578 6607 6605
+ 6577 51
+ 127 394
+ 6610 51
= 6611 1
+ 17 5626
+ 127 246
+ 51 128
= 6614 6615
+ 142 8
+ 5 143
= 6617 6618
all 6619
spec 34 17 2108
spec 6620 51 6621
spec 6616 142 6622
+ 17 5662
+ 394 51
+ 127 6625
= 6626 128
spec 4186 51 4187
refl 6624
law 6629
subst 6627 5662 5626 6628 6630
+ 6610 1
+ 127 2117
= 6632 6633
+ 3621 1
= 6635 6617
all 6636
spec 23 17 2108
spec 6637 142 6638
spec 6634 51 6639
subst 6612 6624 6613 6631 6640
subst 6612 6613 6578 6623 6641
s 6577
= 1 6611
+ 6577 0
s 6645
+ 6610 0
s 6647
= 6648 208
add0 6577
law 6650
refl 6646
law 6652
subst 6649 6645 6577 6651 6653
addS 6577 0
law 6655
subst 6612 6646 6643 6654 6656
refl 6609
law 6658
subst 6644 6609 6643 6657 6659
= 3568 208
refl 1940
law 6662
subst 6661 148 6577 6588 6663
subst 6576 6643 6609 6660 6664
subst 6576 6609 6578 6642 6665
subst 6576 6578 6575 6608 6666
+ 1480 549
= 184 6668
imp 6669 89
all 6670
imp 6671 89
imp 6672 4022
all 6673
all 6674
+ 549 394
s 6676
* 6677 5
s 6678
= 5761 6679
imp 6680 89
all 6681
imp 6682 89
* 1 6679
+ 6684 4777
= 17 6685
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
imp 6683 6690
imp 6691 89
imp 6692 89
imp 6675 6693
imp 6694 89
imp 6695 89
imp 804 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
+ 2020 720
= 184 6705
imp 6706 89
all 6707
imp 6708 89
imp 6709 4106
all 6710
all 6711
s 1685
* 6713 5
s 6714
= 695 6715
imp 6716 89
all 6717
imp 6718 89
* 1 6715
+ 6720 127
= 17 6721
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
imp 6719 6726
imp 6727 89
imp 6728 89
imp 6712 6729
imp 6730 89
imp 6731 89
imp 804 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
s 6705
= 184 6741
imp 6742 89
all 6743
imp 6744 89
imp 6745 4106
all 6746
all 6747
s 6713
* 6749 5
s 6750
= 5207 6751
imp 6752 89
all 6753
imp 6754 89
* 1 6751
+ 6756 5205
= 17 6757
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
imp 6755 6762
imp 6763 89
imp 6764 89
imp 6748 6765
imp 6766 89
imp 6767 89
imp 804 6768
imp 6769 89
imp 6770 89
all 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 6740 6776
imp 895 4385
all 6778
all 6779
* 127 2020
s 6781
+ 6782 1
= 6783 917
imp 6784 89
all 6785
imp 6786 89
+ 922 6781
= 17 6788
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
imp 6787 6793
imp 6794 89
imp 6795 89
imp 6780 6796
imp 6797 89
imp 6798 89
imp 804 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 4399 6807
all 6808
spec 1559 394 2108
spec 6809 148 6810
spec 6777 268 6811
= 5941 6715
imp 6813 89
all 6814
imp 6815 89
+ 6720 5939
= 17 6817
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
imp 6816 6822
imp 6823 89
imp 6824 89
imp 6712 6825
imp 6826 89
imp 6827 89
imp 804 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 6398 6836
spec 6837 1 2108
mp 4036 6838 2108
mp 6704 6812 6839
subst 6574 1940 6575 6667 6840
subst 6504 6505 163 6547 6841
intro 6842
mp 4038 2108 2108
intro 6844
intro 6845
mp 4040 2108 6846
intro 6847
dne 6848
mp 4038 6843 6849
intro 6850
mp 4036 2108 2108
intro 6852
intro 6853
mp 4040 2108 6854
intro 6855
dne 6856
mp 4036 6851 6857
intro 6858
mp 4041 6859 2108
mp 6468 2108 6860
intro 6861
gen 6862
mp 4043 6431 6863
intro 6864
dne 6865
intro 6866
gen 6867
intro 6868
gen 6869
mp 6220 6370 6870
intro 6871
gen 6872
gen 6873
gen 6874
mp 1731 6179 6875
intro 6876
= 592 3937
imp 6878 89
all 6879
imp 6880 89
+ 3942 142
= 17 6882
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
imp 6881 6887
imp 6888 89
imp 6889 89
imp 3935 6890
imp 6891 89
imp 6892 89
imp 804 6893
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 3962 119
imp 6901 6902
all 6903
all 6904
imp 1668 6905
all 6906
= 592 791
imp 6908 89
all 6909
imp 6910 89
+ 796 142
= 17 6912
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
imp 6911 6917
imp 6918 89
imp 6919 89
imp 3874 6920
imp 6921 89
imp 6922 89
imp 804 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 3885 119
imp 6931 6932
all 6933
all 6934
ind 1668
imp 6234 785
spec 857 17 2108
spec 6937 1 6938
mp 3885 6939 2108
subst 1565 1 51 6940 2557
spec 6937 5 6938
mp 6931 6942 2108
subst 1270 51 1 6941 6943
intro 6944
intro 6945
gen 6946
gen 6947
mp 6935 6936 6948
= 17 3987
imp 6950 89
imp 3986 6951
imp 6952 89
imp 6953 89
all 6954
= 695 4923
imp 6956 89
all 6957
imp 6958 89
+ 4928 127
= 17 6960
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
imp 6959 6965
imp 6966 89
imp 6967 89
imp 4921 6968
imp 6969 89
imp 6970 89
imp 804 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
imp 4867 4039
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6979 6984
imp 895 4022
all 6986
all 6987
imp 6988 931
imp 6989 89
imp 6990 89
imp 804 6991
imp 6992 89
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
imp 946 4106
all 7000
all 7001
imp 7002 981
imp 7003 89
imp 7004 89
imp 804 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 7013 6401
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
imp 6999 7018
all 7019
spec 1003 127 2108
spec 7020 17 7021
spec 6985 5 7022
mp 6901 7023 2108
= 17 4037
imp 7025 89
imp 4867 7026
imp 7027 89
imp 7028 89
all 7029
= 592 4923
imp 7031 89
all 7032
imp 7033 89
+ 4928 142
= 17 7035
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
imp 7034 7040
imp 7041 89
imp 7042 89
imp 4921 7043
imp 7044 89
imp 7045 89
imp 804 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
= 695 4965
imp 7055 89
all 7056
imp 7057 89
+ 4970 127
= 17 7059
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
imp 7058 7064
imp 7065 89
imp 7066 89
imp 4960 7067
imp 7068 89
imp 7069 89
imp 804 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
imp 4328 6401
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 7078 7083
spec 6427 127 6428
spec 7084 5 7085
mp 7054 7086 2108
= 127 17
* 17 542
= 7089 1
mp 7025 2108 2108
intro 7091
intro 7092
mp 7027 2108 7093
intro 7094
dne 7095
subst 1035 17 4037 7096 3077
= 7089 6399
= 592 4269
imp 7099 89
all 7100
imp 7101 89
+ 4274 142
= 17 7103
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
imp 7102 7108
imp 7109 89
imp 7110 89
imp 4267 7111
imp 7112 89
imp 7113 89
imp 804 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
= 2670 4303
imp 7123 89
all 7124
imp 7125 89
+ 4308 394
= 17 7127
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
imp 7126 7132
imp 7133 89
imp 7134 89
imp 4301 7135
imp 7136 89
imp 7137 89
imp 804 7138
imp 7139 89
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
imp 4328 1270
imp 7146 7147
imp 6048 119
imp 5356 7149
all 7150
spec 7151 5 2108
spec 7148 1 7152
= 127 859
imp 7154 89
imp 7122 7155
mp 7122 2108 2108
intro 7157
intro 7158
mp 7156 2108 7159
intro 7160
dne 7161
mp 7122 7153 7162
mp 4867 2108 2108
intro 7164
intro 7165
mp 7027 2108 7166
intro 7167
dne 7168
mp 4867 7163 7169
refl 859
law 7171
subst 7098 5 1 7170 7172
subst 7090 4037 17 7097 7173
mp 7154 2108 2108
intro 7175
intro 7176
mp 7156 2108 7177
intro 7178
dne 7179
subst 3121 859 17 7174 7180
mp 7088 2108 7181
intro 7182
gen 7183
mp 7030 7087 7184
intro 7185
dne 7186
mp 37 2108 7187
intro 7188
gen 7189
mp 6955 7024 7190
intro 7191
dne 7192
intro 7193
intro 7194
gen 7195
gen 7196
intro 7197
gen 7198
mp 6907 6949 7199
gen 7200
mp 1670 6877 7201
intro 7202
imp 942 89
all 7204
imp 7205 89
imp 1662 7206
all 7207
imp 855 89
all 7209
imp 7210 89
ind 1662
spec 7209 51 2108
mp 889 7213 3748
intro 7214
mp 7211 7212 7215
imp 3962 89
all 7217
imp 7218 89
spec 7217 5655 2108
s 4689
+ 7221 1
= 7222 3937
imp 7223 89
all 7224
imp 7225 89
+ 3942 4689
= 17 7227
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
imp 7226 7232
imp 7233 89
imp 7234 89
imp 3935 7235
imp 7236 89
imp 7237 89
imp 804 7238
imp 7239 89
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
imp 992 7246
* 127 549
s 7248
+ 7249 1
= 7250 917
imp 7251 89
all 7252
imp 7253 89
+ 922 7248
= 17 7255
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
imp 7254 7260
imp 7261 89
imp 7262 89
imp 3998 7263
imp 7264 89
imp 7265 89
imp 804 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
imp 1684 7274
all 7275
spec 1559 17 2108
spec 7276 5 7277
spec 7247 1 7278
mp 1529 7279 2108
mp 1556 7220 7280
intro 7281
mp 7219 2108 7282
intro 7283
gen 7284
mp 1661 2108 7285
intro 7286
dne 7287
intro 7288
gen 7289
mp 7208 7216 7290
gen 7291
mp 1664 7203 7292
intro 7293
imp 942 259
all 7295
imp 1656 7296
all 7297
imp 855 259
all 7299
ind 1656
subst 259 51 1 3890 2452
intro 7302
gen 7303
mp 7300 7301 7304
subst 1054 5 993 4651 4139
spec 266 1 2108
spec 265 127 7307
imp 3986 259
spec 7309 1 2108
mp 992 7310 4659
mp 259 7308 7311
mp 389 7312 2108
subst 259 993 5 7306 7313
mp 255 2108 7314
intro 7315
gen 7316
mp 999 4050 7317
intro 7318
dne 7319
intro 7320
gen 7321
intro 7322
gen 7323
mp 7298 7305 7324
intro 7325
gen 7326
mp 1659 7294 7327
intro 7328
= 8 591
imp 7330 89
all 7331
imp 7332 89
imp 7333 1642
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
imp 298 7338
imp 6901 7339
all 7340
all 7341
imp 1651 7342
all 7343
imp 541 962
all 7345
all 7346
imp 7347 1630
imp 7348 89
imp 7349 89
imp 804 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
imp 1007 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 298 7364
imp 6931 7365
all 7366
all 7367
ind 1651
= 2 0
imp 7370 89
all 7371
imp 7372 89
imp 3885 89
imp 7373 7374
imp 7375 89
spec 7362 0 2108
spec 107 0 2108
mp 7373 2108 7378
spec 786 1 2108
subst 756 5 51 6943 2108
mp 784 7380 7381
subst 1565 1 51 7382 2557
spec 889 17 2108
subst 6234 51 1 7383 7384
mp 3885 7379 7385
intro 7386
mp 7376 7377 7387
intro 7388
intro 7389
intro 7390
gen 7391
gen 7392
mp 7368 7369 7393
= 8 593
imp 7395 89
all 7396
imp 7397 89
imp 541 4022
all 7399
all 7400
imp 7401 6350
imp 7402 89
imp 7403 89
imp 804 7404
imp 7405 89
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
imp 7398 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
= 1127 17
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
= 8 394
imp 7424 89
all 7425
imp 7426 89
imp 7427 7413
imp 7428 89
imp 7429 89
all 7430
= 8 542
imp 7432 89
all 7433
imp 7434 89
imp 4143 1630
imp 7436 89
imp 7437 89
imp 804 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
imp 7435 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
imp 298 7452
imp 7122 7453
= 8 549
imp 7455 89
all 7456
imp 7457 89
imp 5906 1630
imp 7459 89
imp 7460 89
imp 804 7461
imp 7462 89
imp 7463 89
all 7464
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
imp 7458 7470
imp 7471 89
imp 7472 89
all 7473
imp 7474 89
imp 298 7475
imp 5314 7476
all 7477
spec 7478 1 2108
spec 7454 5 7479
mp 3986 7480 2108
= 70 859
imp 7482 89
all 7483
imp 7484 89
imp 7485 756
imp 756 7485
imp 7487 89
imp 7486 7488
imp 1380 785
imp 446 7490
all 7491
= 59 549
imp 7493 89
all 7494
imp 7495 89
imp 7496 785
imp 298 7497
all 7498
= 59 7089
imp 7500 89
all 7501
imp 7502 89
imp 7503 298
imp 298 7503
imp 7505 89
imp 7504 7506
imp 7507 89
imp 7499 7508
spec 1449 1 2108
spec 1448 142 7510
spec 7509 5 7511
imp 1380 1435
all 7513
imp 7496 1416
all 7515
imp 7516 7499
spec 1452 142 2108
spec 7517 5 7518
imp 7514 7423
imp 7423 7514
imp 7521 89
imp 7520 7522
= 1 394
imp 1458 7524
imp 1380 7525
all 7526
imp 7527 89
imp 1821 7528
imp 7529 89
= 1 542
imp 1458 7531
imp 7496 7532
all 7533
imp 7534 89
imp 4809 7535
imp 7536 89
= 4215 5
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
imp 7516 7542
imp 7542 7516
imp 7544 89
imp 7543 7545
imp 7546 89
imp 7537 7547
spec 1472 142 2108
spec 7548 5 7549
mp 7530 7550 2108
mp 7521 2108 2108
intro 7552
intro 7553
mp 7523 7551 7554
intro 7555
dne 7556
mp 7423 7557 2108
mp 7514 7519 7558
mp 7492 7512 7559
mp 7486 2108 2108
intro 7561
intro 7562
mp 7489 7560 7563
intro 7564
dne 7565
subst 1102 17 3987 2108 2108
mp 7485 7566 7567
mp 756 7481 7568
= 8 891
imp 7570 89
all 7571
imp 7572 89
= 2860 1616
imp 7574 89
all 7575
imp 7576 89
+ 1621 542
= 17 7578
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
imp 7577 7583
imp 7584 89
imp 7585 89
imp 4143 7586
imp 7587 89
imp 7588 89
imp 804 7589
imp 7590 89
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
imp 7573 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
spec 7601 1 2108
= 25 542
imp 7605 89
all 7606
imp 7607 89
imp 3312 123
imp 7608 7609
spec 140 1 2108
spec 139 142 7611
spec 7610 591 7612
mp 7427 7613 2108
mp 3300 7614 3329
mp 7398 2108 7615
mp 7412 7616 2108
intro 7617
mp 7415 7604 7618
intro 7619
intro 7620
mp 7412 2108 2108
intro 7622
intro 7623
mp 7428 2108 7624
intro 7625
dne 7626
mp 7412 7621 7627
intro 7628
mp 7427 2108 2108
intro 7630
intro 7631
mp 7428 2108 7632
intro 7633
dne 7634
mp 7427 7629 7635
intro 7636
mp 7429 7637 2108
mp 7603 2108 7638
intro 7639
gen 7640
mp 7431 7569 7641
intro 7642
dne 7643
mp 7418 2108 7644
intro 7645
= 8 2735
imp 7647 89
all 7648
imp 7649 89
= 2930 1616
imp 7651 89
all 7652
imp 7653 89
+ 1621 549
= 17 7655
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
imp 7654 7660
imp 7661 89
imp 7662 89
imp 5906 7663
imp 7664 89
imp 7665 89
imp 804 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
imp 7650 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
imp 5906 6350
imp 7681 89
imp 7682 89
imp 804 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
imp 7458 7692
imp 7693 89
imp 7694 89
all 7695
= 70 127
imp 7697 89
all 7698
imp 7699 89
= 2860 5331
imp 7701 89
all 7702
imp 7703 89
+ 5336 542
= 17 7705
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
imp 7704 7710
imp 7711 89
imp 7712 89
imp 5329 7713
imp 7714 89
imp 7715 89
imp 804 7716
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
all 7722
imp 7723 89
= 8 720
imp 7725 89
all 7726
imp 7727 89
imp 541 4527
all 7729
all 7730
imp 7731 1630
imp 7732 89
imp 7733 89
imp 804 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
imp 7728 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 527 7748
imp 7724 7749
= 184 2350
imp 7751 89
all 7752
imp 7753 89
imp 7754 4527
all 7755
all 7756
* 5013 5
s 7758
= 592 7759
imp 7760 89
all 7761
imp 7762 89
* 1 7759
+ 7764 142
= 17 7765
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
imp 7763 7770
imp 7771 89
imp 7772 89
imp 7757 7773
imp 7774 89
imp 7775 89
imp 804 7776
imp 7777 89
imp 7778 89
all 7779
imp 7780 89
imp 7781 89
all 7782
imp 7783 89
= 8 1480
imp 7785 89
all 7786
imp 7787 89
imp 541 4599
all 7789
all 7790
imp 7791 1630
imp 7792 89
imp 7793 89
imp 804 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
imp 7788 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 298 7808
imp 7784 7809
all 7810
spec 7811 17 2108
spec 7750 5 7812
mp 7146 7813 2108
spec 7698 1 2108
= 549 208
imp 7816 89
all 7817
= 542 0
imp 7819 89
spec 213 542 2108
= 0 542
spec 5379 542 5380
spec 4891 542 4892
mp 4889 7824 4894
= 59 720
imp 7826 89
all 7827
imp 7828 89
= 1 549
imp 1458 7830
imp 7829 7831
all 7832
imp 7833 89
imp 4820 7834
mp 4820 2108 2108
intro 7836
intro 7837
mp 7835 2108 7838
intro 7839
dne 7840
mp 4820 7825 7841
mp 5012 7823 7842
refl 542
law 7844
subst 7830 542 0 2108 7845
mp 7822 7843 7846
intro 7847
mp 7820 7821 7848
= 69 127
* 69 208
* 127 208
= 7851 7852
* 378 208
* 142 208
= 7854 7855
= 378 142
imp 7856 7857
* 1254 208
= 7859 236
= 1254 5
imp 7860 7861
all 7862
spec 244 69 2108
spec 7863 127 7864
spec 7858 1 7865
= 1354 1160
* 378 720
= 7868 1
* 549 17
* 7870 5
* 5980 17
= 7872 1
= 542 1
refl 7248
law 7875
subst 7874 7248 7248 7876 2108
subst 4906 394 7248 7877 2108
= 5655 4767
= 1 5980
refl 7870
law 7881
subst 7880 7870 142 2108 7882
refl 1158
law 7884
subst 7879 142 7870 7883 7885
subst 7873 1158 7248 7878 7886
* 17 549
* 5 7888
= 1 7872
* 7888 5
* 5174 17
= 7892 1
* 17 896
* 17 720
* 127 7895
= 7896 1
* 5 17
* 7898 549
* 1400 1
* 17 268
= 7900 7901
* 163 1
* 127 59
= 7903 7904
all 7905
spec 86 5 2108
spec 7906 17 7907
spec 7902 549 7908
* 69 549
* 1 720
= 7868 7911
= 268 993
spec 66 17 2108
spec 7913 5 7914
refl 7910
law 7916
subst 7912 69 7898 7915 7917
= 1 7868
* 127 70
= 1354 7920
all 6533
spec 86 17 2108
spec 7922 5 7923
spec 7921 549 7924
subst 7919 7910 7894 7925 7917
subst 7897 7910 7899 7918 7926
subst 7897 7899 7889 7909 7927
* 17 4821
* 720 17
* 127 7930
= 7931 268
* 720 1
= 7933 7911
spec 66 549 2108
spec 7934 5 7935
refl 7929
law 7937
subst 7932 4821 896 7936 7938
* 5174 1
* 127 7933
= 7940 7941
spec 7922 549 7923
spec 7942 5 7943
subst 7893 7929 7894 7939 7944
subst 7893 7894 7889 7928 7945
= 7872 5655
spec 7934 17 7935
refl 7871
law 7949
subst 7947 7870 7888 7948 7950
subst 7873 7891 7889 7946 7951
subst 7890 7871 7889 7952 7950
subst 7869 7899 7889 7909 7918
subst 7869 7889 7871 7953 7954
subst 7869 7871 7248 7887 7955
subst 7867 549 208 2108 7956
mp 7853 7866 7957
mp 7850 2108 7958
intro 7959
gen 7960
mp 7818 7849 7961
intro 7962
dne 7963
mp 295 7815 7964
intro 7965
mp 7700 7814 7966
= 8 4088
imp 7968 89
all 7969
imp 7970 89
+ 4088 1
= 7972 1616
imp 7973 89
all 7974
imp 7975 89
+ 1621 720
= 17 7977
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
imp 7976 7982
imp 7983 89
imp 7984 89
imp 7731 7985
imp 7986 89
imp 7987 89
imp 804 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
imp 7971 7997
imp 7998 89
imp 7999 89
all 8000
imp 8001 89
= 7 2735
imp 8003 89
all 8004
imp 8005 89
= 184 593
imp 8007 89
all 8008
imp 8009 89
imp 8010 4385
all 8011
all 8012
* 2054 5
s 8014
= 2930 8015
imp 8016 89
all 8017
imp 8018 89
* 1 8015
+ 8020 549
= 17 8021
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
imp 8019 8026
imp 8027 89
imp 8028 89
imp 8013 8029
imp 8030 89
imp 8031 89
imp 804 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
imp 8040 89
imp 8006 8041
imp 8042 89
spec 8000 208 2108
spec 190 1 2108
spec 189 542 8045
mp 7458 8046 2108
mp 8006 2108 8047
imp 895 4527
all 8049
all 8050
imp 8051 931
imp 8052 89
imp 8053 89
imp 804 8054
imp 8055 89
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
all 8060
imp 8061 89
= 5174 1
subst 7880 7870 7888 7948 7882
subst 8063 7870 142 2108 8064
* 127 2027
s 8066
+ 8067 1
= 8068 917
imp 8069 89
all 8070
imp 8071 89
+ 922 8066
= 17 8073
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
imp 8072 8078
imp 8079 89
imp 8080 89
imp 8051 8081
imp 8082 89
imp 8083 89
imp 804 8084
imp 8085 89
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
imp 4541 8092
imp 895 4599
all 8094
all 8095
* 127 2350
s 8097
+ 8098 1
= 8099 917
imp 8100 89
all 8101
imp 8102 89
+ 922 8097
= 17 8104
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
imp 8103 8109
imp 8110 89
imp 8111 89
imp 8096 8112
imp 8113 89
imp 8114 89
imp 804 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
imp 4613 8123
all 8124
spec 1559 549 2108
spec 8125 1 8126
spec 8093 17 8127
mp 7691 8128 2108
subst 8062 7888 142 8065 8129
mp 8040 8048 8130
intro 8131
mp 8043 8044 8132
intro 8133
intro 8134
mp 7691 2108 2108
intro 8136
intro 8137
mp 7693 2108 8138
intro 8139
dne 8140
mp 7691 8135 8141
intro 8142
mp 7458 2108 2108
intro 8144
intro 8145
mp 7693 2108 8146
intro 8147
dne 8148
mp 7458 8143 8149
intro 8150
mp 7694 8151 2108
mp 8002 2108 8152
intro 8153
gen 8154
mp 7696 7967 8155
intro 8156
dne 8157
mp 7680 2108 8158
intro 8159
gen 8160
mp 1375 2108 8161
intro 8162
dne 8163
mp 7603 2108 8164
intro 8165
gen 8166
mp 7421 2108 8167
intro 8168
dne 8169
mp 7418 2108 8170
intro 8171
mp 7423 7646 8172
intro 8173
dne 8174
intro 8175
mp 6950 2108 2108
intro 8177
intro 8178
mp 6952 2108 8179
intro 8180
dne 8181
mp 6950 8176 8182
intro 8183
mp 3986 2108 2108
intro 8185
intro 8186
mp 6952 2108 8187
intro 8188
dne 8189
mp 3986 8184 8190
intro 8191
mp 6953 8192 2108
mp 7418 2108 8193
intro 8194
gen 8195
mp 6955 7024 8196
intro 8197
dne 8198
intro 8199
intro 8200
gen 8201
gen 8202
intro 8203
gen 8204
mp 7344 7394 8205
intro 8206
gen 8207
mp 1654 7329 8208
intro 8209
* 142 542
s 8211
+ 8212 1
= 8213 3937
imp 8214 89
all 8215
imp 8216 89
+ 3942 8211
= 17 8218
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
imp 8217 8223
imp 8224 89
imp 8225 89
imp 3935 8226
imp 8227 89
imp 8228 89
imp 804 8229
imp 8230 89
imp 8231 89
all 8232
imp 8233 89
imp 8234 89
all 8235
imp 8236 89
* 394 549
s 8238
+ 8239 1
= 8240 4923
imp 8241 89
all 8242
imp 8243 89
+ 4928 8238
= 17 8245
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
imp 8244 8250
imp 8251 89
imp 8252 89
imp 4921 8253
imp 8254 89
imp 8255 89
imp 804 8256
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
= 7 411
imp 8265 89
all 8266
imp 8267 89
* 1 411
+ 8269 5
= 542 8270
imp 8271 89
all 8272
imp 8273 89
imp 8274 89
imp 8268 8275
imp 8276 89
imp 8277 355
imp 4918 8278
all 8279
all 8280
imp 8281 89
imp 8252 8282
imp 8283 89
imp 8284 89
all 8285
imp 8286 89
imp 8287 89
all 8288
imp 558 355
imp 4957 8290
all 8291
all 8292
imp 8293 89
imp 7066 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
imp 8299 89
all 8300
imp 8301 89
= 1480 722
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
imp 719 8307
imp 8308 89
imp 8309 355
imp 713 8310
all 8311
all 8312
imp 8313 89
imp 709 8314
imp 8315 89
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
all 8320
imp 8321 89
all 8322
all 8323
spec 745 5 2108
spec 8324 1 8325
spec 743 313 8326
spec 8302 1395 8327
* 542 720
s 8329
+ 8330 1
= 8331 4965
imp 8332 89
all 8333
imp 8334 89
+ 4970 8329
= 17 8336
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
imp 8335 8341
imp 8342 89
imp 8343 89
imp 4960 8344
imp 8345 89
imp 8346 89
imp 804 8347
imp 8348 89
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
* 549 1480
s 8356
+ 8357 1
= 8358 5023
imp 8359 89
all 8360
imp 8361 89
+ 5028 8356
= 17 8363
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
imp 8362 8368
imp 8369 89
imp 8370 89
imp 5020 8371
imp 8372 89
imp 8373 89
imp 804 8374
imp 8375 89
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
= 127 797
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
imp 795 8387
imp 8388 89
= 394 348
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
imp 337 8394
imp 8395 89
= 394 4014
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
imp 4013 8401
imp 8402 89
imp 8396 8403
imp 4957 8404
all 8405
all 8406
= 127 8336
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
imp 8335 8412
imp 8413 89
imp 8414 89
imp 8407 8415
imp 8416 89
imp 8417 89
imp 8389 8418
imp 8419 89
imp 8420 89
all 8421
imp 8422 89
spec 8380 5 2108
spec 8421 1 2108
= 789 4716
imp 8426 89
all 8427
imp 8428 89
* 1 4716
+ 8430 51
= 142 8431
imp 8432 89
all 8433
imp 8434 89
imp 8435 89
imp 8429 8436
imp 8437 89
= 246 891
imp 8439 89
all 8440
imp 8441 89
= 246 2735
imp 8443 89
all 8444
imp 8445 89
= 7 4790
imp 8447 89
all 8448
imp 8449 89
* 1 4790
+ 8451 5
= 394 8452
imp 8453 89
all 8454
imp 8455 89
imp 8456 89
imp 8450 8457
imp 8458 89
= 7 4705
imp 8460 89
all 8461
imp 8462 89
* 1 4705
+ 8464 5
= 127 8465
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
imp 8463 8470
imp 8471 89
imp 8459 8472
imp 8446 8473
spec 8280 0 2108
spec 8474 51 8475
spec 250 394 2108
mp 8442 8476 8477
mp 8438 8478 2108
mp 804 2108 8479
= 5 549
imp 8481 89
* 812 394
s 8483
= 1598 8484
imp 8485 89
all 8486
imp 8487 89
* 1 8484
+ 8489 1596
= 542 8490
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
imp 8488 8495
imp 8496 89
+ 812 1
= 8498 4088
imp 8499 89
all 8500
imp 8501 89
+ 2054 1
= 8503 4953
imp 8504 89
all 8505
imp 8506 89
* 2054 542
s 8508
= 7 8509
imp 8510 89
all 8511
imp 8512 89
* 1 8509
+ 8514 5
= 549 8515
imp 8516 89
all 8517
imp 8518 89
imp 8519 89
imp 8513 8520
imp 8521 89
* 2054 142
s 8523
= 7 8524
imp 8525 89
all 8526
imp 8527 89
* 1 8524
+ 8529 5
= 394 8530
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
imp 8528 8535
imp 8536 89
imp 8522 8537
imp 8507 8538
imp 729 8277
imp 5017 8540
all 8541
spec 8542 6 2108
spec 8539 7911 8543
= 8503 6
imp 8545 89
all 8546
imp 8547 89
imp 2155 8548
spec 190 6 2108
spec 8549 549 8550
mp 1735 8551 2108
mp 8502 8544 8552
= 695 1480
imp 8554 89
all 8555
imp 8556 89
* 313 542
s 8558
= 7 8559
imp 8560 89
all 8561
imp 8562 89
* 1 8559
+ 8564 5
= 549 8565
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
imp 8563 8570
imp 8571 89
= 2982 8509
imp 8573 89
all 8574
imp 8575 89
+ 8514 2980
= 549 8577
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
imp 8576 8582
imp 8583 89
imp 8572 8584
imp 8557 8585
* 812 549
s 8587
= 3039 8588
imp 8589 89
all 8590
imp 8591 89
* 1 8588
+ 8593 3037
= 720 8594
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
imp 8592 8599
imp 8600 89
imp 729 8601
imp 4298 8602
all 8603
spec 8604 5 2108
spec 8586 1 8605
mp 1735 8606 2108
all 8542
imp 5076 1490
all 8609
all 8610
= 695 4953
imp 8612 89
all 8613
imp 8614 89
imp 654 8572
imp 8615 8616
imp 8611 8617
s 2350
= 184 8619
imp 8620 89
all 8621
imp 8622 89
* 183 1480
s 8624
= 7 8625
imp 8626 89
all 8627
imp 8628 89
* 1 8625
+ 8630 5
= 2020 8631
imp 8632 89
all 8633
imp 8634 89
imp 8635 89
imp 8629 8636
imp 8637 89
imp 8638 729
imp 8623 8639
all 8640
all 8641
imp 8277 729
imp 5017 8643
imp 8642 8644
all 8645
* 183 2020
s 8647
= 7 8648
imp 8649 89
all 8650
imp 8651 89
* 1 8648
+ 8653 5
= 2027 8654
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
imp 8652 8659
imp 8660 89
imp 8661 1489
imp 541 8662
all 8663
all 8664
imp 558 1489
imp 1497 8666
imp 8665 8667
all 8668
all 8669
= 2020 551
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
imp 548 8675
imp 8676 89
imp 2652 8677
imp 541 8678
all 8679
all 8680
= 720 673
imp 8682 89
all 8683
imp 8684 89
imp 8685 89
imp 671 8686
imp 8687 89
imp 8688 8638
imp 1497 8689
imp 8681 8690
all 8691
all 8692
all 8693
imp 2599 558
imp 541 8695
all 8696
all 8697
imp 1504 8661
imp 1497 8699
imp 8698 8700
all 8701
all 8702
all 8703
all 8704
= 2407 1482
imp 8706 89
all 8707
imp 8708 89
imp 8709 89
imp 1479 8710
imp 8711 89
imp 8712 558
imp 541 8713
all 8714
all 8715
= 2350 551
imp 8717 89
all 8718
imp 8719 89
imp 8720 89
imp 548 8721
imp 8722 89
imp 1504 8723
imp 1497 8724
imp 8716 8725
all 8726
all 8727
all 8728
all 8729
all 8730
spec 1513 394 2108
spec 8731 142 8732
spec 8705 127 8733
spec 8694 17 8734
spec 8670 2735 8735
spec 8646 5 8736
spec 8618 1 8737
mp 8608 8738 2108
mp 4918 8739 2108
mp 355 8740 2108
mp 8277 8607 8741
mp 8497 8553 8742
intro 8743
= 25 720
imp 8745 89
all 8746
imp 8747 89
imp 1271 2155
imp 136 8749
spec 225 5 2108
spec 8750 549 8751
= 695 6
imp 8753 89
all 8754
imp 8755 89
imp 8756 136
spec 282 5 2108
spec 8757 549 8758
mp 4918 8759 2108
mp 8748 8752 8760
mp 8482 8761 2108
mp 1735 8744 8762
mp 1610 2108 8763
intro 8764
* 17 2020
s 8766
+ 8767 1
s 6
* 8769 142
s 8770
= 8768 8771
imp 8772 89
all 8773
imp 8774 89
* 1 8771
+ 8776 8766
= 394 8777
imp 8778 89
all 8779
imp 8780 89
imp 8781 89
imp 8775 8782
imp 8783 89
subst 1054 5 549 2108 4139
* 5080 142
s 8786
= 2982 8787
imp 8788 89
all 8789
imp 8790 89
* 1 8787
+ 8792 2980
= 394 8793
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
imp 8791 8798
imp 8799 89
* 4088 127
s 8801
= 7 8802
imp 8803 89
all 8804
imp 8805 89
* 1 8802
+ 8807 5
= 142 8808
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
imp 8806 8813
imp 8814 89
= 2930 8802
imp 8816 89
all 8817
imp 8818 89
+ 8807 549
= 142 8820
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
imp 8819 8825
imp 8826 89
* 4953 142
s 8828
= 7972 8829
imp 8830 89
all 8831
imp 8832 89
* 1 8829
+ 8834 720
= 394 8835
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
imp 8833 8840
imp 8841 89
= 7 8829
imp 8843 89
all 8844
imp 8845 89
+ 8834 5
= 394 8847
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
imp 8846 8852
imp 8853 89
= 549 1
imp 8854 8855
imp 8842 8856
* 5013 394
s 8858
= 184 8859
imp 8860 89
all 8861
imp 8862 89
* 1 8859
+ 8864 17
= 542 8865
imp 8866 89
all 8867
imp 8868 89
imp 8869 89
imp 8863 8870
imp 8871 89
= 7 8859
imp 8873 89
all 8874
imp 8875 89
+ 8864 5
= 542 8877
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
imp 8876 8882
imp 8883 89
imp 8884 119
imp 8872 8885
all 8886
= 184 8559
imp 8888 89
all 8889
imp 8890 89
+ 8564 17
= 549 8892
imp 8893 89
all 8894
imp 8895 89
imp 8896 89
imp 8891 8897
imp 8898 89
imp 8572 119
imp 8899 8900
all 8901
all 8902
= 720 492
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
imp 490 8908
imp 8909 89
= 720 647
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
imp 646 8915
imp 8916 89
imp 8917 119
imp 8910 8918
all 8919
all 8920
all 8921
spec 660 127 2108
spec 8922 17 8923
spec 8903 549 8924
spec 8887 542 8925
spec 8857 1 8926
* 4088 394
s 8928
= 2930 8929
imp 8930 89
all 8931
imp 8932 89
* 1 8929
+ 8934 549
= 542 8935
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
imp 8933 8940
imp 8941 89
= 7972 4088
imp 8943 89
all 8944
imp 8945 89
+ 4953 1
= 8947 4953
imp 8948 89
all 8949
imp 8950 89
* 4953 542
s 8952
= 7 8953
imp 8954 89
all 8955
imp 8956 89
* 1 8953
+ 8958 5
= 549 8959
imp 8960 89
all 8961
imp 8962 89
imp 8963 89
imp 8957 8964
imp 8965 89
imp 8966 8854
imp 8951 8967
spec 8542 549 2108
spec 8968 542 8969
spec 107 2735 2108
mp 8946 8970 8971
mp 8942 8972 2108
mp 8827 8927 8973
= 184 455
imp 8975 89
all 8976
imp 8977 89
* 1 455
+ 8979 17
= 394 8980
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
imp 8978 8985
imp 8986 89
subst 8987 5 549 2108 2108
mp 8815 8974 8988
subst 8800 542 1 8989 2108
subst 8784 549 5 8785 8990
mp 1610 2108 8991
intro 8992
mp 8482 8765 8993
intro 8994
dne 8995
intro 8996
intro 8997
gen 8998
gen 8999
mp 4921 2108 9000
mp 8252 9001 2108
intro 9002
mp 8255 8480 9003
intro 9004
mp 8258 8425 9005
intro 9006
mp 8423 8424 9007
intro 9008
intro 9009
mp 8281 2108 2108
intro 9011
intro 9012
mp 8283 2108 9013
intro 9014
dne 9015
mp 8281 9010 9016
intro 9017
mp 8252 2108 2108
intro 9019
intro 9020
mp 8283 2108 9021
intro 9022
dne 9023
mp 8252 9018 9024
intro 9025
mp 8284 9026 2108
mp 8382 2108 9027
intro 9028
gen 9029
mp 8286 2108 9030
intro 9031
dne 9032
mp 8355 2108 9033
intro 9034
gen 9035
mp 8289 8328 9036
intro 9037
dne 9038
intro 9039
mp 709 2108 2108
intro 9041
intro 9042
mp 1519 2108 9043
intro 9044
dne 9045
mp 709 9040 9046
intro 9047
mp 1517 2108 2108
intro 9049
intro 9050
mp 1519 2108 9051
intro 9052
dne 9053
mp 1517 9048 9054
intro 9055
mp 1520 2108 2108
intro 9057
intro 9058
mp 1522 2108 9059
intro 9060
dne 9061
mp 1520 9056 9062
intro 9063
mp 804 2108 2108
intro 9065
intro 9066
mp 1522 2108 9067
intro 9068
dne 9069
mp 804 9064 9070
intro 9071
mp 1523 9072 2108
mp 8264 2108 9073
intro 9074
gen 9075
mp 1525 2108 9076
intro 9077
dne 9078
mp 8237 2108 9079
intro 9080
gen 9081
mp 1528 2108 9082
intro 9083
dne 9084
intro 9085
gen 9086
gen 9087
gen 9088
mp 1560 8210 9089
intro 9090
* 313 549
s 9092
= 7 9093
imp 9094 89
all 9095
imp 9096 89
* 1 9093
+ 9098 5
= 720 9099
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
imp 9097 9104
imp 9105 89
imp 9106 89
all 9107
imp 1489 89
all 9109
imp 9110 89
= 2020 348
imp 9112 89
all 9113
imp 9114 89
imp 9115 89
imp 337 9116
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
all 9121
spec 365 542 2108
spec 9122 394 9123
spec 9111 5 9124
= 184 9093
imp 9126 89
all 9127
imp 9128 89
+ 9098 17
= 720 9130
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
imp 9129 9135
imp 9136 89
* 591 720
s 9138
= 7 9139
imp 9140 89
all 9141
imp 9142 89
* 1 9139
+ 9144 5
= 1480 9145
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
imp 9143 9150
imp 9151 89
= 184 414
imp 9153 89
all 9154
imp 9155 89
* 1 414
+ 9157 17
= 542 9158
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
imp 9156 9163
imp 9164 89
= 7 414
imp 9166 89
all 9167
imp 9168 89
+ 9157 5
= 542 9170
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
imp 9169 9175
imp 9176 89
* 591 542
s 9178
= 184 9179
imp 9180 89
all 9181
imp 9182 89
* 1 9179
+ 9184 17
= 549 9185
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
imp 9183 9190
imp 9191 89
= 7 9179
imp 9193 89
all 9194
imp 9195 89
+ 9184 5
= 549 9197
imp 9198 89
all 9199
imp 9200 89
imp 9201 89
imp 9196 9202
imp 9203 89
imp 9204 119
imp 9192 9205
* 593 549
s 9207
= 184 9208
imp 9209 89
all 9210
imp 9211 89
* 1 9208
+ 9213 17
= 720 9214
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
imp 9212 9219
imp 9220 89
= 7 9208
imp 9222 89
all 9223
imp 9224 89
+ 9213 5
= 720 9226
imp 9227 89
all 9228
imp 9229 89
imp 9230 89
imp 9225 9231
imp 9232 89
imp 9233 119
imp 9221 9234
all 9235
= 184 2038
imp 9237 89
all 9238
imp 9239 89
+ 2043 17
= 1480 9241
imp 9242 89
all 9243
imp 9244 89
imp 9245 89
imp 9240 9246
imp 9247 89
imp 2051 119
imp 9248 9249
all 9250
all 9251
= 2020 492
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
imp 490 9257
imp 9258 89
= 2020 647
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
imp 646 9264
imp 9265 89
imp 9266 119
imp 9259 9267
all 9268
all 9269
all 9270
spec 660 394 2108
spec 9271 142 9272
spec 9252 17 9273
spec 9236 1 9274
spec 9206 5 9275
= 695 142
imp 9277 89
all 9278
imp 9279 89
= 592 394
imp 9281 89
all 9282
imp 9283 89
imp 9152 9204
imp 9284 9285
imp 713 8639
all 9287
spec 9288 17 2108
spec 9286 1 9289
mp 9280 9290 2108
mp 9106 9291 2108
mp 9177 9276 9292
mp 9165 9293 2108
subst 9152 1 5 9294 2108
mp 9137 2108 9295
intro 9296
gen 9297
mp 9108 9125 9298
intro 9299
dne 9300
intro 9301
intro 9302
intro 9303
gen 9304
gen 9305
gen 9306
gen 9307
gen 9308
gen 9309
gen 9310
mp 1514 9091 9311
intro 9312
= 5 51
= 51 5
imp 2454 89
imp 1564 9316
spec 204 51 2108
spec 9317 5 9318
mp 1457 2108 2108
intro 9320
intro 9321
mp 1463 2108 9322
intro 9323
dne 9324
mp 1457 9319 9325
subst 1054 5 51 2108 4139
mp 9315 9326 9327
intro 9328
imp 6313 89
all 9330
imp 9331 89
spec 1417 5 2108
spec 92 5 2108
mp 9332 9333 9334
mp 756 9335 2108
mp 9314 9329 9336
intro 9337
intro 9338
mp 1466 2108 9339
imp 1458 1035
imp 527 9341
all 9342
imp 9343 89
imp 1955 9344
mp 9343 2108 2108
intro 9346
intro 9347
mp 9345 2108 9348
intro 9349
dne 9350
spec 9342 1 9351
mp 446 9352 2108
mp 1458 9353 2108
subst 446 1 17 9354 2108
mp 272 2108 9355
intro 9356
dne 9357
intro 9358
intro 9359
gen 9360
intro 9361
mp 1467 9340 9362
intro 9363
intro 9364
gen 9365
gen 9366
mp 1473 9313 9367
intro 9368
imp 527 1435
spec 9370 1 2108
mp 446 9371 2108
mp 298 9372 2108
intro 9373
intro 9374
gen 9375
intro 9376
gen 9377
gen 9378
mp 1453 9369 9379
intro 9380
* 17 51
spec 53 17 2108
= 59 163
imp 9384 89
all 9385
imp 9386 89
imp 446 784
imp 298 9388
all 9389
imp 9390 89
imp 1422 9391
imp 9392 89
imp 9393 89
imp 97 9394
imp 9395 89
= 55 127
imp 9397 89
all 9398
imp 9399 89
imp 527 784
imp 446 9401
all 9402
imp 9403 89
imp 9400 9404
imp 9405 89
imp 9406 89
imp 1422 9407
imp 9408 89
= 59 161
imp 9410 89
all 9411
imp 9412 89
= 59 1254
imp 9414 89
all 9415
imp 9416 89
= 59 4189
imp 9418 89
all 9419
imp 9420 89
imp 9417 9421
imp 9413 9422
imp 9409 9423
= 55 142
imp 9425 89
all 9426
imp 9427 89
imp 398 784
imp 527 9429
all 9430
imp 9431 89
imp 9428 9432
imp 9433 89
imp 9434 89
imp 9400 9435
imp 9436 89
= 59 9382
imp 9438 89
all 9439
imp 9440 89
imp 1399 9441
imp 1404 9442
imp 9437 9443
all 9444
imp 1380 527
imp 398 9446
all 9447
imp 9448 89
imp 1372 9449
imp 9450 89
imp 9451 89
imp 1376 9452
imp 9453 89
imp 1394 1404
imp 1399 9455
imp 9454 9456
all 9457
all 9458
spec 1411 1 2108
spec 1410 5 9460
spec 9459 51 9461
spec 9445 17 9462
spec 9424 1 9463
spec 1433 1 2108
spec 1432 5 9465
mp 1437 9466 2108
mp 9396 9464 9467
= 5655 70
spec 9385 17 2108
= 1 163
spec 7913 1 7914
refl 70
law 9473
subst 9471 70 5655 9472 9474
mp 9469 9470 9475
intro 9476
mp 9387 9468 9477
mp 1441 9478 2108
subst 756 9382 17 9383 9479
intro 9480
mp 1442 2108 9481
= 70 142
imp 9483 89
all 9484
imp 9485 89
= 70 1158
imp 9487 89
all 9488
imp 9489 89
imp 9486 9490
spec 279 1 2108
spec 278 17 9492
spec 9491 5 9493
mp 446 9494 2108
intro 9495
mp 1443 9482 9496
intro 9497
intro 9498
gen 9499
gen 9500
gen 9501
mp 1450 9381 9502
intro 9503
spec 97 5 2108
mp 1422 2108 9505
spec 97 1 2108
mp 97 2108 9507
spec 1414 1 2108
spec 1413 51 9509
mp 785 9510 9373
intro 9511
intro 9512
gen 9513
mp 1425 9508 9514
intro 9515
mp 1428 9506 9516
intro 9517
intro 9518
gen 9519
gen 9520
mp 1434 9504 9521
intro 9522
subst 1102 5 1 2108 9334
intro 9524
gen 9525
gen 9526
mp 1415 9523 9527
intro 9528
= 59 4689
imp 9530 89
all 9531
imp 9532 89
= 59 1530
imp 9534 89
all 9535
imp 9536 89
= 59 4144
imp 9538 89
all 9539
imp 9540 89
= 59 8211
imp 9542 89
all 9543
imp 9544 89
imp 9545 298
imp 9541 9546
all 9547
imp 9548 89
imp 9537 9549
imp 9550 89
imp 9551 89
imp 9533 9552
imp 9553 89
imp 9554 89
all 9555
= 59 4961
imp 9557 89
all 9558
imp 9559 89
imp 9560 1073
all 9561
imp 9562 89
imp 298 9563
imp 9564 89
imp 9565 89
imp 9541 9566
imp 9567 89
imp 9568 89
all 9569
imp 9570 89
spec 1347 4701 2108
spec 9571 5475 9572
= 70 3717
imp 9574 89
all 9575
imp 9576 89
= 268 1530
imp 9578 89
all 9579
imp 9580 89
= 268 4689
imp 9582 89
all 9583
imp 9584 89
mp 9551 2108 2108
intro 9586
intro 9587
mp 9553 2108 9588
intro 9589
dne 9590
mp 9548 2108 2108
intro 9592
intro 9593
mp 9550 9591 9594
intro 9595
dne 9596
spec 9547 17 9597
= 1390 1390
spec 9583 394 2108
refl 1390
law 9601
mp 9599 9600 9602
intro 9603
mp 9585 9598 9604
= 1395 1395
spec 9579 142 2108
refl 1395
law 9608
mp 9606 9607 9609
intro 9610
mp 9581 9605 9611
* 142 394
= 268 9613
imp 9614 89
all 9615
imp 9616 89
= 70 9613
imp 9618 89
all 9619
imp 9620 89
= 1160 5
imp 9622 89
all 9623
imp 9624 89
imp 1102 9625
imp 1185 9626
imp 756 5748
imp 7422 9628
all 9629
spec 1352 17 2108
spec 9630 5 9631
spec 9627 3717 9632
= 268 8211
imp 9634 89
all 9635
imp 9636 89
= 268 4144
imp 9638 89
all 9639
imp 9640 89
= 59 8238
imp 9642 89
all 9643
imp 9644 89
imp 9645 446
imp 9560 9646
= 70 8211
imp 9648 89
all 9649
imp 9650 89
all 9647
imp 9652 89
imp 9651 9653
= 70 4144
imp 9655 89
all 9656
imp 9657 89
imp 9654 89
imp 9659 89
imp 9658 9660
mp 9659 2108 2108
intro 9662
intro 9663
mp 9661 2108 9664
intro 9665
dne 9666
mp 9652 2108 2108
intro 9668
intro 9669
mp 9654 9667 9670
intro 9671
dne 9672
spec 9647 17 9673
mp 9641 9674 2108
mp 9637 9675 2108
mp 272 9633 9676
* 394 542
= 59 9678
imp 9679 89
all 9680
imp 9681 89
* 4767 1
= 9683 1125
imp 9684 89
all 9685
imp 9686 89
imp 756 9687
* 542 17
* 9689 1
= 9690 4214
imp 9691 89
all 9692
imp 9693 89
imp 756 9694
all 9695
spec 1361 127 2108
spec 9696 1 9697
spec 9688 142 9698
imp 7496 1380
imp 7829 9700
= 1127 542
imp 9702 89
all 9703
imp 9704 89
all 9701
imp 9706 89
imp 9705 9707
= 1127 549
imp 9709 89
all 9710
imp 9711 89
imp 9708 89
imp 9713 89
imp 9712 9714
mp 9713 2108 2108
intro 9716
intro 9717
mp 9715 2108 9718
intro 9719
dne 9720
mp 9706 2108 2108
intro 9722
intro 9723
mp 9708 9721 9724
intro 9725
dne 9726
spec 9701 1 9727
= 6531 4144
imp 9729 89
all 9730
imp 9731 89
imp 1307 89
= 142 0
imp 9734 89
imp 9687 756
imp 9735 9736
= 394 0
imp 9738 89
imp 9694 756
imp 9739 9740
all 9741
spec 1367 127 2108
spec 9742 1 9743
spec 9737 542 9744
mp 9733 9745 2108
= 1 1158
subst 9747 268 5 2108 6154
mp 9658 2108 2108
intro 9749
intro 9750
mp 9661 2108 9751
intro 9752
dne 9753
subst 9560 5 268 9748 9754
mp 9732 9746 9755
mp 7496 9728 9756
= 6531 8211
imp 9758 89
all 9759
imp 9760 89
spec 9737 394 9744
mp 9733 9762 2108
mp 9651 2108 2108
intro 9764
intro 9765
mp 9654 9667 9766
intro 9767
dne 9768
subst 9645 5 268 9748 9769
mp 9761 9763 9770
mp 1380 9757 9771
mp 398 9699 9772
subst 9682 268 5 2108 9773
mp 9621 9677 9774
mp 9617 2108 9775
intro 9776
gen 9777
mp 1101 9612 9778
intro 9779
dne 9780
mp 9577 2108 9781
intro 9782
gen 9783
mp 9556 9573 9784
intro 9785
dne 9786
mp 1404 2108 9787
intro 9788
= 1 1400
= 993 0
subst 1054 5 0 2108 4139
spec 49 17 2108
subst 9791 0 5 9792 9793
refl 7898
law 9795
subst 9790 7898 0 9794 9796
spec 102 1 2108
subst 756 0 7898 9797 9798
mp 1404 2108 9799
intro 9800
mp 762 9789 9801
intro 9802
dne 9803
intro 9804
intro 9805
intro 9806
gen 9807
gen 9808
gen 9809
gen 9810
gen 9811
mp 1412 9529 9812
intro 9813
spec 270 1 2108
= 142 208
imp 9816 89
all 9817
spec 213 127 2108
mp 9733 9819 2108
= 163 17
* 163 208
= 9822 235
* 161 208
= 9824 7852
= 161 127
imp 9825 9826
* 1693 208
= 9828 236
= 1693 5
imp 9829 9830
all 9831
spec 244 163 2108
spec 9832 17 9833
spec 9827 1 9834
* 161 1
= 9836 268
* 161 394
= 9838 1
* 1254 5
* 394 142
* 9841 17
= 9842 1
subst 9843 161 1395 4199 2108
* 5 3717
= 1 9842
* 3717 5
* 9613 17
= 9848 1
* 127 4701
* 142 1390
= 9851 1
* 5475 142
* 1395 1
* 17 1160
= 9854 9855
spec 7906 127 7907
spec 9856 142 9857
* 163 142
= 9838 4037
refl 9859
law 9861
subst 9860 163 5475 5489 9862
= 1 9838
* 142 70
= 9836 9865
spec 6537 5 6538
spec 9866 142 9867
subst 9864 9859 9850 9868 9862
subst 9852 9859 9853 9863 9869
subst 9852 9853 9845 9858 9870
* 127 1158
* 142 4767
= 9873 1160
refl 9872
law 9875
subst 9874 1158 4701 4910 9876
* 9613 1
* 142 1127
= 9878 9879
spec 6537 142 6538
spec 9880 5 9881
subst 9849 9872 9850 9877 9882
subst 9849 9850 9845 9871 9883
= 9842 5655
spec 4197 127 4198
refl 9840
law 9887
subst 9885 1254 3717 9886 9888
subst 9843 9847 9845 9884 9889
subst 9846 9840 9845 9890 9888
subst 9839 9853 9845 9858 9863
subst 9839 9845 9840 9891 9892
subst 9839 9840 1395 9844 9893
subst 9837 142 208 2108 9894
mp 9823 9835 9895
mp 9821 2108 9896
intro 9897
gen 9898
mp 9818 9820 9899
intro 9900
dne 9901
mp 753 9815 9902
intro 9903
mp 272 2108 9904
intro 9905
gen 9906
mp 1357 2108 9907
intro 9908
dne 9909
intro 9910
intro 9911
gen 9912
gen 9913
gen 9914
mp 1368 9814 9915
intro 9916
* 1254 1
= 9918 161
imp 9919 89
all 9920
imp 9921 89
spec 9920 1 2108
= 9840 1
* 142 163
= 9925 1160
refl 7920
law 9927
subst 9926 70 5 2108 9928
* 1 1400
= 1 9925
= 9925 1
* 127 5655
* 142 5475
= 9934 1
* 1 378
* 5 1254
= 9937 59
spec 5487 17 5488
refl 9936
law 9940
subst 9938 378 1400 9939 9941
* 993 17
spec 6521 17 6523
* 268 17
* 1158 127
= 9946 993
refl 9945
law 9948
subst 9947 268 993 6526 9949
= 1 9946
spec 6533 17 6539
subst 9951 9945 9933 9952 9949
subst 9935 9945 9943 9950 9953
subst 9935 9943 9936 9944 9954
subst 9935 9936 9930 9942 9955
subst 9926 70 5655 9472 9928
subst 9932 9933 9930 9956 9957
subst 9931 7920 9930 9958 9928
= 9847 1
* 17 993
= 9850 1
* 5655 127
* 5475 1
* 5 268
= 9964 9965
spec 85 17 6522
spec 9966 127 9967
* 70 127
= 9859 3987
refl 9969
law 9971
subst 9970 70 5655 9472 9972
= 1 9859
spec 7922 1 7923
spec 7905 127 9975
subst 9974 9969 9961 9976 9972
subst 9962 9969 9963 9973 9977
subst 9962 9963 9930 9968 9978
= 9872 268
refl 7901
law 9981
subst 9980 268 993 6526 9982
* 3717 1
* 127 1160
= 9984 9985
spec 7922 127 7923
spec 9986 1 9987
subst 9960 7901 9961 9983 9988
subst 9960 9961 9930 9979 9989
= 9840 64
refl 1354
law 9992
subst 9991 378 1400 9939 9993
subst 9924 7900 9930 9990 9994
subst 9924 9930 7920 9959 9995
subst 9924 7920 163 9929 9996
mp 1355 9923 9997
intro 9998
mp 9922 2108 9999
intro 10000
gen 10001
mp 755 2108 10002
intro 10003
dne 10004
intro 10005
gen 10006
gen 10007
gen 10008
mp 1362 9917 10009
intro 10010
= 1160 17
imp 10012 89
all 10013
imp 10014 89
= 1127 127
imp 10016 89
all 10017
imp 10018 89
= 6532 17
spec 10017 59 2108
* 394 69
= 10022 1
* 4767 5
= 10024 1
= 10024 64
refl 6531
law 10027
subst 10026 1158 127 2108 10028
subst 10025 268 17 2108 10029
= 1 10024
* 394 70
= 9683 10032
* 4214 1
* 542 59
= 10034 10035
all 10036
spec 86 142 2108
spec 10037 5 10038
spec 10033 1 10039
subst 10031 6531 6532 10040 10028
subst 10023 6531 17 10030 10041
mp 10020 10021 10042
intro 10043
mp 10019 2108 10044
intro 10045
gen 10046
mp 271 2108 10047
intro 10048
dne 10049
mp 10015 2108 10050
intro 10051
gen 10052
mp 271 2108 10053
intro 10054
dne 10055
intro 10056
intro 10057
gen 10058
gen 10059
gen 10060
mp 1353 10011 10061
intro 10062
imp 398 1073
all 10064
imp 10065 89
imp 298 10066
imp 10067 89
imp 10068 89
imp 527 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
imp 3486 10074
= 25 142
imp 10076 89
all 10077
imp 10078 89
imp 10079 1342
all 10080
spec 1345 5 2108
spec 10081 5 10082
spec 10075 1 10083
mp 3476 10084 4902
gen 10085
gen 10086
mp 1348 10063 10087
intro 10088
= 25 313
imp 10090 89
all 10091
imp 10092 89
imp 10093 1342
all 10094
all 10095
imp 1345 10096
all 10097
= 25 0
imp 10099 89
all 10100
imp 10101 89
imp 10102 1342
all 10103
all 10104
ind 1345
imp 446 1010
all 10107
imp 10108 89
imp 92 10109
imp 10110 89
imp 10111 89
imp 298 10112
imp 10113 89
spec 1340 1 2108
imp 446 446
imp 298 10116
all 10117
imp 10118 89
imp 9332 10119
imp 10120 89
imp 10121 89
imp 756 10122
imp 10123 89
spec 1008 5 2108
mp 10102 10125 2108
subst 1054 5 0 10126 4139
spec 1018 1 2108
subst 10124 0 5 10127 10128
mp 10114 10115 10129
intro 10130
intro 10131
gen 10132
gen 10133
mp 10105 10106 10134
imp 1034 1565
= 1037 17
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
imp 453 10141
imp 10142 89
imp 523 10143
imp 10144 89
imp 10136 10145
imp 10146 89
imp 10147 89
all 10148
spec 1071 1 2108
spec 1070 5 10150
imp 1333 89
all 10152
imp 10153 89
imp 1211 89
all 10155
= 25 394
imp 10157 89
all 10158
imp 10159 89
imp 10160 1342
imp 7608 1342
all 10162
spec 10163 1 2108
spec 10161 17 10164
= 7 591
imp 10166 89
all 10167
imp 10168 89
spec 282 1 2108
spec 281 127 10170
= 128 591
imp 10172 89
all 10173
imp 10174 89
imp 665 201
imp 1313 10176
imp 123 2155
imp 2620 10178
all 10179
spec 140 208 2108
spec 10180 17 10181
spec 10177 313 10182
mp 10144 2108 2108
intro 10184
intro 10185
mp 10146 2108 10186
intro 10187
dne 10188
= 0 17
imp 10190 89
= 2 127
imp 10192 89
all 10193
imp 10194 89
imp 5378 259
imp 112 10196
spec 225 0 2108
spec 10197 17 10198
spec 112 17 2108
mp 10195 10199 10200
refl 0
law 10202
subst 206 0 17 2108 10203
mp 1034 2108 10204
intro 10205
mp 10191 10201 10206
mp 523 10189 10207
mp 453 2108 2108
intro 10209
intro 10210
mp 10142 10208 10211
intro 10212
dne 10213
mp 453 10183 10214
mp 10175 10215 2108
mp 10169 10171 10216
mp 393 10165 10217
imp 1380 1195
all 10219
imp 10220 89
imp 527 10221
imp 10222 89
imp 10223 89
imp 398 10224
imp 10225 89
imp 10226 89
all 10227
imp 10228 89
spec 10227 1 2108
= 17 127
imp 9734 10231
+ 1127 127
= 10233 142
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
imp 1253 10238
imp 10239 89
imp 1808 10240
imp 10241 89
imp 10232 10242
imp 10243 89
imp 1380 298
imp 527 10245
all 10246
imp 10247 89
imp 398 10248
imp 10249 89
imp 10250 89
imp 446 10251
imp 10252 89
imp 10253 10226
imp 10244 10254
= 5 142
imp 9738 10256
+ 4215 17
= 10258 394
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
imp 713 10263
imp 10264 89
imp 4952 10265
imp 10266 89
imp 10257 10267
imp 10268 89
imp 7496 298
imp 446 10270
all 10271
imp 10272 89
imp 1380 10273
imp 10274 89
imp 10275 89
imp 298 10276
imp 10277 89
imp 7496 10245
all 10279
imp 10280 89
imp 398 10281
imp 10282 89
imp 10283 89
imp 1380 10284
imp 10285 89
imp 10278 10286
imp 10269 10287
all 10288
imp 7819 1308
* 549 1
+ 10291 17
= 10292 127
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
imp 946 10297
imp 10298 89
imp 5012 10299
imp 10300 89
imp 10290 10301
imp 10302 89
imp 7829 298
imp 446 10304
all 10305
imp 10306 89
imp 7496 10307
imp 10308 89
imp 10309 89
imp 298 10310
imp 10311 89
imp 7829 1082
all 10313
imp 10314 89
imp 446 10315
imp 10316 89
imp 10317 89
imp 7496 10318
imp 10319 89
imp 10312 10320
imp 10303 10321
all 10322
all 10323
spec 1338 127 2108
spec 10324 17 10325
spec 10289 5 10326
spec 10255 1 10327
mp 1325 10328 2108
mp 1211 10329 2108
mp 1333 10230 10330
intro 10331
mp 10229 2108 10332
intro 10333
gen 10334
mp 10156 10218 10335
intro 10336
dne 10337
mp 10154 2108 10338
intro 10339
gen 10340
mp 10149 10151 10341
intro 10342
dne 10343
mp 1342 2108 10344
intro 10345
subst 10124 0 5 9792 10128
mp 10114 10115 10347
intro 10348
mp 1342 2108 10349
intro 10350
mp 762 10346 10351
intro 10352
dne 10353
intro 10354
gen 10355
gen 10356
intro 10357
gen 10358
mp 10098 10135 10359
mp 1346 10089 10360
intro 10361
imp 398 10245
all 10363
imp 10364 89
imp 398 10365
imp 10366 89
imp 10367 89
imp 527 10368
imp 10369 89
imp 10370 10226
imp 1380 1073
all 10372
imp 10373 89
imp 298 10374
imp 10375 89
imp 10376 89
imp 398 10377
imp 10378 89
imp 446 10245
all 10380
imp 10381 89
imp 398 10382
imp 10383 89
imp 10384 89
imp 298 10385
imp 10386 89
imp 10379 10387
all 10388
spec 1093 17 2108
spec 10389 127 10390
spec 10371 1 10391
+ 142 1127
= 1136 10393
imp 10394 89
all 10395
imp 10396 89
imp 10397 89
all 10398
imp 10399 89
+ 142 4214
+ 394 4215
= 10401 10402
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
all 10407
imp 10408 89
imp 10253 10370
imp 10409 10410
+ 394 4821
+ 127 10291
= 10412 10413
imp 10414 89
all 10415
imp 10416 89
imp 10417 89
all 10418
imp 10419 89
imp 398 10270
all 10421
imp 10422 89
imp 1380 10423
imp 10424 89
imp 10425 89
imp 527 10426
imp 10427 89
imp 10428 10278
imp 10420 10429
all 10430
* 720 5
+ 142 10432
+ 127 7933
= 10433 10434
imp 10435 89
all 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 527 10304
all 10442
imp 10443 89
imp 7496 10444
imp 10445 89
imp 10446 89
imp 446 10447
imp 10448 89
imp 10449 10312
imp 10441 10450
all 10451
all 10452
spec 1216 127 2108
spec 10453 5 10454
spec 10431 17 10455
spec 10411 1 10456
imp 9734 1035
+ 1127 5
= 10459 142
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
imp 1263 10464
imp 10465 89
imp 1808 10466
imp 10467 89
imp 10458 10468
imp 10469 89
+ 17 4214
= 10471 10402
imp 10472 89
all 10473
imp 10474 89
imp 10475 89
all 10476
imp 10477 89
imp 10470 10478
imp 761 3084
= 1056 394
imp 10481 89
all 10482
imp 10483 89
imp 10484 89
imp 409 10485
imp 10486 89
imp 255 10487
imp 10488 89
imp 10480 10489
imp 10490 89
+ 542 268
= 1113 10492
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
imp 10491 10499
all 10500
spec 1305 17 2108
spec 10501 127 10502
spec 10479 5 10503
mp 1325 10504 2108
mp 10400 10457 10505
mp 1211 10506 2108
mp 1203 10392 10507
intro 10508
intro 10509
gen 10510
gen 10511
gen 10512
gen 10513
mp 1339 10362 10514
intro 10515
imp 1034 206
+ 163 1
= 10518 142
imp 10519 89
imp 1222 10520
imp 10521 89
imp 10522 89
all 10523
imp 10524 89
imp 523 10525
imp 10526 89
imp 10517 10527
imp 10528 89
imp 10529 89
all 10530
= 1020 394
imp 10532 89
imp 453 10533
imp 10534 89
imp 10535 89
all 10536
imp 10537 89
imp 255 10538
imp 10539 89
imp 1240 10540
imp 10541 89
imp 10542 89
all 10543
imp 10544 89
spec 1248 17 2108
spec 10545 5 10546
+ 394 1160
= 1159 10548
imp 10549 89
all 10550
imp 10551 89
imp 10552 89
all 10553
imp 10554 89
spec 10553 1 2108
+ 5 70
+ 127 3915
= 10557 10558
spec 1297 0 2108
= 1113 1
+ 163 17
= 10562 1
+ 142 3916
= 1 10564
= 10564 1
= 10564 143
refl 10558
law 10568
subst 10567 3915 0 3919 10569
subst 10566 4236 127 5669 10570
subst 10565 10558 127 10571 10569
= 5 127
imp 1034 10573
+ 268 17
= 10575 142
imp 10576 89
all 10577
imp 10578 89
imp 10579 89
imp 1497 10580
imp 10581 89
imp 523 10582
imp 10583 89
imp 10574 10584
imp 10585 89
imp 1307 761
= 162 394
imp 10588 89
imp 1263 10589
imp 10590 89
imp 10591 89
all 10592
imp 10593 89
imp 389 10594
imp 10595 89
imp 10587 10596
imp 10597 89
imp 1307 3084
+ 1160 5
= 10600 394
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
imp 1222 10605
imp 10606 89
imp 389 10607
imp 10608 89
imp 10599 10609
imp 10610 89
imp 10611 10519
imp 10598 10612
imp 9734 761
= 7 542
imp 10615 89
all 10616
imp 10617 89
= 4768 542
imp 10619 89
imp 10618 10620
imp 10621 89
imp 10622 89
all 10623
imp 10624 89
imp 1808 10625
imp 10626 89
imp 10614 10627
imp 10628 89
imp 9734 7524
= 10459 542
imp 10631 89
all 10632
imp 10633 89
imp 10634 89
imp 1263 10635
imp 10636 89
imp 1808 10637
imp 10638 89
imp 10630 10639
imp 10640 89
imp 10641 1265
imp 10629 10642
all 10643
= 1223 549
imp 10645 89
imp 1222 10646
imp 10647 89
imp 10648 89
all 10649
imp 10650 89
imp 523 10651
imp 10652 89
imp 1218 10653
imp 10654 89
imp 1034 7531
= 1037 549
imp 10657 89
all 10658
imp 10659 89
imp 10660 89
imp 453 10661
imp 10662 89
imp 523 10663
imp 10664 89
imp 10656 10665
imp 10666 89
= 1020 542
imp 10667 10668
imp 10655 10669
all 10670
all 10671
spec 1293 127 2108
spec 10672 17 10673
spec 10644 1 10674
spec 10613 5 10675
mp 10529 10676 2108
mp 10586 10677 2108
subst 10563 127 10558 10572 10678
+ 5655 5
= 1 10562
= 10562 42
refl 1056
law 10683
subst 10682 70 5655 9472 10684
subst 10681 1056 10680 10685 10684
+ 5 5655
spec 4736 5655 4737
= 1113 25
refl 10557
law 10690
subst 10689 70 5655 9472 10691
subst 10561 10687 10680 10688 10692
subst 10561 10680 1056 10686 10693
subst 10561 1056 10558 10679 10694
mp 10559 10560 10695
intro 10696
mp 1299 10556 10697
intro 10698
mp 10555 2108 10699
intro 10700
gen 10701
mp 10531 10547 10702
intro 10703
dne 10704
intro 10705
gen 10706
gen 10707
gen 10708
mp 1306 10516 10709
intro 10710
imp 1307 1034
+ 1254 1
= 10713 394
imp 10714 89
imp 1263 10715
imp 10716 89
imp 10717 89
all 10718
imp 10719 89
imp 389 10720
imp 10721 89
imp 10712 10722
imp 10723 89
imp 10611 1227
imp 10724 10725
imp 389 10726
imp 10641 1268
imp 10629 10728
imp 1808 10729
all 10730
imp 10668 89
imp 453 10732
imp 10733 89
imp 10667 10734
imp 10655 10735
imp 523 10736
all 10737
all 10738
spec 1287 127 2108
spec 10739 17 10740
spec 10731 5 10741
spec 10727 1 10742
mp 523 10743 10207
mp 1234 10744 2108
mp 1048 10745 2108
mp 1021 2108 2108
intro 10747
intro 10748
mp 1023 10746 10749
intro 10750
dne 10751
mp 1021 2108 10752
intro 10753
= 475 1
mp 1036 2108 2108
intro 10756
intro 10757
mp 1047 2108 10758
intro 10759
dne 10760
mp 1034 10761 2108
spec 3 1 2108
= 475 13
= 378 1
* 0 5
spec 49 5 2108
= 378 5655
refl 69
law 10769
subst 10768 17 0 2108 10770
subst 10765 10766 0 10767 10771
refl 1020
law 10773
subst 10764 69 0 10772 10774
subst 10755 2 1 10763 10775
subst 10755 1 127 10762 10776
mp 1021 2108 10777
intro 10778
mp 1363 10754 10779
intro 10780
dne 10781
intro 10782
intro 10783
gen 10784
gen 10785
gen 10786
gen 10787
mp 1294 10711 10788
intro 10789
mp 1231 2108 2108
intro 10791
intro 10792
mp 1233 2108 10793
intro 10794
dne 10795
mp 523 10796 2108
= 475 142
imp 10798 89
imp 1313 10799
imp 10800 89
= 1314 394
imp 10802 89
all 10803
imp 10804 89
imp 10805 89
imp 1313 10806
imp 10807 89
imp 1253 10803
imp 10809 89
+ 9841 1
= 10811 542
imp 10812 89
imp 10618 10813
imp 10814 89
imp 1308 89
imp 2732 10816
+ 1254 5
= 10818 394
imp 10819 89
imp 541 10820
imp 10821 89
= 695 542
imp 10823 89
all 10824
imp 10825 89
+ 9841 17
= 10827 542
imp 10828 89
imp 10826 10829
imp 10830 89
+ 1125 1
= 10832 542
imp 10833 89
imp 10618 10834
imp 10835 89
= 142 5
imp 10837 1271
imp 10838 89
imp 10836 10839
imp 10831 10840
= 592 549
imp 10842 89
all 10843
imp 10844 89
* 542 394
+ 10846 127
= 10847 549
imp 10848 89
imp 10845 10849
imp 10850 89
= 7 549
imp 10852 89
all 10853
imp 10854 89
+ 4214 1
= 10856 549
imp 10857 89
imp 10855 10858
imp 10859 89
= 394 5
imp 2732 89
imp 10861 10862
imp 10863 89
imp 10860 10864
imp 10851 10865
all 10866
= 695 720
imp 10868 89
all 10869
imp 10870 89
* 549 542
+ 10872 17
= 10873 720
imp 10874 89
imp 10871 10875
imp 10876 89
= 7 720
imp 10878 89
all 10879
imp 10880 89
+ 4821 1
= 10882 720
imp 10883 89
imp 10881 10884
imp 10885 89
= 542 5
imp 10887 1271
imp 10888 89
imp 10886 10889
imp 10877 10890
all 10891
all 10892
+ 5980 17
= 10894 1480
imp 10895 89
imp 8557 10896
imp 10897 89
= 7 1480
imp 10899 89
all 10900
imp 10901 89
+ 10432 1
= 10903 1480
imp 10904 89
imp 10902 10905
imp 10906 89
imp 10907 1273
imp 10898 10908
all 10909
all 10910
all 10911
= 1255 2020
imp 10913 89
imp 1253 10914
imp 10915 89
= 1264 2020
imp 10917 89
imp 1263 10918
imp 10919 89
imp 10920 1273
imp 10916 10921
all 10922
all 10923
all 10924
all 10925
spec 1280 394 2108
spec 10926 142 10927
spec 10912 127 10928
spec 10893 5 10929
spec 10867 1 10930
spec 10841 17 10931
mp 10822 10932 2108
mp 10810 10933 2108
mp 1308 2108 2108
intro 10935
intro 10936
mp 10817 10934 10937
intro 10938
dne 10939
subst 10815 5 17 10940 2108
intro 10941
mp 1253 2108 2108
mp 10802 10943 2108
intro 10944
mp 10810 10942 10945
mp 1259 2108 10946
intro 10947
gen 10948
mp 10804 2108 10949
intro 10950
dne 10951
intro 10952
mp 10805 2108 2108
intro 10954
intro 10955
mp 10807 2108 10956
intro 10957
dne 10958
mp 10805 10953 10959
intro 10960
mp 1313 2108 2108
intro 10962
intro 10963
mp 10807 2108 10964
intro 10965
dne 10966
mp 1313 10961 10967
intro 10968
imp 1307 10256
imp 389 10808
imp 10971 89
imp 10970 10972
mp 10971 2108 2108
intro 10974
intro 10975
mp 10973 2108 10976
intro 10977
dne 10978
mp 389 10979 2108
mp 10808 10969 10980
intro 10981
mp 1224 2108 2108
intro 10983
intro 10984
mp 1226 2108 10985
intro 10986
dne 10987
mp 1224 10982 10988
intro 10989
mp 1222 2108 2108
intro 10991
intro 10992
mp 1226 2108 10993
intro 10994
dne 10995
mp 1222 10990 10996
intro 10997
mp 1227 10998 2108
mp 10801 2108 10999
intro 11000
gen 11001
mp 1229 10797 11002
intro 11003
dne 11004
intro 11005
intro 11006
intro 11007
gen 11008
gen 11009
gen 11010
gen 11011
mp 1288 10790 11012
intro 11013
= 394 208
imp 11015 89
all 11016
spec 367 142 2108
= 246 313
imp 11019 89
all 11020
imp 11021 89
= 246 591
imp 11023 89
all 11024
imp 11025 89
imp 2288 259
imp 11026 11027
spec 2448 183 2449
spec 11028 142 11029
imp 112 250
spec 190 0 2108
spec 11031 17 11032
mp 10195 11033 10200
mp 11022 11030 11034
intro 10943
intro 11036
mp 1258 2108 11037
intro 11038
dne 11039
mp 1253 11035 11040
mp 1808 11018 11041
= 142 17
imp 1269 89
imp 11043 11044
imp 11045 89
= 592 6
imp 11047 89
all 11048
imp 11049 89
* 208 142
+ 11051 127
= 11052 542
imp 11053 89
imp 11050 11054
imp 11055 89
* 208 17
+ 11057 5
= 11058 542
imp 11059 89
imp 188 11060
imp 11061 89
= 128 394
imp 11063 89
all 11064
imp 11065 89
= 2117 127
imp 11067 89
all 11068
imp 11069 89
= 394 1
imp 7435 11071
imp 3312 11072
spec 229 142 2108
spec 11073 17 11074
= 695 183
imp 11076 89
all 11077
imp 11078 89
* 6 127
+ 11080 17
= 11081 549
+ 58 142
= 11083 549
imp 11084 393
imp 11082 11085
imp 11079 11086
= 592 313
imp 11088 89
all 11089
imp 11090 89
* 183 5
+ 11092 127
= 11093 720
* 183 1
+ 11095 394
= 11096 720
imp 11097 219
imp 11094 11098
imp 11091 11099
all 11100
= 2670 591
imp 11102 89
all 11103
imp 11104 89
+ 1615 142
= 11106 1480
= 617 1480
imp 11108 219
imp 11107 11109
imp 11105 11110
all 11111
all 11112
= 599 2020
= 602 2020
imp 11115 219
imp 11114 11116
imp 597 11117
all 11118
all 11119
all 11120
= 599 2027
= 602 2027
imp 11123 219
imp 11122 11124
imp 597 11125
all 11126
all 11127
all 11128
all 11129
spec 611 542 2108
spec 11130 1 11131
spec 11121 5 11132
spec 11113 127 11133
spec 11101 17 11134
spec 11087 142 11135
mp 188 11136 2108
mp 11059 11137 2108
mp 11053 11138 2108
mp 11070 11075 11139
= 2670 183
imp 11141 89
all 11142
imp 11143 89
* 6 394
+ 11145 142
= 11146 549
+ 58 17
= 11148 549
imp 11149 7435
imp 11147 11150
imp 11144 11151
= 2860 313
imp 11153 89
all 11154
imp 11155 89
+ 11092 394
= 11157 720
+ 11095 127
= 11159 720
imp 11160 219
imp 11158 11161
imp 11156 11162
all 11163
= 2930 591
imp 11165 89
all 11166
imp 11167 89
+ 1615 542
= 11169 1480
imp 11170 11109
imp 11168 11171
all 11172
all 11173
spec 11121 127 11132
spec 11174 5 11175
spec 11164 142 11176
spec 11152 17 11177
mp 11050 11178 2108
mp 11053 11179 2108
mp 11059 11180 2108
mp 11066 11140 11181
mp 11043 2108 11182
+ 11051 5
= 11052 11184
= 5658 42
imp 11186 11043
= 4185 13
imp 11188 10861
all 11189
spec 46 127 2108
spec 11190 5 11191
spec 11187 11051 11192
= 11146 1
= 11081 11148
refl 142
law 11196
subst 7524 142 17 11182 11197
refl 11058
law 11199
subst 11195 17 142 11198 11200
= 1 11081
subst 11202 11058 542 2108 11200
subst 8855 11058 11184 11201 11203
subst 11194 542 11184 11204 2108
mp 11185 11193 11205
mp 1269 11183 11206
intro 11207
intro 11208
mp 11059 2108 2108
intro 11210
intro 11211
mp 11061 2108 11212
intro 11213
dne 11214
mp 11059 11209 11215
intro 11216
mp 188 2108 2108
intro 11218
intro 11219
mp 11061 2108 11220
intro 11221
dne 11222
mp 188 11217 11223
intro 11224
+ 993 17
= 11226 549
imp 11227 89
imp 2155 11228
imp 11229 89
subst 11230 394 208 2108 2108
mp 11062 11225 11231
intro 11232
mp 11053 2108 2108
intro 11234
intro 11235
mp 11055 2108 11236
intro 11237
dne 11238
mp 11053 11233 11239
intro 11240
mp 11050 2108 2108
intro 11242
intro 11243
mp 11055 2108 11244
intro 11245
dne 11246
mp 11050 11241 11247
intro 11248
+ 4037 142
= 11250 549
imp 11251 89
imp 2674 11252
imp 11253 89
subst 11254 394 208 2108 2108
mp 11056 11249 11255
mp 11046 2108 11256
intro 11257
gen 11258
mp 11017 11042 11259
intro 11260
dne 11261
intro 11262
intro 11263
gen 11264
gen 11265
gen 11266
gen 11267
gen 11268
gen 11269
mp 1281 11014 11270
intro 11271
= 1020 142
imp 11273 89
imp 453 11274
imp 11275 89
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
all 11280
imp 11281 89
imp 259 11282
spec 1032 5 2108
spec 11283 1 11284
spec 10197 1 10198
spec 112 1 2108
mp 112 11286 11287
subst 206 0 1 2108 10203
mp 206 2108 11289
intro 11290
mp 5378 11288 11291
mp 259 11285 11292
imp 10531 89
imp 1307 206
imp 1268 89
all 11296
imp 11297 89
imp 389 11298
imp 11299 89
imp 11295 11300
imp 11301 89
imp 11302 89
all 11303
imp 11304 89
spec 11303 5 2108
imp 1227 10724
imp 1268 10629
all 11308
imp 10734 10655
all 11310
all 11311
spec 1238 127 2108
spec 11312 17 11313
spec 11309 5 11314
spec 11307 1 11315
mp 1024 11316 2108
mp 1234 11306 11317
intro 11318
mp 11305 2108 11319
intro 11320
gen 11321
mp 1026 2108 11322
intro 11323
dne 11324
mp 11294 2108 11325
intro 11326
gen 11327
mp 1029 11293 11328
intro 11329
dne 11330
mp 1247 2108 11331
intro 11332
= 0 0
imp 206 11334
* 5 0
+ 11336 1
= 11337 17
imp 11338 89
imp 409 11339
imp 11340 89
imp 11341 89
all 11342
imp 11343 89
imp 259 11344
imp 11345 89
imp 11335 11346
imp 11347 89
spec 1245 0 2108
intro 10203
mp 11335 2108 11350
mp 259 5381 2108
mp 5377 11352 5388
intro 11353
dne 11354
intro 11355
mp 11345 11351 11356
intro 11357
mp 11348 11349 11358
intro 11359
mp 1247 2108 11360
intro 11361
mp 207 11333 11362
intro 11363
dne 11364
gen 11365
gen 11366
mp 1249 11272 11367
intro 11368
spec 5379 17 5380
= 246 183
imp 11371 89
all 11372
imp 11373 89
imp 201 259
imp 11374 11375
spec 2448 208 2449
spec 11376 17 11377
spec 11031 1 11032
mp 112 11379 11287
mp 250 11378 11380
mp 1023 2108 10211
intro 11382
dne 11383
mp 453 11381 11384
mp 523 11370 11385
subst 1035 17 0 2108 3077
mp 10190 11386 11387
intro 11388
dne 11389
intro 11390
mp 1218 2108 11391
spec 1228 1 2108
mp 1024 11393 2108
intro 11394
intro 11395
mp 1231 11392 11396
intro 11397
intro 11398
gen 11399
gen 11400
gen 11401
gen 11402
mp 1239 11369 11403
intro 11404
+ 127 69
+ 0 70
= 11406 11407
imp 11408 89
all 11409
imp 11410 89
imp 11411 89
all 11412
imp 11413 89
spec 1123 1 2108
spec 1122 5 11415
+ 142 69
= 11417 11407
imp 11418 89
all 11419
imp 11420 89
imp 11421 89
all 11422
imp 11423 89
+ 142 70
= 11406 11425
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
all 11430
imp 11431 89
+ 142 163
+ 394 268
= 11433 11434
imp 11435 89
all 11436
imp 11437 89
imp 11438 89
all 11439
imp 11440 89
+ 394 163
+ 17 268
= 11442 11443
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
= 11433 11443
imp 11451 89
all 11452
imp 11453 89
imp 11454 89
all 11455
imp 11456 89
imp 11450 11457
imp 11441 11458
+ 394 1158
= 11460 1170
imp 11461 89
all 11462
imp 11463 89
imp 11464 89
all 11465
imp 11466 89
= 11460 1161
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
all 11472
imp 11473 89
imp 1168 11474
imp 11467 11475
all 11476
spec 1156 1 2108
spec 1155 5 11478
spec 11477 17 11479
spec 11459 0 11480
+ 127 70
= 11417 11482
imp 11483 89
all 11484
imp 11485 89
imp 11486 89
all 11487
imp 11488 89
= 1113 11434
imp 11490 89
all 11491
imp 11492 89
imp 11493 89
all 11494
imp 11495 89
imp 11450 11496
spec 1180 1 2108
spec 1179 17 11498
spec 11497 5 11499
= 70 394
imp 11501 89
all 11502
imp 11503 89
+ 394 4214
+ 17 4215
= 11505 11506
imp 11507 89
all 11508
imp 11509 89
imp 11510 89
all 11511
imp 11512 89
imp 11513 11450
imp 11504 11514
= 268 542
imp 11516 89
all 11517
imp 11518 89
+ 127 4821
+ 17 10291
= 11520 11521
imp 11522 89
all 11523
imp 11524 89
imp 11525 89
all 11526
imp 11527 89
imp 11528 1168
imp 11519 11529
all 11530
spec 1190 1 2108
spec 1189 127 11532
spec 11531 17 11533
spec 11515 5 11534
mp 1200 2108 2108
intro 11536
intro 11537
mp 1202 2108 11538
intro 11539
dne 11540
mp 527 2108 2108
intro 11542
intro 11543
mp 1199 11541 11544
intro 11545
dne 11546
mp 527 11535 11547
mp 1135 11548 2108
mp 11489 11500 11549
mp 11432 11481 11550
spec 1193 1 2108
spec 1192 17 11552
mp 446 2108 2108
intro 11554
intro 11555
mp 1202 2108 11556
intro 11557
dne 11558
mp 446 11553 11559
mp 11424 11551 11560
mp 11414 11416 11561
mp 298 2108 11562
mp 527 2108 11547
imp 1380 446
imp 398 11565
all 11566
imp 11567 89
imp 11504 11568
imp 11569 89
imp 11570 89
imp 9486 11571
mp 11570 2108 2108
intro 11573
intro 11574
mp 11572 2108 11575
intro 11576
dne 11577
mp 11567 2108 2108
intro 11579
intro 11580
mp 11569 11578 11581
intro 11582
dne 11583
spec 11566 1 11584
+ 394 69
= 11586 11407
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
all 11591
imp 11592 89
spec 1122 127 11415
= 11586 11425
imp 11595 89
all 11596
imp 11597 89
imp 11598 89
all 11599
imp 11600 89
+ 542 163
= 11602 11434
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
all 11607
imp 11608 89
= 11602 11443
imp 11610 89
all 11611
imp 11612 89
imp 11613 89
all 11614
imp 11615 89
imp 11450 11616
imp 11609 11617
+ 549 1158
= 11619 1170
imp 11620 89
all 11621
imp 11622 89
imp 11623 89
all 11624
imp 11625 89
= 11619 1161
imp 11627 89
all 11628
imp 11629 89
imp 11630 89
all 11631
imp 11632 89
imp 1168 11633
imp 11626 11634
all 11635
spec 1155 127 11478
spec 11636 17 11637
spec 11618 0 11638
+ 394 70
= 11417 11640
imp 11641 89
all 11642
imp 11643 89
imp 11644 89
all 11645
imp 11646 89
spec 11497 127 11499
= 70 542
imp 11649 89
all 11650
imp 11651 89
= 10412 11521
imp 11653 89
all 11654
imp 11655 89
imp 11656 89
all 11657
imp 11658 89
imp 11659 11450
imp 11652 11660
= 268 549
imp 11662 89
all 11663
imp 11664 89
+ 127 10432
+ 17 7933
= 11666 11667
imp 11668 89
all 11669
imp 11670 89
imp 11671 89
all 11672
imp 11673 89
imp 11674 1168
imp 11665 11675
all 11676
spec 1189 142 11532
spec 11677 17 11678
spec 11661 127 11679
mp 398 11680 2108
+ 142 4215
= 11505 11682
imp 11683 89
all 11684
imp 11685 89
imp 11686 89
all 11687
imp 11688 89
+ 542 4821
= 11690 11521
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
+ 17 4821
+ 542 10291
= 11698 11699
imp 11700 89
all 11701
imp 11702 89
imp 11703 89
all 11704
imp 11705 89
imp 11697 11706
+ 17 10432
= 11708 10434
imp 11709 89
all 11710
imp 11711 89
imp 11712 89
all 11713
imp 11714 89
imp 11674 11715
all 11716
spec 1180 142 2108
spec 11717 127 11718
spec 11707 17 11719
mp 11689 11720 2108
mp 10409 11681 11721
mp 11647 11648 11722
mp 11601 11639 11723
mp 446 11553 2108
mp 11424 11724 11725
mp 11593 11594 11726
mp 527 11585 11727
mp 398 11728 2108
intro 11729
intro 11730
gen 11731
mp 1205 11564 11732
intro 11733
mp 1208 11563 11734
intro 11735
intro 11736
intro 11737
gen 11738
gen 11739
gen 11740
gen 11741
mp 1217 11405 11742
intro 11743
+ 0 1160
= 1159 11745
imp 11746 89
all 11747
imp 11748 89
imp 11749 89
all 11750
imp 11751 89
+ 17 3916
= 11753 1114
imp 11754 89
all 11755
imp 11756 89
spec 11750 0 2108
+ 5 3915
= 11759 11407
spec 11755 1 2108
= 11753 1
= 163 1
+ 0 163
= 1 11764
= 11764 1
+ 0 5655
spec 3 5655 2108
= 11764 2
refl 11407
law 11770
subst 11769 70 5655 9472 11771
subst 11766 11767 5655 11768 11772
subst 11765 11407 5655 11773 11771
subst 11763 5655 11407 11774 9472
subst 9471 70 5 2108 9474
subst 1270 70 11407 11775 11776
= 11753 25
refl 11759
law 11779
subst 11778 3915 0 3919 11780
subst 11762 4741 5 4745 11781
subst 11762 5 11407 11777 11782
mp 11760 11761 11783
intro 11784
mp 11757 11758 11785
intro 11786
mp 11752 2108 11787
intro 11788
gen 11789
mp 755 2108 11790
intro 11791
dne 11792
intro 11793
gen 11794
gen 11795
mp 1194 11744 11796
intro 11797
+ 127 4215
= 10401 11799
imp 11800 89
all 11801
imp 11802 89
imp 11803 89
all 11804
imp 11805 89
+ 142 10291
= 10412 11807
imp 11808 89
all 11809
imp 11810 89
imp 11811 89
all 11812
imp 11813 89
+ 542 10432
+ 394 7933
= 11815 11816
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
all 11821
imp 11822 89
* 549 378
+ 394 11824
= 11825 11807
imp 11826 89
all 11827
imp 11828 89
spec 11821 69 2108
* 542 69
+ 142 11831
* 542 70
+ 127 11833
= 11832 11834
spec 11827 70 2108
= 11825 1
* 9689 5
+ 142 11838
* 5939 17
+ 394 11840
= 11841 1
+ 394 9689
= 11843 1
= 10401 1
+ 127 9690
* 5939 5
+ 142 11847
= 11848 1
* 1 7089
+ 11850 127
* 549 163
+ 142 11852
= 1 11853
= 11853 1
+ 127 11850
spec 5659 11850 5660
= 11853 143
= 11852 1
* 542 5655
* 549 5475
= 11861 1
* 1 9689
* 5 5939
= 11864 59
= 10291 2675
spec 66 542 2108
spec 11866 17 11867
refl 11863
law 11869
subst 11865 9689 7089 11868 11870
* 6399 17
* 896 1
* 5 10291
= 11873 11874
spec 85 542 6522
spec 11875 17 11876
* 4215 17
* 4821 127
= 11879 993
spec 11866 1 11867
refl 11878
law 11882
subst 11880 4215 6399 11881 11883
= 1 11879
* 4821 1
* 549 59
= 11886 11887
* 10432 1
* 720 59
= 11889 11890
all 11891
spec 86 542 2108
spec 11892 1 11893
spec 11888 17 11894
subst 11885 11878 11860 11895 11883
subst 11862 11878 11872 11884 11896
subst 11862 11872 11863 11877 11897
subst 11862 11863 11850 11871 11898
= 11852 10291
refl 11833
law 11901
subst 11900 70 5655 9472 11902
subst 11859 11860 11850 11899 11903
refl 11834
law 11905
subst 11858 11833 11850 11904 11906
subst 11855 11856 11851 11857 11907
subst 11854 11834 11851 11908 11906
= 11848 143
= 11847 1
* 7089 1
* 7248 5
= 11913 1
* 17 6399
* 127 896
= 11916 1
* 5655 542
spec 9966 542 9967
* 70 542
* 163 549
= 11921 2675
refl 11920
law 11923
subst 11922 70 5655 9472 11924
= 1 11921
spec 7905 542 9975
subst 11926 11920 11915 11927 11924
subst 11917 11920 11918 11925 11928
subst 11917 11918 11850 11919 11929
* 17 4215
* 127 4821
= 11932 268
refl 11931
law 11934
subst 11933 4215 6399 11881 11935
* 7248 1
* 127 10291
= 11937 11938
spec 7922 542 7923
spec 11939 1 11940
subst 11914 11931 11915 11936 11941
subst 11914 11915 11850 11930 11942
= 11847 64
refl 9690
law 11945
subst 11944 9689 7089 11868 11946
subst 11911 11912 11850 11943 11947
refl 11846
law 11949
subst 11910 9690 11850 11948 11950
subst 11849 11856 11851 11857 11951
subst 11849 11851 11834 11909 11952
+ 142 64
= 10401 11954
= 1 5939
refl 9689
law 11957
subst 11956 9689 394 2108 11958
refl 1128
law 11960
subst 11955 394 9689 11959 11961
subst 11845 11846 11834 11953 11962
subst 11844 1128 11834 11963 2108
+ 394 5655
= 11841 11965
refl 11839
law 11967
subst 11966 9689 394 2108 11968
subst 11842 1126 11834 11964 11969
* 5 7089
+ 11971 142
= 1 11841
+ 142 11971
spec 4186 11971 4187
= 11841 2117
= 11840 1
* 7089 5
* 7248 17
= 11979 1
* 17 809
* 127 7888
= 11982 1
* 7898 542
spec 7902 542 7908
* 69 542
* 378 549
= 11987 2675
refl 11986
law 11989
subst 11988 69 7898 7915 11990
= 1 11987
spec 7921 542 7924
subst 11992 11986 11981 11993 11990
subst 11983 11986 11984 11991 11994
subst 11983 11984 11971 11985 11995
* 17 4214
* 127 7870
= 11998 268
spec 11866 5 11867
refl 11997
law 12001
subst 11999 4214 809 12000 12002
spec 11939 5 11940
subst 11980 11997 11981 12003 12004
subst 11980 11981 11971 11996 12005
= 11840 5655
refl 11838
law 12008
subst 12007 9689 7089 11868 12009
subst 11977 11978 11971 12006 12010
subst 11976 11838 11971 12011 11968
subst 11842 11974 11972 11975 12012
subst 11973 11839 11972 12013 11968
= 11825 2117
= 11824 1
* 542 7898
* 549 1400
= 12018 1
* 5 9689
* 17 5939
= 12021 70
refl 12020
law 12023
subst 12022 9689 7089 11868 12024
* 809 17
* 7888 1
* 17 10291
= 12027 12028
spec 7906 542 7907
spec 12029 17 12030
* 4214 17
* 7870 127
= 12033 993
refl 12032
law 12035
subst 12034 4214 809 12000 12036
= 1 12033
* 7870 1
* 549 70
= 12039 12040
spec 11892 5 11893
spec 12041 17 12042
subst 12038 12032 12017 12043 12036
subst 12019 12032 12026 12037 12044
subst 12019 12026 12020 12031 12045
subst 12019 12020 11971 12025 12046
= 11824 10291
refl 11831
law 12049
subst 12048 69 7898 7915 12050
subst 12016 12017 11971 12047 12051
refl 11832
law 12053
subst 12015 11831 11971 12052 12054
subst 11837 11974 11972 11975 12055
subst 11837 11972 11839 12014 12056
subst 11837 11839 11834 11970 12057
mp 11835 11836 12058
intro 12059
mp 11829 11830 12060
intro 12061
mp 11823 2108 12062
intro 12063
gen 12064
mp 1131 2108 12065
intro 12066
dne 12067
mp 11814 2108 12068
intro 12069
gen 12070
mp 1134 2108 12071
intro 12072
dne 12073
mp 11806 2108 12074
intro 12075
gen 12076
mp 1184 2108 12077
intro 12078
dne 12079
intro 12080
intro 12081
gen 12082
gen 12083
gen 12084
gen 12085
mp 1191 11798 12086
intro 12087
spec 10407 1 2108
= 1161 1159
spec 10395 5 2108
+ 142 4767
= 1 12092
refl 1159
law 12094
subst 12093 1159 1161 2108 12095
mp 12090 12091 12096
intro 12097
mp 10397 12089 12098
intro 12099
mp 10409 2108 12100
intro 12101
gen 12102
mp 1164 2108 12103
intro 12104
dne 12105
mp 10400 2108 12106
intro 12107
gen 12108
mp 1167 2108 12109
intro 12110
dne 12111
intro 12112
gen 12113
gen 12114
gen 12115
mp 1181 12088 12116
intro 12117
= 11505 11799
imp 12119 89
all 12120
imp 12121 89
imp 12122 89
all 12123
imp 12124 89
= 11690 11807
imp 12126 89
all 12127
imp 12128 89
imp 12129 89
all 12130
imp 12131 89
+ 549 10432
= 12133 11816
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
* 1480 5
+ 720 12141
* 1480 1
+ 542 12143
= 12142 12144
imp 12145 89
all 12146
imp 12147 89
imp 12148 89
all 12149
imp 12150 89
* 720 148
+ 549 12152
= 12153 11816
imp 12154 89
all 12155
imp 12156 89
spec 12149 150 2108
* 549 150
+ 542 12159
* 549 25
+ 142 12161
= 12160 12162
spec 12155 25 2108
= 12153 1
+ 542 5939
+ 12166 4821
* 720 142
+ 549 12168
+ 12169 7930
= 12170 1
+ 394 7870
+ 12172 4821
+ 542 5980
+ 12174 7930
= 12175 1
+ 10412 7870
+ 542 7930
+ 12178 5980
= 12179 1
+ 11807 7870
+ 394 10432
+ 12182 5980
= 12183 1
+ 7888 142
+ 2675 12185
* 720 150
+ 394 12187
= 1 12188
= 12188 1
+ 2675 7888
+ 142 12191
+ 947 5174
+ 394 12193
= 12194 1
+ 142 7888
+ 2675 12196
+ 394 5174
+ 947 12198
= 12199 3437
spec 4186 7888 4187
refl 12197
law 12202
subst 12200 12196 12185 12201 12203
+ 394 3437
+ 947 2117
= 12205 12206
spec 6598 2675 6599
spec 12207 7888 12208
subst 12195 12197 12186 12204 12209
= 12188 2117
= 12187 1
* 549 42
+ 5 127
* 720 12214
= 12215 1
+ 10291 7870
+ 10432 5980
= 12218 1
+ 2675 7870
+ 947 5980
= 12221 3437
refl 12220
law 12223
subst 12222 7870 7888 7948 12224
+ 1 5980
= 12218 12226
spec 7934 1 7935
refl 12217
law 12229
subst 12227 10291 2675 12228 12230
subst 12219 12220 12191 12225 12231
* 720 8
+ 10432 7933
= 12233 12234
* 1480 8
+ 12141 12143
= 12236 12237
all 12238
spec 74 549 2108
spec 12239 1 12240
spec 12235 17 12241
subst 12216 12217 12191 12232 12242
= 12187 7933
spec 4228 1 4229
refl 12161
law 12246
subst 12244 25 42 12245 12247
subst 12212 12213 12191 12243 12248
refl 12162
law 12250
subst 12211 12161 12191 12249 12251
subst 12190 12192 12186 12210 12252
subst 12189 12162 12186 12253 12251
+ 2675 142
+ 12255 7888
+ 947 394
+ 12257 5174
= 12258 1
+ 12257 1
= 12260 12206
+ 3079 5
+ 12262 1
+ 3079 8
= 12263 12264
all 12265
spec 23 2675 2108
spec 12266 142 12267
spec 12261 7888 12268
subst 12259 12197 12186 12204 12269
+ 12255 7870
+ 12257 5980
= 12272 12260
refl 12271
law 12274
subst 12273 7870 7888 7948 12275
= 12183 12226
= 12182 1
+ 142 2675
spec 4186 2675 4187
= 12182 2117
refl 11807
law 12282
subst 12281 10291 2675 12228 12283
subst 12278 12279 12255 12280 12284
refl 12181
law 12286
subst 12277 11807 12255 12285 12287
subst 12184 12271 12256 12276 12288
subst 12184 12256 12186 12270 12289
subst 12184 12186 12162 12254 12290
= 12179 12226
refl 12177
law 12293
subst 12292 10412 11807 2108 12294
subst 12180 12181 12162 12291 12295
+ 7888 394
+ 896 12297
= 1 12179
+ 896 394
+ 12300 7888
+ 7895 542
+ 12302 5174
= 12303 1
+ 394 7888
+ 896 12305
+ 542 5174
+ 7895 12307
+ 7895 1
= 12308 12309
+ 1 542
= 2159 12311
spec 15 394 2108
spec 12312 7888 12313
refl 12306
law 12315
subst 12310 12305 12297 12314 12316
+ 12302 1
+ 7895 2159
= 12318 12319
+ 5205 5
+ 12321 1
+ 5205 8
= 12322 12323
all 12324
spec 23 896 2108
spec 12325 394 12326
spec 12320 7888 12327
subst 12304 12306 12298 12317 12328
+ 12300 7870
+ 12302 5980
= 12331 12318
refl 12330
law 12333
subst 12332 7870 7888 7948 12334
= 12178 1
+ 394 896
spec 12312 896 12313
= 12178 2159
refl 10412
law 12340
subst 12339 4821 896 7936 12341
subst 12336 12337 12300 12338 12342
subst 12292 10412 12300 12343 12294
subst 12180 12330 12301 12335 12344
subst 12180 12301 12298 12329 12345
subst 12299 12177 12298 12346 12294
+ 12297 896
+ 5174 542
+ 12349 7895
= 12350 1
+ 7888 12300
+ 5174 12309
+ 5174 1
+ 7895 12354
= 12353 12355
* 142 1480
+ 12357 8
+ 12357 1
+ 5 12359
= 12358 12360
all 12361
spec 34 7888 2108
spec 12362 896 12363
spec 12356 394 12364
+ 7888 12337
+ 542 7895
+ 5174 12367
= 12368 12354
refl 12366
law 12370
subst 12369 12337 12300 12338 12371
+ 12349 1
+ 5174 2159
= 12373 12374
+ 12357 5
+ 12376 1
= 12377 12358
all 12378
spec 23 7888 2108
spec 12379 394 12380
spec 12375 896 12381
subst 12351 12366 12352 12372 12382
subst 12351 12352 12298 12365 12383
+ 12297 4821
+ 12349 7930
= 12386 12373
refl 12385
law 12388
subst 12387 4821 896 7936 12389
+ 1 7930
= 12175 12391
= 12174 1
= 12174 2159
refl 12172
law 12395
subst 12394 7870 7888 7948 12396
subst 12393 12305 12297 12314 12397
refl 12173
law 12399
subst 12392 12172 12297 12398 12400
subst 12176 12385 12348 12390 12401
subst 12176 12348 12298 12384 12402
subst 12176 12298 12177 12347 12403
subst 12176 12177 12162 12296 12404
= 12170 12391
refl 12167
law 12407
subst 12406 12166 12172 2108 12408
subst 12171 12173 12162 12405 12409
+ 7248 542
+ 896 12411
= 1 12170
+ 12411 896
* 142 720
+ 12415 549
+ 12416 7895
= 12417 1
+ 896 542
+ 7248 12419
+ 12415 12309
+ 12415 1
+ 7895 12422
= 12421 12423
* 394 1480
+ 12425 8
+ 12425 1
+ 5 12427
= 12426 12428
all 12429
spec 34 7248 2108
spec 12430 896 12431
spec 12424 542 12432
+ 542 896
+ 7248 12434
+ 549 7895
+ 12415 12436
= 12437 12422
+ 1 549
= 3286 12439
spec 15 542 2108
spec 12440 896 12441
refl 12435
law 12443
subst 12438 12434 12419 12442 12444
+ 12416 1
+ 12415 3286
= 12446 12447
+ 12425 5
+ 12449 1
= 12450 12426
all 12451
spec 23 7248 2108
spec 12452 542 12453
spec 12448 896 12454
subst 12418 12435 12420 12445 12455
subst 12418 12420 12412 12433 12456
+ 12411 4821
+ 12416 7930
= 12459 12446
refl 12458
law 12461
subst 12460 4821 896 7936 12462
= 12169 1
+ 542 7248
spec 12440 7248 12441
= 12169 3286
spec 7934 127 7935
refl 12166
law 12469
subst 12467 5939 7248 12468 12470
subst 12464 12465 12411 12466 12471
subst 12406 12166 12411 12472 12408
subst 12171 12458 12414 12463 12473
subst 12171 12414 12412 12457 12474
subst 12413 12167 12412 12475 12408
+ 896 7248
+ 542 12477
+ 7895 12415
+ 549 12479
= 12480 1
+ 896 12465
+ 549 12415
+ 7895 12483
= 12484 12309
refl 12482
law 12486
subst 12485 12465 12411 12466 12487
+ 549 12309
+ 7895 3286
= 12489 12490
+ 720 8
+ 720 1
+ 5 12493
= 12492 12494
all 12495
spec 34 542 2108
spec 12496 896 12497
spec 12491 7248 12498
subst 12481 12482 12412 12488 12499
= 12153 3286
= 12152 1
* 549 12214
* 720 6577
= 12504 1
+ 4821 5939
+ 7930 12168
= 12507 1
+ 896 5939
+ 7895 12168
= 12510 12309
refl 12509
law 12512
subst 12511 5939 7248 12468 12513
+ 1 12168
= 12507 12515
refl 12506
law 12517
subst 12516 4821 896 7936 12518
subst 12508 12509 12477 12514 12519
* 720 25
+ 7930 7933
= 12521 12522
spec 12239 5 12240
spec 12523 127 12524
subst 12505 12506 12477 12520 12525
= 12152 7933
spec 5659 5 5660
refl 12159
law 12529
subst 12527 150 12214 12528 12530
subst 12502 12503 12477 12526 12531
refl 12160
law 12533
subst 12501 12159 12477 12532 12534
subst 12165 12478 12412 12500 12535
subst 12165 12412 12167 12476 12536
subst 12165 12167 12162 12410 12537
mp 12163 12164 12538
intro 12539
mp 12157 12158 12540
intro 12541
mp 12151 2108 12542
intro 12543
gen 12544
mp 11810 2108 12545
intro 12546
dne 12547
mp 12140 2108 12548
intro 12549
gen 12550
mp 11813 2108 12551
intro 12552
dne 12553
mp 12132 2108 12554
intro 12555
gen 12556
mp 1131 2108 12557
intro 12558
dne 12559
mp 12125 2108 12560
intro 12561
gen 12562
mp 1134 2108 12563
intro 12564
dne 12565
intro 12566
intro 12567
gen 12568
gen 12569
gen 12570
gen 12571
mp 1157 12118 12572
intro 12573
+ 127 161
= 1160 12575
imp 12576 89
all 12577
imp 12578 89
= 1160 161
imp 12580 89
all 12581
imp 12582 89
= 1127 3621
imp 12584 89
all 12585
imp 12586 89
= 1127 142
imp 12588 89
all 12589
imp 12590 89
imp 12587 12591
imp 5748 12592
= 4215 18
imp 12594 89
all 12595
imp 12596 89
= 4215 17
imp 12598 89
all 12599
imp 12600 89
imp 12597 12601
imp 7541 12602
all 12603
spec 1111 127 2108
spec 12604 17 12605
spec 12593 163 12606
= 163 163
spec 12581 5 2108
refl 163
law 12610
mp 12608 12609 12611
intro 12612
mp 12583 12607 12613
= 268 1113
spec 12577 1 2108
= 1 12575
refl 1113
law 12618
subst 12617 1113 1114 2108 12619
+ 0 1158
= 1 12621
= 12621 1
+ 0 993
spec 3 993 2108
= 12621 2
refl 1114
law 12627
subst 12626 268 993 6526 12628
subst 12623 12624 993 12625 12629
subst 12622 1114 993 12630 12628
subst 5827 993 1114 12631 6526
subst 5827 1114 1113 12620 12632
mp 12615 12616 12633
intro 12634
mp 12579 12614 12635
mp 1185 2108 12636
intro 12637
gen 12638
mp 1117 2108 12639
intro 12640
dne 12641
mp 272 2108 12642
intro 12643
gen 12644
mp 1120 2108 12645
intro 12646
dne 12647
intro 12648
gen 12649
gen 12650
mp 1124 12574 12651
intro 12652
+ 5 17
= 268 12654
imp 12655 89
all 12656
imp 12657 89
= 1160 18
imp 12659 89
all 12660
imp 12661 89
imp 12662 9625
imp 10015 12663
= 1127 18
imp 12665 89
all 12666
imp 12667 89
imp 12668 5748
imp 7422 12669
all 12670
spec 1106 17 2108
spec 12671 1 12672
spec 12664 5 12673
mp 1102 12674 2108
spec 4736 1 4737
subst 9625 8 13 12676 2108
mp 12658 12675 12677
intro 12678
intro 12679
gen 12680
gen 12681
gen 12682
mp 1112 12653 12683
intro 12684
= 1160 3213
imp 12686 89
all 12687
+ 3232 1
= 12689 142
imp 12690 89
all 12691
imp 12692 89
spec 102 142 2108
subst 7541 0 17 11387 12694
intro 12695
= 128 0
imp 12697 89
all 12698
imp 12699 89
spec 1008 17 2108
+ 127 142
+ 12702 1
+ 0 142
= 12703 12704
imp 12705 89
all 12706
imp 12707 89
+ 0 5
= 6635 12709
imp 12710 89
all 12711
imp 12712 89
= 143 0
imp 12714 89
all 12715
imp 12716 89
imp 12713 12717
+ 505 1
= 12719 18
imp 12720 89
all 12721
imp 12722 89
= 2117 17
imp 12724 89
all 12725
imp 12726 89
imp 12723 12727
all 12728
spec 181 17 2108
spec 12729 0 12730
spec 12718 127 12731
= 12689 12704
imp 12733 89
all 12734
imp 12735 89
= 12703 3232
imp 12737 89
all 12738
imp 12739 89
+ 142 394
+ 12741 1
+ 394 142
= 12742 12743
imp 12744 89
all 12745
imp 12746 89
+ 12743 1
= 12748 5
imp 12749 89
all 12750
imp 12751 89
= 12742 5
imp 12753 89
all 12754
imp 12755 89
imp 12752 12756
imp 12747 12757
+ 0 127
+ 394 542
+ 12760 1
= 12761 17
imp 12762 89
all 12763
imp 12764 89
= 12761 5
imp 12766 89
all 12767
imp 12768 89
imp 123 12769
imp 12765 12770
all 12771
+ 17 127
spec 140 12773 2108
spec 12772 3213 12774
spec 12758 12759 12775
= 12773 3213
= 12702 1
imp 12778 12756
spec 125 12773 2108
spec 12779 3213 12780
= 1 3232
spec 5659 17 5660
refl 3213
law 12784
subst 12782 3213 12773 12783 12785
mp 12777 12781 12786
mp 12740 12776 12787
= 143 12704
imp 12789 89
all 12790
imp 12791 89
= 12748 394
imp 12793 89
all 12794
imp 12795 89
= 2117 5
imp 12797 89
all 12798
imp 12799 89
imp 12800 12752
imp 12796 12801
+ 542 394
+ 12803 1
= 12804 17
imp 12805 89
all 12806
imp 12807 89
= 12804 5
imp 12809 89
all 12810
imp 12811 89
imp 123 12812
imp 12808 12813
all 12814
spec 140 3213 2108
spec 12815 127 12816
spec 12802 12759 12817
mp 12693 12818 2108
= 127 12759
imp 3121 12800
spec 125 127 2108
spec 12821 12759 12822
= 1 12704
spec 3 127 2108
refl 12759
law 12826
subst 12824 12759 127 12825 12827
mp 12820 12823 12828
mp 12792 12819 12829
mp 12736 12788 12830
mp 12708 12732 12831
mp 12700 12701 12832
mp 1034 12696 12833
intro 12834
= 10832 142
imp 12836 89
all 12837
imp 12838 89
= 12689 1125
imp 12840 89
all 12841
imp 12842 89
= 12748 9689
imp 12844 89
all 12845
imp 12846 89
+ 9689 1
= 12848 5
imp 12849 89
all 12850
imp 12851 89
imp 12852 12752
imp 12847 12853
spec 12815 1160 12816
spec 12854 127 12855
= 3213 1160
= 3232 1
imp 12858 12752
spec 125 3213 2108
spec 12859 1160 12860
= 1 1125
refl 1160
law 12863
subst 12862 1160 3213 2108 12864
mp 12857 12861 12865
mp 12843 12856 12866
= 4768 142
imp 12868 89
all 12869
imp 12870 89
= 10832 4767
imp 12872 89
all 12873
imp 12874 89
= 12848 4777
imp 12876 89
all 12877
imp 12878 89
imp 4786 12852
imp 12879 12880
+ 5939 1
= 12882 17
imp 12883 89
all 12884
imp 12885 89
= 12882 5
imp 12887 89
all 12888
imp 12889 89
imp 123 12890
imp 12886 12891
all 12892
spec 140 1160 2108
spec 12893 1158 12894
spec 12881 127 12895
= 12848 4214
imp 12897 89
all 12898
imp 12899 89
imp 123 12900
imp 2163 12901
= 3286 549
imp 12903 89
all 12904
imp 12905 89
+ 7870 1
= 12907 4821
imp 12908 89
all 12909
imp 12910 89
imp 123 12911
imp 12906 12912
all 12913
= 12493 127
imp 12915 89
all 12916
imp 12917 89
+ 7930 1
= 12919 163
imp 12920 89
all 12921
imp 12922 89
imp 123 12923
imp 12918 12924
all 12925
all 12926
spec 172 142 2108
spec 12927 142 12928
spec 12914 1 12929
spec 12902 5 12930
spec 107 142 2108
mp 2121 12931 12932
imp 302 294
spec 221 5 2108
spec 12934 1 12935
mp 215 12936 2108
mp 219 12933 12937
mp 12875 12896 12938
= 1158 127
spec 4907 127 4908
mp 12940 12941 2108
mp 12871 12939 12942
mp 12839 12867 12943
mp 12693 12835 12944
mp 10019 2108 12945
intro 12946
= 4215 142
imp 12948 89
all 12949
imp 12950 89
spec 12949 1 2108
= 10393 3232
+ 1 4214
= 12954 5658
= 4214 142
imp 12955 12956
+ 1 7870
= 12958 13
= 7870 5
imp 12959 12960
all 12961
spec 46 1127 2108
spec 12962 127 12963
spec 12957 142 12964
= 11505 1
+ 4767 1127
+ 4777 4214
= 12968 1
* 394 25
* 542 150
= 12971 1
= 12971 4215
refl 12970
law 12974
subst 12973 25 5 2108 12975
subst 12972 1125 3232 2108 12976
= 1 12971
* 542 128
+ 4777 4215
= 12979 12980
* 549 8
+ 4821 10291
= 12982 12983
all 12984
spec 74 394 2108
spec 12985 17 12986
spec 12981 1 12987
subst 12978 12970 12967 12988 12975
subst 12969 12970 3232 12977 12989
= 11505 12954
= 1 4777
refl 4767
law 12993
subst 12992 4767 142 2108 12994
refl 10393
law 12996
subst 12991 142 4767 12995 12997
subst 12966 12967 3232 12990 12998
mp 12953 12965 12999
mp 10016 12952 13000
intro 13001
mp 12951 2108 13002
intro 13003
gen 13004
mp 122 2108 13005
intro 13006
dne 13007
mp 10019 2108 13008
intro 13009
mp 215 12947 13010
intro 13011
dne 13012
mp 10019 2108 13013
intro 13014
gen 13015
mp 12688 2108 13016
intro 13017
dne 13018
mp 10015 2108 13019
intro 13020
gen 13021
mp 271 2108 13022
intro 13023
dne 13024
intro 13025
intro 13026
gen 13027
gen 13028
gen 13029
mp 1107 12685 13030
intro 13031
mp 1078 2108 2108
intro 13033
intro 13034
mp 1080 2108 13035
intro 13036
dne 13037
mp 298 2108 2108
intro 13039
intro 13040
mp 1077 13038 13041
intro 13042
dne 13043
mp 298 2108 13044
mp 1080 2108 11556
intro 13046
dne 13047
mp 446 2108 13048
imp 527 446
imp 398 13050
all 13051
imp 13052 89
imp 7700 13053
imp 13054 89
imp 13055 89
imp 9486 13056
mp 13055 2108 2108
intro 13058
intro 13059
mp 13057 2108 13060
intro 13061
dne 13062
mp 13052 2108 2108
intro 13064
intro 13065
mp 13054 13063 13066
intro 13067
dne 13068
spec 13051 1 13069
mp 527 13070 2108
mp 446 13071 2108
intro 13072
intro 13073
gen 13074
mp 1084 13049 13075
intro 13076
mp 1087 13045 13077
intro 13078
intro 13079
gen 13080
gen 13081
gen 13082
mp 1094 13032 13083
intro 13084
imp 1048 89
all 13086
imp 13087 89
imp 10611 89
all 13089
imp 13090 89
spec 13089 1 2108
imp 1227 10611
imp 1268 10641
all 13094
imp 10734 10667
all 13096
all 13097
spec 1052 127 2108
spec 13098 17 13099
spec 13095 5 13100
spec 13093 1 13101
mp 1024 13102 2108
mp 1048 13092 13103
intro 13104
mp 13091 2108 13105
intro 13106
gen 13107
mp 1026 2108 13108
intro 13109
dne 13110
mp 13088 2108 13111
intro 13112
gen 13113
mp 1029 11293 13114
intro 13115
dne 13116
mp 1070 2108 13117
intro 13118
= 5 5
imp 206 13120
+ 59 17
= 13122 17
imp 13123 89
all 13124
imp 13125 89
imp 13126 89
imp 201 13127
imp 13128 89
imp 259 13129
imp 13130 89
imp 13121 13131
imp 13132 89
spec 1068 5 2108
intro 4139
mp 13121 2108 13135
mp 13130 13136 11356
intro 13137
mp 13133 13134 13138
intro 13139
mp 1070 2108 13140
intro 13141
mp 207 13119 13142
intro 13143
dne 13144
gen 13145
gen 13146
mp 1072 13085 13147
intro 13148
mp 1036 2108 11391
mp 453 2108 11384
spec 1039 5 2108
mp 1023 2108 10749
intro 13153
dne 13154
mp 1021 13152 13155
intro 13156
mp 1041 13151 13157
intro 13158
intro 13159
mp 1045 13150 13160
intro 13161
intro 13162
gen 13163
gen 13164
gen 13165
gen 13166
mp 1053 13149 13167
intro 13168
spec 367 1 2108
mp 259 13170 2108
imp 10525 89
all 13172
imp 13173 89
imp 10538 89
all 13175
imp 13176 89
subst 1054 5 208 2108 4139
= 7 183
imp 13179 89
all 13180
imp 13181 89
+ 11095 5
= 13183 142
imp 13184 89
all 13185
imp 13186 89
imp 13187 89
imp 13182 13188
imp 13189 89
imp 13190 89
all 13191
spec 330 1 2108
spec 329 17 13193
+ 1615 1
= 13195 394
imp 13196 89
imp 10169 13197
imp 13198 89
imp 13199 89
all 13200
imp 13201 89
imp 13202 89
all 13203
imp 13204 89
= 7 593
imp 13206 89
all 13207
imp 13208 89
+ 598 1
= 13210 542
imp 13211 89
imp 13209 13212
imp 13213 89
imp 13214 89
all 13215
imp 13216 89
imp 13217 89
all 13218
imp 13219 89
spec 13218 1 2108
imp 616 13185
imp 13222 89
spec 13200 5 2108
mp 616 2108 2108
mp 13184 13225 2108
intro 13226
mp 13223 13224 13227
intro 13228
mp 13202 13221 13229
intro 13230
mp 13220 2108 13231
intro 13232
gen 13233
mp 13186 2108 13234
intro 13235
dne 13236
intro 13237
mp 13187 2108 2108
intro 13239
intro 13240
mp 13189 2108 13241
intro 13242
dne 13243
mp 13187 13238 13244
intro 13245
mp 13182 2108 2108
intro 13247
intro 13248
mp 13189 2108 13249
intro 13250
dne 13251
mp 13182 13246 13252
intro 13253
mp 13190 13254 2108
mp 13205 2108 13255
intro 13256
gen 13257
mp 13192 13194 13258
intro 13259
dne 13260
subst 13177 208 5 13178 13261
mp 13174 2108 13262
intro 13263
gen 13264
mp 211 13171 13265
intro 13266
dne 13267
intro 13268
gen 13269
gen 13270
mp 1033 13169 13271
intro 13272
mp 102 2108 9798
spec 92 1 2108
mp 92 2108 13275
intro 2108
intro 13277
gen 13278
mp 1012 13276 13279
intro 13280
mp 1015 13274 13281
intro 13282
gen 13283
mp 1019 13273 13284
intro 13285
spec 229 1 2108
spec 228 0 13287
mp 1007 13288 2108
mp 112 13289 11287
intro 13290
gen 13291
mp 1009 13286 13292
intro 13293
imp 6955 89
= 127 4037
imp 13296 89
imp 4867 13297
imp 13298 89
imp 13299 89
all 13300
imp 13301 89
* 593 17
s 13303
= 7 13304
imp 13305 89
all 13306
imp 13307 89
* 1 13304
+ 13309 5
= 127 13310
imp 13311 89
all 13312
imp 13313 89
imp 13314 89
imp 13308 13315
imp 13316 89
imp 13317 89
all 13318
imp 8396 89
all 13320
imp 13321 89
all 13322
spec 365 5 2108
spec 13323 1 13324
spec 363 127 13325
= 142 6399
imp 13327 89
imp 4328 13328
imp 13329 89
imp 13330 89
all 13331
imp 13332 89
spec 13331 1 2108
= 142 797
imp 13335 89
all 13336
imp 13337 89
imp 13338 89
imp 795 13339
imp 13340 89
= 542 348
imp 13342 89
all 13343
imp 13344 89
imp 13345 89
imp 337 13346
imp 13347 89
= 542 1603
imp 13349 89
all 13350
imp 13351 89
imp 13352 89
imp 1602 13353
imp 13354 89
imp 13348 13355
imp 1735 13356
all 13357
all 13358
= 184 1740
imp 13360 89
all 13361
imp 13362 89
+ 1745 17
= 142 13364
imp 13365 89
all 13366
imp 13367 89
imp 13368 89
imp 13363 13369
imp 13370 89
imp 13371 89
imp 13359 13372
imp 13373 89
imp 13374 89
imp 13341 13375
imp 13376 89
imp 13377 89
all 13378
imp 13379 89
spec 4865 17 2108
= 789 4705
imp 13382 89
all 13383
imp 13384 89
+ 8464 51
= 127 13386
imp 13387 89
all 13388
imp 13389 89
imp 13390 89
imp 13385 13391
imp 13392 89
* 812 142
s 13394
= 949 13395
imp 13396 89
all 13397
imp 13398 89
* 1 13395
+ 13400 947
= 394 13401
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
imp 13399 13406
imp 13407 89
imp 1504 13408
imp 946 13409
all 13410
all 13411
imp 13412 13318
imp 13413 89
imp 13414 89
imp 13393 13415
imp 13416 89
spec 13378 5 2108
mp 13393 2108 2108
= 695 4088
imp 13420 89
all 13421
imp 13422 89
* 2054 394
s 13424
= 1598 13425
imp 13426 89
all 13427
imp 13428 89
* 1 13425
+ 13430 1596
= 542 13431
imp 13432 89
all 13433
imp 13434 89
imp 13435 89
imp 13429 13436
imp 13437 89
imp 9177 13438
imp 13423 13439
* 812 542
s 13441
= 2982 13442
imp 13443 89
all 13444
imp 13445 89
* 1 13442
+ 13447 2980
= 549 13448
imp 13449 89
all 13450
imp 13451 89
imp 13452 89
imp 13446 13453
imp 13454 89
imp 558 13455
imp 4957 13456
all 13457
spec 13458 5 2108
spec 13440 1 13459
= 3286 2735
imp 13461 89
all 13462
imp 13463 89
= 12493 5
imp 13465 89
all 13466
imp 13467 89
imp 13468 2155
imp 10871 13469
spec 2291 542 2292
spec 13470 891 13471
mp 946 13472 2108
spec 117 542 2108
mp 13464 13473 13474
mp 3932 13460 13475
mp 1504 13476 2108
intro 13477
intro 13478
gen 13479
gen 13480
mp 13412 2108 13481
mp 13317 13482 2108
intro 13483
mp 13414 13419 13484
intro 13485
mp 13417 13418 13486
intro 13487
mp 13380 13381 13488
intro 13489
mp 4867 2108 13490
* 2676 17
s 13492
= 811 13493
imp 13494 89
all 13495
imp 13496 89
* 1 13493
+ 13498 809
= 127 13499
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
imp 13497 13504
imp 13505 89
= 592 13493
imp 13507 89
all 13508
imp 13509 89
+ 13498 142
= 127 13511
imp 13512 89
all 13513
imp 13514 89
imp 13515 89
imp 13510 13516
imp 13517 89
* 2704 127
s 13519
= 2670 13520
imp 13521 89
all 13522
imp 13523 89
* 1 13520
+ 13525 394
= 142 13526
imp 13527 89
all 13528
imp 13529 89
imp 13530 89
imp 13524 13531
imp 13532 89
= 7 13520
imp 13534 89
all 13535
imp 13536 89
+ 13525 5
= 142 13538
imp 13539 89
all 13540
imp 13541 89
imp 13542 89
imp 13537 13543
imp 13544 89
imp 13545 3121
imp 13533 13546
* 2736 142
s 13548
= 184 13549
imp 13550 89
all 13551
imp 13552 89
* 1 13549
+ 13554 17
= 394 13555
imp 13556 89
all 13557
imp 13558 89
imp 13559 89
imp 13553 13560
imp 13561 89
= 7 13549
imp 13563 89
all 13564
imp 13565 89
+ 13554 5
= 394 13567
imp 13568 89
all 13569
imp 13570 89
imp 13571 89
imp 13566 13572
imp 13573 89
imp 13574 119
imp 13562 13575
all 13576
imp 9177 119
imp 9165 13578
all 13579
all 13580
= 549 492
imp 13582 89
all 13583
imp 13584 89
imp 13585 89
imp 490 13586
imp 13587 89
= 549 647
imp 13589 89
all 13590
imp 13591 89
imp 13592 89
imp 646 13593
imp 13594 89
imp 13595 119
imp 13588 13596
all 13597
all 13598
all 13599
spec 660 17 2108
spec 13600 5 13601
spec 13581 591 13602
spec 13577 127 13603
spec 13547 4037 13604
mp 13518 13605 2108
= 2670 593
imp 13607 89
all 13608
imp 13609 89
= 2860 891
imp 13611 89
all 13612
imp 13613 89
* 891 127
s 13615
= 7 13616
imp 13617 89
all 13618
imp 13619 89
* 1 13616
+ 13621 5
= 142 13622
imp 13623 89
all 13624
imp 13625 89
imp 13626 89
imp 13620 13627
imp 13628 89
= 898 13520
imp 13630 89
all 13631
imp 13632 89
+ 13525 896
= 142 13634
imp 13635 89
all 13636
imp 13637 89
imp 13638 89
imp 13633 13639
imp 13640 89
imp 13629 13641
imp 13614 13642
imp 3932 13409
all 13644
spec 13645 142 2108
spec 13643 1 13646
spec 107 591 2108
mp 13610 13647 13648
mp 13317 13649 2108
mp 13506 13606 13650
mp 13296 13491 13651
intro 13652
mp 13299 13334 13653
intro 13654
mp 13333 2108 13655
intro 13656
gen 13657
mp 13319 13326 13658
intro 13659
dne 13660
intro 13661
mp 930 2108 2108
intro 13663
intro 13664
mp 932 2108 13665
intro 13666
dne 13667
mp 930 13662 13668
intro 13669
mp 914 2108 2108
intro 13671
intro 13672
mp 932 2108 13673
intro 13674
dne 13675
mp 914 13670 13676
intro 13677
mp 933 2108 2108
intro 13679
intro 13680
mp 935 2108 13681
intro 13682
dne 13683
mp 933 13678 13684
intro 13685
mp 935 2108 9067
intro 13687
dne 13688
mp 804 13686 13689
intro 13690
mp 936 13691 2108
mp 13302 2108 13692
intro 13693
gen 13694
mp 938 2108 13695
intro 13696
dne 13697
mp 13295 2108 13698
intro 13699
gen 13700
mp 941 2108 13701
intro 13702
dne 13703
intro 13704
gen 13705
gen 13706
gen 13707
mp 1004 13294 13708
intro 13709
= 51 797
imp 13711 89
all 13712
imp 13713 89
imp 13714 89
imp 795 13715
imp 13716 89
= 51 348
imp 13718 89
all 13719
imp 13720 89
imp 13721 89
imp 337 13722
imp 13723 89
s 4701
+ 13725 1
= 13726 814
imp 13727 89
all 13728
imp 13729 89
+ 819 4701
= 51 13731
imp 13732 89
all 13733
imp 13734 89
imp 13735 89
imp 13730 13736
imp 13737 89
imp 13724 13738
imp 808 13739
all 13740
all 13741
imp 13717 89
imp 13742 13743
imp 13744 89
imp 13745 89
imp 13717 13746
imp 13747 89
imp 13748 89
all 13749
imp 13750 89
spec 887 51 2108
* 51 51
s 13753
= 789 13754
imp 13755 89
all 13756
imp 13757 89
* 1 13754
+ 13759 51
= 51 13760
imp 13761 89
all 13762
imp 13763 89
imp 13764 89
imp 13758 13765
imp 13766 89
* 183 51
s 13768
= 7 13769
imp 13770 89
all 13771
imp 13772 89
* 1 13769
+ 13774 5
= 51 13775
imp 13776 89
all 13777
imp 13778 89
imp 13779 89
imp 13773 13780
imp 13781 89
+ 5495 1
* 812 51
s 13784
= 13783 13785
imp 13786 89
all 13787
imp 13788 89
* 1 13785
+ 13790 5475
= 51 13791
imp 13792 89
all 13793
imp 13794 89
imp 13795 89
imp 13789 13796
imp 13797 89
imp 13782 13798
imp 808 13799
all 13800
all 13801
imp 13767 89
imp 13802 13803
imp 13804 89
imp 13805 89
imp 13767 13806
imp 13807 89
spec 13749 51 2108
+ 788 0
= 13810 13754
spec 13756 0 2108
= 13810 1
= 1 13754
= 13754 1
= 13754 208
spec 56 51 2108
refl 13754
law 13818
subst 13816 13753 51 13817 13819
subst 13815 788 3385 3429 13820
subst 13814 13754 3385 13821 13819
+ 3385 0
add0 3385
law 13824
+ 1 0
= 13810 13826
refl 13810
law 13828
subst 13827 788 3385 3429 13829
subst 13813 13823 3385 13825 13830
subst 13813 3385 13754 13822 13831
mp 13811 13812 13832
intro 13833
mp 13758 2108 13834
* 0 13754
+ 13836 51
= 51 13837
spec 13762 0 2108
= 1 13837
= 13837 1
+ 0 51
spec 3 51 2108
= 13837 5485
= 13836 1
* 0 3385
spec 49 3385 2108
= 13836 48
refl 13836
law 13849
subst 13848 13754 3385 13821 13850
subst 13845 13846 0 13847 13851
refl 13837
law 13853
subst 13844 13836 0 13852 13854
subst 13841 13842 51 13843 13855
subst 13840 13837 51 13856 13854
mp 13838 13839 13857
intro 13858
mp 13764 13835 13859
intro 13860
mp 13767 2108 13861
= 184 17
imp 13863 89
all 13864
imp 13865 89
spec 196 5 2108
= 2 17
imp 13868 89
all 13869
imp 13870 89
= 695 0
imp 13872 89
all 13873
imp 13874 89
imp 112 2155
imp 13875 13876
spec 2291 0 2292
spec 13877 5 13878
mp 808 13879 2108
spec 112 5 2108
mp 13871 13880 13881
mp 13866 13867 13882
intro 13883
dne 13884
intro 13885
intro 13886
gen 13887
gen 13888
mp 13802 2108 13889
mp 13767 13890 13861
intro 13891
mp 13805 13862 13892
intro 13893
mp 13808 13809 13894
intro 13895
mp 13751 13752 13896
intro 13897
gen 13898
mp 890 13710 13899
intro 13900
= 17 51
= 592 4705
imp 13903 89
all 13904
imp 13905 89
+ 8464 142
= 127 13907
imp 13908 89
all 13909
imp 13910 89
imp 13911 89
imp 13906 13912
imp 13913 89
imp 8472 2732
imp 13914 13915
= 184 4716
imp 13917 89
all 13918
imp 13919 89
+ 8430 17
= 142 13921
imp 13922 89
all 13923
imp 13924 89
imp 13925 89
imp 13920 13926
imp 13927 89
= 7 4716
imp 13929 89
all 13930
imp 13931 89
+ 8430 5
= 142 13933
imp 13934 89
all 13935
imp 13936 89
imp 13937 89
imp 13932 13938
imp 13939 89
imp 13940 119
imp 13928 13941
all 13942
= 542 492
imp 13944 89
all 13945
imp 13946 89
imp 13947 89
imp 490 13948
imp 13949 89
= 542 647
imp 13951 89
all 13952
imp 13953 89
imp 13954 89
imp 646 13955
imp 13956 89
imp 13957 119
imp 13950 13958
all 13959
all 13960
all 13961
spec 660 5 2108
spec 13962 1 13963
spec 658 0 13964
spec 13943 17 13965
spec 13916 51 13966
mp 843 13967 2108
mp 804 13968 2108
intro 13969
mp 843 2108 2108
intro 13971
intro 13972
mp 845 2108 13973
intro 13974
dne 13975
mp 843 13970 13976
intro 13977
mp 831 2108 2108
intro 13979
intro 13980
mp 845 2108 13981
intro 13982
dne 13983
mp 831 13978 13984
intro 13985
mp 846 2108 2108
intro 13987
intro 13988
mp 848 2108 13989
intro 13990
dne 13991
mp 846 13986 13992
intro 13993
mp 848 2108 9067
intro 13995
dne 13996
mp 804 13994 13997
intro 13998
mp 849 13999 2108
mp 13902 2108 14000
intro 14001
gen 14002
mp 851 2108 14003
intro 14004
dne 14005
mp 9314 2108 14006
intro 14007
gen 14008
mp 854 2108 14009
intro 14010
dne 14011
intro 14012
gen 14013
gen 14014
mp 858 13901 14015
intro 14016
spec 779 1 2108
spec 778 51 14018
mp 784 14019 2108
mp 97 14020 9507
intro 14021
gen 14022
mp 787 14017 14023
intro 14024
imp 294 1270
imp 136 14026
spec 229 5 2108
spec 14027 1 14028
mp 756 5255 2108
mp 207 14030 2108
mp 123 14029 14031
spec 759 1 2108
spec 758 5 14033
mp 298 14034 2108
mp 762 14035 2108
mp 219 14032 14036
mp 119 2108 14037
intro 14038
subst 119 0 5 9792 2108
intro 14040
= 48 17
imp 14042 89
all 14043
imp 14044 89
spec 751 5 2108
subst 446 1 0 2108 2108
mp 14045 14046 14047
mp 761 14041 14048
subst 1565 1 5 14049 2557
mp 119 2108 14050
intro 14051
mp 207 14039 14052
intro 14053
dne 14054
mp 119 2108 14055
intro 14056
subst 1270 0 1 5388 2108
intro 14058
spec 751 1 2108
subst 298 5 0 2108 2108
mp 750 14060 14061
mp 206 14059 14062
mp 119 2108 14063
intro 14064
mp 762 14057 14065
intro 14066
dne 14067
intro 14068
intro 14069
gen 14070
gen 14071
mp 780 14025 14072
intro 14073
gen 13277
gen 14075
mp 776 14074 14076
intro 14077
= 246 0
imp 14079 89
all 14080
imp 14081 89
spec 196 0 2108
spec 2448 1 2449
spec 2447 0 14084
mp 259 14085 2108
subst 123 5 0 2108 2108
mp 1007 14086 14087
mp 14082 14083 14088
intro 14089
intro 14090
intro 14091
gen 14092
gen 14093
mp 773 14078 14094
intro 14095
mp 761 2108 14048
intro 14097
mp 206 14098 11289
intro 14099
mp 5378 11288 14100
mp 259 2108 14101
mp 219 14102 14036
intro 14103
intro 14104
intro 14105
gen 14106
gen 14107
mp 769 14096 14108
intro 14109
= 10518 17
imp 14111 89
all 14112
imp 14113 89
= 128 163
imp 14115 89
all 14116
imp 14117 89
= 143 161
imp 14119 89
all 14120
imp 14121 89
= 162 5
imp 14123 89
all 14124
imp 14125 89
imp 14126 665
imp 14122 14127
imp 123 12800
imp 12727 14129
all 14130
spec 140 17 2108
spec 14131 70 14132
spec 14128 5 14133
= 143 1158
imp 14135 89
all 14136
imp 14137 89
imp 259 14138
spec 289 17 2108
spec 14139 1 14140
mp 259 14141 11292
mp 14118 14134 14142
imp 11763 14126
spec 125 70 2108
spec 14144 5 14145
mp 753 14146 2108
mp 14114 14143 14147
intro 14148
= 163 268
subst 14150 1 0 2108 9474
subst 11763 3915 0 3919 14151
subst 1270 70 0 14152 11776
mp 761 2108 14153
intro 14154
mp 207 14149 14155
mp 132 2108 14156
intro 14157
gen 14158
mp 755 2108 14159
intro 14160
dne 14161
intro 14162
intro 14163
gen 14164
gen 14165
mp 760 14110 14166
intro 14167
spec 49 1 2108
= 1 10766
refl 48
law 14171
subst 14170 48 5 2108 14172
subst 1270 48 0 14169 14173
mp 761 2108 14174
intro 14175
gen 14176
mp 749 2108 14177
intro 14178
dne 14179
intro 14180
gen 14181
mp 752 14168 14182
intro 14183
imp 393 298
imp 259 14185
all 14186
+ 3260 1
= 14188 5
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
imp 14187 14193
imp 14194 89
imp 14195 89
imp 259 14196
imp 14197 89
imp 14198 89
all 14199
+ 542 127
+ 14201 1
= 14202 5
imp 14203 89
all 14204
imp 14205 89
imp 14206 89
imp 301 14207
imp 14208 89
imp 14209 89
imp 259 14210
imp 14211 89
imp 14212 89
all 14213
imp 14214 89
spec 311 128 2108
spec 14215 5 14216
imp 1489 355
imp 946 14218
all 14219
all 14220
imp 14221 89
imp 1583 14222
imp 14223 89
imp 14224 89
all 14225
imp 14226 89
imp 14227 89
all 14228
imp 14229 89
imp 729 680
imp 713 14231
all 14232
all 14233
imp 14234 89
all 14235
imp 7427 298
imp 259 14237
all 14238
imp 1489 680
imp 946 14240
all 14241
all 14242
imp 14243 89
all 14244
imp 14245 89
imp 3312 14246
imp 14239 14247
imp 259 14248
imp 8638 680
imp 541 14250
all 14251
all 14252
imp 14253 89
all 14254
imp 14255 89
imp 3322 14256
imp 301 14257
imp 259 14258
all 14259
= 2027 551
imp 14261 89
all 14262
imp 14263 89
imp 14264 89
imp 548 14265
imp 14266 89
imp 14267 680
imp 541 14268
all 14269
all 14270
imp 14271 89
all 14272
imp 14273 89
imp 13468 14274
imp 301 14275
imp 259 14276
all 14277
all 14278
spec 693 142 2108
spec 14279 127 14280
spec 14260 17 14281
spec 14249 1 14282
mp 259 14283 2108
mp 14187 14284 2108
= 2117 3260
imp 14286 89
all 14287
imp 14288 89
= 2159 14201
imp 14290 89
all 14291
imp 14292 89
imp 14206 3312
imp 14293 14294
spec 3325 3621 3326
spec 14295 1 14296
= 3621 3621
spec 14287 5 2108
refl 3621
law 14300
mp 14298 14299 14301
intro 14302
mp 14289 14297 14303
mp 14192 14304 2108
mp 12800 14285 14305
= 2670 1740
imp 14307 89
all 14308
imp 14309 89
+ 1745 394
= 17 14311
imp 14312 89
all 14313
imp 14314 89
imp 14315 89
imp 14310 14316
imp 14317 89
imp 8638 355
imp 1735 14319
all 14320
all 14321
imp 14322 89
imp 14318 14323
imp 14324 89
imp 14325 89
all 14326
imp 14327 89
imp 14328 89
all 14329
imp 14330 89
s 5413
= 592 14332
imp 14333 89
all 14334
imp 14335 89
* 1 14332
+ 14337 142
= 5 14338
imp 14339 89
all 14340
imp 14341 89
imp 14342 89
imp 14336 14343
imp 14344 89
= 142 8270
imp 14346 89
all 14347
imp 14348 89
imp 14349 89
imp 8268 14350
imp 14351 89
= 127 8270
imp 14353 89
all 14354
imp 14355 89
imp 14356 89
imp 8268 14357
imp 14358 89
imp 14352 14359
imp 946 14360
all 14361
all 14362
imp 14363 89
imp 14345 14364
imp 14365 89
imp 14366 89
all 14367
imp 7427 446
imp 259 14369
all 14370
imp 7435 527
imp 259 14372
all 14373
* 891 142
s 14375
= 184 14376
imp 14377 89
all 14378
imp 14379 89
* 1 14376
+ 14381 17
= 5 14382
imp 14383 89
all 14384
imp 14385 89
imp 14386 89
imp 14380 14387
imp 14388 89
= 394 551
imp 14390 89
all 14391
imp 14392 89
imp 14393 89
imp 548 14394
imp 14395 89
imp 14396 565
imp 1735 14397
all 14398
all 14399
imp 14400 89
imp 14389 14401
imp 14402 89
imp 14403 89
all 14404
imp 14405 89
imp 294 14406
imp 14374 14407
imp 523 14408
imp 294 398
imp 259 14410
all 14411
= 5 9158
imp 14413 89
all 14414
imp 14415 89
imp 14416 89
imp 9156 14417
imp 14418 89
= 542 722
imp 14420 89
all 14421
imp 14422 89
imp 14423 89
imp 719 14424
imp 14425 89
= 127 722
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
imp 719 14431
imp 14432 89
imp 14426 14433
imp 541 14434
all 14435
all 14436
imp 14437 89
imp 14419 14438
imp 14439 89
imp 14440 89
all 14441
imp 14442 89
imp 393 14443
imp 14412 14444
imp 389 14445
all 14446
spec 581 1 2108
spec 580 5 14448
spec 14447 127 14449
spec 14409 17 14450
mp 255 14451 2108
mp 14371 14452 2108
= 14202 17
imp 14454 89
all 14455
imp 14456 89
= 128 14201
imp 14458 89
all 14459
imp 14460 89
+ 549 142
= 143 14462
imp 14463 89
all 14464
imp 14465 89
+ 14462 1
= 14467 5
imp 14468 89
all 14469
imp 14470 89
imp 14471 665
imp 14466 14472
spec 14131 3260 14132
spec 14473 5 14474
+ 17 394
= 14476 3260
spec 14459 394 2108
spec 4228 394 4229
mp 14477 14478 14479
intro 14480
mp 14461 14475 14481
mp 14457 14482 2108
mp 132 14453 14483
imp 8661 355
imp 4264 14485
all 14486
all 14487
imp 14488 89
imp 4282 14489
imp 14490 89
imp 14491 89
all 14492
imp 14493 89
imp 14494 89
all 14495
imp 14496 89
spec 14495 1 2108
imp 1489 14359
imp 946 14499
all 14500
all 14501
imp 14502 89
imp 14345 14503
imp 14504 89
spec 14326 17 2108
mp 14345 2108 2108
= 394 8565
imp 14508 89
all 14509
imp 14510 89
imp 14511 89
imp 8563 14512
imp 14513 89
= 142 8565
imp 14515 89
all 14516
imp 14517 89
imp 14518 89
imp 8563 14519
imp 14520 89
imp 14514 14521
imp 10871 14522
= 394 722
imp 14524 89
all 14525
imp 14526 89
imp 14527 89
imp 719 14528
imp 14529 89
imp 14426 14530
imp 4264 14531
all 14532
spec 14533 5 2108
spec 14523 1 14534
mp 946 14535 2108
* 313 1480
s 14537
= 7 14538
imp 14539 89
all 14540
imp 14541 89
* 1 14538
+ 14543 5
= 2020 14544
imp 14545 89
all 14546
imp 14547 89
imp 14548 89
imp 14542 14549
imp 14550 89
imp 14551 14514
imp 10871 14552
imp 8661 14426
imp 4264 14554
all 14555
spec 14556 5 2108
spec 14553 1 14557
mp 946 14558 2108
mp 1489 14559 2108
mp 14352 14536 14560
intro 14561
intro 14562
gen 14563
gen 14564
mp 14502 14507 14565
intro 14566
mp 14505 14506 14567
intro 14568
mp 14328 14498 14569
intro 14570
intro 14571
mp 14363 2108 2108
intro 14573
intro 14574
mp 14365 2108 14575
intro 14576
dne 14577
mp 14363 14572 14578
intro 14579
intro 14507
intro 14581
mp 14365 2108 14582
intro 14583
dne 14584
mp 14345 14580 14585
intro 14586
mp 14366 14587 2108
mp 14497 2108 14588
intro 14589
gen 14590
mp 14368 14484 14591
intro 14592
dne 14593
mp 14331 2108 14594
intro 14595
gen 14596
mp 14236 14306 14597
intro 14598
dne 14599
intro 14600
mp 14192 2108 2108
intro 14602
intro 14603
mp 14194 2108 14604
intro 14605
dne 14606
mp 14192 14601 14607
intro 14608
mp 14187 2108 2108
intro 14610
intro 14611
mp 14194 2108 14612
intro 14613
dne 14614
mp 14187 14609 14615
intro 14616
mp 14195 2108 2108
intro 14618
intro 14619
mp 14197 2108 14620
intro 14621
dne 14622
mp 14195 14617 14623
intro 14624
mp 259 2108 2108
intro 14626
intro 14627
mp 14197 2108 14628
intro 14629
dne 14630
mp 259 14625 14631
intro 14632
mp 14198 14633 2108
mp 14230 2108 14634
intro 14635
gen 14636
mp 14200 14217 14637
intro 14638
dne 14639
gen 14640
gen 14641
gen 14642
gen 14643
mp 746 14184 14644
intro 14645
imp 729 14359
imp 1313 14647
all 14648
all 14649
imp 14650 89
all 14651
imp 14652 89
imp 294 14653
all 14654
spec 14654 5 2108
mp 3476 14656 4902
intro 14657
= 184 591
imp 14659 89
all 14660
imp 14661 89
imp 14662 14647
all 14663
all 14664
imp 14665 89
all 14666
imp 14667 89
imp 453 14668
imp 14654 14669
all 14670
imp 808 681
all 14672
all 14673
imp 14674 89
all 14675
imp 14676 89
imp 13871 14677
ind 14654
= 0 348
imp 14680 89
all 14681
imp 14682 89
imp 14683 89
imp 337 14684
imp 14685 89
imp 8277 14686
imp 808 14687
all 14688
all 14689
spec 14675 0 2108
mp 14690 14691 13889
intro 14692
intro 14693
mp 14678 14679 14694
mp 294 2108 2108
imp 1489 565
imp 8010 14697
all 14698
all 14699
imp 14700 89
all 14701
imp 14702 89
imp 8572 89
all 14704
imp 729 89
all 14706
imp 14707 89
= 1480 348
imp 14709 89
all 14710
imp 14711 89
imp 14712 89
imp 337 14713
imp 14714 89
imp 14715 89
all 14716
imp 14717 89
all 14718
spec 365 394 2108
spec 14719 142 14720
spec 14708 5 14721
imp 8638 14433
imp 895 14723
all 14724
all 14725
imp 14726 89
all 14727
imp 14728 89
= 184 2002
imp 14730 89
all 14731
imp 14732 89
+ 2007 17
= 5 14734
imp 14735 89
all 14736
imp 14737 89
imp 14738 89
imp 14733 14739
imp 14740 89
imp 14530 14433
imp 713 14742
all 14743
all 14744
imp 14745 89
imp 14741 14746
imp 14747 89
imp 14748 89
all 14749
imp 7427 1380
imp 259 14751
all 14752
= 184 2138
imp 14754 89
all 14755
imp 14756 89
+ 2143 17
= 5 14758
imp 14759 89
all 14760
imp 14761 89
imp 14762 89
imp 14757 14763
imp 14764 89
= 542 1482
imp 14766 89
all 14767
imp 14768 89
imp 14769 89
imp 1479 14770
imp 14771 89
= 127 1482
imp 14773 89
all 14774
imp 14775 89
imp 14776 89
imp 1479 14777
imp 14778 89
imp 14772 14779
imp 946 14780
all 14781
all 14782
imp 14783 89
imp 14765 14784
imp 14785 89
imp 14786 89
all 14787
imp 14788 89
imp 7427 14789
imp 14753 14790
imp 1808 14791
imp 294 7496
imp 259 14793
all 14794
= 5 9130
imp 14796 89
all 14797
imp 14798 89
imp 14799 89
imp 9129 14800
imp 14801 89
= 549 8631
imp 14803 89
all 14804
imp 14805 89
imp 14806 89
imp 8629 14807
imp 14808 89
= 127 8631
imp 14810 89
all 14811
imp 14812 89
imp 14813 89
imp 8629 14814
imp 14815 89
imp 14809 14816
imp 541 14817
all 14818
all 14819
imp 14820 89
imp 14802 14821
imp 14822 89
imp 14823 89
all 14824
imp 14825 89
imp 7435 14826
imp 14795 14827
imp 4952 14828
all 14829
= 720 551
imp 14831 89
all 14832
imp 14833 89
imp 14834 89
imp 548 14835
imp 14836 89
imp 14837 565
imp 541 14838
all 14839
all 14840
imp 14841 89
imp 537 14842
imp 14843 89
imp 14844 89
all 14845
imp 14846 89
imp 294 14847
imp 530 14848
imp 523 14849
all 14850
all 14851
spec 581 5 2108
spec 14852 127 14853
spec 14830 17 14854
spec 14792 1 14855
mp 389 14856 2108
imp 7458 1380
imp 259 14858
spec 14859 1 2108
mp 259 14860 2108
= 143 542
imp 14862 89
all 14863
imp 14864 89
imp 12800 123
imp 10160 14866
spec 139 127 7611
spec 14867 394 14868
mp 393 14869 2108
mp 14865 14870 2108
mp 7435 14861 14871
intro 14872
intro 14873
gen 14874
mp 401 14857 14875
= 3286 142
imp 14877 89
all 14878
imp 14879 89
imp 13468 123
imp 8748 14881
spec 139 542 7611
spec 14882 127 14883
= 7 1987
imp 14885 89
all 14886
imp 14887 89
+ 1992 5
= 720 14889
imp 14890 89
all 14891
imp 14892 89
imp 14893 89
imp 14888 14894
imp 14895 89
imp 14896 7728
imp 1489 7788
all 14898
= 8 2020
imp 14900 89
all 14901
imp 14902 89
imp 9118 14903
all 14904
all 14905
spec 586 542 2108
spec 14906 394 14907
spec 14899 17 14908
spec 14897 1 14909
mp 8572 14910 2108
mp 7458 14884 14911
mp 14880 14912 2108
mp 393 14876 14913
imp 8661 14779
imp 3932 14915
all 14916
all 14917
imp 14918 89
all 14919
imp 14920 89
spec 14919 1 2108
= 5 394
imp 14923 89
= 542 2044
imp 14925 89
all 14926
imp 14927 89
imp 14928 89
imp 2042 14929
imp 14930 89
= 142 2044
imp 14932 89
all 14933
imp 14934 89
imp 14935 89
imp 2042 14936
imp 14937 89
imp 14931 14938
imp 2019 14939
= 394 8631
imp 14941 89
all 14942
imp 14943 89
imp 14944 89
imp 8629 14945
imp 14946 89
imp 14809 14947
imp 1735 14948
all 14949
spec 14950 5 2108
spec 14940 1 14951
mp 713 14952 2108
imp 2525 14931
imp 2019 14954
imp 2652 14809
imp 1735 14956
all 14957
spec 14958 5 2108
spec 14955 1 14959
mp 713 14960 2108
mp 8638 14961 2108
mp 14530 14953 14962
intro 14963
spec 8750 394 8751
spec 8757 394 8758
mp 895 14966 2108
mp 7608 14965 14967
mp 14924 14968 2108
mp 713 14964 14969
mp 14433 2108 14970
intro 14971
* 6 720
s 14973
= 184 14974
imp 14975 89
all 14976
imp 14977 89
* 1 14974
+ 14979 17
= 142 14980
imp 14981 89
all 14982
imp 14983 89
imp 14984 89
imp 14978 14985
imp 14986 89
subst 1054 5 394 2108 4139
= 7 2165
imp 14989 89
all 14990
imp 14991 89
+ 2170 5
= 2020 14993
imp 14994 89
all 14995
imp 14996 89
imp 14997 89
imp 14992 14998
imp 14999 89
* 2735 720
s 15001
= 7 15002
imp 15003 89
all 15004
imp 15005 89
* 1 15002
+ 15007 5
= 142 15008
imp 15009 89
all 15010
imp 15011 89
imp 15012 89
imp 15006 15013
imp 15014 89
= 592 2165
imp 15016 89
all 15017
imp 15018 89
+ 2170 142
= 2020 15020
imp 15021 89
all 15022
imp 15023 89
imp 15024 89
imp 15019 15025
imp 15026 89
* 2735 2020
s 15028
= 2670 15029
imp 15030 89
all 15031
imp 15032 89
* 1 15029
+ 15034 394
= 2027 15035
imp 15036 89
all 15037
imp 15038 89
imp 15039 89
imp 15033 15040
imp 15041 89
= 7 15029
imp 15043 89
all 15044
imp 15045 89
+ 15034 5
= 2027 15047
imp 15048 89
all 15049
imp 15050 89
imp 15051 89
imp 15046 15052
imp 15053 89
imp 15054 3121
imp 15042 15055
* 4088 2027
s 15057
= 184 15058
imp 15059 89
all 15060
imp 15061 89
* 1 15058
+ 15063 17
= 2350 15064
imp 15065 89
all 15066
imp 15067 89
imp 15068 89
imp 15062 15069
imp 15070 89
= 7 15058
imp 15072 89
all 15073
imp 15074 89
+ 15063 5
= 2350 15076
imp 15077 89
all 15078
imp 15079 89
imp 15080 89
imp 15075 15081
imp 15082 89
imp 15083 119
imp 15071 15084
all 15085
spec 2406 394 2428
spec 15086 127 15087
spec 15056 1 15088
mp 15027 15089 2108
mp 15000 15090 2108
subst 15015 127 1 15091 2108
intro 15092
* 6 2020
s 15094
= 184 15095
imp 15096 89
all 15097
imp 15098 89
* 1 15095
+ 15100 17
= 2027 15101
imp 15102 89
all 15103
imp 15104 89
imp 15105 89
imp 15099 15106
imp 15107 89
refl 394
law 15109
subst 7531 394 5 14988 15110
subst 15108 5 394 15111 2108
mp 15000 15093 15112
subst 14987 394 5 14988 15113
mp 14433 2108 15114
intro 15115
mp 14924 14972 15116
intro 15117
dne 15118
intro 15119
intro 15120
gen 15121
gen 15122
mp 14726 14922 15123
intro 15124
intro 15125
mp 14745 2108 2108
intro 15127
intro 15128
mp 14747 2108 15129
intro 15130
dne 15131
mp 14745 15126 15132
intro 15133
mp 14741 2108 2108
intro 15135
intro 15136
mp 14747 2108 15137
intro 15138
dne 15139
mp 14741 15134 15140
intro 15141
mp 14748 15142 2108
mp 14921 2108 15143
intro 15144
gen 15145
mp 14750 14914 15146
intro 15147
dne 15148
mp 14729 2108 15149
intro 15150
gen 15151
mp 14705 14722 15152
intro 15153
dne 15154
mp 14703 2108 15155
intro 15156
gen 15157
mp 14652 14696 15158
intro 15159
dne 15160
intro 15161
= 25 183
imp 15163 89
all 15164
imp 15165 89
imp 201 123
imp 15166 15167
spec 139 208 7611
spec 15168 17 15169
spec 117 1 2108
mp 117 15170 15171
mp 453 15172 2108
mp 294 15162 15173
intro 15174
intro 15175
gen 15176
mp 14671 14695 15177
mp 14655 14658 15178
intro 15179
intro 15180
intro 15181
gen 15182
gen 15183
gen 15184
gen 15185
mp 694 14646 15186
intro 15187
+ 500 5
= 15189 394
imp 15190 89
all 15191
imp 15192 89
imp 15193 89
imp 646 15194
imp 15195 89
+ 500 17
= 15197 394
imp 15198 89
all 15199
imp 15200 89
imp 15201 89
imp 490 15202
imp 15203 89
= 695 2002
imp 15205 89
all 15206
imp 15207 89
* 2002 1
+ 15209 127
= 15210 542
imp 15211 89
all 15212
imp 15213 89
imp 15214 89
imp 15208 15215
imp 15216 89
+ 15209 5
= 15218 542
imp 15219 89
all 15220
imp 15221 89
imp 15222 89
imp 2006 15223
imp 15224 89
imp 15225 1270
imp 15217 15226
* 2138 1
+ 15228 17
= 15229 549
imp 15230 89
all 15231
imp 15232 89
imp 15233 89
imp 14757 15234
imp 15235 89
+ 15228 5
= 15237 549
imp 15238 89
all 15239
imp 15240 89
imp 15241 89
imp 2142 15242
imp 15243 89
imp 15244 119
imp 15236 15245
all 15246
= 617 720
imp 15248 89
all 15249
imp 15250 89
imp 15251 89
imp 616 15252
imp 15253 89
= 319 720
imp 15255 89
all 15256
imp 15257 89
imp 15258 89
imp 317 15259
imp 15260 89
imp 15261 119
imp 15254 15262
all 15263
all 15264
spec 636 142 2108
spec 15265 332 15266
spec 15247 5 15267
spec 15227 1 15268
imp 2015 15225
* 544 1
+ 15271 5
= 15272 549
imp 15273 89
all 15274
imp 15275 89
imp 15276 89
imp 548 15277
imp 15278 89
imp 558 15279
all 15280
= 720 348
imp 15282 89
all 15283
imp 15284 89
imp 15285 89
imp 337 15286
imp 15287 89
= 339 720
imp 15289 89
all 15290
imp 15291 89
imp 15292 89
imp 337 15293
imp 15294 89
imp 15288 15295
all 15296
all 15297
spec 641 142 2108
spec 15298 127 15299
spec 15281 17 15300
spec 15270 5 15301
mp 499 15302 2108
mp 15204 15269 15303
spec 15270 1 15301
mp 654 15305 2108
mp 15196 15304 15306
intro 15307
intro 15308
gen 15309
gen 15310
gen 15311
gen 15312
gen 15313
mp 661 15188 15314
intro 15315
mp 337 2108 2108
intro 15317
intro 15318
mp 354 2108 15319
intro 15320
dne 15321
mp 337 2108 15322
mp 352 2108 2108
intro 15324
intro 15325
mp 354 2108 15326
intro 15327
dne 15328
spec 15199 1 2108
* 458 5
+ 15331 17
= 15332 1
subst 7524 142 348 2108 11197
= 15332 42
= 500 491
spec 66 333 2108
spec 15336 1 15337
refl 339
law 15339
subst 15335 338 347 15338 15340
subst 15333 348 142 15334 15341
mp 340 15330 15342
intro 15343
mp 15201 2108 15344
intro 15345
gen 15346
mp 351 15329 15347
intro 15348
dne 15349
mp 343 15323 15350
intro 15351
intro 15352
gen 15353
gen 15354
gen 15355
gen 15356
mp 642 15316 15357
intro 15358
imp 603 89
all 15360
+ 598 17
= 599 15362
= 5658 4227
= 142 127
imp 15364 15365
spec 11190 17 11191
spec 15366 598 15367
+ 13303 142
= 15369 1
* 593 1
+ 15371 127
+ 13303 127
= 15372 15373
= 695 593
imp 15375 89
all 15376
imp 15377 89
= 592 891
imp 15379 89
all 15380
imp 15381 89
+ 966 127
= 15383 542
+ 15371 142
= 15385 542
imp 15386 219
imp 15384 15387
imp 15382 15388
= 2670 2735
imp 15390 89
all 15391
imp 15392 89
+ 1739 142
= 15394 549
* 891 1
+ 15396 394
= 15397 549
imp 15398 219
imp 15395 15399
imp 15393 15400
all 15401
= 2860 4088
imp 15403 89
all 15404
imp 15405 89
+ 4268 394
= 15407 720
* 2735 1
+ 15409 17
= 15410 720
imp 15411 219
imp 15408 15412
imp 15406 15413
all 15414
all 15415
= 592 4953
imp 15417 89
all 15418
imp 15419 89
+ 4302 127
= 15421 1480
* 4088 1
+ 15423 17
= 15424 1480
imp 15425 219
imp 15422 15426
imp 15420 15427
all 15428
all 15429
all 15430
all 11121
spec 611 394 2108
spec 15432 142 15433
spec 15431 17 15434
spec 15416 127 15435
spec 15402 1 15436
spec 15389 5 15437
mp 15378 15438 2108
mp 603 15439 2108
mp 600 15440 2108
mp 123 14029 15441
= 2670 891
imp 15443 89
all 15444
imp 15445 89
= 15369 542
= 15372 542
imp 15448 294
imp 15447 15449
imp 15446 15450
= 2860 2735
imp 15452 89
all 15453
imp 15454 89
+ 1739 394
= 15456 549
+ 15396 142
= 15458 549
imp 15459 219
imp 15457 15460
imp 15455 15461
all 15462
= 2930 4088
imp 15464 89
all 15465
imp 15466 89
+ 4268 542
= 15468 720
imp 15469 15412
imp 15467 15470
all 15471
all 15472
spec 15431 127 15434
spec 15473 17 15474
spec 15463 5 15475
spec 15451 1 15476
mp 597 15477 2108
mp 600 15478 2108
mp 603 15479 2108
mp 219 15442 15480
subst 1054 5 1 15481 4139
subst 1565 1 5 15482 2557
refl 15362
law 15484
subst 15374 5 1 15483 15485
= 1 15383
refl 602
law 15488
subst 15487 602 394 2108 15489
subst 7874 602 15362 15486 15490
subst 15370 394 15362 15491 2108
mp 15363 15368 15492
mp 7088 2108 15493
intro 15494
gen 15495
mp 15361 2108 15496
intro 15497
dne 15498
mp 37 2108 15499
intro 15500
gen 15501
mp 620 2108 15502
intro 15503
dne 15504
intro 15505
mp 628 2108 2108
intro 15507
intro 15508
mp 630 2108 15509
intro 15510
dne 15511
mp 628 15506 15512
intro 15513
mp 317 2108 2108
intro 15515
intro 15516
mp 630 2108 15517
intro 15518
dne 15519
mp 317 15514 15520
intro 15521
mp 631 15522 2108
intro 15523
mp 621 2108 2108
intro 15525
intro 15526
mp 623 2108 15527
intro 15528
dne 15529
mp 621 15524 15530
intro 15531
intro 13225
intro 15533
mp 623 2108 15534
intro 15535
dne 15536
mp 616 15532 15537
intro 15538
mp 624 15539 2108
intro 15540
intro 15541
gen 15542
gen 15543
gen 15544
gen 15545
mp 637 15359 15546
intro 15547
s 15369
+ 15549 1
= 15550 15369
imp 15551 89
all 15552
imp 15553 89
spec 196 599 2108
+ 15383 1
= 15556 15369
imp 15557 89
all 15558
imp 15559 89
= 15550 15383
imp 15561 89
all 15562
imp 15563 89
+ 13615 394
s 15565
+ 15566 1
+ 5703 142
= 15567 15568
imp 15569 89
all 15570
imp 15571 89
+ 15568 1
= 15573 5
imp 15574 89
all 15575
imp 15576 89
= 15567 5
imp 15578 89
all 15579
imp 15580 89
imp 15577 15581
imp 15572 15582
* 2735 142
+ 15584 542
s 15585
+ 15586 1
= 15587 17
imp 15588 89
all 15589
imp 15590 89
= 15587 5
imp 15592 89
all 15593
imp 15594 89
imp 123 15595
imp 15591 15596
all 15597
s 599
spec 140 15599 2108
spec 15598 602 15600
spec 15583 599 15601
+ 13303 593
+ 15603 1
= 15604 15383
imp 15605 89
all 15606
imp 15607 89
= 15550 15603
imp 15609 89
all 15610
imp 15611 89
+ 13615 891
= 15567 15613
imp 15614 89
all 15615
imp 15616 89
+ 15613 1
= 15618 5
imp 15619 89
all 15620
imp 15621 89
imp 15622 15581
imp 15617 15623
+ 598 591
spec 15598 15625 15600
spec 15624 602 15626
+ 13303 591
+ 15628 1
= 15629 15603
imp 15630 89
all 15631
imp 15632 89
= 15550 15628
imp 15634 89
all 15635
imp 15636 89
+ 13615 593
= 15567 15638
imp 15639 89
all 15640
imp 15641 89
+ 15638 1
= 15643 5
imp 15644 89
all 15645
imp 15646 89
imp 15647 15581
imp 15642 15648
+ 598 313
spec 15598 15650 15600
spec 15649 15625 15651
= 15599 15650
= 15549 1
imp 15654 15581
spec 125 15599 2108
spec 15655 15650 15656
= 1 15628
addS 598 127
law 15659
refl 15650
law 15661
subst 15658 15650 15599 15660 15662
mp 15653 15657 15663
mp 15637 15652 15664
+ 13303 1
= 15666 13303
imp 15667 89
all 15668
imp 15669 89
+ 13615 1
= 15671 13615
imp 15672 89
all 15673
imp 15674 89
+ 13615 5
= 15643 15676
imp 15677 89
all 15678
imp 15679 89
imp 2674 15680
imp 15675 15681
+ 15584 1
= 15683 15584
imp 15684 89
all 15685
imp 15686 89
+ 15584 17
+ 15688 1
+ 15584 5
= 15689 15690
imp 15691 89
all 15692
imp 15693 89
imp 123 15694
imp 15687 15695
all 15696
+ 8928 1
= 15698 127
imp 15699 89
all 15700
imp 15701 89
+ 8928 17
+ 15703 1
= 15704 150
imp 15705 89
all 15706
imp 15707 89
imp 123 15708
imp 15702 15709
all 15710
all 15711
spec 159 598 2108
spec 15712 598 15713
spec 15697 313 15714
spec 15682 591 15715
spec 107 598 2108
mp 15670 15716 15717
mp 597 15718 2108
mp 15633 15665 15719
mp 15612 15627 15720
+ 966 1
= 15722 15383
imp 15723 89
all 15724
imp 15725 89
= 15604 966
imp 15727 89
all 15728
imp 15729 89
= 15618 5703
imp 15731 89
all 15732
imp 15733 89
= 5704 5
imp 15735 89
all 15736
imp 15737 89
imp 15738 15622
imp 15734 15739
+ 15584 2735
+ 15741 1
= 15742 17
imp 15743 89
all 15744
imp 15745 89
= 15742 5
imp 15747 89
all 15748
imp 15749 89
imp 123 15750
imp 15746 15751
all 15752
spec 140 15625 2108
spec 15753 601 15754
spec 15740 602 15755
* 593 183
+ 15757 1
= 15758 966
imp 15759 89
all 15760
imp 15761 89
= 15604 15757
imp 15763 89
all 15764
imp 15765 89
* 891 313
= 15618 15767
imp 15768 89
all 15769
imp 15770 89
+ 15767 1
= 15772 5
imp 15773 89
all 15774
imp 15775 89
imp 15776 15622
imp 15771 15777
* 591 6
spec 15753 15779 15754
spec 15778 601 15780
= 15625 15779
= 15603 1
imp 15783 15622
spec 125 15625 2108
spec 15784 15779 15785
= 1 15757
mulS 591 5
law 15788
refl 15779
law 15790
subst 15787 15779 15625 15789 15791
mp 15782 15786 15792
mp 15766 15781 15793
= 15772 1739
imp 15795 89
all 15796
imp 15797 89
imp 2155 15798
imp 13614 15799
= 2930 2735
imp 15801 89
all 15802
imp 15803 89
= 5713 4268
imp 15805 89
all 15806
imp 15807 89
imp 123 15808
imp 15804 15809
all 15810
= 7972 127
imp 15812 89
all 15813
imp 15814 89
* 4088 17
+ 15816 1
= 15817 163
imp 15818 89
all 15819
imp 15820 89
imp 123 15821
imp 15815 15822
all 15823
all 15824
spec 172 591 2108
spec 15825 591 15826
spec 15811 6 15827
spec 15800 1 15828
mp 13610 15829 13648
mp 201 15830 2108
mp 15762 15794 15831
mp 15730 15756 15832
= 602 602
spec 15724 17 2108
mp 15834 15835 15489
intro 15836
mp 15726 15833 15837
mp 15608 15721 15838
mp 15564 15602 15839
= 602 599
= 15383 1
imp 15842 15577
spec 125 602 2108
spec 15843 599 15844
= 1 15369
refl 599
law 15847
subst 15846 599 394 2108 15848
subst 15842 394 599 15849 2108
mp 15841 15845 15850
mp 15560 15840 15851
mp 15554 15555 15852
intro 15853
spec 589 1 2108
spec 588 5 15855
mp 763 15856 2108
mp 201 15854 15857
intro 15858
dne 15859
intro 15860
intro 15861
intro 15862
gen 15863
gen 15864
gen 15865
gen 15866
gen 15867
gen 15868
mp 612 15548 15869
intro 15870
imp 1565 89
spec 225 1 2108
spec 224 5 15873
mp 219 15874 12937
imp 1270 136
spec 125 5 2108
spec 15876 1 15877
subst 1565 1 5 2108 2557
mp 119 15878 15879
mp 123 2108 15880
intro 15881
mp 15872 15875 15882
intro 15883
gen 15884
gen 15885
mp 590 15871 15886
intro 15887
+ 5 347
= 15889 142
spec 10158 347 2108
* 5 458
+ 17 15892
= 15893 1
spec 4736 347 4737
subst 15894 348 142 15334 15895
mp 15890 15891 15896
intro 15897
mp 10160 2108 15898
intro 15899
gen 15900
mp 351 15329 15901
intro 15902
dne 15903
intro 15904
gen 15905
gen 15906
gen 15907
gen 15908
mp 587 15888 15909
intro 15910
s 11145
* 15912 1
* 2002 17
s 15914
= 15913 15915
imp 15916 89
all 15917
imp 15918 89
imp 1222 15919
all 15920
imp 15921 89
all 15922
imp 219 398
imp 259 15924
all 15925
* 6 542
s 15927
* 15928 1
* 8559 17
s 15930
= 15929 15931
imp 15932 89
all 15933
imp 15934 89
imp 453 15935
all 15936
imp 15937 89
all 15938
imp 15939 89
imp 15926 15940
imp 389 15941
spec 472 17 2108
spec 15942 5 15943
mp 523 15944 2108
mp 530 15945 2108
+ 2007 127
= 5 15947
imp 15948 89
all 15949
imp 15950 89
imp 15951 89
imp 15208 15952
imp 15953 89
imp 729 14433
imp 713 15955
all 15956
all 15957
imp 15958 89
imp 15954 15959
imp 15960 89
imp 15961 89
all 15962
imp 15963 89
s 15331
* 457 394
+ 15966 17
* 15965 15967
+ 394 15968
= 15969 492
imp 15970 89
all 15971
imp 15972 89
imp 15973 89
imp 490 15974
imp 15975 89
* 2138 127
s 15977
* 2137 549
+ 15979 142
* 15978 15980
+ 549 15981
= 15982 551
imp 15983 89
all 15984
imp 15985 89
imp 15986 89
imp 548 15987
imp 15988 89
imp 558 15989
imp 541 15990
all 15991
all 15992
imp 15993 89
imp 15976 15994
imp 15995 89
s 338
* 332 142
+ 15998 5
* 15997 15999
+ 142 16000
spec 15962 16001 2108
= 25 457
imp 16003 89
all 16004
imp 16005 89
imp 136 8756
spec 190 5 2108
spec 16007 332 16008
= 143 457
imp 16010 89
all 16011
imp 16012 89
imp 12800 136
imp 11066 16014
= 143 17
imp 16016 89
all 16017
imp 16018 89
imp 123 665
imp 16019 16020
all 16021
spec 140 5 2108
spec 16022 127 16023
spec 16015 332 16024
mp 10079 16025 2108
+ 4789 1
= 16027 457
imp 16028 89
all 16029
imp 16030 89
= 143 4789
imp 16032 89
all 16033
imp 16034 89
= 2117 1971
imp 16036 89
all 16037
imp 16038 89
+ 1971 1
= 16040 5
imp 16041 89
all 16042
imp 16043 89
imp 16044 12800
imp 16039 16045
= 2159 17
imp 16047 89
all 16048
imp 16049 89
imp 123 3312
imp 16050 16051
all 16052
spec 140 127 2108
spec 16053 4715 16054
spec 16046 332 16055
= 127 4715
spec 12821 4715 12822
= 1 4789
spec 56 127 2108
refl 4715
law 16061
subst 16059 4715 127 16060 16062
mp 16057 16058 16063
mp 16035 16056 16064
= 16040 598
imp 16066 89
all 16067
imp 16068 89
imp 12800 16069
imp 11026 16070
= 246 593
imp 16072 89
all 16073
imp 16074 89
+ 4704 1
= 16076 966
imp 16077 89
all 16078
imp 16079 89
imp 123 16080
imp 16075 16081
all 16082
= 16076 163
imp 16084 89
all 16085
imp 16086 89
imp 123 16087
imp 523 16088
all 16089
all 16090
spec 172 51 2108
spec 16091 183 16092
spec 16083 127 16093
spec 16071 127 16094
spec 250 17 2108
mp 11022 16095 16096
mp 2116 16097 3537
mp 16031 16065 16098
mp 16013 16026 16099
mp 16006 16009 16100
mp 490 2108 16101
* 1 15999
+ 16103 142
* 16104 333
+ 16105 5
= 16001 16106
spec 15971 16104 2108
s 500
* 16109 15967
+ 394 16110
* 1 15967
+ 16112 394
* 16113 458
+ 16114 17
= 16111 16115
s 15209
* 2001 542
+ 16118 5
* 16117 16119
+ 542 16120
* 1 16119
+ 16122 542
* 16123 2002
+ 16124 5
= 16121 16125
all 16126
s 15228
* 2137 17
+ 16129 5
* 16128 16130
+ 17 16131
* 1 16130
+ 16133 17
* 16134 2138
+ 16135 5
= 16132 16136
all 16137
all 16138
spec 485 332 2108
spec 16139 142 16140
spec 16127 5 16141
spec 16116 1 16142
mp 16107 16108 16143
intro 16144
mp 15973 16102 16145
intro 16146
mp 15976 2108 16147
= 15271 15981
imp 16149 89
all 16150
imp 16151 89
* 9093 1
= 16153 5
imp 16154 89
all 16155
imp 16156 89
+ 720 5
= 16158 9130
imp 16159 89
all 16160
imp 16161 89
imp 16162 89
imp 9129 16163
imp 16164 89
imp 16157 16165
imp 9137 16166
+ 16118 127
* 15915 16168
= 184 9139
imp 16170 89
all 16171
imp 16172 89
+ 9144 17
= 1480 16174
imp 16175 89
all 16176
imp 16177 89
imp 16178 89
imp 16173 16179
imp 16180 89
* 9139 1
= 16182 5
imp 16183 89
all 16184
imp 16185 89
+ 1480 5
= 16187 16174
imp 16188 89
all 16189
imp 16190 89
imp 16191 89
imp 16173 16192
imp 16193 89
imp 16186 16194
imp 16181 16195
all 16196
= 184 14538
imp 16198 89
all 16199
imp 16200 89
+ 14543 17
= 2020 16202
imp 16203 89
all 16204
imp 16205 89
imp 16206 89
imp 16201 16207
imp 16208 89
* 14538 1
= 16210 5
imp 16211 89
all 16212
imp 16213 89
+ 2020 5
= 16215 16202
imp 16216 89
all 16217
imp 16218 89
imp 16219 89
imp 16201 16220
imp 16221 89
imp 16214 16222
imp 16209 16223
all 16224
all 16225
= 2027 492
imp 16227 89
all 16228
imp 16229 89
imp 16230 89
imp 490 16231
imp 16232 89
+ 2027 5
= 16234 492
imp 16235 89
all 16236
imp 16237 89
imp 16238 89
imp 490 16239
imp 16240 89
imp 504 16241
imp 16233 16242
all 16243
all 16244
all 16245
spec 518 542 2108
spec 16246 394 16247
spec 16226 5 16248
spec 16197 1 16249
spec 16167 16169 16250
mp 558 16251 2108
= 15271 15978
imp 16253 89
all 16254
imp 16255 89
* 2180 142
s 16257
= 16153 16258
imp 16259 89
all 16260
imp 16261 89
* 16258 5
= 16153 16263
imp 16264 89
all 16265
imp 16266 89
imp 16262 16267
= 16182 17
imp 16269 89
all 16270
imp 16271 89
= 16182 69
imp 16273 89
all 16274
imp 16275 89
imp 16272 16276
all 16277
spec 279 15912 2108
spec 16278 15915 16279
spec 16268 16168 16280
* 6 549
s 16282
* 16283 1
= 16284 16258
imp 16285 89
all 16286
imp 16287 89
imp 10618 16288
spec 16289 5 2108
mp 541 16290 2108
mp 16256 16281 16291
mp 16152 16252 16292
intro 16293
intro 16294
gen 16295
gen 16296
mp 15993 16148 16297
intro 16298
mp 15996 16002 16299
intro 16300
mp 15964 2108 16301
intro 16302
gen 16303
mp 15923 15946 16304
intro 16305
dne 16306
intro 16307
intro 16308
intro 16309
gen 16310
gen 16311
gen 16312
gen 16313
mp 582 15911 16314
intro 16315
mp 490 2108 2108
intro 16317
intro 16318
mp 498 2108 16319
intro 16320
dne 16321
mp 490 2108 16322
mp 496 2108 2108
intro 16324
intro 16325
mp 498 2108 16326
intro 16327
dne 16328
+ 542 17
= 16330 15947
imp 16331 89
all 16332
imp 16333 89
= 15209 17
imp 16335 89
all 16336
+ 549 127
+ 2143 142
= 16338 16339
imp 16340 89
all 16341
imp 16342 89
* 8 2002
+ 16344 127
= 16330 16345
spec 16341 8 2108
* 18 2138
+ 16348 142
= 4227 16349
* 5 2002
+ 16351 127
subst 7830 542 16352 2108 7845
* 17 2138
+ 16354 142
+ 16355 1
= 16356 16349
* 2138 5
= 1 16358
refl 15209
law 16360
subst 16359 15209 17 2108 16361
subst 1035 17 15209 16362 3077
+ 16355 16358
= 16364 1
* 1 9613
* 5 9613
+ 859 127
+ 16367 16368
+ 5 16369
+ 4037 16370
+ 16366 16371
+ 1 16372
= 1 16349
= 16349 1
+ 16367 859
+ 5 16376
+ 4037 16377
+ 16366 16378
+ 1 16379
+ 16380 127
* 5 9678
* 17 9678
+ 16383 7089
+ 17 16384
+ 809 16385
+ 16382 16386
+ 5 16387
+ 16388 142
= 16389 1
+ 16379 127
+ 1 16391
+ 16387 142
+ 5 16393
= 16394 8
= 16393 1
+ 16378 127
+ 16366 16397
+ 16386 142
+ 16382 16399
+ 16382 1
= 16400 16401
= 16399 1
+ 16377 127
+ 4037 16404
+ 16385 142
+ 809 16406
+ 809 1
= 16407 16408
= 16406 1
+ 16376 127
+ 5 16411
+ 16384 142
+ 17 16413
= 16414 25
+ 16384 1
+ 7089 1
+ 16383 16417
= 16416 16418
* 542 549
* 127 16420
+ 16421 5
+ 16422 1
+ 16421 8
= 16423 16424
all 16425
spec 23 16367 2108
spec 16426 859 16427
spec 16419 127 16428
refl 16412
law 16430
subst 16415 16411 16369 16429 16431
+ 16385 1
+ 17 16416
= 16433 16434
+ 127 8
= 174 16436
all 16437
spec 23 5 2108
spec 16438 16376 16439
spec 16435 127 16440
subst 16410 16412 16370 16432 16441
refl 16405
law 16443
subst 16409 16404 16370 16442 16444
+ 16386 1
+ 809 16433
= 16446 16447
+ 7888 5
+ 16449 1
+ 7888 8
= 16450 16451
all 16452
spec 23 4037 2108
spec 16453 16377 16454
spec 16448 127 16455
subst 16403 16405 16371 16445 16456
refl 16398
law 16458
subst 16402 16397 16371 16457 16459
+ 16387 1
+ 16382 16446
= 16461 16462
* 17 16420
+ 16464 5
+ 16465 1
+ 16464 8
= 16466 16467
all 16468
spec 23 16366 2108
spec 16469 16378 16470
spec 16463 127 16471
subst 16396 16398 16372 16460 16472
refl 16392
law 16474
subst 16395 16391 16372 16473 16475
+ 16388 1
+ 5 16461
= 16477 16478
spec 23 1 2108
spec 22 16379 16480
spec 16479 127 16481
subst 16390 16392 16373 16476 16482
= 16349 5658
= 16348 1
+ 9613 394
+ 51 16486
* 13 16487
+ 9678 542
+ 51 16489
* 12654 16490
= 16491 1
+ 16366 4037
+ 1 16493
+ 16494 16377
+ 16382 809
+ 5 16496
+ 16497 16385
= 16498 1
+ 16493 16377
+ 1 16500
+ 16496 16385
+ 5 16502
= 16503 8
+ 16496 1
+ 16382 16408
= 16505 16506
spec 16469 4037 16470
spec 16507 16377 16508
refl 16501
law 16510
subst 16504 16500 16379 16509 16511
+ 16497 1
+ 5 16505
= 16513 16514
spec 22 16493 16480
spec 16515 16377 16516
subst 16499 16501 16380 16512 16517
* 1 16487
* 5 16487
+ 16519 16520
* 5 16490
* 17 16490
+ 16522 16523
= 16524 1
+ 16494 16520
+ 16497 16523
= 16527 16513
= 16523 1
* 5 16486
+ 3390 16530
* 17 16489
+ 9382 16532
= 16533 1
+ 5 16530
+ 17 16532
= 16536 25
+ 9678 1
* 17 16538
+ 16383 70
= 16539 16540
* 127 8
+ 163 268
= 16542 16543
all 16544
spec 74 5 2108
spec 16545 9613 16546
spec 16541 394 16547
refl 16535
law 16549
subst 16537 16530 16376 16548 16550
+ 1 16532
= 16533 16552
refl 16531
law 16554
subst 16553 3390 5 6333 16555
subst 16534 16535 16377 16551 16556
* 17 246
+ 9382 70
= 16558 16559
spec 16545 51 16546
spec 16560 16486 16561
subst 16529 16531 16377 16557 16562
refl 16526
law 16564
subst 16528 16520 16377 16563 16565
+ 1 16523
= 16524 16567
= 16522 1
* 1 16486
+ 52 16570
* 5 16489
+ 3390 16572
= 16573 1
+ 1 16570
+ 5 16572
= 16576 8
* 5 16538
+ 16382 59
= 16578 16579
spec 73 9613 3409
spec 16580 394 16581
refl 16575
law 16583
subst 16577 16570 16493 16582 16584
+ 1 16572
= 16573 16586
refl 16571
law 16588
subst 16587 52 1 3396 16589
subst 16574 16575 16494 16585 16590
spec 3408 16486 3410
subst 16569 16571 16494 16591 16592
refl 16521
law 16594
subst 16568 16519 16494 16593 16595
subst 16525 16526 16495 16566 16596
* 12654 1
+ 59 70
= 16598 16599
spec 80 1 2108
spec 79 5 16601
spec 16600 16487 16602
subst 16492 16521 16495 16597 16603
subst 16492 16495 16380 16518 16604
* 13 2002
* 12654 2138
= 16607 16598
= 2138 1
+ 16486 51
+ 16489 51
= 16611 1
+ 51 394
+ 9613 16613
+ 9678 246
+ 51 16538
= 16615 16616
+ 16420 8
+ 16420 1
+ 5 16619
= 16618 16620
all 16621
spec 34 9613 2108
spec 16622 51 16623
spec 16617 394 16624
+ 9613 6625
+ 542 51
+ 9678 16627
= 16628 16538
spec 12312 51 12313
refl 16626
law 16631
subst 16629 6625 16613 16630 16632
+ 16489 1
+ 9678 2159
= 16634 16635
+ 16420 5
+ 16637 1
= 16638 16618
all 16639
spec 23 9613 2108
spec 16640 394 16641
spec 16636 51 16642
subst 16612 16626 16614 16633 16643
subst 16612 16614 16487 16625 16644
s 16486
= 1 16611
+ 16486 0
s 16648
+ 16489 0
s 16650
= 16651 208
add0 16486
law 16653
refl 16649
law 16655
subst 16652 16648 16486 16654 16656
addS 16486 0
law 16658
subst 16612 16649 16646 16657 16659
refl 16610
law 16661
subst 16647 16610 16646 16660 16662
= 2138 208
= 2137 1
* 5626 394
* 16613 542
= 16667 1
+ 394 9613
spec 12312 9613 12313
+ 1971 9613
* 51 542
+ 16672 9678
+ 1 9678
= 16673 16674
spec 56 394 2108
refl 16671
law 16677
subst 16675 1971 394 16676 16678
* 16613 1
+ 55 1127
= 16680 16681
spec 5650 142 5651
spec 16682 394 16683
subst 16668 16671 16669 16679 16684
subst 16668 16669 16486 16670 16685
= 2137 6399
= 593 1
= 1 6625
= 6625 1
= 6244 208
add0 142
law 16692
refl 5666
law 16694
subst 16691 5665 142 16693 16695
addS 142 0
law 16697
subst 16690 5666 591 16696 16698
refl 5662
law 16700
subst 16689 5662 591 16699 16701
subst 16688 5662 5626 6628 16702
refl 2001
law 16704
subst 16687 591 5626 16703 16705
subst 16665 16666 16486 16686 16706
refl 2002
law 16708
subst 16664 2001 16486 16707 16709
subst 16609 16646 16610 16663 16710
subst 16609 16610 16487 16645 16711
refl 16606
law 16713
subst 16608 2002 16487 16712 16714
= 16348 2143
refl 16344
law 16717
subst 16716 8 13 12676 16718
subst 16485 16606 16488 16715 16719
subst 16485 16488 16380 16605 16720
refl 16345
law 16722
subst 16484 16344 16380 16721 16723
subst 16375 16381 16373 16483 16724
subst 16374 16345 16373 16725 16723
+ 16370 16494
+ 7089 142
+ 16383 16728
+ 17 16729
+ 16730 16497
= 16731 1
+ 4037 16369
+ 16366 16733
+ 1 16734
+ 5 16735
+ 809 16729
+ 16382 16737
+ 5 16738
+ 17 16739
= 16740 1
+ 5 16734
+ 1 16742
+ 17 16738
+ 5 16744
= 16745 8
= 16744 1
+ 5 16733
+ 16366 16748
+ 17 16737
+ 16382 16750
= 16751 16401
+ 17 16408
+ 809 25
= 16753 16754
+ 5 128
= 16436 16756
all 16757
spec 34 5 2108
spec 16758 4037 16759
spec 16755 16369 16760
refl 16749
law 16762
subst 16752 16748 16371 16761 16763
+ 17 16401
+ 16382 25
= 16765 16766
spec 16758 16366 16759
spec 16767 16733 16768
subst 16747 16749 16372 16764 16769
refl 16743
law 16771
subst 16746 16742 16372 16770 16772
spec 16758 1 16759
spec 32 16734 16774
subst 16741 16743 16373 16773 16775
+ 16369 16494
+ 5 16777
+ 16729 16497
+ 17 16779
= 16780 25
= 16779 1
+ 4037 16368
+ 16366 16783
+ 1 16784
+ 16367 16785
+ 809 16728
+ 16382 16787
+ 5 16788
+ 16383 16789
= 16790 1
+ 16367 16784
+ 1 16792
+ 16383 16788
+ 5 16794
= 16795 8
= 16794 1
+ 16367 16783
+ 16366 16798
+ 16383 16787
+ 16382 16800
= 16801 16401
+ 16383 16408
+ 16383 1
+ 809 16804
= 16803 16805
+ 16421 1
+ 5 16807
= 16424 16808
all 16809
spec 34 16367 2108
spec 16810 4037 16811
spec 16806 16368 16812
refl 16799
law 16814
subst 16802 16798 16733 16813 16815
+ 16383 16401
+ 16382 16804
= 16817 16818
spec 16810 16366 16811
spec 16819 16783 16820
subst 16797 16799 16734 16816 16821
refl 16793
law 16823
subst 16796 16792 16734 16822 16824
+ 16383 8
+ 5 16804
= 16826 16827
spec 16810 1 16811
spec 16828 16784 16829
subst 16791 16793 16735 16825 16830
+ 16368 16494
+ 16367 16832
+ 16728 16497
+ 16383 16834
= 16835 16804
= 16834 1
+ 4037 127
+ 16366 16838
+ 1 16839
+ 859 16840
+ 809 142
+ 16382 16842
+ 5 16843
+ 7089 16844
= 16845 1
+ 859 16839
+ 1 16847
+ 7089 16843
+ 5 16849
= 16850 8
= 16849 1
+ 859 16838
+ 16366 16853
+ 7089 16842
+ 16382 16855
= 16856 16401
+ 7089 16408
+ 809 16417
= 16858 16859
+ 7248 8
+ 7248 1
+ 5 16862
= 16861 16863
all 16864
spec 34 859 2108
spec 16865 4037 16866
spec 16860 127 16867
refl 16854
law 16869
subst 16857 16853 16783 16868 16870
+ 7089 16401
+ 16382 16417
= 16872 16873
spec 16865 16366 16866
spec 16874 16838 16875
subst 16852 16854 16784 16871 16876
refl 16848
law 16878
subst 16851 16847 16784 16877 16879
+ 7089 8
+ 5 16417
= 16881 16882
spec 16865 1 16866
spec 16883 16839 16884
subst 16846 16848 16785 16880 16885
+ 127 16494
+ 859 16887
+ 142 16497
+ 7089 16889
= 16890 16417
= 16889 1
+ 127 16493
+ 1 16893
+ 142 16496
+ 5 16895
= 16896 8
= 16895 1
+ 127 4037
+ 16366 16899
+ 142 809
+ 16382 16901
= 16902 16401
spec 5659 4037 5660
refl 16900
law 16905
subst 16903 16899 16838 16904 16906
+ 142 16401
+ 16382 143
= 16908 16909
+ 394 8
+ 5 2117
= 16911 16912
all 16913
spec 34 127 2108
spec 16914 16366 16915
spec 16910 4037 16916
subst 16898 16900 16839 16907 16917
refl 16894
law 16919
subst 16897 16893 16839 16918 16920
spec 16914 1 16915
spec 6619 16493 16922
subst 16892 16894 16840 16921 16923
refl 16888
law 16925
subst 16891 16887 16840 16924 16926
+ 16728 1
+ 7089 143
= 16928 16929
+ 7248 5
+ 16931 1
= 16932 16861
all 16933
spec 23 859 2108
spec 16934 127 16935
spec 16930 16494 16936
subst 16837 16888 16841 16927 16937
subst 16837 16841 16785 16886 16938
refl 16833
law 16940
subst 16836 16832 16785 16939 16941
+ 16729 1
+ 16383 16928
= 16943 16944
spec 16426 16368 16427
spec 16945 16494 16946
subst 16782 16833 16786 16942 16947
subst 16782 16786 16735 16831 16948
refl 16778
law 16950
subst 16781 16777 16735 16949 16951
+ 16730 1
+ 17 16943
= 16953 16954
spec 16438 16369 16439
spec 16955 16494 16956
subst 16732 16778 16736 16952 16957
subst 16732 16736 16373 16776 16958
+ 16370 15209
+ 16730 16358
= 16961 16953
= 16358 1
* 16487 1
* 16490 5
= 16965 1
* 16486 1
+ 55 16967
* 16489 5
+ 790 16969
= 16970 1
+ 1 16967
+ 5 16969
= 16973 8
= 16969 1
+ 9878 1127
* 9678 5
+ 16977 4214
= 16978 1
+ 16366 1127
+ 16382 4214
= 16981 16401
= 4215 6399
spec 66 394 2108
spec 16983 1 16984
refl 16980
law 16986
subst 16982 1127 4037 16985 16987
= 16978 12954
= 16977 1
* 142 4037
* 394 809
= 16992 1
* 3987 394
* 859 1
* 5 1127
= 16995 16996
spec 85 142 6522
spec 16997 394 16998
* 1160 394
* 1125 542
= 17001 6399
spec 4197 1 4198
refl 17000
law 17004
subst 17002 1160 3987 17003 17005
= 1 17001
spec 10037 1 10038
spec 6536 394 17008
subst 17007 17000 16991 17009 17005
subst 16993 17000 16994 17006 17010
subst 16993 16994 16366 16999 17011
* 394 4214
= 17013 1127
refl 9879
law 17015
subst 17014 1127 4037 16985 17016
* 9678 1
* 394 4215
= 17018 17019
spec 10037 394 10038
spec 17020 1 17021
subst 16990 9879 16991 17017 17022
subst 16990 16991 16366 17012 17023
refl 16976
law 17025
subst 16989 9878 16366 17024 17026
subst 16979 16980 16493 16988 17027
* 16489 1
+ 17018 4215
= 17029 17030
* 16637 1
* 16420 1
+ 17033 59
= 17032 17034
all 17035
spec 80 9613 2108
spec 17036 394 17037
spec 17031 1 17038
subst 16975 16976 16493 17028 17039
refl 16972
law 17041
subst 16974 16967 16493 17040 17042
+ 1 16969
= 16970 17044
refl 16968
law 17046
subst 17045 55 1 3716 17047
subst 16971 16972 16494 17043 17048
* 16490 1
+ 55 17029
= 17050 17051
spec 5650 16486 5651
spec 17052 1 17053
subst 16966 16968 16494 17049 17054
= 16358 64
subst 17056 2002 16487 16712 16361
subst 16963 16964 16494 17055 17057
refl 16960
law 17059
subst 16962 15209 16494 17058 17060
+ 1 16358
= 16364 17062
= 16355 1
= 16355 5658
= 16354 1
= 16354 70
refl 16351
law 17068
subst 17067 2002 16487 16712 17069
subst 17066 16520 16377 16563 17070
refl 16352
law 17072
subst 17065 16351 16377 17071 17073
subst 17064 16404 16370 16442 17074
+ 16352 15209
refl 17076
law 17077
subst 17063 16352 16370 17075 17078
subst 16365 16960 16727 17061 17079
subst 16365 16727 16373 16959 17080
subst 16365 16373 16345 16726 17081
subst 16357 15209 17 16363 17082
subst 16350 16352 542 16353 17083
mp 16346 16347 17084
intro 17085
mp 16343 2108 17086
intro 17087
gen 17088
mp 16337 2108 17089
intro 17090
dne 17091
mp 16334 2108 17092
intro 17093
gen 17094
mp 495 16329 17095
intro 17096
dne 17097
mp 509 16323 17098
intro 17099
intro 17100
intro 17101
gen 17102
gen 17103
gen 17104
gen 17105
gen 17106
mp 519 16316 17107
intro 17108
* 696 1255
+ 127 17110
= 17111 1
* 1 5475
* 127 127
* 17 17114
* 1 17115
+ 17 1400
+ 5 17117
+ 17116 17118
+ 9930 17119
+ 17113 17120
+ 64 17121
* 5 1255
+ 17123 127
* 17124 591
+ 17125 17
= 1 17126
= 17126 1
+ 17116 17117
+ 9930 17129
+ 17113 17130
+ 64 17131
+ 17132 5
* 5 1395
* 142 142
* 127 17135
* 5 17136
+ 127 3717
+ 17137 17138
+ 9845 17139
+ 17134 17140
+ 7898 17141
+ 17142 17
= 17143 1
+ 17131 5
+ 64 17145
+ 17141 17
+ 7898 17147
+ 7898 1
= 17148 17149
= 17147 1
+ 17130 5
+ 17113 17152
+ 17140 17
+ 17134 17154
+ 17134 1
= 17155 17156
= 17154 1
+ 17129 5
+ 9930 17159
+ 17139 17
+ 9845 17161
+ 9845 1
= 17162 17163
= 17161 1
+ 17117 5
+ 17116 17166
+ 17138 17
+ 17137 17168
+ 17137 1
= 17169 17170
= 17168 1
+ 5 1400
+ 17 17173
+ 127 25
+ 17 128
= 17175 17176
spec 6620 5 6621
spec 17177 1400 17178
+ 1400 5
+ 17 17180
+ 3717 17
+ 127 17182
= 17183 128
+ 3717 1
+ 1 3717
= 17185 17186
spec 15 1400 2108
spec 17187 5 17188
refl 17181
law 17190
subst 17184 17180 17173 17189 17191
+ 17138 1
+ 127 17185
= 17193 17194
spec 6637 1400 6638
spec 17195 5 17196
subst 17172 17181 17174 17192 17197
subst 17172 17174 17118 17179 17198
refl 17167
law 17200
subst 17171 17166 17118 17199 17201
+ 17139 1
+ 17137 17193
= 17203 17204
* 394 394
* 142 17206
* 17 17207
+ 17208 5
+ 17209 1
+ 17208 8
= 17210 17211
all 17212
spec 23 17116 2108
spec 17213 17117 17214
spec 17205 5 17215
subst 17165 17167 17119 17202 17216
refl 17160
law 17218
subst 17164 17159 17119 17217 17219
+ 17140 1
+ 9845 17203
= 17221 17222
* 17 9613
+ 17224 5
+ 17225 1
+ 17224 8
= 17226 17227
all 17228
spec 23 9930 2108
spec 17229 17129 17230
spec 17223 5 17231
subst 17158 17160 17120 17220 17232
refl 17153
law 17234
subst 17157 17152 17120 17233 17235
+ 17141 1
+ 17134 17221
= 17237 17238
* 17 1530
+ 17240 5
+ 17241 1
+ 17240 8
= 17242 17243
all 17244
spec 23 17113 2108
spec 17245 17130 17246
spec 17239 5 17247
subst 17151 17153 17121 17236 17248
refl 17146
law 17250
subst 17150 17145 17121 17249 17251
+ 17142 1
+ 7898 17237
= 17253 17254
+ 17180 1
+ 1400 8
= 17256 17257
all 17258
spec 23 64 2108
spec 17259 17131 17260
spec 17255 5 17261
subst 17144 17146 17122 17252 17262
= 17126 42
= 17125 1
+ 9930 17
+ 64 17266
* 17267 4181
+ 9845 127
+ 7898 17269
* 17270 5626
= 17271 1
+ 64 17113
+ 17273 17130
+ 7898 17134
+ 17275 1
+ 7898 17156
= 17276 17277
spec 17259 17113 17260
spec 17278 17130 17279
* 64 4181
* 17266 4181
+ 17281 17282
* 7898 5626
* 17269 5626
+ 17284 17285
= 17286 1
+ 17273 17282
+ 17275 17285
= 17289 17276
= 17285 1
+ 9930 17116
+ 17292 17117
+ 9845 17137
+ 17294 1
+ 9845 17170
= 17295 17296
spec 17229 17116 17230
spec 17297 17117 17298
* 9930 4181
* 17 4181
+ 17300 17301
* 9845 5626
* 127 5626
+ 17303 17304
= 17305 1
+ 17292 17301
+ 17294 17304
= 17308 17295
= 17304 1
+ 9382 1400
* 127 51
+ 17312 3717
= 17313 17186
refl 17311
law 17315
subst 17314 9382 17 9383 17316
* 127 246
+ 17312 268
= 17318 17319
* 142 8
+ 1158 1160
= 17321 17322
all 17323
spec 74 17 2108
spec 17324 51 17325
spec 17320 127 17326
subst 17310 17311 17117 17317 17327
refl 17307
law 17329
subst 17309 17301 17117 17328 17330
+ 1 17304
= 17305 17332
= 17303 1
* 9930 51
* 9930 127
+ 17335 17336
* 9845 51
* 9845 142
+ 17338 17339
= 17340 1
+ 9930 17336
+ 9845 17339
= 17343 17163
= 17339 1
* 1400 127
* 1 17346
* 3717 142
* 5 17348
= 17349 59
spec 9986 127 9987
refl 17347
law 17352
subst 17350 17346 17115 17351 17353
* 9845 1
* 5 9984
= 17355 17356
spec 85 1400 6522
spec 17357 127 17358
subst 17345 17347 17116 17354 17359
refl 17342
law 17361
subst 17344 17336 17116 17360 17362
+ 1 17339
= 17340 17364
spec 53 9930 2108
refl 17337
law 17367
subst 17365 17335 9930 17366 17368
subst 17341 17342 17292 17363 17369
* 9845 246
+ 17338 17355
= 17371 17372
* 17224 8
* 17224 5
* 17224 1
+ 17375 17376
= 17374 17377
all 17378
spec 74 9930 2108
spec 17379 51 17380
spec 17373 127 17381
subst 17334 17337 17292 17370 17382
refl 17302
law 17384
subst 17333 17300 17292 17383 17385
subst 17306 17307 17293 17331 17386
* 17269 1
+ 17355 268
= 17388 17389
* 17225 1
+ 17376 59
= 17391 17392
all 17393
spec 80 9930 2108
spec 17394 17 17395
spec 17390 4181 17396
subst 17291 17302 17293 17387 17397
subst 17291 17293 17130 17299 17398
refl 17288
law 17400
subst 17290 17282 17130 17399 17401
+ 1 17285
= 17286 17403
= 17284 1
* 64 51
* 64 127
+ 17406 17407
* 7898 51
* 7898 142
+ 17409 17410
= 17411 1
+ 64 17407
+ 7898 17410
= 17414 17149
* 7898 1
* 5 70
= 17416 17417
spec 85 5 6522
spec 17418 127 17419
refl 17413
law 17421
subst 17415 17407 17113 17420 17422
+ 1 17410
= 17411 17424
spec 53 64 2108
refl 17408
law 17427
subst 17425 17406 64 17426 17428
subst 17412 17413 17273 17423 17429
* 7898 246
+ 17409 17416
= 17431 17432
* 1400 8
* 1400 5
+ 17435 7900
= 17434 17436
all 17437
spec 74 64 2108
spec 17438 51 17439
spec 17433 127 17440
subst 17405 17408 17273 17430 17441
refl 17283
law 17443
subst 17404 17281 17273 17442 17444
subst 17287 17288 17274 17402 17445
* 17270 1
+ 17416 17388
= 17447 17448
* 17180 1
+ 7900 59
= 17450 17451
all 17452
spec 80 64 2108
spec 17453 17266 17454
spec 17449 4181 17455
subst 17272 17283 17274 17446 17456
subst 17272 17274 17132 17280 17457
* 17267 313
* 17270 591
= 17460 17447
refl 17459
law 17462
subst 17461 313 4181 5679 17463
* 1 591
= 17125 17465
= 17124 1
+ 64 9930
+ 17468 17
+ 7898 9845
+ 17470 1
+ 7898 17163
= 17471 17472
spec 17259 9930 17260
spec 17473 17 17474
= 17124 4227
= 17123 1
* 1 17173
* 5 25
+ 7898 59
= 17479 17480
spec 73 5 3409
spec 17481 1400 17482
= 17123 59
= 1255 1
= 1255 42
refl 475
law 17487
subst 17486 378 1400 9939 17488
subst 17485 17180 17173 17189 17489
refl 478
law 17491
subst 17484 475 17173 17490 17492
subst 17477 17478 17468 17483 17493
refl 479
law 17495
subst 17476 478 17468 17494 17496
subst 17467 17469 17267 17475 17497
refl 480
law 17499
subst 17466 479 17267 17498 17500
subst 17265 17459 17268 17464 17501
subst 17265 17268 17132 17458 17502
refl 481
law 17504
subst 17264 480 17132 17503 17505
subst 17128 17133 17122 17263 17506
subst 17127 481 17122 17507 17505
+ 17116 17173
+ 9930 17509
+ 17113 17510
+ 64 17511
+ 17 17512
+ 17 3717
+ 17137 17514
+ 9845 17515
+ 17134 17516
+ 7898 17517
+ 127 17518
= 17519 1
+ 17 17511
+ 64 17521
+ 127 17517
+ 7898 17523
= 17524 17149
= 17523 1
+ 17 17510
+ 17113 17527
+ 127 17516
+ 17134 17529
= 17530 17156
= 17529 1
+ 17 17509
+ 9930 17533
+ 127 17515
+ 9845 17535
= 17536 17163
= 17535 1
+ 17116 17174
+ 127 17514
+ 17137 17540
= 17541 17170
refl 17539
law 17543
subst 17542 17174 17118 17179 17544
+ 127 17170
+ 17137 128
= 17546 17547
spec 6620 17116 6621
spec 17548 17173 17549
subst 17538 17539 17119 17545 17550
refl 17534
law 17552
subst 17537 17533 17119 17551 17553
+ 127 17163
+ 9845 128
= 17555 17556
spec 6620 9930 6621
spec 17557 17509 17558
subst 17532 17534 17120 17554 17559
refl 17528
law 17561
subst 17531 17527 17120 17560 17562
+ 127 17156
+ 17134 128
= 17564 17565
spec 6620 17113 6621
spec 17566 17510 17567
subst 17526 17528 17121 17563 17568
refl 17522
law 17570
subst 17525 17521 17121 17569 17571
+ 127 17149
+ 7898 128
= 17573 17574
spec 6620 64 6621
spec 17575 17511 17576
subst 17520 17522 17122 17572 17577
= 17111 128
= 17110 1
+ 1 993
+ 51 17581
* 17582 17173
+ 5 4701
+ 51 17584
* 17585 17514
= 17586 1
+ 17113 17292
+ 64 17588
+ 17173 17589
+ 17134 17294
+ 7898 17591
+ 17514 17592
= 17593 1
+ 17116 1400
+ 9930 17595
+ 17113 17596
+ 64 17597
+ 5 17598
+ 17137 3717
+ 9845 17600
+ 17134 17601
+ 7898 17602
+ 17 17603
= 17604 1
+ 5 17597
+ 64 17606
+ 17 17602
+ 7898 17608
= 17609 17149
= 17608 1
+ 5 17596
+ 17113 17612
+ 17 17601
+ 17134 17614
= 17615 17156
= 17614 1
+ 5 17595
+ 9930 17618
+ 17 17600
+ 9845 17620
= 17621 17163
+ 17 17170
+ 17137 25
= 17623 17624
spec 16758 17116 16759
spec 17625 1400 17626
refl 17619
law 17628
subst 17622 17618 17509 17627 17629
+ 17 17163
+ 9845 25
= 17631 17632
spec 16758 9930 16759
spec 17633 17595 17634
subst 17617 17619 17510 17630 17635
refl 17613
law 17637
subst 17616 17612 17510 17636 17638
+ 17 17156
+ 17134 25
= 17640 17641
spec 16758 17113 16759
spec 17642 17596 17643
subst 17611 17613 17511 17639 17644
refl 17607
law 17646
subst 17610 17606 17511 17645 17647
+ 17 17149
+ 7898 25
= 17649 17650
spec 16758 64 16759
spec 17651 17597 17652
subst 17605 17607 17512 17648 17653
+ 1400 17589
+ 5 17655
+ 3717 17592
+ 17 17657
= 17658 25
= 17657 1
+ 1400 17588
+ 64 17661
+ 3717 17591
+ 7898 17663
= 17664 17149
= 17663 1
+ 1400 17292
+ 17113 17667
+ 3717 17294
+ 17134 17669
= 17670 17156
= 17669 1
+ 1400 17116
+ 9930 17673
+ 3717 17137
+ 9845 17675
= 17676 17163
spec 17187 17116 17188
refl 17674
law 17679
subst 17677 17673 17595 17678 17680
+ 3717 17163
+ 9845 17185
= 17682 17683
+ 9613 8
+ 9613 1
+ 5 17686
= 17685 17687
all 17688
spec 34 1400 2108
spec 17689 9930 17690
spec 17684 17116 17691
subst 17672 17674 17596 17681 17692
refl 17668
law 17694
subst 17671 17667 17596 17693 17695
+ 3717 17156
+ 17134 17185
= 17697 17698
spec 17689 17113 17690
spec 17699 17292 17700
subst 17666 17668 17597 17696 17701
refl 17662
law 17703
subst 17665 17661 17597 17702 17704
+ 3717 17149
+ 7898 17185
= 17706 17707
spec 17689 64 17690
spec 17708 17588 17709
subst 17660 17662 17598 17705 17710
refl 17656
law 17712
subst 17659 17655 17598 17711 17713
+ 17514 1
+ 17 17185
= 17715 17716
spec 16438 1400 16439
spec 17717 17589 17718
subst 17594 17656 17599 17714 17719
subst 17594 17599 17512 17654 17720
* 51 17173
* 17581 17173
+ 17722 17723
* 51 17514
* 17584 17514
+ 17725 17726
= 17727 1
+ 17173 17723
+ 17514 17726
= 17730 17715
= 17726 1
+ 17113 17116
+ 17468 17733
+ 17134 17137
+ 17470 17735
= 17736 1
+ 9930 17733
+ 64 17738
+ 9845 17735
+ 7898 17740
= 17741 17149
+ 9845 17156
+ 17134 17163
= 17743 17744
+ 17224 1
+ 5 17746
= 17227 17747
all 17748
spec 34 9930 2108
spec 17749 17113 17750
spec 17745 17116 17751
refl 17739
law 17753
subst 17742 17738 17588 17752 17754
spec 17473 17733 17474
subst 17737 17739 17589 17755 17756
* 993 17173
+ 17478 17758
* 5 17514
* 4701 17514
+ 17760 17761
= 17762 1
+ 17468 17758
+ 17470 17761
= 17765 17471
= 17761 1
* 993 5
* 993 1400
+ 17768 17769
* 4701 17
* 4701 3717
+ 17771 17772
= 17773 1
+ 17113 17769
+ 17134 17772
= 17776 17156
= 17772 1
* 127 1400
* 1 17779
* 142 3717
* 5 17781
= 17782 59
= 17781 1
* 378 127
* 1254 142
= 17786 3987
refl 17785
law 17788
subst 17787 378 1400 9939 17789
= 1 17786
* 142 268
= 9918 17792
spec 6537 17 6538
spec 17793 127 17794
subst 17791 17785 17779 17795 17789
subst 17784 17785 17346 17790 17796
subst 17784 17346 17115 17351 17797
refl 17780
law 17799
subst 17783 17779 17115 17798 17800
spec 6521 1400 6523
subst 17778 17780 17116 17801 17802
refl 17775
law 17804
subst 17777 17769 17116 17803 17805
+ 1 17772
= 17773 17807
= 17771 1
* 1 163
* 5 161
= 17811 59
refl 17810
law 17813
subst 17812 163 5475 5489 17814
spec 6521 5 6523
subst 17809 17810 17113 17815 17816
refl 17770
law 17818
subst 17808 17768 17113 17817 17819
subst 17774 17775 17733 17806 17820
* 4701 25
+ 17771 6519
= 17822 17823
* 1390 8
* 1390 5
* 1390 1
+ 17826 17827
= 17825 17828
all 17829
spec 74 993 2108
spec 17830 5 17831
spec 17824 1400 17832
subst 17767 17770 17733 17821 17833
refl 17764
law 17835
subst 17766 17758 17733 17834 17836
+ 1 17761
= 17762 17838
refl 17759
law 17840
subst 17839 17478 17468 17483 17841
subst 17763 17764 17734 17837 17842
* 17584 1
+ 59 6519
= 17844 17845
spec 79 993 16601
spec 17846 17173 17847
subst 17732 17759 17734 17843 17848
subst 17732 17734 17589 17757 17849
refl 17729
law 17851
subst 17731 17723 17589 17850 17852
+ 1 17726
= 17727 17854
= 17725 1
* 51 1400
+ 790 17857
* 51 3717
+ 4704 17859
= 17860 1
+ 5 17857
+ 17 17859
= 17863 25
spec 56 1400 2108
refl 17862
law 17866
subst 17864 17857 1400 17865 17867
+ 1 17859
= 17860 17869
refl 17858
law 17871
subst 17870 790 5 4756 17872
subst 17861 17862 17173 17868 17873
* 51 25
+ 4704 55
= 17875 17876
* 51 8
+ 790 55
= 17878 17879
all 17880
spec 74 51 2108
spec 17881 5 17882
spec 17877 1400 17883
subst 17856 17858 17173 17874 17884
refl 17724
law 17886
subst 17855 17722 17173 17885 17887
subst 17728 17729 17590 17853 17888
* 17585 1
+ 55 17844
= 17890 17891
spec 5650 17581 5651
spec 17892 17173 17893
subst 17587 17724 17590 17889 17894
subst 17587 17590 17512 17721 17895
* 17582 475
* 17585 1255
= 17898 17890
refl 17897
law 17900
subst 17899 475 17173 17490 17901
* 1 1255
= 17110 17903
= 696 1
+ 17581 51
+ 17584 51
= 17907 1
+ 51 993
+ 1 17909
+ 5 246
+ 51 8
= 17911 17912
spec 34 1 2108
spec 33 51 17914
spec 17913 993 17915
+ 993 51
+ 1 17917
+ 4701 51
+ 5 17919
= 17920 8
+ 4701 1
+ 1 4701
= 17922 17923
spec 15 993 2108
spec 17924 51 17925
refl 17918
law 17927
subst 17921 17917 17909 17926 17928
+ 17584 1
+ 5 17922
= 17930 17931
spec 22 993 16480
spec 17932 51 17933
subst 17908 17918 17910 17929 17934
subst 17908 17910 17582 17916 17935
s 17581
= 1 17907
+ 17581 0
s 17939
+ 17584 0
s 17941
= 17942 208
add0 17581
law 17944
refl 17940
law 17946
subst 17943 17939 17581 17945 17947
addS 17581 0
law 17949
subst 17908 17940 17937 17948 17950
refl 17906
law 17952
subst 17938 17906 17937 17951 17953
= 696 208
= 598 1
* 4181 1
* 5626 5
= 17958 1
+ 55 268
+ 790 1158
= 17961 1
+ 1 268
+ 5 1158
= 17964 8
refl 17963
law 17966
subst 17965 268 993 6526 17967
+ 1 1158
= 17961 17969
refl 17960
law 17971
subst 17970 55 1 3716 17972
subst 17962 17963 17581 17968 17973
spec 5646 1 5652
subst 17959 17960 17581 17974 17975
= 598 64
refl 318
law 17978
subst 17977 313 4181 5679 17979
subst 17956 17957 17581 17976 17980
refl 474
law 17982
subst 17955 318 17581 17981 17983
subst 17905 17937 17906 17954 17984
subst 17905 17906 17582 17936 17985
refl 476
law 17987
subst 17904 474 17582 17986 17988
subst 17580 17897 17583 17902 17989
subst 17580 17583 17512 17896 17990
refl 477
law 17992
subst 17579 476 17512 17991 17993
subst 17112 17513 17122 17578 17994
subst 17112 17122 481 17508 17995
gen 17996
gen 17997
gen 17998
gen 17999
mp 486 17109 18000
intro 18001
imp 453 15919
all 18003
imp 18004 89
all 18005
imp 18006 89
imp 219 18007
all 18008
spec 18008 1 2108
mp 107 18010 3336
intro 18011
imp 317 15919
all 18013
imp 18014 89
all 18015
imp 18016 89
imp 409 18017
imp 18008 18018
all 18019
= 7 0
imp 18021 89
all 18022
imp 18023 89
imp 18024 464
all 18025
imp 18026 89
all 18027
imp 18028 89
imp 112 18029
ind 18008
s 11080
* 18032 1
* 333 0
s 18034
= 18033 18035
imp 18036 89
all 18037
imp 18038 89
imp 18024 18039
all 18040
spec 18027 0 2108
spec 196 1 2108
imp 112 201
imp 808 18044
spec 10180 0 10181
spec 18045 1 18046
mp 18024 18047 2108
mp 112 18048 11287
mp 195 18043 18049
intro 18050
dne 18051
intro 18052
gen 18053
mp 18041 18042 18054
intro 18055
intro 18056
mp 18030 18031 18057
spec 15168 5 15169
mp 117 18059 15171
mp 409 18060 2108
mp 219 2108 18061
* 2138 17
s 18063
= 15929 18064
imp 18065 89
all 18066
imp 18067 89
imp 10169 18068
all 18069
imp 18070 89
all 18071
imp 18072 89
* 414 5
= 18074 16117
imp 18075 89
all 18076
imp 18077 89
imp 18078 89
all 18079
* 544 5
= 18081 16128
imp 18082 89
all 18083
imp 18084 89
imp 18085 89
all 18086
imp 18087 89
imp 1222 18088
imp 2116 18089
imp 14753 18090
imp 1808 18091
imp 7435 7496
imp 259 18093
all 18094
* 715 5
s 16153
= 18096 18097
imp 18098 89
all 18099
imp 18100 89
imp 18101 89
all 18102
imp 18103 89
imp 409 18104
imp 10160 18105
imp 18095 18106
imp 4952 18107
all 18108
imp 393 7829
imp 259 18110
all 18111
* 1475 5
* 2038 1
s 18114
= 18113 18115
imp 18116 89
all 18117
imp 18118 89
imp 18119 89
all 18120
imp 18121 89
imp 409 18122
imp 405 18123
imp 18112 18124
imp 5012 18125
all 18126
all 18127
spec 430 127 2108
spec 18128 17 18129
spec 18109 17 18130
spec 18092 5 18131
mp 389 18132 2108
mp 401 18133 2108
spec 107 17 2108
mp 3486 18134 18135
mp 1497 18136 2108
* 2180 17
s 18138
= 16284 18139
imp 18140 89
all 18141
imp 18142 89
imp 13209 18143
all 18144
imp 18145 89
all 18146
imp 18147 89
= 7 891
imp 18149 89
all 18150
imp 18151 89
* 14974 1
* 15002 17
s 18154
= 18153 18155
imp 18156 89
all 18157
imp 18158 89
imp 18152 18159
all 18160
imp 18161 89
all 18162
imp 18163 89
* 142 18139
+ 18165 17
* 2180 18166
s 18167
= 16284 18168
imp 18169 89
all 18170
imp 18171 89
imp 13209 18172
all 18173
* 17 16117
+ 18175 1
spec 18162 18176 2108
* 1475 1
= 18178 5
imp 18179 89
all 18180
imp 18181 89
s 16358
* 15978 18183
* 127 18183
+ 18185 5
* 2138 18186
s 18187
= 1 18168
* 2180 1
s 18190
* 142 18191
+ 18192 1
* 2180 18193
s 18194
* 16258 18191
= 18195 18196
* 15002 1
s 18198
* 5 18199
+ 18200 1
* 15002 18201
s 18202
* 15002 5
s 18204
* 18205 18199
= 18203 18206
all 18207
spec 441 2138 2108
spec 18208 127 18209
spec 18197 5 18210
refl 18188
law 18212
subst 18189 18188 18184 18211 18213
imp 3084 89
* 16258 18139
= 16284 18216
imp 18217 89
all 18218
imp 18219 89
* 15002 394
s 18221
= 18178 18222
imp 18223 89
all 18224
imp 18225 89
* 18222 5
= 18178 18227
imp 18228 89
all 18229
imp 18230 89
imp 18226 18231
= 16210 17
imp 18233 89
all 18234
imp 18235 89
= 16210 69
imp 18237 89
all 18238
imp 18239 89
imp 18236 18240
all 18241
* 208 542
s 18243
spec 279 18244 2108
spec 18242 15978 18245
spec 18232 18183 18246
= 18153 18222
imp 18248 89
all 18249
imp 18250 89
imp 10618 18251
spec 18252 1 2108
spec 224 142 15873
spec 281 142 10170
mp 13209 18255 2108
mp 7427 18254 18256
mp 18215 18257 2108
mp 1263 18253 18258
mp 16288 18247 18259
mp 18220 2108 18260
intro 18261
* 15002 127
s 18263
* 18222 18264
= 18153 18265
imp 18266 89
all 18267
imp 18268 89
subst 1565 1 142 2108 2557
* 891 720
s 18271
* 18272 1
= 18273 5
imp 18274 89
all 18275
imp 18276 89
* 18183 15978
= 1 18216
* 16258 1
* 1 16258
= 18280 18281
spec 66 15978 2108
spec 18282 18183 18283
refl 18184
law 18285
subst 18279 18184 18278 18284 18286
* 9208 1
= 18288 18139
imp 18289 89
all 18290
imp 18291 89
= 18273 18264
imp 18293 89
all 18294
imp 18295 89
* 18264 5
= 18273 18297
imp 18298 89
all 18299
imp 18300 89
imp 18296 18301
* 2735 1480
s 18303
* 18304 1
= 18305 17
imp 18306 89
all 18307
imp 18308 89
= 18305 69
imp 18310 89
all 18311
imp 18312 89
imp 18309 18313
all 18314
spec 279 9179 2108
spec 18315 18183 18316
spec 18302 15978 18317
* 9179 17
= 18319 18183
spec 18290 17 2108
mp 18320 18321 2108
intro 18322
mp 18292 18318 18323
subst 18277 18278 18184 18287 18324
subst 18269 142 1 18270 18325
mp 18220 2108 18326
intro 18327
mp 18215 18262 18328
intro 18329
dne 18330
subst 18182 18184 18188 18214 18331
intro 18332
gen 18333
mp 18174 18177 18334
intro 18335
mp 18164 2108 18336
intro 18337
gen 18338
mp 18077 2108 18339
intro 18340
dne 18341
mp 18148 2108 18342
intro 18343
gen 18344
mp 18080 18137 18345
intro 18346
dne 18347
mp 18073 2108 18348
intro 18349
gen 18350
mp 18006 18062 18351
intro 18352
dne 18353
intro 18354
intro 18355
gen 18356
mp 18020 18058 18357
mp 18009 18012 18358
intro 18359
intro 18360
gen 18361
gen 18362
mp 473 18002 18363
intro 18364
* 17 5441
+ 18366 5
* 127 18367
s 18368
= 18369 1
* 17 17
* 5 18371
* 1 18372
+ 5655 7898
+ 18373 18374
+ 51 18375
s 378
* 18377 5441
= 1 18378
= 18378 1
+ 51 7898
+ 51 5655
* 18381 18382
+ 51 1400
* 18384 5476
= 18385 1
+ 18373 7898
+ 18382 18387
* 5 17115
+ 18389 1400
+ 5476 18390
= 18391 1
+ 5655 18387
+ 51 18393
+ 5475 18390
+ 51 18395
= 18396 246
+ 18389 1
+ 5475 18398
+ 5475 1
+ 18389 18400
= 18399 18401
+ 1395 8
+ 5 5480
= 18403 18404
all 18405
spec 34 5655 2108
spec 18406 18373 18407
spec 18402 7898 18408
refl 18394
law 18410
subst 18397 18393 18375 18409 18411
+ 5476 1
+ 51 18400
= 18413 18414
+ 4732 1
= 18416 17912
all 18417
spec 23 51 2108
spec 18418 5655 18419
spec 18415 18387 18420
subst 18392 18394 18376 18412 18421
* 51 18382
* 7898 18382
+ 18423 18424
* 51 5476
* 1400 5476
+ 18426 18427
= 18428 1
+ 18382 18424
+ 5476 18427
= 18431 18413
= 18427 1
+ 7898 18373
+ 1400 1
+ 1 1400
= 18435 18436
spec 15 7898 2108
spec 18437 18373 18438
* 7898 5655
+ 17409 18440
* 1400 51
* 1400 5475
+ 18442 18443
= 18444 1
+ 7898 18440
+ 1400 18443
= 18447 18435
= 18443 1
* 1 18371
* 5 18450
* 5 17114
* 17 18452
= 18453 1
* 64 18371
spec 17418 18371 17419
* 59 18371
* 69 17114
* 1 17114
= 18458 18459
= 70 5655
spec 66 5 2108
spec 18461 1 18462
refl 18457
law 18464
subst 18460 59 64 18463 18465
= 1 18458
spec 7906 1 7907
spec 84 18371 18468
subst 18467 18457 18451 18469 18465
subst 18454 18457 18455 18466 18470
subst 18454 18455 18373 18456 18471
* 17 5655
* 5 18473
* 127 5475
* 17 18475
= 18476 70
= 18475 1
* 5655 17
spec 9966 17 9967
* 70 17
* 163 127
= 18482 993
refl 18481
law 18484
subst 18483 70 5655 9472 18485
= 1 18482
spec 7905 17 9975
subst 18487 18481 18473 18488 18485
subst 18478 18481 18479 18486 18489
subst 18478 18479 18450 18480 18490
refl 18474
law 18492
subst 18477 18473 18450 18491 18493
spec 7902 5655 7908
subst 18449 18474 18451 18494 18495
subst 18449 18451 18373 18472 18496
refl 18446
law 18498
subst 18448 18440 18373 18497 18499
+ 1 18443
= 18444 18501
spec 53 7898 2108
refl 18441
law 18504
subst 18502 17409 7898 18503 18505
subst 18445 18446 18434 18500 18506
* 1400 246
+ 18442 7900
= 18508 18509
* 3717 8
+ 9847 9984
= 18511 18512
all 18513
spec 74 7898 2108
spec 18514 51 18515
spec 18510 5655 18516
subst 18433 18441 18434 18507 18517
subst 18433 18434 18387 18439 18518
refl 18430
law 18520
subst 18432 18424 18387 18519 18521
+ 1 18427
= 18428 18523
= 18426 1
* 51 5655
+ 13753 18526
* 51 5475
+ 13753 18528
= 18529 1
+ 51 18526
+ 51 18528
= 18532 246
spec 56 5655 2108
refl 18531
law 18535
subst 18533 18526 5655 18534 18536
+ 1 18528
= 18529 18538
refl 18527
law 18540
subst 18539 13753 51 13817 18541
subst 18530 18531 18382 18537 18542
* 51 246
+ 13753 55
= 18544 18545
spec 17881 51 17882
spec 18546 5655 18547
subst 18525 18527 18382 18543 18548
refl 18425
law 18550
subst 18524 18423 18382 18549 18551
subst 18429 18430 18388 18522 18552
* 18384 1
+ 55 7900
= 18554 18555
spec 5650 7898 5651
spec 18556 18382 18557
subst 18386 18425 18388 18553 18558
subst 18386 18388 18376 18422 18559
* 18381 432
* 18384 5441
= 18562 18554
= 5441 1
+ 5655 51
+ 1 5475
= 18400 18566
spec 15 5655 2108
spec 18567 51 18568
s 5655
= 1 5479
= 5479 1
+ 5655 0
s 18573
= 5500 208
add0 5655
law 18576
refl 18574
law 18578
subst 18575 18573 5655 18577 18579
addS 5655 0
law 18581
subst 18572 18574 18570 18580 18582
refl 18565
law 18584
subst 18571 18565 18570 18583 18585
= 5441 208
refl 432
law 18588
subst 18587 70 5655 9472 18589
subst 18564 18570 18565 18586 18590
subst 18564 18565 18382 18569 18591
refl 18561
law 18593
subst 18563 432 18382 18592 18594
* 1 5441
= 18378 18596
= 18377 1
+ 7898 51
spec 18437 51 18438
s 7898
+ 1400 51
= 1 18602
= 18602 1
+ 7898 0
s 18605
+ 1400 0
s 18607
= 18608 208
add0 7898
law 18610
refl 18606
law 18612
subst 18609 18605 7898 18611 18613
addS 7898 0
law 18615
subst 18604 18606 18601 18614 18616
refl 18599
law 18618
subst 18603 18599 18601 18617 18619
= 18377 208
refl 437
law 18622
subst 18621 69 7898 7915 18623
subst 18598 18601 18599 18620 18624
subst 18598 18599 18381 18600 18625
refl 438
law 18627
subst 18597 437 18381 18626 18628
subst 18380 18561 18383 18595 18629
subst 18380 18383 18376 18560 18630
subst 18379 438 18376 18631 18628
+ 18375 51
+ 5475 1400
+ 18389 18634
+ 18635 51
= 18636 1
+ 51 18374
+ 18373 18638
+ 18389 246
+ 51 18398
= 18640 18641
* 17 17136
+ 18643 8
+ 18643 1
+ 5 18645
= 18644 18646
all 18647
spec 34 18373 2108
spec 18648 51 18649
spec 18642 18374 18650
+ 18374 51
+ 18373 18652
+ 18634 51
+ 18389 18654
= 18655 18398
= 18654 1
+ 5655 18381
+ 5475 246
= 18659 18414
spec 18406 51 18407
spec 18660 7898 18661
+ 5655 18599
+ 5475 18602
= 18664 18400
refl 18663
law 18666
subst 18665 18599 18381 18600 18667
+ 18634 1
+ 5475 18435
= 18669 18670
+ 1395 5
+ 18672 1
= 18673 18403
all 18674
spec 23 5655 2108
spec 18675 7898 18676
spec 18671 51 18677
subst 18657 18663 18658 18668 18678
subst 18657 18658 18638 18662 18679
refl 18653
law 18681
subst 18656 18652 18638 18680 18682
+ 18635 1
+ 18389 18669
= 18684 18685
+ 18643 5
+ 18687 1
= 18688 18644
all 18689
spec 23 18373 2108
spec 18690 18374 18691
spec 18686 51 18692
subst 18637 18653 18639 18683 18693
subst 18637 18639 18376 18651 18694
s 18375
= 1 18636
+ 18375 0
s 18698
+ 18635 0
s 18700
= 18701 208
add0 18375
law 18703
refl 18699
law 18705
subst 18702 18698 18375 18704 18706
addS 18375 0
law 18708
subst 18637 18699 18696 18707 18709
refl 18633
law 18711
subst 18697 18633 18696 18710 18712
= 18369 208
= 18368 1
* 1 7898
+ 18716 5
+ 1 18717
* 17 18718
* 5 1400
+ 18720 17
+ 5 18721
* 127 18722
= 18723 1
* 17 18717
+ 70 18725
* 127 18721
+ 163 18727
= 18728 1
+ 5655 18725
+ 5475 18727
= 18731 18400
= 18727 1
* 17 18716
+ 18734 69
* 127 18720
+ 18736 378
= 18737 1
+ 18373 69
+ 18389 378
= 18740 18398
refl 18739
law 18742
subst 18741 69 7898 7915 18743
+ 1 378
= 18737 18745
= 18736 1
* 17 7898
* 1 18748
* 5 17779
= 18750 59
= 17779 1
* 7898 17
spec 7902 17 7908
* 69 17
= 17785 993
refl 18755
law 18757
subst 18756 69 7898 7915 18758
= 1 17785
spec 7921 17 7924
subst 18760 18755 18748 18761 18758
subst 18752 18755 18753 18759 18762
subst 18752 18753 18372 18754 18763
refl 18749
law 18765
subst 18751 18748 18372 18764 18766
* 5655 7898
spec 9966 7898 9967
* 70 7898
* 163 1400
= 18771 9930
refl 18770
law 18773
subst 18772 70 5655 9472 18774
= 1 18771
spec 7905 7898 9975
subst 18776 18770 18734 18777 18774
subst 18747 18770 18768 18775 18778
subst 18747 18768 18749 18769 18779
subst 18747 18749 18373 18767 18780
refl 18735
law 18782
subst 18746 18734 18373 18781 18783
subst 18738 18739 18387 18744 18784
+ 18720 1
* 127 18786
+ 18736 268
= 18787 18788
spec 17324 18716 17325
spec 18789 5 18790
subst 18733 18735 18387 18785 18791
refl 18730
law 18793
subst 18732 18725 18387 18792 18794
+ 1 18727
= 18728 18796
refl 18726
law 18798
subst 18797 70 5655 9472 18799
subst 18729 18730 18393 18795 18800
spec 17324 1 17325
spec 16544 18717 18802
subst 18724 18726 18393 18801 18803
subst 18724 18393 18375 18409 18804
= 18368 268
= 18367 1
+ 18717 1
+ 18721 5
= 18809 1
+ 18716 13
+ 18720 8
+ 5 18786
= 18812 18813
* 17 3717
+ 18815 8
+ 18815 1
+ 5 18817
= 18816 18818
all 18819
spec 34 18716 2108
spec 18820 1 18821
spec 18814 5 18822
+ 18716 8
+ 18720 18
= 18825 18786
refl 18824
law 18827
subst 18826 8 13 12676 18828
+ 18721 1
+ 18720 25
= 18830 18831
+ 18815 5
+ 18833 1
= 18834 18816
all 18835
spec 23 18716 2108
spec 18836 5 18837
spec 18832 1 18838
subst 18810 18824 18811 18829 18839
subst 18810 18811 18718 18823 18840
= 18367 13
= 18366 1
* 5 18382
* 17 5476
= 18845 1
+ 5 18716
spec 4736 18716 4737
* 5 5655
+ 3390 18849
* 17 5475
+ 9382 18851
= 18852 1
+ 5 18849
+ 17 18851
= 18855 25
= 18851 1
* 64 17
spec 17418 17 17419
* 59 17
* 69 127
= 18861 993
refl 18860
law 18863
subst 18862 59 64 18463 18864
= 1 18861
spec 84 17 18468
subst 18866 18860 18849 18867 18864
subst 18857 18860 18858 18865 18868
subst 18857 18858 18716 18859 18869
refl 18854
law 18871
subst 18856 18849 18716 18870 18872
+ 1 18851
= 18852 18874
refl 18850
law 18876
subst 18875 3390 5 6333 18877
subst 18853 18854 18847 18873 18878
spec 16560 5655 16561
subst 18846 18850 18847 18879 18880
subst 18846 18847 18717 18848 18881
= 18366 70
refl 433
law 18884
subst 18883 432 18382 18592 18885
subst 18843 18844 18717 18882 18886
refl 434
law 18888
subst 18842 433 18717 18887 18889
subst 18807 18808 18718 18841 18890
refl 435
law 18892
subst 18806 434 18718 18891 18893
subst 18715 18719 18375 18805 18894
refl 436
law 18896
subst 18714 435 18375 18895 18897
subst 18370 18696 18633 18713 18898
subst 18370 18633 18376 18695 18899
subst 18370 18376 438 18632 18900
gen 18901
gen 18902
gen 18903
mp 442 18365 18904
intro 18905
* 8559 5
* 9179 1
s 18908
= 18907 18909
imp 18910 89
all 18911
imp 18912 89
imp 18913 89
all 18914
imp 18915 89
= 58 394
imp 18917 89
all 18918
spec 14752 208 2108
spec 250 1 2108
mp 250 18920 18921
= 128 142
imp 18923 89
all 18924
imp 18925 89
spec 10177 127 10182
+ 208 5
= 18928 17
spec 451 5 2108
+ 6 17
= 18931 1
+ 51 13
+ 183 5
= 1 18934
= 18934 1
+ 4179 5
= 18937 1
+ 51 18
= 18939 246
refl 17912
law 18941
subst 18940 8 13 12676 18942
+ 4179 1
+ 51 25
= 18944 18945
spec 18418 5 18419
spec 18946 1 18947
subst 18938 17912 18933 18943 18948
= 18934 13
refl 7
law 18951
subst 18950 6 4732 4763 18952
subst 18936 18416 18933 18949 18953
subst 18935 7 18933 18954 18952
+ 246 5
spec 18418 1 18419
spec 18417 5 18957
= 18931 42
= 6 1
spec 15 1 2108
spec 14 51 18961
= 1 4735
= 4735 1
s 13826
= 4742 208
add0 1
law 18967
refl 18965
law 18969
subst 18966 13826 1 18968 18970
addS 1 0
law 18972
subst 18964 18965 208 18971 18973
refl 5485
law 18975
subst 18963 5485 208 18974 18976
subst 18960 5485 246 18962 18977
refl 18928
law 18979
subst 18959 208 246 18978 18980
subst 18932 18956 18933 18958 18981
subst 18932 18933 7 18955 18982
subst 18932 7 17 2108 18983
mp 18929 18930 18984
intro 18985
mp 453 18927 18986
mp 18926 18987 2108
mp 1222 18922 18988
* 1987 5
s 18288
= 18990 18991
imp 18992 89
all 18993
imp 18994 89
imp 18995 89
all 18996
imp 18997 89
* 8559 1
* 8558 8558
* 8558 19000
s 19001
= 18999 19002
imp 19003 89
all 19004
= 246 8558
imp 19006 89
all 19007
imp 19008 89
spec 376 410 2108
= 246 598
imp 19011 89
all 19012
imp 19013 89
imp 259 19014
imp 11026 19015
spec 266 183 2108
spec 19016 394 19017
mp 11022 19018 16096
mp 4952 19019 2108
mp 19009 19010 19020
* 2123 5
s 18273
= 19022 19023
imp 19024 89
all 19025
imp 19026 89
imp 19027 89
all 19028
imp 19029 89
* 591 1986
* 5403 19031
+ 19032 5
* 1987 19033
= 19034 18991
imp 19035 89
all 19036
imp 19037 89
* 313 8558
* 1615 19039
+ 19040 1
spec 19028 19041 2108
* 8559 19041
* 9179 19040
s 19044
= 19043 19045
spec 19036 19040 2108
= 19034 1
* 8559 19040
+ 19049 18999
* 1987 19032
+ 19051 18990
= 19052 1
+ 19049 19002
* 1986 1986
* 1986 19055
s 19056
+ 19051 19057
= 19058 1
* 543 19040
s 19060
+ 19049 19061
* 9092 19032
s 19063
+ 19051 19064
= 19065 1
+ 8559 543
* 19067 19040
s 19068
+ 1987 9092
* 19070 19032
s 19071
* 1 19032
s 19073
= 19072 19074
= 1 9208
= 9208 1
+ 313 183
* 19078 542
s 19079
+ 591 313
* 19081 549
s 19082
= 19083 1
+ 8558 543
s 19085
= 1 19070
+ 1987 1
+ 1986 1
s 19089
= 19088 19090
spec 11 8558 2108
spec 19091 543 19092
refl 19067
law 19094
subst 19087 19067 19086 19093 19095
= 19083 208
* 19081 1
+ 601 318
= 19098 19099
+ 593 5
* 19101 1
+ 15371 59
= 19102 19103
all 19104
spec 80 313 2108
spec 19105 183 19106
spec 19100 542 19107
refl 19080
law 19109
subst 19097 19079 19085 19108 19110
subst 19084 19086 19067 19096 19111
s 2675
= 9208 19113
+ 313 17
s 19115
= 1 19081
addS 313 17
law 19118
refl 19078
law 19120
subst 19117 19078 19116 19119 19121
= 593 208
+ 591 127
= 1 19124
refl 19115
law 19126
subst 19125 19115 142 2108 19127
refl 591
law 19129
subst 19123 142 19115 19128 19130
subst 16688 19116 19078 19122 19131
refl 9179
law 19133
subst 19114 591 19078 19132 19134
subst 19077 19080 19067 19112 19135
subst 19076 9179 19067 19136 19134
refl 19069
law 19138
subst 19075 19067 9179 19137 19139
+ 19049 19060
s 19141
+ 19051 19063
s 19143
= 19144 208
= 1 19071
* 19070 1
* 1987 1
* 9092 1
+ 19148 19149
= 19147 19150
+ 2123 5
* 19152 1
* 2123 1
+ 19154 59
= 19153 19155
all 19156
spec 80 8559 2108
spec 19157 543 19158
spec 19151 19040 19159
refl 19068
law 19161
subst 19146 19068 19141 19160 19162
refl 19142
law 19164
subst 19145 19141 19068 19163 19165
addS 19049 19060
law 19167
subst 19066 19142 19069 19166 19168
subst 19066 19069 19045 19140 19169
+ 19051 208
= 19058 19171
= 1 19063
= 19063 1
* 183 1615
* 542 19039
* 19175 19176
* 549 19031
* 1 19178
= 19179 19056
* 313 5403
= 1 19181
= 19181 1
* 313 11092
* 313 17
* 591 19185
= 19186 601
refl 19184
law 19188
subst 19187 11092 542 2108 19189
+ 18720 5475
+ 7898 19191
+ 5 19192
= 1 19186
= 19186 1
+ 5 7898
* 4181 19196
* 5626 17117
= 19198 1
+ 19196 19191
+ 17117 1
+ 17 18435
= 19201 19202
spec 16438 7898 16439
spec 19203 19191 19204
* 51 19196
* 127 19196
+ 19206 19207
* 51 17117
* 142 17117
+ 19209 19210
= 19211 1
+ 19196 19207
+ 17117 19210
= 19214 19201
= 19210 1
+ 5475 18720
spec 5482 18720 5483
* 127 7898
+ 163 19219
* 142 1400
+ 161 19221
= 19222 1
+ 5475 19219
+ 1395 19221
= 19225 5480
= 19221 1
* 5 378
* 17 1254
= 19229 70
refl 19228
law 19231
subst 19230 378 1400 9939 19232
* 5475 17
spec 9856 17 9857
* 163 17
* 161 127
= 19237 993
refl 19236
law 19239
subst 19238 163 5475 5489 19240
= 1 19237
spec 9866 17 9867
subst 19242 19236 19219 19243 19240
subst 19227 19236 19234 19241 19244
subst 19227 19234 19228 19235 19245
subst 19227 19228 18720 19233 19246
refl 19224
law 19248
subst 19226 19219 18720 19247 19249
+ 1 19221
= 19222 19251
refl 19220
law 19253
subst 19252 163 5475 5489 19254
subst 19223 19224 19217 19250 19255
* 142 25
+ 161 1160
= 19257 19258
* 394 8
+ 1125 1127
= 19260 19261
all 19262
spec 74 127 2108
spec 19263 5 19264
spec 19259 7898 19265
subst 19216 19220 19217 19256 19266
subst 19216 19217 19191 19218 19267
refl 19213
law 19269
subst 19215 19207 19191 19268 19270
+ 1 19210
= 19211 19272
= 19209 1
* 51 7898
+ 790 19275
+ 4704 17857
= 19277 1
+ 5 19275
+ 17 17857
= 19280 25
spec 56 7898 2108
refl 19279
law 19283
subst 19281 19275 7898 19282 19284
+ 1 17857
= 19277 19286
refl 19276
law 19288
subst 19287 790 5 4756 19289
subst 19278 19279 19196 19285 19290
spec 17877 7898 17883
subst 19274 19276 19196 19291 19292
refl 19208
law 19294
subst 19273 19206 19196 19293 19295
subst 19212 19213 19200 19271 19296
spec 5646 19196 5652
subst 19199 19208 19200 19297 19298
subst 19199 19200 19193 19205 19299
* 4181 11092
* 5626 19185
= 19302 5644
= 19185 1
* 4179 5
* 4181 17
= 19306 1
+ 790 69
+ 4704 378
= 19309 1
+ 5 69
+ 17 378
= 19312 25
refl 19311
law 19314
subst 19313 69 7898 7915 19315
= 19309 18745
refl 19308
law 19318
subst 19317 790 5 4756 19319
subst 19310 19311 19196 19316 19320
= 17957 17960
spec 5650 17 5651
spec 19322 5 19323
subst 19307 19308 19196 19321 19324
= 19185 5655
refl 11092
law 19327
subst 19326 183 4179 4250 19328
subst 19304 19305 19196 19325 19329
refl 19301
law 19331
subst 19303 11092 19196 19330 19332
* 1 19185
= 19186 19334
subst 19335 313 4181 5679 19189
subst 19195 19301 19197 19333 19336
subst 19195 19197 19193 19300 19337
subst 19194 19184 19193 19338 19189
* 4179 5622
+ 17 1395
* 4181 19341
= 19342 1
+ 7898 18720
+ 5622 19344
+ 1400 18815
+ 19341 19346
= 19347 1
+ 5475 19344
+ 5 19349
+ 1395 19346
+ 17 19351
= 19352 25
= 19351 1
+ 7898 19217
+ 1395 18815
+ 1400 19356
= 19357 18435
refl 19355
law 19359
subst 19358 19217 19191 19218 19360
+ 1395 18435
+ 1400 5480
= 19362 19363
+ 1530 8
+ 1530 1
+ 5 19366
= 19365 19367
all 19368
spec 34 5475 2108
spec 19369 7898 19370
spec 19364 18720 19371
subst 19354 19355 19192 19361 19372
refl 19350
law 19374
subst 19353 19349 19192 19373 19375
+ 19341 1
+ 17 5480
= 19377 19378
spec 16438 5475 16439
spec 19379 19344 19380
subst 19348 19350 19193 19376 19381
* 51 5622
* 17 5622
+ 19383 19384
* 51 19341
* 127 19341
+ 19386 19387
= 19388 1
+ 5622 19384
+ 19341 19387
= 19391 19377
= 19387 1
+ 69 18851
* 127 1395
+ 378 19395
= 19396 1
+ 7898 18851
+ 1400 19395
= 19399 18435
= 19395 1
* 7898 127
spec 7902 127 7908
* 378 142
= 19404 3987
refl 18861
law 19406
subst 19405 69 7898 7915 19407
= 1 19404
spec 7921 127 7924
subst 19409 18861 18851 19410 19407
subst 19401 18861 19402 19408 19411
subst 19401 19402 18720 19403 19412
refl 19398
law 19414
subst 19400 18851 18720 19413 19415
+ 1 19395
= 19396 19417
refl 19394
law 19419
subst 19418 69 7898 7915 19420
subst 19397 19398 19344 19416 19421
* 127 25
+ 378 268
= 19423 19424
spec 17324 5 17325
spec 19425 5475 19426
subst 19393 19394 19344 19422 19427
refl 19390
law 19429
subst 19392 19384 19344 19428 19430
+ 1 19387
= 19388 19432
= 19386 1
+ 790 18528
* 51 1395
+ 4704 19436
= 19437 1
+ 5 18528
+ 17 19436
= 19440 25
spec 56 5475 2108
refl 19439
law 19443
subst 19441 18528 5475 19442 19444
+ 1 19436
= 19437 19446
refl 19435
law 19448
subst 19447 790 5 4756 19449
subst 19438 19439 5622 19445 19450
spec 17877 5475 17883
subst 19434 19435 5622 19451 19452
refl 19385
law 19454
subst 19433 19383 5622 19453 19455
subst 19389 19390 19345 19431 19456
spec 19322 5622 19323
subst 19343 19385 19345 19457 19458
subst 19343 19345 19193 19382 19459
* 4179 1615
* 4181 5403
= 19462 17957
refl 19461
law 19464
subst 19463 1615 5622 5683 19465
* 1 5403
= 19181 19467
refl 19175
law 19469
subst 19468 183 4179 4250 19470
subst 19183 19461 19340 19466 19471
subst 19183 19340 19193 19460 19472
subst 19183 19193 19184 19339 19473
subst 19183 19184 8558 19190 19474
subst 19182 19175 8558 19475 19470
* 1986 1
= 19477 19056
= 1 19178
= 19178 1
* 542 313
* 19481 8558
* 549 591
* 19483 1986
* 1 1986
= 19484 19485
spec 11866 313 11867
refl 19482
law 19488
subst 19486 19481 8558 19487 19489
= 1 19484
* 19483 1
* 549 601
= 19492 19493
spec 11892 313 11893
spec 19494 8558 19495
subst 19491 19482 19176 19496 19489
subst 19480 19482 19000 19490 19497
refl 19176
law 19499
subst 19479 19176 19000 19498 19500
refl 19001
law 19502
subst 19478 19000 19176 19501 19503
subst 19180 8558 19175 19476 19504
* 5403 1
* 9092 19506
* 19181 10291
= 19507 19508
* 9138 59
* 598 7933
= 19510 19511
all 19512
* 13303 59
* 966 70
= 19514 19515
all 19516
all 19517
spec 384 183 2108
spec 19518 542 19519
spec 19513 1615 19520
spec 19509 19039 19521
subst 19174 19177 19001 19505 19522
refl 19060
law 19524
subst 19173 19060 19001 19523 19525
refl 19054
law 19527
subst 19172 19001 19060 19526 19528
subst 19059 19062 19045 19170 19529
+ 19051 1
= 19052 19531
refl 19050
law 19533
subst 19532 18999 19002 2108 19534
subst 19053 19054 19045 19530 19535
+ 19032 1
* 1987 19537
+ 19051 19148
= 19538 19539
* 2123 8
+ 19022 19154
= 19541 19542
all 19543
spec 74 8559 2108
spec 19544 19040 19545
spec 19540 1 19546
subst 19048 19050 19045 19536 19547
mp 19046 19047 19548
intro 19549
mp 19038 19042 19550
intro 19551
mp 19030 2108 19552
intro 19553
gen 19554
mp 19005 19021 19555
intro 19556
dne 19557
mp 18998 2108 19558
intro 19559
gen 19560
mp 18919 18989 19561
intro 19562
dne 19563
mp 18916 2108 19564
intro 19565
gen 19566
mp 408 2108 19567
intro 19568
dne 19569
intro 19570
intro 19571
intro 19572
intro 19573
gen 19574
gen 19575
gen 19576
gen 19577
mp 431 18906 19578
intro 19579
* 1254 69
= 19581 1
* 127 83
* 127 69
* 142 19584
= 19585 1
* 127 17417
* 161 163
= 1 19588
spec 9866 70 9867
refl 380
law 19591
subst 19589 380 19587 19590 19592
= 19585 1160
= 19584 1
* 17 163
= 1 19596
= 19596 1
= 19596 70
refl 17417
law 19600
subst 19599 70 5655 9472 19601
subst 19598 18849 18716 18870 19602
subst 19597 17417 18716 19603 19601
* 17 64
= 19219 1
* 1 69
= 19228 59
refl 19607
law 19609
subst 19608 69 7898 7915 19610
* 5655 5
spec 9966 5 9967
* 70 5
= 19236 5655
refl 19614
law 19616
subst 19615 70 5655 9472 19617
= 1 19236
spec 7905 5 9975
subst 19619 19614 19605 19620 19617
subst 19606 19614 19612 19618 19621
subst 19606 19612 19607 19613 19622
subst 19606 19607 18716 19611 19623
= 19584 268
refl 83
law 19626
subst 19625 59 64 18463 19627
subst 19595 19605 18716 19624 19628
subst 19595 18716 17417 19604 19629
refl 19583
law 19631
subst 19594 83 17417 19630 19632
subst 19586 19587 380 19593 19633
spec 17793 59 17794
subst 19582 19583 380 19634 19635
gen 19636
gen 19637
gen 19638
gen 19639
mp 385 19580 19640
intro 19641
* 17 18371
s 19643
= 11095 19644
imp 19645 89
all 19646
imp 19647 89
s 59
* 6 19649
= 19650 371
spec 19646 19649 2108
s 64
* 208 19653
* 1 1
* 1 19655
s 19656
= 19654 19657
* 6 5
s 19659
* 8769 19660
= 19661 1
+ 19655 19656
+ 19655 19663
+ 19655 19664
+ 1 19665
+ 1 19666
+ 1 19667
+ 51 19668
+ 51 19669
* 208 208
* 208 19671
s 19672
* 6 6
* 6 19674
s 19675
= 1 19676
= 19676 1
+ 19669 51
+ 369 370
+ 369 19680
+ 369 19681
+ 5 19682
+ 5 19683
+ 5 19684
+ 51 19685
+ 19686 51
= 19687 1
+ 19668 51
+ 51 19689
+ 19685 51
+ 51 19691
= 19692 246
= 19691 1
+ 51 19667
+ 1 19695
spec 17913 19667 17915
+ 19667 51
+ 1 19698
+ 19684 51
+ 5 19700
= 19701 8
= 19700 1
+ 51 19666
+ 1 19704
spec 17913 19666 17915
+ 19666 51
+ 1 19707
+ 19683 51
+ 5 19709
= 19710 8
= 19709 1
+ 51 19665
+ 1 19713
spec 17913 19665 17915
+ 19665 51
+ 1 19716
+ 19682 51
+ 5 19718
= 19719 8
= 19718 1
+ 51 19664
+ 19655 19722
+ 369 246
+ 369 1
+ 51 19725
= 19724 19726
+ 18371 8
+ 18371 1
+ 5 19729
= 19728 19730
all 19731
spec 34 19655 2108
spec 19732 51 19733
spec 19727 19664 19734
+ 19664 51
+ 19655 19736
+ 19681 51
+ 369 19738
= 19739 19725
= 19738 1
+ 51 19663
+ 19655 19742
spec 19727 19663 19734
+ 19663 51
+ 19655 19745
+ 19680 51
+ 369 19747
= 19748 19725
= 19747 1
+ 51 19656
+ 19655 19751
spec 19727 19656 19734
+ 19656 51
+ 19655 19754
+ 370 51
+ 369 19756
= 19757 19725
+ 370 1
+ 1 370
= 19759 19760
spec 15 19656 2108
spec 19761 51 19762
refl 19755
law 19764
subst 19758 19754 19751 19763 19765
+ 19680 1
+ 369 19759
= 19767 19768
+ 18371 5
+ 19770 1
= 19771 19728
all 19772
spec 23 19655 2108
spec 19773 19656 19774
spec 19769 51 19775
subst 19750 19755 19752 19766 19776
subst 19750 19752 19742 19753 19777
refl 19746
law 19779
subst 19749 19745 19742 19778 19780
+ 19681 1
+ 369 19767
= 19782 19783
spec 19773 19663 19774
spec 19784 51 19785
subst 19741 19746 19743 19781 19786
subst 19741 19743 19722 19744 19787
refl 19737
law 19789
subst 19740 19736 19722 19788 19790
+ 19682 1
+ 369 19782
= 19792 19793
spec 19773 19664 19774
spec 19794 51 19795
subst 19721 19737 19723 19791 19796
subst 19721 19723 19713 19735 19797
refl 19717
law 19799
subst 19720 19716 19713 19798 19800
+ 19683 1
+ 5 19792
= 19802 19803
spec 22 19665 16480
spec 19804 51 19805
subst 19712 19717 19714 19801 19806
subst 19712 19714 19704 19715 19807
refl 19708
law 19809
subst 19711 19707 19704 19808 19810
+ 19684 1
+ 5 19802
= 19812 19813
spec 22 19666 16480
spec 19814 51 19815
subst 19703 19708 19705 19811 19816
subst 19703 19705 19695 19706 19817
refl 19699
law 19819
subst 19702 19698 19695 19818 19820
+ 19685 1
+ 5 19812
= 19822 19823
spec 22 19667 16480
spec 19824 51 19825
subst 19694 19699 19696 19821 19826
subst 19694 19696 19669 19697 19827
refl 19690
law 19829
subst 19693 19689 19669 19828 19830
+ 19686 1
+ 51 19822
= 19832 19833
spec 18418 19668 18419
spec 19834 51 19835
subst 19688 19690 19670 19831 19836
s 19669
= 1 19687
+ 19669 0
s 19840
+ 19686 0
s 19842
= 19843 208
add0 19669
law 19845
refl 19841
law 19847
subst 19844 19840 19669 19846 19848
addS 19669 0
law 19850
subst 19688 19841 19838 19849 19851
refl 19679
law 19853
subst 19839 19679 19838 19852 19854
= 19676 208
= 19675 1
+ 1 19655
+ 1 19858
+ 51 19859
* 246 19860
+ 5 369
+ 5 19862
+ 51 19863
* 4732 19864
= 19865 1
+ 1 19664
+ 19860 19867
+ 5 19681
+ 19864 19869
= 19870 1
+ 19859 19867
+ 51 19872
+ 19863 19869
+ 51 19874
= 19875 246
= 19874 1
+ 19858 19867
+ 1 19878
+ 19862 19869
+ 5 19880
= 19881 8
= 19880 1
+ 19655 19867
+ 1 19884
+ 369 19869
+ 5 19886
= 19887 8
+ 369 8
+ 5 19725
= 19889 19890
spec 19732 1 19733
spec 19891 19664 19892
refl 19885
law 19894
subst 19888 19884 19666 19893 19895
+ 19862 1
= 19897 19890
spec 22 19655 16480
spec 19898 19867 19899
subst 19883 19885 19667 19896 19900
refl 19879
law 19902
subst 19882 19878 19667 19901 19903
+ 19863 1
+ 5 19897
= 19905 19906
spec 22 19858 16480
spec 19907 19867 19908
subst 19877 19879 19668 19904 19909
refl 19873
law 19911
subst 19876 19872 19668 19910 19912
+ 19864 1
+ 51 19905
= 19914 19915
spec 18418 19859 18419
spec 19916 19867 19917
subst 19871 19873 19669 19913 19918
* 51 19860
* 1 19860
+ 19920 19921
* 51 19864
* 5 19864
+ 19923 19924
= 19925 1
+ 19860 19921
+ 19864 19924
= 19928 19914
= 19924 1
* 1 19859
+ 52 19931
* 5 19863
+ 3390 19933
= 19934 1
+ 1 19931
+ 5 19933
= 19937 8
= 19933 1
* 1 19858
+ 19655 19940
* 5 19862
+ 369 19942
= 19943 19725
* 5 8
+ 369 59
= 19945 19946
spec 73 1 3409
spec 19947 19655 19948
refl 19941
law 19950
subst 19944 19940 19663 19949 19951
spec 19947 19858 19948
subst 19939 19941 19664 19952 19953
refl 19936
law 19955
subst 19938 19931 19664 19954 19956
+ 1 19933
= 19934 19958
refl 19932
law 19960
subst 19959 52 1 3396 19961
subst 19935 19936 19867 19957 19962
spec 3408 19859 3410
subst 19930 19932 19867 19963 19964
refl 19927
law 19966
subst 19929 19921 19867 19965 19967
+ 1 19924
= 19925 19969
= 19923 1
* 51 19859
+ 13753 19972
* 51 19863
+ 13753 19974
= 19975 1
+ 51 19972
+ 51 19974
= 19978 246
= 19974 1
* 51 19858
+ 55 19981
* 51 19862
+ 790 19983
= 19984 1
+ 1 19981
+ 5 19983
= 19987 8
= 19983 1
* 51 19655
+ 55 19990
* 51 369
+ 790 19992
= 19993 1
+ 1 19990
+ 5 19992
= 19996 8
spec 56 19655 2108
refl 19995
law 19999
subst 19997 19990 19655 19998 20000
+ 1 19992
= 19993 20002
refl 19991
law 20004
subst 20003 55 1 3716 20005
subst 19994 19995 19858 20001 20006
spec 17881 1 17882
spec 17880 19655 20008
subst 19989 19991 19858 20007 20009
refl 19986
law 20011
subst 19988 19981 19858 20010 20012
+ 1 19983
= 19984 20014
refl 19982
law 20016
subst 20015 55 1 3716 20017
subst 19985 19986 19859 20013 20018
spec 17880 19858 20008
subst 19980 19982 19859 20019 20020
refl 19977
law 20022
subst 19979 19972 19859 20021 20023
+ 1 19974
= 19975 20025
refl 19973
law 20027
subst 20026 13753 51 13817 20028
subst 19976 19977 19860 20024 20029
spec 18546 19859 18547
subst 19971 19973 19860 20030 20031
refl 19922
law 20033
subst 19970 19920 19860 20032 20034
subst 19926 19927 19868 19968 20035
spec 5650 1 5651
spec 5649 19860 20037
subst 19866 19922 19868 20036 20038
subst 19866 19868 19669 19919 20039
* 246 19671
* 4732 19674
= 20042 5647
= 19674 1
* 246 246
* 4732 4732
= 20046 1
+ 246 19858
spec 18417 19858 18957
* 1 246
+ 18544 20050
* 51 4732
* 5 4732
+ 20052 20053
= 20054 1
+ 246 20050
+ 4732 20053
= 20057 18416
= 20053 1
+ 52 19655
+ 3390 369
+ 1 369
= 20061 20062
refl 20060
law 20064
subst 20063 52 1 3396 20065
spec 3408 1 3410
subst 20059 20060 19858 20066 20067
refl 20056
law 20069
subst 20058 20050 19858 20068 20070
+ 1 20053
= 20054 20072
= 20052 1
+ 13753 790
= 20075 1
+ 51 55
+ 51 790
= 20078 246
refl 20077
law 20080
subst 20079 55 1 3716 20081
+ 1 790
= 20075 20083
refl 18545
law 20085
subst 20084 13753 51 13817 20086
subst 20076 20077 246 20082 20087
spec 18546 1 18547
subst 20074 18545 246 20088 20089
refl 20051
law 20091
subst 20073 18544 246 20090 20092
subst 20055 20056 20048 20071 20093
spec 5649 246 20037
subst 20047 20051 20048 20094 20095
subst 20047 20048 19860 20049 20096
* 246 208
* 4732 6
= 20099 5647
refl 20098
law 20101
subst 20100 208 246 18978 20102
* 1 6
= 19674 20104
refl 19671
law 20106
subst 20105 208 246 18978 20107
subst 20044 20098 20045 20103 20108
subst 20044 20045 19860 20097 20109
refl 20041
law 20111
subst 20043 19671 19860 20110 20112
* 1 19674
= 19675 20114
refl 19672
law 20116
subst 20115 208 246 18978 20117
subst 19857 20041 19861 20113 20118
subst 19857 19861 19669 20040 20119
refl 19673
law 20121
subst 19856 19672 19669 20120 20122
subst 19678 19838 19679 19855 20123
subst 19678 19679 19670 19837 20124
subst 19677 19673 19670 20125 20122
+ 51 246
+ 51 19858
* 20127 20128
+ 51 4732
+ 51 19862
* 20130 20131
= 20132 1
+ 1 19867
+ 51 20134
+ 20128 20135
+ 5 19869
+ 51 20137
+ 20131 20138
= 20139 1
+ 19858 20135
+ 51 20141
+ 19862 20138
+ 51 20143
= 20144 246
= 20143 1
+ 19655 20135
+ 1 20147
+ 369 20138
+ 5 20149
= 20150 8
= 20149 1
+ 19655 20134
+ 51 20153
+ 369 20137
+ 51 20155
= 20156 246
= 20155 1
spec 19891 19867 19892
subst 20158 19885 19667 19896 20159
refl 20154
law 20161
subst 20157 20153 19667 20160 20162
spec 19727 20134 19734
subst 20152 20154 19695 20163 20164
refl 20148
law 20166
subst 20151 20147 19695 20165 20167
spec 19898 20135 19899
subst 20146 20148 19696 20168 20169
subst 20146 19696 19669 19697 20170
refl 20142
law 20172
subst 20145 20141 19669 20171 20173
+ 20131 1
+ 51 19897
= 20175 20176
spec 18418 19858 18419
spec 20177 20135 20178
subst 20140 20142 19670 20174 20179
* 51 20128
* 246 20128
+ 20181 20182
* 51 20131
* 4732 20131
+ 20184 20185
= 20186 1
+ 20128 20182
+ 20131 20185
= 20189 20175
= 20185 1
+ 1 19663
+ 20128 20192
+ 5 19680
+ 20131 20194
= 20195 1
+ 19858 20192
+ 51 20197
+ 19862 20194
+ 51 20199
= 20200 246
= 20199 1
+ 19655 20192
+ 1 20203
+ 369 20194
+ 5 20205
= 20206 8
spec 19891 19663 19892
refl 20204
law 20209
subst 20207 20203 19867 20208 20210
spec 19898 20192 19899
subst 20202 20204 20134 20211 20212
refl 20198
law 20214
subst 20201 20197 20134 20213 20215
spec 20177 20192 20178
subst 20196 20198 20135 20216 20217
* 1 20128
+ 20181 20219
* 5 20131
+ 20184 20221
= 20222 1
+ 20128 20219
+ 20131 20221
= 20225 20175
= 20221 1
+ 52 19940
+ 3390 19942
= 20229 1
+ 1 19940
+ 5 19942
= 20232 8
refl 20231
law 20234
subst 20233 19940 19663 19949 20235
+ 1 19942
= 20229 20237
refl 20228
law 20239
subst 20238 52 1 3396 20240
subst 20230 20231 20192 20236 20241
spec 3408 19858 3410
subst 20227 20228 20192 20242 20243
refl 20224
law 20245
subst 20226 20219 20192 20244 20246
+ 1 20221
= 20222 20248
= 20184 1
+ 13753 19981
+ 13753 19983
= 20252 1
+ 51 19981
+ 51 19983
= 20255 246
refl 20254
law 20257
subst 20256 19981 19858 20010 20258
= 20252 20014
refl 20251
law 20261
subst 20260 13753 51 13817 20262
subst 20253 20254 20128 20259 20263
spec 18546 19858 18547
subst 20250 20251 20128 20264 20265
refl 20220
law 20267
subst 20249 20181 20128 20266 20268
subst 20223 20224 20193 20247 20269
spec 5649 20128 20037
subst 20191 20220 20193 20270 20271
subst 20191 20193 20135 20218 20272
refl 20188
law 20274
subst 20190 20182 20135 20273 20275
+ 1 20185
= 20186 20277
refl 20183
law 20279
subst 20278 20181 20128 20266 20280
subst 20187 20188 20136 20276 20281
* 20130 1
+ 55 5647
= 20283 20284
spec 5650 246 5651
spec 20285 20128 20286
subst 20133 20183 20136 20282 20287
subst 20133 20136 19670 20180 20288
* 208 1
s 20290
* 20127 20291
* 20130 19660
= 20293 20283
= 19660 1
+ 19858 51
+ 19862 51
= 20297 1
+ 51 19655
+ 1 20299
spec 17913 19655 17915
+ 19655 51
+ 1 20302
+ 369 51
+ 5 20304
= 20305 8
= 19725 20062
spec 15 19655 2108
spec 20307 51 20308
refl 20303
law 20310
subst 20306 20302 20299 20309 20311
spec 19898 51 19899
subst 20298 20303 20300 20312 20313
subst 20298 20300 20128 20301 20314
s 19858
= 1 20297
+ 19858 0
s 20318
+ 19862 0
s 20320
= 20321 208
add0 19858
law 20323
refl 20319
law 20325
subst 20322 20318 19858 20324 20326
addS 19858 0
law 20328
subst 20298 20319 20316 20327 20329
refl 20296
law 20331
subst 20317 20296 20316 20330 20332
= 19660 208
= 19659 1
* 246 1
* 4732 5
= 20337 1
+ 55 19655
+ 790 369
= 20340 20062
refl 20339
law 20342
subst 20341 55 1 3716 20343
spec 5649 1 20037
subst 20338 20339 19858 20344 20345
= 19659 64
refl 20290
law 20348
subst 20347 208 246 18978 20349
subst 20335 20336 19858 20346 20350
refl 20291
law 20352
subst 20334 20290 19858 20351 20353
subst 20295 20316 20296 20333 20354
subst 20295 20296 20128 20315 20355
refl 20292
law 20357
subst 20294 20291 20128 20356 20358
* 1 19660
= 19661 20360
s 208
= 8769 1
+ 246 51
+ 4732 51
= 20365 1
+ 51 5485
+ 51 4735
= 20368 246
refl 20367
law 20370
subst 20369 5485 246 18962 20371
spec 18417 51 18957
subst 20366 20367 20127 20372 20373
s 246
= 1 20365
+ 246 0
s 20377
+ 4732 0
s 20379
= 20380 208
add0 246
law 20382
refl 20378
law 20384
subst 20381 20377 246 20383 20385
addS 246 0
law 20387
subst 20366 20378 20375 20386 20388
refl 20364
law 20390
subst 20376 20364 20375 20389 20391
= 8769 208
refl 20362
law 20394
subst 20393 208 246 18978 20395
subst 20363 20375 20364 20392 20396
subst 20363 20364 20127 20374 20397
* 20362 20291
refl 20399
law 20400
subst 20361 20362 20127 20398 20401
subst 19662 20292 20129 20359 20402
subst 19662 20129 19670 20289 20403
subst 19662 19670 19673 20126 20404
subst 19658 208 5 13178 20405
mp 19651 19652 20406
intro 20407
mp 19648 2108 20408
intro 20409
gen 20410
mp 211 13171 20411
intro 20412
dne 20413
intro 20414
gen 20415
mp 377 19642 20416
intro 20417
spec 213 1 2108
mp 207 20419 11354
intro 20420
gen 20421
mp 368 20418 20422
intro 20423
imp 346 89
all 20425
= 15189 17
imp 20427 89
all 20428
imp 20429 89
imp 20430 89
imp 646 20431
imp 20432 89
imp 20433 89
all 20434
imp 20435 89
* 208 5
spec 330 20437 2108
spec 20436 17 20438
imp 654 89
all 20440
imp 20441 89
spec 20440 1 2108
imp 15196 654
* 411 1
+ 20445 5
= 20446 542
imp 20447 89
all 20448
imp 20449 89
imp 20450 89
imp 8268 20451
imp 20452 89
imp 20453 8277
all 20454
= 339 549
imp 20456 89
all 20457
imp 20458 89
imp 20459 89
imp 337 20460
imp 20461 89
= 549 348
imp 20463 89
all 20464
imp 20465 89
imp 20466 89
imp 337 20467
imp 20468 89
imp 20462 20469
all 20470
all 20471
spec 359 127 2108
spec 20472 17 20473
spec 20455 5 20474
spec 20444 1 20475
mp 346 20476 2108
mp 355 20443 20477
intro 20478
mp 20442 2108 20479
intro 20480
gen 20481
mp 20426 20439 20482
intro 20483
dne 20484
gen 20485
gen 20486
gen 20487
mp 366 20424 20488
intro 20489
mp 345 2108 15319
intro 20491
dne 20492
mp 337 2108 20493
mp 343 2108 2108
intro 20495
intro 20496
mp 345 2108 20497
intro 20498
dne 20499
spec 494 1 2108
= 1 15332
subst 20502 339 142 2108 15340
subst 11071 339 348 15341 20503
mp 349 20501 20504
intro 20505
mp 496 2108 20506
intro 20507
gen 20508
mp 342 20500 20509
intro 20510
dne 20511
mp 352 20494 20512
intro 20513
intro 20514
gen 20515
gen 20516
gen 20517
gen 20518
mp 360 20490 20519
intro 20520
= 319 183
imp 20522 89
all 20523
imp 20524 89
imp 20525 89
imp 317 20526
imp 20527 89
imp 20528 89
all 20529
imp 20530 89
imp 329 20531
all 20532
= 13183 0
imp 20534 89
all 20535
imp 20536 89
imp 20537 89
imp 13182 20538
imp 20539 89
imp 20540 89
all 20541
imp 20542 89
ind 329
+ 58 0
= 20545 0
imp 20546 89
all 20547
imp 20548 89
imp 20549 89
imp 250 20550
imp 20551 89
spec 20541 0 2108
mp 250 2108 18921
* 208 0
+ 20555 0
= 20556 0
spec 20547 0 2108
* 6 0
+ 20559 0
= 20560 1
mul0 208
law 20562
add0 20555
law 20564
subst 20561 20555 0 20563 20565
mp 20557 20558 20566
intro 20567
mp 20549 20554 20568
intro 20569
mp 20552 20553 20570
intro 20571
mp 20543 20544 20572
+ 601 5
= 20574 313
imp 20575 89
all 20576
imp 20577 89
imp 20578 89
imp 10169 20579
imp 20580 89
imp 20581 89
all 20582
imp 20583 89
mp 323 2108 2108
intro 20585
intro 20586
mp 325 2108 20587
intro 20588
dne 20589
+ 15371 5
= 20591 591
imp 20592 89
all 20593
imp 20594 89
imp 20595 89
imp 13209 20596
imp 20597 89
imp 20598 89
all 20599
imp 20600 89
= 6 313
imp 20602 89
= 8498 591
imp 20604 89
all 20605
imp 20606 89
+ 601 183
= 20608 313
imp 20609 89
all 20610
imp 20611 89
imp 20612 89
imp 20607 20613
imp 20614 89
spec 20599 6 2108
imp 2296 89
= 8503 5
imp 20618 89
all 20619
imp 20620 89
imp 20617 20621
imp 2155 20622
spec 225 6 2108
spec 20623 313 20624
mp 14662 20625 2108
mp 20603 20626 2108
mp 20607 2108 20627
+ 318 6
= 20629 183
spec 20610 1 2108
+ 598 183
= 20632 1
s 319
s 15362
= 20635 208
refl 20634
law 20637
subst 20636 319 17 2108 20638
addS 318 5
law 20640
subst 20633 20634 183 20639 20641
mp 20630 20631 20642
intro 20643
mp 20612 20628 20644
intro 20645
mp 20615 20616 20646
intro 20647
mp 20601 2108 20648
intro 20649
+ 601 0
= 20651 313
imp 20652 89
all 20653
imp 20654 89
imp 20655 89
imp 11026 20656
imp 20657 89
spec 20599 0 2108
spec 250 127 2108
mp 11026 2108 20660
* 313 208
+ 20662 0
= 20663 183
spec 20653 208 2108
+ 15779 0
= 20666 1
+ 318 313
= 15625 1
+ 64 1
+ 64 183
= 20670 20671
= 1 591
= 1 183
subst 20674 6 313 2108 2435
refl 313
law 20676
subst 20673 313 6 20675 20677
+ 58 6
refl 20679
law 20680
subst 20672 6 313 20678 20681
subst 20669 20629 183 20642 20682
mulS 313 1
law 20684
add0 20662
law 20686
subst 20667 20662 20668 20685 20687
subst 20667 20668 183 20683 20688
mp 20664 20665 20689
intro 20690
mp 20655 20661 20691
intro 20692
mp 20658 20659 20693
intro 20694
mp 20601 2108 20695
intro 20696
mp 20603 20650 20697
intro 20698
dne 20699
mp 20601 2108 20700
intro 20701
gen 20702
mp 322 20590 20703
intro 20704
dne 20705
intro 20706
mp 325 2108 15517
intro 20708
dne 20709
mp 317 20707 20710
mp 20584 2108 20711
intro 20712
gen 20713
mp 328 2108 20714
intro 20715
dne 20716
intro 20717
gen 20718
mp 20533 20573 20719
gen 20720
mp 331 20521 20721
intro 20722
= 8 313
imp 20724 89
all 20725
imp 20726 89
imp 20727 298
imp 259 20728
all 20729
imp 20730 302
imp 20731 89
imp 20732 89
imp 259 20733
imp 20734 89
imp 20735 89
all 20736
imp 20737 89
imp 310 20738
all 20739
imp 1007 298
imp 259 20741
all 20742
imp 20743 215
imp 20744 89
imp 20745 89
imp 259 20746
imp 20747 89
imp 20748 89
all 20749
imp 20750 89
ind 310
= 59 183
imp 20753 89
all 20754
imp 20755 89
imp 1007 20756
imp 259 20757
all 20758
imp 117 89
imp 20759 20760
imp 20761 89
imp 20762 89
imp 250 20763
imp 20764 89
spec 20749 208 2108
mp 1007 14086 2108
mp 14082 14083 20767
intro 20768
dne 20769
intro 20770
intro 20771
gen 20772
mp 20759 2108 20773
mp 117 20774 15171
intro 20775
mp 20762 20554 20776
intro 20777
mp 20765 20766 20778
intro 20779
mp 20751 20752 20780
imp 7333 298
imp 259 20782
all 20783
imp 665 89
imp 20784 20785
imp 20786 89
imp 20787 89
imp 259 20788
imp 20789 89
imp 20790 89
all 20791
imp 20792 89
* 5 183
= 246 20794
imp 20795 89
all 20796
imp 20797 89
* 17 313
= 59 20799
imp 20800 89
all 20801
imp 20802 89
imp 20727 20803
imp 259 20804
all 20805
= 128 20794
imp 20807 89
all 20808
imp 20809 89
imp 20810 89
imp 20806 20811
imp 20812 89
imp 20813 89
imp 20798 20814
imp 20815 89
spec 20791 20104 2108
spec 265 6 7307
mp 259 20818 2108
spec 250 5 2108
mp 11374 20819 20820
mp 20798 2108 20821
imp 20674 89
= 70 163
imp 20824 89
all 20825
imp 20826 89
imp 7700 20827
spec 278 5 9492
spec 20828 183 20829
imp 393 446
imp 259 20831
spec 20832 1 2108
mp 259 20833 2108
spec 281 17 10170
spec 224 183 15873
mp 20727 20836 2108
mp 20823 20837 2108
mp 317 20835 20838
mp 294 20834 20839
mp 298 20830 20840
mp 20803 2108 20841
intro 20842
= 64 20794
spec 20801 5 2108
= 5655 20799
subst 1565 1 183 2108 2557
* 1 313
= 318 20848
spec 66 183 2108
spec 20849 5 20850
subst 20846 183 1 20847 20851
mp 20844 20845 20852
intro 20853
mp 20803 2108 20854
intro 20855
mp 20823 20843 20856
intro 20857
dne 20858
intro 20859
intro 20860
gen 20861
mp 20806 2108 20862
= 8 20794
imp 20864 89
all 20865
imp 20866 89
spec 14131 1 14132
spec 16021 20104 20868
mp 136 20869 2108
spec 289 1 2108
spec 288 6 20871
mp 11374 20872 20820
mp 20867 20870 20873
mp 20810 20863 20874
intro 20875
mp 20813 20822 20876
intro 20877
mp 20816 20817 20878
intro 20879
intro 20880
mp 136 2108 2108
intro 20882
intro 20883
mp 303 2108 20884
intro 20885
dne 20886
mp 136 20881 20887
intro 20888
mp 301 2108 2108
intro 20890
intro 20891
mp 303 2108 20892
intro 20893
dne 20894
mp 301 20889 20895
intro 20896
mp 304 2108 2108
intro 20898
intro 20899
mp 306 2108 20900
intro 20901
dne 20902
mp 304 20897 20903
intro 20904
mp 306 2108 14628
intro 20906
dne 20907
mp 259 20905 20908
intro 20909
mp 307 20910 2108
mp 20793 2108 20911
intro 20912
gen 20913
mp 309 2108 20914
intro 20915
dne 20916
intro 20917
gen 20918
mp 20740 20781 20919
gen 20920
mp 312 20723 20921
intro 20922
+ 9382 1
= 20924 69
imp 20925 89
all 20926
imp 20927 89
= 25 9382
imp 20929 89
all 20930
imp 20931 89
= 128 17312
imp 20933 89
all 20934
imp 20935 89
+ 17312 1
= 20937 5
imp 20938 89
all 20939
imp 20940 89
imp 20941 136
imp 20936 20942
spec 16022 3390 16023
spec 20943 59 20944
= 5 3390
spec 15876 3390 15877
= 1 9382
refl 3390
law 20949
subst 20948 3390 5 6333 20950
mp 20946 20947 20951
mp 20932 20945 20952
= 20937 163
imp 20954 89
all 20955
imp 20956 89
imp 259 20957
imp 3486 20958
= 162 1158
imp 20960 89
all 20961
imp 20962 89
imp 123 20963
imp 2116 20964
all 20965
= 4768 163
imp 20967 89
all 20968
imp 20969 89
imp 123 20970
imp 11070 20971
all 20972
all 20973
spec 172 5 2108
spec 20974 5 20975
spec 20966 51 20976
spec 20959 1 20977
mp 3476 20978 4902
mp 259 20979 2108
mp 20928 20953 20980
intro 20981
gen 20982
gen 20983
mp 290 20923 20984
intro 20985
+ 4226 1
= 20987 4735
imp 20988 89
all 20989
imp 20990 89
= 6635 18
imp 20992 89
all 20993
imp 20994 89
imp 20995 16019
all 20996
spec 181 5 2108
spec 20997 1 20998
spec 179 51 20999
= 184 4735
imp 21001 89
all 21002
imp 21003 89
= 20987 183
imp 21005 89
all 21006
imp 21007 89
+ 4231 1
= 21009 313
imp 21010 89
all 21011
imp 21012 89
= 21009 5
imp 21014 89
all 21015
imp 21016 89
imp 2155 21017
imp 21013 21018
+ 5662 1
= 21020 17
imp 21021 89
all 21022
imp 21023 89
= 21020 5
imp 21025 89
all 21026
imp 21027 89
imp 123 21028
imp 21024 21029
all 21030
spec 140 4735 2108
spec 21031 6 21032
spec 21019 5485 21033
= 4735 6
imp 4740 21017
spec 125 4735 2108
spec 21036 6 21037
subst 20674 6 4732 4763 2435
subst 4740 4732 6 21039 4738
mp 21035 21038 21040
mp 21008 21034 21041
= 7 4735
imp 21043 89
all 21044
imp 21045 89
imp 201 2155
imp 11079 21047
spec 2291 208 2292
spec 21048 5485 21049
mp 188 21050 2108
= 208 5485
imp 18960 201
spec 125 208 2108
spec 21053 5485 21054
subst 18963 5485 246 18962 18976
subst 18960 246 5485 21056 18978
mp 21052 21055 21057
mp 21046 21051 21058
mp 21004 21042 21059
mp 20991 21000 21060
intro 21061
gen 21062
gen 21063
mp 283 20986 21064
intro 21065
= 1160 378
imp 21067 89
all 21068
imp 21069 89
* 127 64
= 21071 69
spec 21068 64 2108
* 142 7898
= 21074 1
* 268 5
* 1158 17
= 21077 5655
refl 21076
law 21079
subst 21078 268 17 2108 21080
= 1 21077
spec 6533 5 6539
subst 21082 21076 21071 21083 21080
subst 21075 21076 69 21081 21084
mp 21072 21073 21085
intro 21086
mp 21070 2108 21087
intro 21088
gen 21089
mp 271 2108 21090
intro 21091
dne 21092
intro 21093
gen 21094
gen 21095
gen 21096
mp 280 21066 21097
intro 21098
+ 13753 1
= 21100 69
imp 21101 89
all 21102
imp 21103 89
= 246 13753
imp 21105 89
all 21106
imp 21107 89
= 21100 5
imp 21109 89
all 21110
imp 21111 89
imp 21112 259
imp 21108 21113
spec 2448 13753 2449
spec 21114 59 21115
= 51 13753
spec 2455 13753 2456
= 1 13753
refl 13753
law 21120
subst 21119 13753 51 13817 21121
mp 21117 21118 21122
mp 21108 21116 21123
= 21100 163
imp 21125 89
all 21126
imp 21127 89
imp 259 21128
imp 523 21129
= 16076 1158
imp 21131 89
all 21132
imp 21133 89
imp 123 21134
imp 389 21135
all 21136
spec 16091 5 16092
spec 21137 51 21138
spec 21130 1 21139
mp 255 21140 2108
mp 259 21141 2108
mp 21104 21124 21142
intro 21143
intro 21144
gen 21145
gen 21146
mp 267 21099 21147
intro 21148
gen 11380
mp 251 21149 21150
intro 21151
imp 132 89
= 236 235
= 235 7852
imp 21155 10231
imp 18926 21156
= 7852 236
imp 21158 1269
imp 16019 21159
all 21160
spec 241 5 2108
spec 21161 17 21162
spec 21157 1 21163
imp 20785 393
spec 221 17 2108
spec 21165 5 21166
mp 21153 21167 2108
mp 405 21164 21168
* 127 6
= 1 21170
refl 235
law 21172
subst 21171 235 236 2108 21173
mp 21154 21169 21174
subst 1054 5 17 21175 4139
mp 37 2108 21176
intro 21177
= 7852 235
imp 21179 7088
imp 147 21180
= 7855 236
imp 21182 10837
imp 12727 21183
all 21184
spec 241 17 2108
spec 21185 5 21186
spec 21181 1 21187
mp 132 21188 2108
mp 237 21189 2108
mp 37 2108 21190
intro 21191
mp 21153 21178 21192
intro 21193
dne 21194
intro 21195
gen 21196
gen 21197
gen 21198
mp 245 21152 21199
intro 21200
= 20104 0
= 142 143
= 1 5665
refl 4236
law 21205
subst 21204 4236 127 5669 21206
subst 21203 0 1 5388 21207
subst 3121 128 17 2108 21208
intro 21209
= 20670 0
= 17149 0
imp 21212 206
spec 233 64 2108
spec 21213 1 21214
+ 7898 5
= 21216 1
= 1 20794
mulS 1 5
law 21219
refl 20104
law 21221
subst 21218 20104 20670 21220 21222
subst 21217 20104 0 2108 21223
mp 21211 21215 21224
mp 206 21210 21225
intro 21226
+ 21170 20104
+ 21170 0
= 21228 21229
+ 1 20794
= 21231 13826
= 20794 0
imp 21232 21233
+ 1 20799
= 21235 13
= 20799 5
imp 21236 21237
all 21238
spec 46 20104 2108
spec 21239 0 21240
spec 21234 21170 21241
+ 4172 20794
= 21243 1
* 128 6
* 3621 183
= 21246 1
* 17 6
* 127 183
= 21249 1
+ 4172 0
= 1 21251
add0 21170
law 21253
refl 21229
law 21255
subst 21252 21229 21170 21254 21256
= 1 4172
refl 21170
law 21259
subst 21258 21170 21248 2108 21260
subst 21250 21170 21229 21257 21261
* 1 183
= 21246 21263
refl 21245
law 21265
subst 21264 128 17 2108 21266
subst 21247 21248 21229 21262 21267
+ 5475 127
+ 64 21269
+ 1 21270
= 1 21246
* 4227 4732
+ 5 142
* 21274 4179
= 21275 1
+ 1 64
+ 21277 21269
+ 19196 1
+ 5 17149
= 21279 21280
spec 22 64 16480
spec 21281 21269 21282
* 1 4732
* 127 4732
+ 21284 21285
* 5 4179
+ 21287 4180
= 21288 1
+ 21277 21285
+ 19196 4180
= 21291 21279
= 4180 1
+ 127 5475
spec 5659 5475 5660
+ 17312 163
= 4190 1
+ 127 163
= 4194 143
refl 21298
law 21300
subst 21299 163 5475 5489 21301
= 4190 5638
spec 53 127 2108
refl 21296
law 21305
subst 21303 17312 127 21304 21306
subst 21297 21298 21294 21302 21307
* 142 246
+ 4189 1160
= 21309 21310
spec 19263 51 19264
spec 21311 5 21312
subst 21293 21296 21294 21308 21313
subst 21293 21294 21269 21295 21314
refl 21290
law 21316
subst 21292 21285 21269 21315 21317
+ 1 4180
= 21288 21319
= 21287 1
+ 52 64
+ 3390 7898
+ 1 7898
= 21323 21324
refl 21322
law 21326
subst 21325 52 1 3396 21327
spec 3408 5 3410
subst 21321 21322 21277 21328 21329
refl 21286
law 21331
subst 21320 21284 21277 21330 21332
subst 21289 21290 21278 21318 21333
* 21274 1
+ 59 1160
= 21335 21336
spec 79 127 16601
spec 21337 4732 21338
subst 21276 21286 21278 21334 21339
subst 21276 21278 21271 21283 21340
* 4227 6
* 21274 183
= 21343 21335
refl 21342
law 21345
subst 21344 6 4732 4763 21346
spec 5659 1 5660
subst 21264 128 4227 21348 21266
subst 21247 21342 21273 21347 21349
subst 21247 21273 21271 21341 21350
subst 21272 21245 21271 21351 21266
+ 21269 21277
+ 4175 19196
= 21354 1
+ 64 127
+ 1 21356
+ 5475 21357
+ 7898 142
+ 5 21359
+ 1395 21360
= 21361 1
+ 5475 21356
+ 1 21363
+ 1395 21359
+ 5 21365
= 21366 8
+ 1395 17149
+ 7898 5480
= 21368 21369
spec 19369 64 19370
spec 21370 127 21371
refl 21364
law 21373
subst 21367 21363 21270 21372 21374
spec 19369 1 19370
spec 18405 21356 21376
subst 21362 21364 21271 21375 21377
+ 127 21277
+ 5475 21379
+ 142 19196
+ 1395 21381
= 21382 5480
= 21381 1
+ 127 64
+ 1 21385
+ 142 7898
+ 5 21387
= 21388 8
spec 5659 64 5660
refl 21386
law 21391
subst 21389 21385 21356 21390 21392
spec 6619 64 16922
subst 21384 21386 21357 21393 21394
refl 21380
law 21396
subst 21383 21379 21357 21395 21397
+ 4175 1
+ 1395 143
= 21399 21400
+ 1530 5
+ 21402 1
= 21403 19365
all 21404
spec 23 5475 2108
spec 21405 127 21406
spec 21401 21277 21407
subst 21355 21380 21358 21398 21408
subst 21355 21358 21271 21378 21409
+ 21269 20104
+ 4175 20794
= 21412 21399
= 20794 1
= 20794 59
subst 21415 6 4732 4763 21222
subst 21414 21284 21277 21330 21416
refl 21411
law 21418
subst 21413 20104 21277 21417 21419
= 21243 21231
= 4172 1
= 4172 1160
subst 21423 6 4732 4763 21260
subst 21422 21285 21269 21315 21424
refl 21228
law 21426
subst 21421 21170 21269 21425 21427
subst 21244 21411 21353 21420 21428
subst 21244 21353 21271 21410 21429
subst 21244 21271 21245 21352 21430
subst 21244 21245 21229 21268 21431
mp 21230 21242 21432
mp 21202 21227 21433
mp 7088 2108 21434
intro 21435
gen 21436
mp 131 2108 21437
intro 21438
dne 21439
intro 21440
intro 21441
gen 21442
gen 21443
gen 21444
mp 242 21201 21445
intro 21446
+ 5 208
= 21448 0
= 208 0
imp 21449 21450
imp 232 21451
all 21452
= 13826 0
imp 21454 11334
ind 232
mp 21455 21456 11350
= 9 0
nz 8
law 21459
= 2052 1
+ 17 6
= 1 21462
addS 5 1
law 21464
refl 21448
law 21466
subst 21463 21448 9 21465 21467
subst 21461 21448 0 2108 21468
mp 21458 21460 21469
intro 21470
dne 21471
intro 21472
intro 21473
gen 21474
mp 21453 21457 21475
gen 21476
mp 234 21447 21477
intro 21478
spec 2291 1 2292
spec 10179 5 21480
spec 8750 1 8751
mp 123 21482 2108
mp 202 21483 2108
mp 201 21481 21484
mp 219 21485 2108
mp 13866 13867 21486
intro 21487
dne 21488
intro 21489
intro 21490
gen 21491
gen 21492
mp 230 21479 21493
intro 21494
mp 207 20419 2108
spec 1789 1 2108
+ 591 5
= 21498 1
= 1 148
refl 150
law 21501
subst 21500 150 17 2108 21502
subst 1035 17 150 21503 3077
= 21498 143
+ 51 4227
+ 127 208
+ 142 6
= 1 21508
= 21508 1
+ 142 4732
= 21511 1
+ 51 3621
= 21513 246
refl 6615
law 21515
subst 21514 128 4227 21348 21516
+ 142 246
+ 51 143
= 21518 21519
spec 16914 51 16915
spec 21520 1 21521
subst 21512 6615 21506 21517 21522
= 21508 143
refl 21507
law 21525
subst 21524 208 246 18978 21526
subst 21510 6614 21506 21523 21527
subst 21509 21507 21506 21528 21526
+ 4181 1
+ 5626 5
= 21531 1
+ 5626 1
= 21533 21519
spec 18418 127 18419
spec 21534 1 21535
subst 21532 6615 21506 21517 21536
= 21498 13
refl 695
law 21539
subst 21538 313 4181 5679 21540
subst 21499 21530 21506 21537 21541
subst 21499 21506 21507 21529 21542
subst 21505 208 5 13178 21543
subst 21499 150 17 21504 21544
mp 2617 21497 21545
intro 21546
mp 1791 2108 21547
intro 21548
gen 21549
mp 211 21496 21550
intro 21551
dne 21552
mp 2620 2108 21553
intro 21554
= 127 128
subst 21556 0 1 5388 6365
subst 2732 25 5 2108 21557
mp 37 2108 21558
intro 21559
dne 21560
mp 2620 2108 21561
intro 21562
mp 207 21555 21563
intro 21564
dne 21565
mp 2620 2108 21566
intro 21567
gen 21568
mp 122 2108 21569
intro 21570
dne 21571
intro 21572
intro 21573
gen 21574
gen 21575
mp 226 21495 21576
intro 21577
imp 201 89
= 8 183
imp 21580 89
all 21581
imp 21582 89
imp 21579 21583
all 21584
imp 221 21585
all 21586
imp 112 89
imp 21588 1007
all 21589
ind 221
mp 112 2108 11287
intro 21592
dne 21593
intro 21594
gen 21595
mp 21590 21591 21596
spec 189 17 8045
spec 21165 1 2108
imp 665 11050
spec 190 17 2108
spec 21600 1 21601
mp 136 21602 2108
subst 2288 208 5 13178 21603
mp 2620 2108 21604
intro 21605
mp 302 21599 21606
mp 294 21598 21607
subst 7333 208 5 13178 21608
mp 10093 2108 21609
intro 21610
gen 21611
mp 211 21496 21612
intro 21613
dne 21614
mp 21583 2108 21615
intro 21616
spec 112 6 2108
subst 20727 0 1 5388 21618
mp 21583 2108 21619
intro 21620
mp 207 21617 21621
intro 21622
dne 21623
intro 21624
gen 21625
intro 21626
gen 21627
mp 21587 21597 21628
mp 222 21578 21629
intro 21630
imp 21450 89
= 6 208
imp 21633 89
all 21634
imp 21635 89
imp 21632 21636
imp 213 21637
all 21638
imp 11334 89
= 0 208
imp 21641 89
all 21642
imp 21643 89
imp 21640 21644
ind 213
mp 11334 2108 10203
intro 21647
dne 21648
intro 21649
mp 21645 21646 21650
= 208 208
spec 21634 1 2108
refl 208
law 21654
mp 21652 21653 21655
intro 21656
intro 21657
intro 21658
gen 21659
mp 21639 21651 21660
mp 214 21631 21661
intro 21662
mp 201 21481 2108
spec 125 1 2108
spec 124 5 21665
subst 1054 5 1 2108 4139
mp 1565 21666 21667
mp 219 21664 21668
mp 13866 13867 21669
intro 21670
intro 21671
gen 21672
gen 21673
mp 205 21663 21674
intro 21675
nz 1
law 21677
= 21448 4741
+ 1 6
= 21680 13826
= 6 0
imp 21681 21682
+ 1 183
= 21684 13
= 183 5
imp 21685 21686
all 21687
spec 46 208 2108
spec 21688 0 21689
spec 21683 5 21690
= 21462 1
= 1 4234
refl 4741
law 21694
subst 21693 4741 5 4745 21695
subst 18936 5 4741 21696 2108
+ 17 4732
= 21698 1
+ 17 246
= 21700 18945
spec 16758 51 16759
spec 21701 1 21702
subst 21699 17912 18933 18943 21703
= 21462 25
subst 21705 208 246 18978 21467
subst 21692 17911 18933 21704 21706
subst 21692 18933 7 18955 21707
subst 21692 7 4741 21697 21708
mp 21679 21691 21709
mp 21450 21678 21710
mp 89 2108 21711
intro 21712
gen 21713
mp 194 2108 21714
intro 21715
dne 21716
intro 21717
gen 21718
mp 197 21676 21719
intro 21720
spec 11077 1 2108
= 3598 208
= 1 150
refl 25
law 21725
subst 21724 25 5 2108 21726
subst 1054 5 25 21727 4139
= 3598 1
+ 51 42
s 25
= 1 2895
= 2895 1
+ 42 51
+ 12214 51
= 21735 1
+ 1 4179
spec 17913 17 17915
+ 1 4226
+ 5 4231
= 21740 8
refl 21739
law 21742
subst 21741 4226 4179 4230 21743
+ 12214 1
= 21745 16756
spec 22 17 16480
spec 21746 51 21747
subst 21736 21739 21737 21744 21748
subst 21736 21737 21730 21738 21749
s 42
= 1 21735
+ 42 0
s 21753
+ 12214 0
s 21755
= 21756 208
add0 42
law 21758
refl 21754
law 21760
subst 21757 21753 42 21759 21761
addS 42 0
law 21763
subst 21736 21754 21751 21762 21764
refl 21734
law 21766
subst 21752 21734 21751 21765 21767
= 2895 208
refl 21731
law 21770
subst 21769 25 42 12245 21771
subst 21733 21751 21734 21768 21772
subst 21733 21734 21730 21750 21773
subst 21732 21731 21730 21774 21771
+ 4181 5
= 21776 1
+ 51 150
= 21778 246
refl 18945
law 21780
subst 21779 25 42 12245 21781
= 21530 6615
spec 18418 17 18419
spec 21783 1 21784
subst 21777 18945 21730 21782 21785
= 3598 13
refl 184
law 21788
subst 21787 183 4179 4250 21789
subst 21729 18944 21730 21786 21790
subst 21729 21730 21731 21775 21791
subst 21723 25 5 21728 21792
mp 185 21722 21793
intro 21794
mp 11079 2108 21795
intro 21796
gen 21797
mp 122 2108 21798
intro 21799
dne 21800
intro 21801
gen 21802
gen 21803
mp 191 21721 21804
intro 21805
spec 145 1 2108
+ 128 5
= 21808 18
= 6635 128
= 3621 127
imp 21810 21811
= 14188 8
= 3260 5
imp 21813 21814
all 21815
spec 40 128 2108
spec 21816 17 21817
spec 21812 5 21818
+ 3621 17
= 21820 1
+ 1 12214
+ 148 5
= 1 21823
= 21823 1
+ 6577 5
= 21826 1
+ 5 4227
spec 32 127 16774
+ 17 3621
= 21830 25
refl 16756
law 21832
subst 21831 128 4227 21348 21833
+ 6577 1
+ 17 143
= 21835 21836
spec 16438 127 16439
spec 21837 1 21838
subst 21827 16756 21828 21834 21839
subst 21827 21828 21822 21829 21840
= 21823 13
refl 174
law 21843
subst 21842 150 12214 12528 21844
subst 21825 21745 21822 21841 21845
subst 21824 174 21822 21846 21844
+ 4227 5
+ 21274 17
= 21849 1
+ 1 150
+ 5 148
= 21852 8
refl 21851
law 21854
subst 21853 150 12214 12528 21855
+ 21274 1
= 21857 6618
spec 22 127 16480
spec 21858 5 21859
subst 21850 21851 21822 21856 21860
= 21820 42
refl 21808
law 21863
subst 21862 128 4227 21348 21864
subst 21821 21848 21822 21861 21865
subst 21821 21822 174 21847 21866
subst 21821 174 18 2108 21867
mp 21809 21819 21868
mp 129 21807 21869
intro 21870
mp 147 2108 21871
intro 21872
gen 21873
mp 177 2108 21874
intro 21875
dne 21876
intro 21877
gen 21878
gen 21879
gen 21880
mp 182 21806 21881
intro 21882
= 5567 161
imp 21884 89
all 21885
imp 21886 89
= 5579 1693
imp 21888 89
all 21889
imp 21890 89
+ 5475 1160
+ 1693 21892
= 21893 161
spec 21889 21892 2108
+ 1395 64
+ 1839 21896
= 21897 993
= 1 16330
refl 505
law 21900
subst 21899 505 142 2108 21901
subst 7524 142 505 21902 11197
* 16330 5
+ 1395 21904
+ 1839 21905
* 16330 1
= 21906 21907
= 1 3621
refl 128
law 21910
subst 21909 128 17 2108 21911
subst 1035 17 128 21912 3077
= 21906 1
+ 5475 1530
+ 4037 21915
+ 64 21916
* 505 128
* 16330 3621
= 1 21919
= 21919 1
+ 5 394
* 21922 4227
+ 17 542
* 21924 21274
= 21925 1
+ 64 5475
+ 4037 1530
+ 21927 21928
+ 7898 1395
+ 809 8211
+ 21930 21931
= 21932 1
+ 5475 21928
+ 64 21934
+ 1395 21931
+ 7898 21936
= 21937 17149
+ 1395 16408
+ 809 5480
= 21939 21940
spec 19369 4037 19370
spec 21941 1530 21942
refl 21935
law 21944
subst 21938 21934 21916 21943 21945
+ 21930 1
= 21947 21369
spec 17259 5475 17260
spec 21948 21928 21949
subst 21933 21935 21917 21946 21950
* 5 4227
* 394 4227
+ 21952 21953
* 17 21274
* 542 21274
+ 21955 21956
= 21957 1
+ 21927 21953
+ 21930 21956
= 21960 21947
= 21956 1
+ 1127 1693
+ 4214 1839
= 21964 1
+ 4037 1693
+ 809 1839
= 21967 16408
spec 16983 127 16984
refl 21966
law 21970
subst 21968 1693 1530 21969 21971
+ 1 1839
= 21964 21973
refl 21963
law 21975
subst 21974 1127 4037 16985 21976
subst 21965 21966 21928 21972 21977
spec 12985 1 12986
spec 4217 127 21979
subst 21962 21963 21928 21978 21980
refl 21959
law 21982
subst 21961 21953 21928 21981 21983
+ 1 21956
= 21957 21985
= 21955 1
+ 59 5475
+ 69 1395
= 21989 5481
refl 21988
law 21991
subst 21990 59 64 18463 21992
spec 16545 1 16546
spec 72 127 21994
subst 21987 21988 21927 21993 21995
refl 21954
law 21997
subst 21986 21952 21927 21996 21998
subst 21958 21959 21929 21984 21999
* 21924 1
+ 70 4215
= 22001 22002
* 150 1
+ 268 59
= 22004 22005
all 22006
spec 80 5 2108
spec 22007 394 22008
spec 22003 4227 22009
subst 21926 21954 21929 22000 22010
subst 21926 21929 21917 21951 22011
* 21922 128
* 21924 3621
= 22014 22001
refl 22013
law 22016
subst 22015 128 4227 21348 22017
* 1 3621
= 21919 22019
spec 12312 5 12313
refl 21918
law 22022
subst 22020 505 21922 22021 22023
subst 21921 22013 21923 22018 22024
subst 21921 21923 21917 22012 22025
subst 21920 21918 21917 22026 22023
+ 4037 5475
+ 64 22028
+ 1530 22029
+ 809 1395
+ 7898 22031
+ 8211 22032
= 22033 1
+ 1530 22028
+ 64 22035
+ 8211 22031
+ 7898 22037
= 22038 17149
= 22037 1
+ 1530 5475
+ 4037 22041
+ 8211 1395
+ 809 22043
= 22044 16408
+ 8211 1
+ 1 8211
= 22046 22047
spec 15 1530 2108
spec 22048 5475 22049
refl 22042
law 22051
subst 22045 22041 21915 22050 22052
+ 8211 16408
+ 809 22046
= 22054 22055
+ 8238 8
+ 8238 1
+ 5 22058
= 22057 22059
all 22060
spec 34 1530 2108
spec 22061 4037 22062
spec 22056 5475 22063
subst 22040 22042 21916 22053 22064
refl 22036
law 22066
subst 22039 22035 21916 22065 22067
+ 8211 17149
+ 7898 22046
= 22069 22070
spec 22061 64 22062
spec 22071 22028 22072
subst 22034 22036 21917 22068 22073
* 505 1
+ 5475 22075
+ 1530 22076
+ 8211 21905
= 22078 22046
= 21905 1
+ 64 4037
+ 5475 22081
+ 7898 809
+ 1395 22083
= 22084 1
+ 5475 4037
+ 64 22086
+ 1395 809
+ 7898 22088
= 22089 17149
spec 5482 4037 5483
refl 22087
law 22092
subst 22090 22086 22028 22091 22093
spec 21370 4037 21371
subst 22085 22087 22029 22094 22095
= 21905 5480
= 21904 1
* 21922 1
* 21924 5
= 22100 1
+ 59 1127
+ 69 4214
= 22103 1
+ 64 1127
+ 7898 4214
= 22106 17149
refl 22105
law 22108
subst 22107 1127 4037 16985 22109
= 22103 12954
refl 22102
law 22112
subst 22111 59 64 18463 22113
subst 22104 22105 22081 22110 22114
spec 22003 1 22009
subst 22101 22102 22081 22115 22116
= 21904 64
refl 22075
law 22119
subst 22118 505 21922 22021 22120
subst 22098 22099 22081 22117 22121
refl 22076
law 22123
subst 22097 22075 22081 22122 22124
subst 22080 22082 22029 22096 22125
refl 22077
law 22127
subst 22079 22076 22029 22126 22128
+ 1 21905
= 21906 22130
+ 1693 22076
refl 22132
law 22133
subst 22131 1693 1530 21969 22134
subst 21914 22077 22030 22129 22135
subst 21914 22030 21917 22074 22136
subst 21914 21917 21918 22027 22137
subst 21908 128 17 21913 22138
subst 21898 505 142 21903 22139
mp 21894 21895 22140
intro 22141
mp 21891 2108 22142
intro 22143
gen 22144
mp 131 2108 22145
intro 22146
dne 22147
mp 21887 2108 22148
intro 22149
gen 22150
mp 146 2108 22151
intro 22152
dne 22153
intro 22154
intro 22155
gen 22156
gen 22157
gen 22158
gen 22159
mp 173 21883 22160
intro 22161
+ 3567 1
= 22163 148
imp 22164 89
all 22165
imp 22166 89
+ 1696 1
= 22168 3567
imp 22169 89
all 22170
imp 22171 89
+ 3567 8
= 22173 148
spec 22170 8 2108
+ 1696 18
= 22176 4227
+ 16330 1
= 22176 22178
= 22176 1
+ 5 6610
+ 1 22181
+ 505 128
+ 16330 3621
= 1 22184
= 22184 1
+ 21922 4227
+ 21924 21274
= 22188 1
+ 1 6610
+ 5 22190
spec 32 6610 16774
+ 394 4227
+ 5 22193
+ 542 21274
+ 17 22195
= 22196 25
= 22195 1
+ 1 3567
+ 5 1696
= 22200 8
spec 12312 127 12313
refl 22199
law 22203
subst 22201 3567 6610 22202 22204
+ 549 8
+ 5 3286
= 22206 22207
all 22208
spec 34 394 2108
spec 22209 1 22210
spec 6597 127 22211
subst 22198 22199 22190 22205 22212
refl 22194
law 22214
subst 22197 22193 22190 22213 22215
+ 21924 1
+ 17 2159
= 22217 22218
spec 16438 394 16439
spec 22219 4227 22220
subst 22189 22194 22191 22216 22221
subst 22189 22191 22182 22192 22222
+ 21922 128
+ 21924 3621
= 22225 22217
refl 22224
law 22227
subst 22226 128 4227 21348 22228
+ 1 3621
= 22184 22230
refl 22183
law 22232
subst 22231 505 21922 22021 22233
subst 22186 22224 22187 22229 22234
subst 22186 22187 22182 22223 22235
subst 22185 22183 22182 22236 22233
+ 6610 13
+ 142 542
+ 22239 12654
= 22240 1
+ 1 21922
+ 127 22242
+ 5 21924
+ 142 22244
= 22245 1
+ 127 21922
+ 1 22247
+ 142 21924
+ 5 22249
= 22250 8
+ 142 25
= 22252 21836
spec 16914 5 16915
spec 22253 394 22254
refl 22248
law 22256
subst 22251 22247 22181 22255 22257
spec 6619 21922 16922
subst 22246 22248 22182 22258 22259
+ 394 13
+ 127 22261
+ 542 12654
+ 142 22263
= 22264 143
= 22263 1
+ 1 505
+ 5 16330
= 22268 8
refl 22267
law 22270
subst 22269 505 21922 22021 22271
spec 6597 5 22211
subst 22266 22267 22242 22272 22273
refl 22262
law 22275
subst 22265 22261 22242 22274 22276
+ 22239 1
+ 142 2159
= 22278 22279
= 12719 16911
all 22281
spec 23 127 2108
spec 22282 394 22283
spec 22280 13 22284
subst 22241 22262 22243 22277 22285
subst 22241 22243 22182 22260 22286
+ 6610 8
+ 22239 18
= 22289 22278
refl 22288
law 22291
subst 22290 8 13 12676 22292
+ 1 18
= 22176 22294
refl 22173
law 22296
subst 22295 3567 6610 22202 22297
subst 22180 22288 22238 22293 22298
subst 22180 22238 22182 22287 22299
subst 22180 22182 22183 22237 22300
subst 22179 128 17 21913 22301
subst 22177 505 142 21903 22302
mp 22174 22175 22303
intro 22304
mp 22172 2108 22305
intro 22306
gen 22307
mp 131 2108 22308
intro 22309
dne 22310
mp 22167 2108 22311
intro 22312
gen 22313
mp 146 2108 22314
intro 22315
dne 22316
intro 22317
intro 22318
gen 22319
gen 22320
gen 22321
gen 22322
mp 160 22162 22323
intro 22324
= 6617 17
spec 11068 8 2108
+ 394 18
= 22328 1
= 22328 13
= 1 3260
subst 22331 3621 127 2108 14301
subst 3084 127 3621 22332 3201
+ 1 21274
+ 3260 5
= 1 22335
= 22335 1
+ 14476 5
= 22338 1
+ 5 5658
spec 32 142 16774
+ 17 505
= 22342 25
spec 4186 1 4187
refl 6618
law 22345
subst 22343 143 5658 22344 22346
+ 14476 1
+ 17 2117
= 22348 22349
spec 16438 142 16439
spec 22350 1 22351
subst 22339 6618 22340 22347 22352
subst 22339 22340 22334 22341 22353
= 22335 13
spec 4186 5 4187
refl 6635
law 22357
subst 22355 3621 21274 22356 22358
subst 22337 21857 22334 22354 22359
subst 22336 6635 22334 22360 22358
+ 142 13
+ 394 12654
= 22363 1
+ 5 3260
= 22365 8
refl 22230
law 22367
subst 22366 3621 21274 22356 22368
spec 6598 1 6599
spec 16913 5 22370
subst 22364 22230 22334 22369 22371
= 22328 2117
refl 6617
law 22374
subst 22373 8 13 12676 22375
subst 22329 22362 22334 22372 22376
subst 22329 22334 6635 22361 22377
subst 22330 3621 127 22333 22378
subst 22329 128 17 21913 22379
mp 22326 22327 22380
intro 22381
mp 11070 2108 22382
intro 22383
gen 22384
mp 131 2108 22385
intro 22386
dne 22387
mp 16019 2108 22388
intro 22389
gen 22390
mp 131 2108 22391
intro 22392
dne 22393
intro 22394
intro 22395
gen 22396
gen 22397
gen 22398
mp 141 22325 22399
intro 22400
= 4741 1
spec 121 0 2108
= 4234 1
subst 22404 5 1 2108 4745
mp 22402 22403 22405
intro 22406
intro 22407
gen 22408
gen 22409
mp 126 22401 22410
intro 22411
= 5485 208
spec 115 51 2108
= 1 6
subst 22415 208 246 18978 21655
subst 18964 246 208 22416 18962
mp 22413 22414 22417
intro 22418
gen 22419
mp 118 22412 22420
intro 22421
spec 110 1 2108
mp 3 22423 10763
intro 22424
gen 22425
mp 113 22422 22426
intro 22427
= 13826 1
spec 105 0 2108
mp 22429 22430 18968
intro 22431
gen 22432
mp 108 22428 22433
intro 22434
* 1 0
= 22436 0
spec 100 0 2108
mul0 1
law 22439
mp 22437 22438 22440
intro 22441
gen 22442
mp 103 22435 22443
intro 22444
spec 95 1 2108
mp 56 22446 3716
intro 22447
gen 22448
mp 98 22445 22449
intro 22450
spec 90 51 2108
mp 53 22452 3396
intro 22453
gen 22454
mp 93 22451 22455
intro 22456
* 17 236
= 7851 22458
imp 84 22459
all 22460
* 59 0
* 5 22436
= 22462 22463
ind 84
* 69 0
= 22466 1
= 3915 70
= 1 11336
refl 22436
law 22470
subst 22469 22436 0 22440 22471
refl 11336
law 22473
subst 22468 0 22436 22472 22474
= 1 3915
mul0 5
law 22477
subst 22476 11336 0 22478 22474
subst 5377 11336 22463 22475 22479
mul0 59
law 22481
subst 22467 0 22463 22480 22482
mp 22464 22465 22483
* 378 6
= 22485 1
+ 82 69
* 378 5
+ 22488 378
= 22489 1
+ 83 69
+ 19584 378
= 22492 1
+ 59 5
* 17 22494
+ 69 17
* 127 22496
= 22497 268
= 1 21248
mulS 5 1
law 22500
refl 236
law 22502
subst 22499 236 22494 22501 22503
refl 22495
law 22505
subst 22498 22494 236 22504 22506
= 1 22497
* 127 1020
+ 19584 268
= 22509 22510
spec 17324 59 17325
spec 22511 5 22512
subst 22508 22495 22491 22513 22506
subst 22493 22495 22458 22507 22514
= 22489 18745
refl 22487
law 22517
subst 22516 82 83 2108 22518
subst 22490 22491 22458 22515 22519
mulS 69 1
law 22521
subst 22486 22487 22458 22520 22522
intro 22523
gen 22524
mp 22461 22484 22525
gen 22526
gen 22527
mp 87 22457 22528
intro 22529
* 3213 5
= 22531 1
* 1 18
* 5 3213
= 22534 1
+ 5655 64
+ 5475 7898
= 22537 1
+ 70 64
+ 163 7898
= 22540 10518
spec 66 1 2108
spec 65 5 22542
refl 22539
law 22544
subst 22541 64 59 22543 22545
= 22537 21324
spec 65 17 22542
refl 22536
law 22549
subst 22547 5655 70 22548 22550
subst 22538 22539 77 22546 22551
* 5 128
+ 5475 59
= 22553 22554
spec 73 17 3409
spec 22555 5 22556
subst 22535 22536 77 22552 22557
* 3213 1
* 1 3213
= 22559 22560
spec 66 18 2108
spec 22561 1 22562
subst 22532 22533 77 22558 22563
gen 22564
gen 22565
gen 22566
mp 81 22530 22567
intro 22568
* 17 21448
+ 69 235
= 22570 22571
imp 72 22572
all 22573
* 5 13826
+ 59 11336
= 22575 22576
ind 72
* 17 4741
= 22579 1
= 69 1
+ 59 0
+ 69 0
= 22583 1020
refl 22582
law 22585
subst 22584 0 11336 22479 22586
= 1 22583
add0 59
law 22589
subst 22588 22582 59 22590 22586
subst 22581 22582 22576 22587 22591
= 22579 70
refl 22575
law 22594
subst 22593 13826 1 18968 22595
subst 22580 59 22576 22592 22596
mp 22577 22578 22597
* 127 21462
= 22599 1
* 17 9
* 127 2052
= 22602 1
+ 68 17
* 127 18
+ 22605 127
= 22606 1
+ 71 17
+ 378 163
+ 22609 127
= 22610 1
+ 70 17
+ 69 22612
+ 163 127
+ 378 22614
= 22615 1223
mulS 17 1
law 22617
subst 21171 235 22612 22618 21173
refl 22613
law 22620
subst 22616 22612 235 22619 22621
+ 22609 1
+ 378 10518
= 22623 22624
+ 10818 1
+ 1254 8
= 22626 22627
all 22628
spec 23 69 2108
spec 22629 70 22630
spec 22625 17 22631
subst 22611 22613 22571 22622 22632
= 22606 4227
refl 22604
law 22635
subst 22634 68 71 2108 22636
subst 22607 22608 22571 22633 22637
mulS 17 8
law 22639
subst 22603 22604 22571 22638 22640
= 22599 268
refl 22570
law 22643
subst 22642 21448 9 21465 22644
subst 22600 22601 22571 22641 22645
intro 22646
gen 22647
mp 22574 22598 22648
gen 22649
gen 22650
mp 75 22569 22651
intro 22652
= 236 20437
imp 65 22654
all 22655
= 22436 48
ind 65
= 11336 1
subst 14170 48 0 14169 14172
subst 22659 0 48 22660 22440
mp 22657 22658 22661
= 21248 1
= 22496 1
+ 64 5
* 6 17
= 1 22666
spec 62 1 2108
spec 61 5 22668
refl 20437
law 22670
subst 22667 20437 22665 22669 22671
= 22496 42
refl 22494
law 22674
subst 22673 59 64 2108 22675
subst 22664 22665 20437 22672 22676
subst 22663 22494 20437 22677 22501
intro 22678
gen 22679
mp 22656 22662 22680
gen 22681
mp 67 22653 22682
intro 22683
* 6 208
+ 236 208
= 22685 22686
imp 61 22687
all 22688
+ 22436 0
= 20555 22690
ind 61
= 20559 1
+ 11336 0
= 1 22694
add0 22436
law 22696
refl 22690
law 22698
subst 22695 22690 22436 22697 22699
subst 5377 22436 22690 22700 22472
subst 22693 0 22690 22701 20563
mp 22691 22692 22702
* 183 6
= 22704 1
+ 11092 183
= 22706 1
+ 60 6
+ 69 5
+ 22709 183
= 22710 1
+ 60 5
s 22712
+ 22709 17
s 22714
= 22715 1
+ 22494 1
s 22717
+ 22496 5
s 22719
= 22720 1
+ 22494 208
+ 22496 6
= 22723 21680
refl 22722
law 22725
subst 22724 22494 236 22504 22726
= 1 22723
addS 22494 1
law 22729
subst 22728 22722 22718 22730 22726
subst 22721 22722 22686 22727 22731
= 22715 208
+ 22709 1
+ 1020 5
= 22734 22735
+ 475 1
+ 1223 5
= 22737 22738
all 22739
spec 29 59 2108
spec 22740 1 22741
spec 22736 5 22742
refl 22713
law 22744
subst 22733 22712 22717 22743 22745
subst 22716 22718 22686 22732 22746
addS 60 5
law 22748
subst 22711 22713 22686 22747 22749
= 22706 21684
subst 22751 58 60 2108 20681
subst 22707 22708 22686 22750 22752
mulS 6 1
law 22754
subst 22705 20679 22686 22753 22755
intro 22756
gen 22757
mp 22689 22703 22758
gen 22759
mp 63 22684 22760
intro 22761
* 51 208
= 22763 208
imp 56 22764
all 22765
* 51 0
= 22767 0
ind 56
mul0 51
law 22770
mp 22768 22769 22771
* 51 6
= 22773 1
+ 55 51
+ 790 51
= 22776 1
+ 55 0
s 22778
+ 790 0
s 22780
= 22781 1
s 55
= 791 208
refl 22783
law 22785
subst 22784 55 1 2108 22786
= 22781 208
add0 55
law 22789
refl 22779
law 22791
subst 22788 22778 55 22790 22792
subst 22782 22783 208 22787 22793
addS 55 0
law 22795
subst 22777 22779 208 22794 22796
mulS 51 1
law 22798
subst 22774 22775 208 22797 22799
intro 22800
gen 22801
mp 22766 22772 22802
mp 57 22762 22803
intro 22804
= 3390 1
+ 22436 1
+ 11336 5
= 22808 1
= 22808 13
refl 22807
law 22811
subst 22810 22436 0 22440 22812
subst 22809 2 1 10763 22813
mulS 1 0
law 22815
subst 22806 22807 1 22814 22816
gen 22817
mp 54 22805 22818
intro 22819
* 0 208
= 22821 0
imp 49 22822
all 22823
* 0 0
= 22825 0
ind 49
mul0 0
law 22828
mp 22826 22827 22829
* 0 6
= 22831 1
+ 48 0
+ 10766 0
= 22834 1
add0 48
law 22836
subst 22835 48 0 2108 22837
mulS 0 1
law 22839
subst 22832 22833 0 22838 22840
intro 22841
gen 22842
mp 22824 22830 22843
mp 50 22820 22844
intro 22845
= 128 25
imp 22847 7088
= 143 8
imp 22849 10837
all 22850
spec 40 17 2108
spec 22851 5 22852
spec 22848 1 22853
= 150 1
= 12214 1
spec 14 5 18961
subst 22856 13 8 22857 2108
subst 22855 42 8 22858 12245
mp 36 22854 22859
intro 22860
gen 22861
gen 22862
gen 22863
mp 47 22846 22864
intro 22865
+ 17 208
= 22867 21448
imp 22868 37
imp 38 22869
all 22870
= 4741 13826
imp 22872 119
ind 38
subst 22404 13826 1 18968 2108
subst 1270 4741 1 22875 21696
intro 22876
mp 22873 22874 22877
= 21731 9
inj 25 8
law 22880
+ 127 6
= 22882 1
subst 22883 21448 9 21465 2108
= 1 22882
addS 17 1
law 22886
refl 22867
law 22888
subst 22885 22867 21731 22887 22889
subst 21733 22867 9 22884 22890
mp 22879 22881 22891
mp 36 2108 22892
intro 22893
intro 22894
gen 22895
mp 22871 22878 22896
gen 22897
gen 22898
mp 41 22866 22899
intro 22900
+ 127 18
= 22902 1
+ 3213 5
= 22904 1
+ 12654 1
+ 12773 1
= 22907 17176
spec 16438 17 16439
spec 22908 1 22909
= 22904 13
spec 4228 5 4229
refl 19
law 22913
subst 22911 18 12654 22912 22914
subst 22905 22906 31 22910 22915
= 1 22904
+ 3213 1
= 22918 17175
spec 6637 5 6638
spec 22919 1 22920
subst 22917 19 20 22921 22914
subst 22903 19 31 22916 22922
gen 22923
gen 22924
gen 22925
mp 35 22901 22926
intro 22927
+ 17 13
+ 150 17
= 1 22930
spec 6637 1 6638
spec 16437 5 22932
refl 26
law 22934
subst 22931 26 22929 22933 22935
= 22902 128
refl 20
law 22938
subst 22937 8 13 12676 22939
subst 22903 22929 26 22936 22940
subst 22905 20 26 22941 22921
gen 22942
gen 22943
gen 22944
mp 30 22928 22945
intro 22946
+ 18 208
+ 17 21448
= 22948 22949
imp 21 22950
all 22951
+ 8 0
+ 5 13826
= 22953 22954
ind 21
+ 18 0
= 22957 1
= 18 25
= 1 4741
refl 13826
law 22961
subst 22960 13826 1 18968 22962
refl 8
law 22964
subst 22959 1 13826 22963 22965
add0 8
law 22967
subst 22958 8 22954 22966 22968
mp 22955 22956 22969
+ 3213 6
= 22971 1
s 19
s 22904
= 22974 1
s 20
s 22902
= 22977 1
+ 17 9
+ 127 2052
= 22980 128
refl 22979
law 22982
subst 22981 9 21448 21468 22983
= 1 22980
addS 17 8
law 22986
subst 22985 22979 22976 22987 22983
subst 22978 22979 22949 22984 22988
= 22974 208
refl 22973
law 22991
subst 22990 19 20 2108 22992
subst 22975 22976 22949 22989 22993
addS 18 1
law 22995
subst 22972 22973 22949 22994 22996
intro 22997
gen 22998
mp 22952 22970 22999
gen 23000
gen 23001
mp 24 22947 23002
intro 23003
= 21448 18928
imp 14 23005
all 23006
= 13826 2
ind 14
= 1 12709
refl 2
law 23011
subst 23010 2 1 10763 23012
subst 22402 1 2 23013 18968
mp 23008 23009 23014
s 13
= 1 18931
spec 11 1 2108
spec 10 5 23018
subst 23017 18928 23016 23019 18980
= 2052 208
refl 9
law 23022
subst 23021 8 13 2108 23023
subst 21461 23016 18928 23020 23024
subst 21692 9 18928 23025 21465
intro 23026
gen 23027
mp 23007 23015 23028
gen 23029
mp 16 23004 23030
intro 23031
+ 6 208
s 21448
= 23033 23034
imp 10 23035
all 23036
+ 208 0
= 23038 18965
ind 10
+ 6 0
= 23041 1
subst 21633 1 13826 22963 21655
add0 208
law 23044
subst 23042 208 18965 23043 23045
mp 23039 23040 23046
+ 183 6
= 23048 1
s 7
s 18934
= 23051 1
s 9
s 2052
= 23054 208
refl 23053
law 23056
subst 23055 9 21448 21468 23057
= 23051 208
refl 23050
law 23060
subst 23059 7 9 2108 23061
subst 23052 23053 23034 23058 23062
addS 6 1
law 23064
subst 23049 23050 23034 23063 23065
intro 23066
gen 23067
mp 23037 23047 23068
gen 23069
mp 12 23032 23070
intro 23071
+ 0 208
= 23073 208
imp 3 23074
all 23075
+ 0 0
= 23077 0
ind 3
add0 0
law 23080
mp 23078 23079 23081
+ 0 6
= 23083 1
s 2
s 12709
= 23086 208
refl 23085
law 23088
subst 23087 2 1 2108 23089
addS 0 1
law 23091
subst 23084 23085 208 23090 23092
intro 23093
gen 23094
mp 23076 23082 23095
mp 4 23072 23096"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → ((n0 = 0) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n4) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (n1 * n3)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (n1 * n3)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n1 * n3)) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = 0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))))) → ((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ 0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (n4 * n0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (n4 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n5) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n9 + n10))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n10 * n5)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 * n5))) → False)) → False) → False)) → False) → False)) → False))))))) → ((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n7) → False)) → False))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ (∃ n2 : Nat, ((n1 + n2) = n0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → ((∃ n2 : Nat, ((n1 + n2) = n0)) → ((n0 = 0) → False))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n4) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + n3))))))))))))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((n1 + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n3 * n5) = n4)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n4))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (n1 * n3))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (n1 * n3)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n1 * n3)) * n6))) + n4))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = 0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)))))))) → (n1 = (Nat.succ 0))))) ∧ (∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ 0))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → ((∃ n5 : Nat, (((Nat.succ (n4 * n0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (n4 * n0))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + n0))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n5)) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n9 + n10))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n10 * n5)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 * n5)))))))))))) → (∃ n8 : Nat, (((Nat.succ n6) + n8) = n7))))))))))))))))) :=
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
