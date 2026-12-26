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
* 83 26
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 33 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
* 83 4
s 101
= 85 102
imp 103 10
all 104
imp 105 10
v n5
* 2 102
+ 108 83
= 107 109
imp 110 10
all 111
imp 112 10
imp 113 10
imp 106 114
imp 115 10
* 1 26
s 117
= 25 118
imp 119 10
all 120
imp 121 10
* 2 118
+ 123 14
= 33 124
imp 125 10
all 126
imp 127 10
imp 128 10
imp 122 129
imp 130 10
* 1 4
s 132
= 32 133
imp 134 10
all 135
imp 136 10
* 2 133
+ 138 6
= 107 139
imp 140 10
all 141
imp 142 10
imp 143 10
imp 137 144
imp 145 10
= 3 26
imp 147 10
all 148
imp 149 10
v n9
* 1 151
s 152
= 25 153
imp 154 10
all 155
imp 156 10
v n10
* 2 153
+ 159 14
= 158 160
imp 161 10
all 162
imp 163 10
imp 164 10
imp 157 165
imp 166 10
* 1 33
s 168
= 32 169
imp 170 10
all 171
imp 172 10
* 2 169
+ 174 6
= 40 175
imp 176 10
all 177
imp 178 10
imp 179 10
imp 173 180
imp 181 10
= 6 82
= 14 82
imp 183 184
+ 83 2
= 186 14
imp 187 10
all 188
imp 189 10
= 32 0
imp 191 10
all 192
imp 193 10
* 14 0
+ 195 2
= 196 6
imp 197 10
imp 194 198
imp 199 10
imp 200 10
all 201
imp 202 10
imp 190 203
imp 204 10
imp 185 205
imp 206 10
* 14 2
= 208 6
imp 209 10
all 210
imp 211 10
* 14 4
s 213
+ 214 2
s 107
s 216
v n11
* 217 218
s 219
= 215 220
imp 221 10
all 222
imp 223 10
v n12
* 2 220
+ 226 213
= 225 227
imp 228 10
all 229
imp 230 10
imp 231 10
imp 224 232
imp 233 10
* 217 151
s 235
= 32 236
imp 237 10
all 238
imp 239 10
* 2 236
+ 241 6
= 158 242
imp 243 10
all 244
imp 245 10
imp 246 10
imp 240 247
imp 248 10
imp 249 10
imp 234 250
imp 251 10
imp 252 10
imp 212 253
imp 254 10
imp 255 10
imp 207 256
imp 257 10
imp 258 10
all 259
imp 260 10
imp 261 10
all 262
imp 263 10
imp 182 264
imp 167 265
imp 150 266
all 267
all 268
all 269
= 6 2
imp 270 271
imp 146 272
imp 131 273
imp 116 274
imp 100 275
all 276
all 277
all 278
all 279
all 280
all 281
all 282
* 83 107
s 284
= 85 285
imp 286 10
all 287
imp 288 10
* 2 285
+ 290 83
= 26 291
imp 292 10
all 293
imp 294 10
imp 295 10
imp 289 296
imp 297 10
* 24 107
s 299
= 32 300
imp 301 10
all 302
imp 303 10
* 2 300
+ 305 6
= 26 306
imp 307 10
all 308
imp 309 10
imp 310 10
imp 304 311
imp 312 10
= 3 107
imp 314 10
all 315
imp 316 10
* 1 40
s 318
= 25 319
imp 320 10
all 321
imp 322 10
* 2 319
+ 324 14
= 151 325
imp 326 10
all 327
imp 328 10
imp 329 10
imp 323 330
imp 331 10
= 32 118
imp 333 10
all 334
imp 335 10
+ 123 6
= 33 337
imp 338 10
all 339
imp 340 10
imp 341 10
imp 336 342
imp 343 10
* 6 14
s 345
+ 346 2
s 1
* 348 40
s 349
= 347 350
imp 351 10
all 352
imp 353 10
* 2 350
+ 355 345
= 151 356
imp 357 10
all 358
imp 359 10
imp 360 10
imp 354 361
imp 362 10
imp 344 363
imp 332 364
imp 317 365
all 366
all 367
all 368
= 25 4
imp 370 10
all 371
imp 372 10
* 6 2
= 374 0
imp 375 10
all 376
imp 377 10
imp 313 378
imp 373 379
all 380
all 381
imp 369 382
imp 313 383
imp 298 384
all 385
all 386
all 387
all 388
all 389
all 390
* 84 2
= 392 6
imp 393 10
all 394
imp 395 10
imp 396 10
= 85 6
imp 398 10
all 399
imp 400 10
s 84
= 32 402
imp 403 10
all 404
imp 405 10
= 374 14
imp 407 10
all 408
imp 409 10
imp 410 10
imp 406 411
imp 401 412
all 413
imp 397 414
all 415
= 85 84
imp 417 10
all 418
imp 419 10
= 32 84
imp 421 10
all 422
imp 423 10
imp 424 411
imp 401 425
all 426
imp 427 10
imp 396 428
imp 429 10
imp 430 10
imp 420 431
imp 432 10
imp 396 433
all 434
* 84 14
+ 436 83
= 32 437
imp 438 10
all 439
imp 440 10
imp 378 10
imp 441 442
imp 401 443
all 444
* 84 6
+ 446 83
* 447 2
= 448 14
imp 449 10
all 450
imp 451 10
imp 452 10
= 392 14
imp 454 10
all 455
imp 456 10
imp 457 10
s 437
s 459
= 32 460
imp 461 10
all 462
imp 463 10
imp 464 442
imp 401 465
all 466
imp 458 467
imp 453 468
imp 445 469
all 470
all 471
= 85 14
imp 473 10
all 474
imp 475 10
* 6 6
= 25 477
imp 478 10
all 479
imp 480 10
= 32 14
imp 482 10
all 483
imp 484 10
imp 485 442
imp 401 486
all 487
= 208 14
imp 489 10
all 490
imp 491 10
imp 194 442
imp 401 493
all 494
imp 495 10
imp 492 496
imp 497 10
imp 498 10
imp 476 499
imp 500 10
imp 488 501
imp 481 502
imp 401 503
imp 476 504
all 505
all 506
imp 488 10
imp 410 508
imp 509 10
imp 510 10
imp 401 511
imp 512 10
= 2 83
imp 514 10
= 2 6
imp 515 516
imp 410 517
all 518
imp 519 10
imp 401 520
imp 521 10
imp 513 522
all 523
all 524
= 2 14
imp 515 526
imp 378 527
all 528
imp 529 10
imp 476 530
imp 531 10
* 348 151
s 533
= 347 534
imp 535 10
all 536
imp 537 10
* 2 534
+ 539 345
= 158 540
imp 541 10
all 542
imp 543 10
imp 544 10
imp 538 545
imp 546 10
imp 182 547
imp 167 548
imp 150 549
all 550
all 551
all 552
= 25 107
imp 554 10
all 555
imp 556 10
* 24 26
s 558
= 32 559
imp 560 10
all 561
imp 562 10
* 2 559
+ 564 6
= 33 565
imp 566 10
all 567
imp 568 10
imp 569 10
imp 563 570
imp 571 10
imp 572 522
imp 557 573
all 574
all 575
= 32 4
imp 577 10
all 578
imp 579 10
* 31 107
s 581
= 3 582
imp 583 10
all 584
imp 585 10
* 2 582
+ 587 0
= 26 588
imp 589 10
all 590
imp 591 10
imp 592 10
imp 586 593
imp 594 10
imp 595 10
imp 580 596
imp 597 10
imp 598 10
all 599
imp 600 10
imp 576 601
imp 553 602
imp 212 603
imp 344 604
imp 100 605
imp 532 606
all 607
all 608
all 609
all 610
all 611
all 612
all 613
= 186 0
imp 615 10
all 616
imp 617 10
* 14 6
= 619 208
imp 620 271
imp 618 621
all 622
all 623
all 624
= 85 82
imp 626 10
all 627
imp 628 10
imp 629 10
= 85 83
imp 631 10
all 632
imp 633 10
imp 634 10
= 85 0
imp 636 10
all 637
imp 638 10
= 2 82
imp 183 640
+ 619 2
= 642 0
imp 643 10
imp 194 644
imp 645 10
imp 646 10
all 647
imp 648 10
imp 190 649
imp 650 10
imp 641 651
imp 652 10
imp 653 194
imp 476 654
imp 639 655
all 656
all 657
all 658
= 2 2
all 660
imp 661 10
imp 659 662
imp 663 10
imp 664 10
imp 635 665
imp 666 10
imp 667 10
imp 630 668
imp 669 10
imp 670 10
imp 625 671
imp 672 10
imp 673 10
imp 614 674
imp 675 10
imp 676 10
imp 525 677
imp 678 10
imp 679 10
imp 507 680
imp 681 10
imp 682 10
imp 472 683
imp 684 10
imp 685 10
imp 435 686
imp 687 10
imp 688 10
imp 416 689
imp 690 10
imp 691 10
imp 391 692
imp 693 10
imp 694 10
imp 283 695
imp 696 10
imp 697 10
imp 81 698
imp 699 10
= 0 82
imp 701 10
= 14 6
+ 14 2
= 704 6
imp 705 10
all 706
imp 707 10
+ 0 2
= 709 6
imp 710 10
all 711
imp 712 10
imp 713 10
imp 702 714
imp 715 10
imp 708 716
imp 703 717
imp 702 718
all 719
all 720
all 721
all 722
imp 723 10
imp 700 724
imp 725 10"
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
= 695 394
imp 747 89
all 748
imp 749 89
* 142 127
+ 751 17
= 752 394
imp 753 89
imp 750 754
imp 755 89
= 7 394
imp 757 89
all 758
imp 759 89
* 142 5
+ 761 1
= 762 394
imp 763 89
imp 760 764
imp 765 89
= 127 5
= 17 1
imp 768 89
imp 767 769
imp 770 89
imp 766 771
imp 756 772
all 773
all 774
all 775
all 776
all 777
all 778
= 17 0
= 5 0
imp 780 781
= 7 142
imp 783 89
all 784
imp 785 89
+ 378 1
= 787 142
imp 788 89
imp 786 789
imp 790 89
imp 791 89
all 792
imp 793 89
imp 523 794
imp 795 89
imp 782 796
imp 797 89
imp 780 206
+ 163 1
= 800 142
imp 801 89
imp 786 802
imp 803 89
imp 804 89
all 805
imp 806 89
imp 523 807
imp 808 89
imp 799 809
imp 810 89
imp 811 119
imp 798 812
all 813
all 814
all 815
all 816
+ 69 1
= 818 127
imp 819 89
imp 453 820
imp 821 89
imp 822 798
all 823
all 824
all 825
all 826
= 800 17
imp 828 89
imp 786 829
imp 830 89
imp 831 89
all 832
imp 833 89
imp 523 834
imp 835 89
imp 799 836
imp 837 89
= 70 5
imp 838 839
imp 272 840
all 841
all 842
all 843
s 51
+ 845 1
* 51 542
s 847
= 846 848
imp 849 89
all 850
imp 851 89
* 1 848
+ 853 51
= 549 854
imp 855 89
all 856
imp 857 89
imp 858 89
imp 852 859
imp 860 89
* 51 142
s 862
= 846 863
imp 864 89
all 865
imp 866 89
* 1 863
+ 868 51
= 394 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 867 874
imp 875 89
* 313 542
s 877
= 184 878
imp 879 89
all 880
imp 881 89
* 1 878
+ 883 17
= 549 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 882 889
imp 890 89
= 695 542
imp 892 89
all 893
imp 894 89
v n9
* 313 896
s 897
= 184 898
imp 899 89
all 900
imp 901 89
v n10
* 1 898
+ 904 17
= 903 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 902 910
imp 911 89
* 313 549
s 913
= 7 914
imp 915 89
all 916
imp 917 89
* 1 914
+ 919 5
= 720 920
imp 921 89
all 922
imp 923 89
imp 924 89
imp 918 925
imp 926 89
imp 781 780
* 17 127
+ 929 1
= 930 5
imp 931 89
imp 453 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 255 937
imp 938 89
imp 928 939
imp 940 89
imp 839 89
all 942
imp 943 89
* 17 142
s 945
+ 946 1
s 593
v n11
* 948 949
s 950
= 947 951
imp 952 89
all 953
imp 954 89
v n12
* 1 951
+ 957 945
= 956 958
imp 959 89
all 960
imp 961 89
imp 962 89
imp 955 963
imp 964 89
* 948 896
s 966
= 7 967
imp 968 89
all 969
imp 970 89
* 1 967
+ 972 5
= 903 973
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
imp 944 984
imp 985 89
imp 986 89
imp 941 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 927 995
imp 912 996
imp 895 997
all 998
all 999
all 1000
imp 1001 119
imp 654 1002
imp 891 1003
imp 876 1004
imp 861 1005
all 1006
all 1007
all 1008
all 1009
all 1010
all 1011
all 1012
* 51 394
s 1014
= 846 1015
imp 1016 89
all 1017
imp 1018 89
* 1 1015
+ 1020 51
= 542 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
imp 1019 1026
imp 1027 89
= 7 411
imp 1029 89
all 1030
imp 1031 89
* 1 411
+ 1033 5
= 542 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1032 1039
imp 1040 89
* 313 720
s 1042
= 184 1043
imp 1044 89
all 1045
imp 1046 89
* 1 1043
+ 1048 17
= 896 1049
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
imp 1047 1054
imp 1055 89
= 7 878
imp 1057 89
all 1058
imp 1059 89
+ 883 5
= 549 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1060 1066
imp 1067 89
* 5 17
s 1069
+ 1070 1
s 313
* 1072 720
s 1073
= 1071 1074
imp 1075 89
all 1076
imp 1077 89
* 1 1074
+ 1079 1069
= 896 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1078 1085
imp 1086 89
imp 1068 1087
imp 1056 1088
imp 750 1089
all 1090
all 1091
all 1092
= 184 142
imp 1094 89
all 1095
imp 1096 89
imp 1041 446
imp 1097 1098
all 1099
all 1100
imp 1093 1101
imp 1041 1102
imp 1028 1103
all 1104
all 1105
all 1106
all 1107
all 1108
all 1109
* 845 1
= 1111 5
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
= 846 5
imp 1117 89
all 1118
imp 1119 89
s 845
= 7 1121
imp 1122 89
all 1123
imp 1124 89
imp 298 89
imp 1125 1126
imp 1120 1127
all 1128
imp 1116 1129
all 1130
= 846 845
imp 1132 89
all 1133
imp 1134 89
= 7 845
imp 1136 89
all 1137
imp 1138 89
imp 1139 1126
imp 1120 1140
all 1141
imp 1142 89
imp 1115 1143
imp 1144 89
imp 1145 89
imp 1135 1146
imp 1147 89
imp 1115 1148
all 1149
= 268 5
imp 1151 89
all 1152
imp 1153 89
imp 944 1154
imp 272 1155
all 1156
all 1157
all 1158
imp 201 89
imp 1160 219
all 1161
all 1162
* 845 17
+ 1164 51
= 7 1165
imp 1166 89
all 1167
imp 1168 89
imp 446 89
imp 1169 1170
imp 1120 1171
all 1172
* 845 5
+ 1174 51
* 1175 1
= 1176 17
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
= 1111 17
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
s 1165
s 1187
= 7 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 1170
imp 1120 1193
all 1194
imp 1186 1195
imp 1181 1196
imp 1173 1197
all 1198
all 1199
= 5 51
imp 1201 89
= 1 51
imp 1203 89
= 1 5
imp 1204 1205
imp 298 1206
all 1207
imp 1208 89
imp 1120 1209
imp 1210 89
imp 1211 89
imp 202 1212
imp 1202 1213
imp 944 1214
all 1215
all 1216
= 846 17
imp 1218 89
all 1219
imp 1220 89
imp 201 1212
imp 1221 1222
imp 944 1223
all 1224
all 1225
* 0 0
+ 1227 1
= 1228 0
imp 1229 89
all 1230
imp 1231 89
* 51 51
= 246 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
imp 1232 1238
imp 1239 89
s 369
+ 1241 1
* 6 6
= 1242 1243
imp 1244 89
all 1245
imp 1246 89
all 1247
+ 369 1
= 1249 369
imp 1250 89
all 1251
imp 1252 89
imp 1247 89
imp 1253 1254
imp 1255 89
all 1256
= 1249 17
imp 1258 89
all 1259
imp 1260 89
= 184 1243
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1261 1266
imp 1267 89
= 1249 313
imp 1269 89
all 1270
imp 1271 89
+ 1072 1
= 1273 1243
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1272 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1268 1283
all 1284
all 1285
imp 1268 89
all 1287
imp 1288 89
all 1289
= 592 127
imp 1291 89
all 1292
imp 1293 89
s 161
+ 1295 1
= 1296 163
imp 1297 89
all 1298
imp 1299 89
imp 123 1300
imp 255 1301
imp 1294 1302
all 1303
all 1304
all 1305
all 1306
= 7 369
imp 1308 89
all 1309
imp 1310 89
imp 1120 1311
all 1312
imp 1268 409
imp 1221 1314
all 1315
all 1316
all 1314
imp 1120 1318
all 1319
imp 1205 89
imp 1321 89
imp 1204 1322
imp 1323 89
imp 1324 89
imp 298 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1212 1330
imp 1120 1331
all 1332
= 48 5
imp 1334 89
all 1335
imp 1336 89
imp 1337 206
all 1338
imp 781 89
imp 207 1340
imp 944 1341
all 1342
all 1343
imp 207 123
imp 944 1345
all 1346
all 1347
imp 409 89
imp 1120 1349
imp 1350 89
imp 1351 89
imp 298 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1212 1357
imp 1120 1358
all 1359
* 17 17
+ 1361 1
= 1362 127
imp 1363 89
all 1364
imp 1365 89
= 1249 127
imp 1367 89
all 1368
imp 1369 89
= 695 1243
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1370 1375
imp 1376 89
imp 1377 123
imp 1366 1378
all 1379
all 1380
all 1381
all 1378
imp 1383 1126
imp 1120 1384
all 1385
imp 1386 89
imp 1120 1387
imp 1388 89
imp 1211 1389
imp 1389 1211
imp 1391 89
imp 1390 1392
imp 1393 89
all 1394
imp 219 1170
imp 1120 1396
all 1397
= 1 17
imp 1204 1399
imp 446 1400
all 1401
imp 1402 89
imp 1221 1403
imp 1404 89
imp 1398 1405
imp 1265 1406
imp 1221 1407
all 1408
all 1409
= 184 369
imp 1411 89
all 1412
imp 1413 89
imp 409 1170
imp 1120 1415
all 1416
imp 1417 1405
imp 1414 1418
imp 1120 1419
imp 1221 1420
all 1421
all 1422
= 70 17
imp 1424 89
all 1425
imp 1426 89
imp 453 1170
imp 1120 1428
all 1429
imp 1430 89
imp 1427 1431
imp 1432 89
imp 1433 89
imp 1221 1434
imp 1435 89
imp 1417 1436
imp 1414 1437
imp 1120 1438
imp 1221 1439
all 1440
all 1441
imp 409 1126
imp 1120 1443
all 1444
imp 1445 89
imp 1120 1446
imp 1447 89
imp 1211 1448
imp 1448 1211
imp 1450 89
imp 1449 1451
imp 1452 89
all 1453
imp 1417 89
imp 298 1455
imp 1456 89
imp 1457 89
imp 1120 1458
imp 1459 89
imp 1460 1211
all 1461
all 1462
imp 298 119
imp 944 1464
all 1465
all 1466
= 59 51
imp 1468 89
all 1469
imp 1470 89
imp 1471 1203
all 1472
imp 1471 89
imp 1211 1474
all 1475
imp 231 89
all 1477
imp 1478 89
imp 1479 206
all 1480
imp 298 298
imp 102 1482
all 1483
imp 1484 89
imp 92 1485
imp 1486 89
imp 1487 89
imp 102 1488
imp 1489 89
all 1490
imp 822 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 259 1497
all 1498
all 1499
= 1 127
imp 780 1501
+ 268 5
= 1503 142
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
imp 453 1508
imp 1509 89
imp 523 1510
imp 1511 89
imp 1502 1512
imp 1513 89
imp 822 1514
all 1515
all 1516
all 1517
all 1518
imp 781 1399
+ 70 5
= 1521 127
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 409 1526
imp 1527 89
imp 255 1528
imp 1529 89
imp 1520 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
all 1535
all 1536
imp 446 298
imp 527 1538
all 1539
imp 1540 89
imp 298 1541
imp 1542 89
imp 1543 89
imp 446 1544
imp 1545 89
imp 527 298
imp 446 1547
all 1548
imp 1549 89
imp 446 1550
imp 1551 89
imp 1552 89
imp 298 1553
imp 1554 89
imp 1546 1555
all 1556
all 1557
all 1558
= 268 18
imp 1560 89
all 1561
imp 1562 89
imp 1563 1154
imp 272 1564
all 1565
all 1566
all 1567
imp 1563 272
imp 1154 1569
all 1570
all 1571
all 1572
+ 17 163
+ 0 268
= 1574 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 944
all 1583
all 1584
* 394 5
+ 142 1586
* 394 1
+ 127 1588
= 1587 1589
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
+ 127 1586
+ 17 1588
= 1597 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
= 1587 1598
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1605 1612
imp 1596 1613
all 1614
all 1615
all 1616
all 1617
+ 127 761
* 142 1
+ 17 1620
= 1619 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
+ 17 761
+ 127 1620
= 1629 1630
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1628 1637
all 1638
all 1639
all 1640
= 1620 127
imp 1642 89
all 1643
imp 1644 89
imp 1628 1605
imp 1645 1646
all 1647
all 1648
all 1649
all 1650
imp 944 1582
all 1652
all 1653
imp 398 298
imp 527 1655
all 1656
imp 1657 89
imp 527 1658
imp 1659 89
imp 1660 89
imp 446 1661
imp 1662 89
imp 446 1655
all 1664
imp 1665 89
imp 527 1666
imp 1667 89
imp 1668 89
imp 298 1669
imp 1670 89
imp 1663 1671
imp 1596 1672
all 1673
all 1674
all 1675
all 1676
imp 781 206
imp 255 1494
imp 1679 89
imp 1678 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
all 1685
all 1686
imp 1514 822
imp 798 1688
imp 523 1689
all 1690
all 1691
all 1692
all 1693
imp 1514 819
imp 798 1695
all 1696
all 1697
all 1698
all 1699
+ 142 268
= 1574 1701
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1532 1708
all 1709
all 1710
all 1711
= 127 0
= 5 17
imp 1713 1714
+ 1620 17
= 1716 127
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
imp 1097 1721
imp 1722 89
imp 389 1723
imp 1724 89
imp 1715 1725
imp 1726 89
imp 398 1547
all 1728
imp 1729 89
imp 446 1730
imp 1731 89
imp 1732 89
imp 527 1733
imp 1734 89
imp 1671 1735
imp 1727 1736
all 1737
all 1738
all 1739
all 1740
imp 1546 89
all 1742
imp 1743 89
imp 405 1744
all 1745
all 1746
all 1747
all 1744
all 1749
* 378 1
= 1751 163
imp 1752 89
all 1753
imp 1754 89
imp 944 1755
all 1756
all 1757
all 1758
imp 780 89
imp 1755 944
imp 1760 1761
all 1762
all 1763
all 1764
= 268 394
imp 1766 89
all 1767
imp 1768 89
= 268 142
imp 1770 89
all 1771
imp 1772 89
= 59 542
imp 1774 89
all 1775
imp 1776 89
imp 398 527
imp 1777 1778
all 1779
imp 1780 89
imp 1773 1781
imp 1782 89
imp 1783 89
imp 1769 1784
imp 1785 89
* 17 394
= 59 1787
imp 1788 89
all 1789
imp 1790 89
= 59 945
imp 1792 89
all 1793
imp 1794 89
= 59 929
imp 1796 89
all 1797
imp 1798 89
imp 1795 1799
imp 1791 1800
imp 1786 1801
all 1802
all 1803
all 1804
all 1805
all 1806
imp 119 944
all 1808
all 1809
imp 298 1203
imp 446 1811
all 1812
= 55 17
imp 1814 89
all 1815
imp 1816 89
imp 298 1471
imp 446 1818
all 1819
imp 1820 89
imp 97 1821
imp 1822 89
imp 1823 89
imp 1817 1824
imp 1825 89
imp 1813 1826
all 1827
all 1828
imp 446 1203
imp 298 1830
all 1831
= 59 378
imp 1833 89
all 1834
imp 1835 89
imp 1836 446
imp 446 1836
imp 1838 89
imp 1837 1839
imp 1840 89
imp 1832 1841
all 1842
all 1843
all 1844
imp 527 1203
imp 298 1846
all 1847
imp 1836 298
imp 298 1836
imp 1850 89
imp 1849 1851
imp 1852 89
imp 1848 1853
all 1854
all 1855
all 1856
= 846 127
imp 1858 89
all 1859
imp 1860 89
imp 1204 1501
imp 527 1862
all 1863
imp 1864 89
imp 1861 1865
imp 1866 89
imp 272 89
imp 1868 1154
imp 276 1869
imp 1869 276
imp 1871 89
imp 1870 1872
imp 1873 89
imp 1867 1874
all 1875
all 1876
all 1877
imp 944 119
imp 1808 89
imp 1879 1880
imp 1881 89
imp 1211 1882
imp 1405 1883
all 1884
all 1885
* 1072 896
s 1887
= 1071 1888
imp 1889 89
all 1890
imp 1891 89
* 1 1888
+ 1893 1069
= 903 1894
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
imp 1892 1899
imp 1900 89
imp 927 1901
imp 912 1902
imp 895 1903
all 1904
all 1905
all 1906
imp 558 1211
imp 541 1908
all 1909
all 1910
* 6 394
s 1912
= 695 1913
imp 1914 89
all 1915
imp 1916 89
* 1 1913
+ 1918 127
= 542 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1917 1924
imp 1925 89
imp 1926 89
imp 786 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1911 1932
imp 1907 1933
imp 944 1934
imp 1068 1935
imp 861 1936
imp 1405 1937
all 1938
all 1939
all 1940
all 1941
all 1942
all 1943
all 1944
= 69 70
imp 1946 119
imp 523 1947
all 1948
all 1949
all 1950
= 846 0
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
= 846 51
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 820
imp 1962 89
imp 1682 1963
all 1964
all 1965
all 1966
imp 1682 453
imp 1221 1968
imp 1861 1969
all 1970
all 1971
all 1972
= 1 1
all 1974
imp 1975 89
imp 1973 1976
imp 1977 89
imp 1978 89
imp 1961 1979
imp 1980 89
imp 1981 89
imp 1956 1982
imp 1983 89
imp 1984 89
imp 1951 1985
imp 1986 89
imp 1987 89
imp 1945 1988
imp 1989 89
imp 1990 89
imp 1463 1991
imp 1992 89
imp 1993 89
imp 1442 1994
imp 1995 89
imp 1996 89
imp 1200 1997
imp 1998 89
imp 1999 89
imp 1150 2000
imp 2001 89
imp 2002 89
imp 1131 2003
imp 2004 89
imp 2005 89
imp 1110 2006
imp 2007 89
imp 2008 89
imp 1013 2009
imp 2010 89
imp 2011 89
imp 746 2012
imp 2013 89
imp 1713 89
imp 2015 302
imp 2016 89
imp 123 2017
imp 37 2018
imp 2015 2019
all 2020
all 2021
all 2022
all 2023
hyp
mp 2014 2025 2025
mp 2024 2026 2025
intro 2027
intro 2028
mp 2015 2025 2025
refl 17
law 2031
subst 1501 17 5 2025 2032
subst 219 5 17 2033 2025
mp 136 2030 2034
intro 2035
intro 2036
intro 2037
intro 2038
gen 2039
gen 2040
gen 2041
gen 2042
mp 2024 2029 2043
intro 2044
mp 746 2025 2025
mp 1013 2025 2025
mp 1110 2025 2025
mp 1131 2025 2025
mp 1150 2025 2025
mp 1200 2025 2025
mp 1442 2025 2025
mp 1463 2025 2025
mp 1945 2025 2025
mp 1951 2025 2025
mp 1956 2025 2025
mp 1961 2025 2025
mp 1973 2025 2025
mp 1975 2058 2025
intro 2059
mp 1978 2057 2060
intro 2061
mp 1981 2056 2062
intro 2063
mp 1984 2055 2064
intro 2065
mp 1987 2054 2066
intro 2067
mp 1990 2053 2068
intro 2069
mp 1993 2052 2070
intro 2071
mp 1996 2051 2072
intro 2073
mp 1999 2050 2074
intro 2075
mp 2002 2049 2076
intro 2077
mp 2005 2048 2078
intro 2079
mp 2008 2047 2080
intro 2081
mp 2011 2046 2082
intro 2083
mp 2014 2045 2084
intro 2085
refl 1
law 2087
gen 2088
mp 1975 2086 2089
intro 2090
imp 665 89
imp 2092 786
spec 589 17 2025
spec 2093 1 2094
= 695 127
imp 2096 89
all 2097
imp 2098 89
spec 196 17 2025
= 695 69
imp 2101 89
all 2102
imp 2103 89
= 592 378
imp 2105 89
all 2106
imp 2107 89
= 787 5
imp 2109 89
all 2110
imp 2111 89
= 592 5
imp 2113 89
all 2114
imp 2115 89
imp 2112 2116
imp 2108 2117
+ 593 1
= 2119 17
imp 2120 89
all 2121
imp 2122 89
= 2119 5
imp 2124 89
all 2125
imp 2126 89
imp 123 2127
imp 2123 2128
all 2129
spec 140 183 2025
spec 2130 59 2131
spec 2118 17 2132
* 51 127
s 2134
+ 2135 1
= 2136 69
imp 2137 89
all 2138
imp 2139 89
= 695 2135
imp 2141 89
all 2142
imp 2143 89
= 592 863
imp 2145 89
all 2146
imp 2147 89
+ 863 1
= 2149 5
imp 2150 89
all 2151
imp 2152 89
imp 2153 2116
imp 2148 2154
* 51 17
s 2156
spec 2130 2157 2131
spec 2155 59 2158
= 183 2157
= 313 1
imp 2161 2116
spec 125 183 2025
spec 2162 2157 2163
+ 51 17
= 1 2135
= 2135 1
+ 17 51
+ 1 127
= 128 2169
spec 15 17 2025
spec 2170 51 2171
+ 127 51
= 1 2173
= 2173 1
+ 17 0
s 2176
+ 127 0
s 2178
= 2179 208
add0 17
law 2181
refl 2177
law 2183
subst 2180 2176 17 2182 2184
addS 17 0
law 2186
subst 2175 2177 183 2185 2187
refl 2168
law 2189
subst 2174 2168 183 2188 2190
= 2135 208
spec 56 17 2025
refl 2157
law 2194
subst 2192 2156 17 2193 2195
subst 2167 183 2168 2191 2196
subst 2167 2168 2165 2172 2197
subst 2166 2157 2165 2198 2195
subst 2161 2168 2165 2172 2191
subst 2161 2165 2157 2199 2200
mp 2160 2164 2201
mp 2144 2159 2202
= 818 69
imp 2204 89
all 2205
imp 2206 89
= 2149 378
imp 2208 89
all 2209
imp 2210 89
imp 2112 2153
imp 2211 2212
+ 1015 1
= 2214 17
imp 2215 89
all 2216
imp 2217 89
= 2214 5
imp 2219 89
all 2220
imp 2221 89
imp 123 2222
imp 2218 2223
all 2224
spec 140 2157 2025
spec 2225 59 2226
spec 2213 59 2227
= 2149 163
imp 2229 89
all 2230
imp 2231 89
imp 665 2232
imp 389 2233
imp 1861 2234
= 846 142
imp 2236 89
all 2237
imp 2238 89
+ 2157 1
= 2240 761
imp 2241 89
all 2242
imp 2243 89
imp 123 2244
imp 255 2245
imp 2239 2246
all 2247
= 2240 163
imp 2249 89
all 2250
imp 2251 89
imp 123 2252
imp 255 2253
imp 1861 2254
all 2255
all 2256
spec 1306 51 2025
spec 2257 5 2258
spec 2248 17 2259
spec 2235 1 2260
mp 1221 2261 2025
= 246 51
imp 2263 89
all 2264
imp 2265 89
imp 259 259
imp 2266 2267
imp 123 259
imp 255 2269
all 2270
spec 140 51 2025
spec 2271 51 2272
spec 2268 17 2273
spec 107 51 2025
mp 2266 2274 2275
= 246 845
imp 2277 89
all 2278
imp 2279 89
imp 1120 259
imp 2280 2281
spec 2271 845 2272
spec 2282 17 2283
spec 117 51 2025
mp 2280 2284 2285
mp 1861 2286 2025
mp 523 2276 2287
mp 523 2262 2288
mp 136 2289 2025
mp 2140 2228 2290
= 59 59
= 69 1
imp 2293 2112
spec 125 59 2025
spec 2294 59 2295
refl 59
law 2297
mp 2292 2296 2298
mp 2207 2291 2299
mp 2140 2203 2300
mp 2104 2133 2301
all 802
imp 2303 89
imp 811 2304
= 818 394
imp 2306 89
imp 453 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 255 2312
imp 2313 89
imp 1678 2314
imp 2315 89
all 2307
imp 2317 89
imp 2316 2318
all 2319
spec 1966 17 2025
spec 2320 5 2321
spec 2305 1 2322
mp 1682 2323 2025
mp 1963 2302 2324
mp 2099 2100 2325
intro 2326
mp 302 2095 2327
intro 2328
intro 2329
intro 2330
gen 2331
gen 2332
gen 2333
mp 1973 2091 2334
intro 2335
imp 1514 89
all 2337
= 1 142
imp 781 2339
= 1521 394
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
imp 409 2345
imp 2346 89
imp 255 2347
imp 2348 89
imp 2340 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
spec 1536 17 2025
spec 2354 5 2355
all 789
imp 2357 89
spec 789 1 2025
imp 1713 780
+ 751 1
= 2361 394
imp 2362 89
imp 760 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 389 2368
imp 2369 89
imp 2360 2370
imp 2371 89
imp 1713 2339
+ 1620 5
= 2374 394
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
imp 786 2379
imp 2380 89
imp 389 2381
imp 2382 89
imp 2373 2383
imp 2384 89
imp 2385 788
imp 2372 2386
= 142 0
imp 2388 781
= 246 394
imp 2390 89
all 2391
imp 2392 89
= 7 542
imp 2394 89
all 2395
imp 2396 89
* 394 17
+ 2398 1
= 2399 542
imp 2400 89
imp 2397 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2393 2406
imp 2407 89
imp 2389 2408
imp 2409 89
= 1 394
imp 2388 2411
+ 1588 5
= 2413 542
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
imp 760 2418
imp 2419 89
imp 2393 2420
imp 2421 89
imp 2412 2422
imp 2423 89
imp 2424 763
imp 2410 2425
all 2426
= 787 549
imp 2428 89
imp 786 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 523 2434
imp 2435 89
imp 782 2436
imp 2437 89
= 1 542
imp 780 2439
= 1503 549
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
imp 453 2445
imp 2446 89
imp 523 2447
imp 2448 89
imp 2440 2449
imp 2450 89
= 818 542
imp 2451 2452
imp 2438 2453
all 2454
all 2455
spec 1699 127 2025
spec 2456 17 2457
spec 2427 5 2458
spec 2387 1 2459
mp 798 2460 2025
mp 1514 2461 2025
mp 819 2359 2462
intro 2463
mp 2358 2025 2464
intro 2465
gen 2466
mp 2338 2356 2467
intro 2468
dne 2469
intro 2470
gen 2471
gen 2472
gen 2473
mp 1967 2336 2474
intro 2475
spec 196 51 2025
mp 1960 2477 2025
intro 2478
mp 1961 2476 2479
intro 2480
= 2 51
imp 2482 89
all 2483
imp 2484 89
imp 112 1120
imp 1955 2486
imp 123 1120
imp 1221 2488
all 2489
spec 140 845 2025
spec 2490 0 2491
spec 2487 51 2492
mp 1955 2493 2025
spec 112 51 2025
mp 2485 2494 2495
mp 1960 2477 2496
intro 2497
mp 1956 2481 2498
intro 2499
= 127 208
imp 2501 89
all 2502
spec 213 17 2025
= 0 17
= 0 1
imp 2506 89
imp 259 2507
spec 204 0 2025
spec 2508 17 2509
mp 523 2510 2025
subst 1501 17 0 2025 2032
mp 2505 2511 2512
intro 2513
mp 1760 2504 2514
* 127 208
= 2516 235
= 127 17
imp 2517 2518
* 142 208
= 2520 236
= 142 5
imp 2521 2522
all 2523
spec 244 17 2025
spec 2524 5 2525
spec 2519 1 2526
= 268 70
* 127 142
= 2529 1
* 5 127
= 751 1
* 1 142
= 1620 2533
spec 66 127 2025
spec 2534 5 2535
subst 2532 163 2531 2536 2025
= 1 751
spec 2534 17 2535
refl 378
law 2540
subst 2538 378 929 2539 2541
subst 2530 378 2531 2537 2542
subst 2528 127 208 2025 2543
mp 237 2527 2544
mp 37 2025 2545
intro 2546
gen 2547
mp 2503 2515 2548
intro 2549
dne 2550
intro 2551
intro 2552
gen 2553
gen 2554
gen 2555
mp 1951 2500 2556
intro 2557
* 183 720
s 2559
= 7 2560
imp 2561 89
all 2562
imp 2563 89
* 1 2560
+ 2565 5
= 896 2566
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 2564 2571
imp 2572 89
= 1620 5
imp 2574 89
all 2575
imp 2576 89
* 6 549
s 2578
= 2119 2579
imp 2580 89
all 2581
imp 2582 89
* 1 2579
+ 2584 394
= 720 2585
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
imp 2583 2590
imp 2591 89
imp 2592 89
imp 453 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2577 2598
imp 2573 2599
all 2600
imp 393 2601
all 2602
* 591 549
s 2604
= 7 2605
imp 2606 89
all 2607
imp 2608 89
* 1 2605
+ 2610 5
= 720 2611
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 2609 2616
imp 2617 89
* 6 542
s 2619
= 592 2620
imp 2621 89
all 2622
imp 2623 89
* 1 2620
+ 2625 142
= 549 2626
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
imp 2624 2631
imp 2632 89
imp 2633 89
imp 760 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 1154 2639
imp 2618 2640
= 128 127
imp 2642 89
all 2643
imp 2644 89
spec 2602 17 2025
spec 107 17 2025
mp 2645 2646 2647
spec 2641 1 2648
mp 1068 2649 2025
mp 944 2650 2025
intro 2651
s 183
* 2653 720
s 2654
= 7 2655
imp 2656 89
all 2657
imp 2658 89
* 1 2655
+ 2660 5
= 896 2661
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
imp 2659 2666
imp 2667 89
imp 317 2593
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2577 2673
imp 2668 2674
all 2675
imp 786 2676
imp 2602 2677
all 2678
= 2 127
imp 2680 89
all 2681
imp 2682 89
* 51 549
s 2684
= 7 2685
imp 2686 89
all 2687
imp 2688 89
* 1 2685
+ 2690 5
= 720 2691
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
imp 2689 2696
imp 2697 89
= 7 0
imp 2699 89
all 2700
imp 2701 89
imp 2702 2634
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 1154 2707
imp 2698 2708
all 2709
imp 2683 2710
ind 2602
= 268 51
imp 2713 89
all 2714
imp 2715 89
spec 1475 17 2025
mp 1867 2717 2025
= 846 2685
imp 2719 89
all 2720
imp 2721 89
+ 2690 51
= 720 2723
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
imp 2722 2728
imp 2729 89
* 51 720
s 2731
= 184 2732
imp 2733 89
all 2734
imp 2735 89
* 1 2732
+ 2737 17
= 896 2738
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
imp 2736 2743
imp 2744 89
= 7 2732
imp 2746 89
all 2747
imp 2748 89
+ 2737 5
= 896 2750
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 2749 2755
imp 2756 89
imp 2757 119
imp 2745 2758
* 51 896
s 2760
= 184 2761
imp 2762 89
all 2763
imp 2764 89
* 1 2761
+ 2766 17
= 903 2767
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 2765 2772
imp 2773 89
= 7 2761
imp 2775 89
all 2776
imp 2777 89
+ 2766 5
= 903 2779
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
imp 2778 2784
imp 2785 89
imp 2786 119
imp 2774 2787
all 2788
* 313 903
s 2790
= 184 2791
imp 2792 89
all 2793
imp 2794 89
* 1 2791
+ 2796 17
= 949 2797
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
imp 2795 2802
imp 2803 89
= 7 2791
imp 2805 89
all 2806
imp 2807 89
+ 2796 5
= 949 2809
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
imp 2808 2814
imp 2815 89
imp 2816 119
imp 2804 2817
all 2818
all 2819
= 956 492
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
imp 490 2825
imp 2826 89
= 956 647
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
imp 646 2832
imp 2833 89
imp 2834 119
imp 2827 2835
all 2836
all 2837
all 2838
spec 660 549 2025
spec 2839 542 2840
spec 2820 0 2841
spec 2789 1 2842
spec 2759 51 2843
mp 2698 2844 2025
mp 2730 2845 2025
subst 2577 1 51 2846 2025
mp 2716 2718 2847
intro 2848
dne 2849
intro 2850
intro 2851
gen 2852
intro 2853
mp 2711 2712 2854
= 7 898
imp 2856 89
all 2857
imp 2858 89
+ 904 5
= 903 2860
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
imp 2859 2865
imp 2866 89
imp 2867 89
all 2868
* 183 903
s 2870
= 7 2871
imp 2872 89
all 2873
imp 2874 89
* 1 2871
+ 2876 5
= 949 2877
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2875 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
= 956 348
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
imp 337 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
all 2897
spec 365 720 2025
spec 2898 549 2899
spec 2887 5 2900
= 7 591
imp 2902 89
all 2903
imp 2904 89
s 542
+ 2906 1
* 6 720
s 2908
= 2907 2909
imp 2910 89
all 2911
imp 2912 89
* 1 2909
+ 2914 542
= 896 2915
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
imp 2913 2920
imp 2921 89
imp 2922 89
imp 2905 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
* 591 720
s 2929
= 7 2930
imp 2931 89
all 2932
imp 2933 89
* 1 2930
+ 2935 5
= 896 2936
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
imp 2934 2941
imp 2942 89
imp 2943 89
all 2944
* 183 896
s 2946
= 7 2947
imp 2948 89
all 2949
imp 2950 89
* 1 2947
+ 2952 5
= 903 2953
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
imp 2951 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
= 949 348
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
imp 337 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
all 2973
spec 365 549 2025
spec 2974 542 2975
spec 2963 17 2976
= 7 593
imp 2978 89
all 2979
imp 2980 89
s 549
+ 2982 1
* 6 896
s 2984
= 2983 2985
imp 2986 89
all 2987
imp 2988 89
* 1 2985
+ 2990 549
= 903 2991
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
imp 2989 2996
imp 2997 89
imp 2998 89
imp 2981 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
* 542 1
= 3005 5
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 760 2999
imp 3011 89
imp 3012 89
all 3013
= 3005 17
imp 3015 89
all 3016
imp 3017 89
* 591 903
s 3019
= 184 3020
imp 3021 89
all 3022
imp 3023 89
* 1 3020
+ 3025 17
= 949 3026
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
imp 3024 3031
imp 3032 89
* 593 949
s 3034
= 7 3035
imp 3036 89
all 3037
imp 3038 89
* 1 3035
+ 3040 5
= 956 3041
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
imp 3039 3046
imp 3047 89
* 549 1
= 3049 5
imp 3050 89
all 3051
imp 3052 89
s 720
+ 3054 1
* 6 903
s 3056
= 3055 3057
imp 3058 89
all 3059
imp 3060 89
* 1 3057
+ 3062 720
= 949 3063
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
imp 3061 3068
imp 3069 89
imp 3070 89
imp 2397 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3053 3076
imp 3048 3077
= 143 549
imp 3079 89
all 3080
imp 3081 89
= 592 549
imp 3083 89
all 3084
imp 3085 89
= 143 591
imp 3087 89
all 3088
imp 3089 89
+ 394 1
= 3091 593
imp 3092 89
all 3093
imp 3094 89
= 3091 5
imp 3096 89
all 3097
imp 3098 89
imp 2127 3099
imp 3095 3100
+ 542 1
= 3102 17
imp 3103 89
all 3104
imp 3105 89
= 3102 5
imp 3107 89
all 3108
imp 3109 89
imp 123 3110
imp 3106 3111
all 3112
spec 140 127 2025
spec 3113 313 3114
spec 3101 542 3115
spec 117 127 2025
mp 3090 3116 3117
mp 3086 3118 2025
mp 3082 2025 3119
spec 3078 5 3120
mp 3033 3121 2025
= 3005 1069
imp 3123 89
all 3124
imp 3125 89
imp 3010 3018
imp 3126 3127
imp 3127 3126
imp 3129 89
imp 3128 3130
= 846 542
imp 3132 89
all 3133
imp 3134 89
= 59 549
imp 3136 89
all 3137
imp 3138 89
imp 1204 2439
imp 3139 3140
all 3141
imp 3142 89
imp 3135 3143
imp 3144 89
= 846 549
imp 3146 89
all 3147
imp 3148 89
= 59 720
imp 3150 89
all 3151
imp 3152 89
= 1 549
imp 1204 3154
imp 3153 3155
all 3156
imp 3157 89
imp 3149 3158
imp 3159 89
= 3049 69
imp 3161 89
all 3162
imp 3163 89
= 3049 17
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 3169 3053
imp 3164 3170
imp 3170 3164
imp 3172 89
imp 3171 3173
imp 3174 89
imp 3160 3175
= 846 720
imp 3177 89
all 3178
imp 3179 89
= 59 896
imp 3181 89
all 3182
imp 3183 89
= 1 720
imp 1204 3185
imp 3184 3186
all 3187
imp 3188 89
imp 3180 3189
imp 3190 89
* 720 1
= 3192 69
imp 3193 89
all 3194
imp 3195 89
= 3192 17
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
= 3192 5
imp 3202 89
all 3203
imp 3204 89
imp 3201 3205
imp 3196 3206
imp 3206 3196
imp 3208 89
imp 3207 3209
imp 3210 89
imp 3191 3211
all 3212
spec 1877 394 2025
spec 3213 1 3214
spec 3176 5 3215
mp 3145 3216 2025
mp 3128 2025 2025
intro 3218
intro 3219
mp 3131 3217 3220
intro 3221
dne 3222
= 1 1069
s 591
* 3225 903
s 3226
= 695 3227
imp 3228 89
all 3229
imp 3230 89
* 1 3227
+ 3232 127
= 949 3233
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
imp 3231 3238
imp 3239 89
= 1071 3227
imp 3241 89
all 3242
imp 3243 89
+ 3232 1069
= 949 3245
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
imp 3244 3250
imp 3251 89
s 929
+ 3253 1
= 3254 951
imp 3255 89
all 3256
imp 3257 89
+ 957 929
= 956 3259
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
imp 3258 3264
imp 3265 89
= 7 951
imp 3267 89
all 3268
imp 3269 89
+ 957 5
= 956 3271
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
imp 3270 3276
imp 3277 89
= 1069 1
imp 3278 3279
imp 3266 3280
s 2906
* 3282 956
s 3283
= 184 3284
imp 3285 89
all 3286
imp 3287 89
v n13
* 1 3284
+ 3290 17
= 3289 3291
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 3288 3296
imp 3297 89
= 7 3284
imp 3299 89
all 3300
imp 3301 89
+ 3290 5
= 3289 3303
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
imp 3302 3308
imp 3309 89
imp 3310 119
imp 3298 3311
all 3312
* 313 3289
s 3314
= 184 3315
imp 3316 89
all 3317
imp 3318 89
v n14
* 1 3315
+ 3321 17
= 3320 3322
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
imp 3319 3327
imp 3328 89
= 7 3315
imp 3330 89
all 3331
imp 3332 89
+ 3321 5
= 3320 3334
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
imp 3333 3339
imp 3340 89
imp 3341 119
imp 3329 3342
all 3343
all 3344
v n15
= 3346 492
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 490 3351
imp 3352 89
= 3346 647
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
imp 646 3358
imp 3359 89
imp 3360 119
imp 3353 3361
all 3362
all 3363
all 3364
spec 660 903 2025
spec 3365 896 3366
spec 3345 313 3367
spec 3313 64 3368
spec 3281 17 3369
= 2119 720
imp 3371 89
all 3372
imp 3373 89
= 695 3035
imp 3375 89
all 3376
imp 3377 89
+ 3040 127
= 956 3379
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
imp 3378 3384
imp 3385 89
* 593 896
s 3387
= 7 3388
imp 3389 89
all 3390
imp 3391 89
* 1 3388
+ 3393 5
= 903 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 3392 3399
imp 3400 89
s 2531
+ 3402 1
= 3403 951
imp 3404 89
all 3405
imp 3406 89
+ 957 2531
= 956 3408
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 3407 3413
imp 3414 89
imp 3401 3415
imp 3386 3416
imp 3374 3417
= 2907 896
imp 3419 89
all 3420
imp 3421 89
* 2906 956
s 3423
= 184 3424
imp 3425 89
all 3426
imp 3427 89
* 1 3424
+ 3429 17
= 3289 3430
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
imp 3428 3435
imp 3436 89
* 2906 903
s 3438
= 7 3439
imp 3440 89
all 3441
imp 3442 89
* 1 3439
+ 3444 5
= 949 3445
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
imp 3443 3450
imp 3451 89
= 1071 3284
imp 3453 89
all 3454
imp 3455 89
+ 3290 1069
= 3289 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 3456 3462
imp 3463 89
imp 3452 3464
imp 3437 3465
imp 3422 3466
all 3467
= 695 903
imp 3469 89
all 3470
imp 3471 89
* 313 949
s 3473
= 7 3474
imp 3475 89
all 3476
imp 3477 89
* 1 3474
+ 3479 5
= 956 3480
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
imp 3478 3485
imp 3486 89
* 1072 3289
s 3488
= 1071 3489
imp 3490 89
all 3491
imp 3492 89
* 1 3489
+ 3494 1069
= 3320 3495
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
imp 3493 3500
imp 3501 89
imp 3487 3502
imp 3329 3503
imp 3472 3504
all 3505
all 3506
spec 3507 127 2025
spec 3468 5 3508
spec 3418 1 3509
mp 3086 3510 2025
mp 3033 3511 2025
mp 2943 3512 2025
mp 3252 3370 3513
mp 3240 3514 2025
refl 64
law 3516
subst 3224 64 17 3515 3517
subst 3053 17 64 3518 2025
mp 3126 3223 3519
mp 3010 3520 2025
mp 3018 3122 3521
= 7 2906
imp 3523 89
all 3524
imp 3525 89
imp 3526 3071
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
spec 3529 1 2025
imp 3110 201
imp 713 3533
= 695 17
imp 3535 89
all 3536
imp 3537 89
= 695 5
imp 3539 89
all 3540
imp 3541 89
imp 123 3542
imp 3538 3543
all 3544
spec 140 208 2025
spec 3545 142 3546
spec 3534 591 3547
mp 760 3548 2025
spec 117 142 2025
mp 3095 3549 3550
mp 2981 2025 3551
mp 2998 3552 2025
intro 3553
mp 3001 3532 3554
intro 3555
intro 3556
mp 2998 2025 2025
intro 3558
intro 3559
mp 3011 2025 3560
intro 3561
dne 3562
mp 2998 3557 3563
intro 3564
mp 760 2025 2025
intro 3566
intro 3567
mp 3011 2025 3568
intro 3569
dne 3570
mp 760 3565 3571
intro 3572
mp 3012 3573 2025
mp 3531 2025 3574
intro 3575
gen 3576
mp 3014 3522 3577
intro 3578
dne 3579
mp 3004 2025 3580
intro 3581
= 592 591
imp 3583 89
all 3584
imp 3585 89
= 2907 2930
imp 3587 89
all 3588
imp 3589 89
+ 2935 542
= 896 3591
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
imp 3590 3596
imp 3597 89
imp 3598 89
imp 3586 3599
imp 3600 89
spec 3002 127 2025
spec 107 313 2025
mp 3586 2025 3603
= 394 1
imp 3009 3605
imp 3605 3009
imp 3607 89
imp 3606 3608
= 542 1
imp 3053 3610
imp 3610 3053
imp 3612 89
imp 3611 3613
imp 3614 89
imp 1211 3615
imp 3160 3616
spec 1885 394 2025
spec 3617 1 3618
mp 3145 3619 2025
imp 3401 1211
imp 3374 3621
= 184 896
imp 3623 89
all 3624
imp 3625 89
imp 2884 1211
imp 3626 3627
all 3628
spec 3629 127 2025
spec 3622 1 3630
mp 3086 3631 2025
mp 2943 3632 2025
mp 1211 3620 3633
mp 3606 2025 2025
intro 3635
intro 3636
mp 3609 3634 3637
intro 3638
dne 3639
mp 3009 3640 2025
refl 394
law 3642
subst 2439 394 1 3641 3643
subst 3401 1 394 3644 2025
mp 3598 3604 3645
intro 3646
mp 3601 3602 3647
intro 3648
mp 3004 2025 3649
intro 3650
mp 3010 3582 3651
intro 3652
dne 3653
mp 3004 2025 3654
intro 3655
gen 3656
mp 2945 2977 3657
intro 3658
dne 3659
mp 2928 2025 3660
intro 3661
gen 3662
mp 2869 2901 3663
intro 3664
dne 3665
intro 3666
intro 3667
gen 3668
intro 3669
intro 3670
gen 3671
mp 2679 2855 3672
mp 2603 2652 3673
intro 3674
intro 3675
intro 3676
intro 3677
intro 3678
intro 3679
gen 3680
gen 3681
gen 3682
gen 3683
gen 3684
gen 3685
gen 3686
mp 1945 2558 3687
intro 3688
mp 1208 2025 2025
intro 3690
intro 3691
mp 1210 2025 3692
intro 3693
dne 3694
spec 1207 5 3695
mp 944 3696 2025
= 51 5
= 51 1
imp 3699 89
imp 1120 3700
spec 204 51 2025
spec 3701 5 3702
mp 1221 2025 2025
intro 3704
intro 3705
mp 1404 2025 3706
intro 3707
dne 3708
mp 1221 3703 3709
refl 5
law 3711
subst 1399 5 51 2025 3712
mp 3698 3710 3713
intro 3714
mp 1202 3697 3715
intro 3716
mp 1879 2025 3717
spec 92 5 2025
subst 1154 5 1 2025 3719
intro 3720
mp 1808 3718 3721
intro 3722
intro 3723
intro 3724
gen 3725
gen 3726
mp 1886 3689 3727
intro 3728
imp 276 1154
imp 1154 276
imp 3731 89
imp 3730 3732
imp 527 1830
all 3734
imp 398 1203
imp 298 3736
all 3737
= 59 161
imp 3739 89
all 3740
imp 3741 89
imp 3742 298
imp 298 3742
imp 3744 89
imp 3743 3745
imp 3746 89
imp 3738 3747
all 3748
spec 1856 5 2025
spec 3749 1 3750
spec 1854 17 3751
imp 1204 2339
imp 398 3753
all 3754
imp 3755 89
imp 2239 3756
mp 3755 2025 2025
intro 3758
intro 3759
mp 3757 2025 3760
intro 3761
dne 3762
spec 3754 1 3763
mp 527 3764 2025
mp 1204 3765 2025
subst 527 1 127 3766 2025
mp 1645 2025 3767
intro 3768
dne 3769
intro 3770
intro 3771
gen 3772
mp 3735 3752 3773
mp 3730 2025 2025
intro 3775
intro 3776
mp 3733 3774 3777
intro 3778
dne 3779
mp 276 3780 2025
intro 3781
intro 3782
mp 1870 2025 3783
= 1 69
* 1 17
= 70 3786
spec 66 5 2025
spec 3787 1 3788
subst 3785 59 64 3789 2298
= 1620 17
imp 3791 89
all 3792
imp 3793 89
= 1620 69
imp 3795 89
all 3796
imp 3797 89
imp 3794 3798
= 1588 17
imp 3800 89
all 3801
imp 3802 89
= 1588 69
imp 3804 89
all 3805
imp 3806 89
imp 3803 3807
all 3808
spec 279 17 2025
spec 3809 1 3810
spec 3799 5 3811
mp 1868 2025 2025
mp 1154 3812 3813
subst 2577 64 59 3790 3814
mp 276 2025 3815
intro 3816
= 1620 163
imp 3818 89
all 3819
imp 3820 89
imp 1645 3821
spec 3809 5 3810
spec 3822 1 3823
mp 272 3824 2025
mp 276 2025 3825
intro 3826
mp 1868 3817 3827
intro 3828
dne 3829
intro 3830
mp 1871 3784 3831
intro 3832
intro 3833
gen 3834
gen 3835
gen 3836
mp 1878 3729 3837
intro 3838
imp 1799 298
imp 298 1799
imp 3841 89
imp 3840 3842
= 59 2529
imp 3844 89
all 3845
imp 3846 89
imp 3847 446
imp 446 3847
imp 3849 89
imp 3848 3850
imp 3851 89
imp 3738 3852
imp 3742 527
imp 527 3742
imp 3855 89
imp 3854 3856
imp 3857 89
imp 1832 3858
all 3859
spec 1844 5 2025
spec 3860 17 3861
spec 3853 1 3862
mp 1848 3863 2025
mp 3840 2025 2025
intro 3865
intro 3866
mp 3843 3864 3867
intro 3868
dne 3869
* 1 127
= 268 3871
spec 66 17 2025
spec 3872 5 3873
subst 944 69 1069 3874 2025
mp 1799 3870 3875
intro 3876
mp 1849 2025 3877
= 1 378
refl 69
law 3880
subst 3879 69 1069 3874 3881
= 70 127
imp 3883 89
all 3884
imp 3885 89
= 70 163
imp 3887 89
all 3888
imp 3889 89
imp 3886 3890
spec 279 1 2025
spec 278 5 3892
spec 3891 17 3893
mp 298 3894 2025
subst 944 1069 69 3882 3895
intro 3896
mp 1850 3878 3897
intro 3898
intro 3899
gen 3900
gen 3901
gen 3902
mp 1857 3839 3903
intro 3904
* 17 51
spec 53 17 2025
= 59 163
imp 3908 89
all 3909
imp 3910 89
imp 446 1471
imp 298 3912
all 3913
imp 3914 89
imp 1817 3915
imp 3916 89
imp 3917 89
imp 97 3918
imp 3919 89
= 55 127
imp 3921 89
all 3922
imp 3923 89
imp 527 1471
imp 446 3925
all 3926
imp 3927 89
imp 3924 3928
imp 3929 89
imp 3930 89
imp 1817 3931
imp 3932 89
= 59 751
imp 3934 89
all 3935
imp 3936 89
* 142 51
= 59 3938
imp 3939 89
all 3940
imp 3941 89
imp 3937 3942
imp 3742 3943
imp 3933 3944
= 55 142
imp 3946 89
all 3947
imp 3948 89
imp 398 1471
imp 527 3950
all 3951
imp 3952 89
imp 3949 3953
imp 3954 89
imp 3955 89
imp 3924 3956
imp 3957 89
= 59 3906
imp 3959 89
all 3960
imp 3961 89
imp 1795 3962
imp 1799 3963
imp 3958 3964
all 3965
imp 1777 527
imp 398 3967
all 3968
imp 3969 89
imp 1769 3970
imp 3971 89
imp 3972 89
imp 1773 3973
imp 3974 89
imp 1791 1799
imp 1795 3976
imp 3975 3977
all 3978
all 3979
spec 1806 1 2025
spec 1805 5 3981
spec 3980 51 3982
spec 3966 17 3983
spec 3945 1 3984
spec 1828 1 2025
spec 1827 5 3986
mp 1832 3987 2025
mp 3920 3985 3988
= 3786 70
spec 3909 17 2025
= 1 163
spec 3872 1 3873
refl 70
law 3994
subst 3992 70 3786 3993 3995
mp 3990 3991 3996
intro 3997
mp 3911 3989 3998
mp 1836 3999 2025
subst 944 3906 17 3907 4000
intro 4001
mp 1837 2025 4002
= 70 142
imp 4004 89
all 4005
imp 4006 89
= 70 761
imp 4008 89
all 4009
imp 4010 89
imp 4007 4011
spec 278 17 3892
spec 4012 5 4013
mp 446 4014 2025
intro 4015
mp 1838 4003 4016
intro 4017
intro 4018
gen 4019
gen 4020
gen 4021
mp 1845 3905 4022
intro 4023
spec 97 5 2025
mp 1817 2025 4025
spec 97 1 2025
mp 97 2025 4027
spec 1809 1 2025
spec 1808 51 4029
spec 3734 1 2025
mp 446 4031 2025
mp 298 4032 2025
mp 1203 4030 4033
intro 4034
intro 4035
gen 4036
mp 1820 4028 4037
intro 4038
mp 1823 4026 4039
intro 4040
intro 4041
gen 4042
gen 4043
mp 1829 4024 4044
intro 4045
gen 3721
gen 4047
mp 1810 4046 4048
intro 4049
* 127 542
= 59 4051
imp 4052 89
all 4053
imp 4054 89
* 127 394
= 59 4056
imp 4057 89
all 4058
imp 4059 89
* 142 549
= 59 4061
imp 4062 89
all 4063
imp 4064 89
* 142 542
= 59 4066
imp 4067 89
all 4068
imp 4069 89
imp 4070 298
imp 4065 4071
all 4072
imp 4073 89
imp 4060 4074
imp 4075 89
imp 4076 89
imp 4055 4077
imp 4078 89
imp 4079 89
all 4080
* 394 720
= 59 4082
imp 4083 89
all 4084
imp 4085 89
imp 4086 1538
all 4087
imp 4088 89
imp 298 4089
imp 4090 89
imp 4091 89
imp 4065 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
* 5 142
spec 1749 4098 2025
spec 4097 2531 4099
= 70 2529
imp 4101 89
all 4102
imp 4103 89
= 268 4056
imp 4105 89
all 4106
imp 4107 89
= 268 4051
imp 4109 89
all 4110
imp 4111 89
mp 4076 2025 2025
intro 4113
intro 4114
mp 4078 2025 4115
intro 4116
dne 4117
mp 4073 2025 2025
intro 4119
intro 4120
mp 4075 4118 4121
intro 4122
dne 4123
spec 4072 17 4124
= 1787 1787
spec 4110 394 2025
refl 1787
law 4128
mp 4126 4127 4129
intro 4130
mp 4112 4125 4131
= 945 945
spec 4106 142 2025
refl 945
law 4135
mp 4133 4134 4136
intro 4137
mp 4108 4132 4138
* 142 394
= 268 4140
imp 4141 89
all 4142
imp 4143 89
= 70 4140
imp 4145 89
all 4146
imp 4147 89
imp 1154 2577
imp 1645 4149
= 1588 5
imp 4151 89
all 4152
imp 4153 89
imp 944 4154
imp 3803 4155
all 4156
spec 1158 17 2025
spec 4157 5 4158
spec 4150 2529 4159
= 268 4066
imp 4161 89
all 4162
imp 4163 89
= 268 4061
imp 4165 89
all 4166
imp 4167 89
* 394 549
= 59 4169
imp 4170 89
all 4171
imp 4172 89
imp 4173 446
imp 4086 4174
= 70 4066
imp 4176 89
all 4177
imp 4178 89
all 4175
imp 4180 89
imp 4179 4181
= 70 4061
imp 4183 89
all 4184
imp 4185 89
imp 4182 89
imp 4187 89
imp 4186 4188
mp 4187 2025 2025
intro 4190
intro 4191
mp 4189 2025 4192
intro 4193
dne 4194
mp 4180 2025 2025
intro 4196
intro 4197
mp 4182 4195 4198
intro 4199
dne 4200
spec 4175 17 4201
mp 4168 4202 2025
mp 4164 4203 2025
mp 272 4160 4204
* 394 542
= 59 4206
imp 4207 89
all 4208
imp 4209 89
* 2398 1
= 4211 1586
imp 4212 89
all 4213
imp 4214 89
imp 944 4215
* 542 17
* 4217 1
* 542 5
= 4218 4219
imp 4220 89
all 4221
imp 4222 89
imp 944 4223
all 4224
spec 1758 127 2025
spec 4225 1 4226
spec 4216 142 4227
imp 3139 1777
imp 3153 4229
= 1588 542
imp 4231 89
all 4232
imp 4233 89
all 4230
imp 4235 89
imp 4234 4236
= 1588 549
imp 4238 89
all 4239
imp 4240 89
imp 4237 89
imp 4242 89
imp 4241 4243
mp 4242 2025 2025
intro 4245
intro 4246
mp 4244 2025 4247
intro 4248
dne 4249
mp 4235 2025 2025
intro 4251
intro 4252
mp 4237 4250 4253
intro 4254
dne 4255
spec 4230 1 4256
* 761 1
= 4258 4061
imp 4259 89
all 4260
imp 4261 89
imp 2388 89
imp 4215 944
imp 4263 4264
= 394 0
imp 4266 89
imp 4223 944
imp 4267 4268
all 4269
spec 1764 127 2025
spec 4270 1 4271
spec 4265 542 4272
mp 2015 4273 2025
= 1 761
refl 268
law 4276
subst 4275 268 5 2025 4277
mp 4186 2025 2025
intro 4279
intro 4280
mp 4189 2025 4281
intro 4282
dne 4283
subst 4086 5 268 4278 4284
mp 4262 4274 4285
mp 3139 4257 4286
= 4258 4066
imp 4288 89
all 4289
imp 4290 89
spec 4265 394 4272
mp 2015 4292 2025
mp 4179 2025 2025
intro 4294
intro 4295
mp 4182 4195 4296
intro 4297
dne 4298
subst 4173 5 268 4278 4299
mp 4291 4293 4300
mp 1777 4287 4301
mp 398 4228 4302
subst 4210 268 5 2025 4303
mp 4148 4205 4304
mp 4144 2025 4305
intro 4306
gen 4307
mp 1153 4139 4308
intro 4309
dne 4310
mp 4104 2025 4311
intro 4312
gen 4313
mp 4081 4100 4314
intro 4315
dne 4316
mp 1799 2025 4317
intro 4318
= 1 929
= 3871 0
subst 1399 5 0 2025 3712
spec 49 17 2025
subst 4321 0 5 4322 4323
refl 1069
law 4325
subst 4320 1069 0 4324 4326
spec 102 1 2025
subst 944 0 1069 4327 4328
mp 1799 2025 4329
intro 4330
mp 1340 4319 4331
intro 4332
dne 4333
intro 4334
intro 4335
intro 4336
gen 4337
gen 4338
gen 4339
gen 4340
gen 4341
mp 1807 4050 4342
intro 4343
spec 270 1 2025
= 142 208
imp 4346 89
all 4347
spec 213 127 2025
mp 2015 4349 2025
= 163 17
* 163 208
= 4352 235
* 161 208
= 4354 2516
= 161 127
imp 4355 4356
* 394 127
* 4358 208
= 4359 236
= 4358 5
imp 4360 4361
all 4362
spec 244 163 2025
spec 4363 17 4364
spec 4357 1 4365
* 161 1
= 4367 268
* 161 394
= 4369 1
* 751 5
* 394 142
* 4372 17
= 4373 1
* 1 394
= 1588 4375
spec 66 142 2025
spec 4376 17 4377
subst 4374 161 945 4378 2025
* 5 2529
= 1 4373
* 2529 5
* 4140 17
= 4383 1
* 127 4098
* 142 1787
= 4386 1
* 2531 142
* 945 1
* 17 1620
= 4389 4390
* 163 1
* 127 59
= 4392 4393
all 4394
spec 86 5 2025
spec 4395 127 4396
spec 4391 142 4397
* 163 142
= 4369 4375
refl 4399
law 4401
subst 4400 163 2531 2536 4402
= 1 4369
* 142 70
= 4367 4405
* 1586 1
* 394 59
= 4407 4408
all 4409
spec 86 127 2025
spec 4410 5 4411
spec 4406 142 4412
subst 4404 4399 4385 4413 4402
subst 4387 4399 4388 4403 4414
subst 4387 4388 4380 4398 4415
* 127 761
* 142 2398
= 4418 1620
spec 4376 5 4377
refl 4417
law 4421
subst 4419 761 4098 4420 4422
* 4140 1
* 142 1588
= 4424 4425
spec 4410 142 4411
spec 4426 5 4427
subst 4384 4417 4385 4423 4428
subst 4384 4385 4380 4416 4429
= 4373 3786
spec 4376 127 4377
refl 4371
law 4433
subst 4431 751 2529 4432 4434
subst 4374 4382 4380 4430 4435
subst 4381 4371 4380 4436 4434
subst 4370 4388 4380 4398 4403
subst 4370 4380 4371 4437 4438
subst 4370 4371 945 4379 4439
subst 4368 142 208 2025 4440
mp 4353 4366 4441
mp 4351 2025 4442
intro 4443
gen 4444
mp 4348 4350 4445
intro 4446
dne 4447
mp 839 4345 4448
intro 4449
mp 272 2025 4450
intro 4451
gen 4452
mp 1754 2025 4453
intro 4454
dne 4455
intro 4456
intro 4457
gen 4458
gen 4459
gen 4460
mp 1765 4344 4461
intro 4462
* 751 1
= 4464 161
imp 4465 89
all 4466
imp 4467 89
spec 4466 1 2025
= 4371 1
* 127 70
* 142 163
= 4472 1620
refl 4471
law 4474
subst 4473 70 5 2025 4475
* 1 929
= 1 4472
= 4472 1
* 127 3786
* 142 2531
= 4481 1
* 1 378
* 5 751
= 4484 59
refl 4483
law 4486
subst 4485 378 929 2539 4487
* 3871 17
* 4098 1
* 5 1620
= 4490 4491
spec 86 1 2025
spec 85 127 4493
spec 4492 17 4494
* 268 17
* 761 127
= 4497 3871
spec 2534 1 2535
refl 4496
law 4500
subst 4498 268 3871 4499 4501
= 1 4497
* 142 59
= 4258 4504
spec 4410 1 4411
spec 4505 17 4506
subst 4503 4496 4480 4507 4501
subst 4482 4496 4489 4502 4508
subst 4482 4489 4483 4495 4509
subst 4482 4483 4477 4488 4510
subst 4473 70 3786 3993 4475
subst 4479 4480 4477 4511 4512
subst 4478 4471 4477 4513 4475
* 929 1
= 4382 1
* 17 3871
= 4385 1
* 3786 127
* 2531 1
* 5 268
= 4520 4521
spec 85 17 4493
spec 4522 127 4523
* 70 127
= 4399 2533
refl 4525
law 4527
subst 4526 70 3786 3993 4528
= 1 4399
all 4505
spec 86 17 2025
spec 4531 1 4532
spec 4394 127 4533
subst 4530 4525 4517 4534 4528
subst 4518 4525 4519 4529 4535
subst 4518 4519 4477 4524 4536
* 17 268
= 4417 268
refl 4538
law 4540
subst 4539 268 3871 4499 4541
* 2529 1
* 127 1620
= 4543 4544
spec 4531 127 4532
spec 4545 1 4546
subst 4516 4538 4517 4542 4547
subst 4516 4517 4477 4537 4548
= 4371 64
refl 1751
law 4551
subst 4550 378 929 2539 4552
subst 4470 4515 4477 4549 4553
subst 4470 4477 4471 4514 4554
subst 4470 4471 163 4476 4555
mp 1752 4469 4556
intro 4557
mp 4468 2025 4558
intro 4559
gen 4560
mp 943 2025 4561
intro 4562
dne 4563
intro 4564
gen 4565
gen 4566
gen 4567
mp 1759 4463 4568
intro 4569
= 25 17
imp 4571 89
all 4572
imp 4573 89
imp 398 1538
all 4575
imp 4576 89
imp 298 4577
imp 4578 89
imp 4579 89
imp 527 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 2645 4585
= 25 142
imp 4587 89
all 4588
imp 4589 89
imp 4590 1744
all 4591
spec 1747 5 2025
spec 4592 5 4593
spec 4586 1 4594
spec 107 5 2025
mp 4574 4595 4596
gen 4597
gen 4598
mp 1750 4570 4599
intro 4600
= 25 313
imp 4602 89
all 4603
imp 4604 89
imp 4605 1744
all 4606
all 4607
imp 1747 4608
all 4609
= 25 0
imp 4611 89
all 4612
imp 4613 89
imp 4614 1744
all 4615
all 4616
ind 1747
imp 446 1482
all 4619
imp 4620 89
imp 92 4621
imp 4622 89
imp 4623 89
imp 298 4624
imp 4625 89
spec 1742 1 2025
imp 446 446
imp 298 4628
all 4629
imp 4630 89
imp 1427 4631
imp 4632 89
imp 4633 89
imp 944 4634
imp 4635 89
spec 1480 5 2025
mp 4614 4637 2025
subst 1399 5 0 4638 3712
spec 1490 1 2025
subst 4636 0 5 4639 4640
mp 4626 4627 4641
intro 4642
intro 4643
gen 4644
gen 4645
mp 4617 4618 4646
imp 780 1205
= 1503 17
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
imp 453 4653
imp 4654 89
imp 523 4655
imp 4656 89
imp 4648 4657
imp 4658 89
imp 4659 89
all 4660
spec 1536 1 2025
spec 1535 5 4662
imp 1735 89
all 4664
imp 4665 89
imp 1671 89
all 4667
= 25 394
imp 4669 89
all 4670
imp 4671 89
imp 4672 1744
= 25 542
imp 4674 89
all 4675
imp 4676 89
imp 4677 1744
all 4678
spec 4679 1 2025
spec 4673 17 4680
spec 282 1 2025
spec 281 127 4682
= 128 591
imp 4684 89
all 4685
imp 4686 89
imp 665 201
imp 1097 4688
spec 3545 17 3546
spec 4689 313 4690
mp 4656 2025 2025
intro 4692
intro 4693
mp 4658 2025 4694
intro 4695
dne 4696
imp 2505 89
imp 2507 259
imp 112 4699
spec 225 0 2025
spec 4700 17 4701
spec 112 17 2025
mp 2683 4702 4703
refl 0
law 4705
subst 206 0 17 2025 4706
mp 780 2025 4707
intro 4708
mp 4698 4704 4709
mp 523 4697 4710
mp 453 2025 2025
intro 4712
intro 4713
mp 4654 4711 4714
intro 4715
dne 4716
mp 453 4691 4717
mp 4687 4718 2025
mp 2905 4683 4719
mp 393 4681 4720
imp 1777 1655
all 4722
imp 4723 89
imp 527 4724
imp 4725 89
imp 4726 89
imp 398 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
spec 4730 1 2025
= 17 127
imp 2388 4734
+ 1588 127
= 4736 142
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
imp 750 4741
imp 4742 89
imp 2393 4743
imp 4744 89
imp 4735 4745
imp 4746 89
imp 1777 298
imp 527 4748
all 4749
imp 4750 89
imp 398 4751
imp 4752 89
imp 4753 89
imp 446 4754
imp 4755 89
imp 4756 4729
imp 4747 4757
= 5 142
imp 4266 4759
= 246 542
imp 4761 89
all 4762
imp 4763 89
+ 3005 17
= 4765 394
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
imp 713 4770
imp 4771 89
imp 4764 4772
imp 4773 89
imp 4760 4774
imp 4775 89
imp 3139 298
imp 446 4777
all 4778
imp 4779 89
imp 1777 4780
imp 4781 89
imp 4782 89
imp 298 4783
imp 4784 89
imp 3139 4748
all 4786
imp 4787 89
imp 398 4788
imp 4789 89
imp 4790 89
imp 1777 4791
imp 4792 89
imp 4785 4793
imp 4776 4794
all 4795
= 542 0
imp 4797 1714
= 246 549
imp 4799 89
all 4800
imp 4801 89
= 184 549
imp 4803 89
all 4804
imp 4805 89
+ 3049 17
= 4807 127
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
imp 4806 4812
imp 4813 89
imp 4802 4814
imp 4815 89
imp 4798 4816
imp 4817 89
imp 3153 298
imp 446 4819
all 4820
imp 4821 89
imp 3139 4822
imp 4823 89
imp 4824 89
imp 298 4825
imp 4826 89
imp 3153 1547
all 4828
imp 4829 89
imp 446 4830
imp 4831 89
imp 4832 89
imp 3139 4833
imp 4834 89
imp 4827 4835
imp 4818 4836
all 4837
all 4838
spec 1740 127 2025
spec 4839 17 4840
spec 4796 5 4841
spec 4758 1 4842
mp 1727 4843 2025
mp 1671 4844 2025
mp 1735 4733 4845
intro 4846
mp 4732 2025 4847
intro 4848
gen 4849
mp 4668 4721 4850
intro 4851
dne 4852
mp 4666 2025 4853
intro 4854
gen 4855
mp 4661 4663 4856
intro 4857
dne 4858
mp 1744 2025 4859
intro 4860
subst 4636 0 5 4322 4640
mp 4626 4627 4862
intro 4863
mp 1744 2025 4864
intro 4865
mp 1340 4861 4866
intro 4867
dne 4868
intro 4869
gen 4870
gen 4871
intro 4872
gen 4873
mp 4610 4647 4874
mp 1748 4601 4875
intro 4876
imp 398 4748
all 4878
imp 4879 89
imp 398 4880
imp 4881 89
imp 4882 89
imp 527 4883
imp 4884 89
imp 4885 4729
imp 1777 1538
all 4887
imp 4888 89
imp 298 4889
imp 4890 89
imp 4891 89
imp 398 4892
imp 4893 89
imp 446 4748
all 4895
imp 4896 89
imp 398 4897
imp 4898 89
imp 4899 89
imp 298 4900
imp 4901 89
imp 4894 4902
all 4903
spec 1558 17 2025
spec 4904 127 4905
spec 4886 1 4906
+ 142 1588
= 1597 4908
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
+ 142 4219
+ 394 3005
= 4916 4917
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4756 4885
imp 4924 4925
* 549 5
+ 394 4927
+ 127 3049
= 4928 4929
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 398 4777
all 4937
imp 4938 89
imp 1777 4939
imp 4940 89
imp 4941 89
imp 527 4942
imp 4943 89
imp 4944 4785
imp 4936 4945
all 4946
* 720 5
+ 142 4948
+ 127 3192
= 4949 4950
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 527 4819
all 4958
imp 4959 89
imp 3139 4960
imp 4961 89
imp 4962 89
imp 446 4963
imp 4964 89
imp 4965 4827
imp 4957 4966
all 4967
all 4968
spec 1676 127 2025
spec 4969 5 4970
spec 4947 17 4971
spec 4926 1 4972
imp 2388 1501
= 2413 142
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
imp 760 4979
imp 4980 89
imp 2393 4981
imp 4982 89
imp 4974 4983
imp 4984 89
+ 17 4219
= 4986 4917
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4985 4993
+ 542 268
= 1574 4995
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 2351 5002
all 5003
spec 1711 17 2025
spec 5004 127 5005
spec 4994 5 5006
mp 1727 5007 2025
mp 4915 4973 5008
mp 1671 5009 2025
mp 1663 4907 5010
intro 5011
intro 5012
gen 5013
gen 5014
gen 5015
gen 5016
mp 1741 4877 5017
intro 5018
imp 811 89
all 5020
imp 2316 89
all 5022
imp 5023 89
spec 1686 17 2025
spec 5024 5 5025
+ 394 1620
= 1619 5027
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
spec 5032 1 2025
+ 5 70
* 17 0
+ 127 5037
= 5036 5038
spec 1703 0 2025
= 1574 1
+ 163 17
= 5042 1
* 127 0
+ 142 5044
= 1 5045
= 5045 1
add0 127
law 5048
= 5045 143
mul0 17
law 5051
refl 5038
law 5053
subst 5050 5037 0 5052 5054
subst 5047 2178 127 5049 5055
subst 5046 5038 127 5056 5054
= 5 127
imp 780 5058
= 184 127
imp 5060 89
all 5061
imp 5062 89
+ 268 17
= 5064 142
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
imp 5063 5069
imp 5070 89
imp 523 5071
imp 5072 89
imp 5059 5073
imp 5074 89
imp 1713 781
= 162 394
imp 5077 89
imp 760 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 389 5083
imp 5084 89
imp 5076 5085
imp 5086 89
imp 2385 801
imp 5087 5088
spec 2427 1 2458
spec 5089 5 5090
mp 811 5091 2025
mp 5075 5092 2025
subst 5043 127 5038 5057 5093
+ 3786 5
= 1 5042
= 5042 42
refl 1521
law 5098
subst 5097 70 3786 3993 5099
subst 5096 1521 5095 5100 5099
+ 5 3786
= 25 42
spec 15 5 2025
spec 5103 3786 5104
= 1574 25
refl 5036
law 5107
subst 5106 70 3786 3993 5108
subst 5041 5102 5095 5105 5109
subst 5041 5095 1521 5101 5110
subst 5041 1521 5038 5094 5111
mp 5039 5040 5112
intro 5113
mp 1705 5035 5114
intro 5115
mp 5034 2025 5116
intro 5117
gen 5118
mp 5021 5026 5119
intro 5120
dne 5121
intro 5122
gen 5123
gen 5124
gen 5125
mp 1712 5019 5126
intro 5127
imp 2385 791
imp 2372 5129
imp 389 5130
imp 2424 766
imp 2410 5132
imp 2393 5133
all 5134
imp 2452 89
imp 453 5136
imp 5137 89
imp 2451 5138
imp 2438 5139
imp 523 5140
all 5141
all 5142
spec 1693 127 2025
spec 5143 17 5144
spec 5135 5 5145
spec 5131 1 5146
mp 523 5147 4710
mp 798 5148 2025
mp 1514 5149 2025
mp 819 2025 2025
intro 5151
intro 5152
mp 821 5150 5153
intro 5154
dne 5155
mp 819 2025 5156
intro 5157
= 475 1
mp 1502 2025 2025
intro 5160
intro 5161
mp 1513 2025 5162
intro 5163
dne 5164
mp 780 5165 2025
spec 3 1 2025
= 475 13
= 378 1
* 0 5
spec 49 5 2025
= 378 3786
subst 5172 17 0 2025 3881
subst 5169 5170 0 5171 5173
refl 818
law 5175
subst 5168 69 0 5174 5176
subst 5159 2 1 5167 5177
subst 5159 1 127 5166 5178
mp 819 2025 5179
intro 5180
mp 1760 5158 5181
intro 5182
dne 5183
intro 5184
intro 5185
gen 5186
gen 5187
gen 5188
gen 5189
mp 1700 5128 5190
intro 5191
mp 795 2025 2025
intro 5193
intro 5194
mp 797 2025 5195
intro 5196
dne 5197
mp 523 5198 2025
= 475 142
imp 5200 89
imp 1097 5201
imp 5202 89
= 1716 394
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
imp 1097 5208
imp 5209 89
imp 750 5205
imp 5211 89
+ 4372 1
= 5213 542
imp 5214 89
imp 2397 5215
imp 5216 89
= 127 1
imp 1714 89
imp 5218 5219
+ 751 5
= 5221 394
imp 5222 89
imp 541 5223
imp 5224 89
+ 4372 17
= 5226 542
imp 5227 89
imp 895 5228
imp 5229 89
+ 1586 1
= 5231 542
imp 5232 89
imp 2397 5233
imp 5234 89
imp 2522 769
imp 5236 89
imp 5235 5237
imp 5230 5238
* 542 394
+ 5240 127
= 5241 549
imp 5242 89
imp 3086 5243
imp 5244 89
= 7 549
imp 5246 89
all 5247
imp 5248 89
+ 4219 1
= 5250 549
imp 5251 89
imp 5249 5252
imp 5253 89
= 394 5
imp 5218 89
imp 5255 5256
imp 5257 89
imp 5254 5258
imp 5245 5259
all 5260
= 695 720
imp 5262 89
all 5263
imp 5264 89
* 549 542
+ 5266 17
= 5267 720
imp 5268 89
imp 5265 5269
imp 5270 89
= 7 720
imp 5272 89
all 5273
imp 5274 89
+ 4927 1
= 5276 720
imp 5277 89
imp 5275 5278
imp 5279 89
= 542 5
imp 5281 769
imp 5282 89
imp 5280 5283
imp 5271 5284
all 5285
all 5286
= 695 896
imp 5288 89
all 5289
imp 5290 89
* 720 127
+ 5292 17
= 5293 896
imp 5294 89
imp 5291 5295
imp 5296 89
= 7 896
imp 5298 89
all 5299
imp 5300 89
+ 4948 1
= 5302 896
imp 5303 89
imp 5301 5304
imp 5305 89
imp 5306 771
imp 5297 5307
all 5308
all 5309
all 5310
= 752 903
imp 5312 89
imp 750 5313
imp 5314 89
= 762 903
imp 5316 89
imp 760 5317
imp 5318 89
imp 5319 771
imp 5315 5320
all 5321
all 5322
all 5323
all 5324
spec 778 394 2025
spec 5325 142 5326
spec 5311 127 5327
spec 5287 5 5328
spec 5261 1 5329
spec 5239 17 5330
mp 5225 5331 2025
mp 5212 5332 2025
mp 1714 2025 2025
intro 5334
intro 5335
mp 5220 5333 5336
intro 5337
dne 5338
subst 5217 5 17 5339 2025
intro 5340
mp 750 2025 2025
mp 5204 5342 2025
intro 5343
mp 5212 5341 5344
mp 756 2025 5345
intro 5346
gen 5347
mp 5206 2025 5348
intro 5349
dne 5350
intro 5351
mp 5207 2025 2025
intro 5353
intro 5354
mp 5209 2025 5355
intro 5356
dne 5357
mp 5207 5352 5358
intro 5359
mp 1097 2025 2025
intro 5361
intro 5362
mp 5209 2025 5363
intro 5364
dne 5365
mp 1097 5360 5366
intro 5367
imp 1713 4759
imp 389 5210
imp 5370 89
imp 5369 5371
mp 5370 2025 2025
intro 5373
intro 5374
mp 5372 2025 5375
intro 5376
dne 5377
mp 389 5378 2025
mp 5210 5368 5379
intro 5380
mp 788 2025 2025
intro 5382
intro 5383
mp 790 2025 5384
intro 5385
dne 5386
mp 788 5381 5387
intro 5388
mp 786 2025 2025
intro 5390
intro 5391
mp 790 2025 5392
intro 5393
dne 5394
mp 786 5389 5395
intro 5396
mp 791 5397 2025
mp 5203 2025 5398
intro 5399
gen 5400
mp 793 5199 5401
intro 5402
dne 5403
intro 5404
intro 5405
intro 5406
gen 5407
gen 5408
gen 5409
gen 5410
mp 1694 5192 5411
intro 5412
= 818 142
imp 5414 89
imp 453 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 259 5423
spec 1499 5 2025
spec 5424 1 5425
spec 4700 1 4701
spec 112 1 2025
mp 112 5427 5428
subst 206 0 1 2025 4706
mp 206 2025 5430
intro 5431
mp 2507 5429 5432
mp 259 5426 5433
imp 5021 89
imp 1713 206
imp 766 89
all 5437
imp 5438 89
imp 389 5439
imp 5440 89
imp 5436 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
spec 5444 5 2025
imp 791 2372
imp 766 2410
all 5449
imp 5138 2438
all 5451
all 5452
spec 826 127 2025
spec 5453 17 5454
spec 5450 5 5455
spec 5448 1 5456
mp 822 5457 2025
mp 798 5447 5458
intro 5459
mp 5446 2025 5460
intro 5461
gen 5462
mp 1493 2025 5463
intro 5464
dne 5465
mp 5435 2025 5466
intro 5467
gen 5468
mp 1496 5434 5469
intro 5470
dne 5471
mp 1685 2025 5472
intro 5473
= 0 0
imp 206 5475
* 5 0
+ 5477 1
= 5478 17
imp 5479 89
imp 409 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
imp 259 5485
imp 5486 89
imp 5476 5487
imp 5488 89
spec 1683 0 2025
intro 4706
mp 5476 2025 5491
spec 2508 1 2509
mp 259 5493 2025
subst 1205 1 0 2025 2088
mp 2506 5494 5495
intro 5496
dne 5497
intro 5498
mp 5486 5492 5499
intro 5500
mp 5489 5490 5501
intro 5502
mp 1685 2025 5503
intro 5504
mp 207 5474 5505
intro 5506
dne 5507
gen 5508
gen 5509
mp 1687 5413 5510
intro 5511
+ 127 69
+ 0 70
= 5513 5514
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
spec 1584 1 2025
spec 1583 5 5522
+ 142 69
= 5524 5514
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
+ 142 70
= 5513 5532
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
+ 142 163
+ 394 268
= 5540 5541
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
+ 394 163
+ 17 268
= 5549 5550
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
= 5540 5550
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
imp 5557 5564
imp 5548 5565
+ 394 761
= 5567 1630
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
= 5567 1621
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 1628 5581
imp 5574 5582
all 5583
spec 1617 1 2025
spec 1616 5 5585
spec 5584 17 5586
spec 5566 0 5587
+ 127 70
= 5524 5589
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
= 1574 5541
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 5557 5603
spec 1640 1 2025
spec 1639 17 5605
spec 5604 5 5606
= 70 394
imp 5608 89
all 5609
imp 5610 89
+ 394 4219
+ 17 3005
= 5612 5613
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5620 5557
imp 5611 5621
= 268 542
imp 5623 89
all 5624
imp 5625 89
+ 127 4927
+ 17 3049
= 5627 5628
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 5635 1628
imp 5626 5636
all 5637
spec 1650 1 2025
spec 1649 127 5639
spec 5638 17 5640
spec 5622 5 5641
mp 1660 2025 2025
intro 5643
intro 5644
mp 1662 2025 5645
intro 5646
dne 5647
mp 527 2025 2025
intro 5649
intro 5650
mp 1659 5648 5651
intro 5652
dne 5653
mp 527 5642 5654
mp 1596 5655 2025
mp 5596 5607 5656
mp 5539 5588 5657
spec 1653 1 2025
spec 1652 17 5659
mp 446 2025 2025
intro 5661
intro 5662
mp 1662 2025 5663
intro 5664
dne 5665
mp 446 5660 5666
mp 5531 5658 5667
mp 5521 5523 5668
mp 298 2025 5669
mp 527 2025 5654
imp 1777 446
imp 398 5672
all 5673
imp 5674 89
imp 5611 5675
imp 5676 89
imp 5677 89
imp 4007 5678
mp 5677 2025 2025
intro 5680
intro 5681
mp 5679 2025 5682
intro 5683
dne 5684
mp 5674 2025 2025
intro 5686
intro 5687
mp 5676 5685 5688
intro 5689
dne 5690
spec 5673 1 5691
+ 394 69
= 5693 5514
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
spec 1583 127 5522
= 5693 5532
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
+ 542 163
= 5709 5541
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
= 5709 5550
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 5557 5723
imp 5716 5724
+ 549 761
= 5726 1630
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
= 5726 1621
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 1628 5740
imp 5733 5741
all 5742
spec 1616 127 5585
spec 5743 17 5744
spec 5725 0 5745
+ 394 70
= 5524 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
spec 5604 127 5606
= 70 542
imp 5756 89
all 5757
imp 5758 89
= 4928 5628
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5766 5557
imp 5759 5767
= 268 549
imp 5769 89
all 5770
imp 5771 89
+ 127 4948
+ 17 3192
= 5773 5774
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 5781 1628
imp 5772 5782
all 5783
spec 1649 142 5639
spec 5784 17 5785
spec 5768 127 5786
mp 398 5787 2025
+ 142 3005
= 5612 5789
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
+ 542 4927
= 5797 5628
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
+ 17 4927
+ 542 3049
= 5805 5806
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5804 5813
+ 17 4948
= 5815 4950
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5781 5822
all 5823
spec 1640 142 2025
spec 5824 127 5825
spec 5814 17 5826
mp 5796 5827 2025
mp 4924 5788 5828
mp 5754 5755 5829
mp 5708 5746 5830
mp 446 5660 2025
mp 5531 5831 5832
mp 5700 5701 5833
mp 527 5692 5834
mp 398 5835 2025
intro 5836
intro 5837
gen 5838
mp 1665 5671 5839
intro 5840
mp 1668 5670 5841
intro 5842
intro 5843
intro 5844
gen 5845
gen 5846
gen 5847
gen 5848
mp 1677 5512 5849
intro 5850
+ 0 1620
= 1619 5852
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
+ 17 5044
= 5860 1575
imp 5861 89
all 5862
imp 5863 89
spec 5857 0 2025
+ 5 5037
= 5866 5514
spec 5862 1 2025
= 5860 1
= 163 1
+ 0 163
= 1 5871
= 5871 1
+ 0 3786
spec 3 3786 2025
= 5871 2
refl 5514
law 5877
subst 5876 70 3786 3993 5878
subst 5873 5874 3786 5875 5879
subst 5872 5514 3786 5880 5878
subst 5870 3786 5514 5881 3993
subst 3992 70 5 2025 3995
subst 768 70 5514 5882 5883
+ 5 0
add0 5
law 5886
= 5860 25
refl 5866
law 5889
subst 5888 5037 0 5052 5890
subst 5869 5885 5 5887 5891
subst 5869 5 5514 5884 5892
mp 5867 5868 5893
intro 5894
mp 5864 5865 5895
intro 5896
mp 5859 2025 5897
intro 5898
gen 5899
mp 943 2025 5900
intro 5901
dne 5902
intro 5903
gen 5904
gen 5905
mp 1654 5851 5906
intro 5907
+ 127 3005
= 4916 5909
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
+ 142 3049
= 4928 5917
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
+ 542 4948
+ 394 3192
= 5925 5926
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
* 549 378
+ 394 5934
= 5935 5917
imp 5936 89
all 5937
imp 5938 89
spec 5931 69 2025
* 542 69
+ 142 5941
* 542 70
+ 127 5943
= 5942 5944
spec 5937 70 2025
= 5935 1
* 4217 5
+ 142 5948
* 549 127
* 5950 17
+ 394 5951
= 5952 1
+ 394 4217
= 5954 1
= 4916 1
+ 127 4218
* 5950 5
+ 142 5958
= 5959 1
* 17 542
* 1 5961
+ 5962 127
* 549 163
+ 142 5964
= 1 5965
= 5965 1
+ 127 5962
+ 1 142
= 143 5969
spec 15 127 2025
spec 5970 5962 5971
= 5965 143
= 5964 1
* 542 3786
* 549 2531
= 5976 1
* 1 4217
* 5 5950
= 5979 59
* 1 549
= 3049 5981
spec 66 542 2025
spec 5982 17 5983
refl 5978
law 5985
subst 5980 4217 5961 5984 5986
* 1 542
* 5988 17
* 5 549
* 5990 1
* 5 3049
= 5991 5992
spec 85 542 4493
spec 5993 17 5994
* 3005 17
* 4927 127
= 5997 3871
spec 5982 1 5983
refl 5996
law 6000
subst 5998 3005 5988 5999 6001
= 1 5997
* 4927 1
* 549 59
= 6004 6005
* 4948 1
* 720 59
= 6007 6008
all 6009
spec 86 542 2025
spec 6010 1 6011
spec 6006 17 6012
subst 6003 5996 5975 6013 6001
subst 5977 5996 5989 6002 6014
subst 5977 5989 5978 5995 6015
subst 5977 5978 5962 5987 6016
= 5964 3049
refl 5943
law 6019
subst 6018 70 3786 3993 6020
subst 5974 5975 5962 6017 6021
refl 5944
law 6023
subst 5973 5943 5962 6022 6024
subst 5967 5968 5963 5972 6025
subst 5966 5944 5963 6026 6024
= 5959 143
= 5958 1
* 5961 1
* 127 549
* 6031 5
= 6032 1
* 17 5988
* 127 5990
= 6035 1
* 3786 542
spec 4522 542 4523
* 70 542
* 163 549
= 6040 5981
refl 6039
law 6042
subst 6041 70 3786 3993 6043
= 1 6040
spec 4394 542 4533
subst 6045 6039 6034 6046 6043
subst 6036 6039 6037 6044 6047
subst 6036 6037 5962 6038 6048
* 17 3005
* 127 4927
= 6051 268
refl 6050
law 6053
subst 6052 3005 5988 5999 6054
* 6031 1
* 127 3049
= 6056 6057
spec 4531 542 4532
spec 6058 1 6059
subst 6033 6050 6034 6055 6060
subst 6033 6034 5962 6049 6061
= 5958 64
refl 4218
law 6064
subst 6063 4217 5961 5984 6065
subst 6029 6030 5962 6062 6066
refl 5957
law 6068
subst 6028 4218 5962 6067 6069
subst 5960 5968 5963 5972 6070
subst 5960 5963 5944 6027 6071
+ 142 64
= 4916 6073
= 1 5950
refl 4217
law 6076
subst 6075 4217 394 2025 6077
refl 1589
law 6079
subst 6074 394 4217 6078 6080
subst 5956 5957 5944 6072 6081
subst 5955 1589 5944 6082 2025
+ 394 3786
= 5952 6084
refl 5949
law 6086
subst 6085 4217 394 2025 6087
subst 5953 1587 5944 6083 6088
* 5 5961
+ 6090 142
= 1 5952
+ 142 6090
+ 1 394
= 3091 6094
spec 15 142 2025
spec 6095 6090 6096
= 5952 3091
= 5951 1
* 5961 5
* 6031 17
= 6101 1
* 5 542
* 17 6103
* 17 549
* 127 6105
= 6106 1
* 1069 542
= 4515 4538
spec 4395 17 4396
spec 6109 542 6110
* 69 542
* 378 549
= 6113 5981
refl 6112
law 6115
subst 6114 69 1069 3874 6116
= 1 6113
= 1751 4471
spec 4531 5 4532
spec 6119 542 6120
subst 6118 6112 6104 6121 6116
subst 6107 6112 6108 6117 6122
subst 6107 6108 6090 6111 6123
* 17 4219
* 549 17
* 127 6126
= 6127 268
spec 5982 5 5983
refl 6125
law 6130
subst 6128 4219 6103 6129 6131
spec 6058 5 6059
subst 6102 6125 6104 6132 6133
subst 6102 6104 6090 6124 6134
= 5951 3786
refl 5948
law 6137
subst 6136 4217 5961 5984 6138
subst 6099 6100 6090 6135 6139
subst 6098 5948 6090 6140 6087
subst 5953 6093 6091 6097 6141
subst 6092 5949 6091 6142 6087
= 5935 3091
= 5934 1
* 542 1069
* 549 929
= 6147 1
* 5 4217
* 17 5950
= 6150 70
refl 6149
law 6152
subst 6151 4217 5961 5984 6153
* 6103 17
* 6105 1
* 17 3049
= 6156 6157
spec 4395 542 4396
spec 6158 17 6159
* 4219 17
* 6126 127
= 6162 3871
refl 6161
law 6164
subst 6163 4219 6103 6129 6165
= 1 6162
* 6126 1
* 549 70
= 6168 6169
spec 6010 5 6011
spec 6170 17 6171
subst 6167 6161 6146 6172 6165
subst 6148 6161 6155 6166 6173
subst 6148 6155 6149 6160 6174
subst 6148 6149 6090 6154 6175
= 5934 3049
refl 5941
law 6178
subst 6177 69 1069 3874 6179
subst 6145 6146 6090 6176 6180
refl 5942
law 6182
subst 6144 5941 6090 6181 6183
subst 5947 6093 6091 6097 6184
subst 5947 6091 5949 6143 6185
subst 5947 5949 5944 6089 6186
mp 5945 5946 6187
intro 6188
mp 5939 5940 6189
intro 6190
mp 5933 2025 6191
intro 6192
gen 6193
mp 1592 2025 6194
intro 6195
dne 6196
mp 5924 2025 6197
intro 6198
gen 6199
mp 1595 2025 6200
intro 6201
dne 6202
mp 5916 2025 6203
intro 6204
gen 6205
mp 1644 2025 6206
intro 6207
dne 6208
intro 6209
intro 6210
gen 6211
gen 6212
gen 6213
gen 6214
mp 1651 5908 6215
intro 6216
spec 4922 1 2025
= 1621 1619
spec 4910 5 2025
+ 142 2398
= 1 6221
refl 1619
law 6223
subst 6222 1619 1621 2025 6224
mp 6219 6220 6225
intro 6226
mp 4912 6218 6227
intro 6228
mp 4924 2025 6229
intro 6230
gen 6231
mp 1624 2025 6232
intro 6233
dne 6234
mp 4915 2025 6235
intro 6236
gen 6237
mp 1627 2025 6238
intro 6239
dne 6240
intro 6241
gen 6242
gen 6243
gen 6244
mp 1641 6217 6245
intro 6246
= 5612 5909
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
= 5797 5917
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
+ 549 4948
= 6262 5926
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
* 896 5
+ 720 6270
* 896 1
+ 542 6272
= 6271 6273
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
* 720 148
+ 549 6281
= 6282 5926
imp 6283 89
all 6284
imp 6285 89
spec 6278 150 2025
* 549 150
+ 542 6288
* 549 25
+ 142 6290
= 6289 6291
spec 6284 25 2025
= 6282 1
+ 542 5950
+ 6295 4927
* 720 142
+ 549 6297
* 720 17
+ 6298 6299
= 6300 1
+ 394 6126
+ 6302 4927
+ 542 5292
+ 6304 6299
= 6305 1
+ 4928 6126
+ 542 6299
+ 6308 5292
= 6309 1
+ 5917 6126
+ 394 4948
+ 6312 5292
= 6313 1
+ 6105 142
+ 5981 6315
* 720 150
+ 394 6317
= 1 6318
= 6318 1
+ 5981 6105
+ 142 6321
* 5 720
* 127 720
+ 6323 6324
+ 394 6325
= 6326 1
+ 142 6105
+ 5981 6328
+ 394 6324
+ 6323 6330
+ 6323 1
= 6331 6332
spec 6095 6105 6096
refl 6329
law 6335
subst 6333 6328 6315 6334 6336
+ 394 6332
+ 6323 3091
= 6338 6339
+ 542 8
+ 5 3102
= 6341 6342
all 6343
spec 34 142 2025
spec 6344 5981 6345
spec 6340 6105 6346
subst 6327 6329 6316 6337 6347
= 6318 3091
= 6317 1
* 549 42
+ 5 127
* 720 6352
= 6353 1
+ 3049 6126
+ 4948 5292
= 6356 1
+ 5981 6126
+ 6323 5292
= 6359 6332
* 1 720
= 3192 6361
spec 66 549 2025
spec 6362 17 6363
refl 6358
law 6365
subst 6360 6126 6105 6364 6366
+ 1 5292
= 6356 6368
spec 6362 1 6363
refl 6355
law 6371
subst 6369 3049 5981 6370 6372
subst 6357 6358 6321 6367 6373
* 720 8
+ 4948 3192
= 6375 6376
* 896 8
+ 6270 6272
= 6378 6379
all 6380
spec 74 549 2025
spec 6381 1 6382
spec 6377 17 6383
subst 6354 6355 6321 6374 6384
= 6317 3192
spec 2170 1 2171
refl 6290
law 6388
subst 6386 25 42 6387 6389
subst 6350 6351 6321 6385 6390
refl 6291
law 6392
subst 6349 6290 6321 6391 6393
subst 6320 6322 6316 6348 6394
subst 6319 6291 6316 6395 6393
+ 5981 142
+ 6397 6105
+ 6323 394
+ 6399 6324
= 6400 1
+ 6399 1
= 6402 6339
* 17 896
+ 6404 5
+ 6405 1
+ 6404 8
= 6406 6407
all 6408
spec 23 5981 2025
spec 6409 142 6410
spec 6403 6105 6411
subst 6401 6329 6316 6337 6412
+ 6397 6126
+ 6399 5292
= 6415 6402
refl 6414
law 6417
subst 6416 6126 6105 6364 6418
= 6313 6368
= 6312 1
+ 142 5981
spec 6095 5981 6096
= 6312 3091
refl 5917
law 6425
subst 6424 3049 5981 6370 6426
subst 6421 6422 6397 6423 6427
refl 6311
law 6429
subst 6420 5917 6397 6428 6430
subst 6314 6414 6398 6419 6431
subst 6314 6398 6316 6413 6432
subst 6314 6316 6291 6396 6433
= 6309 6368
refl 6307
law 6436
subst 6435 4928 5917 2025 6437
subst 6310 6311 6291 6434 6438
+ 6105 394
+ 5990 6440
= 1 6309
+ 5990 394
+ 6443 6105
* 17 720
+ 6445 542
+ 6446 6324
= 6447 1
+ 394 6105
+ 5990 6449
+ 542 6324
+ 6445 6451
+ 6445 1
= 6452 6453
+ 1 542
= 3102 6455
spec 15 394 2025
spec 6456 6105 6457
refl 6450
law 6459
subst 6454 6449 6440 6458 6460
+ 6446 1
+ 6445 3102
= 6462 6463
* 127 896
+ 6465 5
+ 6466 1
+ 6465 8
= 6467 6468
all 6469
spec 23 5990 2025
spec 6470 394 6471
spec 6464 6105 6472
subst 6448 6450 6441 6461 6473
+ 6443 6126
+ 6446 5292
= 6476 6462
refl 6475
law 6478
subst 6477 6126 6105 6364 6479
= 6308 1
+ 394 5990
spec 6456 5990 6457
= 6308 3102
spec 6362 5 6363
refl 4928
law 6486
subst 6484 4927 5990 6485 6487
subst 6481 6482 6443 6483 6488
subst 6435 4928 6443 6489 6437
subst 6310 6475 6444 6480 6490
subst 6310 6444 6441 6474 6491
subst 6442 6307 6441 6492 6437
+ 6440 5990
+ 6324 542
+ 6495 6445
= 6496 1
+ 6105 6443
+ 6324 6453
+ 6324 1
+ 6445 6500
= 6499 6501
* 142 896
+ 6503 8
+ 6503 1
+ 5 6505
= 6504 6506
all 6507
spec 34 6105 2025
spec 6508 5990 6509
spec 6502 394 6510
+ 6105 6482
+ 542 6445
+ 6324 6513
= 6514 6500
refl 6512
law 6516
subst 6515 6482 6443 6483 6517
+ 6495 1
+ 6324 3102
= 6519 6520
+ 6503 5
+ 6522 1
= 6523 6504
all 6524
spec 23 6105 2025
spec 6525 394 6526
spec 6521 5990 6527
subst 6497 6512 6498 6518 6528
subst 6497 6498 6441 6511 6529
+ 6440 4927
+ 6495 6299
= 6532 6519
refl 6531
law 6534
subst 6533 4927 5990 6485 6535
+ 1 6299
= 6305 6537
= 6304 1
= 6304 3102
refl 6302
law 6541
subst 6540 6126 6105 6364 6542
subst 6539 6449 6440 6458 6543
refl 6303
law 6545
subst 6538 6302 6440 6544 6546
subst 6306 6531 6494 6536 6547
subst 6306 6494 6441 6530 6548
subst 6306 6441 6307 6493 6549
subst 6306 6307 6291 6439 6550
= 6300 6537
refl 6296
law 6553
subst 6552 6295 6302 2025 6554
subst 6301 6303 6291 6551 6555
+ 6031 542
+ 5990 6557
= 1 6300
+ 6557 5990
* 142 720
+ 6561 549
+ 6562 6445
= 6563 1
+ 5990 542
+ 6031 6565
+ 6561 6453
+ 6561 1
+ 6445 6568
= 6567 6569
* 394 896
+ 6571 8
+ 6571 1
+ 5 6573
= 6572 6574
all 6575
spec 34 6031 2025
spec 6576 5990 6577
spec 6570 542 6578
+ 542 5990
+ 6031 6580
+ 549 6445
+ 6561 6582
= 6583 6568
+ 549 1
+ 1 549
= 6585 6586
spec 15 542 2025
spec 6587 5990 6588
refl 6581
law 6590
subst 6584 6580 6565 6589 6591
+ 6562 1
+ 6561 6585
= 6593 6594
+ 6571 5
+ 6596 1
= 6597 6572
all 6598
spec 23 6031 2025
spec 6599 542 6600
spec 6595 5990 6601
subst 6564 6581 6566 6592 6602
subst 6564 6566 6558 6579 6603
+ 6557 4927
+ 6562 6299
= 6606 6593
refl 6605
law 6608
subst 6607 4927 5990 6485 6609
= 6298 1
+ 542 6031
spec 6587 6031 6588
= 6298 6585
spec 6362 127 6363
refl 6295
law 6616
subst 6614 5950 6031 6615 6617
subst 6611 6612 6557 6613 6618
subst 6552 6295 6557 6619 6554
subst 6301 6605 6560 6610 6620
subst 6301 6560 6558 6604 6621
subst 6559 6296 6558 6622 6554
+ 5990 6031
+ 542 6624
+ 6445 6561
+ 549 6626
= 6627 1
+ 5990 6612
+ 549 6561
+ 6445 6630
= 6631 6453
refl 6629
law 6633
subst 6632 6612 6557 6613 6634
+ 549 6453
+ 6445 6585
= 6636 6637
+ 720 8
+ 720 1
+ 5 6640
= 6639 6641
all 6642
spec 34 542 2025
spec 6643 5990 6644
spec 6638 6031 6645
subst 6628 6629 6558 6635 6646
= 6282 6585
= 6281 1
* 549 6352
+ 17 142
* 720 6651
= 6652 1
+ 4927 5950
+ 6299 6297
= 6655 1
+ 5990 5950
+ 6445 6297
= 6658 6453
refl 6657
law 6660
subst 6659 5950 6031 6615 6661
+ 1 6297
= 6655 6663
refl 6654
law 6665
subst 6664 4927 5990 6485 6666
subst 6656 6657 6624 6662 6667
* 720 25
+ 6299 3192
= 6669 6670
spec 6381 5 6382
spec 6671 127 6672
subst 6653 6654 6624 6668 6673
= 6281 3192
spec 5970 5 5971
refl 6288
law 6677
subst 6675 150 6352 6676 6678
subst 6649 6650 6624 6674 6679
refl 6289
law 6681
subst 6648 6288 6624 6680 6682
subst 6294 6625 6558 6647 6683
subst 6294 6558 6296 6623 6684
subst 6294 6296 6291 6556 6685
mp 6292 6293 6686
intro 6687
mp 6286 6287 6688
intro 6689
mp 6280 2025 6690
intro 6691
gen 6692
mp 5920 2025 6693
intro 6694
dne 6695
mp 6269 2025 6696
intro 6697
gen 6698
mp 5923 2025 6699
intro 6700
dne 6701
mp 6261 2025 6702
intro 6703
gen 6704
mp 1592 2025 6705
intro 6706
dne 6707
mp 6254 2025 6708
intro 6709
gen 6710
mp 1595 2025 6711
intro 6712
dne 6713
intro 6714
intro 6715
gen 6716
gen 6717
gen 6718
gen 6719
mp 1618 6247 6720
intro 6721
+ 127 161
= 1620 6723
imp 6724 89
all 6725
imp 6726 89
= 1620 161
imp 6728 89
all 6729
imp 6730 89
+ 142 5
= 1588 6732
imp 6733 89
all 6734
imp 6735 89
= 1588 142
imp 6737 89
all 6738
imp 6739 89
imp 6736 6740
imp 4154 6741
= 3005 18
imp 6743 89
all 6744
imp 6745 89
imp 6746 3018
imp 3009 6747
all 6748
spec 1572 127 2025
spec 6749 17 6750
spec 6742 163 6751
= 163 163
spec 6729 5 2025
refl 163
law 6755
mp 6753 6754 6756
intro 6757
mp 6731 6752 6758
= 268 1574
spec 6725 1 2025
= 761 1
= 1 6723
refl 1574
law 6764
subst 6763 1574 1575 2025 6765
+ 0 761
= 1 6767
= 6767 1
+ 0 3871
spec 3 3871 2025
= 6767 2
refl 1575
law 6773
subst 6772 268 3871 4499 6774
subst 6769 6770 3871 6771 6775
subst 6768 1575 3871 6776 6774
subst 6762 3871 1575 6777 4499
subst 6762 1575 1574 6766 6778
mp 6760 6761 6779
intro 6780
mp 6727 6759 6781
mp 1645 2025 6782
intro 6783
gen 6784
mp 1578 2025 6785
intro 6786
dne 6787
mp 272 2025 6788
intro 6789
gen 6790
mp 1581 2025 6791
intro 6792
dne 6793
intro 6794
gen 6795
gen 6796
mp 1585 6722 6797
intro 6798
+ 5 17
= 268 6800
imp 6801 89
all 6802
imp 6803 89
= 1620 18
imp 6805 89
all 6806
imp 6807 89
imp 6808 2577
imp 3794 6809
= 1588 18
imp 6811 89
all 6812
imp 6813 89
imp 6814 4154
imp 3803 6815
all 6816
spec 1567 17 2025
spec 6817 1 6818
spec 6810 5 6819
mp 1154 6820 2025
spec 5103 1 5104
subst 2577 8 13 6822 2025
mp 6804 6821 6823
intro 6824
intro 6825
gen 6826
gen 6827
gen 6828
mp 1573 6799 6829
intro 6830
+ 127 17
= 1620 6832
imp 6833 89
all 6834
= 1588 127
imp 6836 89
all 6837
imp 6838 89
+ 142 127
+ 6840 1
= 6841 142
imp 6842 89
all 6843
imp 6844 89
spec 102 142 2025
subst 3009 0 17 2512 6846
intro 6847
= 128 0
imp 6849 89
all 6850
imp 6851 89
spec 1480 17 2025
+ 127 142
+ 6854 1
+ 0 142
= 6855 6856
imp 6857 89
all 6858
imp 6859 89
+ 6732 1
+ 0 5
= 6861 6862
imp 6863 89
all 6864
imp 6865 89
= 143 0
imp 6867 89
all 6868
imp 6869 89
imp 6866 6870
+ 505 1
= 6872 18
imp 6873 89
all 6874
imp 6875 89
= 3091 17
imp 6877 89
all 6878
imp 6879 89
imp 6876 6880
all 6881
spec 181 17 2025
spec 6882 0 6883
spec 6871 127 6884
= 6841 6856
imp 6886 89
all 6887
imp 6888 89
= 6855 6840
imp 6890 89
all 6891
imp 6892 89
+ 142 394
+ 6894 1
+ 394 142
= 6895 6896
imp 6897 89
all 6898
imp 6899 89
+ 6896 1
= 6901 5
imp 6902 89
all 6903
imp 6904 89
= 6895 5
imp 6906 89
all 6907
imp 6908 89
imp 6905 6909
imp 6900 6910
+ 0 127
+ 394 542
+ 6913 1
= 6914 17
imp 6915 89
all 6916
imp 6917 89
= 6914 5
imp 6919 89
all 6920
imp 6921 89
imp 123 6922
imp 6918 6923
all 6924
+ 17 127
spec 140 6926 2025
spec 6925 6832 6927
spec 6911 6912 6928
= 6926 6832
= 6854 1
imp 6931 6909
spec 125 6926 2025
spec 6932 6832 6933
= 1 6840
spec 5970 17 5971
refl 6832
law 6937
subst 6935 6832 6926 6936 6938
mp 6930 6934 6939
mp 6893 6929 6940
= 143 6856
imp 6942 89
all 6943
imp 6944 89
= 6901 394
imp 6946 89
all 6947
imp 6948 89
imp 3099 6905
imp 6949 6950
+ 542 394
+ 6952 1
= 6953 17
imp 6954 89
all 6955
imp 6956 89
= 6953 5
imp 6958 89
all 6959
imp 6960 89
imp 123 6961
imp 6957 6962
all 6963
spec 140 6832 2025
spec 6964 127 6965
spec 6951 6912 6966
mp 6845 6967 2025
= 127 6912
= 142 1
imp 6970 3099
spec 125 127 2025
spec 6971 6912 6972
= 1 6856
spec 3 127 2025
refl 6912
law 6976
subst 6974 6912 127 6975 6977
mp 6969 6973 6978
mp 6945 6968 6979
mp 6889 6941 6980
mp 6860 6885 6981
mp 6852 6853 6982
mp 780 6848 6983
intro 6984
= 5231 142
imp 6986 89
all 6987
imp 6988 89
= 6841 1586
imp 6990 89
all 6991
imp 6992 89
= 6901 4217
imp 6994 89
all 6995
imp 6996 89
+ 4217 1
= 6998 5
imp 6999 89
all 7000
imp 7001 89
imp 7002 6905
imp 6997 7003
spec 6964 1620 6965
spec 7004 127 7005
= 6832 1620
= 6840 1
imp 7008 6905
spec 125 6832 2025
spec 7009 1620 7010
= 1 1586
refl 1620
law 7013
subst 7012 1620 6832 2025 7014
mp 7007 7011 7015
mp 6993 7006 7016
= 2399 142
imp 7018 89
all 7019
imp 7020 89
= 5231 2398
imp 7022 89
all 7023
imp 7024 89
* 542 127
= 6998 7026
imp 7027 89
all 7028
imp 7029 89
+ 7026 1
= 7031 5
imp 7032 89
all 7033
imp 7034 89
imp 7035 7002
imp 7030 7036
+ 5950 1
= 7038 17
imp 7039 89
all 7040
imp 7041 89
= 7038 5
imp 7043 89
all 7044
imp 7045 89
imp 123 7046
imp 7042 7047
all 7048
spec 140 1620 2025
spec 7049 761 7050
spec 7037 127 7051
= 3091 394
imp 7053 89
all 7054
imp 7055 89
= 3102 542
imp 7057 89
all 7058
imp 7059 89
= 6998 4219
imp 7061 89
all 7062
imp 7063 89
imp 123 7064
imp 7060 7065
= 6585 549
imp 7067 89
all 7068
imp 7069 89
+ 6126 1
= 7071 4927
imp 7072 89
all 7073
imp 7074 89
imp 123 7075
imp 7070 7076
all 7077
= 6640 127
imp 7079 89
all 7080
imp 7081 89
+ 6299 1
= 7083 163
imp 7084 89
all 7085
imp 7086 89
imp 123 7087
imp 7082 7088
all 7089
all 7090
spec 172 142 2025
spec 7091 142 7092
spec 7078 1 7093
spec 7066 5 7094
spec 107 142 2025
mp 7056 7095 7096
imp 302 294
spec 221 5 2025
spec 7098 1 7099
mp 215 7100 2025
mp 219 7097 7101
mp 7025 7052 7102
= 761 127
= 2398 1
imp 7105 7035
spec 125 761 2025
spec 7106 127 7107
mp 7104 7108 2025
mp 7021 7103 7109
mp 6989 7017 7110
mp 6845 6985 7111
mp 6839 2025 7112
intro 7113
= 3005 142
imp 7115 89
all 7116
imp 7117 89
spec 7116 1 2025
= 4908 6840
+ 1 4219
= 7121 5969
= 4219 142
imp 7122 7123
+ 1 6126
= 7125 13
= 6126 5
imp 7126 7127
all 7128
spec 46 1588 2025
spec 7129 127 7130
spec 7124 142 7131
= 5612 1
+ 2398 1588
+ 7026 4219
= 7135 1
* 394 25
* 542 150
= 7138 1
= 7138 3005
refl 7137
law 7141
subst 7140 25 5 2025 7142
subst 7139 1586 6840 2025 7143
= 1 7138
* 542 128
+ 7026 3005
= 7146 7147
* 549 8
+ 4927 3049
= 7149 7150
all 7151
spec 74 394 2025
spec 7152 17 7153
spec 7148 1 7154
subst 7145 7137 7134 7155 7142
subst 7136 7137 6840 7144 7156
= 5612 7121
= 1 7026
refl 2398
law 7160
subst 7159 2398 142 2025 7161
refl 4908
law 7163
subst 7158 142 2398 7162 7164
subst 7133 7134 6840 7157 7165
mp 7120 7132 7166
mp 6836 7119 7167
intro 7168
mp 7118 2025 7169
intro 7170
gen 7171
mp 122 2025 7172
intro 7173
dne 7174
mp 6839 2025 7175
intro 7176
mp 215 7114 7177
intro 7178
dne 7179
mp 6839 2025 7180
intro 7181
gen 7182
mp 6835 2025 7183
intro 7184
dne 7185
mp 3794 2025 7186
intro 7187
gen 7188
mp 271 2025 7189
intro 7190
dne 7191
intro 7192
intro 7193
gen 7194
gen 7195
gen 7196
mp 1568 6831 7197
intro 7198
mp 1543 2025 2025
intro 7200
intro 7201
mp 1545 2025 7202
intro 7203
dne 7204
mp 298 2025 2025
intro 7206
intro 7207
mp 1542 7205 7208
intro 7209
dne 7210
mp 298 2025 7211
mp 1545 2025 5663
intro 7213
dne 7214
mp 446 2025 7215
imp 527 446
imp 398 7217
all 7218
imp 7219 89
imp 3886 7220
imp 7221 89
imp 7222 89
imp 4007 7223
mp 7222 2025 2025
intro 7225
intro 7226
mp 7224 2025 7227
intro 7228
dne 7229
mp 7219 2025 2025
intro 7231
intro 7232
mp 7221 7230 7233
intro 7234
dne 7235
spec 7218 1 7236
mp 527 7237 2025
mp 446 7238 2025
intro 7239
intro 7240
gen 7241
mp 1549 7216 7242
intro 7243
mp 1552 7212 7244
intro 7245
intro 7246
gen 7247
gen 7248
gen 7249
mp 1559 7199 7250
intro 7251
imp 2338 89
imp 2385 89
all 7254
imp 7255 89
spec 7254 1 2025
imp 791 2385
imp 766 2424
all 7259
imp 5138 2451
all 7261
all 7262
spec 1518 127 2025
spec 7263 17 7264
spec 7260 5 7265
spec 7258 1 7266
mp 822 7267 2025
mp 1514 7257 7268
intro 7269
mp 7256 2025 7270
intro 7271
gen 7272
mp 1493 2025 7273
intro 7274
dne 7275
mp 7253 2025 7276
intro 7277
gen 7278
mp 1496 5434 7279
intro 7280
dne 7281
mp 1535 2025 7282
intro 7283
= 5 5
imp 206 7285
+ 59 17
= 7287 17
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
imp 201 7292
imp 7293 89
imp 259 7294
imp 7295 89
imp 7286 7296
imp 7297 89
spec 1533 5 2025
intro 3712
mp 7286 2025 7300
mp 7295 7301 5499
intro 7302
mp 7298 7299 7303
intro 7304
mp 1535 2025 7305
intro 7306
mp 207 7284 7307
intro 7308
dne 7309
gen 7310
gen 7311
mp 1537 7252 7312
intro 7313
= 246 183
imp 7315 89
all 7316
imp 7317 89
imp 201 259
imp 7318 7319
spec 2271 208 2272
spec 7320 17 7321
imp 112 250
spec 190 0 2025
spec 7323 1 7324
mp 112 7325 5428
mp 250 7322 7326
mp 821 2025 4714
intro 7328
dne 7329
mp 453 7327 7330
mp 523 2510 7331
mp 2505 7332 2512
intro 7333
dne 7334
intro 7335
mp 1502 2025 7336
mp 453 2025 7330
spec 1505 5 2025
mp 821 2025 5153
intro 7340
dne 7341
mp 819 7339 7342
intro 7343
mp 1507 7338 7344
intro 7345
intro 7346
mp 1511 7337 7347
intro 7348
intro 7349
gen 7350
gen 7351
gen 7352
gen 7353
mp 1519 7314 7354
intro 7355
spec 367 1 2025
mp 259 7357 2025
imp 807 89
all 7359
imp 7360 89
imp 2312 89
all 7362
imp 7363 89
subst 1399 5 208 2025 3712
= 7 183
imp 7366 89
all 7367
imp 7368 89
* 183 1
+ 7370 5
= 7371 142
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
imp 7369 7376
imp 7377 89
imp 7378 89
all 7379
spec 330 1 2025
spec 329 17 7381
* 313 5
+ 7383 1
= 7384 394
imp 7385 89
imp 2905 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
all 7392
imp 7393 89
+ 598 1
= 7395 542
imp 7396 89
imp 2981 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
spec 7403 1 2025
imp 616 7373
imp 7407 89
spec 7389 5 2025
mp 616 2025 2025
mp 7372 7410 2025
intro 7411
mp 7408 7409 7412
intro 7413
mp 7391 7406 7414
intro 7415
mp 7405 2025 7416
intro 7417
gen 7418
mp 7374 2025 7419
intro 7420
dne 7421
intro 7422
mp 7375 2025 2025
intro 7424
intro 7425
mp 7377 2025 7426
intro 7427
dne 7428
mp 7375 7423 7429
intro 7430
mp 7369 2025 2025
intro 7432
intro 7433
mp 7377 2025 7434
intro 7435
dne 7436
mp 7369 7431 7437
intro 7438
mp 7378 7439 2025
mp 7394 2025 7440
intro 7441
gen 7442
mp 7380 7382 7443
intro 7444
dne 7445
subst 7364 208 5 7365 7446
mp 7361 2025 7447
intro 7448
gen 7449
mp 211 7358 7450
intro 7451
dne 7452
intro 7453
gen 7454
gen 7455
mp 1500 7356 7456
intro 7457
mp 102 2025 4328
spec 92 1 2025
mp 92 2025 7460
intro 2025
intro 7462
gen 7463
mp 1484 7461 7464
intro 7465
mp 1487 7459 7466
intro 7467
gen 7468
mp 1491 7458 7469
intro 7470
spec 229 1 2025
spec 228 0 7472
mp 1479 7473 2025
mp 112 7474 5428
intro 7475
gen 7476
mp 1481 7471 7477
intro 7478
spec 3701 1 3702
mp 1120 2025 2025
intro 7481
intro 7482
mp 1210 2025 7483
intro 7484
dne 7485
mp 1120 7480 7486
subst 1205 1 51 2025 2088
mp 3699 7487 7488
intro 7489
spec 1472 1 2025
mp 1471 7491 2025
mp 1203 7490 7492
intro 7493
intro 7494
gen 7495
mp 1476 7479 7496
intro 7497
spec 1466 1 2025
spec 1465 51 7499
mp 1471 7500 2025
mp 97 7501 4027
intro 7502
gen 7503
mp 1473 7498 7504
intro 7505
imp 294 768
imp 136 7507
spec 229 5 2025
spec 7508 1 7509
imp 207 136
imp 1154 7511
spec 1347 5 2025
spec 7512 1 7513
mp 944 7514 2025
mp 207 7515 2025
mp 123 7510 7516
spec 1347 1 2025
spec 1346 5 7518
mp 298 7519 2025
mp 1340 7520 2025
mp 219 7517 7521
mp 119 2025 7522
intro 7523
subst 119 0 5 4322 2025
intro 7525
= 48 17
imp 7527 89
all 7528
imp 7529 89
spec 1338 5 2025
subst 446 1 0 2025 2025
mp 7530 7531 7532
mp 781 7526 7533
subst 1205 1 5 7534 2088
mp 119 2025 7535
intro 7536
mp 207 7524 7537
intro 7538
dne 7539
mp 119 2025 7540
intro 7541
subst 768 0 1 5495 2025
intro 7543
spec 1338 1 2025
subst 298 5 0 2025 2025
mp 1337 7545 7546
mp 206 7544 7547
mp 119 2025 7548
intro 7549
mp 1340 7542 7550
intro 7551
dne 7552
intro 7553
intro 7554
gen 7555
gen 7556
mp 1467 7506 7557
intro 7558
spec 1453 1 2025
mp 1450 2025 2025
intro 7561
intro 7562
mp 1452 7560 7563
intro 7564
dne 7565
imp 527 89
imp 453 7567
imp 1120 7568
spec 7569 1 2025
mp 1120 7570 2025
mp 409 7571 2025
imp 1154 944
imp 3886 7573
spec 1158 1 2025
spec 1157 5 7575
spec 7574 17 7576
mp 298 7577 2025
mp 3886 7578 2025
mp 446 7572 7579
intro 7580
intro 7581
intro 7582
gen 7583
mp 1445 7481 7584
intro 7585
mp 1448 7566 7586
intro 7587
mp 1417 2025 2025
intro 7589
intro 7590
mp 1456 2025 7591
intro 7592
dne 7593
mp 1417 7588 7594
intro 7595
mp 1456 2025 7208
intro 7597
dne 7598
mp 298 7596 7599
intro 7600
mp 1457 2025 2025
intro 7602
intro 7603
mp 1459 2025 7604
intro 7605
dne 7606
mp 1457 7601 7607
intro 7608
mp 1459 2025 7483
intro 7610
dne 7611
mp 1120 7609 7612
intro 7613
mp 1460 7614 2025
intro 7615
gen 7616
gen 7617
mp 1463 7559 7618
intro 7619
mp 1120 2025 7486
spec 1225 1 2025
spec 1224 5 7622
mp 298 7623 2025
mp 1120 7624 2025
mp 409 7625 2025
mp 1405 7626 2025
intro 7627
intro 7628
intro 7629
gen 7630
mp 1445 7621 7631
intro 7632
intro 7633
mp 1449 2025 7634
spec 1359 1 2025
mp 1120 7636 2025
mp 1212 7637 2025
spec 1429 1 2025
mp 1120 7639 2025
mp 409 7640 2025
mp 298 7641 2025
intro 7642
mp 409 2025 2025
intro 7644
intro 7645
mp 1350 2025 7646
intro 7647
dne 7648
mp 409 7643 7649
intro 7650
mp 1350 2025 7483
intro 7652
dne 7653
mp 1120 7651 7654
intro 7655
mp 1351 2025 2025
intro 7657
intro 7658
mp 1353 2025 7659
intro 7660
dne 7661
mp 1351 7656 7662
intro 7663
mp 1353 2025 7208
intro 7665
dne 7666
mp 298 7664 7667
intro 7668
mp 1354 7669 2025
mp 89 2025 7670
intro 7671
gen 7672
mp 1356 7638 7673
intro 7674
dne 7675
intro 7676
dne 7677
intro 7678
mp 1445 2025 2025
intro 7680
intro 7681
mp 1447 2025 7682
intro 7683
dne 7684
mp 1445 7679 7685
intro 7686
mp 1447 2025 7483
intro 7688
dne 7689
mp 1120 7687 7690
intro 7691
mp 1448 7692 2025
intro 7693
mp 1450 7635 7694
intro 7695
gen 7696
mp 1454 7620 7697
intro 7698
mp 1427 2025 3719
spec 1224 17 7622
mp 446 7701 2025
mp 1120 7702 2025
mp 453 7703 2025
all 7569
= 695 1361
imp 7706 89
all 7707
imp 7708 89
= 592 369
imp 7710 89
all 7711
imp 7712 89
imp 398 89
imp 409 7714
imp 1120 7715
all 7716
imp 3757 89
imp 7717 7718
imp 7713 7719
imp 1120 7720
imp 2239 7721
spec 1422 17 2025
spec 7722 5 7723
mp 1861 7724 2025
mp 1221 7725 2025
mp 7709 7726 2025
mp 7705 7727 2025
mp 1867 7704 7728
intro 7729
intro 7730
intro 7731
gen 7732
mp 1430 7700 7733
intro 7734
mp 1433 3704 7735
intro 7736
intro 7737
intro 7738
intro 7739
intro 7740
gen 7741
gen 7742
mp 1442 7699 7743
intro 7744
spec 2282 1 2283
mp 2280 7746 2285
mp 1120 7747 2025
mp 259 7357 7748
imp 219 7567
imp 1120 7750
all 7751
= 592 1243
imp 7753 89
all 7754
imp 7755 89
imp 219 7714
imp 1120 7757
all 7758
imp 7759 7718
imp 7756 7760
imp 2239 7761
spec 1409 17 2025
spec 7762 1 7763
mp 1861 7764 2025
subst 7713 5 208 2025 2025
mp 1374 7765 7766
imp 786 7714
imp 1120 7768
spec 7769 1 2025
mp 1120 7770 2025
subst 1501 17 6 2025 2032
spec 190 1 2025
spec 189 5 7773
mp 219 7774 2025
subst 201 6 17 7772 7775
mp 453 7771 7776
intro 7777
intro 7778
gen 7779
mp 7752 7767 7780
mp 1867 2025 7781
intro 7782
gen 7783
mp 211 7749 7784
intro 7785
dne 7786
intro 7787
intro 7788
intro 7789
intro 7790
gen 7791
gen 7792
mp 1423 7745 7793
intro 7794
= 1249 142
imp 7796 89
all 7797
imp 7798 89
imp 7756 89
imp 7799 7800
imp 7801 89
imp 7802 123
all 7803
imp 7804 1170
imp 1120 7805
all 7806
imp 7807 89
imp 1221 7808
imp 7809 89
imp 1405 7810
imp 7810 1405
imp 7812 89
imp 7811 7813
spec 1394 5 2025
mp 7812 2025 2025
intro 7816
intro 7817
mp 7814 7815 7818
intro 7819
dne 7820
imp 294 7567
imp 1120 7822
spec 7823 1 2025
mp 1120 7824 2025
imp 3542 89
imp 7826 294
spec 1162 5 2025
spec 7827 1 7828
imp 7802 89
all 7830
spec 1289 17 2025
= 592 142
imp 7833 89
all 7834
imp 7835 89
spec 196 127 2025
* 313 313
+ 7838 1
= 7839 142
imp 7840 89
all 7841
imp 7842 89
= 592 7838
imp 7844 89
all 7845
imp 7846 89
* 591 591
= 2119 7848
imp 7849 89
all 7850
imp 7851 89
+ 7848 1
= 7853 5
imp 7854 89
all 7855
imp 7856 89
imp 7857 2127
imp 7852 7858
= 2907 17
imp 7860 89
all 7861
imp 7862 89
= 2907 5
imp 7864 89
all 7865
imp 7866 89
imp 123 7867
imp 7863 7868
all 7869
* 183 183
spec 140 313 2025
spec 7870 7871 7872
spec 7859 127 7873
mp 7847 7874 2025
= 7839 369
imp 7876 89
all 7877
imp 7878 89
= 7853 1361
imp 7880 89
all 7881
imp 7882 89
= 1362 5
imp 7884 89
all 7885
imp 7886 89
imp 7887 7857
imp 7883 7888
* 593 593
+ 7890 1
= 7891 17
imp 7892 89
all 7893
imp 7894 89
= 7891 5
imp 7896 89
all 7897
imp 7898 89
imp 123 7899
imp 7895 7900
all 7901
* 1 1
spec 140 7871 2025
spec 7902 7903 7904
spec 7889 127 7905
= 592 17
imp 7907 89
all 7908
imp 7909 89
= 7853 69
imp 7911 89
all 7912
imp 7913 89
imp 2116 7914
imp 7910 7915
= 2119 127
imp 7917 89
all 7918
imp 7919 89
* 593 17
+ 7921 1
= 7922 163
imp 7923 89
all 7924
imp 7925 89
imp 123 7926
imp 7920 7927
all 7928
= 2907 127
imp 7930 89
all 7931
imp 7932 89
* 2906 17
+ 7934 1
= 7935 163
imp 7936 89
all 7937
imp 7938 89
imp 123 7939
imp 7933 7940
all 7941
all 7942
spec 172 183 2025
spec 7943 1 7944
spec 7929 183 7945
spec 7916 1 7946
imp 136 2116
imp 1294 7948
spec 2130 5 2131
spec 7949 1 7950
mp 3538 7951 2025
= 1249 394
imp 7953 89
all 7954
imp 7955 89
= 2119 1243
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
imp 7956 7961
imp 7962 89
imp 7963 136
spec 7964 1 2025
mp 7802 7965 2025
mp 123 7952 7966
mp 3542 7947 7967
mp 3542 7968 7967
mp 7879 7906 7969
mp 7799 2025 2025
intro 7971
intro 7972
mp 7801 2025 7973
intro 7974
dne 7975
mp 7799 7970 7976
mp 7843 7875 7977
mp 7836 7837 7978
mp 89 2025 7979
intro 7980
gen 7981
mp 7831 7832 7982
intro 7983
dne 7984
intro 7985
mp 1160 7829 7986
mp 219 7825 7987
mp 446 7988 2025
intro 7989
intro 7990
intro 7991
gen 7992
mp 7807 3704 7993
intro 7994
mp 7810 7821 7995
intro 7996
intro 7997
intro 7998
gen 7999
gen 8000
mp 1410 7795 8001
intro 8002
imp 1377 89
all 8004
spec 1289 5 2025
imp 3542 1212
imp 1861 8007
imp 1154 8008
spec 1225 5 2025
spec 8009 17 8010
mp 3886 8011 2025
mp 1221 8012 2025
= 695 183
imp 8014 89
all 8015
imp 8016 89
imp 201 3542
imp 8017 8018
imp 123 2116
imp 7910 8020
all 8021
spec 140 6 2025
spec 8022 208 8023
spec 8019 17 8024
= 695 6
imp 8026 89
all 8027
imp 8028 89
imp 136 8029
spec 190 5 2025
spec 8030 1 8031
imp 7802 136
spec 8033 1 2025
mp 1377 8034 2025
mp 123 8032 8035
mp 188 8025 8036
imp 7802 786
spec 1319 17 2025
mp 1861 2025 2025
intro 8040
intro 8041
mp 1866 2025 8042
intro 8043
dne 8044
mp 1861 8039 8045
spec 8038 1 8046
mp 1377 8047 2025
mp 453 8037 8048
mp 5063 8013 8049
mp 1867 8050 2025
mp 89 2025 8051
intro 8052
gen 8053
mp 8005 8006 8054
intro 8055
dne 8056
intro 8057
intro 8058
intro 8059
gen 8060
mp 1386 7621 8061
intro 8062
intro 8063
mp 1390 2025 8064
imp 7963 123
all 8066
imp 8067 7567
imp 1120 8068
spec 8069 1 2025
imp 3700 1120
imp 259 8071
spec 225 51 2025
spec 8072 1 8073
spec 1343 1 2025
spec 1342 17 8075
= 64 17
spec 444 5 2025
subst 3279 59 17 2025 3790
mp 8077 8078 8079
intro 8080
mp 446 8076 8081
mp 523 2510 2287
mp 2505 8083 2512
intro 8084
mp 1760 8082 8085
mp 206 8086 5430
intro 8087
mp 2507 5429 8088
mp 259 8074 8089
imp 3542 769
spec 204 5 2025
spec 8091 17 8092
mp 5063 8093 2025
spec 53 5 2025
subst 1424 51 1 7488 8095
subst 3785 59 5 8096 2298
subst 768 59 17 2025 8097
mp 1714 8094 8098
intro 8099
refl 51
law 8101
subst 1203 51 1 2025 8102
mp 1203 8100 8103
intro 8104
mp 3700 8090 8105
mp 1120 8070 8106
= 1362 142
imp 8108 89
all 8109
imp 8110 89
* 127 127
+ 8112 1
= 8113 394
imp 8114 89
all 8115
imp 8116 89
imp 8117 7964
= 1362 542
imp 8119 89
all 8120
imp 8121 89
= 1249 542
imp 8123 89
all 8124
imp 8125 89
= 2907 1243
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
imp 8126 8131
imp 8132 89
imp 8133 123
imp 8122 8134
all 8135
spec 1381 127 2025
spec 8136 5 8137
spec 8118 1 8138
= 1362 378
imp 8140 89
all 8141
imp 8142 89
= 8113 751
imp 8144 89
all 8145
imp 8146 89
= 2361 5
imp 8148 89
all 8149
imp 8150 89
= 8113 5
imp 8152 89
all 8153
imp 8154 89
imp 8151 8155
imp 8147 8156
* 142 142
+ 8158 1
= 8159 17
imp 8160 89
all 8161
imp 8162 89
= 8159 5
imp 8164 89
all 8165
imp 8166 89
imp 123 8167
imp 8163 8168
all 8169
spec 140 369 2025
spec 8170 69 8171
spec 8157 127 8172
= 128 142
imp 8174 89
all 8175
imp 8176 89
= 8113 761
imp 8178 89
all 8179
imp 8180 89
imp 136 8181
imp 8177 8182
= 143 394
imp 8184 89
all 8185
imp 8186 89
= 162 1586
imp 8188 89
all 8189
imp 8190 89
imp 123 8191
imp 8187 8192
all 8193
= 3091 127
imp 8195 89
all 8196
imp 8197 89
= 2399 163
imp 8199 89
all 8200
imp 8201 89
imp 123 8202
imp 8198 8203
all 8204
all 8205
spec 172 5 2025
spec 8206 17 8207
spec 8194 5 8208
spec 8183 5 8209
imp 132 89
imp 2092 393
spec 221 17 2025
spec 8212 5 8213
mp 8211 8214 2025
mp 405 8210 8215
mp 4574 8216 4596
mp 8143 8173 8217
= 69 127
imp 5169 8151
spec 125 69 2025
spec 8220 127 8221
mp 8219 8222 2025
mp 2358 8218 8223
mp 8111 8139 8224
mp 7802 8225 2025
intro 8226
gen 8227
mp 7804 8107 8228
mp 446 8229 8081
mp 89 2025 8230
intro 8231
all 8033
spec 8069 5 2025
mp 1221 8234 2025
= 8113 142
imp 8236 89
all 8237
imp 8238 89
= 8159 394
imp 8240 89
all 8241
imp 8242 89
imp 7963 665
imp 8243 8244
spec 8136 17 8137
spec 8245 1 8246
= 8113 378
imp 8248 89
all 8249
imp 8250 89
= 8159 751
imp 8252 89
all 8253
imp 8254 89
imp 8151 8167
imp 8255 8256
* 394 394
+ 8258 1
= 8259 17
imp 8260 89
all 8261
imp 8262 89
= 8259 5
imp 8264 89
all 8265
imp 8266 89
imp 123 8267
imp 8263 8268
all 8269
spec 140 1361 2025
spec 8270 69 8271
spec 8257 127 8272
= 143 142
imp 8274 89
all 8275
imp 8276 89
= 8159 761
imp 8278 89
all 8279
imp 8280 89
imp 665 8281
imp 8277 8282
= 2399 1586
imp 8284 89
all 8285
imp 8286 89
imp 123 8287
imp 7056 8288
all 8289
= 3102 127
imp 8291 89
all 8292
imp 8293 89
= 6998 163
imp 8295 89
all 8296
imp 8297 89
imp 123 8298
imp 8294 8299
all 8300
all 8301
spec 172 17 2025
spec 8302 17 8303
spec 8290 17 8304
spec 8283 5 8305
mp 2645 8306 2647
mp 132 8307 2025
mp 8251 8273 8308
mp 2358 8309 8223
mp 8239 8247 8310
mp 7802 8311 2025
intro 8312
gen 8313
mp 8233 8235 8314
mp 3886 8315 2025
mp 89 2025 8316
intro 8317
mp 215 8232 8318
intro 8319
dne 8320
mp 89 2025 8321
intro 8322
gen 8323
mp 297 2025 8324
intro 8325
dne 8326
intro 8327
mp 409 8328 7649
intro 8329
mp 1120 8330 7654
intro 8331
mp 1351 8332 7662
intro 8333
mp 298 8334 7667
intro 8335
mp 1354 8336 2025
mp 89 2025 8337
intro 8338
gen 8339
mp 1356 7638 8340
intro 8341
dne 8342
intro 8343
dne 8344
intro 8345
mp 1386 2025 2025
intro 8347
intro 8348
mp 1388 2025 8349
intro 8350
dne 8351
mp 1386 8346 8352
intro 8353
mp 1388 2025 7483
intro 8355
dne 8356
mp 1120 8354 8357
intro 8358
mp 1389 8359 2025
intro 8360
mp 1391 8065 8361
intro 8362
gen 8363
mp 1395 8003 8364
intro 8365
spec 1162 1 2025
spec 1161 5 8367
+ 1243 1
= 8369 127
imp 8370 89
all 8371
imp 8372 89
= 592 7871
imp 8374 89
all 8375
imp 8376 89
+ 7871 1
= 8378 5
imp 8379 89
all 8380
imp 8381 89
imp 8382 2116
imp 8377 8383
* 208 208
spec 2130 8385 2131
spec 8384 17 8386
mp 1374 2025 2025
intro 8388
intro 8389
mp 1376 2025 8390
intro 8391
dne 8392
mp 1374 8387 8393
= 8369 1361
imp 8395 89
all 8396
imp 8397 89
= 8378 8112
imp 8399 89
all 8400
imp 8401 89
imp 8155 8382
imp 8402 8403
= 7839 17
imp 8405 89
all 8406
imp 8407 89
= 7839 5
imp 8409 89
all 8410
imp 8411 89
imp 123 8412
imp 8408 8413
all 8414
spec 140 8385 2025
spec 8415 369 8416
spec 8404 17 8417
= 8378 163
imp 8419 89
all 8420
imp 8421 89
imp 201 8422
imp 5063 8423
= 695 142
imp 8425 89
all 8426
imp 8427 89
* 313 17
+ 8429 1
= 8430 761
imp 8431 89
all 8432
imp 8433 89
imp 123 8434
imp 8428 8435
all 8436
* 591 17
+ 8438 1
= 8439 163
imp 8440 89
all 8441
imp 8442 89
imp 123 8443
imp 1294 8444
all 8445
all 8446
spec 172 208 2025
spec 8447 5 8448
spec 8437 208 8449
spec 8424 5 8450
mp 409 8451 2025
mp 409 8452 2025
mp 8398 8418 8453
mp 1366 8454 2025
mp 8373 8394 8455
mp 2099 2100 8456
intro 8457
mp 1349 8368 8458
intro 8459
intro 8460
gen 8461
gen 8462
gen 8463
mp 1382 8366 8464
intro 8465
spec 1332 1 2025
mp 1120 8467 2025
mp 1212 8468 2025
imp 453 89
imp 1120 8470
imp 8471 89
imp 8472 89
imp 446 8473
imp 8474 89
imp 8475 89
all 8476
imp 8477 89
spec 8476 1 2025
spec 1342 5 8075
mp 298 8480 2025
= 0 5
spec 2508 5 2509
spec 2282 5 2283
mp 2280 8484 2285
mp 1221 8485 2025
mp 255 8483 8486
mp 8482 8487 4322
intro 8488
mp 1340 8481 8489
mp 206 8490 5430
intro 8491
mp 2507 5429 8492
mp 259 8074 8493
mp 1203 2025 8103
intro 8495
mp 3700 8494 8496
mp 1120 2025 8497
spec 225 1 2025
spec 224 5 8499
mp 1340 7520 8489
mp 219 8500 8501
mp 1321 8502 2025
mp 409 8498 8503
intro 8504
mp 1351 7206 8505
intro 8506
mp 1354 8479 8507
intro 8508
intro 8509
mp 1321 2025 2025
intro 8511
intro 8512
mp 1323 2025 8513
intro 8514
dne 8515
mp 1321 8510 8516
intro 8517
mp 1204 2025 2025
intro 8519
intro 8520
mp 1323 2025 8521
intro 8522
dne 8523
mp 1204 8518 8524
intro 8525
mp 1324 2025 2025
intro 8527
intro 8528
mp 1326 2025 8529
intro 8530
dne 8531
mp 1324 8526 8532
intro 8533
mp 1326 2025 7208
intro 8535
dne 8536
mp 298 8534 8537
intro 8538
mp 1327 8539 2025
mp 8478 2025 8540
intro 8541
gen 8542
mp 1329 8469 8543
intro 8544
dne 8545
intro 8546
intro 8547
gen 8548
mp 1360 8466 8549
intro 8550
all 829
imp 8552 89
= 128 163
imp 8554 89
all 8555
imp 8556 89
= 143 161
imp 8558 89
all 8559
imp 8560 89
= 162 5
imp 8562 89
all 8563
imp 8564 89
imp 8565 665
imp 8561 8566
imp 123 3099
imp 6880 8568
all 8569
spec 140 17 2025
spec 8570 70 8571
spec 8567 5 8572
= 143 761
imp 8574 89
all 8575
imp 8576 89
imp 259 8577
spec 289 17 2025
spec 8578 1 8579
mp 259 8580 5433
mp 8557 8573 8581
imp 5870 8565
spec 125 70 2025
spec 8583 5 8584
mp 839 8585 2025
mp 8553 8582 8586
intro 8587
= 163 268
subst 8589 1 0 2025 3995
subst 5870 5037 0 5052 8590
subst 768 70 0 8591 5883
mp 781 2025 8592
intro 8593
mp 207 8588 8594
mp 132 2025 8595
intro 8596
gen 8597
mp 943 2025 8598
intro 8599
dne 8600
intro 8601
intro 8602
gen 8603
gen 8604
mp 1348 8551 8605
intro 8606
mp 206 2025 7547
intro 8608
intro 8609
intro 8610
gen 8611
gen 8612
mp 1344 8607 8613
intro 8614
spec 49 1 2025
= 1 5170
refl 48
law 8618
subst 8617 48 5 2025 8619
subst 768 48 0 8616 8620
mp 781 2025 8621
intro 8622
gen 8623
mp 1336 2025 8624
intro 8625
dne 8626
intro 8627
gen 8628
mp 1339 8615 8629
intro 8630
imp 1399 89
imp 8632 89
imp 1204 8633
imp 8634 89
imp 8635 89
imp 446 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
spec 8639 1 2025
mp 1321 8519 2025
intro 8643
mp 1324 7206 8644
intro 8645
mp 1327 8642 8646
intro 8647
mp 8641 2025 8648
intro 8649
dne 8650
intro 8651
intro 8652
gen 8653
mp 1208 7481 8654
intro 8655
mp 1211 2025 8656
intro 8657
dne 8658
intro 8659
intro 8660
gen 8661
mp 1333 8631 8662
intro 8663
imp 1377 453
imp 1861 8665
spec 1316 5 2025
spec 8666 1 8667
mp 1221 8668 2025
mp 1268 8669 2025
intro 8670
gen 8671
intro 8672
gen 8673
mp 1320 8664 8674
intro 8675
imp 302 453
spec 589 5 2025
spec 8677 1 8678
= 184 17
imp 8680 89
all 8681
imp 8682 89
spec 196 5 2025
= 1362 17
imp 8685 89
all 8686
imp 8687 89
= 184 1361
imp 8689 89
all 8690
imp 8691 89
= 695 8112
imp 8693 89
all 8694
imp 8695 89
imp 8155 3542
imp 8696 8697
spec 8022 369 8023
spec 8698 5 8699
spec 1312 5 2025
mp 1221 8701 2025
mp 8692 8700 8702
= 1362 369
imp 8704 89
all 8705
imp 8706 89
= 8113 1361
imp 8708 89
all 8709
imp 8710 89
imp 7887 8155
imp 8711 8712
spec 8170 7903 8171
spec 8713 5 8714
= 8113 69
imp 8716 89
all 8717
imp 8718 89
imp 136 8719
imp 132 8720
spec 8206 1 8207
spec 170 5 8722
spec 8721 1 8723
mp 123 8724 2025
mp 123 8725 2025
mp 8707 8715 8726
mp 1261 2025 2025
intro 8728
intro 8729
mp 1267 2025 8730
intro 8731
dne 8732
mp 1261 8727 8733
mp 8688 8703 8734
mp 8683 8684 8735
intro 8736
mp 215 8679 8737
intro 8738
intro 8739
gen 8740
gen 8741
mp 1317 8676 8742
intro 8743
* 51 5
s 8745
+ 8746 1
= 8747 369
imp 8748 89
all 8749
imp 8750 89
= 7 8746
imp 8752 89
all 8753
imp 8754 89
= 184 2157
imp 8756 89
all 8757
imp 8758 89
= 2240 5
imp 8760 89
all 8761
imp 8762 89
imp 8763 201
imp 8759 8764
s 55
spec 3545 8766 3546
spec 8765 7903 8767
= 208 8766
= 6 1
imp 8770 201
spec 125 208 2025
spec 8771 8766 8772
= 1 8746
= 8746 1
+ 1 51
spec 15 1 2025
spec 14 51 8777
+ 5 51
= 1 8779
= 8779 1
+ 1 0
s 8782
s 5885
= 8784 208
add0 1
law 8786
refl 8783
law 8788
subst 8785 8782 1 8787 8789
addS 1 0
law 8791
subst 8781 8783 208 8790 8792
refl 8776
law 8794
subst 8780 8776 208 8793 8795
= 8746 208
spec 56 1 2025
refl 8766
law 8799
subst 8797 55 1 8798 8800
subst 8775 208 8776 8796 8801
subst 8775 8776 246 8778 8802
subst 8774 8766 246 8803 8800
subst 8770 8776 246 8778 8796
subst 8770 246 8766 8804 8805
mp 8769 8773 8806
mp 8755 8768 8807
= 2240 1361
imp 8809 89
all 8810
imp 8811 89
imp 7887 8763
imp 8812 8813
= 2136 17
imp 8815 89
all 8816
imp 8817 89
= 2136 5
imp 8819 89
all 8820
imp 8821 89
imp 123 8822
imp 8818 8823
all 8824
spec 140 8766 2025
spec 8825 7903 8826
spec 8814 7903 8827
= 2240 69
imp 8829 89
all 8830
imp 8831 89
imp 123 8832
imp 255 8833
imp 1221 8834
spec 2257 1 2258
spec 2256 1 8836
spec 8835 1 8837
mp 1120 8838 2025
mp 259 8839 7748
spec 107 1 2025
mp 107 8840 8841
mp 8751 8828 8842
= 7903 7903
= 369 1
imp 8845 7887
spec 125 7903 2025
spec 8846 7903 8847
refl 7903
law 8849
mp 8844 8848 8850
mp 1253 8843 8851
mp 8751 8808 8852
intro 8853
gen 8854
mp 1313 8744 8855
intro 8856
= 1296 8438
imp 8858 89
all 8859
imp 8860 89
s 4358
+ 8862 1
* 593 127
= 8863 8864
imp 8865 89
all 8866
imp 8867 89
+ 8864 1
= 8869 5
imp 8870 89
all 8871
imp 8872 89
= 8863 5
imp 8874 89
all 8875
imp 8876 89
imp 8873 8877
imp 8868 8878
* 542 142
s 8880
+ 8881 1
= 8882 17
imp 8883 89
all 8884
imp 8885 89
= 8882 5
imp 8887 89
all 8888
imp 8889 89
imp 123 8890
imp 8886 8891
all 8892
s 163
spec 140 8894 2025
spec 8893 7383 8895
spec 8879 70 8896
+ 161 51
+ 8898 1
= 8899 8438
imp 8900 89
all 8901
imp 8902 89
= 1296 8898
imp 8904 89
all 8905
imp 8906 89
+ 4358 51
= 8863 8908
imp 8909 89
all 8910
imp 8911 89
+ 8908 1
= 8913 5
imp 8914 89
all 8915
imp 8916 89
imp 8917 8877
imp 8912 8918
+ 163 51
spec 8893 8920 8895
spec 8919 7383 8921
= 8894 8920
= 1295 1
imp 8924 8877
spec 125 8894 2025
spec 8925 8920 8926
+ 51 2531
= 1 8898
= 8898 1
+ 2531 51
+ 945 1
+ 1 945
= 8932 8933
spec 15 2531 2025
spec 8934 51 8935
= 8898 8776
refl 8920
law 8938
subst 8937 163 2531 2536 8939
subst 8930 8931 8928 8936 8940
subst 8929 8920 8928 8941 8939
+ 945 51
= 1 8943
= 8943 1
+ 2531 0
s 8946
+ 945 0
s 8948
= 8949 208
add0 2531
law 8951
refl 8947
law 8953
subst 8950 8946 2531 8952 8954
addS 2531 0
law 8956
subst 8945 8947 3402 8955 8957
refl 8931
law 8959
subst 8944 8931 3402 8958 8960
= 1295 208
refl 8894
law 8963
subst 8962 163 2531 2536 8964
subst 8924 3402 8931 8961 8965
subst 8924 8931 8928 8936 8966
subst 8924 8928 8920 8942 8967
mp 8923 8927 8968
mp 8907 8922 8969
+ 161 17
+ 8971 1
= 8972 8438
imp 8973 89
all 8974
imp 8975 89
= 8899 8971
imp 8977 89
all 8978
imp 8979 89
+ 4358 127
= 8913 8981
imp 8982 89
all 8983
imp 8984 89
+ 8981 1
= 8986 5
imp 8987 89
all 8988
imp 8989 89
imp 8990 8917
imp 8985 8991
+ 8880 51
+ 8993 1
= 8994 17
imp 8995 89
all 8996
imp 8997 89
= 8994 5
imp 8999 89
all 9000
imp 9001 89
imp 123 9002
imp 8998 9003
all 9004
+ 163 5
spec 140 8920 2025
spec 9005 9006 9007
spec 8992 7383 9008
= 162 161
imp 9010 89
all 9011
imp 9012 89
+ 4358 1
= 9014 4358
imp 9015 89
all 9016
imp 9017 89
+ 4358 5
= 8913 9019
imp 9020 89
all 9021
imp 9022 89
imp 259 9023
imp 9018 9024
+ 8880 1
= 9026 8880
imp 9027 89
all 9028
imp 9029 89
+ 8880 17
+ 9031 1
+ 8880 5
= 9032 9033
imp 9034 89
all 9035
imp 9036 89
imp 123 9037
imp 9030 9038
all 9039
* 549 394
+ 9041 1
= 9042 127
imp 9043 89
all 9044
imp 9045 89
+ 9041 17
+ 9047 1
= 9048 150
imp 9049 89
all 9050
imp 9051 89
imp 123 9052
imp 9046 9053
all 9054
all 9055
spec 159 163 2025
spec 9056 163 9057
spec 9040 51 9058
spec 9025 5 9059
spec 107 163 2025
mp 9013 9060 9061
mp 255 9062 2025
mp 8980 9009 9063
= 9006 7383
= 8971 1
imp 9066 8990
spec 125 9006 2025
spec 9067 7383 9068
+ 5 2531
= 1 8438
= 8438 1
+ 51 127
* 9073 5
+ 51 142
* 9075 17
= 9076 1
+ 8745 163
+ 2156 161
= 9079 1
+ 5 163
+ 17 161
= 9082 25
refl 9081
law 9084
subst 9083 163 2531 2536 9085
+ 1 161
= 9079 9087
spec 56 5 2025
refl 9078
law 9090
subst 9088 8745 5 9089 9091
subst 9080 9081 9070 9086 9092
* 9075 1
+ 55 1620
= 9094 9095
+ 51 5
* 9097 1
+ 55 59
= 9098 9099
all 9100
spec 80 51 2025
spec 9101 127 9102
spec 9096 5 9103
subst 9077 9078 9070 9093 9104
= 8438 3786
= 591 1
spec 5970 51 5971
+ 142 51
= 1 9109
= 9109 1
+ 142 0
s 9112
= 9113 208
refl 2179
law 9115
subst 9114 2178 127 5049 9116
addS 127 0
law 9118
subst 9111 2179 313 9117 9119
refl 2173
law 9121
subst 9110 2173 313 9120 9122
subst 9107 2173 9073 9108 9123
refl 7383
law 9125
subst 9106 313 9073 9124 9126
subst 9072 9074 9070 9105 9127
subst 9071 7383 9070 9128 9126
+ 2531 5
spec 8934 5 8935
= 8971 42
refl 9006
law 9133
subst 9132 163 2531 2536 9134
subst 9066 9130 9070 9131 9135
subst 9066 9070 7383 9129 9136
mp 9065 9069 9137
mp 8976 9064 9138
mp 8903 8970 9139
mp 8861 8897 9140
= 2119 142
imp 9142 89
all 9143
imp 9144 89
= 8869 761
imp 9146 89
all 9147
imp 9148 89
imp 136 9149
imp 9145 9150
= 2907 394
imp 9152 89
all 9153
imp 9154 89
= 7935 1586
imp 9156 89
all 9157
imp 9158 89
imp 123 9159
imp 9155 9160
all 9161
= 2983 127
imp 9163 89
all 9164
imp 9165 89
* 2982 17
+ 9167 1
= 9168 163
imp 9169 89
all 9170
imp 9171 89
imp 123 9172
imp 9166 9173
all 9174
all 9175
spec 172 313 2025
spec 9176 17 9177
spec 9162 5 9178
spec 9151 1 9179
mp 1294 9180 2025
mp 123 9181 2025
mp 8443 9141 9182
intro 9183
intro 9184
intro 9185
gen 9186
gen 9187
gen 9188
gen 9189
mp 1307 8857 9190
intro 9191
= 1249 183
imp 9193 89
all 9194
imp 9195 89
+ 2653 1
= 9197 1243
imp 9198 89
all 9199
imp 9200 89
imp 9201 89
imp 9196 9202
imp 9203 89
imp 9204 89
all 9205
imp 9206 89
imp 1289 9207
all 9208
= 1249 0
imp 9210 89
all 9211
imp 9212 89
= 246 1243
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
imp 9213 9218
imp 9219 89
imp 9220 89
all 9221
imp 9222 89
ind 1289
spec 9221 0 2025
mp 1240 9225 2025
intro 9226
mp 9223 9224 9227
= 1249 591
imp 9229 89
all 9230
imp 9231 89
+ 3225 1
= 9233 1243
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
imp 9232 9238
imp 9239 89
imp 9240 89
all 9241
imp 9242 89
imp 1377 9243
spec 1285 5 2025
spec 9244 1 9245
mp 1268 9246 2025
mp 1283 2025 9247
intro 9248
gen 9249
mp 1288 2025 9250
intro 9251
dne 9252
intro 9253
gen 9254
mp 9209 9228 9255
mp 1290 9192 9256
intro 9257
= 8369 183
imp 9259 89
all 9260
imp 9261 89
s 6
* 9263 9263
= 9197 9264
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
imp 9262 9269
imp 9270 89
spec 1281 208 2025
* 2653 2653
= 7 9273
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
imp 8382 9278
imp 9279 89
= 8 7871
imp 9281 89
all 9282
imp 9283 89
= 1243 1
imp 9284 9285
imp 8382 9286
spec 229 8385 2025
spec 9287 6 9288
= 1273 5
imp 9290 89
all 9291
imp 9292 89
imp 9293 89
= 8 313
imp 9295 89
all 9296
imp 9297 89
imp 9294 9298
spec 1162 6 2025
spec 9299 8385 9300
mp 9202 9301 2025
mp 9262 9289 9302
mp 1265 2025 2025
intro 9304
intro 9305
mp 1267 2025 9306
intro 9307
dne 9308
mp 1265 9303 9309
spec 1256 208 2025
subst 9280 8385 6 9310 9311
mp 9271 9272 9312
intro 9313
mp 1283 2025 9314
intro 9315
spec 1281 1 2025
= 25 183
imp 9318 89
all 9319
imp 9320 89
imp 136 7887
imp 1366 9322
= 8113 17
imp 9324 89
all 9325
imp 9326 89
imp 123 8155
imp 9327 9328
all 9329
spec 140 7903 2025
spec 9330 5 9331
spec 9323 6 9332
mp 1261 9333 8733
spec 117 5 2025
mp 9321 9334 9335
mp 9196 2025 9336
mp 9201 9337 2025
intro 9338
mp 9204 9317 9339
intro 9340
mp 1283 2025 9341
intro 9342
mp 9202 9316 9343
intro 9344
dne 9345
intro 9346
gen 9347
gen 9348
mp 1286 9258 9349
intro 9350
spec 107 7903 2025
mp 1253 2025 9352
spec 1247 1 2025
mp 1247 9353 9354
intro 9355
gen 9356
mp 1257 9351 9357
intro 9358
s 7903
+ 1 1
+ 9360 9361
= 9362 8385
spec 1245 9361 2025
+ 5 5
+ 1241 9365
= 9366 1
+ 1 7903
+ 1 9368
+ 51 9369
= 1 1243
* 246 246
* 9097 9097
= 9373 1
+ 246 9368
+ 9097 1
+ 51 8
= 9376 9377
all 9378
spec 23 51 2025
spec 9379 1 9380
spec 9378 9368 9381
* 51 246
* 1 246
+ 9383 9384
* 51 9097
* 5 9097
+ 9386 9387
= 9388 1
+ 246 9384
+ 9097 9387
= 9391 9376
= 9387 1
+ 52 7903
* 5 51
+ 9395 369
+ 1 369
= 9396 9397
spec 53 1 2025
refl 9394
law 9400
subst 9398 52 1 9399 9401
* 5 246
+ 9395 59
= 9403 9404
spec 74 1 2025
spec 73 51 9406
spec 9405 1 9407
subst 9393 9394 9368 9402 9408
refl 9390
law 9410
subst 9392 9384 9368 9409 9411
+ 1 9387
= 9388 9413
= 9386 1
+ 1233 55
+ 1233 8745
= 9417 1
+ 51 55
+ 51 8745
= 9420 246
refl 9419
law 9422
subst 9421 55 1 8798 9423
+ 1 8745
= 9417 9425
spec 56 51 2025
refl 9416
law 9428
subst 9426 1233 51 9427 9429
subst 9418 9419 246 9424 9430
= 9383 9416
* 51 8
+ 8745 55
= 9433 9434
all 9435
spec 74 51 2025
spec 9436 51 9437
spec 9432 1 9438
subst 9415 9416 246 9431 9439
refl 9385
law 9441
subst 9414 9383 246 9440 9442
subst 9389 9390 9375 9412 9443
spec 9101 1 9102
spec 9100 246 9445
subst 9374 9385 9375 9444 9446
subst 9374 9375 9370 9382 9447
* 246 208
* 9097 6
= 9450 9098
refl 9449
law 9452
subst 9451 208 246 8805 9453
* 1 6
= 1243 9455
refl 8385
law 9457
subst 9456 208 246 8805 9458
subst 9285 9449 9372 9454 9459
subst 9285 9372 9370 9448 9460
subst 9371 8385 9370 9461 9458
+ 51 7903
+ 9463 9361
+ 51 369
+ 9465 9365
= 9466 1
+ 7903 9361
+ 51 9468
+ 369 9365
+ 51 9470
= 9471 246
= 9470 1
+ 7903 1
+ 1 9474
+ 369 5
+ 5 9476
= 9477 8
= 1249 9397
spec 15 7903 2025
spec 9479 1 9480
refl 9475
law 9482
subst 9478 9474 9368 9481 9483
+ 369 8
+ 5 1249
= 9485 9486
+ 1361 8
+ 5 1362
= 9488 9489
all 9490
spec 34 7903 2025
spec 9491 1 9492
spec 9487 1 9493
subst 9473 9475 9369 9484 9494
refl 9469
law 9496
subst 9472 9468 9369 9495 9497
+ 9465 1
+ 51 1249
= 9499 9500
spec 9379 7903 9380
spec 9501 9361 9502
subst 9467 9469 9370 9498 9503
+ 1 9365
= 9366 9505
= 1241 1
+ 7903 51
spec 9479 51 9480
+ 369 51
= 1 9510
= 9510 1
+ 7903 0
s 9513
+ 369 0
s 9515
= 9516 208
add0 7903
law 9518
refl 9514
law 9520
subst 9517 9513 7903 9519 9521
addS 7903 0
law 9523
subst 9512 9514 9360 9522 9524
refl 9508
law 9526
subst 9511 9508 9360 9525 9527
subst 9507 9508 9463 9509 9528
refl 9362
law 9530
subst 9506 9360 9463 9529 9531
subst 9367 9464 9370 9504 9532
subst 9367 9370 8385 9462 9533
mp 9363 9364 9534
intro 9535
gen 9536
mp 1248 9359 9537
intro 9538
+ 1227 0
= 9540 0
spec 1230 0 2025
= 9540 1
+ 0 0
add0 0
law 9545
= 9540 8782
mul0 0
law 9548
refl 9540
law 9550
subst 9547 1227 0 9549 9551
subst 9543 9544 0 9546 9552
mp 9541 9542 9553
intro 9554
mp 1232 2025 9555
+ 51 0
= 9557 1233
spec 1235 0 2025
= 9557 1
= 1 1233
refl 1233
law 9562
subst 9561 1233 51 9427 9563
add0 51
law 9565
subst 9560 51 1233 9564 9566
mp 9558 9559 9567
intro 9568
mp 1237 9556 9569
intro 9570
mp 1240 9539 9571
intro 9572
= 17 51
imp 9574 89
imp 769 1212
imp 9575 9576
imp 1154 9577
spec 1216 5 2025
spec 9578 1 9579
mp 944 9580 2025
mp 1221 3703 2025
mp 3698 9582 3713
intro 9583
mp 1202 9581 9584
spec 8091 1 8092
mp 201 9586 2025
mp 202 9585 9587
intro 9588
intro 9589
intro 9590
gen 9591
gen 9592
mp 1226 9573 9593
intro 9594
mp 1202 3697 2025
mp 119 2025 9596
intro 9597
intro 9598
intro 9599
intro 9600
gen 9601
gen 9602
mp 1217 9595 9603
intro 9604
imp 1169 89
= 1 1175
imp 9607 89
= 1111 127
imp 9609 89
all 9610
imp 9611 89
imp 944 1115
imp 1185 9613
all 9614
spec 1158 845 2025
spec 9615 1 9616
spec 9614 17 9617
* 845 6
= 9619 1
spec 1113 6 2025
* 845 183
= 9622 1
s 1175
+ 1187 1
= 9625 5
imp 9626 89
all 9627
imp 9628 89
= 8 1187
imp 9630 89
all 9631
imp 9632 89
spec 228 9624 7472
spec 281 9624 4682
mp 1192 9635 2025
mp 9633 9634 9636
= 1175 1
imp 9638 89
+ 1165 1
= 9640 5
imp 9641 89
all 9642
imp 9643 89
* 845 127
+ 9645 51
+ 9646 1
= 9647 5
imp 9648 89
all 9649
imp 9650 89
= 1165 1
imp 9652 89
s 9646
+ 9654 1
= 9655 5
imp 9656 89
all 9657
imp 9658 89
imp 9653 9659
imp 9651 9660
spec 225 1175 2025
spec 9661 1 9662
spec 1161 1175 8367
mp 9606 9664 2025
mp 9644 9663 9665
= 1 1165
refl 1175
law 9668
subst 9667 1175 1 2025 9669
mp 9607 2025 9670
intro 9671
mp 9639 9666 9672
mp 9629 9637 9673
subst 1205 1 9624 9674 2088
+ 51 9365
+ 51 9676
= 1 1187
= 1187 1
+ 9676 51
+ 17 17
+ 51 9681
+ 9682 51
= 9683 1
+ 9365 51
+ 51 9685
+ 9681 51
+ 51 9687
= 9688 246
= 9687 1
+ 5 9097
+ 17 246
+ 51 25
= 9692 9693
+ 127 8
+ 5 128
= 9695 9696
all 9697
spec 34 5 2025
spec 9698 51 9699
spec 9694 5 9700
+ 5 8779
+ 17 2168
= 9703 25
spec 5103 51 5104
refl 9702
law 9706
subst 9704 8779 9097 9705 9707
+ 9681 1
+ 17 25
= 9709 9710
= 174 9695
all 9712
spec 23 5 2025
spec 9713 5 9714
spec 9711 51 9715
subst 9690 9702 9691 9708 9716
subst 9690 9691 9676 9701 9717
refl 9686
law 9719
subst 9689 9685 9676 9718 9720
+ 9682 1
+ 51 9709
= 9722 9723
spec 9379 9365 9380
spec 9724 51 9725
subst 9684 9686 9677 9721 9726
s 9676
= 1 9683
+ 9676 0
s 9730
+ 9682 0
s 9732
= 9733 208
add0 9676
law 9735
refl 9731
law 9737
subst 9734 9730 9676 9736 9738
addS 9676 0
law 9740
subst 9684 9731 9728 9739 9741
refl 9680
law 9743
subst 9729 9680 9728 9742 9744
= 1187 208
= 1165 8776
= 1164 1
+ 51 51
* 9749 5
* 9749 17
= 9751 1
+ 8745 8745
+ 2156 2156
= 9754 1
+ 5 8745
+ 17 2156
= 9757 25
refl 9756
law 9759
subst 9758 8745 5 9089 9760
+ 1 2156
= 9754 9762
refl 9753
law 9764
subst 9763 8745 5 9089 9765
subst 9755 9756 9365 9761 9766
* 9749 1
+ 55 55
= 9768 9769
spec 9101 51 9102
spec 9770 5 9771
subst 9752 9753 9365 9767 9772
= 1164 3786
= 1 9749
= 9749 1
s 9557
= 9777 208
refl 9777
law 9779
subst 9778 9557 51 9566 9780
addS 51 0
law 9782
subst 9776 9777 845 9781 9783
refl 9749
law 9785
subst 9775 9749 845 9784 9786
refl 1174
law 9788
subst 9774 845 9749 9787 9789
subst 9748 9750 9365 9773 9790
subst 9747 1174 9365 9791 9669
subst 9652 9685 9676 9718 9792
refl 9624
law 9794
subst 9746 1175 9676 9793 9795
subst 9679 9728 9680 9745 9796
subst 9679 9680 9677 9727 9797
subst 9678 9624 9677 9798 9795
* 9749 9097
* 9749 2165
= 9801 1
+ 9097 9097
+ 2165 2165
= 9804 1
+ 51 9691
+ 17 2165
+ 51 9807
= 9808 246
refl 9806
law 9810
subst 9809 9691 9676 9701 9811
+ 2165 1
= 9813 9693
spec 9379 5 9380
spec 9814 9097 9815
subst 9805 9806 9677 9812 9816
+ 9386 9386
* 51 2165
+ 9819 9819
= 9820 1
+ 9097 9386
+ 2165 9819
= 9823 9813
= 9819 1
+ 1233 2156
= 9826 1
+ 51 2156
= 9828 246
refl 9420
law 9830
subst 9829 8745 5 9089 9831
= 9826 9762
refl 9417
law 9834
subst 9833 1233 51 9427 9835
subst 9827 9420 9097 9832 9836
spec 9432 5 9438
subst 9825 9417 9097 9837 9838
refl 9822
law 9840
subst 9824 9386 9097 9839 9841
+ 1 9819
= 9820 9843
refl 9818
law 9845
subst 9844 9386 9097 9839 9846
subst 9821 9822 9803 9842 9847
spec 9770 9097 9771
subst 9802 9818 9803 9848 9849
subst 9802 9803 9677 9817 9850
* 9749 6
* 9749 183
= 9853 9768
= 183 1
= 1 2168
= 2168 1
= 2177 208
refl 8784
law 9859
subst 9858 5885 5 5887 9860
addS 5 0
law 9862
subst 9857 8784 6 9861 9863
refl 8779
law 9865
subst 9856 8779 6 9864 9866
subst 9855 8779 9097 9705 9867
refl 9852
law 9869
subst 9854 6 9097 9868 9870
* 1 183
= 9622 9872
refl 9619
law 9874
subst 9873 845 9749 9787 9875
subst 9623 9852 9800 9871 9876
subst 9623 9800 9677 9851 9877
subst 9623 9677 9624 9799 9878
subst 9623 9624 1 9675 9879
mp 9620 9621 9880
intro 9881
mp 1115 9618 9882
mp 446 9883 2025
mp 9612 2025 9884
intro 9885
mp 1170 2025 9886
intro 9887
subst 1205 1 1175 2025 2088
subst 7567 1175 1 9889 2025
mp 1170 2025 9890
intro 9891
mp 9608 9888 9892
intro 9893
dne 9894
mp 1170 2025 9895
intro 9896
= 7 9646
imp 9898 89
all 9899
imp 9900 89
imp 9901 7567
imp 1120 9902
spec 9903 1 2025
mp 1120 9904 2025
mp 1169 9905 2025
mp 1170 2025 9906
intro 9907
mp 9606 9897 9908
intro 9909
dne 9910
intro 9911
intro 9912
gen 9913
intro 9914
intro 9915
intro 9916
gen 9917
gen 9918
mp 1200 9605 9919
intro 9920
imp 219 89
spec 589 1 2025
spec 588 5 9923
mp 9922 9924 2025
mp 201 2025 9925
intro 9926
dne 9927
intro 9928
gen 9929
gen 9930
mp 1163 9921 9931
intro 9932
= 4504 17
spec 6837 59 2025
* 394 69
= 9936 1
* 2398 5
= 9938 1
= 9938 64
refl 4258
law 9941
subst 9940 761 127 2025 9942
subst 9939 268 17 2025 9943
= 1 9938
* 394 70
= 4211 9946
* 4219 1
* 542 59
= 9948 9949
all 9950
spec 86 142 2025
spec 9951 5 9952
spec 9947 1 9953
subst 9945 4258 4504 9954 9942
subst 9937 4258 17 9944 9955
mp 9934 9935 9956
intro 9957
mp 6839 2025 9958
intro 9959
gen 9960
mp 271 2025 9961
intro 9962
dne 9963
mp 3794 2025 9964
intro 9965
gen 9966
mp 271 2025 9967
intro 9968
dne 9969
intro 9970
intro 9971
gen 9972
gen 9973
gen 9974
mp 1159 9933 9975
intro 9976
spec 107 845 2025
mp 1135 2025 9978
mp 1115 2025 2025
spec 196 1 2025
= 184 845
imp 9982 89
all 9983
imp 9984 89
imp 1120 201
imp 9985 9986
spec 3545 845 3546
spec 9987 1 9988
mp 1139 9989 2025
mp 1120 9990 2025
mp 195 9981 9991
intro 9992
dne 9993
intro 9994
intro 9995
gen 9996
mp 1142 9980 9997
intro 9998
mp 1145 9979 9999
intro 10000
intro 10001
gen 10002
mp 1150 9977 10003
intro 10004
= 8 845
imp 10006 89
all 10007
imp 10008 89
spec 228 845 7472
spec 281 845 4682
mp 1125 10011 2025
mp 10009 10010 10012
mp 1120 10013 2025
subst 1205 1 845 10014 2088
subst 1170 845 1 10015 2025
intro 10016
intro 10017
gen 10018
intro 10019
gen 10020
mp 1131 10005 10021
intro 10022
imp 729 446
imp 1097 10024
all 10025
all 10026
imp 729 10027
all 10028
imp 294 10029
all 10030
imp 558 446
imp 541 10032
all 10033
all 10034
imp 1068 10035
spec 10030 5 2025
mp 4574 10037 4596
spec 10036 1 10038
mp 1041 10039 2025
intro 10040
* 2653 549
s 10042
= 7 10043
imp 10044 89
all 10045
imp 10046 89
* 1 10043
+ 10048 5
= 720 10049
imp 10050 89
all 10051
imp 10052 89
imp 10053 89
imp 10047 10054
imp 10055 89
= 184 591
imp 10057 89
all 10058
imp 10059 89
imp 10060 10024
all 10061
all 10062
imp 10056 10063
all 10064
imp 453 10065
imp 10030 10066
all 10067
= 2 17
imp 10069 89
all 10070
imp 10071 89
= 7 848
imp 10073 89
all 10074
imp 10075 89
+ 853 5
= 549 10077
imp 10078 89
all 10079
imp 10080 89
imp 10081 89
imp 10076 10082
imp 10083 89
= 184 0
imp 10085 89
all 10086
imp 10087 89
imp 10088 10032
all 10089
all 10090
imp 10084 10091
all 10092
imp 10072 10093
ind 10030
= 695 0
imp 10096 89
all 10097
imp 10098 89
imp 112 3542
imp 10099 10100
spec 8022 0 8023
spec 10101 5 10102
mp 10088 10103 2025
spec 112 5 2025
mp 10072 10104 10105
mp 8683 8684 10106
intro 10107
dne 10108
intro 10109
intro 10110
gen 10111
gen 10112
intro 10113
gen 10114
intro 10115
mp 10094 10095 10116
* 593 903
s 10118
= 7 10119
imp 10120 89
all 10121
imp 10122 89
* 1 10119
+ 10124 5
= 949 10125
imp 10126 89
all 10127
imp 10128 89
imp 10129 89
imp 10123 10130
imp 10131 89
imp 10132 89
all 10133
* 183 949
s 10135
= 7 10136
imp 10137 89
all 10138
imp 10139 89
* 1 10136
+ 10141 5
= 956 10142
imp 10143 89
all 10144
imp 10145 89
imp 10146 89
imp 10140 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
= 3289 348
imp 10153 89
all 10154
imp 10155 89
imp 10156 89
imp 337 10157
imp 10158 89
imp 10159 89
all 10160
imp 10161 89
all 10162
spec 365 896 2025
spec 10163 720 10164
spec 10152 127 10165
* 2906 896
s 10167
= 7 10168
imp 10169 89
all 10170
imp 10171 89
* 1 10168
+ 10173 5
= 903 10174
imp 10175 89
all 10176
imp 10177 89
imp 10178 89
imp 10172 10179
imp 10180 89
imp 10181 89
all 10182
spec 2887 142 2900
= 127 394
imp 10185 89
* 3282 949
s 10187
= 2119 10188
imp 10189 89
all 10190
imp 10191 89
* 1 10188
+ 10193 394
= 956 10194
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
imp 10192 10199
imp 10200 89
= 1071 10188
imp 10202 89
all 10203
imp 10204 89
+ 10193 1069
= 956 10206
imp 10207 89
all 10208
imp 10209 89
imp 10210 89
imp 10205 10211
imp 10212 89
s 2982
* 10214 956
s 10215
= 3254 10216
imp 10217 89
all 10218
imp 10219 89
* 1 10216
+ 10221 929
= 3289 10222
imp 10223 89
all 10224
imp 10225 89
imp 10226 89
imp 10220 10227
imp 10228 89
= 7 10216
imp 10230 89
all 10231
imp 10232 89
+ 10221 5
= 3289 10234
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
imp 10233 10239
imp 10240 89
imp 10241 3279
imp 10229 10242
s 3054
* 10244 3289
s 10245
= 184 10246
imp 10247 89
all 10248
imp 10249 89
* 1 10246
+ 10251 17
= 3320 10252
imp 10253 89
all 10254
imp 10255 89
imp 10256 89
imp 10250 10257
imp 10258 89
= 7 10246
imp 10260 89
all 10261
imp 10262 89
+ 10251 5
= 3320 10264
imp 10265 89
all 10266
imp 10267 89
imp 10268 89
imp 10263 10269
imp 10270 89
imp 10271 119
imp 10259 10272
all 10273
* 313 3320
s 10275
= 184 10276
imp 10277 89
all 10278
imp 10279 89
* 1 10276
+ 10281 17
= 3346 10282
imp 10283 89
all 10284
imp 10285 89
imp 10286 89
imp 10280 10287
imp 10288 89
= 7 10276
imp 10290 89
all 10291
imp 10292 89
+ 10281 5
= 3346 10294
imp 10295 89
all 10296
imp 10297 89
imp 10298 89
imp 10293 10299
imp 10300 89
imp 10301 119
imp 10289 10302
all 10303
all 10304
v n16
= 10306 492
imp 10307 89
all 10308
imp 10309 89
imp 10310 89
imp 490 10311
imp 10312 89
= 10306 647
imp 10314 89
all 10315
imp 10316 89
imp 10317 89
imp 646 10318
imp 10319 89
imp 10320 119
imp 10313 10321
all 10322
all 10323
all 10324
spec 660 949 2025
spec 10325 903 10326
spec 10305 593 10327
spec 10274 64 10328
spec 10243 142 10329
* 2906 949
s 10331
= 184 10332
imp 10333 89
all 10334
imp 10335 89
* 1 10332
+ 10337 17
= 956 10338
imp 10339 89
all 10340
imp 10341 89
imp 10342 89
imp 10336 10343
imp 10344 89
= 2907 720
imp 10346 89
all 10347
imp 10348 89
= 2983 896
imp 10350 89
all 10351
imp 10352 89
* 2982 956
s 10354
= 695 10355
imp 10356 89
all 10357
imp 10358 89
* 1 10355
+ 10360 127
= 3289 10361
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
imp 10359 10366
imp 10367 89
* 2982 903
s 10369
= 7 10370
imp 10371 89
all 10372
imp 10373 89
* 1 10370
+ 10375 5
= 949 10376
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
imp 10374 10381
imp 10382 89
= 3403 10216
imp 10384 89
all 10385
imp 10386 89
+ 10221 2531
= 3289 10388
imp 10389 89
all 10390
imp 10391 89
imp 10392 89
imp 10387 10393
imp 10394 89
imp 10383 10395
imp 10368 10396
imp 10353 10397
= 3055 903
imp 10399 89
all 10400
imp 10401 89
* 3054 3289
s 10403
= 184 10404
imp 10405 89
all 10406
imp 10407 89
* 1 10404
+ 10409 17
= 3320 10410
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
imp 10408 10415
imp 10416 89
* 3054 949
s 10418
= 7 10419
imp 10420 89
all 10421
imp 10422 89
* 1 10419
+ 10424 5
= 956 10425
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
imp 10423 10430
imp 10431 89
= 1071 10246
imp 10433 89
all 10434
imp 10435 89
+ 10251 1069
= 3320 10437
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
imp 10436 10442
imp 10443 89
imp 10432 10444
imp 10417 10445
imp 10402 10446
all 10447
= 695 949
imp 10449 89
all 10450
imp 10451 89
* 313 956
s 10453
= 7 10454
imp 10455 89
all 10456
imp 10457 89
* 1 10454
+ 10459 5
= 3289 10460
imp 10461 89
all 10462
imp 10463 89
imp 10464 89
imp 10458 10465
imp 10466 89
* 1072 3320
s 10468
= 1071 10469
imp 10470 89
all 10471
imp 10472 89
* 1 10469
+ 10474 1069
= 3346 10475
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
imp 10473 10480
imp 10481 89
imp 10467 10482
imp 10289 10483
imp 10452 10484
all 10485
all 10486
spec 10487 394 2025
spec 10448 5 10488
spec 10398 1 10489
mp 10349 10490 2025
mp 10345 10491 2025
mp 10181 10492 2025
mp 10213 10330 10493
mp 10201 10494 2025
* 591 896
s 10496
= 695 10497
imp 10498 89
all 10499
imp 10500 89
* 1 10497
+ 10502 127
= 903 10503
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
imp 10501 10508
imp 10509 89
= 592 542
imp 10511 89
all 10512
imp 10513 89
= 2119 549
imp 10515 89
all 10516
imp 10517 89
imp 10132 446
imp 10518 10519
= 184 720
imp 10521 89
all 10522
imp 10523 89
imp 10149 527
imp 10524 10525
all 10526
= 7 10355
imp 10528 89
all 10529
imp 10530 89
+ 10360 5
= 3289 10532
imp 10533 89
all 10534
imp 10535 89
imp 10536 89
imp 10531 10537
imp 10538 89
* 183 956
s 10540
= 7 10541
imp 10542 89
all 10543
imp 10544 89
* 1 10541
+ 10546 5
= 3289 10547
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
imp 10545 10552
imp 10553 89
imp 10554 446
imp 3626 10555
all 10556
all 10557
imp 10539 10558
= 3102 720
imp 10560 89
all 10561
imp 10562 89
= 3102 2906
imp 10564 89
all 10565
imp 10566 89
= 6585 2982
imp 10568 89
all 10569
imp 10570 89
= 2983 5
imp 10572 89
all 10573
imp 10574 89
= 6585 5
imp 10576 89
all 10577
imp 10578 89
imp 10575 10579
imp 10571 10580
= 6640 17
imp 10582 89
all 10583
imp 10584 89
= 6640 5
imp 10586 89
all 10587
imp 10588 89
imp 123 10589
imp 10585 10590
all 10591
spec 140 394 2025
spec 10592 593 10593
spec 10581 549 10594
spec 117 394 2025
mp 10567 10595 10596
mp 10349 10597 2025
mp 10563 2025 10598
spec 10559 5 10599
mp 10345 10600 2025
spec 10527 127 10601
spec 10520 17 10602
= 143 542
imp 10604 89
all 10605
imp 10606 89
imp 6970 89
imp 10608 2127
imp 3099 10609
spec 225 127 2025
spec 10610 394 10611
= 592 2906
imp 10613 89
all 10614
imp 10615 89
= 2119 6
imp 10617 89
all 10618
imp 10619 89
imp 10620 3099
spec 282 127 2025
spec 10621 394 10622
mp 10616 10623 2025
mp 10607 10612 10624
mp 10186 10625 2025
mp 10514 10603 10626
mp 10510 10627 2025
mp 272 3824 10628
subst 2577 59 64 3789 10629
subst 2577 64 142 10495 10630
mp 1769 2025 10631
intro 10632
= 695 10168
imp 10634 89
all 10635
imp 10636 89
+ 10173 127
= 903 10638
imp 10639 89
all 10640
imp 10641 89
imp 10642 89
imp 10637 10643
imp 10644 89
= 592 10370
imp 10646 89
all 10647
imp 10648 89
+ 10375 142
= 949 10650
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
imp 10649 10655
imp 10656 89
imp 10383 5218
imp 10657 10658
= 184 10419
imp 10660 89
all 10661
imp 10662 89
+ 10424 17
= 956 10664
imp 10665 89
all 10666
imp 10667 89
imp 10668 89
imp 10663 10669
imp 10670 89
imp 10432 119
imp 10671 10672
all 10673
= 184 10454
imp 10675 89
all 10676
imp 10677 89
+ 10459 17
= 3289 10679
imp 10680 89
all 10681
imp 10682 89
imp 10683 89
imp 10678 10684
imp 10685 89
imp 10467 119
imp 10686 10687
all 10688
all 10689
= 3320 492
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
imp 490 10695
imp 10696 89
= 3320 647
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
imp 646 10702
imp 10703 89
imp 10704 119
imp 10697 10705
all 10706
all 10707
all 10708
spec 660 896 2025
spec 10709 720 10710
spec 10690 394 10711
spec 10674 17 10712
spec 10659 1 10713
= 592 3057
imp 10715 89
all 10716
imp 10717 89
+ 3062 142
= 949 10719
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
imp 10718 10724
imp 10725 89
subst 10726 127 394 2025 2025
mp 10645 10714 10727
mp 10181 10728 2025
subst 1501 17 1 10729 2032
= 64 64
= 59 1069
imp 10732 89
spec 10733 5 2025
mp 10731 10734 3517
intro 10735
subst 944 64 142 10495 10736
subst 1777 1 17 10730 10737
mp 1769 2025 10738
intro 10739
mp 10186 10633 10740
intro 10741
dne 10742
mp 1769 2025 10743
intro 10744
gen 10745
mp 10183 10184 10746
intro 10747
dne 10748
mp 4007 2025 10749
intro 10750
gen 10751
mp 10134 10166 10752
intro 10753
dne 10754
intro 10755
intro 10756
gen 10757
gen 10758
intro 10759
gen 10760
intro 10761
intro 10762
gen 10763
mp 10068 10117 10764
mp 10031 10041 10765
intro 10766
intro 10767
intro 10768
gen 10769
gen 10770
gen 10771
gen 10772
gen 10773
gen 10774
mp 1110 10023 10775
intro 10776
imp 927 119
imp 912 10778
all 10779
all 10780
imp 393 10781
all 10782
= 695 2605
imp 10784 89
all 10785
imp 10786 89
+ 2610 127
= 720 10788
imp 10789 89
all 10790
imp 10791 89
imp 10792 89
imp 10787 10793
imp 10794 89
* 591 394
s 10796
= 7 10797
imp 10798 89
all 10799
imp 10800 89
* 1 10797
+ 10802 5
= 542 10803
imp 10804 89
all 10805
imp 10806 89
imp 10807 89
imp 10801 10808
imp 10809 89
imp 10810 768
imp 10795 10811
* 593 720
s 10813
= 184 10814
imp 10815 89
all 10816
imp 10817 89
* 1 10814
+ 10819 17
= 896 10820
imp 10821 89
all 10822
imp 10823 89
imp 10824 89
imp 10818 10825
imp 10826 89
* 593 542
s 10828
= 7 10829
imp 10830 89
all 10831
imp 10832 89
* 1 10829
+ 10834 5
= 549 10835
imp 10836 89
all 10837
imp 10838 89
imp 10839 89
imp 10833 10840
imp 10841 89
imp 10842 119
imp 10827 10843
all 10844
spec 10782 17 2025
mp 2645 10846 2647
spec 10845 5 10847
spec 10812 1 10848
mp 891 10849 2025
mp 654 10850 2025
intro 10851
= 184 1888
imp 10853 89
all 10854
imp 10855 89
+ 1893 17
= 903 10857
imp 10858 89
all 10859
imp 10860 89
imp 10861 89
imp 10856 10862
imp 10863 89
* 1072 549
s 10865
= 7 10866
imp 10867 89
all 10868
imp 10869 89
* 1 10866
+ 10871 5
= 720 10872
imp 10873 89
all 10874
imp 10875 89
imp 10876 89
imp 10870 10877
imp 10878 89
imp 10879 119
imp 10864 10880
all 10881
all 10882
imp 786 10883
imp 10782 10884
all 10885
imp 10084 119
imp 2745 10887
all 10888
all 10889
imp 2683 10890
ind 10782
= 184 2685
imp 10893 89
all 10894
imp 10895 89
+ 2690 17
= 720 10897
imp 10898 89
all 10899
imp 10900 89
imp 10901 89
imp 10896 10902
imp 10903 89
imp 2698 119
imp 10904 10905
all 2759
imp 2867 119
imp 912 10908
all 10909
all 10910
= 949 492
imp 10912 89
all 10913
imp 10914 89
imp 10915 89
imp 490 10916
imp 10917 89
= 949 647
imp 10919 89
all 10920
imp 10921 89
imp 10922 89
imp 646 10923
imp 10924 89
imp 10925 119
imp 10918 10926
all 10927
all 10928
all 10929
spec 660 542 2025
spec 10930 394 10931
spec 10911 0 10932
spec 10907 1 10933
spec 10906 51 10934
mp 10084 10935 2025
mp 861 10936 2025
subst 1205 1 51 10937 2088
= 846 2732
imp 10939 89
all 10940
imp 10941 89
+ 2737 51
= 896 10943
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
imp 10942 10948
imp 10949 89
= 695 2761
imp 10951 89
all 10952
imp 10953 89
+ 2766 127
= 903 10955
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
imp 10954 10960
imp 10961 89
imp 2786 768
imp 10962 10963
* 51 903
s 10965
= 184 10966
imp 10967 89
all 10968
imp 10969 89
* 1 10966
+ 10971 17
= 949 10972
imp 10973 89
all 10974
imp 10975 89
imp 10976 89
imp 10970 10977
imp 10978 89
= 7 10966
imp 10980 89
all 10981
imp 10982 89
+ 10971 5
= 949 10984
imp 10985 89
all 10986
imp 10987 89
imp 10988 89
imp 10983 10989
imp 10990 89
imp 10991 119
imp 10979 10992
all 10993
= 184 3474
imp 10995 89
all 10996
imp 10997 89
+ 3479 17
= 956 10999
imp 11000 89
all 11001
imp 11002 89
imp 11003 89
imp 10998 11004
imp 11005 89
imp 3487 119
imp 11006 11007
all 11008
all 11009
= 3289 492
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
imp 490 11015
imp 11016 89
= 3289 647
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
imp 646 11022
imp 11023 89
imp 11024 119
imp 11017 11025
all 11026
all 11027
all 11028
spec 660 720 2025
spec 11029 549 11030
spec 11010 0 11031
spec 10994 5 11032
spec 10964 51 11033
mp 2745 11034 2025
mp 10950 11035 2025
subst 768 51 1 10938 11036
intro 11037
intro 11038
gen 11039
gen 11040
intro 11041
mp 10891 10892 11042
= 7 3020
imp 11044 89
all 11045
imp 11046 89
+ 3025 5
= 949 11048
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
imp 11047 11053
imp 11054 89
imp 11055 89
all 11056
spec 10152 17 10165
imp 3401 89
all 11059
spec 2887 127 2900
* 10214 3289
s 11062
= 947 11063
imp 11064 89
all 11065
imp 11066 89
* 1 11063
+ 11068 945
= 3320 11069
imp 11070 89
all 11071
imp 11072 89
imp 11073 89
imp 11067 11074
imp 11075 89
* 10214 949
s 11077
= 7 11078
imp 11079 89
all 11080
imp 11081 89
* 1 11078
+ 11083 5
= 956 11084
imp 11085 89
all 11086
imp 11087 89
imp 11088 89
imp 11082 11089
imp 11090 89
imp 11091 89
imp 11076 11092
imp 11093 89
imp 11094 89
imp 944 11095
imp 11096 89
imp 11097 89
imp 941 11098
imp 11099 89
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
all 11104
= 184 3035
imp 11106 89
all 11107
imp 11108 89
+ 3040 17
= 956 11110
imp 11111 89
all 11112
imp 11113 89
imp 11114 89
imp 11109 11115
imp 11116 89
= 695 3424
imp 11118 89
all 11119
imp 11120 89
+ 3429 127
= 3289 11122
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
imp 11121 11127
imp 11128 89
s 1787
+ 11130 1
* 10244 3320
s 11132
= 11131 11133
imp 11134 89
all 11135
imp 11136 89
* 1 11133
+ 11138 1787
= 3346 11139
imp 11140 89
all 11141
imp 11142 89
imp 11143 89
imp 11137 11144
imp 11145 89
* 10244 956
s 11147
= 7 11148
imp 11149 89
all 11150
imp 11151 89
* 1 11148
+ 11153 5
= 3289 11154
imp 11155 89
all 11156
imp 11157 89
imp 11158 89
imp 11152 11159
imp 11160 89
imp 11161 89
imp 11146 11162
imp 11163 89
imp 11164 89
imp 944 11165
imp 11166 89
imp 11167 89
imp 941 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
imp 3452 11176
imp 11129 11177
imp 3422 11178
= 2983 903
imp 11180 89
all 11181
imp 11182 89
* 2982 3289
s 11184
= 184 11185
imp 11186 89
all 11187
imp 11188 89
* 1 11185
+ 11190 17
= 3320 11191
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
imp 11189 11196
imp 11197 89
* 2982 949
s 11199
= 7 11200
imp 11201 89
all 11202
imp 11203 89
* 1 11200
+ 11205 5
= 956 11206
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
imp 11204 11211
imp 11212 89
s 896
s 11214
* 11215 3346
s 11216
= 947 11217
imp 11218 89
all 11219
imp 11220 89
* 1 11217
+ 11222 945
= 10306 11223
imp 11224 89
all 11225
imp 11226 89
imp 11227 89
imp 11221 11228
imp 11229 89
* 11215 3289
s 11231
= 7 11232
imp 11233 89
all 11234
imp 11235 89
* 1 11232
+ 11237 5
= 3320 11238
imp 11239 89
all 11240
imp 11241 89
imp 11242 89
imp 11236 11243
imp 11244 89
imp 11245 89
imp 11230 11246
imp 11247 89
imp 11248 89
imp 944 11249
imp 11250 89
imp 11251 89
imp 941 11252
imp 11253 89
imp 11254 89
all 11255
imp 11256 89
imp 11257 89
all 11258
imp 11259 89
imp 11213 11260
imp 11198 11261
imp 11183 11262
all 11263
* 948 10306
s 11265
= 947 11266
imp 11267 89
all 11268
imp 11269 89
v n17
* 1 11266
+ 11272 945
= 11271 11273
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
imp 11270 11278
imp 11279 89
* 948 3320
s 11281
= 7 11282
imp 11283 89
all 11284
imp 11285 89
* 1 11282
+ 11287 5
= 3346 11288
imp 11289 89
all 11290
imp 11291 89
imp 11292 89
imp 11286 11293
imp 11294 89
imp 11295 89
imp 11280 11296
imp 11297 89
imp 11298 89
imp 944 11299
imp 11300 89
imp 11301 89
imp 941 11302
imp 11303 89
imp 11304 89
all 11305
imp 11306 89
imp 11307 89
all 11308
imp 11309 89
imp 10467 11310
imp 10289 11311
imp 10452 11312
all 11313
all 11314
spec 11315 142 2025
spec 11264 5 11316
spec 11179 1 11317
mp 3374 11318 2025
mp 11117 11319 2025
mp 3401 11320 2025
= 142 127
= 394 142
= 945 1
= 929 1
= 2119 11078
imp 11326 89
all 11327
imp 11328 89
+ 11083 394
= 956 11330
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
imp 11329 11335
imp 11336 89
= 184 11148
imp 11338 89
all 11339
imp 11340 89
+ 11153 17
= 3289 11342
imp 11343 89
all 11344
imp 11345 89
imp 11346 89
imp 11341 11347
imp 11348 89
imp 11161 119
imp 11349 11350
= 184 11232
imp 11352 89
all 11353
imp 11354 89
+ 11237 17
= 3320 11356
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
imp 11355 11361
imp 11362 89
imp 11245 119
imp 11363 11364
all 11365
spec 10305 2906 10327
spec 11366 1 11367
spec 11351 142 11368
mp 11091 11369 2025
mp 11337 11370 2025
= 762 17
imp 11372 89
imp 760 11373
imp 11374 89
imp 11375 89
all 11376
imp 11377 89
imp 389 11378
imp 11379 89
imp 5436 11380
imp 11381 89
imp 11382 1151
imp 3794 11383
all 11384
spec 843 5 2025
spec 11385 1 11386
spec 841 17 11387
mp 944 11388 2025
mp 941 11389 2025
subst 11325 1 142 11371 11390
= 70 929
= 695 11200
imp 11393 89
all 11394
imp 11395 89
+ 11205 127
= 956 11397
imp 11398 89
all 11399
imp 11400 89
imp 11401 89
imp 11396 11402
imp 11403 89
= 592 11185
imp 11405 89
all 11406
imp 11407 89
+ 11190 142
= 3320 11409
imp 11410 89
all 11411
imp 11412 89
imp 11413 89
imp 11408 11414
imp 11415 89
* 3054 3320
s 11417
= 2119 11418
imp 11419 89
all 11420
imp 11421 89
* 1 11418
+ 11423 394
= 3346 11424
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
imp 11422 11429
imp 11430 89
* 3054 956
s 11432
= 7 11433
imp 11434 89
all 11435
imp 11436 89
* 1 11433
+ 11438 5
= 3289 11439
imp 11440 89
all 11441
imp 11442 89
imp 11443 89
imp 11437 11444
imp 11445 89
imp 11446 6970
imp 11431 11447
* 11214 3346
s 11449
= 184 11450
imp 11451 89
all 11452
imp 11453 89
* 1 11450
+ 11455 17
= 10306 11456
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
imp 11454 11461
imp 11462 89
* 11214 3289
s 11464
= 7 11465
imp 11466 89
all 11467
imp 11468 89
* 1 11465
+ 11470 5
= 3320 11471
imp 11472 89
all 11473
imp 11474 89
imp 11475 89
imp 11469 11476
imp 11477 89
imp 11478 119
imp 11463 11479
all 11480
= 6585 903
imp 11482 89
all 11483
imp 11484 89
= 6640 3054
imp 11486 89
all 11487
imp 11488 89
= 3055 5
imp 11490 89
all 11491
imp 11492 89
imp 11493 10589
imp 11489 11494
+ 896 1
= 11496 17
imp 11497 89
all 11498
imp 11499 89
= 11496 5
imp 11501 89
all 11502
imp 11503 89
imp 123 11504
imp 11500 11505
all 11506
spec 140 542 2025
spec 11507 2906 11508
spec 11495 896 11509
spec 117 542 2025
mp 10571 11510 11511
mp 11183 11512 2025
mp 11485 2025 11513
spec 11481 127 11514
spec 11448 17 11515
mp 11416 11516 2025
mp 11404 11517 2025
refl 127
law 11519
subst 2339 127 17 11518 11520
subst 11392 17 127 11521 4326
subst 11324 1069 142 11391 11522
= 2907 11063
imp 11524 89
all 11525
imp 11526 89
+ 11068 542
= 3320 11528
imp 11529 89
all 11530
imp 11531 89
imp 11532 89
imp 11527 11533
imp 11534 89
= 2983 11133
imp 11536 89
all 11537
imp 11538 89
+ 11138 549
= 3346 11540
imp 11541 89
all 11542
imp 11543 89
imp 11544 89
imp 11539 11545
imp 11546 89
= 7 11133
imp 11548 89
all 11549
imp 11550 89
+ 11138 5
= 3346 11552
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
imp 11551 11557
imp 11558 89
imp 11559 3610
imp 11547 11560
= 184 11217
imp 11562 89
all 11563
imp 11564 89
+ 11222 17
= 10306 11566
imp 11567 89
all 11568
imp 11569 89
imp 11570 89
imp 11565 11571
imp 11572 89
= 7 11217
imp 11574 89
all 11575
imp 11576 89
+ 11222 5
= 10306 11578
imp 11579 89
all 11580
imp 11581 89
imp 11582 89
imp 11577 11583
imp 11584 89
imp 11585 119
imp 11573 11586
all 11587
* 313 10306
s 11589
= 184 11590
imp 11591 89
all 11592
imp 11593 89
* 1 11590
+ 11595 17
= 11271 11596
imp 11597 89
all 11598
imp 11599 89
imp 11600 89
imp 11594 11601
imp 11602 89
= 7 11590
imp 11604 89
all 11605
imp 11606 89
+ 11595 5
= 11271 11608
imp 11609 89
all 11610
imp 11611 89
imp 11612 89
imp 11607 11613
imp 11614 89
imp 11615 119
imp 11603 11616
all 11617
all 11618
v n18
= 11620 492
imp 11621 89
all 11622
imp 11623 89
imp 11624 89
imp 490 11625
imp 11626 89
= 11620 647
imp 11628 89
all 11629
imp 11630 89
imp 11631 89
imp 646 11632
imp 11633 89
imp 11634 119
imp 11627 11635
all 11636
all 11637
all 11638
spec 660 3289 2025
spec 11639 956 11640
spec 11619 2906 11641
spec 11588 394 11642
spec 11561 2531 11643
mp 11535 11644 2025
mp 11076 11645 2025
subst 3610 2531 142 11523 11646
intro 11647
mp 11091 2025 2025
intro 11649
intro 11650
mp 11093 2025 11651
intro 11652
dne 11653
mp 11091 11648 11654
intro 11655
mp 11076 2025 2025
intro 11657
intro 11658
mp 11093 2025 11659
intro 11660
dne 11661
mp 11076 11656 11662
intro 11663
mp 11094 2025 2025
intro 11665
intro 11666
mp 11096 2025 11667
intro 11668
dne 11669
mp 11094 11664 11670
intro 11671
mp 944 2025 2025
intro 11673
intro 11674
mp 11096 2025 11675
intro 11676
dne 11677
mp 944 11672 11678
intro 11679
mp 11097 2025 2025
intro 11681
intro 11682
mp 11099 2025 11683
intro 11684
dne 11685
mp 11097 11680 11686
intro 11687
mp 941 2025 2025
intro 11689
intro 11690
mp 11099 2025 11691
intro 11692
dne 11693
mp 941 11688 11694
intro 11695
mp 11100 11696 2025
mp 11323 2025 11697
intro 11698
gen 11699
mp 11102 2025 11700
intro 11701
dne 11702
mp 11322 2025 11703
intro 11704
gen 11705
mp 11105 11321 11706
intro 11707
dne 11708
mp 2518 2025 11709
intro 11710
gen 11711
mp 11060 11061 11712
intro 11713
dne 11714
mp 37 2025 11715
intro 11716
gen 11717
mp 11057 11058 11718
intro 11719
dne 11720
intro 11721
intro 11722
gen 11723
gen 11724
intro 11725
intro 11726
gen 11727
mp 10886 11043 11728
mp 10783 10852 11729
intro 11730
intro 11731
intro 11732
intro 11733
intro 11734
gen 11735
gen 11736
gen 11737
gen 11738
gen 11739
gen 11740
gen 11741
mp 1013 10777 11742
intro 11743
= 161 1
= 161 1620
= 762 127
imp 11747 89
imp 760 11748
imp 11749 89
imp 11750 89
all 11751
imp 11752 89
imp 389 11753
imp 11754 89
imp 5436 11755
imp 11756 89
= 162 127
imp 11758 89
imp 760 11759
imp 11760 89
imp 11761 89
all 11762
imp 11763 89
imp 389 11764
imp 11765 89
imp 5076 11766
imp 11767 89
imp 2388 780
= 9014 142
imp 11770 89
imp 2397 11771
imp 11772 89
imp 11773 89
all 11774
imp 11775 89
imp 2393 11776
imp 11777 89
imp 11769 11778
imp 11779 89
imp 2388 206
imp 2397 6987
imp 11782 89
imp 11783 89
all 11784
imp 11785 89
imp 2393 11786
imp 11787 89
imp 11781 11788
imp 11789 89
imp 11790 768
imp 11780 11791
imp 4266 781
= 6998 394
imp 11794 89
imp 5249 11795
imp 11796 89
imp 11797 89
all 11798
imp 11799 89
imp 4764 11800
imp 11801 89
imp 11793 11802
imp 11803 89
imp 4266 206
= 5250 394
imp 11806 89
imp 5249 11807
imp 11808 89
imp 11809 89
all 11810
imp 11811 89
imp 4764 11812
imp 11813 89
imp 11805 11814
imp 11815 89
imp 11816 119
imp 11804 11817
all 11818
= 787 542
imp 11820 89
imp 786 11821
imp 11822 89
imp 11823 89
all 11824
imp 11825 89
imp 523 11826
imp 11827 89
imp 782 11828
imp 11829 89
= 800 542
imp 11831 89
imp 786 11832
imp 11833 89
imp 11834 89
all 11835
imp 11836 89
imp 523 11837
imp 11838 89
imp 799 11839
imp 11840 89
imp 11841 119
imp 11830 11842
all 11843
all 11844
spec 816 17 2025
spec 11845 127 11846
spec 11819 5 11847
spec 11792 1 11848
mp 11768 11849 2025
+ 268 0
= 11851 17
imp 11852 89
imp 389 11853
imp 11854 89
imp 2397 7019
imp 11856 89
imp 11857 89
all 11858
imp 11859 89
imp 2393 11860
imp 11861 89
imp 2389 11862
imp 11863 89
imp 11750 11864
imp 11783 11804
all 11866
imp 2309 11830
all 11868
all 11869
spec 826 17 2025
spec 11870 127 11871
spec 11867 1 11872
spec 11865 0 11873
= 0 127
imp 11875 89
= 2 142
imp 11877 89
all 11878
imp 11879 89
spec 4700 127 4701
spec 112 127 2025
mp 11880 11881 11882
subst 206 0 127 2025 4706
mp 1713 2025 11884
intro 11885
mp 11876 11883 11886
mp 389 2025 11887
+ 761 0
= 11889 1
subst 4275 268 3871 4499 4277
+ 3871 0
add0 3871
law 11893
= 11889 8782
refl 11851
law 11896
subst 11895 268 3871 4499 11897
subst 11890 11892 3871 11894 11898
subst 11890 3871 268 11891 11899
subst 11890 268 17 2025 11900
mp 11852 11888 11901
intro 11902
mp 11855 11874 11903
mp 11757 11850 11904
subst 11746 5 1 11905 6756
subst 11745 268 17 2025 11906
mp 4351 2025 11907
intro 11908
* 0 17
= 11910 1
= 5170 1
= 5170 64
subst 2339 127 0 2025 11520
subst 11913 0 127 11914 8619
subst 11912 268 17 2025 11915
subst 8617 48 0 8616 8619
subst 11911 0 48 11917 5171
subst 11911 48 17 11916 11918
= 161 3786
subst 11920 127 0 2025 6756
subst 11745 5170 17 11919 11921
mp 4351 2025 11922
intro 11923
mp 2015 11909 11924
intro 11925
dne 11926
mp 4351 2025 11927
intro 11928
gen 11929
mp 271 2025 11930
intro 11931
dne 11932
intro 11933
intro 11934
gen 11935
gen 11936
gen 11937
mp 844 11744 11938
intro 11939
mp 782 2025 7336
spec 792 1 2025
mp 822 11942 2025
intro 11943
intro 11944
mp 795 11941 11945
intro 11946
intro 11947
gen 11948
gen 11949
gen 11950
gen 11951
mp 827 11940 11952
intro 11953
mp 523 5198 4710
mp 5084 2025 2025
intro 11956
intro 11957
mp 5086 2025 11958
intro 11959
dne 11960
mp 389 11961 11887
imp 2518 202
= 9014 542
imp 11964 89
imp 2397 11965
imp 11966 89
imp 11322 769
imp 11968 89
imp 11967 11969
imp 5230 11970
spec 5261 17 5329
spec 11971 1 11972
mp 5225 11973 2025
mp 5080 11974 2025
mp 2518 2025 2025
intro 11976
intro 11977
mp 11963 11975 11978
intro 11979
dne 11980
intro 11981
mp 5077 2025 2025
intro 11983
intro 11984
mp 5079 2025 11985
intro 11986
dne 11987
mp 5077 11982 11988
intro 11989
mp 5079 2025 3568
intro 11991
dne 11992
mp 760 11990 11993
intro 11994
mp 5080 11995 2025
mp 2518 2025 11996
intro 11997
gen 11998
mp 5082 11962 11999
intro 12000
dne 12001
intro 12002
mp 788 12003 5387
intro 12004
mp 786 12005 5395
intro 12006
mp 791 12007 2025
mp 37 2025 12008
intro 12009
gen 12010
mp 793 11955 12011
intro 12012
dne 12013
mp 119 2025 12014
intro 12015
mp 799 2025 2025
intro 12017
intro 12018
mp 810 2025 12019
intro 12020
dne 12021
mp 780 12022 2025
subst 1205 1 0 12023 2088
mp 782 2025 2025
intro 12025
intro 12026
mp 797 2025 12027
intro 12028
dne 12029
mp 780 12030 2025
subst 768 0 1 12024 12031
mp 119 2025 12032
intro 12033
mp 1760 12016 12034
intro 12035
dne 12036
intro 12037
intro 12038
gen 12039
gen 12040
gen 12041
gen 12042
mp 817 11954 12043
intro 12044
= 394 208
imp 12046 89
all 12047
spec 367 142 2025
= 246 313
imp 12050 89
all 12051
imp 12052 89
= 246 591
imp 12054 89
all 12055
imp 12056 89
imp 2116 259
imp 12057 12058
spec 2271 183 2272
spec 12059 142 12060
spec 7323 17 7324
mp 2683 12062 4703
mp 12053 12061 12063
intro 5342
intro 12065
mp 755 2025 12066
intro 12067
dne 12068
mp 750 12064 12069
mp 2393 12049 12070
= 142 17
imp 767 89
imp 12072 12073
imp 12074 89
= 592 6
imp 12076 89
all 12077
imp 12078 89
* 208 142
+ 12080 127
= 12081 542
imp 12082 89
imp 12079 12083
imp 12084 89
* 208 17
+ 12086 5
= 12087 542
imp 12088 89
imp 188 12089
imp 12090 89
= 128 394
imp 12092 89
all 12093
imp 12094 89
= 8 542
imp 12096 89
all 12097
imp 12098 89
imp 12099 3605
imp 3110 12100
spec 229 142 2025
spec 12101 17 12102
* 6 127
+ 12104 17
= 12105 549
+ 58 142
= 12107 549
imp 12108 393
imp 12106 12109
imp 8017 12110
= 592 313
imp 12112 89
all 12113
imp 12114 89
* 183 5
+ 12116 127
= 12117 720
+ 7370 394
= 12119 720
imp 12120 219
imp 12118 12121
imp 12115 12122
all 12123
= 2119 591
imp 12125 89
all 12126
imp 12127 89
+ 7383 142
= 12129 896
= 617 896
imp 12131 219
imp 12130 12132
imp 12128 12133
all 12134
all 12135
= 599 903
= 602 903
imp 12138 219
imp 12137 12139
imp 597 12140
all 12141
all 12142
all 12143
= 599 949
= 602 949
imp 12146 219
imp 12145 12147
imp 597 12148
all 12149
all 12150
all 12151
all 12152
spec 611 542 2025
spec 12153 1 12154
spec 12144 5 12155
spec 12136 127 12156
spec 12124 17 12157
spec 12111 142 12158
mp 188 12159 2025
mp 12088 12160 2025
mp 12082 12161 2025
mp 8198 12103 12162
= 2119 183
imp 12164 89
all 12165
imp 12166 89
+ 1912 142
= 12168 549
+ 58 17
= 12170 549
imp 12171 12099
imp 12169 12172
imp 12167 12173
= 2907 313
imp 12175 89
all 12176
imp 12177 89
+ 12116 394
= 12179 720
+ 7370 127
= 12181 720
imp 12182 219
imp 12180 12183
imp 12178 12184
all 12185
= 2983 591
imp 12187 89
all 12188
imp 12189 89
+ 7383 542
= 12191 896
imp 12192 12132
imp 12190 12193
all 12194
all 12195
spec 12144 127 12155
spec 12196 5 12197
spec 12186 142 12198
spec 12174 17 12199
mp 12079 12200 2025
mp 12082 12201 2025
mp 12088 12202 2025
mp 12095 12163 12203
mp 12072 2025 12204
+ 12080 5
= 12081 12206
= 5969 42
imp 12208 12072
= 6094 13
imp 12210 5255
all 12211
spec 46 127 2025
spec 12212 5 12213
spec 12209 12080 12214
= 12168 1
= 549 1
= 12105 12170
refl 142
law 12219
subst 2411 142 17 12204 12220
refl 12087
law 12222
subst 12218 17 142 12221 12223
= 1 12105
subst 12225 12087 542 2025 12223
subst 12217 12087 12206 12224 12226
subst 12216 542 12206 12227 2025
mp 12207 12215 12228
mp 767 12205 12229
intro 12230
intro 12231
mp 12088 2025 2025
intro 12233
intro 12234
mp 12090 2025 12235
intro 12236
dne 12237
mp 12088 12232 12238
intro 12239
mp 188 2025 2025
intro 12241
intro 12242
mp 12090 2025 12243
intro 12244
dne 12245
mp 188 12240 12246
intro 12247
+ 3871 17
= 12249 549
imp 12250 89
imp 3542 12251
imp 12252 89
subst 12253 394 208 2025 2025
mp 12091 12248 12254
intro 12255
mp 12082 2025 2025
intro 12257
intro 12258
mp 12084 2025 12259
intro 12260
dne 12261
mp 12082 12256 12262
intro 12263
mp 12079 2025 2025
intro 12265
intro 12266
mp 12084 2025 12267
intro 12268
dne 12269
mp 12079 12264 12270
intro 12271
+ 4375 142
= 12273 549
imp 12274 89
imp 2127 12275
imp 12276 89
subst 12277 394 208 2025 2025
mp 12085 12272 12278
mp 12075 2025 12279
intro 12280
gen 12281
mp 12048 12071 12282
intro 12283
dne 12284
intro 12285
intro 12286
gen 12287
gen 12288
gen 12289
gen 12290
gen 12291
gen 12292
mp 779 12045 12293
intro 12294
imp 393 298
imp 259 12296
all 12297
+ 394 17
+ 12299 1
= 12300 5
imp 12301 89
all 12302
imp 12303 89
imp 12304 89
imp 12298 12305
imp 12306 89
imp 12307 89
imp 259 12308
imp 12309 89
imp 12310 89
all 12311
+ 542 127
+ 12313 1
= 12314 5
imp 12315 89
all 12316
imp 12317 89
imp 12318 89
imp 301 12319
imp 12320 89
imp 12321 89
imp 259 12322
imp 12323 89
imp 12324 89
all 12325
imp 12326 89
spec 311 128 2025
spec 12327 5 12328
* 593 5
s 12330
= 592 12331
imp 12332 89
all 12333
imp 12334 89
* 1 12331
+ 12336 142
= 17 12337
imp 12338 89
all 12339
imp 12340 89
imp 12341 89
imp 12335 12342
imp 12343 89
imp 2573 355
imp 4806 12345
all 12346
all 12347
imp 12348 89
imp 12344 12349
imp 12350 89
imp 12351 89
all 12352
imp 12353 89
imp 12354 89
all 12355
imp 12356 89
imp 729 680
imp 713 12358
all 12359
all 12360
imp 12361 89
all 12362
= 8 394
imp 12364 89
all 12365
imp 12366 89
imp 12367 298
imp 259 12368
all 12369
imp 2573 680
imp 4806 12371
all 12372
all 12373
imp 12374 89
all 12375
imp 12376 89
imp 3110 12377
imp 12370 12378
imp 259 12379
imp 2960 680
imp 541 12381
all 12382
all 12383
imp 12384 89
all 12385
imp 12386 89
imp 10579 12387
imp 301 12388
imp 259 12389
all 12390
= 949 551
imp 12392 89
all 12393
imp 12394 89
imp 12395 89
imp 548 12396
imp 12397 89
imp 12398 680
imp 541 12399
all 12400
all 12401
imp 12402 89
all 12403
imp 12404 89
imp 10589 12405
imp 301 12406
imp 259 12407
all 12408
all 12409
spec 693 142 2025
spec 12410 127 12411
spec 12391 17 12412
spec 12380 1 12413
mp 259 12414 2025
mp 12298 12415 2025
= 3091 12299
imp 12417 89
all 12418
imp 12419 89
= 3102 12313
imp 12421 89
all 12422
imp 12423 89
imp 12318 3110
imp 12424 12425
= 6585 17
imp 12427 89
all 12428
imp 12429 89
imp 123 10579
imp 12430 12431
all 12432
spec 140 142 2025
spec 12433 6732 12434
spec 12426 1 12435
= 6732 6732
spec 12418 5 2025
refl 6732
law 12439
mp 12437 12438 12440
intro 12441
mp 12420 12436 12442
mp 12304 12443 2025
mp 3099 12416 12444
* 2906 5
s 12446
= 2119 12447
imp 12448 89
all 12449
imp 12450 89
* 1 12447
+ 12452 394
= 17 12453
imp 12454 89
all 12455
imp 12456 89
imp 12457 89
imp 12451 12458
imp 12459 89
imp 2960 355
imp 10524 12461
all 12462
all 12463
imp 12464 89
imp 12460 12465
imp 12466 89
imp 12467 89
all 12468
imp 12469 89
imp 12470 89
all 12471
imp 12472 89
s 8864
= 592 12474
imp 12475 89
all 12476
imp 12477 89
* 1 12474
+ 12479 142
= 5 12480
imp 12481 89
all 12482
imp 12483 89
imp 12484 89
imp 12478 12485
imp 12486 89
= 142 1034
imp 12488 89
all 12489
imp 12490 89
imp 12491 89
imp 1032 12492
imp 12493 89
= 127 1034
imp 12495 89
all 12496
imp 12497 89
imp 12498 89
imp 1032 12499
imp 12500 89
imp 12494 12501
imp 4806 12502
all 12503
all 12504
imp 12505 89
imp 12487 12506
imp 12507 89
imp 12508 89
all 12509
imp 12367 446
imp 259 12511
all 12512
imp 12099 527
imp 259 12514
all 12515
* 2906 142
s 12517
= 184 12518
imp 12519 89
all 12520
imp 12521 89
* 1 12518
+ 12523 17
= 5 12524
imp 12525 89
all 12526
imp 12527 89
imp 12528 89
imp 12522 12529
imp 12530 89
= 394 551
imp 12532 89
all 12533
imp 12534 89
imp 12535 89
imp 548 12536
imp 12537 89
imp 12538 565
imp 10524 12539
all 12540
all 12541
imp 12542 89
imp 12531 12543
imp 12544 89
imp 12545 89
all 12546
imp 12547 89
imp 294 12548
imp 12516 12549
imp 523 12550
imp 294 398
imp 259 12552
all 12553
= 184 414
imp 12555 89
all 12556
imp 12557 89
* 1 414
+ 12559 17
= 5 12560
imp 12561 89
all 12562
imp 12563 89
imp 12564 89
imp 12558 12565
imp 12566 89
= 542 722
imp 12568 89
all 12569
imp 12570 89
imp 12571 89
imp 719 12572
imp 12573 89
= 127 722
imp 12575 89
all 12576
imp 12577 89
imp 12578 89
imp 719 12579
imp 12580 89
imp 12574 12581
imp 541 12582
all 12583
all 12584
imp 12585 89
imp 12567 12586
imp 12587 89
imp 12588 89
all 12589
imp 12590 89
imp 393 12591
imp 12554 12592
imp 389 12593
all 12594
spec 581 1 2025
spec 580 5 12596
spec 12595 127 12597
spec 12551 17 12598
mp 255 12599 2025
mp 12513 12600 2025
= 12314 17
imp 12602 89
all 12603
imp 12604 89
= 128 12313
imp 12606 89
all 12607
imp 12608 89
+ 549 142
= 143 12610
imp 12611 89
all 12612
imp 12613 89
+ 12610 1
= 12615 5
imp 12616 89
all 12617
imp 12618 89
imp 12619 665
imp 12614 12620
spec 8570 12299 8571
spec 12621 5 12622
+ 17 394
= 12624 12299
spec 12607 394 2025
spec 2170 394 2171
mp 12625 12626 12627
intro 12628
mp 12609 12623 12629
mp 12605 12630 2025
mp 132 12601 12631
* 2982 5
s 12633
= 2907 12634
imp 12635 89
all 12636
imp 12637 89
* 1 12634
+ 12639 542
= 17 12640
imp 12641 89
all 12642
imp 12643 89
imp 12644 89
imp 12638 12645
imp 12646 89
imp 2884 355
imp 3626 12648
all 12649
all 12650
imp 12651 89
imp 12647 12652
imp 12653 89
imp 12654 89
all 12655
imp 12656 89
imp 12657 89
all 12658
imp 12659 89
spec 12658 1 2025
imp 2573 12501
imp 4806 12662
all 12663
all 12664
imp 12665 89
imp 12487 12666
imp 12667 89
spec 12468 17 2025
mp 12487 2025 2025
= 394 1061
imp 12671 89
all 12672
imp 12673 89
imp 12674 89
imp 1060 12675
imp 12676 89
= 142 1061
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
imp 1060 12682
imp 12683 89
imp 12677 12684
imp 5265 12685
= 394 722
imp 12687 89
all 12688
imp 12689 89
imp 12690 89
imp 719 12691
imp 12692 89
imp 12574 12693
imp 3626 12694
all 12695
spec 12696 5 2025
spec 12686 1 12697
mp 4806 12698 2025
imp 2867 12677
imp 5265 12700
imp 2884 12574
imp 3626 12702
all 12703
spec 12704 5 2025
spec 12701 1 12705
mp 4806 12706 2025
mp 2573 12707 2025
mp 12494 12699 12708
intro 12709
intro 12710
gen 12711
gen 12712
mp 12665 12670 12713
intro 12714
mp 12668 12669 12715
intro 12716
mp 12470 12661 12717
intro 12718
intro 12719
mp 12505 2025 2025
intro 12721
intro 12722
mp 12507 2025 12723
intro 12724
dne 12725
mp 12505 12720 12726
intro 12727
intro 12670
intro 12729
mp 12507 2025 12730
intro 12731
dne 12732
mp 12487 12728 12733
intro 12734
mp 12508 12735 2025
mp 12660 2025 12736
intro 12737
gen 12738
mp 12510 12632 12739
intro 12740
dne 12741
mp 12473 2025 12742
intro 12743
gen 12744
mp 12363 12445 12745
intro 12746
dne 12747
intro 12748
mp 12304 2025 2025
intro 12750
intro 12751
mp 12306 2025 12752
intro 12753
dne 12754
mp 12304 12749 12755
intro 12756
mp 12298 2025 2025
intro 12758
intro 12759
mp 12306 2025 12760
intro 12761
dne 12762
mp 12298 12757 12763
intro 12764
mp 12307 2025 2025
intro 12766
intro 12767
mp 12309 2025 12768
intro 12769
dne 12770
mp 12307 12765 12771
intro 12772
mp 259 2025 2025
intro 12774
intro 12775
mp 12309 2025 12776
intro 12777
dne 12778
mp 259 12773 12779
intro 12780
mp 12310 12781 2025
mp 12357 2025 12782
intro 12783
gen 12784
mp 12312 12329 12785
intro 12786
dne 12787
gen 12788
gen 12789
gen 12790
gen 12791
mp 746 12295 12792
intro 12793
imp 729 12501
imp 1097 12795
all 12796
all 12797
imp 12798 89
all 12799
imp 12800 89
imp 294 12801
all 12802
spec 12802 5 2025
mp 4574 12804 4596
intro 12805
imp 10060 12795
all 12807
all 12808
imp 12809 89
all 12810
imp 12811 89
imp 453 12812
imp 12802 12813
all 12814
imp 10088 681
all 12816
all 12817
imp 12818 89
all 12819
imp 12820 89
imp 10072 12821
ind 12802
= 0 348
imp 12824 89
all 12825
imp 12826 89
imp 12827 89
imp 337 12828
imp 12829 89
imp 1041 12830
imp 10088 12831
all 12832
all 12833
spec 12819 0 2025
mp 12834 12835 10113
intro 12836
intro 12837
mp 12822 12823 12838
mp 294 2025 2025
= 184 593
imp 12841 89
all 12842
imp 12843 89
imp 2573 565
imp 12844 12845
all 12846
all 12847
imp 12848 89
all 12849
imp 12850 89
imp 1068 89
all 12852
imp 729 89
all 12854
imp 12855 89
= 896 348
imp 12857 89
all 12858
imp 12859 89
imp 12860 89
imp 337 12861
imp 12862 89
imp 12863 89
all 12864
imp 12865 89
all 12866
spec 365 394 2025
spec 12867 142 12868
spec 12856 5 12869
= 184 2906
imp 12871 89
all 12872
imp 12873 89
imp 2960 12581
imp 12874 12875
all 12876
all 12877
imp 12878 89
all 12879
imp 12880 89
= 184 10797
imp 12882 89
all 12883
imp 12884 89
+ 10802 17
= 5 12886
imp 12887 89
all 12888
imp 12889 89
imp 12890 89
imp 12885 12891
imp 12892 89
imp 12693 12581
imp 713 12894
all 12895
all 12896
imp 12897 89
imp 12893 12898
imp 12899 89
imp 12900 89
all 12901
imp 12367 1777
imp 259 12903
all 12904
= 184 10829
imp 12906 89
all 12907
imp 12908 89
+ 10834 17
= 5 12910
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
imp 12909 12915
imp 12916 89
= 542 2566
imp 12918 89
all 12919
imp 12920 89
imp 12921 89
imp 2564 12922
imp 12923 89
= 127 2566
imp 12925 89
all 12926
imp 12927 89
imp 12928 89
imp 2564 12929
imp 12930 89
imp 12924 12931
imp 4806 12932
all 12933
all 12934
imp 12935 89
imp 12917 12936
imp 12937 89
imp 12938 89
all 12939
imp 12940 89
imp 12367 12941
imp 12905 12942
imp 2393 12943
imp 294 3139
imp 259 12945
all 12946
= 184 914
imp 12948 89
all 12949
imp 12950 89
+ 919 17
= 5 12952
imp 12953 89
all 12954
imp 12955 89
imp 12956 89
imp 12951 12957
imp 12958 89
= 549 2953
imp 12960 89
all 12961
imp 12962 89
imp 12963 89
imp 2951 12964
imp 12965 89
= 127 2953
imp 12967 89
all 12968
imp 12969 89
imp 12970 89
imp 2951 12971
imp 12972 89
imp 12966 12973
imp 541 12974
all 12975
all 12976
imp 12977 89
imp 12959 12978
imp 12979 89
imp 12980 89
all 12981
imp 12982 89
imp 12099 12983
imp 12947 12984
imp 4764 12985
all 12986
= 720 551
imp 12988 89
all 12989
imp 12990 89
imp 12991 89
imp 548 12992
imp 12993 89
imp 12994 565
imp 541 12995
all 12996
all 12997
imp 12998 89
imp 537 12999
imp 13000 89
imp 13001 89
all 13002
imp 13003 89
imp 294 13004
imp 530 13005
imp 523 13006
all 13007
all 13008
spec 581 5 2025
spec 13009 127 13010
spec 12987 17 13011
spec 12944 1 13012
mp 389 13013 2025
= 8 549
imp 13015 89
all 13016
imp 13017 89
imp 13018 1777
imp 259 13019
spec 13020 1 2025
mp 259 13021 2025
imp 3099 123
imp 4672 13023
spec 140 1 2025
spec 139 127 13025
spec 13024 394 13026
mp 393 13027 2025
mp 10607 13028 2025
mp 12099 13022 13029
intro 13030
intro 13031
gen 13032
mp 401 13014 13033
= 6585 142
imp 13035 89
all 13036
imp 13037 89
= 25 720
imp 13039 89
all 13040
imp 13041 89
imp 10589 123
imp 13042 13043
spec 139 542 13025
spec 13044 127 13045
= 8 720
imp 13047 89
all 13048
imp 13049 89
imp 2618 13050
= 8 896
imp 13052 89
all 13053
imp 13054 89
imp 2573 13055
all 13056
= 903 348
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
imp 337 13062
imp 13063 89
= 8 903
imp 13065 89
all 13066
imp 13067 89
imp 13064 13068
all 13069
all 13070
spec 586 542 2025
spec 13071 394 13072
spec 13057 17 13073
spec 13051 1 13074
mp 1068 13075 2025
mp 13018 13046 13076
mp 13038 13077 2025
mp 393 13034 13078
= 184 2982
imp 13080 89
all 13081
imp 13082 89
imp 2884 12931
imp 13083 13084
all 13085
all 13086
imp 13087 89
all 13088
imp 13089 89
spec 13088 1 2025
= 5 394
imp 13092 89
= 695 549
imp 13094 89
all 13095
imp 13096 89
= 7 1043
imp 13098 89
all 13099
imp 13100 89
+ 1048 5
= 542 13102
imp 13103 89
all 13104
imp 13105 89
imp 13106 89
imp 13101 13107
imp 13108 89
= 142 13102
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
imp 13101 13114
imp 13115 89
imp 13109 13116
imp 13097 13117
= 394 2953
imp 13119 89
all 13120
imp 13121 89
imp 13122 89
imp 2951 13123
imp 13124 89
imp 12966 13125
imp 10524 13126
all 13127
spec 13128 5 2025
spec 13118 1 13129
mp 713 13130 2025
imp 2816 13109
imp 13097 13132
imp 10149 12966
imp 10524 13134
all 13135
spec 13136 5 2025
spec 13133 1 13137
mp 713 13138 2025
mp 2960 13139 2025
mp 12693 13131 13140
intro 13141
imp 769 3542
imp 136 13143
spec 225 5 2025
spec 13144 394 13145
imp 8029 136
spec 282 5 2025
spec 13147 394 13148
mp 12874 13149 2025
mp 4677 13146 13150
mp 13093 13151 2025
mp 713 13142 13152
mp 12581 2025 13153
intro 13154
= 184 2909
imp 13156 89
all 13157
imp 13158 89
+ 2914 17
= 142 13160
imp 13161 89
all 13162
imp 13163 89
imp 13164 89
imp 13159 13165
imp 13166 89
subst 1399 5 394 2025 3712
* 2982 720
s 13169
= 7 13170
imp 13171 89
all 13172
imp 13173 89
* 1 13170
+ 13175 5
= 142 13176
imp 13177 89
all 13178
imp 13179 89
imp 13180 89
imp 13174 13181
imp 13182 89
= 592 10168
imp 13184 89
all 13185
imp 13186 89
+ 10173 142
= 903 13188
imp 13189 89
all 13190
imp 13191 89
imp 13192 89
imp 13187 13193
imp 13194 89
= 2119 10370
imp 13196 89
all 13197
imp 13198 89
+ 10375 394
= 949 13200
imp 13201 89
all 13202
imp 13203 89
imp 13204 89
imp 13199 13205
imp 13206 89
imp 10383 6970
imp 13207 13208
spec 10674 127 10712
spec 13209 1 13210
mp 13195 13211 2025
mp 10181 13212 2025
subst 13183 127 1 13213 2025
intro 13214
= 184 3057
imp 13216 89
all 13217
imp 13218 89
+ 3062 17
= 949 13220
imp 13221 89
all 13222
imp 13223 89
imp 13224 89
imp 13219 13225
imp 13226 89
subst 2439 394 5 13168 3643
subst 13227 5 394 13228 2025
mp 10181 13215 13229
subst 13167 394 5 13168 13230
mp 12581 2025 13231
intro 13232
mp 13093 13155 13233
intro 13234
dne 13235
intro 13236
intro 13237
gen 13238
gen 13239
mp 12878 13091 13240
intro 13241
intro 13242
mp 12897 2025 2025
intro 13244
intro 13245
mp 12899 2025 13246
intro 13247
dne 13248
mp 12897 13243 13249
intro 13250
mp 12893 2025 2025
intro 13252
intro 13253
mp 12899 2025 13254
intro 13255
dne 13256
mp 12893 13251 13257
intro 13258
mp 12900 13259 2025
mp 13090 2025 13260
intro 13261
gen 13262
mp 12902 13079 13263
intro 13264
dne 13265
mp 12881 2025 13266
intro 13267
gen 13268
mp 12853 12870 13269
intro 13270
dne 13271
mp 12851 2025 13272
intro 13273
gen 13274
mp 12800 12840 13275
intro 13276
dne 13277
intro 13278
imp 201 123
imp 9321 13280
spec 139 208 13025
spec 13281 17 13282
spec 117 1 2025
mp 117 13283 13284
mp 453 13285 2025
mp 294 13279 13286
intro 13287
intro 13288
gen 13289
mp 12815 12839 13290
mp 12803 12806 13291
intro 13292
intro 13293
intro 13294
gen 13295
gen 13296
gen 13297
gen 13298
mp 694 12794 13299
intro 13300
+ 500 5
= 13302 394
imp 13303 89
all 13304
imp 13305 89
imp 13306 89
imp 646 13307
imp 13308 89
+ 500 17
= 13310 394
imp 13311 89
all 13312
imp 13313 89
imp 13314 89
imp 490 13315
imp 13316 89
= 695 10797
imp 13318 89
all 13319
imp 13320 89
* 10797 1
+ 13322 127
= 13323 542
imp 13324 89
all 13325
imp 13326 89
imp 13327 89
imp 13321 13328
imp 13329 89
+ 13322 5
= 13331 542
imp 13332 89
all 13333
imp 13334 89
imp 13335 89
imp 10801 13336
imp 13337 89
imp 13338 768
imp 13330 13339
* 10829 1
+ 13341 17
= 13342 549
imp 13343 89
all 13344
imp 13345 89
imp 13346 89
imp 12909 13347
imp 13348 89
+ 13341 5
= 13350 549
imp 13351 89
all 13352
imp 13353 89
imp 13354 89
imp 10833 13355
imp 13356 89
imp 13357 119
imp 13349 13358
all 13359
= 617 720
imp 13361 89
all 13362
imp 13363 89
imp 13364 89
imp 616 13365
imp 13366 89
= 319 720
imp 13368 89
all 13369
imp 13370 89
imp 13371 89
imp 317 13372
imp 13373 89
imp 13374 119
imp 13367 13375
all 13376
all 13377
spec 636 142 2025
spec 13378 332 13379
spec 13360 5 13380
spec 13340 1 13381
imp 10810 13338
* 544 1
+ 13384 5
= 13385 549
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
imp 548 13390
imp 13391 89
imp 558 13392
all 13393
= 720 348
imp 13395 89
all 13396
imp 13397 89
imp 13398 89
imp 337 13399
imp 13400 89
= 339 720
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
imp 337 13406
imp 13407 89
imp 13401 13408
all 13409
all 13410
spec 641 142 2025
spec 13411 127 13412
spec 13394 17 13413
spec 13383 5 13414
mp 499 13415 2025
mp 13317 13382 13416
spec 13383 1 13414
mp 654 13418 2025
mp 13309 13417 13419
intro 13420
intro 13421
gen 13422
gen 13423
gen 13424
gen 13425
gen 13426
mp 661 13301 13427
intro 13428
mp 337 2025 2025
intro 13430
intro 13431
mp 354 2025 13432
intro 13433
dne 13434
mp 337 2025 13435
mp 352 2025 2025
intro 13437
intro 13438
mp 354 2025 13439
intro 13440
dne 13441
spec 13312 1 2025
* 458 5
+ 13444 17
= 13445 1
subst 2411 142 348 2025 12220
= 13445 42
= 500 491
spec 66 333 2025
spec 13449 1 13450
refl 339
law 13452
subst 13448 338 347 13451 13453
subst 13446 348 142 13447 13454
mp 340 13443 13455
intro 13456
mp 13314 2025 13457
intro 13458
gen 13459
mp 351 13442 13460
intro 13461
dne 13462
mp 343 13436 13463
intro 13464
intro 13465
gen 13466
gen 13467
gen 13468
gen 13469
mp 642 13429 13470
intro 13471
imp 603 89
all 13473
+ 598 17
= 599 13475
= 5969 2169
imp 13477 11322
spec 12212 17 12213
spec 13478 598 13479
+ 7921 142
= 13481 1
* 593 1
+ 13483 127
+ 7921 127
= 13484 13485
= 695 593
imp 13487 89
all 13488
imp 13489 89
+ 12330 127
= 13491 542
+ 13483 142
= 13493 542
imp 13494 219
imp 13492 13495
imp 10616 13496
= 2119 2982
imp 13498 89
all 13499
imp 13500 89
+ 12446 142
= 13502 549
* 2906 1
+ 13504 394
= 13505 549
imp 13506 219
imp 13503 13507
imp 13501 13508
all 13509
= 2907 3054
imp 13511 89
all 13512
imp 13513 89
+ 12633 394
= 13515 720
* 2982 1
+ 13517 17
= 13518 720
imp 13519 219
imp 13516 13520
imp 13514 13521
all 13522
all 13523
= 592 11214
imp 13525 89
all 13526
imp 13527 89
* 3054 5
+ 13529 127
= 13530 896
* 3054 1
+ 13532 17
= 13533 896
imp 13534 219
imp 13531 13535
imp 13528 13536
all 13537
all 13538
all 13539
all 12144
spec 611 394 2025
spec 13541 142 13542
spec 13540 17 13543
spec 13524 127 13544
spec 13510 1 13545
spec 13497 5 13546
mp 13490 13547 2025
mp 603 13548 2025
mp 600 13549 2025
mp 123 7510 13550
= 2119 2906
imp 13552 89
all 13553
imp 13554 89
= 13481 542
= 13484 542
imp 13557 294
imp 13556 13558
imp 13555 13559
= 2907 2982
imp 13561 89
all 13562
imp 13563 89
+ 12446 394
= 13565 549
+ 13504 142
= 13567 549
imp 13568 219
imp 13566 13569
imp 13564 13570
all 13571
= 2983 3054
imp 13573 89
all 13574
imp 13575 89
+ 12633 542
= 13577 720
imp 13578 13520
imp 13576 13579
all 13580
all 13581
spec 13540 127 13543
spec 13582 17 13583
spec 13572 5 13584
spec 13560 1 13585
mp 597 13586 2025
mp 600 13587 2025
mp 603 13588 2025
mp 219 13551 13589
subst 1399 5 1 13590 3712
subst 1205 1 5 13591 2088
refl 13475
law 13593
subst 13486 5 1 13592 13594
= 1 13491
refl 602
law 13597
subst 13596 602 394 2025 13598
subst 3610 602 13475 13595 13599
subst 13482 394 13475 13600 2025
mp 13476 13480 13601
mp 2518 2025 13602
intro 13603
gen 13604
mp 13474 2025 13605
intro 13606
dne 13607
mp 37 2025 13608
intro 13609
gen 13610
mp 620 2025 13611
intro 13612
dne 13613
intro 13614
mp 628 2025 2025
intro 13616
intro 13617
mp 630 2025 13618
intro 13619
dne 13620
mp 628 13615 13621
intro 13622
mp 317 2025 2025
intro 13624
intro 13625
mp 630 2025 13626
intro 13627
dne 13628
mp 317 13623 13629
intro 13630
mp 631 13631 2025
intro 13632
mp 621 2025 2025
intro 13634
intro 13635
mp 623 2025 13636
intro 13637
dne 13638
mp 621 13633 13639
intro 13640
intro 7410
intro 13642
mp 623 2025 13643
intro 13644
dne 13645
mp 616 13641 13646
intro 13647
mp 624 13648 2025
intro 13649
intro 13650
gen 13651
gen 13652
gen 13653
gen 13654
mp 637 13472 13655
intro 13656
s 13481
+ 13658 1
= 13659 13481
imp 13660 89
all 13661
imp 13662 89
spec 196 599 2025
+ 13491 1
= 13665 13481
imp 13666 89
all 13667
imp 13668 89
= 13659 13491
imp 13670 89
all 13671
imp 13672 89
* 2906 127
+ 13674 394
s 13675
+ 13676 1
+ 7934 142
= 13677 13678
imp 13679 89
all 13680
imp 13681 89
+ 13678 1
= 13683 5
imp 13684 89
all 13685
imp 13686 89
= 13677 5
imp 13688 89
all 13689
imp 13690 89
imp 13687 13691
imp 13682 13692
* 2982 142
+ 13694 542
s 13695
+ 13696 1
= 13697 17
imp 13698 89
all 13699
imp 13700 89
= 13697 5
imp 13702 89
all 13703
imp 13704 89
imp 123 13705
imp 13701 13706
all 13707
s 599
spec 140 13709 2025
spec 13708 602 13710
spec 13693 599 13711
+ 7921 593
+ 13713 1
= 13714 13491
imp 13715 89
all 13716
imp 13717 89
= 13659 13713
imp 13719 89
all 13720
imp 13721 89
+ 13674 2906
= 13677 13723
imp 13724 89
all 13725
imp 13726 89
+ 13723 1
= 13728 5
imp 13729 89
all 13730
imp 13731 89
imp 13732 13691
imp 13727 13733
+ 598 591
spec 13708 13735 13710
spec 13734 602 13736
+ 7921 591
+ 13738 1
= 13739 13713
imp 13740 89
all 13741
imp 13742 89
= 13659 13738
imp 13744 89
all 13745
imp 13746 89
+ 13674 593
= 13677 13748
imp 13749 89
all 13750
imp 13751 89
+ 13748 1
= 13753 5
imp 13754 89
all 13755
imp 13756 89
imp 13757 13691
imp 13752 13758
+ 598 313
spec 13708 13760 13710
spec 13759 13735 13761
= 13709 13760
= 13658 1
imp 13764 13691
spec 125 13709 2025
spec 13765 13760 13766
= 1 13738
addS 598 127
law 13769
refl 13760
law 13771
subst 13768 13760 13709 13770 13772
mp 13763 13767 13773
mp 13747 13762 13774
= 7922 7921
imp 13776 89
all 13777
imp 13778 89
+ 13674 1
= 13780 13674
imp 13781 89
all 13782
imp 13783 89
+ 13674 5
= 13753 13785
imp 13786 89
all 13787
imp 13788 89
imp 2127 13789
imp 13784 13790
+ 13694 1
= 13792 13694
imp 13793 89
all 13794
imp 13795 89
+ 13694 17
+ 13797 1
+ 13694 5
= 13798 13799
imp 13800 89
all 13801
imp 13802 89
imp 123 13803
imp 13796 13804
all 13805
* 3054 394
+ 13807 1
= 13808 127
imp 13809 89
all 13810
imp 13811 89
+ 13807 17
+ 13813 1
= 13814 150
imp 13815 89
all 13816
imp 13817 89
imp 123 13818
imp 13812 13819
all 13820
all 13821
spec 159 598 2025
spec 13822 598 13823
spec 13806 313 13824
spec 13791 591 13825
spec 107 598 2025
mp 13779 13826 13827
mp 597 13828 2025
mp 13743 13775 13829
mp 13722 13737 13830
+ 12330 1
= 13832 13491
imp 13833 89
all 13834
imp 13835 89
= 13714 12330
imp 13837 89
all 13838
imp 13839 89
= 13728 7934
imp 13841 89
all 13842
imp 13843 89
= 7935 5
imp 13845 89
all 13846
imp 13847 89
imp 13848 13732
imp 13844 13849
+ 13694 2982
+ 13851 1
= 13852 17
imp 13853 89
all 13854
imp 13855 89
= 13852 5
imp 13857 89
all 13858
imp 13859 89
imp 123 13860
imp 13856 13861
all 13862
spec 140 13735 2025
spec 13863 601 13864
spec 13850 602 13865
* 593 183
+ 13867 1
= 13868 12330
imp 13869 89
all 13870
imp 13871 89
= 13714 13867
imp 13873 89
all 13874
imp 13875 89
* 2906 313
= 13728 13877
imp 13878 89
all 13879
imp 13880 89
+ 13877 1
= 13882 5
imp 13883 89
all 13884
imp 13885 89
imp 13886 13732
imp 13881 13887
* 591 6
spec 13863 13889 13864
spec 13888 601 13890
= 13735 13889
= 13713 1
imp 13893 13732
spec 125 13735 2025
spec 13894 13889 13895
= 1 13867
mulS 591 5
law 13898
refl 13889
law 13900
subst 13897 13889 13735 13899 13901
mp 13892 13896 13902
mp 13876 13891 13903
= 2119 593
imp 13905 89
all 13906
imp 13907 89
= 2907 2906
imp 13909 89
all 13910
imp 13911 89
= 13882 12446
imp 13913 89
all 13914
imp 13915 89
imp 3542 13916
imp 13912 13917
= 2983 2982
imp 13919 89
all 13920
imp 13921 89
= 9168 12633
imp 13923 89
all 13924
imp 13925 89
imp 123 13926
imp 13922 13927
all 13928
= 3055 127
imp 13930 89
all 13931
imp 13932 89
* 3054 17
+ 13934 1
= 13935 163
imp 13936 89
all 13937
imp 13938 89
imp 123 13939
imp 13933 13940
all 13941
all 13942
spec 172 591 2025
spec 13943 591 13944
spec 13929 6 13945
spec 13918 1 13946
spec 107 591 2025
mp 13908 13947 13948
mp 201 13949 2025
mp 13872 13904 13950
mp 13840 13866 13951
= 602 602
spec 13834 17 2025
mp 13953 13954 13598
intro 13955
mp 13836 13952 13956
mp 13718 13831 13957
mp 13673 13712 13958
= 602 599
= 13491 1
imp 13961 13687
spec 125 602 2025
spec 13962 599 13963
= 1 13481
refl 599
law 13966
subst 13965 599 394 2025 13967
subst 13961 394 599 13968 2025
mp 13960 13964 13969
mp 13669 13959 13970
mp 13663 13664 13971
intro 13972
mp 201 13973 9925
intro 13974
dne 13975
intro 13976
intro 13977
intro 13978
gen 13979
gen 13980
gen 13981
gen 13982
gen 13983
gen 13984
mp 612 13657 13985
intro 13986
mp 219 8500 7101
imp 768 136
spec 125 5 2025
spec 13989 1 13990
subst 1205 1 5 2025 2088
mp 119 13991 13992
mp 123 2025 13993
intro 13994
mp 1321 13988 13995
intro 13996
gen 13997
gen 13998
mp 590 13987 13999
intro 14000
+ 5 347
= 14002 142
spec 4670 347 2025
* 5 458
+ 17 14005
= 14006 1
spec 5103 347 5104
subst 14007 348 142 13447 14008
mp 14003 14004 14009
intro 14010
mp 4672 2025 14011
intro 14012
gen 14013
mp 351 13442 14014
intro 14015
dne 14016
intro 14017
gen 14018
gen 14019
gen 14020
gen 14021
mp 587 14001 14022
intro 14023
* 1913 1
* 10797 17
s 14026
= 14025 14027
imp 14028 89
all 14029
imp 14030 89
imp 786 14031
all 14032
imp 14033 89
all 14034
imp 219 398
imp 259 14036
all 14037
* 2620 1
* 878 17
s 14040
= 14039 14041
imp 14042 89
all 14043
imp 14044 89
imp 453 14045
all 14046
imp 14047 89
all 14048
imp 14049 89
imp 14038 14050
imp 389 14051
spec 472 17 2025
spec 14052 5 14053
mp 523 14054 2025
mp 530 14055 2025
+ 10802 127
= 5 14057
imp 14058 89
all 14059
imp 14060 89
imp 14061 89
imp 13321 14062
imp 14063 89
imp 729 12581
imp 713 14065
all 14066
all 14067
imp 14068 89
imp 14064 14069
imp 14070 89
imp 14071 89
all 14072
imp 14073 89
s 13444
* 457 394
+ 14076 17
* 14075 14077
+ 394 14078
= 14079 492
imp 14080 89
all 14081
imp 14082 89
imp 14083 89
imp 490 14084
imp 14085 89
* 10829 127
s 14087
* 10828 549
+ 14089 142
* 14088 14090
+ 549 14091
= 14092 551
imp 14093 89
all 14094
imp 14095 89
imp 14096 89
imp 548 14097
imp 14098 89
imp 558 14099
imp 541 14100
all 14101
all 14102
imp 14103 89
imp 14086 14104
imp 14105 89
s 338
* 332 142
+ 14108 5
* 14107 14109
+ 142 14110
spec 14072 14111 2025
= 25 457
imp 14113 89
all 14114
imp 14115 89
spec 8030 332 8031
= 143 457
imp 14118 89
all 14119
imp 14120 89
imp 3099 136
imp 12095 14122
= 143 17
imp 14124 89
all 14125
imp 14126 89
imp 123 665
imp 14127 14128
all 14129
spec 140 5 2025
spec 14130 127 14131
spec 14123 332 14132
mp 4590 14133 2025
+ 862 1
= 14135 457
imp 14136 89
all 14137
imp 14138 89
= 143 862
imp 14140 89
all 14141
imp 14142 89
= 3091 1014
imp 14144 89
all 14145
imp 14146 89
+ 1014 1
= 14148 5
imp 14149 89
all 14150
imp 14151 89
imp 14152 3099
imp 14147 14153
spec 3113 2134 3114
spec 14154 332 14155
= 127 2134
spec 6971 2134 6972
= 1 862
spec 56 127 2025
refl 2134
law 14161
subst 14159 2134 127 14160 14162
mp 14157 14158 14163
mp 14143 14156 14164
= 14148 598
imp 14166 89
all 14167
imp 14168 89
imp 3099 14169
imp 12057 14170
= 246 593
imp 14172 89
all 14173
imp 14174 89
+ 2156 1
= 14176 12330
imp 14177 89
all 14178
imp 14179 89
imp 123 14180
imp 14175 14181
all 14182
= 14176 163
imp 14184 89
all 14185
imp 14186 89
imp 123 14187
imp 523 14188
all 14189
all 14190
spec 172 51 2025
spec 14191 183 14192
spec 14183 127 14193
spec 14171 127 14194
spec 250 17 2025
mp 12053 14195 14196
spec 107 127 2025
mp 8277 14197 14198
mp 14139 14165 14199
mp 14121 14134 14200
mp 14116 14117 14201
mp 490 2025 14202
* 1 14109
+ 14204 142
* 14205 333
+ 14206 5
= 14111 14207
spec 14081 14205 2025
s 500
* 14210 14077
+ 394 14211
* 1 14077
+ 14213 394
* 14214 458
+ 14215 17
= 14212 14216
s 13322
* 10796 542
+ 14219 5
* 14218 14220
+ 542 14221
* 1 14220
+ 14223 542
* 14224 10797
+ 14225 5
= 14222 14226
all 14227
s 13341
* 10828 17
+ 14230 5
* 14229 14231
+ 17 14232
* 1 14231
+ 14234 17
* 14235 10829
+ 14236 5
= 14233 14237
all 14238
all 14239
spec 485 332 2025
spec 14240 142 14241
spec 14228 5 14242
spec 14217 1 14243
mp 14208 14209 14244
intro 14245
mp 14083 14203 14246
intro 14247
mp 14086 2025 14248
= 13384 14091
imp 14250 89
all 14251
imp 14252 89
= 720 12952
imp 14254 89
all 14255
imp 14256 89
imp 14257 89
imp 12951 14258
imp 14259 89
* 914 1
= 14261 5
imp 14262 89
all 14263
imp 14264 89
+ 720 5
= 14266 12952
imp 14267 89
all 14268
imp 14269 89
imp 14270 89
imp 12951 14271
imp 14272 89
imp 14265 14273
imp 14260 14274
+ 14219 127
* 14027 14276
= 184 2930
imp 14278 89
all 14279
imp 14280 89
+ 2935 17
= 896 14282
imp 14283 89
all 14284
imp 14285 89
imp 14286 89
imp 14281 14287
imp 14288 89
* 2930 1
= 14290 5
imp 14291 89
all 14292
imp 14293 89
+ 896 5
= 14295 14282
imp 14296 89
all 14297
imp 14298 89
imp 14299 89
imp 14281 14300
imp 14301 89
imp 14294 14302
imp 14289 14303
all 14304
* 898 1
= 14306 5
imp 14307 89
all 14308
imp 14309 89
+ 903 5
= 14311 905
imp 14312 89
all 14313
imp 14314 89
imp 14315 89
imp 902 14316
imp 14317 89
imp 14310 14318
imp 912 14319
all 14320
all 14321
+ 949 5
= 14323 492
imp 14324 89
all 14325
imp 14326 89
imp 14327 89
imp 490 14328
imp 14329 89
imp 504 14330
imp 10918 14331
all 14332
all 14333
all 14334
spec 518 542 2025
spec 14335 394 14336
spec 14322 5 14337
spec 14305 1 14338
spec 14275 14277 14339
mp 558 14340 2025
= 13384 14088
imp 14342 89
all 14343
imp 14344 89
* 2906 549
s 14346
* 14347 142
s 14348
= 14261 14349
imp 14350 89
all 14351
imp 14352 89
* 14349 5
= 14261 14354
imp 14355 89
all 14356
imp 14357 89
imp 14353 14358
= 14290 17
imp 14360 89
all 14361
imp 14362 89
= 14290 69
imp 14364 89
all 14365
imp 14366 89
imp 14363 14367
all 14368
spec 279 1913 2025
spec 14369 14027 14370
spec 14359 14276 14371
* 2579 1
= 14373 14349
imp 14374 89
all 14375
imp 14376 89
imp 2397 14377
spec 14378 5 2025
mp 541 14379 2025
mp 14345 14372 14380
mp 14253 14341 14381
intro 14382
intro 14383
gen 14384
gen 14385
mp 14103 14249 14386
intro 14387
mp 14106 14112 14388
intro 14389
mp 14074 2025 14390
intro 14391
gen 14392
mp 14035 14056 14393
intro 14394
dne 14395
intro 14396
intro 14397
intro 14398
gen 14399
gen 14400
gen 14401
gen 14402
mp 582 14024 14403
intro 14404
mp 490 2025 2025
intro 14406
intro 14407
mp 498 2025 14408
intro 14409
dne 14410
mp 490 2025 14411
mp 496 2025 2025
intro 14413
intro 14414
mp 498 2025 14415
intro 14416
dne 14417
+ 542 17
= 14419 14057
imp 14420 89
all 14421
imp 14422 89
= 13322 17
imp 14424 89
all 14425
+ 549 127
+ 10834 142
= 14427 14428
imp 14429 89
all 14430
imp 14431 89
* 8 10797
+ 14433 127
= 14419 14434
spec 14430 8 2025
* 18 10829
+ 14437 142
= 2169 14438
* 5 10797
+ 14440 127
refl 542
law 14442
subst 3154 542 14441 2025 14443
* 17 10829
+ 14445 142
+ 14446 1
= 14447 14438
* 10829 5
= 1 14449
refl 13322
law 14451
subst 14450 13322 17 2025 14452
subst 1501 17 13322 14453 2032
+ 14446 14449
= 14455 1
* 1 4140
* 5 4140
* 5 394
+ 14459 127
+ 14458 14460
+ 5 14461
+ 4375 14462
+ 14457 14463
+ 1 14464
= 1 14438
= 14438 1
+ 14458 14459
+ 5 14468
+ 4375 14469
+ 14457 14470
+ 1 14471
+ 14472 127
* 5 4206
* 17 4206
+ 14475 5961
+ 17 14476
+ 6103 14477
+ 14474 14478
+ 5 14479
+ 14480 142
= 14481 1
+ 14471 127
+ 1 14483
+ 14479 142
+ 5 14485
= 14486 8
= 14485 1
+ 14470 127
+ 14457 14489
+ 14478 142
+ 14474 14491
+ 14474 1
= 14492 14493
= 14491 1
+ 14469 127
+ 4375 14496
+ 14477 142
+ 6103 14498
+ 6103 1
= 14499 14500
= 14498 1
+ 14468 127
+ 5 14503
+ 14476 142
+ 17 14505
= 14506 25
+ 14476 1
+ 5961 1
+ 14475 14509
= 14508 14510
* 542 549
* 127 14512
+ 14513 5
+ 14514 1
+ 14513 8
= 14515 14516
all 14517
spec 23 14458 2025
spec 14518 14459 14519
spec 14511 127 14520
refl 14504
law 14522
subst 14507 14503 14461 14521 14523
+ 14477 1
+ 17 14508
= 14525 14526
spec 9713 14468 9714
spec 14527 127 14528
subst 14502 14504 14462 14524 14529
refl 14497
law 14531
subst 14501 14496 14462 14530 14532
+ 14478 1
+ 6103 14525
= 14534 14535
+ 6105 5
+ 14537 1
+ 6105 8
= 14538 14539
all 14540
spec 23 4375 2025
spec 14541 14469 14542
spec 14536 127 14543
subst 14495 14497 14463 14533 14544
refl 14490
law 14546
subst 14494 14489 14463 14545 14547
+ 14479 1
+ 14474 14534
= 14549 14550
* 17 14512
+ 14552 5
+ 14553 1
+ 14552 8
= 14554 14555
all 14556
spec 23 14457 2025
spec 14557 14470 14558
spec 14551 127 14559
subst 14488 14490 14464 14548 14560
refl 14484
law 14562
subst 14487 14483 14464 14561 14563
+ 14480 1
+ 5 14549
= 14565 14566
spec 23 1 2025
spec 22 14471 14568
spec 14567 127 14569
subst 14482 14484 14465 14564 14570
= 14438 5969
= 14437 1
+ 4140 394
+ 51 14574
* 13 14575
+ 4206 542
+ 51 14577
* 6800 14578
= 14579 1
+ 14457 4375
+ 1 14581
+ 14582 14469
+ 14474 6103
+ 5 14584
+ 14585 14477
= 14586 1
+ 14581 14469
+ 1 14588
+ 14584 14477
+ 5 14590
= 14591 8
+ 14584 1
+ 14474 14500
= 14593 14594
spec 14557 4375 14558
spec 14595 14469 14596
refl 14589
law 14598
subst 14592 14588 14471 14597 14599
+ 14585 1
+ 5 14593
= 14601 14602
spec 22 14581 14568
spec 14603 14469 14604
subst 14587 14589 14472 14600 14605
* 1 14575
* 5 14575
+ 14607 14608
* 5 14578
* 17 14578
+ 14610 14611
= 14612 1
+ 14582 14608
+ 14585 14611
= 14615 14601
= 14611 1
* 5 14574
+ 9395 14618
* 17 14577
+ 3906 14620
= 14621 1
+ 5 14618
+ 17 14620
= 14624 25
+ 4206 1
* 17 14626
+ 14475 70
= 14627 14628
* 127 8
+ 163 268
= 14630 14631
all 14632
spec 74 5 2025
spec 14633 4140 14634
spec 14629 394 14635
refl 14623
law 14637
subst 14625 14618 14468 14636 14638
+ 1 14620
= 14621 14640
refl 14619
law 14642
subst 14641 9395 5 8095 14643
subst 14622 14623 14469 14639 14644
* 17 246
+ 3906 70
= 14646 14647
spec 14633 51 14634
spec 14648 14574 14649
subst 14617 14619 14469 14645 14650
refl 14614
law 14652
subst 14616 14608 14469 14651 14653
+ 1 14611
= 14612 14655
= 14610 1
* 1 14574
+ 52 14658
* 5 14577
+ 9395 14660
= 14661 1
+ 1 14658
+ 5 14660
= 14664 8
* 5 14626
+ 14474 59
= 14666 14667
spec 73 4140 9406
spec 14668 394 14669
refl 14663
law 14671
subst 14665 14658 14581 14670 14672
+ 1 14660
= 14661 14674
refl 14659
law 14676
subst 14675 52 1 9399 14677
subst 14662 14663 14582 14673 14678
spec 9405 14574 9407
subst 14657 14659 14582 14679 14680
refl 14609
law 14682
subst 14656 14607 14582 14681 14683
subst 14613 14614 14583 14654 14684
* 6800 1
+ 59 70
= 14686 14687
spec 80 1 2025
spec 79 5 14689
spec 14688 14575 14690
subst 14580 14609 14583 14685 14691
subst 14580 14583 14472 14606 14692
* 13 10797
* 6800 10829
= 14695 14686
= 10829 1
+ 14574 51
+ 14577 51
= 14699 1
+ 51 394
+ 4140 14701
+ 4206 246
+ 51 14626
= 14703 14704
+ 14512 8
+ 14512 1
+ 5 14707
= 14706 14708
all 14709
spec 34 4140 2025
spec 14710 51 14711
spec 14705 394 14712
+ 394 51
+ 4140 14714
+ 542 51
+ 4206 14716
= 14717 14626
spec 6456 51 6457
refl 14715
law 14720
subst 14718 14714 14701 14719 14721
+ 14577 1
+ 4206 3102
= 14723 14724
+ 14512 5
+ 14726 1
= 14727 14706
all 14728
spec 23 4140 2025
spec 14729 394 14730
spec 14725 51 14731
subst 14700 14715 14702 14722 14732
subst 14700 14702 14575 14713 14733
s 14574
= 1 14699
+ 14574 0
s 14737
+ 14577 0
s 14739
= 14740 208
add0 14574
law 14742
refl 14738
law 14744
subst 14741 14737 14574 14743 14745
addS 14574 0
law 14747
subst 14700 14738 14735 14746 14748
refl 14698
law 14750
subst 14736 14698 14735 14749 14751
= 10829 208
= 10828 1
* 9075 394
* 14701 542
= 14756 1
+ 394 4140
spec 6456 4140 6457
+ 1014 4140
+ 847 4206
+ 1 4206
= 14761 14762
spec 56 394 2025
refl 14760
law 14765
subst 14763 1014 394 14764 14766
* 14701 1
+ 55 1588
= 14768 14769
spec 9101 142 9102
spec 14770 394 14771
subst 14757 14760 14758 14767 14772
subst 14757 14758 14574 14759 14773
= 10828 5988
= 593 1
spec 6095 51 6096
= 1 14714
= 14714 1
+ 394 0
s 14780
= 14781 208
add0 142
law 14783
refl 9113
law 14785
subst 14782 9112 142 14784 14786
addS 142 0
law 14788
subst 14779 9113 591 14787 14789
refl 9109
law 14791
subst 14778 9109 591 14790 14792
subst 14776 9109 9075 14777 14793
refl 10796
law 14795
subst 14775 591 9075 14794 14796
subst 14754 14755 14574 14774 14797
refl 10797
law 14799
subst 14753 10796 14574 14798 14800
subst 14697 14735 14698 14752 14801
subst 14697 14698 14575 14734 14802
refl 14694
law 14804
subst 14696 10797 14575 14803 14805
= 14437 10834
refl 14433
law 14808
subst 14807 8 13 6822 14809
subst 14573 14694 14576 14806 14810
subst 14573 14576 14472 14693 14811
refl 14434
law 14813
subst 14572 14433 14472 14812 14814
subst 14467 14473 14465 14571 14815
subst 14466 14434 14465 14816 14814
+ 14462 14582
+ 5961 142
+ 14475 14819
+ 17 14820
+ 14821 14585
= 14822 1
+ 4375 14461
+ 14457 14824
+ 1 14825
+ 5 14826
+ 6103 14820
+ 14474 14828
+ 5 14829
+ 17 14830
= 14831 1
+ 5 14825
+ 1 14833
+ 17 14829
+ 5 14835
= 14836 8
= 14835 1
+ 5 14824
+ 14457 14839
+ 17 14828
+ 14474 14841
= 14842 14493
+ 17 14500
+ 6103 25
= 14844 14845
spec 9698 4375 9699
spec 14846 14461 14847
refl 14840
law 14849
subst 14843 14839 14463 14848 14850
+ 17 14493
+ 14474 25
= 14852 14853
spec 9698 14457 9699
spec 14854 14824 14855
subst 14838 14840 14464 14851 14856
refl 14834
law 14858
subst 14837 14833 14464 14857 14859
spec 9698 1 9699
spec 32 14825 14861
subst 14832 14834 14465 14860 14862
+ 14461 14582
+ 5 14864
+ 14820 14585
+ 17 14866
= 14867 25
= 14866 1
+ 4375 14460
+ 14457 14870
+ 1 14871
+ 14458 14872
+ 6103 14819
+ 14474 14874
+ 5 14875
+ 14475 14876
= 14877 1
+ 14458 14871
+ 1 14879
+ 14475 14875
+ 5 14881
= 14882 8
= 14881 1
+ 14458 14870
+ 14457 14885
+ 14475 14874
+ 14474 14887
= 14888 14493
+ 14475 14500
+ 14475 1
+ 6103 14891
= 14890 14892
+ 14513 1
+ 5 14894
= 14516 14895
all 14896
spec 34 14458 2025
spec 14897 4375 14898
spec 14893 14460 14899
refl 14886
law 14901
subst 14889 14885 14824 14900 14902
+ 14475 14493
+ 14474 14891
= 14904 14905
spec 14897 14457 14898
spec 14906 14870 14907
subst 14884 14886 14825 14903 14908
refl 14880
law 14910
subst 14883 14879 14825 14909 14911
+ 14475 8
+ 5 14891
= 14913 14914
spec 14897 1 14898
spec 14915 14871 14916
subst 14878 14880 14826 14912 14917
+ 14460 14582
+ 14458 14919
+ 14819 14585
+ 14475 14921
= 14922 14891
= 14921 1
+ 4375 127
+ 14457 14925
+ 1 14926
+ 14459 14927
+ 6103 142
+ 14474 14929
+ 5 14930
+ 5961 14931
= 14932 1
+ 14459 14926
+ 1 14934
+ 5961 14930
+ 5 14936
= 14937 8
= 14936 1
+ 14459 14925
+ 14457 14940
+ 5961 14929
+ 14474 14942
= 14943 14493
+ 5961 14500
+ 6103 14509
= 14945 14946
+ 6031 8
+ 6031 1
+ 5 14949
= 14948 14950
all 14951
spec 34 14459 2025
spec 14952 4375 14953
spec 14947 127 14954
refl 14941
law 14956
subst 14944 14940 14870 14955 14957
+ 5961 14493
+ 14474 14509
= 14959 14960
spec 14952 14457 14953
spec 14961 14925 14962
subst 14939 14941 14871 14958 14963
refl 14935
law 14965
subst 14938 14934 14871 14964 14966
+ 5961 8
+ 5 14509
= 14968 14969
spec 14952 1 14953
spec 14970 14926 14971
subst 14933 14935 14872 14967 14972
+ 127 14582
+ 14459 14974
+ 142 14585
+ 5961 14976
= 14977 14509
= 14976 1
+ 127 14581
+ 1 14980
+ 142 14584
+ 5 14982
= 14983 8
= 14982 1
+ 127 4375
+ 14457 14986
+ 142 6103
+ 14474 14988
= 14989 14493
spec 5970 4375 5971
refl 14987
law 14992
subst 14990 14986 14925 14991 14993
+ 142 14493
+ 14474 143
= 14995 14996
+ 394 8
+ 5 3091
= 14998 14999
all 15000
spec 34 127 2025
spec 15001 14457 15002
spec 14997 4375 15003
subst 14985 14987 14926 14994 15004
refl 14981
law 15006
subst 14984 14980 14926 15005 15007
+ 142 8
+ 5 143
= 15009 15010
spec 15001 1 15002
spec 15011 14581 15012
subst 14979 14981 14927 15008 15013
refl 14975
law 15015
subst 14978 14974 14927 15014 15016
+ 14819 1
+ 5961 143
= 15018 15019
+ 6031 5
+ 15021 1
= 15022 14948
all 15023
spec 23 14459 2025
spec 15024 127 15025
spec 15020 14582 15026
subst 14924 14975 14928 15017 15027
subst 14924 14928 14872 14973 15028
refl 14920
law 15030
subst 14923 14919 14872 15029 15031
+ 14820 1
+ 14475 15018
= 15033 15034
spec 14518 14460 14519
spec 15035 14582 15036
subst 14869 14920 14873 15032 15037
subst 14869 14873 14826 14918 15038
refl 14865
law 15040
subst 14868 14864 14826 15039 15041
+ 14821 1
+ 17 15033
= 15043 15044
spec 9713 14461 9714
spec 15045 14582 15046
subst 14823 14865 14827 15042 15047
subst 14823 14827 14465 14863 15048
+ 14462 13322
+ 14821 14449
= 15051 15043
= 14449 1
* 14575 1
* 14578 5
= 15055 1
* 14574 1
+ 55 15057
* 14577 5
+ 8745 15059
= 15060 1
+ 1 15057
+ 5 15059
= 15063 8
= 15059 1
+ 4424 1588
* 4206 5
+ 15067 4219
= 15068 1
+ 14457 1588
+ 14474 4219
= 15071 14493
= 3005 5988
spec 66 394 2025
spec 15073 1 15074
refl 15070
law 15076
subst 15072 1588 4375 15075 15077
= 15068 7121
= 15067 1
* 142 4375
* 394 6103
= 15082 1
* 2533 394
* 14459 1
* 5 1588
= 15085 15086
spec 85 142 4493
spec 15087 394 15088
* 1620 394
* 1586 542
= 15091 5988
spec 4376 1 4377
refl 15090
law 15094
subst 15092 1620 2533 15093 15095
= 1 15091
spec 9951 1 9952
spec 4409 394 15098
subst 15097 15090 15081 15099 15095
subst 15083 15090 15084 15096 15100
subst 15083 15084 14457 15089 15101
* 394 4219
= 15103 1588
refl 4425
law 15105
subst 15104 1588 4375 15075 15106
* 4206 1
* 394 3005
= 15108 15109
spec 9951 394 9952
spec 15110 1 15111
subst 15080 4425 15081 15107 15112
subst 15080 15081 14457 15102 15113
refl 15066
law 15115
subst 15079 4424 14457 15114 15116
subst 15069 15070 14581 15078 15117
* 14577 1
+ 15108 3005
= 15119 15120
* 14726 1
* 14512 1
+ 15123 59
= 15122 15124
all 15125
spec 80 4140 2025
spec 15126 394 15127
spec 15121 1 15128
subst 15065 15066 14581 15118 15129
refl 15062
law 15131
subst 15064 15057 14581 15130 15132
+ 1 15059
= 15060 15134
refl 15058
law 15136
subst 15135 55 1 8798 15137
subst 15061 15062 14582 15133 15138
* 14578 1
+ 55 15119
= 15140 15141
spec 9101 14574 9102
spec 15142 1 15143
subst 15056 15058 14582 15139 15144
= 14449 64
subst 15146 10797 14575 14803 14452
subst 15053 15054 14582 15145 15147
refl 15050
law 15149
subst 15052 13322 14582 15148 15150
+ 1 14449
= 14455 15152
= 14446 1
= 14446 5969
= 14445 1
= 14445 70
refl 14440
law 15158
subst 15157 10797 14575 14803 15159
subst 15156 14608 14469 14651 15160
refl 14441
law 15162
subst 15155 14440 14469 15161 15163
subst 15154 14496 14462 14530 15164
+ 14441 13322
refl 15166
law 15167
subst 15153 14441 14462 15165 15168
subst 14456 15050 14818 15151 15169
subst 14456 14818 14465 15049 15170
subst 14456 14465 14434 14817 15171
subst 14448 13322 17 14454 15172
subst 14439 14441 542 14444 15173
mp 14435 14436 15174
intro 15175
mp 14432 2025 15176
intro 15177
gen 15178
mp 14426 2025 15179
intro 15180
dne 15181
mp 14423 2025 15182
intro 15183
gen 15184
mp 495 14418 15185
intro 15186
dne 15187
mp 509 14412 15188
intro 15189
intro 15190
intro 15191
gen 15192
gen 15193
gen 15194
gen 15195
gen 15196
mp 519 14405 15197
intro 15198
* 696 752
+ 127 15200
= 15201 1
* 1 2531
* 17 8112
* 1 15204
+ 17 929
+ 5 15206
+ 15205 15207
+ 4477 15208
+ 15203 15209
+ 64 15210
* 5 752
+ 15212 127
* 15213 591
+ 15214 17
= 1 15215
= 15215 1
+ 15205 15206
+ 4477 15218
+ 15203 15219
+ 64 15220
+ 15221 5
* 5 945
* 127 8158
* 5 15224
+ 127 2529
+ 15225 15226
+ 4380 15227
+ 15223 15228
+ 1069 15229
+ 15230 17
= 15231 1
+ 15220 5
+ 64 15233
+ 15229 17
+ 1069 15235
+ 1069 1
= 15236 15237
= 15235 1
+ 15219 5
+ 15203 15240
+ 15228 17
+ 15223 15242
+ 15223 1
= 15243 15244
= 15242 1
+ 15218 5
+ 4477 15247
+ 15227 17
+ 4380 15249
+ 4380 1
= 15250 15251
= 15249 1
+ 15206 5
+ 15205 15254
+ 15226 17
+ 15225 15256
+ 15225 1
= 15257 15258
= 15256 1
+ 5 929
+ 17 15261
+ 127 25
+ 17 128
= 15263 15264
all 15011
spec 34 17 2025
spec 15266 5 15267
spec 15265 929 15268
+ 929 5
+ 17 15270
+ 2529 17
+ 127 15272
= 15273 128
+ 2529 1
+ 1 2529
= 15275 15276
spec 15 929 2025
spec 15277 5 15278
refl 15271
law 15280
subst 15274 15270 15261 15279 15281
+ 15226 1
+ 127 15275
= 15283 15284
= 6861 15009
all 15286
spec 23 17 2025
spec 15287 929 15288
spec 15285 5 15289
subst 15260 15271 15262 15282 15290
subst 15260 15262 15207 15269 15291
refl 15255
law 15293
subst 15259 15254 15207 15292 15294
+ 15227 1
+ 15225 15283
= 15296 15297
* 142 8258
* 17 15299
+ 15300 5
+ 15301 1
+ 15300 8
= 15302 15303
all 15304
spec 23 15205 2025
spec 15305 15206 15306
spec 15298 5 15307
subst 15253 15255 15208 15295 15308
refl 15248
law 15310
subst 15252 15247 15208 15309 15311
+ 15228 1
+ 4380 15296
= 15313 15314
* 17 4140
+ 15316 5
+ 15317 1
+ 15316 8
= 15318 15319
all 15320
spec 23 4477 2025
spec 15321 15218 15322
spec 15315 5 15323
subst 15246 15248 15209 15312 15324
refl 15241
law 15326
subst 15245 15240 15209 15325 15327
+ 15229 1
+ 15223 15313
= 15329 15330
* 17 4056
+ 15332 5
+ 15333 1
+ 15332 8
= 15334 15335
all 15336
spec 23 15203 2025
spec 15337 15219 15338
spec 15331 5 15339
subst 15239 15241 15210 15328 15340
refl 15234
law 15342
subst 15238 15233 15210 15341 15343
+ 15230 1
+ 1069 15329
= 15345 15346
+ 15270 1
+ 929 8
= 15348 15349
all 15350
spec 23 64 2025
spec 15351 15220 15352
spec 15347 5 15353
subst 15232 15234 15211 15344 15354
= 15215 42
= 15214 1
+ 4477 17
+ 64 15358
* 15359 9073
+ 4380 127
+ 1069 15361
* 15362 9075
= 15363 1
+ 64 15203
+ 15365 15219
+ 1069 15223
+ 15367 1
+ 1069 15244
= 15368 15369
spec 15351 15203 15352
spec 15370 15219 15371
* 64 9073
* 15358 9073
+ 15373 15374
* 1069 9075
* 15361 9075
+ 15376 15377
= 15378 1
+ 15365 15374
+ 15367 15377
= 15381 15368
= 15377 1
+ 4477 15205
+ 15384 15206
+ 4380 15225
+ 15386 1
+ 4380 15258
= 15387 15388
spec 15321 15205 15322
spec 15389 15206 15390
* 4477 9073
* 17 9073
+ 15392 15393
* 4380 9075
* 127 9075
+ 15395 15396
= 15397 1
+ 15384 15393
+ 15386 15396
= 15400 15387
= 15396 1
+ 3906 929
* 127 51
+ 15404 2529
= 15405 15276
refl 15403
law 15407
subst 15406 3906 17 3907 15408
* 127 246
+ 15404 268
= 15410 15411
* 142 8
+ 761 1620
= 15413 15414
all 15415
spec 74 17 2025
spec 15416 51 15417
spec 15412 127 15418
subst 15402 15403 15206 15409 15419
refl 15399
law 15421
subst 15401 15393 15206 15420 15422
+ 1 15396
= 15397 15424
= 15395 1
* 4477 51
* 4477 127
+ 15427 15428
* 4380 51
* 4380 142
+ 15430 15431
= 15432 1
+ 4477 15428
+ 4380 15431
= 15435 15251
= 15431 1
* 929 127
* 1 15438
* 2529 142
* 5 15440
= 15441 59
spec 4545 127 4546
refl 15439
law 15444
subst 15442 15438 15204 15443 15445
* 4380 1
* 5 4543
= 15447 15448
spec 85 929 4493
spec 15449 127 15450
subst 15437 15439 15205 15446 15451
refl 15434
law 15453
subst 15436 15428 15205 15452 15454
+ 1 15431
= 15432 15456
spec 53 4477 2025
refl 15429
law 15459
subst 15457 15427 4477 15458 15460
subst 15433 15434 15384 15455 15461
* 4380 246
+ 15430 15447
= 15463 15464
* 15316 8
* 15316 5
* 15316 1
+ 15467 15468
= 15466 15469
all 15470
spec 74 4477 2025
spec 15471 51 15472
spec 15465 127 15473
subst 15426 15429 15384 15462 15474
refl 15394
law 15476
subst 15425 15392 15384 15475 15477
subst 15398 15399 15385 15423 15478
* 15361 1
+ 15447 268
= 15480 15481
* 15317 1
+ 15468 59
= 15483 15484
all 15485
spec 80 4477 2025
spec 15486 17 15487
spec 15482 9073 15488
subst 15383 15394 15385 15479 15489
subst 15383 15385 15219 15391 15490
refl 15380
law 15492
subst 15382 15374 15219 15491 15493
+ 1 15377
= 15378 15495
= 15376 1
* 64 51
* 64 127
+ 15498 15499
* 1069 51
* 1069 142
+ 15501 15502
= 15503 1
+ 64 15499
+ 1069 15502
= 15506 15237
* 1069 1
* 5 70
= 15508 15509
spec 85 5 4493
spec 15510 127 15511
refl 15505
law 15513
subst 15507 15499 15203 15512 15514
+ 1 15502
= 15503 15516
spec 53 64 2025
refl 15500
law 15519
subst 15517 15498 64 15518 15520
subst 15504 15505 15365 15515 15521
* 1069 246
+ 15501 15508
= 15523 15524
* 929 8
* 929 5
+ 15527 4515
= 15526 15528
all 15529
spec 74 64 2025
spec 15530 51 15531
spec 15525 127 15532
subst 15497 15500 15365 15522 15533
refl 15375
law 15535
subst 15496 15373 15365 15534 15536
subst 15379 15380 15366 15494 15537
* 15362 1
+ 15508 15480
= 15539 15540
* 15270 1
+ 4515 59
= 15542 15543
all 15544
spec 80 64 2025
spec 15545 15358 15546
spec 15541 9073 15547
subst 15364 15375 15366 15538 15548
subst 15364 15366 15221 15372 15549
* 15359 313
* 15362 591
= 15552 15539
refl 15551
law 15554
subst 15553 313 9073 9124 15555
* 1 591
= 15214 15557
= 15213 1
+ 64 4477
+ 15560 17
+ 1069 4380
+ 15562 1
+ 1069 15251
= 15563 15564
spec 15351 4477 15352
spec 15565 17 15566
= 15213 2169
= 15212 1
* 1 15261
* 5 25
+ 1069 59
= 15571 15572
spec 73 5 9406
spec 15573 929 15574
= 15212 59
= 752 1
= 752 42
refl 475
law 15579
subst 15578 378 929 2539 15580
subst 15577 15270 15261 15279 15581
refl 478
law 15583
subst 15576 475 15261 15582 15584
subst 15569 15570 15560 15575 15585
refl 479
law 15587
subst 15568 478 15560 15586 15588
subst 15559 15561 15359 15567 15589
refl 480
law 15591
subst 15558 479 15359 15590 15592
subst 15357 15551 15360 15556 15593
subst 15357 15360 15221 15550 15594
refl 481
law 15596
subst 15356 480 15221 15595 15597
subst 15217 15222 15211 15355 15598
subst 15216 481 15211 15599 15597
+ 15205 15261
+ 4477 15601
+ 15203 15602
+ 64 15603
+ 17 15604
+ 17 2529
+ 15225 15606
+ 4380 15607
+ 15223 15608
+ 1069 15609
+ 127 15610
= 15611 1
+ 17 15603
+ 64 15613
+ 127 15609
+ 1069 15615
= 15616 15237
= 15615 1
+ 17 15602
+ 15203 15619
+ 127 15608
+ 15223 15621
= 15622 15244
= 15621 1
+ 17 15601
+ 4477 15625
+ 127 15607
+ 4380 15627
= 15628 15251
= 15627 1
+ 15205 15262
+ 127 15606
+ 15225 15632
= 15633 15258
refl 15631
law 15635
subst 15634 15262 15207 15269 15636
+ 127 15258
+ 15225 128
= 15638 15639
spec 15266 15205 15267
spec 15640 15261 15641
subst 15630 15631 15208 15637 15642
refl 15626
law 15644
subst 15629 15625 15208 15643 15645
+ 127 15251
+ 4380 128
= 15647 15648
spec 15266 4477 15267
spec 15649 15601 15650
subst 15624 15626 15209 15646 15651
refl 15620
law 15653
subst 15623 15619 15209 15652 15654
+ 127 15244
+ 15223 128
= 15656 15657
spec 15266 15203 15267
spec 15658 15602 15659
subst 15618 15620 15210 15655 15660
refl 15614
law 15662
subst 15617 15613 15210 15661 15663
+ 127 15237
+ 1069 128
= 15665 15666
spec 15266 64 15267
spec 15667 15603 15668
subst 15612 15614 15211 15664 15669
= 15201 128
= 15200 1
+ 1 3871
+ 51 15673
* 15674 15261
+ 5 4098
+ 51 15676
* 15677 15606
= 15678 1
+ 15203 15384
+ 64 15680
+ 15261 15681
+ 15223 15386
+ 1069 15683
+ 15606 15684
= 15685 1
+ 15205 929
+ 4477 15687
+ 15203 15688
+ 64 15689
+ 5 15690
+ 15225 2529
+ 4380 15692
+ 15223 15693
+ 1069 15694
+ 17 15695
= 15696 1
+ 5 15689
+ 64 15698
+ 17 15694
+ 1069 15700
= 15701 15237
= 15700 1
+ 5 15688
+ 15203 15704
+ 17 15693
+ 15223 15706
= 15707 15244
= 15706 1
+ 5 15687
+ 4477 15710
+ 17 15692
+ 4380 15712
= 15713 15251
+ 17 15258
+ 15225 25
= 15715 15716
spec 9698 15205 9699
spec 15717 929 15718
refl 15711
law 15720
subst 15714 15710 15601 15719 15721
+ 17 15251
+ 4380 25
= 15723 15724
spec 9698 4477 9699
spec 15725 15687 15726
subst 15709 15711 15602 15722 15727
refl 15705
law 15729
subst 15708 15704 15602 15728 15730
+ 17 15244
+ 15223 25
= 15732 15733
spec 9698 15203 9699
spec 15734 15688 15735
subst 15703 15705 15603 15731 15736
refl 15699
law 15738
subst 15702 15698 15603 15737 15739
+ 17 15237
+ 1069 25
= 15741 15742
spec 9698 64 9699
spec 15743 15689 15744
subst 15697 15699 15604 15740 15745
+ 929 15681
+ 5 15747
+ 2529 15684
+ 17 15749
= 15750 25
= 15749 1
+ 929 15680
+ 64 15753
+ 2529 15683
+ 1069 15755
= 15756 15237
= 15755 1
+ 929 15384
+ 15203 15759
+ 2529 15386
+ 15223 15761
= 15762 15244
= 15761 1
+ 929 15205
+ 4477 15765
+ 2529 15225
+ 4380 15767
= 15768 15251
spec 15277 15205 15278
refl 15766
law 15771
subst 15769 15765 15687 15770 15772
+ 2529 15251
+ 4380 15275
= 15774 15775
+ 4140 8
+ 4140 1
+ 5 15778
= 15777 15779
all 15780
spec 34 929 2025
spec 15781 4477 15782
spec 15776 15205 15783
subst 15764 15766 15688 15773 15784
refl 15760
law 15786
subst 15763 15759 15688 15785 15787
+ 2529 15244
+ 15223 15275
= 15789 15790
spec 15781 15203 15782
spec 15791 15384 15792
subst 15758 15760 15689 15788 15793
refl 15754
law 15795
subst 15757 15753 15689 15794 15796
+ 2529 15237
+ 1069 15275
= 15798 15799
spec 15781 64 15782
spec 15800 15680 15801
subst 15752 15754 15690 15797 15802
refl 15748
law 15804
subst 15751 15747 15690 15803 15805
+ 15606 1
+ 17 15275
= 15807 15808
spec 9713 929 9714
spec 15809 15681 15810
subst 15686 15748 15691 15806 15811
subst 15686 15691 15604 15746 15812
* 51 15261
* 15673 15261
+ 15814 15815
* 51 15606
* 15676 15606
+ 15817 15818
= 15819 1
+ 15261 15815
+ 15606 15818
= 15822 15807
= 15818 1
+ 15203 15205
+ 15560 15825
+ 15223 15225
+ 15562 15827
= 15828 1
+ 4477 15825
+ 64 15830
+ 4380 15827
+ 1069 15832
= 15833 15237
+ 4380 15244
+ 15223 15251
= 15835 15836
+ 15316 1
+ 5 15838
= 15319 15839
all 15840
spec 34 4477 2025
spec 15841 15203 15842
spec 15837 15205 15843
refl 15831
law 15845
subst 15834 15830 15680 15844 15846
spec 15565 15825 15566
subst 15829 15831 15681 15847 15848
* 3871 15261
+ 15570 15850
* 5 15606
* 4098 15606
+ 15852 15853
= 15854 1
+ 15560 15850
+ 15562 15853
= 15857 15563
= 15853 1
* 3871 5
* 3871 929
+ 15860 15861
* 4098 17
* 4098 2529
+ 15863 15864
= 15865 1
+ 15203 15861
+ 15223 15864
= 15868 15244
= 15864 1
* 127 929
* 1 15871
* 142 2529
* 5 15873
= 15874 59
= 15873 1
* 378 127
* 751 142
= 15878 2533
refl 15877
law 15880
subst 15879 378 929 2539 15881
= 1 15878
* 142 268
= 4464 15884
spec 4410 17 4411
spec 15885 127 15886
subst 15883 15877 15871 15887 15881
subst 15876 15877 15438 15882 15888
subst 15876 15438 15204 15443 15889
refl 15872
law 15891
subst 15875 15871 15204 15890 15892
spec 4492 929 4494
subst 15870 15872 15205 15893 15894
refl 15867
law 15896
subst 15869 15861 15205 15895 15897
+ 1 15864
= 15865 15899
= 15863 1
* 1 163
* 5 161
= 15903 59
refl 15902
law 15905
subst 15904 163 2531 2536 15906
spec 4492 5 4494
subst 15901 15902 15203 15907 15908
refl 15862
law 15910
subst 15900 15860 15203 15909 15911
subst 15866 15867 15825 15898 15912
* 4098 25
+ 15863 4490
= 15914 15915
* 1787 8
* 1787 5
* 1787 1
+ 15918 15919
= 15917 15920
all 15921
spec 74 3871 2025
spec 15922 5 15923
spec 15916 929 15924
subst 15859 15862 15825 15913 15925
refl 15856
law 15927
subst 15858 15850 15825 15926 15928
+ 1 15853
= 15854 15930
refl 15851
law 15932
subst 15931 15570 15560 15575 15933
subst 15855 15856 15826 15929 15934
* 15676 1
+ 59 4490
= 15936 15937
spec 79 3871 14689
spec 15938 15261 15939
subst 15824 15851 15826 15935 15940
subst 15824 15826 15681 15849 15941
refl 15821
law 15943
subst 15823 15815 15681 15942 15944
+ 1 15818
= 15819 15946
= 15817 1
* 51 929
+ 8745 15949
* 51 2529
+ 2156 15951
= 15952 1
+ 5 15949
+ 17 15951
= 15955 25
spec 56 929 2025
refl 15954
law 15958
subst 15956 15949 929 15957 15959
+ 1 15951
= 15952 15961
refl 15950
law 15963
subst 15962 8745 5 9089 15964
subst 15953 15954 15261 15960 15965
* 51 25
+ 2156 55
= 15967 15968
spec 9436 5 9437
spec 15969 929 15970
subst 15948 15950 15261 15966 15971
refl 15816
law 15973
subst 15947 15814 15261 15972 15974
subst 15820 15821 15682 15945 15975
* 15677 1
+ 55 15936
= 15977 15978
spec 9101 15673 9102
spec 15979 15261 15980
subst 15679 15816 15682 15976 15981
subst 15679 15682 15604 15813 15982
* 15674 475
* 15677 752
= 15985 15977
refl 15984
law 15987
subst 15986 475 15261 15582 15988
* 1 752
= 15200 15990
= 696 1
+ 15673 51
+ 15676 51
= 15994 1
+ 51 3871
+ 1 15996
+ 5 246
= 15998 9377
spec 34 1 2025
spec 33 51 16000
spec 15999 3871 16001
+ 3871 51
+ 1 16003
+ 4098 51
+ 5 16005
= 16006 8
+ 4098 1
+ 1 4098
= 16008 16009
spec 15 3871 2025
spec 16010 51 16011
refl 16004
law 16013
subst 16007 16003 15996 16012 16014
+ 15676 1
+ 5 16008
= 16016 16017
spec 22 3871 14568
spec 16018 51 16019
subst 15995 16004 15997 16015 16020
subst 15995 15997 15674 16002 16021
s 15673
= 1 15994
+ 15673 0
s 16025
+ 15676 0
s 16027
= 16028 208
add0 15673
law 16030
refl 16026
law 16032
subst 16029 16025 15673 16031 16033
addS 15673 0
law 16035
subst 15995 16026 16023 16034 16036
refl 15993
law 16038
subst 16024 15993 16023 16037 16039
= 696 208
= 598 1
* 9073 1
* 9075 5
= 16044 1
+ 55 268
+ 8745 761
= 16047 1
+ 1 268
+ 5 761
= 16050 8
refl 16049
law 16052
subst 16051 268 3871 4499 16053
+ 1 761
= 16047 16055
refl 16046
law 16057
subst 16056 55 1 8798 16058
subst 16048 16049 15673 16054 16059
spec 9096 1 9103
subst 16045 16046 15673 16060 16061
= 598 64
refl 318
law 16064
subst 16063 313 9073 9124 16065
subst 16042 16043 15673 16062 16066
refl 474
law 16068
subst 16041 318 15673 16067 16069
subst 15992 16023 15993 16040 16070
subst 15992 15993 15674 16022 16071
refl 476
law 16073
subst 15991 474 15674 16072 16074
subst 15672 15984 15675 15989 16075
subst 15672 15675 15604 15983 16076
refl 477
law 16078
subst 15671 476 15604 16077 16079
subst 15202 15605 15211 15670 16080
subst 15202 15211 481 15600 16081
gen 16082
gen 16083
gen 16084
gen 16085
mp 486 15199 16086
intro 16087
imp 453 14031
all 16089
imp 16090 89
all 16091
imp 16092 89
imp 219 16093
all 16094
spec 16094 1 2025
mp 107 16096 8841
intro 16097
imp 317 14031
all 16099
imp 16100 89
all 16101
imp 16102 89
imp 409 16103
imp 16094 16104
all 16105
imp 2702 464
all 16107
imp 16108 89
all 16109
imp 16110 89
imp 112 16111
ind 16094
s 12104
* 16114 1
* 333 0
s 16116
= 16115 16117
imp 16118 89
all 16119
imp 16120 89
imp 2702 16121
all 16122
spec 16109 0 2025
imp 112 201
imp 10088 16125
spec 3545 0 3546
spec 16126 1 16127
mp 2702 16128 2025
mp 112 16129 5428
mp 195 9981 16130
intro 16131
dne 16132
intro 16133
gen 16134
mp 16123 16124 16135
intro 16136
intro 16137
mp 16112 16113 16138
spec 13281 5 13282
mp 117 16140 13284
mp 409 16141 2025
mp 219 2025 16142
* 10829 17
s 16144
= 14039 16145
imp 16146 89
all 16147
imp 16148 89
imp 2905 16149
all 16150
imp 16151 89
all 16152
imp 16153 89
* 414 5
= 16155 14218
imp 16156 89
all 16157
imp 16158 89
imp 16159 89
all 16160
* 544 5
= 16162 14229
imp 16163 89
all 16164
imp 16165 89
imp 16166 89
all 16167
imp 16168 89
imp 786 16169
imp 8277 16170
imp 12905 16171
imp 2393 16172
imp 12099 3139
imp 259 16174
all 16175
* 715 5
s 14261
= 16177 16178
imp 16179 89
all 16180
imp 16181 89
imp 16182 89
all 16183
imp 16184 89
imp 409 16185
imp 4672 16186
imp 16176 16187
imp 4764 16188
all 16189
imp 393 3153
imp 259 16191
all 16192
* 2560 5
* 1043 1
s 16195
= 16194 16196
imp 16197 89
all 16198
imp 16199 89
imp 16200 89
all 16201
imp 16202 89
imp 409 16203
imp 405 16204
imp 16193 16205
imp 4802 16206
all 16207
all 16208
spec 430 127 2025
spec 16209 17 16210
spec 16190 17 16211
spec 16173 5 16212
mp 389 16213 2025
mp 401 16214 2025
mp 2645 16215 2647
mp 5063 16216 2025
* 14347 17
s 16218
= 14373 16219
imp 16220 89
all 16221
imp 16222 89
imp 2981 16223
all 16224
imp 16225 89
all 16226
imp 16227 89
* 2909 1
* 13170 17
s 16230
= 16229 16231
imp 16232 89
all 16233
imp 16234 89
imp 3526 16235
all 16236
imp 16237 89
all 16238
imp 16239 89
* 142 16219
+ 16241 17
* 14347 16242
s 16243
= 14373 16244
imp 16245 89
all 16246
imp 16247 89
imp 2981 16248
all 16249
* 17 14218
+ 16251 1
spec 16238 16252 2025
* 2560 1
= 16254 5
imp 16255 89
all 16256
imp 16257 89
s 14449
* 14088 16259
* 127 16259
+ 16261 5
* 10829 16262
s 16263
= 1 16244
* 14347 1
s 16266
* 142 16267
+ 16268 1
* 14347 16269
s 16270
* 14349 16267
= 16271 16272
* 13170 1
s 16274
* 5 16275
+ 16276 1
* 13170 16277
s 16278
* 13170 5
s 16280
* 16281 16275
= 16279 16282
all 16283
spec 441 10829 2025
spec 16284 127 16285
spec 16273 5 16286
refl 16264
law 16288
subst 16265 16264 16260 16287 16289
imp 2339 89
* 14349 16219
= 14373 16292
imp 16293 89
all 16294
imp 16295 89
* 13170 394
s 16297
= 16254 16298
imp 16299 89
all 16300
imp 16301 89
* 16298 5
= 16254 16303
imp 16304 89
all 16305
imp 16306 89
imp 16302 16307
= 14306 17
imp 16309 89
all 16310
imp 16311 89
= 14306 69
imp 16313 89
all 16314
imp 16315 89
imp 16312 16316
all 16317
* 208 542
s 16319
spec 279 16320 2025
spec 16318 14088 16321
spec 16308 16259 16322
= 16229 16298
imp 16324 89
all 16325
imp 16326 89
imp 2397 16327
spec 16328 1 2025
spec 224 142 8499
spec 281 142 4682
mp 2981 16331 2025
mp 12367 16330 16332
mp 16291 16333 2025
mp 760 16329 16334
mp 14377 16323 16335
mp 16296 2025 16336
intro 16337
* 13170 127
s 16339
* 16298 16340
= 16229 16341
imp 16342 89
all 16343
imp 16344 89
subst 1205 1 142 2025 2088
* 2906 720
s 16347
* 16348 1
= 16349 5
imp 16350 89
all 16351
imp 16352 89
* 16259 14088
= 1 16292
* 14349 1
* 1 14349
= 16356 16357
spec 66 14088 2025
spec 16358 16259 16359
refl 16260
law 16361
subst 16355 16260 16354 16360 16362
* 593 549
s 16364
* 16365 1
= 16366 16219
imp 16367 89
all 16368
imp 16369 89
= 16349 16340
imp 16371 89
all 16372
imp 16373 89
* 16340 5
= 16349 16375
imp 16376 89
all 16377
imp 16378 89
imp 16374 16379
* 2982 896
s 16381
* 16382 1
= 16383 17
imp 16384 89
all 16385
imp 16386 89
= 16383 69
imp 16388 89
all 16389
imp 16390 89
imp 16387 16391
all 16392
* 591 542
s 16394
spec 279 16395 2025
spec 16393 16259 16396
spec 16380 14088 16397
* 16395 17
= 16399 16259
spec 16368 17 2025
mp 16400 16401 2025
intro 16402
mp 16370 16398 16403
subst 16353 16354 16260 16363 16404
subst 16345 142 1 16346 16405
mp 16296 2025 16406
intro 16407
mp 16291 16338 16408
intro 16409
dne 16410
subst 16258 16260 16264 16290 16411
intro 16412
gen 16413
mp 16250 16253 16414
intro 16415
mp 16240 2025 16416
intro 16417
gen 16418
mp 16158 2025 16419
intro 16420
dne 16421
mp 16228 2025 16422
intro 16423
gen 16424
mp 16161 16217 16425
intro 16426
dne 16427
mp 16154 2025 16428
intro 16429
gen 16430
mp 16092 16143 16431
intro 16432
dne 16433
intro 16434
intro 16435
gen 16436
mp 16106 16139 16437
mp 16095 16098 16438
intro 16439
intro 16440
gen 16441
gen 16442
mp 473 16088 16443
intro 16444
* 17 8894
+ 16446 5
* 127 16447
s 16448
= 16449 1
* 5 1361
* 1 16451
+ 3786 1069
+ 16452 16453
+ 51 16454
s 378
* 16456 8894
= 1 16457
= 16457 1
+ 51 1069
+ 51 3786
* 16460 16461
+ 51 929
* 16463 8928
= 16464 1
+ 16452 1069
+ 16461 16466
* 5 15204
+ 16468 929
+ 8928 16469
= 16470 1
+ 3786 16466
+ 51 16472
+ 2531 16469
+ 51 16474
= 16475 246
+ 16468 1
+ 2531 16477
+ 2531 1
+ 16468 16479
= 16478 16480
+ 945 8
+ 5 8932
= 16482 16483
all 16484
spec 34 3786 2025
spec 16485 16452 16486
spec 16481 1069 16487
refl 16473
law 16489
subst 16476 16472 16454 16488 16490
+ 8928 1
+ 51 16479
= 16492 16493
spec 9379 3786 9380
spec 16494 16466 16495
subst 16471 16473 16455 16491 16496
* 51 16461
* 1069 16461
+ 16498 16499
* 51 8928
* 929 8928
+ 16501 16502
= 16503 1
+ 16461 16499
+ 8928 16502
= 16506 16492
= 16502 1
+ 1069 16452
+ 1 929
= 930 16510
spec 15 1069 2025
spec 16511 16452 16512
* 1069 3786
+ 15501 16514
* 929 51
* 929 2531
+ 16516 16517
= 16518 1
+ 1069 16514
+ 929 16517
= 16521 930
= 16517 1
* 1 1361
* 5 16524
* 5 8112
* 17 16526
= 16527 1
* 64 1361
spec 15510 1361 15511
* 59 1361
* 69 8112
* 1 8112
= 16532 16533
refl 16531
law 16535
subst 16534 59 64 3789 16536
= 1 16532
spec 4395 1 4396
spec 84 1361 16539
subst 16538 16531 16525 16540 16536
subst 16528 16531 16529 16537 16541
subst 16528 16529 16452 16530 16542
* 17 3786
* 5 16544
* 127 2531
* 17 16546
= 16547 70
= 16546 1
* 3786 17
spec 4522 17 4523
* 70 17
* 163 127
= 16553 3871
refl 16552
law 16555
subst 16554 70 3786 3993 16556
= 1 16553
spec 4394 17 4533
subst 16558 16552 16544 16559 16556
subst 16549 16552 16550 16557 16560
subst 16549 16550 16524 16551 16561
refl 16545
law 16563
subst 16548 16544 16524 16562 16564
spec 6109 3786 6110
subst 16523 16545 16525 16565 16566
subst 16523 16525 16452 16543 16567
refl 16520
law 16569
subst 16522 16514 16452 16568 16570
+ 1 16517
= 16518 16572
spec 53 1069 2025
refl 16515
law 16575
subst 16573 15501 1069 16574 16576
subst 16519 16520 16509 16571 16577
* 929 246
+ 16516 4515
= 16579 16580
* 2529 8
+ 4382 4543
= 16582 16583
all 16584
spec 74 1069 2025
spec 16585 51 16586
spec 16581 3786 16587
subst 16508 16515 16509 16578 16588
subst 16508 16509 16466 16513 16589
refl 16505
law 16591
subst 16507 16499 16466 16590 16592
+ 1 16502
= 16503 16594
= 16501 1
* 51 3786
+ 1233 16597
* 51 2531
+ 1233 16599
= 16600 1
+ 51 16597
+ 51 16599
= 16603 246
spec 56 3786 2025
refl 16602
law 16606
subst 16604 16597 3786 16605 16607
+ 1 16599
= 16600 16609
refl 16598
law 16611
subst 16610 1233 51 9427 16612
subst 16601 16602 16461 16608 16613
spec 9432 3786 9438
subst 16596 16598 16461 16614 16615
refl 16500
law 16617
subst 16595 16498 16461 16616 16618
subst 16504 16505 16467 16593 16619
* 16463 1
+ 55 4515
= 16621 16622
spec 9101 1069 9102
spec 16623 16461 16624
subst 16465 16500 16467 16620 16625
subst 16465 16467 16455 16497 16626
* 16460 432
* 16463 8894
= 16629 16621
= 8894 1
+ 3786 51
+ 1 2531
= 16479 16633
spec 15 3786 2025
spec 16634 51 16635
s 3786
= 1 8931
= 8931 1
+ 3786 0
s 16640
= 8947 208
add0 3786
law 16643
refl 16641
law 16645
subst 16642 16640 3786 16644 16646
addS 3786 0
law 16648
subst 16639 16641 16637 16647 16649
refl 16632
law 16651
subst 16638 16632 16637 16650 16652
= 8894 208
refl 432
law 16655
subst 16654 70 3786 3993 16656
subst 16631 16637 16632 16653 16657
subst 16631 16632 16461 16636 16658
refl 16628
law 16660
subst 16630 432 16461 16659 16661
* 1 8894
= 16457 16663
= 16456 1
+ 1069 51
spec 16511 51 16512
+ 929 51
= 1 16668
= 16668 1
+ 1069 0
s 16671
+ 929 0
s 16673
= 16674 208
add0 1069
law 16676
refl 16672
law 16678
subst 16675 16671 1069 16677 16679
addS 1069 0
law 16681
subst 16670 16672 1070 16680 16682
refl 16666
law 16684
subst 16669 16666 1070 16683 16685
= 16456 208
refl 437
law 16688
subst 16687 69 1069 3874 16689
subst 16665 1070 16666 16686 16690
subst 16665 16666 16460 16667 16691
refl 438
law 16693
subst 16664 437 16460 16692 16694
subst 16459 16628 16462 16662 16695
subst 16459 16462 16455 16627 16696
subst 16458 438 16455 16697 16694
+ 16454 51
+ 2531 929
+ 16468 16700
+ 16701 51
= 16702 1
+ 51 16453
+ 16452 16704
+ 16468 246
+ 51 16477
= 16706 16707
* 17 15224
+ 16709 8
+ 16709 1
+ 5 16711
= 16710 16712
all 16713
spec 34 16452 2025
spec 16714 51 16715
spec 16708 16453 16716
+ 16453 51
+ 16452 16718
+ 16700 51
+ 16468 16720
= 16721 16477
= 16720 1
+ 3786 16460
+ 2531 246
= 16725 16493
spec 16485 51 16486
spec 16726 1069 16727
+ 3786 16666
+ 2531 16668
= 16730 16479
refl 16729
law 16732
subst 16731 16666 16460 16667 16733
+ 16700 1
+ 2531 930
= 16735 16736
+ 945 5
+ 16738 1
= 16739 16482
all 16740
spec 23 3786 2025
spec 16741 1069 16742
spec 16737 51 16743
subst 16723 16729 16724 16734 16744
subst 16723 16724 16704 16728 16745
refl 16719
law 16747
subst 16722 16718 16704 16746 16748
+ 16701 1
+ 16468 16735
= 16750 16751
+ 16709 5
+ 16753 1
= 16754 16710
all 16755
spec 23 16452 2025
spec 16756 16453 16757
spec 16752 51 16758
subst 16703 16719 16705 16749 16759
subst 16703 16705 16455 16717 16760
s 16454
= 1 16702
+ 16454 0
s 16764
+ 16701 0
s 16766
= 16767 208
add0 16454
law 16769
refl 16765
law 16771
subst 16768 16764 16454 16770 16772
addS 16454 0
law 16774
subst 16703 16765 16762 16773 16775
refl 16699
law 16777
subst 16763 16699 16762 16776 16778
= 16449 208
= 16448 1
* 1 1069
+ 16782 5
+ 1 16783
* 17 16784
* 5 929
+ 16786 17
+ 5 16787
* 127 16788
= 16789 1
* 17 16783
+ 70 16791
* 127 16787
+ 163 16793
= 16794 1
+ 3786 16791
+ 2531 16793
= 16797 16479
= 16793 1
* 17 16782
+ 16800 69
* 127 16786
+ 16802 378
= 16803 1
+ 16452 69
+ 16468 378
= 16806 16477
refl 16805
law 16808
subst 16807 69 1069 3874 16809
+ 1 378
= 16803 16811
= 16802 1
* 17 1069
* 1 16814
* 5 15871
= 16816 59
= 15871 1
* 1069 17
spec 6109 17 6110
* 69 17
= 15877 3871
refl 16821
law 16823
subst 16822 69 1069 3874 16824
= 1 15877
spec 6119 17 6120
subst 16826 16821 16814 16827 16824
subst 16818 16821 16819 16825 16828
subst 16818 16819 16451 16820 16829
refl 16815
law 16831
subst 16817 16814 16451 16830 16832
* 3786 1069
spec 4522 1069 4523
* 70 1069
* 163 929
= 16837 4477
refl 16836
law 16839
subst 16838 70 3786 3993 16840
= 1 16837
spec 4394 1069 4533
subst 16842 16836 16800 16843 16840
subst 16813 16836 16834 16841 16844
subst 16813 16834 16815 16835 16845
subst 16813 16815 16452 16833 16846
refl 16801
law 16848
subst 16812 16800 16452 16847 16849
subst 16804 16805 16466 16810 16850
+ 16786 1
* 127 16852
+ 16802 268
= 16853 16854
spec 15416 16782 15417
spec 16855 5 16856
subst 16799 16801 16466 16851 16857
refl 16796
law 16859
subst 16798 16791 16466 16858 16860
+ 1 16793
= 16794 16862
refl 16792
law 16864
subst 16863 70 3786 3993 16865
subst 16795 16796 16472 16861 16866
spec 15416 1 15417
spec 14632 16783 16868
subst 16790 16792 16472 16867 16869
subst 16790 16472 16454 16488 16870
= 16448 268
= 16447 1
+ 16783 1
+ 16787 5
= 16875 1
+ 16782 13
+ 16786 8
+ 5 16852
= 16878 16879
* 17 2529
+ 16881 8
+ 16881 1
+ 5 16883
= 16882 16884
all 16885
spec 34 16782 2025
spec 16886 1 16887
spec 16880 5 16888
+ 16782 8
+ 16786 18
= 16891 16852
refl 16890
law 16893
subst 16892 8 13 6822 16894
+ 16787 1
+ 16786 25
= 16896 16897
+ 16881 5
+ 16899 1
= 16900 16882
all 16901
spec 23 16782 2025
spec 16902 5 16903
spec 16898 1 16904
subst 16876 16890 16877 16895 16905
subst 16876 16877 16784 16889 16906
= 16447 13
= 16446 1
* 5 16461
* 17 8928
= 16911 1
+ 5 16782
spec 5103 16782 5104
* 5 3786
+ 9395 16915
* 17 2531
+ 3906 16917
= 16918 1
+ 5 16915
+ 17 16917
= 16921 25
= 16917 1
* 64 17
spec 15510 17 15511
* 59 17
* 69 127
= 16927 3871
refl 16926
law 16929
subst 16928 59 64 3789 16930
= 1 16927
spec 84 17 16539
subst 16932 16926 16915 16933 16930
subst 16923 16926 16924 16931 16934
subst 16923 16924 16782 16925 16935
refl 16920
law 16937
subst 16922 16915 16782 16936 16938
+ 1 16917
= 16918 16940
refl 16916
law 16942
subst 16941 9395 5 8095 16943
subst 16919 16920 16913 16939 16944
spec 14648 3786 14649
subst 16912 16916 16913 16945 16946
subst 16912 16913 16783 16914 16947
= 16446 70
refl 433
law 16950
subst 16949 432 16461 16659 16951
subst 16909 16910 16783 16948 16952
refl 434
law 16954
subst 16908 433 16783 16953 16955
subst 16873 16874 16784 16907 16956
refl 435
law 16958
subst 16872 434 16784 16957 16959
subst 16781 16785 16454 16871 16960
refl 436
law 16962
subst 16780 435 16454 16961 16963
subst 16450 16762 16699 16779 16964
subst 16450 16699 16455 16761 16965
subst 16450 16455 438 16698 16966
gen 16967
gen 16968
gen 16969
mp 442 16445 16970
intro 16971
* 878 5
* 16395 1
s 16974
= 16973 16975
imp 16976 89
all 16977
imp 16978 89
imp 16979 89
all 16980
imp 16981 89
= 58 394
imp 16983 89
all 16984
spec 12904 208 2025
spec 250 1 2025
mp 250 16986 16987
spec 4689 127 4690
+ 208 5
= 16990 17
spec 451 5 2025
+ 6 17
= 16993 1
+ 51 13
+ 183 5
= 1 16996
= 16996 1
+ 2165 5
= 16999 1
+ 51 18
= 17001 246
refl 9377
law 17003
subst 17002 8 13 6822 17004
spec 9814 1 9815
subst 17000 9377 16995 17005 17006
= 16996 13
refl 7
law 17009
subst 17008 6 9097 9868 17010
subst 16998 9376 16995 17007 17011
subst 16997 7 16995 17012 17010
+ 246 5
spec 9378 5 9381
= 16993 42
refl 16990
law 17017
subst 17016 208 246 8805 17018
subst 16994 17014 16995 17015 17019
subst 16994 16995 7 17013 17020
subst 16994 7 17 2025 17021
mp 16991 16992 17022
intro 17023
mp 453 16989 17024
mp 8177 17025 2025
mp 786 16988 17026
* 2605 5
s 16366
= 17028 17029
imp 17030 89
all 17031
imp 17032 89
imp 17033 89
all 17034
imp 17035 89
* 878 1
* 877 877
* 877 17038
s 17039
= 17037 17040
imp 17041 89
all 17042
= 246 877
imp 17044 89
all 17045
imp 17046 89
spec 376 410 2025
= 246 598
imp 17049 89
all 17050
imp 17051 89
imp 259 17052
imp 12057 17053
spec 266 183 2025
spec 17054 394 17055
mp 12053 17056 14196
mp 4764 17057 2025
mp 17047 17048 17058
* 10814 5
s 16349
= 17060 17061
imp 17062 89
all 17063
imp 17064 89
imp 17065 89
all 17066
imp 17067 89
* 591 2604
* 8438 17069
+ 17070 5
* 2605 17071
= 17072 17029
imp 17073 89
all 17074
imp 17075 89
* 313 877
* 7383 17077
+ 17078 1
spec 17066 17079 2025
* 878 17079
* 16395 17078
s 17082
= 17081 17083
spec 17074 17078 2025
= 17072 1
* 878 17078
+ 17087 17037
* 2605 17070
+ 17089 17028
= 17090 1
+ 17087 17040
* 2604 2604
* 2604 17093
s 17094
+ 17089 17095
= 17096 1
* 543 17078
s 17098
+ 17087 17099
* 913 17070
s 17101
+ 17089 17102
= 17103 1
+ 878 543
* 17105 17078
s 17106
+ 2605 913
* 17108 17070
s 17109
* 1 17070
s 17111
= 17110 17112
= 1 16365
= 16365 1
+ 313 183
* 17116 542
s 17117
+ 591 313
* 17119 549
s 17120
= 17121 1
+ 877 543
s 17123
= 1 17108
+ 2605 1
+ 2604 1
s 17127
= 17126 17128
spec 11 877 2025
spec 17129 543 17130
refl 17105
law 17132
subst 17125 17105 17124 17131 17133
= 17121 208
* 17119 1
+ 601 318
= 17136 17137
+ 593 5
* 17139 1
+ 13483 59
= 17140 17141
all 17142
spec 80 313 2025
spec 17143 183 17144
spec 17138 542 17145
refl 17118
law 17147
subst 17135 17117 17123 17146 17148
subst 17122 17124 17105 17134 17149
s 5981
= 16365 17151
+ 313 17
s 17153
= 1 17119
addS 313 17
law 17156
refl 17116
law 17158
subst 17155 17116 17154 17157 17159
= 593 208
+ 591 127
= 1 17162
refl 17153
law 17164
subst 17163 17153 142 2025 17165
refl 591
law 17167
subst 17161 142 17153 17166 17168
subst 14776 17154 17116 17160 17169
refl 16395
law 17171
subst 17152 591 17116 17170 17172
subst 17115 17118 17105 17150 17173
subst 17114 16395 17105 17174 17172
refl 17107
law 17176
subst 17113 17105 16395 17175 17177
+ 17087 17098
s 17179
+ 17089 17101
s 17181
= 17182 208
= 1 17109
* 17108 1
* 2605 1
* 913 1
+ 17186 17187
= 17185 17188
+ 10814 5
* 17190 1
* 10814 1
+ 17192 59
= 17191 17193
all 17194
spec 80 878 2025
spec 17195 543 17196
spec 17189 17078 17197
refl 17106
law 17199
subst 17184 17106 17179 17198 17200
refl 17180
law 17202
subst 17183 17179 17106 17201 17203
addS 17087 17098
law 17205
subst 17104 17180 17107 17204 17206
subst 17104 17107 17083 17178 17207
+ 17089 208
= 17096 17209
= 1 17101
= 17101 1
* 183 7383
* 542 17077
* 17213 17214
* 549 17069
* 1 17216
= 17217 17094
* 313 8438
= 1 17219
= 17219 1
* 313 12116
* 591 8429
= 17223 601
refl 17222
law 17225
subst 17224 12116 542 2025 17226
+ 16786 2531
+ 1069 17228
+ 5 17229
= 1 17223
= 17223 1
+ 5 1069
* 9073 17233
* 9075 15206
= 17235 1
+ 17233 17228
+ 15206 1
+ 17 930
= 17238 17239
spec 9713 1069 9714
spec 17240 17228 17241
* 51 17233
* 127 17233
+ 17243 17244
* 51 15206
* 142 15206
+ 17246 17247
= 17248 1
+ 17233 17244
+ 15206 17247
= 17251 17238
= 17247 1
+ 2531 16786
spec 8934 16786 8935
* 127 1069
+ 163 17256
* 142 929
+ 161 17258
= 17259 1
+ 2531 17256
+ 945 17258
= 17262 8932
= 17258 1
* 5 378
* 17 751
= 17266 70
refl 17265
law 17268
subst 17267 378 929 2539 17269
* 2531 17
spec 4391 17 4397
* 163 17
* 161 127
= 17274 3871
refl 17273
law 17276
subst 17275 163 2531 2536 17277
= 1 17274
spec 4406 17 4412
subst 17279 17273 17256 17280 17277
subst 17264 17273 17271 17278 17281
subst 17264 17271 17265 17272 17282
subst 17264 17265 16786 17270 17283
refl 17261
law 17285
subst 17263 17256 16786 17284 17286
+ 1 17258
= 17259 17288
refl 17257
law 17290
subst 17289 163 2531 2536 17291
subst 17260 17261 17254 17287 17292
* 142 25
+ 161 1620
= 17294 17295
* 394 8
+ 1586 1588
= 17297 17298
all 17299
spec 74 127 2025
spec 17300 5 17301
spec 17296 1069 17302
subst 17253 17257 17254 17293 17303
subst 17253 17254 17228 17255 17304
refl 17250
law 17306
subst 17252 17244 17228 17305 17307
+ 1 17247
= 17248 17309
= 17246 1
* 51 1069
+ 8745 17312
+ 2156 15949
= 17314 1
+ 5 17312
+ 17 15949
= 17317 25
spec 56 1069 2025
refl 17316
law 17320
subst 17318 17312 1069 17319 17321
+ 1 15949
= 17314 17323
refl 17313
law 17325
subst 17324 8745 5 9089 17326
subst 17315 17316 17233 17322 17327
spec 15969 1069 15970
subst 17311 17313 17233 17328 17329
refl 17245
law 17331
subst 17310 17243 17233 17330 17332
subst 17249 17250 17237 17308 17333
spec 9096 17233 9103
subst 17236 17245 17237 17334 17335
subst 17236 17237 17230 17242 17336
* 9073 12116
* 9075 8429
= 17339 9094
= 8429 1
* 2165 5
* 9073 17
= 17343 1
+ 8745 69
+ 2156 378
= 17346 1
+ 5 69
+ 17 378
= 17349 25
refl 17348
law 17351
subst 17350 69 1069 3874 17352
= 17346 16811
refl 17345
law 17355
subst 17354 8745 5 9089 17356
subst 17347 17348 17233 17353 17357
= 16043 16046
spec 9101 17 9102
spec 17359 5 17360
subst 17344 17345 17233 17358 17361
= 8429 3786
refl 12116
law 17364
subst 17363 183 2165 2200 17365
subst 17341 17342 17233 17362 17366
refl 17338
law 17368
subst 17340 12116 17233 17367 17369
* 1 8429
= 17223 17371
subst 17372 313 9073 9124 17226
subst 17232 17338 17234 17370 17373
subst 17232 17234 17230 17337 17374
subst 17231 17222 17230 17375 17226
* 2165 9070
+ 17 945
* 9073 17378
= 17379 1
+ 1069 16786
+ 9070 17381
+ 929 16881
+ 17378 17383
= 17384 1
+ 2531 17381
+ 5 17386
+ 945 17383
+ 17 17388
= 17389 25
= 17388 1
+ 1069 17254
+ 945 16881
+ 929 17393
= 17394 930
refl 17392
law 17396
subst 17395 17254 17228 17255 17397
+ 945 930
+ 929 8932
= 17399 17400
+ 4056 8
+ 4056 1
+ 5 17403
= 17402 17404
all 17405
spec 34 2531 2025
spec 17406 1069 17407
spec 17401 16786 17408
subst 17391 17392 17229 17398 17409
refl 17387
law 17411
subst 17390 17386 17229 17410 17412
+ 17378 1
+ 17 8932
= 17414 17415
spec 9713 2531 9714
spec 17416 17381 17417
subst 17385 17387 17230 17413 17418
* 51 9070
* 17 9070
+ 17420 17421
* 51 17378
* 127 17378
+ 17423 17424
= 17425 1
+ 9070 17421
+ 17378 17424
= 17428 17414
= 17424 1
+ 69 16917
* 127 945
+ 378 17432
= 17433 1
+ 1069 16917
+ 929 17432
= 17436 930
= 17432 1
* 1069 127
spec 6109 127 6110
* 378 142
= 17441 2533
refl 16927
law 17443
subst 17442 69 1069 3874 17444
= 1 17441
spec 6119 127 6120
subst 17446 16927 16917 17447 17444
subst 17438 16927 17439 17445 17448
subst 17438 17439 16786 17440 17449
refl 17435
law 17451
subst 17437 16917 16786 17450 17452
+ 1 17432
= 17433 17454
refl 17431
law 17456
subst 17455 69 1069 3874 17457
subst 17434 17435 17381 17453 17458
* 127 25
+ 378 268
= 17460 17461
spec 15416 5 15417
spec 17462 2531 17463
subst 17430 17431 17381 17459 17464
refl 17427
law 17466
subst 17429 17421 17381 17465 17467
+ 1 17424
= 17425 17469
= 17423 1
+ 8745 16599
* 51 945
+ 2156 17473
= 17474 1
+ 5 16599
+ 17 17473
= 17477 25
spec 56 2531 2025
refl 17476
law 17480
subst 17478 16599 2531 17479 17481
+ 1 17473
= 17474 17483
refl 17472
law 17485
subst 17484 8745 5 9089 17486
subst 17475 17476 9070 17482 17487
spec 15969 2531 15970
subst 17471 17472 9070 17488 17489
refl 17422
law 17491
subst 17470 17420 9070 17490 17492
subst 17426 17427 17382 17468 17493
spec 17359 9070 17360
subst 17380 17422 17382 17494 17495
subst 17380 17382 17230 17419 17496
* 2165 7383
* 9073 8438
= 17499 16043
refl 17498
law 17501
subst 17500 7383 9070 9128 17502
* 1 8438
= 17219 17504
refl 17213
law 17506
subst 17505 183 2165 2200 17507
subst 17221 17498 17377 17503 17508
subst 17221 17377 17230 17497 17509
subst 17221 17230 17222 17376 17510
subst 17221 17222 877 17227 17511
subst 17220 17213 877 17512 17507
* 2604 1
= 17514 17094
= 1 17216
= 17216 1
* 542 313
* 17518 877
* 549 591
* 17520 2604
* 1 2604
= 17521 17522
spec 5982 313 5983
refl 17519
law 17525
subst 17523 17518 877 17524 17526
= 1 17521
* 17520 1
* 549 601
= 17529 17530
spec 6010 313 6011
spec 17531 877 17532
subst 17528 17519 17214 17533 17526
subst 17517 17519 17038 17527 17534
refl 17214
law 17536
subst 17516 17214 17038 17535 17537
refl 17039
law 17539
subst 17515 17038 17214 17538 17540
subst 17218 877 17213 17513 17541
* 8438 1
* 913 17543
* 17219 3049
= 17544 17545
* 2929 59
* 598 3192
= 17547 17548
all 17549
* 7921 59
* 12330 70
= 17551 17552
all 17553
all 17554
spec 384 183 2025
spec 17555 542 17556
spec 17550 7383 17557
spec 17546 17077 17558
subst 17212 17215 17039 17542 17559
refl 17098
law 17561
subst 17211 17098 17039 17560 17562
refl 17092
law 17564
subst 17210 17039 17098 17563 17565
subst 17097 17100 17083 17208 17566
+ 17089 1
= 17090 17568
refl 17088
law 17570
subst 17569 17037 17040 2025 17571
subst 17091 17092 17083 17567 17572
+ 17070 1
* 2605 17574
+ 17089 17186
= 17575 17576
* 10814 8
+ 17060 17192
= 17578 17579
all 17580
spec 74 878 2025
spec 17581 17078 17582
spec 17577 1 17583
subst 17086 17088 17083 17573 17584
mp 17084 17085 17585
intro 17586
mp 17076 17080 17587
intro 17588
mp 17068 2025 17589
intro 17590
gen 17591
mp 17043 17059 17592
intro 17593
dne 17594
mp 17036 2025 17595
intro 17596
gen 17597
mp 16985 17027 17598
intro 17599
dne 17600
mp 16982 2025 17601
intro 17602
gen 17603
mp 408 2025 17604
intro 17605
dne 17606
intro 17607
intro 17608
intro 17609
intro 17610
gen 17611
gen 17612
gen 17613
gen 17614
mp 431 16972 17615
intro 17616
* 751 69
= 17618 1
* 127 83
* 127 69
* 142 17621
= 17622 1
* 127 15509
* 161 163
= 1 17625
spec 4406 70 4412
refl 380
law 17628
subst 17626 380 17624 17627 17629
= 17622 1620
= 17621 1
* 17 163
= 1 17633
= 17633 1
= 17633 70
refl 15509
law 17637
subst 17636 70 3786 3993 17638
subst 17635 16915 16782 16936 17639
subst 17634 15509 16782 17640 17638
* 17 64
= 17256 1
* 1 69
= 17265 59
refl 17644
law 17646
subst 17645 69 1069 3874 17647
* 3786 5
spec 4522 5 4523
* 70 5
= 17273 3786
refl 17651
law 17653
subst 17652 70 3786 3993 17654
= 1 17273
spec 4394 5 4533
subst 17656 17651 17642 17657 17654
subst 17643 17651 17649 17655 17658
subst 17643 17649 17644 17650 17659
subst 17643 17644 16782 17648 17660
= 17621 268
refl 83
law 17663
subst 17662 59 64 3789 17664
subst 17632 17642 16782 17661 17665
subst 17632 16782 15509 17641 17666
refl 17620
law 17668
subst 17631 83 15509 17667 17669
subst 17623 17624 380 17630 17670
spec 15885 59 15886
subst 17619 17620 380 17671 17672
gen 17673
gen 17674
gen 17675
gen 17676
mp 385 17617 17677
intro 17678
* 17 1361
s 17680
= 7370 17681
imp 17682 89
all 17683
imp 17684 89
s 59
* 6 17686
= 17687 371
spec 17683 17686 2025
s 64
* 208 17690
* 1 7903
s 17692
= 17691 17693
* 6 5
s 17695
* 9263 17696
= 17697 1
+ 7903 17692
+ 7903 17699
+ 7903 17700
+ 1 17701
+ 1 17702
+ 1 17703
+ 51 17704
+ 51 17705
* 208 8385
s 17707
* 6 1243
s 17709
= 1 17710
= 17710 1
+ 17705 51
+ 369 370
+ 369 17714
+ 369 17715
+ 5 17716
+ 5 17717
+ 5 17718
+ 51 17719
+ 17720 51
= 17721 1
+ 17704 51
+ 51 17723
+ 17719 51
+ 51 17725
= 17726 246
= 17725 1
+ 51 17703
+ 1 17729
spec 15999 17703 16001
+ 17703 51
+ 1 17732
+ 17718 51
+ 5 17734
= 17735 8
= 17734 1
+ 51 17702
+ 1 17738
spec 15999 17702 16001
+ 17702 51
+ 1 17741
+ 17717 51
+ 5 17743
= 17744 8
= 17743 1
+ 51 17701
+ 1 17747
spec 15999 17701 16001
+ 17701 51
+ 1 17750
+ 17716 51
+ 5 17752
= 17753 8
= 17752 1
+ 51 17700
+ 7903 17756
+ 369 246
= 17758 9500
spec 9491 51 9492
spec 17759 17700 17760
+ 17700 51
+ 7903 17762
+ 17715 51
+ 369 17764
= 17765 1249
= 17764 1
+ 51 17699
+ 7903 17768
spec 17759 17699 17760
+ 17699 51
+ 7903 17771
+ 17714 51
+ 369 17773
= 17774 1249
= 17773 1
+ 51 17692
+ 7903 17777
spec 17759 17692 17760
+ 17692 51
+ 7903 17780
+ 370 51
+ 369 17782
= 17783 1249
+ 370 1
+ 1 370
= 17785 17786
spec 15 17692 2025
spec 17787 51 17788
refl 17781
law 17790
subst 17784 17780 17777 17789 17791
+ 17714 1
+ 369 17785
= 17793 17794
+ 1361 5
+ 17796 1
= 17797 9488
all 17798
spec 23 7903 2025
spec 17799 17692 17800
spec 17795 51 17801
subst 17776 17781 17778 17792 17802
subst 17776 17778 17768 17779 17803
refl 17772
law 17805
subst 17775 17771 17768 17804 17806
+ 17715 1
+ 369 17793
= 17808 17809
spec 17799 17699 17800
spec 17810 51 17811
subst 17767 17772 17769 17807 17812
subst 17767 17769 17756 17770 17813
refl 17763
law 17815
subst 17766 17762 17756 17814 17816
+ 17716 1
+ 369 17808
= 17818 17819
spec 17799 17700 17800
spec 17820 51 17821
subst 17755 17763 17757 17817 17822
subst 17755 17757 17747 17761 17823
refl 17751
law 17825
subst 17754 17750 17747 17824 17826
+ 17717 1
+ 5 17818
= 17828 17829
spec 22 17701 14568
spec 17830 51 17831
subst 17746 17751 17748 17827 17832
subst 17746 17748 17738 17749 17833
refl 17742
law 17835
subst 17745 17741 17738 17834 17836
+ 17718 1
+ 5 17828
= 17838 17839
spec 22 17702 14568
spec 17840 51 17841
subst 17737 17742 17739 17837 17842
subst 17737 17739 17729 17740 17843
refl 17733
law 17845
subst 17736 17732 17729 17844 17846
+ 17719 1
+ 5 17838
= 17848 17849
spec 22 17703 14568
spec 17850 51 17851
subst 17728 17733 17730 17847 17852
subst 17728 17730 17705 17731 17853
refl 17724
law 17855
subst 17727 17723 17705 17854 17856
+ 17720 1
+ 51 17848
= 17858 17859
spec 9379 17704 9380
spec 17860 51 17861
subst 17722 17724 17706 17857 17862
s 17705
= 1 17721
+ 17705 0
s 17866
+ 17720 0
s 17868
= 17869 208
add0 17705
law 17871
refl 17867
law 17873
subst 17870 17866 17705 17872 17874
addS 17705 0
law 17876
subst 17722 17867 17864 17875 17877
refl 17713
law 17879
subst 17865 17713 17864 17878 17880
= 17710 208
= 17709 1
* 246 9370
+ 5 369
+ 5 17885
+ 51 17886
* 9097 17887
= 17888 1
+ 1 17700
+ 9370 17890
+ 5 17715
+ 17887 17892
= 17893 1
+ 9369 17890
+ 51 17895
+ 17886 17892
+ 51 17897
= 17898 246
= 17897 1
+ 9368 17890
+ 1 17901
+ 17885 17892
+ 5 17903
= 17904 8
= 17903 1
+ 7903 17890
+ 1 17907
+ 369 17892
+ 5 17909
= 17910 8
spec 9487 17700 9493
refl 17908
law 17913
subst 17911 17907 17702 17912 17914
+ 17885 1
= 17916 9486
spec 22 7903 14568
spec 17917 17890 17918
subst 17906 17908 17703 17915 17919
refl 17902
law 17921
subst 17905 17901 17703 17920 17922
+ 17886 1
+ 5 17916
= 17924 17925
spec 22 9368 14568
spec 17926 17890 17927
subst 17900 17902 17704 17923 17928
refl 17896
law 17930
subst 17899 17895 17704 17929 17931
+ 17887 1
+ 51 17924
= 17933 17934
spec 9379 9369 9380
spec 17935 17890 17936
subst 17894 17896 17705 17932 17937
* 51 9370
* 1 9370
+ 17939 17940
* 51 17887
* 5 17887
+ 17942 17943
= 17944 1
+ 9370 17940
+ 17887 17943
= 17947 17933
= 17943 1
* 1 9369
+ 52 17950
* 5 17886
+ 9395 17952
= 17953 1
+ 1 17950
+ 5 17952
= 17956 8
= 17952 1
* 1 9368
+ 7903 17959
* 5 17885
+ 369 17961
= 17962 1249
* 5 8
+ 369 59
= 17964 17965
spec 73 1 9406
spec 17966 7903 17967
refl 17960
law 17969
subst 17963 17959 17699 17968 17970
spec 17966 9368 17967
subst 17958 17960 17700 17971 17972
refl 17955
law 17974
subst 17957 17950 17700 17973 17975
+ 1 17952
= 17953 17977
refl 17951
law 17979
subst 17978 52 1 9399 17980
subst 17954 17955 17890 17976 17981
spec 9405 9369 9407
subst 17949 17951 17890 17982 17983
refl 17946
law 17985
subst 17948 17940 17890 17984 17986
+ 1 17943
= 17944 17988
= 17942 1
* 51 9369
+ 1233 17991
* 51 17886
+ 1233 17993
= 17994 1
+ 51 17991
+ 51 17993
= 17997 246
= 17993 1
* 51 9368
+ 55 18000
* 51 17885
+ 8745 18002
= 18003 1
+ 1 18000
+ 5 18002
= 18006 8
= 18002 1
* 51 7903
+ 55 18009
* 51 369
+ 8745 18011
= 18012 1
+ 1 18009
+ 5 18011
= 18015 8
spec 56 7903 2025
refl 18014
law 18018
subst 18016 18009 7903 18017 18019
+ 1 18011
= 18012 18021
refl 18010
law 18023
subst 18022 55 1 8798 18024
subst 18013 18014 9368 18020 18025
spec 9436 1 9437
spec 9435 7903 18027
subst 18008 18010 9368 18026 18028
refl 18005
law 18030
subst 18007 18000 9368 18029 18031
+ 1 18002
= 18003 18033
refl 18001
law 18035
subst 18034 55 1 8798 18036
subst 18004 18005 9369 18032 18037
spec 9435 9368 18027
subst 17999 18001 9369 18038 18039
refl 17996
law 18041
subst 17998 17991 9369 18040 18042
+ 1 17993
= 17994 18044
refl 17992
law 18046
subst 18045 1233 51 9427 18047
subst 17995 17996 9370 18043 18048
spec 9432 9369 9438
subst 17990 17992 9370 18049 18050
refl 17941
law 18052
subst 17989 17939 9370 18051 18053
subst 17945 17946 17891 17987 18054
spec 9100 9370 9445
subst 17889 17941 17891 18055 18056
subst 17889 17891 17705 17938 18057
* 246 8385
* 9097 1243
= 18060 9098
refl 18059
law 18062
subst 18061 8385 9370 9461 18063
* 1 1243
= 17709 18065
refl 17707
law 18067
subst 18066 208 246 8805 18068
subst 17883 18059 17884 18064 18069
subst 17883 17884 17705 18058 18070
refl 17708
law 18072
subst 17882 17707 17705 18071 18073
subst 17712 17864 17713 17881 18074
subst 17712 17713 17706 17863 18075
subst 17711 17708 17706 18076 18073
+ 51 246
+ 51 9368
* 18078 18079
+ 51 9097
+ 51 17885
* 18081 18082
= 18083 1
+ 1 17890
+ 51 18085
+ 18079 18086
+ 5 17892
+ 51 18088
+ 18082 18089
= 18090 1
+ 9368 18086
+ 51 18092
+ 17885 18089
+ 51 18094
= 18095 246
= 18094 1
+ 7903 18086
+ 1 18098
+ 369 18089
+ 5 18100
= 18101 8
= 18100 1
+ 7903 18085
+ 51 18104
+ 369 18088
+ 51 18106
= 18107 246
= 18106 1
spec 9487 17890 9493
subst 18109 17908 17703 17915 18110
refl 18105
law 18112
subst 18108 18104 17703 18111 18113
spec 17759 18085 17760
subst 18103 18105 17729 18114 18115
refl 18099
law 18117
subst 18102 18098 17729 18116 18118
spec 17917 18086 17918
subst 18097 18099 17730 18119 18120
subst 18097 17730 17705 17731 18121
refl 18093
law 18123
subst 18096 18092 17705 18122 18124
+ 18082 1
+ 51 17916
= 18126 18127
spec 9379 9368 9380
spec 18128 18086 18129
subst 18091 18093 17706 18125 18130
* 51 18079
* 246 18079
+ 18132 18133
* 51 18082
* 9097 18082
+ 18135 18136
= 18137 1
+ 18079 18133
+ 18082 18136
= 18140 18126
= 18136 1
+ 1 17699
+ 18079 18143
+ 5 17714
+ 18082 18145
= 18146 1
+ 9368 18143
+ 51 18148
+ 17885 18145
+ 51 18150
= 18151 246
= 18150 1
+ 7903 18143
+ 1 18154
+ 369 18145
+ 5 18156
= 18157 8
spec 9487 17699 9493
refl 18155
law 18160
subst 18158 18154 17890 18159 18161
spec 17917 18143 17918
subst 18153 18155 18085 18162 18163
refl 18149
law 18165
subst 18152 18148 18085 18164 18166
spec 18128 18143 18129
subst 18147 18149 18086 18167 18168
* 1 18079
+ 18132 18170
* 5 18082
+ 18135 18172
= 18173 1
+ 18079 18170
+ 18082 18172
= 18176 18126
= 18172 1
+ 52 17959
+ 9395 17961
= 18180 1
+ 1 17959
+ 5 17961
= 18183 8
refl 18182
law 18185
subst 18184 17959 17699 17968 18186
+ 1 17961
= 18180 18188
refl 18179
law 18190
subst 18189 52 1 9399 18191
subst 18181 18182 18143 18187 18192
spec 9405 9368 9407
subst 18178 18179 18143 18193 18194
refl 18175
law 18196
subst 18177 18170 18143 18195 18197
+ 1 18172
= 18173 18199
= 18135 1
+ 1233 18000
+ 1233 18002
= 18203 1
+ 51 18000
+ 51 18002
= 18206 246
refl 18205
law 18208
subst 18207 18000 9368 18029 18209
= 18203 18033
refl 18202
law 18212
subst 18211 1233 51 9427 18213
subst 18204 18205 18079 18210 18214
spec 9432 9368 9438
subst 18201 18202 18079 18215 18216
refl 18171
law 18218
subst 18200 18132 18079 18217 18219
subst 18174 18175 18144 18198 18220
spec 9100 18079 9445
subst 18142 18171 18144 18221 18222
subst 18142 18144 18086 18169 18223
refl 18139
law 18225
subst 18141 18133 18086 18224 18226
+ 1 18136
= 18137 18228
refl 18134
law 18230
subst 18229 18132 18079 18217 18231
subst 18138 18139 18087 18227 18232
* 18081 1
+ 55 9098
= 18234 18235
spec 9101 246 9102
spec 18236 18079 18237
subst 18084 18134 18087 18233 18238
subst 18084 18087 17706 18131 18239
* 208 1
s 18241
* 18078 18242
* 18081 17696
= 18244 18234
= 17696 1
+ 9368 51
+ 17885 51
= 18248 1
+ 1 9463
spec 15999 7903 16001
+ 1 9508
+ 5 9510
= 18253 8
refl 18252
law 18255
subst 18254 9508 9463 9509 18256
spec 17917 51 17918
subst 18249 18252 18250 18257 18258
subst 18249 18250 18079 18251 18259
s 9368
= 1 18248
+ 9368 0
s 18263
+ 17885 0
s 18265
= 18266 208
add0 9368
law 18268
refl 18264
law 18270
subst 18267 18263 9368 18269 18271
addS 9368 0
law 18273
subst 18249 18264 18261 18272 18274
refl 18247
law 18276
subst 18262 18247 18261 18275 18277
= 17696 208
= 17695 1
* 246 1
* 9097 5
= 18282 1
+ 55 7903
+ 8745 369
= 18285 9397
refl 18284
law 18287
subst 18286 55 1 8798 18288
spec 9100 1 9445
subst 18283 18284 9368 18289 18290
= 17695 64
refl 18241
law 18293
subst 18292 208 246 8805 18294
subst 18280 18281 9368 18291 18295
refl 18242
law 18297
subst 18279 18241 9368 18296 18298
subst 18246 18261 18247 18278 18299
subst 18246 18247 18079 18260 18300
refl 18243
law 18302
subst 18245 18242 18079 18301 18303
* 1 17696
= 17697 18305
s 208
= 9263 1
+ 246 51
+ 9097 51
= 18310 1
+ 51 8776
+ 51 8779
= 18313 246
refl 18312
law 18315
subst 18314 8776 246 8778 18316
spec 9378 51 9381
subst 18311 18312 18078 18317 18318
s 246
= 1 18310
+ 246 0
s 18322
+ 9097 0
s 18324
= 18325 208
add0 246
law 18327
refl 18323
law 18329
subst 18326 18322 246 18328 18330
addS 246 0
law 18332
subst 18311 18323 18320 18331 18333
refl 18309
law 18335
subst 18321 18309 18320 18334 18336
= 9263 208
refl 18307
law 18339
subst 18338 208 246 8805 18340
subst 18308 18320 18309 18337 18341
subst 18308 18309 18078 18319 18342
* 18307 18242
refl 18344
law 18345
subst 18306 18307 18078 18343 18346
subst 17698 18243 18080 18304 18347
subst 17698 18080 17706 18240 18348
subst 17698 17706 17708 18077 18349
subst 17694 208 5 7365 18350
mp 17688 17689 18351
intro 18352
mp 17685 2025 18353
intro 18354
gen 18355
mp 211 7358 18356
intro 18357
dne 18358
intro 18359
gen 18360
mp 377 17679 18361
intro 18362
spec 213 1 2025
mp 207 18364 5497
intro 18365
gen 18366
mp 368 18363 18367
intro 18368
imp 346 89
all 18370
= 13302 17
imp 18372 89
all 18373
imp 18374 89
imp 18375 89
imp 646 18376
imp 18377 89
imp 18378 89
all 18379
imp 18380 89
* 208 5
spec 330 18382 2025
spec 18381 17 18383
imp 654 89
all 18385
imp 18386 89
spec 18385 1 2025
imp 13309 654
* 411 1
+ 18390 5
= 18391 542
imp 18392 89
all 18393
imp 18394 89
imp 18395 89
imp 1032 18396
imp 18397 89
imp 18398 1041
all 18399
= 339 549
imp 18401 89
all 18402
imp 18403 89
imp 18404 89
imp 337 18405
imp 18406 89
= 549 348
imp 18408 89
all 18409
imp 18410 89
imp 18411 89
imp 337 18412
imp 18413 89
imp 18407 18414
all 18415
all 18416
spec 359 127 2025
spec 18417 17 18418
spec 18400 5 18419
spec 18389 1 18420
mp 346 18421 2025
mp 355 18388 18422
intro 18423
mp 18387 2025 18424
intro 18425
gen 18426
mp 18371 18384 18427
intro 18428
dne 18429
gen 18430
gen 18431
gen 18432
mp 366 18369 18433
intro 18434
mp 345 2025 13432
intro 18436
dne 18437
mp 337 2025 18438
mp 343 2025 2025
intro 18440
intro 18441
mp 345 2025 18442
intro 18443
dne 18444
spec 494 1 2025
= 1 13445
subst 18447 339 142 2025 13453
subst 3605 339 348 13454 18448
mp 349 18446 18449
intro 18450
mp 496 2025 18451
intro 18452
gen 18453
mp 342 18445 18454
intro 18455
dne 18456
mp 352 18439 18457
intro 18458
intro 18459
gen 18460
gen 18461
gen 18462
gen 18463
mp 360 18435 18464
intro 18465
= 319 183
imp 18467 89
all 18468
imp 18469 89
imp 18470 89
imp 317 18471
imp 18472 89
imp 18473 89
all 18474
imp 18475 89
imp 329 18476
all 18477
= 7371 0
imp 18479 89
all 18480
imp 18481 89
imp 18482 89
imp 7369 18483
imp 18484 89
imp 18485 89
all 18486
imp 18487 89
ind 329
+ 58 0
= 18490 0
imp 18491 89
all 18492
imp 18493 89
imp 18494 89
imp 250 18495
imp 18496 89
spec 18486 0 2025
mp 250 2025 16987
* 208 0
+ 18500 0
= 18501 0
spec 18492 0 2025
* 6 0
+ 18504 0
= 18505 1
mul0 208
law 18507
add0 18500
law 18509
subst 18506 18500 0 18508 18510
mp 18502 18503 18511
intro 18512
mp 18494 18499 18513
intro 18514
mp 18497 18498 18515
intro 18516
mp 18488 18489 18517
+ 601 5
= 18519 313
imp 18520 89
all 18521
imp 18522 89
imp 18523 89
imp 2905 18524
imp 18525 89
imp 18526 89
all 18527
imp 18528 89
mp 323 2025 2025
intro 18530
intro 18531
mp 325 2025 18532
intro 18533
dne 18534
+ 13483 5
= 18536 591
imp 18537 89
all 18538
imp 18539 89
imp 18540 89
imp 2981 18541
imp 18542 89
imp 18543 89
all 18544
imp 18545 89
= 6 313
imp 18547 89
= 9197 591
imp 18549 89
all 18550
imp 18551 89
+ 601 183
= 18553 313
imp 18554 89
all 18555
imp 18556 89
imp 18557 89
imp 18552 18558
imp 18559 89
spec 18544 6 2025
imp 9855 89
imp 18562 9293
imp 3542 18563
spec 225 6 2025
spec 18564 313 18565
mp 10060 18566 2025
mp 18548 18567 2025
mp 18552 2025 18568
+ 318 6
= 18570 183
spec 18555 1 2025
+ 598 183
= 18573 1
s 319
s 13475
= 18576 208
refl 18575
law 18578
subst 18577 319 17 2025 18579
addS 318 5
law 18581
subst 18574 18575 183 18580 18582
mp 18571 18572 18583
intro 18584
mp 18557 18569 18585
intro 18586
mp 18560 18561 18587
intro 18588
mp 18546 2025 18589
intro 18590
+ 601 0
= 18592 313
imp 18593 89
all 18594
imp 18595 89
imp 18596 89
imp 12057 18597
imp 18598 89
spec 18544 0 2025
spec 250 127 2025
mp 12057 2025 18601
* 313 208
+ 18603 0
= 18604 183
spec 18594 208 2025
+ 13889 0
= 18607 1
+ 318 313
= 13735 1
+ 64 1
+ 64 183
= 18611 18612
= 1 591
= 1 183
refl 6
law 18616
subst 18615 6 313 2025 18617
refl 313
law 18619
subst 18614 313 6 18618 18620
+ 58 6
refl 18622
law 18623
subst 18613 6 313 18621 18624
subst 18610 18570 183 18583 18625
mulS 313 1
law 18627
add0 18603
law 18629
subst 18608 18603 18609 18628 18630
subst 18608 18609 183 18626 18631
mp 18605 18606 18632
intro 18633
mp 18596 18602 18634
intro 18635
mp 18599 18600 18636
intro 18637
mp 18546 2025 18638
intro 18639
mp 18548 18591 18640
intro 18641
dne 18642
mp 18546 2025 18643
intro 18644
gen 18645
mp 322 18535 18646
intro 18647
dne 18648
intro 18649
mp 325 2025 13626
intro 18651
dne 18652
mp 317 18650 18653
mp 18529 2025 18654
intro 18655
gen 18656
mp 328 2025 18657
intro 18658
dne 18659
intro 18660
gen 18661
mp 18478 18518 18662
gen 18663
mp 331 18466 18664
intro 18665
imp 9298 298
imp 259 18667
all 18668
imp 18669 302
imp 18670 89
imp 18671 89
imp 259 18672
imp 18673 89
imp 18674 89
all 18675
imp 18676 89
imp 310 18677
all 18678
imp 1479 298
imp 259 18680
all 18681
imp 18682 215
imp 18683 89
imp 18684 89
imp 259 18685
imp 18686 89
imp 18687 89
all 18688
imp 18689 89
ind 310
= 59 183
imp 18692 89
all 18693
imp 18694 89
imp 1479 18695
imp 259 18696
all 18697
imp 117 89
imp 18698 18699
imp 18700 89
imp 18701 89
imp 250 18702
imp 18703 89
spec 18688 208 2025
= 246 0
imp 18706 89
all 18707
imp 18708 89
spec 196 0 2025
spec 2271 1 2272
spec 2270 0 18711
mp 259 18712 2025
mp 1479 18713 2025
mp 18709 18710 18714
intro 18715
dne 18716
intro 18717
intro 18718
gen 18719
mp 18698 2025 18720
mp 117 18721 13284
intro 18722
mp 18701 18499 18723
intro 18724
mp 18704 18705 18725
intro 18726
mp 18690 18691 18727
= 8 591
imp 18729 89
all 18730
imp 18731 89
imp 18732 298
imp 259 18733
all 18734
imp 18735 2092
imp 18736 89
imp 18737 89
imp 259 18738
imp 18739 89
imp 18740 89
all 18741
imp 18742 89
* 5 183
= 246 18744
imp 18745 89
all 18746
imp 18747 89
* 17 313
= 59 18749
imp 18750 89
all 18751
imp 18752 89
imp 9298 18753
imp 259 18754
all 18755
= 128 18744
imp 18757 89
all 18758
imp 18759 89
imp 18760 89
imp 18756 18761
imp 18762 89
imp 18763 89
imp 18748 18764
imp 18765 89
spec 18741 9455 2025
spec 266 1 2025
spec 265 6 18768
mp 259 18769 2025
spec 250 5 2025
mp 7318 18770 18771
mp 18748 2025 18772
imp 18615 89
spec 3891 183 3893
imp 393 446
imp 259 18776
spec 18777 1 2025
mp 259 18778 2025
spec 281 17 4682
spec 224 183 8499
mp 9298 18781 2025
mp 18774 18782 2025
mp 317 18780 18783
mp 294 18779 18784
mp 298 18775 18785
mp 18753 2025 18786
intro 18787
= 64 18744
spec 18751 5 2025
= 3786 18749
subst 1205 1 183 2025 2088
* 1 313
= 318 18793
spec 66 183 2025
spec 18794 5 18795
subst 18791 183 1 18792 18796
mp 18789 18790 18797
intro 18798
mp 18753 2025 18799
intro 18800
mp 18774 18788 18801
intro 18802
dne 18803
intro 18804
intro 18805
gen 18806
mp 18756 2025 18807
= 8 18744
imp 18809 89
all 18810
imp 18811 89
spec 8570 1 8571
spec 14129 9455 18813
mp 136 18814 2025
spec 289 1 2025
spec 288 6 18816
mp 7318 18817 18771
mp 18812 18815 18818
mp 18760 18808 18819
intro 18820
mp 18763 18773 18821
intro 18822
mp 18766 18767 18823
intro 18824
intro 18825
mp 136 2025 2025
intro 18827
intro 18828
mp 303 2025 18829
intro 18830
dne 18831
mp 136 18826 18832
intro 18833
mp 301 2025 2025
intro 18835
intro 18836
mp 303 2025 18837
intro 18838
dne 18839
mp 301 18834 18840
intro 18841
mp 304 2025 2025
intro 18843
intro 18844
mp 306 2025 18845
intro 18846
dne 18847
mp 304 18842 18848
intro 18849
mp 306 2025 12776
intro 18851
dne 18852
mp 259 18850 18853
intro 18854
mp 307 18855 2025
mp 18743 2025 18856
intro 18857
gen 18858
mp 309 2025 18859
intro 18860
dne 18861
intro 18862
gen 18863
mp 18679 18728 18864
gen 18865
mp 312 18666 18866
intro 18867
+ 3906 1
= 18869 69
imp 18870 89
all 18871
imp 18872 89
= 25 3906
imp 18874 89
all 18875
imp 18876 89
= 128 15404
imp 18878 89
all 18879
imp 18880 89
+ 15404 1
= 18882 5
imp 18883 89
all 18884
imp 18885 89
imp 18886 136
imp 18881 18887
spec 14130 9395 14131
spec 18888 59 18889
= 5 9395
spec 13989 9395 13990
= 1 3906
refl 9395
law 18894
subst 18893 9395 5 8095 18895
mp 18891 18892 18896
mp 18877 18890 18897
= 18882 163
imp 18899 89
all 18900
imp 18901 89
imp 259 18902
imp 2645 18903
= 162 761
imp 18905 89
all 18906
imp 18907 89
imp 123 18908
imp 8277 18909
all 18910
spec 8206 5 8207
spec 18911 51 18912
spec 18904 1 18913
mp 4574 18914 4596
mp 259 18915 2025
mp 18873 18898 18916
intro 18917
gen 18918
gen 18919
mp 290 18868 18920
intro 18921
+ 2168 1
= 18923 8779
imp 18924 89
all 18925
imp 18926 89
= 6861 18
imp 18928 89
all 18929
imp 18930 89
imp 18931 14127
all 18932
spec 181 5 2025
spec 18933 1 18934
spec 179 51 18935
= 184 8779
imp 18937 89
all 18938
imp 18939 89
= 18923 183
imp 18941 89
all 18942
imp 18943 89
+ 2173 1
= 18945 313
imp 18946 89
all 18947
imp 18948 89
= 18945 5
imp 18950 89
all 18951
imp 18952 89
imp 3542 18953
imp 18949 18954
+ 9109 1
= 18956 17
imp 18957 89
all 18958
imp 18959 89
= 18956 5
imp 18961 89
all 18962
imp 18963 89
imp 123 18964
imp 18960 18965
all 18966
spec 140 8779 2025
spec 18967 6 18968
spec 18955 8776 18969
= 8779 6
imp 9857 18953
spec 125 8779 2025
spec 18972 6 18973
subst 18615 6 9097 9868 18617
subst 9857 9097 6 18975 9705
mp 18971 18974 18976
mp 18944 18970 18977
= 7 8779
imp 18979 89
all 18980
imp 18981 89
spec 8019 8776 8024
mp 188 18983 2025
= 208 8776
spec 8771 8776 8772
subst 8780 8776 246 8778 8795
subst 8770 246 8776 18987 8805
mp 18985 18986 18988
mp 18982 18984 18989
mp 18940 18978 18990
mp 18927 18936 18991
intro 18992
gen 18993
gen 18994
mp 283 18922 18995
intro 18996
= 1620 378
imp 18998 89
all 18999
imp 19000 89
* 127 64
= 19002 69
spec 18999 64 2025
* 142 1069
= 19005 1
* 268 5
* 761 17
= 19008 3786
refl 19007
law 19010
subst 19009 268 17 2025 19011
= 1 19008
spec 4505 5 4506
subst 19013 19007 19002 19014 19011
subst 19006 19007 69 19012 19015
mp 19003 19004 19016
intro 19017
mp 19001 2025 19018
intro 19019
gen 19020
mp 271 2025 19021
intro 19022
dne 19023
intro 19024
gen 19025
gen 19026
gen 19027
mp 280 18997 19028
intro 19029
+ 1233 1
= 19031 69
imp 19032 89
all 19033
imp 19034 89
= 19031 5
imp 19036 89
all 19037
imp 19038 89
imp 19039 259
imp 1237 19040
spec 2271 1233 2272
spec 19041 59 19042
= 51 1233
imp 3699 259
spec 125 51 2025
spec 19045 1233 19046
mp 19044 19047 9564
mp 1237 19043 19048
= 19031 163
imp 19050 89
all 19051
imp 19052 89
imp 259 19053
imp 523 19054
= 14176 761
imp 19056 89
all 19057
imp 19058 89
imp 123 19059
imp 389 19060
all 19061
spec 14191 5 14192
spec 19062 51 19063
spec 19055 1 19064
mp 255 19065 2025
mp 259 19066 2025
mp 19035 19049 19067
intro 19068
intro 19069
gen 19070
gen 19071
mp 267 19030 19072
intro 19073
gen 7326
mp 251 19074 19075
intro 19076
= 236 235
= 235 2516
imp 19079 4734
imp 8177 19080
= 2516 236
imp 19082 767
imp 14127 19083
all 19084
spec 241 5 2025
spec 19085 17 19086
spec 19081 1 19087
mp 405 19088 8215
* 127 6
= 1 19090
refl 235
law 19092
subst 19091 235 236 2025 19093
mp 19078 19089 19094
subst 1399 5 17 19095 3712
mp 37 2025 19096
intro 19097
imp 147 2519
imp 6880 2523
all 19100
spec 241 17 2025
spec 19101 5 19102
spec 19099 1 19103
mp 132 19104 2025
mp 237 19105 2025
mp 37 2025 19106
intro 19107
mp 8211 19098 19108
intro 19109
dne 19110
intro 19111
gen 19112
gen 19113
gen 19114
mp 245 19077 19115
intro 19116
= 9455 0
= 142 143
= 1 9112
refl 2178
law 19121
subst 19120 2178 127 5049 19122
subst 19119 0 1 5495 19123
subst 6970 128 17 2025 19124
intro 19125
= 18611 0
= 15237 0
imp 19128 206
spec 233 64 2025
spec 19129 1 19130
+ 1069 5
= 19132 1
= 1 18744
mulS 1 5
law 19135
refl 9455
law 19137
subst 19134 9455 18611 19136 19138
subst 19133 9455 0 2025 19139
mp 19127 19131 19140
mp 206 19126 19141
intro 19142
+ 19090 9455
+ 19090 0
= 19144 19145
+ 1 18744
= 19147 8782
= 18744 0
imp 19148 19149
+ 1 18749
= 19151 13
= 18749 5
imp 19152 19153
all 19154
spec 46 9455 2025
spec 19155 0 19156
spec 19150 19090 19157
* 142 183
+ 19159 18744
= 19160 1
* 128 6
* 6732 183
= 19163 1
* 17 6
* 127 183
= 19166 1
+ 19159 0
= 1 19168
add0 19090
law 19170
refl 19145
law 19172
subst 19169 19145 19090 19171 19173
= 1 19159
refl 19090
law 19176
subst 19175 19090 19165 2025 19177
subst 19167 19090 19145 19174 19178
= 19163 9872
refl 19162
law 19181
subst 19180 128 17 2025 19182
subst 19164 19165 19145 19179 19183
+ 2531 127
+ 64 19185
+ 1 19186
= 1 19163
* 2169 9097
+ 5 142
* 19190 2165
= 19191 1
+ 1 64
+ 19193 19185
+ 17233 1
+ 5 15237
= 19195 19196
spec 22 64 14568
spec 19197 19185 19198
* 1 9097
* 127 9097
+ 19200 19201
* 5 2165
* 142 2165
+ 19203 19204
= 19205 1
+ 19193 19201
+ 17233 19204
= 19208 19195
= 19204 1
+ 127 2531
spec 5970 2531 5971
+ 15404 163
+ 3938 161
= 19214 1
+ 127 163
+ 142 161
= 19217 143
refl 19216
law 19219
subst 19218 163 2531 2536 19220
= 19214 9087
spec 53 127 2025
refl 19213
law 19224
subst 19222 15404 127 19223 19225
subst 19215 19216 19211 19221 19226
* 142 246
+ 3938 1620
= 19228 19229
spec 17300 51 17301
spec 19230 5 19231
subst 19210 19213 19211 19227 19232
subst 19210 19211 19185 19212 19233
refl 19207
law 19235
subst 19209 19201 19185 19234 19236
+ 1 19204
= 19205 19238
= 19203 1
+ 52 64
+ 9395 1069
+ 1 1069
= 19242 19243
refl 19241
law 19245
subst 19244 52 1 9399 19246
spec 9405 5 9407
subst 19240 19241 19193 19247 19248
refl 19202
law 19250
subst 19239 19200 19193 19249 19251
subst 19206 19207 19194 19237 19252
* 19190 1
+ 59 1620
= 19254 19255
spec 79 127 14689
spec 19256 9097 19257
subst 19192 19202 19194 19253 19258
subst 19192 19194 19187 19199 19259
* 2169 6
* 19190 183
= 19262 19254
refl 19261
law 19264
subst 19263 6 9097 9868 19265
spec 5970 1 5971
subst 19180 128 2169 19267 19182
subst 19164 19261 19189 19266 19268
subst 19164 19189 19187 19260 19269
subst 19188 19162 19187 19270 19182
+ 19185 19193
+ 945 142
+ 19273 17233
= 19274 1
+ 64 127
+ 1 19276
+ 2531 19277
+ 1069 142
+ 5 19279
+ 945 19280
= 19281 1
+ 2531 19276
+ 1 19283
+ 945 19279
+ 5 19285
= 19286 8
+ 945 15237
+ 1069 8932
= 19288 19289
spec 17406 64 17407
spec 19290 127 19291
refl 19284
law 19293
subst 19287 19283 19186 19292 19294
spec 17406 1 17407
spec 16484 19276 19296
subst 19282 19284 19187 19295 19297
+ 127 19193
+ 2531 19299
+ 142 17233
+ 945 19301
= 19302 8932
= 19301 1
+ 127 64
+ 1 19305
+ 142 1069
+ 5 19307
= 19308 8
spec 5970 64 5971
refl 19306
law 19311
subst 19309 19305 19276 19310 19312
spec 15011 64 15012
subst 19304 19306 19277 19313 19314
refl 19300
law 19316
subst 19303 19299 19277 19315 19317
+ 19273 1
+ 945 143
= 19319 19320
+ 4056 5
+ 19322 1
= 19323 17402
all 19324
spec 23 2531 2025
spec 19325 127 19326
spec 19321 19193 19327
subst 19275 19300 19278 19318 19328
subst 19275 19278 19187 19298 19329
+ 19185 9455
+ 19273 18744
= 19332 19319
= 18744 1
= 18744 59
subst 19335 6 9097 9868 19138
subst 19334 19200 19193 19249 19336
refl 19331
law 19338
subst 19333 9455 19193 19337 19339
= 19160 19147
= 19159 1
= 19159 1620
subst 19343 6 9097 9868 19177
subst 19342 19201 19185 19234 19344
refl 19144
law 19346
subst 19341 19090 19185 19345 19347
subst 19161 19331 19272 19340 19348
subst 19161 19272 19187 19330 19349
subst 19161 19187 19162 19271 19350
subst 19161 19162 19145 19184 19351
mp 19146 19158 19352
mp 19118 19143 19353
mp 2518 2025 19354
intro 19355
gen 19356
mp 131 2025 19357
intro 19358
dne 19359
intro 19360
intro 19361
gen 19362
gen 19363
gen 19364
mp 242 19117 19365
intro 19366
+ 5 208
= 19368 0
= 208 0
imp 19369 19370
imp 232 19371
all 19372
= 8782 0
imp 19374 5475
ind 232
mp 19375 19376 5491
= 9 0
nz 8
law 19379
s 18
= 19381 1
+ 17 6
= 1 19383
addS 5 1
law 19385
refl 19368
law 19387
subst 19384 19368 9 19386 19388
subst 19382 19368 0 2025 19389
mp 19378 19380 19390
intro 19391
dne 19392
intro 19393
intro 19394
gen 19395
mp 19373 19377 19396
gen 19397
mp 234 19367 19398
intro 19399
spec 8022 1 8023
spec 3544 5 19401
spec 13144 1 13145
mp 123 19403 2025
mp 202 19404 2025
mp 201 19402 19405
mp 219 19406 2025
mp 8683 8684 19407
intro 19408
dne 19409
intro 19410
intro 19411
gen 19412
gen 19413
mp 230 19400 19414
intro 19415
mp 207 18364 2025
spec 1292 1 2025
+ 591 5
= 19419 1
= 1 148
refl 150
law 19422
subst 19421 150 17 2025 19423
subst 1501 17 150 19424 2032
= 19419 143
+ 51 2169
+ 127 208
+ 142 6
= 1 19429
= 19429 1
+ 127 246
+ 142 9097
= 19433 1
+ 51 128
+ 51 6732
= 19436 246
refl 19435
law 19438
subst 19437 128 2169 19267 19439
+ 142 246
+ 51 143
= 19441 19442
spec 15001 51 15002
spec 19443 1 19444
subst 19434 19435 19427 19440 19445
= 19429 143
refl 19428
law 19448
subst 19447 208 246 8805 19449
subst 19431 19432 19427 19446 19450
subst 19430 19428 19427 19451 19449
+ 9073 1
+ 9075 5
= 19454 1
+ 9075 1
= 19456 19442
spec 9379 127 9380
spec 19457 1 19458
subst 19455 19435 19427 19440 19459
= 19419 13
refl 695
law 19462
subst 19461 313 9073 9124 19463
subst 19420 19453 19427 19460 19464
subst 19420 19427 19428 19452 19465
subst 19426 208 5 7365 19466
subst 19420 150 17 19425 19467
mp 3535 19418 19468
intro 19469
mp 1294 2025 19470
intro 19471
gen 19472
mp 211 19417 19473
intro 19474
dne 19475
mp 3538 2025 19476
intro 19477
= 127 128
= 1 2178
refl 2176
law 19481
subst 19480 2176 17 2182 19482
subst 19479 0 1 5495 19483
subst 5218 25 5 2025 19484
mp 37 2025 19485
intro 19486
dne 19487
mp 3538 2025 19488
intro 19489
mp 207 19478 19490
intro 19491
dne 19492
mp 3538 2025 19493
intro 19494
gen 19495
mp 122 2025 19496
intro 19497
dne 19498
intro 19499
intro 19500
gen 19501
gen 19502
mp 226 19416 19503
intro 19504
= 8 183
imp 19506 89
all 19507
imp 19508 89
imp 1160 19509
all 19510
imp 221 19511
all 19512
imp 112 89
imp 19514 1479
all 19515
ind 221
mp 112 2025 5428
intro 19518
dne 19519
intro 19520
gen 19521
mp 19516 19517 19522
spec 189 17 7773
spec 8212 1 2025
imp 665 12079
spec 190 17 2025
spec 19526 1 19527
mp 136 19528 2025
subst 2116 208 5 7365 19529
mp 3538 2025 19530
intro 19531
mp 302 19525 19532
mp 294 19524 19533
subst 18732 208 5 7365 19534
mp 4605 2025 19535
intro 19536
gen 19537
mp 211 19417 19538
intro 19539
dne 19540
mp 19509 2025 19541
intro 19542
spec 112 6 2025
subst 9298 0 1 5495 19544
mp 19509 2025 19545
intro 19546
mp 207 19543 19547
intro 19548
dne 19549
intro 19550
gen 19551
intro 19552
gen 19553
mp 19513 19523 19554
mp 222 19505 19555
intro 19556
imp 19370 89
= 6 208
imp 19559 89
all 19560
imp 19561 89
imp 19558 19562
imp 213 19563
all 19564
imp 5475 89
= 0 208
imp 19567 89
all 19568
imp 19569 89
imp 19566 19570
ind 213
mp 5475 2025 4706
intro 19573
dne 19574
intro 19575
mp 19571 19572 19576
= 208 208
spec 19560 1 2025
refl 208
law 19580
mp 19578 19579 19581
intro 19582
intro 19583
intro 19584
gen 19585
mp 19565 19577 19586
mp 214 19557 19587
intro 19588
mp 201 19402 2025
spec 125 1 2025
spec 124 5 19591
subst 1399 5 1 2025 3712
mp 1205 19592 19593
mp 219 19590 19594
mp 8683 8684 19595
intro 19596
intro 19597
gen 19598
gen 19599
mp 205 19589 19600
intro 19601
nz 1
law 19603
= 19368 5885
+ 1 6
= 19606 8782
= 6 0
imp 19607 19608
+ 1 183
= 19610 13
= 183 5
imp 19611 19612
all 19613
spec 46 208 2025
spec 19614 0 19615
spec 19609 5 19616
= 19383 1
= 1 2176
refl 5885
law 19620
subst 19619 5885 5 5887 19621
subst 16998 5 5885 19622 2025
+ 17 9097
= 19624 1
spec 9694 1 9700
subst 19625 9377 16995 17005 19626
= 19383 25
subst 19628 208 246 8805 19388
subst 19618 15998 16995 19627 19629
subst 19618 16995 7 17013 19630
subst 19618 7 5885 19623 19631
mp 19605 19617 19632
mp 19370 19604 19633
mp 89 2025 19634
intro 19635
gen 19636
mp 194 2025 19637
intro 19638
dne 19639
intro 19640
gen 19641
mp 197 19602 19642
intro 19643
spec 8015 1 2025
+ 313 5
= 19646 208
= 1 150
refl 25
law 19649
subst 19648 25 5 2025 19650
subst 1399 5 25 19651 3712
= 19646 1
+ 51 42
s 25
s 150
= 1 19656
= 19656 1
+ 42 51
+ 6352 51
= 19660 1
+ 1 2165
spec 15999 17 16001
+ 1 2168
+ 5 2173
= 19665 8
refl 19664
law 19667
subst 19666 2168 2165 2172 19668
+ 6352 1
= 19670 9696
spec 22 17 14568
spec 19671 51 19672
subst 19661 19664 19662 19669 19673
subst 19661 19662 19654 19663 19674
s 42
= 1 19660
+ 42 0
s 19678
+ 6352 0
s 19680
= 19681 208
add0 42
law 19683
refl 19679
law 19685
subst 19682 19678 42 19684 19686
addS 42 0
law 19688
subst 19661 19679 19676 19687 19689
refl 19659
law 19691
subst 19677 19659 19676 19690 19692
= 19656 208
refl 19655
law 19695
subst 19694 25 42 6387 19696
subst 19658 19676 19659 19693 19697
subst 19658 19659 19654 19675 19698
subst 19657 19655 19654 19699 19696
+ 9073 5
= 19701 1
+ 51 150
= 19703 246
refl 9693
law 19705
subst 19704 25 42 6387 19706
= 19453 19435
spec 9379 17 9380
spec 19708 1 19709
subst 19702 9693 19654 19707 19710
= 19646 13
refl 184
law 19713
subst 19712 183 2165 2200 19714
subst 19653 9813 19654 19711 19715
subst 19653 19654 19655 19700 19716
subst 19647 25 5 19652 19717
mp 185 19645 19718
intro 19719
mp 8017 2025 19720
intro 19721
gen 19722
mp 122 2025 19723
intro 19724
dne 19725
intro 19726
gen 19727
gen 19728
mp 191 19644 19729
intro 19730
spec 145 1 2025
+ 128 5
= 19733 18
= 6861 128
= 6732 127
imp 19735 19736
= 12300 8
= 12299 5
imp 19738 19739
all 19740
spec 40 128 2025
spec 19741 17 19742
spec 19737 5 19743
+ 6732 17
= 19745 1
+ 1 6352
+ 148 5
= 1 19748
= 19748 1
+ 6651 5
= 19751 1
+ 5 2169
spec 32 127 14861
+ 17 6732
= 19755 25
refl 9696
law 19757
subst 19756 128 2169 19267 19758
+ 6651 1
+ 17 143
= 19760 19761
spec 9713 127 9714
spec 19762 1 19763
subst 19752 9696 19753 19759 19764
subst 19752 19753 19747 19754 19765
= 19748 13
refl 174
law 19768
subst 19767 150 6352 6676 19769
subst 19750 19670 19747 19766 19770
subst 19749 174 19747 19771 19769
+ 2169 5
+ 19190 17
= 19774 1
+ 1 150
+ 5 148
= 19777 8
refl 19776
law 19779
subst 19778 150 6352 6676 19780
+ 19190 1
= 19782 15010
spec 22 127 14568
spec 19783 5 19784
subst 19775 19776 19747 19781 19785
= 19745 42
refl 19733
law 19788
subst 19787 128 2169 19267 19789
subst 19746 19773 19747 19786 19790
subst 19746 19747 174 19772 19791
subst 19746 174 18 2025 19792
mp 19734 19744 19793
mp 129 19732 19794
intro 19795
mp 147 2025 19796
intro 19797
gen 19798
mp 177 2025 19799
intro 19800
dne 19801
intro 19802
gen 19803
gen 19804
gen 19805
mp 182 19731 19806
intro 19807
= 9014 161
imp 19809 89
all 19810
imp 19811 89
= 9026 4358
imp 19813 89
all 19814
imp 19815 89
+ 2531 1620
+ 4358 19817
= 19818 161
spec 19814 19817 2025
+ 945 64
+ 8880 19821
= 19822 3871
= 1 14419
refl 505
law 19825
subst 19824 505 142 2025 19826
subst 2411 142 505 19827 12220
* 14419 5
+ 945 19829
+ 8880 19830
* 14419 1
= 19831 19832
= 1 6732
refl 128
law 19835
subst 19834 128 17 2025 19836
subst 1501 17 128 19837 2032
= 19831 1
+ 2531 4056
+ 4375 19840
+ 64 19841
* 505 128
* 14419 6732
= 1 19844
= 19844 1
+ 5 394
* 19847 2169
+ 17 542
* 19849 19190
= 19850 1
+ 64 2531
+ 4375 4056
+ 19852 19853
+ 1069 945
+ 6103 4066
+ 19855 19856
= 19857 1
+ 2531 19853
+ 64 19859
+ 945 19856
+ 1069 19861
= 19862 15237
+ 945 14500
+ 6103 8932
= 19864 19865
spec 17406 4375 17407
spec 19866 4056 19867
refl 19860
law 19869
subst 19863 19859 19841 19868 19870
+ 19855 1
= 19872 19289
spec 15351 2531 15352
spec 19873 19853 19874
subst 19858 19860 19842 19871 19875
* 5 2169
* 394 2169
+ 19877 19878
* 17 19190
* 542 19190
+ 19880 19881
= 19882 1
+ 19852 19878
+ 19855 19881
= 19885 19872
= 19881 1
+ 1588 4358
+ 4219 8880
= 19889 1
+ 4375 4358
+ 6103 8880
= 19892 14500
spec 15073 127 15074
refl 19891
law 19895
subst 19893 4358 4056 19894 19896
+ 1 8880
= 19889 19898
refl 19888
law 19900
subst 19899 1588 4375 15075 19901
subst 19890 19891 19853 19897 19902
* 542 8
+ 4219 3005
= 19904 19905
spec 7152 1 7153
spec 19906 127 19907
subst 19887 19888 19853 19903 19908
refl 19884
law 19910
subst 19886 19878 19853 19909 19911
+ 1 19881
= 19882 19913
= 19880 1
+ 59 2531
+ 69 945
= 19917 8933
refl 19916
law 19919
subst 19918 59 64 3789 19920
spec 14633 1 14634
spec 72 127 19922
subst 19915 19916 19852 19921 19923
refl 19879
law 19925
subst 19914 19877 19852 19924 19926
subst 19883 19884 19854 19912 19927
* 19849 1
+ 70 3005
= 19929 19930
* 150 1
+ 268 59
= 19932 19933
all 19934
spec 80 5 2025
spec 19935 394 19936
spec 19931 2169 19937
subst 19851 19879 19854 19928 19938
subst 19851 19854 19842 19876 19939
* 19847 128
* 19849 6732
= 19942 19929
refl 19941
law 19944
subst 19943 128 2169 19267 19945
* 1 6732
= 19844 19947
spec 6456 5 6457
refl 19843
law 19950
subst 19948 505 19847 19949 19951
subst 19846 19941 19848 19946 19952
subst 19846 19848 19842 19940 19953
subst 19845 19843 19842 19954 19951
+ 4375 2531
+ 64 19956
+ 4056 19957
+ 6103 945
+ 1069 19959
+ 4066 19960
= 19961 1
+ 4056 19956
+ 64 19963
+ 4066 19959
+ 1069 19965
= 19966 15237
= 19965 1
+ 4056 2531
+ 4375 19969
+ 4066 945
+ 6103 19971
= 19972 14500
+ 4066 1
+ 1 4066
= 19974 19975
spec 15 4056 2025
spec 19976 2531 19977
refl 19970
law 19979
subst 19973 19969 19840 19978 19980
+ 4066 14500
+ 6103 19974
= 19982 19983
+ 4169 8
+ 4169 1
+ 5 19986
= 19985 19987
all 19988
spec 34 4056 2025
spec 19989 4375 19990
spec 19984 2531 19991
subst 19968 19970 19841 19981 19992
refl 19964
law 19994
subst 19967 19963 19841 19993 19995
+ 4066 15237
+ 1069 19974
= 19997 19998
spec 19989 64 19990
spec 19999 19956 20000
subst 19962 19964 19842 19996 20001
* 505 1
+ 2531 20003
+ 4056 20004
+ 4066 19830
= 20006 19974
= 19830 1
+ 64 4375
+ 2531 20009
+ 1069 6103
+ 945 20011
= 20012 1
+ 2531 4375
+ 64 20014
+ 945 6103
+ 1069 20016
= 20017 15237
spec 8934 4375 8935
refl 20015
law 20020
subst 20018 20014 19956 20019 20021
spec 19290 4375 19291
subst 20013 20015 19957 20022 20023
= 19830 8932
= 19829 1
* 19847 1
* 19849 5
= 20028 1
+ 59 1588
+ 69 4219
= 20031 1
+ 64 1588
+ 1069 4219
= 20034 15237
refl 20033
law 20036
subst 20035 1588 4375 15075 20037
= 20031 7121
refl 20030
law 20040
subst 20039 59 64 3789 20041
subst 20032 20033 20009 20038 20042
spec 19931 1 19937
subst 20029 20030 20009 20043 20044
= 19829 64
refl 20003
law 20047
subst 20046 505 19847 19949 20048
subst 20026 20027 20009 20045 20049
refl 20004
law 20051
subst 20025 20003 20009 20050 20052
subst 20008 20010 19957 20024 20053
refl 20005
law 20055
subst 20007 20004 19957 20054 20056
+ 1 19830
= 19831 20058
+ 4358 20004
refl 20060
law 20061
subst 20059 4358 4056 19894 20062
subst 19839 20005 19958 20057 20063
subst 19839 19958 19842 20002 20064
subst 19839 19842 19843 19955 20065
subst 19833 128 17 19838 20066
subst 19823 505 142 19828 20067
mp 19819 19820 20068
intro 20069
mp 19816 2025 20070
intro 20071
gen 20072
mp 131 2025 20073
intro 20074
dne 20075
mp 19812 2025 20076
intro 20077
gen 20078
mp 146 2025 20079
intro 20080
dne 20081
intro 20082
intro 20083
gen 20084
gen 20085
gen 20086
gen 20087
mp 173 19808 20088
intro 20089
+ 394 127
+ 20091 1
= 20092 148
imp 20093 89
all 20094
imp 20095 89
+ 542 142
+ 20097 1
= 20098 20091
imp 20099 89
all 20100
imp 20101 89
+ 20091 8
= 20103 148
spec 20100 8 2025
+ 20097 18
= 20106 2169
+ 14419 1
= 20106 20108
= 20106 1
+ 127 394
+ 5 20111
+ 1 20112
+ 505 128
+ 14419 6732
= 1 20115
= 20115 1
+ 19847 2169
+ 19849 19190
= 20119 1
+ 1 20111
+ 5 20121
spec 32 20111 14861
+ 394 2169
+ 5 20124
+ 542 19190
+ 17 20126
= 20127 25
= 20126 1
+ 1 20091
+ 5 20097
= 20131 8
spec 6456 127 6457
refl 20130
law 20134
subst 20132 20091 20111 20133 20135
+ 549 8
+ 5 6585
= 20137 20138
all 20139
spec 34 394 2025
spec 20140 1 20141
spec 6343 127 20142
subst 20129 20130 20121 20136 20143
refl 20125
law 20145
subst 20128 20124 20121 20144 20146
+ 19849 1
+ 17 3102
= 20148 20149
spec 9713 394 9714
spec 20150 2169 20151
subst 20120 20125 20122 20147 20152
subst 20120 20122 20113 20123 20153
+ 19847 128
+ 19849 6732
= 20156 20148
refl 20155
law 20158
subst 20157 128 2169 19267 20159
+ 1 6732
= 20115 20161
refl 20114
law 20163
subst 20162 505 19847 19949 20164
subst 20117 20155 20118 20160 20165
subst 20117 20118 20113 20154 20166
subst 20116 20114 20113 20167 20164
+ 20111 13
+ 142 542
+ 20170 6800
= 20171 1
+ 1 19847
+ 127 20173
+ 5 19849
+ 142 20175
= 20176 1
+ 127 19847
+ 1 20178
+ 142 19849
+ 5 20180
= 20181 8
+ 142 25
= 20183 19761
spec 15001 5 15002
spec 20184 394 20185
refl 20179
law 20187
subst 20182 20178 20112 20186 20188
spec 15011 19847 15012
subst 20177 20179 20113 20189 20190
+ 394 13
+ 127 20192
+ 542 6800
+ 142 20194
= 20195 143
= 20194 1
+ 1 505
+ 5 14419
= 20199 8
refl 20198
law 20201
subst 20200 505 19847 19949 20202
spec 6343 5 20142
subst 20197 20198 20173 20203 20204
refl 20193
law 20206
subst 20196 20192 20173 20205 20207
+ 20170 1
+ 142 3102
= 20209 20210
= 6872 14998
all 20212
spec 23 127 2025
spec 20213 394 20214
spec 20211 13 20215
subst 20172 20193 20174 20208 20216
subst 20172 20174 20113 20191 20217
+ 20111 8
+ 20170 18
= 20220 20209
refl 20219
law 20222
subst 20221 8 13 6822 20223
+ 1 18
= 20106 20225
refl 20103
law 20227
subst 20226 20091 20111 20133 20228
subst 20110 20219 20169 20224 20229
subst 20110 20169 20113 20218 20230
subst 20110 20113 20114 20168 20231
subst 20109 128 17 19838 20232
subst 20107 505 142 19828 20233
mp 20104 20105 20234
intro 20235
mp 20102 2025 20236
intro 20237
gen 20238
mp 131 2025 20239
intro 20240
dne 20241
mp 20096 2025 20242
intro 20243
gen 20244
mp 146 2025 20245
intro 20246
dne 20247
intro 20248
intro 20249
gen 20250
gen 20251
gen 20252
gen 20253
mp 160 20090 20254
intro 20255
= 15009 17
spec 8196 8 2025
+ 394 18
= 20259 1
= 20259 13
= 1 12299
subst 20262 6732 127 2025 12440
subst 2339 127 6732 20263 11520
+ 1 19190
+ 12299 5
= 1 20266
= 20266 1
+ 12624 5
= 20269 1
+ 5 5969
spec 32 142 14861
+ 17 505
= 20273 25
spec 6095 1 6096
refl 15010
law 20276
subst 20274 143 5969 20275 20277
+ 12624 1
+ 17 3091
= 20279 20280
spec 9713 142 9714
spec 20281 1 20282
subst 20270 15010 20271 20278 20283
subst 20270 20271 20265 20272 20284
= 20266 13
spec 6095 5 6096
refl 6861
law 20288
subst 20286 6732 19190 20287 20289
subst 20268 19782 20265 20285 20290
subst 20267 6861 20265 20291 20289
+ 142 13
+ 394 6800
= 20294 1
+ 5 12299
= 20296 8
refl 20161
law 20298
subst 20297 6732 19190 20287 20299
spec 6344 1 6345
spec 15000 5 20301
subst 20295 20161 20265 20300 20302
= 20259 3091
refl 15009
law 20305
subst 20304 8 13 6822 20306
subst 20260 20293 20265 20303 20307
subst 20260 20265 6861 20292 20308
subst 20261 6732 127 20264 20309
subst 20260 128 17 19838 20310
mp 20257 20258 20311
intro 20312
mp 8198 2025 20313
intro 20314
gen 20315
mp 131 2025 20316
intro 20317
dne 20318
mp 14127 2025 20319
intro 20320
gen 20321
mp 131 2025 20322
intro 20323
dne 20324
intro 20325
intro 20326
gen 20327
gen 20328
gen 20329
mp 141 20256 20330
intro 20331
= 5885 1
spec 121 0 2025
= 2176 1
subst 20335 5 1 2025 5887
mp 20333 20334 20336
intro 20337
intro 20338
gen 20339
gen 20340
mp 126 20332 20341
intro 20342
= 8776 208
spec 115 51 2025
= 1 6
subst 20346 208 246 8805 19581
subst 8781 246 208 20347 8778
mp 20344 20345 20348
intro 20349
gen 20350
mp 118 20343 20351
intro 20352
spec 110 1 2025
mp 3 20354 5167
intro 20355
gen 20356
mp 113 20353 20357
intro 20358
= 8782 1
spec 105 0 2025
mp 20360 20361 8787
intro 20362
gen 20363
mp 108 20359 20364
intro 20365
* 1 0
= 20367 0
spec 100 0 2025
mul0 1
law 20370
mp 20368 20369 20371
intro 20372
gen 20373
mp 103 20366 20374
intro 20375
spec 95 1 2025
mp 56 20377 8798
intro 20378
gen 20379
mp 98 20376 20380
intro 20381
spec 90 51 2025
mp 53 20383 9399
intro 20384
gen 20385
mp 93 20382 20386
intro 20387
* 69 208
* 17 236
= 20389 20390
imp 84 20391
all 20392
* 59 0
* 5 20367
= 20394 20395
ind 84
* 69 0
= 20398 1
= 5037 70
= 1 5477
refl 20367
law 20402
subst 20401 20367 0 20371 20403
refl 5477
law 20405
subst 20400 0 20367 20404 20406
= 1 5037
mul0 5
law 20409
subst 20408 5477 0 20410 20406
subst 2506 5477 20395 20407 20411
mul0 59
law 20413
subst 20399 0 20395 20412 20414
mp 20396 20397 20415
* 378 6
= 20417 1
+ 82 69
* 378 5
+ 20420 378
= 20421 1
+ 83 69
+ 17621 378
= 20424 1
+ 59 5
* 17 20426
+ 69 17
* 127 20428
= 20429 268
= 1 19165
mulS 5 1
law 20432
refl 236
law 20434
subst 20431 236 20426 20433 20435
refl 20427
law 20437
subst 20430 20426 236 20436 20438
= 1 20429
* 127 818
+ 17621 268
= 20441 20442
spec 15416 59 15417
spec 20443 5 20444
subst 20440 20427 20423 20445 20438
subst 20425 20427 20390 20439 20446
= 20421 16811
refl 20419
law 20449
subst 20448 82 83 2025 20450
subst 20422 20423 20390 20447 20451
mulS 69 1
law 20453
subst 20418 20419 20390 20452 20454
intro 20455
gen 20456
mp 20393 20416 20457
gen 20458
gen 20459
mp 87 20388 20460
intro 20461
* 6832 5
= 20463 1
* 1 18
* 5 6832
= 20466 1
+ 3786 64
+ 2531 1069
= 20469 1
+ 70 64
+ 163 1069
= 20472 800
spec 66 1 2025
spec 65 5 20474
refl 20471
law 20476
subst 20473 64 59 20475 20477
= 20469 19243
spec 65 17 20474
refl 20468
law 20481
subst 20479 3786 70 20480 20482
subst 20470 20471 77 20478 20483
* 5 128
+ 2531 59
= 20485 20486
spec 73 17 9406
spec 20487 5 20488
subst 20467 20468 77 20484 20489
* 6832 1
* 1 6832
= 20491 20492
spec 66 18 2025
spec 20493 1 20494
subst 20464 20465 77 20490 20495
gen 20496
gen 20497
gen 20498
mp 81 20462 20499
intro 20500
* 17 19368
+ 69 235
= 20502 20503
imp 72 20504
all 20505
* 5 8782
+ 59 5477
= 20507 20508
ind 72
* 17 5885
= 20511 1
+ 59 0
+ 69 0
= 20514 818
refl 20513
law 20516
subst 20515 0 5477 20411 20517
= 1 20514
add0 59
law 20520
subst 20519 20513 59 20521 20517
subst 2293 20513 20508 20518 20522
= 20511 70
refl 20507
law 20525
subst 20524 8782 1 8787 20526
subst 20512 59 20508 20523 20527
mp 20509 20510 20528
* 127 19383
= 20530 1
* 17 9
* 127 19381
= 20533 1
+ 68 17
* 127 18
+ 20536 127
= 20537 1
+ 71 17
+ 378 163
+ 20540 127
= 20541 1
+ 70 17
+ 69 20543
+ 163 127
+ 378 20545
= 20546 787
mulS 17 1
law 20548
subst 19091 235 20543 20549 19093
refl 20544
law 20551
subst 20547 20543 235 20550 20552
+ 20540 1
+ 378 800
= 20554 20555
+ 5221 1
+ 751 8
= 20557 20558
all 20559
spec 23 69 2025
spec 20560 70 20561
spec 20556 17 20562
subst 20542 20544 20503 20553 20563
= 20537 2169
refl 20535
law 20566
subst 20565 68 71 2025 20567
subst 20538 20539 20503 20564 20568
mulS 17 8
law 20570
subst 20534 20535 20503 20569 20571
= 20530 268
refl 20502
law 20574
subst 20573 19368 9 19386 20575
subst 20531 20532 20503 20572 20576
intro 20577
gen 20578
mp 20506 20529 20579
gen 20580
gen 20581
mp 75 20501 20582
intro 20583
= 236 18382
imp 65 20585
all 20586
= 20367 48
ind 65
= 5477 1
subst 20590 0 48 11917 20371
mp 20588 20589 20591
= 19165 1
= 20428 1
+ 64 5
* 6 17
= 1 20596
spec 62 1 2025
spec 61 5 20598
refl 18382
law 20600
subst 20597 18382 20595 20599 20601
= 20428 42
refl 20426
law 20604
subst 20603 59 64 2025 20605
subst 20594 20595 18382 20602 20606
subst 20593 20426 18382 20607 20433
intro 20608
gen 20609
mp 20587 20592 20610
gen 20611
mp 67 20584 20612
intro 20613
* 6 208
+ 236 208
= 20615 20616
imp 61 20617
all 20618
+ 20367 0
= 18500 20620
ind 61
= 18504 1
+ 5477 0
= 1 20624
add0 20367
law 20626
refl 20620
law 20628
subst 20625 20620 20367 20627 20629
subst 2506 20367 20620 20630 20404
subst 20623 0 20620 20631 18508
mp 20621 20622 20632
* 183 6
= 20634 1
+ 12116 183
= 20636 1
+ 60 6
+ 69 5
+ 20639 183
= 20640 1
+ 60 5
s 20642
+ 20639 17
s 20644
= 20645 1
+ 20426 1
s 20647
+ 20428 5
s 20649
= 20650 1
+ 20426 208
+ 20428 6
= 20653 19606
refl 20652
law 20655
subst 20654 20426 236 20436 20656
= 1 20653
addS 20426 1
law 20659
subst 20658 20652 20648 20660 20656
subst 20651 20652 20616 20657 20661
= 20645 208
+ 20639 1
+ 818 5
= 20664 20665
+ 475 1
+ 787 5
= 20667 20668
all 20669
spec 29 59 2025
spec 20670 1 20671
spec 20666 5 20672
refl 20643
law 20674
subst 20663 20642 20647 20673 20675
subst 20646 20648 20616 20662 20676
addS 60 5
law 20678
subst 20641 20643 20616 20677 20679
= 20636 19610
subst 20681 58 60 2025 18624
subst 20637 20638 20616 20680 20682
mulS 6 1
law 20684
subst 20635 18622 20616 20683 20685
intro 20686
gen 20687
mp 20619 20633 20688
gen 20689
mp 63 20614 20690
intro 20691
* 51 208
= 20693 208
imp 56 20694
all 20695
* 51 0
= 20697 0
ind 56
mul0 51
law 20700
mp 20698 20699 20701
* 51 6
= 20703 1
+ 55 51
+ 8745 51
= 20706 1
+ 55 0
s 20708
+ 8745 0
s 20710
= 20711 1
subst 8797 55 1 2025 8800
= 20711 208
add0 55
law 20715
refl 20709
law 20717
subst 20714 20708 55 20716 20718
subst 20712 8766 208 20713 20719
addS 55 0
law 20721
subst 20707 20709 208 20720 20722
mulS 51 1
law 20724
subst 20704 20705 208 20723 20725
intro 20726
gen 20727
mp 20696 20702 20728
mp 57 20692 20729
intro 20730
= 9395 1
+ 20367 1
+ 5477 5
= 20734 1
= 20734 13
refl 20733
law 20737
subst 20736 20367 0 20371 20738
subst 20735 2 1 5167 20739
mulS 1 0
law 20741
subst 20732 20733 1 20740 20742
gen 20743
mp 54 20731 20744
intro 20745
* 0 208
= 20747 0
imp 49 20748
all 20749
= 1227 0
ind 49
mp 20751 20752 9549
* 0 6
= 20754 1
+ 48 0
+ 5170 0
= 20757 1
add0 48
law 20759
subst 20758 48 0 2025 20760
mulS 0 1
law 20762
subst 20755 20756 0 20761 20763
intro 20764
gen 20765
mp 20750 20753 20766
mp 50 20746 20767
intro 20768
= 128 25
imp 20770 2518
= 143 8
imp 20772 2522
all 20773
spec 40 17 2025
spec 20774 5 20775
spec 20771 1 20776
= 150 1
= 6352 1
spec 14 5 8777
subst 20779 13 8 20780 2025
subst 20778 42 8 20781 6387
mp 36 20777 20782
intro 20783
gen 20784
gen 20785
gen 20786
mp 47 20769 20787
intro 20788
+ 17 208
= 20790 19368
imp 20791 37
imp 38 20792
all 20793
= 5885 8782
imp 20795 119
ind 38
subst 20335 8782 1 8787 2025
subst 768 5885 1 20798 19622
intro 20799
mp 20796 20797 20800
= 19655 9
inj 25 8
law 20803
+ 127 6
= 20805 1
subst 20806 19368 9 19386 2025
= 1 20805
addS 17 1
law 20809
refl 20790
law 20811
subst 20808 20790 19655 20810 20812
subst 19658 20790 9 20807 20813
mp 20802 20804 20814
mp 36 2025 20815
intro 20816
intro 20817
gen 20818
mp 20794 20801 20819
gen 20820
gen 20821
mp 41 20789 20822
intro 20823
+ 127 18
= 20825 1
+ 6832 5
= 20827 1
+ 6800 1
+ 6926 1
= 20830 15264
spec 9713 17 9714
spec 20831 1 20832
= 20827 13
spec 2170 5 2171
refl 19
law 20836
subst 20834 18 6800 20835 20837
subst 20828 20829 31 20833 20838
= 1 20827
+ 6832 1
= 20841 15263
spec 15287 5 15288
spec 20842 1 20843
subst 20840 19 20 20844 20837
subst 20826 19 31 20839 20845
gen 20846
gen 20847
gen 20848
mp 35 20824 20849
intro 20850
+ 17 13
+ 150 17
= 1 20853
spec 15287 1 15288
spec 9712 5 20855
refl 26
law 20857
subst 20854 26 20852 20856 20858
= 20825 128
refl 20
law 20861
subst 20860 8 13 6822 20862
subst 20826 20852 26 20859 20863
subst 20828 20 26 20864 20844
gen 20865
gen 20866
gen 20867
mp 30 20851 20868
intro 20869
+ 18 208
+ 17 19368
= 20871 20872
imp 21 20873
all 20874
+ 8 0
+ 5 8782
= 20876 20877
ind 21
+ 18 0
= 20880 1
= 18 25
= 1 5885
refl 8782
law 20884
subst 20883 8782 1 8787 20885
refl 8
law 20887
subst 20882 1 8782 20886 20888
add0 8
law 20890
subst 20881 8 20877 20889 20891
mp 20878 20879 20892
+ 6832 6
= 20894 1
s 19
s 20827
= 20897 1
s 20
s 20825
= 20900 1
+ 17 9
+ 127 19381
= 20903 128
refl 20902
law 20905
subst 20904 9 19368 19389 20906
= 1 20903
addS 17 8
law 20909
subst 20908 20902 20899 20910 20906
subst 20901 20902 20872 20907 20911
= 20897 208
refl 20896
law 20914
subst 20913 19 20 2025 20915
subst 20898 20899 20872 20912 20916
addS 18 1
law 20918
subst 20895 20896 20872 20917 20919
intro 20920
gen 20921
mp 20875 20893 20922
gen 20923
gen 20924
mp 24 20870 20925
intro 20926
= 19368 16990
imp 14 20928
all 20929
= 8782 2
ind 14
= 1 6862
refl 2
law 20934
subst 20933 2 1 5167 20935
subst 20333 1 2 20936 8787
mp 20931 20932 20937
s 13
= 1 16993
spec 11 1 2025
spec 10 5 20941
subst 20940 16990 20939 20942 17018
= 19381 208
refl 9
law 20945
subst 20944 8 13 2025 20946
subst 19382 20939 16990 20943 20947
subst 19618 9 16990 20948 19386
intro 20949
gen 20950
mp 20930 20938 20951
gen 20952
mp 16 20927 20953
intro 20954
+ 6 208
s 19368
= 20956 20957
imp 10 20958
all 20959
+ 208 0
= 20961 8783
ind 10
+ 6 0
= 20964 1
subst 19559 1 8782 20886 19581
add0 208
law 20967
subst 20965 208 8783 20966 20968
mp 20962 20963 20969
+ 183 6
= 20971 1
s 7
s 16996
= 20974 1
s 9
s 19381
= 20977 208
refl 20976
law 20979
subst 20978 9 19368 19389 20980
= 20974 208
refl 20973
law 20983
subst 20982 7 9 2025 20984
subst 20975 20976 20957 20981 20985
addS 6 1
law 20987
subst 20972 20973 20957 20986 20988
intro 20989
gen 20990
mp 20960 20970 20991
gen 20992
mp 12 20955 20993
intro 20994
+ 0 208
= 20996 208
imp 3 20997
all 20998
= 9544 0
ind 3
mp 21000 21001 9546
+ 0 6
= 21003 1
s 2
s 6862
= 21006 208
refl 21005
law 21008
subst 21007 2 1 2025 21009
addS 0 1
law 21011
subst 21004 21005 208 21010 21012
intro 21013
gen 21014
mp 20999 21002 21015
mp 4 20995 21016"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n10 = 0) → (n9 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n10) → False)) → False) → ((((n10 * n9) + n12) = n11) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, (((n10 * n12) = n11) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n5 = n6))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n5 * n7) = n6) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))) → False)) → False) → False)) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8)))) → False)) → False))))) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) → ((((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = 0) → False)) → False) → False) → ((((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ 0)) → False)) → False) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False))))))) → ((∀ n0 : Nat, (n0 = n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 = 0) → False) → ((n1 = n2) → (((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False) → ((((n0 = 0) → False) → (((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False) → False)) → False)))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((n10 = 0) → (n9 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n10)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n10)) ∧ (((n10 * n9) + n12) = n11))))) ∧ ((∃ n12 : Nat, ((n10 * n12) = n11)) ∧ (((∃ n12 : Nat, (((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11))))))))))))))) → (n5 = n6))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, ((n7 * n8) = n5))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∃ n7 : Nat, ((n5 * n7) = n6)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n8)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n8)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8))))))))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) ∧ (((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = 0)) → False) ∧ (((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ 0))) → False) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) → ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))))) ∧ (∀ n0 : Nat, (n0 = n0))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 = 0) → False) → ((n1 = n2) → ((∃ n4 : Nat, ((n2 + n4) = n3)) → (((n0 = 0) → False) ∧ (∃ n4 : Nat, ((n1 + n4) = n3))))))))))) :=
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
