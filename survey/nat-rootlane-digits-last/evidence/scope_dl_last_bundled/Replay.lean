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
= 4 49
imp 108 9
all 109
imp 110 9
v n5
= 112 0
imp 113 9
= 25 0
= 39 0
imp 113 116
= 39 1
imp 114 118
imp 119 9
imp 117 120
imp 121 9
imp 115 122
= 25 1
= 39 112
imp 124 125
v n10
= 24 127
imp 128 9
all 129
imp 130 9
v n12
* 5 132
s 133
+ 134 3
= 135 55
imp 136 9
all 137
imp 138 9
+ 60 133
= 39 140
imp 141 9
all 142
imp 143 9
imp 144 9
imp 139 145
imp 146 9
imp 48 147
imp 131 148
all 149
all 150
v n8
s 152
* 153 5
s 154
= 74 155
imp 156 9
all 157
imp 158 9
* 3 155
+ 160 32
= 13 161
imp 162 9
all 163
imp 164 9
imp 165 9
imp 159 166
imp 167 9
imp 168 9
imp 151 169
imp 170 9
imp 171 9
imp 22 172
imp 173 9
imp 174 9
all 175
imp 176 9
imp 177 9
all 178
imp 179 9
s 49
+ 181 3
= 182 5
imp 183 9
all 184
imp 185 9
imp 180 186
all 187
+ 1 3
= 189 112
imp 190 9
all 191
imp 192 9
= 30 25
v n13
* 5 195
s 196
+ 197 3
= 198 55
imp 199 9
all 200
imp 201 9
+ 60 196
= 39 203
imp 204 9
all 205
imp 206 9
imp 207 9
imp 202 208
imp 209 9
imp 48 210
imp 29 211
all 212
all 213
imp 214 91
imp 215 9
imp 216 9
imp 22 217
imp 218 9
imp 219 9
all 220
imp 221 9
imp 222 9
all 223
imp 224 9
+ 5 3
= 226 152
imp 227 9
all 228
imp 229 9
imp 225 230
imp 194 231
all 232
all 233
imp 234 9
imp 193 235
imp 236 9
imp 114 237
imp 238 9
imp 188 239
imp 240 9
imp 241 9
imp 117 242
imp 243 9
imp 111 244
imp 245 9
imp 126 246
imp 247 9
imp 248 9
imp 123 249
imp 250 9
= 73 39
= 24 152
imp 253 9
all 254
imp 255 9
v n11
* 5 257
s 258
+ 259 3
= 260 55
imp 261 9
all 262
imp 263 9
+ 60 258
= 39 265
imp 266 9
all 267
imp 268 9
imp 269 9
imp 264 270
imp 271 9
imp 48 272
imp 256 273
all 274
all 275
s 112
+ 277 3
s 25
* 279 5
s 280
= 278 281
imp 282 9
all 283
imp 284 9
* 3 281
+ 286 112
= 13 287
imp 288 9
all 289
imp 290 9
imp 291 9
imp 285 292
imp 293 9
imp 294 9
imp 276 295
imp 296 9
imp 297 9
imp 22 298
imp 299 9
imp 300 9
all 301
imp 302 9
imp 303 9
all 304
imp 305 9
= 13 0
= 5 0
imp 307 308
= 189 32
imp 310 9
all 311
imp 312 9
= 31 39
imp 314 9
all 315
imp 316 9
* 32 13
+ 318 3
= 319 25
imp 320 9
imp 317 321
imp 322 9
imp 323 9
all 324
imp 325 9
imp 313 326
imp 327 9
imp 309 328
imp 329 9
= 3 5
imp 115 331
= 189 49
imp 333 9
all 334
imp 335 9
= 31 49
imp 337 9
all 338
imp 339 9
* 49 3
+ 341 5
= 342 13
imp 343 9
all 344
imp 345 9
imp 346 9
imp 340 347
imp 348 9
imp 336 349
imp 350 9
imp 332 351
imp 352 9
= 3 0
imp 354 9
imp 353 355
imp 330 356
imp 306 357
imp 252 358
imp 251 359
imp 114 360
imp 111 361
all 362
all 363
all 364
all 365
all 366
all 367
all 368
= 4 127
imp 370 9
all 371
imp 372 9
= 24 257
imp 374 9
all 375
imp 376 9
v n14
* 5 378
s 379
+ 380 3
= 381 55
imp 382 9
all 383
imp 384 9
+ 60 379
= 39 386
imp 387 9
all 388
imp 389 9
imp 390 9
imp 385 391
imp 392 9
imp 48 393
imp 377 394
all 395
all 396
+ 153 3
v n9
s 399
* 400 5
s 401
= 398 402
imp 403 9
all 404
imp 405 9
* 3 402
+ 407 152
= 13 408
imp 409 9
all 410
imp 411 9
imp 412 9
imp 406 413
imp 414 9
imp 415 9
imp 397 416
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
s 257
= 24 428
imp 429 9
all 430
imp 431 9
imp 432 394
all 433
all 434
s 400
* 436 5
s 437
= 182 438
imp 439 9
all 440
imp 441 9
* 3 438
+ 443 49
= 13 444
imp 445 9
all 446
imp 447 9
imp 448 9
imp 442 449
imp 450 9
imp 451 9
imp 435 452
imp 453 9
imp 454 9
imp 22 455
imp 456 9
imp 457 9
all 458
imp 459 9
imp 460 9
all 461
imp 462 9
= 399 0
= 49 0
imp 464 465
= 189 127
imp 467 9
all 468
imp 469 9
= 31 257
imp 471 9
all 472
imp 473 9
* 127 152
+ 475 3
= 476 399
imp 477 9
imp 474 478
imp 479 9
imp 480 9
all 481
imp 482 9
imp 470 483
imp 484 9
imp 466 485
imp 486 9
= 32 0
imp 113 488
= 189 25
imp 490 9
all 491
imp 492 9
* 25 39
+ 494 3
= 495 152
imp 496 9
imp 340 497
imp 498 9
imp 499 9
all 500
imp 501 9
imp 493 502
imp 503 9
imp 489 504
imp 505 9
imp 116 307
= 31 25
imp 508 9
all 509
imp 510 9
* 112 32
+ 512 3
= 513 399
imp 514 9
imp 511 515
imp 516 9
imp 517 9
all 518
imp 519 9
imp 193 520
imp 521 9
imp 507 522
imp 523 9
= 5 13
imp 464 525
* 127 3
+ 527 13
= 528 32
imp 529 9
all 530
imp 531 9
imp 532 9
imp 131 533
imp 534 9
imp 470 535
imp 536 9
imp 526 537
imp 538 9
= 3 32
imp 464 540
= 31 127
imp 542 9
all 543
imp 544 9
+ 527 5
= 546 39
imp 547 9
all 548
imp 549 9
imp 550 9
imp 545 551
imp 552 9
imp 470 553
imp 554 9
imp 541 555
imp 556 9
= 5 3
imp 557 558
imp 539 559
imp 524 560
imp 506 561
imp 487 562
imp 463 563
imp 427 564
imp 373 565
all 566
all 567
all 568
all 569
all 570
all 571
all 572
all 573
all 574
all 575
imp 576 9
imp 369 577
imp 578 9
imp 579 9
imp 107 580
imp 581 9"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
+ 69 1
= 894 112
imp 895 89
imp 480 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 302 904
all 905
all 906
= 17 0
= 1 112
imp 908 909
+ 311 5
= 911 127
imp 912 89
all 913
imp 914 89
imp 915 89
imp 480 916
imp 917 89
imp 550 918
imp 919 89
imp 910 920
imp 921 89
imp 898 922
all 923
all 924
all 925
all 926
= 5 0
= 1 17
imp 928 929
+ 70 5
= 931 112
imp 932 89
all 933
imp 934 89
imp 935 89
imp 436 936
imp 937 89
imp 298 938
imp 939 89
imp 930 940
imp 941 89
imp 942 89
all 943
imp 944 89
all 945
all 946
= 722 252
imp 948 89
all 949
imp 950 89
* 127 112
+ 952 17
= 953 252
imp 954 89
imp 951 955
imp 956 89
= 7 252
imp 958 89
all 959
imp 960 89
* 127 5
+ 962 1
= 963 252
imp 964 89
imp 961 965
imp 966 89
= 112 5
= 17 1
imp 969 89
imp 968 970
imp 971 89
imp 967 972
imp 957 973
all 974
all 975
all 976
all 977
all 978
all 979
imp 908 928
= 7 127
imp 982 89
all 983
imp 984 89
+ 406 1
= 986 127
imp 987 89
imp 985 988
imp 989 89
imp 990 89
all 991
imp 992 89
imp 550 993
imp 994 89
imp 981 995
imp 996 89
imp 922 898
imp 997 998
imp 550 999
all 1000
all 1001
all 1002
all 1003
imp 922 895
imp 997 1005
all 1006
all 1007
all 1008
all 1009
imp 928 191
imp 298 901
imp 1012 89
imp 1011 1013
imp 1014 89
all 896
imp 1016 89
imp 1015 1017
all 1018
all 1019
all 1020
= 619 112
imp 1022 89
all 1023
imp 1024 89
s 133
+ 1026 1
= 1027 135
imp 1028 89
all 1029
imp 1030 89
imp 108 1031
imp 1025 1032
all 1033
all 1034
all 1035
all 1036
* 17 6
= 722 1038
imp 1039 89
all 1040
imp 1041 89
imp 1015 1042
imp 298 1043
all 1044
all 1045
all 1046
+ 148 1
= 1048 127
imp 1049 89
all 1050
imp 1051 89
imp 204 1052
imp 1052 204
imp 1054 89
imp 1053 1055
imp 1056 89
imp 997 1057
imp 550 1058
all 1059
all 1060
all 1061
all 1062
* 5 569
s 1064
+ 1065 1
= 1066 258
imp 1067 89
all 1068
imp 1069 89
+ 263 1064
= 127 1071
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
imp 1070 1076
imp 1077 89
imp 251 1078
imp 236 1079
all 1080
all 1081
= 722 219
imp 1083 89
all 1084
imp 1085 89
+ 224 112
= 17 1087
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
imp 1086 1092
imp 1093 89
imp 1094 89
imp 1082 1095
imp 1096 89
imp 1097 89
imp 232 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
= 1 51
imp 1106 1107
all 1108
all 1109
= 722 859
imp 1111 89
all 1112
imp 1113 89
+ 864 112
= 17 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
imp 1114 1120
imp 1121 89
imp 1122 89
imp 853 1123
imp 1124 89
imp 1125 89
imp 232 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
= 169 576
imp 1135 89
all 1136
imp 1137 89
* 5 747
s 1139
+ 1140 1
= 1141 258
imp 1142 89
all 1143
imp 1144 89
+ 263 1139
= 127 1146
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
imp 1145 1151
imp 1152 89
imp 251 1153
imp 1138 1154
all 1155
all 1156
* 620 5
s 1158
= 722 1159
imp 1160 89
all 1161
imp 1162 89
* 1 1159
+ 1164 112
= 17 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1163 1170
imp 1171 89
imp 1172 89
imp 1157 1173
imp 1174 89
imp 1175 89
imp 232 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 1 112
= 5 1185
imp 1186 89
imp 1184 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1134 1192
all 1193
all 1194
all 1195
imp 845 302
all 1197
all 1198
imp 302 1199
all 1200
imp 186 89
imp 1202 204
all 1203
all 1204
= 70 5
imp 1206 89
all 1207
imp 1208 89
imp 192 108
imp 1209 1210
all 1211
all 1212
= 619 1159
imp 1214 89
all 1215
imp 1216 89
+ 1164 127
= 17 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
imp 1217 1223
imp 1224 89
imp 1225 89
imp 1157 1226
imp 1227 89
imp 1228 89
imp 232 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
imp 1184 104
imp 1237 1238
all 1239
all 1240
all 1241
all 1242
* 5 780
s 1244
+ 1245 1
= 1246 258
imp 1247 89
all 1248
imp 1249 89
+ 263 1244
= 127 1251
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
imp 1250 1256
imp 1257 89
imp 251 1258
imp 740 1259
all 1260
all 1261
imp 1262 834
imp 1263 89
imp 1264 89
imp 232 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
+ 747 569
= 169 1274
imp 1275 89
all 1276
imp 1277 89
imp 1278 1259
all 1279
all 1280
* 252 112
s 1282
+ 1283 1
+ 569 127
s 1285
* 1286 5
s 1287
= 1284 1288
imp 1289 89
all 1290
imp 1291 89
* 1 1288
+ 1293 1282
= 17 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1292 1299
imp 1300 89
imp 1301 89
imp 1281 1302
imp 1303 89
imp 1304 89
imp 232 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
imp 1273 1313
all 1314
all 1315
imp 845 1316
all 1317
all 1318
all 1319
= 169 747
imp 1321 89
all 1322
imp 1323 89
imp 1324 1259
all 1325
all 1326
* 846 5
s 1328
= 619 1329
imp 1330 89
all 1331
imp 1332 89
* 1 1329
+ 1334 127
= 17 1335
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
imp 1333 1340
imp 1341 89
imp 1342 89
imp 1327 1343
imp 1344 89
imp 1345 89
imp 232 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1138 1259
all 1355
all 1356
imp 1357 1173
imp 1358 89
imp 1359 89
imp 232 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 1368 1209
imp 1354 1369
imp 132 1370
all 1371
all 1372
all 1373
all 1374
all 1375
= 289 252
imp 1377 89
all 1378
imp 1379 89
imp 1368 108
imp 1354 1381
imp 132 1382
imp 1380 1383
all 1384
all 1385
all 1386
all 1387
all 1388
= 217 252
imp 1390 89
all 1391
imp 1392 89
= 127 0
= 112 0
imp 1395 908
imp 1395 89
= 17 51
imp 1397 1398
imp 1399 89
imp 1396 1400
imp 1401 89
imp 1394 1402
= 127 51
= 17 112
imp 1404 1405
v n10
* 5 1407
s 1408
+ 1409 1
= 1410 258
imp 1411 89
all 1412
imp 1413 89
+ 263 1408
= 127 1415
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 1414 1420
imp 1421 89
imp 251 1422
imp 1324 1423
all 1424
all 1425
= 722 1329
imp 1427 89
all 1428
imp 1429 89
+ 1334 112
= 17 1431
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
imp 1430 1436
imp 1437 89
imp 1438 89
imp 1426 1439
imp 1440 89
imp 1441 89
imp 232 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
+ 620 1
= 1451 5
imp 1452 89
all 1453
imp 1454 89
imp 1450 1455
all 1456
= 6 127
v n11
* 5 1459
s 1460
+ 1461 1
= 1462 258
imp 1463 89
all 1464
imp 1465 89
+ 263 1460
= 127 1467
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
imp 1466 1472
imp 1473 89
imp 251 1474
imp 740 1475
all 1476
all 1477
imp 1478 834
imp 1479 89
imp 1480 89
imp 232 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
= 8 569
imp 1490 89
all 1491
imp 1492 89
imp 1489 1493
imp 1458 1494
all 1495
all 1496
imp 1497 89
imp 550 1498
imp 1499 89
imp 1397 1500
imp 1501 89
imp 1457 1502
imp 1503 89
imp 1504 89
imp 1396 1505
imp 1506 89
imp 1393 1507
imp 1508 89
imp 1406 1509
imp 1510 89
imp 1511 89
imp 1403 1512
imp 1513 89
= 619 5
imp 1515 89
all 1516
imp 1517 89
imp 117 1518
imp 1518 117
imp 1520 89
imp 1519 1521
imp 1522 89
imp 1273 1523
imp 1514 1524
imp 1393 1525
all 1526
all 1527
all 1528
all 1529
all 1530
imp 797 421
imp 421 797
imp 1533 89
imp 1532 1534
imp 1535 89
imp 1273 1536
imp 1514 1537
imp 1393 1538
all 1539
all 1540
all 1541
all 1542
all 1543
= 5 112
imp 908 1545
+ 311 17
= 1547 127
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
imp 797 1552
imp 1553 89
imp 550 1554
imp 1555 89
imp 1546 1556
imp 1557 89
imp 922 104
imp 1558 1559
all 1560
all 1561
all 1562
all 1563
= 217 576
imp 1565 89
all 1566
imp 1567 89
= 252 0
imp 1569 89
= 569 0
imp 1569 1394
imp 1570 1404
imp 1573 89
imp 1572 1574
imp 1575 89
imp 1571 1576
= 569 51
= 127 252
imp 1578 1579
= 169 1407
imp 1581 89
all 1582
imp 1583 89
v n12
* 5 1585
s 1586
+ 1587 1
= 1588 258
imp 1589 89
all 1590
imp 1591 89
+ 263 1586
= 127 1593
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1592 1598
imp 1599 89
imp 251 1600
imp 1584 1601
all 1602
all 1603
s 747
* 1605 5
s 1606
= 722 1607
imp 1608 89
all 1609
imp 1610 89
* 1 1607
+ 1612 112
= 17 1613
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
imp 1611 1618
imp 1619 89
imp 1620 89
imp 1604 1621
imp 1622 89
imp 1623 89
imp 232 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
s 576
+ 1633 1
= 1634 5
imp 1635 89
all 1636
imp 1637 89
imp 1632 1638
all 1639
= 6 569
v n13
* 5 1642
s 1643
+ 1644 1
= 1645 258
imp 1646 89
all 1647
imp 1648 89
+ 263 1643
= 127 1650
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
imp 1649 1655
imp 1656 89
imp 251 1657
imp 740 1658
all 1659
all 1660
imp 1661 834
imp 1662 89
imp 1663 89
imp 232 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
= 8 747
imp 1673 89
all 1674
imp 1675 89
imp 1672 1676
imp 1641 1677
all 1678
all 1679
imp 1680 89
imp 1380 1681
imp 1682 89
imp 1570 1683
imp 1684 89
imp 1640 1685
imp 1686 89
imp 1687 89
imp 1572 1688
imp 1689 89
imp 1568 1690
imp 1691 89
imp 1580 1692
imp 1693 89
imp 1694 89
imp 1577 1695
imp 1696 89
= 356 127
imp 1324 1475
all 1699
all 1700
= 1451 1329
imp 1702 89
all 1703
imp 1704 89
+ 1334 252
= 17 1706
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
imp 1705 1711
imp 1712 89
imp 1713 89
imp 1701 1714
imp 1715 89
imp 1716 89
imp 232 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
= 986 569
imp 1726 89
imp 985 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 550 1732
imp 1733 89
imp 981 1734
imp 1735 89
= 1 5
imp 1571 1737
= 289 576
imp 1739 89
all 1740
imp 1741 89
= 7 576
imp 1743 89
all 1744
imp 1745 89
* 576 1
+ 1747 5
= 1748 17
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 1746 1753
imp 1754 89
imp 1742 1755
imp 1756 89
imp 1738 1757
imp 1758 89
imp 1759 192
imp 1736 1760
imp 1725 1761
imp 1698 1762
imp 1697 1763
imp 1570 1764
imp 1568 1765
all 1766
all 1767
all 1768
all 1769
all 1770
all 1771
all 1772
imp 908 191
imp 985 1050
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 550 1779
imp 1780 89
imp 1774 1781
imp 1782 89
imp 1783 104
imp 997 1784
all 1785
all 1786
all 1787
all 1788
= 169 1633
imp 1790 89
all 1791
imp 1792 89
imp 1793 1154
all 1794
all 1795
s 620
* 1797 5
s 1798
= 722 1799
imp 1800 89
all 1801
imp 1802 89
* 1 1799
+ 1804 112
= 17 1805
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
imp 1803 1810
imp 1811 89
imp 1812 89
imp 1796 1813
imp 1814 89
imp 1815 89
imp 232 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
* 5 112
= 1 1825
imp 1824 1826
imp 1237 1827
all 1828
all 1829
all 1830
all 1831
imp 898 997
all 1833
all 1834
all 1835
all 1836
imp 1395 928
= 147 252
imp 1839 89
imp 961 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 417 1845
imp 1846 89
imp 1838 1847
imp 1848 89
= 1048 17
imp 1850 89
imp 985 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 550 1856
imp 1857 89
imp 1774 1858
imp 1859 89
= 406 0
imp 1861 191
= 289 952
imp 1863 89
all 1864
imp 1865 89
* 252 127
= 7 1867
imp 1868 89
all 1869
imp 1870 89
* 952 5
+ 1872 1
= 1873 252
imp 1874 89
imp 1871 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1866 1880
imp 1881 89
imp 1862 1882
imp 1883 89
imp 1860 1884
imp 1849 1885
imp 550 1886
imp 417 1887
all 1888
all 1889
all 1890
all 1891
all 1892
= 217 1407
imp 1894 89
all 1895
imp 1896 89
= 169 1459
imp 1898 89
all 1899
imp 1900 89
v n14
* 5 1902
s 1903
+ 1904 1
= 1905 258
imp 1906 89
all 1907
imp 1908 89
+ 263 1903
= 127 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
imp 1909 1915
imp 1916 89
imp 251 1917
imp 1901 1918
all 1919
all 1920
+ 1605 1
s 780
* 1923 5
s 1924
= 1922 1925
imp 1926 89
all 1927
imp 1928 89
* 1 1925
+ 1930 747
= 17 1931
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
imp 1929 1936
imp 1937 89
imp 1938 89
imp 1921 1939
imp 1940 89
imp 1941 89
imp 232 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
s 1459
= 169 1951
imp 1952 89
all 1953
imp 1954 89
imp 1955 1918
all 1956
all 1957
s 1923
* 1959 5
s 1960
= 1634 1961
imp 1962 89
all 1963
imp 1964 89
* 1 1961
+ 1966 576
= 17 1967
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
imp 1965 1972
imp 1973 89
imp 1974 89
imp 1958 1975
imp 1976 89
imp 1977 89
imp 232 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
= 780 0
= 576 0
imp 1987 1988
= 289 1407
imp 1990 89
all 1991
imp 1992 89
= 7 1459
imp 1994 89
all 1995
imp 1996 89
* 1407 747
+ 1998 1
= 1999 780
imp 2000 89
imp 1997 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 1993 2006
imp 2007 89
imp 1989 2008
imp 2009 89
imp 1569 1395
= 289 569
imp 2012 89
all 2013
imp 2014 89
* 569 127
+ 2016 1
= 2017 747
imp 2018 89
imp 1746 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2015 2024
imp 2025 89
imp 2011 2026
imp 2027 89
imp 1394 908
= 7 569
imp 2030 89
all 2031
imp 2032 89
+ 1282 1
= 2034 780
imp 2035 89
imp 2033 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 1380 2041
imp 2042 89
imp 2029 2043
imp 2044 89
= 5 17
imp 1987 2046
* 1407 1
+ 2048 17
= 2049 112
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
imp 1584 2054
imp 2055 89
imp 1993 2056
imp 2057 89
imp 2047 2058
imp 2059 89
imp 1987 909
= 7 1407
imp 2062 89
all 2063
imp 2064 89
+ 2048 5
= 2066 127
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
imp 2065 2071
imp 2072 89
imp 1993 2073
imp 2074 89
imp 2061 2075
imp 2076 89
imp 2077 104
imp 2060 2078
imp 2045 2079
imp 2028 2080
imp 2010 2081
imp 1986 2082
imp 1950 2083
imp 1897 2084
all 2085
all 2086
all 2087
all 2088
all 2089
all 2090
all 2091
all 2092
all 2093
all 2094
imp 2095 89
imp 1773 2096
imp 2097 89
hyp
mp 893 2099 2099
mp 1773 2099 2099
mp 2095 2101 2099
intro 2102
mp 2098 2100 2103
intro 2104
intro 2105
imp 1987 1545
= 2049 127
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
imp 1584 2112
imp 2113 89
imp 1993 2114
imp 2115 89
imp 2107 2116
imp 2117 89
= 1407 0
= 17 127
imp 2119 2120
= 289 1459
imp 2122 89
all 2123
imp 2124 89
= 722 1459
imp 2126 89
all 2127
imp 2128 89
* 1459 1
+ 2130 112
= 2131 252
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
imp 2129 2136
imp 2137 89
imp 2125 2138
imp 2139 89
imp 2121 2140
imp 2141 89
= 1 127
imp 2119 2143
+ 2130 5
= 2145 252
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 1997 2150
imp 2151 89
imp 2125 2152
imp 2153 89
imp 2144 2154
imp 2155 89
imp 2156 969
imp 2142 2157
= 1459 0
= 5 252
imp 2159 2160
= 289 1585
imp 2162 89
all 2163
imp 2164 89
= 169 1585
imp 2166 89
all 2167
imp 2168 89
* 1585 1
+ 2170 17
= 2171 569
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
imp 2169 2176
imp 2177 89
imp 2165 2178
imp 2179 89
imp 2161 2180
imp 2181 89
= 1 252
imp 2159 2183
= 7 1585
imp 2185 89
all 2186
imp 2187 89
+ 2170 5
= 2189 569
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
imp 2188 2194
imp 2195 89
imp 2165 2196
imp 2197 89
imp 2184 2198
imp 2199 89
imp 2200 104
imp 2182 2201
all 2202
= 5 569
imp 908 2204
= 1547 576
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 797 2210
imp 2211 89
imp 550 2212
imp 2213 89
imp 2205 2214
imp 2215 89
= 1 569
imp 908 2217
= 911 576
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
imp 480 2223
imp 2224 89
imp 550 2225
imp 2226 89
imp 2218 2227
imp 2228 89
imp 2229 104
imp 2216 2230
all 2231
all 2232
spec 1563 112 2099
spec 2233 780 2234
spec 2203 5 2235
spec 2158 1 2236
imp 2119 969
= 2131 5
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
imp 2129 2243
imp 2244 89
imp 2125 2245
imp 2246 89
imp 2238 2247
imp 2248 89
imp 1394 1395
+ 1867 1
= 2251 780
imp 2252 89
imp 2033 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 1380 2258
imp 2259 89
imp 2250 2260
imp 2261 89
= 2017 1407
imp 2263 89
imp 1746 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 2015 2269
imp 2270 89
imp 2011 2271
imp 2272 89
imp 1569 191
* 569 5
+ 2275 1
= 2276 1407
imp 2277 89
imp 1746 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2015 2283
imp 2284 89
imp 2274 2285
imp 2286 89
= 112 1
imp 2287 2288
imp 2273 2289
imp 1571 928
= 7 747
imp 2292 89
all 2293
imp 2294 89
* 576 17
+ 2296 1
= 2297 1459
imp 2298 89
imp 2295 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 1742 2304
imp 2305 89
imp 2291 2306
imp 2307 89
imp 1571 191
* 576 5
+ 2310 1
= 2311 1459
imp 2312 89
imp 2295 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 1742 2318
imp 2319 89
imp 2309 2320
imp 2321 89
imp 2322 104
imp 2308 2323
all 2324
= 986 1585
imp 2326 89
imp 985 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 550 2332
imp 2333 89
imp 981 2334
imp 2335 89
= 1048 1585
imp 2337 89
imp 985 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 550 2343
imp 2344 89
imp 1774 2345
imp 2346 89
imp 2347 104
imp 2336 2348
all 2349
all 2350
spec 1788 747 2099
spec 2351 127 2352
spec 2325 17 2353
spec 2290 112 2354
mp 2045 2355 2099
imp 191 1394
+ 253 1
= 2358 1407
imp 2359 89
imp 436 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 302 2365
imp 2366 89
imp 2357 2367
imp 2368 89
* 780 252
= 252 1
* 252 780
* 1407 569
= 1 2373
* 1 1407
= 2048 2375
spec 66 780 2099
spec 2376 252 2377
refl 2370
law 2379
subst 2374 2370 2372 2378 2380
v n15
* 5 2382
s 2383
+ 2384 1
= 2385 258
imp 2386 89
all 2387
imp 2388 89
+ 263 2383
= 127 2390
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 2389 2395
imp 2396 89
imp 251 2397
imp 2169 2398
all 2399
all 2400
+ 1923 1
s 1407
* 2403 5
s 2404
= 2402 2405
imp 2406 89
all 2407
imp 2408 89
* 1 2405
+ 2410 780
= 17 2411
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
imp 2409 2416
imp 2417 89
imp 2418 89
imp 2401 2419
imp 2420 89
imp 2421 89
imp 232 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
s 1585
= 169 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 2398
all 2436
all 2437
s 2403
* 2439 5
s 2440
= 722 2441
imp 2442 89
all 2443
imp 2444 89
* 1 2441
+ 2446 112
= 17 2447
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
imp 2445 2452
imp 2453 89
imp 2454 89
imp 2438 2455
imp 2456 89
imp 2457 89
imp 232 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
* 569 1407
= 1 2467
imp 2466 2468
imp 2430 2469
= 169 1642
imp 2471 89
all 2472
imp 2473 89
v n16
* 5 2475
s 2476
+ 2477 1
= 2478 258
imp 2479 89
all 2480
imp 2481 89
+ 263 2476
= 127 2483
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
imp 2482 2488
imp 2489 89
imp 251 2490
imp 2474 2491
all 2492
all 2493
* 1951 5
s 2495
= 619 2496
imp 2497 89
all 2498
imp 2499 89
* 1 2496
+ 2501 127
= 17 2502
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
imp 2500 2507
imp 2508 89
imp 2509 89
imp 2494 2510
imp 2511 89
imp 2512 89
imp 232 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
s 1642
= 169 2522
imp 2523 89
all 2524
imp 2525 89
imp 2526 2491
all 2527
all 2528
s 1951
* 2530 5
s 2531
= 722 2532
imp 2533 89
all 2534
imp 2535 89
* 1 2532
+ 2537 112
= 17 2538
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
imp 2536 2543
imp 2544 89
imp 2545 89
imp 2529 2546
imp 2547 89
imp 2548 89
imp 232 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
= 1 1460
imp 2557 2558
imp 2521 2559
all 2560
v n17
* 5 2562
s 2563
+ 2564 1
= 2565 258
imp 2566 89
all 2567
imp 2568 89
+ 263 2563
= 127 2570
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
imp 2569 2575
imp 2576 89
imp 251 2577
imp 1138 2578
all 2579
all 2580
imp 2581 1226
imp 2582 89
imp 2583 89
imp 232 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 1793 2578
all 2593
all 2594
imp 2595 1813
imp 2596 89
imp 2597 89
imp 232 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
= 1 1586
imp 2606 2607
imp 2592 2608
all 2609
all 2610
spec 1831 780 2099
spec 2611 569 2612
spec 2561 252 2613
spec 2470 127 2614
mp 1950 2615 2099
mp 1986 2616 2099
subst 2371 2372 2370 2381 2617
refl 127
law 2619
subst 2183 127 2370 2618 2620
= 747 0
imp 2119 2622
* 1459 780
+ 2624 1
= 2625 1407
imp 2626 89
imp 2188 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2125 2632
imp 2633 89
imp 2623 2634
imp 2635 89
= 2311 780
imp 2637 89
imp 2295 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 1742 2643
imp 2644 89
imp 2309 2645
imp 2646 89
= 2373 0
imp 2648 191
* 1459 576
= 289 2650
imp 2651 89
all 2652
imp 2653 89
* 1585 747
= 7 2655
imp 2656 89
all 2657
imp 2658 89
* 2650 5
+ 2660 1
= 2661 1407
imp 2662 89
imp 2659 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2654 2668
imp 2669 89
imp 2649 2670
imp 2671 89
imp 2647 2672
imp 2636 2673
imp 1742 2674
imp 2125 2675
= 289 747
imp 2677 89
all 2678
imp 2679 89
imp 2159 928
= 7 1642
imp 2682 89
all 2683
imp 2684 89
* 1585 17
+ 2686 1
= 2687 1459
imp 2688 89
imp 2685 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2165 2694
imp 2695 89
imp 2681 2696
imp 2697 89
imp 1988 191
= 7 780
imp 2700 89
all 2701
imp 2702 89
* 747 5
+ 2704 1
= 2705 17
imp 2706 89
imp 2703 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2680 2712
imp 2713 89
imp 2699 2714
imp 2715 89
= 2650 0
imp 2717 191
= 289 2655
imp 2719 89
all 2720
imp 2721 89
* 1642 780
= 7 2723
imp 2724 89
all 2725
imp 2726 89
* 2655 5
+ 2728 1
= 2729 1459
imp 2730 89
imp 2727 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 2722 2736
imp 2737 89
imp 2718 2738
imp 2739 89
imp 2716 2740
imp 2698 2741
imp 2680 2742
imp 2165 2743
all 2744
= 289 1642
imp 2746 89
all 2747
imp 2748 89
= 1585 0
imp 2750 928
= 7 1902
imp 2752 89
all 2753
imp 2754 89
* 1642 17
+ 2756 1
= 2757 1585
imp 2758 89
imp 2755 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2749 2764
imp 2765 89
imp 2751 2766
imp 2767 89
= 2686 0
imp 2769 191
* 1642 112
= 289 2771
imp 2772 89
all 2773
imp 2774 89
* 1902 127
= 7 2776
imp 2777 89
all 2778
imp 2779 89
* 2771 5
+ 2781 1
= 2782 1585
imp 2783 89
imp 2780 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2775 2789
imp 2790 89
imp 2770 2791
imp 2792 89
imp 1860 2793
imp 2768 2794
imp 550 2795
imp 2749 2796
all 2797
all 2798
= 147 1642
imp 2800 89
imp 961 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 417 2806
imp 2807 89
imp 1838 2808
imp 2809 89
= 1873 1642
imp 2811 89
imp 1871 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 1866 2817
imp 2818 89
imp 1862 2819
imp 2820 89
imp 1860 2821
imp 2810 2822
imp 550 2823
imp 417 2824
all 2825
all 2826
all 2827
spec 1892 747 2099
spec 2828 780 2829
spec 2799 252 2830
spec 2745 576 2831
spec 2676 112 2832
= 289 51
imp 2834 89
all 2835
imp 2836 89
imp 302 302
imp 2837 2838
imp 108 302
imp 298 2840
all 2841
spec 125 51 2099
spec 2842 51 2843
spec 2839 780 2844
spec 293 0 2099
mp 2837 2845 2846
= 289 216
imp 2848 89
all 2849
imp 2850 89
= 217 5
imp 2852 89
all 2853
imp 2854 89
imp 2855 302
imp 2851 2856
spec 2842 216 2843
spec 2857 780 2858
spec 102 51 2099
mp 2851 2859 2860
mp 1897 2861 2099
mp 1993 2847 2862
mp 1993 2833 2863
= 722 2405
imp 2865 89
all 2866
imp 2867 89
+ 2410 112
= 17 2869
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
imp 2868 2874
imp 2875 89
imp 2876 89
imp 2401 2877
imp 2878 89
imp 2879 89
imp 232 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
imp 2888 302
imp 740 2491
all 2890
all 2891
imp 2892 834
imp 2893 89
imp 2894 89
imp 232 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 302
all 2904
spec 1200 780 2099
mp 1993 2906 2863
spec 2905 569 2907
spec 2889 252 2908
mp 1950 2909 2099
mp 2015 2864 2910
mp 2010 2911 2099
mp 2028 2912 2099
subst 2369 2370 127 2621 2913
mp 2262 2356 2914
subst 2249 17 112 2915 2099
mp 2118 2237 2916
mp 2077 2917 2099
intro 2918
intro 2919
intro 2920
intro 2921
intro 2922
intro 2923
intro 2924
intro 2925
gen 2926
gen 2927
gen 2928
gen 2929
gen 2930
gen 2931
gen 2932
gen 2933
gen 2934
gen 2935
mp 2095 2106 2936
intro 2937
mp 1846 2099 2099
intro 2939
intro 2940
mp 1848 2099 2941
intro 2942
dne 2943
mp 417 2944 2099
= 952 0
imp 2946 928
= 289 1867
imp 2948 89
all 2949
imp 2950 89
* 569 252
= 7 2952
imp 2953 89
all 2954
imp 2955 89
* 1867 17
+ 2957 1
= 2958 569
imp 2959 89
imp 2956 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2951 2965
imp 2966 89
imp 2947 2967
imp 2968 89
= 147 112
imp 2970 89
imp 961 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 417 2976
imp 2977 89
imp 1838 2978
mp 2977 2099 2099
intro 2980
intro 2981
mp 2979 2099 2982
intro 2983
dne 2984
mp 417 2985 2099
= 1867 0
imp 2987 908
= 289 2952
imp 2989 89
all 2990
imp 2991 89
* 576 569
= 7 2993
imp 2994 89
all 2995
imp 2996 89
* 2952 112
+ 2998 1
= 2999 576
imp 3000 89
imp 2997 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 2992 3006
imp 3007 89
imp 2988 3008
imp 3009 89
+ 2275 17
s 3011
+ 3012 1
= 3013 2952
imp 3014 89
all 3015
imp 3016 89
* 252 1
+ 3018 5
+ 2957 3019
= 3020 569
imp 3021 89
imp 3017 3022
imp 3023 89
= 2952 0
imp 3025 1395
= 289 2993
imp 3027 89
all 3028
imp 3029 89
* 747 576
= 7 3031
imp 3032 89
all 3033
imp 3034 89
* 2993 127
+ 3036 1
= 3037 747
imp 3038 89
imp 3035 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3030 3044
imp 3045 89
imp 3026 3046
imp 3047 89
imp 3003 3048
* 2993 5
+ 3050 1
= 3051 747
imp 3052 89
imp 3035 3053
imp 3054 89
= 2993 0
imp 3056 928
= 289 3031
imp 3058 89
all 3059
imp 3060 89
* 780 747
= 7 3062
imp 3063 89
all 3064
imp 3065 89
* 3031 17
+ 3067 1
= 3068 780
imp 3069 89
imp 3066 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3061 3075
imp 3076 89
imp 3057 3077
imp 3078 89
imp 3055 3079
all 3080
= 894 780
imp 3082 89
imp 480 3083
imp 3084 89
= 986 1407
imp 3086 89
imp 985 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 550 3092
imp 3093 89
imp 981 3094
imp 3095 89
imp 3085 3096
all 3097
all 3098
spec 1836 569 2099
spec 3099 1867 3100
spec 3081 17 3101
spec 3049 3019 3102
* 569 6
+ 3104 1
= 3105 2952
imp 3106 89
all 3107
imp 3108 89
= 3013 3104
imp 3110 89
all 3111
imp 3112 89
+ 2296 112
s 3114
+ 3115 1
* 576 168
= 3116 3117
imp 3118 89
all 3119
imp 3120 89
+ 3117 1
= 3122 5
imp 3123 89
all 3124
imp 3125 89
= 3116 5
imp 3127 89
all 3128
imp 3129 89
imp 3126 3130
imp 3121 3131
* 747 112
+ 3133 127
s 3134
+ 3135 1
= 3136 17
imp 3137 89
all 3138
imp 3139 89
= 3136 5
imp 3141 89
all 3142
imp 3143 89
imp 108 3144
imp 3140 3145
all 3146
* 252 193
s 3019
spec 125 3149 2099
spec 3147 3148 3150
spec 3132 1867 3151
+ 2275 168
+ 3153 1
= 3154 3104
imp 3155 89
all 3156
imp 3157 89
= 3013 3153
imp 3159 89
all 3160
imp 3161 89
+ 2296 356
= 3116 3163
imp 3164 89
all 3165
imp 3166 89
+ 3163 1
= 3168 5
imp 3169 89
all 3170
imp 3171 89
imp 3172 3130
imp 3167 3173
+ 3018 6
spec 3147 3175 3150
spec 3174 3148 3176
= 3149 3175
= 3012 1
imp 3179 3130
spec 110 3149 2099
spec 3180 3175 3181
* 1 252
+ 3183 5
+ 51 3184
= 1 3153
= 3153 1
+ 51 5
+ 3183 3188
+ 1064 289
+ 1064 1
+ 51 3191
= 3190 3192
* 17 576
+ 3194 8
+ 3194 1
+ 5 3196
= 3195 3197
all 3198
spec 34 3183 2099
spec 3199 51 3200
spec 3193 5 3201
+ 3183 6
+ 1064 168
= 3204 3191
= 168 1
+ 5 51
= 25 42
spec 15 5 2099
spec 3208 51 3209
+ 17 51
= 1 3211
= 3211 1
+ 5 0
s 3214
+ 17 0
s 3216
= 3217 193
add0 5
law 3219
refl 3215
law 3221
subst 3218 3214 5 3220 3222
addS 5 0
law 3224
subst 3213 3215 6 3223 3225
refl 3207
law 3227
subst 3212 3207 6 3226 3228
subst 3206 3207 3188 3210 3229
refl 3203
law 3231
subst 3205 6 3188 3230 3232
+ 1 168
= 3153 3234
* 569 1
* 1 569
= 3236 3237
spec 66 252 2099
spec 3238 1 3239
refl 3175
law 3241
subst 3235 3018 3183 3240 3242
subst 3187 3203 3189 3233 3243
subst 3187 3189 3185 3202 3244
subst 3186 3175 3185 3245 3242
+ 3184 51
+ 1064 17
+ 3248 51
= 3249 1
+ 3183 3207
+ 1064 3211
= 3252 3191
refl 3251
law 3254
subst 3253 3207 3188 3210 3255
+ 3248 1
+ 1064 25
= 3257 3258
+ 3194 5
+ 3260 1
= 3261 3195
all 3262
spec 23 3183 2099
spec 3263 5 3264
spec 3259 51 3265
subst 3250 3251 3189 3256 3266
subst 3250 3189 3185 3202 3267
s 3184
= 1 3249
+ 3184 0
s 3271
+ 3248 0
s 3273
= 3274 193
add0 3184
law 3276
refl 3272
law 3278
subst 3275 3271 3184 3277 3279
addS 3184 0
law 3281
subst 3250 3272 3269 3280 3282
refl 3247
law 3284
subst 3270 3247 3269 3283 3285
= 3012 193
= 3011 42
refl 3019
law 3289
subst 3288 3018 3183 3240 3290
refl 3149
law 3292
subst 3287 3019 3184 3291 3293
subst 3179 3269 3247 3286 3294
subst 3179 3247 3185 3268 3295
subst 3179 3185 3175 3246 3296
mp 3178 3182 3297
mp 3162 3177 3298
+ 2275 569
+ 3300 1
= 3301 3104
imp 3302 89
all 3303
imp 3304 89
= 3154 3300
imp 3306 89
all 3307
imp 3308 89
+ 2296 576
= 3168 3310
imp 3311 89
all 3312
imp 3313 89
+ 3310 1
= 3315 5
imp 3316 89
all 3317
imp 3318 89
imp 3319 3172
imp 3314 3320
+ 3133 618
+ 3322 1
= 3323 17
imp 3324 89
all 3325
imp 3326 89
= 3323 5
imp 3328 89
all 3329
imp 3330 89
imp 108 3331
imp 3327 3332
all 3333
+ 3018 252
spec 125 3175 2099
spec 3334 3335 3336
spec 3321 3148 3337
= 2276 2275
imp 3339 89
all 3340
imp 3341 89
= 2297 2296
imp 3343 89
all 3344
imp 3345 89
= 722 5
imp 3347 89
all 3348
imp 3349 89
+ 2296 5
= 3168 3351
imp 3352 89
all 3353
imp 3354 89
imp 3350 3355
imp 3346 3356
+ 3133 1
= 3358 3133
imp 3359 89
all 3360
imp 3361 89
+ 3133 17
+ 3363 1
+ 3133 5
= 3364 3365
imp 3366 89
all 3367
imp 3368 89
imp 108 3369
imp 3362 3370
all 3371
* 780 127
+ 3373 1
= 3374 112
imp 3375 89
all 3376
imp 3377 89
+ 3373 17
+ 3379 1
= 3380 135
imp 3381 89
all 3382
imp 3383 89
imp 108 3384
imp 3378 3385
all 3386
all 3387
spec 144 3018 2099
spec 3388 3018 3389
spec 3372 6 3390
spec 3357 252 3391
spec 92 3018 2099
mp 3342 3392 3393
mp 740 3394 2099
mp 3309 3338 3395
= 3335 3148
= 3300 1
imp 3398 3319
spec 110 3335 2099
spec 3399 3148 3400
+ 3183 252
= 1 3104
= 3104 1
* 252 289
* 569 3188
= 3406 1
+ 252 3183
+ 569 1
+ 1 569
= 3409 3410
spec 15 252 2099
spec 3411 3183 3412
* 252 51
+ 3414 3018
* 569 51
+ 3416 2275
= 3417 1
+ 252 3018
+ 569 2275
= 3420 3409
refl 3419
law 3422
subst 3421 3018 3183 3240 3423
+ 1 2275
= 3417 3425
spec 53 252 2099
refl 3415
law 3428
subst 3426 3414 252 3427 3429
subst 3418 3419 3408 3424 3430
* 569 289
+ 3416 3236
= 3432 3433
* 576 8
+ 2310 1747
= 3435 3436
all 3437
spec 74 252 2099
spec 3438 51 3439
spec 3434 1 3440
subst 3407 3415 3408 3431 3441
subst 3407 3408 3402 3413 3442
= 3104 3236
= 6 1
+ 1 51
spec 15 1 2099
spec 14 51 3447
= 1 3207
= 3207 1
+ 1 0
s 3451
= 3215 193
add0 1
law 3454
refl 3452
law 3456
subst 3453 3451 1 3455 3457
addS 1 0
law 3459
subst 3450 3452 193 3458 3460
refl 3446
law 3462
subst 3449 3446 193 3461 3463
subst 3445 3446 289 3448 3464
refl 3148
law 3466
subst 3444 193 289 3465 3467
subst 3404 3405 3402 3443 3468
subst 3403 3148 3402 3469 3467
= 3300 3410
refl 3335
law 3472
subst 3471 3018 3183 3240 3473
subst 3398 3402 3148 3470 3474
mp 3397 3401 3475
mp 3305 3396 3476
mp 3158 3299 3477
mp 3113 3152 3478
= 3409 569
imp 3480 89
all 3481
imp 3482 89
+ 576 1
= 3484 576
imp 3485 89
all 3486
imp 3487 89
= 3122 2310
imp 3489 89
all 3490
imp 3491 89
imp 186 3492
imp 3488 3493
+ 747 1
= 3495 747
imp 3496 89
all 3497
imp 3498 89
* 747 17
+ 3500 1
= 3501 2704
imp 3502 89
all 3503
imp 3504 89
imp 108 3505
imp 3499 3506
all 3507
+ 780 1
= 3509 112
imp 3510 89
all 3511
imp 3512 89
* 780 17
+ 3514 1
= 3515 148
imp 3516 89
all 3517
imp 3518 89
imp 108 3519
imp 3513 3520
all 3521
all 3522
spec 157 252 2099
spec 3523 252 3524
spec 3508 193 3525
spec 3494 127 3526
spec 92 252 2099
mp 3483 3527 3528
mp 961 3529 2099
mp 3109 3479 3530
mp 3017 2099 3531
+ 2998 3011
= 3533 1
* 252 147
+ 3535 5
+ 1282 5
* 569 3537
+ 3538 17
= 3539 1
+ 3236 17
= 3539 3541
refl 3536
law 3543
subst 3542 147 112 2099 3544
subst 3540 3537 569 2099 3545
* 127 252
* 17 3547
+ 5 3548
+ 3183 3549
= 1 3539
+ 3183 3548
+ 3552 5
* 252 569
* 112 3554
+ 1064 3555
+ 3556 17
= 3557 1
+ 3548 5
+ 3183 3559
+ 3555 17
+ 1064 3561
= 3562 3191
+ 3555 1
+ 1 3555
= 3564 3565
spec 15 3548 2099
spec 3566 5 3567
refl 3560
law 3569
subst 3563 3559 3549 3568 3570
+ 3556 1
+ 1064 3564
= 3572 3573
spec 3263 3548 3264
spec 3574 5 3575
subst 3558 3560 3550 3571 3576
= 3539 42
= 3538 1
* 17 127
+ 1 3580
* 252 3581
+ 5 854
* 569 3583
= 3584 1
* 252 3580
+ 3018 3586
* 569 854
+ 2275 3588
= 3589 1
+ 3183 3586
+ 1064 3588
= 3592 3191
= 3588 1
* 17 1867
* 112 2952
= 3596 311
spec 3238 127 3239
refl 3595
law 3599
subst 3597 1867 3547 3598 3600
* 17 252
* 3602 127
* 112 569
* 3604 1
* 112 3236
= 3605 3606
* 962 1
* 127 59
= 3608 3609
all 3610
spec 86 17 2099
spec 3611 252 3612
spec 3607 127 3613
* 252 17
* 3615 127
* 569 112
* 3617 252
= 3618 3183
spec 3238 17 3239
refl 3616
law 3621
subst 3619 3615 3602 3620 3622
= 1 3618
* 3617 1
* 569 311
= 3625 3626
* 2310 1
* 576 59
= 3628 3629
all 3630
spec 86 252 2099
spec 3631 17 3632
spec 3627 127 3633
subst 3624 3616 3586 3634 3622
subst 3594 3616 3603 3623 3635
subst 3594 3603 3595 3614 3636
subst 3594 3595 3548 3601 3637
refl 3591
law 3639
subst 3593 3586 3548 3638 3640
+ 1 3588
= 3589 3642
refl 3587
law 3644
subst 3643 3018 3183 3240 3645
subst 3590 3591 3552 3641 3646
* 569 8
+ 2275 3236
= 3648 3649
spec 3438 1 3439
spec 3650 3580 3651
subst 3585 3587 3552 3647 3652
= 3538 3236
= 3537 1
+ 3580 1
+ 854 1
+ 1 854
= 3657 3658
spec 15 3580 2099
spec 3659 1 3660
= 3537 13
= 3018 3183
spec 66 127 2099
spec 3663 17 3664
refl 147
law 3666
subst 3662 146 3580 3665 3667
subst 3655 3656 3581 3661 3668
refl 3535
law 3670
subst 3654 147 3581 3669 3671
subst 3579 3582 3552 3653 3672
subst 3578 3535 3552 3673 3544
subst 3540 3553 3550 3577 3674
subst 3551 3536 3550 3675 3544
+ 3548 3184
+ 3555 3248
= 3678 1
+ 3555 3191
= 3680 3573
* 569 576
* 127 3682
+ 3683 8
+ 3683 1
+ 5 3685
= 3684 3686
all 3687
spec 34 3548 2099
spec 3688 3183 3689
spec 3681 5 3690
subst 3679 3560 3550 3571 3691
+ 3548 3019
+ 3555 3011
= 3694 3564
refl 3693
law 3696
subst 3695 3019 3184 3291 3697
+ 1 3011
= 3533 3699
= 2998 1
* 3547 17
* 3554 112
= 3703 1
* 127 3602
* 252 3604
= 3706 1
* 3580 252
* 854 1
* 112 3018
= 3709 3710
spec 3611 127 3612
spec 3711 252 3712
* 146 252
* 1282 569
= 3715 3237
refl 3714
law 3717
subst 3716 146 3580 3665 3718
= 1 3715
* 1282 1
* 252 311
= 3721 3722
* 2275 1
* 569 59
= 3724 3725
all 3726
spec 86 127 2099
spec 3727 17 3728
spec 3723 252 3729
subst 3720 3714 3705 3730 3718
subst 3707 3714 3708 3719 3731
subst 3707 3708 3548 3713 3732
* 127 3615
* 252 3617
= 3735 3018
refl 3734
law 3737
subst 3736 3615 3602 3620 3738
* 3554 1
* 252 3236
= 3740 3741
spec 3727 252 3728
spec 3742 17 3743
subst 3704 3734 3705 3739 3744
subst 3704 3705 3548 3733 3745
= 2998 1185
refl 2957
law 3748
subst 3747 1867 3547 3598 3749
subst 3701 3702 3548 3746 3750
refl 3020
law 3752
subst 3700 2957 3548 3751 3753
subst 3534 3693 3677 3698 3754
subst 3534 3677 3550 3692 3755
subst 3534 3550 3536 3676 3756
subst 3534 3536 569 3546 3757
mp 3021 3532 3758
intro 3759
mp 3024 3103 3760
intro 3761
mp 2970 2099 2099
intro 3763
intro 3764
mp 2972 2099 3765
intro 3766
dne 3767
mp 2970 3762 3768
intro 3769
mp 961 2099 2099
intro 3771
intro 3772
mp 2972 2099 3773
intro 3774
dne 3775
mp 961 3770 3776
intro 3777
mp 2973 3778 2099
mp 3010 2099 3779
intro 3780
gen 3781
mp 2975 2986 3782
intro 3783
dne 3784
intro 3785
mp 1839 2099 2099
intro 3787
intro 3788
mp 1841 2099 3789
intro 3790
dne 3791
mp 1839 3786 3792
intro 3793
mp 1841 2099 3773
intro 3795
dne 3796
mp 961 3794 3797
intro 3798
mp 1842 3799 2099
mp 2969 2099 3800
intro 3801
gen 3802
mp 1844 2945 3803
intro 3804
dne 3805
intro 3806
intro 3807
intro 3808
intro 3809
gen 3810
gen 3811
gen 3812
gen 3813
gen 3814
mp 1893 2938 3815
intro 3816
= 0 17
= 0 1
imp 3819 89
imp 302 3820
spec 189 0 2099
spec 3821 17 3822
= 289 168
imp 3824 89
all 3825
imp 3826 89
imp 186 302
imp 3827 3828
spec 2842 193 2843
spec 3829 17 3830
imp 97 293
spec 175 0 2099
spec 3832 1 3833
spec 97 1 2099
mp 97 3834 3835
mp 293 3831 3836
mp 480 2099 2099
intro 3838
intro 3839
mp 897 2099 3840
intro 3841
dne 3842
mp 480 3837 3843
mp 550 3823 3844
refl 17
law 3846
subst 909 17 0 2099 3847
mp 3818 3845 3848
intro 3849
dne 3850
intro 3851
mp 981 2099 3852
spec 991 1 2099
mp 898 3854 2099
intro 3855
intro 3856
mp 994 3853 3857
intro 3858
intro 3859
gen 3860
gen 3861
gen 3862
gen 3863
mp 1837 3817 3864
intro 3865
* 127 569
s 3867
+ 3868 1
= 3869 1799
imp 3870 89
all 3871
imp 3872 89
+ 1804 3867
= 17 3874
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
imp 3873 3879
imp 3880 89
imp 3881 89
imp 1796 3882
imp 3883 89
imp 3884 89
imp 232 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
= 169 1605
imp 3894 89
all 3895
imp 3896 89
imp 3897 1259
all 3898
all 3899
s 846
* 3901 5
s 3902
= 619 3903
imp 3904 89
all 3905
imp 3906 89
* 1 3903
+ 3908 127
= 17 3909
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
imp 3907 3914
imp 3915 89
imp 3916 89
imp 3900 3917
imp 3918 89
imp 3919 89
imp 232 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
= 722 3903
imp 3929 89
all 3930
imp 3931 89
+ 3908 112
= 17 3933
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
imp 3932 3938
imp 3939 89
imp 3940 89
imp 3900 3941
imp 3942 89
imp 3943 89
imp 232 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3952 104
imp 3928 3953
= 169 1923
imp 3955 89
all 3956
imp 3957 89
imp 3958 1423
all 3959
all 3960
s 1633
* 3962 5
s 3963
= 619 3964
imp 3965 89
all 3966
imp 3967 89
* 1 3964
+ 3969 127
= 17 3970
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
imp 3968 3975
imp 3976 89
imp 3977 89
imp 3961 3978
imp 3979 89
imp 3980 89
imp 232 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
= 722 3964
imp 3990 89
all 3991
imp 3992 89
+ 3969 112
= 17 3994
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
imp 3993 3999
imp 4000 89
imp 4001 89
imp 3961 4002
imp 4003 89
imp 4004 89
imp 232 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 104
imp 3989 4014
all 4015
imp 1138 1475
all 4017
all 4018
imp 4019 1226
imp 4020 89
imp 4021 89
imp 232 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4019 1173
imp 4031 89
imp 4032 89
imp 232 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 104
imp 4030 4042
all 4043
all 4044
spec 1242 112 2099
spec 4045 168 4046
spec 4016 1 4047
spec 3954 1825 4048
mp 1824 4049 2099
imp 1327 1439
imp 4051 89
imp 4052 89
imp 232 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
* 112 576
s 4062
+ 4063 1
= 4064 3903
imp 4065 89
all 4066
imp 4067 89
+ 3908 4062
= 17 4069
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
imp 4068 4074
imp 4075 89
imp 4076 89
imp 3900 4077
imp 4078 89
imp 4079 89
imp 232 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4061 4088
imp 740 1423
all 4090
all 4091
imp 4092 834
imp 4093 89
imp 4094 89
imp 232 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 850 1423
all 4104
all 4105
* 112 747
s 4107
+ 4108 1
= 4109 859
imp 4110 89
all 4111
imp 4112 89
+ 864 4107
= 17 4114
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
imp 4113 4119
imp 4120 89
imp 4121 89
imp 4106 4122
imp 4123 89
imp 4124 89
imp 232 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 4103 4133
all 4134
spec 887 112 2099
spec 4135 17 4136
spec 4089 5 4137
mp 1237 4138 2099
mp 3893 4050 4139
intro 4140
intro 4141
gen 4142
gen 4143
gen 4144
gen 4145
mp 1832 3866 4146
intro 4147
imp 908 89
mp 994 2099 2099
intro 4150
intro 4151
mp 996 2099 4152
intro 4153
dne 4154
imp 3818 89
= 2 112
imp 4157 89
all 4158
imp 4159 89
imp 3820 302
imp 97 4161
spec 210 0 2099
spec 4162 17 4163
spec 97 17 2099
mp 4160 4164 4165
refl 0
law 4167
subst 191 0 17 2099 4168
mp 908 2099 4169
intro 4170
mp 4156 4166 4171
mp 550 4155 4172
= 0 112
imp 4174 89
= 2 127
imp 4176 89
all 4177
imp 4178 89
spec 4162 112 4163
spec 97 112 2099
mp 4179 4180 4181
subst 191 0 112 2099 4168
mp 1395 2099 4183
intro 4184
mp 4175 4182 4185
mp 417 2944 4186
= 112 17
imp 4188 187
+ 952 5
= 4190 252
imp 4191 89
imp 568 4192
imp 4193 89
= 722 569
imp 4195 89
all 4196
imp 4197 89
+ 1867 17
= 4199 569
imp 4200 89
imp 4198 4201
imp 4202 89
= 2034 569
imp 4204 89
imp 2033 4205
imp 4206 89
= 127 112
imp 4208 970
imp 4209 89
imp 4207 4210
imp 4203 4211
= 619 576
imp 4213 89
all 4214
imp 4215 89
+ 2952 112
= 4217 576
imp 4218 89
imp 4216 4219
imp 4220 89
= 2276 576
imp 4222 89
imp 1746 4223
imp 4224 89
= 252 5
imp 2288 89
imp 4226 4227
imp 4228 89
imp 4225 4229
imp 4221 4230
all 4231
= 722 747
imp 4233 89
all 4234
imp 4235 89
+ 2993 17
= 4237 747
imp 4238 89
imp 4236 4239
imp 4240 89
= 2311 747
imp 4242 89
imp 2295 4243
imp 4244 89
= 569 5
imp 4246 970
imp 4247 89
imp 4245 4248
imp 4241 4249
all 4250
all 4251
= 722 780
imp 4253 89
all 4254
imp 4255 89
= 3363 780
imp 4257 89
imp 4256 4258
imp 4259 89
= 2705 780
imp 4261 89
imp 2703 4262
imp 4263 89
imp 4264 972
imp 4260 4265
all 4266
all 4267
all 4268
= 953 1407
imp 4270 89
imp 951 4271
imp 4272 89
= 963 1407
imp 4274 89
imp 961 4275
imp 4276 89
imp 4277 972
imp 4273 4278
all 4279
all 4280
all 4281
all 4282
spec 979 252 2099
spec 4283 127 4284
spec 4269 112 4285
spec 4252 5 4286
spec 4232 17 4287
spec 4212 1 4288
mp 4194 4289 2099
mp 1842 4290 2099
mp 4188 2099 2099
intro 4292
intro 4293
mp 4189 4291 4294
intro 4295
dne 4296
intro 4297
mp 1839 4298 3792
intro 4299
mp 961 4300 3797
intro 4301
mp 1842 4302 2099
mp 4188 2099 4303
intro 4304
gen 4305
mp 1844 4187 4306
intro 4307
dne 4308
intro 4309
mp 987 2099 2099
intro 4311
intro 4312
mp 989 2099 4313
intro 4314
dne 4315
mp 987 4310 4316
intro 4317
mp 985 2099 2099
intro 4319
intro 4320
mp 989 2099 4321
intro 4322
dne 4323
mp 985 4318 4324
intro 4325
mp 990 4326 2099
mp 37 2099 4327
intro 4328
gen 4329
mp 992 4173 4330
intro 4331
dne 4332
mp 104 2099 4333
intro 4334
mp 1774 2099 2099
intro 4336
intro 4337
mp 1782 2099 4338
intro 4339
dne 4340
mp 908 4341 2099
refl 1
law 4343
subst 1737 1 0 4342 4344
mp 981 2099 2099
intro 4346
intro 4347
mp 996 2099 4348
intro 4349
dne 4350
mp 908 4351 2099
subst 969 0 1 4345 4352
mp 104 2099 4353
intro 4354
mp 4149 4335 4355
intro 4356
dne 4357
intro 4358
intro 4359
gen 4360
gen 4361
gen 4362
gen 4363
mp 1789 4148 4364
intro 4365
= 0 5
spec 3821 5 3822
* 112 51
+ 4369 1
= 4370 569
imp 4371 89
all 4372
imp 4373 89
imp 298 4374
imp 4374 298
imp 4376 89
imp 4375 4377
+ 952 1
= 4379 576
imp 4380 89
imp 961 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 417 4386
imp 4387 89
imp 1396 4388
imp 4389 89
= 963 576
imp 4391 89
all 4392
imp 4393 89
imp 337 4394
imp 4394 337
imp 4396 89
imp 4395 4397
imp 4398 89
imp 4390 4399
imp 417 4400
imp 1394 928
+ 3615 1
= 4403 747
imp 4404 89
imp 2033 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 1380 4410
imp 4411 89
imp 4402 4412
imp 4413 89
* 252 5
+ 4415 1
= 4416 747
imp 4417 89
all 4418
imp 4419 89
imp 204 4420
imp 4420 204
imp 4422 89
imp 4421 4423
imp 4424 89
imp 4414 4425
imp 1380 4426
all 4427
= 986 780
imp 4429 89
imp 985 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 550 4435
imp 4436 89
imp 981 4437
imp 4438 89
= 1048 780
imp 4440 89
all 4441
imp 4442 89
imp 204 4443
imp 4443 204
imp 4445 89
imp 4444 4446
imp 4447 89
imp 4439 4448
imp 550 4449
all 4450
all 4451
spec 1062 252 2099
spec 4452 17 4453
spec 4428 5 4454
spec 4401 51 4455
= 169 780
imp 4457 89
all 4458
imp 4459 89
imp 4460 1601
all 4461
all 4462
* 1633 5
s 4464
= 722 4465
imp 4466 89
all 4467
imp 4468 89
* 1 4465
+ 4470 112
= 17 4471
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
imp 4469 4476
imp 4477 89
imp 4478 89
imp 4463 4479
imp 4480 89
imp 4481 89
imp 232 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 302
imp 1672 302
all 4492
spec 1200 569 2099
spec 2839 569 2844
mp 2837 4495 2846
spec 2857 569 2858
mp 2851 4497 2860
mp 1568 4498 2099
mp 1742 4496 4499
mp 1742 4494 4500
spec 4493 112 4501
spec 4491 17 4502
mp 1725 4503 2099
mp 550 4456 4504
mp 1736 4505 2099
mp 4376 2099 2099
intro 4507
intro 4508
mp 4378 4506 4509
intro 4510
dne 4511
= 113 569
imp 4513 89
all 4514
imp 4515 89
= 4370 112
imp 4517 89
all 4518
imp 4519 89
* 127 51
+ 4521 1
= 4522 127
imp 4523 89
all 4524
imp 4525 89
= 4522 5
imp 4527 89
all 4528
imp 4529 89
imp 692 4530
imp 4526 4531
+ 3414 1
= 4533 17
imp 4534 89
all 4535
imp 4536 89
= 4533 5
imp 4538 89
all 4539
imp 4540 89
imp 108 4541
imp 4537 4542
all 4543
* 17 51
spec 125 4545 2099
spec 4544 17 4546
spec 4532 252 4547
= 4545 17
= 4369 1
imp 4550 4530
spec 110 4545 2099
spec 4551 17 4552
spec 53 17 2099
mp 4549 4553 4554
mp 4520 4548 4555
= 128 576
imp 4557 89
all 4558
imp 4559 89
= 3484 5
imp 4561 89
all 4562
imp 4563 89
imp 4564 692
imp 4560 4565
+ 252 1
= 4567 17
imp 4568 89
all 4569
imp 4570 89
= 4567 5
imp 4572 89
all 4573
imp 4574 89
imp 108 4575
imp 4571 4576
all 4577
spec 125 17 2099
spec 4578 252 4579
spec 4566 252 4580
= 619 252
imp 4582 89
all 4583
imp 4584 89
imp 4585 4516
imp 4516 4585
imp 4587 89
imp 4586 4588
= 217 747
imp 4590 89
all 4591
imp 4592 89
imp 1571 1569
imp 1571 89
= 252 51
imp 4595 4596
imp 4597 89
imp 4594 4598
imp 4599 89
imp 1988 4600
= 576 51
= 252 569
imp 4602 4603
imp 1901 1658
all 4605
all 4606
= 722 1925
imp 4608 89
all 4609
imp 4610 89
+ 1930 112
= 17 4612
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
imp 4611 4617
imp 4618 89
imp 4619 89
imp 4607 4620
imp 4621 89
imp 4622 89
imp 232 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
= 1922 5
imp 4632 89
all 4633
imp 4634 89
imp 4631 4635
all 4636
= 6 576
imp 740 1918
all 4639
all 4640
imp 4641 834
imp 4642 89
imp 4643 89
imp 232 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
= 8 780
imp 4653 89
all 4654
imp 4655 89
imp 4652 4656
imp 4638 4657
all 4658
all 4659
imp 4660 89
imp 2015 4661
imp 4662 89
imp 4595 4663
imp 4664 89
imp 4637 4665
imp 4666 89
imp 4667 89
imp 4594 4668
imp 4669 89
imp 4593 4670
imp 4671 89
imp 4604 4672
imp 4673 89
imp 4674 89
imp 4601 4675
imp 4676 89
= 1451 569
imp 4678 89
all 4679
imp 4680 89
= 8 576
imp 4682 89
all 4683
imp 4684 89
imp 4681 4685
imp 4685 4681
imp 4687 89
imp 4686 4688
imp 4689 89
imp 4490 4690
imp 4677 4691
imp 4593 4692
= 217 780
imp 4694 89
all 4695
imp 4696 89
imp 1988 1571
imp 1988 89
imp 4699 1578
imp 4700 89
imp 4698 4701
imp 4702 89
imp 2622 4703
= 747 51
= 569 576
imp 4705 4706
imp 2169 1918
all 4708
all 4709
imp 4710 2877
imp 4711 89
imp 4712 89
imp 232 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
= 2402 5
imp 4722 89
all 4723
imp 4724 89
imp 4721 4725
all 4726
= 6 747
imp 740 2398
all 4729
all 4730
imp 4731 834
imp 4732 89
imp 4733 89
imp 232 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
= 8 1407
imp 4743 89
all 4744
imp 4745 89
imp 4742 4746
imp 4728 4747
all 4748
all 4749
imp 4750 89
imp 1742 4751
imp 4752 89
imp 4699 4753
imp 4754 89
imp 4727 4755
imp 4756 89
imp 4757 89
imp 4698 4758
imp 4759 89
imp 4697 4760
imp 4761 89
imp 4707 4762
imp 4763 89
imp 4764 89
imp 4704 4765
imp 4766 89
imp 1138 1676
imp 1676 1138
imp 4769 89
imp 4768 4770
imp 4771 89
imp 1672 4772
imp 4767 4773
imp 4697 4774
all 4775
imp 2622 908
imp 2622 89
imp 4778 1398
imp 4779 89
imp 4777 4780
imp 4781 89
imp 1987 4782
= 780 51
= 17 747
imp 4784 4785
imp 1324 2398
all 4787
all 4788
imp 4789 1439
imp 4790 89
imp 4791 89
imp 232 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
+ 2403 1
= 4801 5
imp 4802 89
all 4803
imp 4804 89
imp 4800 4805
all 4806
= 8 1459
imp 4808 89
all 4809
imp 4810 89
imp 2903 4811
imp 1458 4812
all 4813
all 4814
imp 4815 89
imp 550 4816
imp 4817 89
imp 4778 4818
imp 4819 89
imp 4807 4820
imp 4821 89
imp 4822 89
imp 4777 4823
imp 4824 89
imp 1897 4825
imp 4826 89
imp 4786 4827
imp 4828 89
imp 4829 89
imp 4783 4830
imp 4831 89
imp 797 4656
imp 4656 797
imp 4834 89
imp 4833 4835
imp 4836 89
imp 4652 4837
imp 4832 4838
imp 1897 4839
all 4840
all 4841
= 217 1459
imp 4843 89
all 4844
imp 4845 89
imp 2119 1402
= 1407 51
imp 4848 1405
imp 1324 2491
all 4850
all 4851
imp 4852 1439
imp 4853 89
imp 4854 89
imp 232 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 1455
all 4864
imp 740 2578
all 4866
all 4867
imp 4868 834
imp 4869 89
imp 4870 89
imp 232 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4879 1493
imp 1458 4880
all 4881
all 4882
imp 4883 89
imp 550 4884
imp 4885 89
imp 1397 4886
imp 4887 89
imp 4865 4888
imp 4889 89
imp 4890 89
imp 1396 4891
imp 4892 89
imp 4846 4893
imp 4894 89
imp 4849 4895
imp 4896 89
imp 4897 89
imp 4847 4898
imp 4899 89
imp 4742 1536
imp 4900 4901
imp 4846 4902
all 4903
all 4904
all 4905
spec 1543 569 2099
spec 4906 252 4907
spec 4842 127 4908
spec 4776 112 4909
spec 4693 17 4910
mp 1568 4911 2099
mp 1697 4912 2099
mp 1725 4913 2099
mp 4586 2099 2099
intro 4915
intro 4916
mp 4589 4914 4917
intro 4918
dne 4919
= 618 1
imp 4921 1455
spec 110 356 2099
spec 4922 127 4923
mp 1698 4924 2099
mp 4585 4920 4925
mp 4516 4581 4926
= 252 252
= 569 1
imp 4929 4564
spec 110 252 2099
spec 4930 252 4931
refl 252
law 4933
mp 4928 4932 4934
mp 3483 4927 4935
mp 4516 4556 4936
mp 4374 4512 4937
mp 298 4368 4938
= 5 5
imp 1571 4940
+ 1747 17
= 4942 17
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
imp 1138 4947
imp 4948 89
imp 1742 4949
imp 4950 89
imp 4941 4951
imp 4952 89
imp 1988 2046
* 747 1
+ 4955 17
= 4956 112
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
imp 1324 4961
imp 4962 89
imp 2680 4963
imp 4964 89
imp 4954 4965
imp 4966 89
imp 1988 929
+ 4955 5
= 4969 112
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
imp 2295 4974
imp 4975 89
imp 2680 4976
imp 4977 89
imp 4968 4978
imp 4979 89
imp 4980 104
imp 4967 4981
imp 2622 1545
= 289 780
imp 4984 89
all 4985
imp 4986 89
* 780 1
+ 4988 17
= 4989 127
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
imp 4460 4994
imp 4995 89
imp 4987 4996
imp 4997 89
imp 4983 4998
imp 4999 89
imp 2622 909
+ 4988 5
= 5002 127
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
imp 2703 5007
imp 5008 89
imp 4987 5009
imp 5010 89
imp 5001 5011
imp 5012 89
imp 5013 104
imp 5000 5014
all 5015
= 5 127
imp 908 5017
= 1547 252
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 797 5023
imp 5024 89
imp 550 5025
imp 5026 89
imp 5018 5027
imp 5028 89
imp 908 2143
= 911 252
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
imp 480 5035
imp 5036 89
imp 550 5037
imp 5038 89
imp 5030 5039
imp 5040 89
imp 5041 104
imp 5029 5042
all 5043
all 5044
spec 1563 5 2099
spec 5045 569 5046
spec 5016 1 5047
spec 4982 5 5048
mp 1759 5049 2099
* 569 0
+ 5051 5
= 5052 5
imp 5053 89
imp 1138 5054
imp 5055 89
* 576 0
+ 5057 1
= 5058 17
imp 5059 89
imp 2295 5060
imp 5061 89
imp 5062 4980
= 2705 112
imp 5064 89
imp 2703 5065
imp 5066 89
imp 5067 5013
all 5068
= 894 127
imp 5070 89
imp 480 5071
imp 5072 89
imp 5073 5041
all 5074
all 5075
spec 926 5 2099
spec 5076 569 5077
spec 5069 0 5078
spec 5063 5 5079
= 3484 17
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
= 3495 5
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 5090 2295
spec 616 569 2099
spec 5091 5 5092
+ 846 1
= 5094 569
imp 5095 89
all 5096
imp 5097 89
spec 181 252 2099
+ 4062 1
= 5100 569
imp 5101 89
all 5102
imp 5103 89
= 5094 4062
imp 5105 89
all 5106
imp 5107 89
* 127 747
= 1634 5109
imp 5110 89
all 5111
imp 5112 89
+ 5109 1
= 5114 5
imp 5115 89
all 5116
imp 5117 89
imp 5118 1638
imp 5113 5119
= 1922 17
imp 5121 89
all 5122
imp 5123 89
imp 108 4635
imp 5124 5125
all 5126
* 17 569
spec 125 620 2099
spec 5127 5128 5129
spec 5120 252 5130
= 4567 252
imp 5132 89
all 5133
imp 5134 89
imp 5135 5108
imp 5108 5135
imp 5137 89
imp 5136 5138
imp 4460 1475
all 5140
all 5141
s 2372
+ 5143 1
= 5144 4465
imp 5145 89
all 5146
imp 5147 89
+ 4470 2372
= 17 5149
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
imp 5148 5154
imp 5155 89
imp 5156 89
imp 5142 5157
imp 5158 89
imp 5159 89
imp 232 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 3483 1638
imp 1638 3483
imp 5170 89
imp 5169 5171
imp 5172 89
imp 1632 5173
imp 4677 5174
imp 4593 5175
imp 5084 4635
imp 4635 5084
imp 5178 89
imp 5177 5179
imp 5180 89
imp 1672 5181
imp 4767 5182
imp 4697 5183
all 5184
imp 117 4725
imp 4725 117
imp 5187 89
imp 5186 5188
imp 5189 89
imp 4652 5190
imp 4832 5191
imp 1897 5192
all 5193
all 5194
imp 4742 1523
imp 4900 5196
imp 4846 5197
all 5198
all 5199
all 5200
spec 1530 569 2099
spec 5201 252 5202
spec 5195 127 5203
spec 5185 127 5204
spec 5176 5128 5205
mp 1568 5206 2099
mp 1697 5207 2099
imp 568 1601
all 5209
all 5210
s 2467
+ 5212 1
* 356 5
s 5214
= 5213 5215
imp 5216 89
all 5217
imp 5218 89
* 1 5215
+ 5220 2467
= 17 5221
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
imp 5219 5226
imp 5227 89
imp 5228 89
imp 5211 5229
imp 5230 89
imp 5231 89
imp 232 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 3958 1601
all 5241
all 5242
* 112 1407
s 5244
+ 5245 1
= 5246 3964
imp 5247 89
all 5248
imp 5249 89
+ 3969 5244
= 17 5251
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
imp 5250 5256
imp 5257 89
imp 5258 89
imp 5243 5259
imp 5260 89
imp 5261 89
imp 232 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 4490 5270
imp 850 1658
all 5272
all 5273
* 112 1459
s 5275
+ 5276 1
= 5277 859
imp 5278 89
all 5279
imp 5280 89
+ 864 5275
= 17 5282
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
imp 5281 5287
imp 5288 89
imp 5289 89
imp 5274 5290
imp 5291 89
imp 5292 89
imp 232 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 1672 5301
all 5302
spec 887 569 2099
spec 5303 112 5304
spec 5271 17 5305
mp 1725 5306 2099
subst 5240 356 127 2099 5307
mp 5168 5208 5308
mp 5136 2099 2099
intro 5310
intro 5311
mp 5139 5309 5312
intro 5313
dne 5314
spec 92 127 2099
mp 5135 5315 5316
mp 5108 5131 5317
all 1727
imp 5319 89
= 5100 406
imp 5321 89
all 5322
imp 5323 89
= 5114 952
imp 5325 89
all 5326
imp 5327 89
= 4379 5
imp 5329 89
all 5330
imp 5331 89
imp 5332 5118
imp 5328 5333
+ 2372 1
= 5335 17
imp 5336 89
all 5337
imp 5338 89
= 5335 5
imp 5340 89
all 5341
imp 5342 89
imp 108 5343
imp 5339 5344
all 5345
spec 125 5128 2099
spec 5346 69 5347
spec 5334 252 5348
= 113 112
imp 5350 89
all 5351
imp 5352 89
= 128 127
imp 5354 89
all 5355
imp 5356 89
= 5114 962
imp 5358 89
all 5359
imp 5360 89
imp 5089 5361
imp 5357 5362
= 4403 4415
imp 5364 89
all 5365
imp 5366 89
imp 108 5367
imp 5135 5368
all 5369
= 3409 112
imp 5371 89
all 5372
imp 5373 89
* 569 17
+ 5375 1
= 5376 148
imp 5377 89
all 5378
imp 5379 89
imp 108 5380
imp 5374 5381
all 5382
all 5383
spec 157 17 2099
spec 5384 17 5385
spec 5370 569 5386
spec 5363 5 5387
spec 92 17 2099
mp 5353 5388 5389
mp 5084 5390 2099
mp 5324 5349 5391
imp 1395 191
imp 961 4392
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
imp 417 5398
imp 5399 89
imp 5393 5400
imp 5401 89
imp 5402 4394
= 894 747
imp 5404 89
imp 480 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 298 5410
imp 5411 89
imp 1011 5412
imp 5413 89
all 5405
imp 5415 89
imp 5414 5416
all 5417
spec 1020 252 2099
spec 5418 17 5419
spec 5403 5 5420
mp 1736 5421 2099
mp 5320 5392 5422
mp 5104 5318 5423
mp 5098 5099 5424
intro 5425
mp 5085 5093 5426
mp 1138 2099 5427
+ 5057 17
= 5429 1
+ 0 5
spec 3 5 2099
= 5429 42
mul0 569
law 5434
refl 5052
law 5436
subst 5433 5051 0 5435 5437
subst 5430 5431 5 5432 5438
mp 5053 5428 5439
intro 5440
mp 5056 5080 5441
mp 4953 5050 5442
subst 1737 1 0 2099 4344
subst 3819 1 5 5443 5444
mp 4367 4939 5445
intro 5446
intro 5447
intro 5448
intro 5449
intro 5450
intro 5451
intro 5452
intro 5453
gen 5454
gen 5455
gen 5456
gen 5457
gen 5458
gen 5459
gen 5460
mp 1773 4366 5461
intro 5462
= 722 127
imp 5464 89
all 5465
imp 5466 89
imp 5467 1549
imp 5468 89
= 169 127
imp 5470 89
all 5471
imp 5472 89
* 127 1
+ 5474 17
= 5475 252
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
imp 5473 5480
imp 5481 89
imp 951 5477
imp 5483 89
imp 4188 89
imp 104 5485
+ 962 112
= 5487 252
imp 5488 89
imp 4585 5489
imp 5490 89
+ 3615 127
= 5492 569
imp 5493 89
imp 4681 5494
imp 5495 89
= 4416 569
imp 5497 89
imp 2033 5498
imp 5499 89
= 127 1
imp 5501 89
imp 37 5502
imp 5503 89
imp 5500 5504
imp 5496 5505
= 5094 576
imp 5507 89
all 5508
imp 5509 89
+ 3617 252
= 5511 576
imp 5512 89
imp 5510 5513
imp 5514 89
imp 2371 89
imp 968 5516
imp 5517 89
imp 4225 5518
imp 5515 5519
all 5520
* 576 127
+ 5522 17
= 5523 747
imp 5524 89
imp 4236 5525
imp 5526 89
= 127 5
imp 5528 970
imp 5529 89
imp 4245 5530
imp 5527 5531
all 5532
all 5533
spec 4269 5 4285
spec 5534 112 5535
spec 5521 1 5536
spec 5506 17 5537
mp 5491 5538 2099
mp 5484 5539 2099
mp 5486 5540 4294
intro 5541
dne 5542
intro 5543
mp 951 2099 2099
mp 5476 5545 2099
intro 5546
mp 5484 5544 5547
mp 4188 2099 5548
intro 5549
gen 5550
mp 5478 2099 5551
intro 5552
dne 5553
intro 5554
mp 5479 2099 2099
intro 5556
intro 5557
mp 5481 2099 5558
intro 5559
dne 5560
mp 5479 5555 5561
intro 5562
mp 5473 2099 2099
intro 5564
intro 5565
mp 5481 2099 5566
intro 5567
dne 5568
mp 5473 5563 5569
intro 5570
imp 1395 5017
imp 417 5482
imp 5573 89
imp 5572 5574
mp 5573 2099 2099
intro 5576
intro 5577
mp 5575 2099 5578
intro 5579
dne 5580
mp 417 5581 4186
mp 5482 5571 5582
intro 5583
mp 5467 2099 2099
mp 1548 5585 2099
intro 5586
mp 5469 5584 5587
mp 37 2099 5588
intro 5589
gen 5590
mp 1550 2099 5591
intro 5592
dne 5593
intro 5594
mp 1551 2099 2099
intro 5596
intro 5597
mp 1553 2099 5598
intro 5599
dne 5600
mp 1551 5595 5601
intro 5602
mp 797 2099 2099
intro 5604
intro 5605
mp 1553 2099 5606
intro 5607
dne 5608
mp 797 5603 5609
intro 5610
mp 1555 2099 2099
intro 5612
intro 5613
mp 1557 2099 5614
intro 5615
dne 5616
mp 550 5617 4172
mp 1554 5611 5618
mp 104 2099 5619
intro 5620
mp 910 2099 2099
intro 5622
intro 5623
mp 921 2099 5624
intro 5625
dne 5626
mp 908 5627 2099
subst 1737 1 112 5628 4344
mp 1546 2099 2099
intro 5630
intro 5631
mp 1557 2099 5632
intro 5633
dne 5634
mp 908 5635 2099
subst 969 112 1 5629 5636
mp 104 2099 5637
intro 5638
mp 4149 5621 5639
intro 5640
dne 5641
intro 5642
intro 5643
gen 5644
gen 5645
gen 5646
gen 5647
mp 1564 5463 5648
intro 5649
imp 1518 89
imp 1455 89
= 8 252
imp 5653 89
all 5654
imp 5655 89
imp 5652 5656
spec 1204 112 2099
spec 5657 1 5658
= 169 17
imp 5660 89
all 5661
imp 5662 89
spec 181 5 2099
imp 692 3350
imp 5467 5665
= 619 17
imp 5667 89
all 5668
imp 5669 89
imp 108 1518
imp 5670 5671
all 5672
spec 125 6 2099
spec 5673 17 5674
spec 5666 5 5675
mp 797 5676 2099
= 217 569
imp 5678 89
all 5679
imp 5680 89
imp 1394 89
= 112 51
imp 5682 5683
imp 5684 89
imp 2250 5685
imp 5686 89
imp 1569 5687
= 112 127
imp 4596 5689
imp 5142 4479
imp 5691 89
imp 5692 89
imp 232 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
= 5094 5
imp 5702 89
all 5703
imp 5704 89
imp 5701 5705
all 5706
= 6 252
imp 740 1601
all 5709
all 5710
imp 5711 834
imp 5712 89
imp 5713 89
imp 232 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 5722 4685
imp 5708 5723
all 5724
all 5725
imp 5726 89
imp 417 5727
imp 5728 89
imp 5682 5729
imp 5730 89
imp 5707 5731
imp 5732 89
imp 5733 89
imp 2250 5734
imp 5735 89
imp 5681 5736
imp 5737 89
imp 5690 5738
imp 5739 89
imp 5740 89
imp 5688 5741
imp 5742 89
imp 1138 1423
all 5744
all 5745
imp 5746 1173
imp 5747 89
imp 5748 89
imp 232 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 132 1455
imp 1455 132
imp 5759 89
imp 5758 5760
imp 5761 89
imp 5757 5762
imp 5743 5763
imp 5681 5764
imp 4571 5705
imp 5705 4571
imp 5767 89
imp 5766 5768
imp 5769 89
imp 1489 5770
imp 1697 5771
imp 1568 5772
all 5773
imp 1571 908
imp 4595 1398
imp 5776 89
imp 5775 5777
imp 5778 89
imp 1988 5779
= 17 569
imp 4602 5781
imp 1324 1658
all 5783
all 5784
imp 5785 1439
imp 5786 89
imp 5787 89
imp 232 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5796 4635
all 5797
imp 1458 4657
all 5799
all 5800
imp 5801 89
imp 550 5802
imp 5803 89
imp 4595 5804
imp 5805 89
imp 5798 5806
imp 5807 89
imp 5808 89
imp 5775 5809
imp 5810 89
imp 4593 5811
imp 5812 89
imp 5782 5813
imp 5814 89
imp 5815 89
imp 5780 5816
imp 5817 89
imp 117 1638
imp 1638 117
imp 5820 89
imp 5819 5821
imp 5822 89
imp 5722 5823
imp 5818 5824
imp 4593 5825
all 5826
all 5827
imp 2622 1402
imp 4705 1405
imp 1324 1918
all 5831
all 5832
imp 5833 1439
imp 5834 89
imp 5835 89
imp 232 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5844 1455
all 5845
imp 4742 1493
imp 1458 5847
all 5848
all 5849
imp 5850 89
imp 550 5851
imp 5852 89
imp 1397 5853
imp 5854 89
imp 5846 5855
imp 5856 89
imp 5857 89
imp 1396 5858
imp 5859 89
imp 4697 5860
imp 5861 89
imp 5830 5862
imp 5863 89
imp 5864 89
imp 5829 5865
imp 5866 89
imp 1672 1523
imp 5867 5868
imp 4697 5869
all 5870
all 5871
all 5872
spec 1530 127 2099
spec 5873 112 5874
spec 5828 17 5875
spec 5774 5 5876
spec 5765 1 5877
mp 1393 5878 2099
mp 1514 5879 2099
mp 1273 5880 2099
mp 1520 2099 2099
intro 5882
intro 5883
mp 1522 5881 5884
intro 5885
dne 5886
mp 1518 5887 2099
mp 117 5677 5888
mp 5663 5664 5889
intro 5890
mp 5651 5659 5891
intro 5892
mp 1532 2099 5893
imp 117 89
imp 692 89
imp 5896 985
spec 616 17 2099
spec 5897 5 5898
= 619 127
imp 5900 89
all 5901
imp 5902 89
spec 181 112 2099
= 1451 17
imp 5905 89
all 5906
imp 5907 89
imp 108 1455
imp 5908 5909
= 5094 17
imp 5911 89
all 5912
imp 5913 89
imp 108 5705
imp 5914 5915
all 5916
spec 125 356 2099
spec 5917 1 5918
spec 5910 112 5919
mp 1519 2099 2099
intro 5921
intro 5922
mp 1522 5881 5923
intro 5924
dne 5925
mp 117 5926 2099
mp 1518 5920 5927
mp 421 5928 2099
mp 5903 5904 5929
intro 5930
mp 5895 5899 5931
intro 5932
mp 1533 5894 5933
intro 5934
intro 5935
intro 5936
intro 5937
gen 5938
gen 5939
gen 5940
gen 5941
gen 5942
mp 1544 5650 5943
intro 5944
imp 1450 89
all 5946
imp 1489 89
all 5948
imp 5949 89
spec 892 127 2099
spec 5950 17 5951
= 1634 17
imp 5953 89
all 5954
imp 5955 89
imp 108 1638
imp 5956 5957
all 5958
spec 125 618 2099
spec 5959 1 5960
spec 5916 5 5961
mp 5740 2099 2099
intro 5963
intro 5964
mp 5742 2099 5965
intro 5966
dne 5967
mp 5737 2099 2099
intro 5969
intro 5970
mp 5739 5968 5971
intro 5972
dne 5973
mp 5681 5974 2099
mp 5733 2099 2099
intro 5976
intro 5977
mp 5735 5975 5978
intro 5979
dne 5980
mp 5707 2099 2099
intro 5982
intro 5983
mp 5732 5981 5984
intro 5985
dne 5986
spec 5706 1 5987
mp 1450 5988 2099
mp 1455 5962 5989
imp 5746 1226
imp 5991 89
imp 5992 89
imp 232 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
= 4567 127
imp 6002 89
all 6003
imp 6004 89
= 619 4465
imp 6006 89
all 6007
imp 6008 89
+ 4470 127
= 17 6010
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
imp 6009 6015
imp 6016 89
imp 6017 89
imp 5142 6018
imp 6019 89
imp 6020 89
imp 232 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 1701 1439
imp 6030 89
imp 6031 89
imp 232 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
imp 6040 108
imp 6029 6041
imp 6005 6042
imp 1742 6043
= 3409 252
imp 6045 89
all 6046
imp 6047 89
= 619 1607
imp 6049 89
all 6050
imp 6051 89
+ 1612 127
= 17 6053
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
imp 6052 6058
imp 6059 89
imp 6060 89
imp 1604 6061
imp 6062 89
imp 6063 89
imp 232 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
imp 4490 108
imp 6072 6073
imp 6048 6074
imp 2680 6075
all 6076
= 3484 112
imp 6078 89
all 6079
imp 6080 89
= 619 1925
imp 6082 89
all 6083
imp 6084 89
+ 1930 127
= 17 6086
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
imp 6085 6091
imp 6092 89
imp 6093 89
imp 4607 6094
imp 6095 89
imp 6096 89
imp 232 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 1138 1658
all 6106
all 6107
imp 6108 1173
imp 6109 89
imp 6110 89
imp 232 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
imp 6119 108
imp 6105 6120
imp 6081 6121
imp 4987 6122
all 6123
all 6124
imp 5833 1343
imp 6126 89
imp 6127 89
imp 232 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 1138 1918
all 6137
all 6138
imp 6139 1173
imp 6140 89
imp 6141 89
imp 232 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
imp 6150 108
imp 6136 6151
imp 132 6152
imp 1993 6153
all 6154
all 6155
all 6156
spec 1388 252 2099
spec 6157 112 6158
spec 6125 17 6159
spec 6077 1 6160
spec 6044 5 6161
spec 2839 252 2844
mp 2837 6163 2846
spec 2857 252 2858
mp 2851 6165 2860
mp 5681 6166 2099
mp 2015 6164 6167
mp 2015 6162 6168
mp 132 6169 2099
mp 1450 6170 2099
mp 6001 6171 2099
mp 204 5990 6172
mp 5908 2099 6173
intro 6174
gen 6175
mp 5947 5952 6176
intro 6177
dne 6178
intro 6179
mp 1519 2099 6180
imp 797 89
imp 3350 89
imp 6183 337
spec 1204 5 2099
spec 6184 17 6185
= 112 193
imp 6187 89
all 6188
spec 395 17 2099
mp 1511 2099 2099
intro 6191
intro 6192
mp 1513 2099 6193
intro 6194
dne 6195
mp 1508 2099 2099
intro 6197
intro 6198
mp 1510 6196 6199
intro 6200
dne 6201
mp 1393 6202 2099
mp 1504 2099 2099
intro 6204
intro 6205
mp 1506 6203 6206
intro 6207
dne 6208
mp 1501 2099 2099
intro 6210
intro 6211
mp 1503 6209 6212
intro 6213
dne 6214
mp 1397 6215 2099
mp 550 2099 2099
intro 6217
intro 6218
mp 1499 6216 6219
intro 6220
dne 6221
mp 550 6190 6222
imp 5722 89
all 6224
imp 6225 89
spec 892 252 2099
spec 6226 1 6227
= 5094 112
imp 6229 89
all 6230
imp 6231 89
= 1634 127
imp 6233 89
all 6234
imp 6235 89
imp 692 1638
imp 6236 6237
spec 5127 17 5129
spec 6238 252 6239
mp 6232 6240 2099
= 128 17
imp 6242 89
all 6243
imp 6244 89
imp 108 692
imp 6245 6246
spec 4578 1 4579
spec 6247 252 6248
= 4567 112
imp 6250 89
all 6251
imp 6252 89
= 5094 4465
imp 6254 89
all 6255
imp 6256 89
+ 4470 569
= 17 6258
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
imp 6257 6263
imp 6264 89
imp 6265 89
imp 4463 6266
imp 6267 89
imp 6268 89
imp 232 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
imp 1138 1601
all 6278
all 6279
imp 6280 1173
imp 6281 89
imp 6282 89
imp 232 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
imp 6291 692
imp 6277 6292
imp 6253 6293
imp 2680 6294
= 3409 127
imp 6296 89
all 6297
imp 6298 89
imp 1584 1658
all 6300
all 6301
imp 6302 6061
imp 6303 89
imp 6304 89
imp 232 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 5796 108
imp 6313 6314
imp 6299 6315
imp 4987 6316
all 6317
imp 1921 6094
imp 6319 89
imp 6320 89
imp 232 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 6329 6151
imp 6081 6330
imp 1993 6331
all 6332
all 6333
imp 4789 1343
imp 6335 89
imp 6336 89
imp 232 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 1138 2398
all 6346
all 6347
imp 6348 1173
imp 6349 89
imp 6350 89
imp 232 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 6359 108
imp 6345 6360
imp 132 6361
imp 2125 6362
all 6363
all 6364
all 6365
spec 1388 569 2099
spec 6366 112 6367
spec 6334 5 6368
spec 6318 17 6369
spec 6295 1 6370
mp 1742 6371 4500
= 619 168
imp 6373 89
all 6374
imp 6375 89
= 1451 6
imp 6377 89
all 6378
imp 6379 89
imp 6380 4575
spec 325 112 2099
spec 6381 5 6382
subst 1455 127 6 2099 2099
mp 6376 6383 6384
mp 6245 6372 6385
mp 1725 6386 2099
mp 1489 6387 2099
mp 121 6249 6388
= 168 252
imp 6291 4685
imp 6390 6391
mp 1694 2099 2099
intro 6393
intro 6394
mp 1696 2099 6395
intro 6396
dne 6397
mp 1691 2099 2099
intro 6399
intro 6400
mp 1693 6398 6401
intro 6402
dne 6403
mp 1568 6404 2099
mp 1687 2099 2099
intro 6406
intro 6407
mp 1689 6405 6408
intro 6409
dne 6410
mp 1684 2099 2099
intro 6412
intro 6413
mp 1686 6411 6414
intro 6415
dne 6416
mp 1570 6417 2099
mp 1680 2099 2099
intro 6419
intro 6420
mp 1682 6418 6421
intro 6422
dne 6423
spec 1679 5 6424
spec 6392 1 6425
subst 2183 127 6 2099 2620
mp 1458 6426 6427
mp 1489 6428 2099
mp 1493 6389 6429
mp 4516 6241 6430
mp 5098 5099 6431
mp 89 2099 6432
intro 6433
gen 6434
mp 5949 6228 6435
intro 6436
dne 6437
mp 89 2099 6438
intro 6439
gen 6440
mp 6189 6223 6441
intro 6442
dne 6443
intro 6444
mp 6182 6186 6445
mp 117 2099 6446
intro 6447
mp 1396 2099 2099
intro 6449
intro 6450
mp 1506 6203 6451
intro 6452
dne 6453
mp 1395 6454 2099
subst 909 17 0 6455 3847
spec 97 5 2099
subst 337 0 17 6456 6457
mp 117 2099 6458
intro 6459
mp 1397 6448 6460
intro 6461
dne 6462
intro 6463
mp 1520 6181 6464
intro 6465
intro 6466
intro 6467
intro 6468
gen 6469
gen 6470
gen 6471
gen 6472
gen 6473
mp 1531 5945 6474
intro 6475
= 311 5
imp 6477 89
all 6478
imp 6479 89
imp 192 121
imp 6480 6481
spec 1212 5 2099
spec 6482 1 6483
imp 4460 1423
all 6485
all 6486
= 1451 4465
imp 6488 89
all 6489
imp 6490 89
+ 4470 252
= 17 6492
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
imp 6491 6497
imp 6498 89
imp 6499 89
imp 6487 6500
imp 6501 89
imp 6502 89
imp 232 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
imp 1450 6480
imp 6511 6512
imp 6005 6513
imp 1584 1475
all 6515
all 6516
imp 6517 6061
imp 6518 89
imp 6519 89
imp 232 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 5701 1209
imp 6528 6529
imp 6048 6530
all 6531
imp 1901 1601
all 6533
all 6534
imp 6535 6094
imp 6536 89
imp 6537 89
imp 232 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 6291 1209
imp 6546 6547
imp 6081 6548
all 6549
all 6550
imp 5785 1343
imp 6552 89
imp 6553 89
imp 232 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
imp 6119 1209
imp 6562 6563
imp 132 6564
all 6565
all 6566
all 6567
spec 1375 127 2099
spec 6568 112 6569
spec 6551 17 6570
spec 6532 5 6571
spec 6514 1 6572
mp 132 6573 2099
mp 1354 6574 2099
mp 1368 6575 2099
mp 1209 6484 6576
spec 3821 1 3822
imp 1450 302
imp 1489 302
all 6580
spec 1200 127 2099
mp 1380 6582 2099
spec 6581 17 6583
spec 6579 1 6584
mp 1368 6585 2099
mp 302 6578 6586
mp 3819 6587 5444
intro 6588
mp 192 6577 6589
intro 6590
intro 6591
intro 6592
intro 6593
gen 6594
gen 6595
gen 6596
gen 6597
gen 6598
mp 1389 6476 6599
intro 6600
= 5474 112
imp 6602 89
all 6603
imp 6604 89
= 3018 5
imp 6606 89
all 6607
imp 6608 89
imp 5142 6500
imp 6610 89
imp 6611 89
imp 232 6612
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
s 3617
+ 6621 1
= 6622 4465
imp 6623 89
all 6624
imp 6625 89
+ 4470 3617
= 17 6627
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
imp 6626 6632
imp 6633 89
imp 6634 89
imp 5142 6635
imp 6636 89
imp 6637 89
imp 232 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
s 5522
+ 6647 1
= 6648 1607
imp 6649 89
all 6650
imp 6651 89
+ 1612 5522
= 17 6653
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 6652 6658
imp 6659 89
imp 6660 89
imp 1604 6661
imp 6662 89
imp 6663 89
imp 232 6664
imp 6665 89
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
= 962 1
imp 1632 6673
imp 6672 6674
imp 4631 104
imp 6105 6676
all 6677
imp 6139 1226
imp 6679 89
imp 6680 89
imp 232 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 6150 104
imp 6689 6690
all 6691
all 6692
spec 1242 569 2099
spec 6693 127 6694
spec 6678 311 6695
spec 6675 17 6696
= 6648 5215
imp 6698 89
all 6699
imp 6700 89
+ 5220 5522
= 17 6702
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
imp 6701 6707
imp 6708 89
imp 6709 89
imp 5211 6710
imp 6711 89
imp 6712 89
imp 232 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
+ 1459 576
= 169 6722
imp 6723 89
all 6724
imp 6725 89
imp 6726 1601
all 6727
all 6728
* 576 112
s 6730
+ 6731 1
+ 780 252
s 6733
* 6734 5
s 6735
= 6732 6736
imp 6737 89
all 6738
imp 6739 89
* 1 6736
+ 6741 6730
= 17 6742
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
imp 6740 6747
imp 6748 89
imp 6749 89
imp 6729 6750
imp 6751 89
imp 6752 89
imp 232 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6291 6761
+ 1585 569
= 169 6763
imp 6764 89
all 6765
imp 6766 89
imp 6767 1658
all 6768
all 6769
s 3133
+ 6771 1
+ 1407 127
s 6773
* 6774 5
s 6775
= 6772 6776
imp 6777 89
all 6778
imp 6779 89
* 1 6776
+ 6781 3133
= 17 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 6780 6787
imp 6788 89
imp 6789 89
imp 6770 6790
imp 6791 89
imp 6792 89
imp 232 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 1672 6801
all 6802
= 5094 1607
imp 6804 89
all 6805
imp 6806 89
+ 1612 569
= 17 6808
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
imp 6807 6813
imp 6814 89
imp 6815 89
imp 6517 6816
imp 6817 89
imp 6818 89
imp 232 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
imp 6535 4620
imp 6828 89
imp 6829 89
imp 232 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
+ 1642 569
= 169 6839
imp 6840 89
all 6841
imp 6842 89
imp 6843 1918
all 6844
all 6845
+ 1459 127
s 6847
* 6848 5
s 6849
= 1284 6850
imp 6851 89
all 6852
imp 6853 89
* 1 6850
+ 6855 1282
= 17 6856
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
imp 6854 6861
imp 6862 89
imp 6863 89
imp 6846 6864
imp 6865 89
imp 6866 89
imp 232 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
imp 4652 6875
all 6876
all 6877
imp 6838 6878
imp 1278 2398
all 6880
all 6881
imp 6882 1302
imp 6883 89
imp 6884 89
imp 232 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
imp 4742 6893
all 6894
all 6895
imp 1672 6896
all 6897
spec 1319 569 2099
spec 6898 252 6899
spec 6879 112 6900
mp 6827 6901 2099
spec 6803 5 6902
spec 6762 1 6903
mp 1489 6904 2099
subst 6721 532 127 2099 6905
mp 6646 6697 6906
mp 6620 6907 2099
= 311 311
= 5474 962
imp 6910 89
spec 6911 1 2099
refl 311
law 6913
mp 6909 6912 6914
intro 6915
subst 6609 311 17 6908 6916
mp 6605 2099 6917
intro 6918
gen 6919
mp 5949 6228 6920
intro 6921
dne 6922
mp 315 2099 6923
intro 6924
gen 6925
mp 131 2099 6926
intro 6927
dne 6928
intro 6929
intro 6930
intro 6931
gen 6932
gen 6933
gen 6934
gen 6935
gen 6936
mp 1376 6601 6937
intro 6938
imp 850 1259
all 6940
all 6941
imp 6942 1123
imp 6943 89
imp 6944 89
imp 232 6945
imp 6946 89
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
+ 747 846
= 169 6954
imp 6955 89
all 6956
imp 6957 89
imp 6958 1259
all 6959
all 6960
+ 569 618
s 6962
* 6963 5
s 6964
= 1284 6965
imp 6966 89
all 6967
imp 6968 89
* 1 6965
+ 6970 1282
= 17 6971
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
imp 6969 6976
imp 6977 89
imp 6978 89
imp 6961 6979
imp 6980 89
imp 6981 89
imp 232 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
imp 6953 6990
all 6991
imp 1315 6992
all 6993
imp 236 1154
all 6995
all 6996
imp 6997 1095
imp 6998 89
imp 6999 89
imp 232 7000
imp 7001 89
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
+ 576 0
= 169 7009
imp 7010 89
all 7011
imp 7012 89
imp 7013 1154
all 7014
all 7015
s 952
+ 7017 1
+ 252 0
s 7019
* 7020 5
s 7021
= 7018 7022
imp 7023 89
all 7024
imp 7025 89
* 1 7022
+ 7027 952
= 17 7028
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
imp 7026 7033
imp 7034 89
imp 7035 89
imp 7016 7036
imp 7037 89
imp 7038 89
imp 232 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 7008 7047
all 7048
ind 1315
+ 747 0
= 169 7051
imp 7052 89
all 7053
imp 7054 89
imp 7055 1259
all 7056
all 7057
+ 569 0
s 7059
* 7060 5
s 7061
= 722 7062
imp 7063 89
all 7064
imp 7065 89
* 1 7062
+ 7067 112
= 17 7068
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
imp 7066 7073
imp 7074 89
imp 7075 89
imp 7058 7076
imp 7077 89
imp 7078 89
imp 232 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
all 7085
imp 7086 89
= 1 69
= 70 17
imp 236 1259
all 7090
all 7091
imp 7092 1095
imp 7093 89
imp 7094 89
imp 232 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 7103 1107
spec 1109 112 2099
spec 7104 1 7105
mp 7008 7106 2099
subst 1737 1 51 7107 4344
spec 53 5 2099
subst 7089 51 1 7108 7109
refl 59
law 7111
subst 7088 59 5 7110 7112
imp 568 1259
all 7114
all 7115
= 1451 5215
imp 7117 89
all 7118
imp 7119 89
+ 5220 252
= 17 7121
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
imp 7120 7126
imp 7127 89
imp 7128 89
imp 7116 7129
imp 7130 89
imp 7131 89
imp 232 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
all 7138
imp 7139 89
+ 112 0
= 1 7141
add0 17
law 7143
refl 3216
law 7145
subst 7142 3216 17 7144 7146
subst 7140 17 3216 7147 2099
subst 7087 5 59 7113 7148
intro 7149
gen 7150
mp 7049 7050 7151
= 5 3183
imp 7153 89
imp 5757 7154
imp 7155 89
imp 7156 89
all 7157
imp 1793 1423
all 7159
all 7160
imp 7161 1813
imp 7162 89
imp 7163 89
imp 232 7164
imp 7165 89
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
= 5 3237
imp 7173 89
imp 6040 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 7172 7179
imp 850 1475
all 7181
all 7182
imp 7183 1123
imp 7184 89
imp 7185 89
imp 232 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
* 1 576
= 5 7195
imp 7196 89
imp 6291 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
imp 7194 7202
all 7203
spec 1195 127 2099
spec 7204 5 7205
spec 7180 1 7206
mp 6953 7207 2099
+ 780 1633
= 169 7209
imp 7210 89
all 7211
imp 7212 89
imp 7213 1423
all 7214
all 7215
s 2016
+ 7217 1
+ 576 620
s 7219
* 7220 5
s 7221
= 7218 7222
imp 7223 89
all 7224
imp 7225 89
* 1 7222
+ 7227 2016
= 17 7228
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
imp 7226 7233
imp 7234 89
imp 7235 89
imp 7216 7236
imp 7237 89
imp 7238 89
imp 232 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
+ 1407 1605
= 169 7248
imp 7249 89
all 7250
imp 7251 89
imp 7252 1475
all 7253
all 7254
s 6954
* 7256 5
s 7257
= 722 7258
imp 7259 89
all 7260
imp 7261 89
* 1 7258
+ 7263 112
= 17 7264
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
imp 7262 7269
imp 7270 89
imp 7271 89
imp 7255 7272
imp 7273 89
imp 7274 89
imp 232 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
* 311 252
* 962 569
= 7285 1
* 112 3183
* 127 1064
= 7288 5474
refl 5
law 7290
subst 929 5 3183 2099 7291
refl 7287
law 7293
subst 7289 3183 5 7292 7294
* 1 854
= 1 7288
= 7288 1
* 1185 252
* 5 127
* 7300 1
* 5 5474
= 7301 7302
spec 86 1 2099
spec 85 112 7304
spec 7303 252 7305
= 7285 3237
* 1 127
= 5474 7308
spec 66 112 2099
spec 7309 1 7310
refl 7284
law 7312
subst 7307 311 1185 7311 7313
= 1 7285
* 4415 1
* 252 59
= 7316 7317
all 7318
spec 86 112 2099
spec 7319 1 7320
spec 3610 252 7321
subst 7315 7284 7287 7322 7313
subst 7298 7284 7299 7314 7323
subst 7298 7299 7296 7306 7324
subst 7297 7287 7296 7325 7294
subst 7286 7299 7296 7306 7314
subst 7286 7296 7287 7326 7327
subst 7286 7287 148 7295 7328
imp 568 1475
all 7330
all 7331
* 5522 780
s 7333
+ 7334 1
= 7335 5215
imp 7336 89
all 7337
imp 7338 89
+ 5220 7333
= 17 7340
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
imp 7339 7345
imp 7346 89
imp 7347 89
imp 7332 7348
imp 7349 89
imp 7350 89
imp 232 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
all 7357
imp 7358 89
+ 127 168
+ 252 112
s 7361
= 7362 1
+ 17 127
+ 51 7364
+ 252 356
= 1 7366
= 7366 1
+ 51 17
+ 127 7369
+ 51 112
+ 252 7371
= 7372 1
+ 51 133
+ 51 7361
= 7375 289
+ 1 252
= 4567 7377
spec 15 127 2099
spec 7378 17 7379
refl 7374
law 7381
subst 7376 133 7364 7380 7382
+ 252 289
+ 51 4567
= 7384 7385
+ 569 8
+ 5 3409
= 7387 7388
all 7389
spec 34 127 2099
spec 7390 51 7391
spec 7386 17 7392
subst 7373 7374 7365 7383 7393
= 7366 4567
= 356 1
+ 1 112
= 113 7397
spec 15 17 2099
spec 7398 51 7399
+ 112 51
= 1 7401
= 7401 1
s 7141
= 7404 193
refl 3217
law 7406
subst 7405 3216 17 7144 7407
addS 17 0
law 7409
subst 7403 3217 168 7408 7410
refl 3211
law 7412
subst 7402 3211 168 7411 7413
subst 7396 3211 7369 7400 7414
refl 7360
law 7416
subst 7395 168 7369 7415 7417
subst 7368 7370 7365 7394 7418
subst 7367 7360 7365 7419 7417
+ 7364 51
+ 112 252
+ 7422 51
= 7423 1
+ 51 127
+ 17 7425
+ 112 289
+ 51 113
= 7427 7428
+ 127 8
+ 5 128
= 7430 7431
all 7432
spec 34 17 2099
spec 7433 51 7434
spec 7429 127 7435
+ 127 51
+ 17 7437
+ 252 51
+ 112 7439
= 7440 113
spec 7378 51 7379
refl 7438
law 7443
subst 7441 7437 7425 7442 7444
+ 7422 1
+ 112 4567
= 7446 7447
+ 127 5
+ 7449 1
= 7450 7430
all 7451
spec 23 17 2099
spec 7452 127 7453
spec 7448 51 7454
subst 7424 7438 7426 7445 7455
subst 7424 7426 7365 7436 7456
s 7364
= 1 7423
+ 7364 0
s 7460
+ 7422 0
s 7462
= 7463 193
add0 7364
law 7465
refl 7461
law 7467
subst 7464 7460 7364 7466 7468
addS 7364 0
law 7470
subst 7424 7461 7458 7469 7471
refl 7421
law 7473
subst 7459 7421 7458 7472 7474
= 7362 193
refl 1026
law 7477
subst 7476 133 7364 7380 7478
subst 7363 7458 7421 7475 7479
subst 7363 7421 7365 7457 7480
subst 7363 7365 7360 7420 7481
+ 780 576
= 169 7483
imp 7484 89
all 7485
imp 7486 89
imp 7487 1423
all 7488
all 7489
+ 576 252
s 7491
* 7492 5
s 7493
= 6622 7494
imp 7495 89
all 7496
imp 7497 89
* 1 7494
+ 7499 3617
= 17 7500
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
imp 7498 7505
imp 7506 89
imp 7507 89
imp 7490 7508
imp 7509 89
imp 7510 89
imp 232 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
+ 1407 747
= 169 7520
imp 7521 89
all 7522
imp 7523 89
imp 7524 1475
all 7525
all 7526
s 1274
* 7528 5
s 7529
= 722 7530
imp 7531 89
all 7532
imp 7533 89
* 1 7530
+ 7535 112
= 17 7536
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
imp 7534 7541
imp 7542 89
imp 7543 89
imp 7527 7544
imp 7545 89
imp 7546 89
imp 232 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
s 7520
= 169 7556
imp 7557 89
all 7558
imp 7559 89
imp 7560 1475
all 7561
all 7562
* 112 780
s 7564
+ 7565 1
s 7528
* 7567 5
s 7568
= 7566 7569
imp 7570 89
all 7571
imp 7572 89
* 1 7569
+ 7574 7564
= 17 7575
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
imp 7573 7580
imp 7581 89
imp 7582 89
imp 7563 7583
imp 7584 89
imp 7585 89
imp 232 7586
imp 7587 89
imp 7588 89
all 7589
imp 7590 89
imp 7591 89
all 7592
imp 7593 89
imp 7555 7594
imp 850 1601
all 7596
all 7597
= 5246 859
imp 7599 89
all 7600
imp 7601 89
+ 864 5244
= 17 7603
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
imp 7602 7608
imp 7609 89
imp 7610 89
imp 7598 7611
imp 7612 89
imp 7613 89
imp 232 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 5722 7622
all 7623
spec 887 252 2099
spec 7624 133 7625
spec 7595 311 7626
= 6732 7530
imp 7628 89
all 7629
imp 7630 89
+ 7535 6730
= 17 7632
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
imp 7631 7637
imp 7638 89
imp 7639 89
imp 7527 7640
imp 7641 89
imp 7642 89
imp 232 7643
imp 7644 89
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 6040 7651
spec 7652 1 2099
mp 5757 7653 2099
mp 7519 7627 7654
subst 7359 1026 7360 7482 7655
subst 7283 7284 148 7329 7656
intro 7657
mp 7153 2099 2099
intro 7659
intro 7660
mp 7155 2099 7661
intro 7662
dne 7663
mp 7153 7658 7664
intro 7665
mp 5757 2099 2099
intro 7667
intro 7668
mp 7155 2099 7669
intro 7670
dne 7671
mp 5757 7666 7672
intro 7673
mp 7156 7674 2099
mp 7247 2099 7675
intro 7676
gen 7677
mp 7158 7208 7678
intro 7679
dne 7680
intro 7681
gen 7682
intro 7683
gen 7684
mp 6994 7152 7685
intro 7686
gen 7687
gen 7688
gen 7689
mp 1320 6939 7690
intro 7691
= 619 1799
imp 7693 89
all 7694
imp 7695 89
+ 1804 127
= 17 7697
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 7696 7702
imp 7703 89
imp 7704 89
imp 1796 7705
imp 7706 89
imp 7707 89
imp 232 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 1824 104
imp 7716 7717
all 7718
all 7719
imp 1241 7720
all 7721
imp 236 830
all 7723
all 7724
= 619 219
imp 7726 89
all 7727
imp 7728 89
+ 224 127
= 17 7730
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
imp 7729 7735
imp 7736 89
imp 7737 89
imp 7725 7738
imp 7739 89
imp 7740 89
imp 232 7741
imp 7742 89
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
all 7747
imp 7748 89
imp 7725 1095
imp 7750 89
imp 7751 89
imp 232 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 7760 104
imp 7749 7761
all 7762
all 7763
ind 1241
imp 7008 1107
spec 1109 17 2099
spec 7766 1 7767
mp 7760 7768 2099
subst 1737 1 51 7769 4344
spec 7766 5 7767
mp 7749 7771 2099
subst 969 51 1 7770 7772
intro 7773
intro 7774
gen 7775
gen 7776
mp 7764 7765 7777
= 17 7308
imp 7779 89
imp 4061 7780
imp 7781 89
imp 7782 89
all 7783
imp 6487 4479
imp 7785 89
imp 7786 89
imp 232 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 7795 7154
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
imp 3952 7800
imp 4106 1123
imp 7802 89
imp 7803 89
imp 232 7804
imp 7805 89
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
all 7810
imp 7811 89
imp 4041 7174
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
imp 7812 7817
all 7818
spec 1195 112 2099
spec 7819 17 7820
spec 7801 5 7821
mp 7716 7822 2099
= 17 3183
imp 7824 89
imp 7795 7825
imp 7826 89
imp 7827 89
all 7828
imp 6517 1621
imp 7830 89
imp 7831 89
imp 232 7832
imp 7833 89
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 7840 7174
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
imp 4013 7845
spec 7204 112 7205
spec 7846 5 7847
mp 3928 7848 2099
= 5128 1
mp 7824 2099 2099
intro 7851
intro 7852
mp 7826 2099 7853
intro 7854
dne 7855
subst 909 17 3183 7856 3847
= 5128 3237
imp 6487 6018
imp 7859 89
imp 7860 89
imp 232 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
= 1451 1607
imp 7870 89
all 7871
imp 7872 89
+ 1612 252
= 17 7874
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
imp 7873 7879
imp 7880 89
imp 7881 89
imp 6517 7882
imp 7883 89
imp 7884 89
imp 232 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 7840 969
imp 7893 7894
imp 6838 104
imp 6546 7896
all 7897
spec 7898 5 2099
spec 7895 1 7899
= 112 253
imp 7901 89
imp 7869 7902
mp 7869 2099 2099
intro 7904
intro 7905
mp 7903 2099 7906
intro 7907
dne 7908
mp 7869 7900 7909
mp 7795 2099 2099
intro 7911
intro 7912
mp 7826 2099 7913
intro 7914
dne 7915
mp 7795 7910 7916
refl 253
law 7918
subst 7858 5 1 7917 7919
subst 7850 3183 17 7857 7920
mp 7901 2099 2099
intro 7922
intro 7923
mp 7903 2099 7924
intro 7925
dne 7926
subst 5501 253 17 7921 7927
mp 4188 2099 7928
intro 7929
gen 7930
mp 7829 7849 7931
intro 7932
dne 7933
mp 37 2099 7934
intro 7935
gen 7936
mp 7784 7823 7937
intro 7938
dne 7939
intro 7940
intro 7941
gen 7942
gen 7943
intro 7944
gen 7945
mp 7722 7778 7946
gen 7947
mp 1243 7692 7948
intro 7949
all 1851
imp 7951 89
= 113 148
imp 7953 89
all 7954
imp 7955 89
= 128 146
imp 7957 89
all 7958
imp 7959 89
= 147 5
imp 7961 89
all 7962
imp 7963 89
imp 7964 692
imp 7960 7965
spec 4578 70 4579
spec 7966 5 7967
= 128 962
imp 7969 89
all 7970
imp 7971 89
imp 302 7972
spec 332 17 2099
spec 7973 1 7974
spec 4162 1 4163
mp 97 7976 3835
subst 191 0 1 2099 4168
mp 191 2099 7978
intro 7979
mp 3820 7977 7980
mp 302 7975 7981
mp 7956 7968 7982
= 148 1
imp 7984 7964
spec 110 70 2099
spec 7985 5 7986
mp 1206 7987 2099
mp 7952 7983 7988
intro 7989
* 17 0
mul0 17
law 7992
= 148 311
refl 70
law 7995
subst 7994 1 0 2099 7996
subst 7984 7991 0 7993 7997
= 1 148
subst 7999 70 5 2099 7996
subst 969 70 0 7998 8000
mp 928 2099 8001
intro 8002
mp 192 7990 8003
mp 117 2099 8004
intro 8005
gen 8006
mp 1208 2099 8007
intro 8008
dne 8009
intro 8010
intro 8011
gen 8012
gen 8013
mp 1213 7950 8014
intro 8015
imp 204 89
spec 616 1 2099
spec 615 5 8018
mp 8017 8019 2099
mp 186 2099 8020
intro 8021
dne 8022
intro 8023
gen 8024
gen 8025
mp 1205 8016 8026
intro 8027
imp 1134 302
all 8029
imp 1198 8030
all 8031
imp 1106 302
all 8033
ind 1198
imp 7760 1107
spec 1109 5 2099
spec 8036 1 8037
mp 1106 8038 2099
subst 1737 1 51 8039 4344
spec 92 51 2099
subst 302 51 1 8040 8041
intro 8042
gen 8043
mp 8034 8035 8044
= 5 7308
imp 8046 89
imp 4061 8047
imp 8048 89
imp 8049 89
all 8050
imp 8051 89
imp 1824 8052
imp 7158 89
imp 6953 8054
all 8055
spec 1195 17 2099
spec 8056 5 8057
spec 8053 1 8058
mp 1134 8059 2099
mp 1186 2099 2099
intro 8061
intro 8062
mp 1188 2099 8063
intro 8064
dne 8065
subst 929 5 1185 8066 7291
spec 309 1 2099
spec 308 112 8068
imp 4061 302
spec 8070 1 2099
mp 1184 2099 2099
intro 8072
intro 8073
mp 1188 2099 8074
intro 8075
dne 8076
mp 1184 8071 8077
mp 302 8069 8078
mp 417 8079 2099
subst 302 1185 5 8067 8080
mp 298 2099 8081
intro 8082
gen 8083
mp 1191 8060 8084
intro 8085
dne 8086
intro 8087
gen 8088
intro 8089
gen 8090
mp 8032 8045 8091
intro 8092
gen 8093
mp 1201 8028 8094
intro 8095
imp 7784 89
= 112 3183
imp 8098 89
imp 7795 8099
imp 8100 89
imp 8101 89
all 8102
imp 8103 89
* 620 17
s 8105
= 7 8106
imp 8107 89
all 8108
imp 8109 89
* 1 8106
+ 8111 5
= 112 8112
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
imp 8110 8117
imp 8118 89
imp 8119 89
all 8120
= 252 244
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
imp 242 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
all 8131
spec 393 5 2099
spec 8132 1 8133
spec 391 112 8134
= 127 3237
imp 8136 89
imp 7840 8137
imp 8138 89
imp 8139 89
all 8140
imp 8141 89
spec 8140 1 2099
= 127 225
imp 8144 89
all 8145
imp 8146 89
imp 8147 89
imp 223 8148
imp 8149 89
= 569 244
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
imp 242 8155
imp 8156 89
= 569 1251
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
imp 1250 8162
imp 8163 89
imp 8157 8164
imp 1324 8165
all 8166
all 8167
= 169 1329
imp 8169 89
all 8170
imp 8171 89
+ 1334 17
= 127 8173
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
imp 8172 8178
imp 8179 89
imp 8180 89
imp 8168 8181
imp 8182 89
imp 8183 89
imp 8150 8184
imp 8185 89
imp 8186 89
all 8187
imp 8188 89
spec 7793 17 2099
* 51 17
s 8191
= 217 8192
imp 8193 89
all 8194
imp 8195 89
* 1 8192
+ 8197 51
= 112 8198
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
imp 8196 8203
imp 8204 89
* 256 127
s 8206
= 1141 8207
imp 8208 89
all 8209
imp 8210 89
* 1 8207
+ 8212 1139
= 252 8213
imp 8214 89
all 8215
imp 8216 89
imp 8217 89
imp 8211 8218
imp 8219 89
imp 804 8220
imp 1138 8221
all 8222
all 8223
imp 8224 8120
imp 8225 89
imp 8226 89
imp 8205 8227
imp 8228 89
spec 8187 5 2099
mp 8205 2099 2099
= 722 1605
imp 8232 89
all 8233
imp 8234 89
= 7 441
imp 8236 89
all 8237
imp 8238 89
* 1 441
+ 8240 5
= 569 8241
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
imp 8239 8246
imp 8247 89
s 356
* 8249 252
s 8250
= 1246 8251
imp 8252 89
all 8253
imp 8254 89
* 1 8251
+ 8256 1244
= 569 8257
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
imp 8255 8262
imp 8263 89
imp 8248 8264
imp 8235 8265
* 256 569
s 8267
= 1410 8268
imp 8269 89
all 8270
imp 8271 89
* 1 8268
+ 8273 1408
= 576 8274
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
imp 8272 8279
imp 8280 89
imp 585 8281
imp 3958 8282
all 8283
spec 8284 5 2099
spec 8266 1 8285
= 3484 1633
imp 8287 89
all 8288
imp 8289 89
imp 5089 3350
imp 4236 8291
spec 5673 569 5674
spec 8292 846 8293
mp 1138 8294 2099
spec 102 569 2099
mp 8290 8295 8296
mp 1793 8286 8297
mp 804 8298 2099
intro 8299
intro 8300
gen 8301
gen 8302
mp 8224 2099 8303
mp 8119 8304 2099
intro 8305
mp 8226 8231 8306
intro 8307
mp 8229 8230 8308
intro 8309
mp 8189 8190 8310
intro 8311
mp 7795 2099 8312
* 1797 17
s 8314
= 1066 8315
imp 8316 89
all 8317
imp 8318 89
* 1 8315
+ 8320 1064
= 112 8321
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
imp 8319 8326
imp 8327 89
= 619 8315
imp 8329 89
all 8330
imp 8331 89
+ 8320 127
= 112 8333
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
imp 8332 8338
imp 8339 89
* 3901 112
s 8341
= 1451 8342
imp 8343 89
all 8344
imp 8345 89
* 1 8342
+ 8347 252
= 127 8348
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
imp 8346 8353
imp 8354 89
= 7 8342
imp 8356 89
all 8357
imp 8358 89
+ 8347 5
= 127 8360
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
imp 8359 8365
imp 8366 89
imp 8367 5501
imp 8355 8368
* 3962 127
s 8370
= 169 8371
imp 8372 89
all 8373
imp 8374 89
* 1 8371
+ 8376 17
= 252 8377
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
imp 8375 8382
imp 8383 89
= 7 8371
imp 8385 89
all 8386
imp 8387 89
+ 8376 5
= 252 8389
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
imp 8388 8394
imp 8395 89
imp 8396 104
imp 8384 8397
all 8398
= 169 441
imp 8400 89
all 8401
imp 8402 89
+ 8240 17
= 569 8404
imp 8405 89
all 8406
imp 8407 89
imp 8408 89
imp 8403 8409
imp 8410 89
imp 8248 104
imp 8411 8412
all 8413
all 8414
= 576 519
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
imp 517 8420
imp 8421 89
= 576 674
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
imp 673 8427
imp 8428 89
imp 8429 104
imp 8422 8430
all 8431
all 8432
all 8433
spec 687 17 2099
spec 8434 5 8435
spec 8415 618 8436
spec 8399 112 8437
spec 8369 3183 8438
mp 8340 8439 2099
= 1451 620
imp 8441 89
all 8442
imp 8443 89
= 5094 846
imp 8445 89
all 8446
imp 8447 89
* 846 112
s 8449
= 7 8450
imp 8451 89
all 8452
imp 8453 89
* 1 8450
+ 8455 5
= 127 8456
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
imp 8454 8461
imp 8462 89
= 817 8342
imp 8464 89
all 8465
imp 8466 89
+ 8347 815
= 127 8468
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
imp 8467 8473
imp 8474 89
imp 8463 8475
imp 8448 8476
imp 1793 8221
all 8478
spec 8479 127 2099
spec 8477 1 8480
spec 92 618 2099
mp 8444 8481 8482
mp 8119 8483 2099
mp 8328 8440 8484
mp 8098 8313 8485
intro 8486
mp 8101 8143 8487
intro 8488
mp 8142 2099 8489
intro 8490
gen 8491
mp 8121 8135 8492
intro 8493
dne 8494
intro 8495
mp 1122 2099 2099
intro 8497
intro 8498
mp 1124 2099 8499
intro 8500
dne 8501
mp 1122 8496 8502
intro 8503
mp 853 2099 2099
intro 8505
intro 8506
mp 1124 2099 8507
intro 8508
dne 8509
mp 853 8504 8510
intro 8511
mp 1125 2099 2099
intro 8513
intro 8514
mp 1127 2099 8515
intro 8516
dne 8517
mp 1125 8512 8518
intro 8519
mp 232 2099 2099
intro 8521
intro 8522
mp 1127 2099 8523
intro 8524
dne 8525
mp 232 8520 8526
intro 8527
mp 1128 8528 2099
mp 8104 2099 8529
intro 8530
gen 8531
mp 1130 2099 8532
intro 8533
dne 8534
mp 8097 2099 8535
intro 8536
gen 8537
mp 1133 2099 8538
intro 8539
dne 8540
intro 8541
gen 8542
gen 8543
gen 8544
mp 1196 8096 8545
intro 8546
= 5 51
= 619 8192
imp 8549 89
all 8550
imp 8551 89
+ 8197 127
= 112 8553
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
imp 8552 8558
imp 8559 89
= 7 8192
imp 8561 89
all 8562
imp 8563 89
+ 8197 5
= 112 8565
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
imp 8564 8570
imp 8571 89
imp 8572 2288
imp 8560 8573
* 51 112
s 8575
= 169 8576
imp 8577 89
all 8578
imp 8579 89
* 1 8576
+ 8581 17
= 127 8582
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
imp 8580 8587
imp 8588 89
= 7 8576
imp 8590 89
all 8591
imp 8592 89
+ 8581 5
= 127 8594
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
imp 8593 8599
imp 8600 89
imp 8601 104
imp 8589 8602
all 8603
= 569 519
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
imp 517 8609
imp 8610 89
= 569 674
imp 8612 89
all 8613
imp 8614 89
imp 8615 89
imp 673 8616
imp 8617 89
imp 8618 104
imp 8611 8619
all 8620
all 8621
all 8622
spec 687 5 2099
spec 8623 1 8624
spec 685 0 8625
spec 8604 17 8626
spec 8574 51 8627
mp 1094 8628 2099
mp 232 8629 2099
intro 8630
mp 1094 2099 2099
intro 8632
intro 8633
mp 1096 2099 8634
intro 8635
dne 8636
mp 1094 8631 8637
intro 8638
mp 1082 2099 2099
intro 8640
intro 8641
mp 1096 2099 8642
intro 8643
dne 8644
mp 1082 8639 8645
intro 8646
mp 1097 2099 2099
intro 8648
intro 8649
mp 1099 2099 8650
intro 8651
dne 8652
mp 1097 8647 8653
intro 8654
mp 1099 2099 8523
intro 8656
dne 8657
mp 232 8655 8658
intro 8659
mp 1100 8660 2099
mp 1398 2099 8661
intro 8662
gen 8663
mp 1102 2099 8664
intro 8665
dne 8666
mp 8548 2099 8667
intro 8668
gen 8669
mp 1105 2099 8670
intro 8671
dne 8672
intro 8673
gen 8674
gen 8675
mp 1110 8547 8676
intro 8677
all 988
imp 8679 89
= 1048 406
imp 8681 89
all 8682
imp 8683 89
= 147 952
imp 8685 89
all 8686
imp 8687 89
imp 5332 7964
imp 8688 8689
= 2034 17
imp 8691 89
all 8692
imp 8693 89
= 2034 5
imp 8695 89
all 8696
imp 8697 89
imp 108 8698
imp 8694 8699
all 8700
spec 125 70 2099
spec 8701 69 8702
spec 8690 112 8703
= 147 962
imp 8705 89
all 8706
imp 8707 89
imp 108 8708
imp 5357 8709
spec 5370 1 5386
spec 8710 5 8711
mp 5353 8712 5389
mp 204 8713 2099
mp 8684 8704 8714
imp 967 89
all 8716
imp 8717 89
imp 417 8718
imp 8719 89
imp 5393 8720
imp 8721 89
all 965
imp 8723 89
imp 8722 8724
= 894 569
imp 8726 89
imp 480 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
imp 298 8732
imp 8733 89
imp 1011 8734
imp 8735 89
all 8727
imp 8737 89
imp 8736 8738
all 8739
spec 1020 112 2099
spec 8740 17 8741
spec 8725 5 8742
mp 997 8743 2099
mp 8680 8715 8744
intro 8745
mp 1053 2099 8746
= 619 148
imp 8748 89
all 8749
imp 8750 89
= 1451 146
imp 8752 89
all 8753
imp 8754 89
imp 7964 1455
imp 8755 8756
spec 5917 70 5918
spec 8757 112 8758
* 112 168
+ 8760 1
= 8761 148
imp 8762 89
all 8763
imp 8764 89
= 619 8760
imp 8766 89
all 8767
imp 8768 89
* 127 356
= 1451 8770
imp 8771 89
all 8772
imp 8773 89
+ 8770 1
= 8775 5
imp 8776 89
all 8777
imp 8778 89
imp 8779 1455
imp 8774 8780
spec 5917 1038 5918
spec 8781 70 8782
* 127 6
= 1451 8784
imp 8785 89
all 8786
imp 8787 89
imp 8722 8788
imp 417 8789
= 5094 1038
imp 8791 89
all 8792
imp 8793 89
imp 8736 8794
imp 298 8795
all 8796
spec 1046 112 2099
spec 8797 17 8798
spec 8790 5 8799
mp 550 8800 2099
mp 997 8801 2099
mp 8769 8783 8802
= 8775 962
imp 8804 89
all 8805
imp 8806 89
imp 3350 8807
imp 5357 8808
spec 5370 6 5386
spec 8809 1 8810
mp 5353 8811 5389
mp 186 8812 8020
mp 8765 8803 8813
mp 8751 8759 8814
mp 1052 8815 2099
mp 5903 5904 8816
intro 8817
dne 8818
intro 8819
mp 1054 8747 8820
intro 8821
intro 8822
intro 8823
gen 8824
gen 8825
gen 8826
gen 8827
mp 1063 8678 8828
intro 8829
mp 1012 2099 2099
intro 8831
intro 8832
mp 1014 2099 8833
intro 8834
dne 8835
mp 298 8836 2099
+ 5 406
s 8838
+ 8839 1
= 8840 8760
imp 8841 89
all 8842
imp 8843 89
= 619 8839
imp 8845 89
all 8846
imp 8847 89
+ 17 952
s 8849
= 1451 8850
imp 8851 89
all 8852
imp 8853 89
+ 8850 1
= 8855 5
imp 8856 89
all 8857
imp 8858 89
imp 8859 1455
imp 8854 8860
+ 1 69
s 8862
spec 5917 8863 5918
spec 8861 1038 8864
= 356 8863
spec 4922 8863 4923
= 618 193
= 502 1
* 5 17
+ 1 8870
= 1 8838
= 8838 8
= 311 1185
spec 66 17 2099
spec 8874 5 8875
refl 8862
law 8877
subst 8873 69 8870 8876 8878
subst 8872 8862 8871 8879 8878
+ 8870 1
* 17 112
+ 8882 1
+ 1 8882
= 8883 8884
spec 15 8870 2099
spec 8885 1 8886
= 502 13
refl 894
law 8889
subst 8888 69 8870 8876 8890
subst 8869 8881 8871 8887 8891
subst 8869 8871 8862 8880 8892
= 1 502
subst 8894 894 112 2099 8890
subst 5501 894 8862 8893 8895
refl 356
law 8897
subst 8868 112 8862 8896 8898
mp 8866 8867 8899
mp 8848 8865 8900
+ 112 406
+ 8902 1
= 8903 8760
imp 8904 89
all 8905
imp 8906 89
= 8840 8902
imp 8908 89
all 8909
imp 8910 89
+ 127 952
= 8855 8912
imp 8913 89
all 8914
imp 8915 89
+ 8912 1
= 8917 5
imp 8918 89
all 8919
imp 8920 89
imp 8921 8859
imp 8916 8922
+ 112 1867
s 8924
+ 8925 1
= 8926 17
imp 8927 89
all 8928
imp 8929 89
= 8926 5
imp 8931 89
all 8932
imp 8933 89
imp 108 8934
imp 8930 8935
all 8936
+ 17 69
spec 125 8863 2099
spec 8937 8938 8939
spec 8923 1038 8940
= 986 406
imp 8942 89
all 8943
imp 8944 89
= 8855 7449
imp 8946 89
all 8947
imp 8948 89
imp 5332 8949
imp 5473 8950
+ 112 17
s 8952
+ 8953 1
= 8954 532
imp 8955 89
all 8956
imp 8957 89
imp 108 8958
imp 951 8959
all 8960
spec 1036 1 2099
spec 1035 17 8962
spec 8961 69 8963
spec 8951 69 8964
mp 480 8965 2099
spec 92 69 2099
mp 8945 8966 8967
mp 8911 8941 8968
= 8938 1038
= 8902 1
imp 8971 8921
spec 110 8938 2099
spec 8972 1038 8973
+ 8870 17
= 1 8760
= 8760 1
* 17 3188
* 112 7369
= 8979 1
+ 17 8870
spec 7398 8870 7399
+ 4545 69
+ 4369 406
= 8984 1
= 8902 113
refl 8938
law 8987
subst 8986 69 8870 8876 8988
+ 1 406
= 8984 8990
refl 8983
law 8992
subst 8991 4545 17 4554 8993
subst 8985 8938 8981 8989 8994
* 112 289
+ 4369 311
= 8996 8997
* 127 8
+ 962 5474
= 8999 9000
all 9001
spec 74 17 2099
spec 9002 51 9003
spec 8998 5 9004
subst 8980 8983 8981 8995 9005
subst 8980 8981 8975 8982 9006
= 8760 311
refl 1038
law 9009
subst 9008 6 3188 3230 9010
subst 8977 8978 8975 9007 9011
subst 8976 1038 8975 9012 9010
subst 8971 8981 8975 8982 8989
subst 8971 8975 1038 9013 9014
mp 8970 8974 9015
mp 8907 8969 9016
mp 8844 8901 9017
intro 9018
mp 895 2099 2099
intro 9020
intro 9021
mp 897 2099 9022
intro 9023
dne 9024
mp 895 9019 9025
intro 9026
mp 480 9027 3843
intro 9028
mp 898 9029 2099
mp 8769 2099 9030
intro 9031
gen 9032
mp 900 8837 9033
intro 9034
dne 9035
intro 9036
intro 9037
gen 9038
gen 9039
gen 9040
mp 1047 8830 9041
intro 9042
+ 618 17
+ 9044 1
= 9045 135
imp 9046 89
all 9047
imp 9048 89
= 1027 9044
imp 9050 89
all 9051
imp 9052 89
+ 7362 1
+ 620 112
= 9054 9055
imp 9056 89
all 9057
imp 9058 89
+ 9055 1
= 9060 5
imp 9061 89
all 9062
imp 9063 89
= 9054 5
imp 9065 89
all 9066
imp 9067 89
imp 9064 9068
imp 9059 9069
+ 1286 1
= 9071 17
imp 9072 89
all 9073
imp 9074 89
= 9071 5
imp 9076 89
all 9077
imp 9078 89
imp 108 9079
imp 9075 9080
all 9081
+ 356 5
s 135
spec 125 9084 2099
spec 9082 9083 9085
spec 9070 25 9086
= 9084 9083
= 1026 1
imp 9089 9068
spec 110 9084 2099
spec 9090 9083 9091
= 1 9044
s 128
= 619 9094
spec 11 112 2099
spec 9095 5 9096
refl 9083
law 9098
subst 9093 9083 9084 9097 9099
mp 9088 9092 9100
mp 9053 9087 9101
= 1451 127
imp 9103 89
all 9104
imp 9105 89
= 9060 7449
imp 9107 89
all 9108
imp 9109 89
imp 121 9110
imp 9106 9111
= 5094 252
imp 9113 89
all 9114
imp 9115 89
+ 846 17
+ 9117 1
= 9118 532
imp 9119 89
all 9120
imp 9121 89
imp 108 9122
imp 9116 9123
all 9124
= 1634 112
imp 9126 89
all 9127
imp 9128 89
+ 1633 17
+ 9130 1
= 9131 135
imp 9132 89
all 9133
imp 9134 89
imp 108 9135
imp 9129 9136
all 9137
all 9138
spec 144 356 2099
spec 9139 17 9140
spec 9125 5 9141
spec 9112 1 9142
mp 1025 9143 2099
mp 108 9144 2099
mp 9049 9102 9145
intro 9146
intro 9147
gen 9148
gen 9149
gen 9150
gen 9151
mp 1037 9043 9152
intro 9153
imp 922 89
all 9155
imp 928 2143
= 931 252
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
imp 436 9162
imp 9163 89
imp 298 9164
imp 9165 89
imp 9157 9166
imp 9167 89
imp 9168 89
all 9169
imp 9170 89
spec 946 17 2099
spec 9171 5 9172
spec 988 1 2099
= 4379 252
imp 9175 89
imp 961 9176
imp 9177 89
imp 9178 89
all 9179
imp 9180 89
imp 417 9181
imp 9182 89
imp 1396 9183
imp 9184 89
imp 1395 2143
+ 5474 5
= 9187 252
imp 9188 89
all 9189
imp 9190 89
imp 9191 89
imp 985 9192
imp 9193 89
imp 417 9194
imp 9195 89
imp 9186 9196
imp 9197 89
imp 9198 987
imp 9185 9199
= 4403 569
imp 9201 89
imp 2033 9202
imp 9203 89
imp 9204 89
all 9205
imp 9206 89
imp 1380 9207
imp 9208 89
imp 4402 9209
imp 9210 89
imp 1394 2183
= 3019 569
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
imp 961 9217
imp 9218 89
imp 1380 9219
imp 9220 89
imp 9212 9221
imp 9222 89
imp 9223 964
imp 9211 9224
all 9225
= 986 576
imp 9227 89
imp 985 9228
imp 9229 89
imp 9230 89
all 9231
imp 9232 89
imp 550 9233
imp 9234 89
imp 981 9235
imp 9236 89
imp 2229 8726
imp 9237 9238
all 9239
all 9240
spec 1009 112 2099
spec 9241 17 9242
spec 9226 5 9243
spec 9200 1 9244
mp 997 9245 2099
mp 922 9246 2099
mp 895 9174 9247
intro 9248
mp 8680 2099 9249
intro 9250
gen 9251
mp 9156 9173 9252
intro 9253
dne 9254
intro 9255
gen 9256
gen 9257
gen 9258
mp 1021 9154 9259
intro 9260
imp 9198 990
imp 9185 9262
imp 417 9263
imp 9223 967
imp 9211 9265
imp 1380 9266
all 9267
imp 2229 8729
imp 9237 9269
imp 550 9270
all 9271
all 9272
spec 1003 112 2099
spec 9273 17 9274
spec 9268 5 9275
spec 9264 1 9276
mp 550 9277 4172
mp 997 9278 2099
mp 922 9279 2099
mp 897 9280 9022
intro 9281
dne 9282
mp 895 2099 9283
intro 9284
spec 3 1 2099
= 406 1
* 0 5
spec 49 5 2099
* 1 17
= 406 9290
refl 69
law 9292
subst 9291 17 0 2099 9293
subst 9287 9288 0 9289 9294
subst 8888 69 0 9295 8890
subst 8869 2 1 9286 9296
subst 8869 1 112 5628 9297
mp 895 2099 9298
intro 9299
mp 4149 9285 9300
intro 9301
dne 9302
intro 9303
intro 9304
gen 9305
gen 9306
gen 9307
gen 9308
mp 1010 9261 9309
intro 9310
mp 550 4155 2099
= 502 127
imp 9313 89
imp 5473 9314
imp 9315 89
= 2251 569
imp 9317 89
imp 2033 9318
imp 9319 89
imp 2046 89
imp 2288 9321
imp 5500 5530
imp 4203 9323
spec 4232 1 4287
spec 9324 17 9325
mp 4194 9326 2099
mp 5484 9327 2099
mp 2046 2099 2099
intro 9329
intro 9330
mp 9322 9328 9331
intro 9332
dne 9333
subst 9320 5 17 9334 2099
intro 9335
mp 5484 9336 5547
mp 957 2099 9337
intro 9338
gen 9339
mp 5478 2099 9340
intro 9341
dne 9342
intro 9343
mp 5479 9344 5561
intro 9345
mp 5473 9346 5569
intro 9347
mp 417 5581 2099
mp 5482 9348 9349
intro 9350
mp 987 9351 4316
intro 9352
mp 985 9353 4324
intro 9354
mp 990 9355 2099
mp 9316 2099 9356
intro 9357
gen 9358
mp 992 9312 9359
intro 9360
dne 9361
intro 9362
intro 9363
intro 9364
gen 9365
gen 9366
gen 9367
gen 9368
mp 1004 9311 9369
intro 9370
= 252 193
imp 9372 89
all 9373
spec 395 127 2099
= 289 356
imp 9376 89
all 9377
imp 9378 89
= 289 618
imp 9380 89
all 9381
imp 9382 89
imp 1518 302
imp 9383 9384
spec 2842 168 2843
spec 9385 127 9386
spec 3832 17 3833
mp 4160 9388 4165
mp 9379 9387 9389
intro 5545
intro 9391
mp 956 2099 9392
intro 9393
dne 9394
mp 951 9390 9395
mp 1380 9375 9396
= 127 17
imp 968 89
imp 9398 9399
imp 9400 89
= 619 6
imp 9402 89
all 9403
imp 9404 89
* 193 127
+ 9406 112
= 9407 569
imp 9408 89
imp 9405 9409
imp 9410 89
* 193 17
+ 9412 5
= 9413 569
imp 9414 89
imp 173 9415
imp 9416 89
= 113 252
imp 9418 89
all 9419
imp 9420 89
= 3409 5
imp 9422 89
all 9423
imp 9424 89
imp 1493 2371
imp 9425 9426
spec 214 127 2099
spec 9427 17 9428
= 722 168
imp 9430 89
all 9431
imp 9432 89
* 6 112
+ 9434 17
= 9435 576
+ 58 127
= 9437 576
imp 9438 421
imp 9436 9439
imp 9433 9440
= 619 356
imp 9442 89
all 9443
imp 9444 89
* 168 5
+ 9446 112
= 9447 747
* 168 1
+ 9449 252
= 9450 747
imp 9451 204
imp 9448 9452
imp 9445 9453
all 9454
= 1451 618
imp 9456 89
all 9457
imp 9458 89
+ 5214 127
= 9460 780
= 644 780
imp 9462 204
imp 9461 9463
imp 9459 9464
all 9465
all 9466
= 626 1407
= 629 1407
imp 9469 204
imp 9468 9470
imp 624 9471
all 9472
all 9473
all 9474
= 626 1459
= 629 1459
imp 9477 204
imp 9476 9478
imp 624 9479
all 9480
all 9481
all 9482
all 9483
spec 638 569 2099
spec 9484 1 9485
spec 9475 5 9486
spec 9467 112 9487
spec 9455 17 9488
spec 9441 127 9489
mp 173 9490 2099
mp 9414 9491 2099
mp 9408 9492 2099
mp 6253 9429 9493
= 1451 168
imp 9495 89
all 9496
imp 9497 89
* 6 252
+ 9499 127
= 9500 576
+ 58 17
= 9502 576
imp 9503 1493
imp 9501 9504
imp 9498 9505
= 5094 356
imp 9507 89
all 9508
imp 9509 89
+ 9446 252
= 9511 747
+ 9449 112
= 9513 747
imp 9514 204
imp 9512 9515
imp 9510 9516
all 9517
= 1634 618
imp 9519 89
all 9520
imp 9521 89
+ 5214 569
= 9523 780
imp 9524 9463
imp 9522 9525
all 9526
all 9527
spec 9475 112 9486
spec 9528 5 9529
spec 9518 127 9530
spec 9506 17 9531
mp 9405 9532 2099
mp 9408 9533 2099
mp 9414 9534 2099
mp 9421 9494 9535
mp 9398 2099 9536
+ 9406 5
= 9407 9538
+ 1 127
= 9540 42
imp 9541 9398
= 7377 13
imp 9543 4226
all 9544
spec 46 112 2099
spec 9545 5 9546
spec 9542 9406 9547
= 9500 1
= 576 1
= 9435 9502
subst 2183 127 17 9536 2620
refl 9413
law 9553
subst 9551 17 127 9552 9554
= 1 9435
subst 9556 9413 569 2099 9554
subst 9550 9413 9538 9555 9557
subst 9549 569 9538 9558 2099
mp 9539 9548 9559
mp 968 9537 9560
intro 9561
intro 9562
mp 9414 2099 2099
intro 9564
intro 9565
mp 9416 2099 9566
intro 9567
dne 9568
mp 9414 9563 9569
intro 9570
mp 173 2099 2099
intro 9572
intro 9573
mp 9416 2099 9574
intro 9575
dne 9576
mp 173 9571 9577
intro 9578
+ 1185 17
= 9580 576
imp 9581 89
imp 3350 9582
imp 9583 89
subst 9584 252 193 2099 2099
mp 9417 9579 9585
intro 9586
mp 9408 2099 2099
intro 9588
intro 9589
mp 9410 2099 9590
intro 9591
dne 9592
mp 9408 9587 9593
intro 9594
mp 9405 2099 2099
intro 9596
intro 9597
mp 9410 2099 9598
intro 9599
dne 9600
mp 9405 9595 9601
intro 9602
+ 3183 127
= 9604 576
imp 9605 89
imp 1455 9606
imp 9607 89
subst 9608 252 193 2099 2099
mp 9411 9603 9609
mp 9401 2099 9610
intro 9611
gen 9612
mp 9374 9397 9613
intro 9614
dne 9615
intro 9616
intro 9617
gen 9618
gen 9619
gen 9620
gen 9621
gen 9622
gen 9623
mp 980 9371 9624
intro 9625
imp 5073 89
all 9627
imp 9628 89
imp 9629 89
all 9630
imp 9631 89
imp 302 9632
spec 906 5 2099
spec 9633 1 9634
mp 302 9635 7981
imp 9156 89
imp 9198 89
all 9638
imp 9639 89
spec 9638 1 2099
imp 990 9198
imp 967 9223
all 9643
imp 8729 2229
all 9645
all 9646
spec 926 112 2099
spec 9647 17 9648
spec 9644 5 9649
spec 9642 1 9650
mp 898 9651 2099
mp 922 9641 9652
intro 9653
mp 9640 2099 9654
intro 9655
gen 9656
mp 900 2099 9657
intro 9658
dne 9659
mp 9637 2099 9660
intro 9661
gen 9662
mp 903 9636 9663
intro 9664
dne 9665
mp 945 2099 9666
intro 9667
imp 191 4940
+ 59 17
= 9670 17
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
imp 186 9675
imp 9676 89
imp 302 9677
imp 9678 89
imp 9669 9679
imp 9680 89
spec 943 5 2099
intro 7291
mp 9669 2099 9683
mp 302 6578 2099
mp 3819 9685 5444
intro 9686
dne 9687
intro 9688
mp 9678 9684 9689
intro 9690
mp 9681 9682 9691
intro 9692
mp 945 2099 9693
intro 9694
mp 192 9668 9695
intro 9696
dne 9697
gen 9698
gen 9699
mp 947 9626 9700
intro 9701
mp 910 2099 3852
mp 480 2099 3843
spec 913 5 2099
mp 895 9705 9025
intro 9706
mp 915 9704 9707
intro 9708
intro 9709
mp 919 9703 9710
intro 9711
intro 9712
gen 9713
gen 9714
gen 9715
gen 9716
mp 927 9702 9717
intro 9718
spec 395 1 2099
mp 302 9720 2099
imp 1779 89
all 9722
imp 9723 89
= 894 252
imp 9725 89
imp 480 9726
imp 9727 89
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
all 9732
imp 9733 89
subst 929 5 193 2099 7291
= 7 168
imp 9736 89
all 9737
imp 9738 89
+ 9449 5
= 9740 127
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
imp 9739 9745
imp 9746 89
imp 9747 89
all 9748
spec 373 1 2099
spec 372 17 9750
= 7 618
imp 9752 89
all 9753
imp 9754 89
+ 5214 1
= 9756 252
imp 9757 89
imp 9755 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
imp 9763 89
all 9764
imp 9765 89
= 7 620
imp 9767 89
all 9768
imp 9769 89
+ 625 1
= 9771 569
imp 9772 89
imp 9770 9773
imp 9774 89
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
all 9779
imp 9780 89
spec 9779 1 2099
imp 643 9742
imp 9783 89
spec 9761 5 2099
mp 643 2099 2099
mp 9741 9786 2099
intro 9787
mp 9784 9785 9788
intro 9789
mp 9763 9782 9790
intro 9791
mp 9781 2099 9792
intro 9793
gen 9794
mp 9743 2099 9795
intro 9796
dne 9797
intro 9798
mp 9744 2099 2099
intro 9800
intro 9801
mp 9746 2099 9802
intro 9803
dne 9804
mp 9744 9799 9805
intro 9806
mp 9739 2099 2099
intro 9808
intro 9809
mp 9746 2099 9810
intro 9811
dne 9812
mp 9739 9807 9813
intro 9814
mp 9747 9815 2099
mp 9766 2099 9816
intro 9817
gen 9818
mp 9749 9751 9819
intro 9820
dne 9821
subst 9734 193 5 9735 9822
mp 9724 2099 9823
intro 9824
gen 9825
mp 196 9721 9826
intro 9827
dne 9828
intro 9829
gen 9830
gen 9831
mp 907 9719 9832
intro 9833
imp 1134 89
all 9835
imp 9836 89
imp 891 9837
all 9838
imp 1106 89
all 9840
imp 9841 89
ind 891
spec 9840 51 2099
spec 287 1 2099
mp 287 9844 9845
intro 9846
mp 9842 9843 9847
imp 1824 89
all 9849
imp 9850 89
spec 9849 9290 2099
s 3604
+ 9853 1
= 9854 1799
imp 9855 89
all 9856
imp 9857 89
+ 1804 3604
= 17 9859
imp 9860 89
all 9861
imp 9862 89
imp 9863 89
imp 9858 9864
imp 9865 89
imp 9866 89
imp 1796 9867
imp 9868 89
imp 9869 89
imp 232 9870
imp 9871 89
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
all 9876
imp 9877 89
imp 1184 9878
= 4064 859
imp 9880 89
all 9881
imp 9882 89
+ 864 4062
= 17 9884
imp 9885 89
all 9886
imp 9887 89
imp 9888 89
imp 9883 9889
imp 9890 89
imp 9891 89
imp 6942 9892
imp 9893 89
imp 9894 89
imp 232 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
imp 1273 9903
all 9904
spec 887 17 2099
spec 9905 5 9906
spec 9879 1 9907
mp 845 9908 2099
mp 884 9852 9909
intro 9910
mp 9851 2099 9911
intro 9912
gen 9913
mp 890 2099 9914
intro 9915
dne 9916
intro 9917
gen 9918
mp 9839 9848 9919
gen 9920
mp 893 9834 9921
intro 9922
* 252 576
s 9924
+ 9925 1
= 9926 3903
imp 9927 89
all 9928
imp 9929 89
+ 3908 9924
= 17 9931
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
imp 9930 9936
imp 9937 89
imp 9938 89
imp 3900 9939
imp 9940 89
imp 9941 89
imp 232 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
= 7 438
imp 9951 89
all 9952
imp 9953 89
* 1 438
+ 9955 5
= 569 9956
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
imp 9954 9961
imp 9962 89
imp 9963 251
imp 3897 9964
all 9965
all 9966
imp 9967 89
imp 9938 9968
imp 9969 89
imp 9970 89
all 9971
imp 9972 89
imp 9973 89
all 9974
imp 585 251
imp 3958 9976
all 9977
all 9978
imp 9979 89
imp 4001 9980
imp 9981 89
imp 9982 89
all 9983
imp 9984 89
imp 9985 89
all 9986
imp 9987 89
= 780 749
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
imp 746 9993
imp 9994 89
imp 9995 251
imp 740 9996
all 9997
all 9998
imp 9999 89
imp 736 10000
imp 10001 89
imp 10002 89
all 10003
imp 10004 89
imp 10005 89
all 10006
imp 10007 89
all 10008
all 10009
spec 772 5 2099
spec 10010 1 10011
spec 770 356 10012
spec 9988 3580 10013
* 569 747
s 10015
+ 10016 1
= 10017 3964
imp 10018 89
all 10019
imp 10020 89
+ 3969 10015
= 17 10022
imp 10023 89
all 10024
imp 10025 89
imp 10026 89
imp 10021 10027
imp 10028 89
imp 10029 89
imp 3961 10030
imp 10031 89
imp 10032 89
imp 232 10033
imp 10034 89
imp 10035 89
all 10036
imp 10037 89
imp 10038 89
all 10039
imp 10040 89
= 169 2403
imp 10042 89
all 10043
imp 10044 89
imp 10045 1475
all 10046
all 10047
* 576 780
s 10049
+ 10050 1
s 1605
* 10052 5
s 10053
= 10051 10054
imp 10055 89
all 10056
imp 10057 89
* 1 10054
+ 10059 10049
= 17 10060
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
imp 10058 10065
imp 10066 89
imp 10067 89
imp 10048 10068
imp 10069 89
imp 10070 89
imp 232 10071
imp 10072 89
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
all 10077
imp 10078 89
= 112 225
imp 10080 89
all 10081
imp 10082 89
imp 10083 89
imp 223 10084
imp 10085 89
= 252 1415
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
imp 1414 10091
imp 10092 89
imp 8128 10093
imp 3958 10094
all 10095
all 10096
= 112 10022
imp 10098 89
all 10099
imp 10100 89
imp 10101 89
imp 10021 10102
imp 10103 89
imp 10104 89
imp 10097 10105
imp 10106 89
imp 10107 89
imp 10086 10108
imp 10109 89
imp 10110 89
all 10111
imp 10112 89
spec 10077 5 2099
spec 10111 1 2099
= 217 8576
imp 10116 89
all 10117
imp 10118 89
+ 8581 51
= 127 10120
imp 10121 89
all 10122
imp 10123 89
imp 10124 89
imp 10119 10125
imp 10126 89
= 289 846
imp 10128 89
all 10129
imp 10130 89
= 289 1633
imp 10132 89
all 10133
imp 10134 89
* 51 127
s 10136
= 7 10137
imp 10138 89
all 10139
imp 10140 89
* 1 10137
+ 10142 5
= 252 10143
imp 10144 89
all 10145
imp 10146 89
imp 10147 89
imp 10141 10148
imp 10149 89
imp 10150 8572
imp 10135 10151
spec 9966 0 2099
spec 10152 51 10153
spec 293 252 2099
mp 10131 10154 10155
mp 10127 10156 2099
mp 232 2099 10157
= 5 576
imp 10159 89
* 256 252
s 10161
= 1246 10162
imp 10163 89
all 10164
imp 10165 89
* 1 10162
+ 10167 1244
= 569 10168
imp 10169 89
all 10170
imp 10171 89
imp 10172 89
imp 10166 10173
imp 10174 89
+ 256 1
= 10176 1605
imp 10177 89
all 10178
imp 10179 89
+ 8249 1
= 10181 1923
imp 10182 89
all 10183
imp 10184 89
* 8249 569
s 10186
= 7 10187
imp 10188 89
all 10189
imp 10190 89
* 1 10187
+ 10192 5
= 576 10193
imp 10194 89
all 10195
imp 10196 89
imp 10197 89
imp 10191 10198
imp 10199 89
* 8249 127
s 10201
= 7 10202
imp 10203 89
all 10204
imp 10205 89
* 1 10202
+ 10207 5
= 252 10208
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
imp 10206 10213
imp 10214 89
imp 10200 10215
imp 10185 10216
* 1 747
imp 756 9963
imp 10045 10219
all 10220
spec 10221 6 2099
spec 10217 10218 10222
= 10181 6
imp 10224 89
all 10225
imp 10226 89
imp 3350 10227
spec 175 6 2099
spec 10228 576 10229
mp 1324 10230 2099
mp 10180 10223 10231
* 356 569
s 10233
= 7 10234
imp 10235 89
all 10236
imp 10237 89
* 1 10234
+ 10239 5
= 576 10240
imp 10241 89
all 10242
imp 10243 89
imp 10244 89
imp 10238 10245
imp 10246 89
= 1410 10187
imp 10248 89
all 10249
imp 10250 89
+ 10192 1408
= 576 10252
imp 10253 89
all 10254
imp 10255 89
imp 10256 89
imp 10251 10257
imp 10258 89
imp 10247 10259
imp 4256 10260
* 256 576
s 10262
= 1462 10263
imp 10264 89
all 10265
imp 10266 89
* 1 10263
+ 10268 1460
= 747 10269
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
imp 10267 10274
imp 10275 89
imp 756 10276
imp 1584 10277
all 10278
spec 10279 5 2099
spec 10261 1 10280
mp 1324 10281 2099
all 10221
imp 1955 790
all 10284
all 10285
= 722 1923
imp 10287 89
all 10288
imp 10289 89
imp 681 10247
imp 10290 10291
imp 10286 10292
* 168 780
s 10294
= 7 10295
imp 10296 89
all 10297
imp 10298 89
* 1 10295
+ 10300 5
= 1407 10301
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
imp 10299 10306
imp 10307 89
imp 10308 756
imp 2435 10309
all 10310
all 10311
imp 9963 756
imp 10045 10313
imp 10312 10314
all 10315
* 168 1407
s 10317
= 7 10318
imp 10319 89
all 10320
imp 10321 89
* 1 10318
+ 10323 5
= 1459 10324
imp 10325 89
all 10326
imp 10327 89
imp 10328 89
imp 10322 10329
imp 10330 89
imp 10331 789
imp 568 10332
all 10333
all 10334
imp 585 789
imp 797 10336
imp 10335 10337
all 10338
all 10339
* 168 1459
s 10341
= 7 10342
imp 10343 89
all 10344
imp 10345 89
* 1 10342
+ 10347 5
= 1585 10348
imp 10349 89
all 10350
imp 10351 89
imp 10352 89
imp 10346 10353
imp 10354 89
= 1407 578
imp 10356 89
all 10357
imp 10358 89
imp 10359 89
imp 575 10360
imp 10361 89
imp 10355 10362
imp 568 10363
all 10364
all 10365
= 747 700
imp 10367 89
all 10368
imp 10369 89
imp 10370 89
imp 698 10371
imp 10372 89
imp 10373 10308
imp 797 10374
imp 10366 10375
all 10376
all 10377
all 10378
* 168 1585
s 10380
= 7 10381
imp 10382 89
all 10383
imp 10384 89
* 1 10381
+ 10386 5
= 1642 10387
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
imp 10385 10392
imp 10393 89
imp 10394 585
imp 568 10395
all 10396
all 10397
imp 804 10331
imp 797 10399
imp 10398 10400
all 10401
all 10402
all 10403
all 10404
= 1902 782
imp 10406 89
all 10407
imp 10408 89
imp 10409 89
imp 779 10410
imp 10411 89
imp 10412 585
imp 568 10413
all 10414
all 10415
= 1585 578
imp 10417 89
all 10418
imp 10419 89
imp 10420 89
imp 575 10421
imp 10422 89
imp 804 10423
imp 797 10424
imp 10416 10425
all 10426
all 10427
all 10428
all 10429
all 10430
spec 813 252 2099
spec 10431 127 10432
spec 10405 112 10433
spec 10379 17 10434
spec 10340 1633 10435
spec 10316 5 10436
spec 10293 1 10437
mp 10283 10438 2099
mp 3897 10439 2099
mp 251 10440 2099
mp 9963 10282 10441
mp 10175 10232 10442
intro 10443
= 25 747
imp 10445 89
all 10446
imp 10447 89
imp 970 3350
imp 121 10449
spec 210 5 2099
spec 10450 576 10451
= 722 6
imp 10453 89
all 10454
imp 10455 89
imp 10456 121
spec 325 5 2099
spec 10457 576 10458
mp 3897 10459 2099
mp 10448 10452 10460
mp 10160 10461 2099
mp 1324 10444 10462
mp 1258 2099 10463
intro 10464
* 17 1407
s 10466
+ 10467 1
s 6
* 10469 127
s 10470
= 10468 10471
imp 10472 89
all 10473
imp 10474 89
* 1 10471
+ 10476 10466
= 252 10477
imp 10478 89
all 10479
imp 10480 89
imp 10481 89
imp 10475 10482
imp 10483 89
subst 929 5 576 2099 7291
* 1959 127
s 10486
= 1410 10487
imp 10488 89
all 10489
imp 10490 89
* 1 10487
+ 10492 1408
= 252 10493
imp 10494 89
all 10495
imp 10496 89
imp 10497 89
imp 10491 10498
imp 10499 89
* 1605 112
s 10501
= 7 10502
imp 10503 89
all 10504
imp 10505 89
* 1 10502
+ 10507 5
= 127 10508
imp 10509 89
all 10510
imp 10511 89
imp 10512 89
imp 10506 10513
imp 10514 89
= 1634 10502
imp 10516 89
all 10517
imp 10518 89
+ 10507 576
= 127 10520
imp 10521 89
all 10522
imp 10523 89
imp 10524 89
imp 10519 10525
imp 10526 89
* 1923 127
s 10528
= 1922 10529
imp 10530 89
all 10531
imp 10532 89
* 1 10529
+ 10534 747
= 252 10535
imp 10536 89
all 10537
imp 10538 89
imp 10539 89
imp 10533 10540
imp 10541 89
= 7 10529
imp 10543 89
all 10544
imp 10545 89
+ 10534 5
= 252 10547
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
imp 10546 10552
imp 10553 89
imp 10554 9550
imp 10542 10555
* 2403 252
s 10557
= 169 10558
imp 10559 89
all 10560
imp 10561 89
* 1 10558
+ 10563 17
= 569 10564
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
imp 10562 10569
imp 10570 89
= 7 10558
imp 10572 89
all 10573
imp 10574 89
+ 10563 5
= 569 10576
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
imp 10575 10581
imp 10582 89
imp 10583 104
imp 10571 10584
all 10585
= 169 10234
imp 10587 89
all 10588
imp 10589 89
+ 10239 17
= 576 10591
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
imp 10590 10596
imp 10597 89
imp 10247 104
imp 10598 10599
all 10600
all 10601
= 747 519
imp 10603 89
all 10604
imp 10605 89
imp 10606 89
imp 517 10607
imp 10608 89
= 747 674
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
imp 673 10614
imp 10615 89
imp 10616 104
imp 10609 10617
all 10618
all 10619
all 10620
spec 687 112 2099
spec 10621 17 10622
spec 10602 576 10623
spec 10586 569 10624
spec 10556 1 10625
* 1605 252
s 10627
= 1634 10628
imp 10629 89
all 10630
imp 10631 89
* 1 10628
+ 10633 576
= 569 10634
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
imp 10632 10639
imp 10640 89
= 1922 1605
imp 10642 89
all 10643
imp 10644 89
= 2402 1923
imp 10646 89
all 10647
imp 10648 89
* 1923 569
s 10650
= 7 10651
imp 10652 89
all 10653
imp 10654 89
* 1 10651
+ 10656 5
= 576 10657
imp 10658 89
all 10659
imp 10660 89
imp 10661 89
imp 10655 10662
imp 10663 89
imp 10664 10554
imp 10649 10665
spec 10221 576 2099
spec 10666 569 10667
spec 92 1633 2099
mp 10645 10668 10669
mp 10641 10670 2099
mp 10527 10626 10671
= 169 482
imp 10673 89
all 10674
imp 10675 89
* 1 482
+ 10677 17
= 252 10678
imp 10679 89
all 10680
imp 10681 89
imp 10682 89
imp 10676 10683
imp 10684 89
subst 10685 5 576 2099 2099
mp 10515 10672 10686
subst 10500 569 1 10687 2099
subst 10484 576 5 10485 10688
mp 1258 2099 10689
intro 10690
mp 10160 10465 10691
intro 10692
dne 10693
intro 10694
intro 10695
gen 10696
gen 10697
mp 3900 2099 10698
mp 9938 10699 2099
intro 10700
mp 9941 10158 10701
intro 10702
mp 9944 10115 10703
intro 10704
mp 10113 10114 10705
intro 10706
intro 10707
mp 9967 2099 2099
intro 10709
intro 10710
mp 9969 2099 10711
intro 10712
dne 10713
mp 9967 10708 10714
intro 10715
mp 9938 2099 2099
intro 10717
intro 10718
mp 9969 2099 10719
intro 10720
dne 10721
mp 9938 10716 10722
intro 10723
mp 9970 10724 2099
mp 10079 2099 10725
intro 10726
gen 10727
mp 9972 2099 10728
intro 10729
dne 10730
mp 10041 2099 10731
intro 10732
gen 10733
mp 9975 10014 10734
intro 10735
dne 10736
intro 10737
mp 736 2099 2099
intro 10739
intro 10740
mp 835 2099 10741
intro 10742
dne 10743
mp 736 10738 10744
intro 10745
mp 833 2099 2099
intro 10747
intro 10748
mp 835 2099 10749
intro 10750
dne 10751
mp 833 10746 10752
intro 10753
mp 836 2099 2099
intro 10755
intro 10756
mp 838 2099 10757
intro 10758
dne 10759
mp 836 10754 10760
intro 10761
mp 838 2099 8523
intro 10763
dne 10764
mp 232 10762 10765
intro 10766
mp 839 10767 2099
mp 9950 2099 10768
intro 10769
gen 10770
mp 841 2099 10771
intro 10772
dne 10773
mp 3893 2099 10774
intro 10775
gen 10776
mp 844 2099 10777
intro 10778
dne 10779
intro 10780
gen 10781
gen 10782
gen 10783
mp 888 9923 10784
intro 10785
* 356 576
s 10787
= 7 10788
imp 10789 89
all 10790
imp 10791 89
* 1 10788
+ 10793 5
= 747 10794
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
imp 10792 10799
imp 10800 89
imp 10801 89
all 10802
imp 789 89
all 10804
imp 10805 89
= 1407 244
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
imp 242 10811
imp 10812 89
imp 10813 89
all 10814
imp 10815 89
all 10816
spec 393 569 2099
spec 10817 252 10818
spec 10806 5 10819
= 169 10788
imp 10821 89
all 10822
imp 10823 89
+ 10793 17
= 747 10825
imp 10826 89
all 10827
imp 10828 89
imp 10829 89
imp 10824 10830
imp 10831 89
* 618 747
s 10833
= 7 10834
imp 10835 89
all 10836
imp 10837 89
* 1 10834
+ 10839 5
= 780 10840
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
imp 10838 10845
imp 10846 89
* 618 569
s 10848
= 169 10849
imp 10850 89
all 10851
imp 10852 89
* 1 10849
+ 10854 17
= 576 10855
imp 10856 89
all 10857
imp 10858 89
imp 10859 89
imp 10853 10860
imp 10861 89
= 7 10849
imp 10863 89
all 10864
imp 10865 89
+ 10854 5
= 576 10867
imp 10868 89
all 10869
imp 10870 89
imp 10871 89
imp 10866 10872
imp 10873 89
imp 10874 104
imp 10862 10875
* 620 576
s 10877
= 169 10878
imp 10879 89
all 10880
imp 10881 89
* 1 10878
+ 10883 17
= 747 10884
imp 10885 89
all 10886
imp 10887 89
imp 10888 89
imp 10882 10889
imp 10890 89
= 7 10878
imp 10892 89
all 10893
imp 10894 89
+ 10883 5
= 747 10896
imp 10897 89
all 10898
imp 10899 89
imp 10900 89
imp 10895 10901
imp 10902 89
imp 10903 104
imp 10891 10904
all 10905
* 356 747
s 10907
= 169 10908
imp 10909 89
all 10910
imp 10911 89
* 1 10908
+ 10913 17
= 780 10914
imp 10915 89
all 10916
imp 10917 89
imp 10918 89
imp 10912 10919
imp 10920 89
= 7 10908
imp 10922 89
all 10923
imp 10924 89
+ 10913 5
= 780 10926
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
imp 10925 10931
imp 10932 89
imp 10933 104
imp 10921 10934
all 10935
all 10936
= 1407 519
imp 10938 89
all 10939
imp 10940 89
imp 10941 89
imp 517 10942
imp 10943 89
= 1407 674
imp 10945 89
all 10946
imp 10947 89
imp 10948 89
imp 673 10949
imp 10950 89
imp 10951 104
imp 10944 10952
all 10953
all 10954
all 10955
spec 687 252 2099
spec 10956 127 10957
spec 10937 17 10958
spec 10906 1 10959
spec 10876 5 10960
imp 10847 10874
imp 4585 10962
imp 740 10309
all 10964
spec 10965 17 2099
spec 10963 1 10966
mp 5467 10967 2099
mp 10801 10968 2099
mp 8248 10961 10969
mp 8411 10970 2099
subst 10847 1 5 10971 2099
mp 10832 2099 10972
intro 10973
gen 10974
mp 10803 10820 10975
intro 10976
dne 10977
intro 10978
intro 10979
intro 10980
gen 10981
gen 10982
gen 10983
gen 10984
gen 10985
gen 10986
gen 10987
mp 814 10786 10988
intro 10989
imp 421 341
imp 302 10991
all 10992
+ 252 17
+ 10994 1
= 10995 5
imp 10996 89
all 10997
imp 10998 89
imp 10999 89
imp 10993 11000
imp 11001 89
imp 11002 89
imp 302 11003
imp 11004 89
imp 11005 89
all 11006
+ 569 112
+ 11008 1
= 11009 5
imp 11010 89
all 11011
imp 11012 89
imp 11013 89
imp 344 11014
imp 11015 89
imp 11016 89
imp 302 11017
imp 11018 89
imp 11019 89
all 11020
imp 11021 89
spec 354 113 2099
spec 11022 5 11023
imp 789 251
imp 1138 11025
all 11026
all 11027
imp 11028 89
imp 1225 11029
imp 11030 89
imp 11031 89
all 11032
imp 11033 89
imp 11034 89
all 11035
imp 11036 89
imp 756 707
imp 740 11038
all 11039
all 11040
imp 11041 89
all 11042
imp 5656 341
imp 302 11044
all 11045
imp 789 707
imp 1138 11047
all 11048
all 11049
imp 11050 89
all 11051
imp 11052 89
imp 9425 11053
imp 11046 11054
imp 302 11055
imp 10308 707
imp 568 11057
all 11058
all 11059
imp 11060 89
all 11061
imp 11062 89
imp 4564 11063
imp 344 11064
imp 302 11065
all 11066
= 1459 578
imp 11068 89
all 11069
imp 11070 89
imp 11071 89
imp 575 11072
imp 11073 89
imp 11074 707
imp 568 11075
all 11076
all 11077
imp 11078 89
all 11079
imp 11080 89
imp 5089 11081
imp 344 11082
imp 302 11083
all 11084
all 11085
spec 720 127 2099
spec 11086 112 11087
spec 11067 17 11088
spec 11056 1 11089
mp 302 11090 2099
mp 10993 11091 2099
= 4567 10994
imp 11093 89
all 11094
imp 11095 89
= 3409 11008
imp 11097 89
all 11098
imp 11099 89
imp 11013 9425
imp 11100 11101
imp 108 4564
imp 5084 11103
all 11104
spec 125 127 2099
spec 11105 7449 11106
spec 11102 1 11107
= 7449 7449
spec 11094 5 2099
refl 7449
law 11111
mp 11109 11110 11112
intro 11113
mp 11096 11108 11114
mp 10999 11115 2099
mp 4575 11092 11116
imp 10308 251
imp 1324 11118
all 11119
all 11120
imp 11121 89
imp 1713 11122
imp 11123 89
imp 11124 89
all 11125
imp 11126 89
imp 11127 89
all 11128
imp 11129 89
* 620 112
s 11131
= 619 11132
imp 11133 89
all 11134
imp 11135 89
* 1 11132
+ 11137 127
= 5 11138
imp 11139 89
all 11140
imp 11141 89
imp 11142 89
imp 11136 11143
imp 11144 89
= 127 9956
imp 11146 89
all 11147
imp 11148 89
imp 11149 89
imp 9954 11150
imp 11151 89
= 112 9956
imp 11153 89
all 11154
imp 11155 89
imp 11156 89
imp 9954 11157
imp 11158 89
imp 11152 11159
imp 1138 11160
all 11161
all 11162
imp 11163 89
imp 11145 11164
imp 11165 89
imp 11166 89
all 11167
imp 5656 473
imp 302 11169
all 11170
imp 1493 554
imp 302 11172
all 11173
* 846 127
s 11175
= 169 11176
imp 11177 89
all 11178
imp 11179 89
* 1 11176
+ 11181 17
= 5 11182
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
imp 11180 11187
imp 11188 89
= 252 578
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
imp 575 11194
imp 11195 89
imp 11196 592
imp 1324 11197
all 11198
all 11199
imp 11200 89
imp 11189 11201
imp 11202 89
imp 11203 89
all 11204
imp 11205 89
imp 337 11206
imp 11174 11207
imp 550 11208
imp 337 425
imp 302 11210
all 11211
= 5 8404
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
imp 8403 11217
imp 11218 89
= 569 749
imp 11220 89
all 11221
imp 11222 89
imp 11223 89
imp 746 11224
imp 11225 89
= 112 749
imp 11227 89
all 11228
imp 11229 89
imp 11230 89
imp 746 11231
imp 11232 89
imp 11226 11233
imp 568 11234
all 11235
all 11236
imp 11237 89
imp 11219 11238
imp 11239 89
imp 11240 89
all 11241
imp 11242 89
imp 421 11243
imp 11212 11244
imp 417 11245
all 11246
spec 608 1 2099
spec 607 5 11248
spec 11247 112 11249
spec 11209 17 11250
mp 298 11251 2099
mp 11171 11252 2099
= 11009 17
imp 11254 89
all 11255
imp 11256 89
= 113 11008
imp 11258 89
all 11259
imp 11260 89
+ 576 127
= 128 11262
imp 11263 89
all 11264
imp 11265 89
+ 11262 1
= 11267 5
imp 11268 89
all 11269
imp 11270 89
imp 11271 692
imp 11266 11272
spec 4578 10994 4579
spec 11273 5 11274
+ 17 252
= 11276 10994
spec 11259 252 2099
spec 7398 252 7399
mp 11277 11278 11279
intro 11280
mp 11261 11275 11281
mp 11257 11282 2099
mp 117 11253 11283
imp 10331 251
imp 4460 11285
all 11286
all 11287
imp 11288 89
imp 6265 11289
imp 11290 89
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
all 11295
imp 11296 89
spec 11295 1 2099
imp 789 11159
imp 1138 11299
all 11300
all 11301
imp 11302 89
imp 11145 11303
imp 11304 89
spec 11125 17 2099
mp 11145 2099 2099
= 252 10240
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
imp 10238 11312
imp 11313 89
= 127 10240
imp 11315 89
all 11316
imp 11317 89
imp 11318 89
imp 10238 11319
imp 11320 89
imp 11314 11321
imp 4236 11322
= 252 749
imp 11324 89
all 11325
imp 11326 89
imp 11327 89
imp 746 11328
imp 11329 89
imp 11226 11330
imp 4460 11331
all 11332
spec 11333 5 2099
spec 11323 1 11334
mp 1138 11335 2099
* 356 780
s 11337
= 7 11338
imp 11339 89
all 11340
imp 11341 89
* 1 11338
+ 11343 5
= 1407 11344
imp 11345 89
all 11346
imp 11347 89
imp 11348 89
imp 11342 11349
imp 11350 89
imp 11351 11314
imp 4236 11352
imp 10331 11226
imp 4460 11354
all 11355
spec 11356 5 2099
spec 11353 1 11357
mp 1138 11358 2099
mp 789 11359 2099
mp 11152 11336 11360
intro 11361
intro 11362
gen 11363
gen 11364
mp 11302 11307 11365
intro 11366
mp 11305 11306 11367
intro 11368
mp 11127 11298 11369
intro 11370
intro 11371
mp 11163 2099 2099
intro 11373
intro 11374
mp 11165 2099 11375
intro 11376
dne 11377
mp 11163 11372 11378
intro 11379
intro 11307
intro 11381
mp 11165 2099 11382
intro 11383
dne 11384
mp 11145 11380 11385
intro 11386
mp 11166 11387 2099
mp 11297 2099 11388
intro 11389
gen 11390
mp 11168 11284 11391
intro 11392
dne 11393
mp 11130 2099 11394
intro 11395
gen 11396
mp 11043 11117 11397
intro 11398
dne 11399
intro 11400
mp 10999 2099 2099
intro 11402
intro 11403
mp 11001 2099 11404
intro 11405
dne 11406
mp 10999 11401 11407
intro 11408
mp 10993 2099 2099
intro 11410
intro 11411
mp 11001 2099 11412
intro 11413
dne 11414
mp 10993 11409 11415
intro 11416
mp 11002 2099 2099
intro 11418
intro 11419
mp 11004 2099 11420
intro 11421
dne 11422
mp 11002 11417 11423
intro 11424
mp 302 2099 2099
intro 11426
intro 11427
mp 11004 2099 11428
intro 11429
dne 11430
mp 302 11425 11431
intro 11432
mp 11005 11433 2099
mp 11037 2099 11434
intro 11435
gen 11436
mp 11007 11024 11437
intro 11438
dne 11439
gen 11440
gen 11441
gen 11442
gen 11443
mp 773 10990 11444
intro 11445
imp 756 11159
imp 5473 11447
all 11448
all 11449
imp 11450 89
all 11451
imp 11452 89
imp 337 11453
all 11454
= 25 17
imp 11456 89
all 11457
imp 11458 89
spec 11454 5 2099
spec 92 5 2099
mp 11459 11460 11461
intro 11462
= 169 618
imp 11464 89
all 11465
imp 11466 89
imp 11467 11447
all 11468
all 11469
imp 11470 89
all 11471
imp 11472 89
imp 480 11473
imp 11454 11474
all 11475
= 2 17
imp 11477 89
all 11478
imp 11479 89
imp 236 708
all 11481
all 11482
imp 11483 89
all 11484
imp 11485 89
imp 11480 11486
ind 11454
= 0 244
imp 11489 89
all 11490
imp 11491 89
imp 11492 89
imp 242 11493
imp 11494 89
imp 9963 11495
imp 236 11496
all 11497
all 11498
spec 11484 0 2099
= 722 0
imp 11501 89
all 11502
imp 11503 89
imp 97 3350
imp 11504 11505
spec 5673 0 5674
spec 11506 5 11507
mp 236 11508 2099
mp 11480 11509 6457
mp 5663 5664 11510
intro 11511
dne 11512
intro 11513
intro 11514
gen 11515
gen 11516
mp 11499 11500 11517
intro 11518
intro 11519
mp 11487 11488 11520
mp 337 2099 2099
= 169 620
imp 11523 89
all 11524
imp 11525 89
imp 789 592
imp 11526 11527
all 11528
all 11529
imp 11530 89
all 11531
imp 11532 89
imp 10247 89
all 11534
imp 756 89
all 11536
imp 11537 89
= 780 244
imp 11539 89
all 11540
imp 11541 89
imp 11542 89
imp 242 11543
imp 11544 89
imp 11545 89
all 11546
imp 11547 89
all 11548
spec 393 252 2099
spec 11549 127 11550
spec 11538 5 11551
imp 10308 11233
imp 850 11553
all 11554
all 11555
imp 11556 89
all 11557
imp 11558 89
* 618 252
s 11560
= 169 11561
imp 11562 89
all 11563
imp 11564 89
* 1 11561
+ 11566 17
= 5 11567
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
imp 11565 11572
imp 11573 89
imp 11330 11233
imp 740 11575
all 11576
all 11577
imp 11578 89
imp 11574 11579
imp 11580 89
imp 11581 89
all 11582
= 59 569
imp 11584 89
all 11585
imp 11586 89
imp 5656 11587
imp 302 11588
all 11589
* 620 569
s 11591
= 169 11592
imp 11593 89
all 11594
imp 11595 89
* 1 11592
+ 11597 17
= 5 11598
imp 11599 89
all 11600
imp 11601 89
imp 11602 89
imp 11596 11603
imp 11604 89
= 569 782
imp 11606 89
all 11607
imp 11608 89
imp 11609 89
imp 779 11610
imp 11611 89
= 112 782
imp 11613 89
all 11614
imp 11615 89
imp 11616 89
imp 779 11617
imp 11618 89
imp 11612 11619
imp 1138 11620
all 11621
all 11622
imp 11623 89
imp 11605 11624
imp 11625 89
imp 11626 89
all 11627
imp 11628 89
imp 5656 11629
imp 11590 11630
imp 1380 11631
= 59 576
imp 11633 89
all 11634
imp 11635 89
imp 337 11636
imp 302 11637
all 11638
= 5 10825
imp 11640 89
all 11641
imp 11642 89
imp 11643 89
imp 10824 11644
imp 11645 89
= 576 10301
imp 11647 89
all 11648
imp 11649 89
imp 11650 89
imp 10299 11651
imp 11652 89
= 112 10301
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
imp 10299 11658
imp 11659 89
imp 11653 11660
imp 568 11661
all 11662
all 11663
imp 11664 89
imp 11646 11665
imp 11666 89
imp 11667 89
all 11668
imp 11669 89
imp 1493 11670
imp 11639 11671
imp 2015 11672
all 11673
= 747 578
imp 11675 89
all 11676
imp 11677 89
imp 11678 89
imp 575 11679
imp 11680 89
imp 11681 592
imp 568 11682
all 11683
all 11684
imp 11685 89
imp 564 11686
imp 11687 89
imp 11688 89
all 11689
imp 11690 89
imp 337 11691
imp 557 11692
imp 550 11693
all 11694
all 11695
spec 608 5 2099
spec 11696 112 11697
spec 11674 17 11698
spec 11632 1 11699
mp 417 11700 2099
imp 4685 11587
imp 302 11702
spec 11703 1 2099
mp 302 11704 2099
= 128 569
imp 11706 89
all 11707
imp 11708 89
= 25 252
imp 11710 89
all 11711
imp 11712 89
imp 4575 108
imp 11713 11714
spec 125 1 2099
spec 124 112 11716
spec 11715 252 11717
mp 421 11718 2099
mp 11709 11719 2099
mp 1493 11705 11720
intro 11721
intro 11722
gen 11723
mp 428 11701 11724
= 3484 127
imp 11726 89
all 11727
imp 11728 89
imp 5089 108
imp 10448 11730
spec 124 569 11716
spec 11731 112 11732
* 618 576
s 11734
= 7 11735
imp 11736 89
all 11737
imp 11738 89
* 1 11735
+ 11740 5
= 747 11741
imp 11742 89
all 11743
imp 11744 89
imp 11745 89
imp 11739 11746
imp 11747 89
imp 11748 1676
imp 789 4656
all 11750
imp 10813 4746
all 11752
all 11753
spec 613 569 2099
spec 11754 252 11755
spec 11751 17 11756
spec 11749 1 11757
mp 10247 11758 2099
mp 4685 11733 11759
mp 11729 11760 2099
mp 421 11725 11761
imp 10331 11619
imp 1793 11763
all 11764
all 11765
imp 11766 89
all 11767
imp 11768 89
spec 11767 1 2099
imp 2160 89
= 722 576
imp 11772 89
all 11773
imp 11774 89
= 569 10926
imp 11776 89
all 11777
imp 11778 89
imp 11779 89
imp 10925 11780
imp 11781 89
= 127 10926
imp 11783 89
all 11784
imp 11785 89
imp 11786 89
imp 10925 11787
imp 11788 89
imp 11782 11789
imp 11775 11790
= 252 10301
imp 11792 89
all 11793
imp 11794 89
imp 11795 89
imp 10299 11796
imp 11797 89
imp 11653 11798
imp 1324 11799
all 11800
spec 11801 5 2099
spec 11791 1 11802
mp 740 11803 2099
* 356 1407
s 11805
= 7 11806
imp 11807 89
all 11808
imp 11809 89
* 1 11806
+ 11811 5
= 1459 11812
imp 11813 89
all 11814
imp 11815 89
imp 11816 89
imp 11810 11817
imp 11818 89
imp 11819 11782
imp 11775 11820
imp 10355 11653
imp 1324 11822
all 11823
spec 11824 5 2099
spec 11821 1 11825
mp 740 11826 2099
mp 10308 11827 2099
mp 11330 11804 11828
intro 11829
= 25 569
imp 11831 89
all 11832
imp 11833 89
spec 10450 252 10451
spec 10457 252 10458
mp 850 11836 2099
mp 11834 11835 11837
mp 11771 11838 2099
mp 740 11830 11839
mp 11233 2099 11840
intro 11841
* 6 747
s 11843
= 169 11844
imp 11845 89
all 11846
imp 11847 89
* 1 11844
+ 11849 17
= 127 11850
imp 11851 89
all 11852
imp 11853 89
imp 11854 89
imp 11848 11855
imp 11856 89
subst 929 5 252 2099 7291
* 846 780
s 11859
= 7 11860
imp 11861 89
all 11862
imp 11863 89
* 1 11860
+ 11865 5
= 1407 11866
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
imp 11864 11871
imp 11872 89
* 1633 747
s 11874
= 7 11875
imp 11876 89
all 11877
imp 11878 89
* 1 11875
+ 11880 5
= 127 11881
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
imp 11879 11886
imp 11887 89
= 619 11860
imp 11889 89
all 11890
imp 11891 89
+ 11865 127
= 1407 11893
imp 11894 89
all 11895
imp 11896 89
imp 11897 89
imp 11892 11898
imp 11899 89
* 1633 1407
s 11901
= 1451 11902
imp 11903 89
all 11904
imp 11905 89
* 1 11902
+ 11907 252
= 1459 11908
imp 11909 89
all 11910
imp 11911 89
imp 11912 89
imp 11906 11913
imp 11914 89
= 7 11902
imp 11916 89
all 11917
imp 11918 89
+ 11907 5
= 1459 11920
imp 11921 89
all 11922
imp 11923 89
imp 11924 89
imp 11919 11925
imp 11926 89
imp 11927 5501
imp 11915 11928
* 1605 1459
s 11930
= 169 11931
imp 11932 89
all 11933
imp 11934 89
* 1 11931
+ 11936 17
= 1585 11937
imp 11938 89
all 11939
imp 11940 89
imp 11941 89
imp 11935 11942
imp 11943 89
= 7 11931
imp 11945 89
all 11946
imp 11947 89
+ 11936 5
= 1585 11949
imp 11950 89
all 11951
imp 11952 89
imp 11953 89
imp 11948 11954
imp 11955 89
imp 11956 104
imp 11944 11957
all 11958
* 356 1585
s 11960
= 169 11961
imp 11962 89
all 11963
imp 11964 89
* 1 11961
+ 11966 17
= 1642 11967
imp 11968 89
all 11969
imp 11970 89
imp 11971 89
imp 11965 11972
imp 11973 89
= 7 11961
imp 11975 89
all 11976
imp 11977 89
+ 11966 5
= 1642 11979
imp 11980 89
all 11981
imp 11982 89
imp 11983 89
imp 11978 11984
imp 11985 89
imp 11986 104
imp 11974 11987
all 11988
all 11989
= 1902 519
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
imp 517 11995
imp 11996 89
= 1902 674
imp 11998 89
all 11999
imp 12000 89
imp 12001 89
imp 673 12002
imp 12003 89
imp 12004 104
imp 11997 12005
all 12006
all 12007
all 12008
spec 687 780 2099
spec 12009 747 12010
spec 11990 252 12011
spec 11959 112 12012
spec 11929 1 12013
mp 11900 12014 2099
mp 11873 12015 2099
subst 11888 112 1 12016 2099
intro 12017
* 6 1407
s 12019
= 169 12020
imp 12021 89
all 12022
imp 12023 89
* 1 12020
+ 12025 17
= 1459 12026
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
imp 12024 12031
imp 12032 89
subst 2217 252 5 11858 4934
subst 12033 5 252 12034 2099
mp 11873 12018 12035
subst 11857 252 5 11858 12036
mp 11233 2099 12037
intro 12038
mp 11771 11842 12039
intro 12040
dne 12041
intro 12042
intro 12043
gen 12044
gen 12045
mp 11556 11770 12046
intro 12047
intro 12048
mp 11578 2099 2099
intro 12050
intro 12051
mp 11580 2099 12052
intro 12053
dne 12054
mp 11578 12049 12055
intro 12056
mp 11574 2099 2099
intro 12058
intro 12059
mp 11580 2099 12060
intro 12061
dne 12062
mp 11574 12057 12063
intro 12064
mp 11581 12065 2099
mp 11769 2099 12066
intro 12067
gen 12068
mp 11583 11762 12069
intro 12070
dne 12071
mp 11559 2099 12072
intro 12073
gen 12074
mp 11535 11552 12075
intro 12076
dne 12077
mp 11533 2099 12078
intro 12079
gen 12080
mp 11452 11522 12081
intro 12082
dne 12083
intro 12084
= 25 168
imp 12086 89
all 12087
imp 12088 89
imp 186 108
imp 12089 12090
spec 124 193 11716
spec 12091 17 12092
spec 102 1 2099
mp 102 12093 12094
mp 480 12095 2099
mp 337 12085 12096
intro 12097
intro 12098
gen 12099
mp 11476 11521 12100
mp 11455 11463 12101
intro 12102
intro 12103
intro 12104
gen 12105
gen 12106
gen 12107
gen 12108
mp 721 11446 12109
intro 12110
+ 527 5
= 12112 252
imp 12113 89
all 12114
imp 12115 89
imp 12116 89
imp 673 12117
imp 12118 89
+ 527 17
= 12120 252
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
imp 517 12125
imp 12126 89
= 722 11561
imp 12128 89
all 12129
imp 12130 89
* 11561 1
+ 12132 112
= 12133 569
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
imp 12131 12138
imp 12139 89
= 7 11561
imp 12141 89
all 12142
imp 12143 89
+ 12132 5
= 12145 569
imp 12146 89
all 12147
imp 12148 89
imp 12149 89
imp 12144 12150
imp 12151 89
imp 12152 969
imp 12140 12153
* 11592 1
+ 12155 17
= 12156 576
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
imp 11596 12161
imp 12162 89
= 7 11592
imp 12164 89
all 12165
imp 12166 89
+ 12155 5
= 12168 576
imp 12169 89
all 12170
imp 12171 89
imp 12172 89
imp 12167 12173
imp 12174 89
imp 12175 104
imp 12163 12176
all 12177
= 644 747
imp 12179 89
all 12180
imp 12181 89
imp 12182 89
imp 643 12183
imp 12184 89
= 362 747
imp 12186 89
all 12187
imp 12188 89
imp 12189 89
imp 360 12190
imp 12191 89
imp 12192 104
imp 12185 12193
all 12194
all 12195
spec 663 127 2099
spec 12196 237 12197
spec 12178 5 12198
spec 12154 1 12199
+ 11566 5
= 569 12201
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
imp 12144 12206
imp 12207 89
imp 12208 12152
* 571 1
+ 12210 5
= 12211 576
imp 12212 89
all 12213
imp 12214 89
imp 12215 89
imp 575 12216
imp 12217 89
imp 585 12218
all 12219
= 747 244
imp 12221 89
all 12222
imp 12223 89
imp 12224 89
imp 242 12225
imp 12226 89
= 376 747
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
imp 242 12232
imp 12233 89
imp 12227 12234
all 12235
all 12236
spec 668 127 2099
spec 12237 112 12238
spec 12220 17 12239
spec 12209 5 12240
mp 526 12241 2099
mp 12127 12200 12242
spec 12209 1 12240
mp 681 12244 2099
mp 12119 12243 12245
intro 12246
intro 12247
gen 12248
gen 12249
gen 12250
gen 12251
gen 12252
mp 688 12111 12253
intro 12254
mp 242 2099 2099
intro 12256
intro 12257
mp 250 2099 12258
intro 12259
dne 12260
mp 242 2099 12261
mp 248 2099 2099
intro 12263
intro 12264
mp 250 2099 12265
intro 12266
dne 12267
spec 12122 1 2099
* 485 5
+ 12270 17
= 12271 1
subst 2183 127 244 2099 2620
= 12271 42
= 527 518
spec 66 238 2099
spec 12275 1 12276
refl 376
law 12278
subst 12274 375 243 12277 12279
subst 12272 244 127 12273 12280
mp 377 12269 12281
intro 12282
mp 12124 2099 12283
intro 12284
gen 12285
mp 247 12268 12286
intro 12287
dne 12288
mp 380 12262 12289
intro 12290
intro 12291
gen 12292
gen 12293
gen 12294
gen 12295
mp 669 12255 12296
intro 12297
imp 630 89
all 12299
+ 625 17
= 626 12301
= 9540 7397
imp 12303 4208
spec 9545 17 9546
spec 12304 625 12305
+ 8105 127
= 12307 1
* 620 1
+ 12309 112
+ 8105 112
= 12310 12311
imp 337 969
imp 121 12313
spec 214 5 2099
spec 12314 1 12315
= 722 620
imp 12317 89
all 12318
imp 12319 89
= 619 846
imp 12321 89
all 12322
imp 12323 89
+ 1158 112
= 12325 569
+ 12309 127
= 12327 569
imp 12328 204
imp 12326 12329
imp 12324 12330
= 1451 1633
imp 12332 89
all 12333
imp 12334 89
+ 1328 127
= 12336 576
* 846 1
+ 12338 252
= 12339 576
imp 12340 204
imp 12337 12341
imp 12335 12342
all 12343
= 5094 1605
imp 12345 89
all 12346
imp 12347 89
+ 4464 252
= 12349 747
* 1633 1
+ 12351 17
= 12352 747
imp 12353 204
imp 12350 12354
imp 12348 12355
all 12356
all 12357
= 619 1923
imp 12359 89
all 12360
imp 12361 89
+ 1606 112
= 12363 780
* 1605 1
+ 12365 17
= 12366 780
imp 12367 204
imp 12364 12368
imp 12362 12369
all 12370
all 12371
all 12372
all 9475
spec 638 252 2099
spec 12374 127 12375
spec 12373 17 12376
spec 12358 112 12377
spec 12344 1 12378
spec 12331 5 12379
mp 12320 12380 2099
mp 630 12381 2099
mp 627 12382 2099
mp 108 12316 12383
= 1451 846
imp 12385 89
all 12386
imp 12387 89
= 12307 569
= 12310 569
imp 12390 337
imp 12389 12391
imp 12388 12392
= 5094 1633
imp 12394 89
all 12395
imp 12396 89
+ 1328 252
= 12398 576
+ 12338 127
= 12400 576
imp 12401 204
imp 12399 12402
imp 12397 12403
all 12404
= 1634 1605
imp 12406 89
all 12407
imp 12408 89
+ 4464 569
= 12410 747
imp 12411 12354
imp 12409 12412
all 12413
all 12414
spec 12373 112 12376
spec 12415 17 12416
spec 12405 5 12417
spec 12393 1 12418
mp 624 12419 2099
mp 627 12420 2099
mp 630 12421 2099
mp 204 12384 12422
subst 929 5 1 12423 7291
subst 1737 1 5 12424 4344
refl 12301
law 12426
subst 12312 5 1 12425 12427
= 1 12325
refl 629
law 12430
subst 12429 629 252 2099 12431
subst 4929 629 12301 12428 12432
subst 12308 252 12301 12433 2099
mp 12302 12306 12434
mp 4188 2099 12435
intro 12436
gen 12437
mp 12300 2099 12438
intro 12439
dne 12440
mp 37 2099 12441
intro 12442
gen 12443
mp 647 2099 12444
intro 12445
dne 12446
intro 12447
mp 655 2099 2099
intro 12449
intro 12450
mp 657 2099 12451
intro 12452
dne 12453
mp 655 12448 12454
intro 12455
mp 360 2099 2099
intro 12457
intro 12458
mp 657 2099 12459
intro 12460
dne 12461
mp 360 12456 12462
intro 12463
mp 658 12464 2099
intro 12465
mp 648 2099 2099
intro 12467
intro 12468
mp 650 2099 12469
intro 12470
dne 12471
mp 648 12466 12472
intro 12473
intro 9786
intro 12475
mp 650 2099 12476
intro 12477
dne 12478
mp 643 12474 12479
intro 12480
mp 651 12481 2099
intro 12482
intro 12483
gen 12484
gen 12485
gen 12486
gen 12487
mp 664 12298 12488
intro 12489
s 12307
+ 12491 1
= 12492 12307
imp 12493 89
all 12494
imp 12495 89
spec 181 626 2099
+ 12325 1
= 12498 12307
imp 12499 89
all 12500
imp 12501 89
= 12492 12325
imp 12503 89
all 12504
imp 12505 89
+ 8449 252
s 12507
+ 12508 1
* 846 17
+ 12510 127
= 12509 12511
imp 12512 89
all 12513
imp 12514 89
+ 12511 1
= 12516 5
imp 12517 89
all 12518
imp 12519 89
= 12509 5
imp 12521 89
all 12522
imp 12523 89
imp 12520 12524
imp 12515 12525
* 1633 127
+ 12527 569
s 12528
+ 12529 1
= 12530 17
imp 12531 89
all 12532
imp 12533 89
= 12530 5
imp 12535 89
all 12536
imp 12537 89
imp 108 12538
imp 12534 12539
all 12540
s 626
spec 125 12542 2099
spec 12541 629 12543
spec 12526 626 12544
+ 8105 620
+ 12546 1
= 12547 12325
imp 12548 89
all 12549
imp 12550 89
= 12492 12546
imp 12552 89
all 12553
imp 12554 89
+ 8449 846
= 12509 12556
imp 12557 89
all 12558
imp 12559 89
+ 12556 1
= 12561 5
imp 12562 89
all 12563
imp 12564 89
imp 12565 12524
imp 12560 12566
+ 625 618
spec 12541 12568 12543
spec 12567 629 12569
+ 8105 618
+ 12571 1
= 12572 12546
imp 12573 89
all 12574
imp 12575 89
= 12492 12571
imp 12577 89
all 12578
imp 12579 89
+ 8449 620
= 12509 12581
imp 12582 89
all 12583
imp 12584 89
+ 12581 1
= 12586 5
imp 12587 89
all 12588
imp 12589 89
imp 12590 12524
imp 12585 12591
+ 625 356
spec 12541 12593 12543
spec 12592 12568 12594
= 12542 12593
= 12491 1
imp 12597 12524
spec 110 12542 2099
spec 12598 12593 12599
= 1 12571
addS 625 112
law 12602
refl 12593
law 12604
subst 12601 12593 12542 12603 12605
mp 12596 12600 12606
mp 12580 12595 12607
+ 8105 1
= 12609 8105
imp 12610 89
all 12611
imp 12612 89
+ 8449 1
= 12614 8449
imp 12615 89
all 12616
imp 12617 89
+ 8449 5
= 12586 12619
imp 12620 89
all 12621
imp 12622 89
imp 1455 12623
imp 12618 12624
+ 12527 1
= 12626 12527
imp 12627 89
all 12628
imp 12629 89
+ 12527 17
+ 12631 1
+ 12527 5
= 12632 12633
imp 12634 89
all 12635
imp 12636 89
imp 108 12637
imp 12630 12638
all 12639
+ 10627 1
= 12641 112
imp 12642 89
all 12643
imp 12644 89
+ 10627 17
+ 12646 1
= 12647 135
imp 12648 89
all 12649
imp 12650 89
imp 108 12651
imp 12645 12652
all 12653
all 12654
spec 144 625 2099
spec 12655 625 12656
spec 12640 356 12657
spec 12625 618 12658
spec 92 625 2099
mp 12613 12659 12660
mp 624 12661 2099
mp 12576 12608 12662
mp 12555 12570 12663
+ 1158 1
= 12665 12325
imp 12666 89
all 12667
imp 12668 89
= 12547 1158
imp 12670 89
all 12671
imp 12672 89
= 12561 12510
imp 12674 89
all 12675
imp 12676 89
+ 12510 1
= 12678 5
imp 12679 89
all 12680
imp 12681 89
imp 12682 12565
imp 12677 12683
+ 12527 1633
+ 12685 1
= 12686 17
imp 12687 89
all 12688
imp 12689 89
= 12686 5
imp 12691 89
all 12692
imp 12693 89
imp 108 12694
imp 12690 12695
all 12696
spec 125 12568 2099
spec 12697 628 12698
spec 12684 629 12699
* 620 168
+ 12701 1
= 12702 1158
imp 12703 89
all 12704
imp 12705 89
= 12547 12701
imp 12707 89
all 12708
imp 12709 89
* 846 356
= 12561 12711
imp 12712 89
all 12713
imp 12714 89
+ 12711 1
= 12716 5
imp 12717 89
all 12718
imp 12719 89
imp 12720 12565
imp 12715 12721
* 618 6
spec 12697 12723 12698
spec 12722 628 12724
= 12568 12723
= 12546 1
imp 12727 12565
spec 110 12568 2099
spec 12728 12723 12729
= 1 12701
mulS 618 5
law 12732
refl 12723
law 12734
subst 12731 12723 12568 12733 12735
mp 12726 12730 12736
mp 12710 12725 12737
= 12716 1328
imp 12739 89
all 12740
imp 12741 89
imp 3350 12742
imp 8448 12743
= 1634 1633
imp 12745 89
all 12746
imp 12747 89
* 1633 17
+ 12749 1
= 12750 4464
imp 12751 89
all 12752
imp 12753 89
imp 108 12754
imp 12748 12755
all 12756
= 1922 112
imp 12758 89
all 12759
imp 12760 89
* 1605 17
+ 12762 1
= 12763 148
imp 12764 89
all 12765
imp 12766 89
imp 108 12767
imp 12761 12768
all 12769
all 12770
spec 157 618 2099
spec 12771 618 12772
spec 12757 6 12773
spec 12744 1 12774
mp 8444 12775 8482
mp 186 12776 2099
mp 12706 12738 12777
mp 12673 12700 12778
= 629 629
spec 12667 17 2099
mp 12780 12781 12431
intro 12782
mp 12669 12779 12783
mp 12551 12664 12784
mp 12506 12545 12785
= 629 626
= 12325 1
imp 12788 12520
spec 110 629 2099
spec 12789 626 12790
= 1 12307
refl 626
law 12793
subst 12792 626 252 2099 12794
subst 12788 252 626 12795 2099
mp 12787 12791 12796
mp 12502 12786 12797
mp 12496 12497 12798
intro 12799
mp 186 12800 8020
intro 12801
dne 12802
intro 12803
intro 12804
intro 12805
gen 12806
gen 12807
gen 12808
gen 12809
gen 12810
gen 12811
mp 639 12490 12812
intro 12813
imp 1737 89
spec 210 1 2099
spec 209 5 12816
imp 345 337
spec 206 5 2099
spec 12818 1 12819
mp 200 12820 2099
mp 204 12817 12821
imp 969 121
spec 110 5 2099
spec 12823 1 12824
subst 1737 1 5 2099 4344
mp 104 12825 12826
mp 108 2099 12827
intro 12828
mp 12815 12822 12829
intro 12830
gen 12831
gen 12832
mp 617 12814 12833
intro 12834
+ 5 243
= 12836 127
spec 11711 243 2099
* 5 485
+ 17 12839
= 12840 1
spec 3208 243 3209
subst 12841 244 127 12273 12842
mp 12837 12838 12843
intro 12844
mp 11713 2099 12845
intro 12846
gen 12847
mp 247 12268 12848
intro 12849
dne 12850
intro 12851
gen 12852
gen 12853
gen 12854
gen 12855
mp 614 12835 12856
intro 12857
s 9499
* 12859 1
* 11561 17
s 12861
= 12860 12862
imp 12863 89
all 12864
imp 12865 89
imp 985 12866
all 12867
imp 12868 89
all 12869
imp 204 425
imp 302 12871
all 12872
* 6 569
s 12874
* 12875 1
* 10234 17
s 12877
= 12876 12878
imp 12879 89
all 12880
imp 12881 89
imp 480 12882
all 12883
imp 12884 89
all 12885
imp 12886 89
imp 12873 12887
imp 417 12888
spec 499 17 2099
spec 12889 5 12890
mp 550 12891 2099
mp 557 12892 2099
+ 11566 112
= 5 12894
imp 12895 89
all 12896
imp 12897 89
imp 12898 89
imp 12131 12899
imp 12900 89
imp 756 11233
imp 740 12902
all 12903
all 12904
imp 12905 89
imp 12901 12906
imp 12907 89
imp 12908 89
all 12909
imp 12910 89
s 12270
* 484 252
+ 12913 17
* 12912 12914
+ 252 12915
= 12916 519
imp 12917 89
all 12918
imp 12919 89
imp 12920 89
imp 517 12921
imp 12922 89
* 11592 112
s 12924
* 11591 576
+ 12926 127
* 12925 12927
+ 576 12928
= 12929 578
imp 12930 89
all 12931
imp 12932 89
imp 12933 89
imp 575 12934
imp 12935 89
imp 585 12936
imp 568 12937
all 12938
all 12939
imp 12940 89
imp 12923 12941
imp 12942 89
s 375
* 237 127
+ 12945 5
* 12944 12946
+ 127 12947
spec 12909 12948 2099
= 25 484
imp 12950 89
all 12951
imp 12952 89
imp 121 10456
spec 175 5 2099
spec 12954 237 12955
= 128 484
imp 12957 89
all 12958
imp 12959 89
= 25 127
imp 12961 89
all 12962
imp 12963 89
imp 4575 121
imp 9421 12965
all 6247
spec 125 5 2099
spec 12967 112 12968
spec 12966 237 12969
mp 12964 12970 2099
+ 10136 1
= 12972 484
imp 12973 89
all 12974
imp 12975 89
= 128 10136
imp 12977 89
all 12978
imp 12979 89
* 51 252
= 4567 12981
imp 12982 89
all 12983
imp 12984 89
+ 12981 1
= 12986 5
imp 12987 89
all 12988
imp 12989 89
imp 12990 4575
imp 12985 12991
= 3409 17
imp 12993 89
all 12994
imp 12995 89
imp 108 9425
imp 12996 12997
all 12998
spec 125 112 2099
spec 12999 8575 13000
spec 12992 237 13001
= 112 8575
imp 5501 4575
spec 110 112 2099
spec 13004 8575 13005
= 1 10136
spec 56 112 2099
refl 8575
law 13009
subst 13007 8575 112 13008 13010
mp 13003 13006 13011
mp 12980 13002 13012
= 12986 625
imp 13014 89
all 13015
imp 13016 89
imp 4575 13017
imp 9383 13018
= 289 620
imp 13020 89
all 13021
imp 13022 89
+ 8191 1
= 13024 1158
imp 13025 89
all 13026
imp 13027 89
imp 108 13028
imp 13023 13029
all 13030
= 13024 148
imp 13032 89
all 13033
imp 13034 89
imp 108 13035
imp 550 13036
all 13037
all 13038
spec 157 51 2099
spec 13039 168 13040
spec 13031 112 13041
spec 13019 112 13042
spec 293 17 2099
mp 9379 13043 13044
spec 92 112 2099
mp 5357 13045 13046
mp 12976 13013 13047
mp 12960 12971 13048
mp 12953 12956 13049
mp 517 2099 13050
* 1 12946
+ 13052 127
* 13053 238
+ 13054 5
= 12948 13055
spec 12918 13053 2099
s 527
* 13058 12914
+ 252 13059
* 1 12914
+ 13061 252
* 13062 485
+ 13063 17
= 13060 13064
s 12132
* 11560 569
+ 13067 5
* 13066 13068
+ 569 13069
* 1 13068
+ 13071 569
* 13072 11561
+ 13073 5
= 13070 13074
all 13075
s 12155
* 11591 17
+ 13078 5
* 13077 13079
+ 17 13080
* 1 13079
+ 13082 17
* 13083 11592
+ 13084 5
= 13081 13085
all 13086
all 13087
spec 512 237 2099
spec 13088 127 13089
spec 13076 5 13090
spec 13065 1 13091
mp 13056 13057 13092
intro 13093
mp 12920 13051 13094
intro 13095
mp 12923 2099 13096
= 12210 12928
imp 13098 89
all 13099
imp 13100 89
* 10788 1
= 13102 5
imp 13103 89
all 13104
imp 13105 89
+ 747 5
= 13107 10825
imp 13108 89
all 13109
imp 13110 89
imp 13111 89
imp 10824 13112
imp 13113 89
imp 13106 13114
imp 10832 13115
+ 13067 112
* 12862 13117
= 169 10834
imp 13119 89
all 13120
imp 13121 89
+ 10839 17
= 780 13123
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
imp 13122 13128
imp 13129 89
* 10834 1
= 13131 5
imp 13132 89
all 13133
imp 13134 89
+ 780 5
= 13136 13123
imp 13137 89
all 13138
imp 13139 89
imp 13140 89
imp 13122 13141
imp 13142 89
imp 13135 13143
imp 13130 13144
all 13145
= 169 11338
imp 13147 89
all 13148
imp 13149 89
+ 11343 17
= 1407 13151
imp 13152 89
all 13153
imp 13154 89
imp 13155 89
imp 13150 13156
imp 13157 89
* 11338 1
= 13159 5
imp 13160 89
all 13161
imp 13162 89
+ 1407 5
= 13164 13151
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
imp 13150 13169
imp 13170 89
imp 13163 13171
imp 13158 13172
all 13173
all 13174
= 1459 519
imp 13176 89
all 13177
imp 13178 89
imp 13179 89
imp 517 13180
imp 13181 89
+ 1459 5
= 13183 519
imp 13184 89
all 13185
imp 13186 89
imp 13187 89
imp 517 13188
imp 13189 89
imp 531 13190
imp 13182 13191
all 13192
all 13193
all 13194
spec 545 569 2099
spec 13195 252 13196
spec 13175 5 13197
spec 13146 1 13198
spec 13116 13118 13199
mp 585 13200 2099
= 12210 12925
imp 13202 89
all 13203
imp 13204 89
* 846 576
s 13206
* 13207 127
s 13208
= 13102 13209
imp 13210 89
all 13211
imp 13212 89
* 13209 5
= 13102 13214
imp 13215 89
all 13216
imp 13217 89
imp 13213 13218
= 13131 17
imp 13220 89
all 13221
imp 13222 89
= 13131 69
imp 13224 89
all 13225
imp 13226 89
imp 13223 13227
all 13228
spec 322 12859 2099
spec 13229 12862 13230
spec 13219 13117 13231
* 6 576
s 13233
* 13234 1
= 13235 13209
imp 13236 89
all 13237
imp 13238 89
imp 2033 13239
spec 13240 5 2099
mp 568 13241 2099
mp 13205 13232 13242
mp 13101 13201 13243
intro 13244
intro 13245
gen 13246
gen 13247
mp 12940 13097 13248
intro 13249
mp 12943 12949 13250
intro 13251
mp 12911 2099 13252
intro 13253
gen 13254
mp 12870 12893 13255
intro 13256
dne 13257
intro 13258
intro 13259
intro 13260
gen 13261
gen 13262
gen 13263
gen 13264
mp 609 12858 13265
intro 13266
mp 517 2099 2099
intro 13268
intro 13269
mp 525 2099 13270
intro 13271
dne 13272
mp 517 2099 13273
mp 523 2099 2099
intro 13275
intro 13276
mp 525 2099 13277
intro 13278
dne 13279
+ 569 17
= 13281 12894
imp 13282 89
all 13283
imp 13284 89
= 12132 17
imp 13286 89
all 13287
+ 576 112
+ 11597 127
= 13289 13290
imp 13291 89
all 13292
imp 13293 89
* 8 11561
+ 13295 112
= 13281 13296
spec 13292 8 2099
* 18 11592
+ 13299 127
= 7397 13300
* 5 11561
+ 13302 112
= 1 576
refl 569
law 13305
subst 13304 569 13303 2099 13306
* 17 11592
+ 13308 127
+ 13309 1
= 13310 13300
* 11592 5
= 1 13312
refl 12132
law 13314
subst 13313 12132 17 2099 13315
subst 909 17 12132 13316 3847
+ 13309 13312
= 13318 1
* 1 3547
* 5 3547
+ 253 112
+ 13321 13322
+ 5 13323
+ 3183 13324
+ 13320 13325
+ 1 13326
= 1 13300
= 13300 1
+ 13321 253
+ 5 13330
+ 3183 13331
+ 13320 13332
+ 1 13333
+ 13334 112
* 5 3554
* 17 3554
+ 13337 5128
+ 17 13338
+ 1064 13339
+ 13336 13340
+ 5 13341
+ 13342 127
= 13343 1
+ 13333 112
+ 1 13345
+ 13341 127
+ 5 13347
= 13348 8
= 13347 1
+ 13332 112
+ 13320 13351
+ 13340 127
+ 13336 13353
+ 13336 1
= 13354 13355
= 13353 1
+ 13331 112
+ 3183 13358
+ 13339 127
+ 1064 13360
= 13361 3191
= 13360 1
+ 13330 112
+ 5 13364
+ 13338 127
+ 17 13366
= 13367 25
+ 13338 1
+ 5128 1
+ 13337 13370
= 13369 13371
* 112 3682
+ 13373 5
+ 13374 1
+ 13373 8
= 13375 13376
all 13377
spec 23 13321 2099
spec 13378 253 13379
spec 13372 112 13380
refl 13365
law 13382
subst 13368 13364 13323 13381 13383
+ 13339 1
+ 17 13369
= 13385 13386
+ 112 8
= 159 13388
all 13389
spec 23 5 2099
spec 13390 13330 13391
spec 13387 112 13392
subst 13363 13365 13324 13384 13393
refl 13359
law 13395
subst 13362 13358 13324 13394 13396
+ 13340 1
+ 1064 13385
= 13398 13399
spec 3263 13331 3264
spec 13400 112 13401
subst 13357 13359 13325 13397 13402
refl 13352
law 13404
subst 13356 13351 13325 13403 13405
+ 13341 1
+ 13336 13398
= 13407 13408
* 17 3682
+ 13410 5
+ 13411 1
+ 13410 8
= 13412 13413
all 13414
spec 23 13320 2099
spec 13415 13332 13416
spec 13409 112 13417
subst 13350 13352 13326 13406 13418
refl 13346
law 13420
subst 13349 13345 13326 13419 13421
+ 13342 1
+ 5 13407
= 13423 13424
spec 23 1 2099
spec 22 13333 13426
spec 13425 112 13427
subst 13344 13346 13327 13422 13428
= 13300 9540
= 13299 1
+ 3547 252
+ 51 13432
* 13 13433
+ 5 17
+ 3554 569
+ 51 13436
* 13435 13437
= 13438 1
+ 13320 3183
+ 1 13440
+ 13441 13331
+ 13336 1064
+ 5 13443
+ 13444 13339
= 13445 1
+ 13440 13331
+ 1 13447
+ 13443 13339
+ 5 13449
= 13450 8
+ 13443 1
+ 13336 3191
= 13452 13453
spec 13415 3183 13416
spec 13454 13331 13455
refl 13448
law 13457
subst 13451 13447 13333 13456 13458
+ 13444 1
+ 5 13452
= 13460 13461
spec 22 13440 13426
spec 13462 13331 13463
subst 13446 13448 13334 13459 13464
* 1 13433
* 5 13433
+ 13466 13467
* 5 13437
* 17 13437
+ 13469 13470
= 13471 1
+ 13441 13467
+ 13444 13470
= 13474 13460
= 13470 1
* 5 51
* 5 13432
+ 13477 13478
* 17 13436
+ 4545 13480
= 13481 1
+ 5 13478
+ 17 13480
= 13484 25
+ 3554 1
* 17 13486
+ 13337 70
= 13487 13488
* 112 8
+ 148 311
= 13490 13491
all 13492
spec 74 5 2099
spec 13493 3547 13494
spec 13489 252 13495
refl 13483
law 13497
subst 13485 13478 13330 13496 13498
+ 1 13480
= 13481 13500
refl 13479
law 13502
subst 13501 13477 5 7109 13503
subst 13482 13483 13331 13499 13504
* 17 289
+ 4545 70
= 13506 13507
spec 13493 51 13494
spec 13508 13432 13509
subst 13476 13479 13331 13505 13510
refl 13473
law 13512
subst 13475 13467 13331 13511 13513
+ 1 13470
= 13471 13515
= 13469 1
* 1 13432
+ 52 13518
* 5 13436
+ 13477 13520
= 13521 1
+ 1 13518
+ 5 13520
= 13524 8
* 5 13486
+ 13336 59
= 13526 13527
spec 74 1 2099
spec 73 3547 13529
spec 13528 252 13530
refl 13523
law 13532
subst 13525 13518 13440 13531 13533
+ 1 13520
= 13521 13535
spec 53 1 2099
refl 13519
law 13538
subst 13536 52 1 13537 13539
subst 13522 13523 13441 13534 13540
* 5 289
+ 13477 59
= 13542 13543
spec 73 51 13529
spec 13544 13432 13545
subst 13517 13519 13441 13541 13546
refl 13468
law 13548
subst 13516 13466 13441 13547 13549
subst 13472 13473 13442 13514 13550
* 13435 1
+ 59 70
= 13552 13553
spec 80 1 2099
spec 79 5 13555
spec 13554 13433 13556
subst 13439 13468 13442 13551 13557
subst 13439 13442 13334 13465 13558
* 13 11561
* 13435 11592
= 13561 13552
= 11592 1
+ 13432 51
+ 13436 51
= 13565 1
+ 51 252
+ 3547 13567
+ 3554 289
+ 51 13486
= 13569 13570
+ 3682 8
+ 3682 1
+ 5 13573
= 13572 13574
all 13575
spec 34 3547 2099
spec 13576 51 13577
spec 13571 252 13578
+ 3547 7439
+ 569 51
+ 3554 13581
= 13582 13486
spec 3411 51 3412
refl 13580
law 13585
subst 13583 7439 13567 13584 13586
+ 13436 1
+ 3554 3409
= 13588 13589
+ 3682 5
+ 13591 1
= 13592 13572
all 13593
spec 23 3547 2099
spec 13594 252 13595
spec 13590 51 13596
subst 13566 13580 13568 13587 13597
subst 13566 13568 13433 13579 13598
s 13432
= 1 13565
+ 13432 0
s 13602
+ 13436 0
s 13604
= 13605 193
add0 13432
law 13607
refl 13603
law 13609
subst 13606 13602 13432 13608 13610
addS 13432 0
law 13612
subst 13566 13603 13600 13611 13613
refl 13564
law 13615
subst 13601 13564 13600 13614 13616
= 11592 193
= 11591 1
* 7425 252
* 13567 569
= 13621 1
+ 252 3547
spec 3411 3547 3412
+ 12981 3547
* 51 569
+ 13626 3554
+ 1 3554
= 13627 13628
spec 56 252 2099
refl 13625
law 13631
subst 13629 12981 252 13630 13632
* 13567 1
+ 55 3018
= 13634 13635
* 3188 1
+ 55 59
= 13637 13638
all 13639
spec 80 51 2099
spec 13640 127 13641
spec 13636 252 13642
subst 13622 13625 13623 13633 13643
subst 13622 13623 13432 13624 13644
= 11591 3237
= 620 1
= 1 7439
= 7439 1
+ 127 0
s 13650
= 7020 193
add0 127
law 13653
refl 13651
law 13655
subst 13652 13650 127 13654 13656
addS 127 0
law 13658
subst 13649 13651 618 13657 13659
refl 7437
law 13661
subst 13648 7437 618 13660 13662
subst 13647 7437 7425 7442 13663
refl 11560
law 13665
subst 13646 618 7425 13664 13666
subst 13619 13620 13432 13645 13667
refl 11561
law 13669
subst 13618 11560 13432 13668 13670
subst 13563 13600 13564 13617 13671
subst 13563 13564 13433 13599 13672
refl 13560
law 13674
subst 13562 11561 13433 13673 13675
= 13299 11597
spec 3208 1 3209
refl 13295
law 13679
subst 13677 8 13 13678 13680
subst 13431 13560 13434 13676 13681
subst 13431 13434 13334 13559 13682
refl 13296
law 13684
subst 13430 13295 13334 13683 13685
subst 13329 13335 13327 13429 13686
subst 13328 13296 13327 13687 13685
+ 13324 13441
+ 5128 127
+ 13337 13690
+ 17 13691
+ 13692 13444
= 13693 1
+ 3183 13323
+ 13320 13695
+ 1 13696
+ 5 13697
+ 1064 13691
+ 13336 13699
+ 5 13700
+ 17 13701
= 13702 1
+ 5 13696
+ 1 13704
+ 17 13700
+ 5 13706
= 13707 8
= 13706 1
+ 5 13695
+ 13320 13710
+ 17 13699
+ 13336 13712
= 13713 13355
+ 17 3191
= 13715 3258
+ 5 113
= 13388 13717
all 13718
spec 34 5 2099
spec 13719 3183 13720
spec 13716 13323 13721
refl 13711
law 13723
subst 13714 13710 13325 13722 13724
+ 17 13355
+ 13336 25
= 13726 13727
spec 13719 13320 13720
spec 13728 13695 13729
subst 13709 13711 13326 13725 13730
refl 13705
law 13732
subst 13708 13704 13326 13731 13733
spec 13719 1 13720
spec 32 13696 13735
subst 13703 13705 13327 13734 13736
+ 13323 13441
+ 5 13738
+ 13691 13444
+ 17 13740
= 13741 25
= 13740 1
+ 3183 13322
+ 13320 13744
+ 1 13745
+ 13321 13746
+ 1064 13690
+ 13336 13748
+ 5 13749
+ 13337 13750
= 13751 1
+ 13321 13745
+ 1 13753
+ 13337 13749
+ 5 13755
= 13756 8
= 13755 1
+ 13321 13744
+ 13320 13759
+ 13337 13748
+ 13336 13761
= 13762 13355
+ 13337 3191
+ 13337 1
+ 1064 13765
= 13764 13766
+ 13373 1
+ 5 13768
= 13376 13769
all 13770
spec 34 13321 2099
spec 13771 3183 13772
spec 13767 13322 13773
refl 13760
law 13775
subst 13763 13759 13695 13774 13776
+ 13337 13355
+ 13336 13765
= 13778 13779
spec 13771 13320 13772
spec 13780 13744 13781
subst 13758 13760 13696 13777 13782
refl 13754
law 13784
subst 13757 13753 13696 13783 13785
+ 13337 8
+ 5 13765
= 13787 13788
spec 13771 1 13772
spec 13789 13745 13790
subst 13752 13754 13697 13786 13791
+ 13322 13441
+ 13321 13793
+ 13690 13444
+ 13337 13795
= 13796 13765
= 13795 1
+ 3183 112
+ 13320 13799
+ 1 13800
+ 253 13801
+ 1064 127
+ 13336 13803
+ 5 13804
+ 5128 13805
= 13806 1
+ 253 13800
+ 1 13808
+ 5128 13804
+ 5 13810
= 13811 8
= 13810 1
+ 253 13799
+ 13320 13814
+ 5128 13803
+ 13336 13816
= 13817 13355
+ 5128 3191
+ 1064 13370
= 13819 13820
+ 4062 8
+ 5 5100
= 13822 13823
all 13824
spec 34 253 2099
spec 13825 3183 13826
spec 13821 112 13827
refl 13815
law 13829
subst 13818 13814 13744 13828 13830
+ 5128 13355
+ 13336 13370
= 13832 13833
spec 13825 13320 13826
spec 13834 13799 13835
subst 13813 13815 13745 13831 13836
refl 13809
law 13838
subst 13812 13808 13745 13837 13839
+ 5128 8
+ 5 13370
= 13841 13842
spec 13825 1 13826
spec 13843 13800 13844
subst 13807 13809 13746 13840 13845
+ 112 13441
+ 253 13847
+ 127 13444
+ 5128 13849
= 13850 13370
= 13849 1
+ 112 13440
+ 1 13853
+ 127 13443
+ 5 13855
= 13856 8
= 13855 1
+ 112 3183
+ 13320 13859
+ 127 1064
+ 13336 13861
= 13862 13355
= 128 9540
spec 15 112 2099
spec 13864 3183 13865
refl 13860
law 13867
subst 13863 13859 13799 13866 13868
+ 127 13355
+ 13336 128
= 13870 13871
+ 252 8
+ 5 4567
= 13873 13874
all 13875
spec 34 112 2099
spec 13876 13320 13877
spec 13872 3183 13878
subst 13858 13860 13800 13869 13879
refl 13854
law 13881
subst 13857 13853 13800 13880 13882
spec 13876 1 13877
spec 7432 13440 13884
subst 13852 13854 13801 13883 13885
refl 13848
law 13887
subst 13851 13847 13801 13886 13888
+ 13690 1
+ 5128 128
= 13890 13891
+ 4062 5
+ 13893 1
= 13894 13822
all 13895
spec 23 253 2099
spec 13896 112 13897
spec 13892 13441 13898
subst 13798 13848 13802 13889 13899
subst 13798 13802 13746 13846 13900
refl 13794
law 13902
subst 13797 13793 13746 13901 13903
+ 13691 1
+ 13337 13890
= 13905 13906
spec 13378 13322 13379
spec 13907 13441 13908
subst 13743 13794 13747 13904 13909
subst 13743 13747 13697 13792 13910
refl 13739
law 13912
subst 13742 13738 13697 13911 13913
+ 13692 1
+ 17 13905
= 13915 13916
spec 13390 13323 13391
spec 13917 13441 13918
subst 13694 13739 13698 13914 13919
subst 13694 13698 13327 13737 13920
+ 13324 12132
+ 13692 13312
= 13923 13915
= 13312 1
* 13433 1
* 13437 5
= 13927 1
* 13432 1
+ 55 13929
* 13436 5
+ 218 13931
= 13932 1
+ 1 13929
+ 5 13931
= 13935 8
= 13931 1
* 3547 1
+ 13938 3018
* 3554 5
+ 13940 2275
= 13941 1
+ 13320 3018
+ 13336 2275
= 13944 13355
refl 13943
law 13946
subst 13945 3018 3183 3240 13947
= 13941 3425
= 13940 1
* 127 3183
* 252 1064
= 13952 1
* 7308 252
* 253 1
* 5 3018
= 13955 13956
spec 85 127 7304
spec 13957 252 13958
* 5474 252
* 4415 569
= 13961 3237
spec 3663 1 3664
refl 13960
law 13964
subst 13962 5474 7308 13963 13965
= 1 13961
spec 3727 1 3728
spec 7318 252 13968
subst 13967 13960 13951 13969 13965
subst 13953 13960 13954 13966 13970
subst 13953 13954 13320 13959 13971
* 127 3018
* 252 2275
= 13974 3018
refl 13973
law 13976
subst 13975 3018 3183 3240 13977
spec 3742 1 3743
subst 13950 13973 13951 13978 13979
subst 13950 13951 13320 13972 13980
refl 13939
law 13982
subst 13949 13938 13320 13981 13983
subst 13942 13943 13440 13948 13984
* 13436 1
+ 3740 3236
= 13986 13987
* 13591 1
* 3682 1
+ 13990 59
= 13989 13991
all 13992
spec 80 3547 2099
spec 13993 252 13994
spec 13988 1 13995
subst 13937 13939 13440 13985 13996
refl 13934
law 13998
subst 13936 13929 13440 13997 13999
+ 1 13931
= 13932 14001
spec 56 1 2099
refl 13930
law 14004
subst 14002 55 1 14003 14005
subst 13933 13934 13441 14000 14006
* 13437 1
+ 55 13986
= 14008 14009
spec 13640 13432 13641
spec 14010 1 14011
subst 13928 13930 13441 14007 14012
= 13312 64
subst 14014 11561 13433 13673 13315
subst 13925 13926 13441 14013 14015
refl 13922
law 14017
subst 13924 12132 13441 14016 14018
+ 1 13312
= 13318 14020
= 13309 1
= 13309 9540
= 13308 1
= 13308 70
refl 13302
law 14026
subst 14025 11561 13433 13673 14027
subst 14024 13467 13331 13511 14028
refl 13303
law 14030
subst 14023 13302 13331 14029 14031
subst 14022 13358 13324 13394 14032
+ 13303 12132
refl 14034
law 14035
subst 14021 13303 13324 14033 14036
subst 13319 13922 13689 14019 14037
subst 13319 13689 13327 13921 14038
subst 13319 13327 13296 13688 14039
subst 13311 12132 17 13317 14040
subst 13301 13303 569 13307 14041
mp 13297 13298 14042
intro 14043
mp 13294 2099 14044
intro 14045
gen 14046
mp 13288 2099 14047
intro 14048
dne 14049
mp 13285 2099 14050
intro 14051
gen 14052
mp 522 13280 14053
intro 14054
dne 14055
mp 536 13274 14056
intro 14057
intro 14058
intro 14059
gen 14060
gen 14061
gen 14062
gen 14063
gen 14064
mp 546 13267 14065
intro 14066
* 723 953
+ 112 14068
= 14069 1
* 1 1825
* 1 8882
* 112 112
* 17 14073
* 1 14074
+ 17 8882
+ 5 14076
+ 14075 14077
+ 14072 14078
+ 14071 14079
+ 64 14080
* 5 953
+ 14082 112
* 14083 618
+ 14084 17
= 1 14085
= 14085 1
+ 14075 14076
+ 14072 14088
+ 14071 14089
+ 64 14090
+ 14091 5
* 5 3580
* 112 127
* 5 14094
* 127 127
* 112 14096
* 5 14097
+ 112 14094
+ 14098 14099
+ 14095 14100
+ 14093 14101
+ 8870 14102
+ 14103 17
= 14104 1
+ 14090 5
+ 64 14106
+ 14102 17
+ 8870 14108
= 14109 8881
= 14108 1
+ 14089 5
+ 14071 14112
+ 14101 17
+ 14093 14114
+ 14093 1
= 14115 14116
= 14114 1
+ 14088 5
+ 14072 14119
+ 14100 17
+ 14095 14121
+ 14095 1
= 14122 14123
= 14121 1
+ 14076 5
+ 14075 14126
+ 14099 17
+ 14098 14128
+ 14098 1
= 14129 14130
= 14128 1
+ 5 8882
+ 17 14133
+ 112 25
+ 17 113
= 14135 14136
spec 7433 5 7434
spec 14137 8882 14138
+ 8882 5
+ 17 14140
+ 14094 17
+ 112 14142
= 14143 113
+ 14094 1
+ 1 14094
= 14145 14146
spec 15 8882 2099
spec 14147 5 14148
refl 14141
law 14150
subst 14144 14140 14133 14149 14151
+ 14099 1
+ 112 14145
= 14153 14154
spec 7452 8882 7453
spec 14155 5 14156
subst 14132 14141 14134 14152 14157
subst 14132 14134 14077 14139 14158
refl 14127
law 14160
subst 14131 14126 14077 14159 14161
+ 14100 1
+ 14098 14153
= 14163 14164
* 252 252
* 127 14166
* 17 14167
+ 14168 5
+ 14169 1
+ 14168 8
= 14170 14171
all 14172
spec 23 14075 2099
spec 14173 14076 14174
spec 14165 5 14175
subst 14125 14127 14078 14162 14176
refl 14120
law 14178
subst 14124 14119 14078 14177 14179
+ 14101 1
+ 14095 14163
= 14181 14182
+ 3559 1
+ 3548 8
= 14184 14185
all 14186
spec 23 14072 2099
spec 14187 14088 14188
spec 14183 5 14189
subst 14118 14120 14079 14180 14190
refl 14113
law 14192
subst 14117 14112 14079 14191 14193
+ 14102 1
+ 14093 14181
= 14195 14196
* 17 854
+ 14198 5
+ 14199 1
+ 14198 8
= 14200 14201
all 14202
spec 23 14071 2099
spec 14203 14089 14204
spec 14197 5 14205
subst 14111 14113 14080 14194 14206
refl 14107
law 14208
subst 14110 14106 14080 14207 14209
+ 14103 1
+ 8870 14195
= 14211 14212
+ 14140 1
+ 8882 8
= 14214 14215
all 14216
spec 23 64 2099
spec 14217 14090 14218
spec 14213 5 14219
subst 14105 14107 14081 14210 14220
= 14085 42
= 14084 1
+ 14072 17
+ 64 14224
* 14225 7371
+ 14095 112
+ 8870 14227
* 14228 7425
= 14229 1
+ 64 14071
+ 14231 14089
+ 8870 14093
+ 14233 1
+ 8870 14116
= 14234 14235
spec 14217 14071 14218
spec 14236 14089 14237
* 64 7371
* 14224 7371
+ 14239 14240
* 8870 7425
* 14227 7425
+ 14242 14243
= 14244 1
+ 14231 14240
+ 14233 14243
= 14247 14234
= 14243 1
+ 14072 14075
+ 14250 14076
+ 14095 14098
+ 14252 1
+ 14095 14130
= 14253 14254
spec 14187 14075 14188
spec 14255 14076 14256
* 14072 7371
* 17 7371
+ 14258 14259
* 14095 7425
* 112 7425
+ 14261 14262
= 14263 1
+ 14250 14259
+ 14252 14262
= 14266 14253
= 14262 1
+ 4545 8882
+ 4369 14094
= 14270 14146
refl 14269
law 14272
subst 14271 4545 17 4554 14273
spec 8998 112 9004
subst 14268 14269 14076 14274 14275
refl 14265
law 14277
subst 14267 14259 14076 14276 14278
+ 1 14262
= 14263 14280
= 14261 1
* 14072 51
* 14072 112
+ 14283 14284
* 14095 51
* 14095 127
+ 14286 14287
= 14288 1
+ 14072 14284
+ 14095 14287
= 14291 14123
= 14287 1
* 8882 112
* 1 14294
* 14094 127
* 5 14296
= 14297 59
* 14094 1
* 112 5474
= 14299 14300
spec 3611 112 3612
spec 14301 112 14302
refl 14295
law 14304
subst 14298 14294 14074 14303 14305
* 14095 1
* 5 14299
= 14307 14308
spec 85 8882 7304
spec 14309 112 14310
subst 14293 14295 14075 14306 14311
refl 14290
law 14313
subst 14292 14284 14075 14312 14314
+ 1 14287
= 14288 14316
spec 53 14072 2099
refl 14285
law 14319
subst 14317 14283 14072 14318 14320
subst 14289 14290 14250 14315 14321
* 14095 289
+ 14286 14307
= 14323 14324
* 3548 8
* 3548 5
* 3548 1
+ 14327 14328
= 14326 14329
all 14330
spec 74 14072 2099
spec 14331 51 14332
spec 14325 112 14333
subst 14282 14285 14250 14322 14334
refl 14260
law 14336
subst 14281 14258 14250 14335 14337
subst 14264 14265 14251 14279 14338
* 14227 1
+ 14307 311
= 14340 14341
* 3559 1
+ 14328 59
= 14343 14344
all 14345
spec 80 14072 2099
spec 14346 17 14347
spec 14342 7371 14348
subst 14249 14260 14251 14339 14349
subst 14249 14251 14089 14257 14350
refl 14246
law 14352
subst 14248 14240 14089 14351 14353
+ 1 14243
= 14244 14355
= 14242 1
* 64 51
* 64 112
+ 14358 14359
* 8870 51
* 8870 127
+ 14361 14362
= 14363 1
+ 64 14359
+ 8870 14362
= 14366 8881
* 8870 1
* 5 70
= 14368 14369
spec 85 5 7304
spec 14370 112 14371
refl 14365
law 14373
subst 14367 14359 14071 14372 14374
+ 1 14362
= 14363 14376
spec 53 64 2099
refl 14360
law 14379
subst 14377 14358 64 14378 14380
subst 14364 14365 14231 14375 14381
* 8870 289
+ 14361 14368
= 14383 14384
* 8882 8
* 8882 5
* 8882 1
+ 14387 14388
= 14386 14389
all 14390
spec 74 64 2099
spec 14391 51 14392
spec 14385 112 14393
subst 14357 14360 14231 14382 14394
refl 14241
law 14396
subst 14356 14239 14231 14395 14397
subst 14245 14246 14232 14354 14398
* 14228 1
+ 14368 14340
= 14400 14401
* 14140 1
+ 14388 59
= 14403 14404
all 14405
spec 80 64 2099
spec 14406 14224 14407
spec 14402 7371 14408
subst 14230 14241 14232 14399 14409
subst 14230 14232 14091 14238 14410
* 14225 356
* 14228 618
= 14413 14400
spec 13864 51 13865
= 1 7437
= 7437 1
= 13651 193
add0 112
law 14419
refl 7404
law 14421
subst 14418 7141 112 14420 14422
addS 112 0
law 14424
subst 14417 7404 356 14423 14425
refl 7401
law 14427
subst 14416 7401 356 14426 14428
subst 4921 7401 7371 14415 14429
refl 14412
law 14431
subst 14414 356 7371 14430 14432
* 1 618
= 14084 14434
= 14083 1
+ 64 14072
+ 14437 17
+ 8870 14095
+ 14439 1
+ 8870 14123
= 14440 14441
spec 14217 14072 14218
spec 14442 17 14443
= 14083 7397
= 14082 1
* 1 14133
* 5 25
+ 8870 59
= 14448 14449
spec 73 5 13529
spec 14450 8882 14451
= 14082 59
= 953 1
= 953 42
spec 7309 17 7310
refl 502
law 14457
subst 14455 406 8882 14456 14458
subst 14454 14140 14133 14149 14459
refl 505
law 14461
subst 14453 502 14133 14460 14462
subst 14446 14447 14437 14452 14463
refl 506
law 14465
subst 14445 505 14437 14464 14466
subst 14436 14438 14225 14444 14467
refl 507
law 14469
subst 14435 506 14225 14468 14470
subst 14223 14412 14226 14433 14471
subst 14223 14226 14091 14411 14472
refl 508
law 14474
subst 14222 507 14091 14473 14475
subst 14087 14092 14081 14221 14476
subst 14086 508 14081 14477 14475
+ 14075 14133
+ 14072 14479
+ 14071 14480
+ 64 14481
+ 17 14482
+ 17 14094
+ 14098 14484
+ 14095 14485
+ 14093 14486
+ 8870 14487
+ 112 14488
= 14489 1
+ 17 14481
+ 64 14491
+ 112 14487
+ 8870 14493
= 14494 8881
= 14493 1
+ 17 14480
+ 14071 14497
+ 112 14486
+ 14093 14499
= 14500 14116
= 14499 1
+ 17 14479
+ 14072 14503
+ 112 14485
+ 14095 14505
= 14506 14123
= 14505 1
+ 14075 14134
+ 112 14484
+ 14098 14510
= 14511 14130
refl 14509
law 14513
subst 14512 14134 14077 14139 14514
+ 112 14130
+ 14098 113
= 14516 14517
spec 7433 14075 7434
spec 14518 14133 14519
subst 14508 14509 14078 14515 14520
refl 14504
law 14522
subst 14507 14503 14078 14521 14523
+ 112 14123
+ 14095 113
= 14525 14526
spec 7433 14072 7434
spec 14527 14479 14528
subst 14502 14504 14079 14524 14529
refl 14498
law 14531
subst 14501 14497 14079 14530 14532
+ 112 14116
+ 14093 113
= 14534 14535
spec 7433 14071 7434
spec 14536 14480 14537
subst 14496 14498 14080 14533 14538
refl 14492
law 14540
subst 14495 14491 14080 14539 14541
+ 112 8881
+ 8870 113
= 14543 14544
spec 7433 64 7434
spec 14545 14481 14546
subst 14490 14492 14081 14542 14547
= 14069 113
= 14068 1
+ 1 1185
+ 51 14551
* 14552 14133
+ 5 7300
+ 51 14554
* 14555 14484
= 14556 1
+ 14071 14250
+ 64 14558
+ 14133 14559
+ 14093 14252
+ 8870 14561
+ 14484 14562
= 14563 1
+ 14075 8882
+ 14072 14565
+ 14071 14566
+ 64 14567
+ 5 14568
+ 14098 14094
+ 14095 14570
+ 14093 14571
+ 8870 14572
+ 17 14573
= 14574 1
+ 5 14567
+ 64 14576
+ 17 14572
+ 8870 14578
= 14579 8881
= 14578 1
+ 5 14566
+ 14071 14582
+ 17 14571
+ 14093 14584
= 14585 14116
= 14584 1
+ 5 14565
+ 14072 14588
+ 17 14570
+ 14095 14590
= 14591 14123
+ 17 14130
+ 14098 25
= 14593 14594
spec 13719 14075 13720
spec 14595 8882 14596
refl 14589
law 14598
subst 14592 14588 14479 14597 14599
+ 17 14123
+ 14095 25
= 14601 14602
spec 13719 14072 13720
spec 14603 14565 14604
subst 14587 14589 14480 14600 14605
refl 14583
law 14607
subst 14586 14582 14480 14606 14608
+ 17 14116
+ 14093 25
= 14610 14611
spec 13719 14071 13720
spec 14612 14566 14613
subst 14581 14583 14481 14609 14614
refl 14577
law 14616
subst 14580 14576 14481 14615 14617
+ 17 8881
+ 8870 25
= 14619 14620
spec 13719 64 13720
spec 14621 14567 14622
subst 14575 14577 14482 14618 14623
+ 8882 14559
+ 5 14625
+ 14094 14562
+ 17 14627
= 14628 25
= 14627 1
+ 8882 14558
+ 64 14631
+ 14094 14561
+ 8870 14633
= 14634 8881
= 14633 1
+ 8882 14250
+ 14071 14637
+ 14094 14252
+ 14093 14639
= 14640 14116
= 14639 1
+ 8882 14075
+ 14072 14643
+ 14094 14098
+ 14095 14645
= 14646 14123
spec 14147 14075 14148
refl 14644
law 14649
subst 14647 14643 14565 14648 14650
+ 14094 14123
+ 14095 14145
= 14652 14653
+ 3547 8
+ 3547 1
+ 5 14656
= 14655 14657
all 14658
spec 34 8882 2099
spec 14659 14072 14660
spec 14654 14075 14661
subst 14642 14644 14566 14651 14662
refl 14638
law 14664
subst 14641 14637 14566 14663 14665
+ 14094 14116
+ 14093 14145
= 14667 14668
spec 14659 14071 14660
spec 14669 14250 14670
subst 14636 14638 14567 14666 14671
refl 14632
law 14673
subst 14635 14631 14567 14672 14674
+ 14094 8881
+ 8870 14145
= 14676 14677
spec 14659 64 14660
spec 14678 14558 14679
subst 14630 14632 14568 14675 14680
refl 14626
law 14682
subst 14629 14625 14568 14681 14683
+ 14484 1
+ 17 14145
= 14685 14686
spec 13390 8882 13391
spec 14687 14559 14688
subst 14564 14626 14569 14684 14689
subst 14564 14569 14482 14624 14690
* 51 14133
* 14551 14133
+ 14692 14693
* 51 14484
* 14554 14484
+ 14695 14696
= 14697 1
+ 14133 14693
+ 14484 14696
= 14700 14685
= 14696 1
+ 14071 14075
+ 14437 14703
+ 14093 14098
+ 14439 14705
= 14706 1
+ 14072 14703
+ 64 14708
+ 14095 14705
+ 8870 14710
= 14711 8881
+ 14095 14116
+ 14093 14123
= 14713 14714
+ 3548 1
+ 5 14716
= 14185 14717
all 14718
spec 34 14072 2099
spec 14719 14071 14720
spec 14715 14075 14721
refl 14709
law 14723
subst 14712 14708 14558 14722 14724
spec 14442 14703 14443
subst 14707 14709 14559 14725 14726
* 1185 14133
+ 14447 14728
* 5 14484
* 7300 14484
+ 14730 14731
= 14732 1
+ 14437 14728
+ 14439 14731
= 14735 14440
= 14731 1
* 1185 5
* 1185 8882
+ 14738 14739
* 7300 17
* 7300 14094
+ 14741 14742
= 14743 1
+ 14071 14739
+ 14093 14742
= 14746 14116
= 14742 1
* 112 8882
* 1 14749
* 127 14094
* 5 14751
= 14752 59
= 14751 1
* 406 112
* 952 127
= 14756 7308
refl 14755
law 14758
subst 14757 406 8882 14456 14759
= 1 14756
* 952 1
* 127 311
= 14762 14763
spec 7319 17 7320
spec 14764 112 14765
subst 14761 14755 14749 14766 14759
subst 14754 14755 14294 14760 14767
subst 14754 14294 14074 14303 14768
refl 14750
law 14770
subst 14753 14749 14074 14769 14771
spec 7303 8882 7305
subst 14748 14750 14075 14772 14773
refl 14745
law 14775
subst 14747 14739 14075 14774 14776
+ 1 14742
= 14743 14778
= 14741 1
* 1 148
* 5 146
= 14782 59
spec 7309 5 7310
refl 14781
law 14785
subst 14783 148 1825 14784 14786
spec 7303 5 7305
subst 14780 14781 14071 14787 14788
refl 14740
law 14790
subst 14779 14738 14071 14789 14791
subst 14744 14745 14703 14777 14792
* 7300 25
+ 14741 7301
= 14794 14795
* 3602 8
* 3602 5
* 3602 1
+ 14798 14799
= 14797 14800
all 14801
spec 74 1185 2099
spec 14802 5 14803
spec 14796 8882 14804
subst 14737 14740 14703 14793 14805
refl 14734
law 14807
subst 14736 14728 14703 14806 14808
+ 1 14731
= 14732 14810
refl 14729
law 14812
subst 14811 14447 14437 14452 14813
subst 14733 14734 14704 14809 14814
* 14554 1
+ 59 7301
= 14816 14817
spec 79 1185 13555
spec 14818 14133 14819
subst 14702 14729 14704 14815 14820
subst 14702 14704 14559 14727 14821
refl 14699
law 14823
subst 14701 14693 14559 14822 14824
+ 1 14696
= 14697 14826
= 14695 1
* 51 8882
+ 218 14829
* 51 14094
+ 8191 14831
= 14832 1
+ 5 14829
+ 17 14831
= 14835 25
spec 56 8882 2099
refl 14834
law 14838
subst 14836 14829 8882 14837 14839
+ 1 14831
= 14832 14841
spec 56 5 2099
refl 14830
law 14844
subst 14842 218 5 14843 14845
subst 14833 14834 14133 14840 14846
* 51 25
+ 8191 55
= 14848 14849
* 51 8
+ 218 55
= 14851 14852
all 14853
spec 74 51 2099
spec 14854 5 14855
spec 14850 8882 14856
subst 14828 14830 14133 14847 14857
refl 14694
law 14859
subst 14827 14692 14133 14858 14860
subst 14698 14699 14560 14825 14861
* 14555 1
+ 55 14816
= 14863 14864
spec 13640 14551 13641
spec 14865 14133 14866
subst 14557 14694 14560 14862 14867
subst 14557 14560 14482 14691 14868
* 14552 502
* 14555 953
= 14871 14863
refl 14870
law 14873
subst 14872 502 14133 14460 14874
* 1 953
= 14068 14876
= 723 1
+ 14551 51
+ 14554 51
= 14880 1
+ 51 1185
+ 1 14882
+ 5 289
+ 51 8
= 14884 14885
spec 34 1 2099
spec 33 51 14887
spec 14886 1185 14888
+ 1185 51
+ 1 14890
+ 7300 51
+ 5 14892
= 14893 8
+ 7300 1
+ 1 7300
= 14895 14896
spec 15 1185 2099
spec 14897 51 14898
refl 14891
law 14900
subst 14894 14890 14882 14899 14901
+ 14554 1
+ 5 14895
= 14903 14904
spec 22 1185 13426
spec 14905 51 14906
subst 14881 14891 14883 14902 14907
subst 14881 14883 14552 14889 14908
s 14551
= 1 14880
+ 14551 0
s 14912
+ 14554 0
s 14914
= 14915 193
add0 14551
law 14917
refl 14913
law 14919
subst 14916 14912 14551 14918 14920
addS 14551 0
law 14922
subst 14881 14913 14910 14921 14923
refl 14879
law 14925
subst 14911 14879 14910 14924 14926
= 723 193
= 625 1
* 7371 1
* 7425 5
= 14931 1
+ 55 311
+ 218 962
= 14934 1
+ 1 311
+ 5 962
= 14937 8
refl 14936
law 14939
subst 14938 311 1185 7311 14940
+ 1 962
= 14934 14942
refl 14933
law 14944
subst 14943 55 1 14003 14945
subst 14935 14936 14551 14941 14946
* 7425 1
+ 55 5474
= 14948 14949
spec 13640 112 13641
spec 14950 1 14951
subst 14932 14933 14551 14947 14952
= 625 64
refl 361
law 14955
subst 14954 356 7371 14430 14956
subst 14929 14930 14551 14953 14957
refl 501
law 14959
subst 14928 361 14551 14958 14960
subst 14878 14910 14879 14927 14961
subst 14878 14879 14552 14909 14962
refl 503
law 14964
subst 14877 501 14552 14963 14965
subst 14550 14870 14553 14875 14966
subst 14550 14553 14482 14869 14967
refl 504
law 14969
subst 14549 503 14482 14968 14970
subst 14070 14483 14081 14548 14971
subst 14070 14081 508 14478 14972
gen 14973
gen 14974
gen 14975
gen 14976
mp 513 14067 14977
intro 14978
imp 480 12866
all 14980
imp 14981 89
all 14982
imp 14983 89
imp 204 14984
all 14985
spec 14985 1 2099
spec 92 1 2099
mp 92 14987 14988
intro 14989
imp 360 12866
all 14991
imp 14992 89
all 14993
imp 14994 89
imp 436 14995
imp 14985 14996
all 14997
= 7 0
imp 14999 89
all 15000
imp 15001 89
imp 15002 491
all 15003
imp 15004 89
all 15005
imp 15006 89
imp 97 15007
ind 14985
s 9434
* 15010 1
* 238 0
s 15012
= 15011 15013
imp 15014 89
all 15015
imp 15016 89
imp 15002 15017
all 15018
spec 15005 0 2099
spec 181 1 2099
imp 97 186
imp 236 15022
= 722 17
imp 15024 89
all 15025
imp 15026 89
imp 108 3350
imp 15027 15028
all 15029
spec 125 193 2099
spec 15030 0 15031
spec 15023 1 15032
mp 15002 15033 2099
mp 97 15034 3835
mp 180 15021 15035
intro 15036
dne 15037
intro 15038
gen 15039
mp 15019 15020 15040
intro 15041
intro 15042
mp 15008 15009 15043
spec 12091 5 12092
mp 102 15045 12094
mp 436 15046 2099
mp 204 2099 15047
* 11592 17
s 15049
= 12876 15050
imp 15051 89
all 15052
imp 15053 89
imp 9755 15054
all 15055
imp 15056 89
all 15057
imp 15058 89
* 441 5
= 15060 13066
imp 15061 89
all 15062
imp 15063 89
imp 15064 89
all 15065
* 571 5
= 15067 13077
imp 15068 89
all 15069
imp 15070 89
imp 15071 89
all 15072
imp 15073 89
imp 985 15074
imp 5357 15075
imp 11590 15076
imp 1380 15077
imp 1493 11636
imp 302 15079
all 15080
* 742 5
s 13102
= 15082 15083
imp 15084 89
all 15085
imp 15086 89
imp 15087 89
all 15088
imp 15089 89
imp 436 15090
imp 11713 15091
imp 15081 15092
imp 2015 15093
all 15094
= 59 747
imp 15096 89
all 15097
imp 15098 89
imp 421 15099
imp 302 15100
all 15101
* 775 5
* 10908 1
s 15104
= 15103 15105
imp 15106 89
all 15107
imp 15108 89
imp 15109 89
all 15110
imp 15111 89
imp 436 15112
imp 432 15113
imp 15102 15114
imp 1742 15115
all 15116
all 15117
spec 457 112 2099
spec 15118 17 15119
spec 15095 17 15120
spec 15078 5 15121
mp 417 15122 2099
mp 428 15123 2099
mp 5353 15124 5389
mp 797 15125 2099
* 13207 17
s 15127
= 13235 15128
imp 15129 89
all 15130
imp 15131 89
imp 9770 15132
all 15133
imp 15134 89
all 15135
imp 15136 89
= 7 846
imp 15138 89
all 15139
imp 15140 89
* 11844 1
* 11875 17
s 15143
= 15142 15144
imp 15145 89
all 15146
imp 15147 89
imp 15141 15148
all 15149
imp 15150 89
all 15151
imp 15152 89
* 127 15128
+ 15154 17
* 13207 15155
s 15156
= 13235 15157
imp 15158 89
all 15159
imp 15160 89
imp 9770 15161
all 15162
* 17 13066
+ 15164 1
spec 15151 15165 2099
* 775 1
= 15167 5
imp 15168 89
all 15169
imp 15170 89
s 13312
* 12925 15172
* 112 15172
+ 15174 5
* 11592 15175
s 15176
= 1 15157
* 13207 1
s 15179
* 127 15180
+ 15181 1
* 13207 15182
s 15183
* 13209 15180
= 15184 15185
* 11875 1
s 15187
* 5 15188
+ 15189 1
* 11875 15190
s 15191
* 11875 5
s 15193
* 15194 15188
= 15192 15195
all 15196
spec 468 11592 2099
spec 15197 112 15198
spec 15186 5 15199
refl 15177
law 15201
subst 15178 15177 15173 15200 15202
imp 2143 89
* 13209 15128
= 13235 15205
imp 15206 89
all 15207
imp 15208 89
* 11875 252
s 15210
= 15167 15211
imp 15212 89
all 15213
imp 15214 89
* 15211 5
= 15167 15216
imp 15217 89
all 15218
imp 15219 89
imp 15215 15220
= 13159 17
imp 15222 89
all 15223
imp 15224 89
= 13159 69
imp 15226 89
all 15227
imp 15228 89
imp 15225 15229
all 15230
* 193 569
s 15232
spec 322 15233 2099
spec 15231 12925 15234
spec 15221 15172 15235
= 15142 15211
imp 15237 89
all 15238
imp 15239 89
imp 2033 15240
spec 15241 1 2099
spec 209 127 12816
spec 325 1 2099
spec 324 127 15244
mp 9770 15245 2099
mp 5656 15243 15246
mp 15204 15247 2099
mp 961 15242 15248
mp 13239 15236 15249
mp 15209 2099 15250
intro 15251
* 11875 112
s 15253
* 15211 15254
= 15142 15255
imp 15256 89
all 15257
imp 15258 89
subst 1737 1 127 2099 4344
* 846 747
s 15261
* 15262 1
= 15263 5
imp 15264 89
all 15265
imp 15266 89
* 15172 12925
= 1 15205
* 13209 1
* 1 13209
= 15270 15271
spec 66 12925 2099
spec 15272 15172 15273
refl 15173
law 15275
subst 15269 15173 15268 15274 15276
* 10878 1
= 15278 15128
imp 15279 89
all 15280
imp 15281 89
= 15263 15254
imp 15283 89
all 15284
imp 15285 89
* 15254 5
= 15263 15287
imp 15288 89
all 15289
imp 15290 89
imp 15286 15291
* 1633 780
s 15293
* 15294 1
= 15295 17
imp 15296 89
all 15297
imp 15298 89
= 15295 69
imp 15300 89
all 15301
imp 15302 89
imp 15299 15303
all 15304
spec 322 10849 2099
spec 15305 15172 15306
spec 15292 12925 15307
* 10849 17
= 15309 15172
spec 15280 17 2099
mp 15310 15311 2099
intro 15312
mp 15282 15308 15313
subst 15267 15268 15173 15277 15314
subst 15259 127 1 15260 15315
mp 15209 2099 15316
intro 15317
mp 15204 15252 15318
intro 15319
dne 15320
subst 15171 15173 15177 15203 15321
intro 15322
gen 15323
mp 15163 15166 15324
intro 15325
mp 15153 2099 15326
intro 15327
gen 15328
mp 15063 2099 15329
intro 15330
dne 15331
mp 15137 2099 15332
intro 15333
gen 15334
mp 15066 15126 15335
intro 15336
dne 15337
mp 15059 2099 15338
intro 15339
gen 15340
mp 14983 15048 15341
intro 15342
dne 15343
intro 15344
intro 15345
gen 15346
mp 14998 15044 15347
mp 14986 14990 15348
intro 15349
intro 15350
gen 15351
gen 15352
mp 500 14979 15353
intro 15354
s 148
* 17 15356
+ 15357 5
* 112 15358
s 15359
= 15360 1
* 17 17
* 5 15362
* 1 15363
+ 9290 8870
+ 15364 15365
+ 51 15366
s 406
* 15368 15356
= 1 15369
= 15369 1
+ 51 8870
+ 51 9290
* 15372 15373
+ 51 8882
+ 51 1825
* 15375 15376
= 15377 1
+ 15364 8870
+ 15373 15379
* 5 14074
+ 15381 8882
+ 15376 15382
= 15383 1
+ 9290 15379
+ 51 15385
+ 1825 15382
+ 51 15387
= 15388 289
+ 15381 1
+ 1825 15390
+ 1825 1
+ 15381 15392
= 15391 15393
+ 3580 8
+ 5 3656
= 15395 15396
all 15397
spec 34 9290 2099
spec 15398 15364 15399
spec 15394 8870 15400
refl 15386
law 15402
subst 15389 15385 15366 15401 15403
+ 15376 1
+ 51 15392
= 15405 15406
+ 3188 1
= 15408 14885
all 15409
spec 23 51 2099
spec 15410 9290 15411
spec 15407 15379 15412
subst 15384 15386 15367 15404 15413
* 51 15373
* 8870 15373
+ 15415 15416
* 51 15376
* 8882 15376
+ 15418 15419
= 15420 1
+ 15373 15416
+ 15376 15419
= 15423 15405
= 15419 1
+ 8870 15364
spec 8885 15364 8886
* 8870 9290
+ 14361 15428
* 8882 51
* 8882 1825
+ 15430 15431
= 15432 1
+ 8870 15428
+ 8882 15431
= 15435 8883
= 15431 1
* 1 15362
* 5 15438
* 5 14073
* 17 15440
= 15441 1
* 64 15362
spec 14370 15362 14371
* 59 15362
* 69 14073
* 1 14073
= 15446 15447
= 70 9290
spec 66 5 2099
spec 15449 1 15450
refl 15445
law 15452
subst 15448 59 64 15451 15453
= 1 15446
* 148 1
* 112 59
= 15456 15457
all 15458
spec 86 5 2099
spec 15459 1 15460
spec 84 15362 15461
subst 15455 15445 15439 15462 15453
subst 15442 15445 15443 15454 15463
subst 15442 15443 15364 15444 15464
* 17 9290
* 5 15466
* 112 1825
* 17 15468
= 15469 70
= 15468 1
* 9290 17
* 1825 1
* 5 311
= 15473 15474
spec 85 17 7304
spec 15475 17 15476
* 70 17
* 148 112
= 15479 1185
spec 8874 1 8875
refl 15478
law 15482
subst 15480 70 9290 15481 15483
= 1 15479
spec 3611 1 3612
spec 15458 17 15486
subst 15485 15478 15466 15487 15483
subst 15471 15478 15472 15484 15488
subst 15471 15472 15438 15477 15489
refl 15467
law 15491
subst 15470 15466 15438 15490 15492
* 17 311
= 14388 15494
spec 15459 17 15460
spec 15495 9290 15496
subst 15437 15467 15439 15493 15497
subst 15437 15439 15364 15465 15498
refl 15434
law 15500
subst 15436 15428 15364 15499 15501
+ 1 15431
= 15432 15503
spec 53 8870 2099
refl 15429
law 15506
subst 15504 14361 8870 15505 15507
subst 15433 15434 15426 15502 15508
* 8882 289
+ 15430 14388
= 15510 15511
* 14094 8
* 14094 5
+ 15514 14299
= 15513 15515
all 15516
spec 74 8870 2099
spec 15517 51 15518
spec 15512 9290 15519
subst 15425 15429 15426 15509 15520
subst 15425 15426 15379 15427 15521
refl 15422
law 15523
subst 15424 15416 15379 15522 15524
+ 1 15419
= 15420 15526
= 15418 1
* 51 51
* 51 9290
+ 15529 15530
* 51 1825
+ 15529 15532
= 15533 1
+ 51 15530
+ 51 15532
= 15536 289
spec 56 9290 2099
refl 15535
law 15539
subst 15537 15530 9290 15538 15540
+ 1 15532
= 15533 15542
spec 56 51 2099
refl 15531
law 15545
subst 15543 15529 51 15544 15546
subst 15534 15535 15373 15541 15547
* 51 289
+ 15529 55
= 15549 15550
spec 14854 51 14855
spec 15551 9290 15552
subst 15528 15531 15373 15548 15553
refl 15417
law 15555
subst 15527 15415 15373 15554 15556
subst 15421 15422 15380 15525 15557
* 15375 1
+ 55 14388
= 15559 15560
spec 13640 8870 13641
spec 15561 15373 15562
subst 15378 15417 15380 15558 15563
subst 15378 15380 15367 15414 15564
* 15372 459
* 15375 15356
= 15567 15559
= 15356 1
+ 9290 51
+ 1 1825
= 15392 15571
spec 15 9290 2099
spec 15572 51 15573
s 9290
+ 1825 51
= 1 15576
= 15576 1
+ 9290 0
s 15579
+ 1825 0
s 15581
= 15582 193
add0 9290
law 15584
refl 15580
law 15586
subst 15583 15579 9290 15585 15587
addS 9290 0
law 15589
subst 15578 15580 15575 15588 15590
refl 15570
law 15592
subst 15577 15570 15575 15591 15593
= 15356 193
refl 459
law 15596
subst 15595 70 9290 15481 15597
subst 15569 15575 15570 15594 15598
subst 15569 15570 15373 15574 15599
refl 15566
law 15601
subst 15568 459 15373 15600 15602
* 1 15356
= 15369 15604
= 15368 1
+ 8870 51
spec 8885 51 8886
s 8870
+ 8882 51
= 1 15610
= 15610 1
+ 8870 0
s 15613
+ 8882 0
s 15615
= 15616 193
add0 8870
law 15618
refl 15614
law 15620
subst 15617 15613 8870 15619 15621
addS 8870 0
law 15623
subst 15612 15614 15609 15622 15624
refl 15607
law 15626
subst 15611 15607 15609 15625 15627
= 15368 193
refl 464
law 15630
subst 15629 69 8870 8876 15631
subst 15606 15609 15607 15628 15632
subst 15606 15607 15372 15608 15633
refl 465
law 15635
subst 15605 464 15372 15634 15636
subst 15371 15566 15374 15603 15637
subst 15371 15374 15367 15565 15638
subst 15370 465 15367 15639 15636
+ 15366 51
+ 1825 8882
+ 15381 15642
+ 15643 51
= 15644 1
+ 51 15365
+ 15364 15646
+ 15381 289
+ 51 15390
= 15648 15649
* 17 14097
+ 15651 8
+ 15651 1
+ 5 15653
= 15652 15654
all 15655
spec 34 15364 2099
spec 15656 51 15657
spec 15650 15365 15658
+ 15365 51
+ 15364 15660
+ 15642 51
+ 15381 15662
= 15663 15390
= 15662 1
+ 9290 15372
+ 1825 289
= 15667 15406
spec 15398 51 15399
spec 15668 8870 15669
+ 9290 15607
+ 1825 15610
= 15672 15392
refl 15671
law 15674
subst 15673 15607 15372 15608 15675
+ 15642 1
+ 1825 8883
= 15677 15678
+ 3580 5
+ 15680 1
= 15681 15395
all 15682
spec 23 9290 2099
spec 15683 8870 15684
spec 15679 51 15685
subst 15665 15671 15666 15676 15686
subst 15665 15666 15646 15670 15687
refl 15661
law 15689
subst 15664 15660 15646 15688 15690
+ 15643 1
+ 15381 15677
= 15692 15693
+ 15651 5
+ 15695 1
= 15696 15652
all 15697
spec 23 15364 2099
spec 15698 15365 15699
spec 15694 51 15700
subst 15645 15661 15647 15691 15701
subst 15645 15647 15367 15659 15702
s 15366
= 1 15644
+ 15366 0
s 15706
+ 15643 0
s 15708
= 15709 193
add0 15366
law 15711
refl 15707
law 15713
subst 15710 15706 15366 15712 15714
addS 15366 0
law 15716
subst 15645 15707 15704 15715 15717
refl 15641
law 15719
subst 15705 15641 15704 15718 15720
= 15360 193
= 15359 1
* 1 8870
+ 15724 5
+ 1 15725
* 17 15726
* 5 8882
+ 15728 17
+ 5 15729
* 112 15730
= 15731 1
* 17 15725
+ 70 15733
* 112 15729
+ 148 15735
= 15736 1
+ 9290 15733
+ 1825 15735
= 15739 15392
= 15735 1
* 17 15724
+ 15742 69
* 112 15728
+ 15744 406
= 15745 1
+ 15364 69
+ 15381 406
= 15748 15390
refl 15747
law 15750
subst 15749 69 8870 8876 15751
= 15745 8990
= 15744 1
* 17 8870
* 1 15755
* 5 14749
= 15757 59
= 14749 1
* 8870 17
spec 15495 17 15496
* 69 17
= 14755 1185
refl 15762
law 15764
subst 15763 69 8870 8876 15765
= 1 14755
* 406 1
* 112 70
= 15768 15769
spec 3611 5 3612
spec 15770 17 15771
subst 15767 15762 15755 15772 15765
subst 15759 15762 15760 15766 15773
subst 15759 15760 15363 15761 15774
refl 15756
law 15776
subst 15758 15755 15363 15775 15777
* 9290 8870
spec 15475 8870 15476
* 70 8870
* 148 8882
= 15782 14072
refl 15781
law 15784
subst 15783 70 9290 15481 15785
= 1 15782
spec 15458 8870 15486
subst 15787 15781 15742 15788 15785
subst 15754 15781 15779 15786 15789
subst 15754 15779 15756 15780 15790
subst 15754 15756 15364 15778 15791
refl 15743
law 15793
subst 15753 15742 15364 15792 15794
subst 15746 15747 15379 15752 15795
+ 15728 1
* 112 15797
+ 15744 311
= 15798 15799
spec 9002 15724 9003
spec 15800 5 15801
subst 15741 15743 15379 15796 15802
refl 15738
law 15804
subst 15740 15733 15379 15803 15805
+ 1 15735
= 15736 15807
refl 15734
law 15809
subst 15808 70 9290 15481 15810
subst 15737 15738 15385 15806 15811
spec 9002 1 9003
spec 13492 15725 15813
subst 15732 15734 15385 15812 15814
subst 15732 15385 15366 15401 15815
= 15359 311
= 15358 1
+ 15725 1
+ 15729 5
= 15820 1
+ 15724 13
+ 15728 8
+ 5 15797
= 15823 15824
* 17 14094
+ 15826 8
+ 15826 1
+ 5 15828
= 15827 15829
all 15830
spec 34 15724 2099
spec 15831 1 15832
spec 15825 5 15833
+ 15724 8
+ 15728 18
= 15836 15797
refl 15835
law 15838
subst 15837 8 13 13678 15839
+ 15729 1
+ 15728 25
= 15841 15842
+ 15826 5
+ 15844 1
= 15845 15827
all 15846
spec 23 15724 2099
spec 15847 5 15848
spec 15843 1 15849
subst 15821 15835 15822 15840 15850
subst 15821 15822 15726 15834 15851
= 15358 13
= 15357 1
* 5 15373
* 17 15376
= 15856 1
+ 5 15724
spec 3208 15724 3209
* 5 9290
+ 13477 15860
* 17 1825
+ 4545 15862
= 15863 1
+ 5 15860
+ 17 15862
= 15866 25
= 15862 1
* 64 17
spec 14370 17 14371
* 59 17
* 69 112
= 15872 1185
refl 15871
law 15874
subst 15873 59 64 15451 15875
= 1 15872
spec 84 17 15461
subst 15877 15871 15860 15878 15875
subst 15868 15871 15869 15876 15879
subst 15868 15869 15724 15870 15880
refl 15865
law 15882
subst 15867 15860 15724 15881 15883
+ 1 15862
= 15863 15885
refl 15861
law 15887
subst 15886 13477 5 7109 15888
subst 15864 15865 15858 15884 15889
spec 13508 9290 13509
subst 15857 15861 15858 15890 15891
subst 15857 15858 15725 15859 15892
= 15357 70
refl 460
law 15895
subst 15894 459 15373 15600 15896
subst 15854 15855 15725 15893 15897
refl 461
law 15899
subst 15853 460 15725 15898 15900
subst 15818 15819 15726 15852 15901
refl 462
law 15903
subst 15817 461 15726 15902 15904
subst 15723 15727 15366 15816 15905
refl 463
law 15907
subst 15722 462 15366 15906 15908
subst 15361 15704 15641 15721 15909
subst 15361 15641 15367 15703 15910
subst 15361 15367 465 15640 15911
gen 15912
gen 15913
gen 15914
mp 469 15355 15915
intro 15916
* 10234 5
* 10849 1
s 15919
= 15918 15920
imp 15921 89
all 15922
imp 15923 89
imp 15924 89
all 15925
imp 15926 89
= 58 252
imp 15928 89
all 15929
spec 11589 193 2099
spec 293 1 2099
mp 293 15931 15932
= 113 127
imp 15934 89
all 15935
imp 15936 89
imp 692 186
imp 5473 15938
spec 15030 17 15031
spec 15939 112 15940
+ 193 5
= 15942 17
spec 478 5 2099
+ 6 17
= 15945 1
+ 51 13
+ 168 5
= 1 15948
= 15948 1
+ 7369 5
= 15951 1
+ 51 18
= 15953 289
refl 14885
law 15955
subst 15954 8 13 13678 15956
+ 7369 1
+ 51 25
= 15958 15959
spec 15410 5 15411
spec 15960 1 15961
subst 15952 14885 15947 15957 15962
= 15948 13
refl 7
law 15965
subst 15964 6 3188 3230 15966
subst 15950 15408 15947 15963 15967
subst 15949 7 15947 15968 15966
+ 289 5
spec 15410 1 15411
spec 15409 5 15971
= 15945 42
refl 15942
law 15974
subst 15973 193 289 3465 15975
subst 15946 15970 15947 15972 15976
subst 15946 15947 7 15969 15977
subst 15946 7 17 2099 15978
mp 15943 15944 15979
intro 15980
mp 480 15941 15981
mp 15937 15982 2099
mp 985 15933 15983
* 11735 5
s 15278
= 15985 15986
imp 15987 89
all 15988
imp 15989 89
imp 15990 89
all 15991
imp 15992 89
* 10234 1
* 10233 10233
* 10233 15995
s 15996
= 15994 15997
imp 15998 89
all 15999
= 289 10233
imp 16001 89
all 16002
imp 16003 89
spec 404 437 2099
= 289 625
imp 16006 89
all 16007
imp 16008 89
imp 302 16009
imp 9383 16010
spec 309 168 2099
spec 16011 252 16012
mp 9379 16013 13044
mp 2015 16014 2099
mp 16004 16005 16015
* 620 747
s 16017
* 16018 5
s 15263
= 16019 16020
imp 16021 89
all 16022
imp 16023 89
imp 16024 89
all 16025
imp 16026 89
* 618 17
* 618 11734
* 16028 16029
+ 16030 5
* 11735 16031
= 16032 15986
imp 16033 89
all 16034
imp 16035 89
* 356 10233
* 5214 16037
+ 16038 1
spec 16025 16039 2099
* 10234 16039
* 10849 16038
s 16042
= 16041 16043
spec 16034 16038 2099
= 16032 1
* 10234 16038
+ 16047 15994
* 11735 16030
+ 16049 15985
= 16050 1
+ 16047 15997
* 11734 11734
* 11734 16053
s 16054
+ 16049 16055
= 16056 1
* 570 16038
s 16058
+ 16047 16059
* 10787 16030
s 16061
+ 16049 16062
= 16063 1
+ 10234 570
* 16065 16038
s 16066
+ 11735 10787
* 16068 16030
s 16069
* 1 16030
s 16071
= 16070 16072
= 1 10878
= 10878 1
+ 356 168
* 16076 569
s 16077
+ 618 356
* 16079 576
s 16080
= 16081 1
+ 10233 570
s 16083
= 1 16068
+ 11735 1
+ 11734 1
s 16087
= 16086 16088
spec 11 10233 2099
spec 16089 570 16090
refl 16065
law 16092
subst 16085 16065 16084 16091 16093
= 16081 193
* 16079 1
+ 628 361
= 16096 16097
+ 620 5
* 16099 1
+ 12309 59
= 16100 16101
all 16102
spec 80 356 2099
spec 16103 168 16104
spec 16098 569 16105
refl 16078
law 16107
subst 16095 16077 16083 16106 16108
subst 16082 16084 16065 16094 16109
s 7195
= 10878 16111
+ 356 17
s 16113
= 1 16079
addS 356 17
law 16116
refl 16076
law 16118
subst 16115 16076 16114 16117 16119
= 620 193
+ 618 112
= 1 16122
refl 16113
law 16124
subst 16123 16113 127 2099 16125
refl 618
law 16127
subst 16121 127 16113 16126 16128
subst 13647 16114 16076 16120 16129
refl 10849
law 16131
subst 16112 618 16076 16130 16132
subst 16075 16078 16065 16110 16133
subst 16074 10849 16065 16134 16132
refl 16067
law 16136
subst 16073 16065 10849 16135 16137
+ 16047 16058
s 16139
+ 16049 16061
s 16141
= 16142 193
= 1 16069
* 16068 1
* 11735 1
* 10787 1
+ 16146 16147
= 16145 16148
+ 16018 5
* 16150 1
* 16018 1
+ 16152 59
= 16151 16153
all 16154
spec 80 10234 2099
spec 16155 570 16156
spec 16149 16038 16157
refl 16066
law 16159
subst 16144 16066 16139 16158 16160
refl 16140
law 16162
subst 16143 16139 16066 16161 16163
addS 16047 16058
law 16165
subst 16064 16140 16067 16164 16166
subst 16064 16067 16043 16138 16167
+ 16049 193
= 16056 16169
= 1 16061
= 16061 1
* 168 5214
* 569 16037
* 16173 16174
* 576 16029
* 1 16176
= 16177 16054
* 356 16028
= 1 16179
= 16179 1
* 356 9446
* 356 17
* 618 16183
= 16184 628
refl 16182
law 16186
subst 16185 9446 569 2099 16187
+ 15728 1825
+ 8870 16189
+ 5 16190
= 1 16184
= 16184 1
+ 5 8870
* 7371 16194
* 7425 14076
= 16196 1
+ 16194 16189
+ 14076 1
+ 17 8883
= 16199 16200
spec 13390 8870 13391
spec 16201 16189 16202
* 51 16194
* 112 16194
+ 16204 16205
* 51 14076
* 127 14076
+ 16207 16208
= 16209 1
+ 16194 16205
+ 14076 16208
= 16212 16199
= 16208 1
+ 1825 15728
= 3656 3581
spec 15 1825 2099
spec 16216 15728 16217
* 112 8870
+ 148 16219
* 127 8882
+ 146 16221
= 16222 1
+ 1825 16219
+ 3580 16221
= 16225 3656
= 16221 1
* 5 406
* 17 952
= 16229 70
refl 16228
law 16231
subst 16230 406 8882 14456 16232
* 1825 17
* 3580 1
* 17 5474
= 16235 16236
spec 15459 112 15460
spec 16237 17 16238
* 148 17
* 146 112
= 16241 1185
refl 16240
law 16243
subst 16242 148 1825 14784 16244
= 1 16241
* 146 1
* 127 70
= 16247 16248
spec 7319 5 7320
spec 16249 17 16250
subst 16246 16240 16219 16251 16244
subst 16227 16240 16234 16245 16252
subst 16227 16234 16228 16239 16253
subst 16227 16228 15728 16233 16254
refl 16224
law 16256
subst 16226 16219 15728 16255 16257
+ 1 16221
= 16222 16259
refl 16220
law 16261
subst 16260 148 1825 14784 16262
subst 16223 16224 16215 16258 16263
* 127 25
+ 146 5474
= 16265 16266
* 252 8
+ 4415 3018
= 16268 16269
all 16270
spec 74 112 2099
spec 16271 5 16272
spec 16267 8870 16273
subst 16214 16220 16215 16264 16274
subst 16214 16215 16189 16218 16275
refl 16211
law 16277
subst 16213 16205 16189 16276 16278
+ 1 16208
= 16209 16280
= 16207 1
* 51 8870
+ 218 16283
+ 8191 14829
= 16285 1
+ 5 16283
+ 17 14829
= 16288 25
spec 56 8870 2099
refl 16287
law 16291
subst 16289 16283 8870 16290 16292
+ 1 14829
= 16285 16294
refl 16284
law 16296
subst 16295 218 5 14843 16297
subst 16286 16287 16194 16293 16298
spec 14850 8870 14856
subst 16282 16284 16194 16299 16300
refl 16206
law 16302
subst 16281 16204 16194 16301 16303
subst 16210 16211 16198 16279 16304
spec 14950 16194 14951
subst 16197 16206 16198 16305 16306
subst 16197 16198 16191 16203 16307
* 7371 9446
* 7425 16183
= 16310 14948
= 16183 1
* 7369 5
* 7371 17
= 16314 1
+ 218 69
+ 8191 406
= 16317 1
+ 5 69
+ 17 406
= 16320 25
refl 16319
law 16322
subst 16321 69 8870 8876 16323
= 16317 8990
refl 16316
law 16326
subst 16325 218 5 14843 16327
subst 16318 16319 16194 16324 16328
= 14930 14933
spec 13640 17 13641
spec 16330 5 16331
subst 16315 16316 16194 16329 16332
= 16183 9290
refl 9446
law 16335
subst 16334 168 7369 7415 16336
subst 16312 16313 16194 16333 16337
refl 16309
law 16339
subst 16311 9446 16194 16338 16340
* 1 16183
= 16184 16342
subst 16343 356 7371 14430 16187
subst 16193 16309 16195 16341 16344
subst 16193 16195 16191 16308 16345
subst 16192 16182 16191 16346 16187
+ 5 1825
* 7369 16348
+ 17 3580
* 7371 16350
= 16351 1
+ 8870 15728
+ 16348 16353
+ 8882 15826
+ 16350 16355
= 16356 1
+ 1825 16353
+ 5 16358
+ 3580 16355
+ 17 16360
= 16361 25
= 16360 1
+ 8870 16215
+ 3580 15826
+ 8882 16365
= 16366 8883
refl 16364
law 16368
subst 16367 16215 16189 16218 16369
+ 3580 8883
+ 8882 3656
= 16371 16372
+ 854 8
+ 5 3657
= 16374 16375
all 16376
spec 34 1825 2099
spec 16377 8870 16378
spec 16373 15728 16379
subst 16363 16364 16190 16370 16380
refl 16359
law 16382
subst 16362 16358 16190 16381 16383
+ 16350 1
+ 17 3656
= 16385 16386
spec 13390 1825 13391
spec 16387 16353 16388
subst 16357 16359 16191 16384 16389
* 51 16348
* 17 16348
+ 16391 16392
* 51 16350
* 112 16350
+ 16394 16395
= 16396 1
+ 16348 16392
+ 16350 16395
= 16399 16385
= 16395 1
+ 69 15862
* 112 3580
+ 406 16403
= 16404 1
+ 8870 15862
+ 8882 16403
= 16407 8883
= 16403 1
* 8870 112
spec 15495 112 15496
* 406 127
= 16412 7308
refl 15872
law 16414
subst 16413 69 8870 8876 16415
= 1 16412
spec 15770 112 15771
subst 16417 15872 15862 16418 16415
subst 16409 15872 16410 16416 16419
subst 16409 16410 15728 16411 16420
refl 16406
law 16422
subst 16408 15862 15728 16421 16423
+ 1 16403
= 16404 16425
refl 16402
law 16427
subst 16426 69 8870 8876 16428
subst 16405 16406 16353 16424 16429
* 112 25
+ 406 311
= 16431 16432
spec 9002 5 9003
spec 16433 1825 16434
subst 16401 16402 16353 16430 16435
refl 16398
law 16437
subst 16400 16392 16353 16436 16438
+ 1 16395
= 16396 16440
= 16394 1
+ 218 15532
* 51 3580
+ 8191 16444
= 16445 1
+ 5 15532
+ 17 16444
= 16448 25
spec 56 1825 2099
refl 16447
law 16451
subst 16449 15532 1825 16450 16452
+ 1 16444
= 16445 16454
refl 16443
law 16456
subst 16455 218 5 14843 16457
subst 16446 16447 16348 16453 16458
spec 14850 1825 14856
subst 16442 16443 16348 16459 16460
refl 16393
law 16462
subst 16441 16391 16348 16461 16463
subst 16397 16398 16354 16439 16464
spec 16330 16348 16331
subst 16352 16393 16354 16465 16466
subst 16352 16354 16191 16390 16467
* 7369 5214
* 7371 16028
= 16470 14930
= 16028 1
* 7371 5
* 7425 17
= 16474 1
+ 218 148
+ 8191 146
= 16477 1
+ 5 148
+ 17 146
= 16480 25
refl 16479
law 16482
subst 16481 148 1825 14784 16483
+ 1 146
= 16477 16485
refl 16476
law 16487
subst 16486 218 5 14843 16488
subst 16478 16479 16348 16484 16489
spec 14950 5 14951
subst 16475 16476 16348 16490 16491
= 16028 9290
refl 5214
law 16494
subst 16493 356 7371 14430 16495
subst 16472 16473 16348 16492 16496
refl 16469
law 16498
subst 16471 5214 16348 16497 16499
* 1 16028
= 16179 16501
refl 16173
law 16503
subst 16502 168 7369 7415 16504
subst 16181 16469 16349 16500 16505
subst 16181 16349 16191 16468 16506
subst 16181 16191 16182 16347 16507
subst 16181 16182 10233 16188 16508
subst 16180 16173 10233 16509 16504
* 11734 1
= 16511 16054
= 1 16176
= 16176 1
* 569 356
* 16515 10233
* 576 618
* 16517 11734
* 1 11734
= 16518 16519
= 1747 7195
spec 66 569 2099
spec 16521 356 16522
refl 16516
law 16524
subst 16520 16515 10233 16523 16525
= 1 16518
* 16517 1
* 576 628
= 16528 16529
* 2704 1
* 747 59
= 16531 16532
all 16533
spec 86 569 2099
spec 16534 356 16535
spec 16530 10233 16536
subst 16527 16516 16174 16537 16525
subst 16514 16516 15995 16526 16538
refl 16174
law 16540
subst 16513 16174 15995 16539 16541
refl 15996
law 16543
subst 16512 15995 16174 16542 16544
subst 16178 10233 16173 16510 16545
* 16028 1
* 10787 16547
* 16179 1747
= 16548 16549
* 10833 59
* 625 4955
= 16551 16552
all 16553
* 8105 59
* 1158 70
= 16555 16556
all 16557
all 16558
spec 412 168 2099
spec 16559 569 16560
spec 16554 5214 16561
spec 16550 16037 16562
subst 16172 16175 15996 16546 16563
refl 16058
law 16565
subst 16171 16058 15996 16564 16566
refl 16052
law 16568
subst 16170 15996 16058 16567 16569
subst 16057 16060 16043 16168 16570
+ 16049 1
= 16050 16572
refl 16048
law 16574
subst 16573 15994 15997 2099 16575
subst 16051 16052 16043 16571 16576
+ 16030 1
* 11735 16578
+ 16049 16146
= 16579 16580
* 16018 8
+ 16019 16152
= 16582 16583
all 16584
spec 74 10234 2099
spec 16585 16038 16586
spec 16581 1 16587
subst 16046 16048 16043 16577 16588
mp 16044 16045 16589
intro 16590
mp 16036 16040 16591
intro 16592
mp 16027 2099 16593
intro 16594
gen 16595
mp 16000 16016 16596
intro 16597
dne 16598
mp 15993 2099 16599
intro 16600
gen 16601
mp 15930 15984 16602
intro 16603
dne 16604
mp 15927 2099 16605
intro 16606
gen 16607
mp 435 2099 16608
intro 16609
dne 16610
intro 16611
intro 16612
intro 16613
intro 16614
gen 16615
gen 16616
gen 16617
gen 16618
mp 458 15917 16619
intro 16620
* 952 69
= 16622 1
* 112 83
* 112 69
* 127 16625
= 16626 1
* 112 14369
* 146 148
= 1 16629
spec 16249 70 16250
refl 408
law 16632
subst 16630 408 16628 16631 16633
= 16626 5474
= 16625 1
* 17 148
= 1 16637
= 16637 1
= 16637 70
refl 14369
law 16641
subst 16640 70 9290 15481 16642
subst 16639 15860 15724 15881 16643
subst 16638 14369 15724 16644 16642
* 17 64
= 16219 1
* 1 69
= 16228 59
refl 16648
law 16650
subst 16649 69 8870 8876 16651
* 9290 5
spec 15475 5 15476
* 70 5
= 16240 9290
refl 16655
law 16657
subst 16656 70 9290 15481 16658
= 1 16240
spec 15458 5 15486
subst 16660 16655 16646 16661 16658
subst 16647 16655 16653 16659 16662
subst 16647 16653 16648 16654 16663
subst 16647 16648 15724 16652 16664
= 16625 311
refl 83
law 16667
subst 16666 59 64 15451 16668
subst 16636 16646 15724 16665 16669
subst 16636 15724 14369 16645 16670
refl 16624
law 16672
subst 16635 83 14369 16671 16673
subst 16627 16628 408 16634 16674
spec 14764 59 14765
subst 16623 16624 408 16675 16676
gen 16677
gen 16678
gen 16679
gen 16680
mp 413 16621 16681
intro 16682
* 17 15362
s 16684
= 9449 16685
imp 16686 89
all 16687
imp 16688 89
s 59
* 6 16690
= 16691 399
spec 16687 16690 2099
s 64
* 193 16694
* 1 1
* 1 16696
s 16697
= 16695 16698
* 6 5
s 16700
* 10469 16701
= 16702 1
+ 16696 16697
+ 16696 16704
+ 16696 16705
+ 1 16706
+ 1 16707
+ 1 16708
+ 51 16709
+ 51 16710
* 193 193
* 193 16712
s 16713
* 6 6
* 6 16715
s 16716
= 1 16717
= 16717 1
+ 16710 51
+ 397 398
+ 397 16721
+ 397 16722
+ 5 16723
+ 5 16724
+ 5 16725
+ 51 16726
+ 16727 51
= 16728 1
+ 16709 51
+ 51 16730
+ 16726 51
+ 51 16732
= 16733 289
= 16732 1
+ 51 16708
+ 1 16736
spec 14886 16708 14888
+ 16708 51
+ 1 16739
+ 16725 51
+ 5 16741
= 16742 8
= 16741 1
+ 51 16707
+ 1 16745
spec 14886 16707 14888
+ 16707 51
+ 1 16748
+ 16724 51
+ 5 16750
= 16751 8
= 16750 1
+ 51 16706
+ 1 16754
spec 14886 16706 14888
+ 16706 51
+ 1 16757
+ 16723 51
+ 5 16759
= 16760 8
= 16759 1
+ 51 16705
+ 16696 16763
+ 397 289
+ 397 1
+ 51 16766
= 16765 16767
+ 15362 8
+ 15362 1
+ 5 16770
= 16769 16771
all 16772
spec 34 16696 2099
spec 16773 51 16774
spec 16768 16705 16775
+ 16705 51
+ 16696 16777
+ 16722 51
+ 397 16779
= 16780 16766
= 16779 1
+ 51 16704
+ 16696 16783
spec 16768 16704 16775
+ 16704 51
+ 16696 16786
+ 16721 51
+ 397 16788
= 16789 16766
= 16788 1
+ 51 16697
+ 16696 16792
spec 16768 16697 16775
+ 16697 51
+ 16696 16795
+ 398 51
+ 397 16797
= 16798 16766
+ 398 1
+ 1 398
= 16800 16801
spec 15 16697 2099
spec 16802 51 16803
refl 16796
law 16805
subst 16799 16795 16792 16804 16806
+ 16721 1
+ 397 16800
= 16808 16809
+ 15362 5
+ 16811 1
= 16812 16769
all 16813
spec 23 16696 2099
spec 16814 16697 16815
spec 16810 51 16816
subst 16791 16796 16793 16807 16817
subst 16791 16793 16783 16794 16818
refl 16787
law 16820
subst 16790 16786 16783 16819 16821
+ 16722 1
+ 397 16808
= 16823 16824
spec 16814 16704 16815
spec 16825 51 16826
subst 16782 16787 16784 16822 16827
subst 16782 16784 16763 16785 16828
refl 16778
law 16830
subst 16781 16777 16763 16829 16831
+ 16723 1
+ 397 16823
= 16833 16834
spec 16814 16705 16815
spec 16835 51 16836
subst 16762 16778 16764 16832 16837
subst 16762 16764 16754 16776 16838
refl 16758
law 16840
subst 16761 16757 16754 16839 16841
+ 16724 1
+ 5 16833
= 16843 16844
spec 22 16706 13426
spec 16845 51 16846
subst 16753 16758 16755 16842 16847
subst 16753 16755 16745 16756 16848
refl 16749
law 16850
subst 16752 16748 16745 16849 16851
+ 16725 1
+ 5 16843
= 16853 16854
spec 22 16707 13426
spec 16855 51 16856
subst 16744 16749 16746 16852 16857
subst 16744 16746 16736 16747 16858
refl 16740
law 16860
subst 16743 16739 16736 16859 16861
+ 16726 1
+ 5 16853
= 16863 16864
spec 22 16708 13426
spec 16865 51 16866
subst 16735 16740 16737 16862 16867
subst 16735 16737 16710 16738 16868
refl 16731
law 16870
subst 16734 16730 16710 16869 16871
+ 16727 1
+ 51 16863
= 16873 16874
spec 15410 16709 15411
spec 16875 51 16876
subst 16729 16731 16711 16872 16877
s 16710
= 1 16728
+ 16710 0
s 16881
+ 16727 0
s 16883
= 16884 193
add0 16710
law 16886
refl 16882
law 16888
subst 16885 16881 16710 16887 16889
addS 16710 0
law 16891
subst 16729 16882 16879 16890 16892
refl 16720
law 16894
subst 16880 16720 16879 16893 16895
= 16717 193
= 16716 1
+ 1 16696
+ 1 16899
+ 51 16900
* 289 16901
+ 5 397
+ 5 16903
+ 51 16904
* 3188 16905
= 16906 1
+ 1 16705
+ 16901 16908
+ 5 16722
+ 16905 16910
= 16911 1
+ 16900 16908
+ 51 16913
+ 16904 16910
+ 51 16915
= 16916 289
= 16915 1
+ 16899 16908
+ 1 16919
+ 16903 16910
+ 5 16921
= 16922 8
= 16921 1
+ 16696 16908
+ 1 16925
+ 397 16910
+ 5 16927
= 16928 8
+ 397 8
+ 5 16766
= 16930 16931
spec 16773 1 16774
spec 16932 16705 16933
refl 16926
law 16935
subst 16929 16925 16707 16934 16936
+ 16903 1
= 16938 16931
spec 22 16696 13426
spec 16939 16908 16940
subst 16924 16926 16708 16937 16941
refl 16920
law 16943
subst 16923 16919 16708 16942 16944
+ 16904 1
+ 5 16938
= 16946 16947
spec 22 16899 13426
spec 16948 16908 16949
subst 16918 16920 16709 16945 16950
refl 16914
law 16952
subst 16917 16913 16709 16951 16953
+ 16905 1
+ 51 16946
= 16955 16956
spec 15410 16900 15411
spec 16957 16908 16958
subst 16912 16914 16710 16954 16959
* 51 16901
* 1 16901
+ 16961 16962
* 51 16905
* 5 16905
+ 16964 16965
= 16966 1
+ 16901 16962
+ 16905 16965
= 16969 16955
= 16965 1
* 1 16900
+ 52 16972
* 5 16904
+ 13477 16974
= 16975 1
+ 1 16972
+ 5 16974
= 16978 8
= 16974 1
* 1 16899
+ 16696 16981
* 5 16903
+ 397 16983
= 16984 16766
* 5 8
+ 397 59
= 16986 16987
spec 73 1 13529
spec 16988 16696 16989
refl 16982
law 16991
subst 16985 16981 16704 16990 16992
spec 16988 16899 16989
subst 16980 16982 16705 16993 16994
refl 16977
law 16996
subst 16979 16972 16705 16995 16997
+ 1 16974
= 16975 16999
refl 16973
law 17001
subst 17000 52 1 13537 17002
subst 16976 16977 16908 16998 17003
spec 13544 16900 13545
subst 16971 16973 16908 17004 17005
refl 16968
law 17007
subst 16970 16962 16908 17006 17008
+ 1 16965
= 16966 17010
= 16964 1
* 51 16900
+ 15529 17013
* 51 16904
+ 15529 17015
= 17016 1
+ 51 17013
+ 51 17015
= 17019 289
= 17015 1
* 51 16899
+ 55 17022
* 51 16903
+ 218 17024
= 17025 1
+ 1 17022
+ 5 17024
= 17028 8
= 17024 1
* 51 16696
+ 55 17031
* 51 397
+ 218 17033
= 17034 1
+ 1 17031
+ 5 17033
= 17037 8
spec 56 16696 2099
refl 17036
law 17040
subst 17038 17031 16696 17039 17041
+ 1 17033
= 17034 17043
refl 17032
law 17045
subst 17044 55 1 14003 17046
subst 17035 17036 16899 17042 17047
spec 14854 1 14855
spec 14853 16696 17049
subst 17030 17032 16899 17048 17050
refl 17027
law 17052
subst 17029 17022 16899 17051 17053
+ 1 17024
= 17025 17055
refl 17023
law 17057
subst 17056 55 1 14003 17058
subst 17026 17027 16900 17054 17059
spec 14853 16899 17049
subst 17021 17023 16900 17060 17061
refl 17018
law 17063
subst 17020 17013 16900 17062 17064
+ 1 17015
= 17016 17066
refl 17014
law 17068
subst 17067 15529 51 15544 17069
subst 17017 17018 16901 17065 17070
spec 15551 16900 15552
subst 17012 17014 16901 17071 17072
refl 16963
law 17074
subst 17011 16961 16901 17073 17075
subst 16967 16968 16909 17009 17076
spec 13640 1 13641
spec 13639 16901 17078
subst 16907 16963 16909 17077 17079
subst 16907 16909 16710 16960 17080
* 289 16712
* 3188 16715
= 17083 13637
= 16715 1
* 289 289
* 3188 3188
= 17087 1
+ 289 16899
spec 15409 16899 15971
* 1 289
+ 15549 17091
* 51 3188
* 5 3188
+ 17093 17094
= 17095 1
+ 289 17091
+ 3188 17094
= 17098 15408
= 17094 1
+ 52 16696
+ 13477 397
+ 1 397
= 17102 17103
refl 17101
law 17105
subst 17104 52 1 13537 17106
spec 13544 1 13545
subst 17100 17101 16899 17107 17108
refl 17097
law 17110
subst 17099 17091 16899 17109 17111
+ 1 17094
= 17095 17113
= 17093 1
+ 15529 218
= 17116 1
+ 51 55
+ 51 218
= 17119 289
refl 17118
law 17121
subst 17120 55 1 14003 17122
+ 1 218
= 17116 17124
refl 15550
law 17126
subst 17125 15529 51 15544 17127
subst 17117 17118 289 17123 17128
spec 15551 1 15552
subst 17115 15550 289 17129 17130
refl 17092
law 17132
subst 17114 15549 289 17131 17133
subst 17096 17097 17089 17112 17134
spec 13639 289 17078
subst 17088 17092 17089 17135 17136
subst 17088 17089 16901 17090 17137
* 289 193
* 3188 6
= 17140 13637
refl 17139
law 17142
subst 17141 193 289 3465 17143
* 1 6
= 16715 17145
refl 16712
law 17147
subst 17146 193 289 3465 17148
subst 17085 17139 17086 17144 17149
subst 17085 17086 16901 17138 17150
refl 17082
law 17152
subst 17084 16712 16901 17151 17153
* 1 16715
= 16716 17155
refl 16713
law 17157
subst 17156 193 289 3465 17158
subst 16898 17082 16902 17154 17159
subst 16898 16902 16710 17081 17160
refl 16714
law 17162
subst 16897 16713 16710 17161 17163
subst 16719 16879 16720 16896 17164
subst 16719 16720 16711 16878 17165
subst 16718 16714 16711 17166 17163
+ 51 289
+ 51 16899
* 17168 17169
+ 51 3188
+ 51 16903
* 17171 17172
= 17173 1
+ 1 16908
+ 51 17175
+ 17169 17176
+ 5 16910
+ 51 17178
+ 17172 17179
= 17180 1
+ 16899 17176
+ 51 17182
+ 16903 17179
+ 51 17184
= 17185 289
= 17184 1
+ 16696 17176
+ 1 17188
+ 397 17179
+ 5 17190
= 17191 8
= 17190 1
+ 16696 17175
+ 51 17194
+ 397 17178
+ 51 17196
= 17197 289
= 17196 1
spec 16932 16908 16933
subst 17199 16926 16708 16937 17200
refl 17195
law 17202
subst 17198 17194 16708 17201 17203
spec 16768 17175 16775
subst 17193 17195 16736 17204 17205
refl 17189
law 17207
subst 17192 17188 16736 17206 17208
spec 16939 17176 16940
subst 17187 17189 16737 17209 17210
subst 17187 16737 16710 16738 17211
refl 17183
law 17213
subst 17186 17182 16710 17212 17214
+ 17172 1
+ 51 16938
= 17216 17217
spec 15410 16899 15411
spec 17218 17176 17219
subst 17181 17183 16711 17215 17220
* 51 17169
* 289 17169
+ 17222 17223
* 51 17172
* 3188 17172
+ 17225 17226
= 17227 1
+ 17169 17223
+ 17172 17226
= 17230 17216
= 17226 1
+ 1 16704
+ 17169 17233
+ 5 16721
+ 17172 17235
= 17236 1
+ 16899 17233
+ 51 17238
+ 16903 17235
+ 51 17240
= 17241 289
= 17240 1
+ 16696 17233
+ 1 17244
+ 397 17235
+ 5 17246
= 17247 8
spec 16932 16704 16933
refl 17245
law 17250
subst 17248 17244 16908 17249 17251
spec 16939 17233 16940
subst 17243 17245 17175 17252 17253
refl 17239
law 17255
subst 17242 17238 17175 17254 17256
spec 17218 17233 17219
subst 17237 17239 17176 17257 17258
* 1 17169
+ 17222 17260
* 5 17172
+ 17225 17262
= 17263 1
+ 17169 17260
+ 17172 17262
= 17266 17216
= 17262 1
+ 52 16981
+ 13477 16983
= 17270 1
+ 1 16981
+ 5 16983
= 17273 8
refl 17272
law 17275
subst 17274 16981 16704 16990 17276
+ 1 16983
= 17270 17278
refl 17269
law 17280
subst 17279 52 1 13537 17281
subst 17271 17272 17233 17277 17282
spec 13544 16899 13545
subst 17268 17269 17233 17283 17284
refl 17265
law 17286
subst 17267 17260 17233 17285 17287
+ 1 17262
= 17263 17289
= 17225 1
+ 15529 17022
+ 15529 17024
= 17293 1
+ 51 17022
+ 51 17024
= 17296 289
refl 17295
law 17298
subst 17297 17022 16899 17051 17299
= 17293 17055
refl 17292
law 17302
subst 17301 15529 51 15544 17303
subst 17294 17295 17169 17300 17304
spec 15551 16899 15552
subst 17291 17292 17169 17305 17306
refl 17261
law 17308
subst 17290 17222 17169 17307 17309
subst 17264 17265 17234 17288 17310
spec 13639 17169 17078
subst 17232 17261 17234 17311 17312
subst 17232 17234 17176 17259 17313
refl 17229
law 17315
subst 17231 17223 17176 17314 17316
+ 1 17226
= 17227 17318
refl 17224
law 17320
subst 17319 17222 17169 17307 17321
subst 17228 17229 17177 17317 17322
* 17171 1
+ 55 13637
= 17324 17325
spec 13640 289 13641
spec 17326 17169 17327
subst 17174 17224 17177 17323 17328
subst 17174 17177 16711 17221 17329
* 193 1
s 17331
* 17168 17332
* 17171 16701
= 17334 17324
= 16701 1
+ 16899 51
+ 16903 51
= 17338 1
+ 51 16696
+ 1 17340
spec 14886 16696 14888
+ 16696 51
+ 1 17343
+ 397 51
+ 5 17345
= 17346 8
= 16766 17103
spec 15 16696 2099
spec 17348 51 17349
refl 17344
law 17351
subst 17347 17343 17340 17350 17352
spec 16939 51 16940
subst 17339 17344 17341 17353 17354
subst 17339 17341 17169 17342 17355
s 16899
= 1 17338
+ 16899 0
s 17359
+ 16903 0
s 17361
= 17362 193
add0 16899
law 17364
refl 17360
law 17366
subst 17363 17359 16899 17365 17367
addS 16899 0
law 17369
subst 17339 17360 17357 17368 17370
refl 17337
law 17372
subst 17358 17337 17357 17371 17373
= 16701 193
= 16700 1
* 289 1
* 3188 5
= 17378 1
+ 55 16696
+ 218 397
= 17381 17103
refl 17380
law 17383
subst 17382 55 1 14003 17384
spec 13639 1 17078
subst 17379 17380 16899 17385 17386
= 16700 64
refl 17331
law 17389
subst 17388 193 289 3465 17390
subst 17376 17377 16899 17387 17391
refl 17332
law 17393
subst 17375 17331 16899 17392 17394
subst 17336 17357 17337 17374 17395
subst 17336 17337 17169 17356 17396
refl 17333
law 17398
subst 17335 17332 17169 17397 17399
* 1 16701
= 16702 17401
s 193
= 10469 1
+ 289 51
+ 3188 51
= 17406 1
+ 51 3446
+ 51 3207
= 17409 289
refl 17408
law 17411
subst 17410 3446 289 3448 17412
spec 15409 51 15971
subst 17407 17408 17168 17413 17414
s 289
= 1 17406
+ 289 0
s 17418
+ 3188 0
s 17420
= 17421 193
add0 289
law 17423
refl 17419
law 17425
subst 17422 17418 289 17424 17426
addS 289 0
law 17428
subst 17407 17419 17416 17427 17429
refl 17405
law 17431
subst 17417 17405 17416 17430 17432
= 10469 193
refl 17403
law 17435
subst 17434 193 289 3465 17436
subst 17404 17416 17405 17433 17437
subst 17404 17405 17168 17415 17438
* 17403 17332
refl 17440
law 17441
subst 17402 17403 17168 17439 17442
subst 16703 17333 17170 17400 17443
subst 16703 17170 16711 17330 17444
subst 16703 16711 16714 17167 17445
subst 16699 193 5 9735 17446
mp 16692 16693 17447
intro 17448
mp 16689 2099 17449
intro 17450
gen 17451
mp 196 9721 17452
intro 17453
dne 17454
intro 17455
gen 17456
mp 405 16683 17457
intro 17458
spec 198 1 2099
mp 192 17460 9687
intro 17461
gen 17462
mp 396 17459 17463
intro 17464
imp 383 89
all 17466
= 12112 17
imp 17468 89
all 17469
imp 17470 89
imp 17471 89
imp 673 17472
imp 17473 89
imp 17474 89
all 17475
imp 17476 89
* 193 5
spec 373 17478 2099
spec 17477 17 17479
imp 681 89
all 17481
imp 17482 89
spec 17481 1 2099
imp 12119 681
* 438 1
+ 17486 5
= 17487 569
imp 17488 89
all 17489
imp 17490 89
imp 17491 89
imp 9954 17492
imp 17493 89
imp 17494 9963
all 17495
= 376 576
imp 17497 89
all 17498
imp 17499 89
imp 17500 89
imp 242 17501
imp 17502 89
= 576 244
imp 17504 89
all 17505
imp 17506 89
imp 17507 89
imp 242 17508
imp 17509 89
imp 17503 17510
all 17511
all 17512
spec 387 112 2099
spec 17513 17 17514
spec 17496 5 17515
spec 17485 1 17516
mp 383 17517 2099
mp 251 17484 17518
intro 17519
mp 17483 2099 17520
intro 17521
gen 17522
mp 17467 17480 17523
intro 17524
dne 17525
gen 17526
gen 17527
gen 17528
mp 394 17465 17529
intro 17530
mp 382 2099 12258
intro 17532
dne 17533
mp 242 2099 17534
mp 380 2099 2099
intro 17536
intro 17537
mp 382 2099 17538
intro 17539
dne 17540
spec 521 1 2099
= 1 12271
subst 17543 376 127 2099 12279
subst 2371 376 244 12280 17544
mp 245 17542 17545
intro 17546
mp 523 2099 17547
intro 17548
gen 17549
mp 379 17541 17550
intro 17551
dne 17552
mp 248 17535 17553
intro 17554
intro 17555
gen 17556
gen 17557
gen 17558
gen 17559
mp 388 17531 17560
intro 17561
= 362 168
imp 17563 89
all 17564
imp 17565 89
imp 17566 89
imp 360 17567
imp 17568 89
imp 17569 89
all 17570
imp 17571 89
imp 372 17572
all 17573
= 9740 0
imp 17575 89
all 17576
imp 17577 89
imp 17578 89
imp 9739 17579
imp 17580 89
imp 17581 89
all 17582
imp 17583 89
ind 372
+ 58 0
= 17586 0
imp 17587 89
all 17588
imp 17589 89
imp 17590 89
imp 293 17591
imp 17592 89
spec 17582 0 2099
mp 293 2099 15932
* 193 0
+ 17596 0
= 17597 0
spec 17588 0 2099
* 6 0
+ 17600 0
= 17601 1
mul0 193
law 17603
add0 17596
law 17605
subst 17602 17596 0 17604 17606
mp 17598 17599 17607
intro 17608
mp 17590 17595 17609
intro 17610
mp 17593 17594 17611
intro 17612
mp 17584 17585 17613
+ 628 5
= 17615 356
imp 17616 89
all 17617
imp 17618 89
imp 17619 89
imp 9755 17620
imp 17621 89
imp 17622 89
all 17623
imp 17624 89
mp 366 2099 2099
intro 17626
intro 17627
mp 368 2099 17628
intro 17629
dne 17630
+ 12309 5
= 17632 618
imp 17633 89
all 17634
imp 17635 89
imp 17636 89
imp 9770 17637
imp 17638 89
imp 17639 89
all 17640
imp 17641 89
= 6 356
imp 17643 89
= 10176 618
imp 17645 89
all 17646
imp 17647 89
+ 628 168
= 17649 356
imp 17650 89
all 17651
imp 17652 89
imp 17653 89
imp 17648 17654
imp 17655 89
spec 17640 6 2099
imp 3206 89
= 10181 5
imp 17659 89
all 17660
imp 17661 89
imp 17658 17662
imp 3350 17663
spec 210 6 2099
spec 17664 356 17665
mp 11467 17666 2099
mp 17644 17667 2099
mp 17648 2099 17668
+ 361 6
= 17670 168
spec 17651 1 2099
+ 625 168
= 17673 1
s 362
s 12301
= 17676 193
refl 17675
law 17678
subst 17677 362 17 2099 17679
addS 361 5
law 17681
subst 17674 17675 168 17680 17682
mp 17671 17672 17683
intro 17684
mp 17653 17669 17685
intro 17686
mp 17656 17657 17687
intro 17688
mp 17642 2099 17689
intro 17690
+ 628 0
= 17692 356
imp 17693 89
all 17694
imp 17695 89
imp 17696 89
imp 9383 17697
imp 17698 89
spec 17640 0 2099
spec 293 112 2099
mp 9383 2099 17701
* 356 193
+ 17703 0
= 17704 168
spec 17694 193 2099
+ 12723 0
= 17707 1
+ 361 356
= 12568 1
+ 64 1
+ 64 168
= 17711 17712
= 1 618
= 1 168
refl 6
law 17716
subst 17715 6 356 2099 17717
subst 17714 356 6 17718 8898
+ 58 6
refl 17720
law 17721
subst 17713 6 356 17719 17722
subst 17710 17670 168 17683 17723
mulS 356 1
law 17725
add0 17703
law 17727
subst 17708 17703 17709 17726 17728
subst 17708 17709 168 17724 17729
mp 17705 17706 17730
intro 17731
mp 17696 17702 17732
intro 17733
mp 17699 17700 17734
intro 17735
mp 17642 2099 17736
intro 17737
mp 17644 17691 17738
intro 17739
dne 17740
mp 17642 2099 17741
intro 17742
gen 17743
mp 365 17631 17744
intro 17745
dne 17746
intro 17747
mp 368 2099 12459
intro 17749
dne 17750
mp 360 17748 17751
mp 17625 2099 17752
intro 17753
gen 17754
mp 371 2099 17755
intro 17756
dne 17757
intro 17758
gen 17759
mp 17574 17614 17760
gen 17761
mp 374 17562 17762
intro 17763
= 8 356
imp 17765 89
all 17766
imp 17767 89
imp 17768 341
imp 302 17769
all 17770
imp 17771 345
imp 17772 89
imp 17773 89
imp 302 17774
imp 17775 89
imp 17776 89
all 17777
imp 17778 89
imp 353 17779
all 17780
= 8 0
imp 17782 89
all 17783
imp 17784 89
imp 17785 341
imp 302 17786
all 17787
imp 17788 200
imp 17789 89
imp 17790 89
imp 302 17791
imp 17792 89
imp 17793 89
all 17794
imp 17795 89
ind 353
= 59 168
imp 17798 89
all 17799
imp 17800 89
imp 17785 17801
imp 302 17802
all 17803
imp 102 89
imp 17804 17805
imp 17806 89
imp 17807 89
imp 293 17808
imp 17809 89
spec 17794 193 2099
= 289 0
imp 17812 89
all 17813
imp 17814 89
spec 181 0 2099
spec 2842 1 2843
spec 2841 0 17817
mp 302 17818 2099
mp 17785 17819 2099
mp 17815 17816 17820
intro 17821
dne 17822
intro 17823
intro 17824
gen 17825
mp 17804 2099 17826
mp 102 17827 12094
intro 17828
mp 17807 17595 17829
intro 17830
mp 17810 17811 17831
intro 17832
mp 17796 17797 17833
= 8 618
imp 17835 89
all 17836
imp 17837 89
imp 17838 341
imp 302 17839
all 17840
imp 17841 5896
imp 17842 89
imp 17843 89
imp 302 17844
imp 17845 89
imp 17846 89
all 17847
imp 17848 89
* 5 168
= 289 17850
imp 17851 89
all 17852
imp 17853 89
* 17 356
= 59 17855
imp 17856 89
all 17857
imp 17858 89
imp 17768 17859
imp 302 17860
all 17861
= 113 17850
imp 17863 89
all 17864
imp 17865 89
imp 17866 89
imp 17862 17867
imp 17868 89
imp 17869 89
imp 17854 17870
imp 17871 89
spec 17847 17145 2099
spec 308 6 8068
mp 302 17874 2099
spec 293 5 2099
mp 3827 17875 17876
mp 17854 2099 17877
imp 17715 89
= 70 112
imp 17880 89
all 17881
imp 17882 89
= 70 148
imp 17884 89
all 17885
imp 17886 89
imp 17883 17887
spec 322 1 2099
spec 321 5 17889
spec 17888 168 17890
imp 421 473
imp 302 17892
spec 17893 1 2099
mp 302 17894 2099
spec 324 17 15244
spec 209 168 12816
mp 17768 17897 2099
mp 17879 17898 2099
mp 360 17896 17899
mp 337 17895 17900
mp 341 17891 17901
mp 17859 2099 17902
intro 17903
= 64 17850
spec 17857 5 2099
= 9290 17855
subst 1737 1 168 2099 4344
* 1 356
= 361 17909
spec 66 168 2099
spec 17910 5 17911
subst 17907 168 1 17908 17912
mp 17905 17906 17913
intro 17914
mp 17859 2099 17915
intro 17916
mp 17879 17904 17917
intro 17918
dne 17919
intro 17920
intro 17921
gen 17922
mp 17862 2099 17923
= 8 17850
imp 17925 89
all 17926
imp 17927 89
spec 6247 17145 6248
mp 121 17929 2099
spec 332 1 2099
spec 331 6 17931
mp 3827 17932 17876
mp 17928 17930 17933
mp 17866 17924 17934
intro 17935
mp 17869 17878 17936
intro 17937
mp 17872 17873 17938
intro 17939
intro 17940
mp 121 2099 2099
intro 17942
intro 17943
mp 346 2099 17944
intro 17945
dne 17946
mp 121 17941 17947
intro 17948
mp 344 2099 2099
intro 17950
intro 17951
mp 346 2099 17952
intro 17953
dne 17954
mp 344 17949 17955
intro 17956
mp 347 2099 2099
intro 17958
intro 17959
mp 349 2099 17960
intro 17961
dne 17962
mp 347 17957 17963
intro 17964
mp 349 2099 11428
intro 17966
dne 17967
mp 302 17965 17968
intro 17969
mp 350 17970 2099
mp 17849 2099 17971
intro 17972
gen 17973
mp 352 2099 17974
intro 17975
dne 17976
intro 17977
gen 17978
mp 17781 17834 17979
gen 17980
mp 355 17764 17981
intro 17982
+ 4545 1
= 17984 69
imp 17985 89
all 17986
imp 17987 89
= 25 4545
imp 17989 89
all 17990
imp 17991 89
= 113 4369
imp 17993 89
all 17994
imp 17995 89
= 4370 5
imp 17997 89
all 17998
imp 17999 89
imp 18000 121
imp 17996 18001
spec 12967 13477 12968
spec 18002 59 18003
= 5 13477
spec 12823 13477 12824
= 1 4545
refl 13477
law 18008
subst 18007 13477 5 7109 18009
mp 18005 18006 18010
mp 17992 18004 18011
= 4370 148
imp 18013 89
all 18014
imp 18015 89
imp 302 18016
imp 5353 18017
all 8710
= 4403 148
imp 18020 89
all 18021
imp 18022 89
imp 108 18023
imp 6253 18024
all 18025
all 18026
spec 157 5 2099
spec 18027 5 18028
spec 18019 51 18029
spec 18018 1 18030
mp 11459 18031 11461
mp 302 18032 2099
mp 17988 18012 18033
intro 18034
gen 18035
gen 18036
mp 333 17983 18037
intro 18038
+ 3211 1
= 18040 3207
imp 18041 89
all 18042
imp 18043 89
= 7450 18
imp 18045 89
all 18046
imp 18047 89
imp 18048 6245
all 18049
spec 166 5 2099
spec 18050 1 18051
spec 164 51 18052
= 169 3207
imp 18054 89
all 18055
imp 18056 89
= 18040 168
imp 18058 89
all 18059
imp 18060 89
+ 7401 1
= 18062 356
imp 18063 89
all 18064
imp 18065 89
= 18062 5
imp 18067 89
all 18068
imp 18069 89
imp 3350 18070
imp 18066 18071
+ 7437 1
= 18073 17
imp 18074 89
all 18075
imp 18076 89
= 18073 5
imp 18078 89
all 18079
imp 18080 89
imp 108 18081
imp 18077 18082
all 18083
spec 125 3207 2099
spec 18084 6 18085
spec 18072 3446 18086
= 3207 6
imp 3213 18070
spec 110 3207 2099
spec 18089 6 18090
subst 17715 6 3188 3230 17717
subst 3213 3188 6 18092 3210
mp 18088 18091 18093
mp 18061 18087 18094
= 7 3207
imp 18096 89
all 18097
imp 18098 89
imp 186 3350
imp 9433 18100
spec 5673 193 5674
spec 18101 3446 18102
mp 173 18103 2099
= 193 3446
imp 3445 186
spec 110 193 2099
spec 18106 3446 18107
subst 3449 3446 289 3448 3463
subst 3445 289 3446 18109 3465
mp 18105 18108 18110
mp 18099 18104 18111
mp 18057 18095 18112
mp 18044 18053 18113
intro 18114
gen 18115
gen 18116
mp 326 18039 18117
intro 18118
= 5474 406
imp 18120 89
all 18121
imp 18122 89
* 112 64
= 18124 69
spec 18121 64 2099
* 127 8870
= 18127 1
* 311 5
* 962 17
= 18130 9290
refl 18129
law 18132
subst 18131 311 17 2099 18133
= 1 18130
spec 3610 5 7321
subst 18135 18129 18124 18136 18133
subst 18128 18129 69 18134 18137
mp 18125 18126 18138
intro 18139
mp 18123 2099 18140
intro 18141
gen 18142
mp 314 2099 18143
intro 18144
dne 18145
intro 18146
gen 18147
gen 18148
gen 18149
mp 323 18119 18150
intro 18151
+ 15529 1
= 18153 69
imp 18154 89
all 18155
imp 18156 89
= 289 15529
imp 18158 89
all 18159
imp 18160 89
= 18153 5
imp 18162 89
all 18163
imp 18164 89
imp 18165 302
imp 18161 18166
spec 2842 15529 2843
spec 18167 59 18168
= 51 15529
= 51 1
imp 18171 302
spec 110 51 2099
spec 18172 15529 18173
= 1 15529
refl 15529
law 18176
subst 18175 15529 51 15544 18177
mp 18170 18174 18178
mp 18161 18169 18179
= 18153 148
imp 18181 89
all 18182
imp 18183 89
imp 302 18184
imp 550 18185
= 13024 962
imp 18187 89
all 18188
imp 18189 89
imp 108 18190
imp 417 18191
all 18192
spec 13039 5 13040
spec 18193 51 18194
spec 18186 1 18195
mp 298 18196 2099
mp 302 18197 2099
mp 18157 18180 18198
intro 18199
intro 18200
gen 18201
gen 18202
mp 310 18152 18203
intro 18204
gen 3836
mp 294 18205 18206
intro 18207
= 51 225
imp 18209 89
all 18210
imp 18211 89
imp 18212 89
imp 223 18213
imp 18214 89
= 51 244
imp 18216 89
all 18217
imp 18218 89
imp 18219 89
imp 242 18220
imp 18221 89
s 7300
+ 18223 1
= 18224 258
imp 18225 89
all 18226
imp 18227 89
+ 263 7300
= 51 18229
imp 18230 89
all 18231
imp 18232 89
imp 18233 89
imp 18228 18234
imp 18235 89
imp 18222 18236
imp 236 18237
all 18238
all 18239
imp 18215 89
imp 18240 18241
imp 18242 89
imp 18243 89
imp 18215 18244
imp 18245 89
imp 18246 89
all 18247
imp 18248 89
spec 285 51 2099
s 15529
= 217 18251
imp 18252 89
all 18253
imp 18254 89
* 1 18251
+ 18256 51
= 51 18257
imp 18258 89
all 18259
imp 18260 89
imp 18261 89
imp 18255 18262
imp 18263 89
* 168 51
s 18265
= 7 18266
imp 18267 89
all 18268
imp 18269 89
* 1 18266
+ 18271 5
= 51 18272
imp 18273 89
all 18274
imp 18275 89
imp 18276 89
imp 18270 18277
imp 18278 89
s 1825
+ 18280 1
* 256 51
s 18282
= 18281 18283
imp 18284 89
all 18285
imp 18286 89
* 1 18283
+ 18288 1825
= 51 18289
imp 18290 89
all 18291
imp 18292 89
imp 18293 89
imp 18287 18294
imp 18295 89
imp 18279 18296
imp 236 18297
all 18298
all 18299
imp 18264 89
imp 18300 18301
imp 18302 89
imp 18303 89
imp 18264 18304
imp 18305 89
spec 18247 51 2099
+ 216 0
= 18308 18251
spec 18253 0 2099
= 18308 1
+ 51 51
= 1 18251
= 18251 1
= 1 18312
= 18312 1
+ 51 0
s 18317
= 18318 193
add0 51
law 18320
refl 18318
law 18322
subst 18319 18317 51 18321 18323
addS 51 0
law 18325
subst 18316 18318 216 18324 18326
refl 18312
law 18328
subst 18315 18312 216 18327 18329
= 18251 193
refl 18251
law 18332
subst 18331 15529 51 15544 18333
subst 18314 216 18312 18330 18334
subst 18313 18251 18312 18335 18333
+ 18312 0
add0 18312
law 18338
= 18308 3451
refl 18308
law 18341
subst 18340 216 18312 18330 18342
subst 18311 18337 18312 18339 18343
subst 18311 18312 18251 18336 18344
mp 18309 18310 18345
intro 18346
mp 18255 2099 18347
* 0 18251
+ 18349 51
= 51 18350
spec 18259 0 2099
= 1 18350
= 18350 1
+ 0 51
spec 3 51 2099
= 18350 3446
= 18349 1
* 0 18312
spec 49 18312 2099
= 18349 48
refl 18349
law 18362
subst 18361 18251 18312 18335 18363
subst 18358 18359 0 18360 18364
refl 18350
law 18366
subst 18357 18349 0 18365 18367
subst 18354 18355 51 18356 18368
subst 18353 18350 51 18369 18367
mp 18351 18352 18370
intro 18371
mp 18261 18348 18372
intro 18373
mp 18264 2099 18374
mp 18300 2099 11517
mp 18264 18376 18374
intro 18377
mp 18303 18375 18378
intro 18379
mp 18306 18307 18380
intro 18381
mp 18249 18250 18382
intro 18383
gen 18384
mp 288 18208 18385
intro 18386
spec 5673 1 5674
spec 15029 5 18388
spec 10450 1 10451
mp 108 18390 2099
mp 187 18391 2099
mp 186 18389 18392
mp 204 18393 2099
mp 5663 5664 18394
intro 18395
dne 18396
intro 18397
intro 18398
gen 18399
gen 18400
mp 215 18387 18401
intro 18402
mp 192 17460 2099
spec 1023 1 2099
+ 618 5
= 18406 1
= 1 133
refl 135
law 18409
subst 18408 135 17 2099 18410
subst 909 17 135 18411 3847
= 18406 128
+ 51 7397
+ 112 193
+ 127 6
= 1 18416
= 18416 1
+ 127 3188
= 18419 1
+ 51 7449
= 18421 289
spec 13864 1 13865
refl 7428
law 18424
subst 18422 113 7397 18423 18425
+ 127 289
+ 51 128
= 18427 18428
spec 13876 51 13877
spec 18429 1 18430
subst 18420 7428 18414 18426 18431
= 18416 128
refl 18415
law 18434
subst 18433 193 289 3465 18435
subst 18418 7427 18414 18432 18436
subst 18417 18415 18414 18437 18435
+ 7371 1
+ 7425 5
= 18440 1
+ 7425 1
= 18442 18428
spec 15410 112 15411
spec 18443 1 18444
subst 18441 7428 18414 18426 18445
= 18406 13
refl 722
law 18448
subst 18447 356 7371 14430 18449
subst 18407 18439 18414 18446 18450
subst 18407 18414 18415 18438 18451
subst 18413 193 5 9735 18452
subst 18407 135 17 18412 18453
mp 15024 18405 18454
intro 18455
mp 1025 2099 18456
intro 18457
gen 18458
mp 196 18404 18459
intro 18460
dne 18461
mp 15027 2099 18462
intro 18463
= 112 113
subst 18465 0 1 5444 7147
subst 2288 25 5 2099 18466
mp 37 2099 18467
intro 18468
dne 18469
mp 15027 2099 18470
intro 18471
mp 192 18464 18472
intro 18473
dne 18474
mp 15027 2099 18475
intro 18476
gen 18477
mp 107 2099 18478
intro 18479
dne 18480
intro 18481
intro 18482
gen 18483
gen 18484
mp 211 18403 18485
intro 18486
= 8 168
imp 18488 89
all 18489
imp 18490 89
imp 1202 18491
all 18492
imp 206 18493
all 18494
imp 97 89
imp 18496 17785
all 18497
ind 206
mp 97 2099 3835
intro 18500
dne 18501
intro 18502
gen 18503
mp 18498 18499 18504
= 25 356
imp 18506 89
all 18507
imp 18508 89
spec 175 1 2099
spec 174 17 18510
imp 5896 421
spec 18512 1 2099
imp 692 9405
spec 175 17 2099
spec 18514 1 18515
mp 121 18516 2099
subst 1518 193 5 9735 18517
mp 15027 2099 18518
intro 18519
mp 345 18513 18520
mp 337 18511 18521
subst 17838 193 5 9735 18522
mp 18509 2099 18523
intro 18524
gen 18525
mp 196 18404 18526
intro 18527
dne 18528
mp 18491 2099 18529
intro 18530
spec 97 6 2099
subst 17768 0 1 5444 18532
mp 18491 2099 18533
intro 18534
mp 192 18531 18535
intro 18536
dne 18537
intro 18538
gen 18539
intro 18540
gen 18541
mp 18495 18505 18542
mp 207 18487 18543
intro 18544
= 193 0
imp 18546 89
= 6 193
imp 18548 89
all 18549
imp 18550 89
imp 18547 18551
imp 198 18552
all 18553
= 0 0
imp 18555 89
= 0 193
imp 18557 89
all 18558
imp 18559 89
imp 18556 18560
ind 198
mp 18555 2099 4168
intro 18563
dne 18564
intro 18565
mp 18561 18562 18566
= 193 193
spec 18549 1 2099
refl 193
law 18570
mp 18568 18569 18571
intro 18572
intro 18573
intro 18574
gen 18575
mp 18554 18567 18576
mp 199 18545 18577
intro 18578
mp 186 18389 2099
spec 110 1 2099
spec 109 5 18581
subst 929 5 1 2099 7291
mp 1737 18582 18583
mp 204 18580 18584
mp 5663 5664 18585
intro 18586
intro 18587
gen 18588
gen 18589
mp 190 18579 18590
intro 18591
nz 1
law 18593
+ 5 193
= 18595 3214
+ 1 6
= 18597 3451
= 6 0
imp 18598 18599
= 3234 13
= 168 5
imp 18601 18602
all 18603
spec 46 193 2099
spec 18604 0 18605
spec 18600 5 18606
+ 17 6
= 18608 1
= 1 3216
refl 3214
law 18611
subst 18610 3214 5 3220 18612
subst 15950 5 3214 18613 2099
+ 17 3188
= 18615 1
+ 17 289
= 18617 15959
spec 13719 51 13720
spec 18618 1 18619
subst 18616 14885 15947 15957 18620
= 18608 25
refl 18595
law 18623
subst 18622 193 289 3465 18624
subst 18609 14884 15947 18621 18625
subst 18609 15947 7 15969 18626
subst 18609 7 3214 18614 18627
mp 18596 18607 18628
mp 18546 18594 18629
mp 89 2099 18630
intro 18631
gen 18632
mp 179 2099 18633
intro 18634
dne 18635
intro 18636
gen 18637
mp 182 18592 18638
intro 18639
spec 9431 1 2099
= 9083 193
= 1 135
refl 25
law 18644
subst 18643 25 5 2099 18645
subst 929 5 25 18646 7291
= 9083 1
+ 51 42
s 25
= 1 9084
= 9084 1
+ 42 51
+ 5 112
+ 18654 51
= 18655 1
+ 1 7369
spec 14886 17 14888
+ 1 3211
+ 5 7401
= 18660 8
refl 18659
law 18662
subst 18661 3211 7369 7400 18663
+ 18654 1
= 18665 13717
spec 22 17 13426
spec 18666 51 18667
subst 18656 18659 18657 18664 18668
subst 18656 18657 18649 18658 18669
s 42
= 1 18655
+ 42 0
s 18673
+ 18654 0
s 18675
= 18676 193
add0 42
law 18678
refl 18674
law 18680
subst 18677 18673 42 18679 18681
addS 42 0
law 18683
subst 18656 18674 18671 18682 18684
refl 18653
law 18686
subst 18672 18653 18671 18685 18687
= 9084 193
spec 7398 1 7399
refl 18650
law 18691
subst 18689 25 42 18690 18692
subst 18652 18671 18653 18688 18693
subst 18652 18653 18649 18670 18694
subst 18651 18650 18649 18695 18692
+ 7371 5
= 18697 1
+ 51 135
= 18699 289
refl 15959
law 18701
subst 18700 25 42 18690 18702
= 18439 7428
spec 15410 17 15411
spec 18704 1 18705
subst 18698 15959 18649 18703 18706
= 9083 13
refl 169
law 18709
subst 18708 168 7369 7415 18710
subst 18648 15958 18649 18707 18711
subst 18648 18649 18650 18696 18712
subst 18642 25 5 18647 18713
mp 170 18641 18714
intro 18715
mp 9433 2099 18716
intro 18717
gen 18718
mp 107 2099 18719
intro 18720
dne 18721
intro 18722
gen 18723
gen 18724
mp 176 18640 18725
intro 18726
spec 130 1 2099
+ 113 5
= 18729 18
= 7450 113
= 7449 112
imp 18731 18732
= 10995 8
= 10994 5
imp 18734 18735
all 18736
spec 40 113 2099
spec 18737 17 18738
spec 18733 5 18739
+ 7449 17
= 18741 1
+ 1 18654
+ 133 5
= 1 18744
= 18744 1
+ 7364 5
= 18747 1
+ 5 7397
spec 32 112 13735
+ 17 7449
= 18751 25
refl 13717
law 18753
subst 18752 113 7397 18423 18754
+ 7364 1
+ 17 128
= 18756 18757
spec 13390 112 13391
spec 18758 1 18759
subst 18748 13717 18749 18755 18760
subst 18748 18749 18743 18750 18761
= 18744 13
spec 13864 5 13865
refl 159
law 18765
subst 18763 135 18654 18764 18766
subst 18746 18665 18743 18762 18767
subst 18745 159 18743 18768 18766
+ 7397 5
+ 5 127
+ 18771 17
= 18772 1
+ 1 135
+ 5 133
= 18775 8
refl 18774
law 18777
subst 18776 135 18654 18764 18778
+ 18771 1
= 18780 7431
spec 22 112 13426
spec 18781 5 18782
subst 18773 18774 18743 18779 18783
= 18741 42
refl 18729
law 18786
subst 18785 113 7397 18423 18787
subst 18742 18770 18743 18784 18788
subst 18742 18743 159 18769 18789
subst 18742 159 18 2099 18790
mp 18730 18740 18791
mp 114 18728 18792
intro 18793
mp 132 2099 18794
intro 18795
gen 18796
mp 162 2099 18797
intro 18798
dne 18799
intro 18800
gen 18801
gen 18802
gen 18803
mp 167 18727 18804
intro 18805
= 2034 146
imp 18807 89
all 18808
imp 18809 89
= 2017 1282
imp 18811 89
all 18812
imp 18813 89
+ 1825 5474
+ 1282 18815
= 18816 146
spec 18812 18815 2099
+ 3580 64
+ 2016 18819
= 18820 1185
= 1 13281
refl 532
law 18823
subst 18822 532 127 2099 18824
subst 2183 127 532 18825 2620
* 13281 5
+ 3580 18827
+ 2016 18828
* 13281 1
= 18829 18830
= 1 7449
refl 113
law 18833
subst 18832 113 17 2099 18834
subst 909 17 113 18835 3847
= 18829 1
+ 1825 854
+ 3183 18838
+ 64 18839
* 532 113
* 13281 7449
= 1 18842
= 18842 1
+ 5 252
* 18845 7397
+ 17 569
* 18847 18771
= 18848 1
+ 64 1825
+ 3183 854
+ 18850 18851
+ 8870 3580
+ 1064 3867
+ 18853 18854
= 18855 1
+ 1825 18851
+ 64 18857
+ 3580 18854
+ 8870 18859
= 18860 8881
+ 3580 3191
+ 1064 3656
= 18862 18863
spec 16377 3183 16378
spec 18864 854 18865
refl 18858
law 18867
subst 18861 18857 18839 18866 18868
+ 18853 1
+ 8870 3656
= 18870 18871
spec 14217 1825 14218
spec 18872 18851 18873
subst 18856 18858 18840 18869 18874
* 5 7397
* 252 7397
+ 18876 18877
* 17 18771
* 569 18771
+ 18879 18880
= 18881 1
+ 18850 18877
+ 18853 18880
= 18884 18870
= 18880 1
+ 3018 1282
+ 2275 2016
= 18888 1
+ 3183 1282
+ 1064 2016
= 18891 3191
spec 3238 112 3239
refl 18890
law 18894
subst 18892 1282 854 18893 18895
+ 1 2016
= 18888 18897
refl 18887
law 18899
subst 18898 3018 3183 3240 18900
subst 18889 18890 18851 18896 18901
spec 3650 112 3651
subst 18886 18887 18851 18902 18903
refl 18883
law 18905
subst 18885 18877 18851 18904 18906
+ 1 18880
= 18881 18908
= 18879 1
+ 59 1825
+ 69 3580
= 18912 3581
refl 18911
law 18914
subst 18913 59 64 15451 18915
spec 13493 1 13494
spec 72 112 18917
subst 18910 18911 18850 18916 18918
refl 18878
law 18920
subst 18909 18876 18850 18919 18921
subst 18882 18883 18852 18907 18922
* 18847 1
+ 70 3236
= 18924 18925
* 135 1
+ 311 59
= 18927 18928
all 18929
spec 80 5 2099
spec 18930 252 18931
spec 18926 7397 18932
subst 18849 18878 18852 18923 18933
subst 18849 18852 18840 18875 18934
* 18845 113
* 18847 7449
= 18937 18924
refl 18936
law 18939
subst 18938 113 7397 18423 18940
* 1 7449
= 18842 18942
spec 3411 5 3412
refl 18841
law 18945
subst 18943 532 18845 18944 18946
subst 18844 18936 18846 18941 18947
subst 18844 18846 18840 18935 18948
subst 18843 18841 18840 18949 18946
+ 3183 1825
+ 64 18951
+ 854 18952
+ 1064 3580
+ 8870 18954
+ 3867 18955
= 18956 1
+ 854 18951
+ 64 18958
+ 3867 18954
+ 8870 18960
= 18961 8881
= 18960 1
+ 854 1825
+ 3183 18964
+ 3867 3580
+ 1064 18966
= 18967 3191
+ 3867 1
+ 1 3867
= 18969 18970
spec 15 854 2099
spec 18971 1825 18972
refl 18965
law 18974
subst 18968 18964 18838 18973 18975
+ 3867 3191
+ 1064 18969
= 18977 18978
+ 9924 8
+ 9924 1
+ 5 18981
= 18980 18982
all 18983
spec 34 854 2099
spec 18984 3183 18985
spec 18979 1825 18986
subst 18963 18965 18839 18976 18987
refl 18959
law 18989
subst 18962 18958 18839 18988 18990
+ 3867 8881
+ 8870 18969
= 18992 18993
spec 18984 64 18985
spec 18994 18951 18995
subst 18957 18959 18840 18991 18996
* 532 1
+ 1825 18998
+ 854 18999
+ 3867 18828
= 19001 18969
= 18828 1
+ 64 3183
+ 1825 19004
+ 8870 1064
+ 3580 19006
= 19007 1
+ 1825 3183
+ 64 19009
+ 3580 1064
+ 8870 19011
= 19012 8881
spec 16216 3183 16217
refl 19010
law 19015
subst 19013 19009 18951 19014 19016
+ 3580 8881
= 19018 18871
spec 16377 64 16378
spec 19019 3183 19020
subst 19008 19010 18952 19017 19021
= 18828 3656
= 18827 1
* 18845 1
* 18847 5
= 19026 1
+ 59 3018
+ 69 2275
= 19029 1
+ 64 3018
+ 8870 2275
= 19032 8881
refl 19031
law 19034
subst 19033 3018 3183 3240 19035
= 19029 3425
refl 19028
law 19038
subst 19037 59 64 15451 19039
subst 19030 19031 19004 19036 19040
spec 18926 1 18932
subst 19027 19028 19004 19041 19042
= 18827 64
refl 18998
law 19045
subst 19044 532 18845 18944 19046
subst 19024 19025 19004 19043 19047
refl 18999
law 19049
subst 19023 18998 19004 19048 19050
subst 19003 19005 18952 19022 19051
refl 19000
law 19053
subst 19002 18999 18952 19052 19054
+ 1 18828
= 18829 19056
+ 1282 18999
refl 19058
law 19059
subst 19057 1282 854 18893 19060
subst 18837 19000 18953 19055 19061
subst 18837 18953 18840 18997 19062
subst 18837 18840 18841 18950 19063
subst 18831 113 17 18836 19064
subst 18821 532 127 18826 19065
mp 18817 18818 19066
intro 19067
mp 18814 2099 19068
intro 19069
gen 19070
mp 116 2099 19071
intro 19072
dne 19073
mp 18810 2099 19074
intro 19075
gen 19076
mp 131 2099 19077
intro 19078
dne 19079
intro 19080
intro 19081
gen 19082
gen 19083
gen 19084
gen 19085
mp 158 18806 19086
intro 19087
+ 7361 1
= 19089 133
imp 19090 89
all 19091
imp 19092 89
+ 1285 1
= 19094 7361
imp 19095 89
all 19096
imp 19097 89
+ 7361 8
= 19099 133
spec 19096 8 2099
+ 1285 18
= 19102 7397
+ 13281 1
= 19102 19104
= 19102 1
+ 5 7422
+ 1 19107
+ 532 113
+ 13281 7449
= 1 19110
= 19110 1
+ 18845 7397
+ 18847 18771
= 19114 1
+ 1 7422
+ 5 19116
spec 32 7422 13735
+ 252 7397
+ 5 19119
+ 569 18771
+ 17 19121
= 19122 25
= 19121 1
+ 1 7361
+ 5 1285
= 19126 8
spec 3411 112 3412
refl 19125
law 19129
subst 19127 7361 7422 19128 19130
+ 576 8
+ 5 3484
= 19132 19133
all 19134
spec 34 252 2099
spec 19135 1 19136
spec 7389 112 19137
subst 19124 19125 19116 19131 19138
refl 19120
law 19140
subst 19123 19119 19116 19139 19141
+ 18847 1
+ 17 3409
= 19143 19144
spec 13390 252 13391
spec 19145 7397 19146
subst 19115 19120 19117 19142 19147
subst 19115 19117 19108 19118 19148
+ 18845 113
+ 18847 7449
= 19151 19143
refl 19150
law 19153
subst 19152 113 7397 18423 19154
+ 1 7449
= 19110 19156
refl 19109
law 19158
subst 19157 532 18845 18944 19159
subst 19112 19150 19113 19155 19160
subst 19112 19113 19108 19149 19161
subst 19111 19109 19108 19162 19159
+ 7422 13
+ 127 569
+ 19165 13435
= 19166 1
+ 1 18845
+ 112 19168
+ 5 18847
+ 127 19170
= 19171 1
+ 112 18845
+ 1 19173
+ 127 18847
+ 5 19175
= 19176 8
+ 127 25
= 19178 18757
spec 13876 5 13877
spec 19179 252 19180
refl 19174
law 19182
subst 19177 19173 19107 19181 19183
spec 7432 18845 13884
subst 19172 19174 19108 19184 19185
+ 252 13
+ 112 19187
+ 569 13435
+ 127 19189
= 19190 128
= 19189 1
+ 1 532
+ 5 13281
= 19194 8
refl 19193
law 19196
subst 19195 532 18845 18944 19197
spec 7389 5 19137
subst 19192 19193 19168 19198 19199
refl 19188
law 19201
subst 19191 19187 19168 19200 19202
+ 19165 1
+ 127 3409
= 19204 19205
+ 532 1
= 19207 13873
all 19208
spec 23 112 2099
spec 19209 252 19210
spec 19206 13 19211
subst 19167 19188 19169 19203 19212
subst 19167 19169 19108 19186 19213
+ 7422 8
+ 19165 18
= 19216 19204
refl 19215
law 19218
subst 19217 8 13 13678 19219
+ 1 18
= 19102 19221
refl 19099
law 19223
subst 19222 7361 7422 19128 19224
subst 19106 19215 19164 19220 19225
subst 19106 19164 19108 19214 19226
subst 19106 19108 19109 19163 19227
subst 19105 113 17 18836 19228
subst 19103 532 127 18826 19229
mp 19100 19101 19230
intro 19231
mp 19098 2099 19232
intro 19233
gen 19234
mp 116 2099 19235
intro 19236
dne 19237
mp 19093 2099 19238
intro 19239
gen 19240
mp 131 2099 19241
intro 19242
dne 19243
intro 19244
intro 19245
gen 19246
gen 19247
gen 19248
gen 19249
mp 145 19088 19250
intro 19251
= 7430 17
spec 6251 8 2099
+ 252 18
= 19255 1
= 19255 13
= 1 10994
subst 19258 7449 112 2099 11112
refl 112
law 19260
subst 2143 112 7449 19259 19261
+ 1 18771
+ 10994 5
= 1 19264
= 19264 1
+ 11276 5
= 19267 1
+ 5 9540
spec 32 127 13735
+ 17 532
= 19271 25
spec 7378 1 7379
refl 7431
law 19274
subst 19272 128 9540 19273 19275
+ 11276 1
+ 17 4567
= 19277 19278
spec 13390 127 13391
spec 19279 1 19280
subst 19268 7431 19269 19276 19281
subst 19268 19269 19263 19270 19282
= 19264 13
spec 7378 5 7379
refl 7450
law 19286
subst 19284 7449 18771 19285 19287
subst 19266 18780 19263 19283 19288
subst 19265 7450 19263 19289 19287
+ 127 13
+ 252 13435
= 19292 1
+ 5 10994
= 19294 8
refl 19156
law 19296
subst 19295 7449 18771 19285 19297
spec 7390 1 7391
spec 13875 5 19299
subst 19293 19156 19263 19298 19300
= 19255 4567
refl 7430
law 19303
subst 19302 8 13 13678 19304
subst 19256 19291 19263 19301 19305
subst 19256 19263 7450 19290 19306
subst 19257 7449 112 19262 19307
subst 19256 113 17 18836 19308
mp 19253 19254 19309
intro 19310
mp 6253 2099 19311
intro 19312
gen 19313
mp 116 2099 19314
intro 19315
dne 19316
mp 6245 2099 19317
intro 19318
gen 19319
mp 116 2099 19320
intro 19321
dne 19322
intro 19323
intro 19324
gen 19325
gen 19326
gen 19327
mp 126 19252 19328
intro 19329
= 3214 1
spec 106 0 2099
= 3216 1
subst 19333 5 1 2099 3220
mp 19331 19332 19334
intro 19335
intro 19336
gen 19337
gen 19338
mp 111 19330 19339
intro 19340
= 3446 193
spec 100 51 2099
= 1 6
subst 19344 193 289 3465 18571
subst 3450 289 193 19345 3448
mp 19342 19343 19346
intro 19347
gen 19348
mp 103 19341 19349
intro 19350
spec 95 1 2099
mp 3 19352 9286
intro 19353
gen 19354
mp 98 19351 19355
intro 19356
= 3451 1
spec 90 0 2099
mp 19358 19359 3455
intro 19360
gen 19361
mp 93 19357 19362
intro 19363
* 69 193
* 5 193
* 17 19366
= 19365 19367
imp 84 19368
all 19369
* 59 0
* 1 0
* 5 19372
= 19371 19373
ind 84
* 69 0
= 19376 1
* 5 0
= 7991 70
= 1 19378
mul0 1
law 19381
refl 19372
law 19383
subst 19380 19372 0 19382 19384
refl 19378
law 19386
subst 19379 0 19372 19385 19387
= 1 7991
mul0 5
law 19390
subst 19389 19378 0 19391 19387
subst 3819 19378 19373 19388 19392
mul0 59
law 19394
subst 19377 0 19373 19393 19395
mp 19374 19375 19396
* 406 6
= 19398 1
+ 82 69
* 406 5
+ 19401 406
= 19402 1
+ 83 69
+ 16625 406
= 19405 1
+ 59 5
* 17 19407
+ 69 17
* 112 19409
= 19410 311
= 1 1038
mulS 5 1
law 19413
refl 19366
law 19415
subst 19412 19366 19407 19414 19416
refl 19408
law 19418
subst 19411 19407 19366 19417 19419
= 1 19410
* 112 894
+ 16625 311
= 19422 19423
spec 9002 59 9003
spec 19424 5 19425
subst 19421 19408 19404 19426 19419
subst 19406 19408 19367 19420 19427
= 19402 8990
refl 19400
law 19430
subst 19429 82 83 2099 19431
subst 19403 19404 19367 19428 19432
mulS 69 1
law 19434
subst 19399 19400 19367 19433 19435
intro 19436
gen 19437
mp 19370 19397 19438
gen 19439
gen 19440
mp 87 19364 19441
intro 19442
* 8952 5
= 19444 1
* 1 18
* 5 8952
= 19447 1
+ 9290 64
+ 1825 8870
= 19450 1
+ 70 64
+ 148 8870
= 19453 1048
spec 66 1 2099
spec 65 5 19455
refl 19452
law 19457
subst 19454 64 59 19456 19458
= 19450 8871
spec 65 17 19455
refl 19449
law 19462
subst 19460 9290 70 19461 19463
subst 19451 19452 77 19459 19464
* 5 113
+ 1825 59
= 19466 19467
spec 73 17 13529
spec 19468 5 19469
subst 19448 19449 77 19465 19470
* 8952 1
* 1 8952
= 19472 19473
spec 66 18 2099
spec 19474 1 19475
subst 19445 19446 77 19471 19476
gen 19477
gen 19478
gen 19479
mp 81 19443 19480
intro 19481
* 17 18595
* 17 193
+ 69 19484
= 19483 19485
imp 72 19486
all 19487
* 5 3451
+ 59 19378
= 19489 19490
ind 72
* 17 3214
= 19493 1
= 69 1
+ 59 0
+ 69 0
= 19497 894
refl 19496
law 19499
subst 19498 0 19378 19392 19500
= 1 19497
add0 59
law 19503
subst 19502 19496 59 19504 19500
subst 19495 19496 19490 19501 19505
= 19493 70
refl 19489
law 19508
subst 19507 3451 1 3455 19509
subst 19494 59 19490 19506 19510
mp 19491 19492 19511
* 112 18608
= 19513 1
* 17 9
s 18
* 112 19516
= 19517 1
+ 68 17
* 112 18
+ 19520 112
= 19521 1
+ 71 17
+ 406 148
+ 19524 112
= 19525 1
+ 70 17
+ 69 19527
+ 148 112
+ 406 19529
= 19530 986
* 112 6
= 1 19532
mulS 17 1
law 19534
refl 19484
law 19536
subst 19533 19484 19527 19535 19537
refl 19528
law 19539
subst 19531 19527 19484 19538 19540
+ 19524 1
+ 406 1048
= 19542 19543
+ 4190 1
+ 952 8
= 19545 19546
all 19547
spec 23 69 2099
spec 19548 70 19549
spec 19544 17 19550
subst 19526 19528 19485 19541 19551
= 19521 7397
refl 19519
law 19554
subst 19553 68 71 2099 19555
subst 19522 19523 19485 19552 19556
mulS 17 8
law 19558
subst 19518 19519 19485 19557 19559
= 19513 311
addS 5 1
law 19562
refl 19483
law 19564
subst 19561 18595 9 19563 19565
subst 19514 19515 19485 19560 19566
intro 19567
gen 19568
mp 19488 19512 19569
gen 19570
gen 19571
mp 75 19482 19572
intro 19573
= 19366 17478
imp 65 19575
all 19576
= 19372 48
ind 65
= 19378 1
= 1 9288
spec 49 1 2099
refl 48
law 19583
subst 19581 48 0 19582 19584
subst 19580 0 48 19585 19382
mp 19578 19579 19586
= 1038 1
= 19409 1
+ 64 5
* 6 17
= 1 19591
spec 62 1 2099
spec 61 5 19593
refl 17478
law 19595
subst 19592 17478 19590 19594 19596
= 19409 42
refl 19407
law 19599
subst 19598 59 64 2099 19600
subst 19589 19590 17478 19597 19601
subst 19588 19407 17478 19602 19414
intro 19603
gen 19604
mp 19577 19587 19605
gen 19606
mp 67 19574 19607
intro 19608
* 6 193
+ 19366 193
= 19610 19611
imp 61 19612
all 19613
+ 19372 0
= 17596 19615
ind 61
= 17600 1
+ 19378 0
= 1 19619
add0 19372
law 19621
refl 19615
law 19623
subst 19620 19615 19372 19622 19624
subst 3819 19372 19615 19625 19385
subst 19618 0 19615 19626 17604
mp 19616 19617 19627
* 168 6
= 19629 1
+ 9446 168
= 19631 1
+ 60 6
+ 69 5
+ 19634 168
= 19635 1
+ 60 5
s 19637
+ 19634 17
s 19639
= 19640 1
+ 19407 1
s 19642
+ 19409 5
s 19644
= 19645 1
+ 19407 193
+ 19409 6
= 19648 18597
refl 19647
law 19650
subst 19649 19407 19366 19417 19651
= 1 19648
addS 19407 1
law 19654
subst 19653 19647 19643 19655 19651
subst 19646 19647 19611 19652 19656
= 19640 193
+ 19634 1
+ 894 5
= 19659 19660
+ 502 1
+ 986 5
= 19662 19663
all 19664
spec 29 59 2099
spec 19665 1 19666
spec 19661 5 19667
refl 19638
law 19669
subst 19658 19637 19642 19668 19670
subst 19641 19643 19611 19657 19671
addS 60 5
law 19673
subst 19636 19638 19611 19672 19674
= 19631 3234
subst 19676 58 60 2099 17722
subst 19632 19633 19611 19675 19677
mulS 6 1
law 19679
subst 19630 17720 19611 19678 19680
intro 19681
gen 19682
mp 19614 19628 19683
gen 19684
mp 63 19609 19685
intro 19686
* 51 193
= 19688 193
imp 56 19689
all 19690
* 51 0
= 19692 0
ind 56
mul0 51
law 19695
mp 19693 19694 19696
* 51 6
= 19698 1
+ 55 51
+ 218 51
= 19701 1
+ 55 0
s 19703
+ 218 0
s 19705
= 19706 1
s 55
= 219 193
refl 19708
law 19710
subst 19709 55 1 2099 19711
= 19706 193
add0 55
law 19714
refl 19704
law 19716
subst 19713 19703 55 19715 19717
subst 19707 19708 193 19712 19718
addS 55 0
law 19720
subst 19702 19704 193 19719 19721
mulS 51 1
law 19723
subst 19699 19700 193 19722 19724
intro 19725
gen 19726
mp 19691 19697 19727
mp 57 19687 19728
intro 19729
= 13477 1
+ 19372 1
+ 19378 5
= 19733 1
= 19733 13
refl 19732
law 19736
subst 19735 19372 0 19382 19737
subst 19734 2 1 9286 19738
mulS 1 0
law 19740
subst 19731 19732 1 19739 19741
gen 19742
mp 54 19730 19743
intro 19744
* 0 193
= 19746 0
imp 49 19747
all 19748
* 0 0
= 19750 0
ind 49
mul0 0
law 19753
mp 19751 19752 19754
* 0 6
= 19756 1
+ 48 0
+ 9288 0
= 19759 1
add0 48
law 19761
subst 19760 48 0 2099 19762
mulS 0 1
law 19764
subst 19757 19758 0 19763 19765
intro 19766
gen 19767
mp 19749 19755 19768
mp 50 19745 19769
intro 19770
= 113 25
imp 19772 4188
= 128 8
imp 19774 5528
all 19775
spec 40 17 2099
spec 19776 5 19777
spec 19773 1 19778
= 135 1
= 18654 1
spec 14 5 3447
subst 19781 13 8 19782 2099
subst 19780 42 8 19783 18690
mp 36 19779 19784
intro 19785
gen 19786
gen 19787
gen 19788
mp 47 19771 19789
intro 19790
+ 17 193
= 19792 18595
imp 19793 37
imp 38 19794
all 19795
= 3214 3451
imp 19797 104
ind 38
subst 19333 3451 1 3455 2099
subst 969 3214 1 19800 18613
intro 19801
mp 19798 19799 19802
= 18650 9
inj 25 8
law 19805
+ 112 6
= 19807 1
subst 19808 18595 9 19563 2099
= 1 19807
addS 17 1
law 19811
refl 19792
law 19813
subst 19810 19792 18650 19812 19814
subst 18652 19792 9 19809 19815
mp 19804 19806 19816
mp 36 2099 19817
intro 19818
intro 19819
gen 19820
mp 19796 19803 19821
gen 19822
gen 19823
mp 41 19791 19824
intro 19825
+ 112 18
= 19827 1
+ 8952 5
= 19829 1
+ 13435 1
+ 17 112
+ 19832 1
= 19833 14136
spec 13390 17 13391
spec 19834 1 19835
= 19829 13
spec 7398 5 7399
refl 19
law 19839
subst 19837 18 13435 19838 19840
subst 19830 19831 31 19836 19841
= 1 19829
+ 8952 1
= 19844 14135
spec 7452 5 7453
spec 19845 1 19846
subst 19843 19 20 19847 19840
subst 19828 19 31 19842 19848
gen 19849
gen 19850
gen 19851
mp 35 19826 19852
intro 19853
+ 17 13
+ 135 17
= 1 19856
spec 7452 1 7453
spec 13389 5 19858
refl 26
law 19860
subst 19857 26 19855 19859 19861
= 19827 113
refl 20
law 19864
subst 19863 8 13 13678 19865
subst 19828 19855 26 19862 19866
subst 19830 20 26 19867 19847
gen 19868
gen 19869
gen 19870
mp 30 19854 19871
intro 19872
+ 18 193
+ 17 18595
= 19874 19875
imp 21 19876
all 19877
+ 8 0
+ 5 3451
= 19879 19880
ind 21
+ 18 0
= 19883 1
= 18 25
= 1 3214
refl 3451
law 19887
subst 19886 3451 1 3455 19888
refl 8
law 19890
subst 19885 1 3451 19889 19891
add0 8
law 19893
subst 19884 8 19880 19892 19894
mp 19881 19882 19895
+ 8952 6
= 19897 1
s 19
s 19829
= 19900 1
s 20
s 19827
= 19903 1
+ 17 9
+ 112 19516
= 19906 113
= 1 18608
subst 19908 18595 9 19563 18624
refl 19905
law 19910
subst 19907 9 18595 19909 19911
= 1 19906
addS 17 8
law 19914
subst 19913 19905 19902 19915 19911
subst 19904 19905 19875 19912 19916
= 19900 193
refl 19899
law 19919
subst 19918 19 20 2099 19920
subst 19901 19902 19875 19917 19921
addS 18 1
law 19923
subst 19898 19899 19875 19922 19924
intro 19925
gen 19926
mp 19878 19896 19927
gen 19928
gen 19929
mp 24 19873 19930
intro 19931
= 18595 15942
imp 14 19933
all 19934
= 3451 2
ind 14
= 1 5431
refl 2
law 19939
subst 19938 2 1 9286 19940
subst 19331 1 2 19941 3455
mp 19936 19937 19942
= 19516 1
s 13
= 1 15945
spec 11 1 2099
spec 10 5 19947
subst 19946 15942 19945 19948 15975
= 19516 193
refl 9
law 19951
subst 19950 8 13 2099 19952
subst 19944 19945 15942 19949 19953
subst 18609 9 15942 19954 19563
intro 19955
gen 19956
mp 19935 19943 19957
gen 19958
mp 16 19932 19959
intro 19960
+ 6 193
s 18595
= 19962 19963
imp 10 19964
all 19965
+ 193 0
= 19967 3452
ind 10
+ 6 0
= 19970 1
subst 18548 1 3451 19889 18571
add0 193
law 19973
subst 19971 193 3452 19972 19974
mp 19968 19969 19975
+ 168 6
= 19977 1
s 7
s 15948
= 19980 1
s 9
s 19516
= 19983 193
refl 19982
law 19985
subst 19984 9 18595 19909 19986
= 19980 193
refl 19979
law 19989
subst 19988 7 9 2099 19990
subst 19981 19982 19963 19987 19991
addS 6 1
law 19993
subst 19978 19979 19963 19992 19994
intro 19995
gen 19996
mp 19966 19976 19997
gen 19998
mp 12 19961 19999
intro 20000
+ 0 193
= 20002 193
imp 3 20003
all 20004
+ 0 0
= 20006 0
ind 3
add0 0
law 20009
mp 20007 20008 20010
+ 0 6
= 20012 1
s 2
s 5431
= 20015 193
refl 20014
law 20017
subst 20016 2 1 2099 20018
addS 0 1
law 20020
subst 20013 20014 193 20019 20021
intro 20022
gen 20023
mp 20005 20011 20024
mp 4 20001 20025"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n1 = 0) → False) → (((((n0 = 0) → ((((n1 = 0) → (n2 = 0)) → ((((n1 = 0) → False) → (n2 = (Nat.succ 0))) → False)) → False)) → (((((n0 = (Nat.succ 0)) → (n2 = n1)) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → ((((n1 = 0) → (n2 = 0)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ n1) + n8) = n7) → False)) → False))) → ((((n1 = 0) → False) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (((Nat.succ n7) = n2) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n7) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((n8 + n9) = n1) → False)) → False))))) → False)) → False)) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → (((Nat.succ n3) = n2) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n4 = 0) → (n5 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n4) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → ((((n4 * n5) + n7) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n6 = n5)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n6) = n5) → False)) → False) → False)) → False)) → False)) → False) → ((n6 = 0) → False))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n0) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n3) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n4) + n12) = (Nat.succ ((Nat.succ n3) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n3)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n5) + n12) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n11))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n0 = 0) → (n2 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n0) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n0) → False)) → False) → ((((n0 * n2) + n10) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n4 = 0) → (n6 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n4) → False)) → False) → ((((n4 * n6) + n10) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n5 = 0) → (n7 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n5) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n5) → False)) → False) → ((((n5 * n7) + n10) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n8 = n7)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n0) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((∀ n10 : Nat, ((((n0 * n10) + n8) = n7) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n9 = n6)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n0) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n0) → False)) → False) → (((∀ n10 : Nat, ((((n0 * n10) + n9) = n6) → False)) → False) → False)) → False)) → False)) → False) → (n8 = n9))))))))))))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n1 = 0) → False) → ((((n0 = 0) → (((n1 = 0) → (n2 = 0)) ∧ (((n1 = 0) → False) → (n2 = (Nat.succ 0))))) ∧ (((n0 = (Nat.succ 0)) → (n2 = n1)) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n1 = 0) → (n2 = 0)) ∧ ((∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n7)))))))) → (∃ n8 : Nat, (((Nat.succ n1) + n8) = n7)))) ∧ (((n1 = 0) → False) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n2)) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (((Nat.succ n7) = n2) → ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n7)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)))))))) → (∃ n9 : Nat, ((n8 + n9) = n1))))))))))))) → (((Nat.succ n3) = n2) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n4)))))))) → ((((n4 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n4)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ (((n4 * n5) + n7) = n1))))) → ((((n0 = 0) → (n6 = n5)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n6) = n5))))) → ((n6 = 0) → False))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n0)) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n3)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n4) + n12) = (Nat.succ ((Nat.succ n3) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n4)))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n3))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n5) + n12) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n11))) + n5)))))))) → ((((n0 = 0) → (n2 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n0)) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n0)) ∧ (((n0 * n2) + n10) = n1))))) → ((((n4 = 0) → (n6 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n4)) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n4)) ∧ (((n4 * n6) + n10) = n2))))) → ((((n5 = 0) → (n7 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n5)) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n5)) ∧ (((n5 * n7) + n10) = n1))))) → ((((n0 = 0) → (n8 = n7)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n0)) → ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) ∧ (∃ n10 : Nat, (((n0 * n10) + n8) = n7))))) → ((((n0 = 0) → (n9 = n6)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n0)) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n0)) ∧ (∃ n10 : Nat, (((n0 * n10) + n9) = n6))))) → (n8 = n9))))))))))))))))))))) :=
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
