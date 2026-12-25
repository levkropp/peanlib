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
v n18
v n15
+ 82 83
v n19
* 85 6
+ 84 86
v n17
v n16
+ 88 89
* 85 2
+ 90 91
= 87 92
imp 93 10
all 94
imp 95 10
imp 96 10
all 97
imp 98 10
z
s 100
+ 101 2
v n12
* 101 103
s 104
= 102 105
imp 106 10
all 107
imp 108 10
v n13
* 2 105
+ 111 100
= 110 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 109 117
imp 118 10
v n10
* 101 120
s 121
= 102 122
imp 123 10
all 124
imp 125 10
v n11
* 2 122
+ 128 100
= 127 129
imp 130 10
all 131
imp 132 10
imp 133 10
imp 126 134
imp 135 10
* 101 40
s 137
= 102 138
imp 139 10
all 140
imp 141 10
v n9
* 2 138
+ 144 100
= 143 145
imp 146 10
all 147
imp 148 10
imp 149 10
imp 142 150
imp 151 10
* 101 26
s 153
= 102 154
imp 155 10
all 156
imp 157 10
* 2 154
+ 159 100
= 33 160
imp 161 10
all 162
imp 163 10
imp 164 10
imp 158 165
imp 166 10
+ 5 2
v n5
s 169
* 170 103
s 171
= 168 172
imp 173 10
all 174
imp 175 10
* 2 172
+ 177 4
= 110 178
imp 179 10
all 180
imp 181 10
imp 182 10
imp 176 183
imp 184 10
* 170 120
s 186
= 3 187
imp 188 10
all 189
imp 190 10
* 2 187
+ 192 0
= 127 193
imp 194 10
all 195
imp 196 10
imp 197 10
imp 191 198
imp 199 10
* 170 40
s 201
= 25 202
imp 203 10
all 204
imp 205 10
* 2 202
+ 207 14
= 143 208
imp 209 10
all 210
imp 211 10
imp 212 10
imp 206 213
imp 214 10
* 170 26
s 216
= 32 217
imp 218 10
all 219
imp 220 10
* 2 217
+ 222 6
= 33 223
imp 224 10
all 225
imp 226 10
imp 227 10
imp 221 228
imp 229 10
+ 170 2
= 231 120
imp 232 10
all 233
imp 234 10
* 170 88
s 236
= 168 237
imp 238 10
all 239
imp 240 10
* 2 237
+ 242 4
= 82 243
imp 244 10
all 245
imp 246 10
imp 247 10
imp 241 248
imp 249 10
* 170 83
s 251
= 3 252
imp 253 10
all 254
imp 255 10
* 2 252
+ 257 0
= 89 258
imp 259 10
all 260
imp 261 10
imp 262 10
imp 256 263
imp 264 10
* 170 110
s 266
= 25 267
imp 268 10
all 269
imp 270 10
v n14
* 2 267
+ 273 14
= 272 274
imp 275 10
all 276
imp 277 10
imp 278 10
imp 271 279
imp 280 10
* 170 127
s 282
= 32 283
imp 284 10
all 285
imp 286 10
* 2 283
+ 288 6
= 103 289
imp 290 10
all 291
imp 292 10
imp 293 10
imp 287 294
imp 295 10
v n23
* 297 169
v n22
* 299 4
+ 298 300
+ 6 301
s 302
+ 303 2
s 26
s 305
* 306 82
s 307
= 304 308
imp 309 10
all 310
imp 311 10
* 2 308
+ 313 302
= 85 314
imp 315 10
all 316
imp 317 10
imp 318 10
imp 312 319
imp 320 10
* 299 169
* 297 4
+ 322 323
s 324
+ 325 2
* 306 89
s 327
= 326 328
imp 329 10
all 330
imp 331 10
* 2 328
+ 333 324
= 88 334
imp 335 10
all 336
imp 337 10
imp 338 10
imp 332 339
imp 340 10
v n21
* 342 0
v n20
* 344 14
+ 343 345
+ 6 346
s 347
+ 348 2
* 306 272
s 350
= 349 351
imp 352 10
all 353
imp 354 10
* 2 351
+ 356 347
= 83 357
imp 358 10
all 359
imp 360 10
imp 361 10
imp 355 362
imp 363 10
* 344 0
* 342 14
+ 365 366
s 367
+ 368 2
* 306 103
s 370
= 369 371
imp 372 10
all 373
imp 374 10
* 2 371
+ 376 367
= 110 377
imp 378 10
all 379
imp 380 10
imp 381 10
imp 375 382
imp 383 10
imp 384 10
imp 364 385
imp 386 10
imp 387 10
imp 341 388
imp 389 10
imp 390 10
imp 321 391
imp 392 10
imp 393 10
all 394
imp 395 10
imp 296 396
imp 281 397
imp 265 398
imp 250 399
imp 235 400
all 401
all 402
all 403
all 404
all 405
+ 169 14
+ 407 86
+ 4 0
+ 409 91
= 408 410
imp 411 10
all 412
imp 413 10
imp 414 10
all 415
imp 416 10
imp 406 417
imp 230 418
imp 215 419
imp 200 420
imp 185 421
imp 167 422
imp 152 423
imp 136 424
imp 119 425
imp 99 426
all 427
all 428
all 429
all 430
all 431
all 432
all 433
all 434
all 435
all 436
all 437
all 438
all 439
all 440
all 441
all 442
all 443
all 444
imp 445 10
imp 81 446
imp 447 10"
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
+ 17 148
+ 17 238
= 717 718
imp 719 89
all 720
imp 721 89
imp 722 89
all 723
imp 724 89
all 725
all 726
* 364 5
+ 127 728
* 364 1
+ 112 730
= 729 731
imp 732 89
all 733
imp 734 89
imp 735 89
all 736
imp 737 89
+ 17 127
+ 739 728
+ 17 112
+ 741 730
= 740 742
imp 743 89
all 744
imp 745 89
imp 746 89
all 747
imp 748 89
imp 738 749
all 750
all 751
all 752
all 753
+ 133 728
+ 112 17
+ 756 730
= 755 757
imp 758 89
all 759
imp 760 89
imp 761 89
all 762
imp 763 89
imp 764 738
all 765
all 766
all 767
all 768
+ 112 728
+ 17 730
= 770 771
imp 772 89
all 773
imp 774 89
imp 775 89
all 776
imp 777 89
= 729 771
imp 779 89
all 780
imp 781 89
imp 782 89
all 783
imp 784 89
imp 778 785
imp 738 786
all 787
all 788
all 789
all 790
imp 738 764
all 792
all 793
all 794
all 795
* 512 5
+ 364 797
* 512 1
+ 127 799
= 798 800
imp 801 89
all 802
imp 803 89
imp 804 89
all 805
imp 806 89
+ 112 797
+ 17 799
= 808 809
imp 810 89
all 811
imp 812 89
imp 813 89
all 814
imp 815 89
+ 364 112
+ 817 797
+ 133 799
= 818 819
imp 820 89
all 821
imp 822 89
imp 823 89
all 824
imp 825 89
imp 816 826
imp 807 827
all 828
all 829
all 830
all 831
all 832
+ 519 127
* 690 5
+ 834 835
+ 512 364
* 690 1
+ 837 838
= 836 839
imp 840 89
all 841
imp 842 89
imp 843 89
all 844
imp 845 89
+ 364 17
+ 847 835
+ 127 112
+ 849 838
= 848 850
imp 851 89
all 852
imp 853 89
imp 854 89
all 855
imp 856 89
+ 519 17
+ 858 835
+ 512 112
+ 860 838
= 859 861
imp 862 89
all 863
imp 864 89
imp 865 89
all 866
imp 867 89
imp 857 868
imp 846 869
all 870
all 871
all 872
all 873
all 874
all 875
all 876
* 17 127
+ 878 728
* 17 112
+ 880 730
= 879 881
imp 882 89
all 883
imp 884 89
imp 885 89
all 886
imp 887 89
imp 738 888
all 889
all 890
all 891
all 892
* 127 5
+ 112 894
* 127 1
+ 17 896
= 895 897
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
+ 17 894
+ 112 896
= 905 906
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 904 913
all 914
all 915
all 916
* 519 364
* 512 127
+ 918 919
* 512 112
* 519 17
+ 921 922
+ 920 923
+ 924 835
* 512 364
* 519 127
+ 926 927
* 519 112
* 512 17
+ 929 930
+ 928 931
+ 932 838
= 925 933
imp 934 89
all 935
imp 936 89
imp 937 89
all 938
imp 939 89
imp 857 940
all 941
all 942
all 943
all 944
all 945
all 946
all 947
v n9
+ 949 512
v n10
* 951 5
+ 950 952
+ 690 519
* 951 1
+ 954 955
= 953 956
imp 957 89
all 958
imp 959 89
imp 960 89
all 961
imp 962 89
+ 847 952
+ 849 955
= 964 965
imp 966 89
all 967
imp 968 89
imp 969 89
all 970
imp 971 89
* 949 364
* 690 127
+ 973 974
+ 975 923
+ 976 952
* 690 364
* 949 127
+ 978 979
+ 980 931
+ 981 955
= 977 982
imp 983 89
all 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 972 989
imp 963 990
all 991
all 992
all 993
all 994
all 995
all 996
all 997
all 998
all 999
+ 951 519
v n11
* 1002 5
+ 1001 1003
+ 949 690
* 1002 1
+ 1005 1006
= 1004 1007
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
+ 860 1003
+ 364 127
+ 1016 1006
= 1015 1017
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
* 951 512
+ 1025 973
+ 17 1026
* 690 112
+ 927 1028
+ 1027 1029
+ 1030 1003
* 949 512
* 951 364
+ 1032 1033
+ 974 929
+ 17 1035
+ 1034 1036
+ 1037 1006
= 1031 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
imp 1024 1045
imp 1014 1046
all 1047
all 1048
all 1049
all 1050
all 1051
all 1052
all 1053
all 1054
all 1055
all 1056
v n18
v n15
+ 1058 1059
v n19
* 1061 5
+ 1060 1062
v n17
v n16
+ 1064 1065
* 1061 1
+ 1066 1067
= 1063 1068
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
v n12
* 51 1076
s 1077
= 216 1078
imp 1079 89
all 1080
imp 1081 89
v n13
* 1 1078
+ 1084 0
= 1083 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1082 1090
imp 1091 89
* 51 951
s 1093
= 216 1094
imp 1095 89
all 1096
imp 1097 89
* 1 1094
+ 1099 0
= 1002 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1098 1105
imp 1106 89
* 51 690
s 1108
= 216 1109
imp 1110 89
all 1111
imp 1112 89
* 1 1109
+ 1114 0
= 949 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
imp 1113 1120
imp 1121 89
* 51 512
s 1123
= 216 1124
imp 1125 89
all 1126
imp 1127 89
* 1 1124
+ 1129 0
= 519 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
imp 1128 1135
imp 1136 89
* 563 1076
s 1138
= 562 1139
imp 1140 89
all 1141
imp 1142 89
* 1 1139
+ 1144 127
= 1083 1145
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
imp 1143 1150
imp 1151 89
* 563 951
s 1153
= 665 1154
imp 1155 89
all 1156
imp 1157 89
* 1 1154
+ 1159 112
= 1002 1160
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
imp 1158 1165
imp 1166 89
* 563 690
s 1168
= 169 1169
imp 1170 89
all 1171
imp 1172 89
* 1 1169
+ 1174 17
= 949 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1173 1180
imp 1181 89
* 563 512
s 1183
= 7 1184
imp 1185 89
all 1186
imp 1187 89
* 1 1184
+ 1189 5
= 519 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
imp 1188 1195
imp 1196 89
+ 563 1
= 1198 951
imp 1199 89
all 1200
imp 1201 89
* 563 1064
s 1203
= 562 1204
imp 1205 89
all 1206
imp 1207 89
* 1 1204
+ 1209 127
= 1058 1210
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
imp 1208 1215
imp 1216 89
* 563 1059
s 1218
= 665 1219
imp 1220 89
all 1221
imp 1222 89
* 1 1219
+ 1224 112
= 1065 1225
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
imp 1223 1230
imp 1231 89
* 563 1083
s 1233
= 169 1234
imp 1235 89
all 1236
imp 1237 89
v n14
* 1 1234
+ 1240 17
= 1239 1241
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
imp 1238 1246
imp 1247 89
* 563 1002
s 1249
= 7 1250
imp 1251 89
all 1252
imp 1253 89
* 1 1250
+ 1255 5
= 1076 1256
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
imp 1254 1261
imp 1262 89
v n23
* 1264 364
v n22
* 1266 127
+ 1265 1267
+ 5 1268
s 1269
+ 1270 1
s 512
s 1272
* 1273 1058
s 1274
= 1271 1275
imp 1276 89
all 1277
imp 1278 89
* 1 1275
+ 1280 1269
= 1061 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 1279 1286
imp 1287 89
* 1266 364
* 1264 127
+ 1289 1290
s 1291
+ 1292 1
* 1273 1065
s 1294
= 1293 1295
imp 1296 89
all 1297
imp 1298 89
* 1 1295
+ 1300 1291
= 1064 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1299 1306
imp 1307 89
v n21
* 1309 112
v n20
* 1311 17
+ 1310 1312
+ 5 1313
s 1314
+ 1315 1
* 1273 1239
s 1317
= 1316 1318
imp 1319 89
all 1320
imp 1321 89
* 1 1318
+ 1323 1314
= 1059 1324
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
imp 1322 1329
imp 1330 89
* 1311 112
* 1309 17
+ 1332 1333
s 1334
+ 1335 1
* 1273 1076
s 1337
= 1336 1338
imp 1339 89
all 1340
imp 1341 89
* 1 1338
+ 1343 1334
= 1083 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1342 1349
imp 1350 89
imp 1351 89
imp 1331 1352
imp 1353 89
imp 1354 89
imp 1308 1355
imp 1356 89
imp 1357 89
imp 1288 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
imp 1263 1363
imp 1248 1364
imp 1232 1365
imp 1217 1366
imp 1202 1367
all 1368
all 1369
all 1370
all 1371
all 1372
+ 847 1062
+ 849 1067
= 1374 1375
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
imp 1373 1382
imp 1197 1383
imp 1182 1384
imp 1167 1385
imp 1152 1386
imp 1137 1387
imp 1122 1388
imp 1107 1389
imp 1092 1390
imp 1075 1391
all 1392
all 1393
all 1394
all 1395
all 1396
all 1397
all 1398
all 1399
all 1400
all 1401
all 1402
all 1403
all 1404
all 1405
all 1406
all 1407
all 1408
all 1409
hyp
mp 716 1411 1411
mp 1410 1412 1411
intro 1413
intro 1414
= 8 512
imp 1416 89
all 1417
imp 1418 89
v n24
* 1420 5
+ 847 1421
* 1420 1
+ 849 1423
= 1422 1424
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1263 1431
imp 1248 1432
imp 1232 1433
imp 1217 1434
all 1435
all 1436
all 1437
all 1438
imp 1419 1439
all 1440
* 1272 1083
s 1442
= 1198 1443
imp 1444 89
all 1445
imp 1446 89
* 1 1443
+ 1448 364
= 1239 1449
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
imp 1447 1454
imp 1455 89
* 1272 1002
s 1457
= 562 1458
imp 1459 89
all 1460
imp 1461 89
* 1 1458
+ 1463 127
= 1076 1464
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
imp 1462 1469
imp 1470 89
* 1272 949
s 1472
= 665 1473
imp 1474 89
all 1475
imp 1476 89
* 1 1473
+ 1478 112
= 951 1479
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
imp 1477 1484
imp 1485 89
* 1272 519
s 1487
= 7 1488
imp 1489 89
all 1490
imp 1491 89
* 1 1488
+ 1493 5
= 690 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1492 1499
imp 1500 89
+ 512 17
* 1311 5
+ 1502 1503
* 1311 1
+ 1016 1505
= 1504 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
imp 1501 1513
imp 1486 1514
imp 1471 1515
imp 1456 1516
+ 1272 1
s 519
* 1519 1239
s 1520
= 1518 1521
imp 1522 89
all 1523
imp 1524 89
* 1 1521
+ 1526 512
= 1059 1527
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
imp 1525 1532
imp 1533 89
* 1519 1076
s 1535
= 1198 1536
imp 1537 89
all 1538
imp 1539 89
* 1 1536
+ 1541 364
= 1083 1542
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
imp 1540 1547
imp 1548 89
* 1519 951
s 1550
= 169 1551
imp 1552 89
all 1553
imp 1554 89
* 1 1551
+ 1556 17
= 1002 1557
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
imp 1555 1562
imp 1563 89
* 1519 690
s 1565
= 7 1566
imp 1567 89
all 1568
imp 1569 89
* 1 1566
+ 1571 5
= 949 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 1570 1577
imp 1578 89
* 1309 5
+ 858 1580
* 1309 1
+ 860 1582
= 1581 1583
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1579 1590
imp 1564 1591
imp 1549 1592
imp 1534 1593
all 1594
+ 1519 1
s 690
* 1597 1059
s 1598
= 1596 1599
imp 1600 89
all 1601
imp 1602 89
* 1 1599
+ 1604 519
= 1065 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
imp 1603 1610
imp 1611 89
* 1597 1083
s 1613
= 665 1614
imp 1615 89
all 1616
imp 1617 89
* 1 1614
+ 1619 112
= 1239 1620
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
imp 1618 1625
imp 1626 89
* 1597 1002
s 1628
= 169 1629
imp 1630 89
all 1631
imp 1632 89
* 1 1629
+ 1634 17
= 1076 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1633 1640
imp 1641 89
* 1597 949
s 1643
= 7 1644
imp 1645 89
all 1646
imp 1647 89
* 1 1644
+ 1649 5
= 951 1650
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
imp 1648 1655
imp 1656 89
+ 690 17
* 1266 5
+ 1658 1659
* 1266 1
+ 849 1661
= 1660 1662
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1657 1669
imp 1642 1670
imp 1627 1671
imp 1612 1672
all 1673
all 1674
s 949
* 1676 1065
s 1677
= 562 1678
imp 1679 89
all 1680
imp 1681 89
* 1 1678
+ 1683 127
= 1064 1684
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
imp 1682 1689
imp 1690 89
* 1676 1239
s 1692
= 665 1693
imp 1694 89
all 1695
imp 1696 89
* 1 1693
+ 1698 112
= 1059 1699
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
imp 1697 1704
imp 1705 89
* 1676 1076
s 1707
= 169 1708
imp 1709 89
all 1710
imp 1711 89
* 1 1708
+ 1713 17
= 1083 1714
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
imp 1712 1719
imp 1720 89
* 1676 951
s 1722
= 7 1723
imp 1724 89
all 1725
imp 1726 89
* 1 1723
+ 1728 5
= 1002 1729
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
imp 1727 1734
imp 1735 89
* 1264 5
+ 847 1737
* 1264 1
+ 849 1739
= 1738 1740
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1736 1747
imp 1721 1748
imp 1706 1749
imp 1691 1750
all 1751
all 1752
all 1753
+ 364 1
= 1755 364
imp 1756 89
all 1757
imp 1758 89
spec 1440 127 1411
spec 92 127 1411
mp 1759 1760 1761
spec 1754 112 1762
spec 1675 17 1763
spec 1595 5 1764
spec 1517 1 1765
mp 1152 1766 1411
mp 1167 1767 1411
mp 1182 1768 1411
mp 1197 1769 1411
intro 1770
= 7 512
imp 1772 89
all 1773
imp 1774 89
s 563
* 1776 1064
s 1777
= 562 1778
imp 1779 89
all 1780
imp 1781 89
* 1 1778
+ 1783 127
= 1058 1784
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
imp 1782 1789
imp 1790 89
* 1776 1059
s 1792
= 665 1793
imp 1794 89
all 1795
imp 1796 89
* 1 1793
+ 1798 112
= 1065 1799
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
imp 1797 1804
imp 1805 89
* 1776 1083
s 1807
= 169 1808
imp 1809 89
all 1810
imp 1811 89
* 1 1808
+ 1813 17
= 1239 1814
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
imp 1812 1819
imp 1820 89
* 1776 1002
s 1822
= 7 1823
imp 1824 89
all 1825
imp 1826 89
* 1 1823
+ 1828 5
= 1076 1829
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 1827 1834
imp 1835 89
imp 1836 1431
imp 1821 1837
imp 1806 1838
imp 1791 1839
all 1840
all 1841
all 1842
all 1843
imp 1775 1844
imp 1440 1845
all 1846
= 2 364
imp 1848 89
all 1849
imp 1850 89
* 51 1065
s 1852
= 562 1853
imp 1854 89
all 1855
imp 1856 89
* 1 1853
+ 1858 127
= 1064 1859
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
imp 1857 1864
imp 1865 89
* 51 1239
s 1867
= 665 1868
imp 1869 89
all 1870
imp 1871 89
* 1 1868
+ 1873 112
= 1059 1874
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
imp 1872 1879
imp 1880 89
= 169 1078
imp 1882 89
all 1883
imp 1884 89
+ 1084 17
= 1083 1886
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
imp 1885 1891
imp 1892 89
= 7 1094
imp 1894 89
all 1895
imp 1896 89
+ 1099 5
= 1002 1898
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
imp 1897 1903
imp 1904 89
imp 1905 1747
imp 1893 1906
imp 1881 1907
imp 1866 1908
all 1909
all 1910
all 1911
all 1912
imp 1851 1913
ind 1440
+ 741 1421
+ 1016 1423
= 1916 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
= 1 127
= 216 1853
imp 1926 89
all 1927
imp 1928 89
+ 1858 0
= 1064 1930
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
imp 1929 1935
imp 1936 89
* 51 1064
s 1938
= 1198 1939
imp 1940 89
all 1941
imp 1942 89
* 1 1939
+ 1944 364
= 1058 1945
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
imp 1943 1950
imp 1951 89
= 7 1939
imp 1953 89
all 1954
imp 1955 89
+ 1944 5
= 1058 1957
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
imp 1956 1962
imp 1963 89
= 127 1
imp 1964 1965
imp 1952 1966
* 51 1058
s 1968
= 169 1969
imp 1970 89
all 1971
imp 1972 89
* 1 1969
+ 1974 17
= 1061 1975
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
imp 1973 1980
imp 1981 89
= 7 1969
imp 1983 89
all 1984
imp 1985 89
+ 1974 5
= 1061 1987
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
imp 1986 1992
imp 1993 89
imp 1994 104
imp 1982 1995
all 1996
* 283 1061
s 1998
= 169 1999
imp 2000 89
all 2001
imp 2002 89
* 1 1999
+ 2004 17
= 1311 2005
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
imp 2003 2010
imp 2011 89
= 7 1999
imp 2013 89
all 2014
imp 2015 89
+ 2004 5
= 1311 2017
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
imp 2016 2022
imp 2023 89
imp 2024 104
imp 2012 2025
all 2026
all 2027
= 1309 462
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
imp 460 2033
imp 2034 89
= 1309 617
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
imp 616 2040
imp 2041 89
imp 2042 104
imp 2035 2043
all 2044
all 2045
all 2046
spec 630 1065 1411
spec 2047 1059 2048
spec 2028 0 2049
spec 1997 112 2050
spec 1967 0 2051
mp 1866 2052 1411
mp 1937 2053 1411
refl 112
law 2055
subst 1925 112 0 2054 2056
+ 0 112
+ 2058 1421
+ 739 1423
= 2059 2060
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
= 1 112
= 216 1868
imp 2069 89
all 2070
imp 2071 89
+ 1873 0
= 1059 2073
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
imp 2072 2078
imp 2079 89
* 51 1059
s 2081
= 562 2082
imp 2083 89
all 2084
imp 2085 89
* 1 2082
+ 2087 127
= 1065 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 2086 2093
imp 2094 89
= 7 2082
imp 2096 89
all 2097
imp 2098 89
+ 2087 5
= 1065 2100
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 2099 2105
imp 2106 89
= 112 1
imp 2107 2108
imp 2095 2109
= 169 1853
imp 2111 89
all 2112
imp 2113 89
+ 1858 17
= 1064 2115
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
imp 2114 2120
imp 2121 89
= 7 1853
imp 2123 89
all 2124
imp 2125 89
+ 1858 5
= 1064 2127
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 2126 2132
imp 2133 89
imp 2134 104
imp 2122 2135
all 2136
* 283 1064
s 2138
= 169 2139
imp 2140 89
all 2141
imp 2142 89
* 1 2139
+ 2144 17
= 1058 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 2143 2150
imp 2151 89
= 7 2139
imp 2153 89
all 2154
imp 2155 89
+ 2144 5
= 1058 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2156 2162
imp 2163 89
imp 2164 104
imp 2152 2165
all 2166
all 2167
= 1061 462
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
imp 460 2173
imp 2174 89
= 1061 617
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 616 2180
imp 2181 89
imp 2182 104
imp 2175 2183
all 2184
all 2185
all 2186
spec 630 1239 1411
spec 2187 1083 2188
spec 2168 0 2189
spec 2137 17 2190
spec 2110 0 2191
mp 1881 2192 1411
mp 2080 2193 1411
refl 17
law 2195
subst 2068 17 0 2194 2196
+ 0 17
+ 2198 1423
= 2059 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
= 1 17
* 51 1083
s 2208
= 665 2209
imp 2210 89
all 2211
imp 2212 89
* 1 2209
+ 2214 112
= 1239 2215
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
imp 2213 2220
imp 2221 89
= 7 2209
imp 2223 89
all 2224
imp 2225 89
+ 2214 5
= 1239 2227
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
imp 2226 2232
imp 2233 89
= 17 1
imp 2234 2235
imp 2222 2236
= 169 1868
imp 2238 89
all 2239
imp 2240 89
+ 1873 17
= 1059 2242
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
imp 2241 2247
imp 2248 89
= 7 1868
imp 2250 89
all 2251
imp 2252 89
+ 1873 5
= 1059 2254
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
imp 2253 2259
imp 2260 89
imp 2261 104
imp 2249 2262
all 2263
* 283 1059
s 2265
= 169 2266
imp 2267 89
all 2268
imp 2269 89
* 1 2266
+ 2271 17
= 1065 2272
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
imp 2270 2277
imp 2278 89
= 7 2266
imp 2280 89
all 2281
imp 2282 89
+ 2271 5
= 1065 2284
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
imp 2283 2289
imp 2290 89
imp 2291 104
imp 2279 2292
all 2293
all 2294
= 1064 462
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 460 2300
imp 2301 89
= 1064 617
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
imp 616 2307
imp 2308 89
imp 2309 104
imp 2302 2310
all 2311
all 2312
all 2313
spec 630 1076 1411
spec 2314 1002 2315
spec 2295 0 2316
spec 2264 5 2317
spec 2237 0 2318
mp 1893 2319 1411
mp 1092 2320 1411
refl 5
law 2322
subst 2207 5 0 2321 2323
+ 2198 1421
+ 0 0
+ 2326 1423
= 2325 2327
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
= 1 5
* 51 1002
s 2336
= 169 2337
imp 2338 89
all 2339
imp 2340 89
* 1 2337
+ 2342 17
= 1076 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 2341 2348
imp 2349 89
= 7 2337
imp 2351 89
all 2352
imp 2353 89
+ 2342 5
= 1076 2355
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 2354 2360
imp 2361 89
imp 2362 104
imp 2350 2363
= 7 1078
imp 2365 89
all 2366
imp 2367 89
+ 1084 5
= 1083 2369
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
imp 2368 2374
imp 2375 89
imp 2376 104
imp 1893 2377
all 2378
* 283 1083
s 2380
= 169 2381
imp 2382 89
all 2383
imp 2384 89
* 1 2381
+ 2386 17
= 1239 2387
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
imp 2385 2392
imp 2393 89
= 7 2381
imp 2395 89
all 2396
imp 2397 89
+ 2386 5
= 1239 2399
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
imp 2398 2404
imp 2405 89
imp 2406 104
imp 2394 2407
all 2408
all 2409
= 1059 462
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
imp 460 2415
imp 2416 89
= 1059 617
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
imp 616 2422
imp 2423 89
imp 2424 104
imp 2417 2425
all 2426
all 2427
all 2428
spec 630 951 1411
spec 2429 949 2430
spec 2410 0 2431
spec 2379 1 2432
spec 2364 0 2433
mp 1905 2434 1411
mp 1107 2435 1411
refl 1
law 2437
subst 2335 1 0 2436 2438
+ 17 1421
+ 17 1423
= 2440 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
spec 726 1309 1411
spec 2448 2326 2449
subst 2334 0 1 2439 2450
subst 2206 0 5 2324 2451
subst 2067 0 17 2197 2452
subst 1924 0 112 2057 2453
intro 2454
intro 2455
intro 2456
intro 2457
gen 2458
gen 2459
gen 2460
gen 2461
intro 2462
mp 1914 1915 2463
* 1272 1058
s 2465
= 7 2466
imp 2467 89
all 2468
imp 2469 89
* 1 2466
+ 2471 5
= 1061 2472
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
imp 2470 2477
imp 2478 89
imp 2479 89
all 2480
* 168 1061
s 2482
= 7 2483
imp 2484 89
all 2485
imp 2486 89
* 1 2483
+ 2488 5
= 1311 2489
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
imp 2487 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
= 1309 318
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
imp 307 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
all 2509
spec 335 1064 1411
spec 2510 1065 2511
spec 2499 127 2512
v n25
* 2514 5
+ 860 2515
* 2514 1
+ 1016 2517
= 2516 2518
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
* 1519 1064
s 2526
= 7 2527
imp 2528 89
all 2529
imp 2530 89
* 1 2527
+ 2532 5
= 1058 2533
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
imp 2531 2538
imp 2539 89
imp 2540 89
all 2541
* 168 1058
s 2543
= 7 2544
imp 2545 89
all 2546
imp 2547 89
* 1 2544
+ 2549 5
= 1061 2550
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
imp 2548 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
= 1311 318
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 307 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
all 2570
spec 335 1065 1411
spec 2571 1059 2572
spec 2560 364 2573
v n26
* 2575 5
+ 834 2576
* 2575 1
+ 837 2578
= 2577 2579
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
* 1597 1065
s 2587
= 7 2588
imp 2589 89
all 2590
imp 2591 89
* 1 2588
+ 2593 5
= 1064 2594
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
imp 2592 2599
imp 2600 89
imp 2601 89
all 2602
* 168 1064
s 2604
= 7 2605
imp 2606 89
all 2607
imp 2608 89
* 1 2605
+ 2610 5
= 1058 2611
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 2609 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
= 1061 318
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
imp 307 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
all 2631
spec 335 1059 1411
spec 2632 1239 2633
spec 2621 512 2634
+ 690 364
v n27
* 2637 5
+ 2636 2638
+ 519 512
* 2637 1
+ 2640 2641
= 2639 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
* 1676 1059
s 2650
= 7 2651
imp 2652 89
all 2653
imp 2654 89
* 1 2651
+ 2656 5
= 1065 2657
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
imp 2655 2662
imp 2663 89
imp 2664 89
all 2665
* 168 1065
s 2667
= 7 2668
imp 2669 89
all 2670
imp 2671 89
* 1 2668
+ 2673 5
= 1064 2674
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
imp 2672 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
= 1058 318
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 307 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
all 2694
spec 335 1239 1411
spec 2695 1083 2696
spec 2684 519 2697
v n28
* 2699 5
+ 950 2700
* 2699 1
+ 954 2702
= 2701 2703
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
* 2637 364
* 2575 127
+ 2711 2712
+ 5 2713
s 2714
+ 2715 1
s 951
s 2717
* 2718 1266
s 2719
= 2716 2720
imp 2721 89
all 2722
imp 2723 89
* 1 2720
+ 2725 2714
= 1264 2726
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
imp 2724 2731
imp 2732 89
* 2575 364
* 2637 127
+ 2734 2735
s 2736
+ 2737 1
* 2718 1311
s 2739
= 2738 2740
imp 2741 89
all 2742
imp 2743 89
* 1 2740
+ 2745 2736
= 1309 2746
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
imp 2744 2751
imp 2752 89
* 2514 112
* 1420 17
+ 2754 2755
+ 5 2756
s 2757
+ 2758 1
* 2718 1058
s 2760
= 2759 2761
imp 2762 89
all 2763
imp 2764 89
* 1 2761
+ 2766 2757
= 1061 2767
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 2765 2772
imp 2773 89
* 1420 112
* 2514 17
+ 2775 2776
s 2777
+ 2778 1
* 2718 1065
s 2780
= 2779 2781
imp 2782 89
all 2783
imp 2784 89
* 1 2781
+ 2786 2777
= 1064 2787
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
imp 2785 2792
imp 2793 89
imp 2794 89
imp 2774 2795
imp 2796 89
imp 2797 89
imp 2753 2798
imp 2799 89
imp 2800 89
imp 2733 2801
imp 2802 89
imp 2803 89
all 2804
* 1676 1064
s 2806
= 169 2807
imp 2808 89
all 2809
imp 2810 89
* 1 2807
+ 2812 17
= 1058 2813
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
imp 2811 2818
imp 2819 89
* 1676 1061
s 2821
= 665 2822
imp 2823 89
all 2824
imp 2825 89
* 1 2822
+ 2827 112
= 1311 2828
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
imp 2826 2833
imp 2834 89
* 1676 1309
s 2836
= 562 2837
imp 2838 89
all 2839
imp 2840 89
* 1 2837
+ 2842 127
= 1266 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 2841 2848
imp 2849 89
+ 1676 1
= 2851 1239
imp 2852 89
all 2853
imp 2854 89
+ 2717 1
= 2856 1059
imp 2857 89
all 2858
imp 2859 89
* 2717 1266
s 2861
= 1198 2862
imp 2863 89
all 2864
imp 2865 89
* 1 2862
+ 2867 364
= 1264 2868
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
imp 2866 2873
imp 2874 89
* 2717 1311
s 2876
= 562 2877
imp 2878 89
all 2879
imp 2880 89
* 1 2877
+ 2882 127
= 1309 2883
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
imp 2881 2888
imp 2889 89
* 2717 1058
s 2891
= 665 2892
imp 2893 89
all 2894
imp 2895 89
* 1 2892
+ 2897 112
= 1061 2898
imp 2899 89
all 2900
imp 2901 89
imp 2902 89
imp 2896 2903
imp 2904 89
* 2717 1065
s 2906
= 7 2907
imp 2908 89
all 2909
imp 2910 89
* 1 2907
+ 2912 5
= 1064 2913
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
imp 2911 2918
imp 2919 89
* 2699 512
+ 2921 2711
+ 5 2922
s 2923
+ 2924 1
s 1002
s 2926
* 2927 1264
s 2928
= 2925 2929
imp 2930 89
all 2931
imp 2932 89
* 1 2929
+ 2934 2923
= 1420 2935
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
imp 2933 2940
imp 2941 89
* 2637 512
* 2699 364
+ 2943 2944
s 2945
+ 2946 1
* 2927 1309
s 2948
= 2947 2949
imp 2950 89
all 2951
imp 2952 89
* 1 2949
+ 2954 2945
= 1266 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2953 2960
imp 2961 89
+ 2712 2776
+ 5 2963
s 2964
+ 2965 1
* 2927 1061
s 2967
= 2966 2968
imp 2969 89
all 2970
imp 2971 89
* 1 2968
+ 2973 2964
= 1311 2974
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
imp 2972 2979
imp 2980 89
* 2514 127
* 2575 17
+ 2982 2983
s 2984
+ 2985 1
* 2927 1064
s 2987
= 2986 2988
imp 2989 89
all 2990
imp 2991 89
* 1 2988
+ 2993 2984
= 1058 2994
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 2992 2999
imp 3000 89
imp 3001 89
imp 2981 3002
imp 3003 89
imp 3004 89
imp 2962 3005
imp 3006 89
imp 3007 89
imp 2942 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 2920 3013
imp 2905 3014
imp 2890 3015
imp 2875 3016
imp 2860 3017
+ 2926 1
= 3019 1065
imp 3020 89
all 3021
imp 3022 89
* 2926 1264
s 3024
= 1518 3025
imp 3026 89
all 3027
imp 3028 89
* 1 3025
+ 3030 512
= 1420 3031
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 3029 3036
imp 3037 89
* 2926 1309
s 3039
= 1198 3040
imp 3041 89
all 3042
imp 3043 89
* 1 3040
+ 3045 364
= 1266 3046
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 3044 3051
imp 3052 89
* 2926 1061
s 3054
= 169 3055
imp 3056 89
all 3057
imp 3058 89
* 1 3055
+ 3060 17
= 1311 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 3059 3066
imp 3067 89
* 2926 1064
s 3069
= 7 3070
imp 3071 89
all 3072
imp 3073 89
* 1 3070
+ 3075 5
= 1058 3076
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
imp 3074 3081
imp 3082 89
v n29
* 3084 519
+ 3085 2921
+ 5 3086
s 3087
+ 3088 1
s 1076
s 3090
* 3091 1420
s 3092
= 3089 3093
imp 3094 89
all 3095
imp 3096 89
* 1 3093
+ 3098 3087
= 2514 3099
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
imp 3097 3104
imp 3105 89
* 2699 519
* 3084 512
+ 3107 3108
s 3109
+ 3110 1
* 3091 1266
s 3112
= 3111 3113
imp 3114 89
all 3115
imp 3116 89
* 1 3113
+ 3118 3109
= 1264 3119
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
imp 3117 3124
imp 3125 89
* 2637 112
+ 3127 2983
+ 5 3128
s 3129
+ 3130 1
* 3091 1311
s 3132
= 3131 3133
imp 3134 89
all 3135
imp 3136 89
* 1 3133
+ 3138 3129
= 1309 3139
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
imp 3137 3144
imp 3145 89
* 2575 112
* 2637 17
+ 3147 3148
s 3149
+ 3150 1
* 3091 1058
s 3152
= 3151 3153
imp 3154 89
all 3155
imp 3156 89
* 1 3153
+ 3158 3149
= 1061 3159
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
imp 3157 3164
imp 3165 89
imp 3166 89
imp 3146 3167
imp 3168 89
imp 3169 89
imp 3126 3170
imp 3171 89
imp 3172 89
imp 3106 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3083 3178
imp 3068 3179
imp 3053 3180
imp 3038 3181
imp 3023 3182
all 3183
+ 3090 1
= 3185 1064
imp 3186 89
all 3187
imp 3188 89
* 3090 1420
s 3190
= 1596 3191
imp 3192 89
all 3193
imp 3194 89
* 1 3191
+ 3196 519
= 2514 3197
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
imp 3195 3202
imp 3203 89
* 3090 1266
s 3205
= 665 3206
imp 3207 89
all 3208
imp 3209 89
* 1 3206
+ 3211 112
= 1264 3212
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
imp 3210 3217
imp 3218 89
* 3090 1311
s 3220
= 169 3221
imp 3222 89
all 3223
imp 3224 89
* 1 3221
+ 3226 17
= 1309 3227
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
imp 3225 3232
imp 3233 89
* 3090 1058
s 3235
= 7 3236
imp 3237 89
all 3238
imp 3239 89
* 1 3236
+ 3241 5
= 1061 3242
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 3240 3247
imp 3248 89
v n30
* 3250 690
* 3084 127
+ 3251 3252
+ 5 3253
s 3254
+ 3255 1
s 1083
s 3257
* 3258 2514
s 3259
= 3256 3260
imp 3261 89
all 3262
imp 3263 89
* 1 3260
+ 3265 3254
= 2575 3266
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 3264 3271
imp 3272 89
* 3084 690
* 3250 127
+ 3274 3275
s 3276
+ 3277 1
* 3258 1264
s 3279
= 3278 3280
imp 3281 89
all 3282
imp 3283 89
* 1 3280
+ 3285 3276
= 1420 3286
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
imp 3284 3291
imp 3292 89
* 2699 112
+ 3294 3148
+ 5 3295
s 3296
+ 3297 1
* 3258 1309
s 3299
= 3298 3300
imp 3301 89
all 3302
imp 3303 89
* 1 3300
+ 3305 3296
= 1266 3306
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
imp 3304 3311
imp 3312 89
* 2699 17
+ 3127 3314
s 3315
+ 3316 1
* 3258 1061
s 3318
= 3317 3319
imp 3320 89
all 3321
imp 3322 89
* 1 3319
+ 3324 3315
= 1311 3325
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 3323 3330
imp 3331 89
imp 3332 89
imp 3313 3333
imp 3334 89
imp 3335 89
imp 3293 3336
imp 3337 89
imp 3338 89
imp 3273 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3249 3344
imp 3234 3345
imp 3219 3346
imp 3204 3347
imp 3189 3348
all 3349
all 3350
+ 3257 1
= 3352 1058
imp 3353 89
all 3354
imp 3355 89
* 3257 2514
s 3357
= 562 3358
imp 3359 89
all 3360
imp 3361 89
* 1 3358
+ 3363 127
= 2575 3364
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
imp 3362 3369
imp 3370 89
* 3257 1264
s 3372
= 665 3373
imp 3374 89
all 3375
imp 3376 89
* 1 3373
+ 3378 112
= 1420 3379
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
imp 3377 3384
imp 3385 89
* 3257 1309
s 3387
= 169 3388
imp 3389 89
all 3390
imp 3391 89
* 1 3388
+ 3393 17
= 1266 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 3392 3399
imp 3400 89
* 3257 1061
s 3402
= 7 3403
imp 3404 89
all 3405
imp 3406 89
* 1 3403
+ 3408 5
= 1311 3409
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
imp 3407 3414
imp 3415 89
v n31
* 3417 364
+ 3418 3275
+ 5 3419
s 3420
+ 3421 1
s 1239
s 3423
* 3424 2575
s 3425
= 3422 3426
imp 3427 89
all 3428
imp 3429 89
* 1 3426
+ 3431 3420
= 2637 3432
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
imp 3430 3437
imp 3438 89
* 3250 364
* 3417 127
+ 3440 3441
s 3442
+ 3443 1
* 3424 1420
s 3445
= 3444 3446
imp 3447 89
all 3448
imp 3449 89
* 1 3446
+ 3451 3442
= 2514 3452
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
imp 3450 3457
imp 3458 89
* 3084 112
+ 3460 3314
+ 5 3461
s 3462
+ 3463 1
* 3424 1266
s 3465
= 3464 3466
imp 3467 89
all 3468
imp 3469 89
* 1 3466
+ 3471 3462
= 1264 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 3470 3477
imp 3478 89
* 3084 17
+ 3294 3480
s 3481
+ 3482 1
* 3424 1311
s 3484
= 3483 3485
imp 3486 89
all 3487
imp 3488 89
* 1 3485
+ 3490 3481
= 1309 3491
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
imp 3489 3496
imp 3497 89
imp 3498 89
imp 3479 3499
imp 3500 89
imp 3501 89
imp 3459 3502
imp 3503 89
imp 3504 89
imp 3439 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3416 3510
imp 3401 3511
imp 3386 3512
imp 3371 3513
imp 3356 3514
all 3515
all 3516
all 3517
= 1198 1061
imp 3519 89
all 3520
imp 3521 89
* 563 2575
s 3523
= 562 3524
imp 3525 89
all 3526
imp 3527 89
* 1 3524
+ 3529 127
= 2637 3530
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
imp 3528 3535
imp 3536 89
* 563 1420
s 3538
= 665 3539
imp 3540 89
all 3541
imp 3542 89
* 1 3539
+ 3544 112
= 2514 3545
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
imp 3543 3550
imp 3551 89
* 563 1266
s 3553
= 169 3554
imp 3555 89
all 3556
imp 3557 89
* 1 3554
+ 3559 17
= 1264 3560
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
imp 3558 3565
imp 3566 89
* 563 1311
s 3568
= 7 3569
imp 3570 89
all 3571
imp 3572 89
* 1 3569
+ 3574 5
= 1309 3575
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
imp 3573 3580
imp 3581 89
v n32
* 3583 364
+ 3584 3441
+ 5 3585
s 3586
+ 3587 1
* 1273 2637
s 3589
= 3588 3590
imp 3591 89
all 3592
imp 3593 89
* 1 3590
+ 3595 3586
= 2699 3596
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
imp 3594 3601
imp 3602 89
* 3583 127
+ 3418 3604
s 3605
+ 3606 1
* 1273 2514
s 3608
= 3607 3609
imp 3610 89
all 3611
imp 3612 89
* 1 3609
+ 3614 3605
= 2575 3615
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
imp 3613 3620
imp 3621 89
* 3250 112
+ 3623 3480
+ 5 3624
s 3625
+ 3626 1
* 1273 1264
s 3628
= 3627 3629
imp 3630 89
all 3631
imp 3632 89
* 1 3629
+ 3634 3625
= 1420 3635
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
imp 3633 3640
imp 3641 89
* 3250 17
+ 3460 3643
s 3644
+ 3645 1
* 1273 1309
s 3647
= 3646 3648
imp 3649 89
all 3650
imp 3651 89
* 1 3648
+ 3653 3644
= 1266 3654
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 3652 3659
imp 3660 89
imp 3661 89
imp 3642 3662
imp 3663 89
imp 3664 89
imp 3622 3665
imp 3666 89
imp 3667 89
imp 3603 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3582 3673
imp 3567 3674
imp 3552 3675
imp 3537 3676
imp 3522 3677
all 3678
all 3679
all 3680
all 3681
spec 3682 690 1411
spec 3518 112 3683
spec 3351 17 3684
spec 3184 5 3685
spec 3018 1 3686
mp 2855 3687 1411
mp 2850 3688 1411
mp 2835 3689 1411
mp 2820 3690 1411
mp 2664 3691 1411
* 3084 5
+ 1001 3693
* 3084 1
+ 1005 3695
= 3694 3696
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
+ 17 690
* 3250 5
+ 3704 3705
+ 951 949
* 3250 1
+ 3707 3708
= 3706 3709
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
+ 2712 2754
+ 1 3717
= 1 949
= 2851 2720
imp 3720 89
all 3721
imp 3722 89
+ 2725 949
= 1264 3724
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
imp 3723 3729
imp 3730 89
= 2856 2929
imp 3732 89
all 3733
imp 3734 89
+ 2934 951
= 1420 3736
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 3735 3741
imp 3742 89
= 7 2929
imp 3744 89
all 3745
imp 3746 89
+ 2934 5
= 1420 3748
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
imp 3747 3753
imp 3754 89
= 949 1
imp 3755 3756
imp 3743 3757
= 169 3093
imp 3759 89
all 3760
imp 3761 89
+ 3098 17
= 2514 3763
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
imp 3762 3768
imp 3769 89
= 7 3093
imp 3771 89
all 3772
imp 3773 89
+ 3098 5
= 2514 3775
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 3774 3780
imp 3781 89
imp 3782 104
imp 3770 3783
all 3784
* 283 2514
s 3786
= 169 3787
imp 3788 89
all 3789
imp 3790 89
* 1 3787
+ 3792 17
= 2575 3793
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
imp 3791 3798
imp 3799 89
= 7 3787
imp 3801 89
all 3802
imp 3803 89
+ 3792 5
= 2575 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 3804 3810
imp 3811 89
imp 3812 104
imp 3800 3813
all 3814
all 3815
= 2637 462
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
imp 460 3821
imp 3822 89
= 2637 617
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 616 3828
imp 3829 89
imp 3830 104
imp 3823 3831
all 3832
all 3833
all 3834
spec 630 1266 1411
spec 3835 1309 3836
spec 3816 1676 3837
spec 3785 690 3838
spec 3758 3718 3839
mp 3731 3840 1411
mp 2733 3841 1411
refl 690
law 3843
subst 3719 690 3718 3842 3844
+ 112 3086
+ 3846 690
+ 3847 3705
+ 17 949
+ 3849 3708
= 3848 3850
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
+ 2982 3147
= 1 690
+ 1597 1
= 3860 2740
imp 3861 89
all 3862
imp 3863 89
+ 2745 690
= 1309 3865
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
imp 3864 3870
imp 3871 89
= 2851 2949
imp 3873 89
all 3874
imp 3875 89
+ 2954 949
= 1266 3877
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
imp 3876 3882
imp 3883 89
= 7 2949
imp 3885 89
all 3886
imp 3887 89
+ 2954 5
= 1266 3889
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
imp 3888 3894
imp 3895 89
= 690 1
imp 3896 3897
imp 3884 3898
= 169 3113
imp 3900 89
all 3901
imp 3902 89
+ 3118 17
= 1264 3904
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
imp 3903 3909
imp 3910 89
= 7 3113
imp 3912 89
all 3913
imp 3914 89
+ 3118 5
= 1264 3916
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
imp 3915 3921
imp 3922 89
imp 3923 104
imp 3911 3924
all 3925
* 283 1264
s 3927
= 169 3928
imp 3929 89
all 3930
imp 3931 89
* 1 3928
+ 3933 17
= 1420 3934
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
imp 3932 3939
imp 3940 89
= 7 3928
imp 3942 89
all 3943
imp 3944 89
+ 3933 5
= 1420 3946
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
imp 3945 3951
imp 3952 89
imp 3953 104
imp 3941 3954
all 3955
all 3956
= 2514 462
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
imp 460 3962
imp 3963 89
= 2514 617
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
imp 616 3969
imp 3970 89
imp 3971 104
imp 3964 3972
all 3973
all 3974
all 3975
spec 630 1311 1411
spec 3976 1061 3977
spec 3957 1676 3978
spec 3926 519 3979
spec 3899 3858 3980
mp 3872 3981 1411
mp 2753 3982 1411
refl 519
law 3984
subst 3859 519 3858 3983 3985
+ 3109 17
+ 3987 3708
= 3848 3988
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
+ 2755 1737
+ 1 3996
= 1 519
= 1596 2761
imp 3999 89
all 4000
imp 4001 89
+ 2766 519
= 1061 4003
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
imp 4002 4008
imp 4009 89
= 3860 2968
imp 4011 89
all 4012
imp 4013 89
+ 2973 690
= 1311 4015
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
imp 4014 4020
imp 4021 89
= 7 2968
imp 4023 89
all 4024
imp 4025 89
+ 2973 5
= 1311 4027
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
imp 4026 4032
imp 4033 89
= 519 1
imp 4034 4035
imp 4022 4036
= 169 3133
imp 4038 89
all 4039
imp 4040 89
+ 3138 17
= 1309 4042
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
imp 4041 4047
imp 4048 89
= 7 3133
imp 4050 89
all 4051
imp 4052 89
+ 3138 5
= 1309 4054
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
imp 4053 4059
imp 4060 89
imp 4061 104
imp 4049 4062
all 4063
* 283 1309
s 4065
= 169 4066
imp 4067 89
all 4068
imp 4069 89
* 1 4066
+ 4071 17
= 1266 4072
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
imp 4070 4077
imp 4078 89
= 7 4066
imp 4080 89
all 4081
imp 4082 89
+ 4071 5
= 1266 4084
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
imp 4083 4089
imp 4090 89
imp 4091 104
imp 4079 4092
all 4093
all 4094
= 1264 462
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
imp 460 4100
imp 4101 89
= 1264 617
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
imp 616 4107
imp 4108 89
imp 4109 104
imp 4102 4110
all 4111
all 4112
all 4113
spec 630 1058 1411
spec 4114 1064 4115
spec 4095 1676 4116
spec 4064 512 4117
spec 4037 3997 4118
mp 4010 4119 1411
mp 2774 4120 1411
refl 512
law 4122
subst 3998 512 3997 4121 4123
+ 3846 17
+ 4125 3705
+ 112 2713
+ 3109 4127
+ 4128 3708
= 4126 4129
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
* 1264 17
+ 4137 1421
= 1 512
= 1518 2781
imp 4140 89
all 4141
imp 4142 89
+ 2786 512
= 1064 4144
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
imp 4143 4149
imp 4150 89
= 1596 2988
imp 4152 89
all 4153
imp 4154 89
+ 2993 519
= 1058 4156
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
imp 4155 4161
imp 4162 89
= 7 2988
imp 4164 89
all 4165
imp 4166 89
+ 2993 5
= 1058 4168
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
imp 4167 4173
imp 4174 89
= 512 1
imp 4175 4176
imp 4163 4177
= 169 3153
imp 4179 89
all 4180
imp 4181 89
+ 3158 17
= 1061 4183
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
imp 4182 4188
imp 4189 89
= 7 3153
imp 4191 89
all 4192
imp 4193 89
+ 3158 5
= 1061 4195
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
imp 4194 4200
imp 4201 89
imp 4202 104
imp 4190 4203
all 4204
spec 2028 1676 2049
spec 4205 364 4206
spec 4178 4138 4207
mp 4151 4208 1411
mp 2794 4209 1411
refl 364
law 4211
subst 4139 364 4138 4210 4212
+ 860 3693
+ 1016 3695
= 4214 4215
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
+ 2699 2514
+ 4223 3693
+ 2637 2575
+ 4225 3695
= 4224 4226
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
+ 3084 2575
+ 4234 3705
+ 2699 2637
+ 4236 3708
= 4235 4237
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
+ 834 3705
+ 837 3708
= 4245 4246
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
+ 17 3086
+ 4254 2736
+ 4255 3705
+ 17 2713
+ 3109 4257
+ 4258 3708
= 4256 4259
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 4253 4266
imp 4244 4267
+ 3250 2637
* 3417 5
+ 4269 4270
+ 3084 2699
* 3417 1
+ 4272 4273
= 4271 4274
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
+ 690 112
+ 4282 4270
+ 2640 4273
= 4283 4284
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
+ 3251 3085
+ 17 4292
+ 2943 3294
+ 4293 4294
+ 4295 4270
* 3250 519
+ 3274 4297
+ 2921 3127
+ 17 4299
+ 4298 4300
+ 4301 4273
= 4296 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 4291 4309
imp 4281 4310
all 4311
+ 3417 2699
* 3583 5
+ 4313 4314
+ 3250 3084
* 3583 1
+ 4316 4317
= 4315 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
+ 949 112
+ 4326 4314
+ 690 127
+ 4328 4317
= 4327 4329
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
* 3417 949
+ 4337 3251
+ 17 4338
* 2699 127
+ 4340 3460
+ 4339 4341
+ 4342 4314
* 3250 949
* 3417 690
+ 4344 4345
+ 3252 3294
+ 17 4347
+ 4346 4348
+ 4349 4317
= 4343 4350
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 4336 4357
imp 4325 4358
all 4359
all 4360
+ 3583 3084
v n33
* 4363 5
+ 4362 4364
+ 3417 3250
* 4363 1
+ 4366 4367
= 4365 4368
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
+ 951 112
+ 4376 4364
+ 1016 4367
= 4377 4378
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
* 3583 951
+ 4386 3418
+ 17 4387
+ 3252 3623
+ 4388 4389
+ 4390 4364
* 3417 951
+ 4392 3584
+ 3275 3460
+ 17 4394
+ 4393 4395
+ 4396 4367
= 4391 4397
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4385 4404
imp 4375 4405
all 4406
all 4407
all 4408
+ 4363 3250
v n34
* 4411 5
+ 4410 4412
+ 3583 3417
* 4411 1
+ 4414 4415
= 4413 4416
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
+ 860 4412
+ 1016 4415
= 4424 4425
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
* 4363 512
+ 4433 3584
+ 17 4434
* 3417 112
+ 3275 4436
+ 4435 4437
+ 4438 4412
* 3583 512
* 4363 364
+ 4440 4441
+ 3441 3623
+ 17 4443
+ 4442 4444
+ 4445 4415
= 4439 4446
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4432 4453
imp 4423 4454
all 4455
all 4456
all 4457
all 4458
+ 4411 519
v n35
* 4461 5
+ 4460 4462
+ 4363 3583
* 4461 1
+ 4464 4465
= 4463 4466
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
+ 860 4462
+ 1016 4465
= 4474 4475
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
* 4411 512
+ 4483 4441
+ 17 4484
* 3583 112
+ 927 4486
+ 4485 4487
+ 4488 4462
* 4411 364
+ 4433 4490
+ 3604 929
+ 17 4492
+ 4491 4493
+ 4494 4465
= 4489 4495
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 4482 4502
imp 4473 4503
all 4504
all 4505
all 4506
all 4507
all 4508
+ 4461 519
v n36
* 4511 5
+ 4510 4512
+ 4411 690
* 4511 1
+ 4514 4515
= 4513 4516
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
+ 860 4512
+ 1016 4515
= 4524 4525
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
* 4461 512
+ 4533 4490
+ 17 4534
+ 4535 1029
+ 4536 4512
* 4461 364
+ 4483 4538
+ 4539 1036
+ 4540 4515
= 4537 4541
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4532 4548
imp 4523 4549
all 4550
all 4551
all 4552
all 4553
all 4554
all 4555
+ 4511 519
v n37
* 4558 5
+ 4557 4559
* 4558 1
+ 1005 4561
= 4560 4562
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
+ 860 4559
+ 1016 4561
= 4570 4571
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
* 4511 512
+ 4579 973
+ 17 4580
+ 4581 1029
+ 4582 4559
* 4511 364
+ 1032 4584
+ 4585 1036
+ 4586 4561
= 4583 4587
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 4578 4594
imp 4569 4595
all 4596
all 4597
all 4598
all 4599
all 4600
all 4601
all 4602
v n38
* 4604 5
+ 1001 4605
* 4604 1
+ 1005 4607
= 4606 4608
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
+ 860 4605
+ 1016 4607
= 4616 4617
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
+ 1030 4605
+ 1037 4607
= 4625 4626
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4624 4633
imp 4615 4634
all 4635
all 4636
all 4637
all 4638
all 4639
all 4640
all 4641
all 4642
spec 1056 2637 1411
spec 4643 2575 4644
spec 4603 2514 4645
spec 4556 1420 4646
spec 4509 1264 4647
spec 4459 127 4648
spec 4409 112 4649
spec 4361 17 4650
spec 4312 5 4651
spec 4268 1 4652
mp 4233 4653 1411
= 169 2907
imp 4655 89
all 4656
imp 4657 89
+ 2912 17
= 1064 4659
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
imp 4658 4664
imp 4665 89
= 562 3055
imp 4667 89
all 4668
imp 4669 89
+ 3060 127
= 1311 4671
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
imp 4670 4676
imp 4677 89
+ 858 3705
= 4679 4246
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 3083 4686
imp 4678 4687
imp 3053 4688
imp 3038 4689
= 1518 3206
imp 4691 89
all 4692
imp 4693 89
+ 3211 512
= 1264 4695
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
imp 4694 4700
imp 4701 89
+ 1658 4270
+ 519 112
+ 4704 4273
= 4703 4705
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 3249 4712
imp 3234 4713
imp 4702 4714
imp 3204 4715
all 4716
= 3860 3358
imp 4718 89
all 4719
imp 4720 89
+ 3363 690
= 2575 4722
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
imp 4721 4727
imp 4728 89
+ 949 17
+ 4730 4314
+ 849 4317
= 4731 4732
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 3416 4739
imp 3401 4740
imp 3386 4741
imp 4729 4742
all 4743
all 4744
* 3423 2575
s 4746
= 562 4747
imp 4748 89
all 4749
imp 4750 89
* 1 4747
+ 4752 127
= 2637 4753
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
imp 4751 4758
imp 4759 89
* 3423 1420
s 4761
= 665 4762
imp 4763 89
all 4764
imp 4765 89
* 1 4762
+ 4767 112
= 2514 4768
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
imp 4766 4773
imp 4774 89
* 3423 1266
s 4776
= 169 4777
imp 4778 89
all 4779
imp 4780 89
* 1 4777
+ 4782 17
= 1264 4783
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
imp 4781 4788
imp 4789 89
* 3423 1311
s 4791
= 7 4792
imp 4793 89
all 4794
imp 4795 89
* 1 4792
+ 4797 5
= 1309 4798
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
imp 4796 4803
imp 4804 89
+ 847 4364
+ 849 4367
= 4806 4807
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4805 4814
imp 4790 4815
imp 4775 4816
imp 4760 4817
all 4818
all 4819
all 4820
+ 951 1
= 4822 1059
imp 4823 89
all 4824
imp 4825 89
= 4822 2717
imp 4827 89
all 4828
imp 4829 89
+ 1002 1
= 4831 2926
imp 4832 89
all 4833
imp 4834 89
= 3019 5
imp 4836 89
all 4837
imp 4838 89
= 4831 5
imp 4840 89
all 4841
imp 4842 89
imp 4839 4843
imp 4835 4844
+ 1076 1
= 4846 17
imp 4847 89
all 4848
imp 4849 89
= 4846 5
imp 4851 89
all 4852
imp 4853 89
imp 108 4854
imp 4850 4855
all 4856
spec 125 949 1411
spec 4857 1676 4858
spec 4845 1239 4859
spec 102 949 1411
mp 4830 4860 4861
mp 2860 4862 1411
mp 4826 1411 4863
spec 4821 127 4864
spec 4745 112 4865
spec 4717 17 4866
spec 4690 5 4867
mp 2875 4868 1411
mp 2890 4869 1411
mp 2905 4870 1411
mp 4666 4871 1411
mp 4222 4654 4872
subst 4136 4138 364 4213 4873
subst 3995 3997 512 4124 4874
subst 3857 3858 519 3986 4875
subst 3716 3718 690 3845 4876
intro 4877
mp 2794 1411 1411
intro 4879
intro 4880
mp 2796 1411 4881
intro 4882
dne 4883
mp 2794 4878 4884
intro 4885
mp 2774 1411 1411
intro 4887
intro 4888
mp 2796 1411 4889
intro 4890
dne 4891
mp 2774 4886 4892
intro 4893
mp 2797 1411 1411
intro 4895
intro 4896
mp 2799 1411 4897
intro 4898
dne 4899
mp 2797 4894 4900
intro 4901
mp 2753 1411 1411
intro 4903
intro 4904
mp 2799 1411 4905
intro 4906
dne 4907
mp 2753 4902 4908
intro 4909
mp 2800 1411 1411
intro 4911
intro 4912
mp 2802 1411 4913
intro 4914
dne 4915
mp 2800 4910 4916
intro 4917
mp 2733 1411 1411
intro 4919
intro 4920
mp 2802 1411 4921
intro 4922
dne 4923
mp 2733 4918 4924
intro 4925
mp 2803 4926 1411
mp 3703 1411 4927
intro 4928
gen 4929
mp 2805 3692 4930
intro 4931
dne 4932
mp 2710 1411 4933
intro 4934
gen 4935
mp 2666 2698 4936
intro 4937
dne 4938
mp 2649 1411 4939
intro 4940
gen 4941
mp 2603 2635 4942
intro 4943
dne 4944
mp 2586 1411 4945
intro 4946
gen 4947
mp 2542 2574 4948
intro 4949
dne 4950
mp 2525 1411 4951
intro 4952
gen 4953
mp 2481 2513 4954
intro 4955
dne 4956
intro 4957
intro 4958
intro 4959
intro 4960
gen 4961
gen 4962
gen 4963
gen 4964
intro 4965
intro 4966
gen 4967
mp 1847 2464 4968
mp 1441 1771 4969
intro 4970
intro 4971
intro 4972
intro 4973
intro 4974
intro 4975
intro 4976
intro 4977
intro 4978
intro 4979
gen 4980
gen 4981
gen 4982
gen 4983
gen 4984
gen 4985
gen 4986
gen 4987
gen 4988
gen 4989
gen 4990
gen 4991
gen 4992
gen 4993
gen 4994
gen 4995
gen 4996
gen 4997
mp 1410 1415 4998
intro 4999
* 1002 519
+ 5001 1025
+ 112 5002
+ 5003 980
* 1076 5
+ 5004 5005
* 1076 1
+ 17 5007
= 5006 5008
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
+ 930 728
+ 1029 5016
+ 1 5017
+ 1 5016
+ 1029 5019
+ 5 981
= 5021 1
* 5 364
* 17 512
* 112 690
* 127 519
+ 5025 5026
+ 5024 5027
+ 5023 5028
+ 1 5029
+ 5 931
+ 980 5031
= 1 5032
= 5032 1
+ 5023 5024
+ 1 5035
+ 5027 5036
* 127 949
* 364 690
+ 5038 5039
* 112 519
+ 5024 5041
+ 5 5042
+ 5040 5043
= 5044 1
+ 5024 5026
+ 5023 5046
+ 1 5047
+ 5025 5048
+ 5041 5039
+ 5024 5050
+ 5 5051
+ 5038 5052
= 5053 1
+ 5025 5047
+ 1 5055
+ 5038 5051
+ 5 5057
= 5058 8
= 5057 1
+ 5025 5046
+ 5023 5061
+ 5038 5050
+ 5024 5063
+ 5024 1
= 5064 5065
+ 5041 1
+ 5038 5067
+ 5038 1
+ 5041 5069
= 5068 5070
* 364 951
+ 5072 8
+ 5072 1
+ 5 5074
= 5073 5075
all 5076
spec 34 5025 1411
spec 5077 5024 5078
spec 5071 5026 5079
refl 5062
law 5081
subst 5066 5061 5028 5080 5082
+ 5038 5065
+ 5024 5069
= 5084 5085
spec 5077 5023 5078
spec 5086 5046 5087
subst 5060 5062 5029 5083 5088
refl 5056
law 5090
subst 5059 5055 5029 5089 5091
+ 5038 8
+ 5 5069
= 5093 5094
spec 5077 1 5078
spec 5095 5047 5096
subst 5054 5056 5030 5092 5097
+ 5026 5036
+ 5025 5099
+ 5039 5043
+ 5038 5101
= 5102 5069
= 5101 1
+ 5026 5035
+ 1 5105
+ 5039 5042
+ 5 5107
= 5108 8
= 5107 1
+ 5026 5024
+ 5023 5111
+ 5039 5041
+ 5024 5113
= 5114 5065
+ 5039 1
+ 1 5039
= 5116 5117
spec 15 5026 1411
spec 5118 5024 5119
refl 5112
law 5121
subst 5115 5111 5046 5120 5122
+ 5039 5065
+ 5024 5116
= 5124 5125
* 512 949
+ 5127 8
+ 5127 1
+ 5 5129
= 5128 5130
all 5131
spec 34 5026 1411
spec 5132 5023 5133
spec 5126 5024 5134
subst 5110 5112 5047 5123 5135
refl 5106
law 5137
subst 5109 5105 5047 5136 5138
+ 5039 8
+ 5 5116
= 5140 5141
spec 5132 1 5133
spec 5142 5035 5143
subst 5104 5106 5048 5139 5144
refl 5100
law 5146
subst 5103 5099 5048 5145 5147
+ 5040 1
+ 5038 5116
= 5149 5150
+ 5072 5
+ 5152 1
= 5153 5073
all 5154
spec 23 5025 1411
spec 5155 5026 5156
spec 5151 5036 5157
subst 5045 5100 5049 5148 5158
subst 5045 5049 5030 5098 5159
+ 5027 5019
+ 5040 5031
= 5162 5149
= 5031 8
= 931 1
+ 5024 5023
+ 1 5041
= 5067 5167
spec 15 5024 1411
spec 5168 5023 5169
+ 5024 728
+ 5041 930
= 5172 5067
* 1 512
= 799 5174
spec 66 364 1411
spec 5175 5 5176
refl 5171
law 5178
subst 5173 728 5023 5177 5179
+ 1 930
= 931 5181
* 519 1
* 1 519
= 5183 5184
spec 66 512 1411
spec 5185 17 5186
refl 5016
law 5188
subst 5182 930 5024 5187 5189
subst 5165 5171 5166 5180 5190
subst 5165 5166 5035 5170 5191
refl 5019
law 5193
subst 5164 5016 5035 5192 5194
refl 5161
law 5196
subst 5163 5019 5036 5195 5197
+ 1 5031
= 5032 5199
= 980 1
+ 5026 5025
spec 5118 5025 5119
+ 5026 1028
+ 5039 979
= 5205 5116
* 949 1
* 1 949
= 5207 5208
spec 66 690 1411
spec 5209 112 5210
refl 5204
law 5212
subst 5206 1028 5025 5211 5213
+ 1 979
= 980 5215
* 1 690
= 838 5217
spec 66 519 1411
spec 5218 127 5219
refl 1029
law 5221
subst 5216 927 5026 5220 5222
subst 5201 5204 5202 5214 5223
subst 5201 5202 5027 5203 5224
refl 5020
law 5226
subst 5200 1029 5027 5225 5227
subst 5034 5161 5037 5198 5228
subst 5034 5037 5030 5160 5229
subst 5033 5020 5030 5230 5227
= 5021 8
= 981 1
+ 5027 5035
+ 5040 5042
= 5235 1
+ 5025 5105
+ 5038 5107
= 5238 5069
refl 5237
law 5240
subst 5239 5105 5047 5136 5241
spec 5151 5035 5157
subst 5236 5237 5055 5242 5243
subst 5236 5055 5029 5089 5244
+ 5027 5016
+ 5040 931
= 5247 5149
refl 5246
law 5249
subst 5248 5016 5035 5192 5250
+ 1 931
= 981 5252
refl 5017
law 5254
subst 5253 1029 5027 5225 5255
subst 5233 5246 5234 5251 5256
subst 5233 5234 5029 5245 5257
refl 5018
law 5259
subst 5232 5017 5029 5258 5260
subst 5022 5030 5020 5231 5261
+ 17 5005
* 951 519
* 1002 512
+ 5264 5265
+ 5266 975
+ 112 5267
+ 5268 5007
= 5263 5269
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
* 364 17
+ 5277 797
+ 1035 5278
+ 1 5279
+ 1 1035
+ 5281 5278
+ 5 976
= 5283 1
* 5 512
* 17 364
* 127 690
+ 5041 5287
+ 5286 5288
+ 5285 5289
+ 1 5290
+ 5 975
+ 5292 923
= 1 5293
= 5293 1
+ 1 5288
+ 5285 5286
+ 5296 5297
* 364 949
+ 5287 5299
+ 5 5300
* 17 519
* 112 512
+ 5302 5303
+ 5301 5304
= 5305 1
+ 5288 5297
+ 1 5307
+ 5300 5304
+ 5 5309
= 5310 8
= 5309 1
+ 5286 5287
+ 5285 5313
+ 5041 5314
+ 5303 5299
+ 5302 5316
+ 5287 5317
= 5318 1
+ 5041 5313
+ 5285 5320
+ 5287 5316
+ 5302 5322
+ 5302 1
= 5323 5324
+ 5303 1
+ 5287 5326
+ 5287 1
+ 5303 5328
= 5327 5329
+ 5299 8
+ 5299 1
+ 5 5332
= 5331 5333
all 5334
spec 34 5041 1411
spec 5335 5286 5336
spec 5330 5287 5337
refl 5321
law 5339
subst 5325 5320 5289 5338 5340
+ 5287 5324
+ 5302 5328
= 5342 5343
spec 5335 5285 5336
spec 5344 5313 5345
subst 5319 5321 5290 5341 5346
+ 5287 5297
+ 5041 5348
+ 5299 5304
+ 5287 5350
= 5351 5328
= 5350 1
+ 5287 5286
+ 5285 5354
+ 5299 5303
+ 5302 5356
= 5357 5324
+ 1 5299
= 5332 5359
spec 15 5287 1411
spec 5360 5286 5361
refl 5355
law 5363
subst 5358 5354 5313 5362 5364
+ 5299 5324
+ 5302 5332
= 5366 5367
* 512 951
+ 5369 8
+ 5369 1
+ 5 5371
= 5370 5372
all 5373
spec 34 5287 1411
spec 5374 5285 5375
spec 5368 5286 5376
subst 5353 5355 5314 5365 5377
refl 5349
law 5379
subst 5352 5348 5314 5378 5380
+ 5300 1
+ 5287 5332
= 5382 5383
+ 5299 5
+ 5385 1
= 5386 5331
all 5387
spec 23 5041 1411
spec 5388 5287 5389
spec 5384 5297 5390
subst 5312 5349 5315 5381 5391
subst 5312 5315 5290 5347 5392
refl 5308
law 5394
subst 5311 5307 5290 5393 5395
+ 5301 1
+ 5 5382
= 5397 5398
spec 23 1 1411
spec 22 5288 5400
spec 5399 5297 5401
subst 5306 5308 5291 5396 5402
+ 5296 5278
+ 5301 923
= 5405 5397
= 923 1
+ 5286 5285
+ 1 5303
= 5326 5409
spec 15 5286 1411
spec 5410 5285 5411
+ 5286 797
+ 5303 922
= 5414 5326
spec 5185 5 5186
refl 5413
law 5417
subst 5415 797 5285 5416 5418
+ 1 922
= 923 5420
spec 5175 17 5176
refl 5278
law 5423
subst 5421 5277 5286 5422 5424
subst 5407 5413 5408 5419 5425
subst 5407 5408 5297 5412 5426
refl 5404
law 5428
subst 5406 5278 5297 5427 5429
+ 1 923
= 5293 5431
= 5292 8
= 975 1
+ 5287 5041
spec 5360 5041 5361
+ 5287 929
+ 5299 974
= 5438 5332
spec 5218 112 5219
refl 5437
law 5441
subst 5439 929 5041 5440 5442
+ 1 974
= 975 5444
spec 5209 127 5210
refl 1035
law 5447
subst 5445 974 5287 5446 5448
subst 5434 5437 5435 5443 5449
subst 5434 5435 5288 5436 5450
refl 5281
law 5452
subst 5433 1035 5288 5451 5453
refl 5282
law 5455
subst 5432 5281 5296 5454 5456
subst 5295 5404 5298 5430 5457
subst 5295 5298 5291 5403 5458
subst 5294 5282 5291 5459 5456
= 5283 8
= 976 1
+ 5288 5278
+ 5300 923
= 5464 5382
refl 5463
law 5466
subst 5465 5278 5297 5427 5467
= 976 5431
refl 5279
law 5470
subst 5469 1035 5288 5451 5471
subst 5462 5463 5307 5468 5472
subst 5462 5307 5290 5393 5473
refl 5280
law 5475
subst 5461 5279 5290 5474 5476
subst 5284 5291 5282 5460 5477
+ 1026 1029
+ 5479 1003
+ 1034 1035
+ 5481 1006
= 5480 5482
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
+ 5002 980
+ 5490 5005
+ 5267 5007
= 5491 5492
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
+ 17 5490
+ 5500 5005
+ 17 5267
+ 5502 5007
= 5501 5503
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5499 5510
* 1076 690
+ 5512 5001
+ 5513 1034
* 1083 5
+ 5514 5515
* 1083 1
+ 112 5517
= 5516 5518
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
+ 17 5514
+ 5526 5515
+ 741 5517
= 5527 5528
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5525 5535
all 5536
* 1239 5
+ 127 5538
* 1239 1
+ 112 5540
= 5539 5541
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
+ 739 5538
+ 741 5540
= 5549 5550
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5548 5557
all 5558
all 5559
spec 753 949 1411
spec 5560 5279 5561
spec 5537 5017 5562
spec 5511 1 5563
+ 1002 690
+ 5565 5005
+ 3707 5007
= 5566 5567
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
+ 858 5005
+ 837 5007
= 5575 5576
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
* 949 17
+ 978 5584
+ 5002 5585
+ 5586 5005
* 690 17
+ 973 5588
+ 5266 5589
+ 5590 5007
= 5587 5591
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5583 5598
imp 5574 5599
+ 1076 949
+ 5601 5515
+ 1002 951
+ 5603 5517
= 5602 5604
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
all 5609
imp 5610 89
+ 1658 5515
+ 4704 5517
= 5612 5613
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
* 949 112
* 951 17
+ 5621 5622
+ 5513 5623
+ 5624 5515
* 1002 690
* 1076 519
+ 5626 5627
* 951 112
+ 5629 5584
+ 5628 5630
+ 5631 5517
= 5625 5632
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5620 5639
imp 5611 5640
all 5641
+ 1083 951
+ 5643 5538
+ 1076 1002
+ 5645 5540
= 5644 5646
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
+ 4730 5538
+ 849 5540
= 5654 5655
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
* 1083 949
* 1076 127
+ 5663 5664
* 1002 17
+ 5629 5666
+ 5665 5667
+ 5668 5538
* 1076 949
* 1083 127
+ 5670 5671
* 1002 112
+ 5673 5622
+ 5672 5674
+ 5675 5540
= 5669 5676
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5662 5683
imp 5653 5684
all 5685
all 5686
+ 1239 1002
* 1059 5
+ 5688 5689
+ 1083 1076
* 1059 1
+ 5691 5692
= 5690 5693
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
+ 847 5689
+ 849 5692
= 5701 5702
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
* 1239 364
+ 5710 5671
* 1076 17
+ 5673 5712
+ 5711 5713
+ 5714 5689
* 1083 364
* 1239 127
+ 5716 5717
* 1076 112
+ 5719 5666
+ 5718 5720
+ 5721 5692
= 5715 5722
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
imp 5709 5729
imp 5700 5730
all 5731
all 5732
all 5733
+ 1059 512
* 1065 5
+ 5735 5736
+ 1239 1083
* 1065 1
+ 5738 5739
= 5737 5740
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
+ 847 5736
+ 849 5739
= 5748 5749
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
* 1059 364
+ 5757 5717
* 1083 17
+ 921 5759
+ 5758 5760
+ 5761 5736
* 1059 127
+ 5710 5763
* 1083 112
+ 5765 930
+ 5764 5766
+ 5767 5739
= 5762 5768
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 5756 5775
imp 5747 5776
all 5777
all 5778
all 5779
all 5780
+ 1065 512
* 1064 5
+ 5782 5783
+ 1059 519
* 1064 1
+ 5785 5786
= 5784 5787
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
+ 847 5783
+ 849 5786
= 5795 5796
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
* 1065 364
+ 5804 5763
+ 5805 923
+ 5806 5783
* 1065 127
+ 5757 5808
+ 5809 931
+ 5810 5786
= 5807 5811
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 5803 5818
imp 5794 5819
all 5820
all 5821
all 5822
all 5823
all 5824
+ 1064 512
* 1058 5
+ 5826 5827
* 1058 1
+ 954 5829
= 5828 5830
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
+ 847 5827
+ 849 5829
= 5838 5839
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
* 1064 364
+ 5847 974
+ 5848 923
+ 5849 5827
* 1064 127
+ 978 5851
+ 5852 931
+ 5853 5829
= 5850 5854
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
imp 5846 5861
imp 5837 5862
all 5863
all 5864
all 5865
all 5866
all 5867
all 5868
+ 950 1062
+ 954 1067
= 5870 5871
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
+ 976 1062
+ 981 1067
= 5879 5880
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 1382 5887
imp 5878 5888
all 5889
all 5890
all 5891
all 5892
all 5893
all 5894
all 5895
spec 999 949 1411
spec 5896 690 5897
spec 5869 519 5898
spec 5825 512 5899
spec 5781 364 5900
spec 5734 127 5901
spec 5687 112 5902
spec 5642 17 5903
spec 5600 5 5904
mp 1014 5905 1411
mp 1024 5906 1411
mp 5489 5564 5907
subst 5276 5280 5282 5478 5908
subst 5015 5018 5020 5262 5909
intro 5910
intro 5911
gen 5912
gen 5913
gen 5914
gen 5915
gen 5916
gen 5917
gen 5918
gen 5919
gen 5920
gen 5921
mp 1057 5000 5922
intro 5923
+ 924 952
+ 932 955
= 5925 5926
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
+ 975 928
+ 5934 952
+ 980 920
+ 5936 955
= 5935 5937
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
* 519 512
+ 5945 978
+ 1026 5946
+ 5947 1003
* 690 512
+ 5949 918
+ 1034 5950
+ 5951 1006
= 5948 5952
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
+ 5950 17
+ 5960 1003
+ 5946 1035
+ 5962 1006
= 5961 5963
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
+ 1026 17
+ 5971 1003
= 5972 5482
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5970 5979
imp 5959 5980
+ 894 730
* 690 519
+ 5983 1032
+ 5002 5984
+ 5985 5005
* 949 519
+ 5987 5949
+ 5266 5988
+ 5989 5007
= 5986 5990
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
+ 5988 17
+ 5998 5005
+ 5984 112
+ 6000 5007
= 5999 6001
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
+ 5002 17
+ 6009 5005
+ 5266 112
+ 6011 5007
= 6010 6012
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
imp 6008 6019
imp 5997 6020
all 6021
+ 728 896
+ 5513 127
+ 6024 5515
* 951 690
+ 6026 5987
+ 5628 6027
+ 6028 5517
= 6025 6029
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
+ 6027 17
+ 6037 5515
+ 849 5517
= 6038 6039
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
+ 5513 17
+ 6047 5515
+ 5628 112
+ 6049 5517
= 6048 6050
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 6046 6057
imp 6036 6058
all 6059
all 6060
* 127 112
+ 6062 5277
+ 5663 5512
+ 6064 127
+ 6065 5538
* 1083 690
+ 5670 6067
+ 6068 364
+ 6069 5540
= 6066 6070
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
+ 847 5538
= 6078 5655
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
+ 6064 17
+ 6086 5538
+ 6068 112
+ 6088 5540
= 6087 6089
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6085 6096
imp 6077 6097
all 6098
all 6099
all 6100
* 364 112
+ 6102 146
* 1239 951
+ 6104 5663
+ 6105 127
+ 6106 5689
+ 837 5692
= 6107 6108
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
+ 6105 17
+ 6116 5689
+ 860 5692
= 6117 6118
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 5709 6125
imp 6115 6126
all 6127
all 6128
all 6129
all 6130
+ 834 5736
+ 837 5739
= 6132 6133
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
+ 858 5736
+ 860 5739
= 6141 6142
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 5756 6149
imp 6140 6150
all 6151
all 6152
all 6153
all 6154
all 6155
spec 876 690 1411
spec 6156 931 6157
spec 6131 923 6158
spec 6101 6103 6159
spec 6061 6063 6160
spec 6022 6023 6161
spec 5981 5982 6162
+ 17 1006
= 5948 6164
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
* 112 364
+ 6172 878
+ 5304 6173
+ 923 6103
* 127 512
+ 6176 6172
+ 5027 6177
= 6178 1
+ 6172 5303
+ 5302 6180
+ 878 6181
+ 919 6102
+ 1029 6183
= 1 6184
= 6184 1
+ 878 6172
+ 5304 6187
+ 6172 6176
+ 5027 6189
= 6190 1
+ 878 6180
+ 5302 6192
+ 6172 1
+ 5025 6194
+ 5025 1
+ 6172 6196
= 6195 6197
all 5095
spec 34 5302 1411
spec 6199 878 6200
spec 6198 6180 6201
+ 5303 6187
+ 5302 6203
+ 5026 6189
+ 5025 6205
= 6206 6196
= 6205 1
+ 5303 6172
+ 878 6209
+ 5026 6176
+ 6172 6211
= 6212 6194
+ 5026 1
+ 1 5026
= 6214 6215
spec 15 5303 1411
spec 6216 6172 6217
refl 6210
law 6219
subst 6213 6209 6180 6218 6220
+ 5026 6194
+ 6172 6214
= 6222 6223
all 5142
spec 34 5303 1411
spec 6225 878 6226
spec 6224 6172 6227
subst 6208 6210 6192 6221 6228
refl 6204
law 6230
subst 6207 6203 6192 6229 6231
+ 5027 1
+ 5025 6214
= 6233 6234
+ 5038 5
+ 6236 1
= 6237 5093
all 6238
spec 23 5302 1411
spec 6239 5303 6240
spec 6235 6187 6241
subst 6191 6204 6193 6232 6242
subst 6191 6193 6182 6202 6243
+ 5304 6103
+ 5027 6183
= 6246 6233
= 6183 1
+ 6176 1
+ 1 6176
= 6249 6250
spec 15 6172 1411
spec 6251 878 6252
+ 6172 146
+ 6176 6102
= 6255 6249
* 1 364
= 730 6257
spec 66 127 1411
spec 6258 17 6259
refl 6254
law 6261
subst 6256 146 878 6260 6262
+ 1 6102
= 6183 6264
spec 5175 112 5176
refl 6103
law 6267
subst 6265 6102 6172 6266 6268
subst 6248 6254 6173 6263 6269
subst 6248 6173 6187 6253 6270
refl 6245
law 6272
subst 6247 6103 6187 6271 6273
+ 1 6183
= 6184 6275
= 1029 1
+ 5303 5302
spec 6216 5302 6217
= 5204 6214
spec 5218 17 5219
refl 5414
law 6282
subst 6280 922 5302 6281 6283
+ 1 1028
= 1029 6285
spec 5185 112 5186
refl 923
law 6288
subst 6286 921 5303 6287 6289
subst 6277 5414 6278 6284 6290
subst 6277 6278 5304 6279 6291
refl 6175
law 6293
subst 6276 923 5304 6292 6294
subst 6186 6245 6188 6274 6295
subst 6186 6188 6182 6244 6296
subst 6185 6175 6182 6297 6294
= 6178 6233
refl 6174
law 6300
subst 6299 6173 6187 6253 6301
subst 6179 6188 6182 6244 6302
subst 6179 6182 6175 6298 6303
+ 17 1003
+ 5072 5127
* 512 690
* 364 519
+ 6307 6308
+ 6306 6309
+ 6310 1006
= 6305 6311
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
+ 5041 5024
* 112 127
+ 5286 6320
+ 6319 6321
+ 931 6063
* 127 364
+ 5303 6324
+ 5435 6325
= 6326 1
+ 6320 5041
+ 5024 6328
+ 5286 6329
* 364 127
+ 6331 921
+ 1035 6332
= 1 6333
= 6333 1
+ 5042 6321
+ 5288 6325
= 6337 1
+ 5286 6328
+ 5024 6339
+ 5041 5326
+ 5303 5067
= 6341 6342
+ 5287 8
+ 5 5328
= 6344 6345
all 6346
spec 34 5024 1411
spec 6347 5286 6348
spec 6343 6328 6349
+ 5041 6321
+ 5024 6351
+ 5287 6325
+ 5041 6353
= 6354 5067
= 6353 1
+ 5041 6320
+ 5286 6357
+ 5287 6324
+ 5303 6359
= 6360 5326
+ 1 5287
= 5328 6362
spec 15 5041 1411
spec 6363 6320 6364
refl 6358
law 6366
subst 6361 6357 6328 6365 6367
spec 5330 6320 5337
subst 6356 6358 6339 6368 6369
refl 6352
law 6371
subst 6355 6351 6339 6370 6372
+ 5288 1
+ 5041 5328
= 6374 6375
+ 5287 5
+ 6377 1
= 6378 6344
all 6379
spec 23 5024 1411
spec 6380 5041 6381
spec 6376 6321 6382
subst 6338 6352 6340 6373 6383
subst 6338 6340 6330 6350 6384
+ 5042 6063
+ 5288 6332
= 6387 6374
= 6332 1
+ 6320 5286
+ 6324 1
+ 1 6324
= 6391 6392
spec 15 6320 1411
spec 6393 5286 6394
+ 6320 5277
+ 6324 921
= 6397 6391
refl 6396
law 6399
subst 6398 5277 5286 5422 6400
+ 1 921
= 6332 6402
spec 6258 112 6259
refl 6063
law 6405
subst 6403 6062 6320 6404 6406
subst 6389 6396 6390 6401 6407
subst 6389 6390 6321 6395 6408
refl 6386
law 6410
subst 6388 6063 6321 6409 6411
+ 1 6332
= 6333 6413
= 1035 1
spec 6363 5024 6364
= 5437 5328
refl 5172
law 6418
subst 6417 930 5024 5187 6419
+ 1 929
= 1035 6421
refl 931
law 6423
subst 6422 929 5041 5440 6424
subst 6415 5172 6319 6420 6425
subst 6415 6319 5042 6416 6426
refl 6323
law 6428
subst 6414 931 5042 6427 6429
subst 6335 6386 6336 6412 6430
subst 6335 6336 6330 6385 6431
subst 6334 6323 6330 6432 6429
+ 1 6325
= 6326 6434
refl 6322
law 6436
subst 6435 6319 5042 6416 6437
subst 6327 6336 6330 6385 6438
subst 6327 6330 6323 6433 6439
+ 951 17
+ 6441 1003
= 6442 1007
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
+ 5369 5299
+ 5039 930
+ 6450 6451
+ 6452 1003
+ 6307 5277
+ 6306 6454
+ 6455 1006
= 6453 6456
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
imp 6449 6463
+ 1002 17
+ 6465 5005
+ 4376 5007
= 6466 6467
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
* 519 1002
+ 6475 5369
+ 6476 923
+ 6477 5005
* 512 1002
* 519 951
+ 6479 6480
+ 6481 931
+ 6482 5007
= 6478 6483
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 6474 6490
all 6491
+ 1076 17
+ 6493 5515
= 6494 6039
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
* 690 1076
+ 6502 927
+ 929 5588
+ 6503 6504
+ 6505 5515
* 519 1076
+ 6507 974
+ 1028 922
+ 6508 6509
+ 6510 5517
= 6506 6511
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
imp 6501 6518
all 6519
all 6520
+ 1028 5584
+ 975 6522
+ 6523 5538
+ 5621 5588
+ 980 6525
+ 6526 5540
= 6524 6527
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 6085 6534
all 6535
all 6536
all 6537
+ 1033 919
+ 921 5622
+ 6539 6540
+ 6541 5689
* 951 127
+ 926 6543
+ 5629 930
+ 6544 6545
+ 6546 5692
= 6542 6547
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
imp 5709 6554
all 6555
all 6556
all 6557
all 6558
+ 924 5736
+ 932 5739
= 6560 6561
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 5756 6568
all 6569
all 6570
all 6571
all 6572
all 6573
spec 947 690 1411
spec 6574 112 6575
spec 6559 17 6576
spec 6538 519 6577
spec 6521 512 6578
spec 6492 364 6579
spec 6464 127 6580
mp 963 6581 1411
subst 6318 6322 6323 6440 6582
subst 6171 6174 6175 6304 6583
mp 5944 6163 6584
+ 1502 1003
= 6586 1017
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
+ 927 5588
+ 5950 6594
+ 6595 1003
+ 974 922
+ 5946 6597
+ 6598 1006
= 6596 6599
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
imp 6593 6606
+ 860 5007
= 5575 6608
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
+ 5988 6522
+ 6616 5005
+ 5984 6525
+ 6618 5007
= 6617 6619
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
imp 6615 6626
all 6627
= 5612 6039
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
+ 6026 979
+ 6636 5623
+ 6637 5515
* 949 690
+ 6639 6543
+ 6640 5630
+ 6641 5517
= 6638 6642
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 6635 6649
all 6650
all 6651
* 1002 364
+ 6653 6543
+ 6654 5667
+ 6655 5538
* 1002 127
+ 1033 6657
+ 6658 5674
+ 6659 5540
= 6656 6660
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
all 6665
imp 6666 89
imp 6085 6667
all 6668
all 6669
all 6670
* 1076 364
+ 6672 919
+ 921 5712
+ 6673 6674
+ 6675 5689
+ 926 5664
+ 5719 930
+ 6677 6678
+ 6679 5692
= 6676 6680
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
imp 5709 6687
all 6688
all 6689
all 6690
all 6691
spec 6574 364 6575
spec 6692 127 6693
spec 6671 112 6694
spec 6652 17 6695
spec 6628 5 6696
spec 6607 1 6697
mp 972 6698 1411
mp 5933 6585 6699
intro 6700
intro 6701
gen 6702
gen 6703
gen 6704
gen 6705
gen 6706
gen 6707
gen 6708
gen 6709
gen 6710
mp 1000 5924 6711
intro 6712
+ 5950 1029
* 949 5
+ 6714 6715
+ 17 5207
= 6716 6717
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
* 364 18
* 127 113
+ 6725 6726
+ 6063 6023
* 512 756
+ 127 5
* 364 6730
+ 6729 6731
= 6732 1
* 1 127
+ 5023 6321
+ 6734 6735
+ 6332 5016
= 1 6737
= 6737 1
+ 6734 5023
+ 6321 6740
+ 6325 5035
= 6742 1
+ 5023 6320
+ 6734 6744
+ 5286 6745
+ 5024 6324
+ 5023 6747
+ 5303 6748
= 6749 1
+ 5286 6744
+ 6734 6751
+ 5303 6747
+ 5023 6753
+ 5023 1
= 6754 6755
+ 5303 5065
+ 5024 5326
= 6757 6758
+ 5026 8
+ 5 6214
= 6760 6761
all 6762
spec 34 5286 1411
spec 6763 5023 6764
spec 6759 6320 6765
refl 6752
law 6767
subst 6756 6751 6735 6766 6768
+ 5303 6755
+ 5023 5326
= 6770 6771
spec 6763 6734 6764
spec 6772 6744 6773
subst 6750 6752 6736 6769 6774
+ 6320 6740
+ 5286 6776
+ 6324 5035
+ 5303 6778
= 6779 5326
= 6778 1
+ 6320 5023
+ 6734 6782
+ 6324 5024
+ 5023 6784
= 6785 6755
spec 6393 5023 6394
refl 6783
law 6788
subst 6786 6782 6744 6787 6789
+ 6324 6755
+ 5023 6391
= 6791 6792
* 364 512
+ 6794 8
+ 6794 1
+ 5 6796
= 6795 6797
all 6798
spec 34 6320 1411
spec 6799 6734 6800
spec 6793 5023 6801
subst 6781 6783 6745 6790 6802
refl 6777
law 6804
subst 6780 6776 6745 6803 6805
+ 6325 1
+ 5303 6391
= 6807 6808
+ 5026 5
+ 6810 1
= 6811 6760
all 6812
spec 23 5286 1411
spec 6813 6320 6814
spec 6809 6740 6815
subst 6743 6777 6746 6806 6816
subst 6743 6746 6736 6775 6817
+ 6321 6023
+ 6325 5016
= 6820 6807
= 5016 1
+ 5023 6734
+ 1 5024
= 5065 6824
spec 15 5023 1411
spec 6825 6734 6826
+ 5023 896
= 5171 5065
spec 6258 1 6259
refl 6828
law 6831
subst 6829 896 6734 6830 6832
+ 1 728
= 5016 6834
refl 6023
law 6836
subst 6835 728 5023 5177 6837
subst 6822 6828 6823 6833 6838
subst 6822 6823 6740 6827 6839
refl 6819
law 6841
subst 6821 6023 6740 6840 6842
= 6737 5019
refl 6728
law 6845
subst 6844 6063 6321 6409 6846
subst 6739 6819 6741 6843 6847
subst 6739 6741 6736 6818 6848
subst 6738 6728 6736 6849 6846
+ 5023 5286
+ 6734 6320
+ 6851 6852
+ 5024 5303
+ 5023 6324
+ 6854 6855
= 6856 1
+ 6734 6321
+ 5023 6858
+ 5024 6755
+ 5023 5065
= 6860 6861
+ 5041 8
+ 5 5067
= 6863 6864
all 6865
spec 34 5023 1411
spec 6866 6734 6867
spec 6862 6321 6868
+ 5286 6852
+ 5023 6870
+ 5303 6855
+ 5024 6872
= 6873 5065
spec 6772 6320 6773
refl 6871
law 6876
subst 6874 6870 6858 6875 6877
+ 6854 1
= 6879 6758
+ 5041 5
+ 6881 1
= 6882 6863
all 6883
spec 23 5023 1411
spec 6884 5286 6885
spec 6880 6852 6886
subst 6857 6871 6859 6878 6887
subst 6857 6859 6736 6869 6888
+ 6851 6726
+ 6854 6731
= 6891 6879
= 6731 1
+ 1 112
* 127 6894
+ 5 127
* 364 6896
= 6897 1
+ 896 6062
+ 728 6331
= 6900 1
+ 6734 6062
+ 5023 6331
= 6903 6755
refl 6902
law 6905
subst 6904 6062 6320 6404 6906
+ 1 6331
= 6900 6908
refl 6899
law 6910
subst 6909 896 6734 6830 6911
subst 6901 6902 6852 6907 6912
* 364 8
+ 728 730
= 6914 6915
* 512 8
+ 797 799
= 6917 6918
all 6919
spec 74 127 1411
spec 6920 1 6921
spec 6916 112 6922
subst 6898 6899 6852 6913 6923
= 6731 730
+ 1 127
= 128 6926
spec 15 112 1411
spec 6927 1 6928
refl 6726
law 6930
subst 6925 113 6894 6929 6931
subst 6893 6895 6852 6924 6932
refl 6890
law 6934
subst 6892 6726 6852 6933 6935
+ 1 6731
= 6732 6937
= 6729 1
+ 5 17
* 364 6940
* 512 741
= 6942 1
+ 728 5277
+ 930 921
= 6945 1
+ 5023 5277
+ 5024 921
= 6948 5065
refl 6947
law 6950
subst 6949 5277 5286 5422 6951
= 6945 6402
refl 6944
law 6954
subst 6953 728 5023 5177 6955
subst 6946 6947 6851 6952 6956
* 512 25
+ 930 799
= 6958 6959
* 519 8
* 519 5
+ 6962 5183
= 6961 6963
all 6964
spec 74 364 1411
spec 6965 5 6966
spec 6960 17 6967
subst 6943 6944 6851 6957 6968
= 6729 799
= 113 6894
spec 15 17 1411
spec 6971 5 6972
refl 6725
law 6974
subst 6970 18 6940 6973 6975
subst 6939 6941 6851 6969 6976
refl 6727
law 6978
subst 6938 6725 6851 6977 6979
subst 6733 6890 6853 6936 6980
subst 6733 6853 6736 6889 6981
subst 6733 6736 6728 6850 6982
+ 17 6715
* 690 1016
* 519 860
+ 6985 6986
+ 6987 5207
= 6984 6988
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
* 364 113
* 127 18
+ 6996 6997
+ 6103 5982
* 512 6730
* 364 756
+ 7000 7001
= 7002 1
* 5 127
+ 7004 6187
+ 6257 7005
+ 6183 5278
= 1 7007
= 7007 1
+ 6257 7004
+ 6187 7010
+ 6189 5297
= 7012 1
+ 7004 6172
+ 6257 7014
+ 878 7015
+ 5286 6176
+ 5285 7017
+ 6172 7018
= 7019 1
+ 878 7014
+ 6257 7021
+ 6172 7017
+ 5285 7023
+ 5285 1
= 7024 7025
+ 5286 1
+ 6172 7027
+ 5286 6194
= 7028 7029
+ 6176 8
+ 5 6249
= 7031 7032
all 7033
spec 34 878 1411
spec 7034 7004 7035
spec 7030 6172 7036
refl 7022
law 7038
subst 7026 7021 7005 7037 7039
+ 6172 7025
+ 5285 6194
= 7041 7042
spec 7034 6257 7035
spec 7043 7014 7044
subst 7020 7022 7006 7040 7045
+ 6172 7010
+ 878 7047
+ 6176 5297
+ 6172 7049
= 7050 6194
= 7049 1
+ 6172 7004
+ 6257 7053
+ 6176 5286
+ 5285 7055
= 7056 7025
spec 6251 7004 6252
refl 7054
law 7059
subst 7057 7053 7014 7058 7060
+ 6176 7025
+ 5285 6249
= 7062 7063
+ 6308 8
+ 6308 1
+ 5 7066
= 7065 7067
all 7068
spec 34 6172 1411
spec 7069 6257 7070
spec 7064 7004 7071
subst 7052 7054 7015 7061 7072
refl 7048
law 7074
subst 7051 7047 7015 7073 7075
+ 6189 1
+ 6172 6249
= 7077 7078
+ 6176 5
+ 7080 1
= 7081 7031
all 7082
spec 23 878 1411
spec 7083 6172 7084
spec 7079 7010 7085
subst 7013 7048 7016 7076 7086
subst 7013 7016 7006 7046 7087
+ 6187 5982
+ 6189 5278
= 7090 7077
= 5278 1
+ 7004 6257
+ 1 5286
= 7027 7094
spec 15 7004 1411
spec 7095 6257 7096
+ 7004 730
= 5413 7027
spec 5175 1 5176
refl 7098
law 7101
subst 7099 730 6257 7100 7102
+ 1 797
= 5278 7104
spec 6258 5 6259
refl 5982
law 7107
subst 7105 894 7004 7106 7108
subst 7092 7098 7093 7103 7109
subst 7092 7093 7010 7097 7110
refl 7089
law 7112
subst 7091 5982 7010 7111 7113
+ 1 5278
= 7007 7115
refl 6999
law 7117
subst 7116 6103 6187 6271 7118
subst 7009 7089 7011 7114 7119
subst 7009 7011 7006 7088 7120
subst 7008 6999 7006 7121 7118
+ 6257 6172
+ 7004 878
+ 7123 7124
+ 5285 6176
+ 5286 6172
+ 7126 7127
= 7128 1
+ 6172 7124
+ 6257 7130
+ 6176 7127
+ 5285 7132
= 7133 7025
= 7132 1
+ 7004 6173
+ 5286 6177
= 7137 7027
refl 7136
law 7139
subst 7138 6173 6187 6253 7140
+ 6176 7027
+ 5286 6249
= 7142 7143
spec 7069 7004 7070
spec 7144 878 7145
subst 7135 7136 7005 7141 7146
refl 7131
law 7148
subst 7134 7130 7005 7147 7149
+ 7126 1
= 7151 7063
+ 5302 5
+ 7153 1
+ 5302 8
= 7154 7155
all 7156
spec 23 6257 1411
spec 7157 6172 7158
spec 7152 7124 7159
subst 7129 7131 7006 7150 7160
+ 7123 6997
+ 7126 7001
= 7163 7151
= 7001 1
* 127 6940
* 364 741
= 7167 1
+ 894 146
+ 5277 6102
= 7170 1
+ 7004 146
+ 5286 6102
= 7173 7027
refl 7172
law 7175
subst 7174 146 878 6260 7176
= 7170 6264
refl 7169
law 7179
subst 7178 894 7004 7106 7180
subst 7171 7172 7124 7177 7181
* 364 25
+ 5277 730
= 7183 7184
spec 6920 5 6921
spec 7185 17 7186
subst 7168 7169 7124 7182 7187
= 7001 730
refl 6997
law 7190
subst 7189 18 6940 6973 7191
subst 7165 7166 7124 7188 7192
refl 7162
law 7194
subst 7164 6997 7124 7193 7195
+ 1 7001
= 7002 7197
= 7000 1
* 364 6894
* 512 6896
= 7201 1
+ 730 6102
+ 797 919
= 7204 1
+ 6257 6102
+ 5285 919
= 7207 7025
refl 7206
law 7209
subst 7208 6102 6172 6266 7210
+ 1 919
= 7204 7212
refl 7203
law 7214
subst 7213 730 6257 7100 7215
subst 7205 7206 7123 7211 7216
spec 6965 1 6966
spec 6919 112 7218
subst 7202 7203 7123 7217 7219
= 7000 799
refl 6996
law 7222
subst 7221 113 6894 6929 7223
subst 7199 7200 7123 7220 7224
refl 6998
law 7226
subst 7198 6996 7123 7225 7227
subst 7003 7162 7125 7196 7228
subst 7003 7125 7006 7161 7229
subst 7003 7006 6999 7122 7230
* 512 849
+ 7232 835
* 512 847
+ 7234 838
= 7233 7235
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
* 519 847
+ 7243 835
* 519 849
+ 7245 838
= 7244 7246
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
all 7251
imp 7252 89
* 690 860
+ 7254 6715
+ 6985 5207
= 7255 7256
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
all 7261
imp 7262 89
* 519 1016
+ 7264 6715
= 7265 6717
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
+ 7254 7264
+ 7273 6715
+ 6985 17
+ 7275 5207
= 7274 7276
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 7272 7283
imp 7263 7284
* 949 834
+ 7286 952
* 949 837
+ 7288 955
= 7287 7289
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
+ 112 952
+ 17 955
= 7297 7298
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
+ 7286 112
+ 7306 952
+ 7288 17
+ 7308 955
= 7307 7309
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
all 7314
imp 7315 89
imp 7305 7316
imp 7296 7317
all 7318
* 951 2636
+ 7320 1003
+ 127 1006
= 7321 7322
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
+ 112 1003
= 7330 6164
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
+ 7320 112
+ 7338 1003
+ 133 1006
= 7339 7340
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 7337 7347
imp 7329 7348
all 7349
all 7350
+ 364 5005
+ 127 5007
= 7352 7353
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
+ 112 5005
= 7361 5008
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
all 7366
imp 7367 89
+ 817 5005
+ 133 5007
= 7369 7370
imp 7371 89
all 7372
imp 7373 89
imp 7374 89
all 7375
imp 7376 89
imp 7368 7377
imp 7360 7378
all 7379
all 7380
all 7381
spec 832 512 1411
spec 7382 6996 7383
spec 7351 6725 7384
spec 7319 6997 7385
spec 7285 6726 7386
+ 860 6715
+ 1016 5207
= 7388 7389
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
* 17 860
+ 7397 6715
* 17 1016
+ 7399 5207
= 7398 7400
imp 7401 89
all 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 7396 7407
+ 834 952
+ 112 955
= 7409 7410
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
* 17 834
+ 7418 952
+ 880 955
= 7419 7420
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 7417 7427
all 7428
+ 127 1003
+ 112 1006
= 7430 7431
imp 7432 89
all 7433
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
+ 878 1003
+ 880 1006
= 7439 7440
imp 7441 89
all 7442
imp 7443 89
imp 7444 89
all 7445
imp 7446 89
imp 7438 7447
all 7448
all 7449
spec 892 512 1411
spec 7450 113 7451
spec 7429 18 7452
spec 7408 364 7453
mp 857 7454 1411
mp 7253 7387 7455
+ 849 835
+ 847 838
= 7457 7458
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
+ 1016 6715
+ 860 5207
= 7466 7467
imp 7468 89
all 7469
imp 7470 89
imp 7471 89
all 7472
imp 7473 89
+ 7399 6715
+ 7397 5207
= 7475 7476
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 7474 7483
+ 837 952
= 7485 7410
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
* 17 837
+ 7493 952
= 7494 7420
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
imp 7492 7501
all 7502
spec 7450 18 7451
spec 7503 113 7504
spec 7484 127 7505
= 7388 6717
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
= 6984 7467
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 7513 7520
+ 17 952
= 7522 7410
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 7305 7529
all 7530
spec 916 512 1411
spec 7531 113 7532
spec 7521 18 7533
mp 857 7534 1411
mp 7465 7506 7535
mp 7242 7456 7536
subst 6995 6998 6999 7231 7537
subst 6724 6727 6728 6983 7538
intro 7539
gen 7540
gen 7541
gen 7542
gen 7543
gen 7544
gen 7545
gen 7546
mp 948 6713 7547
intro 7548
+ 127 730
= 770 7550
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
+ 127 797
+ 364 799
= 7558 7559
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
spec 7564 1 1411
= 897 895
spec 7552 5 1411
+ 127 5277
= 1 7570
refl 895
law 7572
subst 7571 895 897 1411 7573
mp 7568 7569 7574
intro 7575
mp 7554 7567 7576
intro 7577
mp 7566 1411 7578
intro 7579
gen 7580
mp 900 1411 7581
intro 7582
dne 7583
mp 7557 1411 7584
intro 7585
gen 7586
mp 903 1411 7587
intro 7588
dne 7589
intro 7590
gen 7591
gen 7592
gen 7593
mp 917 7549 7594
intro 7595
+ 6172 797
+ 6320 799
= 7597 7598
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
+ 6176 6962
+ 6324 5183
= 7606 7607
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
* 512 348
+ 6172 7615
= 7616 7598
imp 7617 89
all 7618
imp 7619 89
spec 7612 69 1411
* 364 69
+ 878 7622
* 364 70
+ 880 7624
= 7623 7625
spec 7618 70 1411
= 7616 1
* 17 729
+ 364 930
* 112 7630
= 7631 1
* 17 731
* 112 7558
= 7634 1
* 1 5286
+ 7636 880
* 512 148
+ 6320 7638
= 1 7639
= 7639 1
+ 880 7636
+ 6320 1
+ 1 6320
= 7643 7644
spec 15 880 1411
spec 7645 7636 7646
= 7639 7643
= 7638 1
* 1 17
* 364 7650
* 5 112
* 512 7652
= 7653 1
* 1 5277
* 5 921
= 7656 59
refl 7655
law 7658
subst 7657 5277 5286 5422 7659
* 6257 17
* 5285 1
* 5 799
= 7662 7663
spec 86 1 1411
spec 85 364 7665
spec 7664 17 7666
* 730 17
* 797 112
* 1 112
= 7669 7670
refl 7668
law 7672
subst 7671 730 6257 7100 7673
= 1 7669
* 797 1
* 512 59
= 7676 7677
* 6962 1
* 519 59
= 7679 7680
all 7681
spec 86 364 1411
spec 7682 1 7683
spec 7678 17 7684
subst 7675 7668 7651 7685 7673
subst 7654 7668 7661 7674 7686
subst 7654 7661 7655 7667 7687
subst 7654 7655 7636 7660 7688
= 7638 799
= 238 7670
spec 66 17 1411
spec 7691 1 7692
refl 7624
law 7694
subst 7690 70 7650 7693 7695
subst 7649 7651 7636 7689 7696
refl 7625
law 7698
subst 7648 7624 7636 7697 7699
subst 7641 7642 7637 7647 7700
subst 7640 7625 7637 7701 7699
+ 6257 112
* 17 7703
+ 5285 127
* 112 7705
= 7706 1
* 17 6257
+ 7708 880
* 112 5285
+ 7710 6320
= 7711 7644
= 7710 1
* 7650 364
* 7652 1
* 5 238
= 7715 7716
spec 85 17 7665
spec 7717 364 7718
* 70 364
* 148 512
= 7721 5174
refl 7720
law 7723
subst 7722 70 7650 7693 7724
= 1 7721
* 148 1
* 112 59
= 7727 7728
* 894 1
* 127 59
= 7730 7731
all 7732
spec 86 17 1411
spec 7733 1 7734
spec 7729 364 7735
subst 7726 7720 7708 7736 7724
subst 7713 7720 7714 7725 7737
subst 7713 7714 7636 7719 7738
refl 7709
law 7740
subst 7712 7708 7636 7739 7741
* 112 7025
+ 7710 238
= 7743 7744
* 127 8
+ 894 896
= 7746 7747
all 7748
spec 74 17 1411
spec 7749 6257 7750
spec 7745 112 7751
subst 7707 7709 7637 7742 7752
= 7634 238
= 7558 1
+ 112 6257
spec 6927 6257 6928
= 7558 128
refl 731
law 7759
subst 7758 730 6257 7100 7760
subst 7755 7756 7703 7757 7761
refl 7633
law 7763
subst 7754 731 7703 7762 7764
subst 7635 7704 7637 7753 7765
subst 7635 7637 7625 7702 7766
= 7631 238
refl 7629
law 7769
subst 7768 729 731 1411 7770
subst 7632 7633 7625 7767 7771
* 5 5286
+ 7773 878
= 1 7631
+ 5023 127
* 17 7776
+ 5024 364
* 112 7778
= 7779 1
* 17 5023
+ 7781 878
* 112 5024
+ 7783 6172
+ 1 6172
= 7784 7785
= 7783 1
* 5 17
* 7788 364
* 880 1
* 17 238
= 7790 7791
all 7729
spec 86 5 1411
spec 7793 17 7794
spec 7792 364 7795
* 69 364
* 348 512
= 7798 5174
spec 7691 5 7692
refl 7797
law 7801
subst 7799 69 7788 7800 7802
= 1 7798
* 348 1
* 112 70
= 7805 7806
spec 7733 5 7734
spec 7807 364 7808
subst 7804 7797 7781 7809 7802
subst 7787 7797 7789 7803 7810
subst 7787 7789 7773 7796 7811
refl 7782
law 7813
subst 7786 7781 7773 7812 7814
* 112 5065
+ 7783 238
= 7816 7817
spec 7749 5023 7750
spec 7818 127 7819
subst 7780 7782 7774 7815 7820
= 7630 1
+ 127 5023
+ 1 364
= 1755 7824
spec 15 127 1411
spec 7825 5023 7826
= 7630 1755
refl 729
law 7829
subst 7828 728 5023 5177 7830
subst 7822 7823 7776 7827 7831
subst 7768 729 7776 7832 7770
subst 7632 7777 7774 7821 7833
subst 7775 7629 7774 7834 7770
+ 878 7773
= 6194 7785
spec 15 878 1411
spec 7837 7773 7838
= 7616 6194
= 7615 1
* 364 7788
* 512 880
= 7843 1
* 5 5277
* 17 921
= 7846 70
refl 7845
law 7848
subst 7847 5277 5286 5422 7849
* 5023 17
* 5024 1
* 17 799
= 7852 7853
spec 7793 364 7794
spec 7854 17 7855
* 728 17
* 930 112
= 7858 7670
refl 7857
law 7860
subst 7859 728 5023 5177 7861
= 1 7858
* 930 1
* 512 70
= 7864 7865
spec 7682 5 7683
spec 7866 17 7867
subst 7863 7857 7842 7868 7861
subst 7844 7857 7851 7862 7869
subst 7844 7851 7845 7856 7870
subst 7844 7845 7773 7850 7871
= 7615 799
refl 7622
law 7874
subst 7873 69 7788 7800 7875
subst 7841 7842 7773 7872 7876
refl 7623
law 7878
subst 7840 7622 7773 7877 7879
subst 7628 7836 7774 7839 7880
subst 7628 7774 7629 7835 7881
subst 7628 7629 7625 7772 7882
mp 7626 7627 7883
intro 7884
mp 7620 7621 7885
intro 7886
mp 7614 1411 7887
intro 7888
gen 7889
mp 734 1411 7890
intro 7891
dne 7892
mp 7605 1411 7893
intro 7894
gen 7895
mp 737 1411 7896
intro 7897
dne 7898
intro 7899
gen 7900
gen 7901
gen 7902
gen 7903
mp 893 7596 7904
intro 7905
+ 858 1016
+ 7907 835
+ 860 1016
+ 7909 838
= 7908 7910
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
all 7915
imp 7916 89
+ 4282 17
+ 7918 6715
+ 834 17
+ 7920 5207
= 7919 7921
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
+ 4282 6715
+ 834 5207
= 7929 7930
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
imp 7928 7937
+ 949 127
+ 7939 17
+ 7940 952
+ 756 955
= 7941 7942
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
+ 7939 952
= 7950 7410
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
imp 7949 7957
all 7958
+ 133 1003
+ 756 1006
= 7960 7961
imp 7962 89
all 7963
imp 7964 89
imp 7965 89
all 7966
imp 7967 89
imp 7968 7438
all 7969
all 7970
spec 768 512 1411
spec 7971 1755 7972
spec 7959 6730 7973
spec 7938 756 7974
+ 4282 837
+ 7976 6715
= 7977 6717
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
all 7982
imp 7983 89
+ 849 18
+ 6730 756
+ 1016 756
= 7987 1
+ 112 127
+ 17 7989
+ 5 7990
+ 847 849
= 1 7992
= 7992 1
+ 6896 741
+ 17 364
+ 7996 7989
= 7997 1
+ 127 741
+ 5 7999
+ 364 7989
+ 17 8001
= 8002 25
= 8001 1
+ 17 849
+ 112 1016
= 8006 113
spec 7825 112 7826
refl 8005
law 8009
subst 8007 849 7989 8008 8010
+ 364 113
+ 112 1755
= 8012 8013
+ 512 8
+ 512 1
+ 5 8016
= 8015 8017
all 8018
spec 34 127 1411
spec 8019 17 8020
spec 8014 112 8021
subst 8004 8005 7990 8011 8022
refl 8000
law 8024
subst 8003 7999 7990 8023 8025
+ 7996 1
+ 17 1755
= 8027 8028
+ 112 8
= 159 8030
all 8031
spec 23 5 1411
spec 8032 127 8033
spec 8029 741 8034
subst 7998 8000 7991 8026 8035
+ 6896 756
+ 7996 849
= 8038 8027
spec 6927 17 6928
refl 8037
law 8041
subst 8039 756 741 8040 8042
+ 1 849
= 7992 8044
spec 7825 5 7826
refl 7986
law 8047
subst 8045 6730 6896 8046 8048
subst 7994 8037 7995 8043 8049
subst 7994 7995 7991 8036 8050
subst 7993 7986 7991 8051 8048
+ 7989 6940
+ 127 364
+ 8054 741
= 8055 1
+ 5 739
+ 112 8057
+ 112 364
+ 17 8059
+ 127 8060
= 8061 1
+ 112 739
+ 5 8063
+ 127 8059
+ 17 8065
= 8066 25
+ 127 113
+ 112 128
= 8068 8069
+ 364 8
+ 5 1755
= 8071 8072
all 8073
spec 34 112 1411
spec 8074 17 8075
spec 8070 127 8076
refl 8064
law 8078
subst 8067 8063 7990 8077 8079
+ 127 25
+ 17 128
= 8081 8082
spec 8074 5 8075
spec 8083 739 8084
subst 8062 8064 7991 8080 8085
+ 127 6940
+ 112 8087
+ 364 741
+ 127 8089
= 8090 128
= 8089 1
+ 5 133
+ 17 817
= 8094 25
spec 7825 17 7826
refl 8093
law 8097
subst 8095 133 739 8096 8098
+ 364 25
= 8100 8028
spec 8019 5 8020
spec 8101 17 8102
subst 8092 8093 8057 8099 8103
refl 8088
law 8105
subst 8091 8087 8057 8104 8106
+ 8054 1
+ 127 1755
= 8108 8109
+ 475 1
= 8111 8071
all 8112
spec 23 112 1411
spec 8113 127 8114
spec 8110 6940 8115
subst 8056 8088 8058 8107 8116
subst 8056 8058 7991 8086 8117
+ 7989 18
+ 8054 756
= 8120 8108
refl 8119
law 8122
subst 8121 18 6940 6973 8123
+ 1 756
= 7987 8125
refl 7985
law 8127
subst 8126 849 7989 8008 8128
subst 7988 8119 8053 8124 8129
subst 7988 8053 7991 8118 8130
subst 7988 7991 7986 8052 8131
+ 2640 1016
+ 8133 5207
= 6984 8134
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
+ 847 113
+ 1755 756
+ 860 6730
= 8144 1
+ 1 8060
+ 512 5
+ 8147 849
= 1 8148
= 8148 1
+ 7824 741
+ 5 512
+ 8152 7989
= 8153 1
+ 1 8089
+ 512 7989
+ 5 8156
= 8157 8
= 8156 1
+ 512 127
+ 112 8160
= 8161 113
+ 1 512
= 8016 8163
spec 15 364 1411
spec 8164 112 8165
refl 8094
law 8167
subst 8162 817 8059 8166 8168
+ 512 113
+ 112 8016
= 8170 8171
+ 519 8
+ 519 1
+ 5 8174
= 8173 8175
all 8176
spec 34 364 1411
spec 8177 17 8178
spec 8172 112 8179
subst 8159 8094 8060 8169 8180
refl 8155
law 8182
subst 8158 8089 8060 8181 8183
+ 8152 1
= 8185 8017
spec 22 364 5400
spec 8186 741 8187
subst 8154 8155 8146 8184 8188
+ 7824 756
+ 8152 849
= 8191 8185
refl 8190
law 8193
subst 8192 756 741 8040 8194
= 8148 8044
spec 8164 1 8165
refl 8143
law 8198
subst 8196 1755 7824 8197 8199
subst 8150 8190 8151 8195 8200
subst 8150 8151 8146 8189 8201
subst 8149 8143 8146 8202 8199
+ 7996 6894
+ 112 512
+ 8205 6896
= 8206 1
+ 1 8059
+ 17 8208
+ 5 113
= 8030 8210
+ 127 8
+ 5 128
= 8212 8213
all 8214
spec 34 17 1411
spec 8215 1 8216
spec 8211 8059 8217
+ 364 6894
+ 17 8219
+ 512 6896
+ 112 8221
= 8222 113
= 8221 1
+ 1 817
+ 5 8160
= 8226 8
refl 8225
law 8228
subst 8227 817 8059 8166 8229
spec 8177 1 8178
spec 8018 112 8231
subst 8224 8225 8208 8230 8232
refl 8220
law 8234
subst 8223 8219 8208 8233 8235
+ 8205 1
= 8237 8171
+ 6730 1
= 8239 8212
all 8240
spec 23 17 1411
spec 8241 364 8242
spec 8238 6894 8243
subst 8207 8220 8209 8236 8244
subst 8207 8209 8146 8218 8245
+ 7996 113
+ 8205 6730
= 8248 8237
refl 8247
law 8250
subst 8249 113 6894 6929 8251
+ 1 6730
= 8144 8253
spec 8164 17 8165
refl 8142
law 8256
subst 8254 847 7996 8255 8257
subst 8145 8247 8204 8252 8258
subst 8145 8204 8146 8246 8259
subst 8145 8146 8143 8203 8260
+ 2636 6715
+ 2640 5207
= 8262 8263
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
all 8268
imp 8269 89
+ 2636 860
+ 8271 6715
+ 2640 17
+ 8273 5207
= 8272 8274
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
imp 7513 8281
imp 8270 8282
+ 950 112
+ 8284 952
+ 954 17
+ 8286 955
= 8285 8287
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 7305 8294
imp 963 8295
all 8296
= 1004 7322
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
all 8302
imp 8303 89
+ 1001 112
+ 8305 1003
= 8306 7340
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
all 8311
imp 8312 89
imp 7337 8313
imp 8304 8314
all 8315
all 8316
spec 7382 847 7383
spec 8317 849 8318
spec 8297 113 8319
spec 8283 18 8320
mp 846 8321 1411
mp 857 8322 1411
subst 8141 8142 8143 8261 8323
subst 7984 7985 7986 8132 8324
mp 7917 7975 8325
intro 8326
intro 8327
gen 8328
gen 8329
gen 8330
gen 8331
gen 8332
gen 8333
gen 8334
mp 877 7906 8335
intro 8336
+ 849 797
= 8338 819
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
+ 849 799
= 818 8346
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
all 8351
imp 8352 89
+ 8160 6962
+ 1016 5183
= 8354 8355
imp 8356 89
all 8357
imp 8358 89
imp 8359 89
all 8360
imp 8361 89
+ 1016 6962
+ 17 5183
= 8363 8364
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
= 8354 8364
imp 8372 89
all 8373
imp 8374 89
imp 8375 89
all 8376
imp 8377 89
imp 8371 8378
imp 8362 8379
+ 519 364
+ 8381 835
+ 112 838
= 8382 8383
imp 8384 89
all 8385
imp 8386 89
imp 8387 89
all 8388
imp 8389 89
+ 112 835
+ 17 838
= 8391 8392
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
= 8382 8392
imp 8400 89
all 8401
imp 8402 89
imp 8403 89
all 8404
imp 8405 89
imp 8399 8406
imp 8390 8407
all 8408
+ 127 6715
+ 112 5207
= 8410 8411
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
all 8416
imp 8417 89
+ 112 6715
= 8419 6717
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
all 8424
imp 8425 89
= 8410 6717
imp 8427 89
all 8428
imp 8429 89
imp 8430 89
all 8431
imp 8432 89
imp 8426 8433
imp 8418 8434
all 8435
all 8436
spec 790 127 1411
spec 8437 135 8438
spec 8409 18 8439
spec 8380 25 8440
+ 512 6962
+ 364 5183
= 8442 8443
imp 8444 89
all 8445
imp 8446 89
imp 8447 89
all 8448
imp 8449 89
+ 1502 6962
+ 847 5183
= 8451 8452
imp 8453 89
all 8454
imp 8455 89
imp 8456 89
all 8457
imp 8458 89
imp 8450 8459
+ 519 835
= 8461 8383
imp 8462 89
all 8463
imp 8464 89
imp 8465 89
all 8466
imp 8467 89
+ 756 838
= 859 8469
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
all 8474
imp 8475 89
imp 8468 8476
all 8477
+ 133 6715
+ 756 5207
= 8479 8480
imp 8481 89
all 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
imp 8418 8487
all 8488
all 8489
spec 795 127 1411
spec 8490 112 8491
spec 8478 17 8492
spec 8460 5 8493
mp 807 8494 1411
mp 8353 8441 8495
+ 127 6962
+ 112 5183
= 8497 8498
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
+ 739 6962
+ 741 5183
= 8506 8507
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
all 8512
imp 8513 89
imp 8505 8514
+ 364 835
= 8516 8383
imp 8517 89
all 8518
imp 8519 89
imp 8520 89
all 8521
imp 8522 89
+ 7996 835
+ 741 838
= 8524 8525
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
imp 8523 8532
all 8533
+ 739 6715
+ 741 5207
= 8535 8536
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
imp 8418 8543
all 8544
all 8545
spec 753 127 1411
spec 8546 5 8547
spec 8534 1 8548
spec 8515 17 8549
mp 816 8550 1411
mp 8345 8496 8551
intro 8552
intro 8553
gen 8554
gen 8555
gen 8556
gen 8557
gen 8558
mp 833 8337 8559
intro 8560
+ 817 930
= 8562 8346
imp 8563 89
all 8564
imp 8565 89
spec 8360 5 1411
spec 8564 1 1411
= 8562 1
+ 729 17
+ 7630 112
= 8571 1
+ 731 17
+ 7558 112
= 8574 1
+ 6257 741
= 1 8338
= 8338 1
+ 741 6257
+ 7989 5285
= 8580 1
+ 17 7703
+ 112 7025
+ 5285 113
= 8583 8584
spec 8215 6257 8216
spec 8585 112 8586
+ 17 7756
+ 127 5285
+ 112 8589
= 8590 113
refl 8588
law 8592
subst 8591 7756 7703 7757 8593
+ 7989 1
= 8595 8069
spec 8241 112 8242
spec 8596 6257 8597
subst 8581 8588 8582 8594 8598
subst 8581 8582 8576 8587 8599
+ 7989 797
= 8601 8595
refl 742
law 8603
subst 8602 730 6257 7100 8604
= 8338 7104
refl 757
law 8607
subst 8606 756 741 8040 8608
subst 8578 742 8579 8605 8609
subst 8578 8579 8576 8600 8610
subst 8577 757 8576 8611 8608
+ 7703 17
+ 7705 112
= 8614 1
+ 6257 756
+ 5285 849
= 8617 7025
refl 8616
law 8619
subst 8618 756 741 8040 8620
+ 7705 1
+ 5285 128
= 8622 8623
spec 7157 112 7158
spec 8624 17 8625
subst 8615 8616 8576 8621 8626
= 8574 6894
refl 8573
law 8629
subst 8628 731 7703 7762 8630
subst 8575 8613 8576 8627 8631
subst 8575 8576 757 8612 8632
= 8571 6894
refl 8570
law 8635
subst 8634 729 731 1411 8636
subst 8572 8573 757 8633 8637
+ 5023 739
= 1 8571
+ 7776 17
+ 7778 112
= 8642 1
+ 5023 133
+ 5024 817
= 8645 5065
refl 8644
law 8647
subst 8646 133 739 8096 8648
+ 7778 1
+ 5024 1755
= 8650 8651
spec 6884 127 6885
spec 8652 17 8653
subst 8643 8644 8639 8649 8654
subst 8634 729 7776 7832 8636
subst 8572 8641 8639 8655 8656
subst 8640 8570 8639 8657 8636
+ 739 5023
+ 8059 5024
= 8660 1
+ 17 7776
+ 112 5065
+ 5024 113
= 8663 8664
spec 8215 5023 8216
spec 8665 127 8666
+ 17 7823
+ 364 5024
+ 112 8669
= 8670 113
refl 8668
law 8672
subst 8671 7823 7776 7827 8673
+ 8059 1
= 8675 8013
spec 8241 127 8242
spec 8676 5023 8677
subst 8661 8668 8662 8674 8678
subst 8661 8662 8639 8667 8679
+ 8059 930
= 8681 8675
refl 740
law 8683
subst 8682 728 5023 5177 8684
= 8562 5181
refl 755
law 8687
subst 8686 133 739 8096 8688
subst 8569 740 8659 8685 8689
subst 8569 8659 8639 8680 8690
subst 8569 8639 8570 8658 8691
subst 8569 8570 757 8638 8692
mp 758 8568 8693
intro 8694
mp 8566 8567 8695
intro 8696
mp 8362 1411 8697
intro 8698
gen 8699
mp 734 1411 8700
intro 8701
dne 8702
mp 8353 1411 8703
intro 8704
gen 8705
mp 737 1411 8706
intro 8707
dne 8708
intro 8709
gen 8710
gen 8711
gen 8712
gen 8713
mp 796 8561 8714
intro 8715
+ 112 799
= 798 8717
imp 8718 89
all 8719
imp 8720 89
imp 8721 89
all 8722
imp 8723 89
+ 127 5183
= 8442 8725
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
+ 364 6962
= 8733 8725
imp 8734 89
all 8735
imp 8736 89
imp 8737 89
all 8738
+ 364 838
= 8461 8740
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
all 8745
imp 8746 89
+ 690 6715
+ 512 5207
= 8748 8749
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
all 8754
imp 8755 89
* 690 133
+ 519 8757
= 8758 8740
imp 8759 89
all 8760
imp 8761 89
spec 8754 135 1411
* 519 135
+ 512 8764
* 519 25
+ 127 8766
= 8765 8767
spec 8760 25 1411
= 8758 1
+ 512 929
+ 8771 6962
+ 519 974
+ 8773 5588
= 8774 1
+ 364 922
+ 8776 6962
+ 512 1028
+ 8778 5588
= 8779 1
+ 8733 922
+ 512 5588
+ 8782 1028
= 8783 1
+ 8725 922
+ 8516 1028
= 8786 1
+ 5302 127
+ 5184 8788
* 690 135
+ 364 8790
= 1 8791
= 8791 1
+ 5184 5302
+ 127 8794
* 5 690
+ 8796 5025
+ 364 8797
= 8798 1
+ 127 5302
+ 5184 8800
+ 364 5025
+ 8796 8802
+ 8796 1
= 8803 8804
spec 7825 5302 7826
refl 8801
law 8807
subst 8805 8800 8788 8806 8808
+ 364 8804
+ 8796 1755
= 8810 8811
spec 8019 5184 8020
spec 8812 5302 8813
subst 8799 8801 8789 8809 8814
= 8791 1755
= 8790 1
* 519 42
+ 5 112
* 690 8819
= 8820 1
+ 5183 922
+ 835 1028
= 8823 1
+ 5184 922
+ 8796 1028
= 8826 8804
refl 8825
law 8828
subst 8827 922 5302 6281 8829
= 8823 6285
spec 5218 1 5219
refl 8822
law 8833
subst 8831 5183 5184 8832 8834
subst 8824 8825 8794 8830 8835
* 690 8
+ 835 838
= 8837 8838
* 949 8
+ 6715 5207
= 8840 8841
all 8842
spec 74 519 1411
spec 8843 1 8844
spec 8839 17 8845
subst 8821 8822 8794 8836 8846
= 8790 838
spec 6971 1 6972
refl 8766
law 8850
subst 8848 25 42 8849 8851
subst 8817 8818 8794 8847 8852
refl 8767
law 8854
subst 8816 8766 8794 8853 8855
subst 8793 8795 8789 8815 8856
subst 8792 8767 8789 8857 8855
+ 5184 127
+ 8859 5302
+ 8796 364
+ 8861 5025
= 8862 1
+ 8861 1
= 8864 8811
* 17 949
+ 8866 5
+ 8867 1
+ 8866 8
= 8868 8869
all 8870
spec 23 5184 1411
spec 8871 127 8872
spec 8865 5302 8873
subst 8863 8801 8789 8809 8874
+ 8859 922
+ 8861 1028
= 8877 8864
refl 8876
law 8879
subst 8878 922 5302 6281 8880
= 8786 6285
= 8516 1
+ 127 5184
spec 7825 5184 7826
= 8516 1755
refl 8725
law 8887
subst 8886 5183 5184 8832 8888
subst 8883 8884 8859 8885 8889
refl 8785
law 8891
subst 8882 8725 8859 8890 8892
subst 8787 8876 8860 8881 8893
subst 8787 8860 8789 8875 8894
subst 8787 8789 8767 8858 8895
= 8783 6285
refl 8781
law 8898
subst 8897 8733 8725 1411 8899
subst 8784 8785 8767 8896 8900
* 5 519
+ 5302 364
+ 8902 8903
= 1 8783
+ 8902 364
+ 8906 5302
* 17 690
+ 8908 512
+ 8909 5025
= 8910 1
+ 364 5302
+ 8902 8912
+ 512 5025
+ 8908 8914
+ 8908 1
= 8915 8916
spec 8164 5302 8165
refl 8913
law 8919
subst 8917 8912 8903 8918 8920
+ 8909 1
+ 8908 8016
= 8922 8923
* 112 949
+ 8925 5
+ 8926 1
+ 8925 8
= 8927 8928
all 8929
spec 23 8902 1411
spec 8930 364 8931
spec 8924 5302 8932
subst 8911 8913 8904 8921 8933
+ 8906 922
+ 8909 1028
= 8936 8922
refl 8935
law 8938
subst 8937 922 5302 6281 8939
= 8782 1
+ 364 8902
spec 8164 8902 8165
= 8782 8016
spec 5218 5 5219
refl 8733
law 8946
subst 8944 6962 8902 8945 8947
subst 8941 8942 8906 8943 8948
subst 8897 8733 8906 8949 8899
subst 8784 8935 8907 8940 8950
subst 8784 8907 8904 8934 8951
subst 8905 8781 8904 8952 8899
+ 8903 8902
+ 5025 512
+ 8955 8908
= 8956 1
+ 5302 8906
+ 5025 8916
+ 8908 6196
= 8959 8960
spec 6199 8902 6200
spec 8961 364 8962
+ 5302 8942
+ 512 8908
+ 5025 8965
= 8966 6196
refl 8964
law 8968
subst 8967 8942 8906 8943 8969
+ 8955 1
+ 5025 8016
= 8971 8972
spec 6239 364 6240
spec 8973 8902 8974
subst 8957 8964 8958 8970 8975
subst 8957 8958 8904 8963 8976
+ 8903 6962
+ 8955 5588
= 8979 8971
refl 8978
law 8981
subst 8980 6962 8902 8945 8982
+ 1 5588
= 8779 8984
= 8778 1
= 8778 8016
refl 8776
law 8988
subst 8987 922 5302 6281 8989
subst 8986 8912 8903 8918 8990
refl 8777
law 8992
subst 8985 8776 8903 8991 8993
subst 8780 8978 8954 8983 8994
subst 8780 8954 8904 8977 8995
subst 8780 8904 8781 8953 8996
subst 8780 8781 8767 8901 8997
= 8774 8984
refl 8772
law 9000
subst 8999 8771 8776 1411 9001
subst 8775 8777 8767 8998 9002
+ 5041 512
+ 8902 9004
= 1 8774
+ 9004 8902
+ 5287 519
+ 9008 8908
= 9009 1
+ 8902 512
+ 5041 9011
+ 5287 8916
+ 8908 5328
= 9013 9014
spec 5335 8902 5336
spec 9015 512 9016
+ 512 8902
+ 5041 9018
+ 519 8908
+ 5287 9020
= 9021 5328
+ 1 519
= 8174 9023
spec 15 512 1411
spec 9024 8902 9025
refl 9019
law 9027
subst 9022 9018 9011 9026 9028
+ 9008 1
+ 5287 8174
= 9030 9031
spec 5388 512 5389
spec 9032 8902 9033
subst 9010 9019 9012 9029 9034
subst 9010 9012 9005 9017 9035
+ 9004 6962
+ 9008 5588
= 9038 9030
refl 9037
law 9040
subst 9039 6962 8902 8945 9041
= 8773 1
+ 512 5041
spec 9024 5041 9025
= 8773 8174
refl 8771
law 9047
subst 9046 929 5041 5440 9048
subst 9043 9044 9004 9045 9049
subst 8999 8771 9004 9050 9001
subst 8775 9037 9007 9042 9051
subst 8775 9007 9005 9036 9052
subst 9006 8772 9005 9053 9001
+ 8902 5041
+ 512 9055
+ 8908 5287
+ 519 9057
= 9058 1
+ 8902 9044
+ 519 5287
+ 8908 9061
= 9062 8916
refl 9060
law 9064
subst 9063 9044 9004 9045 9065
+ 519 8916
+ 8908 8174
= 9067 9068
+ 690 8
+ 690 1
+ 5 9071
= 9070 9072
all 9073
spec 34 512 1411
spec 9074 8902 9075
spec 9069 5041 9076
subst 9059 9060 9005 9066 9077
= 8758 8174
= 8757 1
* 519 8819
* 690 739
= 9082 1
+ 6962 929
+ 5588 974
= 9085 1
+ 8902 929
+ 8908 974
= 9088 8916
refl 9087
law 9090
subst 9089 929 5041 5440 9091
= 9085 5444
refl 9084
law 9094
subst 9093 6962 8902 8945 9095
subst 9086 9087 9055 9092 9096
* 690 25
+ 5588 838
= 9098 9099
spec 8843 5 8844
spec 9100 112 9101
subst 9083 9084 9055 9097 9102
= 8757 838
spec 6927 5 6928
refl 8764
law 9106
subst 9104 135 8819 9105 9107
subst 9080 9081 9055 9103 9108
refl 8765
law 9110
subst 9079 8764 9055 9109 9111
subst 8770 9056 9005 9078 9112
subst 8770 9005 8772 9054 9113
subst 8770 8772 8767 9003 9114
mp 8768 8769 9115
intro 9116
mp 8762 8763 9117
intro 9118
mp 8756 1411 9119
intro 9120
gen 9121
mp 8736 1411 9122
intro 9123
dne 9124
mp 8747 1411 9125
intro 9126
gen 9127
mp 8739 1411 9128
intro 9129
dne 9130
mp 8732 1411 9131
intro 9132
gen 9133
mp 734 1411 9134
intro 9135
dne 9136
mp 8724 1411 9137
intro 9138
gen 9139
mp 737 1411 9140
intro 9141
dne 9142
intro 9143
intro 9144
gen 9145
gen 9146
gen 9147
gen 9148
mp 791 8716 9149
intro 9150
= 7630 800
imp 9152 89
all 9153
imp 9154 89
spec 8448 5 1411
spec 9153 1 1411
+ 17 729
+ 17 731
= 9158 9159
+ 1 7630
+ 1 7558
= 9161 9162
= 7630 7558
imp 9163 9164
+ 1 8771
= 9166 13
= 8771 5
imp 9167 9168
all 9169
spec 46 729 1411
spec 9170 731 9171
spec 9165 17 9172
+ 112 7630
= 9174 1
+ 112 7558
= 1 9176
= 9176 1
= 9176 113
refl 9159
law 9180
subst 9179 731 7703 7762 9181
subst 9178 8582 8576 8587 9182
subst 9177 9159 8576 9183 9181
subst 8578 8576 9159 9184 8611
subst 8569 757 9159 9185 1411
= 1 8562
subst 9187 755 8639 8691 8688
= 9174 113
refl 9158
law 9190
subst 9189 729 7776 7832 9191
subst 9175 8662 8639 8667 9192
subst 9175 8639 755 9188 9193
subst 9175 755 9159 9186 9194
mp 9160 9173 9195
mp 732 9157 9196
intro 9197
mp 9155 9156 9198
intro 9199
mp 8450 1411 9200
intro 9201
gen 9202
mp 760 1411 9203
intro 9204
dne 9205
mp 807 1411 9206
intro 9207
gen 9208
mp 763 1411 9209
intro 9210
dne 9211
intro 9212
gen 9213
gen 9214
gen 9215
gen 9216
mp 769 9151 9217
intro 9218
+ 8059 797
+ 7989 799
= 9220 9221
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
all 9226
imp 9227 89
+ 127 512
+ 9229 6962
+ 8054 5183
= 9230 9231
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
= 8681 9221
imp 9239 89
all 9240
imp 9241 89
spec 9236 5 1411
spec 9240 1 1411
= 8681 1
= 1 8601
= 8601 1
subst 9247 8579 8576 8600 8605
subst 9246 742 8576 9248 8604
subst 9178 8576 742 9249 9183
subst 9189 729 731 1411 9191
subst 9175 9159 742 9250 9251
= 1 9174
subst 9253 9158 8639 9193 9191
subst 9245 8659 8639 8680 8685
subst 9245 8639 9158 9254 9255
subst 9245 9158 742 9252 9256
mp 743 9244 9257
intro 9258
mp 9242 9243 9259
intro 9260
mp 9238 1411 9261
intro 9262
gen 9263
mp 734 1411 9264
intro 9265
dne 9266
mp 9228 1411 9267
intro 9268
gen 9269
mp 737 1411 9270
intro 9271
dne 9272
intro 9273
gen 9274
gen 9275
gen 9276
gen 9277
mp 754 9219 9278
intro 9279
* 17 0
+ 5 9281
+ 5 70
= 9282 9283
imp 9284 89
all 9285
imp 9286 89
spec 723 0 1411
* 5 0
+ 1 9289
= 9290 9290
spec 9285 0 1411
refl 9290
law 9293
mp 9291 9292 9294
intro 9295
mp 9287 9288 9296
intro 9297
gen 9298
gen 9299
mp 727 9280 9300
intro 9301
imp 363 268
imp 229 9303
all 9304
+ 847 1
= 9306 5
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
imp 9305 9311
imp 9312 89
imp 9313 89
imp 229 9314
imp 9315 89
imp 9316 89
all 9317
+ 860 1
= 9319 5
imp 9320 89
all 9321
imp 9322 89
imp 9323 89
imp 271 9324
imp 9325 89
imp 9326 89
imp 229 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
spec 281 113 1411
spec 9332 5 9333
* 563 5
s 9335
= 562 9336
imp 9337 89
all 9338
imp 9339 89
* 1 9336
+ 9341 127
= 17 9342
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
imp 9340 9347
imp 9348 89
= 169 519
imp 9350 89
all 9351
imp 9352 89
* 168 690
s 9354
= 7 9355
imp 9356 89
all 9357
imp 9358 89
* 1 9355
+ 9360 5
= 949 9361
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
imp 9359 9366
imp 9367 89
imp 9368 325
imp 9353 9369
all 9370
all 9371
imp 9372 89
imp 9349 9373
imp 9374 89
imp 9375 89
all 9376
imp 9377 89
imp 9378 89
all 9379
imp 9380 89
imp 699 650
imp 683 9382
all 9383
all 9384
imp 9385 89
all 9386
= 1755 5
imp 9388 89
all 9389
imp 9390 89
= 8 364
imp 9392 89
all 9393
imp 9394 89
imp 9395 268
imp 229 9396
all 9397
= 8016 5
imp 9399 89
all 9400
imp 9401 89
imp 9368 650
imp 9353 9403
all 9404
all 9405
imp 9406 89
all 9407
imp 9408 89
imp 9402 9409
imp 9398 9410
imp 229 9411
= 8174 5
imp 9413 89
all 9414
imp 9415 89
* 168 949
s 9417
= 7 9418
imp 9419 89
all 9420
imp 9421 89
* 1 9418
+ 9423 5
= 951 9424
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
imp 9422 9429
imp 9430 89
imp 9431 650
imp 511 9432
all 9433
all 9434
imp 9435 89
all 9436
imp 9437 89
imp 9416 9438
imp 271 9439
imp 229 9440
all 9441
= 9071 5
imp 9443 89
all 9444
imp 9445 89
= 1002 521
imp 9447 89
all 9448
imp 9449 89
imp 9450 89
imp 518 9451
imp 9452 89
imp 9453 650
imp 511 9454
all 9455
all 9456
imp 9457 89
all 9458
imp 9459 89
imp 9446 9460
imp 271 9461
imp 229 9462
all 9463
all 9464
spec 663 127 1411
spec 9465 112 9466
spec 9442 17 9467
spec 9412 1 9468
mp 229 9469 1411
mp 9305 9470 1411
= 1755 847
imp 9472 89
all 9473
imp 9474 89
= 8016 860
imp 9476 89
all 9477
imp 9478 89
imp 9323 9402
imp 9479 9480
= 8174 17
imp 9482 89
all 9483
imp 9484 89
imp 108 9416
imp 9485 9486
all 9487
spec 125 127 1411
spec 9488 6730 9489
spec 9481 1 9490
= 6730 6730
spec 9473 5 1411
refl 6730
law 9494
mp 9492 9493 9495
intro 9496
mp 9475 9491 9497
mp 9310 9498 1411
mp 9391 9471 9499
* 1272 5
s 9501
= 1198 9502
imp 9503 89
all 9504
imp 9505 89
* 1 9502
+ 9507 364
= 17 9508
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
imp 9506 9513
imp 9514 89
= 169 690
imp 9516 89
all 9517
imp 9518 89
imp 9431 325
imp 9519 9520
all 9521
all 9522
imp 9523 89
imp 9515 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
all 9530
imp 9531 89
* 563 112
s 9533
= 562 9534
imp 9535 89
all 9536
imp 9537 89
* 1 9534
+ 9539 127
= 5 9540
imp 9541 89
all 9542
imp 9543 89
imp 9544 89
imp 9538 9545
imp 9546 89
= 7 381
imp 9548 89
all 9549
imp 9550 89
* 1 381
+ 9552 5
= 127 9553
imp 9554 89
all 9555
imp 9556 89
imp 9557 89
imp 9551 9558
imp 9559 89
= 112 9553
imp 9561 89
all 9562
imp 9563 89
imp 9564 89
imp 9551 9565
imp 9566 89
imp 9560 9567
imp 9353 9568
all 9569
all 9570
imp 9571 89
imp 9547 9572
imp 9573 89
imp 9574 89
all 9575
imp 9395 416
imp 229 9577
all 9578
imp 1419 497
imp 229 9580
all 9581
* 1272 127
s 9583
= 169 9584
imp 9585 89
all 9586
imp 9587 89
* 1 9584
+ 9589 17
= 5 9590
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
imp 9588 9595
imp 9596 89
= 364 521
imp 9598 89
all 9599
imp 9600 89
imp 9601 89
imp 518 9602
imp 9603 89
imp 9604 535
imp 9519 9605
all 9606
all 9607
imp 9608 89
imp 9597 9609
imp 9610 89
imp 9611 89
all 9612
imp 9613 89
imp 264 9614
imp 9582 9615
imp 493 9616
imp 264 368
imp 229 9618
all 9619
= 169 384
imp 9621 89
all 9622
imp 9623 89
* 1 384
+ 9625 17
= 5 9626
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
imp 9624 9631
imp 9632 89
= 512 692
imp 9634 89
all 9635
imp 9636 89
imp 9637 89
imp 689 9638
imp 9639 89
= 112 692
imp 9641 89
all 9642
imp 9643 89
imp 9644 89
imp 689 9645
imp 9646 89
imp 9640 9647
imp 511 9648
all 9649
all 9650
imp 9651 89
imp 9633 9652
imp 9653 89
imp 9654 89
all 9655
imp 9656 89
imp 363 9657
imp 9620 9658
imp 359 9659
all 9660
spec 551 1 1411
spec 550 5 9662
spec 9661 112 9663
spec 9617 17 9664
mp 225 9665 1411
mp 9579 9666 1411
= 9319 17
imp 9668 89
all 9669
imp 9670 89
= 113 860
imp 9672 89
all 9673
imp 9674 89
= 128 834
imp 9676 89
all 9677
imp 9678 89
+ 834 1
= 9680 5
imp 9681 89
all 9682
imp 9683 89
imp 9684 635
imp 9679 9685
= 1755 17
imp 9687 89
all 9688
imp 9689 89
imp 108 9391
imp 9690 9691
all 9692
spec 125 17 1411
spec 9693 847 9694
spec 9686 5 9695
= 7996 847
spec 9673 364 1411
spec 6971 364 6972
mp 9697 9698 9699
intro 9700
mp 9675 9696 9701
mp 9671 9702 1411
mp 117 9667 9703
* 1519 5
s 9705
= 1518 9706
imp 9707 89
all 9708
imp 9709 89
* 1 9706
+ 9711 512
= 17 9712
imp 9713 89
all 9714
imp 9715 89
imp 9716 89
imp 9710 9717
imp 9718 89
= 169 949
imp 9720 89
all 9721
imp 9722 89
* 168 951
s 9724
= 7 9725
imp 9726 89
all 9727
imp 9728 89
* 1 9725
+ 9730 5
= 1002 9731
imp 9732 89
all 9733
imp 9734 89
imp 9735 89
imp 9729 9736
imp 9737 89
imp 9738 325
imp 9723 9739
all 9740
all 9741
imp 9742 89
imp 9719 9743
imp 9744 89
imp 9745 89
all 9746
imp 9747 89
imp 9748 89
all 9749
imp 9750 89
spec 9749 1 1411
imp 9368 9567
imp 9353 9753
all 9754
all 9755
imp 9756 89
imp 9547 9757
imp 9758 89
spec 9527 17 1411
mp 9547 1411 1411
= 665 690
imp 9762 89
all 9763
imp 9764 89
* 283 512
s 9766
= 7 9767
imp 9768 89
all 9769
imp 9770 89
* 1 9767
+ 9772 5
= 364 9773
imp 9774 89
all 9775
imp 9776 89
imp 9777 89
imp 9771 9778
imp 9779 89
= 127 9773
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
imp 9771 9785
imp 9786 89
imp 9780 9787
imp 9765 9788
= 364 692
imp 9790 89
all 9791
imp 9792 89
imp 9793 89
imp 689 9794
imp 9795 89
imp 9640 9796
imp 9723 9797
all 9798
spec 9799 5 1411
spec 9789 1 9800
mp 9353 9801 1411
* 283 949
s 9803
= 7 9804
imp 9805 89
all 9806
imp 9807 89
* 1 9804
+ 9809 5
= 951 9810
imp 9811 89
all 9812
imp 9813 89
imp 9814 89
imp 9808 9815
imp 9816 89
imp 9817 9780
imp 9765 9818
imp 9738 9640
imp 9723 9820
all 9821
spec 9822 5 1411
spec 9819 1 9823
mp 9353 9824 1411
mp 9368 9825 1411
mp 9560 9802 9826
intro 9827
intro 9828
gen 9829
gen 9830
mp 9756 9761 9831
intro 9832
mp 9759 9760 9833
intro 9834
mp 9529 9752 9835
intro 9836
intro 9837
mp 9571 1411 1411
intro 9839
intro 9840
mp 9573 1411 9841
intro 9842
dne 9843
mp 9571 9838 9844
intro 9845
intro 9761
intro 9847
mp 9573 1411 9848
intro 9849
dne 9850
mp 9547 9846 9851
intro 9852
mp 9574 9853 1411
mp 9751 1411 9854
intro 9855
gen 9856
mp 9576 9704 9857
intro 9858
dne 9859
mp 9532 1411 9860
intro 9861
gen 9862
mp 9387 9500 9863
intro 9864
dne 9865
intro 9866
mp 9310 1411 1411
intro 9868
intro 9869
mp 9312 1411 9870
intro 9871
dne 9872
mp 9310 9867 9873
intro 9874
mp 9305 1411 1411
intro 9876
intro 9877
mp 9312 1411 9878
intro 9879
dne 9880
mp 9305 9875 9881
intro 9882
mp 9313 1411 1411
intro 9884
intro 9885
mp 9315 1411 9886
intro 9887
dne 9888
mp 9313 9883 9889
intro 9890
mp 229 1411 1411
intro 9892
intro 9893
mp 9315 1411 9894
intro 9895
dne 9896
mp 229 9891 9897
intro 9898
mp 9316 9899 1411
mp 9381 1411 9900
intro 9901
gen 9902
mp 9318 9334 9903
intro 9904
dne 9905
gen 9906
gen 9907
gen 9908
gen 9909
mp 716 9302 9910
intro 9911
= 169 127
imp 9913 89
all 9914
imp 9915 89
imp 699 9567
imp 9916 9917
all 9918
all 9919
imp 9920 89
all 9921
imp 9922 89
imp 264 9923
all 9924
= 25 17
imp 9926 89
all 9927
imp 9928 89
spec 9924 5 1411
spec 92 5 1411
mp 9929 9930 9931
intro 9932
= 169 561
imp 9934 89
all 9935
imp 9936 89
imp 9937 9917
all 9938
all 9939
imp 9940 89
all 9941
imp 9942 89
imp 423 9943
imp 9924 9944
all 9945
= 2 17
imp 9947 89
all 9948
imp 9949 89
= 169 0
imp 9951 89
all 9952
imp 9953 89
imp 9954 651
all 9955
all 9956
imp 9957 89
all 9958
imp 9959 89
imp 9950 9960
ind 9924
= 512 9553
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
imp 9551 9967
imp 9968 89
= 0 318
imp 9970 89
all 9971
imp 9972 89
imp 9973 89
imp 307 9974
imp 9975 89
imp 9969 9976
imp 9954 9977
all 9978
all 9979
spec 9958 0 1411
= 169 17
imp 9982 89
all 9983
imp 9984 89
spec 181 5 1411
= 665 0
imp 9987 89
all 9988
imp 9989 89
= 665 5
imp 9991 89
all 9992
imp 9993 89
imp 97 9994
imp 9990 9995
= 562 17
imp 9997 89
all 9998
imp 9999 89
= 562 5
imp 10001 89
all 10002
imp 10003 89
imp 108 10004
imp 10000 10005
all 10006
spec 125 6 1411
spec 10007 0 10008
spec 9996 5 10009
mp 9954 10010 1411
spec 97 5 1411
mp 9950 10011 10012
mp 9985 9986 10013
intro 10014
dne 10015
intro 10016
intro 10017
gen 10018
gen 10019
mp 9980 9981 10020
intro 10021
intro 10022
mp 9961 9962 10023
mp 264 1411 1411
= 169 563
imp 10026 89
all 10027
imp 10028 89
imp 9368 535
imp 10029 10030
all 10031
all 10032
imp 10033 89
all 10034
imp 10035 89
= 519 9773
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
imp 9771 10041
imp 10042 89
imp 10043 89
all 10044
imp 699 89
all 10046
imp 10047 89
= 949 318
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
imp 307 10053
imp 10054 89
imp 10055 89
all 10056
imp 10057 89
all 10058
spec 335 364 1411
spec 10059 127 10060
spec 10048 5 10061
= 169 1272
imp 10063 89
all 10064
imp 10065 89
imp 9431 9647
imp 10066 10067
all 10068
all 10069
imp 10070 89
all 10071
imp 10072 89
* 561 364
s 10074
= 169 10075
imp 10076 89
all 10077
imp 10078 89
* 1 10075
+ 10080 17
= 5 10081
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
imp 10079 10086
imp 10087 89
imp 9796 9647
imp 683 10089
all 10090
all 10091
imp 10092 89
imp 10088 10093
imp 10094 89
imp 10095 89
all 10096
= 216 364
imp 10098 89
all 10099
imp 10100 89
= 59 512
imp 10102 89
all 10103
imp 10104 89
imp 9395 10105
imp 229 10106
all 10107
= 169 1184
imp 10109 89
all 10110
imp 10111 89
+ 1189 17
= 5 10113
imp 10114 89
all 10115
imp 10116 89
imp 10117 89
imp 10112 10118
imp 10119 89
= 512 9361
imp 10121 89
all 10122
imp 10123 89
imp 10124 89
imp 9359 10125
imp 10126 89
= 112 9361
imp 10128 89
all 10129
imp 10130 89
imp 10131 89
imp 9359 10132
imp 10133 89
imp 10127 10134
imp 9353 10135
all 10136
all 10137
imp 10138 89
imp 10120 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
imp 9395 10144
imp 10108 10145
imp 10101 10146
= 216 512
imp 10148 89
all 10149
imp 10150 89
= 59 519
imp 10152 89
all 10153
imp 10154 89
imp 264 10155
imp 229 10156
all 10157
* 283 519
s 10159
= 169 10160
imp 10161 89
all 10162
imp 10163 89
* 1 10160
+ 10165 17
= 5 10166
imp 10167 89
all 10168
imp 10169 89
imp 10170 89
imp 10164 10171
imp 10172 89
= 519 9424
imp 10174 89
all 10175
imp 10176 89
imp 10177 89
imp 9422 10178
imp 10179 89
= 112 9424
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
imp 9422 10185
imp 10186 89
imp 10180 10187
imp 511 10188
all 10189
all 10190
imp 10191 89
imp 10173 10192
imp 10193 89
imp 10194 89
all 10195
imp 10196 89
imp 1419 10197
imp 10158 10198
imp 10151 10199
all 10200
= 690 521
imp 10202 89
all 10203
imp 10204 89
imp 10205 89
imp 518 10206
imp 10207 89
imp 10208 535
imp 511 10209
all 10210
all 10211
imp 10212 89
imp 507 10213
imp 10214 89
imp 10215 89
all 10216
imp 10217 89
imp 264 10218
imp 500 10219
imp 493 10220
all 10221
all 10222
spec 551 5 1411
spec 10223 112 10224
spec 10201 17 10225
spec 10147 1 10226
mp 359 10227 1411
= 8 519
imp 10229 89
all 10230
imp 10231 89
imp 10232 10105
imp 229 10233
spec 10234 1 1411
mp 229 10235 1411
= 128 512
imp 10237 89
all 10238
imp 10239 89
= 25 364
imp 10241 89
all 10242
imp 10243 89
imp 9391 108
imp 10244 10245
spec 125 1 1411
spec 124 112 10247
spec 10246 364 10248
mp 363 10249 1411
mp 10240 10250 1411
mp 1419 10236 10251
intro 10252
intro 10253
gen 10254
mp 371 10228 10255
= 8174 127
imp 10257 89
all 10258
imp 10259 89
= 25 690
imp 10261 89
all 10262
imp 10263 89
imp 9446 108
imp 10264 10265
spec 124 512 10247
spec 10266 112 10267
* 561 519
s 10269
= 7 10270
imp 10271 89
all 10272
imp 10273 89
* 1 10270
+ 10275 5
= 690 10276
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
imp 10274 10281
imp 10282 89
= 8 690
imp 10284 89
all 10285
imp 10286 89
imp 10283 10287
= 8 949
imp 10289 89
all 10290
imp 10291 89
imp 9368 10292
all 10293
= 951 318
imp 10295 89
all 10296
imp 10297 89
imp 10298 89
imp 307 10299
imp 10300 89
= 8 951
imp 10302 89
all 10303
imp 10304 89
imp 10301 10305
all 10306
all 10307
spec 556 512 1411
spec 10308 364 10309
spec 10294 17 10310
spec 10288 1 10311
mp 10043 10312 1411
mp 10232 10268 10313
mp 10260 10314 1411
mp 363 10256 10315
= 169 1519
imp 10317 89
all 10318
imp 10319 89
imp 9738 10134
imp 10320 10321
all 10322
all 10323
imp 10324 89
all 10325
imp 10326 89
spec 10325 1 1411
= 5 364
imp 10329 89
= 665 519
imp 10331 89
all 10332
imp 10333 89
* 283 690
s 10335
= 7 10336
imp 10337 89
all 10338
imp 10339 89
* 1 10336
+ 10341 5
= 512 10342
imp 10343 89
all 10344
imp 10345 89
imp 10346 89
imp 10340 10347
imp 10348 89
= 127 10342
imp 10350 89
all 10351
imp 10352 89
imp 10353 89
imp 10340 10354
imp 10355 89
imp 10349 10356
imp 10334 10357
= 364 9424
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
imp 9422 10363
imp 10364 89
imp 10180 10365
imp 9519 10366
all 10367
spec 10368 5 1411
spec 10358 1 10369
mp 683 10370 1411
* 283 951
s 10372
= 7 10373
imp 10374 89
all 10375
imp 10376 89
* 1 10373
+ 10378 5
= 1002 10379
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
imp 10377 10384
imp 10385 89
imp 10386 10349
imp 10334 10387
* 168 1002
s 10389
= 7 10390
imp 10391 89
all 10392
imp 10393 89
* 1 10390
+ 10395 5
= 1076 10396
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
imp 10394 10401
imp 10402 89
imp 10403 10180
imp 9519 10404
all 10405
spec 10406 5 1411
spec 10388 1 10407
mp 683 10408 1411
mp 9431 10409 1411
mp 9796 10371 10410
intro 10411
= 25 512
imp 10413 89
all 10414
imp 10415 89
imp 2235 89
imp 10417 9994
imp 121 10418
spec 210 5 1411
spec 10419 364 10420
= 665 6
imp 10422 89
all 10423
imp 10424 89
imp 10425 121
spec 252 5 1411
spec 10426 364 10427
mp 10066 10428 1411
mp 10416 10421 10429
mp 10330 10430 1411
mp 683 10412 10431
mp 9647 1411 10432
intro 10433
* 6 690
s 10435
= 169 10436
imp 10437 89
all 10438
imp 10439 89
* 1 10436
+ 10441 17
= 127 10442
imp 10443 89
all 10444
imp 10445 89
imp 10446 89
imp 10440 10447
imp 10448 89
subst 2207 5 364 1411 2323
= 7 1473
imp 10451 89
all 10452
imp 10453 89
+ 1478 5
= 951 10455
imp 10456 89
all 10457
imp 10458 89
imp 10459 89
imp 10454 10460
imp 10461 89
= 127 1572
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
imp 1570 10467
imp 10468 89
= 562 1473
imp 10470 89
all 10471
imp 10472 89
+ 1478 127
= 951 10474
imp 10475 89
all 10476
imp 10477 89
imp 10478 89
imp 10473 10479
imp 10480 89
= 1198 1551
imp 10482 89
all 10483
imp 10484 89
+ 1556 364
= 1002 10486
imp 10487 89
all 10488
imp 10489 89
imp 10490 89
imp 10485 10491
imp 10492 89
= 7 1551
imp 10494 89
all 10495
imp 10496 89
+ 1556 5
= 1002 10498
imp 10499 89
all 10500
imp 10501 89
imp 10502 89
imp 10497 10503
imp 10504 89
imp 10505 1965
imp 10493 10506
= 7 1629
imp 10508 89
all 10509
imp 10510 89
+ 1634 5
= 1076 10512
imp 10513 89
all 10514
imp 10515 89
imp 10516 89
imp 10511 10517
imp 10518 89
imp 10519 104
imp 1642 10520
all 10521
* 283 1076
s 10523
= 169 10524
imp 10525 89
all 10526
imp 10527 89
* 1 10524
+ 10529 17
= 1083 10530
imp 10531 89
all 10532
imp 10533 89
imp 10534 89
imp 10528 10535
imp 10536 89
= 7 10524
imp 10538 89
all 10539
imp 10540 89
+ 10529 5
= 1083 10542
imp 10543 89
all 10544
imp 10545 89
imp 10546 89
imp 10541 10547
imp 10548 89
imp 10549 104
imp 10537 10550
all 10551
all 10552
= 1239 462
imp 10554 89
all 10555
imp 10556 89
imp 10557 89
imp 460 10558
imp 10559 89
= 1239 617
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
imp 616 10565
imp 10566 89
imp 10567 104
imp 10560 10568
all 10569
all 10570
all 10571
spec 630 949 1411
spec 10572 690 10573
spec 10553 364 10574
spec 10522 112 10575
spec 10507 1 10576
mp 10481 10577 1411
mp 10462 10578 1411
subst 10469 112 1 10579 1411
intro 10580
* 6 951
s 10582
= 169 10583
imp 10584 89
all 10585
imp 10586 89
* 1 10583
+ 10588 17
= 1002 10589
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
imp 10587 10594
imp 10595 89
subst 4139 364 5 10450 4212
subst 10596 5 364 10597 1411
mp 10462 10581 10598
subst 10449 364 5 10450 10599
mp 9647 1411 10600
intro 10601
mp 10330 10434 10602
intro 10603
dne 10604
intro 10605
intro 10606
gen 10607
gen 10608
mp 10070 10328 10609
intro 10610
intro 10611
mp 10092 1411 1411
intro 10613
intro 10614
mp 10094 1411 10615
intro 10616
dne 10617
mp 10092 10612 10618
intro 10619
mp 10088 1411 1411
intro 10621
intro 10622
mp 10094 1411 10623
intro 10624
dne 10625
mp 10088 10620 10626
intro 10627
mp 10095 10628 1411
mp 10327 1411 10629
intro 10630
gen 10631
mp 10097 10316 10632
intro 10633
dne 10634
mp 10073 1411 10635
intro 10636
gen 10637
mp 10045 10062 10638
intro 10639
dne 10640
mp 10036 1411 10641
intro 10642
gen 10643
mp 9922 10025 10644
intro 10645
dne 10646
intro 10647
= 25 168
imp 10649 89
all 10650
imp 10651 89
imp 186 108
imp 10652 10653
spec 124 193 10247
spec 10654 17 10655
spec 102 1 1411
mp 102 10656 10657
mp 423 10658 1411
mp 264 10648 10659
intro 10660
intro 10661
gen 10662
mp 9946 10024 10663
mp 9925 9933 10664
intro 10665
intro 10666
intro 10667
gen 10668
gen 10669
gen 10670
gen 10671
mp 664 9912 10672
intro 10673
+ 470 5
= 10675 364
imp 10676 89
all 10677
imp 10678 89
imp 10679 89
imp 616 10680
imp 10681 89
+ 470 17
= 10683 364
imp 10684 89
all 10685
imp 10686 89
imp 10687 89
imp 460 10688
imp 10689 89
= 665 10075
imp 10691 89
all 10692
imp 10693 89
* 10075 1
+ 10695 112
= 10696 512
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
imp 10694 10701
imp 10702 89
= 7 10075
imp 10704 89
all 10705
imp 10706 89
+ 10695 5
= 10708 512
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
imp 10707 10713
imp 10714 89
imp 10715 2235
imp 10703 10716
* 1184 1
+ 10718 17
= 10719 519
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
imp 10112 10724
imp 10725 89
+ 10718 5
= 10727 519
imp 10728 89
all 10729
imp 10730 89
imp 10731 89
imp 1188 10732
imp 10733 89
imp 10734 104
imp 10726 10735
all 10736
= 587 690
imp 10738 89
all 10739
imp 10740 89
imp 10741 89
imp 586 10742
imp 10743 89
= 289 690
imp 10745 89
all 10746
imp 10747 89
imp 10748 89
imp 287 10749
imp 10750 89
imp 10751 104
imp 10744 10752
all 10753
all 10754
spec 606 127 1411
spec 10755 302 10756
spec 10737 5 10757
spec 10717 1 10758
+ 10080 5
= 512 10760
imp 10761 89
all 10762
imp 10763 89
imp 10764 89
imp 10707 10765
imp 10766 89
imp 10767 10715
* 514 1
+ 10769 5
= 10770 519
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
imp 518 10775
imp 10776 89
imp 528 10777
all 10778
= 690 318
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
imp 307 10784
imp 10785 89
= 309 690
imp 10787 89
all 10788
imp 10789 89
imp 10790 89
imp 307 10791
imp 10792 89
imp 10786 10793
all 10794
all 10795
spec 611 127 1411
spec 10796 112 10797
spec 10779 17 10798
spec 10768 5 10799
mp 469 10800 1411
mp 10690 10759 10801
spec 10768 1 10799
mp 624 10803 1411
mp 10682 10802 10804
intro 10805
intro 10806
gen 10807
gen 10808
gen 10809
gen 10810
gen 10811
mp 631 10674 10812
intro 10813
mp 307 1411 1411
intro 10815
intro 10816
mp 324 1411 10817
intro 10818
dne 10819
mp 307 1411 10820
mp 322 1411 1411
intro 10822
intro 10823
mp 324 1411 10824
intro 10825
dne 10826
spec 10685 1 1411
* 428 5
+ 10829 17
= 10830 1
= 1 364
refl 127
law 10833
subst 10832 127 318 1411 10834
= 10830 42
= 470 461
spec 66 303 1411
spec 10837 1 10838
refl 309
law 10840
subst 10836 308 317 10839 10841
subst 10831 318 127 10835 10842
mp 310 10828 10843
intro 10844
mp 10687 1411 10845
intro 10846
gen 10847
mp 321 10827 10848
intro 10849
dne 10850
mp 313 10821 10851
intro 10852
intro 10853
gen 10854
gen 10855
gen 10856
gen 10857
mp 612 10814 10858
intro 10859
imp 573 89
all 10861
= 112 17
+ 568 17
= 569 10864
= 6926 6894
= 127 112
imp 10866 10867
= 7824 13
= 364 5
imp 10869 10870
all 10871
spec 46 112 1411
spec 10872 17 10873
spec 10868 568 10874
* 563 17
+ 10876 127
= 10877 1
* 563 1
+ 10879 112
+ 10876 112
= 10880 10881
imp 264 2235
imp 121 10883
spec 214 5 1411
spec 10884 1 10885
= 665 563
imp 10887 89
all 10888
imp 10889 89
= 562 1272
imp 10891 89
all 10892
imp 10893 89
+ 9335 112
= 10895 512
+ 10879 127
= 10897 512
imp 10898 204
imp 10896 10899
imp 10894 10900
= 1198 1519
imp 10902 89
all 10903
imp 10904 89
+ 9501 127
= 10906 519
* 1272 1
+ 10908 364
= 10909 519
imp 10910 204
imp 10907 10911
imp 10905 10912
all 10913
= 1518 1597
imp 10915 89
all 10916
imp 10917 89
+ 9705 364
= 10919 690
* 1519 1
+ 10921 17
= 10922 690
imp 10923 204
imp 10920 10924
imp 10918 10925
all 10926
all 10927
= 562 1676
imp 10929 89
all 10930
imp 10931 89
* 1597 5
+ 10933 112
= 10934 949
* 1597 1
+ 10936 17
= 10937 949
imp 10938 204
imp 10935 10939
imp 10932 10940
all 10941
all 10942
all 10943
= 569 951
= 572 951
imp 10946 204
imp 10945 10947
imp 567 10948
all 10949
all 10950
all 10951
all 10952
spec 581 364 1411
spec 10953 127 10954
spec 10944 17 10955
spec 10928 112 10956
spec 10914 1 10957
spec 10901 5 10958
mp 10890 10959 1411
mp 573 10960 1411
mp 570 10961 1411
mp 108 10886 10962
= 1198 1272
imp 10964 89
all 10965
imp 10966 89
= 10877 512
= 10880 512
imp 10969 264
imp 10968 10970
imp 10967 10971
= 1518 1519
imp 10973 89
all 10974
imp 10975 89
+ 9501 364
= 10977 519
+ 10908 127
= 10979 519
imp 10980 204
imp 10978 10981
imp 10976 10982
all 10983
= 1596 1597
imp 10985 89
all 10986
imp 10987 89
+ 9705 512
= 10989 690
imp 10990 10924
imp 10988 10991
all 10992
all 10993
spec 10944 112 10955
spec 10994 17 10995
spec 10984 5 10996
spec 10972 1 10997
mp 567 10998 1411
mp 570 10999 1411
mp 573 11000 1411
mp 204 10963 11001
subst 2207 5 1 11002 2323
subst 2335 1 5 11003 2438
refl 10864
law 11005
subst 10882 5 1 11004 11006
= 1 10895
refl 572
law 11009
subst 11008 572 364 1411 11010
subst 4176 572 10864 11007 11011
subst 10878 364 10864 11012 1411
mp 10865 10875 11013
mp 10863 1411 11014
intro 11015
gen 11016
mp 10862 1411 11017
intro 11018
dne 11019
mp 37 1411 11020
intro 11021
gen 11022
mp 590 1411 11023
intro 11024
dne 11025
intro 11026
mp 598 1411 1411
intro 11028
intro 11029
mp 600 1411 11030
intro 11031
dne 11032
mp 598 11027 11033
intro 11034
mp 287 1411 1411
intro 11036
intro 11037
mp 600 1411 11038
intro 11039
dne 11040
mp 287 11035 11041
intro 11042
mp 601 11043 1411
intro 11044
mp 591 1411 1411
intro 11046
intro 11047
mp 593 1411 11048
intro 11049
dne 11050
mp 591 11045 11051
intro 11052
mp 586 1411 1411
intro 11054
intro 11055
mp 593 1411 11056
intro 11057
dne 11058
mp 586 11053 11059
intro 11060
mp 594 11061 1411
intro 11062
intro 11063
gen 11064
gen 11065
gen 11066
gen 11067
mp 607 10860 11068
intro 11069
s 10877
+ 11071 1
= 11072 10877
imp 11073 89
all 11074
imp 11075 89
spec 181 569 1411
+ 10895 1
= 11078 10877
imp 11079 89
all 11080
imp 11081 89
= 11072 10895
imp 11083 89
all 11084
imp 11085 89
* 1272 112
+ 11087 364
s 11088
+ 11089 1
* 1272 17
+ 11091 127
= 11090 11092
imp 11093 89
all 11094
imp 11095 89
+ 11092 1
= 11097 5
imp 11098 89
all 11099
imp 11100 89
= 11090 5
imp 11102 89
all 11103
imp 11104 89
imp 11101 11105
imp 11096 11106
* 1519 127
+ 11108 512
s 11109
+ 11110 1
= 11111 17
imp 11112 89
all 11113
imp 11114 89
= 11111 5
imp 11116 89
all 11117
imp 11118 89
imp 108 11119
imp 11115 11120
all 11121
s 569
spec 125 11123 1411
spec 11122 572 11124
spec 11107 569 11125
+ 10876 563
+ 11127 1
= 11128 10895
imp 11129 89
all 11130
imp 11131 89
= 11072 11127
imp 11133 89
all 11134
imp 11135 89
+ 11087 1272
= 11090 11137
imp 11138 89
all 11139
imp 11140 89
+ 11137 1
= 11142 5
imp 11143 89
all 11144
imp 11145 89
imp 11146 11105
imp 11141 11147
+ 568 561
spec 11122 11149 11124
spec 11148 572 11150
+ 10876 561
+ 11152 1
= 11153 11127
imp 11154 89
all 11155
imp 11156 89
= 11072 11152
imp 11158 89
all 11159
imp 11160 89
+ 11087 563
= 11090 11162
imp 11163 89
all 11164
imp 11165 89
+ 11162 1
= 11167 5
imp 11168 89
all 11169
imp 11170 89
imp 11171 11105
imp 11166 11172
+ 568 283
spec 11122 11174 11124
spec 11173 11149 11175
= 11123 11174
= 11071 1
imp 11178 11105
spec 110 11123 1411
spec 11179 11174 11180
= 1 11152
addS 568 112
law 11183
refl 11174
law 11185
subst 11182 11174 11123 11184 11186
mp 11177 11181 11187
mp 11161 11176 11188
+ 10876 1
= 11190 10876
imp 11191 89
all 11192
imp 11193 89
+ 11087 1
= 11195 11087
imp 11196 89
all 11197
imp 11198 89
= 1198 5
imp 11200 89
all 11201
imp 11202 89
+ 11087 5
= 11167 11204
imp 11205 89
all 11206
imp 11207 89
imp 11203 11208
imp 11199 11209
+ 11108 1
= 11211 11108
imp 11212 89
all 11213
imp 11214 89
+ 11108 17
+ 11216 1
+ 11108 5
= 11217 11218
imp 11219 89
all 11220
imp 11221 89
imp 108 11222
imp 11215 11223
all 11224
* 1597 364
+ 11226 1
= 11227 112
imp 11228 89
all 11229
imp 11230 89
+ 11226 17
+ 11232 1
= 11233 135
imp 11234 89
all 11235
imp 11236 89
imp 108 11237
imp 11231 11238
all 11239
all 11240
spec 144 568 1411
spec 11241 568 11242
spec 11225 283 11243
spec 11210 561 11244
spec 92 568 1411
mp 11194 11245 11246
mp 567 11247 1411
mp 11157 11189 11248
mp 11136 11151 11249
+ 9335 1
= 11251 10895
imp 11252 89
all 11253
imp 11254 89
= 11128 9335
imp 11256 89
all 11257
imp 11258 89
= 11142 11091
imp 11260 89
all 11261
imp 11262 89
+ 11091 1
= 11264 5
imp 11265 89
all 11266
imp 11267 89
imp 11268 11146
imp 11263 11269
+ 11108 1519
+ 11271 1
= 11272 17
imp 11273 89
all 11274
imp 11275 89
= 11272 5
imp 11277 89
all 11278
imp 11279 89
imp 108 11280
imp 11276 11281
all 11282
spec 125 11149 1411
spec 11283 571 11284
spec 11270 572 11285
* 563 168
+ 11287 1
= 11288 9335
imp 11289 89
all 11290
imp 11291 89
= 11128 11287
imp 11293 89
all 11294
imp 11295 89
* 1272 283
= 11142 11297
imp 11298 89
all 11299
imp 11300 89
+ 11297 1
= 11302 5
imp 11303 89
all 11304
imp 11305 89
imp 11306 11146
imp 11301 11307
* 561 6
spec 11283 11309 11284
spec 11308 571 11310
= 11149 11309
= 11127 1
imp 11313 11146
spec 110 11149 1411
spec 11314 11309 11315
= 1 11287
mulS 561 5
law 11318
refl 11309
law 11320
subst 11317 11309 11149 11319 11321
mp 11312 11316 11322
mp 11296 11311 11323
= 1198 563
imp 11325 89
all 11326
imp 11327 89
= 1518 1272
imp 11329 89
all 11330
imp 11331 89
= 11302 9501
imp 11333 89
all 11334
imp 11335 89
imp 9994 11336
imp 11332 11337
= 1596 1519
imp 11339 89
all 11340
imp 11341 89
* 1519 17
+ 11343 1
= 11344 9705
imp 11345 89
all 11346
imp 11347 89
imp 108 11348
imp 11342 11349
all 11350
= 3860 112
imp 11352 89
all 11353
imp 11354 89
* 1597 17
+ 11356 1
= 11357 148
imp 11358 89
all 11359
imp 11360 89
imp 108 11361
imp 11355 11362
all 11363
all 11364
spec 157 561 1411
spec 11365 561 11366
spec 11351 6 11367
spec 11338 1 11368
spec 92 561 1411
mp 11328 11369 11370
mp 186 11371 1411
mp 11292 11324 11372
mp 11259 11286 11373
= 572 572
spec 11253 17 1411
mp 11375 11376 11010
intro 11377
mp 11255 11374 11378
mp 11132 11250 11379
mp 11086 11126 11380
= 572 569
= 10895 1
imp 11383 11101
spec 110 572 1411
spec 11384 569 11385
= 1 10877
refl 569
law 11388
subst 11387 569 364 1411 11389
subst 11383 364 569 11390 1411
mp 11382 11386 11391
mp 11082 11381 11392
mp 11076 11077 11393
intro 11394
imp 204 89
spec 559 1 1411
spec 558 5 11397
mp 11396 11398 1411
mp 186 11395 11399
intro 11400
dne 11401
intro 11402
intro 11403
intro 11404
gen 11405
gen 11406
gen 11407
gen 11408
gen 11409
gen 11410
mp 582 11070 11411
intro 11412
imp 2335 89
spec 210 1 1411
spec 209 5 11415
imp 272 264
spec 206 5 1411
spec 11417 1 11418
mp 200 11419 1411
mp 204 11416 11420
imp 2235 121
spec 110 5 1411
spec 11422 1 11423
subst 2335 1 5 1411 2438
mp 104 11424 11425
mp 108 1411 11426
intro 11427
mp 11414 11421 11428
intro 11429
gen 11430
gen 11431
mp 560 11413 11432
intro 11433
+ 5 317
= 11435 127
spec 10242 317 1411
* 5 428
+ 17 11438
= 11439 1
= 25 42
spec 15 5 1411
spec 11441 317 11442
subst 11440 318 127 10835 11443
mp 11436 11437 11444
intro 11445
mp 10244 1411 11446
intro 11447
gen 11448
mp 321 10827 11449
intro 11450
dne 11451
intro 11452
gen 11453
gen 11454
gen 11455
gen 11456
mp 557 11434 11457
intro 11458
= 7 127
imp 11460 89
all 11461
imp 11462 89
* 6 364
s 11464
* 11465 1
* 10075 17
s 11467
= 11466 11468
imp 11469 89
all 11470
imp 11471 89
imp 11463 11472
all 11473
imp 11474 89
all 11475
imp 204 368
imp 229 11477
all 11478
* 6 512
s 11480
* 11481 1
* 9767 17
s 11483
= 11482 11484
imp 11485 89
all 11486
imp 11487 89
imp 423 11488
all 11489
imp 11490 89
all 11491
imp 11492 89
imp 11479 11493
imp 359 11494
spec 442 17 1411
spec 11495 5 11496
mp 493 11497 1411
mp 500 11498 1411
+ 10080 112
= 5 11500
imp 11501 89
all 11502
imp 11503 89
imp 11504 89
imp 10694 11505
imp 11506 89
imp 699 9647
imp 683 11508
all 11509
all 11510
imp 11511 89
imp 11507 11512
imp 11513 89
imp 11514 89
all 11515
imp 11516 89
s 10829
* 427 364
+ 11519 17
* 11518 11520
+ 364 11521
= 11522 462
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
imp 460 11527
imp 11528 89
* 1184 112
s 11530
* 1183 519
+ 11532 127
* 11531 11533
+ 519 11534
= 11535 521
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
imp 518 11540
imp 11541 89
imp 528 11542
imp 511 11543
all 11544
all 11545
imp 11546 89
imp 11529 11547
imp 11548 89
s 308
* 302 127
+ 11551 5
* 11550 11552
+ 127 11553
spec 11515 11554 1411
= 25 427
imp 11556 89
all 11557
imp 11558 89
imp 121 10425
spec 175 5 1411
spec 11560 302 11561
= 128 427
imp 11563 89
all 11564
imp 11565 89
= 25 127
imp 11567 89
all 11568
imp 11569 89
= 113 364
imp 11571 89
all 11572
imp 11573 89
imp 9391 121
imp 11574 11575
= 128 17
imp 11577 89
all 11578
imp 11579 89
imp 108 635
imp 11580 11581
all 11582
spec 125 5 1411
spec 11583 112 11584
spec 11576 302 11585
mp 11570 11586 1411
* 51 127
+ 11588 1
= 11589 427
imp 11590 89
all 11591
imp 11592 89
= 128 11588
imp 11594 89
all 11595
imp 11596 89
* 51 364
= 1755 11598
imp 11599 89
all 11600
imp 11601 89
+ 11598 1
= 11603 5
imp 11604 89
all 11605
imp 11606 89
imp 11607 9391
imp 11602 11608
= 8016 17
imp 11610 89
all 11611
imp 11612 89
imp 108 9402
imp 11613 11614
all 11615
* 51 112
spec 125 112 1411
spec 11616 11617 11618
spec 11609 302 11619
= 112 11617
imp 1965 9391
spec 110 112 1411
spec 11622 11617 11623
= 1 11588
spec 56 112 1411
refl 11617
law 11627
subst 11625 11617 112 11626 11628
mp 11621 11624 11629
mp 11597 11620 11630
= 128 127
imp 11632 89
all 11633
imp 11634 89
= 216 283
imp 11636 89
all 11637
imp 11638 89
= 216 561
imp 11640 89
all 11641
imp 11642 89
= 11603 568
imp 11644 89
all 11645
imp 11646 89
imp 9391 11647
imp 11643 11648
= 216 563
imp 11650 89
all 11651
imp 11652 89
* 51 17
+ 11654 1
= 11655 9335
imp 11656 89
all 11657
imp 11658 89
imp 108 11659
imp 11653 11660
all 11661
= 11655 148
imp 11663 89
all 11664
imp 11665 89
imp 108 11666
imp 493 11667
all 11668
all 11669
spec 157 51 1411
spec 11670 168 11671
spec 11662 112 11672
spec 11649 112 11673
spec 220 17 1411
mp 11639 11674 11675
spec 92 112 1411
mp 11635 11676 11677
mp 11593 11631 11678
mp 11566 11587 11679
mp 11559 11562 11680
mp 460 1411 11681
* 1 11552
+ 11683 127
* 11684 303
+ 11685 5
= 11554 11686
spec 11524 11684 1411
s 470
* 11689 11520
+ 364 11690
* 1 11520
+ 11692 364
* 11693 428
+ 11694 17
= 11691 11695
s 10695
* 10074 512
+ 11698 5
* 11697 11699
+ 512 11700
* 1 11699
+ 11702 512
* 11703 10075
+ 11704 5
= 11701 11705
all 11706
s 10718
* 1183 17
+ 11709 5
* 11708 11710
+ 17 11711
* 1 11710
+ 11713 17
* 11714 1184
+ 11715 5
= 11712 11716
all 11717
all 11718
spec 455 302 1411
spec 11719 127 11720
spec 11707 5 11721
spec 11696 1 11722
mp 11687 11688 11723
intro 11724
mp 11526 11682 11725
intro 11726
mp 11529 1411 11727
= 10769 11534
imp 11729 89
all 11730
imp 11731 89
= 690 10166
imp 11733 89
all 11734
imp 11735 89
imp 11736 89
imp 10164 11737
imp 11738 89
* 10160 1
= 11740 5
imp 11741 89
all 11742
imp 11743 89
+ 690 5
= 11745 10166
imp 11746 89
all 11747
imp 11748 89
imp 11749 89
imp 10164 11750
imp 11751 89
imp 11744 11752
imp 11739 11753
+ 11698 112
* 11468 11755
* 561 690
s 11757
= 169 11758
imp 11759 89
all 11760
imp 11761 89
* 1 11758
+ 11763 17
= 949 11764
imp 11765 89
all 11766
imp 11767 89
imp 11768 89
imp 11762 11769
imp 11770 89
* 11758 1
= 11772 5
imp 11773 89
all 11774
imp 11775 89
+ 949 5
= 11777 11764
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
imp 11762 11782
imp 11783 89
imp 11776 11784
imp 11771 11785
all 11786
= 169 9804
imp 11788 89
all 11789
imp 11790 89
+ 9809 17
= 951 11792
imp 11793 89
all 11794
imp 11795 89
imp 11796 89
imp 11791 11797
imp 11798 89
* 9804 1
= 11800 5
imp 11801 89
all 11802
imp 11803 89
+ 951 5
= 11805 11792
imp 11806 89
all 11807
imp 11808 89
imp 11809 89
imp 11791 11810
imp 11811 89
imp 11804 11812
imp 11799 11813
all 11814
all 11815
= 1002 462
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
imp 460 11821
imp 11822 89
+ 1002 5
= 11824 462
imp 11825 89
all 11826
imp 11827 89
imp 11828 89
imp 460 11829
imp 11830 89
imp 474 11831
imp 11823 11832
all 11833
all 11834
all 11835
spec 488 512 1411
spec 11836 364 11837
spec 11816 5 11838
spec 11787 1 11839
spec 11754 11756 11840
mp 528 11841 1411
= 10769 11531
imp 11843 89
all 11844
imp 11845 89
* 1488 127
s 11847
= 11740 11848
imp 11849 89
all 11850
imp 11851 89
* 11848 5
= 11740 11853
imp 11854 89
all 11855
imp 11856 89
imp 11852 11857
= 11772 17
imp 11859 89
all 11860
imp 11861 89
= 11772 69
imp 11863 89
all 11864
imp 11865 89
imp 11862 11866
all 11867
spec 249 11465 1411
spec 11868 11468 11869
spec 11858 11755 11870
* 6 519
s 11872
* 11873 1
= 11874 11848
imp 11875 89
all 11876
imp 11877 89
imp 1775 11878
spec 11879 5 1411
mp 511 11880 1411
mp 11846 11871 11881
mp 11732 11842 11882
intro 11883
intro 11884
gen 11885
gen 11886
mp 11546 11728 11887
intro 11888
mp 11549 11555 11889
intro 11890
mp 11517 1411 11891
intro 11892
gen 11893
mp 11476 11499 11894
intro 11895
dne 11896
intro 11897
intro 11898
intro 11899
gen 11900
gen 11901
gen 11902
gen 11903
mp 552 11459 11904
intro 11905
mp 460 1411 1411
intro 11907
intro 11908
mp 468 1411 11909
intro 11910
dne 11911
mp 460 1411 11912
mp 466 1411 1411
intro 11914
intro 11915
mp 468 1411 11916
intro 11917
dne 11918
= 1502 11500
imp 11920 89
all 11921
imp 11922 89
= 10695 17
imp 11924 89
all 11925
+ 1189 127
= 4704 11927
imp 11928 89
all 11929
imp 11930 89
* 8 10075
+ 11932 112
= 1502 11933
spec 11929 8 1411
* 18 1184
+ 11936 127
= 6894 11937
* 5 10075
+ 11939 112
subst 3998 512 11940 1411 4123
* 17 1184
+ 11942 127
+ 11943 1
= 11944 11937
* 1184 5
= 1 11946
refl 10695
law 11948
subst 11947 10695 17 1411 11949
subst 2068 17 10695 11950 2196
+ 11943 11946
= 11952 1
* 1 6324
* 5 6324
+ 5023 112
+ 11955 11956
+ 5 11957
+ 6257 11958
+ 11954 11959
+ 1 11960
= 1 11937
= 11937 1
+ 11955 5023
+ 5 11964
+ 6257 11965
+ 11954 11966
+ 1 11967
+ 11968 112
* 5 6794
* 17 6794
+ 11971 5024
+ 17 11972
+ 5285 11973
+ 11970 11974
+ 5 11975
+ 11976 127
= 11977 1
+ 11967 112
+ 1 11979
+ 11975 127
+ 5 11981
= 11982 8
= 11981 1
+ 11966 112
+ 11954 11985
+ 11974 127
+ 11970 11987
+ 11970 1
= 11988 11989
= 11987 1
+ 11965 112
+ 6257 11992
+ 11973 127
+ 5285 11994
= 11995 7025
= 11994 1
+ 11964 112
+ 5 11998
+ 11972 127
+ 17 12000
= 12001 25
+ 11972 1
+ 11971 5065
= 12003 12004
* 512 519
* 112 12006
+ 12007 5
+ 12008 1
+ 12007 8
= 12009 12010
all 12011
spec 23 11955 1411
spec 12012 5023 12013
spec 12005 112 12014
refl 11999
law 12016
subst 12002 11998 11957 12015 12017
+ 11973 1
+ 17 12003
= 12019 12020
spec 8032 11964 8033
spec 12021 112 12022
subst 11997 11999 11958 12018 12023
refl 11993
law 12025
subst 11996 11992 11958 12024 12026
+ 11974 1
+ 5285 12019
= 12028 12029
spec 7157 11965 7158
spec 12030 112 12031
subst 11991 11993 11959 12027 12032
refl 11986
law 12034
subst 11990 11985 11959 12033 12035
+ 11975 1
+ 11970 12028
= 12037 12038
* 17 12006
+ 12040 5
+ 12041 1
+ 12040 8
= 12042 12043
all 12044
spec 23 11954 1411
spec 12045 11966 12046
spec 12039 112 12047
subst 11984 11986 11960 12036 12048
refl 11980
law 12050
subst 11983 11979 11960 12049 12051
+ 11976 1
+ 5 12037
= 12053 12054
spec 22 11967 5400
spec 12055 112 12056
subst 11978 11980 11961 12052 12057
= 11937 6926
= 11936 1
+ 6324 364
+ 51 12061
* 13 12062
+ 6794 512
+ 51 12064
* 6940 12065
= 12066 1
+ 11954 6257
+ 1 12068
+ 12069 11965
+ 11970 5285
+ 5 12071
+ 12072 11973
= 12073 1
+ 12068 11965
+ 1 12075
+ 12071 11973
+ 5 12077
= 12078 8
+ 12071 1
+ 11970 7025
= 12080 12081
spec 12045 6257 12046
spec 12082 11965 12083
refl 12076
law 12085
subst 12079 12075 11967 12084 12086
+ 12072 1
+ 5 12080
= 12088 12089
spec 22 12068 5400
spec 12090 11965 12091
subst 12074 12076 11968 12087 12092
* 1 12062
* 5 12062
+ 12094 12095
* 5 12065
* 17 12065
+ 12097 12098
= 12099 1
+ 12069 12095
+ 12072 12098
= 12102 12088
= 12098 1
* 5 51
* 5 12061
+ 12105 12106
* 17 51
* 17 12064
+ 12108 12109
= 12110 1
+ 5 12106
+ 17 12109
= 12113 25
* 17 6796
+ 11971 70
= 12115 12116
* 112 8
+ 148 238
= 12118 12119
all 12120
spec 74 5 1411
spec 12121 6324 12122
spec 12117 364 12123
refl 12112
law 12125
subst 12114 12106 11964 12124 12126
+ 1 12109
= 12110 12128
spec 53 5 1411
refl 12107
law 12131
subst 12129 12105 5 12130 12132
subst 12111 12112 11965 12127 12133
* 17 216
+ 12108 70
= 12135 12136
spec 12121 51 12122
spec 12137 12061 12138
subst 12104 12107 11965 12134 12139
refl 12101
law 12141
subst 12103 12095 11965 12140 12142
+ 1 12098
= 12099 12144
= 12097 1
* 1 12061
+ 52 12147
* 5 12064
+ 12105 12149
= 12150 1
+ 1 12147
+ 5 12149
= 12153 8
* 5 6796
+ 11970 59
= 12155 12156
spec 74 1 1411
spec 73 6324 12158
spec 12157 364 12159
refl 12152
law 12161
subst 12154 12147 12068 12160 12162
+ 1 12149
= 12150 12164
spec 53 1 1411
refl 12148
law 12167
subst 12165 52 1 12166 12168
subst 12151 12152 12069 12163 12169
* 5 216
+ 12105 59
= 12171 12172
spec 73 51 12158
spec 12173 12061 12174
subst 12146 12148 12069 12170 12175
refl 12096
law 12177
subst 12145 12094 12069 12176 12178
subst 12100 12101 12070 12143 12179
* 6940 1
+ 59 70
= 12181 12182
spec 80 1 1411
spec 79 5 12184
spec 12183 12062 12185
subst 12067 12096 12070 12180 12186
subst 12067 12070 11968 12093 12187
* 13 10075
* 6940 1184
= 12190 12181
= 1184 1
+ 12061 51
+ 12064 51
= 12194 1
+ 51 364
+ 6324 12196
+ 6794 216
+ 51 6796
= 12198 12199
+ 12006 8
+ 12006 1
+ 5 12202
= 12201 12203
all 12204
spec 34 6324 1411
spec 12205 51 12206
spec 12200 364 12207
+ 364 51
+ 6324 12209
+ 512 51
+ 6794 12211
= 12212 6796
spec 8164 51 8165
refl 12210
law 12215
subst 12213 12209 12196 12214 12216
+ 12064 1
+ 6794 8016
= 12218 12219
+ 12006 5
+ 12221 1
= 12222 12201
all 12223
spec 23 6324 1411
spec 12224 364 12225
spec 12220 51 12226
subst 12195 12210 12197 12217 12227
subst 12195 12197 12062 12208 12228
s 12061
= 1 12194
+ 12061 0
s 12232
+ 12064 0
s 12234
= 12235 193
add0 12061
law 12237
refl 12233
law 12239
subst 12236 12232 12061 12238 12240
addS 12061 0
law 12242
subst 12195 12233 12230 12241 12243
refl 12193
law 12245
subst 12231 12193 12230 12244 12246
= 1184 193
= 1183 1
+ 51 127
* 12250 364
* 12196 512
= 12252 1
+ 364 6324
spec 8164 6324 8165
+ 11598 6324
+ 1123 6794
+ 1 6794
= 12257 12258
spec 56 364 1411
refl 12256
law 12261
subst 12259 11598 364 12260 12262
* 12196 1
+ 55 730
= 12264 12265
+ 51 5
* 12267 1
+ 55 59
= 12268 12269
all 12270
spec 80 51 1411
spec 12271 127 12272
spec 12266 364 12273
subst 12253 12256 12254 12263 12274
subst 12253 12254 12061 12255 12275
= 1183 5174
= 563 1
+ 127 51
spec 7825 51 7826
= 1 12209
= 12209 1
+ 127 0
s 12283
+ 364 0
s 12285
= 12286 193
add0 127
law 12288
refl 12284
law 12290
subst 12287 12283 127 12289 12291
addS 127 0
law 12293
subst 12282 12284 561 12292 12294
refl 12279
law 12296
subst 12281 12279 561 12295 12297
subst 12278 12279 12250 12280 12298
refl 10074
law 12300
subst 12277 561 12250 12299 12301
subst 12249 12251 12061 12276 12302
refl 10075
law 12304
subst 12248 10074 12061 12303 12305
subst 12192 12230 12193 12247 12306
subst 12192 12193 12062 12229 12307
refl 12189
law 12309
subst 12191 10075 12062 12308 12310
= 11936 1189
spec 11441 1 11442
refl 11932
law 12314
subst 12312 8 13 12313 12315
subst 12060 12189 12063 12311 12316
subst 12060 12063 11968 12188 12317
refl 11933
law 12319
subst 12059 11932 11968 12318 12320
subst 11963 11969 11961 12058 12321
subst 11962 11933 11961 12322 12320
+ 11958 12069
+ 5024 127
+ 11971 12325
+ 17 12326
+ 12327 12072
= 12328 1
+ 6257 11957
+ 11954 12330
+ 1 12331
+ 5 12332
+ 5285 12326
+ 11970 12334
+ 5 12335
+ 17 12336
= 12337 1
+ 5 12331
+ 1 12339
+ 17 12335
+ 5 12341
= 12342 8
= 12341 1
+ 5 12330
+ 11954 12345
+ 17 12334
+ 11970 12347
= 12348 11989
+ 17 7025
+ 5285 25
= 12350 12351
all 8211
spec 34 5 1411
spec 12353 6257 12354
spec 12352 11957 12355
refl 12346
law 12357
subst 12349 12345 11959 12356 12358
+ 17 11989
+ 11970 25
= 12360 12361
spec 12353 11954 12354
spec 12362 12330 12363
subst 12344 12346 11960 12359 12364
refl 12340
law 12366
subst 12343 12339 11960 12365 12367
spec 12353 1 12354
spec 32 12331 12369
subst 12338 12340 11961 12368 12370
+ 11957 12069
+ 5 12372
+ 12326 12072
+ 17 12374
= 12375 25
= 12374 1
+ 6257 11956
+ 11954 12378
+ 1 12379
+ 11955 12380
+ 5285 12325
+ 11970 12382
+ 5 12383
+ 11971 12384
= 12385 1
+ 11955 12379
+ 1 12387
+ 11971 12383
+ 5 12389
= 12390 8
= 12389 1
+ 11955 12378
+ 11954 12393
+ 11971 12382
+ 11970 12395
= 12396 11989
+ 11971 7025
+ 11971 1
+ 5285 12399
= 12398 12400
+ 12007 1
+ 5 12402
= 12010 12403
all 12404
spec 34 11955 1411
spec 12405 6257 12406
spec 12401 11956 12407
refl 12394
law 12409
subst 12397 12393 12330 12408 12410
+ 11971 11989
+ 11970 12399
= 12412 12413
spec 12405 11954 12406
spec 12414 12378 12415
subst 12392 12394 12331 12411 12416
refl 12388
law 12418
subst 12391 12387 12331 12417 12419
+ 11971 8
+ 5 12399
= 12421 12422
spec 12405 1 12406
spec 12423 12379 12424
subst 12386 12388 12332 12420 12425
+ 11956 12069
+ 11955 12427
+ 12325 12072
+ 11971 12429
= 12430 12399
= 12429 1
+ 11954 7703
+ 1 12433
+ 5023 12434
+ 11970 7705
+ 5 12436
+ 5024 12437
= 12438 1
+ 5023 12433
+ 1 12440
+ 5024 12436
+ 5 12442
= 12443 8
= 12442 1
+ 5023 7703
+ 11954 12446
+ 5024 7705
+ 11970 12448
= 12449 11989
+ 5024 7025
+ 5285 5065
= 12451 12452
spec 6866 6257 6867
spec 12453 112 12454
refl 12447
law 12456
subst 12450 12446 12378 12455 12457
+ 5024 11989
+ 11970 5065
= 12459 12460
spec 6866 11954 6867
spec 12461 7703 12462
subst 12445 12447 12379 12458 12463
refl 12441
law 12465
subst 12444 12440 12379 12464 12466
+ 5024 8
+ 5 5065
= 12468 12469
spec 6866 1 6867
spec 12470 12433 12471
subst 12439 12441 12380 12467 12472
+ 112 12069
+ 5023 12474
+ 127 12072
+ 5024 12476
= 12477 5065
= 12476 1
+ 112 12068
+ 1 12480
+ 127 12071
+ 5 12482
= 12483 8
= 12482 1
+ 11954 7756
+ 11970 8589
= 12487 11989
refl 12486
law 12489
subst 12488 7756 7703 7757 12490
+ 127 11989
+ 11970 128
= 12492 12493
spec 8074 11954 8075
spec 12494 6257 12495
subst 12485 12486 12433 12491 12496
refl 12481
law 12498
subst 12484 12480 12433 12497 12499
spec 8074 1 8075
spec 8214 12068 12501
subst 12479 12481 12434 12500 12502
refl 12475
law 12504
subst 12478 12474 12434 12503 12505
+ 12325 1
+ 5024 128
= 12507 12508
spec 6884 112 6885
spec 12509 12069 12510
subst 12432 12475 12435 12506 12511
subst 12432 12435 12380 12473 12512
refl 12428
law 12514
subst 12431 12427 12380 12513 12515
+ 12326 1
+ 11971 12507
= 12517 12518
spec 12012 11956 12013
spec 12519 12069 12520
subst 12377 12428 12381 12516 12521
subst 12377 12381 12332 12426 12522
refl 12373
law 12524
subst 12376 12372 12332 12523 12525
+ 12327 1
+ 17 12517
= 12527 12528
spec 8032 11957 8033
spec 12529 12069 12530
subst 12329 12373 12333 12526 12531
subst 12329 12333 11961 12371 12532
+ 11958 10695
+ 12327 11946
= 12535 12527
= 11946 1
* 12062 1
* 12065 5
= 12539 1
* 12061 1
+ 55 12541
* 51 5
* 12064 5
+ 12543 12544
= 12545 1
+ 1 12541
+ 5 12544
= 12548 8
= 12544 1
* 6324 1
+ 12551 730
* 6794 5
+ 12553 797
= 12554 1
+ 11954 730
+ 11970 797
= 12557 11989
refl 12556
law 12559
subst 12558 730 6257 7100 12560
= 12554 7104
= 12553 1
* 127 6257
* 364 5285
= 12565 1
* 6734 364
* 5023 1
* 5 730
= 12568 12569
spec 85 127 7665
spec 12570 364 12571
* 896 364
* 728 512
= 12574 5174
refl 12573
law 12576
subst 12575 896 6734 6830 12577
= 1 12574
* 728 1
* 364 59
= 12580 12581
all 7678
spec 86 127 1411
spec 12583 1 12584
spec 12582 364 12585
subst 12579 12573 12564 12586 12577
subst 12566 12573 12567 12578 12587
subst 12566 12567 11954 12572 12588
* 127 730
* 364 797
= 12591 730
refl 12590
law 12593
subst 12592 730 6257 7100 12594
* 6794 1
* 364 799
= 12596 12597
spec 12583 364 12584
spec 12598 1 12599
subst 12563 12590 12564 12595 12600
subst 12563 12564 11954 12589 12601
refl 12552
law 12603
subst 12562 12551 11954 12602 12604
subst 12555 12556 12068 12561 12605
* 12064 1
+ 12596 799
= 12607 12608
* 12221 1
* 12006 1
+ 12611 59
= 12610 12612
all 12613
spec 80 6324 1411
spec 12614 364 12615
spec 12609 1 12616
subst 12550 12552 12068 12606 12617
refl 12547
law 12619
subst 12549 12541 12068 12618 12620
+ 1 12544
= 12545 12622
spec 56 1 1411
refl 12542
law 12625
subst 12623 55 1 12624 12626
subst 12546 12547 12069 12621 12627
* 12065 1
+ 55 12607
= 12629 12630
spec 12271 12061 12272
spec 12631 1 12632
subst 12540 12542 12069 12628 12633
= 11946 64
subst 12635 10075 12062 12308 11949
subst 12537 12538 12069 12634 12636
refl 12534
law 12638
subst 12536 10695 12069 12637 12639
+ 1 11946
= 11952 12641
= 11943 1
= 11943 6926
= 11942 1
= 11942 70
refl 11939
law 12647
subst 12646 10075 12062 12308 12648
subst 12645 12095 11965 12140 12649
refl 11940
law 12651
subst 12644 11939 11965 12650 12652
subst 12643 11992 11958 12024 12653
+ 11940 10695
refl 12655
law 12656
subst 12642 11940 11958 12654 12657
subst 11953 12534 12324 12640 12658
subst 11953 12324 11961 12533 12659
subst 11953 11961 11933 12323 12660
subst 11945 10695 17 11951 12661
subst 11938 11940 512 11941 12662
mp 11934 11935 12663
intro 12664
mp 11931 1411 12665
intro 12666
gen 12667
mp 11926 1411 12668
intro 12669
dne 12670
mp 11923 1411 12671
intro 12672
gen 12673
mp 465 11919 12674
intro 12675
dne 12676
mp 479 11913 12677
intro 12678
intro 12679
intro 12680
gen 12681
gen 12682
gen 12683
gen 12684
gen 12685
mp 489 11906 12686
intro 12687
+ 6062 17
* 666 12689
+ 112 12690
= 12691 1
* 1 7652
* 1 880
* 112 112
* 17 12695
* 1 12696
+ 17 880
+ 5 12698
+ 12697 12699
+ 12694 12700
+ 12693 12701
+ 64 12702
* 5 12689
+ 12704 112
* 12705 561
+ 12706 17
= 1 12707
= 12707 1
+ 12697 12698
+ 12694 12710
+ 12693 12711
+ 64 12712
+ 12713 5
* 5 878
* 5 6320
* 127 127
* 112 12717
* 5 12718
+ 112 6320
+ 12719 12720
+ 12716 12721
+ 12715 12722
+ 7788 12723
+ 12724 17
= 12725 1
+ 12712 5
+ 64 12727
+ 12723 17
+ 7788 12729
+ 7788 1
= 12730 12731
= 12729 1
+ 12711 5
+ 12693 12734
+ 12722 17
+ 12715 12736
+ 12715 1
= 12737 12738
= 12736 1
+ 12710 5
+ 12694 12741
+ 12721 17
+ 12716 12743
+ 12716 1
= 12744 12745
= 12743 1
+ 12698 5
+ 12697 12748
+ 12720 17
+ 12719 12750
+ 12719 1
= 12751 12752
= 12750 1
+ 5 880
+ 17 12755
+ 112 25
+ 17 113
= 12757 12758
spec 8215 5 8216
spec 12759 880 12760
+ 880 5
+ 17 12762
+ 6320 17
+ 112 12764
= 12765 113
spec 7645 5 7646
refl 12763
law 12768
subst 12766 12762 12755 12767 12769
+ 12720 1
+ 112 7643
= 12771 12772
spec 8241 880 8242
spec 12773 5 12774
subst 12754 12763 12756 12770 12775
subst 12754 12756 12699 12761 12776
refl 12749
law 12778
subst 12753 12748 12699 12777 12779
+ 12721 1
+ 12719 12771
= 12781 12782
* 364 364
* 127 12784
* 17 12785
+ 12786 5
+ 12787 1
+ 12786 8
= 12788 12789
all 12790
spec 23 12697 1411
spec 12791 12698 12792
spec 12783 5 12793
subst 12747 12749 12700 12780 12794
refl 12742
law 12796
subst 12746 12741 12700 12795 12797
+ 12722 1
+ 12716 12781
= 12799 12800
* 17 6324
+ 12802 5
+ 12803 1
+ 12802 8
= 12804 12805
all 12806
spec 23 12694 1411
spec 12807 12710 12808
spec 12801 5 12809
subst 12740 12742 12701 12798 12810
refl 12735
law 12812
subst 12739 12734 12701 12811 12813
+ 12723 1
+ 12715 12799
= 12815 12816
* 17 6172
+ 12818 5
+ 12819 1
+ 12818 8
= 12820 12821
all 12822
spec 23 12693 1411
spec 12823 12711 12824
spec 12817 5 12825
subst 12733 12735 12702 12814 12826
refl 12728
law 12828
subst 12732 12727 12702 12827 12829
+ 12724 1
+ 7788 12815
= 12831 12832
+ 12762 1
+ 880 8
= 12834 12835
all 12836
spec 23 64 1411
spec 12837 12712 12838
spec 12833 5 12839
subst 12726 12728 12703 12830 12840
= 12707 42
= 12706 1
+ 12694 17
+ 64 12844
+ 51 112
* 12845 12846
+ 12716 112
+ 7788 12848
* 12849 12250
= 12850 1
+ 64 12693
+ 12852 12711
+ 7788 12715
+ 12854 1
+ 7788 12738
= 12855 12856
spec 12837 12693 12838
spec 12857 12711 12858
* 64 12846
* 12844 12846
+ 12860 12861
* 7788 12250
* 12848 12250
+ 12863 12864
= 12865 1
+ 12852 12861
+ 12854 12864
= 12868 12855
= 12864 1
+ 12694 12697
+ 12871 12698
+ 12716 12719
+ 12873 1
+ 12716 12752
= 12874 12875
spec 12807 12697 12808
spec 12876 12698 12877
* 12694 12846
* 17 12846
+ 12879 12880
* 12716 12250
* 112 12250
+ 12882 12883
= 12884 1
+ 12871 12880
+ 12873 12883
= 12887 12874
= 12883 1
+ 12108 880
* 112 51
+ 12891 6320
= 12892 7644
spec 53 17 1411
refl 12890
law 12895
subst 12893 12108 17 12894 12896
* 112 216
+ 12891 238
= 12898 12899
spec 7749 51 7750
spec 12900 112 12901
subst 12889 12890 12698 12897 12902
refl 12886
law 12904
subst 12888 12880 12698 12903 12905
+ 1 12883
= 12884 12907
= 12882 1
* 12694 51
* 12694 112
+ 12910 12911
* 12716 51
* 12716 127
+ 12913 12914
= 12915 1
+ 12694 12911
+ 12716 12914
= 12918 12745
= 12914 1
* 880 112
* 1 12921
* 6320 127
* 5 12923
= 12924 59
* 6320 1
* 112 896
= 12926 12927
spec 7733 112 7734
spec 12928 112 12929
refl 12922
law 12931
subst 12925 12921 12696 12930 12932
* 12716 1
* 5 12926
= 12934 12935
spec 85 880 7665
spec 12936 112 12937
subst 12920 12922 12697 12933 12938
refl 12917
law 12940
subst 12919 12911 12697 12939 12941
+ 1 12914
= 12915 12943
spec 53 12694 1411
refl 12912
law 12946
subst 12944 12910 12694 12945 12947
subst 12916 12917 12871 12942 12948
* 12716 216
+ 12913 12934
= 12950 12951
* 12802 8
* 12802 5
* 12802 1
+ 12954 12955
= 12953 12956
all 12957
spec 74 12694 1411
spec 12958 51 12959
spec 12952 112 12960
subst 12909 12912 12871 12949 12961
refl 12881
law 12963
subst 12908 12879 12871 12962 12964
subst 12885 12886 12872 12906 12965
* 12848 1
+ 12934 238
= 12967 12968
* 12803 1
+ 12955 59
= 12970 12971
all 12972
spec 80 12694 1411
spec 12973 17 12974
spec 12969 12846 12975
subst 12870 12881 12872 12966 12976
subst 12870 12872 12711 12878 12977
refl 12867
law 12979
subst 12869 12861 12711 12978 12980
+ 1 12864
= 12865 12982
= 12863 1
* 64 51
* 64 112
+ 12985 12986
* 7788 51
* 7788 127
+ 12988 12989
= 12990 1
+ 64 12986
+ 7788 12989
= 12993 12731
* 7788 1
* 5 70
= 12995 12996
spec 85 5 7665
spec 12997 112 12998
refl 12992
law 13000
subst 12994 12986 12693 12999 13001
+ 1 12989
= 12990 13003
spec 53 64 1411
refl 12987
law 13006
subst 13004 12985 64 13005 13007
subst 12991 12992 12852 13002 13008
* 7788 216
+ 12988 12995
= 13010 13011
* 880 8
* 880 5
+ 13014 7790
= 13013 13015
all 13016
spec 74 64 1411
spec 13017 51 13018
spec 13012 112 13019
subst 12984 12987 12852 13009 13020
refl 12862
law 13022
subst 12983 12860 12852 13021 13023
subst 12866 12867 12853 12981 13024
* 12849 1
+ 12995 12967
= 13026 13027
* 12762 1
+ 7790 59
= 13029 13030
all 13031
spec 80 64 1411
spec 13032 12844 13033
spec 13028 12846 13034
subst 12851 12862 12853 13025 13035
subst 12851 12853 12713 12859 13036
* 12845 283
* 12849 561
= 13039 13026
= 561 1
+ 112 51
spec 6927 51 6928
= 1 12279
= 12279 1
+ 112 0
s 13046
= 12284 193
add0 112
law 13049
refl 13047
law 13051
subst 13048 13046 112 13050 13052
addS 112 0
law 13054
subst 13045 13047 283 13053 13055
refl 13042
law 13057
subst 13044 13042 283 13056 13058
subst 13041 13042 12846 13043 13059
refl 13038
law 13061
subst 13040 283 12846 13060 13062
* 1 561
= 12706 13064
= 12705 1
+ 64 12694
+ 13067 17
+ 7788 12716
+ 13069 1
+ 7788 12745
= 13070 13071
spec 12837 12694 12838
spec 13072 17 13073
= 12705 6894
= 12704 1
* 1 12755
* 5 25
+ 7788 59
= 13078 13079
spec 73 5 12158
spec 13080 880 13081
= 12704 59
= 12689 1
= 12689 42
= 896 6734
spec 66 112 1411
spec 13086 17 13087
refl 445
law 13089
subst 13085 348 880 13088 13090
subst 13084 12762 12755 12767 13091
refl 448
law 13093
subst 13083 445 12755 13092 13094
subst 13076 13077 13067 13082 13095
refl 449
law 13097
subst 13075 448 13067 13096 13098
subst 13066 13068 12845 13074 13099
refl 450
law 13101
subst 13065 449 12845 13100 13102
subst 12843 13038 12847 13063 13103
subst 12843 12847 12713 13037 13104
refl 451
law 13106
subst 12842 450 12713 13105 13107
subst 12709 12714 12703 12841 13108
subst 12708 451 12703 13109 13107
+ 12697 12755
+ 12694 13111
+ 12693 13112
+ 64 13113
+ 17 13114
+ 17 6320
+ 12719 13116
+ 12716 13117
+ 12715 13118
+ 7788 13119
+ 112 13120
= 13121 1
+ 17 13113
+ 64 13123
+ 112 13119
+ 7788 13125
= 13126 12731
= 13125 1
+ 17 13112
+ 12693 13129
+ 112 13118
+ 12715 13131
= 13132 12738
= 13131 1
+ 17 13111
+ 12694 13135
+ 112 13117
+ 12716 13137
= 13138 12745
= 13137 1
+ 12697 12756
+ 112 13116
+ 12719 13142
= 13143 12752
refl 13141
law 13145
subst 13144 12756 12699 12761 13146
+ 112 12752
+ 12719 113
= 13148 13149
spec 8215 12697 8216
spec 13150 12755 13151
subst 13140 13141 12700 13147 13152
refl 13136
law 13154
subst 13139 13135 12700 13153 13155
+ 112 12745
+ 12716 113
= 13157 13158
spec 8215 12694 8216
spec 13159 13111 13160
subst 13134 13136 12701 13156 13161
refl 13130
law 13163
subst 13133 13129 12701 13162 13164
+ 112 12738
+ 12715 113
= 13166 13167
spec 8215 12693 8216
spec 13168 13112 13169
subst 13128 13130 12702 13165 13170
refl 13124
law 13172
subst 13127 13123 12702 13171 13173
+ 112 12731
+ 7788 113
= 13175 13176
spec 8215 64 8216
spec 13177 13113 13178
subst 13122 13124 12703 13174 13179
= 12691 113
= 12690 1
+ 1 7670
+ 51 13183
* 13184 12755
+ 5 7004
+ 51 13186
* 13187 13116
= 13188 1
+ 12693 12871
+ 64 13190
+ 12755 13191
+ 12715 12873
+ 7788 13193
+ 13116 13194
= 13195 1
+ 12697 880
+ 12694 13197
+ 12693 13198
+ 64 13199
+ 5 13200
+ 12719 6320
+ 12716 13202
+ 12715 13203
+ 7788 13204
+ 17 13205
= 13206 1
+ 5 13199
+ 64 13208
+ 17 13204
+ 7788 13210
= 13211 12731
= 13210 1
+ 5 13198
+ 12693 13214
+ 17 13203
+ 12715 13216
= 13217 12738
= 13216 1
+ 5 13197
+ 12694 13220
+ 17 13202
+ 12716 13222
= 13223 12745
+ 17 12752
+ 12719 25
= 13225 13226
spec 12353 12697 12354
spec 13227 880 13228
refl 13221
law 13230
subst 13224 13220 13111 13229 13231
+ 17 12745
+ 12716 25
= 13233 13234
spec 12353 12694 12354
spec 13235 13197 13236
subst 13219 13221 13112 13232 13237
refl 13215
law 13239
subst 13218 13214 13112 13238 13240
+ 17 12738
+ 12715 25
= 13242 13243
spec 12353 12693 12354
spec 13244 13198 13245
subst 13213 13215 13113 13241 13246
refl 13209
law 13248
subst 13212 13208 13113 13247 13249
+ 17 12731
+ 7788 25
= 13251 13252
spec 12353 64 12354
spec 13253 13199 13254
subst 13207 13209 13114 13250 13255
+ 880 13191
+ 5 13257
+ 6320 13194
+ 17 13259
= 13260 25
= 13259 1
+ 880 13190
+ 64 13263
+ 6320 13193
+ 7788 13265
= 13266 12731
= 13265 1
+ 880 12871
+ 12693 13269
+ 6320 12873
+ 12715 13271
= 13272 12738
= 13271 1
+ 880 12697
+ 12694 13275
+ 6320 12719
+ 12716 13277
= 13278 12745
spec 7645 12697 7646
refl 13276
law 13281
subst 13279 13275 13197 13280 13282
+ 6320 12745
+ 12716 7643
= 13284 13285
+ 6324 8
+ 5 6391
= 13287 13288
all 13289
spec 34 880 1411
spec 13290 12694 13291
spec 13286 12697 13292
subst 13274 13276 13198 13283 13293
refl 13270
law 13295
subst 13273 13269 13198 13294 13296
+ 6320 12738
+ 12715 7643
= 13298 13299
spec 13290 12693 13291
spec 13300 12871 13301
subst 13268 13270 13199 13297 13302
refl 13264
law 13304
subst 13267 13263 13199 13303 13305
+ 6320 12731
+ 7788 7643
= 13307 13308
spec 13290 64 13291
spec 13309 13190 13310
subst 13262 13264 13200 13306 13311
refl 13258
law 13313
subst 13261 13257 13200 13312 13314
+ 13116 1
+ 17 7643
= 13316 13317
spec 8032 880 8033
spec 13318 13191 13319
subst 13196 13258 13201 13315 13320
subst 13196 13201 13114 13256 13321
* 51 12755
* 13183 12755
+ 13323 13324
* 51 13116
* 13186 13116
+ 13326 13327
= 13328 1
+ 12755 13324
+ 13116 13327
= 13331 13316
= 13327 1
+ 12693 12697
+ 13067 13334
+ 12715 12719
+ 13069 13336
= 13337 1
+ 12694 13334
+ 64 13339
+ 12716 13336
+ 7788 13341
= 13342 12731
+ 12716 12738
+ 12715 12745
= 13344 13345
+ 12802 1
+ 5 13347
= 12805 13348
all 13349
spec 34 12694 1411
spec 13350 12693 13351
spec 13346 12697 13352
refl 13340
law 13354
subst 13343 13339 13190 13353 13355
spec 13072 13334 13073
subst 13338 13340 13191 13356 13357
* 7670 12755
+ 13077 13359
* 5 13116
* 7004 13116
+ 13361 13362
= 13363 1
+ 13067 13359
+ 13069 13362
= 13366 13070
= 13362 1
* 7670 5
* 7670 880
+ 13369 13370
* 7004 17
* 7004 6320
+ 13372 13373
= 13374 1
+ 12693 13370
+ 12715 13373
= 13377 12738
= 13373 1
* 112 880
* 1 13380
* 127 6320
* 5 13382
= 13383 59
= 13382 1
* 348 112
* 6062 127
= 13387 6734
refl 13386
law 13389
subst 13388 348 880 13088 13390
= 1 13387
* 6062 1
* 127 238
= 13393 13394
all 12582
spec 86 112 1411
spec 13396 17 13397
spec 13395 112 13398
subst 13392 13386 13380 13399 13390
subst 13385 13386 12921 13391 13400
subst 13385 12921 12696 12930 13401
refl 13381
law 13403
subst 13384 13380 12696 13402 13404
* 7004 1
* 5 896
= 13406 13407
spec 85 112 7665
spec 13408 880 13409
subst 13379 13381 12697 13405 13410
refl 13376
law 13412
subst 13378 13370 12697 13411 13413
+ 1 13373
= 13374 13415
= 13372 1
* 1 148
* 5 146
= 13419 59
spec 13086 5 13087
refl 13418
law 13422
subst 13420 148 7652 13421 13423
spec 13408 5 13409
subst 13417 13418 12693 13424 13425
refl 13371
law 13427
subst 13416 13369 12693 13426 13428
subst 13375 13376 13334 13414 13429
* 7004 25
+ 13372 13406
= 13431 13432
* 5286 8
* 5286 5
* 5286 1
+ 13435 13436
= 13434 13437
all 13438
spec 74 7670 1411
spec 13439 5 13440
spec 13433 880 13441
subst 13368 13371 13334 13430 13442
refl 13365
law 13444
subst 13367 13359 13334 13443 13445
+ 1 13362
= 13363 13447
refl 13360
law 13449
subst 13448 13077 13067 13082 13450
subst 13364 13365 13335 13446 13451
* 13186 1
+ 59 13406
= 13453 13454
spec 79 7670 12184
spec 13455 12755 13456
subst 13333 13360 13335 13452 13457
subst 13333 13335 13191 13358 13458
refl 13330
law 13460
subst 13332 13324 13191 13459 13461
+ 1 13327
= 13328 13463
= 13326 1
* 51 880
+ 12543 13466
* 51 6320
+ 11654 13468
= 13469 1
+ 5 13466
+ 17 13468
= 13472 25
spec 56 880 1411
refl 13471
law 13475
subst 13473 13466 880 13474 13476
+ 1 13468
= 13469 13478
spec 56 5 1411
refl 13467
law 13481
subst 13479 12543 5 13480 13482
subst 13470 13471 12755 13477 13483
* 51 25
+ 11654 55
= 13485 13486
* 51 8
+ 12543 55
= 13488 13489
all 13490
spec 74 51 1411
spec 13491 5 13492
spec 13487 880 13493
subst 13465 13467 12755 13484 13494
refl 13325
law 13496
subst 13464 13323 12755 13495 13497
subst 13329 13330 13192 13462 13498
* 13187 1
+ 55 13453
= 13500 13501
spec 12271 13183 12272
spec 13502 12755 13503
subst 13189 13325 13192 13499 13504
subst 13189 13192 13114 13322 13505
* 13184 445
* 13187 12689
= 13508 13500
refl 13507
law 13510
subst 13509 445 12755 13092 13511
* 1 12689
= 12690 13513
= 666 1
+ 13183 51
+ 13186 51
= 13517 1
+ 51 7670
+ 1 13519
+ 5 216
+ 51 8
= 13521 13522
spec 34 1 1411
spec 33 51 13524
spec 13523 7670 13525
+ 7670 51
+ 1 13527
+ 7004 51
+ 5 13529
= 13530 8
+ 7004 1
+ 1 7004
= 13532 13533
spec 15 7670 1411
spec 13534 51 13535
refl 13528
law 13537
subst 13531 13527 13519 13536 13538
+ 13186 1
+ 5 13532
= 13540 13541
spec 22 7670 5400
spec 13542 51 13543
subst 13518 13528 13520 13539 13544
subst 13518 13520 13184 13526 13545
s 13183
= 1 13517
+ 13183 0
s 13549
+ 13186 0
s 13551
= 13552 193
add0 13183
law 13554
refl 13550
law 13556
subst 13553 13549 13183 13555 13557
addS 13183 0
law 13559
subst 13518 13550 13547 13558 13560
refl 13516
law 13562
subst 13548 13516 13547 13561 13563
= 666 193
= 568 1
* 12846 1
* 12250 5
= 13568 1
+ 55 238
+ 12543 894
= 13571 1
+ 1 238
+ 5 894
= 13574 8
spec 13086 1 13087
refl 13573
law 13577
subst 13575 238 7670 13576 13578
+ 1 894
= 13571 13580
refl 13570
law 13582
subst 13581 55 1 12624 13583
subst 13572 13573 13183 13579 13584
* 12250 1
+ 55 896
= 13586 13587
spec 12271 112 12272
spec 13588 1 13589
subst 13569 13570 13183 13585 13590
= 568 64
refl 288
law 13593
subst 13592 283 12846 13060 13594
subst 13566 13567 13183 13591 13595
refl 444
law 13597
subst 13565 288 13183 13596 13598
subst 13515 13547 13516 13564 13599
subst 13515 13516 13184 13546 13600
refl 446
law 13602
subst 13514 444 13184 13601 13603
subst 13182 13507 13185 13512 13604
subst 13182 13185 13114 13506 13605
refl 447
law 13607
subst 13181 446 13114 13606 13608
subst 12692 13115 12703 13180 13609
subst 12692 12703 451 13110 13610
gen 13611
gen 13612
gen 13613
gen 13614
mp 456 12688 13615
intro 13616
imp 423 11472
all 13618
imp 13619 89
all 13620
imp 13621 89
imp 204 13622
all 13623
spec 13623 1 1411
spec 92 1 1411
mp 92 13625 13626
intro 13627
imp 287 11472
all 13629
imp 13630 89
all 13631
imp 13632 89
imp 379 13633
imp 13623 13634
all 13635
= 7 0
imp 13637 89
all 13638
imp 13639 89
imp 13640 434
all 13641
imp 13642 89
all 13643
imp 13644 89
imp 97 13645
ind 13623
* 6 112
s 13648
* 13649 1
* 303 0
s 13651
= 13650 13652
imp 13653 89
all 13654
imp 13655 89
imp 13640 13656
all 13657
spec 13643 0 1411
spec 181 1 1411
imp 97 186
imp 9954 13661
= 665 17
imp 13663 89
all 13664
imp 13665 89
imp 108 9994
imp 13666 13667
all 13668
spec 125 193 1411
spec 13669 0 13670
spec 13662 1 13671
mp 13640 13672 1411
spec 97 1 1411
mp 97 13673 13674
mp 180 13660 13675
intro 13676
dne 13677
intro 13678
gen 13679
mp 13658 13659 13680
intro 13681
intro 13682
mp 13646 13647 13683
spec 10654 5 10655
mp 102 13685 10657
mp 379 13686 1411
mp 204 1411 13687
= 7 561
imp 13689 89
all 13690
imp 13691 89
* 1184 17
s 13693
= 11482 13694
imp 13695 89
all 13696
imp 13697 89
imp 13692 13698
all 13699
imp 13700 89
all 13701
imp 13702 89
* 384 5
= 13704 11697
imp 13705 89
all 13706
imp 13707 89
imp 13708 89
all 13709
= 169 112
imp 13711 89
all 13712
imp 13713 89
= 113 112
imp 13715 89
all 13716
imp 13717 89
* 514 5
= 13719 11708
imp 13720 89
all 13721
imp 13722 89
imp 13723 89
all 13724
imp 13725 89
imp 11463 13726
imp 11635 13727
imp 10108 13728
imp 10101 13729
imp 1419 10155
imp 229 13731
all 13732
* 685 5
s 11740
= 13734 13735
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
all 13740
imp 13741 89
imp 379 13742
imp 10244 13743
imp 13733 13744
imp 10151 13745
all 13746
= 216 519
imp 13748 89
all 13749
imp 13750 89
= 59 690
imp 13752 89
all 13753
imp 13754 89
imp 363 13755
imp 229 13756
all 13757
* 9355 5
* 10336 1
s 13760
= 13759 13761
imp 13762 89
all 13763
imp 13764 89
imp 13765 89
all 13766
imp 13767 89
imp 379 13768
imp 375 13769
imp 13758 13770
imp 13751 13771
all 13772
all 13773
spec 400 112 1411
spec 13774 17 13775
spec 13747 17 13776
spec 13730 5 13777
mp 359 13778 1411
mp 371 13779 1411
spec 92 17 1411
mp 13718 13780 13781
mp 13714 13782 1411
= 7 563
imp 13784 89
all 13785
imp 13786 89
* 1488 17
s 13788
= 11874 13789
imp 13790 89
all 13791
imp 13792 89
imp 13787 13793
all 13794
imp 13795 89
all 13796
imp 13797 89
= 7 1272
imp 13799 89
all 13800
imp 13801 89
* 10436 1
* 1566 17
s 13804
= 13803 13805
imp 13806 89
all 13807
imp 13808 89
imp 13802 13809
all 13810
imp 13811 89
all 13812
imp 13813 89
* 127 13789
+ 13815 17
* 1488 13816
s 13817
= 11874 13818
imp 13819 89
all 13820
imp 13821 89
imp 13787 13822
all 13823
* 17 11697
+ 13825 1
spec 13812 13826 1411
* 9355 1
= 13828 5
imp 13829 89
all 13830
imp 13831 89
s 11946
* 11531 13833
* 112 13833
+ 13835 5
* 1184 13836
s 13837
= 1 13818
* 1488 1
s 13840
* 127 13841
+ 13842 1
* 1488 13843
s 13844
* 11848 13841
= 13845 13846
* 1566 1
s 13848
* 5 13849
+ 13850 1
* 1566 13851
s 13852
* 1566 5
s 13854
* 13855 13849
= 13853 13856
all 13857
spec 411 1184 1411
spec 13858 112 13859
spec 13847 5 13860
refl 13838
law 13862
subst 13839 13838 13834 13861 13863
imp 1925 89
* 11848 13789
= 11874 13866
imp 13867 89
all 13868
imp 13869 89
* 1566 364
s 13871
= 13828 13872
imp 13873 89
all 13874
imp 13875 89
* 13872 5
= 13828 13877
imp 13878 89
all 13879
imp 13880 89
imp 13876 13881
= 11800 17
imp 13883 89
all 13884
imp 13885 89
= 11800 69
imp 13887 89
all 13888
imp 13889 89
imp 13886 13890
all 13891
* 193 512
s 13893
spec 249 13894 1411
spec 13892 11531 13895
spec 13882 13833 13896
= 7 364
imp 13898 89
all 13899
imp 13900 89
= 13803 13872
imp 13902 89
all 13903
imp 13904 89
imp 1775 13905
spec 13906 1 1411
spec 209 127 11415
spec 252 1 1411
spec 251 127 13909
mp 13787 13910 1411
mp 9395 13908 13911
mp 13865 13912 1411
mp 13901 13907 13913
mp 11878 13897 13914
mp 13870 1411 13915
intro 13916
* 1566 112
s 13918
* 13872 13919
= 13803 13920
imp 13921 89
all 13922
imp 13923 89
subst 2335 1 127 1411 2438
* 1272 690
s 13926
* 13927 1
= 13928 5
imp 13929 89
all 13930
imp 13931 89
* 13833 11531
= 1 13866
* 11848 1
* 1 11848
= 13935 13936
spec 66 11531 1411
spec 13937 13833 13938
refl 13834
law 13940
subst 13934 13834 13933 13939 13941
* 563 519
s 13943
* 13944 1
= 13945 13789
imp 13946 89
all 13947
imp 13948 89
= 13928 13919
imp 13950 89
all 13951
imp 13952 89
* 13919 5
= 13928 13954
imp 13955 89
all 13956
imp 13957 89
imp 13953 13958
* 1519 949
s 13960
* 13961 1
= 13962 17
imp 13963 89
all 13964
imp 13965 89
= 13962 69
imp 13967 89
all 13968
imp 13969 89
imp 13966 13970
all 13971
* 561 512
s 13973
spec 249 13974 1411
spec 13972 13833 13975
spec 13959 11531 13976
* 13974 17
= 13978 13833
spec 13947 17 1411
mp 13979 13980 1411
intro 13981
mp 13949 13977 13982
subst 13932 13933 13834 13942 13983
subst 13924 127 1 13925 13984
mp 13870 1411 13985
intro 13986
mp 13865 13917 13987
intro 13988
dne 13989
subst 13832 13834 13838 13864 13990
intro 13991
gen 13992
mp 13824 13827 13993
intro 13994
mp 13814 1411 13995
intro 13996
gen 13997
mp 13707 1411 13998
intro 13999
dne 14000
mp 13798 1411 14001
intro 14002
gen 14003
mp 13710 13783 14004
intro 14005
dne 14006
mp 13703 1411 14007
intro 14008
gen 14009
mp 13621 13688 14010
intro 14011
dne 14012
intro 14013
intro 14014
gen 14015
mp 13636 13684 14016
mp 13624 13628 14017
intro 14018
intro 14019
gen 14020
gen 14021
mp 443 13617 14022
intro 14023
s 148
* 17 14025
+ 14026 5
* 112 14027
s 14028
= 14029 1
* 17 17
* 5 14031
* 1 14032
+ 7650 7788
+ 14033 14034
+ 51 14035
s 348
* 14037 14025
= 1 14038
= 14038 1
+ 51 7788
+ 51 7650
* 14041 14042
+ 51 880
+ 51 7652
* 14044 14045
= 14046 1
+ 14033 7788
+ 14042 14048
* 5 12696
+ 14050 880
+ 14045 14051
= 14052 1
+ 7650 14048
+ 51 14054
+ 7652 14051
+ 51 14056
= 14057 216
+ 14050 1
+ 7652 14059
+ 7652 1
+ 14050 14061
= 14060 14062
+ 878 8
+ 878 1
+ 5 14065
= 14064 14066
all 14067
spec 34 7650 1411
spec 14068 14033 14069
spec 14063 7788 14070
refl 14055
law 14072
subst 14058 14054 14035 14071 14073
+ 14045 1
+ 51 14061
= 14075 14076
+ 12267 1
= 14078 13522
all 14079
spec 23 51 1411
spec 14080 7650 14081
spec 14077 14048 14082
subst 14053 14055 14036 14074 14083
* 51 14042
* 7788 14042
+ 14085 14086
* 51 14045
* 880 14045
+ 14088 14089
= 14090 1
+ 14042 14086
+ 14045 14089
= 14093 14075
= 14089 1
+ 7788 14033
+ 880 1
+ 1 880
= 14097 14098
spec 15 7788 1411
spec 14099 14033 14100
* 7788 7650
+ 12988 14102
* 880 51
* 880 7652
+ 14104 14105
= 14106 1
+ 7788 14102
+ 880 14105
= 14109 14097
= 14105 1
* 1 14031
* 5 14112
* 5 12695
* 17 14114
= 14115 1
* 64 14031
spec 12997 14031 12998
* 59 14031
* 69 12695
* 1 12695
= 14120 14121
= 70 7650
spec 66 5 1411
spec 14123 1 14124
refl 14119
law 14126
subst 14122 59 64 14125 14127
= 1 14120
spec 7793 1 7794
spec 84 14031 14130
subst 14129 14119 14113 14131 14127
subst 14116 14119 14117 14128 14132
subst 14116 14117 14033 14118 14133
* 17 7650
* 5 14135
* 112 7652
* 17 14137
= 14138 70
= 14137 1
* 7650 17
spec 7717 17 7718
* 70 17
* 148 112
= 14144 7670
refl 14143
law 14146
subst 14145 70 7650 7693 14147
= 1 14144
spec 7729 17 7735
subst 14149 14143 14135 14150 14147
subst 14140 14143 14141 14148 14151
subst 14140 14141 14112 14142 14152
refl 14136
law 14154
subst 14139 14135 14112 14153 14155
spec 7792 7650 7795
subst 14111 14136 14113 14156 14157
subst 14111 14113 14033 14134 14158
refl 14108
law 14160
subst 14110 14102 14033 14159 14161
+ 1 14105
= 14106 14163
spec 53 7788 1411
refl 14103
law 14166
subst 14164 12988 7788 14165 14167
subst 14107 14108 14096 14162 14168
* 880 216
+ 14104 7790
= 14170 14171
* 6320 8
* 6320 5
+ 14174 12926
= 14173 14175
all 14176
spec 74 7788 1411
spec 14177 51 14178
spec 14172 7650 14179
subst 14095 14103 14096 14169 14180
subst 14095 14096 14048 14101 14181
refl 14092
law 14183
subst 14094 14086 14048 14182 14184
+ 1 14089
= 14090 14186
= 14088 1
* 51 51
* 51 7650
+ 14189 14190
* 51 7652
+ 14189 14192
= 14193 1
+ 51 14190
+ 51 14192
= 14196 216
spec 56 7650 1411
refl 14195
law 14199
subst 14197 14190 7650 14198 14200
+ 1 14192
= 14193 14202
spec 56 51 1411
refl 14191
law 14205
subst 14203 14189 51 14204 14206
subst 14194 14195 14042 14201 14207
* 51 216
+ 14189 55
= 14209 14210
spec 13491 51 13492
spec 14211 7650 14212
subst 14188 14191 14042 14208 14213
refl 14087
law 14215
subst 14187 14085 14042 14214 14216
subst 14091 14092 14049 14185 14217
* 14044 1
+ 55 7790
= 14219 14220
spec 12271 7788 12272
spec 14221 14042 14222
subst 14047 14087 14049 14218 14223
subst 14047 14049 14036 14084 14224
* 14041 402
* 14044 14025
= 14227 14219
= 14025 1
+ 7650 51
+ 1 7652
= 14061 14231
spec 15 7650 1411
spec 14232 51 14233
s 7650
+ 7652 51
= 1 14236
= 14236 1
+ 7650 0
s 14239
+ 7652 0
s 14241
= 14242 193
add0 7650
law 14244
refl 14240
law 14246
subst 14243 14239 7650 14245 14247
addS 7650 0
law 14249
subst 14238 14240 14235 14248 14250
refl 14230
law 14252
subst 14237 14230 14235 14251 14253
= 14025 193
refl 402
law 14256
subst 14255 70 7650 7693 14257
subst 14229 14235 14230 14254 14258
subst 14229 14230 14042 14234 14259
refl 14226
law 14261
subst 14228 402 14042 14260 14262
* 1 14025
= 14038 14264
= 14037 1
+ 7788 51
spec 14099 51 14100
s 7788
+ 880 51
= 1 14270
= 14270 1
+ 7788 0
s 14273
+ 880 0
s 14275
= 14276 193
add0 7788
law 14278
refl 14274
law 14280
subst 14277 14273 7788 14279 14281
addS 7788 0
law 14283
subst 14272 14274 14269 14282 14284
refl 14267
law 14286
subst 14271 14267 14269 14285 14287
= 14037 193
refl 407
law 14290
subst 14289 69 7788 7800 14291
subst 14266 14269 14267 14288 14292
subst 14266 14267 14041 14268 14293
refl 408
law 14295
subst 14265 407 14041 14294 14296
subst 14040 14226 14043 14263 14297
subst 14040 14043 14036 14225 14298
subst 14039 408 14036 14299 14296
+ 14035 51
+ 7652 880
+ 14050 14302
+ 14303 51
= 14304 1
+ 51 14034
+ 14033 14306
+ 14050 216
+ 51 14059
= 14308 14309
* 17 12718
+ 14311 8
+ 14311 1
+ 5 14313
= 14312 14314
all 14315
spec 34 14033 1411
spec 14316 51 14317
spec 14310 14034 14318
+ 14034 51
+ 14033 14320
+ 14302 51
+ 14050 14322
= 14323 14059
= 14322 1
+ 7650 14041
+ 7652 216
= 14327 14076
spec 14068 51 14069
spec 14328 7788 14329
+ 7650 14267
+ 7652 14270
= 14332 14061
refl 14331
law 14334
subst 14333 14267 14041 14268 14335
+ 14302 1
+ 7652 14097
= 14337 14338
+ 878 5
+ 14340 1
= 14341 14064
all 14342
spec 23 7650 1411
spec 14343 7788 14344
spec 14339 51 14345
subst 14325 14331 14326 14336 14346
subst 14325 14326 14306 14330 14347
refl 14321
law 14349
subst 14324 14320 14306 14348 14350
+ 14303 1
+ 14050 14337
= 14352 14353
+ 14311 5
+ 14355 1
= 14356 14312
all 14357
spec 23 14033 1411
spec 14358 14034 14359
spec 14354 51 14360
subst 14305 14321 14307 14351 14361
subst 14305 14307 14036 14319 14362
s 14035
= 1 14304
+ 14035 0
s 14366
+ 14303 0
s 14368
= 14369 193
add0 14035
law 14371
refl 14367
law 14373
subst 14370 14366 14035 14372 14374
addS 14035 0
law 14376
subst 14305 14367 14364 14375 14377
refl 14301
law 14379
subst 14365 14301 14364 14378 14380
= 14029 193
= 14028 1
* 1 7788
+ 14384 5
+ 1 14385
* 17 14386
* 5 880
+ 14388 17
+ 5 14389
* 112 14390
= 14391 1
* 17 14385
+ 70 14393
* 112 14389
+ 148 14395
= 14396 1
+ 7650 14393
+ 7652 14395
= 14399 14061
= 14395 1
* 17 14384
+ 14402 69
* 112 14388
+ 14404 348
= 14405 1
+ 14033 69
+ 14050 348
= 14408 14059
refl 14407
law 14410
subst 14409 69 7788 7800 14411
+ 1 348
= 14405 14413
= 14404 1
* 17 7788
* 1 14416
* 5 13380
= 14418 59
= 13380 1
* 7788 17
spec 7792 17 7795
* 69 17
= 13386 7670
refl 14423
law 14425
subst 14424 69 7788 7800 14426
= 1 13386
spec 7807 17 7808
subst 14428 14423 14416 14429 14426
subst 14420 14423 14421 14427 14430
subst 14420 14421 14032 14422 14431
refl 14417
law 14433
subst 14419 14416 14032 14432 14434
* 7650 7788
spec 7717 7788 7718
* 70 7788
* 148 880
= 14439 12694
refl 14438
law 14441
subst 14440 70 7650 7693 14442
= 1 14439
spec 7729 7788 7735
subst 14444 14438 14402 14445 14442
subst 14415 14438 14436 14443 14446
subst 14415 14436 14417 14437 14447
subst 14415 14417 14033 14435 14448
refl 14403
law 14450
subst 14414 14402 14033 14449 14451
subst 14406 14407 14048 14412 14452
+ 14388 1
* 112 14454
+ 14404 238
= 14455 14456
spec 7749 14384 7750
spec 14457 5 14458
subst 14401 14403 14048 14453 14459
refl 14398
law 14461
subst 14400 14393 14048 14460 14462
+ 1 14395
= 14396 14464
refl 14394
law 14466
subst 14465 70 7650 7693 14467
subst 14397 14398 14054 14463 14468
spec 7749 1 7750
spec 12120 14385 14470
subst 14392 14394 14054 14469 14471
subst 14392 14054 14035 14071 14472
= 14028 238
= 14027 1
+ 14385 1
+ 14389 5
= 14477 1
+ 14384 13
+ 14388 8
+ 5 14454
= 14480 14481
* 17 6320
+ 14483 8
+ 14483 1
+ 5 14485
= 14484 14486
all 14487
spec 34 14384 1411
spec 14488 1 14489
spec 14482 5 14490
+ 14384 8
+ 14388 18
= 14493 14454
refl 14492
law 14495
subst 14494 8 13 12313 14496
+ 14389 1
+ 14388 25
= 14498 14499
+ 14483 5
+ 14501 1
= 14502 14484
all 14503
spec 23 14384 1411
spec 14504 5 14505
spec 14500 1 14506
subst 14478 14492 14479 14497 14507
subst 14478 14479 14386 14491 14508
= 14027 13
= 14026 1
* 5 14042
* 17 14045
= 14513 1
+ 5 14384
spec 11441 14384 11442
* 5 7650
+ 12105 14517
* 17 7652
+ 12108 14519
= 14520 1
+ 5 14517
+ 17 14519
= 14523 25
= 14519 1
* 64 17
spec 12997 17 12998
* 59 17
* 69 112
= 14529 7670
refl 14528
law 14531
subst 14530 59 64 14125 14532
= 1 14529
spec 84 17 14130
subst 14534 14528 14517 14535 14532
subst 14525 14528 14526 14533 14536
subst 14525 14526 14384 14527 14537
refl 14522
law 14539
subst 14524 14517 14384 14538 14540
+ 1 14519
= 14520 14542
refl 14518
law 14544
subst 14543 12105 5 12130 14545
subst 14521 14522 14515 14541 14546
spec 12137 7650 12138
subst 14514 14518 14515 14547 14548
subst 14514 14515 14385 14516 14549
= 14026 70
refl 403
law 14552
subst 14551 402 14042 14260 14553
subst 14511 14512 14385 14550 14554
refl 404
law 14556
subst 14510 403 14385 14555 14557
subst 14475 14476 14386 14509 14558
refl 405
law 14560
subst 14474 404 14386 14559 14561
subst 14383 14387 14035 14473 14562
refl 406
law 14564
subst 14382 405 14035 14563 14565
subst 14030 14364 14301 14381 14566
subst 14030 14301 14036 14363 14567
subst 14030 14036 408 14300 14568
gen 14569
gen 14570
gen 14571
mp 412 14024 14572
intro 14573
* 9767 5
* 13974 1
s 14576
= 14575 14577
imp 14578 89
all 14579
imp 14580 89
imp 14581 89
all 14582
imp 14583 89
= 58 364
imp 14585 89
all 14586
spec 10107 193 1411
spec 220 1 1411
mp 220 14588 14589
= 113 127
imp 14591 89
all 14592
imp 14593 89
imp 635 186
imp 9916 14595
spec 13669 17 13670
spec 14596 112 14597
+ 193 5
= 14599 17
spec 421 5 1411
+ 6 17
= 14602 1
+ 51 13
+ 168 5
= 1 14605
= 14605 1
+ 51 17
+ 14608 5
= 14609 1
+ 51 18
= 14611 216
refl 13522
law 14613
subst 14612 8 13 12313 14614
+ 14608 1
+ 51 25
= 14616 14617
spec 14080 5 14081
spec 14618 1 14619
subst 14610 13522 14604 14615 14620
= 14605 13
= 168 1
+ 5 51
spec 11441 51 11442
+ 17 51
= 1 14626
= 14626 1
+ 5 0
s 14629
+ 17 0
s 14631
= 14632 193
add0 5
law 14634
refl 14630
law 14636
subst 14633 14629 5 14635 14637
addS 5 0
law 14639
subst 14628 14630 6 14638 14640
refl 14624
law 14642
subst 14627 14624 6 14641 14643
subst 14623 14624 12267 14625 14644
refl 7
law 14646
subst 14622 6 12267 14645 14647
subst 14607 14078 14604 14621 14648
subst 14606 7 14604 14649 14647
+ 216 5
spec 14080 1 14081
spec 14079 5 14652
= 14602 42
= 6 1
+ 1 51
spec 15 1 1411
spec 14 51 14657
= 1 14624
= 14624 1
+ 1 0
s 14661
= 14630 193
add0 1
law 14664
refl 14662
law 14666
subst 14663 14661 1 14665 14667
addS 1 0
law 14669
subst 14660 14662 193 14668 14670
refl 14656
law 14672
subst 14659 14656 193 14671 14673
subst 14655 14656 216 14658 14674
refl 14599
law 14676
subst 14654 193 216 14675 14677
subst 14603 14651 14604 14653 14678
subst 14603 14604 7 14650 14679
subst 14603 7 17 1411 14680
mp 14600 14601 14681
intro 14682
mp 423 14598 14683
mp 14594 14684 1411
mp 11463 14590 14685
* 10270 5
s 13945
= 14687 14688
imp 14689 89
all 14690
imp 14691 89
imp 14692 89
all 14693
imp 14694 89
* 9767 1
* 9766 9766
* 9766 14697
s 14698
= 14696 14699
imp 14700 89
all 14701
= 216 9766
imp 14703 89
all 14704
imp 14705 89
spec 346 380 1411
= 216 568
imp 14708 89
all 14709
imp 14710 89
imp 229 14711
imp 11643 14712
spec 236 168 1411
spec 14713 364 14714
mp 11639 14715 11675
mp 10151 14716 1411
mp 14706 14707 14717
* 1169 5
s 13928
= 14719 14720
imp 14721 89
all 14722
imp 14723 89
imp 14724 89
all 14725
imp 14726 89
* 561 17
* 561 10269
* 14728 14729
+ 14730 5
* 10270 14731
= 14732 14688
imp 14733 89
all 14734
imp 14735 89
* 283 5
* 283 9766
* 14737 14738
+ 14739 1
spec 14725 14740 1411
* 9767 14740
* 13974 14739
s 14743
= 14742 14744
spec 14734 14739 1411
= 14732 1
* 9767 14739
+ 14748 14696
* 10270 14730
+ 14750 14687
= 14751 1
+ 14748 14699
* 10269 10269
* 10269 14754
s 14755
+ 14750 14756
= 14757 1
* 513 14739
s 14759
+ 14748 14760
* 10159 14730
s 14762
+ 14750 14763
= 14764 1
+ 9767 513
* 14766 14739
s 14767
+ 10270 10159
* 14769 14730
s 14770
* 1 14730
s 14772
= 14771 14773
= 1 13944
= 13944 1
+ 283 168
* 14777 512
s 14778
+ 561 283
* 14780 519
s 14781
= 14782 1
+ 9766 513
s 14784
= 1 14769
+ 10270 1
+ 10269 1
s 14788
= 14787 14789
spec 11 9766 1411
spec 14790 513 14791
refl 14766
law 14793
subst 14786 14766 14785 14792 14794
= 14782 193
* 14780 1
+ 571 288
= 14797 14798
+ 563 5
* 14800 1
+ 10879 59
= 14801 14802
all 14803
spec 80 283 1411
spec 14804 168 14805
spec 14799 512 14806
refl 14779
law 14808
subst 14796 14778 14784 14807 14809
subst 14783 14785 14766 14795 14810
s 5184
= 13944 14812
+ 283 17
s 14814
= 1 14780
addS 283 17
law 14817
refl 14777
law 14819
subst 14816 14777 14815 14818 14820
= 563 193
+ 561 112
= 1 14823
refl 14814
law 14825
subst 14824 14814 127 1411 14826
refl 561
law 14828
subst 14822 127 14814 14827 14829
subst 12278 14815 14777 14821 14830
refl 13974
law 14832
subst 14813 561 14777 14831 14833
subst 14776 14779 14766 14811 14834
subst 14775 13974 14766 14835 14833
refl 14768
law 14837
subst 14774 14766 13974 14836 14838
+ 14748 14759
s 14840
+ 14750 14762
s 14842
= 14843 193
= 1 14770
* 14769 1
* 10270 1
* 10159 1
+ 14847 14848
= 14846 14849
+ 1169 5
* 14851 1
* 1169 1
+ 14853 59
= 14852 14854
all 14855
spec 80 9767 1411
spec 14856 513 14857
spec 14850 14739 14858
refl 14767
law 14860
subst 14845 14767 14840 14859 14861
refl 14841
law 14863
subst 14844 14840 14767 14862 14864
addS 14748 14759
law 14866
subst 14765 14841 14768 14865 14867
subst 14765 14768 14744 14839 14868
+ 14750 193
= 14757 14870
= 1 14762
= 14762 1
* 168 14737
* 512 14738
* 14874 14875
* 519 14729
* 1 14877
= 14878 14755
* 283 14728
= 1 14880
= 14880 1
* 168 5
* 283 14883
* 283 17
* 561 14885
= 14886 571
refl 14884
law 14888
subst 14887 14883 512 1411 14889
+ 14388 7652
+ 7788 14891
+ 5 14892
= 1 14886
= 14886 1
+ 5 7788
* 12846 14896
* 12250 12698
= 14898 1
+ 14896 14891
+ 12698 1
+ 17 14097
= 14901 14902
spec 8032 7788 8033
spec 14903 14891 14904
* 51 14896
* 112 14896
+ 14906 14907
* 51 12698
* 127 12698
+ 14909 14910
= 14911 1
+ 14896 14907
+ 12698 14910
= 14914 14901
= 14910 1
+ 7652 14388
+ 1 878
= 14065 14918
spec 15 7652 1411
spec 14919 14388 14920
* 112 7788
+ 148 14922
* 127 880
+ 146 14924
= 14925 1
+ 7652 14922
+ 878 14924
= 14928 14065
= 14924 1
* 5 348
* 17 6062
= 14932 70
refl 14931
law 14934
subst 14933 348 880 13088 14935
* 7652 17
* 878 1
* 17 896
= 14938 14939
spec 7793 112 7794
spec 14940 17 14941
* 148 17
* 146 112
= 14944 7670
refl 14943
law 14946
subst 14945 148 7652 13421 14947
= 1 14944
* 146 1
* 127 70
= 14950 14951
spec 13396 5 13397
spec 14952 17 14953
subst 14949 14943 14922 14954 14947
subst 14930 14943 14937 14948 14955
subst 14930 14937 14931 14942 14956
subst 14930 14931 14388 14936 14957
refl 14927
law 14959
subst 14929 14922 14388 14958 14960
+ 1 14924
= 14925 14962
refl 14923
law 14964
subst 14963 148 7652 13421 14965
subst 14926 14927 14917 14961 14966
* 127 25
+ 146 896
= 14968 14969
all 6916
spec 74 112 1411
spec 14971 5 14972
spec 14970 7788 14973
subst 14916 14923 14917 14967 14974
subst 14916 14917 14891 14921 14975
refl 14913
law 14977
subst 14915 14907 14891 14976 14978
+ 1 14910
= 14911 14980
= 14909 1
* 51 7788
+ 12543 14983
+ 11654 13466
= 14985 1
+ 5 14983
+ 17 13466
= 14988 25
spec 56 7788 1411
refl 14987
law 14991
subst 14989 14983 7788 14990 14992
+ 1 13466
= 14985 14994
refl 14984
law 14996
subst 14995 12543 5 13480 14997
subst 14986 14987 14896 14993 14998
spec 13487 7788 13493
subst 14982 14984 14896 14999 15000
refl 14908
law 15002
subst 14981 14906 14896 15001 15003
subst 14912 14913 14900 14979 15004
spec 13588 14896 13589
subst 14899 14908 14900 15005 15006
subst 14899 14900 14893 14905 15007
* 12846 14883
* 12250 14885
= 15010 13586
= 14885 1
* 14608 5
* 12846 17
= 15014 1
+ 12543 69
+ 11654 348
= 15017 1
+ 5 69
+ 17 348
= 15020 25
refl 15019
law 15022
subst 15021 69 7788 7800 15023
= 15017 14413
refl 15016
law 15026
subst 15025 12543 5 13480 15027
subst 15018 15019 14896 15024 15028
= 13567 13570
spec 12271 17 12272
spec 15030 5 15031
subst 15015 15016 14896 15029 15032
= 14885 7650
= 283 1
spec 6971 51 6972
= 1 13042
= 13042 1
= 13047 193
add0 17
law 15040
refl 14632
law 15042
subst 15039 14631 17 15041 15043
addS 17 0
law 15045
subst 15038 14632 168 15044 15046
refl 14626
law 15048
subst 15037 14626 168 15047 15049
subst 15035 14626 14608 15036 15050
refl 14883
law 15052
subst 15034 168 14608 15051 15053
subst 15012 15013 14896 15033 15054
refl 15009
law 15056
subst 15011 14883 14896 15055 15057
* 1 14885
= 14886 15059
subst 15060 283 12846 13060 14889
subst 14895 15009 14897 15058 15061
subst 14895 14897 14893 15008 15062
subst 14894 14884 14893 15063 14889
+ 5 7652
* 14608 15065
+ 17 878
* 12846 15067
= 15068 1
+ 7788 14388
+ 15065 15070
+ 880 14483
+ 15067 15072
= 15073 1
+ 7652 15070
+ 5 15075
+ 878 15072
+ 17 15077
= 15078 25
= 15077 1
+ 7788 14917
+ 878 14483
+ 880 15082
= 15083 14097
refl 15081
law 15085
subst 15084 14917 14891 14921 15086
+ 878 14097
+ 880 14065
= 15088 15089
+ 6172 8
+ 5 6194
= 15091 15092
all 15093
spec 34 7652 1411
spec 15094 7788 15095
spec 15090 14388 15096
subst 15080 15081 14892 15087 15097
refl 15076
law 15099
subst 15079 15075 14892 15098 15100
+ 15067 1
+ 17 14065
= 15102 15103
spec 8032 7652 8033
spec 15104 15070 15105
subst 15074 15076 14893 15101 15106
* 51 15065
* 17 15065
+ 15108 15109
* 51 15067
* 112 15067
+ 15111 15112
= 15113 1
+ 15065 15109
+ 15067 15112
= 15116 15102
= 15112 1
+ 69 14519
* 112 878
+ 348 15120
= 15121 1
+ 7788 14519
+ 880 15120
= 15124 14097
= 15120 1
* 7788 112
spec 7792 112 7795
* 348 127
= 15129 6734
refl 14529
law 15131
subst 15130 69 7788 7800 15132
= 1 15129
spec 7807 112 7808
subst 15134 14529 14519 15135 15132
subst 15126 14529 15127 15133 15136
subst 15126 15127 14388 15128 15137
refl 15123
law 15139
subst 15125 14519 14388 15138 15140
+ 1 15120
= 15121 15142
refl 15119
law 15144
subst 15143 69 7788 7800 15145
subst 15122 15123 15070 15141 15146
* 112 25
+ 348 238
= 15148 15149
spec 7749 5 7750
spec 15150 7652 15151
subst 15118 15119 15070 15147 15152
refl 15115
law 15154
subst 15117 15109 15070 15153 15155
+ 1 15112
= 15113 15157
= 15111 1
+ 12543 14192
* 51 878
+ 11654 15161
= 15162 1
+ 5 14192
+ 17 15161
= 15165 25
spec 56 7652 1411
refl 15164
law 15168
subst 15166 14192 7652 15167 15169
+ 1 15161
= 15162 15171
refl 15160
law 15173
subst 15172 12543 5 13480 15174
subst 15163 15164 15065 15170 15175
spec 13487 7652 13493
subst 15159 15160 15065 15176 15177
refl 15110
law 15179
subst 15158 15108 15065 15178 15180
subst 15114 15115 15071 15156 15181
spec 15030 15065 15031
subst 15069 15110 15071 15182 15183
subst 15069 15071 14893 15107 15184
* 14608 14737
* 12846 14728
= 15187 13567
= 14728 1
* 12846 5
* 12250 17
= 15191 1
+ 12543 148
+ 11654 146
= 15194 1
+ 5 148
+ 17 146
= 15197 25
refl 15196
law 15199
subst 15198 148 7652 13421 15200
+ 1 146
= 15194 15202
refl 15193
law 15204
subst 15203 12543 5 13480 15205
subst 15195 15196 15065 15201 15206
spec 13588 5 13589
subst 15192 15193 15065 15207 15208
= 14728 7650
refl 14737
law 15211
subst 15210 283 12846 13060 15212
subst 15189 15190 15065 15209 15213
refl 15186
law 15215
subst 15188 14737 15065 15214 15216
* 1 14728
= 14880 15218
refl 14874
law 15220
subst 15219 168 14608 15051 15221
subst 14882 15186 15066 15217 15222
subst 14882 15066 14893 15185 15223
subst 14882 14893 14884 15064 15224
subst 14882 14884 9766 14890 15225
subst 14881 14874 9766 15226 15221
* 10269 1
= 15228 14755
= 1 14877
= 14877 1
* 512 283
* 15232 9766
* 519 561
* 15234 10269
* 1 10269
= 15235 15236
spec 5185 283 5186
refl 15233
law 15239
subst 15237 15232 9766 15238 15240
= 1 15235
* 15234 1
* 519 571
= 15243 15244
* 835 1
* 690 59
= 15246 15247
all 15248
spec 86 512 1411
spec 15249 283 15250
spec 15245 9766 15251
subst 15242 15233 14875 15252 15240
subst 15231 15233 14697 15241 15253
refl 14875
law 15255
subst 15230 14875 14697 15254 15256
refl 14698
law 15258
subst 15229 14697 14875 15257 15259
subst 14879 9766 14874 15227 15260
* 14728 1
* 10159 15262
* 14880 5183
= 15263 15264
* 11757 59
* 568 838
= 15266 15267
all 15268
* 10876 59
* 9335 70
= 15270 15271
all 15272
all 15273
spec 354 168 1411
spec 15274 512 15275
spec 15269 14737 15276
spec 15265 14738 15277
subst 14873 14876 14698 15261 15278
refl 14759
law 15280
subst 14872 14759 14698 15279 15281
refl 14753
law 15283
subst 14871 14698 14759 15282 15284
subst 14758 14761 14744 14869 15285
+ 14750 1
= 14751 15287
refl 14749
law 15289
subst 15288 14696 14699 1411 15290
subst 14752 14753 14744 15286 15291
+ 14730 1
* 10270 15293
+ 14750 14847
= 15294 15295
* 1169 8
+ 14719 14853
= 15297 15298
all 15299
spec 74 9767 1411
spec 15300 14739 15301
spec 15296 1 15302
subst 14747 14749 14744 15292 15303
mp 14745 14746 15304
intro 15305
mp 14736 14741 15306
intro 15307
mp 14727 1411 15308
intro 15309
gen 15310
mp 14702 14718 15311
intro 15312
dne 15313
mp 14695 1411 15314
intro 15315
gen 15316
mp 14587 14686 15317
intro 15318
dne 15319
mp 14584 1411 15320
intro 15321
gen 15322
mp 378 1411 15323
intro 15324
dne 15325
intro 15326
intro 15327
intro 15328
intro 15329
gen 15330
gen 15331
gen 15332
gen 15333
mp 401 14574 15334
intro 15335
* 6062 69
= 15337 1
* 112 83
* 112 69
* 127 15340
= 15341 1
* 112 12996
* 146 148
= 1 15344
spec 14952 70 14953
refl 350
law 15347
subst 15345 350 15343 15346 15348
= 15341 896
= 15340 1
* 17 148
= 1 15352
= 15352 1
= 15352 70
refl 12996
law 15356
subst 15355 70 7650 7693 15357
subst 15354 14517 14384 14538 15358
subst 15353 12996 14384 15359 15357
* 17 64
= 14922 1
* 1 69
= 14931 59
refl 15363
law 15365
subst 15364 69 7788 7800 15366
* 7650 5
spec 7717 5 7718
* 70 5
= 14943 7650
refl 15370
law 15372
subst 15371 70 7650 7693 15373
= 1 14943
spec 7729 5 7735
subst 15375 15370 15361 15376 15373
subst 15362 15370 15368 15374 15377
subst 15362 15368 15363 15369 15378
subst 15362 15363 14384 15367 15379
= 15340 238
refl 83
law 15382
subst 15381 59 64 14125 15383
subst 15351 15361 14384 15380 15384
subst 15351 14384 12996 15360 15385
refl 15339
law 15387
subst 15350 83 12996 15386 15388
subst 15342 15343 350 15349 15389
spec 13395 59 13398
subst 15338 15339 350 15390 15391
gen 15392
gen 15393
gen 15394
gen 15395
mp 355 15336 15396
intro 15397
spec 337 1 1411
mp 229 15399 1411
* 168 1
* 17 14031
s 15402
= 15401 15403
imp 15404 89
all 15405
imp 15406 89
s 59
* 6 15408
= 15409 341
spec 15405 15408 1411
s 64
* 193 15412
* 1 1
* 1 15414
s 15415
= 15413 15416
subst 2207 5 193 1411 2323
s 6
* 6 5
s 15420
* 15419 15421
= 15422 1
+ 15414 15415
+ 15414 15424
+ 15414 15425
+ 1 15426
+ 1 15427
+ 1 15428
+ 51 15429
+ 51 15430
* 193 193
* 193 15432
s 15433
* 6 6
* 6 15435
s 15436
= 1 15437
= 15437 1
+ 15430 51
+ 339 340
+ 339 15441
+ 339 15442
+ 5 15443
+ 5 15444
+ 5 15445
+ 51 15446
+ 15447 51
= 15448 1
+ 15429 51
+ 51 15450
+ 15446 51
+ 51 15452
= 15453 216
= 15452 1
+ 51 15428
+ 1 15456
spec 13523 15428 13525
+ 15428 51
+ 1 15459
+ 15445 51
+ 5 15461
= 15462 8
= 15461 1
+ 51 15427
+ 1 15465
spec 13523 15427 13525
+ 15427 51
+ 1 15468
+ 15444 51
+ 5 15470
= 15471 8
= 15470 1
+ 51 15426
+ 1 15474
spec 13523 15426 13525
+ 15426 51
+ 1 15477
+ 15443 51
+ 5 15479
= 15480 8
= 15479 1
+ 51 15425
+ 15414 15483
+ 339 216
+ 339 1
+ 51 15486
= 15485 15487
+ 14031 8
+ 14031 1
+ 5 15490
= 15489 15491
all 15492
spec 34 15414 1411
spec 15493 51 15494
spec 15488 15425 15495
+ 15425 51
+ 15414 15497
+ 15442 51
+ 339 15499
= 15500 15486
= 15499 1
+ 51 15424
+ 15414 15503
spec 15488 15424 15495
+ 15424 51
+ 15414 15506
+ 15441 51
+ 339 15508
= 15509 15486
= 15508 1
+ 51 15415
+ 15414 15512
spec 15488 15415 15495
+ 15415 51
+ 15414 15515
+ 340 51
+ 339 15517
= 15518 15486
+ 340 1
+ 1 340
= 15520 15521
spec 15 15415 1411
spec 15522 51 15523
refl 15516
law 15525
subst 15519 15515 15512 15524 15526
+ 15441 1
+ 339 15520
= 15528 15529
+ 14031 5
+ 15531 1
= 15532 15489
all 15533
spec 23 15414 1411
spec 15534 15415 15535
spec 15530 51 15536
subst 15511 15516 15513 15527 15537
subst 15511 15513 15503 15514 15538
refl 15507
law 15540
subst 15510 15506 15503 15539 15541
+ 15442 1
+ 339 15528
= 15543 15544
spec 15534 15424 15535
spec 15545 51 15546
subst 15502 15507 15504 15542 15547
subst 15502 15504 15483 15505 15548
refl 15498
law 15550
subst 15501 15497 15483 15549 15551
+ 15443 1
+ 339 15543
= 15553 15554
spec 15534 15425 15535
spec 15555 51 15556
subst 15482 15498 15484 15552 15557
subst 15482 15484 15474 15496 15558
refl 15478
law 15560
subst 15481 15477 15474 15559 15561
+ 15444 1
+ 5 15553
= 15563 15564
spec 22 15426 5400
spec 15565 51 15566
subst 15473 15478 15475 15562 15567
subst 15473 15475 15465 15476 15568
refl 15469
law 15570
subst 15472 15468 15465 15569 15571
+ 15445 1
+ 5 15563
= 15573 15574
spec 22 15427 5400
spec 15575 51 15576
subst 15464 15469 15466 15572 15577
subst 15464 15466 15456 15467 15578
refl 15460
law 15580
subst 15463 15459 15456 15579 15581
+ 15446 1
+ 5 15573
= 15583 15584
spec 22 15428 5400
spec 15585 51 15586
subst 15455 15460 15457 15582 15587
subst 15455 15457 15430 15458 15588
refl 15451
law 15590
subst 15454 15450 15430 15589 15591
+ 15447 1
+ 51 15583
= 15593 15594
spec 14080 15429 14081
spec 15595 51 15596
subst 15449 15451 15431 15592 15597
s 15430
= 1 15448
+ 15430 0
s 15601
+ 15447 0
s 15603
= 15604 193
add0 15430
law 15606
refl 15602
law 15608
subst 15605 15601 15430 15607 15609
addS 15430 0
law 15611
subst 15449 15602 15599 15610 15612
refl 15440
law 15614
subst 15600 15440 15599 15613 15615
= 15437 193
= 15436 1
+ 1 15414
+ 1 15619
+ 51 15620
* 216 15621
+ 5 339
+ 5 15623
+ 51 15624
* 12267 15625
= 15626 1
+ 1 15425
+ 15621 15628
+ 5 15442
+ 15625 15630
= 15631 1
+ 15620 15628
+ 51 15633
+ 15624 15630
+ 51 15635
= 15636 216
= 15635 1
+ 15619 15628
+ 1 15639
+ 15623 15630
+ 5 15641
= 15642 8
= 15641 1
+ 15414 15628
+ 1 15645
+ 339 15630
+ 5 15647
= 15648 8
+ 339 8
+ 5 15486
= 15650 15651
spec 15493 1 15494
spec 15652 15425 15653
refl 15646
law 15655
subst 15649 15645 15427 15654 15656
+ 15623 1
= 15658 15651
spec 22 15414 5400
spec 15659 15628 15660
subst 15644 15646 15428 15657 15661
refl 15640
law 15663
subst 15643 15639 15428 15662 15664
+ 15624 1
+ 5 15658
= 15666 15667
spec 22 15619 5400
spec 15668 15628 15669
subst 15638 15640 15429 15665 15670
refl 15634
law 15672
subst 15637 15633 15429 15671 15673
+ 15625 1
+ 51 15666
= 15675 15676
spec 14080 15620 14081
spec 15677 15628 15678
subst 15632 15634 15430 15674 15679
* 51 15621
* 1 15621
+ 15681 15682
* 51 15625
* 5 15625
+ 15684 15685
= 15686 1
+ 15621 15682
+ 15625 15685
= 15689 15675
= 15685 1
* 1 15620
+ 52 15692
* 5 15624
+ 12105 15694
= 15695 1
+ 1 15692
+ 5 15694
= 15698 8
= 15694 1
* 1 15619
+ 15414 15701
* 5 15623
+ 339 15703
= 15704 15486
* 5 8
+ 339 59
= 15706 15707
spec 73 1 12158
spec 15708 15414 15709
refl 15702
law 15711
subst 15705 15701 15424 15710 15712
spec 15708 15619 15709
subst 15700 15702 15425 15713 15714
refl 15697
law 15716
subst 15699 15692 15425 15715 15717
+ 1 15694
= 15695 15719
refl 15693
law 15721
subst 15720 52 1 12166 15722
subst 15696 15697 15628 15718 15723
spec 12173 15620 12174
subst 15691 15693 15628 15724 15725
refl 15688
law 15727
subst 15690 15682 15628 15726 15728
+ 1 15685
= 15686 15730
= 15684 1
* 51 15620
+ 14189 15733
* 51 15624
+ 14189 15735
= 15736 1
+ 51 15733
+ 51 15735
= 15739 216
= 15735 1
* 51 15619
+ 55 15742
* 51 15623
+ 12543 15744
= 15745 1
+ 1 15742
+ 5 15744
= 15748 8
= 15744 1
* 51 15414
+ 55 15751
* 51 339
+ 12543 15753
= 15754 1
+ 1 15751
+ 5 15753
= 15757 8
spec 56 15414 1411
refl 15756
law 15760
subst 15758 15751 15414 15759 15761
+ 1 15753
= 15754 15763
refl 15752
law 15765
subst 15764 55 1 12624 15766
subst 15755 15756 15619 15762 15767
spec 13491 1 13492
spec 13490 15414 15769
subst 15750 15752 15619 15768 15770
refl 15747
law 15772
subst 15749 15742 15619 15771 15773
+ 1 15744
= 15745 15775
refl 15743
law 15777
subst 15776 55 1 12624 15778
subst 15746 15747 15620 15774 15779
spec 13490 15619 15769
subst 15741 15743 15620 15780 15781
refl 15738
law 15783
subst 15740 15733 15620 15782 15784
+ 1 15735
= 15736 15786
refl 15734
law 15788
subst 15787 14189 51 14204 15789
subst 15737 15738 15621 15785 15790
spec 14211 15620 14212
subst 15732 15734 15621 15791 15792
refl 15683
law 15794
subst 15731 15681 15621 15793 15795
subst 15687 15688 15629 15729 15796
spec 12271 1 12272
spec 12270 15621 15798
subst 15627 15683 15629 15797 15799
subst 15627 15629 15430 15680 15800
* 216 15432
* 12267 15435
= 15803 12268
= 15435 1
* 216 216
* 12267 12267
= 15807 1
+ 216 15619
spec 14079 15619 14652
* 1 216
+ 14209 15811
* 51 12267
* 5 12267
+ 15813 15814
= 15815 1
+ 216 15811
+ 12267 15814
= 15818 14078
= 15814 1
+ 52 15414
+ 12105 339
+ 1 339
= 15822 15823
refl 15821
law 15825
subst 15824 52 1 12166 15826
spec 12173 1 12174
subst 15820 15821 15619 15827 15828
refl 15817
law 15830
subst 15819 15811 15619 15829 15831
+ 1 15814
= 15815 15833
= 15813 1
+ 14189 12543
= 15836 1
+ 51 55
+ 51 12543
= 15839 216
refl 15838
law 15841
subst 15840 55 1 12624 15842
+ 1 12543
= 15836 15844
refl 14210
law 15846
subst 15845 14189 51 14204 15847
subst 15837 15838 216 15843 15848
spec 14211 1 14212
subst 15835 14210 216 15849 15850
refl 15812
law 15852
subst 15834 14209 216 15851 15853
subst 15816 15817 15809 15832 15854
spec 12270 216 15798
subst 15808 15812 15809 15855 15856
subst 15808 15809 15621 15810 15857
* 216 193
* 12267 6
= 15860 12268
refl 15859
law 15862
subst 15861 193 216 14675 15863
* 1 6
= 15435 15865
refl 15432
law 15867
subst 15866 193 216 14675 15868
subst 15805 15859 15806 15864 15869
subst 15805 15806 15621 15858 15870
refl 15802
law 15872
subst 15804 15432 15621 15871 15873
* 1 15435
= 15436 15875
refl 15433
law 15877
subst 15876 193 216 14675 15878
subst 15618 15802 15622 15874 15879
subst 15618 15622 15430 15801 15880
refl 15434
law 15882
subst 15617 15433 15430 15881 15883
subst 15439 15599 15440 15616 15884
subst 15439 15440 15431 15598 15885
subst 15438 15434 15431 15886 15883
+ 51 216
+ 51 15619
* 15888 15889
+ 51 12267
+ 51 15623
* 15891 15892
= 15893 1
+ 1 15628
+ 51 15895
+ 15889 15896
+ 5 15630
+ 51 15898
+ 15892 15899
= 15900 1
+ 15619 15896
+ 51 15902
+ 15623 15899
+ 51 15904
= 15905 216
= 15904 1
+ 15414 15896
+ 1 15908
+ 339 15899
+ 5 15910
= 15911 8
= 15910 1
+ 15414 15895
+ 51 15914
+ 339 15898
+ 51 15916
= 15917 216
= 15916 1
spec 15652 15628 15653
subst 15919 15646 15428 15657 15920
refl 15915
law 15922
subst 15918 15914 15428 15921 15923
spec 15488 15895 15495
subst 15913 15915 15456 15924 15925
refl 15909
law 15927
subst 15912 15908 15456 15926 15928
spec 15659 15896 15660
subst 15907 15909 15457 15929 15930
subst 15907 15457 15430 15458 15931
refl 15903
law 15933
subst 15906 15902 15430 15932 15934
+ 15892 1
+ 51 15658
= 15936 15937
spec 14080 15619 14081
spec 15938 15896 15939
subst 15901 15903 15431 15935 15940
* 51 15889
* 216 15889
+ 15942 15943
* 51 15892
* 12267 15892
+ 15945 15946
= 15947 1
+ 15889 15943
+ 15892 15946
= 15950 15936
= 15946 1
+ 1 15424
+ 15889 15953
+ 5 15441
+ 15892 15955
= 15956 1
+ 15619 15953
+ 51 15958
+ 15623 15955
+ 51 15960
= 15961 216
= 15960 1
+ 15414 15953
+ 1 15964
+ 339 15955
+ 5 15966
= 15967 8
spec 15652 15424 15653
refl 15965
law 15970
subst 15968 15964 15628 15969 15971
spec 15659 15953 15660
subst 15963 15965 15895 15972 15973
refl 15959
law 15975
subst 15962 15958 15895 15974 15976
spec 15938 15953 15939
subst 15957 15959 15896 15977 15978
* 1 15889
+ 15942 15980
* 5 15892
+ 15945 15982
= 15983 1
+ 15889 15980
+ 15892 15982
= 15986 15936
= 15982 1
+ 52 15701
+ 12105 15703
= 15990 1
+ 1 15701
+ 5 15703
= 15993 8
refl 15992
law 15995
subst 15994 15701 15424 15710 15996
+ 1 15703
= 15990 15998
refl 15989
law 16000
subst 15999 52 1 12166 16001
subst 15991 15992 15953 15997 16002
spec 12173 15619 12174
subst 15988 15989 15953 16003 16004
refl 15985
law 16006
subst 15987 15980 15953 16005 16007
+ 1 15982
= 15983 16009
= 15945 1
+ 14189 15742
+ 14189 15744
= 16013 1
+ 51 15742
+ 51 15744
= 16016 216
refl 16015
law 16018
subst 16017 15742 15619 15771 16019
= 16013 15775
refl 16012
law 16022
subst 16021 14189 51 14204 16023
subst 16014 16015 15889 16020 16024
spec 14211 15619 14212
subst 16011 16012 15889 16025 16026
refl 15981
law 16028
subst 16010 15942 15889 16027 16029
subst 15984 15985 15954 16008 16030
spec 12270 15889 15798
subst 15952 15981 15954 16031 16032
subst 15952 15954 15896 15979 16033
refl 15949
law 16035
subst 15951 15943 15896 16034 16036
+ 1 15946
= 15947 16038
refl 15944
law 16040
subst 16039 15942 15889 16027 16041
subst 15948 15949 15897 16037 16042
* 15891 1
+ 55 12268
= 16044 16045
spec 12271 216 12272
spec 16046 15889 16047
subst 15894 15944 15897 16043 16048
subst 15894 15897 15431 15941 16049
* 193 1
s 16051
* 15888 16052
* 15891 15421
= 16054 16044
= 15421 1
+ 15619 51
+ 15623 51
= 16058 1
+ 51 15414
+ 1 16060
spec 13523 15414 13525
+ 15414 51
+ 1 16063
+ 339 51
+ 5 16065
= 16066 8
= 15486 15823
spec 15 15414 1411
spec 16068 51 16069
refl 16064
law 16071
subst 16067 16063 16060 16070 16072
spec 15659 51 15660
subst 16059 16064 16061 16073 16074
subst 16059 16061 15889 16062 16075
s 15619
= 1 16058
+ 15619 0
s 16079
+ 15623 0
s 16081
= 16082 193
add0 15619
law 16084
refl 16080
law 16086
subst 16083 16079 15619 16085 16087
addS 15619 0
law 16089
subst 16059 16080 16077 16088 16090
refl 16057
law 16092
subst 16078 16057 16077 16091 16093
= 15421 193
= 15420 1
* 216 1
* 12267 5
= 16098 1
+ 55 15414
+ 12543 339
= 16101 15823
refl 16100
law 16103
subst 16102 55 1 12624 16104
spec 12270 1 15798
subst 16099 16100 15619 16105 16106
= 15420 64
refl 16051
law 16109
subst 16108 193 216 14675 16110
subst 16096 16097 15619 16107 16111
refl 16052
law 16113
subst 16095 16051 15619 16112 16114
subst 16056 16077 16057 16094 16115
subst 16056 16057 15889 16076 16116
refl 16053
law 16118
subst 16055 16052 15889 16117 16119
* 1 15421
= 15422 16121
s 193
= 15419 1
+ 216 51
+ 12267 51
= 16126 1
+ 51 14656
+ 51 14624
= 16129 216
refl 16128
law 16131
subst 16130 14656 216 14658 16132
spec 14079 51 14652
subst 16127 16128 15888 16133 16134
s 216
= 1 16126
+ 216 0
s 16138
+ 12267 0
s 16140
= 16141 193
add0 216
law 16143
refl 16139
law 16145
subst 16142 16138 216 16144 16146
addS 216 0
law 16148
subst 16127 16139 16136 16147 16149
refl 16125
law 16151
subst 16137 16125 16136 16150 16152
= 15419 193
refl 16123
law 16155
subst 16154 193 216 14675 16156
subst 16124 16136 16125 16153 16157
subst 16124 16125 15888 16135 16158
* 16123 16052
refl 16160
law 16161
subst 16122 16123 15888 16159 16162
subst 15423 16053 15890 16120 16163
subst 15423 15890 15431 16050 16164
subst 15423 15431 15434 15887 16165
subst 15417 193 5 15418 16166
mp 15410 15411 16167
intro 16168
mp 15407 1411 16169
intro 16170
gen 16171
mp 196 15400 16172
intro 16173
dne 16174
intro 16175
gen 16176
mp 347 15398 16177
intro 16178
spec 198 1 1411
= 0 1
imp 16181 89
imp 229 16182
spec 189 0 1411
spec 16183 1 16184
mp 229 16185 1411
subst 2335 1 0 1411 2438
mp 16181 16186 16187
intro 16188
mp 192 16180 16189
intro 16190
gen 16191
mp 338 16179 16192
intro 16193
imp 316 89
all 16195
= 10675 17
imp 16197 89
all 16198
imp 16199 89
imp 16200 89
imp 616 16201
imp 16202 89
imp 16203 89
all 16204
imp 16205 89
* 193 5
spec 300 16207 1411
spec 16206 17 16208
imp 624 89
all 16210
imp 16211 89
spec 16210 1 1411
imp 10682 624
* 381 1
+ 16215 5
= 16216 512
imp 16217 89
all 16218
imp 16219 89
imp 16220 89
imp 9551 16221
imp 16222 89
imp 16223 9969
all 16224
= 309 519
imp 16226 89
all 16227
imp 16228 89
imp 16229 89
imp 307 16230
imp 16231 89
= 519 318
imp 16233 89
all 16234
imp 16235 89
imp 16236 89
imp 307 16237
imp 16238 89
imp 16232 16239
all 16240
all 16241
spec 329 112 1411
spec 16242 17 16243
spec 16225 5 16244
spec 16214 1 16245
mp 316 16246 1411
mp 325 16213 16247
intro 16248
mp 16212 1411 16249
intro 16250
gen 16251
mp 16196 16209 16252
intro 16253
dne 16254
gen 16255
gen 16256
gen 16257
mp 336 16194 16258
intro 16259
mp 315 1411 10817
intro 16261
dne 16262
mp 307 1411 16263
mp 313 1411 1411
intro 16265
intro 16266
mp 315 1411 16267
intro 16268
dne 16269
spec 464 1 1411
= 364 1
= 1 10830
subst 16273 309 127 1411 10841
subst 16272 309 318 10842 16274
mp 319 16271 16275
intro 16276
mp 466 1411 16277
intro 16278
gen 16279
mp 312 16270 16280
intro 16281
dne 16282
mp 322 16264 16283
intro 16284
intro 16285
gen 16286
gen 16287
gen 16288
gen 16289
mp 330 16260 16290
intro 16291
= 289 168
imp 16293 89
all 16294
imp 16295 89
imp 16296 89
imp 287 16297
imp 16298 89
imp 16299 89
all 16300
imp 16301 89
imp 299 16302
all 16303
= 7 168
imp 16305 89
all 16306
imp 16307 89
+ 15401 5
= 16309 0
imp 16310 89
all 16311
imp 16312 89
imp 16313 89
imp 16308 16314
imp 16315 89
imp 16316 89
all 16317
imp 16318 89
ind 299
+ 58 0
= 16321 0
imp 16322 89
all 16323
imp 16324 89
imp 16325 89
imp 220 16326
imp 16327 89
spec 16317 0 1411
mp 220 1411 14589
* 193 0
+ 16331 0
= 16332 0
spec 16323 0 1411
* 6 0
+ 16335 0
= 16336 1
mul0 193
law 16338
add0 16331
law 16340
subst 16337 16331 0 16339 16341
mp 16333 16334 16342
intro 16343
mp 16325 16330 16344
intro 16345
mp 16328 16329 16346
intro 16347
mp 16319 16320 16348
+ 571 5
= 16350 283
imp 16351 89
all 16352
imp 16353 89
imp 16354 89
imp 13692 16355
imp 16356 89
imp 16357 89
all 16358
imp 16359 89
mp 293 1411 1411
intro 16361
intro 16362
mp 295 1411 16363
intro 16364
dne 16365
+ 10879 5
= 16367 561
imp 16368 89
all 16369
imp 16370 89
imp 16371 89
imp 13787 16372
imp 16373 89
imp 16374 89
all 16375
imp 16376 89
= 6 283
imp 16378 89
s 168
+ 16380 1
= 16381 561
imp 16382 89
all 16383
imp 16384 89
+ 571 168
= 16386 283
imp 16387 89
all 16388
imp 16389 89
imp 16390 89
imp 16385 16391
imp 16392 89
spec 16375 6 1411
imp 14623 89
s 283
+ 16396 1
= 16397 5
imp 16398 89
all 16399
imp 16400 89
imp 16395 16401
imp 9994 16402
spec 210 6 1411
spec 16403 283 16404
mp 9937 16405 1411
mp 16379 16406 1411
mp 16385 1411 16407
+ 288 6
= 16409 168
spec 16388 1 1411
+ 568 168
= 16412 1
s 289
s 10864
= 16415 193
refl 16414
law 16417
subst 16416 289 17 1411 16418
addS 288 5
law 16420
subst 16413 16414 168 16419 16421
mp 16410 16411 16422
intro 16423
mp 16390 16408 16424
intro 16425
mp 16393 16394 16426
intro 16427
mp 16377 1411 16428
intro 16429
+ 571 0
= 16431 283
imp 16432 89
all 16433
imp 16434 89
imp 16435 89
imp 11643 16436
imp 16437 89
spec 16375 0 1411
spec 220 112 1411
mp 11643 1411 16440
* 283 193
+ 16442 0
= 16443 168
spec 16433 193 1411
+ 11309 0
= 16446 1
+ 288 283
= 11149 1
+ 64 1
+ 64 168
= 16450 16451
= 1 561
= 1 168
refl 6
law 16455
subst 16454 6 283 1411 16456
refl 283
law 16458
subst 16453 283 6 16457 16459
+ 58 6
refl 16461
law 16462
subst 16452 6 283 16460 16463
subst 16449 16409 168 16422 16464
mulS 283 1
law 16466
add0 16442
law 16468
subst 16447 16442 16448 16467 16469
subst 16447 16448 168 16465 16470
mp 16444 16445 16471
intro 16472
mp 16435 16441 16473
intro 16474
mp 16438 16439 16475
intro 16476
mp 16377 1411 16477
intro 16478
mp 16379 16430 16479
intro 16480
dne 16481
mp 16377 1411 16482
intro 16483
gen 16484
mp 292 16366 16485
intro 16486
dne 16487
intro 16488
mp 295 1411 11038
intro 16490
dne 16491
mp 287 16489 16492
mp 16360 1411 16493
intro 16494
gen 16495
mp 298 1411 16496
intro 16497
dne 16498
intro 16499
gen 16500
mp 16304 16349 16501
gen 16502
mp 301 16292 16503
intro 16504
= 8 283
imp 16506 89
all 16507
imp 16508 89
imp 16509 268
imp 229 16510
all 16511
imp 16512 272
imp 16513 89
imp 16514 89
imp 229 16515
imp 16516 89
imp 16517 89
all 16518
imp 16519 89
imp 280 16520
all 16521
= 8 0
imp 16523 89
all 16524
imp 16525 89
imp 16526 268
imp 229 16527
all 16528
imp 16529 200
imp 16530 89
imp 16531 89
imp 229 16532
imp 16533 89
imp 16534 89
all 16535
imp 16536 89
ind 280
= 59 168
imp 16539 89
all 16540
imp 16541 89
imp 16526 16542
imp 229 16543
all 16544
imp 102 89
imp 16545 16546
imp 16547 89
imp 16548 89
imp 220 16549
imp 16550 89
spec 16535 193 1411
= 216 0
imp 16553 89
all 16554
imp 16555 89
spec 181 0 1411
imp 108 229
imp 225 16558
all 16559
spec 125 51 1411
spec 16560 1 16561
spec 16559 0 16562
mp 229 16563 1411
mp 16526 16564 1411
mp 16556 16557 16565
intro 16566
dne 16567
intro 16568
intro 16569
gen 16570
mp 16545 1411 16571
mp 102 16572 10657
intro 16573
mp 16548 16330 16574
intro 16575
mp 16551 16552 16576
intro 16577
mp 16537 16538 16578
= 8 561
imp 16580 89
all 16581
imp 16582 89
imp 16583 268
imp 229 16584
all 16585
imp 635 89
imp 16586 16587
imp 16588 89
imp 16589 89
imp 229 16590
imp 16591 89
imp 16592 89
all 16593
imp 16594 89
* 5 168
= 216 16596
imp 16597 89
all 16598
imp 16599 89
* 17 283
= 59 16601
imp 16602 89
all 16603
imp 16604 89
imp 16509 16605
imp 229 16606
all 16607
= 113 16596
imp 16609 89
all 16610
imp 16611 89
imp 16612 89
imp 16608 16613
imp 16614 89
imp 16615 89
imp 16600 16616
imp 16617 89
spec 16593 15865 1411
= 216 168
imp 16620 89
all 16621
imp 16622 89
spec 236 1 1411
spec 235 6 16624
mp 229 16625 1411
spec 220 5 1411
mp 16623 16626 16627
mp 16600 1411 16628
imp 16454 89
= 70 112
imp 16631 89
all 16632
imp 16633 89
= 70 148
imp 16635 89
all 16636
imp 16637 89
imp 16634 16638
spec 249 1 1411
spec 248 5 16640
spec 16639 168 16641
imp 363 416
imp 229 16643
spec 16644 1 1411
mp 229 16645 1411
spec 251 17 13909
spec 209 168 11415
mp 16509 16648 1411
mp 16630 16649 1411
mp 287 16647 16650
mp 264 16646 16651
mp 268 16642 16652
mp 16605 1411 16653
intro 16654
= 64 16596
spec 16603 5 1411
= 7650 16601
subst 2335 1 168 1411 2438
* 1 283
= 288 16660
spec 66 168 1411
spec 16661 5 16662
subst 16658 168 1 16659 16663
mp 16656 16657 16664
intro 16665
mp 16605 1411 16666
intro 16667
mp 16630 16655 16668
intro 16669
dne 16670
intro 16671
intro 16672
gen 16673
mp 16608 1411 16674
= 8 16596
imp 16676 89
all 16677
imp 16678 89
spec 9693 1 9694
spec 11582 15865 16680
mp 121 16681 1411
spec 259 1 1411
spec 258 6 16683
mp 16623 16684 16627
mp 16679 16682 16685
mp 16612 16675 16686
intro 16687
mp 16615 16629 16688
intro 16689
mp 16618 16619 16690
intro 16691
intro 16692
mp 121 1411 1411
intro 16694
intro 16695
mp 273 1411 16696
intro 16697
dne 16698
mp 121 16693 16699
intro 16700
mp 271 1411 1411
intro 16702
intro 16703
mp 273 1411 16704
intro 16705
dne 16706
mp 271 16701 16707
intro 16708
mp 274 1411 1411
intro 16710
intro 16711
mp 276 1411 16712
intro 16713
dne 16714
mp 274 16709 16715
intro 16716
mp 276 1411 9894
intro 16718
dne 16719
mp 229 16717 16720
intro 16721
mp 277 16722 1411
mp 16595 1411 16723
intro 16724
gen 16725
mp 279 1411 16726
intro 16727
dne 16728
intro 16729
gen 16730
mp 16522 16579 16731
gen 16732
mp 282 16505 16733
intro 16734
+ 12108 1
= 16736 69
imp 16737 89
all 16738
imp 16739 89
= 25 12108
imp 16741 89
all 16742
imp 16743 89
= 113 12891
imp 16745 89
all 16746
imp 16747 89
+ 12891 1
= 16749 5
imp 16750 89
all 16751
imp 16752 89
imp 16753 121
imp 16748 16754
spec 11583 12105 11584
spec 16755 59 16756
= 5 12105
spec 11422 12105 11423
= 1 12108
refl 12105
law 16761
subst 16760 12105 5 12130 16762
mp 16758 16759 16763
mp 16744 16757 16764
= 16749 148
imp 16766 89
all 16767
imp 16768 89
imp 229 16769
imp 13718 16770
= 147 894
imp 16772 89
all 16773
imp 16774 89
imp 108 16775
imp 11635 16776
all 16777
= 1755 112
imp 16779 89
all 16780
imp 16781 89
+ 5277 1
= 16783 148
imp 16784 89
all 16785
imp 16786 89
imp 108 16787
imp 16782 16788
all 16789
all 16790
spec 157 5 1411
spec 16791 5 16792
spec 16778 51 16793
spec 16771 1 16794
mp 9929 16795 9931
mp 229 16796 1411
mp 16740 16765 16797
intro 16798
gen 16799
gen 16800
mp 260 16735 16801
intro 16802
+ 14626 1
= 16804 14624
imp 16805 89
all 16806
imp 16807 89
= 8239 18
imp 16809 89
all 16810
imp 16811 89
imp 16812 11580
all 16813
spec 166 5 1411
spec 16814 1 16815
spec 164 51 16816
= 169 14624
imp 16818 89
all 16819
imp 16820 89
= 16804 168
imp 16822 89
all 16823
imp 16824 89
+ 13042 1
= 16826 283
imp 16827 89
all 16828
imp 16829 89
= 16826 5
imp 16831 89
all 16832
imp 16833 89
imp 9994 16834
imp 16830 16835
+ 12279 1
= 16837 17
imp 16838 89
all 16839
imp 16840 89
= 16837 5
imp 16842 89
all 16843
imp 16844 89
imp 108 16845
imp 16841 16846
all 16847
spec 125 14624 1411
spec 16848 6 16849
spec 16836 14656 16850
= 14624 6
imp 14628 16834
spec 110 14624 1411
spec 16853 6 16854
subst 16454 6 12267 14645 16456
subst 14628 12267 6 16856 14625
mp 16852 16855 16857
mp 16825 16851 16858
= 7 14624
imp 16860 89
all 16861
imp 16862 89
= 665 168
imp 16864 89
all 16865
imp 16866 89
imp 186 9994
imp 16867 16868
spec 10007 193 10008
spec 16869 14656 16870
mp 173 16871 1411
= 193 14656
imp 14655 186
spec 110 193 1411
spec 16874 14656 16875
subst 14659 14656 216 14658 14673
subst 14655 216 14656 16877 14675
mp 16873 16876 16878
mp 16863 16872 16879
mp 16821 16859 16880
mp 16808 16817 16881
intro 16882
gen 16883
gen 16884
mp 253 16803 16885
intro 16886
= 896 348
imp 16888 89
all 16889
imp 16890 89
* 112 64
= 16892 69
spec 16889 64 1411
* 127 7788
= 16895 1
* 238 5
* 894 17
= 16898 7650
refl 16897
law 16900
subst 16899 238 17 1411 16901
= 1 16898
spec 13396 1 13397
spec 7732 5 16904
subst 16903 16897 16892 16905 16901
subst 16896 16897 69 16902 16906
mp 16893 16894 16907
intro 16908
mp 16891 1411 16909
intro 16910
gen 16911
mp 241 1411 16912
intro 16913
dne 16914
intro 16915
gen 16916
gen 16917
gen 16918
mp 250 16887 16919
intro 16920
+ 14189 1
= 16922 69
imp 16923 89
all 16924
imp 16925 89
= 216 14189
imp 16927 89
all 16928
imp 16929 89
= 16922 5
imp 16931 89
all 16932
imp 16933 89
imp 16934 229
imp 16930 16935
spec 16560 14189 16561
spec 16936 59 16937
= 51 14189
= 51 1
imp 16940 229
spec 110 51 1411
spec 16941 14189 16942
= 1 14189
refl 14189
law 16945
subst 16944 14189 51 14204 16946
mp 16939 16943 16947
mp 16930 16938 16948
= 16922 148
imp 16950 89
all 16951
imp 16952 89
imp 229 16953
imp 493 16954
= 11655 894
imp 16956 89
all 16957
imp 16958 89
imp 108 16959
imp 359 16960
all 16961
spec 11670 5 11671
spec 16962 51 16963
spec 16955 1 16964
mp 225 16965 1411
mp 229 16966 1411
mp 16926 16949 16967
intro 16968
intro 16969
gen 16970
gen 16971
mp 237 16921 16972
intro 16973
imp 97 220
spec 175 0 1411
spec 16975 1 16976
mp 97 16977 13674
gen 16978
mp 221 16974 16979
intro 16980
spec 10007 1 10008
spec 13668 5 16982
spec 10419 1 10420
mp 108 16984 1411
mp 187 16985 1411
mp 186 16983 16986
mp 204 16987 1411
mp 9985 9986 16988
intro 16989
dne 16990
intro 16991
intro 16992
gen 16993
gen 16994
mp 215 16981 16995
intro 16996
mp 192 16180 1411
= 562 112
imp 16999 89
all 17000
imp 17001 89
spec 17000 1 1411
+ 561 5
= 17004 1
= 1 133
refl 135
law 17007
subst 17006 135 17 1411 17008
subst 2068 17 135 17009 2196
= 17004 128
+ 51 6894
+ 112 193
+ 127 6
= 1 17014
= 17014 1
+ 112 216
+ 127 12267
= 17018 1
+ 51 113
+ 51 6730
= 17021 216
refl 17020
law 17023
subst 17022 113 6894 6929 17024
+ 127 216
+ 51 128
= 17026 17027
spec 8074 51 8075
spec 17028 1 17029
subst 17019 17020 17012 17025 17030
= 17014 128
refl 17013
law 17033
subst 17032 193 216 14675 17034
subst 17016 17017 17012 17031 17035
subst 17015 17013 17012 17036 17034
+ 12846 1
+ 12250 5
= 17039 1
+ 12250 1
= 17041 17027
spec 14080 112 14081
spec 17042 1 17043
subst 17040 17020 17012 17025 17044
= 17004 13
refl 665
law 17047
subst 17046 283 12846 13060 17048
subst 17005 17038 17012 17045 17049
subst 17005 17012 17013 17037 17050
subst 17011 193 5 15418 17051
subst 17005 135 17 17010 17052
mp 13663 17003 17053
intro 17054
mp 17002 1411 17055
intro 17056
gen 17057
mp 196 16998 17058
intro 17059
dne 17060
mp 13666 1411 17061
intro 17062
= 112 113
= 1 13046
refl 14631
law 17066
subst 17065 14631 17 15041 17067
subst 17064 0 1 16187 17068
subst 2108 25 5 1411 17069
mp 37 1411 17070
intro 17071
dne 17072
mp 13666 1411 17073
intro 17074
mp 192 17063 17075
intro 17076
dne 17077
mp 13666 1411 17078
intro 17079
gen 17080
mp 107 1411 17081
intro 17082
dne 17083
intro 17084
intro 17085
gen 17086
gen 17087
mp 211 16997 17088
intro 17089
imp 186 89
= 8 168
imp 17092 89
all 17093
imp 17094 89
imp 17091 17095
all 17096
imp 206 17097
all 17098
imp 97 89
imp 17100 16526
all 17101
ind 206
mp 97 1411 13674
intro 17104
dne 17105
intro 17106
gen 17107
mp 17102 17103 17108
= 25 283
imp 17110 89
all 17111
imp 17112 89
spec 175 1 1411
spec 174 17 17114
imp 16587 363
spec 17116 1 1411
= 562 6
imp 17118 89
all 17119
imp 17120 89
imp 635 17121
spec 175 17 1411
spec 17122 1 17123
mp 121 17124 1411
subst 10004 193 5 15418 17125
mp 13666 1411 17126
intro 17127
mp 272 17117 17128
mp 264 17115 17129
subst 16583 193 5 15418 17130
mp 17113 1411 17131
intro 17132
gen 17133
mp 196 16998 17134
intro 17135
dne 17136
mp 17095 1411 17137
intro 17138
spec 97 6 1411
subst 16509 0 1 16187 17140
mp 17095 1411 17141
intro 17142
mp 192 17139 17143
intro 17144
dne 17145
intro 17146
gen 17147
intro 17148
gen 17149
mp 17099 17109 17150
mp 207 17090 17151
intro 17152
= 193 0
imp 17154 89
= 6 193
imp 17156 89
all 17157
imp 17158 89
imp 17155 17159
imp 198 17160
all 17161
= 0 0
imp 17163 89
= 0 193
imp 17165 89
all 17166
imp 17167 89
imp 17164 17168
ind 198
refl 0
law 17171
mp 17163 1411 17172
intro 17173
dne 17174
intro 17175
mp 17169 17170 17176
= 193 193
spec 17157 1 1411
refl 193
law 17180
mp 17178 17179 17181
intro 17182
intro 17183
intro 17184
gen 17185
mp 17162 17177 17186
mp 199 17153 17187
intro 17188
mp 186 16983 1411
spec 110 1 1411
spec 109 5 17191
subst 2207 5 1 1411 2323
mp 2335 17192 17193
mp 204 17190 17194
mp 9985 9986 17195
intro 17196
intro 17197
gen 17198
gen 17199
mp 190 17189 17200
intro 17201
nz 1
law 17203
+ 5 193
= 17205 14629
+ 1 6
= 17207 14661
= 6 0
imp 17208 17209
+ 1 168
= 17211 13
= 168 5
imp 17212 17213
all 17214
spec 46 193 1411
spec 17215 0 17216
spec 17210 5 17217
+ 17 6
= 17219 1
= 1 14631
refl 14629
law 17222
subst 17221 14629 5 14635 17223
subst 14607 5 14629 17224 1411
+ 17 12267
= 17226 1
+ 17 216
= 17228 14617
spec 12353 51 12354
spec 17229 1 17230
subst 17227 13522 14604 14615 17231
= 17219 25
refl 17205
law 17234
subst 17233 193 216 14675 17235
subst 17220 13521 14604 17232 17236
subst 17220 14604 7 14650 17237
subst 17220 7 14629 17225 17238
mp 17206 17218 17239
mp 17154 17204 17240
mp 89 1411 17241
intro 17242
gen 17243
mp 179 1411 17244
intro 17245
dne 17246
intro 17247
gen 17248
mp 182 17202 17249
intro 17250
spec 16865 1 1411
+ 283 5
= 17253 193
= 1 135
refl 25
law 17256
subst 17255 25 5 1411 17257
subst 2207 5 25 17258 2323
= 17253 1
+ 51 42
s 25
s 135
= 1 17263
= 17263 1
+ 42 51
+ 8819 51
= 17267 1
+ 1 14608
spec 13523 17 13525
+ 1 14626
+ 5 13042
= 17272 8
refl 17271
law 17274
subst 17273 14626 14608 15036 17275
+ 8819 1
= 17277 8210
spec 22 17 5400
spec 17278 51 17279
subst 17268 17271 17269 17276 17280
subst 17268 17269 17261 17270 17281
s 42
= 1 17267
+ 42 0
s 17285
+ 8819 0
s 17287
= 17288 193
add0 42
law 17290
refl 17286
law 17292
subst 17289 17285 42 17291 17293
addS 42 0
law 17295
subst 17268 17286 17283 17294 17296
refl 17266
law 17298
subst 17284 17266 17283 17297 17299
= 17263 193
refl 17262
law 17302
subst 17301 25 42 8849 17303
subst 17265 17283 17266 17300 17304
subst 17265 17266 17261 17282 17305
subst 17264 17262 17261 17306 17303
+ 12846 5
= 17308 1
+ 51 135
= 17310 216
refl 14617
law 17312
subst 17311 25 42 8849 17313
= 17038 17020
spec 14080 17 14081
spec 17315 1 17316
subst 17309 14617 17261 17314 17317
= 17253 13
refl 169
law 17320
subst 17319 168 14608 15051 17321
subst 17260 14616 17261 17318 17322
subst 17260 17261 17262 17307 17323
subst 17254 25 5 17259 17324
mp 170 17252 17325
intro 17326
mp 16867 1411 17327
intro 17328
gen 17329
mp 107 1411 17330
intro 17331
dne 17332
intro 17333
gen 17334
gen 17335
mp 176 17251 17336
intro 17337
spec 130 1 1411
+ 113 5
= 17340 18
= 8239 113
= 6730 112
imp 17342 17343
= 9306 8
= 847 5
imp 17345 17346
all 17347
spec 40 113 1411
spec 17348 17 17349
spec 17344 5 17350
+ 6730 17
= 17352 1
+ 1 8819
+ 133 5
= 1 17355
= 17355 1
+ 739 5
= 17358 1
+ 5 6894
spec 32 112 12369
+ 17 6730
= 17362 25
refl 8210
law 17364
subst 17363 113 6894 6929 17365
+ 739 1
= 17367 8082
spec 8032 112 8033
spec 17368 1 17369
subst 17359 8210 17360 17366 17370
subst 17359 17360 17354 17361 17371
= 17355 13
refl 159
law 17374
subst 17373 135 8819 9105 17375
subst 17357 17277 17354 17372 17376
subst 17356 159 17354 17377 17375
+ 6894 5
+ 6896 17
= 17380 1
+ 1 135
= 8093 8
refl 17382
law 17384
subst 17383 135 8819 9105 17385
+ 6896 1
= 17387 8213
spec 22 112 5400
spec 17388 5 17389
subst 17381 17382 17354 17386 17390
= 17352 42
refl 17340
law 17393
subst 17392 113 6894 6929 17394
subst 17353 17379 17354 17391 17395
subst 17353 17354 159 17378 17396
subst 17353 159 18 1411 17397
mp 17341 17351 17398
mp 114 17339 17399
intro 17400
mp 132 1411 17401
intro 17402
gen 17403
mp 162 1411 17404
intro 17405
dne 17406
intro 17407
gen 17408
gen 17409
gen 17410
mp 167 17338 17411
intro 17412
+ 6102 1
= 17414 146
imp 17415 89
all 17416
imp 17417 89
+ 919 1
= 17419 6102
imp 17420 89
all 17421
imp 17422 89
+ 7652 896
+ 6102 17424
= 17425 146
spec 17421 17424 1411
+ 878 64
+ 919 17428
= 17429 7670
= 1 1502
refl 475
law 17432
subst 17431 475 127 1411 17433
subst 10832 127 475 17434 10834
* 1502 5
+ 878 17436
+ 919 17437
* 1502 1
= 17438 17439
= 1 6730
refl 113
law 17442
subst 17441 113 17 1411 17443
subst 2068 17 113 17444 2196
= 17438 1
+ 7652 6172
+ 6257 17447
+ 64 17448
* 475 113
* 1502 6730
= 1 17451
= 17451 1
+ 5 364
* 17454 6894
+ 17 512
* 17456 6896
= 17457 1
+ 64 7652
+ 17459 7123
+ 7788 878
+ 17461 7126
= 17462 1
+ 7652 7123
+ 64 17464
+ 878 7126
+ 7788 17466
= 17467 12731
+ 878 7025
+ 5285 14065
= 17469 17470
spec 15094 6257 15095
spec 17471 6172 17472
refl 17465
law 17474
subst 17468 17464 17448 17473 17475
+ 17461 1
+ 7788 14065
= 17477 17478
spec 12837 7652 12838
spec 17479 7123 17480
subst 17463 17465 17449 17476 17481
* 5 6894
+ 17483 7200
* 17 6896
+ 17485 7201
= 17486 1
+ 17459 7200
+ 17461 7201
= 17489 17477
refl 17488
law 17491
subst 17490 7200 7123 7220 17492
+ 1 7201
= 17486 17494
= 17485 1
+ 59 7652
+ 69 878
= 17498 14918
refl 17497
law 17500
subst 17499 59 64 14125 17501
spec 12121 1 12122
spec 72 112 17503
subst 17496 17497 17459 17502 17504
refl 17484
law 17506
subst 17495 17483 17459 17505 17507
subst 17487 17488 17460 17493 17508
* 17456 1
+ 70 799
= 17510 17511
* 135 1
+ 238 59
= 17513 17514
all 17515
spec 80 5 1411
spec 17516 364 17517
spec 17512 6894 17518
subst 17458 17484 17460 17509 17519
subst 17458 17460 17449 17482 17520
* 17454 113
* 17456 6730
= 17523 17510
refl 17522
law 17525
subst 17524 113 6894 6929 17526
* 1 6730
= 17451 17528
spec 8164 5 8165
refl 17450
law 17531
subst 17529 475 17454 17530 17532
subst 17453 17522 17455 17527 17533
subst 17453 17455 17449 17521 17534
subst 17452 17450 17449 17535 17532
+ 6257 7652
+ 64 17537
+ 6172 17538
+ 5285 878
+ 7788 17540
+ 6176 17541
= 17542 1
+ 6172 17537
+ 64 17544
+ 6176 17540
+ 7788 17546
= 17547 12731
= 17546 1
+ 6172 7652
+ 6257 17550
+ 6176 878
+ 5285 17552
= 17553 7025
spec 6251 7652 6252
refl 17551
law 17556
subst 17554 17550 17447 17555 17557
spec 7064 7652 7071
subst 17549 17551 17448 17558 17559
refl 17545
law 17561
subst 17548 17544 17448 17560 17562
+ 6176 12731
+ 7788 6249
= 17564 17565
spec 7069 64 7070
spec 17566 17537 17567
subst 17543 17545 17449 17563 17568
* 475 1
+ 7652 17570
+ 6172 17571
+ 6176 17437
= 17573 6249
= 17437 1
+ 64 6257
+ 7652 17576
+ 7788 5285
+ 878 17578
= 17579 1
+ 7652 6257
+ 64 17581
+ 878 5285
+ 7788 17583
= 17584 12731
spec 14919 6257 14920
refl 17582
law 17587
subst 17585 17581 17537 17586 17588
+ 878 12731
= 17590 17478
spec 15094 64 15095
spec 17591 6257 17592
subst 17580 17582 17538 17589 17593
= 17437 14065
= 17436 1
* 17454 1
* 17456 5
= 17598 1
+ 59 730
+ 69 797
= 17601 1
+ 64 730
+ 7788 797
= 17604 12731
refl 17603
law 17606
subst 17605 730 6257 7100 17607
= 17601 7104
refl 17600
law 17610
subst 17609 59 64 14125 17611
subst 17602 17603 17576 17608 17612
spec 17512 1 17518
subst 17599 17600 17576 17613 17614
= 17436 64
refl 17570
law 17617
subst 17616 475 17454 17530 17618
subst 17596 17597 17576 17615 17619
refl 17571
law 17621
subst 17595 17570 17576 17620 17622
subst 17575 17577 17538 17594 17623
refl 17572
law 17625
subst 17574 17571 17538 17624 17626
+ 1 17437
= 17438 17628
+ 6102 17571
refl 17630
law 17631
subst 17629 6102 6172 6266 17632
subst 17446 17572 17539 17627 17633
subst 17446 17539 17449 17569 17634
subst 17446 17449 17450 17536 17635
subst 17440 113 17 17445 17636
subst 17430 475 127 17435 17637
mp 17426 17427 17638
intro 17639
mp 17423 1411 17640
intro 17641
gen 17642
mp 116 1411 17643
intro 17644
dne 17645
mp 17418 1411 17646
intro 17647
gen 17648
mp 131 1411 17649
intro 17650
dne 17651
intro 17652
intro 17653
gen 17654
gen 17655
gen 17656
gen 17657
mp 158 17413 17658
intro 17659
+ 817 1
= 17661 133
imp 17662 89
all 17663
imp 17664 89
+ 8160 1
= 17666 817
imp 17667 89
all 17668
imp 17669 89
+ 817 8
= 17671 133
spec 17668 8 1411
+ 8160 18
= 17674 6894
+ 1502 1
= 17674 17676
= 17674 1
+ 5 8059
+ 1 17679
+ 475 113
+ 1502 6730
= 1 17682
= 17682 1
+ 17454 6894
+ 17456 6896
= 17686 1
+ 5 8208
spec 32 8059 12369
+ 5 8219
+ 17 8221
= 17691 25
refl 17690
law 17693
subst 17692 8219 8208 8233 17694
+ 17456 1
+ 17 8016
= 17696 17697
spec 8032 364 8033
spec 17698 6894 17699
subst 17687 17690 17688 17695 17700
subst 17687 17688 17680 17689 17701
+ 17454 113
+ 17456 6730
= 17704 17696
refl 17703
law 17706
subst 17705 113 6894 6929 17707
= 17682 8253
refl 17681
law 17710
subst 17709 475 17454 17530 17711
subst 17684 17703 17685 17708 17712
subst 17684 17685 17680 17702 17713
subst 17683 17681 17680 17714 17711
+ 8059 13
+ 9229 6940
= 17717 1
+ 1 17454
+ 112 17719
+ 5 17456
+ 127 17721
= 17722 1
+ 112 17454
+ 1 17724
+ 127 17456
+ 5 17726
= 17727 8
spec 8083 364 8084
refl 17725
law 17730
subst 17728 17724 17679 17729 17731
spec 8214 17454 12501
subst 17723 17725 17680 17732 17733
+ 364 13
+ 112 17735
+ 512 6940
+ 127 17737
= 17738 128
= 17737 1
+ 1 475
+ 5 1502
= 17742 8
refl 17741
law 17744
subst 17743 475 17454 17530 17745
spec 8018 5 8231
subst 17740 17741 17719 17746 17747
refl 17736
law 17749
subst 17739 17735 17719 17748 17750
+ 9229 1
+ 127 8016
= 17752 17753
spec 8113 364 8114
spec 17754 13 17755
subst 17718 17736 17720 17751 17756
subst 17718 17720 17680 17734 17757
+ 8059 8
+ 9229 18
= 17760 17752
refl 17759
law 17762
subst 17761 8 13 12313 17763
+ 1 18
= 17674 17765
refl 17671
law 17767
subst 17766 817 8059 8166 17768
subst 17678 17759 17716 17764 17769
subst 17678 17716 17680 17758 17770
subst 17678 17680 17681 17715 17771
subst 17677 113 17 17445 17772
subst 17675 475 127 17435 17773
mp 17672 17673 17774
intro 17775
mp 17670 1411 17776
intro 17777
gen 17778
mp 116 1411 17779
intro 17780
dne 17781
mp 17665 1411 17782
intro 17783
gen 17784
mp 131 1411 17785
intro 17786
dne 17787
intro 17788
intro 17789
gen 17790
gen 17791
gen 17792
gen 17793
mp 145 17660 17794
intro 17795
= 8212 17
spec 16780 8 1411
+ 364 18
= 17799 1
= 17799 13
= 1 847
subst 17802 6730 112 1411 9495
subst 1925 112 6730 17803 2056
+ 1 6896
+ 847 5
= 1 17806
= 17806 1
+ 7996 5
= 17809 1
+ 5 6926
spec 32 127 12369
+ 17 475
= 17813 25
spec 7825 1 7826
refl 8213
law 17816
subst 17814 128 6926 17815 17817
spec 8029 1 8034
subst 17810 8213 17811 17818 17819
subst 17810 17811 17805 17812 17820
= 17806 13
refl 8239
law 17823
subst 17822 6730 6896 8046 17824
subst 17808 17387 17805 17821 17825
subst 17807 8239 17805 17826 17824
+ 127 13
+ 364 6940
= 17829 1
+ 5 847
= 17831 8
refl 8253
law 17833
subst 17832 6730 6896 8046 17834
spec 8019 1 8020
spec 8073 5 17836
subst 17830 8253 17805 17835 17837
= 17799 1755
refl 8212
law 17840
subst 17839 8 13 12313 17841
subst 17800 17828 17805 17838 17842
subst 17800 17805 8239 17827 17843
subst 17801 6730 112 17804 17844
subst 17800 113 17 17445 17845
mp 17797 17798 17846
intro 17847
mp 16782 1411 17848
intro 17849
gen 17850
mp 116 1411 17851
intro 17852
dne 17853
mp 11580 1411 17854
intro 17855
gen 17856
mp 116 1411 17857
intro 17858
dne 17859
intro 17860
intro 17861
gen 17862
gen 17863
gen 17864
mp 126 17796 17865
intro 17866
= 14629 1
spec 106 0 1411
= 14631 1
subst 17870 5 1 1411 14635
mp 17868 17869 17871
intro 17872
intro 17873
gen 17874
gen 17875
mp 111 17867 17876
intro 17877
= 14656 193
spec 100 51 1411
= 1 6
subst 17881 193 216 14675 17181
subst 14660 216 193 17882 14658
mp 17879 17880 17883
intro 17884
gen 17885
mp 103 17878 17886
intro 17887
spec 95 1 1411
spec 3 1 1411
mp 3 17889 17890
intro 17891
gen 17892
mp 98 17888 17893
intro 17894
= 14661 1
spec 90 0 1411
mp 17896 17897 14665
intro 17898
gen 17899
mp 93 17895 17900
intro 17901
* 69 193
* 5 193
* 17 17904
= 17903 17905
imp 84 17906
all 17907
* 59 0
* 1 0
* 5 17910
= 17909 17911
ind 84
* 69 0
= 17914 1
= 9281 70
= 1 9289
mul0 1
law 17918
refl 17910
law 17920
subst 17917 17910 0 17919 17921
refl 9289
law 17923
subst 17916 0 17910 17922 17924
= 1 9281
mul0 5
law 17927
subst 17926 9289 0 17928 17924
subst 16181 9289 17911 17925 17929
mul0 59
law 17931
subst 17915 0 17911 17930 17932
mp 17912 17913 17933
* 348 6
= 17935 1
+ 82 69
* 348 5
+ 17938 348
= 17939 1
+ 83 69
+ 15340 348
= 17942 1
+ 59 5
* 17 17944
+ 69 17
* 112 17946
= 17947 238
* 17 6
= 1 17949
mulS 5 1
law 17951
refl 17904
law 17953
subst 17950 17904 17944 17952 17954
refl 17945
law 17956
subst 17948 17944 17904 17955 17957
= 1 17947
+ 69 1
* 112 17960
+ 15340 238
= 17961 17962
spec 7749 59 7750
spec 17963 5 17964
subst 17959 17945 17941 17965 17957
subst 17943 17945 17905 17958 17966
= 17939 14413
refl 17937
law 17969
subst 17968 82 83 1411 17970
subst 17940 17941 17905 17967 17971
mulS 69 1
law 17973
subst 17936 17937 17905 17972 17974
intro 17975
gen 17976
mp 17908 17934 17977
gen 17978
gen 17979
mp 87 17902 17980
intro 17981
* 756 5
= 17983 1
* 1 18
* 5 756
= 17986 1
+ 7650 64
+ 7652 7788
= 17989 1
+ 70 64
+ 148 7788
+ 148 1
= 17992 17993
spec 66 1 1411
spec 65 5 17995
refl 17991
law 17997
subst 17994 64 59 17996 17998
+ 1 7788
= 17989 18000
spec 65 17 17995
refl 17988
law 18003
subst 18001 7650 70 18002 18004
subst 17990 17991 77 17999 18005
* 5 113
+ 7652 59
= 18007 18008
spec 73 17 12158
spec 18009 5 18010
subst 17987 17988 77 18006 18011
* 756 1
* 1 756
= 18013 18014
spec 66 18 1411
spec 18015 1 18016
subst 17984 17985 77 18012 18017
gen 18018
gen 18019
gen 18020
mp 81 17982 18021
intro 18022
* 17 17205
* 17 193
+ 69 18025
= 18024 18026
imp 72 18027
all 18028
* 5 14661
+ 59 9289
= 18030 18031
ind 72
* 17 14629
= 18034 1
= 69 1
+ 59 0
+ 69 0
= 18038 17960
refl 18037
law 18040
subst 18039 0 9289 17929 18041
= 1 18038
add0 59
law 18044
subst 18043 18037 59 18045 18041
subst 18036 18037 18031 18042 18046
= 18034 70
refl 18030
law 18049
subst 18048 14661 1 14665 18050
subst 18035 59 18031 18047 18051
mp 18032 18033 18052
* 112 17219
= 18054 1
* 17 9
s 18
* 112 18057
= 18058 1
+ 68 17
* 112 18
+ 18061 112
= 18062 1
+ 71 17
+ 348 148
+ 18065 112
= 18066 1
+ 70 17
+ 69 18068
+ 148 112
+ 348 18070
+ 348 1
= 18071 18072
* 112 6
= 1 18074
mulS 17 1
law 18076
refl 18025
law 18078
subst 18075 18025 18068 18077 18079
refl 18069
law 18081
subst 18073 18068 18025 18080 18082
+ 18065 1
+ 348 17993
= 18084 18085
+ 6062 5
+ 18087 1
+ 6062 8
= 18088 18089
all 18090
spec 23 69 1411
spec 18091 70 18092
spec 18086 17 18093
subst 18067 18069 18026 18083 18094
= 18062 6894
refl 18060
law 18097
subst 18096 68 71 1411 18098
subst 18063 18064 18026 18095 18099
mulS 17 8
law 18101
subst 18059 18060 18026 18100 18102
= 18054 238
addS 5 1
law 18105
refl 18024
law 18107
subst 18104 17205 9 18106 18108
subst 18055 18056 18026 18103 18109
intro 18110
gen 18111
mp 18029 18053 18112
gen 18113
gen 18114
mp 75 18023 18115
intro 18116
= 17904 16207
imp 65 18118
all 18119
= 17910 48
ind 65
= 9289 1
* 0 5
= 1 18124
spec 49 1 1411
refl 48
law 18127
subst 18125 48 0 18126 18128
subst 18123 0 48 18129 17919
mp 18121 18122 18130
= 17949 1
= 17946 1
+ 64 5
* 6 17
= 1 18135
spec 62 1 1411
spec 61 5 18137
refl 16207
law 18139
subst 18136 16207 18134 18138 18140
= 17946 42
refl 17944
law 18143
subst 18142 59 64 1411 18144
subst 18133 18134 16207 18141 18145
subst 18132 17944 16207 18146 17952
intro 18147
gen 18148
mp 18120 18131 18149
gen 18150
mp 67 18117 18151
intro 18152
* 6 193
+ 17904 193
= 18154 18155
imp 61 18156
all 18157
+ 17910 0
= 16331 18159
ind 61
= 16335 1
+ 9289 0
= 1 18163
add0 17910
law 18165
refl 18159
law 18167
subst 18164 18159 17910 18166 18168
subst 16181 17910 18159 18169 17922
subst 18162 0 18159 18170 16339
mp 18160 18161 18171
* 168 6
= 18173 1
+ 14883 168
= 18175 1
+ 60 6
+ 69 5
+ 18178 168
= 18179 1
+ 60 5
s 18181
+ 18178 17
s 18183
= 18184 1
+ 17944 1
s 18186
+ 17946 5
s 18188
= 18189 1
+ 17944 193
+ 17946 6
= 18192 17207
refl 18191
law 18194
subst 18193 17944 17904 17955 18195
= 1 18192
addS 17944 1
law 18198
subst 18197 18191 18187 18199 18195
subst 18190 18191 18155 18196 18200
= 18184 193
+ 18178 1
+ 17960 5
= 18203 18204
+ 445 1
+ 18072 5
= 18206 18207
all 18208
spec 29 59 1411
spec 18209 1 18210
spec 18205 5 18211
refl 18182
law 18213
subst 18202 18181 18186 18212 18214
subst 18185 18187 18155 18201 18215
addS 60 5
law 18217
subst 18180 18182 18155 18216 18218
= 18175 17211
subst 18220 58 60 1411 16463
subst 18176 18177 18155 18219 18221
mulS 6 1
law 18223
subst 18174 16461 18155 18222 18224
intro 18225
gen 18226
mp 18158 18172 18227
gen 18228
mp 63 18153 18229
intro 18230
* 51 193
= 18232 193
imp 56 18233
all 18234
* 51 0
= 18236 0
ind 56
mul0 51
law 18239
mp 18237 18238 18240
* 51 6
= 18242 1
+ 55 51
+ 12543 51
= 18245 1
+ 55 0
s 18247
+ 12543 0
s 18249
= 18250 1
s 55
s 12543
= 18253 193
refl 18252
law 18255
subst 18254 55 1 1411 18256
= 18250 193
add0 55
law 18259
refl 18248
law 18261
subst 18258 18247 55 18260 18262
subst 18251 18252 193 18257 18263
addS 55 0
law 18265
subst 18246 18248 193 18264 18266
mulS 51 1
law 18268
subst 18243 18244 193 18267 18269
intro 18270
gen 18271
mp 18235 18241 18272
mp 57 18231 18273
intro 18274
= 12105 1
+ 17910 1
+ 9289 5
= 18278 1
= 18278 13
refl 18277
law 18281
subst 18280 17910 0 17919 18282
subst 18279 2 1 17890 18283
mulS 1 0
law 18285
subst 18276 18277 1 18284 18286
gen 18287
mp 54 18275 18288
intro 18289
* 0 193
= 18291 0
imp 49 18292
all 18293
* 0 0
= 18295 0
ind 49
mul0 0
law 18298
mp 18296 18297 18299
* 0 6
= 18301 1
+ 48 0
+ 18124 0
= 18304 1
add0 48
law 18306
subst 18305 48 0 1411 18307
mulS 0 1
law 18309
subst 18302 18303 0 18308 18310
intro 18311
gen 18312
mp 18294 18300 18313
mp 50 18290 18314
intro 18315
= 113 25
imp 18317 10863
= 128 8
= 127 5
imp 18319 18320
all 18321
spec 40 17 1411
spec 18322 5 18323
spec 18318 1 18324
= 135 1
= 8819 1
spec 14 5 14657
subst 18327 13 8 18328 1411
subst 18326 42 8 18329 8849
mp 36 18325 18330
intro 18331
gen 18332
gen 18333
gen 18334
mp 47 18316 18335
intro 18336
+ 17 193
= 18338 17205
imp 18339 37
imp 38 18340
all 18341
= 14629 14661
imp 18343 104
ind 38
subst 17870 14661 1 14665 1411
subst 2235 14629 1 18346 17224
intro 18347
mp 18344 18345 18348
= 17262 9
inj 25 8
law 18351
+ 112 6
= 18353 1
subst 18354 17205 9 18106 1411
= 1 18353
addS 17 1
law 18357
refl 18338
law 18359
subst 18356 18338 17262 18358 18360
subst 17265 18338 9 18355 18361
mp 18350 18352 18362
mp 36 1411 18363
intro 18364
intro 18365
gen 18366
mp 18342 18349 18367
gen 18368
gen 18369
mp 41 18337 18370
intro 18371
+ 112 18
= 18373 1
+ 756 5
= 18375 1
+ 6940 1
+ 741 1
= 18378 12758
spec 8032 17 8033
spec 18379 1 18380
= 18375 13
refl 19
law 18383
subst 18382 18 6940 6973 18384
subst 18376 18377 31 18381 18385
= 1 18375
+ 756 1
= 18388 12757
spec 8241 5 8242
spec 18389 1 18390
subst 18387 19 20 18391 18384
subst 18374 19 31 18386 18392
gen 18393
gen 18394
gen 18395
mp 35 18372 18396
intro 18397
+ 17 13
+ 135 17
= 1 18400
spec 8241 1 8242
spec 8031 5 18402
refl 26
law 18404
subst 18401 26 18399 18403 18405
= 18373 113
refl 20
law 18408
subst 18407 8 13 12313 18409
subst 18374 18399 26 18406 18410
subst 18376 20 26 18411 18391
gen 18412
gen 18413
gen 18414
mp 30 18398 18415
intro 18416
+ 18 193
+ 17 17205
= 18418 18419
imp 21 18420
all 18421
+ 8 0
+ 5 14661
= 18423 18424
ind 21
+ 18 0
= 18427 1
= 18 25
= 1 14629
refl 14661
law 18431
subst 18430 14661 1 14665 18432
refl 8
law 18434
subst 18429 1 14661 18433 18435
add0 8
law 18437
subst 18428 8 18424 18436 18438
mp 18425 18426 18439
+ 756 6
= 18441 1
s 19
s 18375
= 18444 1
s 20
s 18373
= 18447 1
+ 17 9
+ 112 18057
= 18450 113
= 1 17219
subst 18452 17205 9 18106 17235
refl 18449
law 18454
subst 18451 9 17205 18453 18455
= 1 18450
addS 17 8
law 18458
subst 18457 18449 18446 18459 18455
subst 18448 18449 18419 18456 18460
= 18444 193
refl 18443
law 18463
subst 18462 19 20 1411 18464
subst 18445 18446 18419 18461 18465
addS 18 1
law 18467
subst 18442 18443 18419 18466 18468
intro 18469
gen 18470
mp 18422 18440 18471
gen 18472
gen 18473
mp 24 18417 18474
intro 18475
= 17205 14599
imp 14 18477
all 18478
= 14661 2
ind 14
+ 0 5
= 1 18482
refl 2
law 18484
subst 18483 2 1 17890 18485
subst 17868 1 2 18486 14665
mp 18480 18481 18487
= 18057 1
s 13
= 1 14602
spec 11 1 1411
spec 10 5 18492
subst 18491 14599 18490 18493 14677
= 18057 193
refl 9
law 18496
subst 18495 8 13 1411 18497
subst 18489 18490 14599 18494 18498
subst 17220 9 14599 18499 18106
intro 18500
gen 18501
mp 18479 18488 18502
gen 18503
mp 16 18476 18504
intro 18505
+ 6 193
s 17205
= 18507 18508
imp 10 18509
all 18510
+ 193 0
= 18512 14662
ind 10
+ 6 0
= 18515 1
subst 17156 1 14661 18433 17181
add0 193
law 18518
subst 18516 193 14662 18517 18519
mp 18513 18514 18520
+ 168 6
= 18522 1
s 7
s 14605
= 18525 1
s 9
s 18057
= 18528 193
refl 18527
law 18530
subst 18529 9 17205 18453 18531
= 18525 193
refl 18524
law 18534
subst 18533 7 9 1411 18535
subst 18526 18527 18508 18532 18536
addS 6 1
law 18538
subst 18523 18524 18508 18537 18539
intro 18540
gen 18541
mp 18511 18521 18542
gen 18543
mp 12 18506 18544
intro 18545
+ 0 193
= 18547 193
imp 3 18548
all 18549
= 2326 0
ind 3
add0 0
law 18553
mp 18551 18552 18554
+ 0 6
= 18556 1
s 2
s 18482
= 18559 193
refl 18558
law 18561
subst 18560 2 1 1411 18562
addS 0 1
law 18564
subst 18557 18558 193 18563 18565
intro 18566
gen 18567
mp 18550 18555 18568
mp 4 18546 18569"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((((n1 + n4) + (n0 * n18)) = ((n2 + n3) + (n0 * n19))) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n18 : Nat, ((n5 = ((n18 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n18 : Nat, ((n7 = ((n18 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n18 : Nat, ((n9 = ((n18 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ 0) * n12))) + 0)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n13) * n6))) → False)) → False) → (((∀ n18 : Nat, ((n5 = ((n18 * (Nat.succ ((Nat.succ n13) * n6))) + n14)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n13) * n8))) → False)) → False) → (((∀ n18 : Nat, ((n7 = ((n18 * (Nat.succ ((Nat.succ n13) * n8))) + n15)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n13) * n10))) → False)) → False) → (((∀ n18 : Nat, ((n9 = ((n18 * (Nat.succ ((Nat.succ n13) * n10))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ n13) * n12))) + n17)) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n18) + n23) = n13) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n18) * n6))) → False)) → False) → (((∀ n23 : Nat, ((n5 = ((n23 * (Nat.succ ((Nat.succ n18) * n6))) + n19)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n18) * n8))) → False)) → False) → (((∀ n23 : Nat, ((n7 = ((n23 * (Nat.succ ((Nat.succ n18) * n8))) + n20)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n18) * n10))) → False)) → False) → (((∀ n23 : Nat, ((n9 = ((n23 * (Nat.succ ((Nat.succ n18) * n10))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n18) * n12))) → False)) → False) → (((∀ n23 : Nat, ((n11 = ((n23 * (Nat.succ ((Nat.succ n18) * n12))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (n23 + ((n1 * n19) + (n2 * n20)))) + n24) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n6))) → False)) → False) → (((∀ n24 : Nat, ((n5 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n6))) + (n23 + ((n1 * n19) + (n2 * n20))))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ ((n2 * n19) + (n1 * n20))) + n24) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n8))) → False)) → False) → (((∀ n24 : Nat, ((n7 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n8))) + ((n2 * n19) + (n1 * n20)))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ (n23 + ((n3 * n21) + (n4 * n22)))) + n24) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n10))) → False)) → False) → (((∀ n24 : Nat, ((n9 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n10))) + (n23 + ((n3 * n21) + (n4 * n22))))) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ ((n4 * n21) + (n3 * n22))) + n24) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n12))) → False)) → False) → (((∀ n24 : Nat, ((n11 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n12))) + ((n4 * n21) + (n3 * n22)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → ((∀ n18 : Nat, (((∀ n19 : Nat, ((((n14 + n17) + (n0 * n18)) = ((n15 + n16) + (n0 * n19))) → False)) → False) → False)) → False))))))))))))))))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (∃ n19 : Nat, (((n1 + n4) + (n0 * n18)) = ((n2 + n3) + (n0 * n19))))) → (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n18 : Nat, (n5 = ((n18 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) → (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n18 : Nat, (n7 = ((n18 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) → (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n18 : Nat, (n9 = ((n18 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) → (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ 0) * n12))) + 0)))) → (((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n13) * n6)))) ∧ (∃ n18 : Nat, (n5 = ((n18 * (Nat.succ ((Nat.succ n13) * n6))) + n14)))) → (((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n13) * n8)))) ∧ (∃ n18 : Nat, (n7 = ((n18 * (Nat.succ ((Nat.succ n13) * n8))) + n15)))) → (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n13) * n10)))) ∧ (∃ n18 : Nat, (n9 = ((n18 * (Nat.succ ((Nat.succ n13) * n10))) + n16)))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ n13) * n12))) + n17)))) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n18) + n23) = n13)) → (((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n18) * n6)))) ∧ (∃ n23 : Nat, (n5 = ((n23 * (Nat.succ ((Nat.succ n18) * n6))) + n19)))) → (((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n18) * n8)))) ∧ (∃ n23 : Nat, (n7 = ((n23 * (Nat.succ ((Nat.succ n18) * n8))) + n20)))) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n18) * n10)))) ∧ (∃ n23 : Nat, (n9 = ((n23 * (Nat.succ ((Nat.succ n18) * n10))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n18) * n12)))) ∧ (∃ n23 : Nat, (n11 = ((n23 * (Nat.succ ((Nat.succ n18) * n12))) + n22)))) → (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (n23 + ((n1 * n19) + (n2 * n20)))) + n24) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n6)))) ∧ (∃ n24 : Nat, (n5 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n6))) + (n23 + ((n1 * n19) + (n2 * n20))))))) ∧ (((∃ n24 : Nat, (((Nat.succ ((n2 * n19) + (n1 * n20))) + n24) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n8)))) ∧ (∃ n24 : Nat, (n7 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n8))) + ((n2 * n19) + (n1 * n20)))))) ∧ (((∃ n24 : Nat, (((Nat.succ (n23 + ((n3 * n21) + (n4 * n22)))) + n24) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n10)))) ∧ (∃ n24 : Nat, (n9 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n10))) + (n23 + ((n3 * n21) + (n4 * n22))))))) ∧ ((∃ n24 : Nat, (((Nat.succ ((n4 * n21) + (n3 * n22))) + n24) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n12)))) ∧ (∃ n24 : Nat, (n11 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n12))) + ((n4 * n21) + (n3 * n22)))))))))))))))))))) → (∃ n18 : Nat, (∃ n19 : Nat, (((n14 + n17) + (n0 * n18)) = ((n15 + n16) + (n0 * n19)))))))))))))))))))))))))))))))))) :=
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
