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
= 4 32
imp 108 9
all 109
imp 110 9
= 5 0
imp 112 9
= 4 30
imp 114 9
all 115
imp 116 9
* 5 3
= 118 23
imp 119 9
all 120
imp 121 9
= 3 1
imp 123 9
= 3 30
imp 124 125
imp 122 126
all 127
imp 128 9
imp 117 129
imp 130 9
+ 5 3
= 132 32
imp 133 9
all 134
imp 135 9
v n5
= 24 137
imp 138 9
all 139
imp 140 9
* 5 2
s 142
+ 143 3
= 144 55
imp 145 9
all 146
imp 147 9
+ 60 142
= 39 149
imp 150 9
all 151
imp 152 9
imp 153 9
imp 148 154
imp 155 9
imp 48 156
imp 141 157
all 158
all 159
s 137
+ 161 3
* 73 5
s 163
= 162 164
imp 165 9
all 166
imp 167 9
* 3 164
+ 169 137
= 13 170
imp 171 9
all 172
imp 173 9
imp 174 9
imp 168 175
imp 176 9
imp 177 9
imp 160 178
imp 179 9
imp 180 9
imp 22 181
imp 182 9
imp 183 9
all 184
imp 185 9
imp 186 9
all 187
imp 188 9
imp 189 9
imp 136 190
imp 191 9
imp 192 9
all 193
imp 194 9
imp 131 195
imp 102 196
imp 113 197
imp 111 198
all 199
all 200
all 201
imp 202 9
imp 107 203
imp 204 9"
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
+ 69 1
= 899 117
imp 900 89
imp 485 901
imp 902 89
imp 903 89
all 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 307 909
all 910
all 911
= 17 0
= 5 0
imp 913 914
= 7 132
imp 916 89
all 917
imp 918 89
+ 411 1
= 920 132
imp 921 89
imp 919 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 555 927
imp 928 89
imp 915 929
imp 930 89
imp 903 931
all 932
all 933
all 934
all 935
imp 914 196
imp 303 906
imp 938 89
imp 937 939
imp 940 89
imp 941 89
all 942
imp 943 89
all 944
all 945
= 1 117
imp 913 947
+ 316 5
= 949 132
imp 950 89
all 951
imp 952 89
imp 953 89
imp 485 954
imp 955 89
imp 555 956
imp 957 89
imp 948 958
imp 959 89
imp 903 960
all 961
all 962
all 963
all 964
= 1 17
imp 914 966
+ 70 5
= 968 117
imp 969 89
all 970
imp 971 89
imp 972 89
imp 441 973
imp 974 89
imp 303 975
imp 976 89
imp 967 977
imp 978 89
imp 979 89
all 980
imp 981 89
all 982
all 983
= 221 0
= 1 5
imp 985 986
= 294 221
imp 988 89
all 989
imp 990 89
= 7 221
imp 992 89
all 993
imp 994 89
* 221 1
+ 996 5
= 997 17
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 995 1002
imp 1003 89
imp 991 1004
imp 1005 89
imp 987 1006
imp 1007 89
= 1 51
imp 197 1009
imp 1008 1010
all 1011
all 1012
+ 1 1
= 5 1014
imp 1015 89
all 1016
imp 1017 89
= 996 5
imp 1019 89
all 1020
imp 1021 89
imp 1018 1022
imp 1022 1018
imp 1024 89
imp 1023 1025
imp 1026 89
all 1027
= 8 0
imp 1029 89
all 1030
imp 1031 89
imp 1032 196
all 1033
= 316 18
imp 1035 89
all 1036
imp 1037 89
= 316 5
imp 1039 89
all 1040
imp 1041 89
imp 1038 1042
imp 320 1043
all 1044
all 1045
all 1046
imp 1038 320
imp 1042 1048
all 1049
all 1050
all 1051
+ 17 153
+ 0 316
= 1053 1054
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
= 70 5
imp 1062 89
all 1063
imp 1064 89
imp 1061 1065
all 1066
all 1067
* 132 5
+ 117 1069
* 132 1
+ 17 1071
= 1070 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
+ 17 1069
+ 117 1071
= 1080 1081
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1079 1088
all 1089
all 1090
all 1091
= 727 257
imp 1093 89
all 1094
imp 1095 89
* 132 117
+ 1097 17
= 1098 257
imp 1099 89
imp 1096 1100
imp 1101 89
= 7 257
imp 1103 89
all 1104
imp 1105 89
+ 1069 1
= 1107 257
imp 1108 89
imp 1106 1109
imp 1110 89
= 117 5
= 17 1
imp 1113 89
imp 1112 1114
imp 1115 89
imp 1111 1116
imp 1102 1117
all 1118
all 1119
all 1120
all 1121
all 1122
all 1123
imp 960 903
imp 931 1125
imp 555 1126
all 1127
all 1128
all 1129
all 1130
imp 960 900
imp 931 1132
all 1133
all 1134
all 1135
all 1136
+ 132 316
= 1053 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
imp 979 1145
all 1146
all 1147
all 1148
imp 197 113
imp 1065 1150
all 1151
all 1152
+ 17 132
* 257 5
+ 1154 1155
+ 17 117
* 257 1
+ 1157 1158
= 1156 1159
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
+ 132 1155
+ 117 1158
= 1167 1168
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
imp 1166 1175
all 1176
all 1177
all 1178
all 1179
imp 1175 1166
all 1181
all 1182
all 1183
all 1184
imp 1065 1061
all 1186
all 1187
+ 117 17
+ 1189 1071
= 1070 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 1042
imp 1042 1197
imp 1199 89
imp 1198 1200
imp 1201 89
all 1202
all 1203
all 1204
+ 1157 1
= 1206 5
imp 1207 89
all 1208
imp 1209 89
imp 191 1210
imp 1079 1211
all 1212
all 1213
all 1214
+ 5 117
= 174 1216
imp 1217 89
all 1218
imp 1219 89
imp 1220 113
imp 1079 1221
all 1222
all 1223
all 1224
imp 485 109
imp 802 1226
imp 1079 1227
all 1228
all 1229
all 1230
+ 117 1155
+ 17 1158
= 1232 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
= 1167 1233
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 1240 1247
imp 1175 1248
all 1249
all 1250
all 1251
all 1252
+ 17 316
= 1053 1254
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
all 1261
all 1262
* 0 5
+ 117 1264
+ 17 48
= 1265 1266
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 1273 109
imp 109 1273
imp 1275 89
imp 1274 1276
imp 1277 89
all 1278
all 1279
= 132 0
= 5 117
imp 1281 1282
= 294 257
imp 1284 89
all 1285
imp 1286 89
+ 1158 17
= 1288 132
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
imp 573 1293
imp 1294 89
imp 1287 1295
imp 1296 89
imp 1283 1297
imp 1298 89
imp 1281 966
+ 1158 5
= 1301 117
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1106 1306
imp 1307 89
imp 1287 1308
imp 1309 89
imp 1300 1310
imp 1311 89
* 574 5
+ 257 1313
* 574 1
+ 132 1315
= 1314 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 109
imp 109 1323
imp 1325 89
imp 1324 1326
imp 1327 89
imp 1312 1328
imp 1299 1329
all 1330
all 1331
all 1332
all 1333
all 1334
imp 913 1282
+ 316 17
= 1337 132
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 802 1342
imp 1343 89
imp 555 1344
imp 1345 89
imp 1336 1346
imp 1347 89
imp 960 109
imp 1348 1349
all 1350
all 1351
all 1352
all 1353
= 968 0
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
imp 441 1359
imp 1360 89
imp 303 1361
imp 1362 89
imp 937 1363
imp 1364 89
imp 1365 196
all 1366
all 1367
= 70 117
imp 1369 89
all 1370
imp 1371 89
imp 196 1372
imp 1372 196
imp 1374 89
imp 1373 1375
imp 1376 89
imp 979 1377
all 1378
all 1379
all 1380
+ 132 69
+ 117 70
= 1382 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
imp 914 947
= 968 132
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
imp 441 1396
imp 1397 89
imp 303 1398
imp 1399 89
imp 1391 1400
imp 1401 89
imp 1402 966
all 1403
imp 191 1404
imp 1390 1405
all 1406
all 1407
all 1408
imp 1008 196
all 1410
imp 1018 1411
imp 1411 1018
imp 1413 89
imp 1412 1414
imp 1415 89
all 1416
imp 1018 89
imp 1008 1009
all 1419
imp 1418 1420
imp 1420 1418
imp 1422 89
imp 1421 1423
imp 1424 89
all 1425
* 221 5
+ 1427 51
= 996 1428
imp 1429 89
all 1430
all 1431
imp 1431 89
imp 1433 89
all 1434
= 1428 1014
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
all 1440
+ 996 51
= 5 1442
imp 1443 89
all 1444
imp 1445 89
imp 1418 1446
imp 1446 1418
imp 1448 89
imp 1447 1449
imp 1450 89
all 1451
imp 1446 89
imp 1453 1018
imp 1018 1453
imp 1455 89
imp 1454 1456
imp 1457 89
all 1458
= 174 581
imp 1460 89
all 1461
imp 1462 89
* 5 221
s 1464
+ 1465 1
= 1466 263
imp 1467 89
all 1468
imp 1469 89
+ 268 1464
= 132 1471
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
imp 1470 1476
imp 1477 89
imp 256 1478
imp 1463 1479
all 1480
all 1481
* 625 5
s 1483
= 624 1484
imp 1485 89
all 1486
imp 1487 89
* 1 1484
+ 1489 132
= 17 1490
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1488 1495
imp 1496 89
imp 1497 89
imp 1482 1498
imp 1499 89
imp 1500 89
imp 237 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
= 117 59
imp 1510 89
imp 1446 1511
imp 1512 89
imp 1513 89
imp 1509 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 197 1525
imp 209 1526
all 1527
all 1528
all 1526
= 727 864
imp 1531 89
all 1532
imp 1533 89
+ 869 117
= 17 1535
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
imp 1534 1540
imp 1541 89
imp 1542 89
imp 858 1543
imp 1544 89
imp 1545 89
imp 237 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
* 5 752
s 1555
+ 1556 1
= 1557 263
imp 1558 89
all 1559
imp 1560 89
+ 268 1555
= 132 1562
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1561 1567
imp 1568 89
imp 256 1569
imp 1463 1570
all 1571
all 1572
= 727 1484
imp 1574 89
all 1575
imp 1576 89
+ 1489 117
= 17 1578
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1577 1583
imp 1584 89
imp 1585 89
imp 1573 1586
imp 1587 89
imp 1588 89
imp 237 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
* 1 117
= 5 1598
imp 1599 89
imp 1597 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1554 1605
all 1606
all 1607
all 1608
* 5 574
s 1610
+ 1611 1
= 1612 263
imp 1613 89
all 1614
imp 1615 89
+ 268 1610
= 132 1617
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
imp 1616 1622
imp 1623 89
imp 256 1624
imp 241 1625
all 1626
all 1627
= 727 224
imp 1629 89
all 1630
imp 1631 89
+ 229 117
= 17 1633
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
imp 1632 1638
imp 1639 89
imp 1640 89
imp 1628 1641
imp 1642 89
imp 1643 89
imp 237 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 1009
all 1653
all 1654
imp 1573 1498
imp 1656 89
imp 1657 89
imp 237 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 1597 109
imp 1666 1667
all 1668
all 1669
all 1670
all 1671
= 174 51
imp 1673 89
all 1674
imp 1675 89
imp 1676 277
all 1677
all 1678
s 1427
= 727 1680
imp 1681 89
all 1682
imp 1683 89
* 1 1680
+ 1685 117
= 17 1686
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
imp 1684 1691
imp 1692 89
imp 1693 89
imp 1679 1694
imp 1695 89
imp 1696 89
imp 237 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
all 1705
imp 1009 89
= 920 5
imp 1708 89
all 1709
imp 1710 89
imp 850 1711
all 1712
all 1713
imp 1707 1714
all 1715
imp 191 89
imp 1717 209
all 1718
all 1719
= 624 117
imp 1721 89
all 1722
imp 1723 89
s 151
+ 1725 1
= 1726 153
imp 1727 89
all 1728
imp 1729 89
imp 113 1730
imp 303 1731
imp 1724 1732
all 1733
all 1734
all 1735
all 1736
imp 850 307
all 1738
all 1739
imp 307 1740
all 1741
* 5 785
s 1743
+ 1744 1
= 1745 263
imp 1746 89
all 1747
imp 1748 89
+ 268 1743
= 132 1750
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 1749 1755
imp 1756 89
imp 256 1757
imp 745 1758
all 1759
all 1760
imp 1761 839
imp 1762 89
imp 1763 89
imp 237 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
+ 752 574
= 174 1773
imp 1774 89
all 1775
imp 1776 89
imp 1777 1758
all 1778
all 1779
* 257 117
s 1781
+ 1782 1
+ 574 132
s 1784
* 1785 5
s 1786
= 1783 1787
imp 1788 89
all 1789
imp 1790 89
* 1 1787
+ 1792 1781
= 17 1793
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
imp 1791 1798
imp 1799 89
imp 1800 89
imp 1780 1801
imp 1802 89
imp 1803 89
imp 237 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1772 1812
all 1813
all 1814
imp 850 1815
all 1816
all 1817
all 1818
= 174 752
imp 1820 89
all 1821
imp 1822 89
imp 1823 1758
all 1824
all 1825
* 851 5
s 1827
= 624 1828
imp 1829 89
all 1830
imp 1831 89
* 1 1828
+ 1833 132
= 17 1834
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
imp 1832 1839
imp 1840 89
imp 1841 89
imp 1826 1842
imp 1843 89
imp 1844 89
imp 237 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
imp 1463 1758
all 1854
all 1855
imp 1856 1586
imp 1857 89
imp 1858 89
imp 237 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
imp 1867 1065
imp 1853 1868
imp 137 1869
all 1870
all 1871
all 1872
all 1873
all 1874
imp 1867 113
imp 1853 1876
imp 137 1877
imp 1287 1878
all 1879
all 1880
all 1881
all 1882
all 1883
= 222 257
imp 1885 89
all 1886
imp 1887 89
imp 1867 191
imp 1853 1889
imp 1724 1890
imp 1888 1891
all 1892
all 1893
all 1894
all 1895
all 1896
= 117 17
imp 109 1898
imp 1867 1899
imp 1853 1900
imp 1888 1901
all 1902
all 1903
all 1904
all 1905
all 1906
* 752 574
= 174 1908
imp 1909 89
all 1910
imp 1911 89
imp 1912 1758
all 1913
all 1914
* 574 132
s 1916
* 1917 5
s 1918
= 727 1919
imp 1920 89
all 1921
imp 1922 89
* 1 1919
+ 1924 117
= 17 1925
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
imp 1923 1930
imp 1931 89
imp 1932 89
imp 1915 1933
imp 1934 89
imp 1935 89
imp 237 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 850 1944
all 1945
all 1946
imp 850 1947
all 1948
all 1949
all 1950
= 222 5
imp 1952 89
all 1953
imp 1954 89
imp 1707 986
imp 346 1956
all 1957
imp 1958 89
imp 1955 1959
imp 1960 89
imp 1961 1958
all 1962
+ 138 1155
+ 1189 1158
= 1964 1965
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1175 1972
all 1973
all 1974
all 1975
all 1976
= 174 221
imp 1978 89
all 1979
imp 1980 89
imp 1981 277
all 1982
all 1983
* 117 117
s 1985
+ 1986 1
s 221
* 1988 5
s 1989
= 1987 1990
imp 1991 89
all 1992
imp 1993 89
* 1 1990
+ 1995 1985
= 17 1996
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
imp 1994 2001
imp 2002 89
imp 2003 89
imp 1984 2004
imp 2005 89
imp 2006 89
imp 237 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
all 2015
+ 151 1155
+ 411 1158
= 2017 2018
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 1175 2025
all 2026
all 2027
all 2028
all 2029
* 17 132
+ 2031 1155
* 17 117
+ 2033 1158
= 2032 2034
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 1175 2041
all 2042
all 2043
all 2044
all 2045
+ 117 1313
+ 17 1315
= 2047 2048
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
+ 1781 1313
+ 151 1315
= 2056 2057
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2055 2064
imp 1323 2065
all 2066
all 2067
all 2068
all 2069
all 2070
+ 51 316
= 1053 2072
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
+ 17 1155
+ 51 1158
= 2080 2081
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 850 2088
all 2089
all 2090
imp 2079 2091
all 2092
all 2093
* 17 17
* 173 5
+ 2095 2096
* 173 1
+ 51 2098
= 2097 2099
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 197 2106
all 2107
+ 17 69
+ 0 70
= 2109 2110
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
all 2117
imp 913 89
= 17 1442
imp 2120 89
all 2121
imp 2122 89
= 366 6
imp 2124 89
all 2125
imp 2126 89
imp 850 2127
imp 2123 2128
imp 2119 2129
all 2130
all 2131
all 2132
= 222 117
imp 2134 89
all 2135
imp 2136 89
imp 914 89
= 222 6
imp 2139 89
all 2140
imp 2141 89
= 59 173
imp 2143 89
all 2144
imp 2145 89
= 1 6
imp 1707 2147
imp 2146 2148
all 2149
imp 2150 89
imp 2142 2151
imp 2152 89
imp 573 1479
all 2154
all 2155
+ 625 1
* 361 5
s 2158
= 2157 2159
imp 2160 89
all 2161
imp 2162 89
* 1 2159
+ 2164 257
= 17 2165
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
imp 2163 2170
imp 2171 89
imp 2172 89
imp 2156 2173
imp 2174 89
imp 2175 89
imp 237 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
imp 342 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2153 2190
imp 850 2191
imp 2138 2192
imp 2137 2193
all 2194
all 2195
all 2196
hyp
mp 898 2198 2198
mp 2197 2199 2198
intro 2200
intro 2201
= 132 59
imp 2203 89
imp 1446 2204
imp 2205 89
imp 2206 89
imp 1509 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
spec 1526 5 2198
mp 2138 2218 2198
+ 851 1
= 2220 2159
imp 2221 89
all 2222
imp 2223 89
+ 2164 574
= 17 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2224 2230
imp 2231 89
imp 2232 89
imp 2156 2233
imp 2234 89
imp 2235 89
imp 237 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 426 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
= 8 257
imp 2251 89
all 2252
imp 2253 89
s 581
+ 2255 1
= 2256 2159
imp 2257 89
all 2258
imp 2259 89
+ 2164 581
= 17 2261
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
imp 2260 2266
imp 2267 89
imp 2268 89
imp 2156 2269
imp 2270 89
imp 2271 89
imp 237 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
imp 2254 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
= 8 574
imp 2287 89
all 2288
imp 2289 89
s 752
+ 2291 1
= 2292 2159
imp 2293 89
all 2294
imp 2295 89
+ 2164 752
= 17 2297
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 2296 2302
imp 2303 89
imp 2304 89
imp 2156 2305
imp 2306 89
imp 2307 89
imp 237 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 2290 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
v n11
* 5 2323
s 2324
+ 2325 1
= 2326 263
imp 2327 89
all 2328
imp 2329 89
+ 268 2324
= 132 2331
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
imp 2330 2336
imp 2337 89
imp 256 2338
imp 1463 2339
all 2340
all 2341
imp 2342 1586
imp 2343 89
imp 2344 89
imp 237 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
v n12
* 5 2356
s 2357
+ 2358 1
= 2359 263
imp 2360 89
all 2361
imp 2362 89
+ 268 2357
= 132 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 2363 2369
imp 2370 89
imp 256 2371
imp 745 2372
all 2373
all 2374
imp 2375 839
imp 2376 89
imp 2377 89
imp 237 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
spec 897 257 2198
spec 2389 5 2390
= 8 581
imp 2392 89
all 2393
imp 2394 89
s 785
+ 2396 1
= 2397 2159
imp 2398 89
all 2399
imp 2400 89
+ 2164 785
= 17 2402
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
imp 2401 2407
imp 2408 89
imp 2409 89
imp 2156 2410
imp 2411 89
imp 2412 89
imp 237 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
imp 2395 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 1463 1625
all 2428
all 2429
imp 2430 1586
imp 2431 89
imp 2432 89
imp 237 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
all 2442
spec 897 1 2198
spec 896 5 2444
= 8 752
imp 2446 89
all 2447
imp 2448 89
v n10
s 2450
+ 2451 1
= 2452 2159
imp 2453 89
all 2454
imp 2455 89
+ 2164 2450
= 17 2457
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
imp 2456 2462
imp 2463 89
imp 2464 89
imp 2156 2465
imp 2466 89
imp 2467 89
imp 237 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
imp 2449 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
+ 257 1
= 2483 581
imp 2484 89
all 2485
imp 2486 89
= 174 785
imp 2488 89
all 2489
imp 2490 89
imp 2491 1479
all 2492
all 2493
* 2255 5
s 2495
= 2397 2496
imp 2497 89
all 2498
imp 2499 89
* 1 2496
+ 2501 785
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
imp 237 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
imp 2487 2522
imp 2523 89
spec 2480 132 2198
* 221 257
+ 2526 1
= 2527 581
imp 2528 89
all 2529
imp 2530 89
= 2483 2526
imp 2532 89
all 2533
imp 2534 89
+ 574 1
* 221 574
= 2536 2537
imp 2538 89
all 2539
imp 2540 89
+ 2537 1
= 2542 5
imp 2543 89
all 2544
imp 2545 89
= 2536 5
imp 2547 89
all 2548
imp 2549 89
imp 2546 2550
imp 2541 2551
+ 581 1
= 2553 17
imp 2554 89
all 2555
imp 2556 89
= 2553 5
imp 2558 89
all 2559
imp 2560 89
imp 113 2561
imp 2557 2562
all 2563
* 221 132
spec 130 132 2198
spec 2564 2565 2566
spec 2552 574 2567
* 51 257
+ 2569 1
= 2570 2526
imp 2571 89
all 2572
imp 2573 89
= 2483 2569
imp 2575 89
all 2576
imp 2577 89
* 51 574
= 2536 2579
imp 2580 89
all 2581
imp 2582 89
+ 2579 1
= 2584 5
imp 2585 89
all 2586
imp 2587 89
imp 2588 2550
imp 2583 2589
* 51 132
spec 2564 2591 2566
spec 2590 2565 2592
= 132 2591
= 257 1
imp 2595 2550
spec 115 132 2198
spec 2596 2591 2597
= 1 2569
spec 56 132 2198
refl 2591
law 2601
subst 2599 2591 132 2600 2602
mp 2594 2598 2603
mp 2578 2593 2604
= 2527 2526
imp 2606 89
all 2607
imp 2608 89
= 2584 2537
imp 2610 89
all 2611
imp 2612 89
imp 2546 2588
imp 2613 2614
* 51 581
+ 2616 1
= 2617 17
imp 2618 89
all 2619
imp 2620 89
= 2617 5
imp 2622 89
all 2623
imp 2624 89
imp 113 2625
imp 2621 2626
all 2627
spec 130 2591 2198
spec 2628 2565 2629
spec 2615 2565 2630
= 2483 257
imp 2632 89
all 2633
imp 2634 89
= 2584 1427
imp 2636 89
all 2637
imp 2638 89
imp 2550 2639
imp 991 2640
* 51 17
+ 2642 1
= 2643 1427
imp 2644 89
all 2645
imp 2646 89
imp 113 2647
imp 991 2648
all 2649
= 2643 153
imp 2651 89
all 2652
imp 2653 89
imp 113 2654
imp 555 2655
all 2656
all 2657
spec 162 51 2198
spec 2658 221 2659
spec 2650 132 2660
spec 2641 132 2661
spec 107 51 2198
mp 991 2662 2663
spec 97 132 2198
mp 2635 2664 2665
mp 2574 2631 2666
= 2565 2565
= 2526 1
imp 2669 2546
spec 115 2565 2198
spec 2670 2565 2671
refl 2565
law 2673
mp 2668 2672 2674
mp 2609 2667 2675
mp 2574 2605 2676
mp 2535 2568 2677
= 174 2450
imp 2679 89
all 2680
imp 2681 89
imp 2682 1479
all 2683
all 2684
* 2291 5
s 2686
= 727 2687
imp 2688 89
all 2689
imp 2690 89
* 1 2687
+ 2692 117
= 17 2693
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 2691 2698
imp 2699 89
imp 2700 89
imp 2685 2701
imp 2702 89
imp 2703 89
imp 237 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2712 2546
imp 745 1479
all 2714
all 2715
imp 2716 839
imp 2717 89
imp 2718 89
imp 237 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
* 221 17
+ 2728 1
= 2729 5
imp 2730 89
all 2731
imp 2732 89
imp 2727 2733
all 2734
= 221 51
imp 2736 89
spec 1715 221 2198
= 51 221
= 222 221
imp 2740 89
all 2741
imp 2742 89
= 51 1
imp 2744 89
imp 1955 2745
spec 194 51 2198
spec 2746 221 2747
spec 97 221 2198
mp 2743 2748 2749
= 1 221
refl 221
law 2752
subst 2751 221 51 2198 2753
mp 2739 2750 2754
intro 2755
mp 2737 2738 2756
spec 2735 132 2757
spec 2713 574 2758
= 1 581
= 581 1
= 1097 1
* 117 51
spec 53 117 2198
= 1097 1071
= 257 5
imp 1676 1625
all 2767
all 2768
= 624 1680
imp 2770 89
all 2771
imp 2772 89
+ 1685 132
= 17 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
imp 2773 2779
imp 2780 89
imp 2781 89
imp 2769 2782
imp 2783 89
imp 2784 89
imp 237 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
= 2292 1484
imp 2794 89
all 2795
imp 2796 89
+ 1489 752
= 17 2798
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 2797 2803
imp 2804 89
imp 2805 89
imp 2430 2806
imp 2807 89
imp 2808 89
imp 237 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
= 222 17
imp 2818 89
all 2819
imp 2820 89
imp 1823 835
all 2822
all 2823
= 2397 1828
imp 2825 89
all 2826
imp 2827 89
+ 1833 785
= 17 2829
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
imp 2828 2834
imp 2835 89
imp 2836 89
imp 2824 2837
imp 2838 89
imp 2839 89
imp 237 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
imp 1676 835
all 2849
all 2850
imp 2851 1694
imp 2852 89
imp 2853 89
imp 237 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
= 574 1
= 117 51
imp 2863 2864
imp 2862 2865
imp 2848 2866
imp 2137 2867
= 222 132
imp 2869 89
all 2870
imp 2871 89
imp 2491 1570
all 2873
all 2874
= 624 2496
imp 2876 89
all 2877
imp 2878 89
+ 2501 132
= 17 2880
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
imp 2879 2885
imp 2886 89
imp 2887 89
imp 2875 2888
imp 2889 89
imp 2890 89
imp 237 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 1676 1570
all 2900
all 2901
imp 2902 1694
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
= 132 51
imp 109 2914
imp 2913 2915
imp 2899 2916
imp 2872 2917
all 2918
imp 2682 1758
all 2920
all 2921
= 624 2687
imp 2923 89
all 2924
imp 2925 89
+ 2692 132
= 17 2927
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
imp 2926 2932
imp 2933 89
imp 2934 89
imp 2922 2935
imp 2936 89
imp 2937 89
imp 237 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
= 257 17
imp 109 2947
imp 1867 2948
imp 2946 2949
imp 1888 2950
all 2951
all 2952
= 222 574
imp 2954 89
all 2955
imp 2956 89
* 5 2450
s 2958
+ 2959 1
= 2960 263
imp 2961 89
all 2962
imp 2963 89
+ 268 2958
= 132 2965
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
imp 2964 2970
imp 2971 89
imp 256 2972
imp 1823 2973
all 2974
all 2975
imp 2976 1842
imp 2977 89
imp 2978 89
imp 237 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 1463 2973
all 2988
all 2989
imp 2990 1586
imp 2991 89
imp 2992 89
imp 237 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 3001 1899
imp 2987 3002
imp 2957 3003
all 3004
all 3005
all 3006
spec 1906 5 2198
spec 3007 17 3008
spec 2953 51 3009
spec 2919 257 3010
spec 2868 5 3011
+ 752 1
= 3013 17
imp 3014 89
all 3015
imp 3016 89
= 222 752
imp 3018 89
all 3019
imp 3020 89
= 222 785
imp 3022 89
all 3023
imp 3024 89
+ 785 1
= 3026 5
imp 3027 89
all 3028
imp 3029 89
imp 3030 1955
imp 3025 3031
imp 113 1955
imp 2821 3033
all 3034
spec 130 221 2198
spec 3035 581 3036
spec 3032 5 3037
mp 3021 3038 2198
imp 1823 2372
all 3040
all 3041
imp 3042 1842
imp 3043 89
imp 3044 89
imp 237 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 1676 2372
all 3054
all 3055
= 2452 1680
imp 3057 89
all 3058
imp 3059 89
+ 1685 2450
= 17 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 3060 3066
imp 3067 89
imp 3068 89
imp 3056 3069
imp 3070 89
imp 3071 89
imp 237 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
= 294 752
imp 3081 89
all 3082
imp 3083 89
= 294 785
imp 3085 89
all 3086
imp 3087 89
v n13
* 5 3089
s 3090
+ 3091 1
= 3092 263
imp 3093 89
all 3094
imp 3095 89
+ 268 3090
= 132 3097
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 3096 3102
imp 3103 89
imp 256 3104
imp 1676 3105
all 3106
all 3107
s 2323
+ 3109 1
= 3110 1680
imp 3111 89
all 3112
imp 3113 89
+ 1685 2323
= 17 3115
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
imp 3114 3120
imp 3121 89
imp 3122 89
imp 3108 3123
imp 3124 89
imp 3125 89
imp 237 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 2491 3105
all 3135
all 3136
= 727 2496
imp 3138 89
all 3139
imp 3140 89
+ 2501 117
= 17 3142
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
imp 3141 3147
imp 3148 89
imp 3149 89
imp 3137 3150
imp 3151 89
imp 3152 89
imp 237 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 3030
imp 3134 3162
imp 1287 3163
imp 3088 3164
= 294 2450
imp 3166 89
all 3167
imp 3168 89
= 294 574
imp 3170 89
all 3171
imp 3172 89
v n14
* 5 3174
s 3175
+ 3176 1
= 3177 263
imp 3178 89
all 3179
imp 3180 89
+ 268 3175
= 132 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 3181 3187
imp 3188 89
imp 256 3189
imp 1676 3190
all 3191
all 3192
imp 3193 2782
imp 3194 89
imp 3195 89
imp 237 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 2682 3190
all 3205
all 3206
imp 3207 2701
imp 3208 89
imp 3209 89
imp 237 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 113
imp 3204 3219
imp 3173 3220
imp 3169 3221
all 3222
= 294 2323
imp 3224 89
all 3225
imp 3226 89
v n15
* 5 3228
s 3229
+ 3230 1
= 3231 263
imp 3232 89
all 3233
imp 3234 89
+ 268 3229
= 132 3236
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 3235 3241
imp 3242 89
imp 256 3243
imp 1676 3244
all 3245
all 3246
imp 3247 2782
imp 3248 89
imp 3249 89
imp 237 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 1463 3244
all 3259
all 3260
imp 3261 1586
imp 3262 89
imp 3263 89
imp 237 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 113
imp 3258 3273
imp 555 3274
imp 3227 3275
all 3276
all 3277
= 294 2356
imp 3279 89
all 3280
imp 3281 89
v n16
* 5 3283
s 3284
+ 3285 1
= 3286 263
imp 3287 89
all 3288
imp 3289 89
+ 268 3284
= 132 3291
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 3290 3296
imp 3297 89
imp 256 3298
imp 1823 3299
all 3300
all 3301
imp 3302 1842
imp 3303 89
imp 3304 89
imp 237 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 1463 3299
all 3314
all 3315
imp 3316 1586
imp 3317 89
imp 3318 89
imp 237 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3327 113
imp 3313 3328
imp 137 3329
imp 3282 3330
all 3331
all 3332
all 3333
spec 1883 581 2198
spec 3334 51 3335
spec 3278 117 3336
spec 3223 581 3337
spec 3165 5 3338
= 294 51
imp 3340 89
all 3341
imp 3342 89
imp 307 307
imp 3343 3344
imp 113 307
imp 303 3346
all 3347
spec 130 51 2198
spec 3348 51 3349
spec 3345 581 3350
spec 298 0 2198
mp 3343 3351 3352
imp 1955 307
imp 991 3354
spec 3348 221 3349
spec 3355 581 3356
mp 991 3357 2663
mp 3021 3358 2198
mp 3084 3353 3359
mp 3084 3339 3360
= 2220 2496
imp 3362 89
all 3363
imp 3364 89
+ 2501 574
= 17 3366
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 3365 3371
imp 3372 89
imp 3373 89
imp 2494 3374
imp 3375 89
imp 3376 89
imp 237 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 2712 307
imp 2727 307
all 3387
spec 1741 221 2198
spec 298 51 2198
mp 991 3389 3390
spec 3388 132 3391
spec 3386 117 3392
mp 3385 3393 2198
mp 422 3361 3394
spec 1705 581 2198
mp 3080 3395 3396
mp 3053 3397 2198
mp 3017 3039 3398
mp 2821 3012 3399
= 727 1828
imp 3401 89
all 3402
imp 3403 89
+ 1833 117
= 17 3405
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
imp 3404 3410
imp 3411 89
imp 3412 89
imp 2824 3413
imp 3414 89
imp 3415 89
imp 237 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
= 174 2323
imp 3425 89
all 3426
imp 3427 89
imp 3428 2372
all 3429
all 3430
* 2396 5
s 3432
= 2292 3433
imp 3434 89
all 3435
imp 3436 89
* 1 3433
+ 3438 752
= 17 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 3437 3444
imp 3445 89
imp 3446 89
imp 3431 3447
imp 3448 89
imp 3449 89
imp 237 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
= 727 3433
imp 3459 89
all 3460
imp 3461 89
+ 3438 117
= 17 3463
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
imp 3462 3468
imp 3469 89
imp 3470 89
imp 3431 3471
imp 3472 89
imp 3473 89
imp 237 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
= 174 2356
imp 3483 89
all 3484
imp 3485 89
imp 3486 3105
all 3487
all 3488
* 2451 5
s 3490
= 624 3491
imp 3492 89
all 3493
imp 3494 89
* 1 3491
+ 3496 132
= 17 3497
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
imp 3495 3502
imp 3503 89
imp 3504 89
imp 3489 3505
imp 3506 89
imp 3507 89
imp 237 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
= 727 3491
imp 3517 89
all 3518
imp 3519 89
+ 3496 117
= 17 3521
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
imp 3520 3526
imp 3527 89
imp 3528 89
imp 3489 3529
imp 3530 89
imp 3531 89
imp 237 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 109
imp 3516 3541
= 174 3089
imp 3543 89
all 3544
imp 3545 89
imp 3546 3190
all 3547
all 3548
* 3109 5
s 3550
= 624 3551
imp 3552 89
all 3553
imp 3554 89
* 1 3551
+ 3556 132
= 17 3557
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
imp 3555 3562
imp 3563 89
imp 3564 89
imp 3549 3565
imp 3566 89
imp 3567 89
imp 237 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
= 727 3551
imp 3577 89
all 3578
imp 3579 89
+ 3556 117
= 17 3581
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 3580 3586
imp 3587 89
imp 3588 89
imp 3549 3589
imp 3590 89
imp 3591 89
imp 237 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3600 109
imp 3576 3601
all 3602
imp 3261 1498
imp 3604 89
imp 3605 89
imp 237 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3272 109
imp 3614 3615
all 3616
all 3617
spec 1671 581 2198
spec 3618 574 3619
spec 3603 1 3620
spec 3542 257 3621
imp 573 3105
all 3623
all 3624
= 624 2159
imp 3626 89
all 3627
imp 3628 89
+ 2164 132
= 17 3630
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
imp 3629 3635
imp 3636 89
imp 3637 89
imp 3625 3638
imp 3639 89
imp 3640 89
imp 237 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
refl 574
law 3650
subst 2760 574 411 2198 3651
* 785 752
= 174 3653
imp 3654 89
all 3655
imp 3656 89
imp 3657 3105
all 3658
all 3659
* 581 574
s 3661
* 3662 5
s 3663
= 727 3664
imp 3665 89
all 3666
imp 3667 89
* 1 3664
+ 3669 117
= 17 3670
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
imp 3668 3675
imp 3676 89
imp 3677 89
imp 3660 3678
imp 3679 89
imp 3680 89
imp 237 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3424 3689
imp 745 1570
all 3691
all 3692
imp 3693 839
imp 3694 89
imp 3695 89
imp 237 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
* 2450 574
= 174 3705
imp 3706 89
all 3707
imp 3708 89
imp 3709 3190
all 3710
all 3711
* 752 132
s 3713
* 3714 5
s 3715
= 727 3716
imp 3717 89
all 3718
imp 3719 89
* 1 3716
+ 3721 117
= 17 3722
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 3720 3727
imp 3728 89
imp 3729 89
imp 3712 3730
imp 3731 89
imp 3732 89
imp 237 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3704 3741
all 3742
* 2323 574
= 174 3744
imp 3745 89
all 3746
imp 3747 89
imp 3748 3244
all 3749
all 3750
* 785 132
s 3752
* 3753 5
s 3754
= 727 3755
imp 3756 89
all 3757
imp 3758 89
* 1 3755
+ 3760 117
= 17 3761
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
imp 3759 3766
imp 3767 89
imp 3768 89
imp 3751 3769
imp 3770 89
imp 3771 89
imp 237 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 850 3780
all 3781
all 3782
imp 3161 3783
imp 745 3190
all 3785
all 3786
imp 3787 839
imp 3788 89
imp 3789 89
imp 237 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 1912 3299
all 3799
all 3800
imp 3801 1933
imp 3802 89
imp 3803 89
imp 237 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 850 3812
all 3813
all 3814
imp 3798 3815
all 3816
spec 1950 581 2198
spec 3817 117 3818
spec 3784 5 3819
mp 3053 3820 2198
spec 3743 17 3821
spec 3690 1 3822
mp 2441 3823 2198
subst 3649 411 574 3652 3824
mp 3482 3622 3825
mp 3458 3826 2198
subst 3424 1 257 3827 2198
mp 2817 3400 3828
spec 1705 5 2198
mp 2793 3829 3830
= 2536 17
imp 3832 89
all 3833
imp 3834 89
= 25 574
imp 3836 89
all 3837
imp 3838 89
imp 342 1113
imp 126 3840
spec 219 5 2198
spec 3841 257 3842
= 727 6
imp 3844 89
all 3845
imp 3846 89
imp 3847 126
spec 330 5 2198
spec 3848 257 3849
= 6 625
= 173 1
= 727 5
imp 3853 89
all 3854
imp 3855 89
imp 3852 3856
spec 115 6 2198
spec 3857 625 3858
= 6 51
imp 3860 89
= 2098 851
imp 3862 89
all 3863
imp 3864 89
= 59 2255
imp 3866 89
all 3867
imp 3868 89
= 1 851
imp 1707 3870
imp 3869 3871
= 222 851
imp 3873 89
all 3874
imp 3875 89
all 3872
imp 3877 89
imp 3876 3878
imp 3879 89
spec 1962 625 2198
mp 3880 3881 2198
spec 3872 6 3882
= 117 1442
imp 3884 89
all 3885
imp 3886 89
= 132 1442
imp 3888 89
all 3889
imp 3890 89
imp 3424 2127
imp 3891 3892
imp 2119 3893
= 117 0
imp 3895 89
= 633 6
imp 3897 89
all 3898
imp 3899 89
imp 3704 3900
imp 2123 3901
imp 3896 3902
all 3903
spec 2132 5 2198
spec 3904 17 3905
spec 3894 257 3906
= 0 5
= 0 1
imp 3909 89
imp 307 3910
spec 194 0 2198
spec 3911 5 3912
spec 3345 5 3350
mp 3343 3914 3352
spec 3355 5 3356
mp 991 3916 2663
mp 2821 3917 3399
mp 303 3915 3918
mp 303 3913 3919
refl 5
law 3921
subst 966 5 0 2198 3922
mp 3908 3920 3923
intro 3924
mp 2138 3907 3925
mp 3887 3926 2198
mp 2817 3927 3828
mp 3865 3883 3928
= 222 51
imp 3930 89
all 3931
imp 3932 89
spec 186 51 2198
= 222 173
imp 3935 89
all 3936
imp 3937 89
= 222 361
imp 3939 89
all 3940
imp 3941 89
imp 3856 1955
imp 3942 3943
spec 3035 6 3036
spec 3944 51 3945
imp 307 2142
spec 180 51 2198
spec 3947 5 3948
mp 303 3949 3918
mp 3938 3946 3950
spec 3857 51 3858
mp 3860 3952 2198
mp 1676 3951 3953
mp 3933 3934 3954
intro 3955
mp 3861 3929 3956
mp 3851 3859 3957
mp 855 3850 3958
mp 3839 3843 3959
= 2220 173
imp 3961 89
all 3962
imp 3963 89
= 2256 6
imp 3965 89
all 3966
imp 3967 89
imp 3968 2561
spec 330 257 2198
spec 3969 5 3970
= 625 6
= 851 1
= 2256 5
imp 3974 89
all 3975
imp 3976 89
imp 3973 3977
spec 115 625 2198
spec 3978 6 3979
= 1 173
refl 6
law 3982
subst 3981 6 625 3957 3983
mp 3972 3980 3984
mp 3964 3971 3985
mp 3835 3960 3986
subst 966 5 257 3987 3922
mp 2766 3831 3988
refl 411
law 3990
subst 2765 17 51 3989 3991
subst 2762 2763 117 2764 3992
subst 2761 411 117 3993 2198
subst 2760 574 117 3994 3651
subst 2712 117 574 3995 2198
mp 2521 2759 3996
mp 2531 2678 3997
mp 2487 2198 3998
mp 2521 3999 3996
intro 4000
mp 2524 2525 4001
intro 4002
mp 2482 2198 4003
intro 4004
gen 4005
mp 2443 2445 4006
intro 4007
dne 4008
mp 2427 2198 4009
intro 4010
gen 4011
mp 2355 2391 4012
intro 4013
dne 4014
intro 4015
mp 2203 2198 2198
intro 4017
intro 4018
mp 2205 2198 4019
intro 4020
dne 4021
mp 2203 4016 4022
intro 4023
mp 1446 2198 2198
intro 4025
intro 4026
mp 2205 2198 4027
intro 4028
dne 4029
mp 1446 4024 4030
intro 4031
mp 2206 2198 2198
intro 4033
intro 4034
mp 2208 2198 4035
intro 4036
dne 4037
mp 2206 4032 4038
intro 4039
mp 1509 2198 2198
intro 4041
intro 4042
mp 2208 2198 4043
intro 4044
dne 4045
mp 1509 4040 4046
intro 4047
mp 2209 4048 2198
mp 2322 2198 4049
intro 4050
gen 4051
mp 2211 2198 4052
intro 4053
dne 4054
mp 2286 2198 4055
intro 4056
gen 4057
mp 2214 2198 4058
intro 4059
dne 4060
mp 2250 2198 4061
intro 4062
gen 4063
mp 2217 2219 4064
intro 4065
dne 4066
intro 4067
intro 4068
intro 4069
intro 4070
gen 4071
gen 4072
gen 4073
mp 2197 2202 4074
intro 4075
= 633 173
imp 4077 89
all 4078
imp 4079 89
* 785 785
* 5 4081
s 4082
+ 4083 1
= 4084 263
imp 4085 89
all 4086
imp 4087 89
+ 268 4082
= 132 4089
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
imp 4088 4094
imp 4095 89
imp 256 4096
imp 745 4097
all 4098
all 4099
imp 4100 839
imp 4101 89
imp 4102 89
imp 237 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
* 2450 2450
* 5 4114
s 4115
+ 4116 1
= 4117 263
imp 4118 89
all 4119
imp 4120 89
+ 268 4115
= 132 4122
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
imp 4121 4127
imp 4128 89
imp 256 4129
imp 745 4130
all 4131
all 4132
imp 4133 839
imp 4134 89
imp 4135 89
imp 237 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
spec 897 1985 2198
spec 4147 1 4148
* 625 1
= 4150 361
imp 4151 89
all 4152
imp 4153 89
+ 623 1827
* 851 1
+ 0 4156
= 4155 4157
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
+ 17 2495
* 2255 1
+ 0 4166
= 4165 4167
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
= 4156 5
imp 4175 89
all 4176
imp 4177 89
imp 4174 4178
spec 1067 623 2198
spec 4179 173 4180
+ 851 1827
= 4182 4157
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
+ 851 4156
= 4155 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
+ 625 2495
+ 2255 4166
= 4198 4199
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
+ 2255 2495
+ 17 4166
= 4207 4208
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
= 4198 4208
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4215 4222
imp 4206 4223
+ 851 2686
* 2291 1
+ 117 4226
= 4225 4227
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
+ 117 2686
+ 17 4226
= 4235 4236
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
= 4225 4236
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4243 4250
imp 4234 4251
all 4252
+ 132 3432
* 2396 1
+ 117 4255
= 4254 4256
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
+ 117 3432
+ 17 4255
= 4264 4265
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
= 4254 4265
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4272 4279
imp 4263 4280
all 4281
all 4282
spec 1252 623 2198
spec 4283 173 4284
spec 4253 623 4285
spec 4224 0 4286
+ 132 51
+ 257 51
= 4289 1
+ 51 132
= 1 625
= 625 1
+ 1 257
= 2483 4294
spec 15 132 2198
spec 4295 51 4296
= 1 4289
+ 132 0
s 4299
+ 257 0
s 4301
= 4302 198
add0 132
law 4304
refl 4300
law 4306
subst 4303 4299 132 4305 4307
addS 132 0
law 4309
subst 4290 4300 623 4308 4310
refl 4288
law 4312
subst 4298 4288 623 4311 4313
subst 4293 4288 4291 4297 4314
refl 623
law 4316
subst 4292 623 4291 4315 4317
subst 4290 4291 623 4318 4297
+ 581 51
+ 4320 4166
= 4165 4321
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
+ 17 51
+ 117 51
= 4330 1
+ 51 17
= 1 361
= 361 1
+ 1 117
= 118 4335
spec 15 17 2198
spec 4336 51 4337
= 1 4330
+ 17 0
s 4340
+ 117 0
s 4342
= 4343 198
add0 17
law 4345
refl 4341
law 4347
subst 4344 4340 17 4346 4348
addS 17 0
law 4350
subst 4331 4341 173 4349 4351
refl 4329
law 4353
subst 4339 4329 173 4352 4354
subst 4334 4329 4332 4338 4355
refl 173
law 4357
subst 4333 173 4332 4356 4358
subst 4331 4332 173 4359 4338
+ 132 1827
+ 574 4156
= 4361 4362
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
+ 257 2495
+ 581 4166
= 4370 4371
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
+ 257 17
+ 4379 2495
+ 581 17
+ 4381 4166
= 4380 4382
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4378 4389
+ 574 2686
= 4391 4227
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
+ 574 17
+ 4399 2686
+ 1189 4226
= 4400 4401
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
imp 4398 4408
all 4409
+ 138 3432
+ 1189 4255
= 4411 4412
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4263 4419
all 4420
all 4421
spec 1976 623 2198
spec 4422 17 4423
spec 4410 132 4424
spec 4390 51 4425
= 4370 4208
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
+ 2616 4166
= 4165 4434
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
* 1 132
* 117 581
s 4443
+ 4444 1
= 4445 1828
imp 4446 89
all 4447
imp 4448 89
+ 1833 4443
= 17 4450
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
imp 4449 4455
imp 4456 89
imp 4457 89
imp 1826 4458
imp 4459 89
imp 4460 89
imp 237 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
= 2157 1828
imp 4470 89
all 4471
imp 4472 89
+ 1833 257
= 17 4474
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
imp 4473 4479
imp 4480 89
imp 4481 89
imp 1826 4482
imp 4483 89
imp 4484 89
imp 237 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 2491 2973
all 4494
all 4495
imp 4496 3374
imp 4497 89
imp 4498 89
imp 237 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4496 3150
imp 4508 89
imp 4509 89
imp 237 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
all 4516
imp 4517 89
= 117 1
imp 4518 4519
imp 4507 4520
imp 2682 2339
all 4522
all 4523
imp 4524 2935
imp 4525 89
imp 4526 89
imp 237 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 4524 2701
imp 4536 89
imp 4537 89
imp 237 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4546 109
imp 4535 4547
all 4548
imp 1463 2372
all 4550
all 4551
imp 4552 1498
imp 4553 89
imp 4554 89
imp 237 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4552 1586
imp 4564 89
imp 4565 89
imp 237 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 4574 109
imp 4563 4575
all 4576
all 4577
spec 1671 132 2198
spec 4578 117 4579
spec 4549 17 4580
spec 4521 4442 4581
mp 4493 4582 2198
imp 573 2973
all 4584
all 4585
* 132 752
s 4587
+ 4588 1
= 4589 2159
imp 4590 89
all 4591
imp 4592 89
+ 2164 4587
= 17 4594
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
imp 4593 4599
imp 4600 89
imp 4601 89
imp 4586 4602
imp 4603 89
imp 4604 89
imp 237 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
s 2728
= 4614 1
= 1 132
refl 117
law 4617
subst 4616 117 1428 2198 4618
+ 5 5
+ 51 4620
+ 2728 51
= 1 4622
= 4622 1
+ 4620 51
+ 17 17
+ 4626 51
= 4627 1
+ 51 5
+ 5 4629
+ 17 294
+ 51 25
= 4631 4632
+ 117 8
+ 5 118
= 4634 4635
all 4636
spec 34 5 2198
spec 4637 51 4638
spec 4633 5 4639
+ 5 51
+ 5 4641
+ 17 4329
= 4643 25
= 25 42
spec 15 5 2198
spec 4645 51 4646
refl 4642
law 4648
subst 4644 4641 4629 4647 4649
+ 4626 1
+ 17 25
= 4651 4652
= 164 4634
all 4654
spec 23 5 2198
spec 4655 5 4656
spec 4653 51 4657
subst 4628 4642 4630 4650 4658
subst 4628 4630 4621 4640 4659
+ 1 51
= 4622 4661
= 2728 1
+ 51 51
* 4664 5
* 4664 17
= 4666 1
+ 223 223
+ 2642 2642
= 4669 1
+ 5 223
+ 17 2642
= 4672 25
spec 56 5 2198
refl 4671
law 4675
subst 4673 223 5 4674 4676
+ 1 2642
= 4669 4678
refl 4668
law 4680
subst 4679 223 5 4674 4681
subst 4670 4671 4620 4677 4682
* 4664 1
+ 55 55
= 4684 4685
* 4629 1
+ 55 59
= 4687 4688
all 4689
spec 80 51 2198
spec 4690 51 4691
spec 4686 5 4692
subst 4667 4668 4620 4683 4693
* 1 17
= 2728 4695
= 1 4664
= 4664 1
+ 51 0
s 4699
= 4700 198
add0 51
law 4702
refl 4700
law 4704
subst 4701 4699 51 4703 4705
addS 51 0
law 4707
subst 4698 4700 221 4706 4708
refl 4664
law 4710
subst 4697 4664 221 4709 4711
refl 1427
law 4713
subst 4696 221 4664 4712 4714
subst 4663 4665 4620 4694 4715
refl 1428
law 4717
subst 4662 1427 4620 4716 4718
subst 4624 4625 4621 4660 4719
subst 4623 1428 4621 4720 4718
s 4620
= 1 4627
+ 4620 0
s 4724
+ 4626 0
s 4726
= 4727 198
add0 4620
law 4729
refl 4725
law 4731
subst 4728 4724 4620 4730 4732
addS 4620 0
law 4734
subst 4628 4725 4722 4733 4735
refl 4625
law 4737
subst 4723 4625 4722 4736 4738
= 4614 198
refl 1680
law 4741
subst 4740 1427 4620 4716 4742
subst 4615 4722 4625 4739 4743
subst 4615 4625 4621 4660 4744
subst 4615 4621 1428 4721 4745
subst 4615 1428 117 4619 4746
= 174 2537
imp 4748 89
all 4749
imp 4750 89
imp 4751 1758
all 4752
all 4753
s 2565
* 4755 5
s 4756
= 727 4757
imp 4758 89
all 4759
imp 4760 89
* 1 4757
+ 4762 117
= 17 4763
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
imp 4761 4768
imp 4769 89
imp 4770 89
imp 4754 4771
imp 4772 89
imp 4773 89
imp 237 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
* 221 581
= 174 4783
imp 4784 89
all 4785
imp 4786 89
imp 4787 2973
all 4788
all 4789
s 2526
* 4791 5
s 4792
= 727 4793
imp 4794 89
all 4795
imp 4796 89
* 1 4793
+ 4798 117
= 17 4799
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
imp 4797 4804
imp 4805 89
imp 4806 89
imp 4790 4807
imp 4808 89
imp 4809 89
imp 237 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
s 4783
= 174 4819
imp 4820 89
all 4821
imp 4822 89
imp 4823 2973
all 4824
all 4825
* 117 752
s 4827
+ 4828 1
s 4791
* 4830 5
s 4831
= 4829 4832
imp 4833 89
all 4834
imp 4835 89
* 1 4832
+ 4837 4827
= 17 4838
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
imp 4836 4843
imp 4844 89
imp 4845 89
imp 4826 4846
imp 4847 89
imp 4848 89
imp 237 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4818 4857
imp 745 2339
all 4859
all 4860
imp 4861 839
imp 4862 89
imp 4863 89
imp 237 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 855 2339
all 4873
all 4874
* 117 785
s 4876
+ 4877 1
= 4878 864
imp 4879 89
all 4880
imp 4881 89
+ 869 4876
= 17 4883
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
imp 4882 4888
imp 4889 89
imp 4890 89
imp 4875 4891
imp 4892 89
imp 4893 89
imp 237 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 4872 4902
all 4903
spec 892 132 2198
spec 4904 1427 4905
spec 4858 1 4906
imp 1463 4130
all 4908
all 4909
imp 4910 1586
imp 4911 89
imp 4912 89
imp 237 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 4818
* 2323 2323
* 5 4923
s 4924
+ 4925 1
= 4926 263
imp 4927 89
all 4928
imp 4929 89
+ 268 4924
= 132 4931
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
imp 4930 4936
imp 4937 89
imp 256 4938
imp 745 4939
all 4940
all 4941
imp 4942 839
imp 4943 89
imp 4944 89
imp 237 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4751 2339
all 4954
all 4955
imp 4956 4771
imp 4957 89
imp 4958 89
imp 237 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 4953 4967
all 4968
imp 1981 1758
all 4970
all 4971
* 581 581
s 4973
+ 4974 1
= 4975 1990
imp 4976 89
all 4977
imp 4978 89
+ 1995 4973
= 17 4980
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
imp 4979 4985
imp 4986 89
imp 4987 89
imp 4972 4988
imp 4989 89
imp 4990 89
imp 237 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 1981 2973
all 5000
all 5001
= 727 1990
imp 5003 89
all 5004
imp 5005 89
+ 1995 117
= 17 5007
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
imp 5006 5012
imp 5013 89
imp 5014 89
imp 5002 5015
imp 5016 89
imp 5017 89
imp 237 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 4751 2372
all 5027
all 5028
imp 5029 4771
imp 5030 89
imp 5031 89
imp 237 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 850 5040
all 5041
all 5042
imp 5026 5043
* 132 132
imp 1912 3105
all 5046
all 5047
imp 5048 1933
imp 5049 89
imp 5050 89
imp 237 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 850 5059
all 5060
all 5061
imp 4872 5062
all 5063
spec 1950 132 2198
spec 5064 221 5065
spec 5044 5045 5066
spec 2015 132 2198
mp 4999 5067 5068
spec 4969 5 5069
spec 4922 1 5070
mp 4111 5071 2198
mp 4782 4907 5072
subst 4613 1680 117 4747 5073
mp 4469 4583 5074
refl 17
law 5076
subst 947 17 4442 5075 5077
+ 17 1827
+ 51 4156
= 5079 5080
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
+ 117 2495
+ 51 4166
= 5088 5089
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
+ 411 2495
+ 2642 4166
= 5097 5098
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 5096 5105
+ 132 2686
= 5107 4227
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
+ 151 2686
+ 411 4226
= 5115 5116
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
imp 5114 5123
all 5124
+ 151 3432
+ 411 4255
= 5126 5127
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 4263 5134
all 5135
all 5136
spec 2029 623 2198
spec 5137 1 5138
spec 5125 51 5139
spec 5106 132 5140
= 4165 5089
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 4921 5148
+ 17 2686
+ 51 4226
= 5150 5151
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 4953 5158
all 5159
* 574 574
+ 5161 1827
= 5162 5080
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
+ 17 3432
+ 51 4255
= 5170 5171
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 850 5178
all 5179
all 5180
imp 5148 5181
spec 2093 623 2198
spec 5182 5045 5183
imp 1281 89
spec 2107 132 2198
mp 5185 5186 2198
mp 5169 5184 5187
spec 5160 5 5188
spec 5149 1 5189
mp 4111 5190 2198
mp 5087 5141 5191
subst 4441 4442 17 5078 5192
subst 4433 2591 132 2600 5193
mp 4369 4426 5194
subst 4328 4329 173 4360 5195
subst 4222 4288 623 4319 5196
mp 4197 4287 5197
spec 2117 623 2198
mp 4189 5198 5199
mp 4164 4181 5200
mp 4154 2198 5201
intro 5202
gen 5203
mp 4113 4149 5204
intro 5205
dne 5206
mp 4080 2198 5207
intro 5208
gen 5209
mp 2122 2198 5210
intro 5211
dne 5212
intro 5213
intro 5214
intro 5215
gen 5216
gen 5217
gen 5218
mp 2133 4076 5219
intro 5220
* 5 0
+ 5 5222
+ 0 59
= 5223 5224
imp 5225 89
all 5226
imp 5227 89
spec 2115 0 2198
* 1 0
+ 1 5230
+ 0 52
= 5231 5232
spec 5226 51 2198
= 5223 1
* 5 51
+ 0 5236
= 1 5237
= 5237 1
spec 3 1 2198
= 5237 2
spec 53 1 2198
refl 5232
law 5243
subst 5241 52 1 5242 5244
subst 5239 2 1 5240 5245
subst 5238 5232 1 5246 5244
+ 1 0
add0 1
law 5249
= 5223 8
mul0 1
law 5252
refl 5231
law 5254
subst 5251 5230 0 5253 5255
subst 5235 5248 1 5250 5256
subst 5235 1 5232 5247 5257
mp 5233 5234 5258
intro 5259
mp 5228 5229 5260
intro 5261
gen 5262
mp 2118 5221 5263
intro 5264
spec 400 1 2198
imp 3910 307
imp 102 5267
spec 215 0 2198
spec 5268 1 5269
spec 102 1 2198
mp 102 5270 5271
refl 0
law 5273
subst 196 0 1 2198 5274
mp 196 2198 5275
intro 5276
mp 3910 5272 5277
mp 307 5266 5278
+ 1985 2158
+ 51 366
= 5280 5281
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
subst 966 5 198 2198 3922
* 6 6
s 6
* 5291 0
+ 5290 5292
* 5291 1
+ 51 5294
= 5293 5295
imp 5296 89
all 5297
imp 5298 89
* 173 173
* 261 5
+ 5300 5301
* 261 1
+ 51 5303
= 5302 5304
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
spec 5309 0 2198
* 198 198
s 198
* 5312 0
+ 5311 5313
* 5312 1
+ 51 5315
= 5314 5316
spec 5297 1 2198
= 5293 1
* 1 1
+ 1 5320
+ 1 5321
+ 51 5322
* 5291 5
+ 51 5324
= 1 5325
= 5325 294
= 5324 1
+ 51 294
* 5329 1
+ 51 4629
* 5331 5
= 5332 1
* 294 1
+ 55 5334
* 4629 5
+ 223 5336
= 5337 1
+ 1 5334
+ 5 5336
= 5340 8
= 5336 1
+ 55 5320
+ 223 402
+ 1 402
= 5344 5345
spec 56 1 2198
refl 5343
law 5348
subst 5346 55 1 5347 5349
spec 4690 1 4691
spec 4689 1 5351
subst 5342 5343 5321 5350 5352
refl 5339
law 5354
subst 5341 5334 5321 5353 5355
+ 1 5336
= 5337 5357
refl 5335
law 5359
subst 5358 55 1 5347 5360
subst 5338 5339 5322 5356 5361
* 5331 1
+ 55 4687
= 5363 5364
spec 4690 294 4691
spec 5365 1 5366
subst 5333 5335 5322 5362 5367
= 5324 64
= 5291 1
+ 294 51
+ 4629 51
= 5372 1
+ 51 4661
+ 51 4641
= 5375 294
spec 15 1 2198
spec 14 51 5377
refl 5374
law 5379
subst 5376 4661 294 5378 5380
+ 4629 1
+ 51 8
= 5382 5383
all 5384
spec 23 51 2198
spec 5385 1 5386
spec 5384 51 5387
subst 5373 5374 5329 5381 5388
s 294
= 1 5372
+ 294 0
s 5392
+ 4629 0
s 5394
= 5395 198
add0 294
law 5397
refl 5393
law 5399
subst 5396 5392 294 5398 5400
addS 294 0
law 5402
subst 5373 5393 5390 5401 5403
refl 5371
law 5405
subst 5391 5371 5390 5404 5406
= 5291 198
= 6 1
= 1 4641
= 4641 1
s 5248
+ 5 0
s 5413
= 5414 198
refl 5412
law 5416
subst 5415 5248 1 5250 5417
addS 1 0
law 5419
subst 5411 5412 198 5418 5420
refl 4661
law 5422
subst 5410 4661 198 5421 5423
subst 5409 4661 294 5378 5424
refl 5312
law 5426
subst 5408 198 294 5425 5427
subst 5370 5390 5371 5407 5428
subst 5370 5371 5329 5389 5429
refl 5315
law 5431
subst 5369 5312 5329 5430 5432
subst 5328 5330 5322 5368 5433
refl 5316
law 5435
subst 5327 5315 5322 5434 5436
subst 5326 5316 5323 5437 5436
+ 5323 0
add0 5323
law 5440
+ 5323 5313
+ 5 402
+ 5 5443
+ 51 5444
+ 5445 5292
+ 5445 1
= 5446 5447
= 5292 1
* 5329 0
mul0 5329
law 5451
= 5292 5230
refl 5313
law 5454
subst 5453 5312 5329 5430 5455
subst 5449 5450 0 5452 5456
refl 5442
law 5458
subst 5448 5313 0 5457 5459
+ 1 5292
= 5293 5461
= 5290 1
* 294 294
* 4629 4629
= 5465 1
+ 294 5321
spec 5384 5321 5387
* 51 294
* 1 294
+ 5469 5470
* 51 4629
* 5 4629
+ 5472 5473
= 5474 1
+ 294 5470
+ 4629 5473
= 5477 5382
= 5473 1
+ 52 5320
+ 5236 402
= 5481 5345
refl 5480
law 5483
subst 5482 52 1 5242 5484
* 5 294
+ 5236 59
= 5486 5487
spec 74 1 2198
spec 73 51 5489
spec 5488 1 5490
subst 5479 5480 5321 5485 5491
refl 5476
law 5493
subst 5478 5470 5321 5492 5494
+ 1 5473
= 5474 5496
= 5472 1
* 51 51
+ 5499 55
+ 5499 223
= 5501 1
+ 51 55
+ 51 223
= 5504 294
refl 5503
law 5506
subst 5505 55 1 5347 5507
+ 1 223
= 5501 5509
spec 56 51 2198
refl 5500
law 5512
subst 5510 5499 51 5511 5513
subst 5502 5503 294 5508 5514
= 5469 5500
* 51 8
+ 223 55
= 5517 5518
all 5519
spec 74 51 2198
spec 5520 51 5521
spec 5516 1 5522
subst 5498 5500 294 5515 5523
refl 5471
law 5525
subst 5497 5469 294 5524 5526
subst 5475 5476 5467 5495 5527
spec 4689 294 5351
subst 5466 5471 5467 5528 5529
subst 5466 5467 5323 5468 5530
* 294 198
* 4629 6
= 5533 4687
refl 5532
law 5535
subst 5534 198 294 5425 5536
* 1 6
= 5290 5538
refl 5311
law 5540
subst 5539 198 294 5425 5541
subst 5463 5532 5464 5537 5542
subst 5463 5464 5323 5531 5543
refl 5314
law 5545
subst 5462 5311 5323 5544 5546
subst 5319 5442 5439 5460 5547
subst 5319 5439 5323 5441 5548
subst 5319 5323 5316 5438 5549
mp 5317 5318 5550
intro 5551
mp 5299 5310 5552
intro 5553
subst 2106 198 5 5289 5554
mp 5288 2198 5555
intro 5556
gen 5557
mp 201 5279 5558
intro 5559
dne 5560
intro 5561
gen 5562
mp 2108 5265 5563
intro 5564
imp 1554 2088
all 5566
imp 2090 5567
all 5568
+ 51 1071
= 1080 5570
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
imp 1652 5577
all 5578
ind 2090
imp 241 835
all 5581
all 5582
imp 5583 1641
imp 5584 89
imp 5585 89
imp 237 5586
imp 5587 89
imp 5588 89
all 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 5594 1009
spec 1654 5 2198
spec 5595 1 5596
mp 1652 5597 2198
refl 1
law 5599
subst 986 1 51 5598 5600
= 2080 1233
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
spec 1262 17 2198
spec 5608 51 5609
subst 2088 51 1 5601 5610
intro 5611
gen 5612
mp 5579 5580 5613
= 174 2255
imp 5615 89
all 5616
imp 5617 89
imp 5618 1570
all 5619
all 5620
s 625
* 5622 5
s 5623
= 727 5624
imp 5625 89
all 5626
imp 5627 89
* 1 5624
+ 5629 117
= 17 5630
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
imp 5628 5635
imp 5636 89
imp 5637 89
imp 5621 5638
imp 5639 89
imp 5640 89
imp 237 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 1826 3413
imp 5650 89
imp 5651 89
imp 237 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
= 5 4442
imp 5661 89
imp 5660 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 5649 5667
imp 855 1758
all 5669
all 5670
imp 5671 1543
imp 5672 89
imp 5673 89
imp 237 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
* 1 257
= 5 5683
imp 5684 89
imp 3001 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5682 5690
all 5691
spec 1608 17 2198
spec 5692 5 5693
spec 5668 1 5694
mp 1554 5695 2198
+ 51 1315
= 2047 5697
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
* 581 5
+ 17 5705
* 581 1
+ 51 5707
= 5706 5708
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
subst 966 5 1598 2198 3922
* 117 574
+ 5717 5705
+ 17 5707
= 5718 5719
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
+ 5499 5707
= 5706 5727
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
refl 1598
law 5735
= 1314 5697
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
+ 17 1313
= 5744 5697
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
+ 117 5705
= 5752 5708
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
+ 574 5705
= 5760 5719
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
+ 2642 5707
= 5718 5768
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 5767 5775
imp 5759 5776
* 752 5
+ 132 5778
* 752 1
+ 51 5780
= 5779 5781
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
+ 117 5778
+ 17 5780
= 5789 5790
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
+ 1097 5778
+ 2642 5780
= 5798 5799
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5797 5806
imp 5788 5807
all 5808
* 785 5
+ 257 5810
* 785 1
+ 132 5812
= 5811 5813
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
+ 117 5810
+ 17 5812
= 5821 5822
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
+ 1781 5810
+ 151 5812
= 5830 5831
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 5829 5838
imp 5820 5839
all 5840
all 5841
* 2450 5
+ 257 5843
* 2450 1
+ 132 5845
= 5844 5846
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
+ 117 5843
+ 17 5845
= 5854 5855
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
+ 1781 5843
+ 151 5845
= 5863 5864
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5862 5871
imp 5853 5872
all 5873
all 5874
all 5875
spec 2070 132 2198
spec 5876 1 5877
spec 5842 51 5878
spec 5809 117 5879
spec 5777 51 5880
imp 5660 5715
spec 5882 1 2198
mp 1597 5883 2198
mp 5751 5881 5884
mp 5743 5885 2198
subst 5734 1598 1598 5736 5886
subst 5726 5499 51 5511 5887
subst 5715 1598 5 5716 5888
intro 5889
mp 1599 2198 2198
intro 5891
intro 5892
mp 1601 2198 5893
intro 5894
dne 5895
mp 1599 5890 5896
intro 5897
mp 1597 2198 2198
intro 5899
intro 5900
mp 1601 2198 5901
intro 5902
dne 5903
mp 1597 5898 5904
intro 5905
mp 1602 5906 2198
mp 5704 2198 5907
intro 5908
gen 5909
mp 1604 5696 5910
intro 5911
dne 5912
intro 5913
gen 5914
intro 5915
gen 5916
mp 5569 5614 5917
intro 5918
gen 5919
gen 5920
mp 2094 5565 5921
intro 5922
+ 1097 1313
= 5924 2057
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
+ 1097 1315
= 2056 5932
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
+ 1916 5705
* 257 132
+ 5941 5707
= 5940 5942
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
+ 5941 5705
= 5950 5719
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
= 5940 5719
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
imp 5957 5964
imp 5949 5965
* 581 257
+ 5967 5778
+ 117 5780
= 5968 5969
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
all 5974
imp 5975 89
= 5968 5790
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5797 5983
imp 5976 5984
all 5985
+ 132 5810
+ 117 5812
= 5987 5988
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
= 5987 5822
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 5829 6002
imp 5995 6003
all 6004
all 6005
spec 1252 132 2198
spec 6006 153 6007
spec 5986 69 6008
spec 5966 70 6009
+ 257 5707
= 5760 6011
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
* 574 17
+ 6019 5705
* 257 17
+ 6021 5707
= 6020 6022
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 6018 6029
+ 581 5778
= 6031 5969
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
* 581 17
+ 6039 5778
+ 411 5780
= 6040 6041
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 6038 6048
all 6049
+ 151 5810
+ 411 5812
= 6051 6052
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 5995 6059
all 6060
all 6061
spec 2029 132 2198
spec 6062 117 6063
spec 6050 17 6064
spec 6030 5 6065
mp 1323 6066 2198
mp 5939 6010 6067
+ 132 5705
+ 117 5707
= 6069 6070
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
+ 2031 5705
+ 2033 5707
= 6078 6079
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
imp 6077 6086
+ 257 5778
= 6088 5969
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
* 17 257
+ 6096 5778
+ 2033 5780
= 6097 6098
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 6095 6105
all 6106
+ 2031 5810
+ 2033 5812
= 6108 6109
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 5995 6116
all 6117
all 6118
spec 2045 132 2198
spec 6119 5 6120
spec 6107 1 6121
spec 6087 17 6122
mp 2055 6123 2198
mp 5931 6068 6124
intro 6125
intro 6126
gen 6127
gen 6128
gen 6129
gen 6130
gen 6131
mp 2071 5923 6132
intro 6133
+ 859 1313
* 117 132
+ 6136 1315
= 6135 6137
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
* 132 574
+ 6145 5705
* 132 257
+ 6147 5707
= 6146 6148
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
* 574 411
+ 859 6156
= 6157 6137
imp 6158 89
all 6159
imp 6160 89
spec 6153 69 2198
* 257 69
+ 2031 6163
* 257 70
+ 2033 6165
= 6164 6166
spec 6159 70 2198
= 6157 1
* 17 1167
+ 257 6019
* 117 6171
= 6172 1
* 17 1168
+ 132 1313
* 117 6175
= 6176 1
* 1 6096
+ 6178 2033
* 574 153
+ 6136 6180
= 1 6181
= 6181 1
+ 2033 6178
+ 6136 1
+ 1 6136
= 6185 6186
spec 15 2033 2198
spec 6187 6178 6188
= 6181 6185
= 6180 1
* 257 4695
* 5 117
* 574 6193
= 6194 1
* 1 6021
* 574 117
* 5 6197
= 6198 59
* 1 574
= 1315 6200
spec 66 257 2198
spec 6201 17 6202
refl 6196
law 6204
subst 6199 6021 6096 6203 6205
* 5683 17
* 1610 1
* 5 1315
= 6208 6209
spec 86 1 2198
spec 85 257 6211
spec 6210 17 6212
* 1158 17
* 1313 117
= 6215 1598
spec 6201 1 6202
refl 6214
law 6218
subst 6216 1158 5683 6217 6219
= 1 6215
* 1313 1
* 574 59
= 6222 6223
* 5705 1
* 581 59
= 6225 6226
all 6227
spec 86 257 2198
spec 6228 1 6229
spec 6224 17 6230
subst 6221 6214 6192 6231 6219
subst 6195 6214 6207 6220 6232
subst 6195 6207 6196 6213 6233
subst 6195 6196 6178 6206 6234
= 6180 1315
= 316 1598
spec 66 17 2198
spec 6237 1 6238
refl 6165
law 6240
subst 6236 70 4695 6239 6241
subst 6191 6192 6178 6235 6242
refl 6166
law 6244
subst 6190 6165 6178 6243 6245
subst 6183 6184 6179 6189 6246
subst 6182 6166 6179 6247 6245
+ 5683 117
* 17 6249
+ 1610 132
* 117 6251
= 6252 1
* 17 5683
+ 6254 2033
* 117 1610
+ 6256 6136
= 6257 6186
= 6256 1
* 4695 257
* 6193 1
* 5 316
= 6261 6262
spec 85 17 6211
spec 6263 257 6264
* 70 257
* 153 574
= 6267 6200
refl 6266
law 6269
subst 6268 70 4695 6239 6270
= 1 6267
* 153 1
* 117 59
= 6273 6274
* 1069 1
* 132 59
= 6276 6277
all 6278
spec 86 17 2198
spec 6279 1 6280
spec 6275 257 6281
subst 6272 6266 6254 6282 6270
subst 6259 6266 6260 6271 6283
subst 6259 6260 6178 6265 6284
refl 6255
law 6286
subst 6258 6254 6178 6285 6287
+ 1610 1
* 117 6289
+ 6256 316
= 6290 6291
* 132 8
+ 1069 1071
= 6293 6294
all 6295
spec 74 17 2198
spec 6296 5683 6297
spec 6292 117 6298
subst 6253 6255 6179 6288 6299
= 6176 316
= 6175 1
+ 117 5683
+ 1 132
= 133 6304
spec 15 117 2198
spec 6305 5683 6306
= 6175 133
refl 1168
law 6309
subst 6308 1158 5683 6217 6310
subst 6302 6303 6249 6307 6311
refl 6174
law 6313
subst 6301 1168 6249 6312 6314
subst 6177 6250 6179 6300 6315
subst 6177 6179 6166 6248 6316
= 6172 316
refl 6170
law 6319
subst 6318 1167 1168 2198 6320
subst 6173 6174 6166 6317 6321
* 5 6096
+ 6323 2031
= 1 6172
+ 258 132
* 17 6326
* 17 574
+ 6328 257
* 117 6329
= 6330 1
* 17 258
+ 6332 2031
* 117 6328
+ 6334 859
+ 1 859
= 6335 6336
= 6334 1
* 5 17
* 6339 257
* 2033 1
* 17 316
= 6341 6342
all 6275
spec 86 5 2198
spec 6344 17 6345
spec 6343 257 6346
* 69 257
* 411 574
= 6349 6200
spec 6237 5 6238
refl 6348
law 6352
subst 6350 69 6339 6351 6353
= 1 6349
* 411 1
* 117 70
= 6356 6357
spec 6279 5 6280
spec 6358 257 6359
subst 6355 6348 6332 6360 6353
subst 6338 6348 6340 6354 6361
subst 6338 6340 6323 6347 6362
refl 6333
law 6364
subst 6337 6332 6323 6363 6365
+ 6328 1
* 117 6367
+ 6334 316
= 6368 6369
spec 6296 258 6297
spec 6370 132 6371
subst 6331 6333 6324 6366 6372
= 6171 1
+ 132 258
spec 4295 258 4296
= 6171 2483
spec 6201 5 6202
refl 1167
law 6379
subst 6377 1155 258 6378 6380
subst 6374 6375 6326 6376 6381
subst 6318 1167 6326 6382 6320
subst 6173 6327 6324 6373 6383
subst 6325 6170 6324 6384 6320
+ 2031 6323
+ 859 1
= 6387 6336
spec 15 2031 2198
spec 6388 6323 6389
= 6157 6387
= 6156 1
* 257 6339
* 574 2033
= 6394 1
* 5 6021
* 17 6197
= 6397 70
refl 6396
law 6399
subst 6398 6021 6096 6203 6400
* 258 17
* 6328 1
* 17 1315
= 6403 6404
spec 6344 257 6345
spec 6405 17 6406
* 1155 17
* 6019 117
= 6409 1598
refl 6408
law 6411
subst 6410 1155 258 6378 6412
= 1 6409
* 6019 1
* 574 70
= 6415 6416
spec 6228 5 6229
spec 6417 17 6418
subst 6414 6408 6393 6419 6412
subst 6395 6408 6402 6413 6420
subst 6395 6402 6396 6407 6421
subst 6395 6396 6323 6401 6422
= 6156 1315
refl 6163
law 6425
subst 6424 69 6339 6351 6426
subst 6392 6393 6323 6423 6427
refl 6164
law 6429
subst 6391 6163 6323 6428 6430
subst 6169 6386 6324 6390 6431
subst 6169 6324 6170 6385 6432
subst 6169 6170 6166 6322 6433
mp 6167 6168 6434
intro 6435
mp 6161 6162 6436
intro 6437
mp 6155 2198 6438
intro 6439
gen 6440
mp 1171 2198 6441
intro 6442
dne 6443
mp 6144 2198 6444
intro 6445
gen 6446
mp 1174 2198 6447
intro 6448
dne 6449
intro 6450
gen 6451
gen 6452
gen 6453
gen 6454
mp 2046 6134 6455
intro 6456
+ 1781 6156
= 6458 5932
imp 6459 89
all 6460
imp 6461 89
spec 5947 69 2198
+ 151 6163
+ 411 6165
= 6464 6465
spec 6460 70 2198
= 6458 1
* 1167 17
* 6171 117
= 6470 1
* 1168 17
* 6175 117
= 6473 1
+ 1097 6180
= 1 6475
= 6475 1
+ 1 6180
= 6475 6478
= 1071 4442
spec 66 117 2198
spec 6480 17 6481
refl 6465
law 6483
subst 6479 411 2033 6482 6484
subst 6477 6166 6184 6246 6485
subst 6477 6184 6179 6189 6486
subst 6476 6465 6179 6487 6484
* 6249 17
* 6251 117
= 6490 1
+ 6207 411
* 1610 117
+ 6493 1097
= 6494 1
+ 6178 411
* 5 5717
+ 6497 1097
+ 6497 1
= 6498 6499
refl 6496
law 6501
subst 6500 411 2033 6482 6502
+ 1 1097
= 6494 6504
= 6493 1
subst 6506 6196 6178 6206 6213
refl 6492
law 6508
subst 6505 6207 6178 6507 6509
subst 6495 6496 6179 6503 6510
* 6251 1
+ 6208 1071
= 6512 6513
* 17 581
+ 6515 5
* 6516 1
* 6515 1
+ 6518 59
= 6517 6519
all 6520
spec 80 5683 2198
spec 6521 117 6522
spec 6514 17 6523
subst 6491 6492 6179 6511 6524
= 6473 1598
refl 6472
law 6527
subst 6526 1168 6249 6312 6528
subst 6474 6489 6179 6525 6529
subst 6474 6179 6465 6488 6530
= 6470 1598
refl 6469
law 6533
subst 6532 1167 1168 2198 6534
subst 6471 6472 6465 6531 6535
= 1 6470
* 6326 17
* 6329 117
= 6539 1
+ 6402 151
* 6328 117
+ 6542 1781
= 6543 1
+ 6323 151
* 17 5717
+ 6546 1781
+ 6546 1
= 6547 6548
= 1158 5683
spec 66 132 2198
spec 6550 17 6551
refl 6545
law 6553
subst 6549 151 2031 6552 6554
+ 1 1781
= 6543 6556
= 6542 1
subst 6558 6396 6323 6401 6407
refl 6541
law 6560
subst 6557 6402 6323 6559 6561
subst 6544 6545 6324 6555 6562
* 6329 1
+ 6403 1158
= 6564 6565
+ 4443 5
* 6567 1
* 4443 1
+ 6569 59
= 6568 6570
all 6571
spec 80 258 2198
spec 6572 132 6573
spec 6566 17 6574
subst 6540 6541 6324 6563 6575
subst 6532 1167 6326 6382 6534
subst 6471 6538 6324 6576 6577
subst 6537 6469 6324 6578 6534
+ 1 6156
= 6458 6580
refl 6464
law 6582
subst 6581 151 2031 6552 6583
subst 6468 6164 6386 6431 6584
subst 6468 6386 6324 6390 6585
subst 6468 6324 6469 6579 6586
subst 6468 6469 6465 6536 6587
mp 6466 6467 6588
intro 6589
mp 6462 6463 6590
intro 6591
mp 5949 2198 6592
intro 6593
gen 6594
mp 1171 2198 6595
intro 6596
dne 6597
mp 5939 2198 6598
intro 6599
gen 6600
mp 1174 2198 6601
intro 6602
dne 6603
intro 6604
gen 6605
gen 6606
gen 6607
gen 6608
mp 2030 6457 6609
intro 6610
imp 2769 1694
imp 6612 89
imp 6613 89
imp 237 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 1981 1625
all 6623
all 6624
s 6136
+ 6626 1
= 6627 1990
imp 6628 89
all 6629
imp 6630 89
+ 1995 6136
= 17 6632
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
imp 6631 6637
imp 6638 89
imp 6639 89
imp 6625 6640
imp 6641 89
imp 6642 89
imp 237 6643
imp 6644 89
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
imp 6622 6651
spec 892 1 2198
spec 891 51 6653
spec 6652 1 6654
spec 1705 1 2198
mp 1705 6655 6656
gen 6657
mp 2016 6611 6658
intro 6659
+ 257 117
+ 6661 1313
+ 132 117
+ 6663 1315
= 6662 6664
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
+ 1784 5705
+ 257 132
+ 6673 5707
= 6672 6674
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
+ 6661 6019
= 6682 6664
imp 6683 89
all 6684
imp 6685 89
spec 6679 5 2198
spec 6684 1 2198
= 6682 1
+ 1167 17
+ 6171 117
= 6691 1
+ 1168 17
+ 6175 117
= 6694 1
+ 5683 1157
+ 6663 1313
= 1 6697
= 6697 1
+ 1157 5683
+ 117 132
+ 6701 1610
= 6702 1
+ 17 6249
+ 117 6289
+ 1610 118
= 6705 6706
+ 132 8
+ 5 133
= 6708 6709
all 6710
spec 34 17 2198
spec 6711 5683 6712
spec 6707 117 6713
+ 17 6303
+ 132 1610
+ 117 6716
= 6717 118
refl 6715
law 6719
subst 6718 6303 6249 6307 6720
+ 6701 1
+ 117 133
= 6722 6723
+ 132 5
+ 6725 1
= 6726 6708
all 6727
spec 23 17 2198
spec 6728 117 6729
spec 6724 5683 6730
subst 6703 6715 6704 6721 6731
subst 6703 6704 6696 6714 6732
+ 6701 1313
= 6734 6722
refl 1159
law 6736
subst 6735 1158 5683 6217 6737
+ 1 1313
= 6697 6739
spec 6305 17 6306
refl 1965
law 6742
subst 6740 1189 1157 6741 6743
subst 6699 1159 6700 6738 6744
subst 6699 6700 6696 6733 6745
subst 6698 1965 6696 6746 6743
+ 6249 17
+ 6251 117
= 6749 1
+ 5683 1189
+ 1610 6663
= 6752 6289
refl 6751
law 6754
subst 6753 1189 1157 6741 6755
+ 6251 1
+ 1610 133
= 6757 6758
+ 6516 1
+ 6515 8
= 6760 6761
all 6762
spec 23 5683 2198
spec 6763 117 6764
spec 6759 17 6765
subst 6750 6751 6696 6756 6766
= 6694 4335
refl 6693
law 6769
subst 6768 1168 6249 6312 6770
subst 6695 6748 6696 6767 6771
subst 6695 6696 1965 6747 6772
= 6691 4335
refl 6690
law 6775
subst 6774 1167 1168 2198 6776
subst 6692 6693 1965 6773 6777
+ 258 1154
= 1 6691
+ 6326 17
+ 6329 117
= 6782 1
+ 258 138
+ 6328 6661
= 6785 6367
spec 4295 17 4296
refl 6784
law 6788
subst 6786 138 1154 6787 6789
+ 6329 1
+ 6328 2483
= 6791 6792
+ 6567 1
+ 4443 8
= 6794 6795
all 6796
spec 23 258 2198
spec 6797 132 6798
spec 6793 17 6799
subst 6783 6784 6779 6790 6800
subst 6774 1167 6326 6382 6776
subst 6692 6781 6779 6801 6802
subst 6780 6690 6779 6803 6776
+ 1154 258
+ 117 257
+ 6806 6328
= 6807 1
+ 17 6326
+ 117 6367
+ 6328 118
= 6810 6811
spec 6711 258 6712
spec 6812 132 6813
+ 17 6375
+ 257 6328
+ 117 6816
= 6817 118
refl 6815
law 6819
subst 6818 6375 6326 6376 6820
+ 6806 1
+ 117 2483
= 6822 6823
spec 6728 132 6729
spec 6824 258 6825
subst 6808 6815 6809 6821 6826
subst 6808 6809 6779 6814 6827
+ 6806 6019
= 6829 6822
refl 1156
law 6831
subst 6830 1155 258 6378 6832
+ 1 6019
= 6682 6834
refl 1964
law 6836
subst 6835 138 1154 6787 6837
subst 6689 1156 6805 6833 6838
subst 6689 6805 6779 6828 6839
subst 6689 6779 6690 6804 6840
subst 6689 6690 1965 6778 6841
mp 1966 6688 6842
intro 6843
mp 6686 6687 6844
intro 6845
mp 6681 2198 6846
intro 6847
gen 6848
mp 1171 2198 6849
intro 6850
dne 6851
mp 6671 2198 6852
intro 6853
gen 6854
mp 1174 2198 6855
intro 6856
dne 6857
intro 6858
gen 6859
gen 6860
gen 6861
gen 6862
mp 1977 6660 6863
intro 6864
mp 1958 2198 2198
intro 6866
intro 6867
mp 1960 2198 6868
intro 6869
dne 6870
intro 6871
gen 6872
mp 1963 6865 6873
intro 6874
* 752 851
= 174 6876
imp 6877 89
all 6878
imp 6879 89
imp 6880 1758
all 6881
all 6882
* 574 623
s 6884
* 6885 5
s 6886
= 727 6887
imp 6888 89
all 6889
imp 6890 89
* 1 6887
+ 6892 117
= 17 6893
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
imp 6891 6898
imp 6899 89
imp 6900 89
imp 6883 6901
imp 6902 89
imp 6903 89
imp 237 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 1554 6912
all 6913
imp 1946 6914
all 6915
* 581 0
= 174 6917
imp 6918 89
all 6919
imp 6920 89
imp 6921 1570
all 6922
all 6923
* 257 0
s 6925
* 6926 5
s 6927
= 727 6928
imp 6929 89
all 6930
imp 6931 89
* 1 6928
+ 6933 117
= 17 6934
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
imp 6932 6939
imp 6940 89
imp 6941 89
imp 6924 6942
imp 6943 89
imp 6944 89
imp 237 6945
imp 6946 89
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
imp 1652 6953
all 6954
ind 1946
* 752 0
= 174 6957
imp 6958 89
all 6959
imp 6960 89
imp 6961 1758
all 6962
all 6963
* 574 0
s 6965
* 6966 5
s 6967
= 727 6968
imp 6969 89
all 6970
imp 6971 89
* 1 6968
+ 6973 117
= 17 6974
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 6972 6979
imp 6980 89
imp 6981 89
imp 6964 6982
imp 6983 89
imp 6984 89
imp 237 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
imp 573 1758
all 6994
all 6995
= 222 2159
imp 6997 89
all 6998
imp 6999 89
+ 2164 51
= 17 7001
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 7000 7006
imp 7007 89
imp 7008 89
imp 6996 7009
imp 7010 89
imp 7011 89
imp 237 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
* 17 0
* 117 0
= 1 7022
mul0 17
law 7024
refl 7021
law 7026
subst 7023 7021 0 7025 7027
spec 292 117 2198
subst 7020 0 7021 7028 7029
subst 6993 51 1 5601 7030
intro 7031
gen 7032
mp 6955 6956 7033
* 785 2255
= 174 7035
imp 7036 89
all 7037
imp 7038 89
imp 7039 2973
all 7040
all 7041
* 581 625
s 7043
* 7044 5
s 7045
= 624 7046
imp 7047 89
all 7048
imp 7049 89
* 1 7046
+ 7051 132
= 17 7052
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
imp 7050 7057
imp 7058 89
imp 7059 89
imp 7042 7060
imp 7061 89
imp 7062 89
imp 237 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
* 2450 2291
= 174 7072
imp 7073 89
all 7074
imp 7075 89
imp 7076 2339
all 7077
all 7078
s 6876
* 7080 5
s 7081
= 727 7082
imp 7083 89
all 7084
imp 7085 89
* 1 7082
+ 7087 117
= 17 7088
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
imp 7086 7093
imp 7094 89
imp 7095 89
imp 7079 7096
imp 7097 89
imp 7098 89
imp 237 7099
imp 7100 89
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
imp 573 2339
all 7108
all 7109
* 132 581
s 7111
+ 7112 1
= 7113 2159
imp 7114 89
all 7115
imp 7116 89
+ 2164 7111
= 17 7118
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
imp 7117 7123
imp 7124 89
imp 7125 89
imp 7110 7126
imp 7127 89
imp 7128 89
imp 237 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
+ 151 132
* 132 173
+ 1781 257
= 7140 1
+ 2031 132
* 257 361
= 1 7143
= 7143 1
* 132 4332
+ 51 117
* 257 7147
= 7148 1
+ 132 2031
spec 4295 2031 4296
* 132 51
+ 7152 151
* 257 51
+ 7154 1781
= 7155 1
+ 132 151
+ 257 1781
= 7158 2483
refl 7157
law 7160
subst 7159 151 2031 6552 7161
= 7155 6556
spec 53 132 2198
refl 7153
law 7165
subst 7163 7152 132 7164 7166
subst 7156 7157 7150 7162 7167
* 257 294
+ 7154 1158
= 7169 7170
* 574 8
+ 1313 1315
= 7172 7173
all 7174
spec 74 132 2198
spec 7175 51 7176
spec 7171 17 7177
subst 7149 7153 7150 7168 7178
subst 7149 7150 7142 7151 7179
= 7143 1158
refl 7139
law 7182
subst 7181 173 4332 4356 7183
subst 7145 7146 7142 7180 7184
subst 7144 7139 7142 7185 7183
= 7140 4294
refl 7138
law 7188
subst 7187 151 2031 6552 7189
subst 7141 7142 7139 7186 7190
* 2450 752
+ 7192 2450
= 174 7193
imp 7194 89
all 7195
imp 7196 89
imp 7197 2339
all 7198
all 7199
s 1097
+ 7201 1
+ 1908 752
s 7203
* 7204 5
s 7205
= 7202 7206
imp 7207 89
all 7208
imp 7209 89
* 1 7206
+ 7211 1097
= 17 7212
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
imp 7210 7217
imp 7218 89
imp 7219 89
imp 7200 7220
imp 7221 89
imp 7222 89
imp 237 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 4546 7231
* 2323 785
+ 7233 574
= 174 7234
imp 7235 89
all 7236
imp 7237 89
imp 7238 2372
all 7239
all 7240
* 785 581
+ 7242 132
s 7243
* 7244 5
s 7245
= 1783 7246
imp 7247 89
all 7248
imp 7249 89
* 1 7246
+ 7251 1781
= 17 7252
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
imp 7250 7257
imp 7258 89
imp 7259 89
imp 7241 7260
imp 7261 89
imp 7262 89
imp 237 7263
imp 7264 89
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
imp 2386 7271
all 7272
= 174 7242
imp 7274 89
all 7275
imp 7276 89
imp 7277 2973
all 7278
all 7279
s 5967
* 7281 5
s 7282
= 727 7283
imp 7284 89
all 7285
imp 7286 89
* 1 7283
+ 7288 117
= 17 7289
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
imp 7287 7294
imp 7295 89
imp 7296 89
imp 7280 7297
imp 7298 89
imp 7299 89
imp 237 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
= 174 7192
imp 7309 89
all 7310
imp 7311 89
imp 7312 2339
all 7313
all 7314
s 1908
* 7316 5
s 7317
= 727 7318
imp 7319 89
all 7320
imp 7321 89
* 1 7318
+ 7323 117
= 17 7324
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
imp 7322 7329
imp 7330 89
imp 7331 89
imp 7315 7332
imp 7333 89
imp 7334 89
imp 237 7335
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
all 7341
imp 7342 89
imp 745 3105
all 7344
all 7345
imp 7346 839
imp 7347 89
imp 7348 89
imp 237 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
* 2356 2450
+ 7358 574
= 174 7359
imp 7360 89
all 7361
imp 7362 89
imp 7363 3105
all 7364
all 7365
+ 7192 132
s 7367
* 7368 5
s 7369
= 1783 7370
imp 7371 89
all 7372
imp 7373 89
* 1 7370
+ 7375 1781
= 17 7376
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
imp 7374 7381
imp 7382 89
imp 7383 89
imp 7366 7384
imp 7385 89
imp 7386 89
imp 237 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 7357 7395
all 7396
all 7397
imp 7343 7398
imp 1777 3190
all 7400
all 7401
imp 7402 1801
imp 7403 89
imp 7404 89
imp 237 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
all 7411
imp 7412 89
imp 3798 7413
all 7414
all 7415
imp 2386 7416
all 7417
spec 1818 257 2198
spec 7418 151 7419
spec 7399 1 7420
imp 5660 7343
spec 7422 1 2198
mp 1597 7423 2198
mp 7308 7421 7424
spec 7273 132 7425
spec 7232 117 7426
mp 4507 7427 2198
subst 7137 7138 7139 7191 7428
subst 7107 1598 5 5716 7429
intro 7430
mp 1599 7431 5896
intro 7432
mp 1597 7433 5904
intro 7434
mp 1602 7435 2198
mp 7071 2198 7436
intro 7437
gen 7438
mp 1604 5696 7439
intro 7440
dne 7441
intro 7442
gen 7443
intro 7444
gen 7445
mp 6916 7034 7446
intro 7447
gen 7448
gen 7449
gen 7450
mp 1951 6875 7451
intro 7452
= 118 132
imp 7454 89
all 7455
imp 7456 89
= 2483 5
imp 7458 89
all 7459
imp 7460 89
= 132 1
imp 2254 7462
imp 7461 7463
spec 219 117 2198
spec 7464 17 7465
= 727 132
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
= 624 5
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
imp 7476 426
spec 1719 17 2198
spec 7477 117 7478
spec 186 1 2198
imp 126 191
imp 802 7481
= 727 17
imp 7483 89
all 7484
imp 7485 89
imp 113 3856
imp 7486 7487
all 7488
spec 130 198 2198
spec 7489 5 7490
spec 7482 1 7491
= 624 257
imp 7493 89
all 7494
imp 7495 89
imp 4518 191
imp 2987 7497
imp 7496 7498
imp 2957 7499
= 222 581
imp 7501 89
all 7502
imp 7503 89
= 2157 574
imp 7505 89
all 7506
imp 7507 89
imp 2491 2339
all 7509
all 7510
imp 7511 2888
imp 7512 89
imp 7513 89
imp 237 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 4546 191
imp 7522 7523
imp 7508 7524
imp 7504 7525
all 7526
= 2220 117
imp 7528 89
all 7529
imp 7530 89
imp 2682 2372
all 7532
all 7533
imp 7534 2935
imp 7535 89
imp 7536 89
imp 237 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
imp 4574 191
imp 7545 7546
imp 7531 7547
imp 3021 7548
all 7549
all 7550
imp 1823 3105
all 7552
all 7553
imp 7554 1842
imp 7555 89
imp 7556 89
imp 237 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
imp 1463 3105
all 7566
all 7567
imp 7568 1586
imp 7569 89
imp 7570 89
imp 237 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 7579 191
imp 7565 7580
imp 1724 7581
imp 3025 7582
all 7583
all 7584
all 7585
spec 1896 132 2198
spec 7586 17 7587
spec 7551 117 7588
spec 7527 1 7589
spec 7500 5 7590
mp 1888 7591 2198
mp 7470 7592 2198
mp 1867 7593 2198
mp 1853 7594 2198
mp 441 7492 7595
imp 1113 126
spec 115 5 2198
spec 7597 1 7598
mp 109 7599 2198
mp 113 7596 7600
mp 185 7480 7601
intro 7602
mp 7471 7479 7603
mp 137 7466 7604
imp 1724 89
= 2157 5
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
imp 7611 2254
spec 1719 117 2198
spec 7612 17 7613
= 174 17
imp 7615 89
all 7616
imp 7617 89
spec 186 5 2198
= 624 17
imp 7620 89
all 7621
imp 7622 89
imp 113 7475
imp 7623 7624
all 7625
spec 130 6 2198
spec 7626 1 7627
spec 7488 5 7628
= 2157 132
imp 7630 89
all 7631
imp 7632 89
= 2157 2496
imp 7634 89
all 7635
imp 7636 89
+ 2501 257
= 17 7638
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
imp 7637 7643
imp 7644 89
imp 7645 89
imp 4496 7646
imp 7647 89
imp 7648 89
imp 237 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
imp 2976 3413
imp 7658 89
imp 7659 89
imp 237 7660
imp 7661 89
imp 7662 89
all 7663
imp 7664 89
imp 7665 89
all 7666
imp 7667 89
imp 7668 3856
imp 7657 7669
imp 7633 7670
imp 2957 7671
= 2220 257
imp 7673 89
all 7674
imp 7675 89
imp 7511 3150
imp 7677 89
imp 7678 89
imp 237 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
imp 7687 191
imp 4535 7688
imp 7676 7689
imp 7504 7690
all 7691
= 2256 117
imp 7693 89
all 7694
imp 7695 89
= 624 3433
imp 7697 89
all 7698
imp 7699 89
+ 3438 132
= 17 7701
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
imp 7700 7706
imp 7707 89
imp 7708 89
imp 3431 7709
imp 7710 89
imp 7711 89
imp 237 7712
imp 7713 89
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
imp 7720 7546
imp 7696 7721
imp 3021 7722
all 7723
all 7724
spec 7586 117 7587
spec 7725 17 7726
spec 7692 5 7727
spec 7672 1 7728
mp 1888 7729 2198
mp 1724 7730 2198
mp 1853 7731 2198
mp 1867 7732 2198
mp 191 7629 7733
spec 115 1 2198
spec 114 5 7735
subst 966 5 1 2198 3922
mp 986 7736 7737
mp 209 7734 7738
mp 7618 7619 7739
intro 7740
mp 7606 7614 7741
mp 7457 7605 7742
intro 7743
intro 7744
intro 7745
intro 7746
gen 7747
gen 7748
gen 7749
gen 7750
gen 7751
mp 1907 7453 7752
intro 7753
+ 6096 1
= 7755 5
imp 7756 89
all 7757
imp 7758 89
= 174 6096
imp 7760 89
all 7761
imp 7762 89
= 727 5717
imp 7764 89
all 7765
imp 7766 89
+ 5717 1
= 7768 5
imp 7769 89
all 7770
imp 7771 89
imp 7772 3856
imp 7767 7773
* 5 132
spec 7626 7775 7627
spec 7774 1 7776
s 2642
+ 7778 1
= 7779 6096
imp 7780 89
all 7781
imp 7782 89
= 174 7778
imp 7784 89
all 7785
imp 7786 89
* 51 117
s 7788
= 727 7789
imp 7790 89
all 7791
imp 7792 89
+ 7789 1
= 7794 5
imp 7795 89
all 7796
imp 7797 89
imp 7798 3856
imp 7793 7799
spec 7626 224 7627
spec 7800 7775 7801
= 6 224
spec 3857 224 3858
= 1 7778
= 7778 1
= 1 4329
= 4329 1
= 4341 198
add0 5
law 7810
refl 5414
law 7812
subst 7809 5413 5 7811 7813
addS 5 0
law 7815
subst 7808 5414 6 7814 7816
refl 4641
law 7818
subst 7807 4641 6 7817 7819
= 7778 198
refl 224
law 7822
subst 7821 223 5 4674 7823
subst 7806 6 4641 7820 7824
subst 7806 4641 4629 4647 7825
subst 7805 224 4629 7826 7823
subst 3852 4641 4629 4647 7820
subst 3852 4629 224 7827 7828
mp 7803 7804 7829
mp 7787 7802 7830
+ 6021 1
= 7832 6096
imp 7833 89
all 7834
imp 7835 89
= 7779 6021
imp 7837 89
all 7838
imp 7839 89
= 7794 6197
imp 7841 89
all 7842
imp 7843 89
+ 6197 1
= 7845 5
imp 7846 89
all 7847
imp 7848 89
imp 7849 7798
imp 7844 7850
s 2591
+ 7852 1
= 7853 17
imp 7854 89
all 7855
imp 7856 89
= 7853 5
imp 7858 89
all 7859
imp 7860 89
imp 113 7861
imp 7857 7862
all 7863
spec 130 224 2198
spec 7864 1069 7865
spec 7851 7775 7866
= 25 17
imp 7868 89
all 7869
imp 7870 89
= 7794 1313
imp 7872 89
all 7873
imp 7874 89
imp 126 7875
imp 555 7876
imp 2957 7877
= 7779 5705
imp 7879 89
all 7880
imp 7881 89
imp 113 7882
imp 303 7883
imp 7504 7884
all 7885
= 7779 153
imp 7887 89
all 7888
imp 7889 89
imp 113 7890
imp 303 7891
imp 2137 7892
all 7893
all 7894
spec 1736 51 2198
spec 7895 132 7896
spec 7886 5 7897
spec 7878 5 7898
mp 1888 7899 2198
imp 4518 307
imp 4872 307
all 7902
spec 1741 132 2198
spec 3355 132 3356
mp 991 7905 2663
mp 1888 7906 2198
mp 1287 7904 7907
spec 7903 117 7908
spec 7901 5 7909
mp 1853 7910 2198
mp 303 7900 7911
spec 97 5 2198
mp 7871 7912 7913
mp 7840 7867 7914
= 1069 7775
= 6021 1
imp 7917 7849
spec 115 1069 2198
spec 7918 7775 7919
spec 6550 5 6551
mp 7916 7920 7921
mp 7836 7915 7922
mp 7783 7831 7923
mp 7763 7777 7924
= 174 2291
imp 7926 89
all 7927
imp 7928 89
imp 7929 1758
all 7930
all 7931
s 851
* 7933 5
s 7934
= 7113 7935
imp 7936 89
all 7937
imp 7938 89
* 1 7935
+ 7940 7111
= 17 7941
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
imp 7939 7946
imp 7947 89
imp 7948 89
imp 7932 7949
imp 7950 89
imp 7951 89
imp 237 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
= 174 2396
imp 7961 89
all 7962
imp 7963 89
imp 7964 2973
all 7965
all 7966
* 257 752
s 7968
+ 7969 1
s 2255
* 7971 5
s 7972
= 7970 7973
imp 7974 89
all 7975
imp 7976 89
* 1 7973
+ 7978 7968
= 17 7979
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
imp 7977 7984
imp 7985 89
imp 7986 89
imp 7967 7987
imp 7988 89
imp 7989 89
imp 237 7990
imp 7991 89
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
all 7996
imp 7997 89
imp 7668 7772
imp 7998 7999
imp 7633 8000
imp 3173 8001
= 294 581
imp 8003 89
all 8004
imp 8005 89
= 174 2451
imp 8007 89
all 8008
imp 8009 89
imp 8010 2339
all 8011
all 8012
s 2291
* 8014 5
s 8015
= 624 8016
imp 8017 89
all 8018
imp 8019 89
* 1 8016
+ 8021 132
= 17 8022
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
imp 8020 8027
imp 8028 89
imp 8029 89
imp 8013 8030
imp 8031 89
imp 8032 89
imp 237 8033
imp 8034 89
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
all 8039
imp 8040 89
imp 7687 113
imp 8041 8042
imp 7676 8043
imp 8006 8044
all 8045
= 174 3109
imp 8047 89
all 8048
imp 8049 89
imp 8050 2372
all 8051
all 8052
s 2396
* 8054 5
s 8055
= 624 8056
imp 8057 89
all 8058
imp 8059 89
* 1 8056
+ 8061 132
= 17 8062
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
imp 8060 8067
imp 8068 89
imp 8069 89
imp 8053 8070
imp 8071 89
imp 8072 89
imp 237 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
imp 8078 89
all 8079
imp 8080 89
imp 4574 113
imp 8081 8082
imp 7696 8083
imp 3084 8084
all 8085
all 8086
imp 7579 113
imp 7565 8088
imp 137 8089
imp 3088 8090
all 8091
all 8092
all 8093
spec 1883 132 2198
spec 8094 361 8095
spec 8087 17 8096
spec 8046 7775 8097
spec 8002 1 8098
mp 1287 8099 7907
mp 1724 8100 2198
= 4829 7973
imp 8102 89
all 8103
imp 8104 89
+ 7978 4827
= 17 8106
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
imp 8105 8111
imp 8112 89
imp 8113 89
imp 7967 8114
imp 8115 89
imp 8116 89
imp 237 8117
imp 8118 89
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
imp 4518 8125
spec 4904 117 4905
spec 8126 5 8127
mp 1853 8128 2198
mp 7960 8101 8129
mp 1867 8130 2198
mp 7759 7925 8131
intro 8132
intro 8133
intro 8134
intro 8135
gen 8136
gen 8137
gen 8138
gen 8139
gen 8140
mp 1897 7754 8141
intro 8142
imp 197 126
imp 1042 8144
spec 1152 5 2198
spec 8145 1 8146
= 2483 132
imp 8148 89
all 8149
imp 8150 89
imp 7668 1042
imp 7657 8152
imp 8151 8153
= 2536 257
imp 8155 89
all 8156
imp 8157 89
imp 7687 1065
imp 4535 8159
imp 8158 8160
all 8161
= 2553 117
imp 8163 89
all 8164
imp 8165 89
imp 4574 1065
imp 7720 8167
imp 8166 8168
all 8169
all 8170
imp 7579 1065
imp 7565 8172
imp 137 8173
all 8174
all 8175
all 8176
spec 1874 132 2198
spec 8177 117 8178
spec 8171 17 8179
spec 8162 5 8180
spec 8154 1 8181
mp 137 8182 2198
mp 1853 8183 2198
mp 1867 8184 2198
mp 1065 8147 8185
spec 3911 1 3912
imp 7668 307
mp 1287 7904 2198
spec 7903 17 8189
spec 8188 1 8190
mp 1867 8191 2198
mp 307 8187 8192
subst 986 1 0 2198 5600
mp 3909 8193 8194
intro 8195
mp 197 8186 8196
intro 8197
intro 8198
intro 8199
intro 8200
gen 8201
gen 8202
gen 8203
gen 8204
gen 8205
mp 1884 8143 8206
intro 8207
imp 4872 89
all 8209
spec 2389 1 2390
= 1071 117
imp 8212 89
all 8213
imp 8214 89
= 1158 5
imp 8216 89
all 8217
imp 8218 89
imp 7511 7646
imp 8220 89
imp 8221 89
imp 237 8222
imp 8223 89
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
all 8228
imp 8229 89
s 6197
+ 8231 1
= 8232 2496
imp 8233 89
all 8234
imp 8235 89
+ 2501 6197
= 17 8237
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
imp 8236 8242
imp 8243 89
imp 8244 89
imp 7511 8245
imp 8246 89
imp 8247 89
imp 237 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
* 581 132
s 8257
+ 8258 1
= 8259 2687
imp 8260 89
all 8261
imp 8262 89
+ 2692 8257
= 17 8264
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
imp 8263 8269
imp 8270 89
imp 8271 89
imp 7534 8272
imp 8273 89
imp 8274 89
imp 237 8275
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
all 8281
imp 8282 89
imp 7534 2701
imp 8284 89
imp 8285 89
imp 237 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
= 1069 1
imp 8294 8295
imp 8283 8296
imp 3428 3105
all 8298
all 8299
imp 8300 7709
imp 8301 89
imp 8302 89
imp 237 8303
imp 8304 89
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
all 8309
imp 8310 89
imp 8300 3471
imp 8312 89
imp 8313 89
imp 237 8314
imp 8315 89
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
all 8320
imp 8321 89
imp 8322 109
imp 8311 8323
all 8324
imp 1463 3190
all 8326
all 8327
imp 8328 1498
imp 8329 89
imp 8330 89
imp 237 8331
imp 8332 89
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
all 8337
imp 8338 89
imp 8328 1586
imp 8340 89
imp 8341 89
imp 237 8342
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
imp 8350 109
imp 8339 8351
all 8352
all 8353
spec 1671 574 2198
spec 8354 132 8355
spec 8325 316 8356
spec 8297 17 8357
imp 573 2372
all 8359
all 8360
= 8259 2159
imp 8362 89
all 8363
imp 8364 89
+ 2164 8257
= 17 8366
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
imp 8365 8371
imp 8372 89
imp 8373 89
imp 8361 8374
imp 8375 89
imp 8376 89
imp 237 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
+ 2323 581
= 174 8386
imp 8387 89
all 8388
imp 8389 89
imp 8390 2372
all 8391
all 8392
* 581 117
s 8394
+ 8395 1
+ 785 257
s 8397
* 8398 5
s 8399
= 8396 8400
imp 8401 89
all 8402
imp 8403 89
* 1 8400
+ 8405 8394
= 17 8406
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
imp 8404 8411
imp 8412 89
imp 8413 89
imp 8393 8414
imp 8415 89
imp 8416 89
imp 237 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 4574 8425
+ 2356 574
= 174 8427
imp 8428 89
all 8429
imp 8430 89
imp 8431 3105
all 8432
all 8433
* 752 117
s 8435
+ 8436 1
+ 2450 132
s 8438
* 8439 5
s 8440
= 8437 8441
imp 8442 89
all 8443
imp 8444 89
* 1 8441
+ 8446 8435
= 17 8447
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
imp 8445 8452
imp 8453 89
imp 8454 89
imp 8434 8455
imp 8456 89
imp 8457 89
imp 237 8458
imp 8459 89
imp 8460 89
all 8461
imp 8462 89
imp 8463 89
all 8464
imp 8465 89
imp 7357 8466
all 8467
= 2220 2687
imp 8469 89
all 8470
imp 8471 89
+ 2692 574
= 17 8473
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
imp 8472 8478
imp 8479 89
imp 8480 89
imp 4524 8481
imp 8482 89
imp 8483 89
imp 237 8484
imp 8485 89
imp 8486 89
all 8487
imp 8488 89
imp 8489 89
all 8490
imp 8491 89
+ 3089 574
= 174 8493
imp 8494 89
all 8495
imp 8496 89
imp 8497 3190
all 8498
all 8499
+ 2323 132
s 8501
* 8502 5
s 8503
= 1783 8504
imp 8505 89
all 8506
imp 8507 89
* 1 8504
+ 8509 1781
= 17 8510
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
imp 8508 8515
imp 8516 89
imp 8517 89
imp 8500 8518
imp 8519 89
imp 8520 89
imp 237 8521
imp 8522 89
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
imp 3798 8529
all 8530
all 8531
imp 3482 8532
imp 745 3244
all 8534
all 8535
imp 8536 839
imp 8537 89
imp 8538 89
imp 237 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
imp 1777 3244
all 8548
all 8549
imp 8550 1801
imp 8551 89
imp 8552 89
imp 237 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
imp 8547 8561
all 8562
all 8563
imp 7357 8564
all 8565
spec 1818 574 2198
spec 8566 257 8567
spec 8533 117 8568
mp 8492 8569 2198
spec 8468 5 8570
spec 8426 1 8571
mp 4872 8572 2198
subst 8385 537 132 2198 8573
mp 8256 8358 8574
mp 8230 8575 2198
= 316 316
= 1071 1069
imp 8578 89
spec 8579 1 2198
refl 316
law 8581
mp 8577 8580 8582
intro 8583
subst 8219 316 17 8576 8584
mp 8215 2198 8585
intro 8586
gen 8587
mp 8210 8211 8588
intro 8589
dne 8590
mp 320 2198 8591
intro 8592
gen 8593
mp 136 2198 8594
intro 8595
dne 8596
intro 8597
intro 8598
intro 8599
gen 8600
gen 8601
gen 8602
gen 8603
gen 8604
mp 1875 8208 8605
intro 8606
+ 752 851
= 174 8608
imp 8609 89
all 8610
imp 8611 89
imp 8612 1758
all 8613
all 8614
+ 574 623
s 8616
* 8617 5
s 8618
= 1783 8619
imp 8620 89
all 8621
imp 8622 89
* 1 8619
+ 8624 1781
= 17 8625
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
imp 8623 8630
imp 8631 89
imp 8632 89
imp 8615 8633
imp 8634 89
imp 8635 89
imp 237 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
imp 5682 8644
all 8645
imp 1814 8646
all 8647
imp 241 1570
all 8649
all 8650
imp 8651 1641
imp 8652 89
imp 8653 89
imp 237 8654
imp 8655 89
imp 8656 89
all 8657
imp 8658 89
imp 8659 89
all 8660
imp 8661 89
+ 581 0
= 174 8663
imp 8664 89
all 8665
imp 8666 89
imp 8667 1570
all 8668
all 8669
* 4302 5
s 8671
= 7202 8672
imp 8673 89
all 8674
imp 8675 89
* 1 8672
+ 8677 1097
= 17 8678
imp 8679 89
all 8680
imp 8681 89
imp 8682 89
imp 8676 8683
imp 8684 89
imp 8685 89
imp 8670 8686
imp 8687 89
imp 8688 89
imp 237 8689
imp 8690 89
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
all 8695
imp 8696 89
imp 8662 8697
all 8698
ind 1814
+ 752 0
= 174 8701
imp 8702 89
all 8703
imp 8704 89
imp 8705 1758
all 8706
all 8707
+ 574 0
s 8709
* 8710 5
s 8711
= 727 8712
imp 8713 89
all 8714
imp 8715 89
* 1 8712
+ 8717 117
= 17 8718
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
imp 8716 8723
imp 8724 89
imp 8725 89
imp 8708 8726
imp 8727 89
imp 8728 89
imp 237 8729
imp 8730 89
imp 8731 89
all 8732
imp 8733 89
imp 8734 89
all 8735
imp 8736 89
= 1 69
= 70 17
imp 241 1758
all 8740
all 8741
imp 8742 1641
imp 8743 89
imp 8744 89
imp 237 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
imp 8753 1009
spec 1654 117 2198
spec 8754 1 8755
mp 8662 8756 2198
subst 986 1 51 8757 5600
spec 53 5 2198
subst 8739 51 1 8758 8759
refl 59
law 8761
subst 8738 59 5 8760 8762
imp 6996 2173
imp 8764 89
imp 8765 89
imp 237 8766
imp 8767 89
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
all 8772
imp 8773 89
= 1 4342
refl 4340
law 8776
subst 8775 4340 17 4346 8777
subst 8774 17 4340 8778 2198
subst 8737 5 59 8763 8779
intro 8780
gen 8781
mp 8699 8700 8782
imp 5618 2973
all 8784
all 8785
imp 8786 5638
imp 8787 89
imp 8788 89
imp 237 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
imp 1823 2339
all 8798
all 8799
imp 8800 3413
imp 8801 89
imp 8802 89
imp 237 8803
imp 8804 89
imp 8805 89
all 8806
imp 8807 89
imp 8808 89
all 8809
imp 8810 89
= 5 6200
imp 8812 89
imp 8811 8813
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
imp 8797 8818
imp 4875 1543
imp 8820 89
imp 8821 89
imp 237 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
* 1 581
= 5 8831
imp 8832 89
imp 4574 8833
imp 8834 89
imp 8835 89
all 8836
imp 8837 89
imp 8830 8838
all 8839
spec 1608 132 2198
spec 8840 5 8841
spec 8819 1 8842
mp 5682 8843 2198
+ 785 2255
= 174 8845
imp 8846 89
all 8847
imp 8848 89
imp 8849 2973
all 8850
all 8851
+ 1917 1
+ 581 625
s 8854
* 8855 5
s 8856
= 8853 8857
imp 8858 89
all 8859
imp 8860 89
* 1 8857
+ 8862 1916
= 17 8863
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
imp 8861 8868
imp 8869 89
imp 8870 89
imp 8852 8871
imp 8872 89
imp 8873 89
imp 237 8874
imp 8875 89
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
all 8880
imp 8881 89
+ 2450 2291
= 174 8883
imp 8884 89
all 8885
imp 8886 89
imp 8887 2339
all 8888
all 8889
s 8608
* 8891 5
s 8892
= 727 8893
imp 8894 89
all 8895
imp 8896 89
* 1 8893
+ 8898 117
= 17 8899
imp 8900 89
all 8901
imp 8902 89
imp 8903 89
imp 8897 8904
imp 8905 89
imp 8906 89
imp 8890 8907
imp 8908 89
imp 8909 89
imp 237 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
* 316 257
* 1069 574
= 8920 1
* 117 5683
* 132 1610
= 8923 1071
subst 966 5 5683 2198 3922
refl 8922
law 8926
subst 8924 5683 5 8925 8927
* 1 859
= 1 8923
= 8923 1
* 1598 257
* 7775 1
* 5 1071
= 8933 8934
spec 85 117 6211
spec 8935 257 8936
= 8920 6200
spec 6480 1 6481
refl 8919
law 8940
subst 8938 316 1598 8939 8941
= 1 8920
* 1155 1
* 257 59
= 8944 8945
all 8946
spec 86 117 2198
spec 8947 1 8948
spec 6278 257 8949
subst 8943 8919 8922 8950 8941
subst 8931 8919 8932 8942 8951
subst 8931 8932 8929 8937 8952
subst 8930 8922 8929 8953 8927
subst 8921 8932 8929 8937 8942
subst 8921 8929 8922 8954 8955
subst 8921 8922 153 8928 8956
* 8257 785
s 8958
+ 8959 1
= 8960 2159
imp 8961 89
all 8962
imp 8963 89
+ 2164 8958
= 17 8965
imp 8966 89
all 8967
imp 8968 89
imp 8969 89
imp 8964 8970
imp 8971 89
imp 8972 89
imp 7110 8973
imp 8974 89
imp 8975 89
imp 237 8976
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
s 138
+ 132 173
s 6661
= 8987 1
+ 51 1154
+ 257 361
= 1 8990
= 8990 1
+ 132 4332
+ 257 7147
= 8994 1
+ 51 138
+ 51 6661
= 8997 294
refl 8996
law 8999
subst 8998 138 1154 6787 9000
+ 257 294
+ 51 2483
= 9002 9003
+ 574 8
+ 5 2536
= 9005 9006
all 9007
spec 34 132 2198
spec 9008 51 9009
spec 9004 17 9010
subst 8995 8996 8989 9001 9011
= 8990 2483
refl 8986
law 9014
subst 9013 173 4332 4356 9015
subst 8992 8993 8989 9012 9016
subst 8991 8986 8989 9017 9015
+ 1154 51
+ 6806 51
= 9020 1
+ 17 4291
+ 117 294
+ 51 118
= 9023 9024
spec 6711 51 6712
spec 9025 132 9026
+ 17 4288
+ 117 4289
= 9029 118
refl 9028
law 9031
subst 9030 4288 4291 4297 9032
spec 6824 51 6825
subst 9021 9028 9022 9033 9034
subst 9021 9022 8989 9027 9035
s 1154
= 1 9020
+ 1154 0
s 9039
+ 6806 0
s 9041
= 9042 198
add0 1154
law 9044
refl 9040
law 9046
subst 9043 9039 1154 9045 9047
addS 1154 0
law 9049
subst 9021 9040 9037 9048 9050
refl 9019
law 9052
subst 9038 9019 9037 9051 9053
= 8987 198
refl 8985
law 9056
subst 9055 138 1154 6787 9057
subst 8988 9037 9019 9054 9058
subst 8988 9019 8989 9036 9059
subst 8988 8989 8986 9018 9060
+ 785 581
= 174 9062
imp 9063 89
all 9064
imp 9065 89
imp 9066 2973
all 9067
all 9068
+ 581 257
s 9070
* 9071 5
s 9072
= 8232 9073
imp 9074 89
all 9075
imp 9076 89
* 1 9073
+ 9078 6197
= 17 9079
imp 9080 89
all 9081
imp 9082 89
imp 9083 89
imp 9077 9084
imp 9085 89
imp 9086 89
imp 9069 9087
imp 9088 89
imp 9089 89
imp 237 9090
imp 9091 89
imp 9092 89
all 9093
imp 9094 89
imp 9095 89
all 9096
imp 9097 89
+ 2450 752
= 174 9099
imp 9100 89
all 9101
imp 9102 89
imp 9103 2339
all 9104
all 9105
s 1773
* 9107 5
s 9108
= 727 9109
imp 9110 89
all 9111
imp 9112 89
* 1 9109
+ 9114 117
= 17 9115
imp 9116 89
all 9117
imp 9118 89
imp 9119 89
imp 9113 9120
imp 9121 89
imp 9122 89
imp 9106 9123
imp 9124 89
imp 9125 89
imp 237 9126
imp 9127 89
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
all 9132
imp 9133 89
s 9099
= 174 9135
imp 9136 89
all 9137
imp 9138 89
imp 9139 2339
all 9140
all 9141
s 9107
* 9143 5
s 9144
= 4878 9145
imp 9146 89
all 9147
imp 9148 89
* 1 9145
+ 9150 4876
= 17 9151
imp 9152 89
all 9153
imp 9154 89
imp 9155 89
imp 9149 9156
imp 9157 89
imp 9158 89
imp 9142 9159
imp 9160 89
imp 9161 89
imp 237 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
imp 9134 9170
imp 855 2372
all 9172
all 9173
* 117 2450
s 9175
+ 9176 1
= 9177 864
imp 9178 89
all 9179
imp 9180 89
+ 869 9175
= 17 9182
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
imp 9181 9187
imp 9188 89
imp 9189 89
imp 9174 9190
imp 9191 89
imp 9192 89
imp 237 9193
imp 9194 89
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
imp 2386 9201
all 9202
spec 892 257 2198
spec 9203 138 9204
spec 9171 316 9205
= 8396 9109
imp 9207 89
all 9208
imp 9209 89
+ 9114 8394
= 17 9211
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
imp 9210 9216
imp 9217 89
imp 9218 89
imp 9106 9219
imp 9220 89
imp 9221 89
imp 237 9222
imp 9223 89
imp 9224 89
all 9225
imp 9226 89
imp 9227 89
all 9228
imp 9229 89
imp 8811 9230
spec 9231 1 2198
mp 3001 9232 2198
mp 9098 9206 9233
subst 8984 8985 8986 9061 9234
subst 8918 8919 153 8957 9235
intro 9236
mp 5684 2198 2198
intro 9238
intro 9239
mp 5686 2198 9240
intro 9241
dne 9242
mp 5684 9237 9243
intro 9244
mp 3001 2198 2198
intro 9246
intro 9247
mp 5686 2198 9248
intro 9249
dne 9250
mp 3001 9245 9251
intro 9252
mp 5687 9253 2198
mp 8882 2198 9254
intro 9255
gen 9256
mp 5689 8844 9257
intro 9258
dne 9259
intro 9260
gen 9261
intro 9262
gen 9263
mp 8648 8783 9264
intro 9265
gen 9266
gen 9267
gen 9268
mp 1819 8607 9269
intro 9270
imp 1554 307
all 9272
imp 1739 9273
all 9274
imp 1652 307
all 9276
ind 1739
spec 97 51 2198
subst 307 51 1 5601 9279
intro 9280
gen 9281
mp 9277 9278 9282
subst 966 5 1598 5896 3922
spec 314 1 2198
spec 313 117 9285
imp 5660 307
spec 9287 1 2198
mp 1597 9288 5904
mp 307 9286 9289
mp 422 9290 2198
subst 307 1598 5 9284 9291
mp 303 2198 9292
intro 9293
gen 9294
mp 1604 5696 9295
intro 9296
dne 9297
intro 9298
gen 9299
intro 9300
gen 9301
mp 9275 9283 9302
intro 9303
gen 9304
mp 1742 9271 9305
intro 9306
* 623 17
+ 9308 1
= 9309 153
imp 9310 89
all 9311
imp 9312 89
= 1726 9308
imp 9314 89
all 9315
imp 9316 89
* 625 117
= 1783 9318
imp 9319 89
all 9320
imp 9321 89
+ 9318 1
= 9323 5
imp 9324 89
all 9325
imp 9326 89
= 1783 5
imp 9328 89
all 9329
imp 9330 89
imp 9327 9331
imp 9322 9332
= 8853 17
imp 9334 89
all 9335
imp 9336 89
= 8853 5
imp 9338 89
all 9339
imp 9340 89
imp 113 9341
imp 9337 9342
all 9343
s 153
spec 130 9345 2198
spec 9344 2158 9346
spec 9333 70 9347
+ 151 51
+ 9349 1
= 9350 9308
imp 9351 89
all 9352
imp 9353 89
= 1726 9349
imp 9355 89
all 9356
imp 9357 89
+ 1781 51
= 1783 9359
imp 9360 89
all 9361
imp 9362 89
+ 9359 1
= 9364 5
imp 9365 89
all 9366
imp 9367 89
imp 9368 9331
imp 9363 9369
+ 153 51
spec 9344 9371 9346
spec 9370 2158 9372
= 9345 9371
= 1725 1
imp 9375 9331
spec 115 9345 2198
spec 9376 9371 9377
+ 51 6193
= 1 9349
= 9349 1
+ 6193 51
+ 2031 1
+ 1 2031
= 9383 9384
spec 15 6193 2198
spec 9385 51 9386
= 9349 4661
spec 6480 5 6481
refl 9371
law 9390
subst 9388 153 6193 9389 9391
subst 9381 9382 9379 9387 9392
subst 9380 9371 9379 9393 9391
s 6193
+ 2031 51
= 1 9396
= 9396 1
+ 6193 0
s 9399
+ 2031 0
s 9401
= 9402 198
add0 6193
law 9404
refl 9400
law 9406
subst 9403 9399 6193 9405 9407
addS 6193 0
law 9409
subst 9398 9400 9395 9408 9410
refl 9382
law 9412
subst 9397 9382 9395 9411 9413
= 1725 198
refl 9345
law 9416
subst 9415 153 6193 9389 9417
subst 9375 9395 9382 9414 9418
subst 9375 9382 9379 9387 9419
subst 9375 9379 9371 9394 9420
mp 9374 9378 9421
mp 9358 9373 9422
+ 151 17
+ 9424 1
= 9425 9308
imp 9426 89
all 9427
imp 9428 89
= 9350 9424
imp 9430 89
all 9431
imp 9432 89
+ 1781 117
= 9364 9434
imp 9435 89
all 9436
imp 9437 89
+ 9434 1
= 9439 5
imp 9440 89
all 9441
imp 9442 89
imp 9443 9368
imp 9438 9444
+ 1916 51
+ 9446 1
= 9447 17
imp 9448 89
all 9449
imp 9450 89
= 9447 5
imp 9452 89
all 9453
imp 9454 89
imp 113 9455
imp 9451 9456
all 9457
+ 153 5
spec 130 9371 2198
spec 9458 9459 9460
spec 9445 2158 9461
= 152 151
imp 9463 89
all 9464
imp 9465 89
+ 1781 1
= 9467 1781
imp 9468 89
all 9469
imp 9470 89
+ 1781 5
= 9364 9472
imp 9473 89
all 9474
imp 9475 89
imp 307 9476
imp 9471 9477
+ 1916 1
= 9479 1916
imp 9480 89
all 9481
imp 9482 89
+ 1916 17
+ 9484 1
+ 1916 5
= 9485 9486
imp 9487 89
all 9488
imp 9489 89
imp 113 9490
imp 9483 9491
all 9492
+ 5967 1
= 9494 117
imp 9495 89
all 9496
imp 9497 89
+ 5967 17
+ 9499 1
= 9500 140
imp 9501 89
all 9502
imp 9503 89
imp 113 9504
imp 9498 9505
all 9506
all 9507
spec 149 153 2198
spec 9508 153 9509
spec 9493 51 9510
spec 9478 5 9511
spec 97 153 2198
mp 9466 9512 9513
mp 303 9514 2198
mp 9433 9462 9515
= 9459 2158
= 9424 1
imp 9518 9443
spec 115 9459 2198
spec 9519 2158 9520
+ 5 6193
= 1 9308
= 9308 1
* 7147 5
* 4291 17
= 9526 1
+ 223 153
+ 2642 151
= 9529 1
+ 5 153
+ 17 151
= 9532 25
refl 9531
law 9534
subst 9533 153 6193 9389 9535
+ 1 151
= 9529 9537
refl 9528
law 9539
subst 9538 223 5 4674 9540
subst 9530 9531 9522 9536 9541
* 4291 1
+ 55 1071
= 9543 9544
spec 4690 117 4691
spec 9545 5 9546
subst 9527 9528 9522 9542 9547
= 9308 4695
= 623 1
spec 6305 51 6306
= 1 4288
= 4288 1
= 4300 198
add0 117
law 9555
refl 4343
law 9557
subst 9554 4342 117 9556 9558
addS 117 0
law 9560
subst 9553 4343 361 9559 9561
refl 4330
law 9563
subst 9552 4330 361 9562 9564
subst 9550 4330 7147 9551 9565
refl 2158
law 9567
subst 9549 361 7147 9566 9568
subst 9524 9525 9522 9548 9569
subst 9523 2158 9522 9570 9568
+ 6193 5
spec 9385 5 9386
= 9424 42
refl 9459
law 9575
subst 9574 153 6193 9389 9576
subst 9518 9572 9522 9573 9577
subst 9518 9522 2158 9571 9578
mp 9517 9521 9579
mp 9429 9516 9580
mp 9354 9423 9581
mp 9317 9348 9582
= 9323 1069
imp 9584 89
all 9585
imp 9586 89
imp 126 9587
imp 7633 9588
* 851 17
+ 9590 1
= 9591 1155
imp 9592 89
all 9593
imp 9594 89
imp 113 9595
imp 7676 9596
all 9597
* 2255 17
+ 9599 1
= 9600 153
imp 9601 89
all 9602
imp 9603 89
imp 113 9604
imp 7696 9605
all 9606
all 9607
spec 162 361 2198
spec 9608 17 9609
spec 9598 5 9610
spec 9589 1 9611
mp 1724 9612 2198
mp 113 9613 2198
mp 9313 9583 9614
intro 9615
intro 9616
intro 9617
gen 9618
gen 9619
gen 9620
gen 9621
mp 1737 9307 9622
intro 9623
imp 209 89
spec 621 1 2198
spec 620 5 9626
mp 9625 9627 2198
mp 191 2198 9628
intro 9629
dne 9630
intro 9631
gen 9632
gen 9633
mp 1720 9624 9634
intro 9635
* 117 173
+ 9637 1
= 9638 5
imp 9639 89
all 9640
imp 9641 89
imp 1554 9642
all 9643
imp 1713 9644
all 9645
+ 7021 1
= 9647 5
imp 9648 89
all 9649
imp 9650 89
imp 1652 9651
all 9652
ind 1713
= 9647 0
imp 9655 89
all 9656
imp 9657 89
+ 7022 1
= 9659 0
imp 9660 89
all 9661
imp 9662 89
= 9659 5
imp 9664 89
all 9665
imp 9666 89
imp 102 9667
imp 9663 9668
* 132 0
+ 9670 1
= 9671 17
imp 9672 89
all 9673
imp 9674 89
= 9671 5
imp 9676 89
all 9677
imp 9678 89
imp 113 9679
imp 9675 9680
all 9681
spec 130 5222 2198
spec 9682 0 9683
spec 9669 1 9684
= 5222 0
= 7021 1
imp 9687 9667
spec 115 5222 2198
spec 9688 0 9689
mul0 5
law 9691
mp 9686 9690 9692
mp 9658 9685 9693
= 2 17
imp 9695 89
all 9696
imp 9697 89
imp 113 102
imp 9698 9699
all 9700
spec 130 0 2198
spec 9701 1 9702
spec 9700 1 9703
mp 102 9704 5271
= 1 1
spec 114 1 7735
mp 9706 9707 5600
mp 97 9705 9708
mp 102 9694 9709
intro 9710
gen 9711
mp 9653 9654 9712
* 132 361
+ 9714 1
= 9715 17
imp 9716 89
all 9717
imp 9718 89
+ 1097 132
+ 9720 1
= 9721 17
imp 9722 89
all 9723
imp 9724 89
= 9715 9720
imp 9726 89
all 9727
imp 9728 89
* 257 623
+ 9730 1
+ 5941 257
= 9731 9732
imp 9733 89
all 9734
imp 9735 89
+ 9732 1
= 9737 5
imp 9738 89
all 9739
imp 9740 89
= 9731 5
imp 9742 89
all 9743
imp 9744 89
imp 9741 9745
imp 9736 9746
* 574 625
+ 9748 1
= 9749 17
imp 9750 89
all 9751
imp 9752 89
= 9749 5
imp 9754 89
all 9755
imp 9756 89
imp 113 9757
imp 9753 9758
all 9759
+ 411 117
spec 130 9637 2198
spec 9760 9761 9762
spec 9747 5 9763
= 9637 9761
= 9714 1
imp 9766 9745
spec 115 9637 2198
spec 9767 9761 9768
+ 2033 117
= 1 9720
= 9720 6304
refl 9761
law 9773
subst 9772 411 2033 6482 9774
subst 9771 9761 9770 9775 9774
* 117 4332
* 132 7147
= 9778 1
+ 117 2033
spec 6305 2033 6306
+ 2763 411
+ 7152 1097
= 9783 1
+ 117 411
+ 132 1097
= 9786 133
refl 9785
law 9788
subst 9787 411 2033 6482 9789
= 9783 6504
refl 9782
law 9792
subst 9791 2763 117 2764 9793
subst 9784 9785 9780 9790 9794
* 132 294
+ 7152 1071
= 9796 9797
* 257 8
+ 1155 1158
= 9799 9800
all 9801
spec 74 117 2198
spec 9802 51 9803
spec 9798 17 9804
subst 9779 9782 9780 9795 9805
subst 9779 9780 9770 9781 9806
= 9714 1071
refl 9637
law 9809
subst 9808 173 4332 4356 9810
subst 9766 9777 9770 9807 9811
subst 9766 9770 9761 9776 9812
mp 9765 9769 9813
mp 9729 9764 9814
+ 7775 1
= 9816 17
imp 9817 89
all 9818
imp 9819 89
= 9721 7775
imp 9821 89
all 9822
imp 9823 89
= 9737 6096
imp 9825 89
all 9826
imp 9827 89
imp 7759 9741
imp 9828 9829
* 574 257
+ 9831 574
+ 9832 1
= 9833 17
imp 9834 89
all 9835
imp 9836 89
= 9833 5
imp 9838 89
all 9839
imp 9840 89
imp 113 9841
imp 9837 9842
all 9843
spec 130 9761 2198
spec 9844 1598 9845
spec 9830 5 9846
+ 4620 1
= 9848 7775
imp 9849 89
all 9850
imp 9851 89
= 9721 4620
imp 9853 89
all 9854
imp 9855 89
= 9737 4626
imp 9857 89
all 9858
imp 9859 89
= 4651 5
imp 9861 89
all 9862
imp 9863 89
imp 9864 9741
imp 9860 9865
spec 9844 1014 9845
spec 9866 1598 9867
+ 1097 1
= 9869 5
imp 9870 89
all 9871
imp 9872 89
+ 5941 1
= 9874 17
imp 9875 89
all 9876
imp 9877 89
= 9737 18
imp 9879 89
all 9880
imp 9881 89
imp 7461 9882
imp 9878 9883
+ 9831 1
= 9885 117
imp 9886 89
all 9887
imp 9888 89
+ 9831 17
+ 9890 1
= 9891 140
imp 9892 89
all 9893
imp 9894 89
imp 113 9895
imp 9889 9896
all 9897
+ 3661 1
= 9899 117
imp 9900 89
all 9901
imp 9902 89
+ 3661 17
+ 9904 1
= 9905 140
imp 9906 89
all 9907
imp 9908 89
imp 113 9909
imp 9903 9910
all 9911
all 9912
spec 149 411 2198
spec 9913 1 9914
spec 9898 117 9915
spec 9884 1 9916
= 9874 5
imp 9918 89
all 9919
imp 9920 89
imp 5660 9921
spec 9922 1 2198
mp 1597 9923 2198
mp 9873 9917 9924
= 133 1097
imp 9926 89
all 9927
imp 9928 89
= 2483 5941
imp 9930 89
all 9931
imp 9932 89
imp 9921 7461
imp 9933 9934
imp 113 2550
imp 3835 9936
all 9937
spec 130 117 2198
spec 9938 411 9939
spec 9935 1 9940
+ 7152 1
= 9942 1097
imp 9943 89
all 9944
imp 9945 89
= 133 7152
imp 9947 89
all 9948
imp 9949 89
= 2483 7154
imp 9951 89
all 9952
imp 9953 89
+ 7154 1
= 9955 5
imp 9956 89
all 9957
imp 9958 89
imp 9959 7461
imp 9954 9960
spec 9938 2763 9939
spec 9961 411 9962
= 117 2763
imp 7462 7461
spec 115 117 2198
spec 9965 2763 9966
= 1 7152
refl 2763
law 9969
subst 9968 2763 117 2764 9970
mp 9964 9967 9971
mp 9950 9963 9972
= 9869 1097
imp 9974 89
all 9975
imp 9976 89
= 9955 5941
imp 9978 89
all 9979
imp 9980 89
imp 9921 9959
imp 9981 9982
* 574 51
+ 9984 1
= 9985 17
imp 9986 89
all 9987
imp 9988 89
= 9985 5
imp 9990 89
all 9991
imp 9992 89
imp 113 9993
imp 9989 9994
all 9995
spec 130 2763 2198
spec 9996 411 9997
spec 9983 411 9998
= 133 132
imp 10000 89
all 10001
imp 10002 89
= 9955 1155
imp 10004 89
all 10005
imp 10006 89
imp 307 10007
imp 2635 10008
= 2536 574
imp 10010 89
all 10011
imp 10012 89
+ 6019 1
= 10014 1313
imp 10015 89
all 10016
imp 10017 89
imp 113 10018
imp 10013 10019
all 10020
+ 6039 1
= 10022 153
imp 10023 89
all 10024
imp 10025 89
imp 113 10026
imp 8166 10027
all 10028
all 10029
spec 162 117 2198
spec 10030 117 10031
spec 10021 51 10032
spec 10009 17 10033
spec 97 117 2198
mp 10003 10034 10035
= 0 17
imp 10037 89
= 2 117
imp 10039 89
all 10040
imp 10041 89
spec 5268 17 5269
spec 102 17 2198
mp 10042 10043 10044
subst 196 0 17 2198 5274
mp 913 2198 10046
intro 10047
mp 10038 10045 10048
mp 555 10036 10049
mp 9946 9999 10050
= 411 411
imp 2762 9921
spec 115 411 2198
spec 10053 411 10054
mp 10052 10055 3991
mp 9977 10051 10056
mp 9946 9973 10057
mp 9929 9941 10058
mp 9873 10059 9924
mp 697 9925 10060
mp 9856 9868 10061
+ 1464 1
= 10063 7775
imp 10064 89
all 10065
imp 10066 89
= 9848 1464
imp 10068 89
all 10069
imp 10070 89
* 17 221
= 4651 10072
imp 10073 89
all 10074
imp 10075 89
+ 10072 1
= 10077 5
imp 10078 89
all 10079
imp 10080 89
imp 10081 9864
imp 10076 10082
+ 117 117
+ 10084 1
= 10085 17
imp 10086 89
all 10087
imp 10088 89
= 10085 5
imp 10090 89
all 10091
imp 10092 89
imp 113 10093
imp 10089 10094
all 10095
* 1 221
spec 130 1014 2198
spec 10096 10097 10098
spec 10083 1598 10099
= 1014 10097
= 4620 1
imp 10102 9864
spec 115 1014 2198
spec 10103 10097 10104
= 1 1464
= 1464 1
* 1 4664
* 5 4664
= 10109 1
+ 52 52
+ 5236 5236
= 10112 1
+ 1 52
+ 5 5236
= 10115 8
refl 10114
law 10117
subst 10116 52 1 5242 10118
+ 1 5236
= 10112 10120
refl 10111
law 10122
subst 10121 52 1 5242 10123
subst 10113 10114 1014 10119 10124
spec 5488 51 5490
subst 10110 10111 1014 10125 10126
= 1464 59
refl 10097
law 10129
subst 10128 221 4664 4712 10130
subst 10107 10108 1014 10127 10131
subst 10106 10097 1014 10132 10130
mp 10101 10105 10133
mp 10071 10100 10134
= 9816 7775
imp 10136 89
all 10137
imp 10138 89
= 10077 6096
imp 10140 89
all 10141
imp 10142 89
imp 7759 10081
imp 10143 10144
* 117 221
+ 10146 1
= 10147 17
imp 10148 89
all 10149
imp 10150 89
= 10147 5
imp 10152 89
all 10153
imp 10154 89
imp 113 10155
imp 10151 10156
all 10157
spec 130 10097 2198
spec 10158 1598 10159
spec 10145 1598 10160
= 10077 69
imp 10162 89
all 10163
imp 10164 89
imp 1955 10165
imp 7871 10166
= 118 117
imp 10168 89
all 10169
imp 10170 89
= 920 153
imp 10172 89
all 10173
imp 10174 89
imp 113 10175
imp 10171 10176
all 10177
spec 162 1 2198
spec 161 1 10179
spec 10178 221 10180
spec 10167 117 10181
spec 97 1 2198
mp 97 10182 10183
= 51 117
imp 10185 89
imp 2745 1955
imp 307 10187
spec 215 51 2198
spec 10188 117 10189
= 0 117
imp 10191 89
= 2 132
imp 10193 89
all 10194
imp 10195 89
spec 5268 117 5269
spec 102 117 2198
mp 10196 10197 10198
subst 196 0 117 2198 5274
mp 3895 2198 10200
intro 10201
mp 10192 10199 10202
mp 422 10190 10203
refl 51
law 10205
subst 1009 51 117 2198 10206
mp 2864 2198 10207
intro 10208
mp 10186 10204 10209
mp 2872 10184 10210
mp 10067 10161 10211
= 1598 1598
= 7775 1
imp 10214 7759
spec 115 1598 2198
spec 10215 1598 10216
mp 10213 10217 5736
mp 10139 10212 10218
mp 10067 10135 10219
mp 9852 10062 10220
mp 9824 9847 10221
= 1598 5
spec 10215 5 10216
mp 10223 10224 5716
mp 9820 10222 10225
mp 9725 9815 10226
intro 10227
mp 1599 10228 5896
intro 10229
mp 1597 10230 5904
intro 10231
mp 1602 10232 2198
mp 9719 2198 10233
intro 10234
gen 10235
mp 1604 5696 10236
intro 10237
dne 10238
mp 9642 2198 10239
intro 10240
* 132 6
+ 10242 1
= 10243 17
imp 10244 89
all 10245
imp 10246 89
* 17 51
= 10248 1
= 2763 1
= 9942 5
imp 10251 89
all 10252
imp 10253 89
imp 10250 10254
spec 115 10248 2198
spec 10255 1 10256
= 2157 1680
imp 10258 89
all 10259
imp 10260 89
+ 1685 257
= 17 10262
imp 10263 89
all 10264
imp 10265 89
imp 10266 89
imp 10261 10267
imp 10268 89
imp 10269 89
imp 2851 10270
imp 10271 89
imp 10272 89
imp 237 10273
imp 10274 89
imp 10275 89
all 10276
imp 10277 89
imp 10278 89
all 10279
imp 10280 89
imp 2902 2782
imp 10282 89
imp 10283 89
imp 237 10284
imp 10285 89
imp 10286 89
all 10287
imp 10288 89
imp 10289 89
all 10290
imp 10291 89
imp 2913 109
imp 10292 10293
imp 1676 1758
all 10295
all 10296
imp 10297 2782
imp 10298 89
imp 10299 89
imp 237 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
all 10306
imp 10307 89
imp 10297 1694
imp 10309 89
imp 10310 89
imp 237 10311
imp 10312 89
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
all 10317
imp 10318 89
imp 10319 109
imp 10308 10320
all 10321
imp 2990 1498
imp 10323 89
imp 10324 89
imp 237 10325
imp 10326 89
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
all 10331
imp 10332 89
imp 3001 109
imp 10333 10334
all 10335
all 10336
spec 1671 17 2198
spec 10337 51 10338
spec 10322 1 10339
spec 10294 17 10340
imp 573 1570
all 10342
all 10343
imp 10344 3638
imp 10345 89
imp 10346 89
imp 237 10347
imp 10348 89
imp 10349 89
all 10350
imp 10351 89
imp 10352 89
all 10353
imp 10354 89
= 198 51
subst 10356 0 5 3923 10206
subst 10355 6 51 10357 2198
mp 2862 10341 10358
spec 1705 17 2198
mp 10281 10359 10360
subst 986 1 17 10361 5600
spec 53 17 2198
subst 10250 17 1 10362 10363
mp 10249 10257 10364
subst 10247 0 5 3923 10365
mp 9642 2198 10366
intro 10367
mp 2138 10241 10368
intro 10369
dne 10370
mp 9642 2198 10371
intro 10372
* 5 361
+ 10374 1
= 10375 17
imp 10376 89
all 10377
imp 10378 89
subst 947 17 0 2198 5077
* 0 173
+ 10381 1
= 10382 0
imp 10383 89
all 10384
imp 10385 89
* 0 361
+ 10387 1
= 10388 0
imp 10389 89
all 10390
imp 10391 89
= 10388 5
imp 10393 89
all 10394
imp 10395 89
imp 102 10396
imp 10392 10397
* 0 623
+ 10399 1
= 10400 17
imp 10401 89
all 10402
imp 10403 89
= 10400 5
imp 10405 89
all 10406
imp 10407 89
imp 113 10408
imp 10404 10409
all 10410
* 0 6
spec 130 10412 2198
spec 10411 0 10413
spec 10398 1 10414
= 10412 0
= 10381 1
imp 10417 10396
spec 115 10412 2198
spec 10418 0 10419
* 0 4629
spec 49 4629 2198
= 10381 48
refl 10412
law 10424
subst 10423 6 4629 7828 10425
subst 10417 10421 0 10422 10426
mp 10416 10420 10427
mp 10386 10415 10428
mp 102 10429 9709
subst 10379 0 17 10380 10430
mp 9642 2198 10431
intro 10432
mp 2119 10373 10433
intro 10434
dne 10435
intro 10436
gen 10437
intro 10438
gen 10439
mp 9646 9713 10440
intro 10441
gen 10442
mp 1716 9636 10443
intro 10444
= 6627 1680
imp 10446 89
all 10447
imp 10448 89
+ 1685 6136
= 17 10450
imp 10451 89
all 10452
imp 10453 89
imp 10454 89
imp 10449 10455
imp 10456 89
imp 10457 89
imp 2769 10458
imp 10459 89
imp 10460 89
imp 237 10461
imp 10462 89
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
all 10467
imp 10468 89
imp 1652 10469
spec 891 0 6653
spec 10470 51 10471
spec 292 1 2198
mp 292 10472 10473
subst 6622 55 1 5347 10474
gen 10475
mp 1706 10445 10476
intro 10477
= 624 5624
imp 10479 89
all 10480
imp 10481 89
+ 5629 132
= 17 10483
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
imp 10482 10488
imp 10489 89
imp 10490 89
imp 5621 10491
imp 10492 89
imp 10493 89
imp 237 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
imp 10499 89
all 10500
imp 10501 89
imp 5649 109
imp 10502 10503
all 10504
all 10505
imp 1670 10506
all 10507
= 624 224
imp 10509 89
all 10510
imp 10511 89
+ 229 132
= 17 10513
imp 10514 89
all 10515
imp 10516 89
imp 10517 89
imp 10512 10518
imp 10519 89
imp 10520 89
imp 5583 10521
imp 10522 89
imp 10523 89
imp 237 10524
imp 10525 89
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
all 10530
imp 10531 89
imp 5594 109
imp 10532 10533
all 10534
all 10535
ind 1670
imp 8662 1009
spec 1654 17 2198
spec 10538 1 10539
mp 5594 10540 2198
subst 986 1 51 10541 5600
spec 10538 5 10539
mp 10532 10543 2198
subst 1113 51 1 10542 10544
intro 10545
intro 10546
gen 10547
gen 10548
mp 10536 10537 10549
= 17 4442
imp 10551 89
imp 5660 10552
imp 10553 89
imp 10554 89
all 10555
= 727 7935
imp 10557 89
all 10558
imp 10559 89
+ 7940 117
= 17 10561
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
imp 10560 10566
imp 10567 89
imp 10568 89
imp 7932 10569
imp 10570 89
imp 10571 89
imp 237 10572
imp 10573 89
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
all 10578
imp 10579 89
imp 4518 5685
imp 10581 89
imp 10582 89
all 10583
imp 10584 89
imp 10580 10585
imp 855 2973
all 10587
all 10588
imp 10589 1543
imp 10590 89
imp 10591 89
imp 237 10592
imp 10593 89
imp 10594 89
all 10595
imp 10596 89
imp 10597 89
all 10598
imp 10599 89
imp 2353 8813
imp 10601 89
imp 10602 89
all 10603
imp 10604 89
imp 10600 10605
all 10606
spec 1608 117 2198
spec 10607 17 10608
spec 10586 5 10609
mp 10502 10610 2198
= 17 5683
imp 10612 89
imp 4518 10613
imp 10614 89
imp 10615 89
all 10616
= 624 7935
imp 10618 89
all 10619
imp 10620 89
+ 7940 132
= 17 10622
imp 10623 89
all 10624
imp 10625 89
imp 10626 89
imp 10621 10627
imp 10628 89
imp 10629 89
imp 7932 10630
imp 10631 89
imp 10632 89
imp 237 10633
imp 10634 89
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
all 10639
imp 10640 89
= 727 7973
imp 10642 89
all 10643
imp 10644 89
+ 7978 117
= 17 10646
imp 10647 89
all 10648
imp 10649 89
imp 10650 89
imp 10645 10651
imp 10652 89
imp 10653 89
imp 7967 10654
imp 10655 89
imp 10656 89
imp 237 10657
imp 10658 89
imp 10659 89
all 10660
imp 10661 89
imp 10662 89
all 10663
imp 10664 89
imp 4546 8813
imp 10666 89
imp 10667 89
all 10668
imp 10669 89
imp 10665 10670
spec 8840 117 8841
spec 10671 5 10672
mp 10641 10673 2198
= 6328 1
mp 10612 2198 2198
intro 10676
intro 10677
mp 10614 2198 10678
intro 10679
dne 10680
subst 947 17 5683 10681 5077
= 6328 6200
imp 4496 2888
imp 10684 89
imp 10685 89
imp 237 10686
imp 10687 89
imp 10688 89
all 10689
imp 10690 89
imp 10691 89
all 10692
imp 10693 89
= 2157 2687
imp 10695 89
all 10696
imp 10697 89
+ 2692 257
= 17 10699
imp 10700 89
all 10701
imp 10702 89
imp 10703 89
imp 10698 10704
imp 10705 89
imp 10706 89
imp 4524 10707
imp 10708 89
imp 10709 89
imp 237 10710
imp 10711 89
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
imp 4546 1113
imp 10718 10719
imp 3482 109
imp 7720 10721
all 10722
spec 10723 5 2198
spec 10720 1 10724
= 117 258
imp 10726 89
imp 10694 10727
mp 10694 2198 2198
intro 10729
intro 10730
mp 10728 2198 10731
intro 10732
dne 10733
mp 10694 10725 10734
mp 4518 2198 2198
intro 10736
intro 10737
mp 10614 2198 10738
intro 10739
dne 10740
mp 4518 10735 10741
refl 258
law 10743
subst 10683 5 1 10742 10744
subst 10675 5683 17 10682 10745
mp 10726 2198 2198
intro 10747
intro 10748
mp 10728 2198 10749
intro 10750
dne 10751
subst 7462 258 17 10746 10752
mp 1898 2198 10753
intro 10754
gen 10755
mp 10617 10674 10756
intro 10757
dne 10758
mp 37 2198 10759
intro 10760
gen 10761
mp 10556 10611 10762
intro 10763
dne 10764
intro 10765
intro 10766
gen 10767
gen 10768
intro 10769
gen 10770
mp 10508 10550 10771
gen 10772
mp 1672 10478 10773
intro 10774
= 5 51
= 17 51
= 624 7778
imp 10778 89
all 10779
imp 10780 89
* 1 7778
+ 10782 132
= 117 10783
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
imp 10781 10788
imp 10789 89
= 7 7778
imp 10791 89
all 10792
imp 10793 89
+ 10782 5
= 117 10795
imp 10796 89
all 10797
imp 10798 89
imp 10799 89
imp 10794 10800
imp 10801 89
imp 10802 4519
imp 10790 10803
= 174 7789
imp 10805 89
all 10806
imp 10807 89
* 1 7789
+ 10809 17
= 132 10810
imp 10811 89
all 10812
imp 10813 89
imp 10814 89
imp 10808 10815
imp 10816 89
= 7 7789
imp 10818 89
all 10819
imp 10820 89
+ 10809 5
= 132 10822
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
imp 10821 10827
imp 10828 89
imp 10829 109
imp 10817 10830
all 10831
= 574 524
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
imp 522 10837
imp 10838 89
= 574 679
imp 10840 89
all 10841
imp 10842 89
imp 10843 89
imp 678 10844
imp 10845 89
imp 10846 109
imp 10839 10847
all 10848
all 10849
all 10850
spec 692 5 2198
spec 10851 1 10852
spec 690 0 10853
spec 10832 17 10854
spec 10804 51 10855
mp 1640 10856 2198
mp 237 10857 2198
intro 10858
mp 1640 2198 2198
intro 10860
intro 10861
mp 1642 2198 10862
intro 10863
dne 10864
mp 1640 10859 10865
intro 10866
mp 1628 2198 2198
intro 10868
intro 10869
mp 1642 2198 10870
intro 10871
dne 10872
mp 1628 10867 10873
intro 10874
mp 1643 2198 2198
intro 10876
intro 10877
mp 1645 2198 10878
intro 10879
dne 10880
mp 1643 10875 10881
intro 10882
mp 237 2198 2198
intro 10884
intro 10885
mp 1645 2198 10886
intro 10887
dne 10888
mp 237 10883 10889
intro 10890
mp 1646 10891 2198
mp 10777 2198 10892
intro 10893
gen 10894
mp 1648 2198 10895
intro 10896
dne 10897
mp 10776 2198 10898
intro 10899
gen 10900
mp 1651 2198 10901
intro 10902
dne 10903
intro 10904
gen 10905
gen 10906
mp 1655 10775 10907
intro 10908
imp 10556 89
= 117 5683
imp 10911 89
imp 4518 10912
imp 10913 89
imp 10914 89
all 10915
imp 10916 89
* 625 17
s 10918
= 7 10919
imp 10920 89
all 10921
imp 10922 89
* 1 10919
+ 10924 5
= 117 10925
imp 10926 89
all 10927
imp 10928 89
imp 10929 89
imp 10923 10930
imp 10931 89
imp 10932 89
all 10933
= 257 249
imp 10935 89
all 10936
imp 10937 89
imp 10938 89
imp 247 10939
imp 10940 89
imp 10941 89
all 10942
imp 10943 89
all 10944
spec 398 5 2198
spec 10945 1 10946
spec 396 117 10947
= 132 6200
imp 10949 89
imp 4546 10950
imp 10951 89
imp 10952 89
all 10953
imp 10954 89
spec 10953 1 2198
= 132 230
imp 10957 89
all 10958
imp 10959 89
imp 10960 89
imp 228 10961
imp 10962 89
= 574 249
imp 10964 89
all 10965
imp 10966 89
imp 10967 89
imp 247 10968
imp 10969 89
= 574 1750
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
imp 1749 10975
imp 10976 89
imp 10970 10977
imp 1823 10978
all 10979
all 10980
= 174 1828
imp 10982 89
all 10983
imp 10984 89
+ 1833 17
= 132 10986
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
imp 10985 10991
imp 10992 89
imp 10993 89
imp 10981 10994
imp 10995 89
imp 10996 89
imp 10963 10997
imp 10998 89
imp 10999 89
all 11000
imp 11001 89
spec 4516 17 2198
= 222 7778
imp 11004 89
all 11005
imp 11006 89
+ 10782 51
= 117 11008
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
imp 11007 11013
imp 11014 89
* 261 132
s 11016
= 1557 11017
imp 11018 89
all 11019
imp 11020 89
* 1 11017
+ 11022 1555
= 257 11023
imp 11024 89
all 11025
imp 11026 89
imp 11027 89
imp 11021 11028
imp 11029 89
imp 809 11030
imp 1463 11031
all 11032
all 11033
imp 11034 10933
imp 11035 89
imp 11036 89
imp 11015 11037
imp 11038 89
spec 11000 5 2198
mp 11015 2198 2198
= 727 2291
imp 11042 89
all 11043
imp 11044 89
= 7 446
imp 11046 89
all 11047
imp 11048 89
* 1 446
+ 11050 5
= 574 11051
imp 11052 89
all 11053
imp 11054 89
imp 11055 89
imp 11049 11056
imp 11057 89
s 361
* 11059 257
s 11060
= 1745 11061
imp 11062 89
all 11063
imp 11064 89
* 1 11061
+ 11066 1743
= 574 11067
imp 11068 89
all 11069
imp 11070 89
imp 11071 89
imp 11065 11072
imp 11073 89
imp 11058 11074
imp 11045 11075
* 261 574
s 11077
= 2960 11078
imp 11079 89
all 11080
imp 11081 89
* 1 11078
+ 11083 2958
= 581 11084
imp 11085 89
all 11086
imp 11087 89
imp 11088 89
imp 11082 11089
imp 11090 89
imp 590 11091
imp 7964 11092
all 11093
spec 11094 5 2198
spec 11076 1 11095
= 2553 2255
imp 11097 89
all 11098
imp 11099 89
= 727 752
imp 11101 89
all 11102
imp 11103 89
= 3013 5
imp 11105 89
all 11106
imp 11107 89
imp 11108 3856
imp 11104 11109
spec 7626 574 7627
spec 11110 851 11111
mp 1463 11112 2198
spec 107 574 2198
mp 11100 11113 11114
mp 5618 11096 11115
mp 809 11116 2198
intro 11117
intro 11118
gen 11119
gen 11120
mp 11034 2198 11121
mp 10932 11122 2198
intro 11123
mp 11036 11041 11124
intro 11125
mp 11039 11040 11126
intro 11127
mp 11002 11003 11128
intro 11129
mp 4518 2198 11130
* 5622 17
s 11132
= 1612 11133
imp 11134 89
all 11135
imp 11136 89
* 1 11133
+ 11138 1610
= 117 11139
imp 11140 89
all 11141
imp 11142 89
imp 11143 89
imp 11137 11144
imp 11145 89
= 624 11133
imp 11147 89
all 11148
imp 11149 89
+ 11138 132
= 117 11151
imp 11152 89
all 11153
imp 11154 89
imp 11155 89
imp 11150 11156
imp 11157 89
* 7933 117
s 11159
= 2157 11160
imp 11161 89
all 11162
imp 11163 89
* 1 11160
+ 11165 257
= 132 11166
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
imp 11164 11171
imp 11172 89
= 7 11160
imp 11174 89
all 11175
imp 11176 89
+ 11165 5
= 132 11178
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
imp 11177 11183
imp 11184 89
imp 11185 7462
imp 11173 11186
* 7971 132
s 11188
= 174 11189
imp 11190 89
all 11191
imp 11192 89
* 1 11189
+ 11194 17
= 257 11195
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
imp 11193 11200
imp 11201 89
= 7 11189
imp 11203 89
all 11204
imp 11205 89
+ 11194 5
= 257 11207
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
imp 11206 11212
imp 11213 89
imp 11214 109
imp 11202 11215
all 11216
= 174 446
imp 11218 89
all 11219
imp 11220 89
+ 11050 17
= 574 11222
imp 11223 89
all 11224
imp 11225 89
imp 11226 89
imp 11221 11227
imp 11228 89
imp 11058 109
imp 11229 11230
all 11231
all 11232
= 581 524
imp 11234 89
all 11235
imp 11236 89
imp 11237 89
imp 522 11238
imp 11239 89
= 581 679
imp 11241 89
all 11242
imp 11243 89
imp 11244 89
imp 678 11245
imp 11246 89
imp 11247 109
imp 11240 11248
all 11249
all 11250
all 11251
spec 692 17 2198
spec 11252 5 11253
spec 11233 623 11254
spec 11217 117 11255
spec 11187 5683 11256
mp 11158 11257 2198
= 2157 625
imp 11259 89
all 11260
imp 11261 89
= 2220 851
imp 11263 89
all 11264
imp 11265 89
* 851 117
s 11267
= 7 11268
imp 11269 89
all 11270
imp 11271 89
* 1 11268
+ 11273 5
= 132 11274
imp 11275 89
all 11276
imp 11277 89
imp 11278 89
imp 11272 11279
imp 11280 89
= 822 11160
imp 11282 89
all 11283
imp 11284 89
+ 11165 820
= 132 11286
imp 11287 89
all 11288
imp 11289 89
imp 11290 89
imp 11285 11291
imp 11292 89
imp 11281 11293
imp 11266 11294
imp 5618 11031
all 11296
spec 11297 132 2198
spec 11295 1 11298
spec 97 623 2198
mp 11262 11299 11300
mp 10932 11301 2198
mp 11146 11258 11302
mp 10911 11131 11303
intro 11304
mp 10914 10956 11305
intro 11306
mp 10955 2198 11307
intro 11308
gen 11309
mp 10934 10948 11310
intro 11311
dne 11312
intro 11313
mp 1542 2198 2198
intro 11315
intro 11316
mp 1544 2198 11317
intro 11318
dne 11319
mp 1542 11314 11320
intro 11321
mp 858 2198 2198
intro 11323
intro 11324
mp 1544 2198 11325
intro 11326
dne 11327
mp 858 11322 11328
intro 11329
mp 1545 2198 2198
intro 11331
intro 11332
mp 1547 2198 11333
intro 11334
dne 11335
mp 1545 11330 11336
intro 11337
mp 1547 2198 10886
intro 11339
dne 11340
mp 237 11338 11341
intro 11342
mp 1548 11343 2198
mp 10917 2198 11344
intro 11345
gen 11346
mp 1550 2198 11347
intro 11348
dne 11349
mp 10910 2198 11350
intro 11351
gen 11352
mp 1553 2198 11353
intro 11354
dne 11355
intro 11356
gen 11357
gen 11358
gen 11359
mp 1609 10909 11360
intro 11361
spec 1528 1 2198
spec 1527 1 11363
mp 97 11364 10183
mp 197 11365 2198
intro 11366
gen 11367
mp 1530 11362 11368
intro 11369
= 8 173
imp 11371 89
all 11372
imp 11373 89
imp 11374 1526
all 11375
imp 1528 11376
all 11377
imp 1032 1526
all 11379
ind 1528
spec 219 1 2198
spec 218 0 11382
mp 1032 11383 2198
mp 102 11384 5271
mp 196 2198 11385
intro 11386
dne 11387
intro 11388
intro 11389
gen 11390
mp 11380 11381 11391
imp 2147 89
imp 342 1526
spec 11394 1 2198
= 7 173
imp 11396 89
all 11397
imp 11398 89
spec 330 1 2198
spec 329 5 11400
spec 215 1 2198
spec 214 6 11402
mp 11374 11403 2198
mp 11393 11404 2198
mp 11399 11401 11405
mp 209 11395 11406
mp 197 11407 2198
mp 1525 2198 11408
intro 11409
spec 1458 1 2198
mp 1454 2198 2198
intro 11412
intro 11413
mp 1457 11411 11414
intro 11415
dne 11416
mp 1453 11417 2198
imp 2217 89
imp 426 1526
spec 11420 1 2198
spec 329 17 11400
+ 4641 1
= 11423 17
imp 11424 89
all 11425
imp 11426 89
= 7 4641
imp 11428 89
all 11429
imp 11430 89
= 174 4329
imp 11432 89
all 11433
imp 11434 89
+ 4329 1
= 11436 5
imp 11437 89
all 11438
imp 11439 89
imp 11440 191
imp 11435 11441
spec 7489 4661 7490
spec 11442 5 11443
= 198 4661
imp 5409 191
spec 115 198 2198
spec 11446 4661 11447
subst 5410 4661 294 5378 5423
subst 5409 294 4661 11449 5425
mp 11445 11448 11450
mp 11431 11444 11451
= 9848 17
imp 11453 89
all 11454
imp 11455 89
= 11423 4620
imp 11457 89
all 11458
imp 11459 89
= 11436 4626
imp 11461 89
all 11462
imp 11463 89
imp 9864 11440
imp 11464 11465
+ 4330 1
= 11467 17
imp 11468 89
all 11469
imp 11470 89
= 11467 5
imp 11472 89
all 11473
imp 11474 89
imp 113 11475
imp 11471 11476
all 11477
spec 130 4661 2198
spec 11478 1014 11479
spec 11466 5 11480
= 11436 18
imp 11482 89
all 11483
imp 11484 89
imp 307 11485
imp 7871 11486
+ 1189 1
= 11488 140
imp 11489 89
all 11490
imp 11491 89
imp 113 11492
imp 10171 11493
all 11494
spec 149 1 2198
spec 148 1 11496
spec 11495 51 11497
spec 11487 1 11498
mp 97 11499 10183
+ 0 0
add0 0
law 11502
= 4620 1014
refl 1014
law 11505
subst 11504 1 0 2198 11506
subst 10102 11501 0 11503 11507
subst 1113 1014 0 11508 2198
mp 914 2198 11509
intro 11510
mp 196 11511 5275
intro 11512
mp 3910 5272 11513
mp 307 11500 11514
mp 11460 11481 11515
= 1014 5
spec 10103 5 10104
subst 966 5 1014 2198 3922
mp 11517 11518 11519
mp 11456 11516 11520
mp 11427 11452 11521
subst 191 5 173 2198 11522
mp 365 11422 11523
mp 342 11421 11524
mp 197 11525 11511
= 257 59
imp 11527 89
imp 1446 11528
imp 11529 89
imp 11530 89
imp 1509 11531
imp 11532 89
imp 11533 89
all 11534
imp 11535 89
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
all 11540
imp 11541 89
= 574 59
imp 11543 89
imp 1446 11544
imp 11545 89
imp 11546 89
imp 1509 11547
imp 11548 89
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
all 11556
imp 11557 89
= 581 59
imp 11559 89
imp 1446 11560
imp 11561 89
imp 11562 89
imp 1509 11563
imp 11564 89
imp 11565 89
all 11566
imp 11567 89
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
all 11572
imp 11573 89
imp 7964 1479
all 11575
all 11576
= 624 7973
imp 11578 89
all 11579
imp 11580 89
+ 7978 132
= 17 11582
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
imp 11581 11587
imp 11588 89
imp 11589 89
imp 11577 11590
imp 11591 89
imp 11592 89
imp 237 11593
imp 11594 89
imp 11595 89
all 11596
imp 11597 89
imp 11598 89
all 11599
imp 11600 89
imp 11601 11547
imp 11602 89
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
all 11607
imp 11608 89
spec 11572 173 2198
imp 7929 1479
all 11611
all 11612
* 257 221
s 11614
+ 11615 1
= 11616 7935
imp 11617 89
all 11618
imp 11619 89
+ 7940 11614
= 17 11621
imp 11622 89
all 11623
imp 11624 89
imp 11625 89
imp 11620 11626
imp 11627 89
imp 11628 89
imp 11613 11629
imp 11630 89
imp 11631 89
imp 237 11632
imp 11633 89
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
all 11638
imp 11639 89
* 10072 1
= 257 11641
imp 11642 89
imp 1446 11643
imp 11644 89
imp 11645 89
imp 11640 11646
imp 11647 89
imp 11648 89
all 11649
imp 11650 89
spec 11607 1464 2198
imp 5618 1479
all 11653
all 11654
* 132 221
s 11656
+ 11657 1
= 11658 5624
imp 11659 89
all 11660
imp 11661 89
+ 5629 11656
= 17 11663
imp 11664 89
all 11665
imp 11666 89
imp 11667 89
imp 11662 11668
imp 11669 89
imp 11670 89
imp 11655 11671
imp 11672 89
imp 11673 89
imp 237 11674
imp 11675 89
imp 11676 89
all 11677
imp 11678 89
imp 11679 89
all 11680
imp 11681 89
* 1464 1
= 132 11683
imp 11684 89
imp 1446 11685
imp 11686 89
imp 11687 89
imp 11682 11688
imp 11689 89
spec 11649 1 2198
imp 1823 1479
all 11692
all 11693
imp 11694 3413
imp 11695 89
imp 11696 89
imp 237 11697
imp 11698 89
imp 11699 89
all 11700
imp 11701 89
imp 11702 89
all 11703
imp 11704 89
s 10146
+ 11706 1
= 11707 7935
imp 11708 89
all 11709
imp 11710 89
+ 7940 10146
= 17 11712
imp 11713 89
all 11714
imp 11715 89
imp 11716 89
imp 11711 11717
imp 11718 89
imp 11719 89
imp 11613 11720
imp 11721 89
imp 11722 89
imp 237 11723
imp 11724 89
imp 11725 89
all 11726
imp 11727 89
imp 11728 89
all 11729
imp 11730 89
imp 11705 11731
imp 855 1479
all 11733
all 11734
= 11707 864
imp 11736 89
all 11737
imp 11738 89
+ 869 10146
= 17 11740
imp 11741 89
all 11742
imp 11743 89
imp 11744 89
imp 11739 11745
imp 11746 89
imp 11747 89
imp 11735 11748
imp 11749 89
imp 11750 89
imp 237 11751
imp 11752 89
imp 11753 89
all 11754
imp 11755 89
imp 11756 89
all 11757
imp 11758 89
imp 2727 11759
all 11760
spec 892 221 2198
spec 11761 17 11762
spec 11732 5 11763
mp 1509 11764 2198
mp 11682 2198 11765
+ 132 132
= 11767 1
+ 59 59
+ 69 69
= 11770 1
+ 64 64
* 10072 5
= 1 11773
= 11773 1
* 4620 1
* 4626 5
= 11777 1
+ 64 59
+ 6339 69
+ 6339 1
= 11780 11781
= 70 4695
spec 66 5 2198
spec 11783 1 11784
refl 11779
law 11786
subst 11782 59 64 11785 11787
+ 1 69
= 11770 11789
refl 11769
law 11791
subst 11790 59 64 11785 11792
subst 11771 11779 11772 11788 11793
* 4626 1
+ 70 70
= 11795 11796
* 140 1
+ 316 59
= 11798 11799
all 11800
spec 80 5 2198
spec 11801 5 11802
spec 11797 1 11803
subst 11778 11769 11772 11794 11804
= 11773 64
= 10072 1
* 17 4664
= 11808 1
+ 10248 10248
= 11810 1
+ 17 10248
= 11812 25
refl 10115
law 11814
subst 11813 5236 5 8759 11815
+ 1 10248
= 11810 11817
refl 10112
law 11819
subst 11818 5236 5 8759 11820
subst 11811 10115 4620 11816 11821
* 17 294
+ 10248 70
= 11823 11824
* 117 8
+ 153 316
= 11826 11827
all 11828
spec 74 5 2198
spec 11829 51 11830
spec 11825 51 11831
subst 11809 10112 4620 11822 11832
= 10072 70
refl 1464
law 11835
subst 11834 221 4664 4712 11836
subst 11807 10109 4620 11833 11837
refl 11683
law 11839
subst 11806 1464 4620 11838 11840
subst 11775 11776 11772 11805 11841
subst 11774 11683 11772 11842 11840
subst 11771 11772 11683 11843 11794
= 11767 1014
refl 10084
law 11846
subst 11845 117 59 2198 11847
subst 11768 11769 11683 11844 11848
subst 2595 10084 11683 11849 2198
mp 11684 4025 11850
intro 11851
mp 11687 11766 11852
intro 11853
mp 11690 11691 11854
intro 11855
mp 11651 11652 11856
intro 11857
mp 11609 11610 11858
intro 11859
intro 11860
mp 1510 2198 2198
intro 11862
intro 11863
mp 1512 2198 11864
intro 11865
dne 11866
mp 1510 11861 11867
intro 11868
mp 1512 2198 4027
intro 11870
dne 11871
mp 1446 11869 11872
intro 11873
mp 1513 2198 2198
intro 11875
intro 11876
mp 1515 2198 11877
intro 11878
dne 11879
mp 1513 11874 11880
intro 11881
mp 1515 2198 4043
intro 11883
dne 11884
mp 1509 11882 11885
intro 11886
mp 1516 11887 2198
mp 11574 2198 11888
intro 11889
gen 11890
mp 1518 2198 11891
intro 11892
dne 11893
mp 11558 2198 11894
intro 11895
gen 11896
mp 1521 2198 11897
intro 11898
dne 11899
mp 11542 2198 11900
intro 11901
gen 11902
mp 1524 11526 11903
intro 11904
dne 11905
mp 11419 2198 11906
intro 11907
gen 11908
mp 1017 11418 11909
intro 11910
dne 11911
mp 1525 2198 11912
intro 11913
imp 241 1479
all 11915
all 11916
imp 11917 10521
imp 11918 89
imp 11919 89
imp 237 11920
imp 11921 89
imp 11922 89
all 11923
imp 11924 89
imp 11925 89
all 11926
imp 11927 89
= 17 59
imp 11929 89
imp 1446 11930
imp 11931 89
imp 11932 89
imp 11928 11933
imp 11934 89
imp 11935 89
all 11936
imp 11937 89
imp 11938 89
all 11939
imp 11940 89
spec 1523 0 2198
imp 11917 281
imp 11943 89
imp 11944 89
imp 237 11945
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
imp 11950 89
all 11951
imp 11952 89
= 5 55
imp 11954 89
imp 1446 11955
imp 11956 89
imp 11957 89
imp 11953 11958
imp 11959 89
imp 11960 89
all 11961
imp 11962 89
spec 11939 51 2198
= 1 55
imp 11965 89
imp 1446 11966
imp 11967 89
imp 11968 89
imp 11953 11969
imp 11970 89
spec 11961 1 2198
spec 292 221 2198
mp 11953 2198 11973
= 1 223
refl 55
law 11976
subst 11975 55 1 5347 11977
mp 11965 4025 11978
intro 11979
mp 11968 11974 11980
intro 11981
mp 11971 11972 11982
intro 11983
mp 11963 11964 11984
intro 11985
mp 11941 11942 11986
intro 11987
mp 1525 2198 11988
intro 11989
mp 1453 11914 11990
intro 11991
dne 11992
mp 1525 2198 11993
intro 11994
mp 11393 11410 11995
intro 11996
dne 11997
intro 11998
intro 11999
gen 12000
intro 12001
gen 12002
mp 11378 11392 12003
mp 1529 11370 12004
intro 12005
spec 1451 1 2198
mp 1447 2198 2198
intro 12008
intro 12009
mp 1450 12007 12010
intro 12011
dne 12012
mp 1418 12013 2198
mp 1446 2198 12014
intro 12015
dne 12016
intro 12017
mp 1454 2198 12018
mp 1448 2198 2198
intro 12020
intro 12021
mp 1450 12007 12022
intro 12023
dne 12024
mp 1446 12025 2198
mp 1018 12026 2198
intro 12027
intro 12028
mp 1455 12019 12029
intro 12030
gen 12031
mp 1459 12006 12032
intro 12033
imp 985 196
+ 1427 1
= 12036 17
imp 12037 89
imp 995 12038
imp 12039 89
imp 12040 89
all 12041
imp 12042 89
imp 991 12043
imp 12044 89
imp 12035 12045
imp 12046 89
imp 12047 89
all 12048
spec 945 1 2198
spec 944 221 12050
imp 985 966
= 997 117
imp 12053 89
all 12054
imp 12055 89
imp 12056 89
imp 995 12057
imp 12058 89
imp 991 12059
imp 12060 89
imp 12052 12061
imp 12062 89
imp 12063 89
all 12064
imp 1402 89
all 12066
imp 12067 89
spec 983 5 2198
spec 12068 221 12069
= 17 1428
spec 3885 5 2198
imp 985 914
= 2729 117
imp 12074 89
imp 995 12075
imp 12076 89
imp 12077 89
all 12078
imp 12079 89
imp 991 12080
imp 12081 89
imp 12073 12082
imp 12083 89
imp 985 913
* 221 117
+ 12086 1
= 12087 132
imp 12088 89
imp 995 12089
imp 12090 89
imp 12091 89
all 12092
imp 12093 89
imp 991 12094
imp 12095 89
imp 12085 12096
imp 12097 89
imp 985 947
= 997 132
imp 12100 89
all 12101
imp 12102 89
imp 12103 89
imp 995 12104
imp 12105 89
imp 991 12106
imp 12107 89
imp 12099 12108
imp 12109 89
imp 12110 12074
imp 12098 12111
= 2729 257
imp 12113 89
imp 995 12114
imp 12115 89
imp 12116 89
all 12117
imp 12118 89
imp 991 12119
imp 12120 89
imp 12073 12121
imp 12122 89
imp 985 4616
= 997 257
imp 12125 89
all 12126
imp 12127 89
imp 12128 89
imp 995 12129
imp 12130 89
imp 991 12131
imp 12132 89
imp 12124 12133
imp 12134 89
= 12036 132
imp 12135 12136
imp 12123 12137
all 12138
= 920 574
imp 12140 89
imp 919 12141
imp 12142 89
imp 12143 89
all 12144
imp 12145 89
imp 555 12146
imp 12147 89
imp 915 12148
imp 12149 89
= 1 257
imp 913 12151
= 949 574
imp 12153 89
all 12154
imp 12155 89
imp 12156 89
imp 485 12157
imp 12158 89
imp 555 12159
imp 12160 89
imp 12152 12161
imp 12162 89
= 899 257
imp 12163 12164
imp 12150 12165
all 12166
all 12167
spec 1136 17 2198
spec 12168 221 12169
spec 12139 5 12170
spec 12112 1 12171
mp 12084 12172 2198
mp 12063 12173 2198
= 4622 2729
imp 12110 1009
= 117 1014
imp 12177 89
all 12178
imp 12179 89
imp 12180 89
all 12176
imp 12181 12182
imp 12182 12181
imp 12184 89
imp 12183 12185
spec 1425 17 2198
mp 12183 2198 2198
intro 12188
intro 12189
mp 12186 12187 12190
intro 12191
dne 12192
mp 12181 12193 2198
spec 12176 1 12194
mp 12063 12195 2198
subst 986 1 51 12196 5600
subst 12175 51 1 12197 4718
subst 4624 12036 17 12174 12198
subst 4623 1428 17 12199 4718
mp 12071 12072 12200
intro 12201
mp 3887 2198 12202
intro 12203
gen 12204
mp 12065 12070 12205
intro 12206
dne 12207
mp 2123 2198 12208
intro 12209
gen 12210
mp 12049 12051 12211
intro 12212
dne 12213
intro 12214
mp 1447 2198 12215
= 17 1014
imp 12217 89
all 12218
imp 12219 89
imp 12220 89
subst 966 5 1442 2198 3922
spec 1440 1 2198
subst 1418 1442 5 12222 12223
mp 12221 2198 12224
intro 12225
gen 12226
mp 1445 2198 12227
intro 12228
dne 12229
intro 12230
mp 1448 12216 12231
intro 12232
gen 12233
mp 1452 12034 12234
intro 12235
spec 1434 1 2198
imp 1439 1433
imp 1433 1439
imp 12239 89
imp 12238 12240
spec 1027 1442 2198
mp 12238 2198 2198
intro 12243
intro 12244
mp 12241 12242 12245
intro 12246
dne 12247
mp 1439 12248 2198
mp 1433 12237 12249
intro 12250
gen 12251
mp 1441 12236 12252
intro 12253
= 996 4622
imp 12255 89
spec 1431 5 2198
spec 12256 1 12257
mp 1429 12258 2198
mp 89 2198 12259
intro 12260
gen 12261
mp 1431 2198 12262
intro 12263
dne 12264
intro 12265
gen 12266
mp 1435 12254 12267
intro 12268
s 4622
+ 12270 1
= 12271 4622
imp 12272 89
all 12273
imp 12274 89
spec 186 1428 2198
+ 4622 1
= 12277 4622
imp 12278 89
all 12279
imp 12280 89
+ 12086 51
s 12282
+ 12283 1
= 12284 12282
imp 12285 89
all 12286
imp 12287 89
+ 12282 1
= 12289 5
imp 12290 89
all 12291
imp 12292 89
= 12284 5
imp 12294 89
all 12295
imp 12296 89
imp 12293 12297
imp 12288 12298
+ 2565 51
s 12300
+ 12301 1
= 12302 17
imp 12303 89
all 12304
imp 12305 89
= 12302 5
imp 12307 89
all 12308
imp 12309 89
imp 113 12310
imp 12306 12311
all 12312
s 1428
spec 130 12314 2198
spec 12313 1428 12315
spec 12299 1428 12316
* 221 173
+ 12318 1
= 12319 4622
imp 12320 89
all 12321
imp 12322 89
= 12271 12318
imp 12324 89
all 12325
imp 12326 89
* 221 361
= 12284 12328
imp 12329 89
all 12330
imp 12331 89
+ 12328 1
= 12333 5
imp 12334 89
all 12335
imp 12336 89
imp 12337 12297
imp 12332 12338
* 221 6
spec 12313 12340 12315
spec 12339 1428 12341
= 12314 12340
= 12270 1
imp 12344 12297
spec 115 12314 2198
spec 12345 12340 12346
+ 51 4621
= 1 12318
= 12318 1
* 4664 4629
* 4664 4332
= 12352 1
+ 4629 4629
+ 4332 4332
= 12355 1
+ 51 4630
+ 17 4332
+ 51 12358
= 12359 294
refl 12357
law 12361
subst 12360 4630 4621 4640 12362
+ 4332 1
= 12364 4632
spec 5385 5 5386
spec 12365 4629 12366
subst 12356 12357 12348 12363 12367
+ 5472 5472
* 51 4332
+ 12370 12370
= 12371 1
+ 4629 5472
+ 4332 12370
= 12374 12364
= 12370 1
+ 5499 2642
= 12377 1
+ 51 2642
= 12379 294
refl 5504
law 12381
subst 12380 223 5 4674 12382
= 12377 4678
refl 5501
law 12385
subst 12384 5499 51 5511 12386
subst 12378 5504 4629 12383 12387
spec 5516 5 5522
subst 12376 5501 4629 12388 12389
refl 12373
law 12391
subst 12375 5472 4629 12390 12392
+ 1 12370
= 12371 12394
refl 12369
law 12396
subst 12395 5472 4629 12390 12397
subst 12372 12373 12354 12393 12398
spec 4686 4629 4692
subst 12353 12369 12354 12399 12400
subst 12353 12354 12348 12368 12401
* 4664 6
* 4664 173
= 12404 4684
refl 12403
law 12406
subst 12405 6 4629 7828 12407
* 1 173
= 12318 12409
refl 12340
law 12411
subst 12410 221 4664 4712 12412
subst 12350 12403 12351 12408 12413
subst 12350 12351 12348 12402 12414
subst 12349 12340 12348 12415 12412
+ 4621 51
+ 51 4626
+ 12418 51
= 12419 1
+ 51 4625
+ 51 4627
= 12422 294
refl 12421
law 12424
subst 12423 4625 4621 4660 12425
+ 12418 1
+ 51 4651
= 12427 12428
spec 5385 4620 5386
spec 12429 51 12430
subst 12420 12421 12348 12426 12431
s 4621
= 1 12419
+ 4621 0
s 12435
+ 12418 0
s 12437
= 12438 198
add0 4621
law 12440
refl 12436
law 12442
subst 12439 12435 4621 12441 12443
addS 4621 0
law 12445
subst 12420 12436 12433 12444 12446
refl 12417
law 12448
subst 12434 12417 12433 12447 12449
= 12270 198
refl 12314
law 12452
subst 12451 1428 4621 4720 12453
subst 12344 12433 12417 12450 12454
subst 12344 12417 12348 12432 12455
subst 12344 12348 12340 12416 12456
mp 12343 12347 12457
mp 12327 12342 12458
= 12036 4622
imp 12460 89
all 12461
imp 12462 89
= 12319 1427
imp 12464 89
all 12465
imp 12466 89
= 12333 2728
imp 12468 89
all 12469
imp 12470 89
imp 2733 12337
imp 12471 12472
* 221 623
+ 12474 1
= 12475 17
imp 12476 89
all 12477
imp 12478 89
= 12475 5
imp 12480 89
all 12481
imp 12482 89
imp 113 12483
imp 12479 12484
all 12485
spec 130 12340 2198
spec 12486 996 12487
spec 12473 1428 12488
= 12333 1427
imp 12490 89
all 12491
imp 12492 89
imp 3856 12493
imp 2743 12494
= 2729 1427
imp 12496 89
all 12497
imp 12498 89
imp 113 12499
imp 2743 12500
all 12501
= 2729 153
imp 12503 89
all 12504
imp 12505 89
imp 113 12506
imp 2137 12507
all 12508
all 12509
spec 162 221 2198
spec 12510 221 12511
spec 12502 6 12512
spec 12495 1 12513
mp 2743 12514 2749
mp 191 12515 9628
mp 12467 12489 12516
= 1427 1
imp 12518 2733
spec 115 996 2198
spec 12519 1428 12520
mp 1429 12521 2198
mp 12463 12517 12522
mp 12323 12459 12523
mp 12275 12317 12524
spec 97 1428 2198
mp 12281 12525 12526
mp 12275 12276 12527
mp 89 2198 12528
intro 12529
+ 4614 1
= 12531 2728
imp 12532 89
all 12533
imp 12534 89
spec 186 1427 2198
= 2729 2728
imp 12537 89
all 12538
imp 12539 89
s 12086
+ 12541 1
= 12542 12086
imp 12543 89
all 12544
imp 12545 89
= 12087 5
imp 12547 89
all 12548
imp 12549 89
= 12542 5
imp 12551 89
all 12552
imp 12553 89
imp 12550 12554
imp 12546 12555
+ 4755 1
= 12557 17
imp 12558 89
all 12559
imp 12560 89
= 12557 5
imp 12562 89
all 12563
imp 12564 89
imp 113 12565
imp 12561 12566
all 12567
spec 130 1680 2198
spec 12568 1427 12569
spec 12556 1427 12570
= 12036 2728
imp 12572 89
all 12573
imp 12574 89
= 12531 1427
imp 12576 89
all 12577
imp 12578 89
= 12542 2728
imp 12580 89
all 12581
imp 12582 89
imp 2733 12554
imp 12583 12584
spec 12568 996 12569
spec 12585 1427 12586
= 1680 996
imp 4615 12554
spec 115 1680 2198
spec 12589 996 12590
= 1 1427
refl 996
law 12593
subst 12592 996 1428 2198 12594
subst 4615 1428 996 12595 4746
mp 12588 12591 12596
mp 12579 12587 12597
spec 12502 1 12512
spec 12501 5 12599
mp 2743 12600 2749
mp 209 12601 2198
mp 12575 12598 12602
mp 12535 12571 12603
spec 97 1427 2198
mp 12540 12604 12605
mp 12535 12536 12606
mp 89 2198 12607
intro 12608
mp 9625 12530 12609
intro 12610
dne 12611
intro 12612
gen 12613
gen 12614
mp 1432 12269 12615
intro 12616
imp 12063 1010
spec 1012 5 2198
spec 12618 1 12619
mp 1008 12620 2198
= 996 17
imp 12622 89
all 12623
imp 12624 89
imp 12220 12625
imp 12625 12220
imp 12627 89
imp 12626 12628
spec 1027 5 2198
mp 12627 2198 2198
intro 12631
intro 12632
mp 12629 12630 12633
intro 12634
dne 12635
imp 196 12625
imp 12625 196
imp 12638 89
imp 12637 12639
= 996 117
imp 12641 89
all 12642
imp 12643 89
imp 196 12644
imp 12644 196
imp 12646 89
imp 12645 12647
imp 12648 89
imp 12063 12649
= 70 132
imp 12651 89
all 12652
imp 12653 89
imp 196 12654
imp 12654 196
imp 12656 89
imp 12655 12657
imp 12658 89
imp 1402 12659
all 12660
spec 1380 5 2198
spec 12661 221 12662
spec 12650 1 12663
mp 1008 12664 2198
mp 12637 2198 2198
intro 12666
intro 12667
mp 12640 12665 12668
intro 12669
dne 12670
mp 196 12671 2198
mp 12625 12636 12672
mp 12220 2198 12673
intro 12674
mp 197 12621 12675
intro 12676
gen 12677
intro 12678
mp 1421 2198 12679
imp 1008 89
all 12681
spec 983 1 2198
spec 982 221 12683
= 0 51
spec 3911 51 3912
mp 3343 12686 3352
imp 12063 1009
spec 12688 1 2198
mp 1008 12689 2198
imp 12063 196
all 12691
imp 12220 12692
imp 12692 12220
imp 12694 89
imp 12693 12695
spec 1416 5 2198
mp 12693 2198 2198
intro 12698
intro 12699
mp 12696 12697 12700
intro 12701
dne 12702
mp 12220 12703 2198
spec 12691 1 12704
mp 1008 12705 2198
subst 986 1 0 12706 5600
subst 3909 1 51 12690 12707
mp 12685 12687 12708
mp 89 2198 12709
intro 12710
gen 12711
mp 12682 12684 12712
intro 12713
dne 12714
intro 12715
intro 12716
mp 1422 12680 12717
intro 12718
gen 12719
mp 1426 12617 12720
intro 12721
+ 17 1427
+ 0 996
= 12723 12724
imp 12725 89
all 12726
imp 12727 89
imp 12728 89
all 12729
imp 12730 89
+ 117 69
= 12732 2110
imp 12733 89
all 12734
imp 12735 89
imp 12736 89
all 12737
imp 12738 89
imp 979 196
all 12740
imp 307 12741
imp 12739 12742
spec 1408 1 2198
spec 1407 0 12744
spec 12743 221 12745
imp 1022 12731
spec 1187 221 2198
spec 12747 1 12748
spec 1027 1 2198
mp 1023 2198 2198
intro 12751
intro 12752
mp 1026 12750 12753
intro 12754
dne 12755
mp 1018 12756 2198
mp 1022 12749 12757
mp 12731 12746 12758
= 4664 221
spec 989 51 2198
subst 2751 221 4664 4712 2753
mp 12760 12761 12762
intro 12763
mp 991 12759 12764
intro 12765
mp 1412 2198 12766
mp 1024 2198 2198
intro 12768
intro 12769
mp 1026 12750 12770
intro 12771
dne 12772
imp 12731 1022
spec 1067 221 2198
spec 12774 1 12775
+ 117 1427
= 12777 12724
imp 12778 89
all 12779
imp 12780 89
imp 12781 89
all 12782
imp 12783 89
+ 132 1427
+ 17 996
= 12785 12786
imp 12787 89
all 12788
imp 12789 89
imp 12790 89
all 12791
imp 12792 89
spec 12691 1 2198
mp 1008 12794 2198
+ 117 996
= 12723 12796
imp 12797 89
all 12798
imp 12799 89
imp 12800 89
all 12801
imp 12802 89
= 12777 12786
imp 12804 89
all 12805
imp 12806 89
imp 12807 89
all 12808
imp 12809 89
imp 12810 12803
all 12811
spec 1091 221 2198
spec 12812 1 12813
spec 12811 5 12814
+ 132 996
= 12723 12816
imp 12817 89
all 12818
imp 12819 89
imp 12820 89
all 12821
imp 12822 89
imp 12063 12823
+ 257 316
= 1053 12825
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
all 12830
imp 12831 89
imp 1402 12832
all 12833
spec 1148 5 2198
spec 12834 221 12835
spec 12824 1 12836
mp 1008 12837 2198
mp 12803 12815 12838
subst 12793 1 0 12795 12839
mp 12784 2198 12840
intro 12841
gen 12842
mp 12682 12684 12843
intro 12844
dne 12845
mp 12731 12776 12846
mp 1022 12773 12847
intro 12848
mp 1413 12767 12849
intro 12850
gen 12851
mp 1417 12722 12852
intro 12853
= 174 132
imp 12855 89
all 12856
imp 12857 89
imp 919 109
imp 12858 12859
imp 1240 12860
all 12861
spec 1230 5 2198
spec 12862 1 12863
spec 1228 17 12864
+ 257 153
= 12866 1138
imp 12867 89
all 12868
imp 12869 89
imp 12870 89
all 12871
imp 12872 89
+ 574 1071
= 1070 12874
imp 12875 89
all 12876
imp 12877 89
imp 12878 89
all 12879
imp 12880 89
+ 574 1069
= 12882 1072
imp 12883 89
all 12884
imp 12885 89
imp 12886 89
all 12887
imp 12888 89
imp 12889 1079
imp 12881 12890
+ 117 1315
= 6175 12892
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
all 12897
imp 12898 89
= 6175 2048
imp 12900 89
all 12901
imp 12902 89
imp 12903 89
all 12904
imp 12905 89
imp 2055 12906
imp 12899 12907
all 12908
all 12909
spec 1252 5 2198
spec 12910 1 12911
spec 1250 117 12912
spec 12891 17 12913
imp 913 4616
= 949 257
imp 12916 89
all 12917
imp 12918 89
imp 12919 89
imp 485 12920
imp 12921 89
imp 555 12922
imp 12923 89
imp 12915 12924
imp 12925 89
= 1080 12874
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
all 12931
imp 12932 89
imp 12926 12933
imp 914 12151
= 968 574
imp 12936 89
all 12937
imp 12938 89
imp 12939 89
imp 441 12940
imp 12941 89
imp 303 12942
imp 12943 89
imp 12935 12944
imp 12945 89
+ 581 316
= 1053 12947
imp 12948 89
all 12949
imp 12950 89
imp 12951 89
all 12952
imp 12953 89
imp 12946 12954
all 12955
spec 1148 117 2198
spec 12956 5 12957
spec 12934 1 12958
mp 1402 12959 2198
mp 12832 12914 12960
mp 12873 12961 2198
mp 1145 12865 12962
mp 1399 2198 2198
intro 12964
intro 12965
mp 1401 2198 12966
intro 12967
dne 12968
= 294 361
imp 12970 89
all 12971
imp 12972 89
= 294 623
imp 12974 89
all 12975
imp 12976 89
imp 7475 307
imp 12977 12978
spec 3348 173 3349
spec 12979 5 12980
imp 102 298
spec 180 0 2198
spec 12982 17 12983
mp 10042 12984 10044
mp 12973 12981 12985
mp 7486 12986 2198
mp 303 12969 12987
mp 441 2198 2198
intro 12989
intro 12990
mp 1397 12988 12991
intro 12992
dne 12993
mp 441 12963 12994
mp 7486 12995 2198
intro 12996
gen 12997
intro 12998
intro 12999
gen 13000
gen 13001
gen 13002
mp 1409 12854 13003
intro 13004
+ 132 153
= 13006 1054
imp 13007 89
all 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
+ 0 1071
= 1080 13014
imp 13015 89
all 13016
imp 13017 89
imp 13018 89
all 13019
imp 13020 89
imp 13021 1042
spec 1067 5 2198
spec 13022 17 13023
+ 257 1069
= 13025 1072
imp 13026 89
all 13027
imp 13028 89
imp 13029 89
all 13030
imp 13031 89
= 2080 1168
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
all 13037
imp 13038 89
imp 1240 13039
all 13040
spec 1091 5 2198
spec 13041 1 13042
spec 1089 17 13043
+ 257 1071
= 1080 13045
imp 13046 89
all 13047
imp 13048 89
imp 13049 89
all 13050
imp 13051 89
imp 960 13052
imp 914 4616
= 968 257
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
imp 441 13059
imp 13060 89
imp 303 13061
imp 13062 89
imp 13054 13063
imp 13064 89
+ 574 316
= 1053 13066
imp 13067 89
all 13068
imp 13069 89
imp 13070 89
all 13071
imp 13072 89
imp 13065 13073
all 13074
spec 1148 17 2198
spec 13075 5 13076
spec 13053 1 13077
mp 979 13078 2198
mp 1145 13044 13079
subst 13032 1 0 2198 13080
mp 13013 13024 13081
intro 13082
mp 1373 2198 13083
imp 913 196
= 949 0
imp 13086 89
all 13087
imp 13088 89
imp 13089 89
imp 485 13090
imp 13091 89
imp 555 13092
imp 13093 89
imp 13085 13094
imp 13095 89
imp 13096 89
all 13097
imp 1365 89
all 13099
imp 13100 89
spec 983 0 2198
spec 13101 5 13102
imp 3895 196
+ 1071 5
= 13105 0
imp 13106 89
all 13107
imp 13108 89
imp 13109 89
imp 919 13110
imp 13111 89
imp 422 13112
imp 13113 89
imp 13104 13114
imp 13115 89
imp 13116 196
spec 1367 17 2198
spec 13117 1 13118
mp 13096 13119 2198
= 13025 13014
imp 13121 89
all 13122
imp 13123 89
imp 13124 89
all 13125
imp 13126 89
imp 13127 109
imp 109 13127
imp 13129 89
imp 13128 13130
= 17 132
imp 3895 13132
+ 1071 117
= 13134 257
imp 13135 89
all 13136
imp 13137 89
imp 13138 89
imp 7470 13139
imp 13140 89
imp 422 13141
imp 13142 89
imp 13133 13143
imp 13144 89
+ 574 1155
+ 0 1158
= 13146 13147
imp 13148 89
all 13149
imp 13150 89
imp 13151 89
all 13152
imp 13153 89
imp 13154 1113
imp 1113 13154
imp 13156 89
imp 13155 13157
imp 13158 89
imp 13116 13159
imp 13145 13160
= 5 257
imp 1281 13162
= 1288 574
imp 13164 89
all 13165
imp 13166 89
imp 13167 89
imp 573 13168
imp 13169 89
imp 1287 13170
imp 13171 89
imp 13163 13172
imp 13173 89
imp 1281 196
= 1301 0
imp 13176 89
all 13177
imp 13178 89
imp 13179 89
imp 1106 13180
imp 13181 89
imp 1287 13182
imp 13183 89
imp 13175 13184
imp 13185 89
+ 581 1313
+ 0 1315
= 13187 13188
imp 13189 89
all 13190
imp 13191 89
imp 13192 89
all 13193
imp 13194 89
imp 13195 109
imp 109 13195
imp 13197 89
imp 13196 13198
imp 13199 89
imp 13186 13200
imp 13174 13201
all 13202
= 257 0
= 5 574
imp 13204 13205
+ 1315 17
= 13207 581
imp 13208 89
all 13209
imp 13210 89
imp 13211 89
imp 745 13212
imp 13213 89
imp 3173 13214
imp 13215 89
imp 13206 13216
imp 13217 89
imp 13204 966
= 7 574
imp 13220 89
all 13221
imp 13222 89
+ 1315 5
= 13224 117
imp 13225 89
all 13226
imp 13227 89
imp 13228 89
imp 13223 13229
imp 13230 89
imp 3173 13231
imp 13232 89
imp 13219 13233
imp 13234 89
+ 752 5705
+ 132 5707
= 13236 13237
imp 13238 89
all 13239
imp 13240 89
imp 13241 89
all 13242
imp 13243 89
imp 13244 109
imp 109 13244
imp 13246 89
imp 13245 13247
imp 13248 89
imp 13235 13249
imp 13218 13250
all 13251
all 13252
= 574 0
imp 13254 1282
+ 5707 17
= 13256 132
imp 13257 89
all 13258
imp 13259 89
imp 13260 89
imp 1463 13261
imp 13262 89
imp 8006 13263
imp 13264 89
imp 13255 13265
imp 13266 89
imp 13254 966
= 7 581
imp 13269 89
all 13270
imp 13271 89
+ 5707 5
= 13273 117
imp 13274 89
all 13275
imp 13276 89
imp 13277 89
imp 13272 13278
imp 13279 89
imp 8006 13280
imp 13281 89
imp 13268 13282
imp 13283 89
+ 132 5780
= 6088 13285
imp 13286 89
all 13287
imp 13288 89
imp 13289 89
all 13290
imp 13291 89
imp 13292 109
imp 109 13292
imp 13294 89
imp 13293 13295
imp 13296 89
imp 13284 13297
imp 13267 13298
all 13299
all 13300
all 13301
spec 1334 17 2198
spec 13302 117 13303
spec 13253 0 13304
spec 13203 5 13305
spec 13161 1 13306
mp 1348 13307 2198
mp 13096 13308 2198
mp 13128 2198 2198
intro 13310
intro 13311
mp 13131 13309 13312
intro 13313
dne 13314
= 316 132
imp 13316 89
all 13317
imp 13318 89
= 1071 5
imp 13320 89
all 13321
imp 13322 89
= 2080 13147
imp 13324 89
all 13325
imp 13326 89
imp 13327 89
all 13328
imp 13329 89
imp 13323 13330
spec 1187 17 2198
spec 13331 117 13332
mp 13319 13333 2198
mp 13127 13315 13334
subst 1113 1 0 13120 13335
mp 914 2198 13336
intro 13337
gen 13338
mp 13098 13103 13339
intro 13340
dne 13341
intro 13342
mp 1374 13084 13343
intro 13344
intro 13345
gen 13346
gen 13347
gen 13348
mp 1381 13005 13349
intro 13350
= 0 0
imp 914 13352
+ 70 0
= 13354 0
imp 13355 89
all 13356
imp 13357 89
imp 13358 89
imp 303 13359
imp 13360 89
imp 303 13361
imp 13362 89
imp 13353 13363
imp 13364 89
= 1337 0
imp 13366 89
all 13367
imp 13368 89
imp 13369 89
imp 802 13370
imp 13371 89
imp 555 13372
imp 13373 89
imp 915 13374
imp 13375 89
imp 13096 109
imp 13376 13377
imp 3895 914
+ 1071 17
= 13380 0
imp 13381 89
all 13382
imp 13383 89
imp 13384 89
imp 12858 13385
imp 13386 89
imp 422 13387
imp 13388 89
imp 13379 13389
imp 13390 89
imp 13116 109
imp 13391 13392
all 13393
all 13378
all 13395
spec 1353 0 2198
spec 13396 5 13397
spec 13394 1 13398
spec 13378 0 13399
mp 1365 13400 2198
intro 5274
mp 13353 2198 13402
mp 303 2198 2198
+ 5222 0
= 13405 0
spec 13356 0 2198
+ 7021 0
= 13408 1
= 13408 5248
refl 13405
law 13411
subst 13410 5222 0 9692 13412
subst 13409 11501 0 11503 13413
mp 13406 13407 13414
intro 13415
mp 13358 13404 13416
intro 13417
intro 13418
mp 13362 13403 13419
intro 13420
mp 13365 13401 13421
intro 13422
gen 13423
gen 13424
mp 1368 13351 13425
intro 13426
imp 7470 1339
imp 13428 89
= 13380 257
imp 13430 89
all 13431
imp 13432 89
imp 13433 89
imp 12858 13434
imp 13435 89
imp 1096 13431
imp 13437 89
imp 1898 89
imp 109 13439
+ 1069 117
= 13441 257
imp 13442 89
imp 7496 13443
imp 13444 89
+ 6021 132
= 13446 574
imp 13447 89
imp 7508 13448
imp 13449 89
+ 1155 1
= 13451 574
imp 13452 89
imp 13223 13453
imp 13454 89
imp 7462 89
imp 37 13456
imp 13457 89
imp 13455 13458
imp 13450 13459
= 2220 581
imp 13461 89
all 13462
imp 13463 89
+ 6197 257
= 13465 581
imp 13466 89
imp 13464 13467
imp 13468 89
+ 1313 1
= 13470 581
imp 13471 89
imp 13272 13472
imp 13473 89
imp 2595 89
imp 1112 13475
imp 13476 89
imp 13474 13477
imp 13469 13478
all 13479
+ 8257 17
= 13481 752
imp 13482 89
imp 11104 13483
imp 13484 89
= 7 752
imp 13486 89
all 13487
imp 13488 89
+ 5705 1
= 13490 752
imp 13491 89
imp 13489 13492
imp 13493 89
= 132 5
imp 13495 1114
imp 13496 89
imp 13494 13497
imp 13485 13498
all 13499
all 13500
= 727 785
imp 13502 89
all 13503
imp 13504 89
+ 8435 17
= 13506 785
imp 13507 89
imp 13505 13508
imp 13509 89
= 7 785
imp 13511 89
all 13512
imp 13513 89
+ 5778 1
= 13515 785
imp 13516 89
imp 13514 13517
imp 13518 89
imp 13519 1116
imp 13510 13520
all 13521
all 13522
all 13523
= 1098 2450
imp 13525 89
imp 1096 13526
imp 13527 89
= 1107 2450
imp 13529 89
imp 1106 13530
imp 13531 89
imp 13532 1116
imp 13528 13533
all 13534
all 13535
all 13536
all 13537
spec 1123 257 2198
spec 13538 132 13539
spec 13524 5 13540
spec 13501 117 13541
spec 13480 1 13542
spec 13460 17 13543
mp 13445 13544 2198
mp 13438 13545 2198
mp 1898 2198 2198
intro 13547
intro 13548
mp 13440 13546 13549
intro 13550
dne 13551
intro 13552
mp 1096 2198 2198
mp 13430 13554 2198
intro 13555
mp 13438 13553 13556
mp 1898 2198 13557
intro 13558
gen 13559
mp 13432 2198 13560
intro 13561
dne 13562
intro 13563
mp 13433 2198 2198
intro 13565
intro 13566
mp 13435 2198 13567
intro 13568
dne 13569
mp 13433 13564 13570
intro 13571
mp 12858 2198 2198
intro 13573
intro 13574
mp 13435 2198 13575
intro 13576
dne 13577
mp 12858 13572 13578
intro 13579
= 5 132
imp 3895 13581
imp 422 13436
imp 13583 89
imp 13582 13584
mp 13583 2198 2198
intro 13586
intro 13587
mp 13585 2198 13588
intro 13589
dne 13590
mp 422 13591 10203
mp 13436 13580 13592
intro 13593
mp 7470 2198 2198
mp 1338 13595 2198
intro 13596
mp 13429 13594 13597
mp 37 2198 13598
intro 13599
gen 13600
mp 1340 2198 13601
intro 13602
dne 13603
intro 13604
mp 1341 2198 2198
intro 13606
intro 13607
mp 1343 2198 13608
intro 13609
dne 13610
mp 1341 13605 13611
intro 13612
mp 802 2198 2198
intro 13614
intro 13615
mp 1343 2198 13616
intro 13617
dne 13618
mp 802 13613 13619
intro 13620
mp 1345 2198 2198
intro 13622
intro 13623
mp 1347 2198 13624
intro 13625
dne 13626
mp 555 13627 10049
mp 1344 13621 13628
mp 109 2198 13629
intro 13630
mp 948 2198 2198
intro 13632
intro 13633
mp 959 2198 13634
intro 13635
dne 13636
mp 913 13637 2198
subst 986 1 117 13638 5600
mp 1336 2198 2198
intro 13640
intro 13641
mp 1347 2198 13642
intro 13643
dne 13644
mp 913 13645 2198
subst 1113 117 1 13639 13646
mp 109 2198 13647
intro 13648
mp 2119 13631 13649
intro 13650
dne 13651
intro 13652
intro 13653
gen 13654
gen 13655
gen 13656
gen 13657
mp 1354 13427 13658
intro 13659
= 6069 5719
imp 13661 89
all 13662
imp 13663 89
imp 13664 89
all 13665
imp 13666 89
= 727 574
imp 13668 89
all 13669
imp 13670 89
imp 13223 1113
imp 13671 13672
imp 13667 13673
imp 13272 109
imp 1463 13675
imp 5797 13676
all 13677
spec 1230 132 2198
spec 13678 5 13679
spec 13674 1 13680
= 1314 2048
imp 13682 89
all 13683
imp 13684 89
imp 13685 89
all 13686
imp 13687 89
+ 257 1315
= 2047 13689
imp 13690 89
all 13691
imp 13692 89
imp 13693 89
all 13694
imp 13695 89
+ 574 5707
= 6069 13697
imp 13698 89
all 13699
imp 13700 89
imp 13701 89
all 13702
imp 13703 89
imp 5767 13667
imp 13704 13705
= 6088 5790
imp 13707 89
all 13708
imp 13709 89
imp 13710 89
all 13711
imp 13712 89
imp 5797 13713
imp 6095 13714
all 13715
spec 6006 5 6007
spec 13716 117 13717
spec 13706 1 13718
imp 13204 4616
= 13224 257
imp 13721 89
all 13722
imp 13723 89
imp 13724 89
imp 13223 13725
imp 13726 89
imp 3173 13727
imp 13728 89
imp 13720 13729
imp 13730 89
= 5706 13697
imp 13732 89
all 13733
imp 13734 89
imp 13735 89
all 13736
imp 13737 89
imp 13731 13738
spec 12956 132 12957
spec 13739 5 13740
mp 1299 13741 2198
mp 13696 13719 13742
+ 257 5705
= 13744 5719
imp 13745 89
all 13746
imp 13747 89
imp 13748 89
all 13749
imp 13750 89
imp 13751 5767
imp 6018 13752
= 6031 5790
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
all 13758
imp 13759 89
imp 5797 13760
imp 6038 13761
all 13762
spec 6006 117 6007
spec 13763 17 13764
spec 13753 1 13765
mp 1323 13766 2198
= 5744 1316
imp 13768 89
all 13769
imp 13770 89
imp 13771 89
all 13772
imp 13773 89
= 5752 5719
imp 13775 89
all 13776
imp 13777 89
imp 13778 89
all 13779
imp 13780 89
= 5706 6070
imp 13782 89
all 13783
imp 13784 89
imp 13785 89
all 13786
imp 13787 89
imp 13781 13788
+ 17 5778
= 13790 5969
imp 13791 89
all 13792
imp 13793 89
imp 13794 89
all 13795
imp 13796 89
imp 5797 13797
all 13798
spec 1091 132 2198
spec 13799 1 13800
spec 13789 17 13801
imp 13204 947
= 13224 132
imp 13804 89
all 13805
imp 13806 89
imp 13807 89
imp 13223 13808
imp 13809 89
imp 3173 13810
imp 13811 89
imp 13803 13812
imp 13813 89
= 5706 6011
imp 13815 89
all 13816
imp 13817 89
imp 13818 89
all 13819
imp 13820 89
imp 13814 13821
spec 13075 132 13076
spec 13822 1 13823
mp 1312 13824 2198
mp 13774 13802 13825
mp 12906 13767 13826
mp 13688 13743 13827
mp 2055 13681 13828
mp 1296 2198 2198
intro 13830
intro 13831
mp 1298 2198 13832
intro 13833
dne 13834
= 0 132
imp 13836 89
= 2 257
imp 13838 89
all 13839
imp 13840 89
spec 5268 132 5269
spec 102 132 2198
mp 13841 13842 13843
subst 196 0 132 2198 5274
mp 1281 2198 13845
intro 13846
mp 13837 13844 13847
mp 1287 13835 13848
mp 573 2198 2198
intro 13850
intro 13851
mp 1294 13849 13852
intro 13853
dne 13854
mp 573 13829 13855
mp 1309 2198 2198
intro 13857
intro 13858
mp 1311 2198 13859
intro 13860
dne 13861
mp 1287 13862 13848
mp 1106 2198 2198
intro 13864
intro 13865
mp 1307 13863 13866
intro 13867
dne 13868
mp 1106 13856 13869
mp 109 2198 13870
intro 13871
mp 1300 2198 2198
intro 13873
intro 13874
mp 1311 2198 13875
intro 13876
dne 13877
mp 1281 13878 2198
subst 986 1 17 13879 5600
+ 257 1264
+ 132 48
= 13881 13882
imp 13883 89
all 13884
imp 13885 89
imp 13886 89
all 13887
imp 13888 89
imp 13889 1898
imp 1898 13889
imp 13891 89
imp 13890 13892
+ 574 1264
= 13894 1266
imp 13895 89
all 13896
imp 13897 89
imp 13898 89
all 13899
imp 13900 89
imp 13901 7462
imp 7462 13901
imp 13903 89
imp 13902 13904
imp 13905 89
spec 1279 117 2198
spec 13906 17 13907
mp 13890 2198 2198
intro 13909
intro 13910
mp 13893 13908 13911
intro 13912
dne 13913
+ 574 69
+ 257 70
= 13915 13916
imp 13917 89
all 13918
imp 13919 89
imp 13920 89
all 13921
imp 13922 89
subst 13923 132 0 2198 2198
mp 13889 13914 13924
subst 7462 17 1 13880 13925
mp 1283 2198 2198
intro 13927
intro 13928
mp 1298 2198 13929
intro 13930
dne 13931
mp 1281 13932 2198
subst 1113 117 1 13926 13933
mp 109 2198 13934
intro 13935
mp 5185 13872 13936
intro 13937
dne 13938
intro 13939
mp 1324 2198 13940
= 2047 1316
imp 13942 89
all 13943
imp 13944 89
imp 13945 89
all 13946
imp 13947 89
= 1314 12892
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
all 13953
imp 13954 89
= 5760 13237
imp 13956 89
all 13957
imp 13958 89
imp 13959 89
all 13960
imp 13961 89
imp 13667 5767
imp 13962 13963
spec 13763 5 13764
spec 13964 17 13965
= 5706 13237
imp 13967 89
all 13968
imp 13969 89
imp 13970 89
all 13971
imp 13972 89
imp 13667 13973
spec 13799 5 13800
spec 13974 117 13975
mp 13696 13976 13742
mp 13955 13966 13977
subst 13821 1 5 7737 13825
mp 13948 13978 13979
intro 13980
mp 1325 13941 13981
intro 13982
intro 13983
intro 13984
gen 13985
gen 13986
gen 13987
gen 13988
gen 13989
mp 1335 13660 13990
intro 13991
* 0 17
+ 132 13993
= 13994 1
= 1265 1
= 1265 118
spec 49 1 2198
refl 1266
law 13999
subst 13997 48 0 13998 14000
subst 13996 4340 17 4346 14001
subst 13995 1266 17 14002 2198
= 1 13994
= 13994 133
spec 49 5 2198
refl 1265
law 14007
subst 14005 1264 0 14006 14008
subst 13995 4342 117 9556 14009
subst 14004 1265 117 14010 14008
subst 7462 1265 17 14003 14011
mp 1898 2198 14012
intro 14013
gen 14014
mp 1269 2198 14015
intro 14016
dne 14017
mp 37 2198 14018
intro 14019
gen 14020
mp 1272 2198 14021
intro 14022
dne 14023
intro 14024
mp 1274 2198 14025
+ 132 1264
= 14027 1266
imp 14028 89
all 14029
imp 14030 89
imp 14031 89
all 14032
imp 14033 89
+ 17 1264
= 14035 1266
imp 14036 89
all 14037
imp 14038 89
imp 14039 89
all 14040
imp 14041 89
spec 1262 0 2198
spec 14042 5 14043
subst 14034 5 1 2198 14044
intro 14045
mp 1275 14026 14046
intro 14047
gen 14048
gen 14049
mp 1280 13992 14050
intro 14051
+ 5 7021
+ 5 70
= 14053 14054
imp 14055 89
all 14056
imp 14057 89
spec 1259 0 2198
+ 1 5222
= 14060 14060
spec 14056 0 2198
refl 14060
law 14063
mp 14061 14062 14064
intro 14065
mp 14058 14059 14066
intro 14067
gen 14068
gen 14069
mp 1263 14052 14070
intro 14071
= 13744 13237
imp 14073 89
all 14074
imp 14075 89
imp 14076 89
all 14077
+ 257 5780
= 6031 14079
imp 14080 89
all 14081
imp 14082 89
imp 14083 89
all 14084
imp 14085 89
+ 752 5810
+ 574 5812
= 14087 14088
imp 14089 89
all 14090
imp 14091 89
imp 14092 89
all 14093
imp 14094 89
* 752 138
+ 581 14096
= 14097 14079
imp 14098 89
all 14099
imp 14100 89
spec 14093 140 2198
* 581 140
+ 574 14103
* 581 25
+ 132 14105
= 14104 14106
spec 14099 25 2198
= 14097 1
+ 574 8394
+ 14110 5705
+ 581 3713
* 752 17
+ 14112 14113
= 14114 1
+ 257 6039
+ 14116 5705
+ 574 8435
+ 14118 14113
= 14119 1
+ 13744 6039
+ 574 14113
+ 14122 8435
= 14123 1
+ 13237 6039
+ 6088 8435
= 14126 1
+ 6515 132
+ 8831 14128
* 752 140
+ 257 14130
= 1 14131
= 14131 1
+ 8831 6515
+ 132 14134
+ 1555 4827
+ 257 14136
= 14137 1
+ 132 6515
+ 8831 14139
+ 257 4827
+ 1555 14141
+ 1555 1
= 14142 14143
spec 4295 6515 4296
refl 14140
law 14146
subst 14144 14139 14128 14145 14147
+ 257 14143
+ 1555 2483
= 14149 14150
spec 9008 8831 9009
spec 14151 6515 14152
subst 14138 14140 14129 14148 14153
= 14131 2483
= 14130 1
* 581 42
* 752 1216
= 14158 1
+ 5707 6039
+ 5778 8435
= 14161 1
+ 8831 6039
+ 1555 8435
= 14164 14143
* 1 752
= 5780 14166
spec 66 581 2198
spec 14167 17 14168
refl 14163
law 14170
subst 14165 6039 6515 14169 14171
+ 1 8435
= 14161 14173
spec 14167 1 14168
refl 14160
law 14176
subst 14174 5707 8831 14175 14177
subst 14162 14163 14134 14172 14178
* 752 8
+ 5778 5780
= 14180 14181
* 785 8
+ 5810 5812
= 14183 14184
all 14185
spec 74 581 2198
spec 14186 1 14187
spec 14182 17 14188
subst 14159 14160 14134 14179 14189
= 14130 5780
spec 4336 1 4337
refl 14105
law 14193
subst 14191 25 42 14192 14194
subst 14156 14157 14134 14190 14195
refl 14106
law 14197
subst 14155 14105 14134 14196 14198
subst 14133 14135 14129 14154 14199
subst 14132 14106 14129 14200 14198
+ 8831 132
+ 14202 6515
+ 1555 257
+ 14204 4827
= 14205 1
+ 14204 1
= 14207 14150
* 17 785
+ 14209 5
+ 14210 1
+ 14209 8
= 14211 14212
all 14213
spec 23 8831 2198
spec 14214 132 14215
spec 14208 6515 14216
subst 14206 14140 14129 14148 14217
+ 14202 6039
+ 14204 8435
= 14220 14207
refl 14219
law 14222
subst 14221 6039 6515 14169 14223
= 14126 14173
= 6088 1
+ 132 8831
spec 4295 8831 4296
= 6088 2483
refl 13237
law 14230
subst 14229 5707 8831 14175 14231
subst 14226 14227 14202 14228 14232
refl 14125
law 14234
subst 14225 13237 14202 14233 14235
subst 14127 14219 14203 14224 14236
subst 14127 14203 14129 14218 14237
subst 14127 14129 14106 14201 14238
= 14123 14173
refl 14121
law 14241
subst 14240 13744 13237 2198 14242
subst 14124 14125 14106 14239 14243
+ 6515 257
+ 820 14245
= 1 14123
+ 820 257
+ 14248 6515
* 17 752
+ 14250 574
+ 14251 4827
= 14252 1
+ 257 6515
+ 820 14254
+ 574 4827
+ 14250 14256
+ 14250 1
= 14257 14258
+ 1 574
= 2536 14260
spec 15 257 2198
spec 14261 6515 14262
refl 14255
law 14264
subst 14259 14254 14245 14263 14265
+ 14251 1
+ 14250 2536
= 14267 14268
+ 4876 5
+ 14270 1
+ 4876 8
= 14271 14272
all 14273
spec 23 820 2198
spec 14274 257 14275
spec 14269 6515 14276
subst 14253 14255 14246 14266 14277
+ 14248 6039
+ 14251 8435
= 14280 14267
refl 14279
law 14282
subst 14281 6039 6515 14169 14283
= 14122 1
+ 257 820
spec 14261 820 14262
= 14122 2536
spec 14167 5 14168
refl 13744
law 14290
subst 14288 5705 820 14289 14291
subst 14285 14286 14248 14287 14292
subst 14240 13744 14248 14293 14242
subst 14124 14279 14249 14284 14294
subst 14124 14249 14246 14278 14295
subst 14247 14121 14246 14296 14242
+ 14245 820
+ 4827 574
+ 14299 14250
= 14300 1
+ 6515 14248
+ 4827 14258
+ 4827 1
+ 14250 14304
= 14303 14305
* 132 785
+ 14307 8
+ 14307 1
+ 5 14309
= 14308 14310
all 14311
spec 34 6515 2198
spec 14312 820 14313
spec 14306 257 14314
+ 6515 14286
+ 574 14250
+ 4827 14317
= 14318 14304
refl 14316
law 14320
subst 14319 14286 14248 14287 14321
+ 14299 1
+ 4827 2536
= 14323 14324
+ 14307 5
+ 14326 1
= 14327 14308
all 14328
spec 23 6515 2198
spec 14329 257 14330
spec 14325 820 14331
subst 14301 14316 14302 14322 14332
subst 14301 14302 14246 14315 14333
+ 14245 5705
+ 14299 14113
= 14336 14323
refl 14335
law 14338
subst 14337 5705 820 14289 14339
+ 1 14113
= 14119 14341
= 14118 1
= 14118 2536
refl 14116
law 14345
subst 14344 6039 6515 14169 14346
subst 14343 14254 14245 14263 14347
refl 14117
law 14349
subst 14342 14116 14245 14348 14350
subst 14120 14335 14298 14340 14351
subst 14120 14298 14246 14334 14352
subst 14120 14246 14121 14297 14353
subst 14120 14121 14106 14244 14354
= 14114 14341
refl 14111
law 14357
subst 14356 14110 14116 2198 14358
subst 14115 14117 14106 14355 14359
+ 4443 574
+ 820 14361
= 1 14114
+ 14361 820
+ 4587 581
+ 14365 14250
= 14366 1
+ 820 574
+ 4443 14368
+ 4587 14258
+ 4587 1
+ 14250 14371
= 14370 14372
* 257 785
+ 14374 8
+ 14374 1
+ 5 14376
= 14375 14377
all 14378
spec 34 4443 2198
spec 14379 820 14380
spec 14373 574 14381
+ 574 820
+ 4443 14383
+ 581 14250
+ 4587 14385
= 14386 14371
+ 1 581
= 2553 14388
spec 15 574 2198
spec 14389 820 14390
refl 14384
law 14392
subst 14387 14383 14368 14391 14393
+ 14365 1
+ 4587 2553
= 14395 14396
+ 14374 5
+ 14398 1
= 14399 14375
all 14400
spec 23 4443 2198
spec 14401 574 14402
spec 14397 820 14403
subst 14367 14384 14369 14394 14404
subst 14367 14369 14362 14382 14405
+ 14361 5705
+ 14365 14113
= 14408 14395
refl 14407
law 14410
subst 14409 5705 820 14289 14411
= 14112 1
+ 574 4443
spec 14389 4443 14390
= 14112 2553
spec 14167 117 14168
refl 14110
law 14418
subst 14416 8394 4443 14417 14419
subst 14413 14414 14361 14415 14420
subst 14356 14110 14361 14421 14358
subst 14115 14407 14364 14412 14422
subst 14115 14364 14362 14406 14423
subst 14363 14111 14362 14424 14358
+ 820 4443
+ 574 14426
+ 14250 4587
+ 581 14428
= 14429 1
+ 820 14414
+ 581 4587
+ 14250 14432
= 14433 14258
refl 14431
law 14435
subst 14434 14414 14361 14415 14436
+ 581 14258
+ 14250 2553
= 14438 14439
+ 752 8
+ 5 3013
= 14441 14442
all 14443
spec 34 574 2198
spec 14444 820 14445
spec 14440 4443 14446
subst 14430 14431 14362 14437 14447
= 14097 2553
= 14096 1
* 581 1216
* 752 1154
= 14452 1
+ 5705 8394
+ 14113 3713
= 14455 1
+ 820 8394
+ 14250 3713
= 14458 14258
refl 14457
law 14460
subst 14459 8394 4443 14417 14461
+ 1 3713
= 14455 14463
refl 14454
law 14465
subst 14464 5705 820 14289 14466
subst 14456 14457 14426 14462 14467
* 752 25
+ 14113 5780
= 14469 14470
spec 14186 5 14187
spec 14471 117 14472
subst 14453 14454 14426 14468 14473
= 14096 5780
spec 6305 5 6306
refl 14103
law 14477
subst 14475 140 1216 14476 14478
subst 14450 14451 14426 14474 14479
refl 14104
law 14481
subst 14449 14103 14426 14480 14482
subst 14109 14427 14362 14448 14483
subst 14109 14362 14111 14425 14484
subst 14109 14111 14106 14360 14485
mp 14107 14108 14486
intro 14487
mp 14101 14102 14488
intro 14489
mp 14095 2198 14490
intro 14491
gen 14492
mp 14075 2198 14493
intro 14494
dne 14495
mp 14086 2198 14496
intro 14497
gen 14498
mp 14078 2198 14499
intro 14500
dne 14501
mp 13962 2198 14502
intro 14503
gen 14504
mp 1171 2198 14505
intro 14506
dne 14507
mp 13955 2198 14508
intro 14509
gen 14510
mp 1174 2198 14511
intro 14512
dne 14513
intro 14514
intro 14515
gen 14516
gen 14517
gen 14518
gen 14519
mp 1253 14072 14520
intro 14521
spec 3841 1 3842
+ 5 132
= 727 14524
imp 14525 89
all 14526
imp 14527 89
imp 14528 126
imp 1247 14529
+ 5 257
= 174 14531
imp 14532 89
all 14533
imp 14534 89
imp 14535 113
imp 2055 14536
all 14537
spec 1224 17 2198
spec 14538 5 14539
spec 14530 1 14540
mp 1079 14541 2198
= 118 1216
imp 14543 89
all 14544
imp 14545 89
imp 697 3856
imp 7470 14547
spec 7626 17 7627
spec 14548 42 14549
mp 802 14550 2198
spec 14544 1 2198
mp 4645 14552 14192
intro 14553
mp 14546 14551 14554
mp 1220 14542 14555
mp 113 14523 14556
= 7 1157
imp 14558 89
all 14559
imp 14560 89
= 174 14524
imp 14562 89
all 14563
imp 14564 89
imp 14565 113
imp 1240 14566
spec 14538 1 14539
spec 14567 5 14568
+ 132 1158
= 2080 14570
imp 14571 89
all 14572
imp 14573 89
imp 14574 89
all 14575
imp 14576 89
imp 1247 14577
= 5744 12892
imp 14579 89
all 14580
imp 14581 89
imp 14582 89
all 14583
imp 14584 89
imp 2055 14585
all 14586
spec 1091 17 2198
spec 14587 5 14588
spec 14578 1 14589
mp 1079 14590 2198
mp 1088 14569 14591
= 118 1157
imp 14593 89
all 14594
imp 14595 89
imp 697 191
imp 12858 14597
+ 5 17
spec 7489 17 7490
spec 14598 14599 14600
mp 485 14601 2198
= 18 14599
spec 14594 5 2198
spec 4336 5 4337
mp 14603 14604 14605
intro 14606
mp 14596 14602 14607
mp 14561 14592 14608
mp 209 14557 14609
intro 14610
intro 14611
intro 14612
gen 14613
gen 14614
gen 14615
mp 1231 14522 14616
intro 14617
+ 1216 1
= 14619 17
imp 14620 89
all 14621
imp 14622 89
= 727 1154
imp 14624 89
all 14625
imp 14626 89
+ 1154 1
= 14628 5
imp 14629 89
all 14630
imp 14631 89
imp 14632 3856
imp 14627 14633
spec 7626 42 7627
spec 14634 5 14635
mp 1220 14636 2198
imp 191 14632
imp 1240 14638
+ 17 257
+ 14640 1
= 14641 5
imp 14642 89
all 14643
imp 14644 89
imp 191 14645
imp 2055 14646
all 14647
spec 1214 17 2198
spec 14648 1 14649
spec 14639 5 14650
mp 1088 14651 14591
imp 350 485
spec 621 5 2198
spec 14653 1 14654
mp 205 14655 2198
mp 441 14652 14656
mp 14623 14637 14657
mp 7618 7619 14658
intro 14659
dne 14660
intro 14661
intro 14662
gen 14663
gen 14664
gen 14665
mp 1225 14618 14666
intro 14667
= 25 173
imp 14669 89
all 14670
imp 14671 89
= 118 361
imp 14673 89
all 14674
imp 14675 89
imp 3856 126
imp 14676 14677
= 133 17
imp 14679 89
all 14680
imp 14681 89
imp 113 697
imp 14682 14683
all 14684
spec 130 5 2198
spec 14685 6 14686
spec 14678 1 14687
spec 107 5 2198
mp 14672 14688 14689
mp 191 14690 2198
= 6722 17
imp 14692 89
all 14693
imp 14694 89
= 164 17
imp 14696 89
all 14697
imp 14698 89
= 6722 140
imp 14700 89
all 14701
imp 14702 89
+ 132 257
+ 14704 1
= 14705 138
imp 14706 89
all 14707
imp 14708 89
= 139 5
imp 14710 89
all 14711
imp 14712 89
= 14705 5
imp 14714 89
all 14715
imp 14716 89
imp 14713 14717
imp 14709 14718
+ 257 574
+ 14720 1
= 14721 17
imp 14722 89
all 14723
imp 14724 89
= 14721 5
imp 14726 89
all 14727
imp 14728 89
imp 113 14729
imp 14725 14730
all 14731
spec 130 1157 2198
spec 14732 25 14733
spec 14719 5 14734
= 14705 6725
imp 14736 89
all 14737
imp 14738 89
imp 7461 14739
imp 10003 14740
+ 4379 1
= 14742 537
imp 14743 89
all 14744
imp 14745 89
imp 113 14746
imp 2635 14747
all 14748
= 2536 117
imp 14750 89
all 14751
imp 14752 89
+ 4399 1
= 14754 140
imp 14755 89
all 14756
imp 14757 89
imp 113 14758
imp 14753 14759
all 14760
all 14761
spec 149 17 2198
spec 14762 17 14763
spec 14749 117 14764
spec 14741 1 14765
spec 97 17 2198
mp 10171 14766 14767
imp 197 7461
imp 8219 14769
spec 1152 117 2198
spec 14770 1 14771
+ 138 1158
= 1167 14773
imp 14774 89
all 14775
imp 14776 89
imp 14777 89
all 14778
imp 14779 89
imp 14780 13323
imp 13323 14780
imp 14782 89
imp 14781 14783
+ 4379 1315
= 1314 14785
imp 14786 89
all 14787
imp 14788 89
imp 14789 89
all 14790
imp 14791 89
imp 14792 8219
imp 8219 14792
imp 14794 89
imp 14793 14795
imp 14796 89
+ 1189 5707
= 5752 14798
imp 14799 89
all 14800
imp 14801 89
imp 14802 89
all 14803
imp 14804 89
= 1315 5
imp 14806 89
all 14807
imp 14808 89
imp 14805 14809
imp 14809 14805
imp 14811 89
imp 14810 14812
imp 14813 89
all 14814
spec 1204 117 2198
spec 14815 17 14816
spec 14797 1 14817
mp 14781 2198 2198
intro 14819
intro 14820
mp 14784 14818 14821
intro 14822
dne 14823
= 1 140
refl 25
law 14826
subst 14825 25 5 2198 14827
subst 13688 5 25 14828 2198
mp 14780 14824 14829
mp 13323 14772 14830
mp 197 14831 2198
mp 697 14768 14832
mp 14703 14735 14833
= 140 1
imp 14835 14713
spec 115 25 2198
spec 14836 5 14837
mp 110 14838 2198
mp 14699 14834 14839
intro 14840
imp 4519 89
imp 7475 14842
spec 194 17 2198
spec 14843 5 14844
mp 7486 14845 2198
= 4342 1
= 4342 118
subst 14848 0 1 8194 8777
subst 14847 25 5 2198 14849
subst 4519 4340 5 14850 8778
mp 37 14846 14851
intro 14852
mp 197 14841 14853
mp 14695 2198 14854
intro 14855
gen 14856
mp 112 14691 14857
intro 14858
dne 14859
intro 14860
intro 14861
gen 14862
gen 14863
gen 14864
mp 1215 14668 14865
intro 14866
imp 13330 13323
spec 1067 17 2198
spec 14868 1 14869
+ 1189 1069
+ 4342 1071
= 14871 14872
imp 14873 89
all 14874
imp 14875 89
imp 14876 89
all 14877
imp 14878 89
+ 1157 1155
+ 4340 1158
= 14880 14881
imp 14882 89
all 14883
imp 14884 89
imp 14885 89
all 14886
imp 14887 89
= 1232 13147
imp 14889 89
all 14890
imp 14891 89
imp 14892 89
all 14893
imp 14894 89
imp 14888 14895
+ 1154 1313
+ 1157 1315
= 14897 14898
imp 14899 89
all 14900
imp 14901 89
imp 14902 89
all 14903
imp 14904 89
imp 14905 12899
all 14906
+ 1154 5705
+ 1157 5707
= 14908 14909
imp 14910 89
all 14911
imp 14912 89
imp 14913 89
all 14914
imp 14915 89
imp 14916 6077
all 14917
all 14918
spec 1179 17 2198
spec 14919 1 14920
spec 14907 0 14921
spec 14896 5 14922
+ 6663 1155
= 14924 1233
imp 14925 89
all 14926
imp 14927 89
imp 14928 89
all 14929
imp 14930 89
= 1 4340
refl 5413
law 14933
subst 14932 5413 5 7811 14934
refl 8
law 14936
spec 14578 8 14589
mp 1197 14938 2198
subst 14577 8 8 14937 14939
subst 14931 5 5413 14935 14940
mp 14879 14923 14941
mp 13021 14870 14942
intro 14943
mp 1198 2198 14944
= 14871 1081
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
all 14950
imp 14951 89
+ 6663 1158
= 2080 14953
imp 14954 89
all 14955
imp 14956 89
imp 14957 89
all 14958
imp 14959 89
imp 14931 14960
spec 14587 8 14588
spec 14961 5 14962
+ 4299 1158
= 2080 14964
imp 14965 89
all 14966
imp 14967 89
imp 14968 89
all 14969
imp 14970 89
imp 14895 14888
imp 12899 14905
all 14973
imp 6077 14916
all 14975
all 14976
spec 1184 17 2198
spec 14977 1 14978
spec 14974 0 14979
spec 14972 5 14980
spec 13331 1 13332
mp 1042 14982 2198
mp 13021 14981 14983
subst 14971 8 8 14937 14984
subst 14931 5413 5 7811 14985
mp 14952 14963 14986
intro 14987
mp 1199 14945 14988
intro 14989
gen 14990
gen 14991
gen 14992
mp 1205 14867 14993
intro 14994
= 1070 13014
imp 14996 89
all 14997
imp 14998 89
imp 14999 89
all 15000
imp 15001 89
+ 17 7022
= 15003 1054
imp 15004 89
all 15005
imp 15006 89
spec 15000 0 2198
= 14053 2110
spec 15005 1 2198
= 15003 1
= 153 1
+ 0 153
= 1 15013
= 15013 1
+ 0 4695
spec 3 4695 2198
= 15013 2
refl 2110
law 15019
subst 15018 70 4695 6239 15020
subst 15015 15016 4695 15017 15021
subst 15014 2110 4695 15022 15020
subst 15012 4695 2110 15023 6239
= 1 153
refl 70
law 15026
subst 15025 70 5 2198 15027
subst 1113 70 2110 15024 15028
= 15003 25
refl 14053
law 15031
subst 15030 7021 0 7025 15032
subst 15011 5413 5 7811 15033
subst 15011 5 2110 15029 15034
mp 15009 15010 15035
intro 15036
mp 15007 15008 15037
intro 15038
mp 15002 2198 15039
intro 15040
gen 15041
mp 1064 2198 15042
intro 15043
dne 15044
intro 15045
gen 15046
gen 15047
mp 1188 14995 15048
intro 15049
+ 6806 1313
+ 6701 1315
= 15051 15052
imp 15053 89
all 15054
imp 15055 89
imp 15056 89
all 15057
imp 15058 89
+ 132 574
+ 15060 5705
+ 14704 5707
= 15061 15062
imp 15063 89
all 15064
imp 15065 89
imp 15066 89
all 15067
imp 15068 89
= 6829 15052
imp 15070 89
all 15071
imp 15072 89
spec 15067 5 2198
spec 15071 1 2198
= 6829 1
+ 17 1167
+ 117 6171
= 15078 1
+ 17 1168
+ 117 6175
= 15081 1
= 1 6734
= 6734 1
subst 15084 6700 6696 6733 6738
subst 15083 1159 6696 15085 6737
= 15081 118
refl 15080
law 15088
subst 15087 1168 6249 6312 15089
subst 15082 6704 6696 6714 15090
subst 15082 6696 1159 15086 15091
= 15078 118
refl 15077
law 15094
subst 15093 1167 1168 2198 15095
subst 15079 15080 1159 15092 15096
= 1 15078
subst 15093 1167 6326 6382 15095
subst 15079 6809 6779 6814 15099
subst 15098 15077 6779 15100 15095
subst 15076 6805 6779 6828 6833
subst 15076 6779 15077 15101 15102
subst 15076 15077 1159 15097 15103
mp 1160 15075 15104
intro 15105
mp 15073 15074 15106
intro 15107
mp 15069 2198 15108
intro 15109
gen 15110
mp 1171 2198 15111
intro 15112
dne 15113
mp 15059 2198 15114
intro 15115
gen 15116
mp 1174 2198 15117
intro 15118
dne 15119
intro 15120
gen 15121
gen 15122
gen 15123
gen 15124
mp 1185 15050 15125
intro 15126
= 6171 1316
imp 15128 89
all 15129
imp 15130 89
spec 6016 5 2198
spec 15129 1 2198
= 15077 15080
+ 1 6171
+ 1 6175
= 15135 15136
= 6171 6175
imp 15137 15138
+ 1 14110
= 15140 13
= 14110 5
imp 15141 15142
all 15143
spec 46 1167 2198
spec 15144 1168 15145
spec 15139 17 15146
= 1 15081
subst 15148 15080 6696 15091 15089
subst 15084 6696 15080 15149 15085
subst 15076 1159 15080 15150 2198
= 1 6829
subst 15152 1156 6779 15102 6832
subst 15079 6779 1156 15153 15100
subst 15079 1156 15080 15151 15154
mp 15134 15147 15155
mp 1169 15133 15156
intro 15157
mp 15131 15132 15158
intro 15159
mp 6018 2198 15160
intro 15161
gen 15162
mp 1162 2198 15163
intro 15164
dne 15165
mp 1323 2198 15166
intro 15167
gen 15168
mp 1165 2198 15169
intro 15170
dne 15171
intro 15172
gen 15173
gen 15174
gen 15175
gen 15176
mp 1180 15127 15177
intro 15178
+ 153 1
= 15180 17
imp 15181 89
all 15182
imp 15183 89
= 118 153
imp 15185 89
all 15186
imp 15187 89
= 133 151
imp 15189 89
all 15190
imp 15191 89
= 152 5
imp 15193 89
all 15194
imp 15195 89
imp 15196 697
imp 15192 15197
= 2483 17
imp 15199 89
all 15200
imp 15201 89
imp 113 7461
imp 15202 15203
all 15204
spec 130 17 2198
spec 15205 70 15206
spec 15198 5 15207
= 133 1069
imp 15209 89
all 15210
imp 15211 89
imp 307 15212
spec 337 17 2198
spec 15213 1 15214
mp 307 15215 5278
mp 15188 15208 15216
imp 15012 15196
spec 115 70 2198
spec 15218 5 15219
mp 1062 15220 2198
mp 15184 15217 15221
intro 15222
= 153 316
subst 15224 1 0 2198 15027
subst 15012 7021 0 7025 15225
subst 1113 70 0 15226 15028
mp 914 2198 15227
intro 15228
mp 197 15223 15229
mp 122 2198 15230
intro 15231
gen 15232
mp 1064 2198 15233
intro 15234
dne 15235
intro 15236
intro 15237
gen 15238
gen 15239
mp 1153 15179 15240
intro 15241
= 15180 132
imp 15243 89
imp 919 15244
imp 15245 89
imp 15246 89
all 15247
imp 15248 89
imp 555 15249
imp 15250 89
imp 13085 15251
imp 15252 89
imp 15253 89
all 15254
imp 12164 89
imp 485 15256
imp 15257 89
imp 15258 89
all 15259
imp 15260 89
imp 303 15261
imp 15262 89
imp 937 15263
imp 15264 89
imp 15265 89
all 15266
imp 15267 89
spec 945 17 2198
spec 15268 5 15269
= 1070 13045
imp 15271 89
all 15272
imp 15273 89
imp 15274 89
all 15275
imp 15276 89
spec 15275 1 2198
+ 117 7021
= 14054 15279
spec 1140 0 2198
= 1053 1
+ 153 17
= 15283 1
+ 132 7022
= 1 15285
= 15285 1
= 15285 133
refl 15279
law 15289
subst 15288 7021 0 7025 15290
subst 15287 4342 117 9556 15291
subst 15286 15279 117 15292 15290
= 152 257
imp 15294 89
imp 1106 15295
imp 15296 89
imp 15297 89
all 15298
imp 15299 89
imp 422 15300
imp 15301 89
imp 13379 15302
imp 15303 89
imp 3895 4616
= 13105 257
imp 15306 89
all 15307
imp 15308 89
imp 15309 89
imp 919 15310
imp 15311 89
imp 422 15312
imp 15313 89
imp 15305 15314
imp 15315 89
imp 15316 15243
imp 15304 15317
imp 1281 914
= 7832 574
imp 15320 89
imp 13223 15321
imp 15322 89
imp 15323 89
all 15324
imp 15325 89
imp 1287 15326
imp 15327 89
imp 15319 15328
imp 15329 89
imp 1281 12151
= 1301 574
imp 15332 89
all 15333
imp 15334 89
imp 15335 89
imp 1106 15336
imp 15337 89
imp 1287 15338
imp 15339 89
imp 15331 15340
imp 15341 89
imp 15342 1108
imp 15330 15343
all 15344
= 920 581
imp 15346 89
imp 919 15347
imp 15348 89
imp 15349 89
all 15350
imp 15351 89
imp 555 15352
imp 15353 89
imp 915 15354
imp 15355 89
= 1 574
imp 913 15357
= 949 581
imp 15359 89
all 15360
imp 15361 89
imp 15362 89
imp 485 15363
imp 15364 89
imp 555 15365
imp 15366 89
imp 15358 15367
imp 15368 89
= 899 574
imp 15369 15370
imp 15356 15371
all 15372
all 15373
spec 1136 117 2198
spec 15374 17 15375
spec 15345 1 15376
spec 15318 5 15377
mp 15253 15378 2198
mp 1348 15379 2198
subst 15284 117 15279 15293 15380
+ 4695 5
= 1 15283
= 15283 42
refl 968
law 15385
subst 15384 70 4695 6239 15386
subst 15383 968 15382 15387 15386
+ 5 4695
spec 4645 4695 4646
= 1053 25
refl 14054
law 15392
subst 15391 70 4695 6239 15393
subst 15282 15389 15382 15390 15394
subst 15282 15382 968 15388 15395
subst 15282 968 15279 15381 15396
mp 15280 15281 15397
intro 15398
mp 1142 15278 15399
intro 15400
mp 15277 2198 15401
intro 15402
gen 15403
mp 15255 15270 15404
intro 15405
dne 15406
intro 15407
gen 15408
gen 15409
gen 15410
mp 1149 15242 15411
intro 15412
imp 3895 913
= 9869 257
imp 15415 89
imp 1106 15416
imp 15417 89
imp 15418 89
all 15419
imp 15420 89
imp 422 15421
imp 15422 89
imp 15414 15423
imp 15424 89
imp 15316 924
imp 15425 15426
imp 422 15427
imp 15342 1111
imp 15330 15429
imp 1287 15430
all 15431
imp 15370 89
imp 485 15433
imp 15434 89
imp 15369 15435
imp 15356 15436
imp 555 15437
all 15438
all 15439
spec 1130 117 2198
spec 15440 17 15441
spec 15432 5 15442
spec 15428 1 15443
mp 555 15444 10049
mp 931 15445 2198
mp 960 15446 2198
mp 900 2198 2198
intro 15448
intro 15449
mp 902 15447 15450
intro 15451
dne 15452
mp 900 2198 15453
intro 15454
= 507 1
= 507 13
= 411 1
= 411 4695
refl 69
law 15460
subst 15459 17 0 2198 15461
subst 15458 1264 0 14006 15462
refl 899
law 15464
subst 15457 69 0 15463 15465
subst 15456 2 1 5240 15466
subst 15456 1 117 13638 15467
mp 900 2198 15468
intro 15469
mp 2119 15455 15470
intro 15471
dne 15472
intro 15473
intro 15474
gen 15475
gen 15476
gen 15477
gen 15478
mp 1137 15413 15479
intro 15480
mp 928 2198 2198
intro 15482
intro 15483
mp 930 2198 15484
intro 15485
dne 15486
mp 555 15487 2198
= 507 132
imp 15489 89
imp 12858 15490
imp 15491 89
= 9874 574
imp 15493 89
imp 13223 15494
imp 15495 89
= 5 17
imp 15497 89
imp 4519 15498
+ 1097 5
= 15500 257
imp 15501 89
imp 573 15502
imp 15503 89
+ 5941 17
= 15505 574
imp 15506 89
imp 13671 15507
imp 15508 89
imp 13455 13497
imp 15509 15510
= 624 581
imp 15512 89
all 15513
imp 15514 89
+ 9831 117
= 15516 581
imp 15517 89
imp 15515 15518
imp 15519 89
imp 2766 14842
imp 15521 89
imp 13474 15522
imp 15520 15523
all 15524
= 9904 752
imp 15526 89
imp 11104 15527
imp 15528 89
= 574 5
imp 15530 1114
imp 15531 89
imp 13494 15532
imp 15529 15533
all 15534
all 15535
spec 13524 117 13540
spec 15536 5 15537
spec 15525 1 15538
spec 15511 17 15539
mp 15504 15540 2198
mp 13438 15541 2198
mp 15497 2198 2198
intro 15543
intro 15544
mp 15499 15542 15545
intro 15546
dne 15547
subst 15496 5 17 15548 2198
intro 15549
mp 13438 15550 13556
mp 1102 2198 15551
intro 15552
gen 15553
mp 13432 2198 15554
intro 15555
dne 15556
intro 15557
mp 13433 15558 13570
intro 15559
mp 12858 15560 13578
intro 15561
mp 422 13591 2198
mp 13436 15562 15563
intro 15564
mp 921 2198 2198
intro 15566
intro 15567
mp 923 2198 15568
intro 15569
dne 15570
mp 921 15565 15571
intro 15572
mp 919 2198 2198
intro 15574
intro 15575
mp 923 2198 15576
intro 15577
dne 15578
mp 919 15573 15579
intro 15580
mp 924 15581 2198
mp 15492 2198 15582
intro 15583
gen 15584
mp 926 15488 15585
intro 15586
dne 15587
intro 15588
intro 15589
intro 15590
gen 15591
gen 15592
gen 15593
gen 15594
mp 1131 15481 15595
intro 15596
= 257 198
imp 15598 89
all 15599
spec 400 132 2198
spec 12979 132 12980
mp 12973 15602 12985
intro 13554
intro 15604
mp 1101 2198 15605
intro 15606
dne 15607
mp 1096 15603 15608
mp 1287 15601 15609
= 132 17
imp 1112 89
imp 15611 15612
imp 15613 89
= 624 6
imp 15615 89
all 15616
imp 15617 89
* 198 132
+ 15619 117
= 15620 574
imp 15621 89
imp 15618 15622
imp 15623 89
* 198 17
+ 15625 5
= 15626 574
imp 15627 89
imp 178 15628
imp 15629 89
= 118 257
imp 15631 89
all 15632
imp 15633 89
= 2483 117
imp 15635 89
all 15636
imp 15637 89
imp 2290 2595
imp 2550 15639
spec 219 132 2198
spec 15640 17 15641
= 727 173
imp 15643 89
all 15644
imp 15645 89
* 6 117
+ 15647 17
= 15648 581
+ 58 132
= 15650 581
imp 15651 426
imp 15649 15652
imp 15646 15653
= 624 361
imp 15655 89
all 15656
imp 15657 89
+ 2096 117
= 15659 752
+ 2098 257
= 15661 752
imp 15662 209
imp 15660 15663
imp 15658 15664
all 15665
= 2157 623
imp 15667 89
all 15668
imp 15669 89
+ 2158 132
= 15671 785
= 649 785
imp 15673 209
imp 15672 15674
imp 15670 15675
all 15676
all 15677
= 631 2450
= 634 2450
imp 15680 209
imp 15679 15681
imp 629 15682
all 15683
all 15684
all 15685
= 631 2323
= 634 2323
imp 15688 209
imp 15687 15689
imp 629 15690
all 15691
all 15692
all 15693
all 15694
spec 643 574 2198
spec 15695 1 15696
spec 15686 5 15697
spec 15678 117 15698
spec 15666 17 15699
spec 15654 132 15700
mp 178 15701 2198
mp 15627 15702 2198
mp 15621 15703 2198
mp 15638 15642 15704
= 2157 173
imp 15706 89
all 15707
imp 15708 89
* 6 257
+ 15710 132
= 15711 581
+ 58 17
= 15713 581
imp 15714 2290
imp 15712 15715
imp 15709 15716
= 2220 361
imp 15718 89
all 15719
imp 15720 89
+ 2096 257
= 15722 752
+ 2098 117
= 15724 752
imp 15725 209
imp 15723 15726
imp 15721 15727
all 15728
= 2256 623
imp 15730 89
all 15731
imp 15732 89
+ 2158 574
= 15734 785
imp 15735 15674
imp 15733 15736
all 15737
all 15738
spec 15686 117 15697
spec 15739 5 15740
spec 15729 132 15741
spec 15717 17 15742
mp 15618 15743 2198
mp 15621 15744 2198
mp 15627 15745 2198
mp 15634 15705 15746
mp 15611 2198 15747
+ 15619 5
= 15620 15749
= 6304 42
imp 15751 15611
= 4294 13
imp 15753 2766
all 15754
spec 46 117 2198
spec 15755 5 15756
spec 15752 15619 15757
= 15711 1
= 15648 15713
refl 132
law 15761
subst 12151 132 17 15747 15762
refl 15626
law 15764
subst 15760 17 132 15763 15765
= 1 15648
subst 15767 15626 574 2198 15765
subst 2761 15626 15749 15766 15768
subst 15759 574 15749 15769 2198
mp 15750 15758 15770
mp 1112 15748 15771
intro 15772
intro 15773
mp 15627 2198 2198
intro 15775
intro 15776
mp 15629 2198 15777
intro 15778
dne 15779
mp 15627 15774 15780
intro 15781
mp 178 2198 2198
intro 15783
intro 15784
mp 15629 2198 15785
intro 15786
dne 15787
mp 178 15782 15788
intro 15789
+ 1598 17
= 15791 581
imp 15792 89
imp 3856 15793
imp 15794 89
subst 15795 257 198 2198 2198
mp 15630 15790 15796
intro 15797
mp 15621 2198 2198
intro 15799
intro 15800
mp 15623 2198 15801
intro 15802
dne 15803
mp 15621 15798 15804
intro 15805
mp 15618 2198 2198
intro 15807
intro 15808
mp 15623 2198 15809
intro 15810
dne 15811
mp 15618 15806 15812
intro 15813
+ 5683 132
= 15815 581
imp 15816 89
imp 7610 15817
imp 15818 89
subst 15819 257 198 2198 2198
mp 15624 15814 15820
mp 15614 2198 15821
intro 15822
gen 15823
mp 15600 15610 15824
intro 15825
dne 15826
intro 15827
intro 15828
gen 15829
gen 15830
gen 15831
gen 15832
gen 15833
gen 15834
mp 1124 15597 15835
intro 15836
= 1232 14570
imp 15838 89
all 15839
imp 15840 89
imp 15841 89
all 15842
imp 15843 89
= 6175 13689
imp 15845 89
all 15846
imp 15847 89
imp 15848 89
all 15849
imp 15850 89
spec 15849 1 2198
= 1072 1070
spec 15839 5 2198
+ 132 6021
= 1 15855
refl 1070
law 15857
subst 15856 1070 1072 2198 15858
mp 15853 15854 15859
intro 15860
mp 15841 15852 15861
intro 15862
mp 15851 2198 15863
intro 15864
gen 15865
mp 1075 2198 15866
intro 15867
dne 15868
mp 15844 2198 15869
intro 15870
gen 15871
mp 1078 2198 15872
intro 15873
dne 15874
intro 15875
gen 15876
gen 15877
gen 15878
mp 1092 15837 15879
intro 15880
+ 117 151
= 1071 15882
imp 15883 89
all 15884
imp 15885 89
= 1071 151
imp 15887 89
all 15888
imp 15889 89
= 1158 6725
imp 15891 89
all 15892
imp 15893 89
= 1158 132
imp 15895 89
all 15896
imp 15897 89
imp 15894 15898
imp 8219 15899
= 1315 18
imp 15901 89
all 15902
imp 15903 89
= 1315 17
imp 15905 89
all 15906
imp 15907 89
imp 15904 15908
imp 14809 15909
all 15910
spec 1051 117 2198
spec 15911 17 15912
spec 15900 153 15913
= 153 153
spec 15888 5 2198
refl 153
law 15917
mp 15915 15916 15918
intro 15919
mp 15890 15914 15920
= 316 1053
spec 15884 1 2198
= 1 15882
refl 1053
law 15925
subst 15924 1053 1054 2198 15926
+ 0 1069
= 1 15928
= 15928 1
+ 0 1598
spec 3 1598 2198
= 15928 2
refl 1054
law 15934
subst 15933 316 1598 8939 15935
subst 15930 15931 1598 15932 15936
subst 15929 1054 1598 15937 15935
subst 8295 1598 1054 15938 8939
subst 8295 1054 1053 15927 15939
mp 15922 15923 15940
intro 15941
mp 15886 15921 15942
mp 8215 2198 15943
intro 15944
gen 15945
mp 1057 2198 15946
intro 15947
dne 15948
mp 320 2198 15949
intro 15950
gen 15951
mp 1060 2198 15952
intro 15953
dne 15954
intro 15955
gen 15956
gen 15957
mp 1068 15881 15958
intro 15959
= 316 14599
imp 15961 89
all 15962
imp 15963 89
= 1071 17
imp 15965 89
all 15966
imp 15967 89
= 1071 18
imp 15969 89
all 15970
imp 15971 89
imp 15972 13323
imp 15968 15973
= 1158 17
imp 15975 89
all 15976
imp 15977 89
= 1158 18
imp 15979 89
all 15980
imp 15981 89
imp 15982 8219
imp 15978 15983
all 15984
spec 1046 17 2198
spec 15985 1 15986
spec 15974 5 15987
mp 1042 15988 2198
spec 4645 1 4646
subst 13323 8 13 15990 2198
mp 15964 15989 15991
intro 15992
intro 15993
gen 15994
gen 15995
gen 15996
mp 1052 15960 15997
intro 15998
= 1071 1189
imp 16000 89
all 16001
= 1158 117
imp 16003 89
all 16004
imp 16005 89
+ 6663 1
= 16007 132
imp 16008 89
all 16009
imp 16010 89
spec 92 132 2198
subst 14809 0 17 10380 16012
intro 16013
= 118 0
imp 16015 89
all 16016
imp 16017 89
spec 1033 17 2198
+ 0 132
= 6722 16020
imp 16021 89
all 16022
imp 16023 89
+ 0 5
= 6726 16025
imp 16026 89
all 16027
imp 16028 89
= 133 0
imp 16030 89
all 16031
imp 16032 89
imp 16029 16033
+ 537 1
= 16035 18
imp 16036 89
all 16037
imp 16038 89
imp 16039 15202
all 16040
spec 171 17 2198
spec 16041 0 16042
spec 16034 117 16043
= 16007 16020
imp 16045 89
all 16046
imp 16047 89
= 6722 6663
imp 16049 89
all 16050
imp 16051 89
= 14705 6673
imp 16053 89
all 16054
imp 16055 89
+ 6673 1
= 16057 5
imp 16058 89
all 16059
imp 16060 89
imp 16061 14717
imp 16056 16062
+ 0 117
spec 14732 1189 14733
spec 16063 16064 16065
= 1157 1189
= 6701 1
imp 16068 14717
spec 115 1157 2198
spec 16069 1189 16070
= 1 6663
refl 1189
law 16073
subst 16072 1189 1157 6741 16074
mp 16067 16071 16075
mp 16052 16066 16076
= 133 16020
imp 16078 89
all 16079
imp 16080 89
= 16057 257
imp 16082 89
all 16083
imp 16084 89
imp 7461 16061
imp 16085 16086
+ 574 257
+ 16088 1
= 16089 17
imp 16090 89
all 16091
imp 16092 89
= 16089 5
imp 16094 89
all 16095
imp 16096 89
imp 113 16097
imp 16093 16098
all 16099
spec 130 1189 2198
spec 16100 117 16101
spec 16087 16064 16102
mp 16011 16103 2198
= 117 16064
spec 9965 16064 9966
= 1 16020
spec 3 117 2198
refl 16064
law 16109
subst 16107 16064 117 16108 16110
mp 16105 16106 16111
mp 16081 16104 16112
mp 16048 16077 16113
mp 16024 16044 16114
mp 16018 16019 16115
mp 913 16014 16116
intro 16117
= 13451 132
imp 16119 89
all 16120
imp 16121 89
= 16007 1155
imp 16123 89
all 16124
imp 16125 89
= 16057 6019
imp 16127 89
all 16128
imp 16129 89
= 10014 5
imp 16131 89
all 16132
imp 16133 89
imp 16134 16061
imp 16130 16135
spec 16100 1071 16101
spec 16136 117 16137
= 1189 1071
= 6663 1
imp 16140 16061
spec 115 1189 2198
spec 16141 1071 16142
= 1 1155
refl 1071
law 16145
subst 16144 1071 1189 2198 16146
mp 16139 16143 16147
mp 16126 16138 16148
= 7832 132
imp 16150 89
all 16151
imp 16152 89
= 13451 6021
imp 16154 89
all 16155
imp 16156 89
= 10014 6197
imp 16158 89
all 16159
imp 16160 89
imp 7849 16134
imp 16161 16162
+ 8394 1
= 16164 17
imp 16165 89
all 16166
imp 16167 89
= 16164 5
imp 16169 89
all 16170
imp 16171 89
imp 113 16172
imp 16168 16173
all 16174
spec 130 1071 2198
spec 16175 1069 16176
spec 16163 117 16177
= 2553 581
imp 16179 89
all 16180
imp 16181 89
= 10022 5705
imp 16183 89
all 16184
imp 16185 89
imp 113 16186
imp 16182 16187
all 16188
= 3013 117
imp 16190 89
all 16191
imp 16192 89
+ 14113 1
= 16194 153
imp 16195 89
all 16196
imp 16197 89
imp 113 16198
imp 16193 16199
all 16200
all 16201
spec 162 132 2198
spec 16202 132 16203
spec 16189 1 16204
spec 10020 5 16205
mp 2635 16206 2665
imp 350 342
spec 211 5 2198
spec 16208 1 16209
mp 205 16210 2198
mp 209 16207 16211
mp 16157 16178 16212
= 1069 117
spec 7918 117 7919
mp 16214 16215 2198
mp 16153 16213 16216
mp 16122 16149 16217
mp 16011 16118 16218
mp 16006 2198 16219
intro 16220
= 1315 132
imp 16222 89
all 16223
imp 16224 89
spec 16223 1 2198
= 14570 6663
= 6739 6304
= 1313 132
imp 16228 16229
+ 1 6039
= 16231 13
= 6039 5
imp 16232 16233
all 16234
spec 46 1158 2198
spec 16235 117 16236
spec 16230 132 16237
= 1314 1
+ 6021 1158
+ 6197 1313
= 16241 1
* 257 25
* 574 140
= 16244 1
= 16244 1315
refl 16243
law 16247
subst 16246 25 5 2198 16248
subst 16245 1155 6663 2198 16249
= 1 16244
* 574 118
+ 6197 1315
= 16252 16253
* 581 8
+ 5705 5707
= 16255 16256
all 16257
spec 74 257 2198
spec 16258 17 16259
spec 16254 1 16260
subst 16251 16243 16240 16261 16248
subst 16242 16243 6663 16250 16262
= 1314 6739
= 1 6197
refl 6021
law 16266
subst 16265 6021 132 2198 16267
refl 14570
law 16269
subst 16264 132 6021 16268 16270
subst 16239 16240 6663 16263 16271
mp 16227 16238 16272
mp 16003 16226 16273
intro 16274
mp 16225 2198 16275
intro 16276
gen 16277
mp 112 2198 16278
intro 16279
dne 16280
mp 16006 2198 16281
intro 16282
mp 205 16221 16283
intro 16284
dne 16285
mp 16006 2198 16286
intro 16287
gen 16288
mp 16002 2198 16289
intro 16290
dne 16291
mp 15968 2198 16292
intro 16293
gen 16294
mp 319 2198 16295
intro 16296
dne 16297
intro 16298
intro 16299
gen 16300
gen 16301
gen 16302
mp 1047 15999 16303
intro 16304
intro 11385
gen 16306
mp 1034 16305 16307
intro 16308
spec 12623 1 2198
= 4665 1
= 4668 1
+ 1 55
= 4671 8
refl 16313
law 16315
subst 16314 55 1 5347 16316
= 4668 5509
refl 4685
law 16319
subst 16318 55 1 5347 16320
subst 16312 16313 1014 16317 16321
spec 4686 1 4692
subst 16311 4685 1014 16322 16323
= 1427 64
subst 16325 221 4664 4712 12594
subst 12518 4684 1014 16324 16326
subst 12518 1014 5 11519 16327
mp 1019 16310 16328
intro 16329
mp 12625 2198 16330
intro 16331
gen 16332
mp 1017 2198 16333
intro 16334
dne 16335
intro 16336
mp 1023 2198 16337
spec 12218 1 2198
subst 12592 996 5 2198 12594
subst 1113 996 1014 16327 16340
mp 1015 16339 16341
intro 16342
mp 12220 2198 16343
intro 16344
gen 16345
mp 1021 2198 16346
intro 16347
dne 16348
intro 16349
mp 1024 16338 16350
intro 16351
gen 16352
mp 1028 16309 16353
intro 16354
= 8 51
imp 16356 89
all 16357
imp 16358 89
spec 218 51 11382
spec 329 51 11400
mp 1005 2198 2198
intro 16362
intro 16363
mp 1007 2198 16364
intro 16365
dne 16366
mp 991 16367 3390
mp 995 2198 2198
intro 16369
intro 16370
mp 1003 16368 16371
intro 16372
dne 16373
mp 995 16361 16374
mp 16359 16360 16375
mp 307 16376 5278
intro 16377
intro 16378
gen 16379
gen 16380
mp 1013 16355 16381
intro 16382
= 899 132
imp 16384 89
imp 485 16385
imp 16386 89
imp 16387 89
all 16388
imp 16389 89
imp 16390 89
all 16391
imp 16392 89
imp 307 16393
spec 911 5 2198
spec 16394 1 16395
mp 307 16396 5278
imp 960 89
all 16398
imp 16399 89
imp 15316 89
all 16401
imp 16402 89
spec 16401 1 2198
imp 924 15316
imp 1111 15342
all 16406
imp 15435 15369
all 16408
all 16409
spec 964 117 2198
spec 16410 17 16411
spec 16407 5 16412
spec 16405 1 16413
mp 903 16414 2198
mp 960 16404 16415
intro 16416
mp 16403 2198 16417
intro 16418
gen 16419
mp 905 2198 16420
intro 16421
dne 16422
mp 16400 2198 16423
intro 16424
gen 16425
mp 908 16397 16426
intro 16427
dne 16428
mp 982 2198 16429
intro 16430
= 5 5
imp 196 16432
+ 59 17
= 16434 17
imp 16435 89
all 16436
imp 16437 89
imp 16438 89
imp 191 16439
imp 16440 89
imp 307 16441
imp 16442 89
imp 16433 16443
imp 16444 89
spec 980 5 2198
intro 3922
mp 16433 2198 16447
mp 307 8187 2198
mp 3909 16449 8194
intro 16450
dne 16451
intro 16452
mp 16442 16448 16453
intro 16454
mp 16445 16446 16455
intro 16456
mp 982 2198 16457
intro 16458
mp 197 16431 16459
intro 16460
dne 16461
gen 16462
gen 16463
mp 984 16383 16464
intro 16465
spec 3911 17 3912
= 294 173
imp 16468 89
all 16469
imp 16470 89
imp 191 307
imp 16471 16472
spec 3348 198 3349
spec 16473 17 16474
spec 12982 1 12983
mp 102 16476 5271
mp 298 16475 16477
mp 485 2198 2198
intro 16479
intro 16480
mp 902 2198 16481
intro 16482
dne 16483
mp 485 16478 16484
mp 555 16467 16485
mp 10037 16486 10380
intro 16487
dne 16488
intro 16489
mp 948 2198 16490
mp 485 2198 16484
spec 951 5 2198
mp 902 2198 15450
intro 16494
dne 16495
mp 900 16493 16496
intro 16497
mp 953 16492 16498
intro 16499
intro 16500
mp 957 16491 16501
intro 16502
intro 16503
gen 16504
gen 16505
gen 16506
gen 16507
mp 965 16466 16508
intro 16509
imp 15255 89
imp 1111 89
all 16512
imp 16513 89
imp 422 16514
imp 16515 89
imp 13104 16516
imp 16517 89
imp 16518 89
all 16519
imp 16520 89
spec 16519 5 2198
imp 924 15425
imp 1111 15330
all 16524
imp 15435 15356
all 16526
all 16527
spec 935 117 2198
spec 16528 17 16529
spec 16525 5 16530
spec 16523 1 16531
mp 903 16532 2198
mp 931 16522 16533
intro 16534
mp 16521 2198 16535
intro 16536
gen 16537
mp 905 2198 16538
intro 16539
dne 16540
mp 16511 2198 16541
intro 16542
gen 16543
mp 908 16397 16544
intro 16545
dne 16546
mp 944 2198 16547
intro 16548
imp 196 13352
+ 5222 1
= 16551 17
imp 16552 89
imp 441 16553
imp 16554 89
imp 16555 89
all 16556
imp 16557 89
imp 307 16558
imp 16559 89
imp 16550 16560
imp 16561 89
spec 942 0 2198
mp 16550 2198 13402
mp 16559 16564 16453
intro 16565
mp 16562 16563 16566
intro 16567
mp 944 2198 16568
intro 16569
mp 197 16549 16570
intro 16571
dne 16572
gen 16573
gen 16574
mp 946 16510 16575
intro 16576
mp 915 2198 16490
spec 925 1 2198
mp 903 16579 2198
intro 16580
intro 16581
mp 928 16578 16582
intro 16583
intro 16584
gen 16585
gen 16586
gen 16587
gen 16588
mp 936 16577 16589
intro 16590
mp 307 5266 2198
imp 15249 89
all 16593
imp 16594 89
imp 15261 89
all 16596
imp 16597 89
+ 2098 5
= 16599 132
imp 16600 89
all 16601
imp 16602 89
imp 16603 89
imp 11399 16604
imp 16605 89
imp 16606 89
all 16607
spec 378 1 2198
spec 377 17 16609
= 7 623
imp 16611 89
all 16612
imp 16613 89
+ 2158 1
= 16615 257
imp 16616 89
imp 16614 16617
imp 16618 89
imp 16619 89
all 16620
imp 16621 89
imp 16622 89
all 16623
imp 16624 89
= 7 625
imp 16626 89
all 16627
imp 16628 89
+ 630 1
= 16630 574
imp 16631 89
imp 16629 16632
imp 16633 89
imp 16634 89
all 16635
imp 16636 89
imp 16637 89
all 16638
imp 16639 89
spec 16638 1 2198
imp 648 16601
imp 16642 89
spec 16620 5 2198
mp 648 2198 2198
mp 16600 16645 2198
intro 16646
mp 16643 16644 16647
intro 16648
mp 16622 16641 16649
intro 16650
mp 16640 2198 16651
intro 16652
gen 16653
mp 16602 2198 16654
intro 16655
dne 16656
intro 16657
mp 16603 2198 2198
intro 16659
intro 16660
mp 16605 2198 16661
intro 16662
dne 16663
mp 16603 16658 16664
intro 16665
mp 11399 2198 2198
intro 16667
intro 16668
mp 16605 2198 16669
intro 16670
dne 16671
mp 11399 16666 16672
intro 16673
mp 16606 16674 2198
mp 16625 2198 16675
intro 16676
gen 16677
mp 16608 16610 16678
intro 16679
dne 16680
subst 16598 198 5 5289 16681
mp 16595 2198 16682
intro 16683
gen 16684
mp 201 16592 16685
intro 16686
dne 16687
intro 16688
gen 16689
gen 16690
mp 912 16591 16691
intro 16692
imp 1554 89
all 16694
imp 16695 89
imp 896 16696
all 16697
imp 1652 89
all 16699
imp 16700 89
ind 896
spec 16699 51 2198
mp 292 16703 10473
intro 16704
mp 16701 16702 16705
imp 5649 89
all 16707
imp 16708 89
spec 16707 4695 2198
s 5717
+ 16711 1
= 16712 5624
imp 16713 89
all 16714
imp 16715 89
+ 5629 5717
= 17 16717
imp 16718 89
all 16719
imp 16720 89
imp 16721 89
imp 16716 16722
imp 16723 89
imp 16724 89
imp 5621 16725
imp 16726 89
imp 16727 89
imp 237 16728
imp 16729 89
imp 16730 89
all 16731
imp 16732 89
imp 16733 89
all 16734
imp 16735 89
imp 1597 16736
= 4445 864
imp 16738 89
all 16739
imp 16740 89
+ 869 4443
= 17 16742
imp 16743 89
all 16744
imp 16745 89
imp 16746 89
imp 16741 16747
imp 16748 89
imp 16749 89
imp 5671 16750
imp 16751 89
imp 16752 89
imp 237 16753
imp 16754 89
imp 16755 89
all 16756
imp 16757 89
imp 16758 89
all 16759
imp 16760 89
imp 1772 16761
all 16762
spec 892 17 2198
spec 16763 5 16764
spec 16737 1 16765
mp 850 16766 2198
mp 889 16710 16767
intro 16768
mp 16709 2198 16769
intro 16770
gen 16771
mp 895 2198 16772
intro 16773
dne 16774
intro 16775
gen 16776
mp 16698 16706 16777
gen 16778
mp 898 16693 16779
intro 16780
s 6145
+ 16782 1
= 16783 5624
imp 16784 89
all 16785
imp 16786 89
+ 5629 6145
= 17 16788
imp 16789 89
all 16790
imp 16791 89
imp 16792 89
imp 16787 16793
imp 16794 89
imp 16795 89
imp 5621 16796
imp 16797 89
imp 16798 89
imp 237 16799
imp 16800 89
imp 16801 89
all 16802
imp 16803 89
imp 16804 89
all 16805
imp 16806 89
* 257 581
s 16808
+ 16809 1
= 16810 7935
imp 16811 89
all 16812
imp 16813 89
+ 7940 16808
= 17 16815
imp 16816 89
all 16817
imp 16818 89
imp 16819 89
imp 16814 16820
imp 16821 89
imp 16822 89
imp 7932 16823
imp 16824 89
imp 16825 89
imp 237 16826
imp 16827 89
imp 16828 89
all 16829
imp 16830 89
imp 16831 89
all 16832
imp 16833 89
= 7 443
imp 16835 89
all 16836
imp 16837 89
* 1 443
+ 16839 5
= 574 16840
imp 16841 89
all 16842
imp 16843 89
imp 16844 89
imp 16838 16845
imp 16846 89
imp 16847 256
imp 7929 16848
all 16849
all 16850
imp 16851 89
imp 16822 16852
imp 16853 89
imp 16854 89
all 16855
imp 16856 89
imp 16857 89
all 16858
imp 590 256
imp 7964 16860
all 16861
all 16862
imp 16863 89
imp 10653 16864
imp 16865 89
imp 16866 89
all 16867
imp 16868 89
imp 16869 89
all 16870
imp 16871 89
= 785 754
imp 16873 89
all 16874
imp 16875 89
imp 16876 89
imp 751 16877
imp 16878 89
imp 16879 256
imp 745 16880
all 16881
all 16882
imp 16883 89
imp 741 16884
imp 16885 89
imp 16886 89
all 16887
imp 16888 89
imp 16889 89
all 16890
imp 16891 89
all 16892
all 16893
spec 777 5 2198
spec 16894 1 16895
spec 775 361 16896
spec 16872 2031 16897
* 574 752
s 16899
+ 16900 1
= 16901 7973
imp 16902 89
all 16903
imp 16904 89
+ 7978 16899
= 17 16906
imp 16907 89
all 16908
imp 16909 89
imp 16910 89
imp 16905 16911
imp 16912 89
imp 16913 89
imp 7967 16914
imp 16915 89
imp 16916 89
imp 237 16917
imp 16918 89
imp 16919 89
all 16920
imp 16921 89
imp 16922 89
all 16923
imp 16924 89
* 581 785
s 16926
+ 16927 1
= 16928 8016
imp 16929 89
all 16930
imp 16931 89
+ 8021 16926
= 17 16933
imp 16934 89
all 16935
imp 16936 89
imp 16937 89
imp 16932 16938
imp 16939 89
imp 16940 89
imp 8013 16941
imp 16942 89
imp 16943 89
imp 237 16944
imp 16945 89
imp 16946 89
all 16947
imp 16948 89
imp 16949 89
all 16950
imp 16951 89
= 117 230
imp 16953 89
all 16954
imp 16955 89
imp 16956 89
imp 228 16957
imp 16958 89
= 257 2965
imp 16960 89
all 16961
imp 16962 89
imp 16963 89
imp 2964 16964
imp 16965 89
imp 10941 16966
imp 7964 16967
all 16968
all 16969
= 117 16906
imp 16971 89
all 16972
imp 16973 89
imp 16974 89
imp 16905 16975
imp 16976 89
imp 16977 89
imp 16970 16978
imp 16979 89
imp 16980 89
imp 16959 16981
imp 16982 89
imp 16983 89
all 16984
imp 16985 89
spec 16950 5 2198
spec 16984 1 2198
= 222 7789
imp 16989 89
all 16990
imp 16991 89
+ 10809 51
= 132 16993
imp 16994 89
all 16995
imp 16996 89
imp 16997 89
imp 16992 16998
imp 16999 89
= 294 851
imp 17001 89
all 17002
imp 17003 89
= 294 2255
imp 17005 89
all 17006
imp 17007 89
= 7 7852
imp 17009 89
all 17010
imp 17011 89
* 1 7852
+ 17013 5
= 257 17014
imp 17015 89
all 17016
imp 17017 89
imp 17018 89
imp 17012 17019
imp 17020 89
imp 17021 10802
imp 17008 17022
spec 16850 0 2198
spec 17023 51 17024
spec 298 257 2198
mp 17004 17025 17026
mp 17000 17027 2198
mp 237 2198 17028
= 5 581
imp 17030 89
* 261 257
s 17032
= 1745 17033
imp 17034 89
all 17035
imp 17036 89
* 1 17033
+ 17038 1743
= 574 17039
imp 17040 89
all 17041
imp 17042 89
imp 17043 89
imp 17037 17044
imp 17045 89
+ 261 1
= 17047 2291
imp 17048 89
all 17049
imp 17050 89
+ 11059 1
= 17052 2396
imp 17053 89
all 17054
imp 17055 89
* 11059 574
s 17057
= 7 17058
imp 17059 89
all 17060
imp 17061 89
* 1 17058
+ 17063 5
= 581 17064
imp 17065 89
all 17066
imp 17067 89
imp 17068 89
imp 17062 17069
imp 17070 89
* 11059 132
s 17072
= 7 17073
imp 17074 89
all 17075
imp 17076 89
* 1 17073
+ 17078 5
= 257 17079
imp 17080 89
all 17081
imp 17082 89
imp 17083 89
imp 17077 17084
imp 17085 89
imp 17071 17086
imp 17056 17087
imp 761 16847
imp 8010 17089
all 17090
spec 17091 6 2198
spec 17088 14166 17092
= 17052 6
imp 17094 89
all 17095
imp 17096 89
imp 3856 17097
spec 180 6 2198
spec 17098 581 17099
mp 1823 17100 2198
mp 17051 17093 17101
* 361 574
s 17103
= 7 17104
imp 17105 89
all 17106
imp 17107 89
* 1 17104
+ 17109 5
= 581 17110
imp 17111 89
all 17112
imp 17113 89
imp 17114 89
imp 17108 17115
imp 17116 89
= 2960 17058
imp 17118 89
all 17119
imp 17120 89
+ 17063 2958
= 581 17122
imp 17123 89
all 17124
imp 17125 89
imp 17126 89
imp 17121 17127
imp 17128 89
imp 17117 17129
imp 13505 17130
* 261 581
s 17132
= 2326 17133
imp 17134 89
all 17135
imp 17136 89
* 1 17133
+ 17138 2324
= 752 17139
imp 17140 89
all 17141
imp 17142 89
imp 17143 89
imp 17137 17144
imp 17145 89
imp 761 17146
imp 2682 17147
all 17148
spec 17149 5 2198
spec 17131 1 17150
mp 1823 17151 2198
all 17091
imp 8050 795
all 17154
all 17155
= 727 2396
imp 17157 89
all 17158
imp 17159 89
imp 686 17117
imp 17160 17161
imp 17156 17162
s 2356
= 174 17164
imp 17165 89
all 17166
imp 17167 89
* 173 785
s 17169
= 7 17170
imp 17171 89
all 17172
imp 17173 89
* 1 17170
+ 17175 5
= 2450 17176
imp 17177 89
all 17178
imp 17179 89
imp 17180 89
imp 17174 17181
imp 17182 89
imp 17183 761
imp 17168 17184
all 17185
all 17186
imp 16847 761
imp 8010 17188
imp 17187 17189
all 17190
* 173 2450
s 17192
= 7 17193
imp 17194 89
all 17195
imp 17196 89
* 1 17193
+ 17198 5
= 2323 17199
imp 17200 89
all 17201
imp 17202 89
imp 17203 89
imp 17197 17204
imp 17205 89
imp 17206 794
imp 573 17207
all 17208
all 17209
imp 590 794
imp 802 17211
imp 17210 17212
all 17213
all 17214
* 173 2323
s 17216
= 7 17217
imp 17218 89
all 17219
imp 17220 89
* 1 17217
+ 17222 5
= 2356 17223
imp 17224 89
all 17225
imp 17226 89
imp 17227 89
imp 17221 17228
imp 17229 89
= 2450 583
imp 17231 89
all 17232
imp 17233 89
imp 17234 89
imp 580 17235
imp 17236 89
imp 17230 17237
imp 573 17238
all 17239
all 17240
= 752 705
imp 17242 89
all 17243
imp 17244 89
imp 17245 89
imp 703 17246
imp 17247 89
imp 17248 17183
imp 802 17249
imp 17241 17250
all 17251
all 17252
all 17253
* 173 2356
s 17255
= 7 17256
imp 17257 89
all 17258
imp 17259 89
* 1 17256
+ 17261 5
= 3089 17262
imp 17263 89
all 17264
imp 17265 89
imp 17266 89
imp 17260 17267
imp 17268 89
imp 17269 590
imp 573 17270
all 17271
all 17272
imp 809 17206
imp 802 17274
imp 17273 17275
all 17276
all 17277
all 17278
all 17279
= 3174 787
imp 17281 89
all 17282
imp 17283 89
imp 17284 89
imp 784 17285
imp 17286 89
imp 17287 590
imp 573 17288
all 17289
all 17290
= 2356 583
imp 17292 89
all 17293
imp 17294 89
imp 17295 89
imp 580 17296
imp 17297 89
imp 809 17298
imp 802 17299
imp 17291 17300
all 17301
all 17302
all 17303
all 17304
all 17305
spec 818 257 2198
spec 17306 132 17307
spec 17280 117 17308
spec 17254 17 17309
spec 17215 2255 17310
spec 17191 5 17311
spec 17163 1 17312
mp 17153 17313 2198
mp 7929 17314 2198
mp 256 17315 2198
mp 16847 17152 17316
mp 17046 17102 17317
intro 17318
= 25 752
imp 17320 89
all 17321
imp 17322 89
imp 1114 3856
imp 126 17324
spec 215 5 2198
spec 17325 581 17326
spec 3848 581 3849
mp 7929 17328 2198
mp 17323 17327 17329
mp 17031 17330 2198
mp 1823 17319 17331
mp 1757 2198 17332
intro 17333
* 17 2450
s 17335
+ 17336 1
* 5291 132
s 17338
= 17337 17339
imp 17340 89
all 17341
imp 17342 89
* 1 17339
+ 17344 17335
= 257 17345
imp 17346 89
all 17347
imp 17348 89
imp 17349 89
imp 17343 17350
imp 17351 89
subst 966 5 581 2198 3922
* 8054 132
s 17354
= 2960 17355
imp 17356 89
all 17357
imp 17358 89
* 1 17355
+ 17360 2958
= 257 17361
imp 17362 89
all 17363
imp 17364 89
imp 17365 89
imp 17359 17366
imp 17367 89
* 2291 117
s 17369
= 7 17370
imp 17371 89
all 17372
imp 17373 89
* 1 17370
+ 17375 5
= 132 17376
imp 17377 89
all 17378
imp 17379 89
imp 17380 89
imp 17374 17381
imp 17382 89
= 2256 17370
imp 17384 89
all 17385
imp 17386 89
+ 17375 581
= 132 17388
imp 17389 89
all 17390
imp 17391 89
imp 17392 89
imp 17387 17393
imp 17394 89
* 2396 132
s 17396
= 2292 17397
imp 17398 89
all 17399
imp 17400 89
* 1 17397
+ 17402 752
= 257 17403
imp 17404 89
all 17405
imp 17406 89
imp 17407 89
imp 17401 17408
imp 17409 89
= 7 17397
imp 17411 89
all 17412
imp 17413 89
+ 17402 5
= 257 17415
imp 17416 89
all 17417
imp 17418 89
imp 17419 89
imp 17414 17420
imp 17421 89
imp 17422 2761
imp 17410 17423
* 2451 257
s 17425
= 174 17426
imp 17427 89
all 17428
imp 17429 89
* 1 17426
+ 17431 17
= 574 17432
imp 17433 89
all 17434
imp 17435 89
imp 17436 89
imp 17430 17437
imp 17438 89
= 7 17426
imp 17440 89
all 17441
imp 17442 89
+ 17431 5
= 574 17444
imp 17445 89
all 17446
imp 17447 89
imp 17448 89
imp 17443 17449
imp 17450 89
imp 17451 109
imp 17439 17452
all 17453
= 174 17104
imp 17455 89
all 17456
imp 17457 89
+ 17109 17
= 581 17459
imp 17460 89
all 17461
imp 17462 89
imp 17463 89
imp 17458 17464
imp 17465 89
imp 17117 109
imp 17466 17467
all 17468
all 17469
= 752 524
imp 17471 89
all 17472
imp 17473 89
imp 17474 89
imp 522 17475
imp 17476 89
= 752 679
imp 17478 89
all 17479
imp 17480 89
imp 17481 89
imp 678 17482
imp 17483 89
imp 17484 109
imp 17477 17485
all 17486
all 17487
all 17488
spec 692 117 2198
spec 17489 17 17490
spec 17470 581 17491
spec 17454 574 17492
spec 17424 1 17493
* 2291 257
s 17495
= 2256 17496
imp 17497 89
all 17498
imp 17499 89
* 1 17496
+ 17501 581
= 574 17502
imp 17503 89
all 17504
imp 17505 89
imp 17506 89
imp 17500 17507
imp 17508 89
= 2292 2291
imp 17510 89
all 17511
imp 17512 89
= 2397 2396
imp 17514 89
all 17515
imp 17516 89
* 2396 574
s 17518
= 7 17519
imp 17520 89
all 17521
imp 17522 89
* 1 17519
+ 17524 5
= 581 17525
imp 17526 89
all 17527
imp 17528 89
imp 17529 89
imp 17523 17530
imp 17531 89
imp 17532 17422
imp 17517 17533
spec 17091 581 2198
spec 17534 574 17535
spec 97 2255 2198
mp 17513 17536 17537
mp 17509 17538 2198
mp 17395 17494 17539
= 174 487
imp 17541 89
all 17542
imp 17543 89
* 1 487
+ 17545 17
= 257 17546
imp 17547 89
all 17548
imp 17549 89
imp 17550 89
imp 17544 17551
imp 17552 89
subst 17553 5 581 2198 2198
mp 17383 17540 17554
subst 17368 574 1 17555 2198
subst 17352 581 5 17353 17556
mp 1757 2198 17557
intro 17558
mp 17031 17334 17559
intro 17560
dne 17561
intro 17562
intro 17563
gen 17564
gen 17565
mp 7932 2198 17566
mp 16822 17567 2198
intro 17568
mp 16825 17029 17569
intro 17570
mp 16828 16988 17571
intro 17572
mp 16986 16987 17573
intro 17574
intro 17575
mp 16851 2198 2198
intro 17577
intro 17578
mp 16853 2198 17579
intro 17580
dne 17581
mp 16851 17576 17582
intro 17583
mp 16822 2198 2198
intro 17585
intro 17586
mp 16853 2198 17587
intro 17588
dne 17589
mp 16822 17584 17590
intro 17591
mp 16854 17592 2198
mp 16952 2198 17593
intro 17594
gen 17595
mp 16856 2198 17596
intro 17597
dne 17598
mp 16925 2198 17599
intro 17600
gen 17601
mp 16859 16898 17602
intro 17603
dne 17604
intro 17605
mp 741 2198 2198
intro 17607
intro 17608
mp 840 2198 17609
intro 17610
dne 17611
mp 741 17606 17612
intro 17613
mp 838 2198 2198
intro 17615
intro 17616
mp 840 2198 17617
intro 17618
dne 17619
mp 838 17614 17620
intro 17621
mp 841 2198 2198
intro 17623
intro 17624
mp 843 2198 17625
intro 17626
dne 17627
mp 841 17622 17628
intro 17629
mp 843 2198 10886
intro 17631
dne 17632
mp 237 17630 17633
intro 17634
mp 844 17635 2198
mp 16834 2198 17636
intro 17637
gen 17638
mp 846 2198 17639
intro 17640
dne 17641
mp 16807 2198 17642
intro 17643
gen 17644
mp 849 2198 17645
intro 17646
dne 17647
intro 17648
gen 17649
gen 17650
gen 17651
mp 893 16781 17652
intro 17653
* 361 581
s 17655
= 7 17656
imp 17657 89
all 17658
imp 17659 89
* 1 17656
+ 17661 5
= 752 17662
imp 17663 89
all 17664
imp 17665 89
imp 17666 89
imp 17660 17667
imp 17668 89
imp 17669 89
all 17670
imp 794 89
all 17672
imp 17673 89
= 2450 249
imp 17675 89
all 17676
imp 17677 89
imp 17678 89
imp 247 17679
imp 17680 89
imp 17681 89
all 17682
imp 17683 89
all 17684
spec 398 574 2198
spec 17685 257 17686
spec 17674 5 17687
= 174 17656
imp 17689 89
all 17690
imp 17691 89
+ 17661 17
= 752 17693
imp 17694 89
all 17695
imp 17696 89
imp 17697 89
imp 17692 17698
imp 17699 89
* 623 752
s 17701
= 7 17702
imp 17703 89
all 17704
imp 17705 89
* 1 17702
+ 17707 5
= 785 17708
imp 17709 89
all 17710
imp 17711 89
imp 17712 89
imp 17706 17713
imp 17714 89
* 623 574
s 17716
= 174 17717
imp 17718 89
all 17719
imp 17720 89
* 1 17717
+ 17722 17
= 581 17723
imp 17724 89
all 17725
imp 17726 89
imp 17727 89
imp 17721 17728
imp 17729 89
= 7 17717
imp 17731 89
all 17732
imp 17733 89
+ 17722 5
= 581 17735
imp 17736 89
all 17737
imp 17738 89
imp 17739 89
imp 17734 17740
imp 17741 89
imp 17742 109
imp 17730 17743
* 625 581
s 17745
= 174 17746
imp 17747 89
all 17748
imp 17749 89
* 1 17746
+ 17751 17
= 752 17752
imp 17753 89
all 17754
imp 17755 89
imp 17756 89
imp 17750 17757
imp 17758 89
= 7 17746
imp 17760 89
all 17761
imp 17762 89
+ 17751 5
= 752 17764
imp 17765 89
all 17766
imp 17767 89
imp 17768 89
imp 17763 17769
imp 17770 89
imp 17771 109
imp 17759 17772
all 17773
* 361 752
s 17775
= 174 17776
imp 17777 89
all 17778
imp 17779 89
* 1 17776
+ 17781 17
= 785 17782
imp 17783 89
all 17784
imp 17785 89
imp 17786 89
imp 17780 17787
imp 17788 89
= 7 17776
imp 17790 89
all 17791
imp 17792 89
+ 17781 5
= 785 17794
imp 17795 89
all 17796
imp 17797 89
imp 17798 89
imp 17793 17799
imp 17800 89
imp 17801 109
imp 17789 17802
all 17803
all 17804
= 2450 524
imp 17806 89
all 17807
imp 17808 89
imp 17809 89
imp 522 17810
imp 17811 89
= 2450 679
imp 17813 89
all 17814
imp 17815 89
imp 17816 89
imp 678 17817
imp 17818 89
imp 17819 109
imp 17812 17820
all 17821
all 17822
all 17823
spec 692 257 2198
spec 17824 132 17825
spec 17805 17 17826
spec 17774 1 17827
spec 17744 5 17828
imp 17715 17742
imp 7496 17830
imp 745 17184
all 17832
spec 17833 17 2198
spec 17831 1 17834
mp 7470 17835 2198
mp 17669 17836 2198
mp 11058 17829 17837
mp 11229 17838 2198
subst 17715 1 5 17839 2198
mp 17700 2198 17840
intro 17841
gen 17842
mp 17671 17688 17843
intro 17844
dne 17845
intro 17846
intro 17847
intro 17848
gen 17849
gen 17850
gen 17851
gen 17852
gen 17853
gen 17854
gen 17855
mp 819 17654 17856
intro 17857
imp 426 346
imp 307 17859
all 17860
= 14742 5
imp 17862 89
all 17863
imp 17864 89
imp 17865 89
imp 17861 17866
imp 17867 89
imp 17868 89
imp 307 17869
imp 17870 89
imp 17871 89
all 17872
+ 574 117
+ 17874 1
= 17875 5
imp 17876 89
all 17877
imp 17878 89
imp 17879 89
imp 349 17880
imp 17881 89
imp 17882 89
imp 307 17883
imp 17884 89
imp 17885 89
all 17886
imp 17887 89
spec 359 118 2198
spec 17888 5 17889
imp 794 256
imp 1463 17891
all 17892
all 17893
imp 17894 89
imp 1497 17895
imp 17896 89
imp 17897 89
all 17898
imp 17899 89
imp 17900 89
all 17901
imp 17902 89
imp 761 712
imp 745 17904
all 17905
all 17906
imp 17907 89
all 17908
imp 2254 346
imp 307 17910
all 17911
imp 794 712
imp 1463 17913
all 17914
all 17915
imp 17916 89
all 17917
imp 17918 89
imp 2550 17919
imp 17912 17920
imp 307 17921
imp 17183 712
imp 573 17923
all 17924
all 17925
imp 17926 89
all 17927
imp 17928 89
imp 2561 17929
imp 349 17930
imp 307 17931
all 17932
= 2323 583
imp 17934 89
all 17935
imp 17936 89
imp 17937 89
imp 580 17938
imp 17939 89
imp 17940 712
imp 573 17941
all 17942
all 17943
imp 17944 89
all 17945
imp 17946 89
imp 11108 17947
imp 349 17948
imp 307 17949
all 17950
all 17951
spec 725 132 2198
spec 17952 117 17953
spec 17933 17 17954
spec 17922 1 17955
mp 307 17956 2198
mp 17861 17957 2198
= 2483 4379
imp 17959 89
all 17960
imp 17961 89
= 2536 17874
imp 17963 89
all 17964
imp 17965 89
imp 17879 2550
imp 17966 17967
spec 2564 6725 2566
spec 17968 1 17969
= 6725 6725
spec 17960 5 2198
refl 6725
law 17973
mp 17971 17972 17974
intro 17975
mp 17962 17970 17976
mp 17865 17977 2198
mp 7461 17958 17978
imp 17183 256
imp 1823 17980
all 17981
all 17982
imp 17983 89
imp 4481 17984
imp 17985 89
imp 17986 89
all 17987
imp 17988 89
imp 17989 89
all 17990
imp 17991 89
s 9318
= 624 17993
imp 17994 89
all 17995
imp 17996 89
* 1 17993
+ 17998 132
= 5 17999
imp 18000 89
all 18001
imp 18002 89
imp 18003 89
imp 17997 18004
imp 18005 89
= 132 16840
imp 18007 89
all 18008
imp 18009 89
imp 18010 89
imp 16838 18011
imp 18012 89
= 117 16840
imp 18014 89
all 18015
imp 18016 89
imp 18017 89
imp 16838 18018
imp 18019 89
imp 18013 18020
imp 1463 18021
all 18022
all 18023
imp 18024 89
imp 18006 18025
imp 18026 89
imp 18027 89
all 18028
imp 2254 478
imp 307 18030
all 18031
imp 2290 559
imp 307 18033
all 18034
* 851 132
s 18036
= 174 18037
imp 18038 89
all 18039
imp 18040 89
* 1 18037
+ 18042 17
= 5 18043
imp 18044 89
all 18045
imp 18046 89
imp 18047 89
imp 18041 18048
imp 18049 89
= 257 583
imp 18051 89
all 18052
imp 18053 89
imp 18054 89
imp 580 18055
imp 18056 89
imp 18057 597
imp 1823 18058
all 18059
all 18060
imp 18061 89
imp 18050 18062
imp 18063 89
imp 18064 89
all 18065
imp 18066 89
imp 342 18067
imp 18035 18068
imp 555 18069
imp 342 430
imp 307 18071
all 18072
= 5 11222
imp 18074 89
all 18075
imp 18076 89
imp 18077 89
imp 11221 18078
imp 18079 89
= 574 754
imp 18081 89
all 18082
imp 18083 89
imp 18084 89
imp 751 18085
imp 18086 89
= 117 754
imp 18088 89
all 18089
imp 18090 89
imp 18091 89
imp 751 18092
imp 18093 89
imp 18087 18094
imp 573 18095
all 18096
all 18097
imp 18098 89
imp 18080 18099
imp 18100 89
imp 18101 89
all 18102
imp 18103 89
imp 426 18104
imp 18073 18105
imp 422 18106
all 18107
spec 613 1 2198
spec 612 5 18109
spec 18108 117 18110
spec 18070 17 18111
mp 303 18112 2198
mp 18032 18113 2198
= 17875 17
imp 18115 89
all 18116
imp 18117 89
= 118 17874
imp 18119 89
all 18120
imp 18121 89
+ 581 132
= 133 18123
imp 18124 89
all 18125
imp 18126 89
+ 18123 1
= 18128 5
imp 18129 89
all 18130
imp 18131 89
imp 18132 697
imp 18127 18133
spec 15205 4379 15206
spec 18134 5 18135
= 14640 4379
spec 18120 257 2198
spec 4336 257 4337
mp 18137 18138 18139
intro 18140
mp 18122 18136 18141
mp 18118 18142 2198
mp 122 18114 18143
imp 17206 256
imp 2491 18145
all 18146
all 18147
imp 18148 89
imp 3373 18149
imp 18150 89
imp 18151 89
all 18152
imp 18153 89
imp 18154 89
all 18155
imp 18156 89
spec 18155 1 2198
imp 794 18020
imp 1463 18159
all 18160
all 18161
imp 18162 89
imp 18006 18163
imp 18164 89
spec 17987 17 2198
mp 18006 2198 2198
= 257 17110
imp 18168 89
all 18169
imp 18170 89
imp 18171 89
imp 17108 18172
imp 18173 89
= 132 17110
imp 18175 89
all 18176
imp 18177 89
imp 18178 89
imp 17108 18179
imp 18180 89
imp 18174 18181
imp 11104 18182
= 257 754
imp 18184 89
all 18185
imp 18186 89
imp 18187 89
imp 751 18188
imp 18189 89
imp 18087 18190
imp 2491 18191
all 18192
spec 18193 5 2198
spec 18183 1 18194
mp 1463 18195 2198
* 361 785
s 18197
= 7 18198
imp 18199 89
all 18200
imp 18201 89
* 1 18198
+ 18203 5
= 2450 18204
imp 18205 89
all 18206
imp 18207 89
imp 18208 89
imp 18202 18209
imp 18210 89
imp 18211 18174
imp 11104 18212
imp 17206 18087
imp 2491 18214
all 18215
spec 18216 5 2198
spec 18213 1 18217
mp 1463 18218 2198
mp 794 18219 2198
mp 18013 18196 18220
intro 18221
intro 18222
gen 18223
gen 18224
mp 18162 18167 18225
intro 18226
mp 18165 18166 18227
intro 18228
mp 17989 18158 18229
intro 18230
intro 18231
mp 18024 2198 2198
intro 18233
intro 18234
mp 18026 2198 18235
intro 18236
dne 18237
mp 18024 18232 18238
intro 18239
intro 18167
intro 18241
mp 18026 2198 18242
intro 18243
dne 18244
mp 18006 18240 18245
intro 18246
mp 18027 18247 2198
mp 18157 2198 18248
intro 18249
gen 18250
mp 18029 18144 18251
intro 18252
dne 18253
mp 17992 2198 18254
intro 18255
gen 18256
mp 17909 17979 18257
intro 18258
dne 18259
intro 18260
mp 17865 2198 2198
intro 18262
intro 18263
mp 17867 2198 18264
intro 18265
dne 18266
mp 17865 18261 18267
intro 18268
mp 17861 2198 2198
intro 18270
intro 18271
mp 17867 2198 18272
intro 18273
dne 18274
mp 17861 18269 18275
intro 18276
mp 17868 2198 2198
intro 18278
intro 18279
mp 17870 2198 18280
intro 18281
dne 18282
mp 17868 18277 18283
intro 18284
mp 307 2198 2198
intro 18286
intro 18287
mp 17870 2198 18288
intro 18289
dne 18290
mp 307 18285 18291
intro 18292
mp 17871 18293 2198
mp 17903 2198 18294
intro 18295
gen 18296
mp 17873 17890 18297
intro 18298
dne 18299
gen 18300
gen 18301
gen 18302
gen 18303
mp 778 17858 18304
intro 18305
imp 761 18020
imp 12858 18307
all 18308
all 18309
imp 18310 89
all 18311
imp 18312 89
imp 342 18313
all 18314
spec 18314 5 2198
mp 7871 18316 7913
intro 18317
= 174 623
imp 18319 89
all 18320
imp 18321 89
imp 18322 18307
all 18323
all 18324
imp 18325 89
all 18326
imp 18327 89
imp 485 18328
imp 18314 18329
all 18330
imp 241 713
all 18332
all 18333
imp 18334 89
all 18335
imp 18336 89
imp 9698 18337
ind 18314
= 0 249
imp 18340 89
all 18341
imp 18342 89
imp 18343 89
imp 247 18344
imp 18345 89
imp 16847 18346
imp 241 18347
all 18348
all 18349
spec 18335 0 2198
= 727 0
imp 18352 89
all 18353
imp 18354 89
imp 102 3856
imp 18355 18356
spec 7626 0 7627
spec 18357 5 18358
mp 241 18359 2198
spec 102 5 2198
mp 9698 18360 18361
mp 7618 7619 18362
intro 18363
dne 18364
intro 18365
intro 18366
gen 18367
gen 18368
mp 18350 18351 18369
intro 18370
intro 18371
mp 18338 18339 18372
mp 342 2198 2198
= 174 625
imp 18375 89
all 18376
imp 18377 89
imp 794 597
imp 18378 18379
all 18380
all 18381
imp 18382 89
all 18383
imp 18384 89
imp 17117 89
all 18386
imp 761 89
all 18388
imp 18389 89
= 785 249
imp 18391 89
all 18392
imp 18393 89
imp 18394 89
imp 247 18395
imp 18396 89
imp 18397 89
all 18398
imp 18399 89
all 18400
spec 398 257 2198
spec 18401 132 18402
spec 18390 5 18403
imp 17183 18094
imp 855 18405
all 18406
all 18407
imp 18408 89
all 18409
imp 18410 89
* 623 257
s 18412
= 174 18413
imp 18414 89
all 18415
imp 18416 89
* 1 18413
+ 18418 17
= 5 18419
imp 18420 89
all 18421
imp 18422 89
imp 18423 89
imp 18417 18424
imp 18425 89
imp 18190 18094
imp 745 18427
all 18428
all 18429
imp 18430 89
imp 18426 18431
imp 18432 89
imp 18433 89
all 18434
= 59 574
imp 18436 89
all 18437
imp 18438 89
imp 2254 18439
imp 307 18440
all 18441
* 625 574
s 18443
= 174 18444
imp 18445 89
all 18446
imp 18447 89
* 1 18444
+ 18449 17
= 5 18450
imp 18451 89
all 18452
imp 18453 89
imp 18454 89
imp 18448 18455
imp 18456 89
= 574 787
imp 18458 89
all 18459
imp 18460 89
imp 18461 89
imp 784 18462
imp 18463 89
= 117 787
imp 18465 89
all 18466
imp 18467 89
imp 18468 89
imp 784 18469
imp 18470 89
imp 18464 18471
imp 1463 18472
all 18473
all 18474
imp 18475 89
imp 18457 18476
imp 18477 89
imp 18478 89
all 18479
imp 18480 89
imp 2254 18481
imp 18442 18482
imp 1287 18483
= 59 581
imp 18485 89
all 18486
imp 18487 89
imp 342 18488
imp 307 18489
all 18490
= 5 17693
imp 18492 89
all 18493
imp 18494 89
imp 18495 89
imp 17692 18496
imp 18497 89
= 581 17176
imp 18499 89
all 18500
imp 18501 89
imp 18502 89
imp 17174 18503
imp 18504 89
= 117 17176
imp 18506 89
all 18507
imp 18508 89
imp 18509 89
imp 17174 18510
imp 18511 89
imp 18505 18512
imp 573 18513
all 18514
all 18515
imp 18516 89
imp 18498 18517
imp 18518 89
imp 18519 89
all 18520
imp 18521 89
imp 2290 18522
imp 18491 18523
imp 3173 18524
all 18525
= 752 583
imp 18527 89
all 18528
imp 18529 89
imp 18530 89
imp 580 18531
imp 18532 89
imp 18533 597
imp 573 18534
all 18535
all 18536
imp 18537 89
imp 569 18538
imp 18539 89
imp 18540 89
all 18541
imp 18542 89
imp 342 18543
imp 562 18544
imp 555 18545
all 18546
all 18547
spec 613 5 2198
spec 18548 117 18549
spec 18526 17 18550
spec 18484 1 18551
mp 422 18552 2198
imp 2395 18439
imp 307 18554
spec 18555 1 2198
mp 307 18556 2198
= 133 574
imp 18558 89
all 18559
imp 18560 89
= 25 257
imp 18562 89
all 18563
imp 18564 89
imp 7461 113
imp 18565 18566
spec 130 1 2198
spec 129 117 18568
spec 18567 257 18569
mp 426 18570 2198
mp 18561 18571 2198
mp 2290 18557 18572
intro 18573
intro 18574
gen 18575
mp 433 18553 18576
= 2553 132
imp 18578 89
all 18579
imp 18580 89
imp 11108 113
imp 17323 18582
spec 129 574 18568
spec 18583 117 18584
* 623 581
s 18586
= 7 18587
imp 18588 89
all 18589
imp 18590 89
* 1 18587
+ 18592 5
= 752 18593
imp 18594 89
all 18595
imp 18596 89
imp 18597 89
imp 18591 18598
imp 18599 89
imp 18600 2449
= 8 785
imp 18602 89
all 18603
imp 18604 89
imp 794 18605
all 18606
= 8 2450
imp 18608 89
all 18609
imp 18610 89
imp 17681 18611
all 18612
all 18613
spec 618 574 2198
spec 18614 257 18615
spec 18607 17 18616
spec 18601 1 18617
mp 17117 18618 2198
mp 2395 18585 18619
mp 18581 18620 2198
mp 426 18577 18621
imp 17206 18471
imp 5618 18623
all 18624
all 18625
imp 18626 89
all 18627
imp 18628 89
spec 18627 1 2198
imp 13162 89
= 727 581
imp 18632 89
all 18633
imp 18634 89
= 574 17794
imp 18636 89
all 18637
imp 18638 89
imp 18639 89
imp 17793 18640
imp 18641 89
= 132 17794
imp 18643 89
all 18644
imp 18645 89
imp 18646 89
imp 17793 18647
imp 18648 89
imp 18642 18649
imp 18635 18650
= 257 17176
imp 18652 89
all 18653
imp 18654 89
imp 18655 89
imp 17174 18656
imp 18657 89
imp 18505 18658
imp 1823 18659
all 18660
spec 18661 5 2198
spec 18651 1 18662
mp 745 18663 2198
* 361 2450
s 18665
= 7 18666
imp 18667 89
all 18668
imp 18669 89
* 1 18666
+ 18671 5
= 2323 18672
imp 18673 89
all 18674
imp 18675 89
imp 18676 89
imp 18670 18677
imp 18678 89
imp 18679 18642
imp 18635 18680
imp 17230 18505
imp 1823 18682
all 18683
spec 18684 5 2198
spec 18681 1 18685
mp 745 18686 2198
mp 17183 18687 2198
mp 18190 18664 18688
intro 18689
spec 17325 257 17326
mp 855 3850 2198
mp 3839 18691 18692
mp 18631 18693 2198
mp 745 18690 18694
mp 18094 2198 18695
intro 18696
* 6 752
s 18698
= 174 18699
imp 18700 89
all 18701
imp 18702 89
* 1 18699
+ 18704 17
= 132 18705
imp 18706 89
all 18707
imp 18708 89
imp 18709 89
imp 18703 18710
imp 18711 89
subst 966 5 257 2198 3922
* 851 785
s 18714
= 7 18715
imp 18716 89
all 18717
imp 18718 89
* 1 18715
+ 18720 5
= 2450 18721
imp 18722 89
all 18723
imp 18724 89
imp 18725 89
imp 18719 18726
imp 18727 89
* 2255 752
s 18729
= 7 18730
imp 18731 89
all 18732
imp 18733 89
* 1 18730
+ 18735 5
= 132 18736
imp 18737 89
all 18738
imp 18739 89
imp 18740 89
imp 18734 18741
imp 18742 89
= 624 18715
imp 18744 89
all 18745
imp 18746 89
+ 18720 132
= 2450 18748
imp 18749 89
all 18750
imp 18751 89
imp 18752 89
imp 18747 18753
imp 18754 89
* 2255 2450
s 18756
= 2157 18757
imp 18758 89
all 18759
imp 18760 89
* 1 18757
+ 18762 257
= 2323 18763
imp 18764 89
all 18765
imp 18766 89
imp 18767 89
imp 18761 18768
imp 18769 89
= 7 18757
imp 18771 89
all 18772
imp 18773 89
+ 18762 5
= 2323 18775
imp 18776 89
all 18777
imp 18778 89
imp 18779 89
imp 18774 18780
imp 18781 89
imp 18782 7462
imp 18770 18783
* 2291 2323
s 18785
= 174 18786
imp 18787 89
all 18788
imp 18789 89
* 1 18786
+ 18791 17
= 2356 18792
imp 18793 89
all 18794
imp 18795 89
imp 18796 89
imp 18790 18797
imp 18798 89
= 7 18786
imp 18800 89
all 18801
imp 18802 89
+ 18791 5
= 2356 18804
imp 18805 89
all 18806
imp 18807 89
imp 18808 89
imp 18803 18809
imp 18810 89
imp 18811 109
imp 18799 18812
all 18813
* 361 2356
s 18815
= 174 18816
imp 18817 89
all 18818
imp 18819 89
* 1 18816
+ 18821 17
= 3089 18822
imp 18823 89
all 18824
imp 18825 89
imp 18826 89
imp 18820 18827
imp 18828 89
= 7 18816
imp 18830 89
all 18831
imp 18832 89
+ 18821 5
= 3089 18834
imp 18835 89
all 18836
imp 18837 89
imp 18838 89
imp 18833 18839
imp 18840 89
imp 18841 109
imp 18829 18842
all 18843
all 18844
= 3174 524
imp 18846 89
all 18847
imp 18848 89
imp 18849 89
imp 522 18850
imp 18851 89
= 3174 679
imp 18853 89
all 18854
imp 18855 89
imp 18856 89
imp 678 18857
imp 18858 89
imp 18859 109
imp 18852 18860
all 18861
all 18862
all 18863
spec 692 785 2198
spec 18864 752 18865
spec 18845 257 18866
spec 18814 117 18867
spec 18784 1 18868
mp 18755 18869 2198
mp 18728 18870 2198
subst 18743 117 1 18871 2198
intro 18872
* 6 2450
s 18874
= 174 18875
imp 18876 89
all 18877
imp 18878 89
* 1 18875
+ 18880 17
= 2323 18881
imp 18882 89
all 18883
imp 18884 89
imp 18885 89
imp 18879 18886
imp 18887 89
refl 257
law 18889
subst 15357 257 5 18713 18890
subst 18888 5 257 18891 2198
mp 18728 18873 18892
subst 18712 257 5 18713 18893
mp 18094 2198 18894
intro 18895
mp 18631 18697 18896
intro 18897
dne 18898
intro 18899
intro 18900
gen 18901
gen 18902
mp 18408 18630 18903
intro 18904
intro 18905
mp 18430 2198 2198
intro 18907
intro 18908
mp 18432 2198 18909
intro 18910
dne 18911
mp 18430 18906 18912
intro 18913
mp 18426 2198 2198
intro 18915
intro 18916
mp 18432 2198 18917
intro 18918
dne 18919
mp 18426 18914 18920
intro 18921
mp 18433 18922 2198
mp 18629 2198 18923
intro 18924
gen 18925
mp 18435 18622 18926
intro 18927
dne 18928
mp 18411 2198 18929
intro 18930
gen 18931
mp 18387 18404 18932
intro 18933
dne 18934
mp 18385 2198 18935
intro 18936
gen 18937
mp 18312 18374 18938
intro 18939
dne 18940
intro 18941
imp 191 113
imp 14672 18943
spec 129 198 18568
spec 18944 17 18945
spec 107 1 2198
mp 107 18946 18947
mp 485 18948 2198
mp 342 18942 18949
intro 18950
intro 18951
gen 18952
mp 18331 18373 18953
mp 18315 18318 18954
intro 18955
intro 18956
intro 18957
gen 18958
gen 18959
gen 18960
gen 18961
mp 726 18306 18962
intro 18963
+ 532 5
= 18965 257
imp 18966 89
all 18967
imp 18968 89
imp 18969 89
imp 678 18970
imp 18971 89
+ 532 17
= 18973 257
imp 18974 89
all 18975
imp 18976 89
imp 18977 89
imp 522 18978
imp 18979 89
= 727 18413
imp 18981 89
all 18982
imp 18983 89
* 18413 1
+ 18985 117
= 18986 574
imp 18987 89
all 18988
imp 18989 89
imp 18990 89
imp 18984 18991
imp 18992 89
= 7 18413
imp 18994 89
all 18995
imp 18996 89
+ 18985 5
= 18998 574
imp 18999 89
all 19000
imp 19001 89
imp 19002 89
imp 18997 19003
imp 19004 89
imp 19005 1113
imp 18993 19006
* 18444 1
+ 19008 17
= 19009 581
imp 19010 89
all 19011
imp 19012 89
imp 19013 89
imp 18448 19014
imp 19015 89
= 7 18444
imp 19017 89
all 19018
imp 19019 89
+ 19008 5
= 19021 581
imp 19022 89
all 19023
imp 19024 89
imp 19025 89
imp 19020 19026
imp 19027 89
imp 19028 109
imp 19016 19029
all 19030
= 649 752
imp 19032 89
all 19033
imp 19034 89
imp 19035 89
imp 648 19036
imp 19037 89
= 367 752
imp 19039 89
all 19040
imp 19041 89
imp 19042 89
imp 365 19043
imp 19044 89
imp 19045 109
imp 19038 19046
all 19047
all 19048
spec 668 132 2198
spec 19049 242 19050
spec 19031 5 19051
spec 19007 1 19052
+ 18418 5
= 574 19054
imp 19055 89
all 19056
imp 19057 89
imp 19058 89
imp 18997 19059
imp 19060 89
imp 19061 19005
* 576 1
+ 19063 5
= 19064 581
imp 19065 89
all 19066
imp 19067 89
imp 19068 89
imp 580 19069
imp 19070 89
imp 590 19071
all 19072
= 752 249
imp 19074 89
all 19075
imp 19076 89
imp 19077 89
imp 247 19078
imp 19079 89
= 381 752
imp 19081 89
all 19082
imp 19083 89
imp 19084 89
imp 247 19085
imp 19086 89
imp 19080 19087
all 19088
all 19089
spec 673 132 2198
spec 19090 117 19091
spec 19073 17 19092
spec 19062 5 19093
mp 531 19094 2198
mp 18980 19053 19095
spec 19062 1 19093
mp 686 19097 2198
mp 18972 19096 19098
intro 19099
intro 19100
gen 19101
gen 19102
gen 19103
gen 19104
gen 19105
mp 693 18964 19106
intro 19107
mp 247 2198 2198
intro 19109
intro 19110
mp 255 2198 19111
intro 19112
dne 19113
mp 247 2198 19114
mp 253 2198 2198
intro 19116
intro 19117
mp 255 2198 19118
intro 19119
dne 19120
spec 18975 1 2198
* 490 5
+ 19123 17
= 19124 1
subst 12151 132 249 2198 15762
= 19124 42
= 532 523
spec 66 243 2198
spec 19128 1 19129
refl 381
law 19131
subst 19127 380 248 19130 19132
subst 19125 249 132 19126 19133
mp 382 19122 19134
intro 19135
mp 18977 2198 19136
intro 19137
gen 19138
mp 252 19121 19139
intro 19140
dne 19141
mp 385 19115 19142
intro 19143
intro 19144
gen 19145
gen 19146
gen 19147
gen 19148
mp 674 19108 19149
intro 19150
imp 635 89
all 19152
+ 630 17
= 631 19154
= 6304 4335
= 132 117
imp 19156 19157
spec 15755 17 15756
spec 19158 630 19159
+ 10918 132
= 19161 1
+ 4150 117
+ 10918 117
= 19163 19164
= 727 625
imp 19166 89
all 19167
imp 19168 89
= 624 851
imp 19170 89
all 19171
imp 19172 89
+ 1483 117
= 19174 574
+ 4150 132
= 19176 574
imp 19177 209
imp 19175 19178
imp 19173 19179
= 2157 2255
imp 19181 89
all 19182
imp 19183 89
+ 1827 132
= 19185 581
+ 4156 257
= 19187 581
imp 19188 209
imp 19186 19189
imp 19184 19190
all 19191
= 2220 2291
imp 19193 89
all 19194
imp 19195 89
+ 2495 257
= 19197 752
+ 4166 17
= 19199 752
imp 19200 209
imp 19198 19201
imp 19196 19202
all 19203
all 19204
= 624 2396
imp 19206 89
all 19207
imp 19208 89
+ 2686 117
= 19210 785
+ 4226 17
= 19212 785
imp 19213 209
imp 19211 19214
imp 19209 19215
all 19216
all 19217
all 19218
all 15686
spec 643 257 2198
spec 19220 132 19221
spec 19219 17 19222
spec 19205 117 19223
spec 19192 1 19224
spec 19180 5 19225
mp 19169 19226 2198
mp 635 19227 2198
mp 632 19228 2198
mp 113 14523 19229
= 2157 851
imp 19231 89
all 19232
imp 19233 89
= 19161 574
= 19163 574
imp 19236 342
imp 19235 19237
imp 19234 19238
= 2220 2255
imp 19240 89
all 19241
imp 19242 89
+ 1827 257
= 19244 581
+ 4156 132
= 19246 581
imp 19247 209
imp 19245 19248
imp 19243 19249
all 19250
= 2256 2291
imp 19252 89
all 19253
imp 19254 89
+ 2495 574
= 19256 752
imp 19257 19201
imp 19255 19258
all 19259
all 19260
spec 19219 117 19222
spec 19261 17 19262
spec 19251 5 19263
spec 19239 1 19264
mp 629 19265 2198
mp 632 19266 2198
mp 635 19267 2198
mp 209 19230 19268
subst 966 5 1 19269 3922
subst 986 1 5 19270 5600
refl 19154
law 19272
subst 19165 5 1 19271 19273
= 1 19174
refl 634
law 19276
subst 19275 634 257 2198 19277
subst 2863 634 19154 19274 19278
subst 19162 257 19154 19279 2198
mp 19155 19160 19280
mp 1898 2198 19281
intro 19282
gen 19283
mp 19153 2198 19284
intro 19285
dne 19286
mp 37 2198 19287
intro 19288
gen 19289
mp 652 2198 19290
intro 19291
dne 19292
intro 19293
mp 660 2198 2198
intro 19295
intro 19296
mp 662 2198 19297
intro 19298
dne 19299
mp 660 19294 19300
intro 19301
mp 365 2198 2198
intro 19303
intro 19304
mp 662 2198 19305
intro 19306
dne 19307
mp 365 19302 19308
intro 19309
mp 663 19310 2198
intro 19311
mp 653 2198 2198
intro 19313
intro 19314
mp 655 2198 19315
intro 19316
dne 19317
mp 653 19312 19318
intro 19319
intro 16645
intro 19321
mp 655 2198 19322
intro 19323
dne 19324
mp 648 19320 19325
intro 19326
mp 656 19327 2198
intro 19328
intro 19329
gen 19330
gen 19331
gen 19332
gen 19333
mp 669 19151 19334
intro 19335
s 19161
+ 19337 1
= 19338 19161
imp 19339 89
all 19340
imp 19341 89
spec 186 631 2198
+ 19174 1
= 19344 19161
imp 19345 89
all 19346
imp 19347 89
= 19338 19174
imp 19349 89
all 19350
imp 19351 89
+ 11267 257
s 19353
+ 19354 1
+ 9590 132
= 19355 19356
imp 19357 89
all 19358
imp 19359 89
+ 19356 1
= 19361 5
imp 19362 89
all 19363
imp 19364 89
= 19355 5
imp 19366 89
all 19367
imp 19368 89
imp 19365 19369
imp 19360 19370
* 2255 132
+ 19372 574
s 19373
+ 19374 1
= 19375 17
imp 19376 89
all 19377
imp 19378 89
= 19375 5
imp 19380 89
all 19381
imp 19382 89
imp 113 19383
imp 19379 19384
all 19385
s 631
spec 130 19387 2198
spec 19386 634 19388
spec 19371 631 19389
+ 10918 625
+ 19391 1
= 19392 19174
imp 19393 89
all 19394
imp 19395 89
= 19338 19391
imp 19397 89
all 19398
imp 19399 89
+ 11267 851
= 19355 19401
imp 19402 89
all 19403
imp 19404 89
+ 19401 1
= 19406 5
imp 19407 89
all 19408
imp 19409 89
imp 19410 19369
imp 19405 19411
+ 630 623
spec 19386 19413 19388
spec 19412 634 19414
+ 10918 623
+ 19416 1
= 19417 19391
imp 19418 89
all 19419
imp 19420 89
= 19338 19416
imp 19422 89
all 19423
imp 19424 89
+ 11267 625
= 19355 19426
imp 19427 89
all 19428
imp 19429 89
+ 19426 1
= 19431 5
imp 19432 89
all 19433
imp 19434 89
imp 19435 19369
imp 19430 19436
+ 630 361
spec 19386 19438 19388
spec 19437 19413 19439
= 19387 19438
= 19337 1
imp 19442 19369
spec 115 19387 2198
spec 19443 19438 19444
= 1 19416
addS 630 117
law 19447
refl 19438
law 19449
subst 19446 19438 19387 19448 19450
mp 19441 19445 19451
mp 19425 19440 19452
+ 10918 1
= 19454 10918
imp 19455 89
all 19456
imp 19457 89
+ 11267 1
= 19459 11267
imp 19460 89
all 19461
imp 19462 89
+ 11267 5
= 19431 19464
imp 19465 89
all 19466
imp 19467 89
imp 7610 19468
imp 19463 19469
+ 19372 1
= 19471 19372
imp 19472 89
all 19473
imp 19474 89
+ 19372 17
+ 19476 1
+ 19372 5
= 19477 19478
imp 19479 89
all 19480
imp 19481 89
imp 113 19482
imp 19475 19483
all 19484
+ 17495 1
= 19486 117
imp 19487 89
all 19488
imp 19489 89
+ 17495 17
+ 19491 1
= 19492 140
imp 19493 89
all 19494
imp 19495 89
imp 113 19496
imp 19490 19497
all 19498
all 19499
spec 149 630 2198
spec 19500 630 19501
spec 19485 361 19502
spec 19470 623 19503
spec 97 630 2198
mp 19458 19504 19505
mp 629 19506 2198
mp 19421 19453 19507
mp 19400 19415 19508
+ 1483 1
= 19510 19174
imp 19511 89
all 19512
imp 19513 89
= 19392 1483
imp 19515 89
all 19516
imp 19517 89
= 19406 9590
imp 19519 89
all 19520
imp 19521 89
= 9591 5
imp 19523 89
all 19524
imp 19525 89
imp 19526 19410
imp 19522 19527
+ 19372 2255
+ 19529 1
= 19530 17
imp 19531 89
all 19532
imp 19533 89
= 19530 5
imp 19535 89
all 19536
imp 19537 89
imp 113 19538
imp 19534 19539
all 19540
spec 130 19413 2198
spec 19541 633 19542
spec 19528 634 19543
* 625 173
+ 19545 1
= 19546 1483
imp 19547 89
all 19548
imp 19549 89
= 19392 19545
imp 19551 89
all 19552
imp 19553 89
* 851 361
= 19406 19555
imp 19556 89
all 19557
imp 19558 89
+ 19555 1
= 19560 5
imp 19561 89
all 19562
imp 19563 89
imp 19564 19410
imp 19559 19565
* 623 6
spec 19541 19567 19542
spec 19566 633 19568
= 19413 19567
= 19391 1
imp 19571 19410
spec 115 19413 2198
spec 19572 19567 19573
= 1 19545
mulS 623 5
law 19576
refl 19567
law 19578
subst 19575 19567 19413 19577 19579
mp 19570 19574 19580
mp 19554 19569 19581
= 19560 1827
imp 19583 89
all 19584
imp 19585 89
imp 3856 19586
imp 11266 19587
= 2256 2255
imp 19589 89
all 19590
imp 19591 89
= 9600 2495
imp 19593 89
all 19594
imp 19595 89
imp 113 19596
imp 19592 19597
all 19598
= 2292 117
imp 19600 89
all 19601
imp 19602 89
* 2291 17
+ 19604 1
= 19605 153
imp 19606 89
all 19607
imp 19608 89
imp 113 19609
imp 19603 19610
all 19611
all 19612
spec 162 623 2198
spec 19613 623 19614
spec 19599 6 19615
spec 19588 1 19616
mp 11262 19617 11300
mp 191 19618 2198
mp 19550 19582 19619
mp 19518 19544 19620
= 634 634
spec 19512 17 2198
mp 19622 19623 19277
intro 19624
mp 19514 19621 19625
mp 19396 19509 19626
mp 19352 19390 19627
= 634 631
= 19174 1
imp 19630 19365
spec 115 634 2198
spec 19631 631 19632
= 1 19161
refl 631
law 19635
subst 19634 631 257 2198 19636
subst 19630 257 631 19637 2198
mp 19629 19633 19638
mp 19348 19628 19639
mp 19342 19343 19640
intro 19641
mp 191 19642 9628
intro 19643
dne 19644
intro 19645
intro 19646
intro 19647
gen 19648
gen 19649
gen 19650
gen 19651
gen 19652
gen 19653
mp 644 19336 19654
intro 19655
imp 986 89
spec 214 5 11402
mp 209 19658 16211
subst 986 1 5 2198 5600
mp 109 7599 19660
mp 113 2198 19661
intro 19662
mp 19657 19659 19663
intro 19664
gen 19665
gen 19666
mp 622 19656 19667
intro 19668
+ 5 248
= 19670 132
spec 18563 248 2198
* 5 490
+ 17 19673
= 19674 1
spec 4645 248 4646
subst 19675 249 132 19126 19676
mp 19671 19672 19677
intro 19678
mp 18565 2198 19679
intro 19680
gen 19681
mp 252 19121 19682
intro 19683
dne 19684
intro 19685
gen 19686
gen 19687
gen 19688
gen 19689
mp 619 19669 19690
intro 19691
s 15710
* 19693 1
* 18413 17
s 19695
= 19694 19696
imp 19697 89
all 19698
imp 19699 89
imp 919 19700
all 19701
imp 19702 89
all 19703
imp 209 430
imp 307 19705
all 19706
* 6 574
s 19708
* 19709 1
* 17104 17
s 19711
= 19710 19712
imp 19713 89
all 19714
imp 19715 89
imp 485 19716
all 19717
imp 19718 89
all 19719
imp 19720 89
imp 19707 19721
imp 422 19722
spec 504 17 2198
spec 19723 5 19724
mp 555 19725 2198
mp 562 19726 2198
+ 18418 117
= 5 19728
imp 19729 89
all 19730
imp 19731 89
imp 19732 89
imp 18984 19733
imp 19734 89
imp 761 18094
imp 745 19736
all 19737
all 19738
imp 19739 89
imp 19735 19740
imp 19741 89
imp 19742 89
all 19743
imp 19744 89
s 19123
* 489 257
+ 19747 17
* 19746 19748
+ 257 19749
= 19750 524
imp 19751 89
all 19752
imp 19753 89
imp 19754 89
imp 522 19755
imp 19756 89
* 18444 117
s 19758
* 18443 581
+ 19760 132
* 19759 19761
+ 581 19762
= 19763 583
imp 19764 89
all 19765
imp 19766 89
imp 19767 89
imp 580 19768
imp 19769 89
imp 590 19770
imp 573 19771
all 19772
all 19773
imp 19774 89
imp 19757 19775
imp 19776 89
s 380
* 242 132
+ 19779 5
* 19778 19780
+ 132 19781
spec 19743 19782 2198
= 25 489
imp 19784 89
all 19785
imp 19786 89
imp 126 3847
spec 180 5 2198
spec 19788 242 19789
= 133 489
imp 19791 89
all 19792
imp 19793 89
= 25 132
imp 19795 89
all 19796
imp 19797 89
imp 7461 126
imp 15634 19799
spec 14685 117 14686
spec 19800 242 19801
mp 19798 19802 2198
+ 2591 1
= 19804 489
imp 19805 89
all 19806
imp 19807 89
= 133 2591
imp 19809 89
all 19810
imp 19811 89
= 2570 5
imp 19813 89
all 19814
imp 19815 89
imp 19816 7461
imp 2578 19817
spec 9938 7788 9939
spec 19818 242 19819
= 117 7788
spec 9965 7788 9966
= 1 2591
spec 56 117 2198
refl 7788
law 19825
subst 19823 7788 117 19824 19826
mp 19821 19822 19827
mp 19812 19820 19828
= 2570 630
imp 19830 89
all 19831
imp 19832 89
imp 7461 19833
imp 12977 19834
= 294 625
imp 19836 89
all 19837
imp 19838 89
= 2643 1483
imp 19840 89
all 19841
imp 19842 89
imp 113 19843
imp 19839 19844
all 19845
spec 2658 173 2659
spec 19846 117 19847
spec 19835 117 19848
spec 298 17 2198
mp 12973 19849 19850
mp 10003 19851 10035
mp 19808 19829 19852
mp 19794 19803 19853
mp 19787 19790 19854
mp 522 2198 19855
* 1 19780
+ 19857 132
* 19858 243
+ 19859 5
= 19782 19860
spec 19752 19858 2198
s 532
* 19863 19748
+ 257 19864
* 1 19748
+ 19866 257
* 19867 490
+ 19868 17
= 19865 19869
s 18985
* 18412 574
+ 19872 5
* 19871 19873
+ 574 19874
* 1 19873
+ 19876 574
* 19877 18413
+ 19878 5
= 19875 19879
all 19880
s 19008
* 18443 17
+ 19883 5
* 19882 19884
+ 17 19885
* 1 19884
+ 19887 17
* 19888 18444
+ 19889 5
= 19886 19890
all 19891
all 19892
spec 517 242 2198
spec 19893 132 19894
spec 19881 5 19895
spec 19870 1 19896
mp 19861 19862 19897
intro 19898
mp 19754 19856 19899
intro 19900
mp 19757 2198 19901
= 19063 19762
imp 19903 89
all 19904
imp 19905 89
* 17656 1
= 19907 5
imp 19908 89
all 19909
imp 19910 89
+ 752 5
= 19912 17693
imp 19913 89
all 19914
imp 19915 89
imp 19916 89
imp 17692 19917
imp 19918 89
imp 19911 19919
imp 17700 19920
+ 19872 117
* 19696 19922
= 174 17702
imp 19924 89
all 19925
imp 19926 89
+ 17707 17
= 785 19928
imp 19929 89
all 19930
imp 19931 89
imp 19932 89
imp 19927 19933
imp 19934 89
* 17702 1
= 19936 5
imp 19937 89
all 19938
imp 19939 89
+ 785 5
= 19941 19928
imp 19942 89
all 19943
imp 19944 89
imp 19945 89
imp 19927 19946
imp 19947 89
imp 19940 19948
imp 19935 19949
all 19950
= 174 18198
imp 19952 89
all 19953
imp 19954 89
+ 18203 17
= 2450 19956
imp 19957 89
all 19958
imp 19959 89
imp 19960 89
imp 19955 19961
imp 19962 89
* 18198 1
= 19964 5
imp 19965 89
all 19966
imp 19967 89
+ 2450 5
= 19969 19956
imp 19970 89
all 19971
imp 19972 89
imp 19973 89
imp 19955 19974
imp 19975 89
imp 19968 19976
imp 19963 19977
all 19978
all 19979
= 2323 524
imp 19981 89
all 19982
imp 19983 89
imp 19984 89
imp 522 19985
imp 19986 89
+ 2323 5
= 19988 524
imp 19989 89
all 19990
imp 19991 89
imp 19992 89
imp 522 19993
imp 19994 89
imp 536 19995
imp 19987 19996
all 19997
all 19998
all 19999
spec 550 574 2198
spec 20000 257 20001
spec 19980 5 20002
spec 19951 1 20003
spec 19921 19923 20004
mp 590 20005 2198
= 19063 19759
imp 20007 89
all 20008
imp 20009 89
* 851 581
s 20011
* 20012 132
s 20013
= 19907 20014
imp 20015 89
all 20016
imp 20017 89
* 20014 5
= 19907 20019
imp 20020 89
all 20021
imp 20022 89
imp 20018 20023
= 19936 17
imp 20025 89
all 20026
imp 20027 89
= 19936 69
imp 20029 89
all 20030
imp 20031 89
imp 20028 20032
all 20033
spec 327 19693 2198
spec 20034 19696 20035
spec 20024 19922 20036
* 6 581
s 20038
* 20039 1
= 20040 20014
imp 20041 89
all 20042
imp 20043 89
imp 13223 20044
spec 20045 5 2198
mp 573 20046 2198
mp 20010 20037 20047
mp 19906 20006 20048
intro 20049
intro 20050
gen 20051
gen 20052
mp 19774 19902 20053
intro 20054
mp 19777 19783 20055
intro 20056
mp 19745 2198 20057
intro 20058
gen 20059
mp 19704 19727 20060
intro 20061
dne 20062
intro 20063
intro 20064
intro 20065
gen 20066
gen 20067
gen 20068
gen 20069
mp 614 19692 20070
intro 20071
mp 522 2198 2198
intro 20073
intro 20074
mp 530 2198 20075
intro 20076
dne 20077
mp 522 2198 20078
mp 528 2198 2198
intro 20080
intro 20081
mp 530 2198 20082
intro 20083
dne 20084
= 4399 19728
imp 20086 89
all 20087
imp 20088 89
= 18985 17
imp 20090 89
all 20091
+ 581 117
+ 18449 132
= 20093 20094
imp 20095 89
all 20096
imp 20097 89
* 8 18413
+ 20099 117
= 4399 20100
spec 20096 8 2198
* 18 18444
+ 20103 132
= 4335 20104
* 5 18413
+ 20106 117
subst 2760 574 20107 2198 3651
* 17 18444
+ 20109 132
+ 20110 1
= 20111 20104
* 18444 5
= 1 20113
refl 18985
law 20115
subst 20114 18985 17 2198 20116
subst 947 17 18985 20117 5077
+ 20110 20113
= 20119 1
* 1 6147
* 5 6147
+ 258 117
+ 20122 20123
+ 5 20124
+ 5683 20125
+ 20121 20126
+ 1 20127
= 1 20104
= 20104 1
+ 20122 258
+ 5 20131
+ 5683 20132
+ 20121 20133
+ 1 20134
+ 20135 117
* 257 574
* 5 20137
* 17 20137
+ 20139 6328
+ 17 20140
+ 1610 20141
+ 20138 20142
+ 5 20143
+ 20144 132
= 20145 1
+ 20134 117
+ 1 20147
+ 20143 132
+ 5 20149
= 20150 8
= 20149 1
+ 20133 117
+ 20121 20153
+ 20142 132
+ 20138 20155
+ 20138 1
= 20156 20157
= 20155 1
+ 20132 117
+ 5683 20160
+ 20141 132
+ 1610 20162
= 20163 6289
= 20162 1
+ 20131 117
+ 5 20166
+ 20140 132
+ 17 20168
= 20169 25
+ 20140 1
+ 20139 6367
= 20171 20172
* 574 581
* 117 20174
+ 20175 5
+ 20176 1
+ 20175 8
= 20177 20178
all 20179
spec 23 20122 2198
spec 20180 258 20181
spec 20173 117 20182
refl 20167
law 20184
subst 20170 20166 20124 20183 20185
+ 20141 1
+ 17 20171
= 20187 20188
spec 4655 20131 4656
spec 20189 117 20190
subst 20165 20167 20125 20186 20191
refl 20161
law 20193
subst 20164 20160 20125 20192 20194
+ 20142 1
+ 1610 20187
= 20196 20197
spec 6763 20132 6764
spec 20198 117 20199
subst 20159 20161 20126 20195 20200
refl 20154
law 20202
subst 20158 20153 20126 20201 20203
+ 20143 1
+ 20138 20196
= 20205 20206
* 17 20174
+ 20208 5
+ 20209 1
+ 20208 8
= 20210 20211
all 20212
spec 23 20121 2198
spec 20213 20133 20214
spec 20207 117 20215
subst 20152 20154 20127 20204 20216
refl 20148
law 20218
subst 20151 20147 20127 20217 20219
+ 20144 1
+ 5 20205
= 20221 20222
spec 23 1 2198
spec 22 20134 20224
spec 20223 117 20225
subst 20146 20148 20128 20220 20226
= 20104 6304
= 20103 1
+ 6147 257
+ 51 20230
* 13 20231
+ 20137 574
+ 51 20233
* 14599 20234
= 20235 1
+ 20121 5683
+ 1 20237
+ 20238 20132
+ 20138 1610
+ 5 20240
+ 20241 20141
= 20242 1
+ 20237 20132
+ 1 20244
+ 20240 20141
+ 5 20246
= 20247 8
+ 20240 1
+ 20138 6289
= 20249 20250
spec 20213 5683 20214
spec 20251 20132 20252
refl 20245
law 20254
subst 20248 20244 20134 20253 20255
+ 20241 1
+ 5 20249
= 20257 20258
spec 22 20237 20224
spec 20259 20132 20260
subst 20243 20245 20135 20256 20261
* 1 20231
* 5 20231
+ 20263 20264
* 5 20234
* 17 20234
+ 20266 20267
= 20268 1
+ 20238 20264
+ 20241 20267
= 20271 20257
= 20267 1
* 5 20230
+ 5236 20274
* 17 20233
+ 10248 20276
= 20277 1
+ 5 20274
+ 17 20276
= 20280 25
+ 20137 1
* 17 20282
+ 20139 70
= 20283 20284
spec 11829 6147 11830
spec 20285 257 20286
refl 20279
law 20288
subst 20281 20274 20131 20287 20289
+ 1 20276
= 20277 20291
refl 20275
law 20293
subst 20292 5236 5 8759 20294
subst 20278 20279 20132 20290 20295
spec 11825 20230 11831
subst 20273 20275 20132 20296 20297
refl 20270
law 20299
subst 20272 20264 20132 20298 20300
+ 1 20267
= 20268 20302
= 20266 1
* 1 20230
+ 52 20305
* 5 20233
+ 5236 20307
= 20308 1
+ 1 20305
+ 5 20307
= 20311 8
* 5 20282
+ 20138 59
= 20313 20314
spec 73 6147 5489
spec 20315 257 20316
refl 20310
law 20318
subst 20312 20305 20237 20317 20319
+ 1 20307
= 20308 20321
refl 20306
law 20323
subst 20322 52 1 5242 20324
subst 20309 20310 20238 20320 20325
spec 5488 20230 5490
subst 20304 20306 20238 20326 20327
refl 20265
law 20329
subst 20303 20263 20238 20328 20330
subst 20269 20270 20239 20301 20331
* 14599 1
+ 59 70
= 20333 20334
spec 80 1 2198
spec 79 5 20336
spec 20335 20231 20337
subst 20236 20265 20239 20332 20338
subst 20236 20239 20135 20262 20339
* 13 18413
* 14599 18444
= 20342 20333
= 18444 1
+ 20230 51
+ 20233 51
= 20346 1
+ 51 257
+ 6147 20348
+ 20137 294
+ 51 20282
= 20350 20351
+ 20174 8
+ 20174 1
+ 5 20354
= 20353 20355
all 20356
spec 34 6147 2198
spec 20357 51 20358
spec 20352 257 20359
+ 6147 4289
+ 574 51
+ 20137 20362
= 20363 20282
spec 14261 51 14262
refl 20361
law 20366
subst 20364 4289 20348 20365 20367
+ 20233 1
+ 20137 2536
= 20369 20370
+ 20174 5
+ 20372 1
= 20373 20353
all 20374
spec 23 6147 2198
spec 20375 257 20376
spec 20371 51 20377
subst 20347 20361 20349 20368 20378
subst 20347 20349 20231 20360 20379
s 20230
= 1 20346
+ 20230 0
s 20383
+ 20233 0
s 20385
= 20386 198
add0 20230
law 20388
refl 20384
law 20390
subst 20387 20383 20230 20389 20391
addS 20230 0
law 20393
subst 20347 20384 20381 20392 20394
refl 20345
law 20396
subst 20382 20345 20381 20395 20397
= 18444 198
= 18443 1
* 4291 257
* 20348 574
= 20402 1
+ 257 6147
spec 14261 6147 14262
+ 2569 6147
+ 2579 20137
+ 1 20137
= 20407 20408
spec 56 257 2198
refl 20406
law 20411
subst 20409 2569 257 20410 20412
* 20348 1
+ 55 1158
= 20414 20415
spec 4690 132 4691
spec 20416 257 20417
subst 20403 20406 20404 20413 20418
subst 20403 20404 20230 20405 20419
= 18443 6200
refl 18412
law 20422
subst 20421 623 4291 4315 20423
subst 20400 20401 20230 20420 20424
refl 18413
law 20426
subst 20399 18412 20230 20425 20427
subst 20344 20381 20345 20398 20428
subst 20344 20345 20231 20380 20429
refl 20341
law 20431
subst 20343 18413 20231 20430 20432
= 20103 18449
refl 20099
law 20435
subst 20434 8 13 15990 20436
subst 20229 20341 20232 20433 20437
subst 20229 20232 20135 20340 20438
refl 20100
law 20440
subst 20228 20099 20135 20439 20441
subst 20130 20136 20128 20227 20442
subst 20129 20100 20128 20443 20441
+ 20125 20238
+ 6328 132
+ 20139 20446
+ 17 20447
+ 20448 20241
= 20449 1
+ 5683 20124
+ 20121 20451
+ 1 20452
+ 5 20453
+ 1610 20447
+ 20138 20455
+ 5 20456
+ 17 20457
= 20458 1
+ 5 20452
+ 1 20460
+ 17 20456
+ 5 20462
= 20463 8
= 20462 1
+ 5 20451
+ 20121 20466
+ 17 20455
+ 20138 20468
= 20469 20157
+ 17 6289
+ 1610 25
= 20471 20472
spec 4637 5683 4638
spec 20473 20124 20474
refl 20467
law 20476
subst 20470 20466 20126 20475 20477
+ 17 20157
+ 20138 25
= 20479 20480
spec 4637 20121 4638
spec 20481 20451 20482
subst 20465 20467 20127 20478 20483
refl 20461
law 20485
subst 20464 20460 20127 20484 20486
spec 4637 1 4638
spec 32 20452 20488
subst 20459 20461 20128 20487 20489
+ 20124 20238
+ 5 20491
+ 20447 20241
+ 17 20493
= 20494 25
= 20493 1
+ 5683 20123
+ 20121 20497
+ 1 20498
+ 20122 20499
+ 1610 20446
+ 20138 20501
+ 5 20502
+ 20139 20503
= 20504 1
+ 20122 20498
+ 1 20506
+ 20139 20502
+ 5 20508
= 20509 8
= 20508 1
+ 20122 20497
+ 20121 20512
+ 20139 20501
+ 20138 20514
= 20515 20157
+ 20139 6289
+ 20139 1
+ 1610 20518
= 20517 20519
+ 20175 1
+ 5 20521
= 20178 20522
all 20523
spec 34 20122 2198
spec 20524 5683 20525
spec 20520 20123 20526
refl 20513
law 20528
subst 20516 20512 20451 20527 20529
+ 20139 20157
+ 20138 20518
= 20531 20532
spec 20524 20121 20525
spec 20533 20497 20534
subst 20511 20513 20452 20530 20535
refl 20507
law 20537
subst 20510 20506 20452 20536 20538
+ 20139 8
+ 5 20518
= 20540 20541
spec 20524 1 20525
spec 20542 20498 20543
subst 20505 20507 20453 20539 20544
+ 20123 20238
+ 20122 20546
+ 20446 20241
+ 20139 20548
= 20549 20518
= 20548 1
+ 20121 6249
+ 1 20552
+ 258 20553
+ 20138 6251
+ 5 20555
+ 6328 20556
= 20557 1
+ 258 20552
+ 1 20559
+ 6328 20555
+ 5 20561
= 20562 8
= 20561 1
+ 258 6249
+ 20121 20565
+ 6328 6251
+ 20138 20567
= 20568 20157
+ 6328 6289
+ 1610 6367
= 20570 20571
+ 4443 1
+ 5 20573
= 6795 20574
all 20575
spec 34 258 2198
spec 20576 5683 20577
spec 20572 117 20578
refl 20566
law 20580
subst 20569 20565 20497 20579 20581
+ 6328 20157
+ 20138 6367
= 20583 20584
spec 20576 20121 20577
spec 20585 6249 20586
subst 20564 20566 20498 20582 20587
refl 20560
law 20589
subst 20563 20559 20498 20588 20590
+ 6328 8
+ 5 6367
= 20592 20593
spec 20576 1 20577
spec 20594 20552 20595
subst 20558 20560 20499 20591 20596
+ 117 20238
+ 258 20598
+ 132 20241
+ 6328 20600
= 20601 6367
= 20600 1
+ 117 20237
+ 1 20604
+ 132 20240
+ 5 20606
= 20607 8
= 20606 1
+ 20121 6303
+ 20138 6716
= 20611 20157
refl 20610
law 20613
subst 20612 6303 6249 6307 20614
+ 132 20157
+ 20138 133
= 20616 20617
+ 257 8
+ 5 2483
= 20619 20620
all 20621
spec 34 117 2198
spec 20622 20121 20623
spec 20618 5683 20624
subst 20609 20610 20552 20615 20625
refl 20605
law 20627
subst 20608 20604 20552 20626 20628
spec 20622 1 20623
spec 6710 20237 20630
subst 20603 20605 20553 20629 20631
refl 20599
law 20633
subst 20602 20598 20553 20632 20634
+ 20446 1
+ 6328 133
= 20636 20637
spec 6797 117 6798
spec 20638 20238 20639
subst 20551 20599 20554 20635 20640
subst 20551 20554 20499 20597 20641
refl 20547
law 20643
subst 20550 20546 20499 20642 20644
+ 20447 1
+ 20139 20636
= 20646 20647
spec 20180 20123 20181
spec 20648 20238 20649
subst 20496 20547 20500 20645 20650
subst 20496 20500 20453 20545 20651
refl 20492
law 20653
subst 20495 20491 20453 20652 20654
+ 20448 1
+ 17 20646
= 20656 20657
spec 4655 20124 4656
spec 20658 20238 20659
subst 20450 20492 20454 20655 20660
subst 20450 20454 20128 20490 20661
+ 20125 18985
+ 20448 20113
= 20664 20656
= 20113 1
* 20231 1
* 20234 5
= 20668 1
* 20230 1
+ 55 20670
* 20233 5
+ 223 20672
= 20673 1
+ 1 20670
+ 5 20672
= 20676 8
= 20672 1
* 6147 1
+ 20679 1158
* 20137 5
+ 20681 1313
= 20682 1
+ 20121 1158
+ 20138 1313
= 20685 20157
refl 20684
law 20687
subst 20686 1158 5683 6217 20688
= 20682 6739
= 20681 1
* 132 5683
* 257 1610
= 20693 1
* 4442 257
* 258 1
* 5 1158
= 20696 20697
spec 85 132 6211
spec 20698 257 20699
* 1071 257
* 1155 574
= 20702 6200
spec 6550 1 6551
refl 20701
law 20705
subst 20703 1071 4442 20704 20706
= 1 20702
all 6224
spec 86 132 2198
spec 20709 1 20710
spec 8946 257 20711
subst 20708 20701 20692 20712 20706
subst 20694 20701 20695 20707 20713
subst 20694 20695 20121 20700 20714
* 132 1158
* 257 1313
= 20717 1158
refl 20716
law 20719
subst 20718 1158 5683 6217 20720
* 20137 1
* 257 1315
= 20722 20723
spec 20709 257 20710
spec 20724 1 20725
subst 20691 20716 20692 20721 20726
subst 20691 20692 20121 20715 20727
refl 20680
law 20729
subst 20690 20679 20121 20728 20730
subst 20683 20684 20237 20689 20731
* 20233 1
+ 20722 1315
= 20733 20734
* 20372 1
* 20174 1
+ 20737 59
= 20736 20738
all 20739
spec 80 6147 2198
spec 20740 257 20741
spec 20735 1 20742
subst 20678 20680 20237 20732 20743
refl 20675
law 20745
subst 20677 20670 20237 20744 20746
+ 1 20672
= 20673 20748
refl 20671
law 20750
subst 20749 55 1 5347 20751
subst 20674 20675 20238 20747 20752
* 20234 1
+ 55 20733
= 20754 20755
spec 4690 20230 4691
spec 20756 1 20757
subst 20669 20671 20238 20753 20758
= 20113 64
subst 20760 18413 20231 20430 20116
subst 20666 20667 20238 20759 20761
refl 20663
law 20763
subst 20665 18985 20238 20762 20764
+ 1 20113
= 20119 20766
= 20110 1
= 20110 6304
= 20109 1
= 20109 70
refl 20106
law 20772
subst 20771 18413 20231 20430 20773
subst 20770 20264 20132 20298 20774
refl 20107
law 20776
subst 20769 20106 20132 20775 20777
subst 20768 20160 20125 20192 20778
+ 20107 18985
refl 20780
law 20781
subst 20767 20107 20125 20779 20782
subst 20120 20663 20445 20765 20783
subst 20120 20445 20128 20662 20784
subst 20120 20128 20100 20444 20785
subst 20112 18985 17 20118 20786
subst 20105 20107 574 20108 20787
mp 20101 20102 20788
intro 20789
mp 20098 2198 20790
intro 20791
gen 20792
mp 20092 2198 20793
intro 20794
dne 20795
mp 20089 2198 20796
intro 20797
gen 20798
mp 527 20085 20799
intro 20800
dne 20801
mp 541 20079 20802
intro 20803
intro 20804
intro 20805
gen 20806
gen 20807
gen 20808
gen 20809
gen 20810
mp 551 20072 20811
intro 20812
* 728 1098
+ 117 20814
= 20815 1
* 1 6193
* 1 2033
* 17 1985
* 1 20819
+ 17 2033
+ 5 20821
+ 20820 20822
+ 20818 20823
+ 20817 20824
+ 64 20825
* 5 1098
+ 20827 117
* 20828 623
+ 20829 17
= 1 20830
= 20830 1
+ 20820 20821
+ 20818 20833
+ 20817 20834
+ 64 20835
+ 20836 5
* 5 2031
* 5 6136
* 117 5045
* 5 20840
+ 117 6136
+ 20841 20842
+ 20839 20843
+ 20838 20844
+ 6339 20845
+ 20846 17
= 20847 1
+ 20835 5
+ 64 20849
+ 20845 17
+ 6339 20851
= 20852 11781
= 20851 1
+ 20834 5
+ 20817 20855
+ 20844 17
+ 20838 20857
+ 20838 1
= 20858 20859
= 20857 1
+ 20833 5
+ 20818 20862
+ 20843 17
+ 20839 20864
+ 20839 1
= 20865 20866
= 20864 1
+ 20821 5
+ 20820 20869
+ 20842 17
+ 20841 20871
+ 20841 1
= 20872 20873
= 20871 1
+ 5 2033
+ 17 20876
+ 117 25
+ 17 118
= 20878 20879
spec 6711 5 6712
spec 20880 2033 20881
+ 2033 5
+ 17 20883
+ 6136 17
+ 117 20885
= 20886 118
spec 6187 5 6188
refl 20884
law 20889
subst 20887 20883 20876 20888 20890
+ 20842 1
+ 117 6185
= 20892 20893
spec 6728 2033 6729
spec 20894 5 20895
subst 20875 20884 20877 20891 20896
subst 20875 20877 20822 20882 20897
refl 20870
law 20899
subst 20874 20869 20822 20898 20900
+ 20843 1
+ 20841 20892
= 20902 20903
* 257 257
* 132 20905
* 17 20906
+ 20907 5
+ 20908 1
+ 20907 8
= 20909 20910
all 20911
spec 23 20820 2198
spec 20912 20821 20913
spec 20904 5 20914
subst 20868 20870 20823 20901 20915
refl 20863
law 20917
subst 20867 20862 20823 20916 20918
+ 20844 1
+ 20839 20902
= 20920 20921
* 17 6147
+ 20923 5
+ 20924 1
+ 20923 8
= 20925 20926
all 20927
spec 23 20818 2198
spec 20928 20833 20929
spec 20922 5 20930
subst 20861 20863 20824 20919 20931
refl 20856
law 20933
subst 20860 20855 20824 20932 20934
+ 20845 1
+ 20838 20920
= 20936 20937
* 17 859
+ 20939 5
+ 20940 1
+ 20939 8
= 20941 20942
all 20943
spec 23 20817 2198
spec 20944 20834 20945
spec 20938 5 20946
subst 20854 20856 20825 20935 20947
refl 20850
law 20949
subst 20853 20849 20825 20948 20950
+ 20846 1
+ 6339 20936
= 20952 20953
+ 20883 1
+ 2033 8
= 20955 20956
all 20957
spec 23 64 2198
spec 20958 20835 20959
spec 20954 5 20960
subst 20848 20850 20826 20951 20961
= 20830 42
= 20829 1
+ 20818 17
+ 64 20965
* 20966 7147
+ 20839 117
+ 6339 20968
* 20969 4291
= 20970 1
+ 64 20817
+ 20972 20834
+ 6339 20838
+ 20974 1
+ 6339 20859
= 20975 20976
spec 20958 20817 20959
spec 20977 20834 20978
* 64 7147
* 20965 7147
+ 20980 20981
* 6339 4291
* 20968 4291
+ 20983 20984
= 20985 1
+ 20972 20981
+ 20974 20984
= 20988 20975
= 20984 1
+ 20818 20820
+ 20991 20821
+ 20839 20841
+ 20993 1
+ 20839 20873
= 20994 20995
spec 20928 20820 20929
spec 20996 20821 20997
* 20818 7147
* 17 7147
+ 20999 21000
* 20839 4291
* 117 4291
+ 21002 21003
= 21004 1
+ 20991 21000
+ 20993 21003
= 21007 20994
= 21003 1
+ 10248 2033
+ 2763 6136
= 21011 6186
refl 21010
law 21013
subst 21012 10248 17 10363 21014
* 117 294
+ 2763 316
= 21016 21017
spec 6296 51 6297
spec 21018 117 21019
subst 21009 21010 20821 21015 21020
refl 21006
law 21022
subst 21008 21000 20821 21021 21023
+ 1 21003
= 21004 21025
= 21002 1
* 20818 51
* 20818 117
+ 21028 21029
* 20839 51
* 20839 132
+ 21031 21032
= 21033 1
+ 20818 21029
+ 20839 21032
= 21036 20866
= 21032 1
* 2033 117
* 1 21039
* 6136 132
* 5 21041
= 21042 59
* 6136 1
* 117 1071
= 21044 21045
spec 6279 117 6280
spec 21046 117 21047
refl 21040
law 21049
subst 21043 21039 20819 21048 21050
* 20839 1
* 5 21044
= 21052 21053
spec 85 2033 6211
spec 21054 117 21055
subst 21038 21040 20820 21051 21056
refl 21035
law 21058
subst 21037 21029 20820 21057 21059
+ 1 21032
= 21033 21061
spec 53 20818 2198
refl 21030
law 21064
subst 21062 21028 20818 21063 21065
subst 21034 21035 20991 21060 21066
* 20839 294
+ 21031 21052
= 21068 21069
* 20923 8
* 20923 5
* 20923 1
+ 21072 21073
= 21071 21074
all 21075
spec 74 20818 2198
spec 21076 51 21077
spec 21070 117 21078
subst 21027 21030 20991 21067 21079
refl 21001
law 21081
subst 21026 20999 20991 21080 21082
subst 21005 21006 20992 21024 21083
* 20968 1
+ 21052 316
= 21085 21086
* 20924 1
+ 21073 59
= 21088 21089
all 21090
spec 80 20818 2198
spec 21091 17 21092
spec 21087 7147 21093
subst 20990 21001 20992 21084 21094
subst 20990 20992 20834 20998 21095
refl 20987
law 21097
subst 20989 20981 20834 21096 21098
+ 1 20984
= 20985 21100
= 20983 1
* 64 51
* 64 117
+ 21103 21104
* 6339 51
* 6339 132
+ 21106 21107
= 21108 1
+ 64 21104
+ 6339 21107
= 21111 11781
* 6339 1
* 5 70
= 21113 21114
spec 85 5 6211
spec 21115 117 21116
refl 21110
law 21118
subst 21112 21104 20817 21117 21119
+ 1 21107
= 21108 21121
spec 53 64 2198
refl 21105
law 21124
subst 21122 21103 64 21123 21125
subst 21109 21110 20972 21120 21126
* 6339 294
+ 21106 21113
= 21128 21129
* 2033 8
* 2033 5
+ 21132 6341
= 21131 21133
all 21134
spec 74 64 2198
spec 21135 51 21136
spec 21130 117 21137
subst 21102 21105 20972 21127 21138
refl 20982
law 21140
subst 21101 20980 20972 21139 21141
subst 20986 20987 20973 21099 21142
* 20969 1
+ 21113 21085
= 21144 21145
* 20883 1
+ 6341 59
= 21147 21148
all 21149
spec 80 64 2198
spec 21150 20965 21151
spec 21146 7147 21152
subst 20971 20982 20973 21143 21153
subst 20971 20973 20836 20979 21154
* 20966 361
* 20969 623
= 21157 21144
refl 21156
law 21159
subst 21158 361 7147 9566 21160
* 1 623
= 20829 21162
= 20828 1
+ 64 20818
+ 21165 17
+ 6339 20839
+ 21167 1
+ 6339 20866
= 21168 21169
spec 20958 20818 20959
spec 21170 17 21171
= 20828 4335
= 20827 1
* 1 20876
* 5 25
+ 6339 59
= 21176 21177
spec 73 5 5489
spec 21178 2033 21179
= 20827 59
= 1098 1
= 1098 42
refl 507
law 21184
subst 21183 411 2033 6482 21185
subst 21182 20883 20876 20888 21186
refl 510
law 21188
subst 21181 507 20876 21187 21189
subst 21174 21175 21165 21180 21190
refl 511
law 21192
subst 21173 510 21165 21191 21193
subst 21164 21166 20966 21172 21194
refl 512
law 21196
subst 21163 511 20966 21195 21197
subst 20964 21156 20967 21161 21198
subst 20964 20967 20836 21155 21199
refl 513
law 21201
subst 20963 512 20836 21200 21202
subst 20832 20837 20826 20962 21203
subst 20831 513 20826 21204 21202
+ 20820 20876
+ 20818 21206
+ 20817 21207
+ 64 21208
+ 17 21209
+ 17 6136
+ 20841 21211
+ 20839 21212
+ 20838 21213
+ 6339 21214
+ 117 21215
= 21216 1
+ 17 21208
+ 64 21218
+ 117 21214
+ 6339 21220
= 21221 11781
= 21220 1
+ 17 21207
+ 20817 21224
+ 117 21213
+ 20838 21226
= 21227 20859
= 21226 1
+ 17 21206
+ 20818 21230
+ 117 21212
+ 20839 21232
= 21233 20866
= 21232 1
+ 20820 20877
+ 117 21211
+ 20841 21237
= 21238 20873
refl 21236
law 21240
subst 21239 20877 20822 20882 21241
+ 117 20873
+ 20841 118
= 21243 21244
spec 6711 20820 6712
spec 21245 20876 21246
subst 21235 21236 20823 21242 21247
refl 21231
law 21249
subst 21234 21230 20823 21248 21250
+ 117 20866
+ 20839 118
= 21252 21253
spec 6711 20818 6712
spec 21254 21206 21255
subst 21229 21231 20824 21251 21256
refl 21225
law 21258
subst 21228 21224 20824 21257 21259
+ 117 20859
+ 20838 118
= 21261 21262
spec 6711 20817 6712
spec 21263 21207 21264
subst 21223 21225 20825 21260 21265
refl 21219
law 21267
subst 21222 21218 20825 21266 21268
+ 117 11781
+ 6339 118
= 21270 21271
spec 6711 64 6712
spec 21272 21208 21273
subst 21217 21219 20826 21269 21274
= 20815 118
= 20814 1
+ 1 1598
+ 51 21278
* 21279 20876
+ 5 7775
+ 51 21281
* 21282 21211
= 21283 1
+ 20817 20991
+ 64 21285
+ 20876 21286
+ 20838 20993
+ 6339 21288
+ 21211 21289
= 21290 1
+ 20820 2033
+ 20818 21292
+ 20817 21293
+ 64 21294
+ 5 21295
+ 20841 6136
+ 20839 21297
+ 20838 21298
+ 6339 21299
+ 17 21300
= 21301 1
+ 5 21294
+ 64 21303
+ 17 21299
+ 6339 21305
= 21306 11781
= 21305 1
+ 5 21293
+ 20817 21309
+ 17 21298
+ 20838 21311
= 21312 20859
= 21311 1
+ 5 21292
+ 20818 21315
+ 17 21297
+ 20839 21317
= 21318 20866
+ 17 20873
+ 20841 25
= 21320 21321
spec 4637 20820 4638
spec 21322 2033 21323
refl 21316
law 21325
subst 21319 21315 21206 21324 21326
+ 17 20866
+ 20839 25
= 21328 21329
spec 4637 20818 4638
spec 21330 21292 21331
subst 21314 21316 21207 21327 21332
refl 21310
law 21334
subst 21313 21309 21207 21333 21335
+ 17 20859
+ 20838 25
= 21337 21338
spec 4637 20817 4638
spec 21339 21293 21340
subst 21308 21310 21208 21336 21341
refl 21304
law 21343
subst 21307 21303 21208 21342 21344
+ 17 11781
+ 6339 25
= 21346 21347
spec 4637 64 4638
spec 21348 21294 21349
subst 21302 21304 21209 21345 21350
+ 2033 21286
+ 5 21352
+ 6136 21289
+ 17 21354
= 21355 25
= 21354 1
+ 2033 21285
+ 64 21358
+ 6136 21288
+ 6339 21360
= 21361 11781
= 21360 1
+ 2033 20991
+ 20817 21364
+ 6136 20993
+ 20838 21366
= 21367 20859
= 21366 1
+ 2033 20820
+ 20818 21370
+ 6136 20841
+ 20839 21372
= 21373 20866
spec 6187 20820 6188
refl 21371
law 21376
subst 21374 21370 21292 21375 21377
+ 6136 20866
+ 20839 6185
= 21379 21380
+ 6147 8
+ 6147 1
+ 5 21383
= 21382 21384
all 21385
spec 34 2033 2198
spec 21386 20818 21387
spec 21381 20820 21388
subst 21369 21371 21293 21378 21389
refl 21365
law 21391
subst 21368 21364 21293 21390 21392
+ 6136 20859
+ 20838 6185
= 21394 21395
spec 21386 20817 21387
spec 21396 20991 21397
subst 21363 21365 21294 21393 21398
refl 21359
law 21400
subst 21362 21358 21294 21399 21401
+ 6136 11781
+ 6339 6185
= 21403 21404
spec 21386 64 21387
spec 21405 21285 21406
subst 21357 21359 21295 21402 21407
refl 21353
law 21409
subst 21356 21352 21295 21408 21410
+ 21211 1
+ 17 6185
= 21412 21413
spec 4655 2033 4656
spec 21414 21286 21415
subst 21291 21353 21296 21411 21416
subst 21291 21296 21209 21351 21417
* 51 20876
* 21278 20876
+ 21419 21420
* 51 21211
* 21281 21211
+ 21422 21423
= 21424 1
+ 20876 21420
+ 21211 21423
= 21427 21412
= 21423 1
+ 20817 20820
+ 21165 21430
+ 20838 20841
+ 21167 21432
= 21433 1
+ 20818 21430
+ 64 21435
+ 20839 21432
+ 6339 21437
= 21438 11781
+ 20839 20859
+ 20838 20866
= 21440 21441
+ 20923 1
+ 5 21443
= 20926 21444
all 21445
spec 34 20818 2198
spec 21446 20817 21447
spec 21442 20820 21448
refl 21436
law 21450
subst 21439 21435 21285 21449 21451
spec 21170 21430 21171
subst 21434 21436 21286 21452 21453
* 1598 20876
+ 21175 21455
* 5 21211
* 7775 21211
+ 21457 21458
= 21459 1
+ 21165 21455
+ 21167 21458
= 21462 21168
= 21458 1
* 1598 5
* 1598 2033
+ 21465 21466
* 7775 17
* 7775 6136
+ 21468 21469
= 21470 1
+ 20817 21466
+ 20838 21469
= 21473 20859
= 21469 1
* 117 2033
* 1 21476
* 132 6136
* 5 21478
= 21479 59
= 21478 1
* 411 117
* 1097 132
= 21483 4442
refl 21482
law 21485
subst 21484 411 2033 6482 21486
= 1 21483
* 1097 1
* 132 316
= 21489 21490
spec 8947 17 8948
spec 21491 117 21492
subst 21488 21482 21476 21493 21486
subst 21481 21482 21039 21487 21494
subst 21481 21039 20819 21048 21495
refl 21477
law 21497
subst 21480 21476 20819 21496 21498
spec 8935 2033 8936
subst 21475 21477 20820 21499 21500
refl 21472
law 21502
subst 21474 21466 20820 21501 21503
+ 1 21469
= 21470 21505
= 21468 1
* 1 153
* 5 151
= 21509 59
refl 21508
law 21511
subst 21510 153 6193 9389 21512
spec 8935 5 8936
subst 21507 21508 20817 21513 21514
refl 21467
law 21516
subst 21506 21465 20817 21515 21517
subst 21471 21472 21430 21504 21518
* 7775 25
+ 21468 8933
= 21520 21521
* 6096 8
* 6096 5
* 6096 1
+ 21524 21525
= 21523 21526
all 21527
spec 74 1598 2198
spec 21528 5 21529
spec 21522 2033 21530
subst 21464 21467 21430 21519 21531
refl 21461
law 21533
subst 21463 21455 21430 21532 21534
+ 1 21458
= 21459 21536
refl 21456
law 21538
subst 21537 21175 21165 21180 21539
subst 21460 21461 21431 21535 21540
* 21281 1
+ 59 8933
= 21542 21543
spec 79 1598 20336
spec 21544 20876 21545
subst 21429 21456 21431 21541 21546
subst 21429 21431 21286 21454 21547
refl 21426
law 21549
subst 21428 21420 21286 21548 21550
+ 1 21423
= 21424 21552
= 21422 1
* 51 2033
+ 223 21555
* 51 6136
+ 2642 21557
= 21558 1
+ 5 21555
+ 17 21557
= 21561 25
spec 56 2033 2198
refl 21560
law 21564
subst 21562 21555 2033 21563 21565
+ 1 21557
= 21558 21567
refl 21556
law 21569
subst 21568 223 5 4674 21570
subst 21559 21560 20876 21566 21571
* 51 25
+ 2642 55
= 21573 21574
spec 5520 5 5521
spec 21575 2033 21576
subst 21554 21556 20876 21572 21577
refl 21421
law 21579
subst 21553 21419 20876 21578 21580
subst 21425 21426 21287 21551 21581
* 21282 1
+ 55 21542
= 21583 21584
spec 4690 21278 4691
spec 21585 20876 21586
subst 21284 21421 21287 21582 21587
subst 21284 21287 21209 21418 21588
* 21279 507
* 21282 1098
= 21591 21583
refl 21590
law 21593
subst 21592 507 20876 21187 21594
* 1 1098
= 20814 21596
= 728 1
+ 21278 51
+ 21281 51
= 21600 1
+ 51 1598
+ 1 21602
+ 5 294
= 21604 5383
spec 34 1 2198
spec 33 51 21606
spec 21605 1598 21607
+ 1598 51
+ 1 21609
+ 7775 51
+ 5 21611
= 21612 8
+ 1 7775
= 9816 21614
spec 15 1598 2198
spec 21615 51 21616
refl 21610
law 21618
subst 21613 21609 21602 21617 21619
+ 21281 1
+ 5 9816
= 21621 21622
spec 22 1598 20224
spec 21623 51 21624
subst 21601 21610 21603 21620 21625
subst 21601 21603 21279 21608 21626
s 21278
= 1 21600
+ 21278 0
s 21630
+ 21281 0
s 21632
= 21633 198
add0 21278
law 21635
refl 21631
law 21637
subst 21634 21630 21278 21636 21638
addS 21278 0
law 21640
subst 21601 21631 21628 21639 21641
refl 21599
law 21643
subst 21629 21599 21628 21642 21644
= 728 198
= 630 1
* 7147 1
* 4291 5
= 21649 1
+ 55 316
+ 223 1069
= 21652 1
+ 1 316
+ 5 1069
= 21655 8
refl 21654
law 21657
subst 21656 316 1598 8939 21658
+ 1 1069
= 21652 21660
refl 21651
law 21662
subst 21661 55 1 5347 21663
subst 21653 21654 21278 21659 21664
spec 9545 1 9546
subst 21650 21651 21278 21665 21666
= 630 64
refl 366
law 21669
subst 21668 361 7147 9566 21670
subst 21647 21648 21278 21667 21671
refl 506
law 21673
subst 21646 366 21278 21672 21674
subst 21598 21628 21599 21645 21675
subst 21598 21599 21279 21627 21676
refl 508
law 21678
subst 21597 506 21279 21677 21679
subst 21277 21590 21280 21595 21680
subst 21277 21280 21209 21589 21681
refl 509
law 21683
subst 21276 508 21209 21682 21684
subst 20816 21210 20826 21275 21685
subst 20816 20826 513 21205 21686
gen 21687
gen 21688
gen 21689
gen 21690
mp 518 20813 21691
intro 21692
imp 485 19700
all 21694
imp 21695 89
all 21696
imp 21697 89
imp 209 21698
all 21699
spec 21699 1 2198
mp 97 21701 10183
intro 21702
imp 365 19700
all 21704
imp 21705 89
all 21706
imp 21707 89
imp 441 21708
imp 21699 21709
all 21710
= 7 0
imp 21712 89
all 21713
imp 21714 89
imp 21715 496
all 21716
imp 21717 89
all 21718
imp 21719 89
imp 102 21720
ind 21699
s 15647
* 21723 1
* 243 0
s 21725
= 21724 21726
imp 21727 89
all 21728
imp 21729 89
imp 21715 21730
all 21731
spec 21718 0 2198
imp 102 191
imp 241 21734
spec 7489 0 7490
spec 21735 1 21736
mp 21715 21737 2198
mp 102 21738 5271
mp 185 7480 21739
intro 21740
dne 21741
intro 21742
gen 21743
mp 21732 21733 21744
intro 21745
intro 21746
mp 21721 21722 21747
spec 18944 5 18945
mp 107 21749 18947
mp 441 21750 2198
mp 209 2198 21751
* 18444 17
s 21753
= 19710 21754
imp 21755 89
all 21756
imp 21757 89
imp 16614 21758
all 21759
imp 21760 89
all 21761
imp 21762 89
* 446 5
= 21764 19871
imp 21765 89
all 21766
imp 21767 89
imp 21768 89
all 21769
* 576 5
= 21771 19882
imp 21772 89
all 21773
imp 21774 89
imp 21775 89
all 21776
imp 21777 89
imp 919 21778
imp 10003 21779
imp 18442 21780
imp 1287 21781
imp 2290 18488
imp 307 21783
all 21784
* 747 5
s 19907
= 21786 21787
imp 21788 89
all 21789
imp 21790 89
imp 21791 89
all 21792
imp 21793 89
imp 441 21794
imp 18565 21795
imp 21785 21796
imp 3173 21797
all 21798
= 59 752
imp 21800 89
all 21801
imp 21802 89
imp 426 21803
imp 307 21804
all 21805
* 780 5
* 17776 1
s 21808
= 21807 21809
imp 21810 89
all 21811
imp 21812 89
imp 21813 89
all 21814
imp 21815 89
imp 441 21816
imp 437 21817
imp 21806 21818
imp 8006 21819
all 21820
all 21821
spec 462 117 2198
spec 21822 17 21823
spec 21799 17 21824
spec 21782 5 21825
mp 422 21826 2198
mp 433 21827 2198
mp 10171 21828 14767
mp 802 21829 2198
* 20012 17
s 21831
= 20040 21832
imp 21833 89
all 21834
imp 21835 89
imp 16629 21836
all 21837
imp 21838 89
all 21839
imp 21840 89
= 7 851
imp 21842 89
all 21843
imp 21844 89
* 18699 1
* 18730 17
s 21847
= 21846 21848
imp 21849 89
all 21850
imp 21851 89
imp 21845 21852
all 21853
imp 21854 89
all 21855
imp 21856 89
* 132 21832
+ 21858 17
* 20012 21859
s 21860
= 20040 21861
imp 21862 89
all 21863
imp 21864 89
imp 16629 21865
all 21866
* 17 19871
+ 21868 1
spec 21855 21869 2198
* 780 1
= 21871 5
imp 21872 89
all 21873
imp 21874 89
s 20113
* 19759 21876
* 117 21876
+ 21878 5
* 18444 21879
s 21880
= 1 21861
* 20012 1
s 21883
* 132 21884
+ 21885 1
* 20012 21886
s 21887
* 20014 21884
= 21888 21889
* 18730 1
s 21891
* 5 21892
+ 21893 1
* 18730 21894
s 21895
* 18730 5
s 21897
* 21898 21892
= 21896 21899
all 21900
spec 473 18444 2198
spec 21901 117 21902
spec 21890 5 21903
refl 21881
law 21905
subst 21882 21881 21877 21904 21906
imp 4616 89
* 20014 21832
= 20040 21909
imp 21910 89
all 21911
imp 21912 89
* 18730 257
s 21914
= 21871 21915
imp 21916 89
all 21917
imp 21918 89
* 21915 5
= 21871 21920
imp 21921 89
all 21922
imp 21923 89
imp 21919 21924
= 19964 17
imp 21926 89
all 21927
imp 21928 89
= 19964 69
imp 21930 89
all 21931
imp 21932 89
imp 21929 21933
all 21934
* 198 574
s 21936
spec 327 21937 2198
spec 21935 19759 21938
spec 21925 21876 21939
= 21846 21915
imp 21941 89
all 21942
imp 21943 89
imp 13223 21944
spec 21945 1 2198
spec 214 132 11402
spec 329 132 11400
mp 16629 21948 2198
mp 2254 21947 21949
mp 21908 21950 2198
mp 1106 21946 21951
mp 20044 21940 21952
mp 21913 2198 21953
intro 21954
* 18730 117
s 21956
* 21915 21957
= 21846 21958
imp 21959 89
all 21960
imp 21961 89
subst 986 1 132 2198 5600
* 851 752
s 21964
* 21965 1
= 21966 5
imp 21967 89
all 21968
imp 21969 89
* 21876 19759
= 1 21909
* 20014 1
* 1 20014
= 21973 21974
spec 66 19759 2198
spec 21975 21876 21976
refl 21877
law 21978
subst 21972 21877 21971 21977 21979
* 17746 1
= 21981 21832
imp 21982 89
all 21983
imp 21984 89
= 21966 21957
imp 21986 89
all 21987
imp 21988 89
* 21957 5
= 21966 21990
imp 21991 89
all 21992
imp 21993 89
imp 21989 21994
* 2255 785
s 21996
* 21997 1
= 21998 17
imp 21999 89
all 22000
imp 22001 89
= 21998 69
imp 22003 89
all 22004
imp 22005 89
imp 22002 22006
all 22007
spec 327 17717 2198
spec 22008 21876 22009
spec 21995 19759 22010
* 17717 17
= 22012 21876
spec 21983 17 2198
mp 22013 22014 2198
intro 22015
mp 21985 22011 22016
subst 21970 21971 21877 21980 22017
subst 21962 132 1 21963 22018
mp 21913 2198 22019
intro 22020
mp 21908 21955 22021
intro 22022
dne 22023
subst 21875 21877 21881 21907 22024
intro 22025
gen 22026
mp 21867 21870 22027
intro 22028
mp 21857 2198 22029
intro 22030
gen 22031
mp 21767 2198 22032
intro 22033
dne 22034
mp 21841 2198 22035
intro 22036
gen 22037
mp 21770 21830 22038
intro 22039
dne 22040
mp 21763 2198 22041
intro 22042
gen 22043
mp 21697 21752 22044
intro 22045
dne 22046
intro 22047
intro 22048
gen 22049
mp 21711 21748 22050
mp 21700 21703 22051
intro 22052
intro 22053
gen 22054
gen 22055
mp 505 21693 22056
intro 22057
* 17 9345
+ 22059 5
* 117 22060
s 22061
= 22062 1
* 5 2095
* 1 22064
+ 4695 6339
+ 22065 22066
+ 51 22067
s 411
* 22069 9345
= 1 22070
= 22070 1
+ 51 6339
+ 51 4695
* 22073 22074
+ 51 2033
* 22076 9379
= 22077 1
+ 22065 6339
+ 22074 22079
* 5 20819
+ 22081 2033
+ 9379 22082
= 22083 1
+ 4695 22079
+ 51 22085
+ 6193 22082
+ 51 22087
= 22088 294
+ 22081 1
+ 6193 22090
+ 6193 1
+ 22081 22092
= 22091 22093
+ 2031 8
+ 5 9383
= 22095 22096
all 22097
spec 34 4695 2198
spec 22098 22065 22099
spec 22094 6339 22100
refl 22086
law 22102
subst 22089 22085 22067 22101 22103
+ 9379 1
+ 51 22092
= 22105 22106
spec 5385 4695 5386
spec 22107 22079 22108
subst 22084 22086 22068 22104 22109
* 51 22074
* 6339 22074
+ 22111 22112
* 51 9379
* 2033 9379
+ 22114 22115
= 22116 1
+ 22074 22112
+ 9379 22115
= 22119 22105
= 22115 1
+ 6339 22065
+ 2033 1
+ 1 2033
= 22123 22124
spec 15 6339 2198
spec 22125 22065 22126
* 6339 4695
+ 21106 22128
* 2033 51
* 2033 6193
+ 22130 22131
= 22132 1
+ 6339 22128
+ 2033 22131
= 22135 22123
= 22131 1
* 1 2095
* 5 22138
* 5 1985
* 17 22140
= 22141 1
* 64 2095
spec 21115 2095 21116
* 59 2095
* 69 1985
* 1 1985
= 22146 22147
refl 22145
law 22149
subst 22148 59 64 11785 22150
= 1 22146
spec 6344 1 6345
spec 84 2095 22153
subst 22152 22145 22139 22154 22150
subst 22142 22145 22143 22151 22155
subst 22142 22143 22065 22144 22156
* 17 4695
* 5 22158
* 117 6193
* 17 22160
= 22161 70
= 22160 1
* 4695 17
spec 6263 17 6264
* 70 17
* 153 117
= 22167 1598
refl 22166
law 22169
subst 22168 70 4695 6239 22170
= 1 22167
spec 6275 17 6281
subst 22172 22166 22158 22173 22170
subst 22163 22166 22164 22171 22174
subst 22163 22164 22138 22165 22175
refl 22159
law 22177
subst 22162 22158 22138 22176 22178
spec 6343 4695 6346
subst 22137 22159 22139 22179 22180
subst 22137 22139 22065 22157 22181
refl 22134
law 22183
subst 22136 22128 22065 22182 22184
+ 1 22131
= 22132 22186
spec 53 6339 2198
refl 22129
law 22189
subst 22187 21106 6339 22188 22190
subst 22133 22134 22122 22185 22191
* 2033 294
+ 22130 6341
= 22193 22194
* 6136 8
* 6136 5
+ 22197 21044
= 22196 22198
all 22199
spec 74 6339 2198
spec 22200 51 22201
spec 22195 4695 22202
subst 22121 22129 22122 22192 22203
subst 22121 22122 22079 22127 22204
refl 22118
law 22206
subst 22120 22112 22079 22205 22207
+ 1 22115
= 22116 22209
= 22114 1
* 51 4695
+ 5499 22212
* 51 6193
+ 5499 22214
= 22215 1
+ 51 22212
+ 51 22214
= 22218 294
spec 56 4695 2198
refl 22217
law 22221
subst 22219 22212 4695 22220 22222
+ 1 22214
= 22215 22224
refl 22213
law 22226
subst 22225 5499 51 5511 22227
subst 22216 22217 22074 22223 22228
spec 5516 4695 5522
subst 22211 22213 22074 22229 22230
refl 22113
law 22232
subst 22210 22111 22074 22231 22233
subst 22117 22118 22080 22208 22234
* 22076 1
+ 55 6341
= 22236 22237
spec 4690 6339 4691
spec 22238 22074 22239
subst 22078 22113 22080 22235 22240
subst 22078 22080 22068 22110 22241
* 22073 464
* 22076 9345
= 22244 22236
= 9345 1
+ 4695 51
+ 1 6193
= 22092 22248
spec 15 4695 2198
spec 22249 51 22250
s 4695
= 1 9382
= 9382 1
+ 4695 0
s 22255
= 9400 198
add0 4695
law 22258
refl 22256
law 22260
subst 22257 22255 4695 22259 22261
addS 4695 0
law 22263
subst 22254 22256 22252 22262 22264
refl 22247
law 22266
subst 22253 22247 22252 22265 22267
= 9345 198
refl 464
law 22270
subst 22269 70 4695 6239 22271
subst 22246 22252 22247 22268 22272
subst 22246 22247 22074 22251 22273
refl 22243
law 22275
subst 22245 464 22074 22274 22276
* 1 9345
= 22070 22278
= 22069 1
+ 6339 51
spec 22125 51 22126
s 6339
+ 2033 51
= 1 22284
= 22284 1
+ 6339 0
s 22287
+ 2033 0
s 22289
= 22290 198
add0 6339
law 22292
refl 22288
law 22294
subst 22291 22287 6339 22293 22295
addS 6339 0
law 22297
subst 22286 22288 22283 22296 22298
refl 22281
law 22300
subst 22285 22281 22283 22299 22301
= 22069 198
refl 469
law 22304
subst 22303 69 6339 6351 22305
subst 22280 22283 22281 22302 22306
subst 22280 22281 22073 22282 22307
refl 470
law 22309
subst 22279 469 22073 22308 22310
subst 22072 22243 22075 22277 22311
subst 22072 22075 22068 22242 22312
subst 22071 470 22068 22313 22310
+ 22067 51
+ 6193 2033
+ 22081 22316
+ 22317 51
= 22318 1
+ 51 22066
+ 22065 22320
+ 22081 294
+ 51 22090
= 22322 22323
* 17 20840
+ 22325 8
+ 22325 1
+ 5 22327
= 22326 22328
all 22329
spec 34 22065 2198
spec 22330 51 22331
spec 22324 22066 22332
+ 22066 51
+ 22065 22334
+ 22316 51
+ 22081 22336
= 22337 22090
= 22336 1
+ 4695 22073
+ 6193 294
= 22341 22106
spec 22098 51 22099
spec 22342 6339 22343
+ 4695 22281
+ 6193 22284
= 22346 22092
refl 22345
law 22348
subst 22347 22281 22073 22282 22349
+ 22316 1
+ 6193 22123
= 22351 22352
+ 2031 5
+ 22354 1
= 22355 22095
all 22356
spec 23 4695 2198
spec 22357 6339 22358
spec 22353 51 22359
subst 22339 22345 22340 22350 22360
subst 22339 22340 22320 22344 22361
refl 22335
law 22363
subst 22338 22334 22320 22362 22364
+ 22317 1
+ 22081 22351
= 22366 22367
+ 22325 5
+ 22369 1
= 22370 22326
all 22371
spec 23 22065 2198
spec 22372 22066 22373
spec 22368 51 22374
subst 22319 22335 22321 22365 22375
subst 22319 22321 22068 22333 22376
s 22067
= 1 22318
+ 22067 0
s 22380
+ 22317 0
s 22382
= 22383 198
add0 22067
law 22385
refl 22381
law 22387
subst 22384 22380 22067 22386 22388
addS 22067 0
law 22390
subst 22319 22381 22378 22389 22391
refl 22315
law 22393
subst 22379 22315 22378 22392 22394
= 22062 198
= 22061 1
* 1 6339
+ 22398 5
+ 1 22399
* 17 22400
* 5 2033
+ 22402 17
+ 5 22403
* 117 22404
= 22405 1
* 17 22399
+ 70 22407
* 117 22403
+ 153 22409
= 22410 1
+ 4695 22407
+ 6193 22409
= 22413 22092
= 22409 1
* 17 22398
+ 22416 69
* 117 22402
+ 22418 411
= 22419 1
+ 22065 69
+ 22081 411
= 22422 22090
refl 22421
law 22424
subst 22423 69 6339 6351 22425
+ 1 411
= 22419 22427
= 22418 1
* 17 6339
* 1 22430
* 5 21476
= 22432 59
= 21476 1
* 6339 17
spec 6343 17 6346
* 69 17
= 21482 1598
refl 22437
law 22439
subst 22438 69 6339 6351 22440
= 1 21482
spec 6358 17 6359
subst 22442 22437 22430 22443 22440
subst 22434 22437 22435 22441 22444
subst 22434 22435 22064 22436 22445
refl 22431
law 22447
subst 22433 22430 22064 22446 22448
* 4695 6339
spec 6263 6339 6264
* 70 6339
* 153 2033
= 22453 20818
refl 22452
law 22455
subst 22454 70 4695 6239 22456
= 1 22453
spec 6275 6339 6281
subst 22458 22452 22416 22459 22456
subst 22429 22452 22450 22457 22460
subst 22429 22450 22431 22451 22461
subst 22429 22431 22065 22449 22462
refl 22417
law 22464
subst 22428 22416 22065 22463 22465
subst 22420 22421 22079 22426 22466
+ 22402 1
* 117 22468
+ 22418 316
= 22469 22470
spec 6296 22398 6297
spec 22471 5 22472
subst 22415 22417 22079 22467 22473
refl 22412
law 22475
subst 22414 22407 22079 22474 22476
+ 1 22409
= 22410 22478
refl 22408
law 22480
subst 22479 70 4695 6239 22481
subst 22411 22412 22085 22477 22482
spec 6296 1 6297
spec 11828 22399 22484
subst 22406 22408 22085 22483 22485
subst 22406 22085 22067 22101 22486
= 22061 316
= 22060 1
+ 22399 1
+ 22403 5
= 22491 1
+ 22398 13
+ 22402 8
+ 5 22468
= 22494 22495
* 17 6136
+ 22497 8
+ 22497 1
+ 5 22499
= 22498 22500
all 22501
spec 34 22398 2198
spec 22502 1 22503
spec 22496 5 22504
+ 22398 8
+ 22402 18
= 22507 22468
refl 22506
law 22509
subst 22508 8 13 15990 22510
+ 22403 1
+ 22402 25
= 22512 22513
+ 22497 5
+ 22515 1
= 22516 22498
all 22517
spec 23 22398 2198
spec 22518 5 22519
spec 22514 1 22520
subst 22492 22506 22493 22511 22521
subst 22492 22493 22400 22505 22522
= 22060 13
= 22059 1
* 5 22074
* 17 9379
= 22527 1
+ 5 22398
spec 4645 22398 4646
* 5 4695
+ 5236 22531
* 17 6193
+ 10248 22533
= 22534 1
+ 5 22531
+ 17 22533
= 22537 25
= 22533 1
* 64 17
spec 21115 17 21116
* 59 17
* 69 117
= 22543 1598
refl 22542
law 22545
subst 22544 59 64 11785 22546
= 1 22543
spec 84 17 22153
subst 22548 22542 22531 22549 22546
subst 22539 22542 22540 22547 22550
subst 22539 22540 22398 22541 22551
refl 22536
law 22553
subst 22538 22531 22398 22552 22554
+ 1 22533
= 22534 22556
refl 22532
law 22558
subst 22557 5236 5 8759 22559
subst 22535 22536 22529 22555 22560
spec 11825 4695 11831
subst 22528 22532 22529 22561 22562
subst 22528 22529 22399 22530 22563
= 22059 70
refl 465
law 22566
subst 22565 464 22074 22274 22567
subst 22525 22526 22399 22564 22568
refl 466
law 22570
subst 22524 465 22399 22569 22571
subst 22489 22490 22400 22523 22572
refl 467
law 22574
subst 22488 466 22400 22573 22575
subst 22397 22401 22067 22487 22576
refl 468
law 22578
subst 22396 467 22067 22577 22579
subst 22063 22378 22315 22395 22580
subst 22063 22315 22068 22377 22581
subst 22063 22068 470 22314 22582
gen 22583
gen 22584
gen 22585
mp 474 22058 22586
intro 22587
* 17104 5
* 17717 1
s 22590
= 22589 22591
imp 22592 89
all 22593
imp 22594 89
imp 22595 89
all 22596
imp 22597 89
= 58 257
imp 22599 89
all 22600
spec 18441 198 2198
spec 298 1 2198
mp 298 22602 22603
spec 14598 117 14600
+ 198 5
= 22606 17
spec 483 5 2198
+ 6 17
= 22609 1
+ 51 13
+ 173 5
= 1 22612
= 22612 1
+ 4332 5
= 22615 1
+ 51 18
= 22617 294
refl 5383
law 22619
subst 22618 8 13 15990 22620
spec 12365 1 12366
subst 22616 5383 22611 22621 22622
= 22612 13
refl 7
law 22625
subst 22624 6 4629 7828 22626
subst 22614 5382 22611 22623 22627
subst 22613 7 22611 22628 22626
+ 294 5
spec 5384 5 5387
= 22609 42
refl 22606
law 22633
subst 22632 198 294 5425 22634
subst 22610 22630 22611 22631 22635
subst 22610 22611 7 22629 22636
subst 22610 7 17 2198 22637
mp 22607 22608 22638
intro 22639
mp 485 22605 22640
mp 7457 22641 2198
mp 919 22604 22642
* 18587 5
s 21981
= 22644 22645
imp 22646 89
all 22647
imp 22648 89
imp 22649 89
all 22650
imp 22651 89
* 17104 1
* 17103 17103
* 17103 22654
s 22655
= 22653 22656
imp 22657 89
all 22658
= 294 17103
imp 22660 89
all 22661
imp 22662 89
spec 409 442 2198
= 294 630
imp 22665 89
all 22666
imp 22667 89
imp 307 22668
imp 12977 22669
spec 314 173 2198
spec 22670 257 22671
mp 12973 22672 19850
mp 3173 22673 2198
mp 22663 22664 22674
* 625 752
s 22676
* 22677 5
s 21966
= 22678 22679
imp 22680 89
all 22681
imp 22682 89
imp 22683 89
all 22684
imp 22685 89
* 623 18586
* 9308 22687
+ 22688 5
* 18587 22689
= 22690 22645
imp 22691 89
all 22692
imp 22693 89
* 361 17103
* 2158 22695
+ 22696 1
spec 22684 22697 2198
* 17104 22697
* 17717 22696
s 22700
= 22699 22701
spec 22692 22696 2198
= 22690 1
* 17104 22696
+ 22705 22653
* 18587 22688
+ 22707 22644
= 22708 1
+ 22705 22656
* 18586 18586
* 18586 22711
s 22712
+ 22707 22713
= 22714 1
* 575 22696
s 22716
+ 22705 22717
* 17655 22688
s 22719
+ 22707 22720
= 22721 1
+ 17104 575
* 22723 22696
s 22724
+ 18587 17655
* 22726 22688
s 22727
* 1 22688
s 22729
= 22728 22730
= 1 17746
= 17746 1
+ 361 173
* 22734 574
s 22735
+ 623 361
* 22737 581
s 22738
= 22739 1
+ 17103 575
s 22741
= 1 22726
+ 18587 1
+ 18586 1
s 22745
= 22744 22746
spec 11 17103 2198
spec 22747 575 22748
refl 22723
law 22750
subst 22743 22723 22742 22749 22751
= 22739 198
* 22737 1
+ 633 366
= 22754 22755
+ 625 5
* 22757 1
+ 4150 59
= 22758 22759
all 22760
spec 80 361 2198
spec 22761 173 22762
spec 22756 574 22763
refl 22736
law 22765
subst 22753 22735 22741 22764 22766
subst 22740 22742 22723 22752 22767
s 8831
= 17746 22769
+ 361 17
s 22771
= 1 22737
addS 361 17
law 22774
refl 22734
law 22776
subst 22773 22734 22772 22775 22777
= 625 198
+ 623 117
= 1 22780
refl 22771
law 22782
subst 22781 22771 132 2198 22783
subst 22779 132 22771 22784 4317
subst 4293 22772 22734 22778 22785
refl 17717
law 22787
subst 22770 623 22734 22786 22788
subst 22733 22736 22723 22768 22789
subst 22732 17717 22723 22790 22788
refl 22725
law 22792
subst 22731 22723 17717 22791 22793
+ 22705 22716
s 22795
+ 22707 22719
s 22797
= 22798 198
= 1 22727
* 22726 1
* 18587 1
* 17655 1
+ 22802 22803
= 22801 22804
+ 22677 5
* 22806 1
* 22677 1
+ 22808 59
= 22807 22809
all 22810
spec 80 17104 2198
spec 22811 575 22812
spec 22805 22696 22813
refl 22724
law 22815
subst 22800 22724 22795 22814 22816
refl 22796
law 22818
subst 22799 22795 22724 22817 22819
addS 22705 22716
law 22821
subst 22722 22796 22725 22820 22822
subst 22722 22725 22701 22794 22823
+ 22707 198
= 22714 22825
= 1 22719
= 22719 1
* 173 2158
* 574 22695
* 22829 22830
* 581 22687
* 1 22832
= 22833 22712
* 361 9308
= 1 22835
= 22835 1
* 361 2096
* 361 17
* 623 22839
= 22840 633
refl 22838
law 22842
subst 22841 2096 574 2198 22843
+ 22402 6193
+ 6339 22845
+ 5 22846
= 1 22840
= 22840 1
+ 5 6339
* 7147 22850
* 4291 20821
= 22852 1
+ 22850 22845
+ 20821 1
+ 17 22123
= 22855 22856
spec 4655 6339 4656
spec 22857 22845 22858
* 51 22850
* 117 22850
+ 22860 22861
* 51 20821
* 132 20821
+ 22863 22864
= 22865 1
+ 22850 22861
+ 20821 22864
= 22868 22855
= 22864 1
+ 6193 22402
spec 9385 22402 9386
* 117 6339
+ 153 22873
* 132 2033
+ 151 22875
= 22876 1
+ 6193 22873
+ 2031 22875
= 22879 9383
= 22875 1
* 5 411
* 17 1097
= 22883 70
refl 22882
law 22885
subst 22884 411 2033 6482 22886
* 6193 17
* 2031 1
* 17 1071
= 22889 22890
spec 6344 117 6345
spec 22891 17 22892
* 153 17
* 151 117
= 22895 1598
refl 22894
law 22897
subst 22896 153 6193 9389 22898
= 1 22895
* 151 1
* 132 70
= 22901 22902
spec 8947 5 8948
spec 22903 17 22904
subst 22900 22894 22873 22905 22898
subst 22881 22894 22888 22899 22906
subst 22881 22888 22882 22893 22907
subst 22881 22882 22402 22887 22908
refl 22878
law 22910
subst 22880 22873 22402 22909 22911
+ 1 22875
= 22876 22913
refl 22874
law 22915
subst 22914 153 6193 9389 22916
subst 22877 22878 22871 22912 22917
* 132 25
+ 151 1071
= 22919 22920
spec 9802 5 9803
spec 22921 6339 22922
subst 22870 22874 22871 22918 22923
subst 22870 22871 22845 22872 22924
refl 22867
law 22926
subst 22869 22861 22845 22925 22927
+ 1 22864
= 22865 22929
= 22863 1
* 51 6339
+ 223 22932
+ 2642 21555
= 22934 1
+ 5 22932
+ 17 21555
= 22937 25
spec 56 6339 2198
refl 22936
law 22940
subst 22938 22932 6339 22939 22941
+ 1 21555
= 22934 22943
refl 22933
law 22945
subst 22944 223 5 4674 22946
subst 22935 22936 22850 22942 22947
spec 21575 6339 21576
subst 22931 22933 22850 22948 22949
refl 22862
law 22951
subst 22930 22860 22850 22950 22952
subst 22866 22867 22854 22928 22953
spec 9545 22850 9546
subst 22853 22862 22854 22954 22955
subst 22853 22854 22847 22859 22956
* 7147 2096
* 4291 22839
= 22959 9543
= 22839 1
* 4332 5
* 7147 17
= 22963 1
+ 223 69
+ 2642 411
= 22966 1
+ 5 69
+ 17 411
= 22969 25
refl 22968
law 22971
subst 22970 69 6339 6351 22972
= 22966 22427
refl 22965
law 22975
subst 22974 223 5 4674 22976
subst 22967 22968 22850 22973 22977
= 21648 21651
spec 4690 17 4691
spec 22979 5 22980
subst 22964 22965 22850 22978 22981
= 22839 4695
refl 2096
law 22984
subst 22983 173 4332 4356 22985
subst 22961 22962 22850 22982 22986
refl 22958
law 22988
subst 22960 2096 22850 22987 22989
* 1 22839
= 22840 22991
subst 22992 361 7147 9566 22843
subst 22849 22958 22851 22990 22993
subst 22849 22851 22847 22957 22994
subst 22848 22838 22847 22995 22843
* 4332 9522
+ 17 2031
* 7147 22998
= 22999 1
+ 6339 22402
+ 9522 23001
+ 2033 22497
+ 22998 23003
= 23004 1
+ 6193 23001
+ 5 23006
+ 2031 23003
+ 17 23008
= 23009 25
= 23008 1
+ 6339 22871
+ 2031 22497
+ 2033 23013
= 23014 22123
refl 23012
law 23016
subst 23015 22871 22845 22872 23017
+ 2031 22123
+ 2033 9383
= 23019 23020
+ 859 8
+ 5 6387
= 23022 23023
all 23024
spec 34 6193 2198
spec 23025 6339 23026
spec 23021 22402 23027
subst 23011 23012 22846 23018 23028
refl 23007
law 23030
subst 23010 23006 22846 23029 23031
+ 22998 1
+ 17 9383
= 23033 23034
spec 4655 6193 4656
spec 23035 23001 23036
subst 23005 23007 22847 23032 23037
* 51 9522
* 17 9522
+ 23039 23040
* 51 22998
* 117 22998
+ 23042 23043
= 23044 1
+ 9522 23040
+ 22998 23043
= 23047 23033
= 23043 1
+ 69 22533
* 117 2031
+ 411 23051
= 23052 1
+ 6339 22533
+ 2033 23051
= 23055 22123
= 23051 1
* 6339 117
spec 6343 117 6346
* 411 132
= 23060 4442
refl 22543
law 23062
subst 23061 69 6339 6351 23063
= 1 23060
spec 6358 117 6359
subst 23065 22543 22533 23066 23063
subst 23057 22543 23058 23064 23067
subst 23057 23058 22402 23059 23068
refl 23054
law 23070
subst 23056 22533 22402 23069 23071
+ 1 23051
= 23052 23073
refl 23050
law 23075
subst 23074 69 6339 6351 23076
subst 23053 23054 23001 23072 23077
* 117 25
+ 411 316
= 23079 23080
spec 6296 5 6297
spec 23081 6193 23082
subst 23049 23050 23001 23078 23083
refl 23046
law 23085
subst 23048 23040 23001 23084 23086
+ 1 23043
= 23044 23088
= 23042 1
+ 223 22214
* 51 2031
+ 2642 23092
= 23093 1
+ 5 22214
+ 17 23092
= 23096 25
spec 56 6193 2198
refl 23095
law 23099
subst 23097 22214 6193 23098 23100
+ 1 23092
= 23093 23102
refl 23091
law 23104
subst 23103 223 5 4674 23105
subst 23094 23095 9522 23101 23106
spec 21575 6193 21576
subst 23090 23091 9522 23107 23108
refl 23041
law 23110
subst 23089 23039 9522 23109 23111
subst 23045 23046 23002 23087 23112
spec 22979 9522 22980
subst 23000 23041 23002 23113 23114
subst 23000 23002 22847 23038 23115
* 4332 2158
* 7147 9308
= 23118 21648
refl 23117
law 23120
subst 23119 2158 9522 9570 23121
* 1 9308
= 22835 23123
refl 22829
law 23125
subst 23124 173 4332 4356 23126
subst 22837 23117 22997 23122 23127
subst 22837 22997 22847 23116 23128
subst 22837 22847 22838 22996 23129
subst 22837 22838 17103 22844 23130
subst 22836 22829 17103 23131 23126
* 18586 1
= 23133 22712
= 1 22832
= 22832 1
* 574 361
* 23137 17103
* 581 623
* 23139 18586
* 1 18586
= 23140 23141
= 5707 8831
spec 66 574 2198
spec 23143 361 23144
refl 23138
law 23146
subst 23142 23137 17103 23145 23147
= 1 23140
* 23139 1
* 581 633
= 23150 23151
* 5778 1
* 752 59
= 23153 23154
all 23155
spec 86 574 2198
spec 23156 361 23157
spec 23152 17103 23158
subst 23149 23138 22830 23159 23147
subst 23136 23138 22654 23148 23160
refl 22830
law 23162
subst 23135 22830 22654 23161 23163
refl 22655
law 23165
subst 23134 22654 22830 23164 23166
subst 22834 17103 22829 23132 23167
* 9308 1
* 17655 23169
* 22835 5707
= 23170 23171
* 17701 59
* 630 5780
= 23173 23174
all 23175
* 10918 59
* 1483 70
= 23177 23178
all 23179
all 23180
spec 417 173 2198
spec 23181 574 23182
spec 23176 2158 23183
spec 23172 22695 23184
subst 22828 22831 22655 23168 23185
refl 22716
law 23187
subst 22827 22716 22655 23186 23188
refl 22710
law 23190
subst 22826 22655 22716 23189 23191
subst 22715 22718 22701 22824 23192
+ 22707 1
= 22708 23194
refl 22706
law 23196
subst 23195 22653 22656 2198 23197
subst 22709 22710 22701 23193 23198
+ 22688 1
* 18587 23200
+ 22707 22802
= 23201 23202
* 22677 8
+ 22678 22808
= 23204 23205
all 23206
spec 74 17104 2198
spec 23207 22696 23208
spec 23203 1 23209
subst 22704 22706 22701 23199 23210
mp 22702 22703 23211
intro 23212
mp 22694 22698 23213
intro 23214
mp 22686 2198 23215
intro 23216
gen 23217
mp 22659 22675 23218
intro 23219
dne 23220
mp 22652 2198 23221
intro 23222
gen 23223
mp 22601 22643 23224
intro 23225
dne 23226
mp 22598 2198 23227
intro 23228
gen 23229
mp 440 2198 23230
intro 23231
dne 23232
intro 23233
intro 23234
intro 23235
intro 23236
gen 23237
gen 23238
gen 23239
gen 23240
mp 463 22588 23241
intro 23242
* 1097 69
= 23244 1
* 117 83
* 117 69
* 132 23247
= 23248 1
* 117 21114
* 151 153
= 1 23251
spec 22903 70 22904
refl 413
law 23254
subst 23252 413 23250 23253 23255
= 23248 1071
= 23247 1
* 17 153
= 1 23259
= 23259 1
= 23259 70
refl 21114
law 23263
subst 23262 70 4695 6239 23264
subst 23261 22531 22398 22552 23265
subst 23260 21114 22398 23266 23264
* 17 64
= 22873 1
* 1 69
= 22882 59
refl 23270
law 23272
subst 23271 69 6339 6351 23273
* 4695 5
spec 6263 5 6264
* 70 5
= 22894 4695
refl 23277
law 23279
subst 23278 70 4695 6239 23280
= 1 22894
spec 6275 5 6281
subst 23282 23277 23268 23283 23280
subst 23269 23277 23275 23281 23284
subst 23269 23275 23270 23276 23285
subst 23269 23270 22398 23274 23286
= 23247 316
refl 83
law 23289
subst 23288 59 64 11785 23290
subst 23258 23268 22398 23287 23291
subst 23258 22398 21114 23267 23292
refl 23246
law 23294
subst 23257 83 21114 23293 23295
subst 23249 23250 413 23256 23296
spec 21491 59 21492
subst 23245 23246 413 23297 23298
gen 23299
gen 23300
gen 23301
gen 23302
mp 418 23243 23303
intro 23304
* 17 2095
s 23306
= 2098 23307
imp 23308 89
all 23309
imp 23310 89
s 59
* 6 23312
= 23313 404
spec 23309 23312 2198
s 64
* 198 23316
* 1 5320
s 23318
= 23317 23319
* 6 5
s 23321
* 5291 23322
= 23323 1
+ 5320 23318
+ 5320 23325
+ 5320 23326
+ 1 23327
+ 1 23328
+ 1 23329
+ 51 23330
+ 51 23331
* 198 5311
s 23333
* 6 5290
s 23335
= 1 23336
= 23336 1
+ 23331 51
+ 402 403
+ 402 23340
+ 402 23341
+ 5 23342
+ 5 23343
+ 5 23344
+ 51 23345
+ 23346 51
= 23347 1
+ 23330 51
+ 51 23349
+ 23345 51
+ 51 23351
= 23352 294
= 23351 1
+ 51 23329
+ 1 23355
spec 21605 23329 21607
+ 23329 51
+ 1 23358
+ 23344 51
+ 5 23360
= 23361 8
= 23360 1
+ 51 23328
+ 1 23364
spec 21605 23328 21607
+ 23328 51
+ 1 23367
+ 23343 51
+ 5 23369
= 23370 8
= 23369 1
+ 51 23327
+ 1 23373
spec 21605 23327 21607
+ 23327 51
+ 1 23376
+ 23342 51
+ 5 23378
= 23379 8
= 23378 1
+ 51 23326
+ 5320 23382
+ 402 294
+ 402 1
+ 51 23385
= 23384 23386
+ 2095 8
+ 2095 1
+ 5 23389
= 23388 23390
all 23391
spec 34 5320 2198
spec 23392 51 23393
spec 23387 23326 23394
+ 23326 51
+ 5320 23396
+ 23341 51
+ 402 23398
= 23399 23385
= 23398 1
+ 51 23325
+ 5320 23402
spec 23387 23325 23394
+ 23325 51
+ 5320 23405
+ 23340 51
+ 402 23407
= 23408 23385
= 23407 1
+ 51 23318
+ 5320 23411
spec 23387 23318 23394
+ 23318 51
+ 5320 23414
+ 403 51
+ 402 23416
= 23417 23385
+ 403 1
+ 1 403
= 23419 23420
spec 15 23318 2198
spec 23421 51 23422
refl 23415
law 23424
subst 23418 23414 23411 23423 23425
+ 23340 1
+ 402 23419
= 23427 23428
+ 2095 5
+ 23430 1
= 23431 23388
all 23432
spec 23 5320 2198
spec 23433 23318 23434
spec 23429 51 23435
subst 23410 23415 23412 23426 23436
subst 23410 23412 23402 23413 23437
refl 23406
law 23439
subst 23409 23405 23402 23438 23440
+ 23341 1
+ 402 23427
= 23442 23443
spec 23433 23325 23434
spec 23444 51 23445
subst 23401 23406 23403 23441 23446
subst 23401 23403 23382 23404 23447
refl 23397
law 23449
subst 23400 23396 23382 23448 23450
+ 23342 1
+ 402 23442
= 23452 23453
spec 23433 23326 23434
spec 23454 51 23455
subst 23381 23397 23383 23451 23456
subst 23381 23383 23373 23395 23457
refl 23377
law 23459
subst 23380 23376 23373 23458 23460
+ 23343 1
+ 5 23452
= 23462 23463
spec 22 23327 20224
spec 23464 51 23465
subst 23372 23377 23374 23461 23466
subst 23372 23374 23364 23375 23467
refl 23368
law 23469
subst 23371 23367 23364 23468 23470
+ 23344 1
+ 5 23462
= 23472 23473
spec 22 23328 20224
spec 23474 51 23475
subst 23363 23368 23365 23471 23476
subst 23363 23365 23355 23366 23477
refl 23359
law 23479
subst 23362 23358 23355 23478 23480
+ 23345 1
+ 5 23472
= 23482 23483
spec 22 23329 20224
spec 23484 51 23485
subst 23354 23359 23356 23481 23486
subst 23354 23356 23331 23357 23487
refl 23350
law 23489
subst 23353 23349 23331 23488 23490
+ 23346 1
+ 51 23482
= 23492 23493
spec 5385 23330 5386
spec 23494 51 23495
subst 23348 23350 23332 23491 23496
s 23331
= 1 23347
+ 23331 0
s 23500
+ 23346 0
s 23502
= 23503 198
add0 23331
law 23505
refl 23501
law 23507
subst 23504 23500 23331 23506 23508
addS 23331 0
law 23510
subst 23348 23501 23498 23509 23511
refl 23339
law 23513
subst 23499 23339 23498 23512 23514
= 23336 198
= 23335 1
* 294 5323
* 4629 5445
= 23519 1
+ 1 23326
+ 5323 23521
+ 5 23341
+ 5445 23523
= 23524 1
+ 5322 23521
+ 51 23526
+ 5444 23523
+ 51 23528
= 23529 294
= 23528 1
+ 5321 23521
+ 1 23532
+ 5443 23523
+ 5 23534
= 23535 8
= 23534 1
+ 5320 23521
+ 1 23538
+ 402 23523
+ 5 23540
= 23541 8
+ 402 8
+ 5 23385
= 23543 23544
spec 23392 1 23393
spec 23545 23326 23546
refl 23539
law 23548
subst 23542 23538 23328 23547 23549
+ 5443 1
= 23551 23544
spec 22 5320 20224
spec 23552 23521 23553
subst 23537 23539 23329 23550 23554
refl 23533
law 23556
subst 23536 23532 23329 23555 23557
+ 5444 1
+ 5 23551
= 23559 23560
spec 22 5321 20224
spec 23561 23521 23562
subst 23531 23533 23330 23558 23563
refl 23527
law 23565
subst 23530 23526 23330 23564 23566
+ 51 23559
= 5447 23568
spec 5385 5322 5386
spec 23569 23521 23570
subst 23525 23527 23331 23567 23571
* 51 5323
* 1 5323
+ 23573 23574
* 51 5445
* 5 5445
+ 23576 23577
= 23578 1
+ 5323 23574
+ 5445 23577
= 23581 5447
= 23577 1
* 1 5322
+ 52 23584
* 5 5444
+ 5236 23586
= 23587 1
+ 1 23584
+ 5 23586
= 23590 8
= 23586 1
* 1 5321
+ 5320 23593
* 5 5443
+ 402 23595
= 23596 23385
* 5 8
+ 402 59
= 23598 23599
spec 73 1 5489
spec 23600 5320 23601
refl 23594
law 23603
subst 23597 23593 23325 23602 23604
spec 23600 5321 23601
subst 23592 23594 23326 23605 23606
refl 23589
law 23608
subst 23591 23584 23326 23607 23609
+ 1 23586
= 23587 23611
refl 23585
law 23613
subst 23612 52 1 5242 23614
subst 23588 23589 23521 23610 23615
spec 5488 5322 5490
subst 23583 23585 23521 23616 23617
refl 23580
law 23619
subst 23582 23574 23521 23618 23620
+ 1 23577
= 23578 23622
= 23576 1
* 51 5322
+ 5499 23625
* 51 5444
+ 5499 23627
= 23628 1
+ 51 23625
+ 51 23627
= 23631 294
= 23627 1
* 51 5321
+ 55 23634
* 51 5443
+ 223 23636
= 23637 1
+ 1 23634
+ 5 23636
= 23640 8
= 23636 1
* 51 5320
+ 55 23643
* 51 402
+ 223 23645
= 23646 1
+ 1 23643
+ 5 23645
= 23649 8
spec 56 5320 2198
refl 23648
law 23652
subst 23650 23643 5320 23651 23653
+ 1 23645
= 23646 23655
refl 23644
law 23657
subst 23656 55 1 5347 23658
subst 23647 23648 5321 23654 23659
spec 5520 1 5521
spec 5519 5320 23661
subst 23642 23644 5321 23660 23662
refl 23639
law 23664
subst 23641 23634 5321 23663 23665
+ 1 23636
= 23637 23667
refl 23635
law 23669
subst 23668 55 1 5347 23670
subst 23638 23639 5322 23666 23671
spec 5519 5321 23661
subst 23633 23635 5322 23672 23673
refl 23630
law 23675
subst 23632 23625 5322 23674 23676
+ 1 23627
= 23628 23678
refl 23626
law 23680
subst 23679 5499 51 5511 23681
subst 23629 23630 5323 23677 23682
spec 5516 5322 5522
subst 23624 23626 5323 23683 23684
refl 23575
law 23686
subst 23623 23573 5323 23685 23687
subst 23579 23580 23522 23621 23688
spec 4689 5323 5351
subst 23520 23575 23522 23689 23690
subst 23520 23522 23331 23572 23691
* 294 5311
* 4629 5290
= 23694 4687
refl 23693
law 23696
subst 23695 5311 5323 5544 23697
* 1 5290
= 23335 23699
refl 23333
law 23701
subst 23700 198 294 5425 23702
subst 23517 23693 23518 23698 23703
subst 23517 23518 23331 23692 23704
refl 23334
law 23706
subst 23516 23333 23331 23705 23707
subst 23338 23498 23339 23515 23708
subst 23338 23339 23332 23497 23709
subst 23337 23334 23332 23710 23707
+ 51 5321
* 5329 23712
+ 51 5443
* 5331 23714
= 23715 1
+ 1 23521
+ 51 23717
+ 23712 23718
+ 5 23523
+ 51 23720
+ 23714 23721
= 23722 1
+ 5321 23718
+ 51 23724
+ 5443 23721
+ 51 23726
= 23727 294
= 23726 1
+ 5320 23718
+ 1 23730
+ 402 23721
+ 5 23732
= 23733 8
= 23732 1
+ 5320 23717
+ 51 23736
+ 402 23720
+ 51 23738
= 23739 294
= 23738 1
spec 23545 23521 23546
subst 23741 23539 23329 23550 23742
refl 23737
law 23744
subst 23740 23736 23329 23743 23745
spec 23387 23717 23394
subst 23735 23737 23355 23746 23747
refl 23731
law 23749
subst 23734 23730 23355 23748 23750
spec 23552 23718 23553
subst 23729 23731 23356 23751 23752
subst 23729 23356 23331 23357 23753
refl 23725
law 23755
subst 23728 23724 23331 23754 23756
+ 23714 1
+ 51 23551
= 23758 23759
spec 5385 5321 5386
spec 23760 23718 23761
subst 23723 23725 23332 23757 23762
* 51 23712
* 294 23712
+ 23764 23765
* 51 23714
* 4629 23714
+ 23767 23768
= 23769 1
+ 23712 23765
+ 23714 23768
= 23772 23758
= 23768 1
+ 1 23325
+ 23712 23775
+ 5 23340
+ 23714 23777
= 23778 1
+ 5321 23775
+ 51 23780
+ 5443 23777
+ 51 23782
= 23783 294
= 23782 1
+ 5320 23775
+ 1 23786
+ 402 23777
+ 5 23788
= 23789 8
spec 23545 23325 23546
refl 23787
law 23792
subst 23790 23786 23521 23791 23793
spec 23552 23775 23553
subst 23785 23787 23717 23794 23795
refl 23781
law 23797
subst 23784 23780 23717 23796 23798
spec 23760 23775 23761
subst 23779 23781 23718 23799 23800
* 1 23712
+ 23764 23802
* 5 23714
+ 23767 23804
= 23805 1
+ 23712 23802
+ 23714 23804
= 23808 23758
= 23804 1
+ 52 23593
+ 5236 23595
= 23812 1
+ 1 23593
+ 5 23595
= 23815 8
refl 23814
law 23817
subst 23816 23593 23325 23602 23818
+ 1 23595
= 23812 23820
refl 23811
law 23822
subst 23821 52 1 5242 23823
subst 23813 23814 23775 23819 23824
spec 5488 5321 5490
subst 23810 23811 23775 23825 23826
refl 23807
law 23828
subst 23809 23802 23775 23827 23829
+ 1 23804
= 23805 23831
= 23767 1
+ 5499 23634
+ 5499 23636
= 23835 1
+ 51 23634
+ 51 23636
= 23838 294
refl 23837
law 23840
subst 23839 23634 5321 23663 23841
= 23835 23667
refl 23834
law 23844
subst 23843 5499 51 5511 23845
subst 23836 23837 23712 23842 23846
spec 5516 5321 5522
subst 23833 23834 23712 23847 23848
refl 23803
law 23850
subst 23832 23764 23712 23849 23851
subst 23806 23807 23776 23830 23852
spec 4689 23712 5351
subst 23774 23803 23776 23853 23854
subst 23774 23776 23718 23801 23855
refl 23771
law 23857
subst 23773 23765 23718 23856 23858
+ 1 23768
= 23769 23860
refl 23766
law 23862
subst 23861 23764 23712 23849 23863
subst 23770 23771 23719 23859 23864
spec 5365 23712 5366
subst 23716 23766 23719 23865 23866
subst 23716 23719 23332 23763 23867
* 198 1
s 23869
* 5329 23870
* 5331 23322
= 23872 5363
= 23322 1
+ 5321 51
+ 5443 51
= 23876 1
+ 51 5320
+ 1 23878
spec 21605 5320 21607
+ 5320 51
+ 1 23881
+ 402 51
+ 5 23883
= 23884 8
= 23385 5345
spec 15 5320 2198
spec 23886 51 23887
refl 23882
law 23889
subst 23885 23881 23878 23888 23890
spec 23552 51 23553
subst 23877 23882 23879 23891 23892
subst 23877 23879 23712 23880 23893
s 5321
= 1 23876
+ 5321 0
s 23897
+ 5443 0
s 23899
= 23900 198
add0 5321
law 23902
refl 23898
law 23904
subst 23901 23897 5321 23903 23905
addS 5321 0
law 23907
subst 23877 23898 23895 23906 23908
refl 23875
law 23910
subst 23896 23875 23895 23909 23911
= 23322 198
= 23321 1
= 23321 64
refl 23869
law 23916
subst 23915 198 294 5425 23917
subst 23914 5334 5321 5353 23918
refl 23870
law 23920
subst 23913 23869 5321 23919 23921
subst 23874 23895 23875 23912 23922
subst 23874 23875 23712 23894 23923
refl 23871
law 23925
subst 23873 23870 23712 23924 23926
* 1 23322
= 23323 23928
* 5312 23870
refl 23930
law 23931
subst 23929 5312 5329 5430 23932
subst 23324 23871 23713 23927 23933
subst 23324 23713 23332 23868 23934
subst 23324 23332 23334 23711 23935
subst 23320 198 5 5289 23936
mp 23314 23315 23937
intro 23938
mp 23311 2198 23939
intro 23940
gen 23941
mp 201 16592 23942
intro 23943
dne 23944
intro 23945
gen 23946
mp 410 23305 23947
intro 23948
spec 203 1 2198
mp 197 23950 16451
intro 23951
gen 23952
mp 401 23949 23953
intro 23954
imp 388 89
all 23956
= 18965 17
imp 23958 89
all 23959
imp 23960 89
imp 23961 89
imp 678 23962
imp 23963 89
imp 23964 89
all 23965
imp 23966 89
* 198 5
spec 378 23968 2198
spec 23967 17 23969
imp 686 89
all 23971
imp 23972 89
spec 23971 1 2198
imp 18972 686
* 443 1
+ 23976 5
= 23977 574
imp 23978 89
all 23979
imp 23980 89
imp 23981 89
imp 16838 23982
imp 23983 89
imp 23984 16847
all 23985
= 381 581
imp 23987 89
all 23988
imp 23989 89
imp 23990 89
imp 247 23991
imp 23992 89
= 581 249
imp 23994 89
all 23995
imp 23996 89
imp 23997 89
imp 247 23998
imp 23999 89
imp 23993 24000
all 24001
all 24002
spec 392 117 2198
spec 24003 17 24004
spec 23986 5 24005
spec 23975 1 24006
mp 388 24007 2198
mp 256 23974 24008
intro 24009
mp 23973 2198 24010
intro 24011
gen 24012
mp 23957 23970 24013
intro 24014
dne 24015
gen 24016
gen 24017
gen 24018
mp 399 23955 24019
intro 24020
mp 387 2198 19111
intro 24022
dne 24023
mp 247 2198 24024
mp 385 2198 2198
intro 24026
intro 24027
mp 387 2198 24028
intro 24029
dne 24030
spec 526 1 2198
= 1 19124
subst 24033 381 132 2198 19132
subst 2595 381 249 19133 24034
mp 250 24032 24035
intro 24036
mp 528 2198 24037
intro 24038
gen 24039
mp 384 24031 24040
intro 24041
dne 24042
mp 253 24025 24043
intro 24044
intro 24045
gen 24046
gen 24047
gen 24048
gen 24049
mp 393 24021 24050
intro 24051
= 367 173
imp 24053 89
all 24054
imp 24055 89
imp 24056 89
imp 365 24057
imp 24058 89
imp 24059 89
all 24060
imp 24061 89
imp 377 24062
all 24063
= 16599 0
imp 24065 89
all 24066
imp 24067 89
imp 24068 89
imp 11399 24069
imp 24070 89
imp 24071 89
all 24072
imp 24073 89
ind 377
+ 58 0
= 24076 0
imp 24077 89
all 24078
imp 24079 89
imp 24080 89
imp 298 24081
imp 24082 89
spec 24072 0 2198
mp 298 2198 22603
* 198 0
+ 24086 0
= 24087 0
spec 24078 0 2198
* 6 0
+ 24090 0
= 24091 1
mul0 198
law 24093
add0 24086
law 24095
subst 24092 24086 0 24094 24096
mp 24088 24089 24097
intro 24098
mp 24080 24085 24099
intro 24100
mp 24083 24084 24101
intro 24102
mp 24074 24075 24103
+ 633 5
= 24105 361
imp 24106 89
all 24107
imp 24108 89
imp 24109 89
imp 16614 24110
imp 24111 89
imp 24112 89
all 24113
imp 24114 89
mp 371 2198 2198
intro 24116
intro 24117
mp 373 2198 24118
intro 24119
dne 24120
+ 4150 5
= 24122 623
imp 24123 89
all 24124
imp 24125 89
imp 24126 89
imp 16629 24127
imp 24128 89
imp 24129 89
all 24130
imp 24131 89
= 6 361
imp 24133 89
= 17047 623
imp 24135 89
all 24136
imp 24137 89
+ 633 173
= 24139 361
imp 24140 89
all 24141
imp 24142 89
imp 24143 89
imp 24138 24144
imp 24145 89
spec 24130 6 2198
imp 3852 89
= 17052 5
imp 24149 89
all 24150
imp 24151 89
imp 24148 24152
imp 3856 24153
spec 215 6 2198
spec 24154 361 24155
mp 18322 24156 2198
mp 24134 24157 2198
mp 24138 2198 24158
+ 366 6
= 24160 173
spec 24141 1 2198
+ 630 173
= 24163 1
s 367
s 19154
= 24166 198
refl 24165
law 24168
subst 24167 367 17 2198 24169
addS 366 5
law 24171
subst 24164 24165 173 24170 24172
mp 24161 24162 24173
intro 24174
mp 24143 24159 24175
intro 24176
mp 24146 24147 24177
intro 24178
mp 24132 2198 24179
intro 24180
+ 633 0
= 24182 361
imp 24183 89
all 24184
imp 24185 89
imp 24186 89
imp 12977 24187
imp 24188 89
spec 24130 0 2198
spec 298 117 2198
mp 12977 2198 24191
* 361 198
+ 24193 0
= 24194 173
spec 24184 198 2198
+ 19567 0
= 24197 1
+ 366 361
= 19413 1
+ 64 1
+ 64 173
= 24201 24202
= 1 623
subst 3981 6 361 2198 3983
refl 361
law 24206
subst 24204 361 6 24205 24207
+ 58 6
refl 24209
law 24210
subst 24203 6 361 24208 24211
subst 24200 24160 173 24173 24212
mulS 361 1
law 24214
add0 24193
law 24216
subst 24198 24193 24199 24215 24217
subst 24198 24199 173 24213 24218
mp 24195 24196 24219
intro 24220
mp 24186 24192 24221
intro 24222
mp 24189 24190 24223
intro 24224
mp 24132 2198 24225
intro 24226
mp 24134 24181 24227
intro 24228
dne 24229
mp 24132 2198 24230
intro 24231
gen 24232
mp 370 24121 24233
intro 24234
dne 24235
intro 24236
mp 373 2198 19305
intro 24238
dne 24239
mp 365 24237 24240
mp 24115 2198 24241
intro 24242
gen 24243
mp 376 2198 24244
intro 24245
dne 24246
intro 24247
gen 24248
mp 24064 24104 24249
gen 24250
mp 379 24052 24251
intro 24252
= 8 361
imp 24254 89
all 24255
imp 24256 89
imp 24257 346
imp 307 24258
all 24259
imp 24260 350
imp 24261 89
imp 24262 89
imp 307 24263
imp 24264 89
imp 24265 89
all 24266
imp 24267 89
imp 358 24268
all 24269
imp 1032 346
imp 307 24271
all 24272
imp 24273 205
imp 24274 89
imp 24275 89
imp 307 24276
imp 24277 89
imp 24278 89
all 24279
imp 24280 89
ind 358
imp 1032 2146
imp 307 24283
all 24284
imp 107 89
imp 24285 24286
imp 24287 89
imp 24288 89
imp 298 24289
imp 24290 89
spec 24279 198 2198
= 294 0
imp 24293 89
all 24294
imp 24295 89
spec 186 0 2198
spec 3348 1 3349
spec 3347 0 24298
mp 307 24299 2198
mp 1032 24300 2198
mp 24296 24297 24301
intro 24302
dne 24303
intro 24304
intro 24305
gen 24306
mp 24285 2198 24307
mp 107 24308 18947
intro 24309
mp 24288 24085 24310
intro 24311
mp 24291 24292 24312
intro 24313
mp 24281 24282 24314
= 8 623
imp 24316 89
all 24317
imp 24318 89
imp 24319 346
imp 307 24320
all 24321
imp 697 89
imp 24322 24323
imp 24324 89
imp 24325 89
imp 307 24326
imp 24327 89
imp 24328 89
all 24329
imp 24330 89
* 5 173
= 294 24332
imp 24333 89
all 24334
imp 24335 89
* 17 361
= 59 24337
imp 24338 89
all 24339
imp 24340 89
imp 24257 24341
imp 307 24342
all 24343
= 118 24332
imp 24345 89
all 24346
imp 24347 89
imp 24348 89
imp 24344 24349
imp 24350 89
imp 24351 89
imp 24336 24352
imp 24353 89
spec 24329 5538 2198
spec 313 6 9285
mp 307 24356 2198
spec 298 5 2198
mp 16471 24357 24358
mp 24336 2198 24359
imp 3981 89
= 70 153
imp 24362 89
all 24363
imp 24364 89
imp 1372 24365
spec 327 1 2198
spec 326 5 24367
spec 24366 173 24368
imp 426 478
imp 307 24370
spec 24371 1 2198
mp 307 24372 2198
spec 214 173 11402
mp 24257 24374 2198
mp 24361 24375 2198
mp 365 11422 24376
mp 342 24373 24377
mp 346 24369 24378
mp 24341 2198 24379
intro 24380
= 64 24332
spec 24339 5 2198
= 4695 24337
subst 986 1 173 2198 5600
* 1 361
= 366 24386
spec 66 173 2198
spec 24387 5 24388
subst 24384 173 1 24385 24389
mp 24382 24383 24390
intro 24391
mp 24341 2198 24392
intro 24393
mp 24361 24381 24394
intro 24395
dne 24396
intro 24397
intro 24398
gen 24399
mp 24344 2198 24400
= 8 24332
imp 24402 89
all 24403
imp 24404 89
spec 15205 1 15206
spec 14684 5538 24406
mp 126 24407 2198
spec 337 1 2198
spec 336 6 24409
mp 16471 24410 24358
mp 24405 24408 24411
mp 24348 24401 24412
intro 24413
mp 24351 24360 24414
intro 24415
mp 24354 24355 24416
intro 24417
intro 24418
mp 126 2198 2198
intro 24420
intro 24421
mp 351 2198 24422
intro 24423
dne 24424
mp 126 24419 24425
intro 24426
mp 349 2198 2198
intro 24428
intro 24429
mp 351 2198 24430
intro 24431
dne 24432
mp 349 24427 24433
intro 24434
mp 352 2198 2198
intro 24436
intro 24437
mp 354 2198 24438
intro 24439
dne 24440
mp 352 24435 24441
intro 24442
mp 354 2198 18288
intro 24444
dne 24445
mp 307 24443 24446
intro 24447
mp 355 24448 2198
mp 24331 2198 24449
intro 24450
gen 24451
mp 357 2198 24452
intro 24453
dne 24454
intro 24455
gen 24456
mp 24270 24315 24457
gen 24458
mp 360 24253 24459
intro 24460
+ 10248 1
= 24462 69
imp 24463 89
all 24464
imp 24465 89
= 25 10248
imp 24467 89
all 24468
imp 24469 89
= 118 2763
imp 24471 89
all 24472
imp 24473 89
+ 2763 1
= 24475 5
imp 24476 89
all 24477
imp 24478 89
imp 24479 126
imp 24474 24480
spec 14685 5236 14686
spec 24481 59 24482
= 5 5236
spec 7597 5236 7598
= 1 10248
refl 5236
law 24487
subst 24486 5236 5 8759 24488
mp 24484 24485 24489
mp 24470 24483 24490
= 24475 153
imp 24492 89
all 24493
imp 24494 89
imp 307 24495
imp 10171 24496
= 152 1069
imp 24498 89
all 24499
imp 24500 89
imp 113 24501
imp 10003 24502
all 24503
= 7832 153
imp 24505 89
all 24506
imp 24507 89
imp 113 24508
imp 15638 24509
all 24510
all 24511
spec 162 5 2198
spec 24512 5 24513
spec 24504 51 24514
spec 24497 1 24515
mp 7871 24516 7913
mp 307 24517 2198
mp 24466 24491 24518
intro 24519
gen 24520
gen 24521
mp 338 24461 24522
intro 24523
= 11436 4641
imp 24525 89
all 24526
imp 24527 89
= 6726 18
imp 24529 89
all 24530
imp 24531 89
imp 24532 14682
all 24533
spec 171 5 2198
spec 24534 1 24535
spec 169 51 24536
= 174 4641
imp 24538 89
all 24539
imp 24540 89
= 11436 173
imp 24542 89
all 24543
imp 24544 89
= 11467 361
imp 24546 89
all 24547
imp 24548 89
imp 3856 11475
imp 24549 24550
+ 4288 1
= 24552 17
imp 24553 89
all 24554
imp 24555 89
= 24552 5
imp 24557 89
all 24558
imp 24559 89
imp 113 24560
imp 24556 24561
all 24562
spec 130 4641 2198
spec 24563 6 24564
spec 24551 4661 24565
= 4641 6
imp 7808 11475
spec 115 4641 2198
spec 24568 6 24569
subst 3981 6 4629 7828 3983
subst 7808 4629 6 24571 4647
mp 24567 24570 24572
mp 24545 24566 24573
imp 191 3856
imp 15646 24575
spec 7626 198 7627
spec 24576 4661 24577
mp 178 24578 2198
mp 11431 24579 11451
mp 24541 24574 24580
mp 24528 24537 24581
intro 24582
gen 24583
gen 24584
mp 331 24524 24585
intro 24586
= 1071 411
imp 24588 89
all 24589
imp 24590 89
* 117 64
= 24592 69
spec 24589 64 2198
* 132 6339
= 24595 1
* 316 5
* 1069 17
= 24598 4695
refl 24597
law 24600
subst 24599 316 17 2198 24601
= 1 24598
spec 6278 5 8949
subst 24603 24597 24592 24604 24601
subst 24596 24597 69 24602 24605
mp 24593 24594 24606
intro 24607
mp 24591 2198 24608
intro 24609
gen 24610
mp 319 2198 24611
intro 24612
dne 24613
intro 24614
gen 24615
gen 24616
gen 24617
mp 328 24587 24618
intro 24619
+ 5499 1
= 24621 69
imp 24622 89
all 24623
imp 24624 89
= 294 5499
imp 24626 89
all 24627
imp 24628 89
= 24621 5
imp 24630 89
all 24631
imp 24632 89
imp 24633 307
imp 24629 24634
spec 3348 5499 3349
spec 24635 59 24636
= 51 5499
imp 2744 307
spec 115 51 2198
spec 24639 5499 24640
= 1 5499
refl 5499
law 24643
subst 24642 5499 51 5511 24644
mp 24638 24641 24645
mp 24629 24637 24646
= 24621 153
imp 24648 89
all 24649
imp 24650 89
imp 307 24651
imp 555 24652
= 2643 1069
imp 24654 89
all 24655
imp 24656 89
imp 113 24657
imp 422 24658
all 24659
spec 2658 5 2659
spec 24660 51 24661
spec 24653 1 24662
mp 303 24663 2198
mp 307 24664 2198
mp 24625 24647 24665
intro 24666
intro 24667
gen 24668
gen 24669
mp 315 24620 24670
intro 24671
gen 16477
mp 299 24672 24673
intro 24674
= 51 230
imp 24676 89
all 24677
imp 24678 89
imp 24679 89
imp 228 24680
imp 24681 89
= 51 249
imp 24683 89
all 24684
imp 24685 89
imp 24686 89
imp 247 24687
imp 24688 89
s 7775
+ 24690 1
= 24691 263
imp 24692 89
all 24693
imp 24694 89
+ 268 7775
= 51 24696
imp 24697 89
all 24698
imp 24699 89
imp 24700 89
imp 24695 24701
imp 24702 89
imp 24689 24703
imp 241 24704
all 24705
all 24706
imp 24682 89
imp 24707 24708
imp 24709 89
imp 24710 89
imp 24682 24711
imp 24712 89
imp 24713 89
all 24714
imp 24715 89
spec 290 51 2198
s 5499
= 222 24718
imp 24719 89
all 24720
imp 24721 89
* 1 24718
+ 24723 51
= 51 24724
imp 24725 89
all 24726
imp 24727 89
imp 24728 89
imp 24722 24729
imp 24730 89
* 173 51
s 24732
= 7 24733
imp 24734 89
all 24735
imp 24736 89
* 1 24733
+ 24738 5
= 51 24739
imp 24740 89
all 24741
imp 24742 89
imp 24743 89
imp 24737 24744
imp 24745 89
+ 9395 1
* 261 51
s 24748
= 24747 24749
imp 24750 89
all 24751
imp 24752 89
* 1 24749
+ 24754 6193
= 51 24755
imp 24756 89
all 24757
imp 24758 89
imp 24759 89
imp 24753 24760
imp 24761 89
imp 24746 24762
imp 241 24763
all 24764
all 24765
imp 24731 89
imp 24766 24767
imp 24768 89
imp 24769 89
imp 24731 24770
imp 24771 89
spec 24714 51 2198
+ 221 0
= 24774 24718
spec 24720 0 2198
= 24774 1
= 1 24718
= 24718 1
= 24718 198
refl 24718
law 24781
subst 24780 5499 51 5511 24782
subst 24779 221 4664 4712 24783
subst 24778 24718 4664 24784 24782
+ 4664 0
add0 4664
law 24787
= 24774 5248
refl 24774
law 24790
subst 24789 221 4664 4712 24791
subst 24777 24786 4664 24788 24792
subst 24777 4664 24718 24785 24793
mp 24775 24776 24794
intro 24795
mp 24722 2198 24796
* 0 24718
+ 24798 51
= 51 24799
spec 24726 0 2198
= 1 24799
= 24799 1
+ 0 51
spec 3 51 2198
= 24799 4661
= 24798 1
* 0 4664
spec 49 4664 2198
= 24798 48
refl 24798
law 24811
subst 24810 24718 4664 24784 24812
subst 24807 24808 0 24809 24813
refl 24799
law 24815
subst 24806 24798 0 24814 24816
subst 24803 24804 51 24805 24817
subst 24802 24799 51 24818 24816
mp 24800 24801 24819
intro 24820
mp 24728 24797 24821
intro 24822
mp 24731 2198 24823
mp 24766 2198 18369
mp 24731 24825 24823
intro 24826
mp 24769 24824 24827
intro 24828
mp 24772 24773 24829
intro 24830
mp 24716 24717 24831
intro 24832
gen 24833
mp 293 24675 24834
intro 24835
spec 17325 1 17326
mp 113 24837 2198
mp 192 24838 2198
mp 191 7629 24839
mp 209 24840 2198
mp 7618 7619 24841
intro 24842
dne 24843
intro 24844
intro 24845
gen 24846
gen 24847
mp 220 24836 24848
intro 24849
mp 197 23950 2198
spec 1722 1 2198
+ 623 5
= 24853 1
= 1 138
refl 140
law 24856
subst 24855 140 17 2198 24857
subst 947 17 140 24858 5077
= 24853 133
+ 51 4335
+ 117 198
+ 132 6
= 1 24863
= 24863 1
+ 132 4629
= 24866 1
+ 51 6725
= 24868 294
spec 6305 1 6306
refl 9024
law 24871
subst 24869 118 4335 24870 24872
+ 132 294
+ 51 133
= 24874 24875
spec 20622 51 20623
spec 24876 1 24877
subst 24867 9024 24861 24873 24878
= 24863 133
refl 24862
law 24881
subst 24880 198 294 5425 24882
subst 24865 9023 24861 24879 24883
subst 24864 24862 24861 24884 24882
+ 7147 1
+ 4291 5
= 24887 1
+ 4291 1
= 24889 24875
spec 5385 117 5386
spec 24890 1 24891
subst 24888 9024 24861 24873 24892
= 24853 13
refl 727
law 24895
subst 24894 361 7147 9566 24896
subst 24854 24886 24861 24893 24897
subst 24854 24861 24862 24885 24898
subst 24860 198 5 5289 24899
subst 24854 140 17 24859 24900
mp 7483 24852 24901
intro 24902
mp 1724 2198 24903
intro 24904
gen 24905
mp 201 24851 24906
intro 24907
dne 24908
mp 7486 2198 24909
intro 24910
= 117 118
subst 24912 0 1 8194 8778
subst 4519 25 5 2198 24913
mp 37 2198 24914
intro 24915
dne 24916
mp 7486 2198 24917
intro 24918
mp 197 24911 24919
intro 24920
dne 24921
mp 7486 2198 24922
intro 24923
gen 24924
mp 112 2198 24925
intro 24926
dne 24927
intro 24928
intro 24929
gen 24930
gen 24931
mp 216 24850 24932
intro 24933
imp 1717 11374
all 24935
imp 211 24936
all 24937
imp 102 89
imp 24939 1032
all 24940
ind 211
mp 102 2198 5271
intro 24943
dne 24944
intro 24945
gen 24946
mp 24941 24942 24947
= 25 361
imp 24949 89
all 24950
imp 24951 89
spec 180 1 2198
spec 179 17 24953
imp 24323 426
spec 24955 1 2198
imp 697 15618
spec 180 17 2198
spec 24957 1 24958
mp 126 24959 2198
subst 7475 198 5 5289 24960
mp 7486 2198 24961
intro 24962
mp 350 24956 24963
mp 342 24954 24964
subst 24319 198 5 5289 24965
mp 24952 2198 24966
intro 24967
gen 24968
mp 201 24851 24969
intro 24970
dne 24971
mp 11374 2198 24972
intro 24973
spec 102 6 2198
subst 24257 0 1 8194 24975
mp 11374 2198 24976
intro 24977
mp 197 24974 24978
intro 24979
dne 24980
intro 24981
gen 24982
intro 24983
gen 24984
mp 24938 24948 24985
mp 212 24934 24986
intro 24987
= 198 0
imp 24989 89
= 6 198
imp 24991 89
all 24992
imp 24993 89
imp 24990 24994
imp 203 24995
all 24996
imp 13352 89
= 0 198
imp 24999 89
all 25000
imp 25001 89
imp 24998 25002
ind 203
mp 13352 2198 5274
intro 25005
dne 25006
intro 25007
mp 25003 25004 25008
= 198 198
spec 24992 1 2198
refl 198
law 25012
mp 25010 25011 25013
intro 25014
intro 25015
intro 25016
gen 25017
mp 24997 25009 25018
mp 204 24988 25019
intro 25020
mp 191 7629 2198
mp 209 25022 7738
mp 7618 7619 25023
intro 25024
intro 25025
gen 25026
gen 25027
mp 195 25021 25028
intro 25029
nz 1
law 25031
+ 5 198
= 25033 5413
+ 1 6
= 25035 5248
= 6 0
imp 25036 25037
+ 1 173
= 25039 13
= 173 5
imp 25040 25041
all 25042
spec 46 198 2198
spec 25043 0 25044
spec 25038 5 25045
+ 17 6
= 25047 1
subst 22614 5 5413 14935 2198
+ 17 4629
= 25050 1
spec 4633 1 4639
subst 25051 5383 22611 22621 25052
= 25047 25
refl 25033
law 25055
subst 25054 198 294 5425 25056
subst 25048 21604 22611 25053 25057
subst 25048 22611 7 22629 25058
subst 25048 7 5413 25049 25059
mp 25034 25046 25060
mp 24989 25032 25061
mp 89 2198 25062
intro 25063
gen 25064
mp 184 2198 25065
intro 25066
dne 25067
intro 25068
gen 25069
mp 187 25030 25070
intro 25071
spec 15644 1 2198
+ 361 5
= 25074 198
subst 966 5 25 14828 3922
= 25074 1
+ 51 42
s 25
s 140
= 1 25080
= 25080 1
+ 42 51
+ 1216 51
= 25084 1
+ 1 4332
spec 21605 17 21607
+ 1 4329
+ 5 4330
= 25089 8
refl 25088
law 25091
subst 25090 4329 4332 4338 25092
= 14619 4635
spec 22 17 20224
spec 25094 51 25095
subst 25085 25088 25086 25093 25096
subst 25085 25086 25078 25087 25097
s 42
= 1 25084
+ 42 0
s 25101
+ 1216 0
s 25103
= 25104 198
add0 42
law 25106
refl 25102
law 25108
subst 25105 25101 42 25107 25109
addS 42 0
law 25111
subst 25085 25102 25099 25110 25112
refl 25083
law 25114
subst 25100 25083 25099 25113 25115
= 25080 198
refl 25079
law 25118
subst 25117 25 42 14192 25119
subst 25082 25099 25083 25116 25120
subst 25082 25083 25078 25098 25121
subst 25081 25079 25078 25122 25119
+ 7147 5
= 25124 1
+ 51 140
= 25126 294
refl 4632
law 25128
subst 25127 25 42 14192 25129
= 24886 9024
spec 5385 17 5386
spec 25131 1 25132
subst 25125 4632 25078 25130 25133
= 25074 13
refl 174
law 25136
subst 25135 173 4332 4356 25137
subst 25077 12364 25078 25134 25138
subst 25077 25078 25079 25123 25139
subst 25075 25 5 25076 25140
mp 175 25073 25141
intro 25142
mp 15646 2198 25143
intro 25144
gen 25145
mp 112 2198 25146
intro 25147
dne 25148
intro 25149
gen 25150
gen 25151
mp 181 25072 25152
intro 25153
spec 135 1 2198
+ 118 5
= 25156 18
= 6726 118
= 6725 117
imp 25158 25159
= 14742 8
= 4379 5
imp 25161 25162
all 25163
spec 40 118 2198
spec 25164 17 25165
spec 25160 5 25166
+ 6725 17
= 25168 1
+ 1 1216
+ 138 5
= 1 25171
= 25171 1
+ 1154 5
= 25174 1
+ 5 4335
spec 32 117 20488
+ 17 6725
= 25178 25
refl 4635
law 25180
subst 25179 118 4335 24870 25181
+ 17 133
= 14628 25183
spec 4655 117 4656
spec 25184 1 25185
subst 25175 4635 25176 25182 25186
subst 25175 25176 25170 25177 25187
= 25171 13
refl 164
law 25190
subst 25189 140 1216 14476 25191
subst 25173 14619 25170 25188 25192
subst 25172 164 25170 25193 25191
+ 4335 5
+ 14524 17
= 25196 1
+ 1 140
+ 5 138
= 25199 8
refl 25198
law 25201
subst 25200 140 1216 14476 25202
+ 14524 1
= 25204 6709
spec 22 117 20224
spec 25205 5 25206
subst 25197 25198 25170 25203 25207
= 25168 42
refl 25156
law 25210
subst 25209 118 4335 24870 25211
subst 25169 25195 25170 25208 25212
subst 25169 25170 164 25194 25213
subst 25169 164 18 2198 25214
mp 25157 25167 25215
mp 119 25155 25216
intro 25217
mp 137 2198 25218
intro 25219
gen 25220
mp 167 2198 25221
intro 25222
dne 25223
intro 25224
gen 25225
gen 25226
gen 25227
mp 172 25154 25228
intro 25229
= 9467 151
imp 25231 89
all 25232
imp 25233 89
= 9479 1781
imp 25235 89
all 25236
imp 25237 89
+ 6193 1071
+ 1781 25239
= 25240 151
spec 25236 25239 2198
+ 2031 64
+ 1916 25243
= 25244 1598
= 1 4399
refl 537
law 25247
subst 25246 537 132 2198 25248
subst 12151 132 537 25249 15762
* 4399 5
+ 2031 25251
+ 1916 25252
* 4399 1
= 25253 25254
= 1 6725
refl 118
law 25257
subst 25256 118 17 2198 25258
subst 947 17 118 25259 5077
= 25253 1
+ 6193 859
+ 5683 25262
+ 64 25263
* 537 118
* 4399 6725
= 1 25266
= 25266 1
* 14531 4335
+ 17 574
* 25270 14524
= 25271 1
+ 64 6193
+ 5683 859
+ 25273 25274
+ 6339 2031
+ 1610 6145
+ 25276 25277
= 25278 1
+ 6193 25274
+ 64 25280
+ 2031 25277
+ 6339 25282
= 25283 11781
+ 2031 6289
+ 1610 9383
= 25285 25286
spec 23025 5683 23026
spec 25287 859 25288
refl 25281
law 25290
subst 25284 25280 25263 25289 25291
+ 25276 1
+ 6339 9383
= 25293 25294
spec 20958 6193 20959
spec 25295 25274 25296
subst 25279 25281 25264 25292 25297
* 5 4335
* 257 4335
+ 25299 25300
* 17 14524
* 574 14524
+ 25302 25303
= 25304 1
+ 25273 25300
+ 25276 25303
= 25307 25293
= 25303 1
+ 1158 1781
+ 1313 1916
= 25311 1
+ 5683 1781
+ 1610 1916
= 25314 6289
spec 6201 117 6202
refl 25313
law 25317
subst 25315 1781 859 25316 25318
+ 1 1916
= 25311 25320
refl 25310
law 25322
subst 25321 1158 5683 6217 25323
subst 25312 25313 25274 25319 25324
spec 16258 1 16259
spec 7174 117 25326
subst 25309 25310 25274 25325 25327
refl 25306
law 25329
subst 25308 25300 25274 25328 25330
+ 1 25303
= 25304 25332
= 25302 1
+ 59 6193
+ 69 2031
= 25336 9384
refl 25335
law 25338
subst 25337 59 64 11785 25339
spec 11829 1 11830
spec 72 117 25341
subst 25334 25335 25273 25340 25342
refl 25301
law 25344
subst 25333 25299 25273 25343 25345
subst 25305 25306 25275 25331 25346
* 25270 1
+ 70 1315
= 25348 25349
spec 11801 257 11802
spec 25350 4335 25351
subst 25272 25301 25275 25347 25352
subst 25272 25275 25264 25298 25353
* 14531 118
* 25270 6725
= 25356 25348
refl 25355
law 25358
subst 25357 118 4335 24870 25359
* 1 6725
= 25266 25361
spec 14261 5 14262
refl 25265
law 25364
subst 25362 537 14531 25363 25365
subst 25268 25355 25269 25360 25366
subst 25268 25269 25264 25354 25367
subst 25267 25265 25264 25368 25365
+ 5683 6193
+ 64 25370
+ 859 25371
+ 1610 2031
+ 6339 25373
+ 6145 25374
= 25375 1
+ 859 25370
+ 64 25377
+ 6145 25373
+ 6339 25379
= 25380 11781
= 25379 1
+ 859 6193
+ 5683 25383
+ 6145 2031
+ 1610 25385
= 25386 6289
+ 6145 1
+ 1 6145
= 25388 25389
spec 15 859 2198
spec 25390 6193 25391
refl 25384
law 25393
subst 25387 25383 25262 25392 25394
+ 6145 6289
+ 1610 25388
= 25396 25397
+ 16808 8
+ 16808 1
+ 5 25400
= 25399 25401
all 25402
spec 34 859 2198
spec 25403 5683 25404
spec 25398 6193 25405
subst 25382 25384 25263 25395 25406
refl 25378
law 25408
subst 25381 25377 25263 25407 25409
+ 6145 11781
+ 6339 25388
= 25411 25412
spec 25403 64 25404
spec 25413 25370 25414
subst 25376 25378 25264 25410 25415
* 537 1
+ 6193 25417
+ 859 25418
+ 6145 25252
= 25420 25388
= 25252 1
+ 64 5683
+ 6193 25423
+ 6339 1610
+ 2031 25425
= 25426 1
+ 6193 5683
+ 64 25428
+ 2031 1610
+ 6339 25430
= 25431 11781
spec 9385 5683 9386
refl 25429
law 25434
subst 25432 25428 25370 25433 25435
+ 2031 11781
= 25437 25294
spec 23025 64 23026
spec 25438 5683 25439
subst 25427 25429 25371 25436 25440
= 25252 9383
= 25251 1
* 14531 1
* 25270 5
= 25445 1
+ 59 1158
+ 69 1313
= 25448 1
+ 64 1158
+ 6339 1313
= 25451 11781
refl 25450
law 25453
subst 25452 1158 5683 6217 25454
= 25448 6739
refl 25447
law 25457
subst 25456 59 64 11785 25458
subst 25449 25450 25423 25455 25459
spec 25350 1 25351
subst 25446 25447 25423 25460 25461
= 25251 64
refl 25417
law 25464
subst 25463 537 14531 25363 25465
subst 25443 25444 25423 25462 25466
refl 25418
law 25468
subst 25442 25417 25423 25467 25469
subst 25422 25424 25371 25441 25470
refl 25419
law 25472
subst 25421 25418 25371 25471 25473
+ 1 25252
= 25253 25475
+ 1781 25418
refl 25477
law 25478
subst 25476 1781 859 25316 25479
subst 25261 25419 25372 25474 25480
subst 25261 25372 25264 25416 25481
subst 25261 25264 25265 25369 25482
subst 25255 118 17 25260 25483
subst 25245 537 132 25250 25484
mp 25241 25242 25485
intro 25486
mp 25238 2198 25487
intro 25488
gen 25489
mp 121 2198 25490
intro 25491
dne 25492
mp 25234 2198 25493
intro 25494
gen 25495
mp 136 2198 25496
intro 25497
dne 25498
intro 25499
intro 25500
gen 25501
gen 25502
gen 25503
gen 25504
mp 163 25230 25505
intro 25506
+ 6661 1
= 25508 138
imp 25509 89
all 25510
imp 25511 89
+ 1784 1
= 25513 6661
imp 25514 89
all 25515
imp 25516 89
+ 6661 8
= 25518 138
spec 25515 8 2198
+ 1784 18
= 25521 4335
= 25521 14754
= 25521 1
+ 5 6806
+ 1 25525
+ 537 118
+ 4399 6725
= 1 25528
= 25528 1
+ 14531 4335
+ 25270 14524
= 25532 1
+ 1 6806
+ 5 25534
spec 32 6806 20488
+ 257 4335
+ 5 25537
+ 574 14524
+ 17 25539
= 25540 25
= 25539 1
+ 1 6661
+ 5 1784
= 25544 8
spec 14261 117 14262
refl 25543
law 25547
subst 25545 6661 6806 25546 25548
+ 581 8
+ 5 2553
= 25550 25551
all 25552
spec 34 257 2198
spec 25553 1 25554
spec 9007 117 25555
subst 25542 25543 25534 25549 25556
refl 25538
law 25558
subst 25541 25537 25534 25557 25559
+ 25270 1
+ 17 2536
= 25561 25562
spec 4655 257 4656
spec 25563 4335 25564
subst 25533 25538 25535 25560 25565
subst 25533 25535 25526 25536 25566
+ 14531 118
+ 25270 6725
= 25569 25561
refl 25568
law 25571
subst 25570 118 4335 24870 25572
+ 1 6725
= 25528 25574
refl 25527
law 25576
subst 25575 537 14531 25363 25577
subst 25530 25568 25531 25573 25578
subst 25530 25531 25526 25567 25579
subst 25529 25527 25526 25580 25577
+ 6806 13
+ 15060 14599
= 25583 1
+ 1 14531
+ 117 25585
+ 5 25270
+ 132 25587
= 25588 1
+ 117 14531
+ 1 25590
+ 132 25270
+ 5 25592
= 25593 8
+ 132 25
= 25595 25183
spec 20622 5 20623
spec 25596 257 25597
refl 25591
law 25599
subst 25594 25590 25525 25598 25600
spec 6710 14531 20630
subst 25589 25591 25526 25601 25602
+ 257 13
+ 117 25604
+ 574 14599
+ 132 25606
= 25607 133
= 25606 1
+ 1 537
+ 5 4399
= 25611 8
refl 25610
law 25613
subst 25612 537 14531 25363 25614
spec 9007 5 25555
subst 25609 25610 25585 25615 25616
refl 25605
law 25618
subst 25608 25604 25585 25617 25619
+ 15060 1
+ 132 2536
= 25621 25622
= 16035 20619
all 25624
spec 23 117 2198
spec 25625 257 25626
spec 25623 13 25627
subst 25584 25605 25586 25620 25628
subst 25584 25586 25526 25603 25629
+ 6806 8
+ 15060 18
= 25632 25621
refl 25631
law 25634
subst 25633 8 13 15990 25635
+ 1 18
= 25521 25637
refl 25518
law 25639
subst 25638 6661 6806 25546 25640
subst 25524 25631 25582 25636 25641
subst 25524 25582 25526 25630 25642
subst 25524 25526 25527 25581 25643
subst 25523 118 17 25260 25644
subst 25522 537 132 25250 25645
mp 25519 25520 25646
intro 25647
mp 25517 2198 25648
intro 25649
gen 25650
mp 121 2198 25651
intro 25652
dne 25653
mp 25512 2198 25654
intro 25655
gen 25656
mp 136 2198 25657
intro 25658
dne 25659
intro 25660
intro 25661
gen 25662
gen 25663
gen 25664
gen 25665
mp 150 25507 25666
intro 25667
= 6708 17
spec 15636 8 2198
+ 257 18
= 25671 1
= 25671 13
= 1 4379
subst 25674 6725 117 2198 17974
subst 4616 117 6725 25675 4618
+ 1 14524
+ 4379 5
= 1 25678
= 25678 1
+ 14640 5
= 25681 1
+ 5 6304
spec 32 132 20488
+ 17 537
= 25685 25
spec 4295 1 4296
refl 6709
law 25688
subst 25686 133 6304 25687 25689
+ 17 2483
= 14641 25691
spec 4655 132 4656
spec 25692 1 25693
subst 25682 6709 25683 25690 25694
subst 25682 25683 25677 25684 25695
= 25678 13
spec 4295 5 4296
refl 6726
law 25699
subst 25697 6725 14524 25698 25700
subst 25680 25204 25677 25696 25701
subst 25679 6726 25677 25702 25700
+ 132 13
+ 257 14599
= 25705 1
+ 5 4379
= 25707 8
refl 25574
law 25709
subst 25708 6725 14524 25698 25710
spec 9008 1 9009
spec 20621 5 25712
subst 25706 25574 25677 25711 25713
= 25671 2483
refl 6708
law 25716
subst 25715 8 13 15990 25717
subst 25672 25704 25677 25714 25718
subst 25672 25677 6726 25703 25719
subst 25673 6725 117 25676 25720
subst 25672 118 17 25260 25721
mp 25669 25670 25722
intro 25723
mp 15638 2198 25724
intro 25725
gen 25726
mp 121 2198 25727
intro 25728
dne 25729
mp 14682 2198 25730
intro 25731
gen 25732
mp 121 2198 25733
intro 25734
dne 25735
intro 25736
intro 25737
gen 25738
gen 25739
gen 25740
mp 131 25668 25741
intro 25742
= 5413 1
spec 111 0 2198
= 4340 1
subst 25746 5 1 2198 7811
mp 25744 25745 25747
intro 25748
intro 25749
gen 25750
gen 25751
mp 116 25743 25752
intro 25753
= 4661 198
spec 105 51 2198
subst 2147 198 294 5425 25013
subst 5411 294 198 25757 5378
mp 25755 25756 25758
intro 25759
gen 25760
mp 108 25754 25761
intro 25762
spec 100 1 2198
mp 3 25764 5240
intro 25765
gen 25766
mp 103 25763 25767
intro 25768
= 5248 1
spec 95 0 2198
mp 25770 25771 5250
intro 25772
gen 25773
mp 98 25769 25774
intro 25775
= 5230 0
spec 90 0 2198
mp 25777 25778 5253
intro 25779
gen 25780
mp 93 25776 25781
intro 25782
* 69 198
* 5 198
* 17 25785
= 25784 25786
imp 84 25787
all 25788
* 59 0
* 5 5230
= 25790 25791
ind 84
* 69 0
= 25794 1
= 7021 70
= 1 5222
refl 5230
law 25798
subst 25797 5230 0 5253 25799
refl 5222
law 25801
subst 25796 0 5230 25800 25802
= 1 7021
subst 25804 5222 0 9692 25802
subst 3909 5222 25791 25803 25805
mul0 59
law 25807
subst 25795 0 25791 25806 25808
mp 25792 25793 25809
* 411 6
= 25811 1
+ 82 69
* 411 5
+ 25814 411
= 25815 1
+ 83 69
+ 23247 411
= 25818 1
+ 59 5
* 17 25820
+ 69 17
* 117 25822
= 25823 316
* 17 6
= 1 25825
mulS 5 1
law 25827
refl 25785
law 25829
subst 25826 25785 25820 25828 25830
refl 25821
law 25832
subst 25824 25820 25785 25831 25833
= 1 25823
* 117 899
+ 23247 316
= 25836 25837
spec 6296 59 6297
spec 25838 5 25839
subst 25835 25821 25817 25840 25833
subst 25819 25821 25786 25834 25841
= 25815 22427
refl 25813
law 25844
subst 25843 82 83 2198 25845
subst 25816 25817 25786 25842 25846
mulS 69 1
law 25848
subst 25812 25813 25786 25847 25849
intro 25850
gen 25851
mp 25789 25810 25852
gen 25853
gen 25854
mp 87 25783 25855
intro 25856
* 1189 5
= 25858 1
* 1 18
* 5 1189
= 25861 1
+ 4695 64
+ 6193 6339
= 25864 1
+ 70 64
+ 153 6339
= 25867 15180
spec 66 1 2198
spec 65 5 25869
refl 25866
law 25871
subst 25868 64 59 25870 25872
+ 1 6339
= 25864 25874
spec 65 17 25869
refl 25863
law 25877
subst 25875 4695 70 25876 25878
subst 25865 25866 77 25873 25879
* 5 118
+ 6193 59
= 25881 25882
spec 73 17 5489
spec 25883 5 25884
subst 25862 25863 77 25880 25885
* 1189 1
* 1 1189
= 25887 25888
spec 66 18 2198
spec 25889 1 25890
subst 25859 25860 77 25886 25891
gen 25892
gen 25893
gen 25894
mp 81 25857 25895
intro 25896
* 17 25033
* 17 198
+ 69 25899
= 25898 25900
imp 72 25901
all 25902
* 5 5248
+ 59 5222
= 25904 25905
ind 72
* 17 5413
= 25908 1
= 69 1
+ 59 0
+ 69 0
= 25912 899
refl 25911
law 25914
subst 25913 0 5222 25805 25915
= 1 25912
add0 59
law 25918
subst 25917 25911 59 25919 25915
subst 25910 25911 25905 25916 25920
= 25908 70
refl 25904
law 25923
subst 25922 5248 1 5250 25924
subst 25909 59 25905 25921 25925
mp 25906 25907 25926
* 117 25047
= 25928 1
* 17 9
s 18
* 117 25931
= 25932 1
+ 68 17
* 117 18
+ 25935 117
= 25936 1
+ 71 17
+ 411 153
+ 25939 117
= 25940 1
+ 70 17
+ 69 25942
+ 153 117
+ 411 25944
= 25945 920
* 117 6
= 1 25947
mulS 17 1
law 25949
refl 25899
law 25951
subst 25948 25899 25942 25950 25952
refl 25943
law 25954
subst 25946 25942 25899 25953 25955
+ 25939 1
+ 411 15180
= 25957 25958
+ 15500 1
+ 1097 8
= 25960 25961
all 25962
spec 23 69 2198
spec 25963 70 25964
spec 25959 17 25965
subst 25941 25943 25900 25956 25966
= 25936 4335
refl 25934
law 25969
subst 25968 68 71 2198 25970
subst 25937 25938 25900 25967 25971
mulS 17 8
law 25973
subst 25933 25934 25900 25972 25974
= 25928 316
addS 5 1
law 25977
refl 25898
law 25979
subst 25976 25033 9 25978 25980
subst 25929 25930 25900 25975 25981
intro 25982
gen 25983
mp 25903 25927 25984
gen 25985
gen 25986
mp 75 25897 25987
intro 25988
= 25785 23968
imp 65 25990
all 25991
= 5230 48
ind 65
= 5222 1
= 1 1264
refl 48
law 25997
subst 25996 48 0 13998 25998
subst 25995 0 48 25999 5253
mp 25993 25994 26000
= 25825 1
= 25822 1
+ 64 5
* 6 17
= 1 26005
spec 62 1 2198
spec 61 5 26007
refl 23968
law 26009
subst 26006 23968 26004 26008 26010
= 25822 42
refl 25820
law 26013
subst 26012 59 64 2198 26014
subst 26003 26004 23968 26011 26015
subst 26002 25820 23968 26016 25828
intro 26017
gen 26018
mp 25992 26001 26019
gen 26020
mp 67 25989 26021
intro 26022
* 6 198
+ 25785 198
= 26024 26025
imp 61 26026
all 26027
+ 5230 0
= 24086 26029
ind 61
= 24090 1
= 1 13405
add0 5230
law 26034
refl 26029
law 26036
subst 26033 26029 5230 26035 26037
subst 3909 5230 26029 26038 25800
subst 26032 0 26029 26039 24094
mp 26030 26031 26040
* 173 6
= 26042 1
+ 2096 173
= 26044 1
+ 60 6
+ 69 5
+ 26047 173
= 26048 1
+ 60 5
s 26050
+ 26047 17
s 26052
= 26053 1
+ 25820 1
s 26055
+ 25822 5
s 26057
= 26058 1
+ 25820 198
+ 25822 6
= 26061 25035
refl 26060
law 26063
subst 26062 25820 25785 25831 26064
= 1 26061
addS 25820 1
law 26067
subst 26066 26060 26056 26068 26064
subst 26059 26060 26025 26065 26069
= 26053 198
+ 26047 1
+ 899 5
= 26072 26073
+ 507 1
+ 920 5
= 26075 26076
all 26077
spec 29 59 2198
spec 26078 1 26079
spec 26074 5 26080
refl 26051
law 26082
subst 26071 26050 26055 26081 26083
subst 26054 26056 26025 26070 26084
addS 60 5
law 26086
subst 26049 26051 26025 26085 26087
= 26044 25039
subst 26089 58 60 2198 24211
subst 26045 26046 26025 26088 26090
mulS 6 1
law 26092
subst 26043 24209 26025 26091 26093
intro 26094
gen 26095
mp 26028 26041 26096
gen 26097
mp 63 26023 26098
intro 26099
* 51 198
= 26101 198
imp 56 26102
all 26103
* 51 0
= 26105 0
ind 56
mul0 51
law 26108
mp 26106 26107 26109
* 51 6
= 26111 1
+ 55 51
+ 223 51
= 26114 1
+ 55 0
s 26116
+ 223 0
s 26118
= 26119 1
s 55
= 224 198
refl 26121
law 26123
subst 26122 55 1 2198 26124
= 26119 198
add0 55
law 26127
refl 26117
law 26129
subst 26126 26116 55 26128 26130
subst 26120 26121 198 26125 26131
addS 55 0
law 26133
subst 26115 26117 198 26132 26134
mulS 51 1
law 26136
subst 26112 26113 198 26135 26137
intro 26138
gen 26139
mp 26104 26110 26140
mp 57 26100 26141
intro 26142
= 5236 1
+ 5230 1
+ 5222 5
= 26146 1
= 26146 13
refl 26145
law 26149
subst 26148 5230 0 5253 26150
subst 26147 2 1 5240 26151
mulS 1 0
law 26153
subst 26144 26145 1 26152 26154
gen 26155
mp 54 26143 26156
intro 26157
* 0 198
= 26159 0
imp 49 26160
all 26161
* 0 0
= 26163 0
ind 49
mul0 0
law 26166
mp 26164 26165 26167
= 10412 1
+ 48 0
+ 1264 0
= 26171 1
add0 48
law 26173
subst 26172 48 0 2198 26174
mulS 0 1
law 26176
subst 26169 26170 0 26175 26177
intro 26178
gen 26179
mp 26162 26168 26180
mp 50 26158 26181
intro 26182
= 118 25
imp 26184 1898
= 133 8
imp 26186 13495
all 26187
spec 40 17 2198
spec 26188 5 26189
spec 26185 1 26190
= 1216 1
spec 14 5 5377
subst 26192 13 8 26193 2198
subst 14835 42 8 26194 14192
mp 36 26191 26195
intro 26196
gen 26197
gen 26198
gen 26199
mp 47 26183 26200
intro 26201
+ 17 198
= 26203 25033
imp 26204 37
imp 38 26205
all 26206
= 5413 5248
imp 26208 109
ind 38
subst 25746 5248 1 5250 2198
subst 1113 5413 1 26211 14935
intro 26212
mp 26209 26210 26213
= 25079 9
inj 25 8
law 26216
+ 117 6
= 26218 1
subst 26219 25033 9 25978 2198
= 1 26218
addS 17 1
law 26222
refl 26203
law 26224
subst 26221 26203 25079 26223 26225
subst 25082 26203 9 26220 26226
mp 26215 26217 26227
mp 36 2198 26228
intro 26229
intro 26230
gen 26231
mp 26207 26214 26232
gen 26233
gen 26234
mp 41 26202 26235
intro 26236
+ 117 18
= 26238 1
+ 1189 5
= 26240 1
+ 14599 1
= 1206 20879
spec 4655 17 4656
spec 26243 1 26244
= 26240 13
refl 19
law 26247
subst 26246 18 14599 14605 26248
subst 26241 26242 31 26245 26249
= 1 26240
= 11488 20878
spec 6728 5 6729
spec 26252 1 26253
subst 26251 19 20 26254 26248
subst 26239 19 31 26250 26255
gen 26256
gen 26257
gen 26258
mp 35 26237 26259
intro 26260
+ 17 13
+ 140 17
= 1 26263
spec 6728 1 6729
spec 4654 5 26265
refl 26
law 26267
subst 26264 26 26262 26266 26268
= 26238 118
refl 20
law 26271
subst 26270 8 13 15990 26272
subst 26239 26262 26 26269 26273
subst 26241 20 26 26274 26254
gen 26275
gen 26276
gen 26277
mp 30 26261 26278
intro 26279
+ 18 198
+ 17 25033
= 26281 26282
imp 21 26283
all 26284
+ 8 0
+ 5 5248
= 26286 26287
ind 21
+ 18 0
= 26290 1
= 18 25
= 1 5413
refl 5248
law 26294
subst 26293 5248 1 5250 26295
subst 26292 1 5248 26296 14937
add0 8
law 26298
subst 26291 8 26287 26297 26299
mp 26288 26289 26300
+ 1189 6
= 26302 1
s 19
s 26240
= 26305 1
s 20
s 26238
= 26308 1
+ 17 9
+ 117 25931
= 26311 118
= 1 25047
subst 26313 25033 9 25978 25056
refl 26310
law 26315
subst 26312 9 25033 26314 26316
= 1 26311
addS 17 8
law 26319
subst 26318 26310 26307 26320 26316
subst 26309 26310 26282 26317 26321
= 26305 198
refl 26304
law 26324
subst 26323 19 20 2198 26325
subst 26306 26307 26282 26322 26326
addS 18 1
law 26328
subst 26303 26304 26282 26327 26329
intro 26330
gen 26331
mp 26285 26301 26332
gen 26333
gen 26334
mp 24 26280 26335
intro 26336
= 25033 22606
imp 14 26338
all 26339
= 5248 2
ind 14
= 1 16025
refl 2
law 26344
subst 26343 2 1 5240 26345
subst 25744 1 2 26346 5250
mp 26341 26342 26347
= 25931 1
s 13
= 1 22609
spec 11 1 2198
spec 10 5 26352
subst 26351 22606 26350 26353 22634
= 25931 198
refl 9
law 26356
subst 26355 8 13 2198 26357
subst 26349 26350 22606 26354 26358
subst 25048 9 22606 26359 25978
intro 26360
gen 26361
mp 26340 26348 26362
gen 26363
mp 16 26337 26364
intro 26365
+ 6 198
s 25033
= 26367 26368
imp 10 26369
all 26370
+ 198 0
= 26372 5412
ind 10
+ 6 0
= 26375 1
subst 24991 1 5248 26296 25013
add0 198
law 26378
subst 26376 198 5412 26377 26379
mp 26373 26374 26380
+ 173 6
= 26382 1
s 7
s 22612
= 26385 1
s 9
s 25931
= 26388 198
refl 26387
law 26390
subst 26389 9 25033 26314 26391
= 26385 198
refl 26384
law 26394
subst 26393 7 9 2198 26395
subst 26386 26387 26368 26392 26396
addS 6 1
law 26398
subst 26383 26384 26368 26397 26399
intro 26400
gen 26401
mp 26371 26381 26402
gen 26403
mp 12 26366 26404
intro 26405
+ 0 198
= 26407 198
imp 3 26408
all 26409
= 11501 0
ind 3
mp 26411 26412 11503
+ 0 6
= 26414 1
s 2
s 16025
= 26417 198
refl 26416
law 26419
subst 26418 2 1 2198 26420
addS 0 1
law 26422
subst 26415 26416 198 26421 26423
intro 26424
gen 26425
mp 26410 26413 26426
mp 4 26406 26427"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ n2)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (Nat.succ n2)) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = (Nat.succ n2))))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n3) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → (((n1 = 0) → False) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ n2))) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (Nat.succ n2))) → (((n3 = (Nat.succ 0)) → False) → (n3 = (Nat.succ n2)))))) → (∃ n3 : Nat, ((∃ n4 : Nat, ((n3 + n4) = n1)) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n3)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n1)))))))))))))))))) :=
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
