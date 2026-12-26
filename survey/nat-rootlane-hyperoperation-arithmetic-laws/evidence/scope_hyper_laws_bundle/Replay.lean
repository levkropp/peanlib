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
= 25 33
imp 101 10
all 102
imp 103 10
* 6 40
s 105
+ 106 2
s 24
* 108 0
s 109
= 107 110
imp 111 10
all 112
imp 113 10
* 2 110
+ 115 105
= 4 116
imp 117 10
all 118
imp 119 10
imp 120 10
imp 114 121
imp 122 10
imp 64 123
imp 104 124
all 125
all 126
+ 5 2
v n5
s 129
* 130 6
s 131
= 128 132
imp 133 10
all 134
imp 135 10
* 2 132
+ 137 4
= 14 138
imp 139 10
all 140
imp 141 10
imp 142 10
imp 136 143
imp 144 10
imp 145 10
imp 127 146
imp 147 10
imp 148 10
imp 100 149
imp 150 10
imp 151 10
all 152
imp 153 10
imp 154 10
all 155
imp 156 10
= 3 132
imp 158 10
all 159
imp 160 10
+ 137 0
= 14 162
imp 163 10
all 164
imp 165 10
imp 166 10
imp 161 167
imp 168 10
imp 169 10
imp 127 170
imp 171 10
imp 172 10
imp 100 173
imp 174 10
imp 175 10
all 176
imp 177 10
imp 178 10
all 179
imp 180 10
= 6 2
imp 181 182
imp 157 183
all 184
all 185
all 186
all 187
= 128 26
imp 189 10
all 190
imp 191 10
v n11
* 5 193
s 194
= 3 195
imp 196 10
all 197
imp 198 10
v n12
* 2 195
+ 201 0
= 200 202
imp 203 10
all 204
imp 205 10
imp 206 10
imp 199 207
imp 208 10
v n9
* 5 210
s 211
= 25 212
imp 213 10
all 214
imp 215 10
v n10
* 2 212
+ 218 14
= 217 219
imp 220 10
all 221
imp 222 10
imp 223 10
imp 216 224
imp 225 10
* 5 33
s 227
= 32 228
imp 229 10
all 230
imp 231 10
* 2 228
+ 233 6
= 40 234
imp 235 10
all 236
imp 237 10
imp 238 10
imp 232 239
imp 240 10
= 14 82
= 2 31
imp 242 243
= 14 83
= 6 82
v n13
= 2 247
imp 246 248
imp 245 249
= 14 84
= 2 82
imp 246 252
imp 251 253
s 84
+ 255 2
= 256 0
imp 257 10
all 258
imp 259 10
= 2 83
imp 246 261
imp 260 262
= 4 31
s 2
= 0 265
= 25 210
imp 267 10
all 268
imp 269 10
= 32 210
imp 271 10
all 272
imp 273 10
s 40
+ 275 2
v n16
* 24 277
s 278
= 276 279
imp 280 10
all 281
imp 282 10
v n17
* 2 279
+ 285 40
= 284 286
imp 287 10
all 288
imp 289 10
imp 290 10
imp 283 291
imp 292 10
v n14
* 24 294
s 295
= 128 296
imp 297 10
all 298
imp 299 10
v n15
* 2 296
+ 302 4
= 301 303
imp 304 10
all 305
imp 306 10
imp 307 10
imp 300 308
imp 309 10
* 24 200
s 311
= 3 312
imp 313 10
all 314
imp 315 10
* 2 312
+ 317 0
= 247 318
imp 319 10
all 320
imp 321 10
imp 322 10
imp 316 323
imp 324 10
+ 130 2
* 31 277
s 327
= 326 328
imp 329 10
all 330
imp 331 10
* 2 328
+ 333 129
= 284 334
imp 335 10
all 336
imp 337 10
imp 338 10
imp 332 339
imp 340 10
* 31 294
s 342
= 3 343
imp 344 10
all 345
imp 346 10
* 2 343
+ 348 0
= 301 349
imp 350 10
all 351
imp 352 10
imp 353 10
imp 347 354
imp 355 10
s 26
+ 357 2
* 31 200
s 359
= 358 360
imp 361 10
all 362
imp 363 10
* 2 360
+ 365 26
= 247 366
imp 367 10
all 368
imp 369 10
imp 370 10
imp 364 371
imp 372 10
imp 373 10
imp 356 374
imp 375 10
imp 376 10
imp 341 377
imp 378 10
imp 379 10
imp 325 380
imp 381 10
imp 382 10
imp 310 383
imp 384 10
imp 385 10
imp 293 386
imp 387 10
imp 388 10
imp 274 389
imp 390 10
imp 391 10
imp 270 392
imp 393 10
imp 394 10
all 395
imp 396 10
imp 397 10
all 398
imp 399 10
imp 400 10
all 401
imp 402 10
imp 266 403
imp 264 404
all 405
all 406
imp 407 10
imp 263 408
imp 409 10
imp 410 10
imp 254 411
imp 412 10
imp 413 10
imp 250 414
imp 415 10
imp 416 10
imp 244 417
imp 418 10
imp 241 419
imp 226 420
imp 209 421
imp 192 422
all 423
all 424
all 425
all 426
= 32 14
imp 428 10
all 429
imp 430 10
+ 83 2
* 31 33
s 433
= 432 434
imp 435 10
all 436
imp 437 10
* 2 434
+ 439 82
= 40 440
imp 441 10
all 442
imp 443 10
imp 444 10
imp 438 445
imp 446 10
s 210
+ 448 2
* 31 129
s 450
= 449 451
imp 452 10
all 453
imp 454 10
* 2 451
+ 456 210
= 26 457
imp 458 10
all 459
imp 460 10
imp 461 10
imp 455 462
imp 463 10
s 448
+ 465 2
* 31 0
s 467
= 466 468
imp 469 10
all 470
imp 471 10
* 2 468
+ 473 448
= 4 474
imp 475 10
all 476
imp 477 10
imp 478 10
imp 472 479
imp 480 10
imp 481 10
imp 464 482
imp 483 10
imp 484 10
imp 447 485
imp 486 10
imp 487 10
imp 431 488
imp 489 10
imp 490 10
imp 427 491
imp 492 10
imp 493 10
all 494
imp 495 10
imp 496 10
all 497
imp 498 10
imp 499 10
all 500
imp 501 10
imp 502 10
all 503
imp 504 10
imp 505 10
all 506
imp 507 10
imp 508 10
all 509
imp 510 10
imp 511 10
all 512
imp 513 10
imp 514 10
all 515
imp 516 10
all 517
all 518
= 2 200
imp 246 520
imp 245 521
imp 522 414
imp 523 10
imp 524 10
imp 244 525
imp 526 10
imp 241 527
imp 226 528
imp 209 529
imp 192 530
all 531
all 532
all 533
all 534
= 85 434
imp 536 10
all 537
imp 538 10
+ 439 83
= 40 540
imp 541 10
all 542
imp 543 10
imp 544 10
imp 539 545
imp 546 10
= 432 451
imp 548 10
all 549
imp 550 10
+ 456 82
= 26 552
imp 553 10
all 554
imp 555 10
imp 556 10
imp 551 557
imp 558 10
= 449 468
imp 560 10
all 561
imp 562 10
+ 473 210
= 4 564
imp 565 10
all 566
imp 567 10
imp 568 10
imp 563 569
imp 570 10
imp 571 10
imp 559 572
imp 573 10
imp 574 10
imp 547 575
imp 576 10
imp 577 10
imp 431 578
imp 579 10
imp 580 10
imp 535 581
imp 582 10
imp 583 10
all 584
imp 585 10
imp 586 10
all 587
imp 588 10
imp 589 10
all 590
imp 591 10
imp 592 10
all 593
imp 594 10
imp 595 10
all 596
imp 597 10
imp 598 10
all 599
imp 600 10
imp 601 10
all 602
imp 603 10
imp 604 10
all 605
imp 606 10
all 607
= 256 434
imp 609 10
all 610
imp 611 10
+ 439 84
= 40 613
imp 614 10
all 615
imp 616 10
imp 617 10
imp 612 618
imp 619 10
= 432 468
imp 621 10
all 622
imp 623 10
+ 473 82
= 4 625
imp 626 10
all 627
imp 628 10
imp 629 10
imp 624 630
imp 631 10
imp 632 10
imp 559 633
imp 634 10
imp 635 10
imp 620 636
imp 637 10
imp 638 10
imp 431 639
imp 640 10
imp 641 10
imp 535 642
imp 643 10
imp 644 10
all 645
imp 646 10
imp 647 10
all 648
imp 649 10
imp 650 10
all 651
imp 652 10
imp 653 10
all 654
imp 655 10
imp 656 10
all 657
imp 658 10
imp 659 10
all 660
imp 661 10
imp 662 10
all 663
imp 664 10
imp 665 10
all 666
imp 667 10
all 668
s 465
s 670
+ 671 2
= 672 434
imp 673 10
all 674
imp 675 10
+ 439 670
= 40 677
imp 678 10
all 679
imp 680 10
imp 681 10
imp 676 682
imp 683 10
= 85 468
imp 685 10
all 686
imp 687 10
+ 473 83
= 4 689
imp 690 10
all 691
imp 692 10
imp 693 10
imp 688 694
imp 695 10
imp 696 10
imp 559 697
imp 698 10
imp 699 10
imp 684 700
imp 701 10
imp 702 10
imp 431 703
imp 704 10
imp 705 10
imp 427 706
imp 707 10
imp 708 10
all 709
imp 710 10
imp 711 10
all 712
imp 713 10
imp 714 10
all 715
imp 716 10
imp 717 10
all 718
imp 719 10
imp 720 10
all 721
imp 722 10
imp 723 10
all 724
imp 725 10
imp 726 10
all 727
imp 728 10
imp 729 10
all 730
imp 731 10
all 732
all 733
= 2 277
imp 246 735
imp 245 736
imp 737 414
imp 738 10
imp 739 10
imp 244 740
imp 741 10
imp 241 742
imp 226 743
imp 209 744
imp 192 745
all 746
all 747
all 748
all 749
s 200
s 751
+ 752 2
= 753 434
imp 754 10
all 755
imp 756 10
+ 439 751
= 40 758
imp 759 10
all 760
imp 761 10
imp 762 10
imp 757 763
imp 764 10
s 193
+ 766 2
= 767 451
imp 768 10
all 769
imp 770 10
+ 456 193
= 26 772
imp 773 10
all 774
imp 775 10
imp 776 10
imp 771 777
imp 778 10
s 217
+ 780 2
= 781 468
imp 782 10
all 783
imp 784 10
+ 473 217
= 4 786
imp 787 10
all 788
imp 789 10
imp 790 10
imp 785 791
imp 792 10
imp 793 10
imp 779 794
imp 795 10
imp 796 10
imp 765 797
imp 798 10
imp 799 10
imp 431 800
imp 801 10
imp 802 10
imp 750 803
imp 804 10
imp 805 10
all 806
imp 807 10
imp 808 10
all 809
imp 810 10
imp 811 10
all 812
imp 813 10
imp 814 10
all 815
imp 816 10
imp 817 10
all 818
imp 819 10
imp 820 10
all 821
imp 822 10
imp 823 10
all 824
imp 825 10
imp 826 10
all 827
imp 828 10
+ 751 2
= 830 434
imp 831 10
all 832
imp 833 10
+ 439 200
= 40 835
imp 836 10
all 837
imp 838 10
imp 839 10
imp 834 840
imp 841 10
= 781 451
imp 843 10
all 844
imp 845 10
+ 456 217
= 26 847
imp 848 10
all 849
imp 850 10
imp 851 10
imp 846 852
imp 853 10
imp 854 572
imp 855 10
imp 856 10
imp 842 857
imp 858 10
imp 859 10
imp 431 860
imp 861 10
imp 862 10
imp 750 863
imp 864 10
imp 865 10
all 866
imp 867 10
imp 868 10
all 869
imp 870 10
imp 871 10
all 872
imp 873 10
imp 874 10
all 875
imp 876 10
imp 877 10
all 878
imp 879 10
imp 880 10
all 881
imp 882 10
imp 883 10
all 884
imp 885 10
imp 886 10
all 887
imp 888 10
s 766
+ 890 2
= 891 451
imp 892 10
all 893
imp 894 10
+ 456 766
= 26 896
imp 897 10
all 898
imp 899 10
imp 900 10
imp 895 901
imp 902 10
imp 903 572
imp 904 10
imp 905 10
imp 765 906
imp 907 10
imp 908 10
imp 431 909
imp 910 10
imp 911 10
imp 750 912
imp 913 10
imp 914 10
all 915
imp 916 10
imp 917 10
all 918
imp 919 10
imp 920 10
all 921
imp 922 10
imp 923 10
all 924
imp 925 10
imp 926 10
all 927
imp 928 10
imp 929 10
all 930
imp 931 10
imp 932 10
all 933
imp 934 10
imp 935 10
all 936
imp 937 10
imp 889 938
imp 829 939
all 940
all 941
all 942
all 943
all 944
= 2 294
imp 246 946
imp 245 947
imp 948 414
imp 949 10
imp 950 10
imp 244 951
imp 952 10
imp 241 953
imp 226 954
imp 209 955
imp 192 956
all 957
all 958
all 959
all 960
imp 547 857
imp 962 10
imp 963 10
imp 431 964
imp 965 10
imp 966 10
imp 961 967
imp 968 10
imp 969 10
all 970
imp 971 10
imp 972 10
all 973
imp 974 10
imp 975 10
all 976
imp 977 10
imp 978 10
all 979
imp 980 10
imp 981 10
all 982
imp 983 10
imp 984 10
all 985
imp 986 10
imp 987 10
all 988
imp 989 10
imp 990 10
all 991
imp 992 10
+ 14 6
= 2 994
imp 993 995
all 996
all 997
all 998
imp 620 857
imp 1000 10
imp 1001 10
imp 431 1002
imp 1003 10
imp 1004 10
imp 961 1005
imp 1006 10
imp 1007 10
all 1008
imp 1009 10
imp 1010 10
all 1011
imp 1012 10
imp 1013 10
all 1014
imp 1015 10
imp 1016 10
all 1017
imp 1018 10
imp 1019 10
all 1020
imp 1021 10
imp 1022 10
all 1023
imp 1024 10
imp 1025 10
all 1026
imp 1027 10
imp 1028 10
all 1029
imp 1030 10
* 14 6
= 2 1032
imp 1031 1033
all 1034
all 1035
all 1036
s 255
+ 1038 2
= 1039 434
imp 1040 10
all 1041
imp 1042 10
+ 439 255
= 40 1044
imp 1045 10
all 1046
imp 1047 10
imp 1048 10
imp 1043 1049
imp 1050 10
imp 1051 857
imp 1052 10
imp 1053 10
imp 431 1054
imp 1055 10
imp 1056 10
imp 961 1057
imp 1058 10
imp 1059 10
all 1060
imp 1061 10
imp 1062 10
all 1063
imp 1064 10
imp 1065 10
all 1066
imp 1067 10
imp 1068 10
all 1069
imp 1070 10
imp 1071 10
all 1072
imp 1073 10
imp 1074 10
all 1075
imp 1076 10
imp 1077 10
all 1078
imp 1079 10
imp 1080 10
all 1081
imp 1082 10
* 6 33
s 1084
+ 1085 2
= 1086 110
imp 1087 10
all 1088
imp 1089 10
+ 115 1084
= 4 1091
imp 1092 10
all 1093
imp 1094 10
imp 1095 10
imp 1090 1096
imp 1097 10
imp 64 1098
imp 30 1099
all 1100
all 1101
imp 23 10
imp 1102 1103
imp 1104 10
imp 1105 10
imp 100 1106
imp 1107 10
imp 1108 10
all 1109
imp 1110 10
imp 1111 10
all 1112
imp 1113 10
imp 1083 1114
all 1115
all 1116
all 1117
s 780
s 1119
+ 1120 2
= 1121 434
imp 1122 10
all 1123
imp 1124 10
+ 439 1119
= 40 1126
imp 1127 10
all 1128
imp 1129 10
imp 1130 10
imp 1125 1131
imp 1132 10
= 85 451
imp 1134 10
all 1135
imp 1136 10
+ 456 83
= 26 1138
imp 1139 10
all 1140
imp 1141 10
imp 1142 10
imp 1137 1143
imp 1144 10
imp 1145 572
imp 1146 10
imp 1147 10
imp 1133 1148
imp 1149 10
imp 1150 10
imp 431 1151
imp 1152 10
imp 1153 10
imp 961 1154
imp 1155 10
imp 1156 10
all 1157
imp 1158 10
imp 1159 10
all 1160
imp 1161 10
imp 1162 10
all 1163
imp 1164 10
imp 1165 10
all 1166
imp 1167 10
imp 1168 10
all 1169
imp 1170 10
imp 1171 10
all 1172
imp 1173 10
imp 1174 10
all 1175
imp 1176 10
imp 1177 10
all 1178
imp 1179 10
= 2 14
imp 1180 1181
all 1182
all 1183
all 1184
= 2 84
imp 246 1186
imp 245 1187
imp 1188 414
imp 1189 10
imp 1190 10
imp 244 1191
imp 1192 10
imp 241 1193
imp 226 1194
imp 209 1195
imp 192 1196
all 1197
all 1198
all 1199
all 1200
+ 1119 2
= 1202 434
imp 1203 10
all 1204
imp 1205 10
+ 439 780
= 40 1207
imp 1208 10
all 1209
imp 1210 10
imp 1211 10
imp 1206 1212
imp 1213 10
= 256 451
imp 1215 10
all 1216
imp 1217 10
+ 456 84
= 26 1219
imp 1220 10
all 1221
imp 1222 10
imp 1223 10
imp 1218 1224
imp 1225 10
imp 1226 572
imp 1227 10
imp 1228 10
imp 1214 1229
imp 1230 10
imp 1231 10
imp 431 1232
imp 1233 10
imp 1234 10
imp 1201 1235
imp 1236 10
imp 1237 10
all 1238
imp 1239 10
imp 1240 10
all 1241
imp 1242 10
imp 1243 10
all 1244
imp 1245 10
imp 1246 10
all 1247
imp 1248 10
imp 1249 10
all 1250
imp 1251 10
imp 1252 10
all 1253
imp 1254 10
imp 1255 10
all 1256
imp 1257 10
imp 1258 10
all 1259
imp 1260 10
= 2 1038
imp 1261 1262
all 1263
all 1264
imp 245 262
imp 1266 414
imp 1267 10
imp 1268 10
imp 244 1269
imp 1270 10
imp 241 1271
imp 226 1272
imp 209 1273
imp 192 1274
all 1275
all 1276
all 1277
all 1278
s 890
s 1280
+ 1281 2
= 1282 434
imp 1283 10
all 1284
imp 1285 10
+ 439 1280
= 40 1287
imp 1288 10
all 1289
imp 1290 10
imp 1291 10
imp 1286 1292
imp 1293 10
imp 1294 857
imp 1295 10
imp 1296 10
imp 431 1297
imp 1298 10
imp 1299 10
imp 1279 1300
imp 1301 10
imp 1302 10
all 1303
imp 1304 10
imp 1305 10
all 1306
imp 1307 10
imp 1308 10
all 1309
imp 1310 10
imp 1311 10
all 1312
imp 1313 10
imp 1314 10
all 1315
imp 1316 10
imp 1317 10
all 1318
imp 1319 10
imp 1320 10
all 1321
imp 1322 10
imp 1323 10
all 1324
imp 1325 10
imp 1326 261
all 1327
all 1328
all 1329
imp 245 253
imp 1331 414
imp 1332 10
imp 1333 10
imp 244 1334
imp 1335 10
imp 241 1336
imp 226 1337
imp 209 1338
imp 192 1339
all 1340
all 1341
all 1342
all 1343
s 1281
+ 1345 2
= 1346 434
imp 1347 10
all 1348
imp 1349 10
+ 439 1281
= 40 1351
imp 1352 10
all 1353
imp 1354 10
imp 1355 10
imp 1350 1356
imp 1357 10
imp 1358 857
imp 1359 10
imp 1360 10
imp 431 1361
imp 1362 10
imp 1363 10
imp 1344 1364
imp 1365 10
imp 1366 10
all 1367
imp 1368 10
imp 1369 10
all 1370
imp 1371 10
imp 1372 10
all 1373
imp 1374 10
imp 1375 10
all 1376
imp 1377 10
imp 1378 10
all 1379
imp 1380 10
imp 1381 10
all 1382
imp 1383 10
imp 1384 10
all 1385
imp 1386 10
imp 1387 10
all 1388
imp 1389 10
+ 2 2
= 14 1391
imp 1392 10
all 1393
imp 1394 10
imp 1395 261
imp 1395 10
imp 1397 252
imp 1398 10
imp 1396 1399
imp 1400 10
imp 1390 1401
all 1402
all 1403
all 1404
imp 1405 10
imp 1330 1406
imp 1407 10
imp 1408 10
imp 1265 1409
imp 1410 10
imp 1411 10
imp 1185 1412
imp 1413 10
imp 1414 10
imp 1118 1415
imp 1416 10
imp 1417 10
imp 1037 1418
imp 1419 10
imp 1420 10
imp 999 1421
imp 1422 10
imp 1423 10
imp 945 1424
imp 1425 10
imp 1426 10
imp 734 1427
imp 1428 10
imp 1429 10
imp 669 1430
imp 1431 10
imp 1432 10
imp 608 1433
imp 1434 10
imp 1435 10
imp 519 1436
imp 1437 10
imp 1438 10
imp 188 1439
imp 1440 10
imp 1441 10
imp 81 1442
imp 1443 10"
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
+ 51 1
= 221 6
imp 222 89
all 223
imp 224 89
all 225
= 221 17
imp 227 89
all 228
imp 229 89
= 221 5
imp 231 89
all 232
imp 233 89
= 221 69
imp 235 89
all 236
imp 237 89
imp 234 238
imp 230 239
all 240
all 241
* 117 1
= 243 17
imp 244 89
all 245
imp 246 89
= 243 69
imp 248 89
all 249
imp 250 89
imp 247 251
all 252
all 253
all 254
imp 178 113
all 256
all 257
= 25 69
imp 259 89
all 260
imp 261 89
imp 234 262
all 263
all 264
= 8 117
imp 266 89
all 267
imp 268 89
= 59 17
imp 270 89
all 271
imp 272 89
imp 269 273
imp 234 274
all 275
imp 126 89
imp 276 277
imp 278 89
imp 279 89
imp 234 280
imp 281 89
imp 282 89
all 283
imp 284 89
all 285
all 286
s 117
= 7 288
imp 289 89
all 290
imp 291 89
* 288 1
+ 293 5
= 294 17
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 301 89
all 302
imp 303 89
all 304
all 305
* 173 117
s 307
= 7 308
imp 309 89
all 310
imp 311 89
* 308 1
+ 313 5
= 314 132
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
* 1 308
+ 322 5
= 132 323
imp 324 89
all 325
imp 326 89
imp 327 89
imp 312 328
imp 329 89
imp 321 330
all 331
all 332
all 333
all 334
imp 330 89
all 336
imp 337 89
all 338
all 339
all 340
imp 234 202
all 342
* 5 5
* 5 344
s 345
= 58 346
imp 347 89
all 348
imp 349 89
imp 234 350
all 351
* 117 17
* 353 59
* 153 70
= 354 355
all 356
all 357
all 358
all 359
= 221 132
imp 361 89
all 362
imp 363 89
= 8 132
imp 365 89
all 366
imp 367 89
v n5
= 59 369
imp 370 89
all 371
imp 372 89
imp 368 373
imp 234 374
all 375
= 25 117
imp 377 89
all 378
imp 379 89
= 7 17
imp 381 89
all 382
imp 383 89
* 173 369
s 385
* 386 5
* 288 369
s 388
* 389 1
s 390
= 387 391
imp 392 89
all 393
imp 394 89
imp 395 89
all 396
imp 397 89
imp 384 398
imp 380 399
imp 376 400
imp 364 401
all 402
all 403
all 404
all 405
s 70
* 5 407
+ 408 1
* 17 409
s 410
s 69
* 412 407
= 411 413
all 414
all 415
all 416
= 59 117
imp 418 89
all 419
imp 420 89
imp 209 421
imp 234 422
all 423
= 7 117
imp 425 89
all 426
imp 427 89
* 6 132
s 429
* 430 1
* 288 132
s 432
* 433 17
s 434
= 431 435
imp 436 89
all 437
imp 438 89
imp 428 439
all 440
imp 441 89
all 442
imp 443 89
imp 424 444
imp 230 445
all 446
all 447
s 293
+ 353 5
* 449 450
+ 17 451
* 1 450
+ 453 17
* 454 288
+ 455 5
= 452 456
all 457
all 458
all 459
all 460
= 174 433
imp 462 89
all 463
imp 464 89
* 1 433
+ 466 17
= 369 467
imp 468 89
all 469
imp 470 89
imp 471 89
imp 465 472
imp 473 89
* 433 1
= 475 5
imp 476 89
all 477
imp 478 89
+ 369 5
= 480 467
imp 481 89
all 482
imp 483 89
imp 484 89
imp 465 485
imp 486 89
imp 479 487
imp 474 488
all 489
all 490
all 491
all 492
all 493
= 221 117
imp 495 89
all 496
imp 497 89
= 59 132
imp 499 89
all 500
imp 501 89
imp 269 502
imp 234 503
all 504
= 5 467
imp 506 89
all 507
imp 508 89
imp 509 89
imp 465 510
imp 511 89
= 174 369
imp 513 89
all 514
imp 515 89
v n6
* 173 517
s 518
= 7 519
imp 520 89
all 521
imp 522 89
v n7
* 1 519
+ 525 5
= 524 526
imp 527 89
all 528
imp 529 89
imp 530 89
imp 523 531
imp 532 89
= 117 526
imp 534 89
all 535
imp 536 89
imp 537 89
imp 523 538
imp 539 89
imp 533 540
imp 516 541
all 542
all 543
imp 544 89
imp 512 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 269 550
imp 505 551
imp 498 552
all 553
all 554
all 555
all 556
imp 330 368
all 558
all 559
all 560
all 561
imp 205 384
all 563
all 564
s 132
+ 566 1
s 369
= 567 568
imp 569 89
all 570
imp 571 89
* 566 5
+ 573 117
= 574 369
* 566 1
+ 576 17
= 577 369
imp 578 209
imp 575 579
imp 572 580
all 581
all 582
all 583
all 584
all 585
all 586
= 174 288
imp 588 89
all 589
imp 590 89
+ 293 17
= 592 132
imp 593 89
all 594
imp 595 89
imp 596 89
imp 591 597
imp 598 89
= 294 132
imp 600 89
all 601
imp 602 89
imp 603 89
imp 292 604
imp 605 89
imp 606 109
imp 599 607
all 608
all 609
all 610
all 611
imp 330 321
all 613
all 614
all 615
all 616
= 7 433
imp 618 89
all 619
imp 620 89
+ 466 5
= 369 622
imp 623 89
all 624
imp 625 89
imp 626 89
imp 621 627
imp 628 89
imp 629 109
imp 474 630
all 631
all 632
all 633
all 634
all 635
= 133 5
imp 637 89
all 638
imp 639 89
* 173 132
s 641
= 7 642
imp 643 89
all 644
imp 645 89
* 1 642
+ 647 5
= 117 648
imp 649 89
all 650
imp 651 89
imp 652 89
imp 646 653
imp 654 89
imp 533 655
imp 516 656
all 657
all 658
imp 659 89
all 660
imp 661 89
imp 640 662
imp 276 663
imp 234 664
all 665
all 666
all 667
all 668
+ 288 1
s 573
= 670 671
imp 672 89
all 673
imp 674 89
* 1 671
+ 676 117
= 17 677
imp 678 89
all 679
imp 680 89
imp 681 89
imp 675 682
imp 683 89
= 174 517
imp 685 89
all 686
imp 687 89
* 173 524
s 689
= 7 690
imp 691 89
all 692
imp 693 89
v n8
* 1 690
+ 696 5
= 695 697
imp 698 89
all 699
imp 700 89
imp 701 89
imp 694 702
imp 703 89
imp 704 330
imp 688 705
all 706
all 707
imp 708 89
imp 684 709
imp 710 89
imp 711 89
all 712
imp 713 89
imp 714 89
all 715
imp 716 89
all 717
all 718
all 719
all 720
= 567 117
imp 722 89
all 723
imp 724 89
s 138
+ 726 1
= 727 140
imp 728 89
all 729
imp 730 89
imp 113 731
imp 725 732
all 733
all 734
all 735
all 736
= 17 0
= 1 6
imp 738 739
= 17 51
= 5 0
v n18
= 1 743
imp 742 744
imp 741 745
s 51
= 17 747
imp 742 196
imp 748 749
s 747
+ 751 1
= 752 117
imp 753 89
all 754
imp 755 89
= 1 51
imp 742 757
imp 756 758
= 132 6
= 117 198
v n9
= 174 762
imp 763 89
all 764
imp 765 89
= 7 762
imp 767 89
all 768
imp 769 89
s 695
+ 771 1
v n22
* 173 773
s 774
= 772 775
imp 776 89
all 777
imp 778 89
v n23
* 1 775
+ 781 695
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
v n20
* 173 790
s 791
= 567 792
imp 793 89
all 794
imp 795 89
v n21
* 1 792
+ 798 132
= 797 799
imp 800 89
all 801
imp 802 89
imp 803 89
imp 796 804
imp 805 89
* 173 743
s 807
= 670 808
imp 809 89
all 810
imp 811 89
v n19
* 1 808
+ 814 117
= 813 815
imp 816 89
all 817
imp 818 89
imp 819 89
imp 812 820
imp 821 89
+ 568 1
* 6 773
s 824
= 823 825
imp 826 89
all 827
imp 828 89
* 1 825
+ 830 369
= 780 831
imp 832 89
all 833
imp 834 89
imp 835 89
imp 829 836
imp 837 89
* 6 790
s 839
= 670 840
imp 841 89
all 842
imp 843 89
* 1 840
+ 845 117
= 797 846
imp 847 89
all 848
imp 849 89
imp 850 89
imp 844 851
imp 852 89
s 517
+ 854 1
* 6 743
s 856
= 855 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 517
= 813 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 853 871
imp 872 89
imp 873 89
imp 838 874
imp 875 89
imp 876 89
imp 822 877
imp 878 89
imp 879 89
imp 806 880
imp 881 89
imp 882 89
imp 789 883
imp 884 89
imp 885 89
imp 770 886
imp 887 89
imp 888 89
imp 766 889
imp 890 89
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
imp 897 89
all 898
imp 899 89
imp 761 900
imp 760 901
all 902
all 903
imp 904 89
imp 759 905
imp 906 89
imp 907 89
imp 750 908
imp 909 89
imp 910 89
imp 746 911
imp 912 89
imp 913 89
imp 740 914
imp 915 89
= 133 369
imp 917 89
all 918
imp 919 89
= 174 524
imp 921 89
all 922
imp 923 89
* 173 813
s 925
= 7 926
imp 927 89
all 928
imp 929 89
* 1 926
+ 931 5
= 790 932
imp 933 89
all 934
imp 935 89
imp 936 89
imp 930 937
imp 938 89
+ 695 17
s 940
v n13
* 941 942
s 943
= 7 944
imp 945 89
all 946
imp 947 89
v n14
* 1 944
+ 950 5
= 949 951
imp 952 89
all 953
imp 954 89
imp 955 89
imp 948 956
imp 957 89
imp 939 958
imp 924 959
all 960
all 961
v n17
* 173 963
s 964
= 7 965
imp 966 89
all 967
imp 968 89
* 1 965
+ 970 5
= 743 971
imp 972 89
all 973
imp 974 89
imp 975 89
imp 969 976
imp 977 89
v n11
* 941 979
s 980
= 7 981
imp 982 89
all 983
imp 984 89
v n12
* 1 981
+ 987 5
= 986 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 985 993
imp 994 89
imp 978 995
imp 924 996
all 997
all 998
v n15
* 173 1000
s 1001
= 7 1002
imp 1003 89
all 1004
imp 1005 89
v n16
* 1 1002
+ 1008 5
= 1007 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 1006 1014
imp 1015 89
* 941 762
s 1017
= 7 1018
imp 1019 89
all 1020
imp 1021 89
v n10
* 1 1018
+ 1024 5
= 1023 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
imp 1022 1030
imp 1031 89
imp 1016 1032
imp 924 1033
all 1034
all 1035
+ 979 762
= 174 1037
imp 1038 89
all 1039
imp 1040 89
= 7 1037
imp 1042 89
all 1043
imp 1044 89
* 173 1007
s 1046
= 772 1047
imp 1048 89
all 1049
imp 1050 89
* 1 1047
+ 1052 695
= 963 1053
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
imp 1051 1058
imp 1059 89
* 173 949
s 1061
= 567 1062
imp 1063 89
all 1064
imp 1065 89
* 1 1062
+ 1067 132
= 1000 1068
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
imp 1066 1073
imp 1074 89
* 173 986
s 1076
= 670 1077
imp 1078 89
all 1079
imp 1080 89
* 1 1077
+ 1082 117
= 942 1083
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
imp 1081 1088
imp 1089 89
* 6 1007
s 1091
= 823 1092
imp 1093 89
all 1094
imp 1095 89
* 1 1092
+ 1097 369
= 963 1098
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
imp 1096 1103
imp 1104 89
* 6 949
s 1106
= 670 1107
imp 1108 89
all 1109
imp 1110 89
* 1 1107
+ 1112 117
= 1000 1113
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
imp 1111 1118
imp 1119 89
* 6 986
s 1121
= 855 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 517
= 942 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1126 1133
imp 1134 89
imp 1135 89
imp 1120 1136
imp 1137 89
imp 1138 89
imp 1105 1139
imp 1140 89
imp 1141 89
imp 1090 1142
imp 1143 89
imp 1144 89
imp 1075 1145
imp 1146 89
imp 1147 89
imp 1060 1148
imp 1149 89
imp 1150 89
imp 1045 1151
imp 1152 89
imp 1153 89
imp 1041 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
imp 761 1165
imp 760 1166
all 1167
all 1168
imp 1169 89
imp 759 1170
imp 1171 89
imp 1172 89
imp 750 1173
imp 1174 89
imp 1175 89
imp 746 1176
imp 1177 89
imp 1178 89
imp 740 1179
imp 1180 89
imp 1036 1181
imp 999 1182
imp 962 1183
imp 920 1184
imp 916 1185
all 1186
all 1187
all 1188
all 1189
all 1190
all 1191
all 1192
all 1193
all 1194
all 1195
all 1196
all 1197
all 1198
all 1199
all 1200
all 1201
all 1202
all 1203
all 1204
= 567 695
imp 1206 89
all 1207
imp 1208 89
* 566 813
s 1210
= 670 1211
imp 1212 89
all 1213
imp 1214 89
* 1 1211
+ 1216 117
= 790 1217
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
imp 1215 1222
imp 1223 89
* 566 963
s 1225
= 174 1226
imp 1227 89
all 1228
imp 1229 89
* 1 1226
+ 1231 17
= 743 1232
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
imp 1230 1237
imp 1238 89
* 566 1000
s 1240
= 7 1241
imp 1242 89
all 1243
imp 1244 89
* 1 1241
+ 1246 5
= 1007 1247
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
imp 1245 1252
imp 1253 89
= 1 790
imp 742 1255
imp 741 1256
v n24
* 173 1258
s 1259
= 772 1260
imp 1261 89
all 1262
imp 1263 89
v n25
* 1 1260
+ 1266 695
= 1265 1267
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
imp 1264 1272
imp 1273 89
= 567 775
imp 1275 89
all 1276
imp 1277 89
+ 781 132
= 780 1279
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
imp 1278 1284
imp 1285 89
= 670 792
imp 1287 89
all 1288
imp 1289 89
+ 798 117
= 797 1291
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
imp 1290 1296
imp 1297 89
* 6 1258
s 1299
= 823 1300
imp 1301 89
all 1302
imp 1303 89
* 1 1300
+ 1305 369
= 1265 1306
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
imp 1304 1311
imp 1312 89
= 670 825
imp 1314 89
all 1315
imp 1316 89
+ 830 117
= 780 1318
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
imp 1317 1323
imp 1324 89
= 855 840
imp 1326 89
all 1327
imp 1328 89
+ 845 517
= 797 1330
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
imp 1329 1335
imp 1336 89
imp 1337 89
imp 1325 1338
imp 1339 89
imp 1340 89
imp 1313 1341
imp 1342 89
imp 1343 89
imp 1298 1344
imp 1345 89
imp 1346 89
imp 1286 1347
imp 1348 89
imp 1349 89
imp 1274 1350
imp 1351 89
imp 1352 89
imp 770 1353
imp 1354 89
imp 1355 89
imp 766 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 761 1367
imp 760 1368
all 1369
all 1370
imp 1371 89
imp 759 1372
imp 1373 89
imp 1374 89
imp 750 1375
imp 1376 89
imp 1377 89
imp 1257 1378
imp 1379 89
imp 1380 89
imp 740 1381
imp 1382 89
imp 1254 1383
imp 1239 1384
imp 1224 1385
imp 1209 1386
all 1387
all 1388
all 1389
all 1390
= 1 1007
imp 742 1392
imp 741 1393
= 772 792
imp 1395 89
all 1396
imp 1397 89
+ 798 695
= 797 1399
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
imp 1398 1404
imp 1405 89
= 567 808
imp 1407 89
all 1408
imp 1409 89
+ 814 132
= 813 1411
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
imp 1410 1416
imp 1417 89
= 670 1047
imp 1419 89
all 1420
imp 1421 89
+ 1052 117
= 963 1423
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
imp 1422 1428
imp 1429 89
= 823 840
imp 1431 89
all 1432
imp 1433 89
+ 845 369
= 797 1435
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
imp 1434 1440
imp 1441 89
= 670 857
imp 1443 89
all 1444
imp 1445 89
+ 862 117
= 813 1447
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
imp 1446 1452
imp 1453 89
= 855 1092
imp 1455 89
all 1456
imp 1457 89
+ 1097 517
= 963 1459
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 1458 1464
imp 1465 89
imp 1466 89
imp 1454 1467
imp 1468 89
imp 1469 89
imp 1442 1470
imp 1471 89
imp 1472 89
imp 1430 1473
imp 1474 89
imp 1475 89
imp 1418 1476
imp 1477 89
imp 1478 89
imp 1406 1479
imp 1480 89
imp 1481 89
imp 770 1482
imp 1483 89
imp 1484 89
imp 766 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 761 1496
imp 760 1497
all 1498
all 1499
imp 1500 89
imp 759 1501
imp 1502 89
imp 1503 89
imp 750 1504
imp 1505 89
imp 1506 89
imp 1394 1507
imp 1508 89
imp 1509 89
imp 740 1510
imp 1511 89
* 173 979
s 1513
= 7 1514
imp 1515 89
all 1516
imp 1517 89
* 1 1514
+ 1519 5
= 986 1520
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
imp 1518 1525
imp 1526 89
imp 978 1527
imp 688 1528
all 1529
all 1530
* 173 762
s 1532
= 7 1533
imp 1534 89
all 1535
imp 1536 89
* 1 1533
+ 1538 5
= 1023 1539
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
imp 1537 1544
imp 1545 89
imp 1016 1546
imp 688 1547
all 1548
all 1549
* 173 942
s 1551
= 7 1552
imp 1553 89
all 1554
imp 1555 89
* 1 1552
+ 1557 5
= 949 1558
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
imp 1556 1563
imp 1564 89
imp 1565 704
imp 688 1566
all 1567
all 1568
* 566 762
s 1570
= 670 1571
imp 1572 89
all 1573
imp 1574 89
* 1 1571
+ 1576 117
= 1023 1577
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
imp 1575 1582
imp 1583 89
* 566 524
s 1585
= 174 1586
imp 1587 89
all 1588
imp 1589 89
* 1 1586
+ 1591 17
= 695 1592
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
imp 1590 1597
imp 1598 89
* 566 369
s 1600
= 7 1601
imp 1602 89
all 1603
imp 1604 89
* 1 1601
+ 1606 5
= 517 1607
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
imp 1605 1612
imp 1613 89
= 567 771
imp 1615 89
all 1616
imp 1617 89
* 566 942
s 1619
= 670 1620
imp 1621 89
all 1622
imp 1623 89
* 1 1620
+ 1625 117
= 949 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1624 1631
imp 1632 89
* 566 979
s 1634
= 174 1635
imp 1636 89
all 1637
imp 1638 89
* 1 1635
+ 1640 17
= 986 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 1639 1646
imp 1647 89
= 7 1571
imp 1649 89
all 1650
imp 1651 89
+ 1576 5
= 1023 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1652 1658
imp 1659 89
= 772 808
imp 1661 89
all 1662
imp 1663 89
+ 814 695
= 813 1665
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
imp 1664 1670
imp 1671 89
= 567 1047
imp 1673 89
all 1674
imp 1675 89
+ 1052 132
= 963 1677
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
imp 1676 1682
imp 1683 89
= 670 1062
imp 1685 89
all 1686
imp 1687 89
+ 1067 117
= 1000 1689
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
imp 1688 1694
imp 1695 89
= 823 857
imp 1697 89
all 1698
imp 1699 89
+ 862 369
= 813 1701
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
imp 1700 1706
imp 1707 89
= 670 1092
imp 1709 89
all 1710
imp 1711 89
+ 1097 117
= 963 1713
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
imp 1712 1718
imp 1719 89
= 855 1107
imp 1721 89
all 1722
imp 1723 89
+ 1112 517
= 1000 1725
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
imp 1724 1730
imp 1731 89
imp 1732 89
imp 1720 1733
imp 1734 89
imp 1735 89
imp 1708 1736
imp 1737 89
imp 1738 89
imp 1696 1739
imp 1740 89
imp 1741 89
imp 1684 1742
imp 1743 89
imp 1744 89
imp 1672 1745
imp 1746 89
imp 1747 89
imp 770 1748
imp 1749 89
imp 1750 89
imp 766 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 761 1762
imp 760 1763
all 1764
all 1765
imp 1766 89
imp 759 1767
imp 1768 89
imp 1769 89
imp 750 1770
imp 1771 89
imp 1772 89
imp 1257 1773
imp 1774 89
imp 1775 89
imp 740 1776
imp 1777 89
imp 1660 1778
imp 1648 1779
imp 1633 1780
imp 1618 1781
all 1782
all 1783
all 1784
all 1785
imp 1614 1786
imp 1599 1787
imp 1584 1788
imp 1569 1789
imp 1550 1790
imp 1531 1791
imp 1512 1792
imp 1391 1793
all 1794
all 1795
all 1796
all 1797
all 1798
all 1799
all 1800
all 1801
all 1802
all 1803
all 1804
all 1805
all 1806
all 1807
all 1808
all 1809
all 1810
= 1 949
imp 742 1812
imp 741 1813
imp 1814 1773
imp 1815 89
imp 1816 89
imp 740 1817
imp 1818 89
imp 1660 1819
imp 1648 1820
imp 1633 1821
imp 1209 1822
all 1823
all 1824
all 1825
all 1826
= 1 1023
imp 742 1828
imp 741 1829
= 772 1062
imp 1831 89
all 1832
imp 1833 89
+ 1067 695
= 1000 1835
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
imp 1834 1840
imp 1841 89
= 567 1077
imp 1843 89
all 1844
imp 1845 89
+ 1082 132
= 942 1847
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
imp 1846 1852
imp 1853 89
* 173 1023
s 1855
= 670 1856
imp 1857 89
all 1858
imp 1859 89
* 1 1856
+ 1861 117
= 979 1862
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
imp 1860 1867
imp 1868 89
= 823 1107
imp 1870 89
all 1871
imp 1872 89
+ 1112 369
= 1000 1874
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
imp 1873 1879
imp 1880 89
= 670 1122
imp 1882 89
all 1883
imp 1884 89
+ 1127 117
= 942 1886
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
imp 1885 1891
imp 1892 89
* 6 1023
s 1894
= 855 1895
imp 1896 89
all 1897
imp 1898 89
* 1 1895
+ 1900 517
= 979 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
imp 1899 1906
imp 1907 89
imp 1908 89
imp 1893 1909
imp 1910 89
imp 1911 89
imp 1881 1912
imp 1913 89
imp 1914 89
imp 1869 1915
imp 1916 89
imp 1917 89
imp 1854 1918
imp 1919 89
imp 1920 89
imp 1842 1921
imp 1922 89
imp 1923 89
imp 770 1924
imp 1925 89
imp 1926 89
imp 766 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 761 1938
imp 760 1939
all 1940
all 1941
imp 1942 89
imp 759 1943
imp 1944 89
imp 1945 89
imp 750 1946
imp 1947 89
imp 1948 89
imp 1830 1949
imp 1950 89
imp 1951 89
imp 740 1952
imp 1953 89
s 949
= 567 1955
imp 1956 89
all 1957
imp 1958 89
imp 1257 1949
imp 1960 89
imp 1961 89
imp 740 1962
imp 1963 89
imp 1614 1964
imp 1599 1965
imp 1584 1966
imp 1959 1967
all 1968
all 1969
all 1970
all 1971
s 762
+ 1973 1
s 1023
* 1975 369
s 1976
= 1974 1977
imp 1978 89
all 1979
imp 1980 89
* 1 1977
+ 1982 762
= 517 1983
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
imp 1981 1988
imp 1989 89
* 1975 117
s 1991
= 772 1992
imp 1993 89
all 1994
imp 1995 89
* 1 1992
+ 1997 695
= 132 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
imp 1996 2003
imp 2004 89
s 524
+ 2006 1
* 1975 5
s 2008
= 2007 2009
imp 2010 89
all 2011
imp 2012 89
* 1 2009
+ 2014 524
= 17 2015
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
imp 2013 2020
imp 2021 89
imp 2022 89
imp 2005 2023
imp 2024 89
imp 2025 89
imp 1990 2026
imp 2027 89
imp 2028 89
imp 1972 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 1954 2049
imp 1827 2050
all 2051
all 2052
all 2053
all 2054
all 2055
all 2056
all 2057
all 2058
all 2059
all 2060
all 2061
= 174 695
imp 2063 89
all 2064
imp 2065 89
imp 1546 330
imp 2066 2067
all 2068
all 2069
* 941 117
s 2071
= 7 2072
imp 2073 89
all 2074
imp 2075 89
* 1 2072
+ 2077 5
= 132 2078
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
imp 2076 2083
imp 2084 89
imp 533 2085
imp 516 2086
all 2087
all 2088
imp 2089 89
imp 2070 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
all 2098
all 2099
all 2100
all 2101
all 2102
all 2103
imp 191 89
imp 2105 209
all 2106
all 2107
s 140
+ 2109 1
= 2110 18
imp 2111 89
all 2112
imp 2113 89
= 670 17
imp 2115 89
all 2116
imp 2117 89
imp 2114 2118
all 2119
all 2120
all 2121
= 567 517
imp 2123 89
all 2124
imp 2125 89
* 566 780
s 2127
= 670 2128
imp 2129 89
all 2130
imp 2131 89
* 1 2128
+ 2133 117
= 1258 2134
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
imp 2132 2139
imp 2140 89
* 566 797
s 2142
= 174 2143
imp 2144 89
all 2145
imp 2146 89
* 1 2143
+ 2148 17
= 773 2149
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
imp 2147 2154
imp 2155 89
= 7 1211
imp 2157 89
all 2158
imp 2159 89
+ 1216 5
= 790 2161
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 2160 2166
imp 2167 89
= 1 1258
imp 742 2169
imp 741 2170
v n28
* 173 2172
s 2173
= 772 2174
imp 2175 89
all 2176
imp 2177 89
v n29
* 1 2174
+ 2180 695
= 2179 2181
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
imp 2178 2186
imp 2187 89
v n26
* 173 2189
s 2190
= 567 2191
imp 2192 89
all 2193
imp 2194 89
v n27
* 1 2191
+ 2197 132
= 2196 2198
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
imp 2195 2203
imp 2204 89
= 670 1260
imp 2206 89
all 2207
imp 2208 89
+ 1266 117
= 1265 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2209 2215
imp 2216 89
* 6 2172
s 2218
= 823 2219
imp 2220 89
all 2221
imp 2222 89
* 1 2219
+ 2224 369
= 2179 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2223 2230
imp 2231 89
* 6 2189
s 2233
= 670 2234
imp 2235 89
all 2236
imp 2237 89
* 1 2234
+ 2239 117
= 2196 2240
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 2238 2245
imp 2246 89
= 855 1300
imp 2248 89
all 2249
imp 2250 89
+ 1305 517
= 1265 2252
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
imp 2251 2257
imp 2258 89
imp 2259 89
imp 2247 2260
imp 2261 89
imp 2262 89
imp 2232 2263
imp 2264 89
imp 2265 89
imp 2217 2266
imp 2267 89
imp 2268 89
imp 2205 2269
imp 2270 89
imp 2271 89
imp 2188 2272
imp 2273 89
imp 2274 89
imp 770 2275
imp 2276 89
imp 2277 89
imp 766 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 761 2289
imp 760 2290
all 2291
all 2292
imp 2293 89
imp 759 2294
imp 2295 89
imp 2296 89
imp 750 2297
imp 2298 89
imp 2299 89
imp 2171 2300
imp 2301 89
imp 2302 89
imp 740 2303
imp 2304 89
imp 2168 2305
imp 2156 2306
imp 2141 2307
imp 2126 2308
all 2309
all 2310
all 2311
all 2312
= 567 369
imp 2314 89
all 2315
imp 2316 89
= 670 1226
imp 2318 89
all 2319
imp 2320 89
+ 1231 117
= 743 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2321 2327
imp 2328 89
= 174 1241
imp 2330 89
all 2331
imp 2332 89
+ 1246 17
= 1007 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2333 2339
imp 2340 89
= 7 1620
imp 2342 89
all 2343
imp 2344 89
+ 1625 5
= 949 2346
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
imp 2345 2351
imp 2352 89
imp 2171 911
imp 2354 89
imp 2355 89
imp 740 2356
imp 2357 89
imp 2353 2358
imp 2341 2359
imp 2329 2360
imp 2317 2361
all 2362
all 2363
all 2364
all 2365
= 174 132
imp 2367 89
all 2368
imp 2369 89
* 173 797
s 2371
= 7 2372
imp 2373 89
all 2374
imp 2375 89
* 1 2372
+ 2377 5
= 773 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2376 2383
imp 2384 89
imp 2385 1546
imp 2370 2386
all 2387
all 2388
imp 939 704
imp 2370 2390
all 2391
all 2392
= 7 386
imp 2394 89
all 2395
imp 2396 89
* 1 386
+ 2398 5
= 517 2399
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
imp 2397 2404
imp 2405 89
imp 978 2406
imp 2370 2407
all 2408
all 2409
= 174 117
imp 2411 89
all 2412
imp 2413 89
* 726 762
s 2415
= 7 2416
imp 2417 89
all 2418
imp 2419 89
* 1 2416
+ 2421 5
= 1023 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2420 2427
imp 2428 89
imp 1016 2429
imp 2414 2430
all 2431
all 2432
* 726 524
s 2434
= 7 2435
imp 2436 89
all 2437
imp 2438 89
* 1 2435
+ 2440 5
= 695 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 2439 2446
imp 2447 89
imp 1565 2448
imp 2414 2449
all 2450
all 2451
* 726 369
s 2453
= 7 2454
imp 2455 89
all 2456
imp 2457 89
* 1 2454
+ 2459 5
= 517 2460
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 2458 2465
imp 2466 89
imp 1527 2467
imp 2414 2468
all 2469
all 2470
+ 517 369
= 567 2472
imp 2473 89
all 2474
imp 2475 89
= 670 1635
imp 2477 89
all 2478
imp 2479 89
+ 1640 117
= 986 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 2480 2486
imp 2487 89
= 174 1571
imp 2489 89
all 2490
imp 2491 89
+ 1576 17
= 1023 2493
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
imp 2492 2498
imp 2499 89
= 7 1586
imp 2501 89
all 2502
imp 2503 89
+ 1591 5
= 695 2505
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
imp 2504 2510
imp 2511 89
imp 770 1151
imp 2513 89
imp 2514 89
imp 766 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
imp 761 2526
imp 760 2527
all 2528
all 2529
imp 2530 89
imp 759 2531
imp 2532 89
imp 2533 89
imp 750 2534
imp 2535 89
imp 2536 89
imp 2171 2537
imp 2538 89
imp 2539 89
imp 740 2540
imp 2541 89
imp 2512 2542
imp 2500 2543
imp 2488 2544
imp 2476 2545
all 2546
all 2547
all 2548
all 2549
imp 2471 2550
imp 2452 2551
imp 2433 2552
imp 2410 2553
imp 2393 2554
imp 2389 2555
imp 2366 2556
imp 2313 2557
all 2558
all 2559
all 2560
all 2561
all 2562
all 2563
all 2564
all 2565
all 2566
all 2567
all 2568
all 2569
all 2570
all 2571
all 2572
all 2573
all 2574
all 2575
all 2576
all 2577
all 2578
imp 2353 916
imp 2341 2580
imp 2329 2581
imp 2126 2582
all 2583
all 2584
all 2585
all 2586
imp 746 2537
imp 2588 89
imp 2589 89
imp 740 2590
imp 2591 89
imp 2512 2592
imp 2500 2593
imp 2488 2594
imp 2317 2595
all 2596
all 2597
all 2598
all 2599
+ 986 979
= 567 2601
imp 2602 89
all 2603
imp 2604 89
imp 2171 1949
imp 2606 89
imp 2607 89
imp 740 2608
imp 2609 89
imp 1614 2610
imp 1599 2611
imp 1584 2612
imp 2605 2613
all 2614
all 2615
all 2616
all 2617
= 174 1023
imp 2619 89
all 2620
imp 2621 89
imp 2385 704
imp 2622 2623
all 2624
all 2625
imp 939 2406
imp 2622 2627
all 2628
all 2629
imp 978 330
imp 2622 2631
all 2632
all 2633
+ 1023 17
s 2635
* 2636 524
s 2637
= 7 2638
imp 2639 89
all 2640
imp 2641 89
* 1 2638
+ 2643 5
= 695 2644
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
imp 2642 2649
imp 2650 89
imp 1016 2651
imp 766 2652
all 2653
all 2654
* 2636 369
s 2656
= 7 2657
imp 2658 89
all 2659
imp 2660 89
* 1 2657
+ 2662 5
= 517 2663
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
imp 2661 2668
imp 2669 89
imp 1565 2670
imp 766 2671
all 2672
all 2673
* 2636 117
s 2675
= 7 2676
imp 2677 89
all 2678
imp 2679 89
* 1 2676
+ 2681 5
= 132 2682
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
imp 2680 2687
imp 2688 89
imp 1527 2689
imp 766 2690
all 2691
all 2692
imp 2693 89
imp 2674 2694
imp 2695 89
imp 2696 89
imp 2655 2697
imp 2698 89
imp 2699 89
imp 2634 2700
imp 2701 89
imp 2702 89
imp 2630 2703
imp 2704 89
imp 2705 89
imp 2626 2706
imp 2707 89
imp 2708 89
imp 2618 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2600 2729
imp 2587 2730
all 2731
all 2732
all 2733
all 2734
all 2735
all 2736
all 2737
all 2738
all 2739
all 2740
all 2741
all 2742
all 2743
all 2744
all 2745
+ 747 1
* 51 5
s 2748
= 2747 2749
imp 2750 89
all 2751
imp 2752 89
* 1 2749
+ 2754 51
= 17 2755
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
imp 2753 2760
imp 2761 89
= 174 0
imp 2763 89
all 2764
imp 2765 89
* 5 517
s 2767
+ 2768 1
s 173
* 2770 117
s 2771
= 2769 2772
imp 2773 89
all 2774
imp 2775 89
* 1 2772
+ 2777 2767
= 132 2778
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
imp 2776 2783
imp 2784 89
imp 330 2785
imp 2766 2786
all 2787
all 2788
= 670 2749
imp 2790 89
all 2791
imp 2792 89
+ 2754 117
= 17 2794
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
imp 2793 2799
imp 2800 89
imp 2801 89
imp 2789 2802
imp 2803 89
imp 2804 89
imp 2762 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 2813 757
all 2814
all 2815
= 174 854
imp 2817 89
all 2818
imp 2819 89
* 5 524
s 2821
+ 2822 1
= 2823 2772
imp 2824 89
all 2825
imp 2826 89
+ 2777 2821
= 132 2828
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
imp 2827 2833
imp 2834 89
imp 330 2835
imp 2820 2836
all 2837
all 2838
s 566
* 2840 5
s 2841
= 670 2842
imp 2843 89
all 2844
imp 2845 89
* 1 2842
+ 2847 117
= 17 2848
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
imp 2846 2853
imp 2854 89
imp 2855 89
imp 2839 2856
imp 2857 89
imp 2858 89
imp 2762 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
* 5 695
s 2868
+ 2869 1
= 2870 2772
imp 2871 89
all 2872
imp 2873 89
+ 2777 2868
= 132 2875
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
imp 2874 2880
imp 2881 89
imp 330 2882
imp 924 2883
all 2884
all 2885
* 568 5
s 2887
= 670 2888
imp 2889 89
all 2890
imp 2891 89
* 1 2888
+ 2893 117
= 17 2894
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
imp 2892 2899
imp 2900 89
imp 2901 89
imp 2886 2902
imp 2903 89
imp 2904 89
imp 2762 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
* 1 117
= 5 2914
imp 2915 89
imp 2913 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2867 2921
all 2922
all 2923
all 2924
= 567 2888
imp 2926 89
all 2927
imp 2928 89
+ 2893 132
= 17 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 2929 2935
imp 2936 89
imp 2937 89
imp 2886 2938
imp 2939 89
imp 2940 89
imp 2762 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2913 109
imp 2949 2950
all 2951
all 2952
all 2953
all 2954
= 1 942
imp 742 2956
imp 741 2957
imp 2958 2537
imp 2959 89
imp 2960 89
imp 740 2961
imp 2962 89
imp 2512 2963
imp 2500 2964
imp 2488 2965
imp 2126 2966
all 2967
all 2968
all 2969
all 2970
* 6 524
s 2972
= 221 2973
imp 2974 89
all 2975
imp 2976 89
* 1 2973
+ 2978 0
= 695 2979
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
imp 2977 2984
imp 2985 89
* 6 369
s 2987
= 1974 2988
imp 2989 89
all 2990
imp 2991 89
* 1 2988
+ 2993 762
= 517 2994
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 2992 2999
imp 3000 89
s 1973
+ 3002 1
* 6 117
s 3004
= 3003 3005
imp 3006 89
all 3007
imp 3008 89
* 1 3005
+ 3010 1973
= 132 3011
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
imp 3009 3016
imp 3017 89
imp 3018 89
imp 3001 3019
imp 3020 89
imp 3021 89
imp 2986 3022
imp 3023 89
imp 3024 89
imp 384 3025
imp 3026 89
imp 3027 89
imp 2971 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 2062 3054
all 3055
all 3056
= 1 986
imp 742 3058
imp 741 3059
imp 3060 2537
imp 3061 89
imp 3062 89
imp 740 3063
imp 3064 89
imp 2512 3065
imp 2500 3066
imp 2488 3067
imp 2126 3068
all 3069
all 3070
all 3071
all 3072
= 2747 2973
imp 3074 89
all 3075
imp 3076 89
+ 2978 51
= 695 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 3077 3083
imp 3084 89
= 221 2988
imp 3086 89
all 3087
imp 3088 89
+ 2993 0
= 517 3090
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
imp 3089 3095
imp 3096 89
= 1974 3005
imp 3098 89
all 3099
imp 3100 89
+ 3010 762
= 132 3102
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
imp 3101 3107
imp 3108 89
imp 3109 89
imp 3097 3110
imp 3111 89
imp 3112 89
imp 3085 3113
imp 3114 89
imp 3115 89
imp 384 3116
imp 3117 89
imp 3118 89
imp 3073 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 2062 3145
all 3146
= 752 2973
imp 3148 89
all 3149
imp 3150 89
+ 2978 747
= 695 3152
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
imp 3151 3157
imp 3158 89
= 221 3005
imp 3160 89
all 3161
imp 3162 89
+ 3010 0
= 132 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 3163 3169
imp 3170 89
imp 3171 89
imp 3097 3172
imp 3173 89
imp 3174 89
imp 3159 3175
imp 3176 89
imp 3177 89
imp 384 3178
imp 3179 89
imp 3180 89
imp 3073 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 2062 3207
all 3208
s 3002
s 3210
+ 3211 1
= 3212 2973
imp 3213 89
all 3214
imp 3215 89
+ 2978 3210
= 695 3217
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
imp 3216 3222
imp 3223 89
= 2747 3005
imp 3225 89
all 3226
imp 3227 89
+ 3010 51
= 132 3229
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
imp 3228 3234
imp 3235 89
imp 3236 89
imp 3097 3237
imp 3238 89
imp 3239 89
imp 3224 3240
imp 3241 89
imp 3242 89
imp 384 3243
imp 3244 89
imp 3245 89
imp 2971 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 2062 3272
all 3273
all 3274
imp 1394 2537
imp 3276 89
imp 3277 89
imp 740 3278
imp 3279 89
imp 2512 3280
imp 2500 3281
imp 2488 3282
imp 2126 3283
all 3284
all 3285
all 3286
all 3287
s 986
s 3289
+ 3290 1
= 3291 2973
imp 3292 89
all 3293
imp 3294 89
+ 2978 3289
= 695 3296
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
imp 3295 3301
imp 3302 89
s 979
+ 3304 1
= 3305 2988
imp 3306 89
all 3307
imp 3308 89
+ 2993 979
= 517 3310
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
imp 3309 3315
imp 3316 89
+ 1975 1
= 3318 3005
imp 3319 89
all 3320
imp 3321 89
+ 3010 1023
= 132 3323
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
imp 3322 3328
imp 3329 89
imp 3330 89
imp 3317 3331
imp 3332 89
imp 3333 89
imp 3303 3334
imp 3335 89
imp 3336 89
imp 384 3337
imp 3338 89
imp 3339 89
imp 3288 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
+ 3289 1
= 3367 2973
imp 3368 89
all 3369
imp 3370 89
+ 2978 986
= 695 3372
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
imp 3371 3377
imp 3378 89
= 3318 2988
imp 3380 89
all 3381
imp 3382 89
+ 2993 1023
= 517 3384
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 3383 3389
imp 3390 89
imp 3391 3110
imp 3392 89
imp 3393 89
imp 3379 3394
imp 3395 89
imp 3396 89
imp 384 3397
imp 3398 89
imp 3399 89
imp 3288 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
s 3304
+ 3427 1
= 3428 2988
imp 3429 89
all 3430
imp 3431 89
+ 2993 3304
= 517 3433
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
imp 3432 3438
imp 3439 89
imp 3440 3110
imp 3441 89
imp 3442 89
imp 3303 3443
imp 3444 89
imp 3445 89
imp 384 3446
imp 3447 89
imp 3448 89
imp 3288 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 2746 3475
imp 2062 3476
imp 3426 3477
imp 3366 3478
all 3479
all 3480
all 3481
all 3482
all 3483
imp 2971 3119
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
= 1 5
imp 3510 3511
all 3512
all 3513
= 1 1000
imp 742 3515
imp 741 3516
imp 3517 2537
imp 3518 89
imp 3519 89
imp 740 3520
imp 3521 89
imp 2512 3522
imp 2500 3523
imp 2488 3524
imp 2126 3525
all 3526
all 3527
all 3528
all 3529
= 3428 2973
imp 3531 89
all 3532
imp 3533 89
+ 2978 3304
= 695 3535
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
imp 3534 3540
imp 3541 89
s 1975
+ 3543 1
= 3544 2988
imp 3545 89
all 3546
imp 3547 89
+ 2993 1975
= 517 3549
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
imp 3548 3554
imp 3555 89
imp 3556 3110
imp 3557 89
imp 3558 89
imp 3542 3559
imp 3560 89
imp 3561 89
imp 384 3562
imp 3563 89
imp 3564 89
imp 3530 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
imp 3317 3110
imp 3592 89
imp 3593 89
imp 3303 3594
imp 3595 89
imp 3596 89
imp 384 3597
imp 3598 89
imp 3599 89
imp 3288 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3001 3331
imp 3627 89
imp 3628 89
imp 3379 3629
imp 3630 89
imp 3631 89
imp 384 3632
imp 3633 89
imp 3634 89
imp 3288 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
imp 3626 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3591 3667
all 3668
all 3669
all 3670
all 3671
imp 1814 2537
imp 3673 89
imp 3674 89
imp 740 3675
imp 3676 89
imp 2512 3677
imp 2500 3678
imp 2488 3679
imp 2126 3680
all 3681
all 3682
all 3683
all 3684
imp 2986 3394
imp 3686 89
imp 3687 89
imp 384 3688
imp 3689 89
imp 3690 89
imp 3685 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 739
all 3718
all 3719
all 3720
imp 3085 3394
imp 3722 89
imp 3723 89
imp 384 3724
imp 3725 89
imp 3726 89
imp 3685 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
= 1 18
imp 3753 3754
all 3755
all 3756
all 3757
imp 3159 3113
imp 3759 89
imp 3760 89
imp 384 3761
imp 3762 89
imp 3763 89
imp 2971 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3790 196
all 3791
all 3792
imp 3159 3394
imp 3794 89
imp 3795 89
imp 384 3796
imp 3797 89
imp 3798 89
imp 3685 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
= 1 69
imp 3825 3826
all 3827
all 3828
all 3829
s 3543
s 3831
+ 3832 1
= 3833 2973
imp 3834 89
all 3835
imp 3836 89
+ 2978 3831
= 695 3838
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
imp 3837 3843
imp 3844 89
imp 3845 3113
imp 3846 89
imp 3847 89
imp 384 3848
imp 3849 89
imp 3850 89
imp 3685 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 757
all 3878
all 3879
all 3880
* 5 369
s 3882
+ 3883 1
= 3884 2772
imp 3885 89
all 3886
imp 3887 89
+ 2777 3882
= 132 3889
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
imp 3888 3894
imp 3895 89
imp 330 3896
imp 2766 3897
all 3898
all 3899
imp 2762 89
imp 3900 3901
imp 3902 89
imp 3903 89
imp 2762 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
all 3912
* 173 695
s 3914
= 7 3915
imp 3916 89
all 3917
imp 3918 89
* 1 3915
+ 3920 5
= 762 3921
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
imp 3919 3926
imp 3927 89
imp 3928 533
imp 516 3929
all 3930
all 3931
= 369 648
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
imp 646 3937
imp 3938 89
imp 3939 533
imp 2414 3940
imp 3932 3941
all 3942
all 3943
all 3944
all 3945
all 3946
all 3947
all 3948
imp 688 2836
all 3950
all 3951
imp 684 89
imp 3952 3953
imp 3954 89
imp 3955 89
imp 2762 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
* 117 369
s 3965
+ 3966 1
= 3967 2842
imp 3968 89
all 3969
imp 3970 89
+ 2847 3965
= 17 3972
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
imp 3971 3977
imp 3978 89
imp 3979 89
imp 2839 3980
imp 3981 89
imp 3982 89
imp 2762 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3964 3991
all 3992
all 3993
all 3994
s 751
+ 3996 1
= 3997 2973
imp 3998 89
all 3999
imp 4000 89
+ 2978 751
= 695 4002
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 4001 4007
imp 4008 89
imp 4009 3394
imp 4010 89
imp 4011 89
imp 384 4012
imp 4013 89
imp 4014 89
imp 3685 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 3964
all 4042
all 4043
all 4044
+ 3831 1
= 4046 2973
imp 4047 89
all 4048
imp 4049 89
+ 2978 3543
= 695 4051
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
imp 4050 4056
imp 4057 89
= 2747 2988
imp 4059 89
all 4060
imp 4061 89
+ 2993 51
= 517 4063
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
imp 4062 4068
imp 4069 89
imp 4070 3110
imp 4071 89
imp 4072 89
imp 4058 4073
imp 4074 89
imp 4075 89
imp 384 4076
imp 4077 89
imp 4078 89
imp 3685 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
= 1 17
imp 4105 4106
all 4107
all 4108
all 4109
= 1 747
imp 742 4111
imp 741 4112
imp 4113 2537
imp 4114 89
imp 4115 89
imp 740 4116
imp 4117 89
imp 2512 4118
imp 2500 4119
imp 2488 4120
imp 2126 4121
all 4122
all 4123
all 4124
all 4125
= 3544 2973
imp 4127 89
all 4128
imp 4129 89
+ 2978 1975
= 695 4131
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
imp 4130 4136
imp 4137 89
= 752 2988
imp 4139 89
all 4140
imp 4141 89
+ 2993 747
= 517 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 4142 4148
imp 4149 89
imp 4150 3110
imp 4151 89
imp 4152 89
imp 4138 4153
imp 4154 89
imp 4155 89
imp 384 4156
imp 4157 89
imp 4158 89
imp 4126 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
= 1 3996
imp 4185 4186
all 4187
all 4188
* 5 51
s 4190
+ 4191 1
= 4192 2772
imp 4193 89
all 4194
imp 4195 89
+ 2777 4190
= 132 4197
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
imp 4196 4202
imp 4203 89
imp 330 4204
imp 516 4205
all 4206
all 4207
* 288 5
s 4209
= 2747 4210
imp 4211 89
all 4212
imp 4213 89
* 1 4210
+ 4215 51
= 17 4216
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
imp 4214 4221
imp 4222 89
imp 4223 89
imp 4208 4224
imp 4225 89
imp 4226 89
imp 2762 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
all 4235
imp 741 758
imp 4237 2537
imp 4238 89
imp 4239 89
imp 740 4240
imp 4241 89
imp 2512 4242
imp 2500 4243
imp 2488 4244
imp 2126 4245
all 4246
all 4247
all 4248
all 4249
s 3427
s 4251
+ 4252 1
= 4253 2973
imp 4254 89
all 4255
imp 4256 89
+ 2978 4251
= 695 4258
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
imp 4257 4263
imp 4264 89
imp 4265 3394
imp 4266 89
imp 4267 89
imp 384 4268
imp 4269 89
imp 4270 89
imp 4250 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4297 757
all 4298
all 4299
all 4300
+ 69 1
= 4302 117
imp 4303 89
imp 428 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
imp 234 4312
all 4313
all 4314
imp 738 742
= 7 132
imp 4317 89
all 4318
imp 4319 89
+ 353 1
= 4321 132
imp 4322 89
imp 4320 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 498 4328
imp 4329 89
imp 4316 4330
imp 4331 89
imp 4306 4332
all 4333
all 4334
all 4335
all 4336
imp 230 4309
imp 4338 89
imp 749 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
all 4344
all 4345
= 1 117
imp 738 4347
+ 243 5
= 4349 132
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
imp 428 4354
imp 4355 89
imp 498 4356
imp 4357 89
imp 4348 4358
imp 4359 89
imp 4306 4360
all 4361
all 4362
all 4363
all 4364
imp 742 4106
+ 70 5
= 4367 117
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
imp 384 4372
imp 4373 89
imp 230 4374
imp 4375 89
imp 4366 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
all 4381
all 4382
= 747 0
imp 4384 3511
= 221 747
imp 4386 89
all 4387
imp 4388 89
= 7 747
imp 4390 89
all 4391
imp 4392 89
* 747 1
+ 4394 5
= 4395 17
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4393 4400
imp 4401 89
imp 4389 4402
imp 4403 89
imp 4385 4404
imp 4405 89
imp 197 757
imp 4406 4407
all 4408
all 4409
+ 1 1
= 5 4411
imp 4412 89
all 4413
imp 4414 89
= 4394 5
imp 4416 89
all 4417
imp 4418 89
imp 4415 4419
imp 4419 4415
imp 4421 89
imp 4420 4422
imp 4423 89
all 4424
= 8 0
imp 4426 89
all 4427
imp 4428 89
imp 4429 196
all 4430
= 243 18
imp 4432 89
all 4433
imp 4434 89
= 243 5
imp 4436 89
all 4437
imp 4438 89
imp 4435 4439
imp 247 4440
all 4441
all 4442
all 4443
imp 4435 247
imp 4439 4445
all 4446
all 4447
all 4448
+ 17 153
+ 0 243
= 4450 4451
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
= 70 5
imp 4459 89
all 4460
imp 4461 89
imp 4458 4462
all 4463
all 4464
* 132 5
+ 117 4466
* 132 1
+ 17 4468
= 4467 4469
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
+ 17 4466
+ 117 4468
= 4477 4478
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
imp 4476 4485
all 4486
all 4487
all 4488
= 670 369
imp 4490 89
all 4491
imp 4492 89
* 132 117
+ 4494 17
= 4495 369
imp 4496 89
imp 4493 4497
imp 4498 89
= 7 369
imp 4500 89
all 4501
imp 4502 89
+ 4466 1
= 4504 369
imp 4505 89
imp 4503 4506
imp 4507 89
= 117 5
= 17 1
imp 4510 89
imp 4509 4511
imp 4512 89
imp 4508 4513
imp 4499 4514
all 4515
all 4516
all 4517
all 4518
all 4519
all 4520
imp 4360 4306
imp 4332 4522
imp 498 4523
all 4524
all 4525
all 4526
all 4527
imp 4360 4303
imp 4332 4529
all 4530
all 4531
all 4532
all 4533
+ 132 243
= 4450 4535
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4378 4542
all 4543
all 4544
all 4545
imp 197 113
imp 4462 4547
all 4548
all 4549
+ 17 132
* 369 5
+ 4551 4552
+ 17 117
* 369 1
+ 4554 4555
= 4553 4556
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
+ 132 4552
+ 117 4555
= 4564 4565
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 4563 4572
all 4573
all 4574
all 4575
all 4576
imp 4572 4563
all 4578
all 4579
all 4580
all 4581
imp 4462 4458
all 4583
all 4584
+ 117 17
+ 4586 4468
= 4467 4587
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 4594 4439
imp 4439 4594
imp 4596 89
imp 4595 4597
imp 4598 89
all 4599
all 4600
all 4601
+ 4554 1
= 4603 5
imp 4604 89
all 4605
imp 4606 89
imp 191 4607
imp 4476 4608
all 4609
all 4610
all 4611
+ 5 117
= 174 4613
imp 4614 89
all 4615
imp 4616 89
imp 4617 113
imp 4476 4618
all 4619
all 4620
all 4621
imp 428 109
imp 2414 4623
imp 4476 4624
all 4625
all 4626
all 4627
+ 117 4552
+ 17 4555
= 4629 4630
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
= 4564 4630
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4637 4644
imp 4572 4645
all 4646
all 4647
all 4648
all 4649
+ 17 243
= 4450 4651
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
all 4658
all 4659
* 0 5
+ 117 4661
+ 17 48
= 4662 4663
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 4670 109
imp 109 4670
imp 4672 89
imp 4671 4673
imp 4674 89
all 4675
all 4676
= 132 0
= 5 117
imp 4678 4679
= 221 369
imp 4681 89
all 4682
imp 4683 89
+ 4555 17
= 4685 132
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
imp 516 4690
imp 4691 89
imp 4684 4692
imp 4693 89
imp 4680 4694
imp 4695 89
imp 4678 4106
+ 4555 5
= 4698 117
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
imp 4503 4703
imp 4704 89
imp 4684 4705
imp 4706 89
imp 4697 4707
imp 4708 89
* 517 5
+ 369 4710
* 517 1
+ 132 4712
= 4711 4713
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4720 109
imp 109 4720
imp 4722 89
imp 4721 4723
imp 4724 89
imp 4709 4725
imp 4696 4726
all 4727
all 4728
all 4729
all 4730
all 4731
imp 738 4679
+ 243 17
= 4734 132
imp 4735 89
all 4736
imp 4737 89
imp 4738 89
imp 2414 4739
imp 4740 89
imp 498 4741
imp 4742 89
imp 4733 4743
imp 4744 89
imp 4360 109
imp 4745 4746
all 4747
all 4748
all 4749
all 4750
= 4367 0
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
imp 384 4756
imp 4757 89
imp 230 4758
imp 4759 89
imp 749 4760
imp 4761 89
imp 4762 196
all 4763
all 4764
= 70 117
imp 4766 89
all 4767
imp 4768 89
imp 196 4769
imp 4769 196
imp 4771 89
imp 4770 4772
imp 4773 89
imp 4378 4774
all 4775
all 4776
all 4777
+ 132 69
+ 117 70
= 4779 4780
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 742 4347
= 4367 132
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
imp 384 4793
imp 4794 89
imp 230 4795
imp 4796 89
imp 4788 4797
imp 4798 89
imp 4799 4106
all 4800
imp 191 4801
imp 4787 4802
all 4803
all 4804
all 4805
imp 4406 196
all 4807
imp 4415 4808
imp 4808 4415
imp 4810 89
imp 4809 4811
imp 4812 89
all 4813
imp 4415 89
imp 4406 757
all 4816
imp 4815 4817
imp 4817 4815
imp 4819 89
imp 4818 4820
imp 4821 89
all 4822
* 747 5
+ 4824 51
= 4394 4825
imp 4826 89
all 4827
all 4828
imp 4828 89
imp 4830 89
all 4831
= 4825 4411
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
all 4837
+ 4394 51
= 5 4839
imp 4840 89
all 4841
imp 4842 89
imp 4815 4843
imp 4843 4815
imp 4845 89
imp 4844 4846
imp 4847 89
all 4848
imp 741 749
imp 4850 2537
imp 4851 89
imp 4852 89
imp 740 4853
imp 4854 89
imp 2512 4855
imp 2500 4856
imp 2488 4857
imp 2126 4858
all 4859
all 4860
all 4861
all 4862
s 4252
+ 4864 1
= 4865 2973
imp 4866 89
all 4867
imp 4868 89
+ 2978 4252
= 695 4870
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
imp 4869 4875
imp 4876 89
imp 4877 3394
imp 4878 89
imp 4879 89
imp 384 4880
imp 4881 89
imp 4882 89
imp 4863 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
= 17 4411
imp 4910 89
all 4911
imp 4912 89
imp 4913 757
imp 4913 89
imp 4915 196
imp 4916 89
imp 4914 4917
imp 4918 89
imp 4909 4919
all 4920
all 4921
all 4922
all 3054
all 4924
all 3145
all 3207
all 3272
all 4928
imp 3426 3475
imp 3366 4930
all 4931
all 4932
all 4933
all 4934
all 4935
imp 4923 89
imp 4301 4937
imp 4938 89
imp 4939 89
imp 4189 4940
imp 4941 89
imp 4942 89
imp 4110 4943
imp 4944 89
imp 4945 89
imp 4045 4946
imp 4947 89
imp 4948 89
imp 3830 4949
imp 4950 89
imp 4951 89
imp 3758 4952
imp 4953 89
imp 4954 89
imp 4936 4955
imp 4956 89
imp 4957 89
imp 4929 4958
imp 4959 89
imp 4960 89
imp 4927 4961
imp 4962 89
imp 4963 89
imp 4926 4964
imp 4965 89
imp 4966 89
imp 4925 4967
imp 4968 89
imp 4969 89
imp 2955 4970
imp 4971 89
hyp
mp 721 4973 4973
mp 2955 4973 4973
imp 3685 3028
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 2062 5001
spec 3056 5 4973
spec 5002 1 5003
mp 2062 5004 4973
gen 5005
gen 5006
mp 4925 4973 5007
spec 3146 1 4973
mp 2062 5009 4973
gen 5010
mp 4926 4973 5011
spec 3208 1 4973
mp 2062 5013 4973
gen 5014
mp 4927 4973 5015
imp 3685 3246
imp 5017 89
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 2062 5042
spec 3274 5 4973
spec 5043 1 5044
mp 2062 5045 4973
gen 5046
gen 5047
mp 4929 4973 5048
= 1 963
imp 742 5050
imp 741 5051
imp 5052 2537
imp 5053 89
imp 5054 89
imp 740 5055
imp 5056 89
imp 2512 5057
imp 2500 5058
imp 2488 5059
imp 2126 5060
all 5061
all 5062
all 5063
all 5064
s 942
s 5066
+ 5067 1
= 5068 2973
imp 5069 89
all 5070
imp 5071 89
+ 2978 5066
= 695 5073
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
imp 5072 5078
imp 5079 89
= 3367 2988
imp 5081 89
all 5082
imp 5083 89
+ 2993 986
= 517 5085
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 5084 5090
imp 5091 89
= 3305 3005
imp 5093 89
all 5094
imp 5095 89
+ 3010 979
= 132 5097
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
imp 5096 5102
imp 5103 89
imp 5104 89
imp 5092 5105
imp 5106 89
imp 5107 89
imp 5080 5108
imp 5109 89
imp 5110 89
imp 384 5111
imp 5112 89
imp 5113 89
imp 5065 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
+ 5066 1
= 5141 2973
imp 5142 89
all 5143
imp 5144 89
+ 2978 942
= 695 5146
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
imp 5145 5151
imp 5152 89
imp 5153 3594
imp 5154 89
imp 5155 89
imp 384 5156
imp 5157 89
imp 5158 89
imp 5065 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
= 3291 2988
imp 5186 89
all 5187
imp 5188 89
+ 2993 3289
= 517 5190
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
imp 5189 5195
imp 5196 89
imp 5197 3110
imp 5198 89
imp 5199 89
imp 5080 5200
imp 5201 89
imp 5202 89
imp 384 5203
imp 5204 89
imp 5205 89
imp 5065 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 2746 5232
imp 2062 5233
imp 5185 5234
imp 5140 5235
imp 2126 2595
all 5237
all 5238
all 5239
all 5240
s 1955
+ 5242 1
= 5243 2973
imp 5244 89
all 5245
imp 5246 89
+ 2978 1955
= 695 5248
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
imp 5247 5253
imp 5254 89
= 5141 2988
imp 5256 89
all 5257
imp 5258 89
+ 2993 942
= 517 5260
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
imp 5259 5265
imp 5266 89
imp 5267 3331
imp 5268 89
imp 5269 89
imp 5255 5270
imp 5271 89
imp 5272 89
imp 384 5273
imp 5274 89
imp 5275 89
imp 5241 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
+ 1955 1
= 5303 2973
imp 5304 89
all 5305
imp 5306 89
+ 2978 949
= 695 5308
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
imp 5307 5313
imp 5314 89
imp 5315 3394
imp 5316 89
imp 5317 89
imp 384 5318
imp 5319 89
imp 5320 89
imp 5241 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
= 5068 2988
imp 5348 89
all 5349
imp 5350 89
+ 2993 5066
= 517 5352
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
imp 5351 5357
imp 5358 89
imp 5359 3110
imp 5360 89
imp 5361 89
imp 5255 5362
imp 5363 89
imp 5364 89
imp 384 5365
imp 5366 89
imp 5367 89
imp 5241 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 2746 5394
imp 2062 5395
imp 5347 5396
imp 5302 5397
all 5398
= 1 813
imp 742 5400
imp 741 5401
imp 5402 2537
imp 5403 89
imp 5404 89
imp 740 5405
imp 5406 89
imp 2512 5407
imp 2500 5408
imp 2488 5409
imp 2126 5410
all 5411
all 5412
all 5413
all 5414
s 1000
s 5416
+ 5417 1
= 5418 2973
imp 5419 89
all 5420
imp 5421 89
+ 2978 5416
= 695 5423
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
imp 5422 5428
imp 5429 89
imp 5430 3334
imp 5431 89
imp 5432 89
imp 384 5433
imp 5434 89
imp 5435 89
imp 5415 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
+ 5416 1
= 5463 2973
imp 5464 89
all 5465
imp 5466 89
+ 2978 1000
= 695 5468
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
imp 5467 5473
imp 5474 89
imp 5475 3394
imp 5476 89
imp 5477 89
imp 384 5478
imp 5479 89
imp 5480 89
imp 5415 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 5430 3443
imp 5508 89
imp 5509 89
imp 384 5510
imp 5511 89
imp 5512 89
imp 5415 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 2746 5539
imp 2062 5540
imp 5507 5541
imp 5462 5542
all 5543
all 5544
imp 1257 2537
imp 5546 89
imp 5547 89
imp 740 5548
imp 5549 89
imp 2512 5550
imp 2500 5551
imp 2488 5552
imp 2126 5553
all 5554
all 5555
all 5556
all 5557
imp 5558 3340
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5558 3400
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5558 3449
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 2746 5636
imp 2062 5637
imp 5610 5638
imp 5584 5639
all 5640
all 5641
all 5642
spec 3483 132 4973
spec 5643 117 5644
spec 5545 17 5645
spec 5399 5 5646
spec 5236 1 5647
mp 3366 5648 4973
mp 3426 5649 4973
mp 2062 5650 4973
mp 2746 5651 4973
intro 5652
intro 5653
gen 5654
gen 5655
gen 5656
gen 5657
gen 5658
mp 4936 4973 5659
mp 3758 4973 4973
mp 3830 4973 4973
mp 4045 4973 4973
mp 4110 4973 4973
mp 4189 4973 4973
mp 4301 4973 4973
mp 4923 5666 4973
intro 5667
mp 4939 5665 5668
intro 5669
mp 4942 5664 5670
intro 5671
mp 4945 5663 5672
intro 5673
mp 4948 5662 5674
intro 5675
mp 4951 5661 5676
intro 5677
mp 4954 5660 5678
intro 5679
mp 4957 5049 5680
intro 5681
mp 4960 5016 5682
intro 5683
mp 4963 5012 5684
intro 5685
mp 4966 5008 5686
intro 5687
mp 4969 4975 5688
intro 5689
mp 4972 4974 5690
intro 5691
intro 5692
mp 2746 5693 4973
intro 5694
mp 2062 5695 4973
intro 5696
imp 4877 3559
imp 5698 89
imp 5699 89
imp 384 5700
imp 5701 89
imp 5702 89
imp 4863 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
= 173 4411
imp 5730 89
all 5731
imp 5732 89
imp 5733 757
imp 5733 89
imp 5735 196
imp 5736 89
imp 5734 5737
imp 5738 89
imp 5729 5739
all 5740
imp 4921 5741
all 5742
s 3832
+ 5744 1
= 5745 2973
imp 5746 89
all 5747
imp 5748 89
+ 2978 3832
= 695 5750
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
imp 5749 5755
imp 5756 89
imp 5757 3113
imp 5758 89
imp 5759 89
imp 384 5760
imp 5761 89
imp 5762 89
imp 4863 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
= 0 4411
imp 5790 89
all 5791
imp 5792 89
imp 5793 757
imp 5793 89
imp 5795 196
imp 5796 89
imp 5794 5797
imp 5798 89
imp 5789 5799
all 5800
ind 4921
imp 4877 3113
imp 5803 89
imp 5804 89
imp 384 5805
imp 5806 89
imp 5807 89
imp 4863 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 5834 757
imp 4863 3851
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
imp 5861 757
all 5862
spec 3880 0 4973
spec 5863 6 5864
spec 5835 1 5865
mp 5789 5866 4973
intro 5867
mp 5794 4973 5868
+ 0 0
= 0 5870
spec 5791 0 4973
= 1 5870
add0 0
law 5874
refl 5870
law 5876
subst 5873 5870 0 5875 5877
mp 5871 5872 5878
intro 5879
mp 5793 4973 5880
intro 5881
dne 5882
intro 5883
mp 5796 5869 5884
intro 5885
intro 5886
gen 5887
mp 5801 5802 5888
s 3290
s 5890
s 5891
+ 5892 1
= 5893 2973
imp 5894 89
all 5895
imp 5896 89
+ 2978 5891
= 695 5898
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
imp 5897 5903
imp 5904 89
imp 5905 3594
imp 5906 89
imp 5907 89
imp 384 5908
imp 5909 89
imp 5910 89
imp 4863 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
+ 5891 1
= 5938 2973
imp 5939 89
all 5940
imp 5941 89
+ 2978 5890
= 695 5943
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
imp 5942 5948
imp 5949 89
imp 5950 3629
imp 5951 89
imp 5952 89
imp 384 5953
imp 5954 89
imp 5955 89
imp 4863 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
imp 5937 5983
imp 5984 89
imp 5985 89
all 5986
imp 5905 3443
imp 5988 89
imp 5989 89
imp 384 5990
imp 5991 89
imp 5992 89
imp 4863 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
s 5067
s 6020
s 6021
+ 6022 1
= 6023 2973
imp 6024 89
all 6025
imp 6026 89
+ 2978 6021
= 695 6028
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
imp 6027 6033
imp 6034 89
imp 5092 3110
imp 6036 89
imp 6037 89
imp 6035 6038
imp 6039 89
imp 6040 89
imp 384 6041
imp 6042 89
imp 6043 89
imp 4863 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
+ 6021 1
= 6071 2973
imp 6072 89
all 6073
imp 6074 89
+ 2978 6020
= 695 6076
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
imp 6075 6081
imp 6082 89
imp 6083 3629
imp 6084 89
imp 6085 89
imp 384 6086
imp 6087 89
imp 6088 89
imp 4863 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
imp 6070 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6019 6121
imp 6035 3559
imp 6123 89
imp 6124 89
imp 384 6125
imp 6126 89
imp 6127 89
imp 4863 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
s 5242
s 6155
s 6156
+ 6157 1
= 6158 2973
imp 6159 89
all 6160
imp 6161 89
+ 2978 6156
= 695 6163
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
imp 6162 6168
imp 6169 89
imp 6170 3594
imp 6171 89
imp 6172 89
imp 384 6173
imp 6174 89
imp 6175 89
imp 4863 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
+ 6156 1
= 6203 2973
imp 6204 89
all 6205
imp 6206 89
+ 2978 6155
= 695 6208
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
imp 6207 6213
imp 6214 89
imp 6215 3629
imp 6216 89
imp 6217 89
imp 384 6218
imp 6219 89
imp 6220 89
imp 4863 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
imp 6202 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6154 6253
all 6254
imp 4863 3565
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 4863 3600
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 4863 3635
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
imp 6307 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6281 6339
all 6340
all 6341
s 2770
spec 3671 0 4973
spec 6342 6343 6344
spec 6255 5 6345
spec 6122 1 6346
mp 5729 6347 4973
= 288 4411
imp 6349 89
all 6350
imp 6351 89
= 5 51
imp 6352 6353
imp 6352 89
imp 6355 742
imp 6356 89
imp 6354 6357
imp 6358 89
= 117 4411
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
imp 3097 3331
imp 6365 89
imp 6366 89
imp 5950 6367
imp 6368 89
imp 6369 89
imp 384 6370
imp 6371 89
imp 6372 89
imp 4863 6373
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 6083 3113
imp 6400 89
imp 6401 89
imp 384 6402
imp 6403 89
imp 6404 89
imp 4863 6405
imp 6406 89
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
imp 6431 757
spec 5863 117 5864
spec 6432 5 6433
imp 3001 5105
imp 6435 89
imp 6436 89
imp 6083 6437
imp 6438 89
imp 6439 89
imp 384 6440
imp 6441 89
imp 6442 89
imp 4863 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
imp 6363 757
imp 6364 196
imp 6471 89
imp 6470 6472
= 132 4411
imp 6474 89
all 6475
imp 6476 89
imp 6477 757
imp 6477 89
imp 6479 196
imp 6480 89
imp 6478 6481
imp 6482 89
imp 6070 6483
spec 6484 1 4973
mp 5937 6485 4973
mp 6471 4973 4973
intro 6487
intro 6488
mp 6473 6486 6489
intro 6490
dne 6491
mp 6364 6492 4973
subst 6469 1 0 6493 4973
mp 6399 6434 6494
intro 6495
mp 6354 4973 6496
= 117 4839
imp 6498 89
all 6499
imp 6500 89
imp 6364 6501
imp 6501 6364
imp 6503 89
imp 6502 6504
spec 4848 17 4973
mp 6502 4973 4973
intro 6507
intro 6508
mp 6505 6506 6509
intro 6510
dne 6511
mp 6364 6512 4973
= 566 4411
imp 6514 89
all 6515
imp 6516 89
+ 198 198
= 288 6518
spec 6515 198 4973
= 566 1
s 4839
s 4825
= 6523 1
+ 51 4411
+ 51 6525
+ 6 6
= 1 6527
= 6527 1
+ 221 221
+ 51 5
+ 6531 6531
= 6532 1
+ 1 221
+ 51 6534
+ 5 6531
+ 51 6536
= 6537 221
+ 5 221
+ 51 8
= 6539 6540
spec 34 1 4973
spec 33 51 6542
spec 6541 1 6543
refl 6535
law 6545
subst 6538 6534 6525 6544 6546
+ 6531 1
= 6548 6540
all 6549
spec 23 51 4973
spec 6550 1 6551
spec 6549 221 6552
subst 6533 6535 6526 6547 6553
+ 221 198
+ 6531 6
= 6556 6548
= 6 1
+ 1 51
spec 15 1 4973
spec 14 51 6560
+ 5 51
= 1 6562
= 6562 1
+ 1 0
s 6565
+ 5 0
s 6567
= 6568 198
add0 1
law 6570
refl 6566
law 6572
subst 6569 6565 1 6571 6573
addS 1 0
law 6575
subst 6564 6566 198 6574 6576
refl 6559
law 6578
subst 6563 6559 198 6577 6579
subst 6558 6559 221 6561 6580
refl 6555
law 6582
subst 6557 198 221 6581 6583
+ 1 6
= 6527 6585
refl 6518
law 6587
subst 6586 198 221 6581 6588
subst 6529 6555 6530 6584 6589
subst 6529 6530 6526 6554 6590
subst 6528 6518 6526 6591 6588
+ 6525 51
+ 5 5
+ 51 6594
+ 6595 51
= 6596 1
+ 4411 51
+ 51 6598
+ 6594 51
+ 51 6600
= 6601 221
= 6600 1
+ 1 6559
+ 5 6562
= 6605 8
refl 6604
law 6607
subst 6606 6559 221 6561 6608
+ 6594 1
+ 5 8
= 6610 6611
spec 23 1 4973
spec 22 1 6613
spec 6612 51 6614
subst 6603 6604 6534 6609 6615
subst 6603 6534 6525 6544 6616
refl 6599
law 6618
subst 6602 6598 6525 6617 6619
+ 6595 1
+ 51 6610
= 6621 6622
spec 6550 4411 6551
spec 6623 51 6624
subst 6597 6599 6526 6620 6625
s 6525
= 1 6596
+ 6525 0
s 6629
+ 6595 0
s 6631
= 6632 198
add0 6525
law 6634
refl 6630
law 6636
subst 6633 6629 6525 6635 6637
addS 6525 0
law 6639
subst 6597 6630 6627 6638 6640
refl 6593
law 6642
subst 6628 6593 6627 6641 6643
= 6523 198
= 4825 1
= 4825 6559
= 4824 1
+ 51 51
* 6649 1
* 6649 5
= 6651 1
+ 55 55
+ 2748 2748
= 6654 1
+ 1 55
+ 5 2748
= 6657 8
spec 56 1 4973
refl 6656
law 6660
subst 6658 55 1 6659 6661
+ 1 2748
= 6654 6663
refl 6653
law 6665
subst 6664 55 1 6659 6666
subst 6655 6656 4411 6662 6667
= 6650 6653
* 6531 1
+ 55 59
= 6670 6671
all 6672
spec 80 51 4973
spec 6673 51 6674
spec 6669 1 6675
subst 6652 6653 4411 6668 6676
= 4824 64
= 1 6649
= 6649 1
+ 51 0
s 6681
= 6682 198
add0 51
law 6684
refl 6682
law 6686
subst 6683 6681 51 6685 6687
addS 51 0
law 6689
subst 6680 6682 747 6688 6690
refl 6649
law 6692
subst 6679 6649 747 6691 6693
refl 4394
law 6695
subst 6678 747 6649 6694 6696
subst 6648 6650 4411 6677 6697
refl 4839
law 6699
subst 6647 4394 4411 6698 6700
subst 6646 6598 6525 6617 6701
refl 6522
law 6703
subst 6645 4839 6525 6702 6704
subst 6524 6627 6593 6644 6705
subst 6524 6593 6526 6626 6706
subst 6524 6526 6518 6592 6707
= 566 198
refl 288
law 6710
subst 6709 117 4839 4973 6711
subst 6521 6522 6518 6708 6712
mp 6519 6520 6713
intro 6714
mp 6517 4973 6715
intro 6716
gen 6717
mp 6500 6513 6718
intro 6719
dne 6720
mp 6352 4973 6721
intro 6722
dne 6723
intro 6724
mp 6356 6497 6725
intro 6726
mp 6359 4973 6727
intro 6728
imp 6517 89
= 566 4839
imp 6731 89
all 6732
imp 6733 89
imp 6730 6734
imp 6734 6730
imp 6736 89
imp 6735 6737
spec 4848 288 4973
mp 6736 4973 4973
intro 6740
intro 6741
mp 6738 6739 6742
intro 6743
dne 6744
= 288 4839
spec 6732 1 4973
s 4411
s 6594
= 6749 1
= 1 4825
subst 6751 4839 6525 6702 6700
= 1 6600
+ 4411 0
s 6754
+ 6594 0
s 6756
= 6757 198
add0 4411
law 6759
refl 6755
law 6761
subst 6758 6754 4411 6760 6762
addS 4411 0
law 6764
subst 6603 6755 6748 6763 6765
refl 6598
law 6767
subst 6753 6598 6748 6766 6768
subst 6750 6598 6525 6617 6769
subst 6750 6525 4839 6752 6770
subst 6709 117 4411 4973 6711
subst 6521 6748 4839 6771 6772
mp 6746 6747 6773
intro 6774
mp 6734 6745 6775
mp 6730 4973 6776
intro 6777
gen 6778
mp 6362 4973 6779
intro 6780
dne 6781
mp 6352 6782 4973
intro 6783
dne 6784
intro 6785
mp 6354 4973 6786
imp 4070 3331
imp 6788 89
imp 6789 89
imp 5950 6790
imp 6791 89
imp 6792 89
imp 384 6793
imp 6794 89
imp 6795 89
imp 4863 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
imp 6083 4073
imp 6823 89
imp 6824 89
imp 384 6825
imp 6826 89
imp 6827 89
imp 4863 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 6854 196
imp 4863 4079
imp 6856 89
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 6881 196
all 6882
spec 4109 0 4973
spec 6883 288 6884
spec 6855 5 6885
mp 6470 4973 4973
intro 6887
intro 6888
mp 6473 6486 6889
intro 6890
dne 6891
mp 6363 6892 4973
subst 6469 1 51 6893 4973
mp 6822 6886 6894
intro 6895
mp 6356 6787 6896
intro 6897
mp 6359 4973 6898
intro 6899
mp 6364 6729 6900
intro 6901
dne 6902
intro 6903
mp 5982 4973 4973
intro 6905
intro 6906
mp 5984 4973 6907
intro 6908
dne 6909
mp 5982 6904 6910
intro 6911
mp 5937 4973 4973
intro 6913
intro 6914
mp 5984 4973 6915
intro 6916
dne 6917
mp 5937 6912 6918
intro 6919
mp 5985 6920 4973
mp 6359 4973 6921
intro 6922
gen 6923
mp 5987 6348 6924
intro 6925
dne 6926
intro 6927
gen 6928
intro 6929
gen 6930
mp 5743 5889 6931
gen 6932
mp 4923 5697 6933
intro 6934
imp 4384 196
+ 4824 1
= 6937 17
imp 6938 89
imp 4393 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 4389 6944
imp 6945 89
imp 6936 6946
imp 6947 89
imp 6948 89
all 6949
spec 4345 1 4973
spec 4344 747 6951
= 17 4839
imp 6953 89
all 6954
imp 6955 89
imp 4384 4106
= 4395 117
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
imp 4393 6962
imp 6963 89
imp 4389 6964
imp 6965 89
imp 6957 6966
imp 6967 89
imp 6968 89
all 6969
imp 4799 89
all 6971
imp 6972 89
spec 4382 5 4973
spec 6973 747 6974
= 17 4825
spec 6499 5 4973
* 747 17
+ 6978 51
= 1 6979
= 6979 1
imp 4384 742
+ 6978 1
= 6983 117
imp 6984 89
imp 4393 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
imp 4389 6990
imp 6991 89
imp 6982 6992
imp 6993 89
imp 4384 738
* 747 117
+ 6996 1
= 6997 132
imp 6998 89
imp 4393 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
imp 4389 7004
imp 7005 89
imp 6995 7006
imp 7007 89
imp 4384 4347
= 4395 132
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
imp 4393 7014
imp 7015 89
imp 4389 7016
imp 7017 89
imp 7009 7018
imp 7019 89
imp 7020 6984
imp 7008 7021
= 6983 369
imp 7023 89
imp 4393 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
imp 4389 7029
imp 7030 89
imp 6982 7031
imp 7032 89
= 1 132
imp 4384 7034
= 4395 369
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
imp 4393 7040
imp 7041 89
imp 4389 7042
imp 7043 89
imp 7035 7044
imp 7045 89
= 6937 132
imp 7046 7047
imp 7033 7048
all 7049
= 4321 517
imp 7051 89
imp 4320 7052
imp 7053 89
imp 7054 89
all 7055
imp 7056 89
imp 498 7057
imp 7058 89
imp 4316 7059
imp 7060 89
= 1 369
imp 738 7062
= 4349 517
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
imp 428 7068
imp 7069 89
imp 498 7070
imp 7071 89
imp 7063 7072
imp 7073 89
= 4302 369
imp 7074 7075
imp 7061 7076
all 7077
all 7078
spec 4533 17 4973
spec 7079 747 7080
spec 7050 5 7081
spec 7022 1 7082
mp 6994 7083 4973
mp 6968 7084 4973
= 6979 6983
imp 7020 757
all 7087
imp 6364 7088
imp 7088 6364
imp 7090 89
imp 7089 7091
spec 4822 17 4973
mp 7089 4973 4973
intro 7094
intro 7095
mp 7092 7093 7096
intro 7097
dne 7098
mp 6364 7099 4973
spec 7087 1 7100
mp 6968 7101 4973
refl 1
law 7103
subst 3511 1 51 7102 7104
refl 4825
law 7106
subst 7086 51 1 7105 7107
subst 6981 6937 17 7085 7108
subst 6980 4825 17 7109 7107
mp 6976 6977 7110
intro 7111
mp 6501 4973 7112
intro 7113
gen 7114
mp 6970 6975 7115
intro 7116
dne 7117
mp 6956 4973 7118
intro 7119
gen 7120
mp 6950 6952 7121
intro 7122
dne 7123
intro 7124
mp 4844 4973 7125
refl 5
law 7127
subst 4106 5 4839 4973 7128
spec 4837 1 4973
subst 4815 4839 5 7129 7130
mp 4915 4973 7131
intro 7132
gen 7133
mp 4842 4973 7134
intro 7135
dne 7136
intro 7137
mp 4845 7126 7138
intro 7139
gen 7140
mp 4849 6935 7141
intro 7142
spec 4831 1 4973
imp 4836 4830
imp 4830 4836
imp 7146 89
imp 7145 7147
spec 4424 4839 4973
mp 7145 4973 4973
intro 7150
intro 7151
mp 7148 7149 7152
intro 7153
dne 7154
mp 4836 7155 4973
mp 4830 7144 7156
intro 7157
gen 7158
mp 4838 7143 7159
intro 7160
= 4394 6979
imp 7162 89
spec 4828 5 4973
spec 7163 1 7164
mp 4826 7165 4973
mp 89 4973 7166
intro 7167
gen 7168
mp 4828 4973 7169
intro 7170
dne 7171
intro 7172
gen 7173
mp 4832 7161 7174
intro 7175
imp 209 89
s 6979
+ 7178 1
= 7179 6979
imp 7180 89
all 7181
imp 7182 89
spec 186 4825 4973
+ 6979 1
= 7185 6979
imp 7186 89
all 7187
imp 7188 89
+ 6996 51
s 7190
+ 7191 1
= 7192 7190
imp 7193 89
all 7194
imp 7195 89
+ 7190 1
= 7197 5
imp 7198 89
all 7199
imp 7200 89
= 7192 5
imp 7202 89
all 7203
imp 7204 89
imp 7201 7205
imp 7196 7206
* 747 132
+ 7208 51
s 7209
+ 7210 1
= 7211 17
imp 7212 89
all 7213
imp 7214 89
= 7211 5
imp 7216 89
all 7217
imp 7218 89
imp 113 7219
imp 7215 7220
all 7221
spec 130 6523 4973
spec 7222 4825 7223
spec 7207 4825 7224
* 747 173
+ 7226 1
= 7227 6979
imp 7228 89
all 7229
imp 7230 89
= 7179 7226
imp 7232 89
all 7233
imp 7234 89
* 747 288
= 7192 7236
imp 7237 89
all 7238
imp 7239 89
+ 7236 1
= 7241 5
imp 7242 89
all 7243
imp 7244 89
imp 7245 7205
imp 7240 7246
* 747 6
spec 7222 7248 7223
spec 7247 4825 7249
= 6523 7248
= 7178 1
imp 7252 7205
spec 115 6523 4973
spec 7253 7248 7254
+ 51 6595
= 1 7226
= 7226 1
* 6649 6531
+ 51 17
* 6649 7260
= 7261 1
+ 7260 7260
= 7263 1
+ 17 7260
+ 51 7265
= 7266 221
+ 17 221
+ 51 25
= 7268 7269
+ 117 8
+ 5 118
= 7271 7272
all 7273
spec 34 5 4973
spec 7274 51 7275
spec 7270 5 7276
refl 6537
law 7278
subst 7267 6536 6595 7277 7279
+ 7260 1
= 7281 7269
spec 6550 5 6551
spec 7282 6531 7283
subst 7264 6537 7256 7280 7284
* 51 6531
+ 7286 7286
* 51 7260
+ 7288 7288
= 7289 1
+ 6531 7286
+ 7260 7288
= 7292 7281
= 7288 1
* 51 51
+ 7295 2748
* 51 17
+ 7295 7297
= 7298 1
+ 51 2748
+ 51 7297
= 7301 221
spec 56 5 4973
refl 7300
law 7304
subst 7302 2748 5 7303 7305
+ 1 7297
= 7298 7307
spec 56 51 4973
refl 7296
law 7310
subst 7308 7295 51 7309 7311
subst 7299 7300 6531 7306 7312
* 51 221
+ 7295 55
= 7314 7315
* 51 8
+ 2748 55
= 7317 7318
all 7319
spec 74 51 4973
spec 7320 51 7321
spec 7316 5 7322
subst 7294 7296 6531 7313 7323
refl 7291
law 7325
subst 7293 7286 6531 7324 7326
+ 1 7288
= 7289 7328
refl 7287
law 7330
subst 7329 7286 6531 7324 7331
subst 7290 7291 6532 7327 7332
spec 6669 6531 6675
subst 7262 7287 6532 7333 7334
subst 7262 6532 7256 7285 7335
* 6649 6
* 6649 173
= 7338 6650
= 173 1
= 25 42
spec 15 5 4973
spec 7341 51 7342
+ 17 51
= 1 7344
= 7344 1
+ 17 0
s 7347
= 7348 198
add0 5
law 7350
refl 6568
law 7352
subst 7349 6567 5 7351 7353
addS 5 0
law 7355
subst 7346 6568 6 7354 7356
refl 6562
law 7358
subst 7345 6562 6 7357 7359
subst 7340 6562 6531 7343 7360
refl 7337
law 7362
subst 7339 6 6531 7361 7363
* 1 173
= 7226 7365
refl 7248
law 7367
subst 7366 747 6649 6694 7368
subst 7258 7337 7259 7364 7369
subst 7258 7259 7256 7336 7370
subst 7257 7248 7256 7371 7368
+ 17 17
+ 51 7373
+ 7374 51
= 7375 1
+ 7373 51
+ 51 7377
= 7378 221
= 7377 1
+ 17 7344
= 7381 25
refl 6605
law 7383
subst 7382 6562 6531 7343 7384
+ 7373 1
+ 17 25
= 7386 7387
= 164 7271
all 7389
spec 23 5 4973
spec 7390 5 7391
spec 7388 51 7392
subst 7380 6605 6536 7385 7393
subst 7380 6536 6595 7277 7394
refl 6601
law 7396
subst 7379 6600 6595 7395 7397
+ 7374 1
+ 51 7386
= 7399 7400
spec 6550 6594 6551
spec 7401 51 7402
subst 7376 6601 7256 7398 7403
s 6595
= 1 7375
+ 7374 0
s 7407
= 7408 198
add0 6595
law 7410
refl 6632
law 7412
subst 7409 6631 6595 7411 7413
addS 6595 0
law 7415
subst 7376 6632 7405 7414 7416
refl 6596
law 7418
subst 7406 6596 7405 7417 7419
= 7178 198
= 6979 6559
= 6978 1
* 6649 17
= 7424 1
+ 7297 7297
= 7426 1
+ 17 7297
= 7428 25
refl 6657
law 7430
subst 7429 2748 5 7303 7431
= 7426 7307
refl 6654
law 7434
subst 7433 2748 5 7303 7435
subst 7427 6657 6594 7432 7436
spec 6669 5 6675
subst 7425 6654 6594 7437 7438
* 1 17
= 6978 7440
refl 4824
law 7442
subst 7441 747 6649 6694 7443
subst 7423 6651 6594 7439 7444
subst 7422 4824 6594 7445 7107
subst 6981 6600 6595 7395 7446
refl 6523
law 7448
subst 7421 4825 6595 7447 7449
subst 7252 7405 6596 7420 7450
subst 7252 6596 7256 7404 7451
subst 7252 7256 7248 7372 7452
mp 7251 7255 7453
mp 7235 7250 7454
= 6937 6979
imp 7456 89
all 7457
imp 7458 89
= 7227 4824
imp 7460 89
all 7461
imp 7462 89
= 7241 6978
imp 7464 89
all 7465
imp 7466 89
= 6983 5
imp 7468 89
all 7469
imp 7470 89
imp 7471 7245
imp 7467 7472
* 747 566
+ 7474 1
= 7475 17
imp 7476 89
all 7477
imp 7478 89
= 7475 5
imp 7480 89
all 7481
imp 7482 89
imp 113 7483
imp 7479 7484
all 7485
spec 130 7248 4973
spec 7486 4394 7487
spec 7473 4825 7488
= 2747 747
imp 7490 89
all 7491
imp 7492 89
= 670 5
imp 7494 89
all 7495
imp 7496 89
= 7241 4824
imp 7498 89
all 7499
imp 7500 89
imp 7497 7501
imp 7493 7502
= 6983 4824
imp 7504 89
all 7505
imp 7506 89
imp 113 7507
imp 7493 7508
all 7509
= 2747 117
imp 7511 89
all 7512
imp 7513 89
= 6983 153
imp 7515 89
all 7516
imp 7517 89
imp 113 7518
imp 7514 7519
all 7520
all 7521
spec 162 747 4973
spec 7522 747 7523
spec 7510 6 7524
spec 7503 1 7525
spec 97 747 4973
mp 7493 7526 7527
spec 564 1 4973
spec 563 5 7529
mp 7177 7530 4973
mp 191 7528 7531
mp 7463 7489 7532
imp 6648 7471
spec 115 4394 4973
spec 7534 4825 7535
mp 4826 7536 4973
mp 7459 7533 7537
mp 7231 7455 7538
mp 7183 7225 7539
spec 97 4825 4973
mp 7189 7540 7541
mp 7183 7184 7542
mp 89 4973 7543
intro 7544
s 6978
+ 7546 1
= 7547 6978
imp 7548 89
all 7549
imp 7550 89
spec 186 4824 4973
= 6983 6978
imp 7553 89
all 7554
imp 7555 89
s 6996
+ 7557 1
= 7558 6996
imp 7559 89
all 7560
imp 7561 89
= 6997 5
imp 7563 89
all 7564
imp 7565 89
= 7558 5
imp 7567 89
all 7568
imp 7569 89
imp 7566 7570
imp 7562 7571
s 7208
+ 7573 1
= 7574 17
imp 7575 89
all 7576
imp 7577 89
= 7574 5
imp 7579 89
all 7580
imp 7581 89
imp 113 7582
imp 7578 7583
all 7584
s 4824
spec 130 7586 4973
spec 7585 4824 7587
spec 7572 4824 7588
= 6937 6978
imp 7590 89
all 7591
imp 7592 89
= 7547 4824
imp 7594 89
all 7595
imp 7596 89
= 7558 6978
imp 7598 89
all 7599
imp 7600 89
imp 7471 7570
imp 7601 7602
spec 7585 4394 7587
spec 7603 4824 7604
= 7586 4394
= 7546 1
imp 7607 7570
spec 115 7586 4973
spec 7608 4394 7609
= 1 4824
subst 7611 4394 4825 4973 6696
subst 6980 4825 6595 7447 7107
= 1 7377
+ 7373 0
s 7615
= 7616 198
add0 6594
law 7618
refl 6757
law 7620
subst 7617 6756 6594 7619 7621
addS 6594 0
law 7623
subst 7380 6757 6749 7622 7624
refl 6600
law 7626
subst 7614 6600 6749 7625 7627
= 7546 198
refl 7586
law 7630
subst 7629 4824 6594 7445 7631
subst 7607 6749 6600 7628 7632
subst 7607 6600 6595 7395 7633
subst 7607 6595 4825 7613 7634
subst 7607 4825 4394 7612 7635
mp 7606 7610 7636
mp 7597 7605 7637
spec 7510 1 7524
spec 7509 5 7639
mp 7493 7640 7527
mp 209 7641 4973
mp 7593 7638 7642
mp 7551 7589 7643
spec 97 4824 4973
mp 7556 7644 7645
mp 7551 7552 7646
mp 89 4973 7647
intro 7648
mp 7177 7545 7649
intro 7650
dne 7651
intro 7652
gen 7653
gen 7654
mp 4829 7176 7655
intro 7656
imp 6968 4407
spec 4409 5 4973
spec 7658 1 7659
mp 4406 7660 4973
= 4394 17
imp 7662 89
all 7663
imp 7664 89
imp 4913 7665
imp 7665 4913
imp 7667 89
imp 7666 7668
spec 4424 5 4973
mp 7667 4973 4973
intro 7671
intro 7672
mp 7669 7670 7673
intro 7674
dne 7675
imp 196 7665
imp 7665 196
imp 7678 89
imp 7677 7679
= 4394 117
imp 7681 89
all 7682
imp 7683 89
imp 196 7684
imp 7684 196
imp 7686 89
imp 7685 7687
imp 7688 89
imp 6968 7689
= 70 132
imp 7691 89
all 7692
imp 7693 89
imp 196 7694
imp 7694 196
imp 7696 89
imp 7695 7697
imp 7698 89
imp 4799 7699
all 7700
spec 4777 5 4973
spec 7701 747 7702
spec 7690 1 7703
mp 4406 7704 4973
mp 7677 4973 4973
intro 7706
intro 7707
mp 7680 7705 7708
intro 7709
dne 7710
mp 196 7711 4973
mp 7665 7676 7712
mp 4913 4973 7713
intro 7714
mp 197 7661 7715
intro 7716
gen 7717
intro 7718
mp 4818 4973 7719
imp 4406 89
all 7721
spec 4382 1 4973
spec 4381 747 7723
= 0 51
= 221 51
imp 7726 89
all 7727
imp 7728 89
= 0 1
imp 7730 89
imp 234 7731
spec 194 0 4973
spec 7732 51 7733
spec 225 0 4973
mp 7729 7734 7735
imp 6968 757
spec 7737 1 4973
mp 4406 7738 4973
imp 6968 196
all 7740
imp 4913 7741
imp 7741 4913
imp 7743 89
imp 7742 7744
spec 4813 5 4973
mp 7742 4973 4973
intro 7747
intro 7748
mp 7745 7746 7749
intro 7750
dne 7751
mp 4913 7752 4973
spec 7740 1 7753
mp 4406 7754 4973
subst 3511 1 0 7755 7104
subst 7730 1 51 7739 7756
mp 7725 7736 7757
mp 89 4973 7758
intro 7759
gen 7760
mp 7722 7724 7761
intro 7762
dne 7763
intro 7764
intro 7765
mp 4819 7720 7766
intro 7767
gen 7768
mp 4823 7657 7769
intro 7770
+ 17 4824
+ 0 4394
= 7772 7773
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
+ 117 69
+ 0 70
= 7781 7782
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
imp 4378 196
all 7790
imp 234 7791
imp 7789 7792
spec 4805 1 4973
spec 4804 0 7794
spec 7793 747 7795
imp 4419 7780
spec 4584 747 4973
spec 7797 1 7798
spec 4424 1 4973
mp 4420 4973 4973
intro 7801
intro 7802
mp 4423 7800 7803
intro 7804
dne 7805
mp 4415 7806 4973
mp 4419 7799 7807
mp 7780 7796 7808
= 6649 747
spec 4387 51 4973
refl 747
law 7812
subst 4111 747 6649 6694 7813
mp 7810 7811 7814
intro 7815
mp 4389 7809 7816
intro 7817
mp 4809 4973 7818
mp 4421 4973 4973
intro 7820
intro 7821
mp 4423 7800 7822
intro 7823
dne 7824
imp 7780 4419
spec 4464 747 4973
spec 7826 1 7827
+ 117 4824
= 7829 7773
imp 7830 89
all 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
+ 132 4824
+ 17 4394
= 7837 7838
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
spec 7740 1 4973
mp 4406 7846 4973
+ 117 4394
= 7772 7848
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
= 7829 7838
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
all 7860
imp 7861 89
imp 7862 7855
all 7863
spec 4488 747 4973
spec 7864 1 7865
spec 7863 5 7866
+ 132 4394
= 7772 7868
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
imp 6968 7875
+ 369 243
= 4450 7877
imp 7878 89
all 7879
imp 7880 89
imp 7881 89
all 7882
imp 7883 89
imp 4799 7884
all 7885
spec 4545 5 4973
spec 7886 747 7887
spec 7876 1 7888
mp 4406 7889 4973
mp 7855 7867 7890
subst 7845 1 0 7847 7891
mp 7836 4973 7892
intro 7893
gen 7894
mp 7722 7724 7895
intro 7896
dne 7897
mp 7780 7828 7898
mp 4419 7825 7899
intro 7900
mp 4810 7819 7901
intro 7902
gen 7903
mp 4814 7771 7904
intro 7905
imp 4320 109
imp 2370 7907
imp 4637 7908
all 7909
spec 4627 5 4973
spec 7910 1 7911
spec 4625 17 7912
+ 369 153
= 7914 4535
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
+ 517 4468
= 4467 7922
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
all 7927
imp 7928 89
+ 517 4466
= 7930 4469
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
imp 7937 4476
imp 7929 7938
+ 132 4710
+ 117 4712
= 7940 7941
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
all 7946
imp 7947 89
+ 117 4710
+ 17 4712
= 7949 7950
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
= 7940 7950
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 7957 7964
imp 7948 7965
all 7966
all 7967
spec 4649 5 4973
spec 7968 1 7969
spec 4647 117 7970
spec 7939 17 7971
imp 738 7034
= 4349 369
imp 7974 89
all 7975
imp 7976 89
imp 7977 89
imp 428 7978
imp 7979 89
imp 498 7980
imp 7981 89
imp 7973 7982
imp 7983 89
= 4477 7922
imp 7985 89
all 7986
imp 7987 89
imp 7988 89
all 7989
imp 7990 89
imp 7984 7991
imp 742 7062
= 4367 517
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
imp 384 7998
imp 7999 89
imp 230 8000
imp 8001 89
imp 7993 8002
imp 8003 89
+ 524 243
= 4450 8005
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
all 8010
imp 8011 89
imp 8004 8012
all 8013
spec 4545 117 4973
spec 8014 5 8015
spec 7992 1 8016
mp 4799 8017 4973
mp 7884 7972 8018
mp 7921 8019 4973
mp 4542 7913 8020
mp 4796 4973 4973
intro 8022
intro 8023
mp 4798 4973 8024
intro 8025
dne 8026
= 221 288
imp 8028 89
all 8029
imp 8030 89
= 221 566
imp 8032 89
all 8033
imp 8034 89
= 567 5
imp 8036 89
all 8037
imp 8038 89
imp 8039 234
imp 8035 8040
imp 113 234
imp 230 8042
all 8043
spec 130 51 4973
spec 8044 173 8045
spec 8041 5 8046
= 2 117
imp 8048 89
all 8049
imp 8050 89
imp 102 225
spec 180 0 4973
spec 8052 17 8053
spec 102 17 4973
mp 8051 8054 8055
mp 8031 8047 8056
mp 2118 8057 4973
mp 230 8027 8058
mp 384 4973 4973
intro 8060
intro 8061
mp 4794 8059 8062
intro 8063
dne 8064
mp 384 8021 8065
mp 2118 8066 4973
intro 8067
gen 8068
intro 8069
intro 8070
gen 8071
gen 8072
gen 8073
mp 4806 7906 8074
intro 8075
+ 132 153
= 8077 4451
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
+ 0 4468
= 4477 8085
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
imp 8092 4439
spec 4464 5 4973
spec 8093 17 8094
+ 369 4466
= 8096 4469
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
+ 17 4552
= 8104 4565
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
imp 4637 8111
all 8112
spec 4488 5 4973
spec 8113 1 8114
spec 4486 17 8115
+ 369 4468
= 4477 8117
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
all 8122
imp 8123 89
imp 4360 8124
imp 742 7034
= 4367 369
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
imp 384 8131
imp 8132 89
imp 230 8133
imp 8134 89
imp 8126 8135
imp 8136 89
+ 517 243
= 4450 8138
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
imp 8137 8145
all 8146
spec 4545 17 4973
spec 8147 5 8148
spec 8125 1 8149
mp 4378 8150 4973
mp 4542 8116 8151
subst 8103 1 0 4973 8152
mp 8084 8095 8153
intro 8154
mp 4770 4973 8155
imp 738 196
= 4349 0
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
imp 428 8162
imp 8163 89
imp 498 8164
imp 8165 89
imp 8157 8166
imp 8167 89
imp 8168 89
all 8169
imp 4762 89
all 8171
imp 8172 89
spec 4382 0 4973
spec 8173 5 8174
= 117 0
imp 8176 196
+ 4468 5
= 8178 0
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
imp 4320 8183
imp 8184 89
imp 364 8185
imp 8186 89
imp 8177 8187
imp 8188 89
imp 8189 196
spec 4764 17 4973
spec 8190 1 8191
mp 8168 8192 4973
= 8096 8085
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 8200 109
imp 109 8200
imp 8202 89
imp 8201 8203
= 17 132
imp 8176 8205
= 670 132
imp 8207 89
all 8208
imp 8209 89
+ 4468 117
= 8211 369
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
imp 8210 8216
imp 8217 89
imp 364 8218
imp 8219 89
imp 8206 8220
imp 8221 89
+ 517 4552
+ 0 4555
= 8223 8224
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
imp 8231 4510
imp 4510 8231
imp 8233 89
imp 8232 8234
imp 8235 89
imp 8189 8236
imp 8222 8237
= 5 369
imp 4678 8239
= 4685 517
imp 8241 89
all 8242
imp 8243 89
imp 8244 89
imp 516 8245
imp 8246 89
imp 4684 8247
imp 8248 89
imp 8240 8249
imp 8250 89
imp 4678 196
= 4698 0
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
imp 4503 8257
imp 8258 89
imp 4684 8259
imp 8260 89
imp 8252 8261
imp 8262 89
+ 524 4710
+ 0 4712
= 8264 8265
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
imp 8272 109
imp 109 8272
imp 8274 89
imp 8273 8275
imp 8276 89
imp 8263 8277
imp 8251 8278
all 8279
= 369 0
= 5 517
imp 8281 8282
= 221 517
imp 8284 89
all 8285
imp 8286 89
+ 4712 17
= 8288 524
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
imp 688 8293
imp 8294 89
imp 8287 8295
imp 8296 89
imp 8283 8297
imp 8298 89
imp 8281 4106
= 7 517
imp 8301 89
all 8302
imp 8303 89
+ 4712 5
= 8305 117
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
imp 8304 8310
imp 8311 89
imp 8287 8312
imp 8313 89
imp 8300 8314
imp 8315 89
* 524 5
+ 695 8317
* 524 1
+ 132 8319
= 8318 8320
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
all 8325
imp 8326 89
imp 8327 109
imp 109 8327
imp 8329 89
imp 8328 8330
imp 8331 89
imp 8316 8332
imp 8299 8333
all 8334
all 8335
= 517 0
imp 8337 4679
= 221 524
imp 8339 89
all 8340
imp 8341 89
+ 8319 17
= 8343 132
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
imp 924 8348
imp 8349 89
imp 8342 8350
imp 8351 89
imp 8338 8352
imp 8353 89
imp 8337 4106
= 7 524
imp 8356 89
all 8357
imp 8358 89
+ 8319 5
= 8360 117
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
imp 8359 8365
imp 8366 89
imp 8342 8367
imp 8368 89
imp 8355 8369
imp 8370 89
* 695 5
+ 369 8372
* 695 1
+ 132 8374
= 8373 8375
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
imp 8382 109
imp 109 8382
imp 8384 89
imp 8383 8385
imp 8386 89
imp 8371 8387
imp 8354 8388
all 8389
all 8390
all 8391
spec 4731 17 4973
spec 8392 117 8393
spec 8336 0 8394
spec 8280 5 8395
spec 8238 1 8396
mp 4745 8397 4973
mp 8168 8398 4973
mp 8201 4973 4973
intro 8400
intro 8401
mp 8204 8399 8402
intro 8403
dne 8404
= 243 132
imp 8406 89
all 8407
imp 8408 89
= 4468 5
imp 8410 89
all 8411
imp 8412 89
= 8104 8224
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
all 8418
imp 8419 89
imp 8413 8420
spec 4584 17 4973
spec 8421 117 8422
mp 8409 8423 4973
mp 8200 8405 8424
subst 4510 1 0 8193 8425
mp 742 4973 8426
intro 8427
gen 8428
mp 8170 8175 8429
intro 8430
dne 8431
intro 8432
mp 4771 8156 8433
intro 8434
intro 8435
gen 8436
gen 8437
gen 8438
mp 4778 8076 8439
intro 8440
= 0 0
imp 742 8442
+ 70 0
= 8444 0
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
imp 230 8449
imp 8450 89
imp 230 8451
imp 8452 89
imp 8443 8453
imp 8454 89
= 4734 0
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
imp 2414 8460
imp 8461 89
imp 498 8462
imp 8463 89
imp 4316 8464
imp 8465 89
imp 8168 109
imp 8466 8467
imp 8176 742
+ 4468 17
= 8470 0
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
imp 2370 8475
imp 8476 89
imp 364 8477
imp 8478 89
imp 8469 8479
imp 8480 89
imp 8189 109
imp 8481 8482
all 8483
all 8468
all 8485
spec 4750 0 4973
spec 8486 5 8487
spec 8484 1 8488
spec 8468 0 8489
mp 4762 8490 4973
refl 0
law 8492
intro 8493
mp 8443 4973 8494
mp 230 4973 4973
* 5 0
+ 8497 0
= 8498 0
spec 8446 0 4973
* 17 0
+ 8501 0
= 8502 1
= 8502 6565
mul0 5
law 8505
refl 8498
law 8507
subst 8504 8497 0 8506 8508
subst 8503 5870 0 5875 8509
mp 8499 8500 8510
intro 8511
mp 8448 8496 8512
intro 8513
intro 8514
mp 8452 8495 8515
intro 8516
mp 8455 8491 8517
intro 8518
gen 8519
gen 8520
mp 4765 8441 8521
intro 8522
imp 738 89
imp 8210 4736
imp 8525 89
= 8470 369
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
imp 2370 8531
imp 8532 89
= 117 17
imp 4493 8528
imp 8535 89
imp 8534 89
imp 109 8537
+ 4466 117
= 8539 369
imp 8540 89
imp 2317 8541
imp 8542 89
= 823 517
imp 8544 89
all 8545
imp 8546 89
* 369 17
+ 8548 132
= 8549 517
imp 8550 89
imp 8547 8551
imp 8552 89
+ 4552 1
= 8554 517
imp 8555 89
imp 8304 8556
imp 8557 89
= 132 1
imp 8559 89
imp 37 8560
imp 8561 89
imp 8558 8562
imp 8553 8563
= 855 524
imp 8565 89
all 8566
imp 8567 89
* 517 117
+ 8569 369
= 8570 524
imp 8571 89
imp 8568 8572
imp 8573 89
+ 4710 1
= 8575 524
imp 8576 89
imp 8359 8577
imp 8578 89
= 369 1
imp 8580 89
imp 4509 8581
imp 8582 89
imp 8579 8583
imp 8574 8584
all 8585
= 670 695
imp 8587 89
all 8588
imp 8589 89
* 524 132
+ 8591 17
= 8592 695
imp 8593 89
imp 8590 8594
imp 8595 89
= 7 695
imp 8597 89
all 8598
imp 8599 89
+ 8317 1
= 8601 695
imp 8602 89
imp 8600 8603
imp 8604 89
= 132 5
imp 8606 4511
imp 8607 89
imp 8605 8608
imp 8596 8609
all 8610
all 8611
= 670 762
imp 8613 89
all 8614
imp 8615 89
* 695 117
+ 8617 17
= 8618 762
imp 8619 89
imp 8616 8620
imp 8621 89
+ 8372 1
= 8623 762
imp 8624 89
imp 770 8625
imp 8626 89
imp 8627 4513
imp 8622 8628
all 8629
all 8630
all 8631
= 4495 1023
imp 8633 89
imp 4493 8634
imp 8635 89
= 4504 1023
imp 8637 89
imp 4503 8638
imp 8639 89
imp 8640 4513
imp 8636 8641
all 8642
all 8643
all 8644
all 8645
spec 4520 369 4973
spec 8646 132 8647
spec 8632 5 8648
spec 8612 117 8649
spec 8586 1 8650
spec 8564 17 8651
mp 8543 8652 4973
mp 8536 8653 4973
mp 8534 4973 4973
intro 8655
intro 8656
mp 8538 8654 8657
intro 8658
dne 8659
intro 8660
mp 4493 4973 4973
mp 8527 8662 4973
intro 8663
mp 8536 8661 8664
mp 8534 4973 8665
intro 8666
gen 8667
mp 8529 4973 8668
intro 8669
dne 8670
intro 8671
mp 8530 4973 4973
intro 8673
intro 8674
mp 8532 4973 8675
intro 8676
dne 8677
mp 8530 8672 8678
intro 8679
mp 2370 4973 4973
intro 8681
intro 8682
mp 8532 4973 8683
intro 8684
dne 8685
mp 2370 8680 8686
intro 8687
= 5 132
imp 8176 8689
imp 364 8533
imp 8691 89
imp 8690 8692
mp 8691 4973 4973
intro 8694
intro 8695
mp 8693 4973 8696
intro 8697
dne 8698
= 0 117
imp 8700 89
= 2 132
imp 8702 89
all 8703
imp 8704 89
imp 7731 234
imp 102 8706
spec 215 0 4973
spec 8707 117 8708
spec 102 117 4973
mp 8705 8709 8710
subst 196 0 117 4973 8493
mp 8176 4973 8712
intro 8713
mp 8701 8711 8714
mp 364 8699 8715
mp 8533 8688 8716
intro 8717
mp 8210 4973 4973
mp 4735 8719 4973
intro 8720
mp 8526 8718 8721
mp 37 4973 8722
intro 8723
gen 8724
mp 4737 4973 8725
intro 8726
dne 8727
intro 8728
mp 4738 4973 4973
intro 8730
intro 8731
mp 4740 4973 8732
intro 8733
dne 8734
mp 4738 8729 8735
intro 8736
mp 2414 4973 4973
intro 8738
intro 8739
mp 4740 4973 8740
intro 8741
dne 8742
mp 2414 8737 8743
intro 8744
mp 4742 4973 4973
intro 8746
intro 8747
mp 4744 4973 8748
intro 8749
dne 8750
= 0 17
imp 8752 89
spec 8707 17 8708
mp 8051 8754 8055
subst 196 0 17 4973 8493
mp 738 4973 8756
intro 8757
mp 8753 8755 8758
mp 498 8751 8759
mp 4741 8745 8760
mp 109 4973 8761
intro 8762
mp 4348 4973 4973
intro 8764
intro 8765
mp 4359 4973 8766
intro 8767
dne 8768
mp 738 8769 4973
subst 3511 1 117 8770 7104
mp 4733 4973 4973
intro 8772
intro 8773
mp 4744 4973 8774
intro 8775
dne 8776
mp 738 8777 4973
subst 4510 117 1 8771 8778
mp 109 4973 8779
intro 8780
mp 8524 8763 8781
intro 8782
dne 8783
intro 8784
intro 8785
gen 8786
gen 8787
gen 8788
gen 8789
mp 4751 8523 8790
intro 8791
imp 4678 89
+ 132 8317
+ 17 8319
= 8794 8795
imp 8796 89
all 8797
imp 8798 89
imp 8799 89
all 8800
imp 8801 89
= 670 517
imp 8803 89
all 8804
imp 8805 89
imp 8304 4510
imp 8806 8807
imp 8802 8808
+ 117 8372
+ 17 8374
= 8810 8811
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
imp 8359 109
imp 924 8819
imp 8818 8820
all 8821
spec 4627 132 4973
spec 8822 5 8823
spec 8809 1 8824
= 4711 7950
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
all 8830
imp 8831 89
+ 369 4712
= 7949 8833
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
all 8838
imp 8839 89
+ 517 8319
= 8794 8841
imp 8842 89
all 8843
imp 8844 89
imp 8845 89
all 8846
imp 8847 89
+ 517 8317
= 8849 8795
imp 8850 89
all 8851
imp 8852 89
imp 8853 89
all 8854
imp 8855 89
imp 8856 8802
imp 8848 8857
+ 117 8374
= 8373 8859
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
all 8864
imp 8865 89
= 8373 8811
imp 8867 89
all 8868
imp 8869 89
imp 8870 89
all 8871
imp 8872 89
imp 8818 8873
imp 8866 8874
all 8875
* 762 5
+ 132 8877
* 762 1
+ 117 8879
= 8878 8880
imp 8881 89
all 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
+ 117 8877
+ 17 8879
= 8888 8889
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
= 8878 8889
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
all 8901
imp 8902 89
imp 8896 8903
imp 8887 8904
all 8905
all 8906
spec 4649 132 4973
spec 8907 5 8908
spec 8876 117 8909
spec 8858 1 8910
imp 8281 7034
= 8305 369
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
imp 8304 8917
imp 8918 89
imp 8287 8919
imp 8920 89
imp 8912 8921
imp 8922 89
+ 17 8317
= 8924 8841
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 8923 8931
spec 8014 132 8015
spec 8932 5 8933
mp 4696 8934 4973
mp 8840 8911 8935
+ 369 8319
= 8849 8937
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
all 8942
imp 8943 89
+ 369 8317
= 8945 8795
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 8952 8856
imp 8944 8953
+ 524 8372
= 8955 8859
imp 8956 89
all 8957
imp 8958 89
imp 8959 89
all 8960
imp 8961 89
= 8955 8811
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
all 8967
imp 8968 89
imp 8818 8969
imp 8962 8970
all 8971
spec 8907 117 8908
spec 8972 17 8973
spec 8954 1 8974
mp 4720 8975 4973
+ 17 4710
= 8977 4713
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
+ 117 8317
= 8985 8795
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
all 8990
imp 8991 89
+ 117 8319
= 8924 8993
imp 8994 89
all 8995
imp 8996 89
imp 8997 89
all 8998
imp 8999 89
imp 8992 9000
+ 17 8372
= 9002 8859
imp 9003 89
all 9004
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
imp 8818 9009
all 9010
spec 4488 132 4973
spec 9011 1 9012
spec 9001 17 9013
imp 8281 4347
= 8305 132
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
imp 8304 9020
imp 9021 89
imp 8287 9022
imp 9023 89
imp 9015 9024
imp 9025 89
= 8924 8937
imp 9027 89
all 9028
imp 9029 89
imp 9030 89
all 9031
imp 9032 89
imp 9026 9033
spec 8147 132 8148
spec 9034 1 9035
mp 4709 9036 4973
mp 8984 9014 9037
mp 7964 8976 9038
mp 8832 8936 9039
mp 7957 8825 9040
mp 4693 4973 4973
intro 9042
intro 9043
mp 4695 4973 9044
intro 9045
dne 9046
= 0 132
imp 9048 89
= 2 369
imp 9050 89
all 9051
imp 9052 89
spec 8707 132 8708
spec 102 132 4973
mp 9053 9054 9055
subst 196 0 132 4973 8493
mp 4678 4973 9057
intro 9058
mp 9049 9056 9059
mp 4684 9047 9060
mp 516 4973 4973
intro 9062
intro 9063
mp 4691 9061 9064
intro 9065
dne 9066
mp 516 9041 9067
mp 4706 4973 4973
intro 9069
intro 9070
mp 4708 4973 9071
intro 9072
dne 9073
mp 4684 9074 9060
mp 4503 4973 4973
intro 9076
intro 9077
mp 4704 9075 9078
intro 9079
dne 9080
mp 4503 9068 9081
mp 109 4973 9082
intro 9083
mp 4697 4973 4973
intro 9085
intro 9086
mp 4708 4973 9087
intro 9088
dne 9089
mp 4678 9090 4973
subst 3511 1 17 9091 7104
+ 369 4661
+ 132 48
= 9093 9094
imp 9095 89
all 9096
imp 9097 89
imp 9098 89
all 9099
imp 9100 89
imp 9101 8534
imp 8534 9101
imp 9103 89
imp 9102 9104
+ 517 4661
= 9106 4663
imp 9107 89
all 9108
imp 9109 89
imp 9110 89
all 9111
imp 9112 89
imp 9113 8559
imp 8559 9113
imp 9115 89
imp 9114 9116
imp 9117 89
spec 4676 117 4973
spec 9118 17 9119
mp 9102 4973 4973
intro 9121
intro 9122
mp 9105 9120 9123
intro 9124
dne 9125
+ 517 69
+ 369 70
= 9127 9128
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
all 9133
imp 9134 89
subst 9135 132 0 4973 4973
mp 9101 9126 9136
subst 8559 17 1 9092 9137
mp 4680 4973 4973
intro 9139
intro 9140
mp 4695 4973 9141
intro 9142
dne 9143
mp 4678 9144 4973
subst 4510 117 1 9138 9145
mp 109 4973 9146
intro 9147
mp 8793 9084 9148
intro 9149
dne 9150
intro 9151
mp 4721 4973 9152
= 7949 4713
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
= 4711 7941
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
= 8849 8320
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
all 9172
imp 9173 89
imp 8802 8856
imp 9174 9175
spec 8972 5 8973
spec 9176 17 9177
= 8924 8320
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
all 9183
imp 9184 89
imp 8802 9185
spec 9011 5 9012
spec 9186 117 9187
mp 8840 9188 8935
mp 9167 9178 9189
subst 4106 5 1 4973 7128
subst 9033 1 5 9191 9037
mp 9160 9190 9192
intro 9193
mp 4722 9153 9194
intro 9195
intro 9196
intro 9197
gen 9198
gen 9199
gen 9200
gen 9201
gen 9202
mp 4732 8792 9203
intro 9204
* 0 17
+ 132 9206
= 9207 1
= 4662 1
add0 17
law 9210
= 4662 118
spec 49 1 4973
refl 4663
law 9214
subst 9212 48 0 9213 9215
subst 9209 7347 17 9211 9216
subst 9208 4663 17 9217 4973
= 1 9207
+ 117 0
add0 117
law 9221
= 9207 133
spec 49 5 4973
refl 4662
law 9225
subst 9223 4661 0 9224 9226
subst 9208 9220 117 9222 9227
subst 9219 4662 117 9228 9226
subst 8559 4662 17 9218 9229
mp 8534 4973 9230
intro 9231
gen 9232
mp 4666 4973 9233
intro 9234
dne 9235
mp 37 4973 9236
intro 9237
gen 9238
mp 4669 4973 9239
intro 9240
dne 9241
intro 9242
mp 4671 4973 9243
+ 132 4661
= 9245 4663
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
all 9250
imp 9251 89
+ 17 4661
= 9253 4663
imp 9254 89
all 9255
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
spec 4659 0 4973
spec 9260 5 9261
subst 9252 5 1 4973 9262
intro 9263
mp 4672 9244 9264
intro 9265
gen 9266
gen 9267
mp 4677 9205 9268
intro 9269
+ 5 8501
+ 5 70
= 9271 9272
imp 9273 89
all 9274
imp 9275 89
spec 4656 0 4973
+ 1 8497
= 9278 9278
spec 9274 0 4973
refl 9278
law 9281
mp 9279 9280 9282
intro 9283
mp 9276 9277 9284
intro 9285
gen 9286
gen 9287
mp 4660 9270 9288
intro 9289
= 8945 8320
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
all 9295
+ 369 8374
= 8955 9297
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
+ 695 8877
+ 517 8879
= 9305 9306
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
all 9311
imp 9312 89
* 695 138
+ 524 9314
= 9315 9297
imp 9316 89
all 9317
imp 9318 89
spec 9311 140 4973
* 524 140
+ 517 9321
* 524 25
+ 132 9323
= 9322 9324
spec 9317 25 4973
= 9315 1
* 524 117
+ 517 9328
+ 9329 8317
* 695 132
+ 524 9331
* 695 17
+ 9332 9333
= 9334 1
* 524 17
+ 369 9336
+ 9337 8317
+ 517 8617
+ 9339 9333
= 9340 1
+ 8945 9336
+ 517 9333
+ 9343 8617
= 9344 1
+ 8320 9336
+ 8373 8617
= 9347 1
* 1 524
* 17 524
+ 9350 132
+ 9349 9351
* 695 140
+ 369 9353
= 1 9354
= 9354 1
+ 9349 9350
+ 132 9357
* 117 695
+ 2868 9359
+ 369 9360
= 9361 1
+ 132 9350
+ 9349 9363
+ 369 9359
+ 2868 9365
+ 2868 1
= 9366 9367
+ 369 1
+ 1 369
= 9369 9370
spec 15 132 4973
spec 9371 9350 9372
refl 9364
law 9374
subst 9368 9363 9351 9373 9375
+ 369 9367
+ 2868 9369
= 9377 9378
+ 517 8
+ 517 1
+ 5 9381
= 9380 9382
all 9383
spec 34 132 4973
spec 9384 9349 9385
spec 9379 9350 9386
subst 9362 9364 9352 9376 9387
= 9354 9369
= 9353 1
* 524 42
* 695 4613
= 9392 1
+ 8319 9336
+ 8372 8617
= 9395 1
+ 9349 9336
+ 2868 8617
= 9398 9367
* 1 695
= 8374 9400
spec 66 524 4973
spec 9401 17 9402
refl 9397
law 9404
subst 9399 9336 9350 9403 9405
+ 1 8617
= 9395 9407
spec 9401 1 9402
refl 9394
law 9410
subst 9408 8319 9349 9409 9411
subst 9396 9397 9357 9406 9412
* 695 8
+ 8372 8374
= 9414 9415
* 762 8
+ 8877 8879
= 9417 9418
all 9419
spec 74 524 4973
spec 9420 1 9421
spec 9416 17 9422
subst 9393 9394 9357 9413 9423
= 9353 8374
+ 1 117
= 118 9426
spec 15 17 4973
spec 9427 1 9428
refl 9323
law 9430
subst 9425 25 42 9429 9431
subst 9390 9391 9357 9424 9432
refl 9324
law 9434
subst 9389 9323 9357 9433 9435
subst 9356 9358 9352 9388 9436
subst 9355 9324 9352 9437 9435
+ 9349 132
+ 9439 9350
+ 2868 369
+ 9441 9359
= 9442 1
+ 9441 1
= 9444 9378
* 17 762
+ 9446 5
+ 9447 1
+ 9446 8
= 9448 9449
all 9450
spec 23 9349 4973
spec 9451 132 9452
spec 9445 9350 9453
subst 9443 9364 9352 9376 9454
+ 9439 9336
+ 9441 8617
= 9457 9444
refl 9456
law 9459
subst 9458 9336 9350 9403 9460
= 9347 9407
= 8373 1
+ 132 9349
spec 9371 9349 9372
= 8373 9369
refl 8320
law 9467
subst 9466 8319 9349 9409 9468
subst 9463 9464 9439 9465 9469
refl 9346
law 9471
subst 9462 8320 9439 9470 9472
subst 9348 9456 9440 9461 9473
subst 9348 9440 9352 9455 9474
subst 9348 9352 9324 9438 9475
= 9344 9407
refl 9342
law 9478
subst 9477 8945 8320 4973 9479
subst 9345 9346 9324 9476 9480
+ 9350 369
+ 2821 9482
= 1 9344
+ 2821 369
+ 9485 9350
* 17 695
+ 9487 517
+ 9488 9359
= 9489 1
+ 369 9350
+ 2821 9491
+ 517 9359
+ 9487 9493
+ 9487 1
= 9494 9495
+ 1 517
= 9381 9497
spec 15 369 4973
spec 9498 9350 9499
refl 9492
law 9501
subst 9496 9491 9482 9500 9502
+ 9488 1
+ 9487 9381
= 9504 9505
* 117 762
+ 9507 5
+ 9508 1
+ 9507 8
= 9509 9510
all 9511
spec 23 2821 4973
spec 9512 369 9513
spec 9506 9350 9514
subst 9490 9492 9483 9503 9515
+ 9485 9336
+ 9488 8617
= 9518 9504
refl 9517
law 9520
subst 9519 9336 9350 9403 9521
= 9343 1
+ 369 2821
spec 9498 2821 9499
= 9343 9381
spec 9401 5 9402
refl 8945
law 9528
subst 9526 8317 2821 9527 9529
subst 9523 9524 9485 9525 9530
subst 9477 8945 9485 9531 9479
subst 9345 9517 9486 9522 9532
subst 9345 9486 9483 9516 9533
subst 9484 9342 9483 9534 9479
+ 9482 2821
+ 9359 517
+ 9537 9487
= 9538 1
+ 9350 9485
+ 9359 9495
+ 9359 1
+ 9487 9542
= 9541 9543
* 132 762
+ 9545 8
+ 9545 1
+ 5 9547
= 9546 9548
all 9549
spec 34 9350 4973
spec 9550 2821 9551
spec 9544 369 9552
+ 9350 9524
+ 517 9487
+ 9359 9555
= 9556 9542
refl 9554
law 9558
subst 9557 9524 9485 9525 9559
+ 9537 1
+ 9359 9381
= 9561 9562
+ 9545 5
+ 9564 1
= 9565 9546
all 9566
spec 23 9350 4973
spec 9567 369 9568
spec 9563 2821 9569
subst 9539 9554 9540 9560 9570
subst 9539 9540 9483 9553 9571
+ 9482 8317
+ 9537 9333
= 9574 9561
refl 9573
law 9576
subst 9575 8317 2821 9527 9577
+ 1 9333
= 9340 9579
= 9339 1
= 9339 9381
refl 9337
law 9583
subst 9582 9336 9350 9403 9584
subst 9581 9491 9482 9500 9585
refl 9338
law 9587
subst 9580 9337 9482 9586 9588
subst 9341 9573 9536 9578 9589
subst 9341 9536 9483 9572 9590
subst 9341 9483 9342 9535 9591
subst 9341 9342 9324 9481 9592
= 9334 9579
refl 9330
law 9595
subst 9594 9329 9337 4973 9596
subst 9335 9338 9324 9593 9597
* 117 524
+ 9599 517
+ 2821 9600
= 1 9334
+ 9600 2821
* 132 695
+ 9604 524
+ 9605 9487
= 9606 1
+ 2821 517
+ 9599 9608
+ 9604 9495
+ 9604 1
+ 9487 9611
= 9610 9612
* 369 762
+ 9614 8
+ 9614 1
+ 5 9616
= 9615 9617
all 9618
spec 34 9599 4973
spec 9619 2821 9620
spec 9613 517 9621
+ 517 2821
+ 9599 9623
+ 524 9487
+ 9604 9625
= 9626 9611
+ 524 1
+ 1 524
= 9628 9629
spec 15 517 4973
spec 9630 2821 9631
refl 9624
law 9633
subst 9627 9623 9608 9632 9634
+ 9605 1
+ 9604 9628
= 9636 9637
+ 9614 5
+ 9639 1
= 9640 9615
all 9641
spec 23 9599 4973
spec 9642 517 9643
spec 9638 2821 9644
subst 9607 9624 9609 9635 9645
subst 9607 9609 9601 9622 9646
+ 9600 8317
+ 9605 9333
= 9649 9636
refl 9648
law 9651
subst 9650 8317 2821 9527 9652
= 9332 1
+ 517 9599
spec 9630 9599 9631
= 9332 9628
spec 9401 117 9402
refl 9329
law 9659
subst 9657 9328 9599 9658 9660
subst 9654 9655 9600 9656 9661
subst 9594 9329 9600 9662 9596
subst 9335 9648 9603 9653 9663
subst 9335 9603 9601 9647 9664
subst 9602 9330 9601 9665 9596
+ 2821 9599
+ 517 9667
+ 9487 9604
+ 524 9669
= 9670 1
+ 2821 9655
+ 524 9604
+ 9487 9673
= 9674 9495
refl 9672
law 9676
subst 9675 9655 9600 9656 9677
+ 524 9495
+ 9487 9628
= 9679 9680
+ 695 8
+ 695 1
+ 5 9683
= 9682 9684
all 9685
spec 34 517 4973
spec 9686 2821 9687
spec 9681 9599 9688
subst 9671 9672 9601 9678 9689
= 9315 9628
= 9314 1
* 524 4613
* 695 4551
= 9694 1
+ 8317 9328
+ 9333 9331
= 9697 1
+ 2821 9328
+ 9487 9331
= 9700 9495
refl 9699
law 9702
subst 9701 9328 9599 9658 9703
+ 1 9331
= 9697 9705
refl 9696
law 9707
subst 9706 8317 2821 9527 9708
subst 9698 9699 9667 9704 9709
* 695 25
+ 9333 8374
= 9711 9712
spec 9420 5 9421
spec 9713 117 9714
subst 9695 9696 9667 9710 9715
= 9314 8374
+ 1 132
= 133 9718
spec 15 117 4973
spec 9719 5 9720
refl 9321
law 9722
subst 9717 140 4613 9721 9723
subst 9692 9693 9667 9716 9724
refl 9322
law 9726
subst 9691 9321 9667 9725 9727
subst 9327 9668 9601 9690 9728
subst 9327 9601 9330 9666 9729
subst 9327 9330 9324 9598 9730
mp 9325 9326 9731
intro 9732
mp 9319 9320 9733
intro 9734
mp 9313 4973 9735
intro 9736
gen 9737
mp 9293 4973 9738
intro 9739
dne 9740
mp 9304 4973 9741
intro 9742
gen 9743
mp 9296 4973 9744
intro 9745
dne 9746
mp 9174 4973 9747
intro 9748
gen 9749
mp 4568 4973 9750
intro 9751
dne 9752
mp 9167 4973 9753
intro 9754
gen 9755
mp 4571 4973 9756
intro 9757
dne 9758
intro 9759
intro 9760
gen 9761
gen 9762
gen 9763
gen 9764
mp 4650 9290 9765
intro 9766
imp 269 4510
imp 126 9768
spec 219 5 4973
spec 9769 1 9770
+ 5 132
= 670 9772
imp 9773 89
all 9774
imp 9775 89
imp 9776 126
imp 4644 9777
+ 5 369
= 174 9779
imp 9780 89
all 9781
imp 9782 89
imp 9783 113
imp 7957 9784
all 9785
spec 4621 17 4973
spec 9786 5 9787
spec 9778 1 9788
mp 4476 9789 4973
= 118 4613
imp 9791 89
all 9792
imp 9793 89
imp 640 7497
imp 8210 9795
= 567 17
imp 9797 89
all 9798
imp 9799 89
imp 113 8039
imp 9800 9801
all 9802
spec 130 6 4973
spec 9803 17 9804
spec 9796 42 9805
mp 2414 9806 4973
spec 9792 1 4973
mp 7341 9808 9429
intro 9809
mp 9794 9807 9810
mp 4617 9790 9811
mp 113 9771 9812
= 7 4554
imp 9814 89
all 9815
imp 9816 89
= 174 9772
imp 9818 89
all 9819
imp 9820 89
imp 9821 113
imp 4637 9822
spec 9786 1 9787
spec 9823 5 9824
+ 132 4555
= 8104 9826
imp 9827 89
all 9828
imp 9829 89
imp 9830 89
all 9831
imp 9832 89
imp 4644 9833
= 8977 7941
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
imp 7957 9841
all 9842
spec 4488 17 4973
spec 9843 5 9844
spec 9834 1 9845
mp 4476 9846 4973
mp 4485 9825 9847
= 118 4554
imp 9849 89
all 9850
imp 9851 89
imp 640 191
imp 2370 9853
+ 5 17
imp 113 7497
imp 2118 9856
all 9857
spec 130 198 4973
spec 9858 17 9859
spec 9854 9855 9860
mp 428 9861 4973
= 18 9855
spec 9850 5 4973
spec 9427 5 9428
mp 9863 9864 9865
intro 9866
mp 9852 9862 9867
mp 9817 9848 9868
mp 209 9813 9869
intro 9870
intro 9871
intro 9872
gen 9873
gen 9874
gen 9875
mp 4628 9767 9876
intro 9877
= 174 17
imp 9879 89
all 9880
imp 9881 89
spec 186 5 4973
+ 4613 1
= 9884 17
imp 9885 89
all 9886
imp 9887 89
= 670 4551
imp 9889 89
all 9890
imp 9891 89
+ 4551 1
= 9893 5
imp 9894 89
all 9895
imp 9896 89
imp 9897 7497
imp 9892 9898
spec 9803 42 9804
spec 9899 5 9900
mp 4617 9901 4973
imp 191 9897
imp 4637 9903
+ 17 369
+ 9905 1
= 9906 5
imp 9907 89
all 9908
imp 9909 89
imp 191 9910
imp 7957 9911
all 9912
spec 4611 17 4973
spec 9913 1 9914
spec 9904 5 9915
mp 4485 9916 9847
imp 277 428
spec 564 5 4973
spec 9918 1 9919
mp 205 9920 4973
mp 384 9917 9921
mp 9888 9902 9922
mp 9882 9883 9923
intro 9924
dne 9925
intro 9926
intro 9927
gen 9928
gen 9929
gen 9930
mp 4622 9878 9931
intro 9932
= 25 173
imp 9934 89
all 9935
imp 9936 89
= 118 288
imp 9938 89
all 9939
imp 9940 89
imp 7497 126
imp 9941 9942
= 133 17
imp 9944 89
all 9945
imp 9946 89
imp 113 640
imp 9947 9948
all 9949
spec 130 5 4973
spec 9950 6 9951
spec 9943 1 9952
spec 107 5 4973
mp 9937 9953 9954
mp 191 9955 4973
+ 117 132
+ 9957 1
= 9958 17
imp 9959 89
all 9960
imp 9961 89
= 164 17
imp 9963 89
all 9964
imp 9965 89
= 9958 140
imp 9967 89
all 9968
imp 9969 89
+ 132 369
+ 9971 1
= 9972 138
imp 9973 89
all 9974
imp 9975 89
= 139 5
imp 9977 89
all 9978
imp 9979 89
= 9972 5
imp 9981 89
all 9982
imp 9983 89
imp 9980 9984
imp 9976 9985
+ 369 517
+ 9987 1
= 9988 17
imp 9989 89
all 9990
imp 9991 89
= 9988 5
imp 9993 89
all 9994
imp 9995 89
imp 113 9996
imp 9992 9997
all 9998
spec 130 4554 4973
spec 9999 25 10000
spec 9986 5 10001
= 118 117
imp 10003 89
all 10004
imp 10005 89
= 133 132
imp 10007 89
all 10008
imp 10009 89
= 9369 5
imp 10011 89
all 10012
imp 10013 89
+ 132 5
= 9972 10015
imp 10016 89
all 10017
imp 10018 89
imp 10014 10019
imp 10010 10020
= 9369 369
imp 10022 89
all 10023
imp 10024 89
+ 369 17
+ 10026 1
= 10027 480
imp 10028 89
all 10029
imp 10030 89
imp 113 10031
imp 10025 10032
all 10033
= 9381 117
imp 10035 89
all 10036
imp 10037 89
+ 517 17
+ 10039 1
= 10040 140
imp 10041 89
all 10042
imp 10043 89
imp 113 10044
imp 10038 10045
all 10046
all 10047
spec 149 17 4973
spec 10048 17 10049
spec 10034 117 10050
spec 10021 1 10051
spec 97 17 4973
mp 10006 10052 10053
= 4555 5
imp 10055 89
all 10056
imp 10057 89
imp 197 10014
imp 10058 10059
spec 4549 117 4973
spec 10060 1 10061
+ 138 4555
= 4564 10063
imp 10064 89
all 10065
imp 10066 89
imp 10067 89
all 10068
imp 10069 89
imp 10070 8413
imp 8413 10070
imp 10072 89
imp 10071 10073
+ 10026 4712
= 4711 10075
imp 10076 89
all 10077
imp 10078 89
imp 10079 89
all 10080
imp 10081 89
imp 10082 10058
imp 10058 10082
imp 10084 89
imp 10083 10085
imp 10086 89
+ 4586 8319
= 8985 10088
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
= 4712 5
imp 10096 89
all 10097
imp 10098 89
imp 10095 10099
imp 10099 10095
imp 10101 89
imp 10100 10102
imp 10103 89
all 10104
spec 4601 117 4973
spec 10105 17 10106
spec 10087 1 10107
mp 10071 4973 4973
intro 10109
intro 10110
mp 10074 10108 10111
intro 10112
dne 10113
= 1 140
refl 25
law 10116
subst 10115 25 5 4973 10117
subst 8832 5 25 10118 4973
mp 10070 10114 10119
mp 8413 10062 10120
mp 197 10121 4973
mp 640 10054 10122
mp 9970 10002 10123
= 140 1
imp 10125 9980
spec 115 25 4973
spec 10126 5 10127
mp 110 10128 4973
mp 9966 10124 10129
intro 10130
= 117 1
imp 10132 89
imp 8039 10133
spec 194 17 4973
spec 10134 5 10135
mp 2118 10136 4973
= 9220 1
= 9220 118
subst 3511 1 0 4973 7104
refl 7347
law 10141
subst 10139 0 1 10140 10142
subst 10138 25 5 4973 10143
= 1 9220
subst 10145 7347 17 9211 10142
subst 10132 7347 5 10144 10146
mp 37 10137 10147
intro 10148
mp 197 10131 10149
mp 9962 4973 10150
intro 10151
gen 10152
mp 112 9956 10153
intro 10154
dne 10155
intro 10156
intro 10157
gen 10158
gen 10159
gen 10160
mp 4612 9933 10161
intro 10162
imp 8420 8413
spec 4464 17 4973
spec 10164 1 10165
+ 4586 4466
+ 9220 4468
= 10167 10168
imp 10169 89
all 10170
imp 10171 89
imp 10172 89
all 10173
imp 10174 89
+ 4554 4552
+ 7347 4555
= 10176 10177
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
= 4629 8224
imp 10185 89
all 10186
imp 10187 89
imp 10188 89
all 10189
imp 10190 89
imp 10184 10191
+ 4551 4710
+ 4554 4712
= 10193 10194
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
imp 10201 7948
all 10202
+ 4551 8317
+ 4554 8319
= 10204 10205
imp 10206 89
all 10207
imp 10208 89
imp 10209 89
all 10210
imp 10211 89
= 8794 8993
imp 10213 89
all 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
imp 10212 10219
all 10220
all 10221
spec 4576 17 4973
spec 10222 1 10223
spec 10203 0 10224
spec 10192 5 10225
+ 132 117
+ 10227 4552
= 10228 4630
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
all 10233
imp 10234 89
= 1 7347
refl 6567
law 10237
subst 10236 6567 5 7351 10238
refl 8
law 10240
spec 9834 8 9845
mp 4594 10242 4973
subst 9833 8 8 10241 10243
subst 10235 5 6567 10239 10244
mp 10175 10226 10245
mp 8092 10166 10246
intro 10247
mp 4595 4973 10248
= 10167 4478
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
+ 10227 4555
= 8104 10257
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
imp 10235 10264
spec 9843 8 9844
spec 10265 5 10266
+ 132 0
+ 10268 4555
= 8104 10269
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
imp 10191 10184
imp 7948 10201
all 10278
imp 10219 10212
all 10280
all 10281
spec 4581 17 4973
spec 10282 1 10283
spec 10279 0 10284
spec 10277 5 10285
spec 8421 1 8422
mp 4439 10287 4973
mp 8092 10286 10288
subst 10276 8 8 10241 10289
subst 10235 6567 5 7351 10290
mp 10256 10267 10291
intro 10292
mp 4596 10249 10293
intro 10294
gen 10295
gen 10296
gen 10297
mp 4602 10163 10298
intro 10299
= 4467 8085
imp 10301 89
all 10302
imp 10303 89
imp 10304 89
all 10305
imp 10306 89
* 117 0
+ 17 10308
= 10309 4451
imp 10310 89
all 10311
imp 10312 89
spec 10305 0 4973
= 9271 7782
spec 10311 1 4973
= 10309 1
= 153 1
+ 0 153
= 1 10319
= 10319 1
+ 0 7440
spec 3 7440 4973
= 10319 2
= 243 2914
spec 66 17 4973
spec 10325 1 10326
refl 7782
law 10328
subst 10324 70 7440 10327 10329
subst 10321 10322 7440 10323 10330
subst 10320 7782 7440 10331 10329
subst 10318 7440 7782 10332 10327
= 1 153
refl 70
law 10335
subst 10334 70 5 4973 10336
subst 4510 70 7782 10333 10337
= 10309 25
mul0 17
law 10340
refl 9271
law 10342
subst 10339 8501 0 10341 10343
subst 10317 6567 5 7351 10344
subst 10317 5 7782 10338 10345
mp 10315 10316 10346
intro 10347
mp 10313 10314 10348
intro 10349
mp 10307 4973 10350
intro 10351
gen 10352
mp 4461 4973 10353
intro 10354
dne 10355
intro 10356
gen 10357
gen 10358
mp 4585 10300 10359
intro 10360
+ 117 369
+ 10362 4710
+ 9957 4712
= 10363 10364
imp 10365 89
all 10366
imp 10367 89
imp 10368 89
all 10369
imp 10370 89
+ 132 517
+ 10372 8317
+ 9971 8319
= 10373 10374
imp 10375 89
all 10376
imp 10377 89
imp 10378 89
all 10379
imp 10380 89
* 517 17
+ 10362 10382
= 10383 10364
imp 10384 89
all 10385
imp 10386 89
spec 10379 5 4973
spec 10385 1 4973
= 10383 1
+ 17 4564
+ 369 10382
+ 117 10392
= 10393 1
+ 17 4565
+ 117 7940
= 10396 1
* 1 369
+ 10398 4554
+ 9957 4710
= 1 10400
= 10400 1
+ 4554 10398
+ 9957 2767
= 10404 1
+ 10398 117
+ 17 10406
+ 2767 1
+ 117 10408
+ 2767 118
= 10409 10410
+ 132 8
+ 5 133
= 10412 10413
all 10414
spec 34 17 4973
spec 10415 10398 10416
spec 10411 117 10417
+ 117 10398
+ 17 10419
+ 132 2767
+ 117 10421
= 10422 118
spec 9719 10398 9720
refl 10420
law 10425
subst 10423 10419 10406 10424 10426
+ 117 133
= 9958 10428
+ 10015 1
= 10430 10412
all 10431
spec 23 17 4973
spec 10432 117 10433
spec 10429 10398 10434
subst 10405 10420 10407 10427 10435
subst 10405 10407 10399 10418 10436
= 10400 9958
* 1 517
= 4712 10439
spec 66 369 4973
spec 10440 1 10441
refl 4556
law 10443
subst 10438 4555 10398 10442 10444
subst 10402 10403 10399 10437 10445
subst 10401 4556 10399 10446 10444
= 10396 118
= 7940 1
= 7940 133
refl 4565
law 10451
subst 10450 4555 10398 10442 10452
subst 10449 10419 10406 10424 10453
refl 10395
law 10455
subst 10448 4565 10406 10454 10456
subst 10397 10407 10399 10418 10457
subst 10397 10399 4556 10447 10458
= 10393 118
refl 10391
law 10461
subst 10460 4564 4565 4973 10462
subst 10394 10395 4556 10459 10463
+ 3882 4551
= 1 10393
+ 3882 132
+ 17 10467
* 17 517
+ 10469 1
+ 117 10470
+ 10469 118
= 10471 10472
spec 10415 3882 10416
spec 10473 132 10474
= 10392 1
+ 132 3882
spec 9371 3882 9372
= 10392 9369
spec 10440 5 10441
refl 4564
law 10481
subst 10479 4552 3882 10480 10482
subst 10476 10477 10467 10478 10483
subst 10460 4564 10467 10484 10462
subst 10394 10468 10465 10475 10485
subst 10466 10391 10465 10486 10462
+ 4551 3882
+ 10362 10469
= 10489 1
+ 17 10477
+ 369 10469
+ 117 10492
= 10493 118
refl 10491
law 10495
subst 10494 10477 10467 10478 10496
+ 10362 1
+ 117 9369
= 10498 10499
spec 10432 132 10433
spec 10500 3882 10501
subst 10490 10491 10468 10497 10502
subst 10490 10468 10465 10475 10503
= 10383 10498
refl 4553
law 10506
subst 10505 4552 3882 10480 10507
subst 10390 10488 10465 10504 10508
subst 10390 10465 10391 10487 10509
subst 10390 10391 4556 10464 10510
mp 4557 10389 10511
intro 10512
mp 10387 10388 10513
intro 10514
mp 10381 4973 10515
intro 10516
gen 10517
mp 4568 4973 10518
intro 10519
dne 10520
mp 10371 4973 10521
intro 10522
gen 10523
mp 4571 4973 10524
intro 10525
dne 10526
intro 10527
gen 10528
gen 10529
gen 10530
gen 10531
mp 4582 10361 10532
intro 10533
= 10392 4713
imp 10535 89
all 10536
imp 10537 89
spec 8942 5 4973
spec 10536 1 4973
= 10391 10395
+ 1 10392
+ 1 7940
= 10542 10543
= 10392 7940
imp 10544 10545
+ 1 9329
= 10547 13
= 9329 5
imp 10548 10549
all 10550
spec 46 4564 4973
spec 10551 4565 10552
spec 10546 17 10553
= 1 10396
subst 10555 10395 10399 10458 10456
subst 10402 10399 10395 10556 10446
subst 10390 4556 10395 10557 4973
= 1 10383
subst 10559 4553 10465 10509 10507
subst 10394 10465 4553 10560 10486
subst 10394 4553 10395 10558 10561
mp 10541 10554 10562
mp 4566 10540 10563
intro 10564
mp 10538 10539 10565
intro 10566
mp 8944 4973 10567
intro 10568
gen 10569
mp 4559 4973 10570
intro 10571
dne 10572
mp 4720 4973 10573
intro 10574
gen 10575
mp 4562 4973 10576
intro 10577
dne 10578
intro 10579
gen 10580
gen 10581
gen 10582
gen 10583
mp 4577 10534 10584
intro 10585
+ 153 1
= 10587 17
imp 10588 89
all 10589
imp 10590 89
= 118 153
imp 10592 89
all 10593
imp 10594 89
= 133 151
imp 10596 89
all 10597
imp 10598 89
= 152 5
imp 10600 89
all 10601
imp 10602 89
imp 10603 640
imp 10599 10604
= 9369 17
imp 10606 89
all 10607
imp 10608 89
imp 113 10014
imp 10609 10610
all 10611
spec 130 17 4973
spec 10612 70 10613
spec 10605 5 10614
= 133 4466
imp 10616 89
all 10617
imp 10618 89
imp 234 10619
spec 264 17 4973
spec 10620 1 10621
spec 8707 1 8708
spec 102 1 4973
mp 102 10623 10624
subst 196 0 1 4973 8493
mp 196 4973 10626
intro 10627
mp 7731 10625 10628
mp 234 10622 10629
mp 10595 10615 10630
imp 10318 10603
spec 115 70 4973
spec 10632 5 10633
mp 4459 10634 4973
mp 10591 10631 10635
intro 10636
= 153 243
subst 10638 1 0 4973 10336
subst 10318 8501 0 10341 10639
subst 4510 70 0 10640 10337
mp 742 4973 10641
intro 10642
mp 197 10637 10643
mp 122 4973 10644
intro 10645
gen 10646
mp 4461 4973 10647
intro 10648
dne 10649
intro 10650
intro 10651
gen 10652
gen 10653
mp 4550 10586 10654
intro 10655
= 10587 132
imp 10657 89
imp 4320 10658
imp 10659 89
imp 10660 89
all 10661
imp 10662 89
imp 498 10663
imp 10664 89
imp 8157 10665
imp 10666 89
imp 10667 89
all 10668
imp 7075 89
imp 428 10670
imp 10671 89
imp 10672 89
all 10673
imp 10674 89
imp 230 10675
imp 10676 89
imp 749 10677
imp 10678 89
imp 10679 89
all 10680
imp 10681 89
spec 4345 17 4973
spec 10682 5 10683
= 4467 8117
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
all 10689
imp 10690 89
spec 10689 1 4973
+ 117 8501
= 9272 10693
spec 4537 0 4973
= 4450 1
+ 153 17
= 10697 1
+ 132 10308
= 1 10699
= 10699 1
= 10699 133
refl 10693
law 10703
subst 10702 8501 0 10341 10704
subst 10701 9220 117 9222 10705
subst 10700 10693 117 10706 10704
= 152 369
imp 10708 89
imp 4503 10709
imp 10710 89
imp 10711 89
all 10712
imp 10713 89
imp 364 10714
imp 10715 89
imp 8469 10716
imp 10717 89
imp 8176 7034
= 8178 369
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
imp 4320 10724
imp 10725 89
imp 364 10726
imp 10727 89
imp 10719 10728
imp 10729 89
imp 10730 10657
imp 10718 10731
imp 4678 742
+ 8548 1
= 10734 517
imp 10735 89
imp 8304 10736
imp 10737 89
imp 10738 89
all 10739
imp 10740 89
imp 4684 10741
imp 10742 89
imp 10733 10743
imp 10744 89
imp 4678 7062
= 4698 517
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
imp 4503 10751
imp 10752 89
imp 4684 10753
imp 10754 89
imp 10746 10755
imp 10756 89
imp 10757 4505
imp 10745 10758
all 10759
= 4321 524
imp 10761 89
imp 4320 10762
imp 10763 89
imp 10764 89
all 10765
imp 10766 89
imp 498 10767
imp 10768 89
imp 4316 10769
imp 10770 89
= 1 517
imp 738 10772
= 4349 524
imp 10774 89
all 10775
imp 10776 89
imp 10777 89
imp 428 10778
imp 10779 89
imp 498 10780
imp 10781 89
imp 10773 10782
imp 10783 89
= 4302 517
imp 10784 10785
imp 10771 10786
all 10787
all 10788
spec 4533 117 4973
spec 10789 17 10790
spec 10760 1 10791
spec 10732 5 10792
mp 10667 10793 4973
mp 4745 10794 4973
subst 10698 117 10693 10707 10795
+ 7440 5
= 1 10697
= 10697 42
refl 4367
law 10800
subst 10799 70 7440 10327 10801
subst 10798 4367 10797 10802 10801
+ 5 7440
spec 7341 7440 7342
= 4450 25
refl 9272
law 10807
subst 10806 70 7440 10327 10808
subst 10696 10804 10797 10805 10809
subst 10696 10797 4367 10803 10810
subst 10696 4367 10693 10796 10811
mp 10694 10695 10812
intro 10813
mp 4539 10692 10814
intro 10815
mp 10691 4973 10816
intro 10817
gen 10818
mp 10669 10684 10819
intro 10820
dne 10821
intro 10822
gen 10823
gen 10824
gen 10825
mp 4546 10656 10826
intro 10827
imp 8176 738
+ 4494 1
= 10830 369
imp 10831 89
imp 4503 10832
imp 10833 89
imp 10834 89
all 10835
imp 10836 89
imp 364 10837
imp 10838 89
imp 10829 10839
imp 10840 89
imp 10730 4325
imp 10841 10842
imp 364 10843
imp 10757 4508
imp 10745 10845
imp 4684 10846
all 10847
imp 10785 89
imp 428 10849
imp 10850 89
imp 10784 10851
imp 10771 10852
imp 498 10853
all 10854
all 10855
spec 4527 117 4973
spec 10856 17 10857
spec 10848 5 10858
spec 10844 1 10859
mp 498 10860 8759
mp 4332 10861 4973
mp 4360 10862 4973
mp 4303 4973 4973
intro 10864
intro 10865
mp 4305 10863 10866
intro 10867
dne 10868
mp 4303 4973 10869
intro 10870
= 450 1
spec 3 1 4973
= 450 13
= 353 1
= 353 7440
refl 69
law 10877
subst 10876 17 0 4973 10878
subst 10875 4661 0 9224 10879
refl 4302
law 10881
subst 10874 69 0 10880 10882
subst 10872 2 1 10873 10883
subst 10872 1 117 8770 10884
mp 4303 4973 10885
intro 10886
mp 8524 10871 10887
intro 10888
dne 10889
intro 10890
intro 10891
gen 10892
gen 10893
gen 10894
gen 10895
mp 4534 10828 10896
intro 10897
mp 4329 4973 4973
intro 10899
intro 10900
mp 4331 4973 10901
intro 10902
dne 10903
mp 498 10904 4973
= 450 132
imp 10906 89
imp 2370 10907
imp 10908 89
* 369 132
+ 10910 1
= 10911 517
imp 10912 89
imp 8304 10913
imp 10914 89
= 5 17
imp 10916 89
imp 10132 10917
+ 4494 5
= 10919 369
imp 10920 89
imp 516 10921
imp 10922 89
+ 10910 17
= 10924 517
imp 10925 89
imp 8806 10926
imp 10927 89
imp 8558 8608
imp 10928 10929
= 567 524
imp 10931 89
all 10932
imp 10933 89
* 517 369
+ 10935 117
= 10936 524
imp 10937 89
imp 10934 10938
imp 10939 89
= 369 5
imp 10941 10133
imp 10942 89
imp 8579 10943
imp 10940 10944
all 10945
* 524 517
+ 10947 17
= 10948 695
imp 10949 89
imp 8590 10950
imp 10951 89
= 517 5
imp 10953 4511
imp 10954 89
imp 8605 10955
imp 10952 10956
all 10957
all 10958
spec 8632 117 8648
spec 10959 5 10960
spec 10946 1 10961
spec 10930 17 10962
mp 10923 10963 4973
mp 8536 10964 4973
mp 10916 4973 4973
intro 10966
intro 10967
mp 10918 10965 10968
intro 10969
dne 10970
subst 10915 5 17 10971 4973
intro 10972
mp 8536 10973 8664
mp 4499 4973 10974
intro 10975
gen 10976
mp 8529 4973 10977
intro 10978
dne 10979
intro 10980
mp 8530 10981 8678
intro 10982
mp 2370 10983 8686
intro 10984
mp 364 8699 4973
mp 8533 10985 10986
intro 10987
mp 4322 4973 4973
intro 10989
intro 10990
mp 4324 4973 10991
intro 10992
dne 10993
mp 4322 10988 10994
intro 10995
mp 4320 4973 4973
intro 10997
intro 10998
mp 4324 4973 10999
intro 11000
dne 11001
mp 4320 10996 11002
intro 11003
mp 4325 11004 4973
mp 10909 4973 11005
intro 11006
gen 11007
mp 4327 10905 11008
intro 11009
dne 11010
intro 11011
intro 11012
intro 11013
gen 11014
gen 11015
gen 11016
gen 11017
mp 4528 10898 11018
intro 11019
= 369 198
imp 11021 89
all 11022
spec 342 132 4973
spec 8041 132 8046
mp 8031 11025 8056
intro 8662
intro 11027
mp 4498 4973 11028
intro 11029
dne 11030
mp 4493 11026 11031
mp 4684 11024 11032
= 132 17
imp 4509 89
imp 11034 11035
imp 11036 89
= 567 6
imp 11038 89
all 11039
imp 11040 89
* 198 132
+ 11042 117
= 11043 517
imp 11044 89
imp 11041 11045
imp 11046 89
* 198 17
+ 11048 5
= 11049 517
imp 11050 89
imp 178 11051
imp 11052 89
= 118 369
imp 11054 89
all 11055
imp 11056 89
= 9369 117
imp 11058 89
all 11059
imp 11060 89
= 9381 5
imp 11062 89
all 11063
imp 11064 89
= 8 517
imp 11066 89
all 11067
imp 11068 89
imp 11069 8580
imp 11065 11070
spec 219 132 4973
spec 11071 17 11072
= 670 173
imp 11074 89
all 11075
imp 11076 89
+ 3004 17
= 11078 524
+ 58 132
= 11080 524
imp 11081 368
imp 11079 11082
imp 11077 11083
= 567 288
imp 11085 89
all 11086
imp 11087 89
* 173 5
+ 11089 117
= 11090 695
* 173 1
+ 11092 369
= 11093 695
imp 11094 209
imp 11091 11095
imp 11088 11096
all 11097
= 823 566
imp 11099 89
all 11100
imp 11101 89
+ 4209 132
= 11103 762
= 592 762
imp 11105 209
imp 11104 11106
imp 11102 11107
all 11108
all 11109
= 574 1023
= 577 1023
imp 11112 209
imp 11111 11113
imp 572 11114
all 11115
all 11116
all 11117
= 574 979
= 577 979
imp 11120 209
imp 11119 11121
imp 572 11122
all 11123
all 11124
all 11125
all 11126
spec 586 517 4973
spec 11127 1 11128
spec 11118 5 11129
spec 11110 117 11130
spec 11098 17 11131
spec 11084 132 11132
mp 178 11133 4973
mp 11050 11134 4973
mp 11044 11135 4973
mp 11061 11073 11136
= 823 173
imp 11138 89
all 11139
imp 11140 89
+ 2987 132
= 11142 524
+ 58 17
= 11144 524
imp 11145 11069
imp 11143 11146
imp 11141 11147
= 855 288
imp 11149 89
all 11150
imp 11151 89
+ 11089 369
= 11153 695
+ 11092 117
= 11155 695
imp 11156 209
imp 11154 11157
imp 11152 11158
all 11159
= 2007 566
imp 11161 89
all 11162
imp 11163 89
+ 4209 517
= 11165 762
imp 11166 11106
imp 11164 11167
all 11168
all 11169
spec 11118 117 11129
spec 11170 5 11171
spec 11160 132 11172
spec 11148 17 11173
mp 11041 11174 4973
mp 11044 11175 4973
mp 11050 11176 4973
mp 11057 11137 11177
mp 11034 4973 11178
+ 11042 5
= 11043 11180
= 9718 42
imp 11182 11034
= 9370 13
imp 11184 10941
all 11185
spec 46 117 4973
spec 11186 5 11187
spec 11183 11042 11188
= 11142 1
= 524 1
= 11078 11144
refl 132
law 11193
subst 7062 132 17 11178 11194
refl 11049
law 11196
subst 11192 17 132 11195 11197
= 1 11078
subst 11199 11049 517 4973 11197
subst 11191 11049 11180 11198 11200
subst 11190 517 11180 11201 4973
mp 11181 11189 11202
mp 4509 11179 11203
intro 11204
intro 11205
mp 11050 4973 4973
intro 11207
intro 11208
mp 11052 4973 11209
intro 11210
dne 11211
mp 11050 11206 11212
intro 11213
mp 178 4973 4973
intro 11215
intro 11216
mp 11052 4973 11217
intro 11218
dne 11219
mp 178 11214 11220
intro 11221
+ 2914 17
= 11223 524
imp 11224 89
imp 7497 11225
imp 11226 89
subst 11227 369 198 4973 4973
mp 11053 11222 11228
intro 11229
mp 11044 4973 4973
intro 11231
intro 11232
mp 11046 4973 11233
intro 11234
dne 11235
mp 11044 11230 11236
intro 11237
mp 11041 4973 4973
intro 11239
intro 11240
mp 11046 4973 11241
intro 11242
dne 11243
mp 11041 11238 11244
intro 11245
= 823 5
imp 11247 89
all 11248
imp 11249 89
+ 10398 132
= 11251 524
imp 11252 89
imp 11250 11253
imp 11254 89
subst 11255 369 198 4973 4973
mp 11047 11246 11256
mp 11037 4973 11257
intro 11258
gen 11259
mp 11023 11033 11260
intro 11261
dne 11262
intro 11263
intro 11264
gen 11265
gen 11266
gen 11267
gen 11268
gen 11269
gen 11270
mp 4521 11020 11271
intro 11272
= 4629 9826
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
all 11278
imp 11279 89
= 7940 8833
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
all 11285
imp 11286 89
spec 11285 1 4973
= 4469 4467
spec 11275 5 4973
+ 132 8548
= 1 11291
refl 4467
law 11293
subst 11292 4467 4469 4973 11294
mp 11289 11290 11295
intro 11296
mp 11277 11288 11297
intro 11298
mp 11287 4973 11299
intro 11300
gen 11301
mp 4472 4973 11302
intro 11303
dne 11304
mp 11280 4973 11305
intro 11306
gen 11307
mp 4475 4973 11308
intro 11309
dne 11310
intro 11311
gen 11312
gen 11313
gen 11314
mp 4489 11273 11315
intro 11316
= 4468 117
imp 11318 89
all 11319
imp 11320 89
+ 117 151
= 4468 11322
imp 11323 89
all 11324
imp 11325 89
= 4468 151
imp 11327 89
all 11328
imp 11329 89
= 4555 10015
imp 11331 89
all 11332
imp 11333 89
= 4555 132
imp 11335 89
all 11336
imp 11337 89
imp 11334 11338
imp 10058 11339
= 4712 18
imp 11341 89
all 11342
imp 11343 89
= 4712 17
imp 11345 89
all 11346
imp 11347 89
imp 11344 11348
imp 10099 11349
all 11350
spec 4448 117 4973
spec 11351 17 11352
spec 11340 153 11353
= 153 153
spec 11328 5 4973
refl 153
law 11357
mp 11355 11356 11358
intro 11359
mp 11330 11354 11360
= 243 4450
spec 11324 1 4973
= 4466 1
= 1 11322
refl 4450
law 11366
subst 11365 4450 4451 4973 11367
+ 0 4466
= 1 11369
= 11369 1
+ 0 2914
spec 3 2914 4973
= 11369 2
* 1 132
= 4468 11375
spec 66 117 4973
spec 11376 1 11377
refl 4451
law 11379
subst 11374 243 2914 11378 11380
subst 11371 11372 2914 11373 11381
subst 11370 4451 2914 11382 11380
subst 11364 2914 4451 11383 11378
subst 11364 4451 4450 11368 11384
mp 11362 11363 11385
intro 11386
mp 11326 11361 11387
mp 11321 4973 11388
intro 11389
gen 11390
mp 4454 4973 11391
intro 11392
dne 11393
mp 247 4973 11394
intro 11395
gen 11396
mp 4457 4973 11397
intro 11398
dne 11399
intro 11400
gen 11401
gen 11402
mp 4465 11317 11403
intro 11404
= 243 9855
imp 11406 89
all 11407
imp 11408 89
= 4468 17
imp 11410 89
all 11411
imp 11412 89
= 4468 18
imp 11414 89
all 11415
imp 11416 89
imp 11417 8413
imp 11413 11418
= 4555 17
imp 11420 89
all 11421
imp 11422 89
= 4555 18
imp 11424 89
all 11425
imp 11426 89
imp 11427 10058
imp 11423 11428
all 11429
spec 4443 17 4973
spec 11430 1 11431
spec 11419 5 11432
mp 4439 11433 4973
spec 7341 1 7342
subst 8413 8 13 11435 4973
mp 11409 11434 11436
intro 11437
intro 11438
gen 11439
gen 11440
gen 11441
mp 4449 11405 11442
intro 11443
= 4468 4586
imp 11445 89
all 11446
= 4555 117
imp 11448 89
all 11449
imp 11450 89
+ 10227 1
= 11452 132
imp 11453 89
all 11454
imp 11455 89
refl 17
law 11457
subst 4347 17 0 4973 11458
spec 92 132 4973
subst 10099 0 17 11459 11460
intro 11461
= 118 0
imp 11463 89
all 11464
imp 11465 89
spec 4430 17 4973
+ 0 132
= 9958 11468
imp 11469 89
all 11470
imp 11471 89
+ 0 5
= 10430 11473
imp 11474 89
all 11475
imp 11476 89
= 133 0
imp 11478 89
all 11479
imp 11480 89
imp 11477 11481
+ 480 1
= 11483 18
imp 11484 89
all 11485
imp 11486 89
imp 11487 10609
all 11488
spec 171 17 4973
spec 11489 0 11490
spec 11482 117 11491
= 11452 11468
imp 11493 89
all 11494
imp 11495 89
= 9958 10227
imp 11497 89
all 11498
imp 11499 89
+ 369 132
= 9972 11501
imp 11502 89
all 11503
imp 11504 89
+ 11501 1
= 11506 5
imp 11507 89
all 11508
imp 11509 89
imp 11510 9984
imp 11505 11511
+ 0 117
spec 9999 4586 10000
spec 11512 11513 11514
= 4554 4586
= 9957 1
imp 11517 9984
spec 115 4554 4973
spec 11518 4586 11519
= 1 10227
spec 9719 17 9720
refl 4586
law 11523
subst 11521 4586 4554 11522 11524
mp 11516 11520 11525
mp 11500 11515 11526
= 133 11468
imp 11528 89
all 11529
imp 11530 89
= 11506 369
imp 11532 89
all 11533
imp 11534 89
imp 10014 11510
imp 11535 11536
+ 2472 1
= 11538 17
imp 11539 89
all 11540
imp 11541 89
= 11538 5
imp 11543 89
all 11544
imp 11545 89
imp 113 11546
imp 11542 11547
all 11548
spec 130 4586 4973
spec 11549 117 11550
spec 11537 11513 11551
mp 11456 11552 4973
= 117 11513
imp 8559 10014
spec 115 117 4973
spec 11555 11513 11556
= 1 11468
spec 3 117 4973
refl 11513
law 11560
subst 11558 11513 117 11559 11561
mp 11554 11557 11562
mp 11531 11553 11563
mp 11496 11527 11564
mp 11472 11492 11565
mp 11466 11467 11566
mp 738 11462 11567
intro 11568
= 8554 132
imp 11570 89
all 11571
imp 11572 89
= 11452 4552
imp 11574 89
all 11575
imp 11576 89
= 11506 10382
imp 11578 89
all 11579
imp 11580 89
+ 10382 1
= 11582 5
imp 11583 89
all 11584
imp 11585 89
imp 11586 11510
imp 11581 11587
spec 11549 4468 11550
spec 11588 117 11589
= 4586 4468
= 10227 1
imp 11592 11510
spec 115 4586 4973
spec 11593 4468 11594
= 1 4552
refl 4468
law 11597
subst 11596 4468 4586 4973 11598
mp 11591 11595 11599
mp 11577 11590 11600
= 10734 132
imp 11602 89
all 11603
imp 11604 89
= 8554 8548
imp 11606 89
all 11607
imp 11608 89
= 11582 8569
imp 11610 89
all 11611
imp 11612 89
+ 8569 1
= 11614 5
imp 11615 89
all 11616
imp 11617 89
imp 11618 11586
imp 11613 11619
+ 9328 1
= 11621 17
imp 11622 89
all 11623
imp 11624 89
= 11621 5
imp 11626 89
all 11627
imp 11628 89
imp 113 11629
imp 11625 11630
all 11631
spec 130 4468 4973
spec 11632 4466 11633
spec 11620 117 11634
= 9381 517
imp 11636 89
all 11637
imp 11638 89
= 11582 4710
imp 11640 89
all 11641
imp 11642 89
imp 113 11643
imp 11639 11644
= 9628 524
imp 11646 89
all 11647
imp 11648 89
+ 9336 1
= 11650 8317
imp 11651 89
all 11652
imp 11653 89
imp 113 11654
imp 11649 11655
all 11656
= 9683 117
imp 11658 89
all 11659
imp 11660 89
+ 9333 1
= 11662 153
imp 11663 89
all 11664
imp 11665 89
imp 113 11666
imp 11661 11667
all 11668
all 11669
spec 162 132 4973
spec 11670 132 11671
spec 11657 1 11672
spec 11645 5 11673
spec 97 132 4973
mp 10025 11674 11675
imp 277 269
spec 211 5 4973
spec 11677 1 11678
mp 205 11679 4973
mp 209 11676 11680
mp 11609 11635 11681
= 4466 117
= 8548 1
imp 11684 11618
spec 115 4466 4973
spec 11685 117 11686
mp 11683 11687 4973
mp 11605 11682 11688
mp 11573 11601 11689
mp 11456 11569 11690
mp 11451 4973 11691
intro 11692
= 4712 132
imp 11694 89
all 11695
imp 11696 89
spec 11695 1 4973
= 9826 10227
+ 1 4710
= 11700 9718
= 4710 132
imp 11701 11702
+ 1 9336
= 11704 13
= 9336 5
imp 11705 11706
all 11707
spec 46 4555 4973
spec 11708 117 11709
spec 11703 132 11710
= 4711 1
+ 8548 4555
+ 8569 4710
= 11714 1
* 369 25
* 517 140
= 11717 1
= 11717 4712
refl 11716
law 11720
subst 11719 25 5 4973 11721
subst 11718 4552 10227 4973 11722
= 1 11717
* 517 118
+ 8569 4712
= 11725 11726
* 524 8
+ 8317 8319
= 11728 11729
all 11730
spec 74 369 4973
spec 11731 17 11732
spec 11727 1 11733
subst 11724 11716 11713 11734 11721
subst 11715 11716 10227 11723 11735
= 4711 11700
= 1 8569
refl 8548
law 11739
subst 11738 8548 132 4973 11740
refl 9826
law 11742
subst 11737 132 8548 11741 11743
subst 11712 11713 10227 11736 11744
mp 11699 11711 11745
mp 11448 11698 11746
intro 11747
mp 11697 4973 11748
intro 11749
gen 11750
mp 112 4973 11751
intro 11752
dne 11753
mp 11451 4973 11754
intro 11755
mp 205 11693 11756
intro 11757
dne 11758
mp 11451 4973 11759
intro 11760
gen 11761
mp 11447 4973 11762
intro 11763
dne 11764
mp 11413 4973 11765
intro 11766
gen 11767
mp 246 4973 11768
intro 11769
dne 11770
intro 11771
intro 11772
gen 11773
gen 11774
gen 11775
mp 4444 11444 11776
intro 11777
spec 219 1 4973
spec 218 0 11779
mp 4429 11780 4973
mp 102 11781 10624
intro 11782
gen 11783
mp 4431 11778 11784
intro 11785
spec 7663 1 4973
subst 4106 5 4411 4973 7128
subst 6648 4411 5 11788 6698
mp 4416 11787 11789
intro 11790
mp 7665 4973 11791
intro 11792
gen 11793
mp 4414 4973 11794
intro 11795
dne 11796
intro 11797
mp 4420 4973 11798
spec 4911 1 4973
subst 7611 4394 5 4973 6696
subst 4510 4394 4411 6698 11801
mp 4412 11800 11802
intro 11803
mp 4913 4973 11804
intro 11805
gen 11806
mp 4418 4973 11807
intro 11808
dne 11809
intro 11810
mp 4421 11799 11811
intro 11812
gen 11813
mp 4425 11786 11814
intro 11815
= 8 51
imp 11817 89
all 11818
imp 11819 89
spec 218 51 11779
spec 257 1 4973
spec 256 51 11822
mp 4403 4973 4973
intro 11824
intro 11825
mp 4405 4973 11826
intro 11827
dne 11828
spec 225 51 4973
mp 4389 11829 11830
mp 4393 4973 4973
intro 11832
intro 11833
mp 4401 11831 11834
intro 11835
dne 11836
mp 4393 11823 11837
mp 11820 11821 11838
mp 234 11839 10629
intro 11840
intro 11841
gen 11842
gen 11843
mp 4410 11816 11844
intro 11845
= 4302 132
imp 11847 89
imp 428 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
imp 11853 89
all 11854
imp 11855 89
imp 234 11856
spec 4314 5 4973
spec 11857 1 11858
mp 234 11859 10629
imp 4360 89
all 11861
imp 11862 89
imp 10730 89
all 11864
imp 11865 89
spec 11864 1 4973
imp 4325 10730
imp 4508 10757
all 11869
imp 10851 10784
all 11871
all 11872
spec 4364 117 4973
spec 11873 17 11874
spec 11870 5 11875
spec 11868 1 11876
mp 4306 11877 4973
mp 4360 11867 11878
intro 11879
mp 11866 4973 11880
intro 11881
gen 11882
mp 4308 4973 11883
intro 11884
dne 11885
mp 11863 4973 11886
intro 11887
gen 11888
mp 4311 11860 11889
intro 11890
dne 11891
mp 4381 4973 11892
intro 11893
= 5 5
imp 196 11895
+ 59 17
= 11897 17
imp 11898 89
all 11899
imp 11900 89
imp 11901 89
imp 191 11902
imp 11903 89
imp 234 11904
imp 11905 89
imp 11896 11906
imp 11907 89
spec 4379 5 4973
intro 7128
mp 11896 4973 11910
spec 7732 1 7733
mp 234 11912 4973
mp 7730 11913 10140
intro 11914
dne 11915
intro 11916
mp 11905 11911 11917
intro 11918
mp 11908 11909 11919
intro 11920
mp 4381 4973 11921
intro 11922
mp 197 11894 11923
intro 11924
dne 11925
gen 11926
gen 11927
mp 4383 11846 11928
intro 11929
spec 7732 17 7733
= 221 173
imp 11932 89
all 11933
imp 11934 89
imp 191 234
imp 11935 11936
spec 8044 198 8045
spec 11937 17 11938
spec 8052 1 8053
mp 102 11940 10624
mp 225 11939 11941
mp 428 4973 4973
intro 11943
intro 11944
mp 4305 4973 11945
intro 11946
dne 11947
mp 428 11942 11948
mp 498 11931 11949
mp 8752 11950 11459
intro 11951
dne 11952
intro 11953
mp 4348 4973 11954
mp 428 4973 11948
spec 4351 5 4973
mp 4305 4973 10866
intro 11958
dne 11959
mp 4303 11957 11960
intro 11961
mp 4353 11956 11962
intro 11963
intro 11964
mp 4357 11955 11965
intro 11966
intro 11967
gen 11968
gen 11969
gen 11970
gen 11971
mp 4365 11930 11972
intro 11973
imp 10669 89
imp 4508 89
all 11976
imp 11977 89
imp 364 11978
imp 11979 89
imp 8177 11980
imp 11981 89
imp 11982 89
all 11983
imp 11984 89
spec 11983 5 4973
imp 4325 10841
imp 4508 10745
all 11988
imp 10851 10771
all 11990
all 11991
spec 4336 117 4973
spec 11992 17 11993
spec 11989 5 11994
spec 11987 1 11995
mp 4306 11996 4973
mp 4332 11986 11997
intro 11998
mp 11985 4973 11999
intro 12000
gen 12001
mp 4308 4973 12002
intro 12003
dne 12004
mp 11975 4973 12005
intro 12006
gen 12007
mp 4311 11860 12008
intro 12009
dne 12010
mp 4344 4973 12011
intro 12012
imp 196 8442
+ 8497 1
= 12015 17
imp 12016 89
imp 384 12017
imp 12018 89
imp 12019 89
all 12020
imp 12021 89
imp 234 12022
imp 12023 89
imp 12014 12024
imp 12025 89
spec 4342 0 4973
mp 12014 4973 8494
mp 12023 12028 11917
intro 12029
mp 12026 12027 12030
intro 12031
mp 4344 4973 12032
intro 12033
mp 197 12013 12034
intro 12035
dne 12036
gen 12037
gen 12038
mp 4346 11974 12039
intro 12040
mp 4316 4973 11954
spec 4326 1 4973
mp 4306 12043 4973
intro 12044
intro 12045
mp 4329 12042 12046
intro 12047
intro 12048
gen 12049
gen 12050
gen 12051
gen 12052
mp 4337 12041 12053
intro 12054
spec 342 1 4973
mp 234 12056 4973
imp 10663 89
all 12058
imp 12059 89
imp 10675 89
all 12061
imp 12062 89
subst 4106 5 198 4973 7128
= 7 173
imp 12065 89
all 12066
imp 12067 89
+ 11092 5
= 12069 132
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
imp 12068 12074
imp 12075 89
imp 12076 89
all 12077
spec 305 1 4973
spec 304 17 12079
= 7 566
imp 12081 89
all 12082
imp 12083 89
+ 4209 1
= 12085 369
imp 12086 89
imp 12084 12087
imp 12088 89
imp 12089 89
all 12090
imp 12091 89
imp 12092 89
all 12093
imp 12094 89
= 7 568
imp 12096 89
all 12097
imp 12098 89
+ 573 1
= 12100 517
imp 12101 89
imp 12099 12102
imp 12103 89
imp 12104 89
all 12105
imp 12106 89
imp 12107 89
all 12108
imp 12109 89
spec 12108 1 4973
imp 591 12071
imp 12112 89
spec 12090 5 4973
mp 591 4973 4973
mp 12070 12115 4973
intro 12116
mp 12113 12114 12117
intro 12118
mp 12092 12111 12119
intro 12120
mp 12110 4973 12121
intro 12122
gen 12123
mp 12072 4973 12124
intro 12125
dne 12126
intro 12127
mp 12073 4973 4973
intro 12129
intro 12130
mp 12075 4973 12131
intro 12132
dne 12133
mp 12073 12128 12134
intro 12135
mp 12068 4973 4973
intro 12137
intro 12138
mp 12075 4973 12139
intro 12140
dne 12141
mp 12068 12136 12142
intro 12143
mp 12076 12144 4973
mp 12095 4973 12145
intro 12146
gen 12147
mp 12078 12080 12148
intro 12149
dne 12150
subst 12063 198 5 12064 12151
mp 12060 4973 12152
intro 12153
gen 12154
mp 201 12057 12155
intro 12156
dne 12157
intro 12158
gen 12159
gen 12160
mp 4315 12055 12161
intro 12162
imp 4250 4883
imp 12164 89
imp 12165 89
all 12166
imp 12167 89
imp 12168 89
all 12169
imp 12170 89
imp 12171 89
all 12172
imp 12173 89
imp 12174 89
all 12175
imp 12176 89
imp 12177 89
all 12178
imp 12179 89
imp 12180 89
all 12181
imp 12182 89
imp 12183 89
all 12184
imp 12185 89
imp 12186 89
all 12187
imp 12188 89
imp 12189 757
all 12190
all 12191
imp 4300 12192
all 12193
imp 4250 4015
imp 12195 89
imp 12196 89
all 12197
imp 12198 89
imp 12199 89
all 12200
imp 12201 89
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
all 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
imp 12211 89
all 12212
imp 12213 89
imp 12214 89
all 12215
imp 12216 89
imp 12217 89
all 12218
imp 12219 89
imp 12220 757
all 12221
all 12222
ind 4300
imp 688 4205
all 12225
all 12226
= 2747 671
imp 12228 89
all 12229
imp 12230 89
+ 676 51
= 17 12232
imp 12233 89
all 12234
imp 12235 89
imp 12236 89
imp 12231 12237
imp 12238 89
imp 12239 89
imp 12227 12240
imp 12241 89
imp 12242 89
imp 2762 12243
imp 12244 89
imp 12245 89
all 12246
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
imp 12227 3953
imp 12252 89
imp 12253 89
imp 2762 12254
imp 12255 89
imp 12256 89
all 12257
imp 12258 89
imp 12259 89
all 12260
imp 12261 89
imp 924 4205
all 12263
all 12264
imp 12265 2938
imp 12266 89
imp 12267 89
imp 2762 12268
imp 12269 89
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
all 12274
imp 12275 89
imp 12265 2902
imp 12277 89
imp 12278 89
imp 2762 12279
imp 12280 89
imp 12281 89
all 12282
imp 12283 89
imp 12284 89
all 12285
imp 12286 89
imp 12287 109
imp 12276 12288
imp 2066 4205
all 12290
all 12291
* 854 5
s 12293
= 567 12294
imp 12295 89
all 12296
imp 12297 89
* 1 12294
+ 12299 132
= 17 12300
imp 12301 89
all 12302
imp 12303 89
imp 12304 89
imp 12298 12305
imp 12306 89
imp 12307 89
imp 12292 12308
imp 12309 89
imp 12310 89
imp 2762 12311
imp 12312 89
imp 12313 89
all 12314
imp 12315 89
imp 12316 89
all 12317
imp 12318 89
= 670 12294
imp 12320 89
all 12321
imp 12322 89
+ 12299 117
= 17 12324
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
imp 12323 12329
imp 12330 89
imp 12331 89
imp 12292 12332
imp 12333 89
imp 12334 89
imp 2762 12335
imp 12336 89
imp 12337 89
all 12338
imp 12339 89
imp 12340 89
all 12341
imp 12342 89
imp 12343 109
imp 12319 12344
all 12345
all 12289
all 12347
spec 2954 51 4973
spec 12348 5 12349
spec 12346 1 12350
spec 12289 51 12351
imp 4009 3594
imp 12353 89
imp 12354 89
imp 384 12355
imp 12356 89
imp 12357 89
imp 4250 12358
imp 12359 89
imp 12360 89
all 12361
imp 12362 89
imp 12363 89
all 12364
imp 12365 89
imp 12366 89
all 12367
imp 12368 89
imp 12369 89
all 12370
imp 12371 89
imp 12372 89
all 12373
imp 12374 89
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
all 12379
imp 12380 89
imp 12381 89
all 12382
imp 12383 89
imp 12384 12287
imp 12220 12262
all 12386
spec 4044 51 4973
spec 12387 5 12388
spec 12385 1 12389
mp 12220 12390 4973
mp 12262 12352 12391
spec 4235 5 4973
mp 12251 12392 12393
intro 12394
gen 12395
gen 12396
mp 12223 12224 12397
imp 4250 5703
imp 12399 89
imp 12400 89
all 12401
imp 12402 89
imp 12403 89
all 12404
imp 12405 89
imp 12406 89
all 12407
imp 12408 89
imp 12409 89
all 12410
imp 12411 89
imp 12412 89
all 12413
imp 12414 89
imp 12415 89
all 12416
imp 12417 89
imp 12418 89
all 12419
imp 12420 89
imp 12421 89
all 12422
imp 12423 89
imp 12424 757
all 12425
imp 12191 12426
all 12427
imp 4250 5763
imp 12429 89
imp 12430 89
all 12431
imp 12432 89
imp 12433 89
all 12434
imp 12435 89
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
all 12443
imp 12444 89
imp 12445 89
all 12446
imp 12447 89
imp 12448 89
all 12449
imp 12450 89
imp 12451 89
all 12452
imp 12453 89
imp 12454 757
all 12455
ind 12191
imp 4250 5808
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
imp 12462 89
all 12463
imp 12464 89
imp 12465 89
all 12466
imp 12467 89
imp 12468 89
all 12469
imp 12470 89
imp 12471 89
all 12472
imp 12473 89
imp 12474 89
all 12475
imp 12476 89
imp 12477 89
all 12478
imp 12479 89
imp 12480 89
all 12481
imp 12482 89
imp 12483 757
imp 4250 3851
imp 12485 89
imp 12486 89
all 12487
imp 12488 89
imp 12489 89
all 12490
imp 12491 89
imp 12492 89
all 12493
imp 12494 89
imp 12495 89
all 12496
imp 12497 89
imp 12498 89
all 12499
imp 12500 89
imp 12501 89
all 12502
imp 12503 89
imp 12504 89
all 12505
imp 12506 89
imp 12507 89
all 12508
imp 12509 89
imp 12510 757
all 12511
spec 3880 51 4973
spec 12512 6 12513
spec 12484 1 12514
mp 12454 12515 4973
intro 12516
gen 12517
mp 12456 12457 12518
imp 4250 5911
imp 12520 89
imp 12521 89
all 12522
imp 12523 89
imp 12524 89
all 12525
imp 12526 89
imp 12527 89
all 12528
imp 12529 89
imp 12530 89
all 12531
imp 12532 89
imp 12533 89
all 12534
imp 12535 89
imp 12536 89
all 12537
imp 12538 89
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
all 12543
imp 12544 89
imp 4250 5956
imp 12546 89
imp 12547 89
all 12548
imp 12549 89
imp 12550 89
all 12551
imp 12552 89
imp 12553 89
all 12554
imp 12555 89
imp 12556 89
all 12557
imp 12558 89
imp 12559 89
all 12560
imp 12561 89
imp 12562 89
all 12563
imp 12564 89
imp 12565 89
all 12566
imp 12567 89
imp 12568 89
all 12569
imp 12570 89
imp 12571 89
imp 12545 12572
imp 12573 89
imp 12574 89
all 12575
imp 4250 5993
imp 12577 89
imp 12578 89
all 12579
imp 12580 89
imp 12581 89
all 12582
imp 12583 89
imp 12584 89
all 12585
imp 12586 89
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
all 12591
imp 12592 89
imp 12593 89
all 12594
imp 12595 89
imp 12596 89
all 12597
imp 12598 89
imp 12599 89
all 12600
imp 12601 89
imp 4250 6044
imp 12603 89
imp 12604 89
all 12605
imp 12606 89
imp 12607 89
all 12608
imp 12609 89
imp 12610 89
all 12611
imp 12612 89
imp 12613 89
all 12614
imp 12615 89
imp 12616 89
all 12617
imp 12618 89
imp 12619 89
all 12620
imp 12621 89
imp 12622 89
all 12623
imp 12624 89
imp 12625 89
all 12626
imp 12627 89
imp 4250 6089
imp 12629 89
imp 12630 89
all 12631
imp 12632 89
imp 12633 89
all 12634
imp 12635 89
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
all 12640
imp 12641 89
imp 12642 89
all 12643
imp 12644 89
imp 12645 89
all 12646
imp 12647 89
imp 12648 89
all 12649
imp 12650 89
imp 12651 89
all 12652
imp 12653 89
imp 12654 89
imp 12628 12655
imp 12656 89
imp 12657 89
all 12658
imp 12659 89
imp 12602 12660
imp 4250 6128
imp 12662 89
imp 12663 89
all 12664
imp 12665 89
imp 12666 89
all 12667
imp 12668 89
imp 12669 89
all 12670
imp 12671 89
imp 12672 89
all 12673
imp 12674 89
imp 12675 89
all 12676
imp 12677 89
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
all 12682
imp 12683 89
imp 12684 89
all 12685
imp 12686 89
imp 4250 6176
imp 12688 89
imp 12689 89
all 12690
imp 12691 89
imp 12692 89
all 12693
imp 12694 89
imp 12695 89
all 12696
imp 12697 89
imp 12698 89
all 12699
imp 12700 89
imp 12701 89
all 12702
imp 12703 89
imp 12704 89
all 12705
imp 12706 89
imp 12707 89
all 12708
imp 12709 89
imp 12710 89
all 12711
imp 12712 89
imp 4250 6221
imp 12714 89
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
all 12722
imp 12723 89
imp 12724 89
all 12725
imp 12726 89
imp 12727 89
all 12728
imp 12729 89
imp 12730 89
all 12731
imp 12732 89
imp 12733 89
all 12734
imp 12735 89
imp 12736 89
all 12737
imp 12738 89
imp 12739 89
imp 12713 12740
imp 12741 89
imp 12742 89
all 12743
imp 12744 89
imp 12687 12745
all 12746
imp 4250 3565
imp 12748 89
imp 12749 89
all 12750
imp 12751 89
imp 12752 89
all 12753
imp 12754 89
imp 12755 89
all 12756
imp 12757 89
imp 12758 89
all 12759
imp 12760 89
imp 12761 89
all 12762
imp 12763 89
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
all 12768
imp 12769 89
imp 12770 89
all 12771
imp 12772 89
imp 4250 3600
imp 12774 89
imp 12775 89
all 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
all 12785
imp 12786 89
imp 12787 89
all 12788
imp 12789 89
imp 12790 89
all 12791
imp 12792 89
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
imp 4250 3635
imp 12800 89
imp 12801 89
all 12802
imp 12803 89
imp 12804 89
all 12805
imp 12806 89
imp 12807 89
all 12808
imp 12809 89
imp 12810 89
all 12811
imp 12812 89
imp 12813 89
all 12814
imp 12815 89
imp 12816 89
all 12817
imp 12818 89
imp 12819 89
all 12820
imp 12821 89
imp 12822 89
all 12823
imp 12824 89
imp 12825 89
imp 12799 12826
imp 12827 89
imp 12828 89
all 12829
imp 12830 89
imp 12773 12831
all 12832
all 12833
spec 3671 51 4973
spec 12834 6343 12835
spec 12747 5 12836
spec 12661 1 12837
mp 12424 12838 4973
imp 4250 6796
imp 12840 89
imp 12841 89
all 12842
imp 12843 89
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
all 12848
imp 12849 89
imp 12850 89
all 12851
imp 12852 89
imp 12853 89
all 12854
imp 12855 89
imp 12856 89
all 12857
imp 12858 89
imp 12859 89
all 12860
imp 12861 89
imp 12862 89
all 12863
imp 12864 89
imp 4250 6828
imp 12866 89
imp 12867 89
all 12868
imp 12869 89
imp 12870 89
all 12871
imp 12872 89
imp 12873 89
all 12874
imp 12875 89
imp 12876 89
all 12877
imp 12878 89
imp 12879 89
all 12880
imp 12881 89
imp 12882 89
all 12883
imp 12884 89
imp 12885 89
all 12886
imp 12887 89
imp 12888 89
all 12889
imp 12890 89
imp 12891 757
imp 6215 3394
imp 12893 89
imp 12894 89
imp 384 12895
imp 12896 89
imp 12897 89
imp 4250 12898
imp 12899 89
imp 12900 89
all 12901
imp 12902 89
imp 12903 89
all 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
imp 12909 89
all 12910
imp 12911 89
imp 12912 89
all 12913
imp 12914 89
imp 12915 89
all 12916
imp 12917 89
imp 12918 89
all 12919
imp 12920 89
imp 12921 89
all 12922
imp 12923 89
imp 12924 757
all 12925
spec 12926 51 4973
spec 12892 5 12927
imp 4250 6443
imp 12929 89
imp 12930 89
all 12931
imp 12932 89
imp 12933 89
all 12934
imp 12935 89
imp 12936 89
all 12937
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
imp 12942 89
all 12943
imp 12944 89
imp 12945 89
all 12946
imp 12947 89
imp 12948 89
all 12949
imp 12950 89
imp 12951 89
all 12952
imp 12953 89
imp 12628 757
spec 12955 1 4973
mp 12545 12956 4973
subst 12954 1 51 12957 4973
mp 12865 12928 12958
intro 12959
mp 12571 4973 4973
intro 12961
intro 12962
mp 12573 4973 12963
intro 12964
dne 12965
mp 12571 12960 12966
intro 12967
mp 12545 4973 4973
intro 12969
intro 12970
mp 12573 4973 12971
intro 12972
dne 12973
mp 12545 12968 12974
intro 12975
mp 12574 12976 4973
mp 6353 4973 12977
intro 12978
gen 12979
mp 12576 12839 12980
intro 12981
dne 12982
intro 12983
gen 12984
intro 12985
gen 12986
mp 12428 12519 12987
intro 12988
gen 12989
mp 12194 12398 12990
mp 4301 12163 12991
intro 12992
= 174 568
imp 12994 89
all 12995
imp 12996 89
imp 12997 4205
all 12998
all 12999
s 288
* 13001 5
s 13002
= 2747 13003
imp 13004 89
all 13005
imp 13006 89
* 1 13003
+ 13008 51
= 17 13009
imp 13010 89
all 13011
imp 13012 89
imp 13013 89
imp 13007 13014
imp 13015 89
imp 13016 89
imp 13000 13017
imp 13018 89
imp 13019 89
imp 2762 13020
imp 13021 89
imp 13022 89
all 13023
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
imp 4235 13028
all 13029
imp 2766 4205
all 13031
all 13032
imp 13033 3901
imp 13034 89
imp 13035 89
imp 2762 13036
imp 13037 89
imp 13038 89
all 13039
imp 13040 89
imp 13041 89
all 13042
imp 13043 89
ind 4235
spec 3912 51 4973
mp 13044 13045 13046
imp 2820 4205
all 13048
all 13049
imp 13050 2856
imp 13051 89
imp 13052 89
imp 2762 13053
imp 13054 89
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
* 117 51
s 13062
+ 13063 1
= 13064 2842
imp 13065 89
all 13066
imp 13067 89
+ 2847 13062
= 17 13069
imp 13070 89
all 13071
imp 13072 89
imp 13073 89
imp 13068 13074
imp 13075 89
imp 13076 89
imp 13050 13077
imp 13078 89
imp 13079 89
imp 2762 13080
imp 13081 89
imp 13082 89
all 13083
imp 13084 89
imp 13085 89
all 13086
imp 13087 89
imp 12262 13088
all 13089
spec 3994 51 4973
spec 13090 1 13091
spec 13089 51 13092
mp 4235 13093 4973
subst 13061 7295 51 7309 13094
intro 13095
gen 13096
mp 13030 13047 13097
mp 4236 12993 13098
intro 13099
imp 4058 4153
imp 13101 89
imp 13102 89
imp 384 13103
imp 13104 89
imp 13105 89
imp 4126 13106
imp 13107 89
imp 13108 89
all 13109
imp 13110 89
imp 13111 89
all 13112
imp 13113 89
imp 13114 89
all 13115
imp 13116 89
imp 13117 89
all 13118
imp 13119 89
imp 13120 89
all 13121
imp 13122 89
imp 13123 89
all 13124
imp 13125 89
imp 13126 89
all 13127
imp 13128 89
imp 13129 89
all 13130
imp 13131 89
imp 13132 4186
all 13133
imp 4188 13134
all 13135
imp 3085 4153
imp 13137 89
imp 13138 89
imp 384 13139
imp 13140 89
imp 13141 89
imp 4126 13142
imp 13143 89
imp 13144 89
all 13145
imp 13146 89
imp 13147 89
all 13148
imp 13149 89
imp 13150 89
all 13151
imp 13152 89
imp 13153 89
all 13154
imp 13155 89
imp 13156 89
all 13157
imp 13158 89
imp 13159 89
all 13160
imp 13161 89
imp 13162 89
all 13163
imp 13164 89
imp 13165 89
all 13166
imp 13167 89
imp 13168 4186
all 13169
ind 4188
+ 747 747
= 13172 1
+ 51 6649
+ 51 13174
= 3996 1
+ 13174 51
= 13177 1
+ 6649 51
+ 51 13179
= 13180 221
+ 6649 1
+ 51 221
= 13182 13183
spec 6550 51 6551
spec 13184 51 13185
refl 13180
law 13187
subst 13181 13179 13174 13186 13188
+ 13174 1
+ 51 13182
= 13190 13191
spec 6550 6649 6551
spec 13192 51 13193
subst 13178 13180 13175 13189 13194
s 13174
= 1 13177
+ 13174 0
s 13198
= 13199 198
add0 13174
law 13201
refl 13199
law 13203
subst 13200 13198 13174 13202 13204
addS 13174 0
law 13206
subst 13178 13199 13196 13205 13207
refl 13177
law 13209
subst 13197 13177 13196 13208 13210
= 3996 198
= 751 1
s 6649
= 1 13179
= 13179 1
+ 6649 0
s 13217
= 13218 198
add0 6649
law 13220
refl 13218
law 13222
subst 13219 13217 6649 13221 13223
addS 6649 0
law 13225
subst 13216 13218 13214 13224 13226
refl 13179
law 13228
subst 13215 13179 13214 13227 13229
= 751 198
refl 751
law 13232
subst 13231 747 6649 6694 13233
subst 13213 13214 13179 13230 13234
subst 13213 13179 13174 13186 13235
refl 3996
law 13237
subst 13212 751 13174 13236 13238
subst 13176 13196 13177 13211 13239
subst 13176 13177 13175 13195 13240
subst 4186 3996 13175 13241 13238
+ 6649 6649
spec 13184 6649 13185
+ 6649 747
= 13245 13182
refl 13245
law 13247
subst 13246 747 6649 6694 13248
+ 1 747
= 13172 13250
refl 13172
law 13252
subst 13251 747 6649 6694 13253
subst 13173 13245 13243 13249 13254
subst 13173 13243 13175 13244 13255
subst 13173 13175 3996 13242 13256
= 1 13172
imp 13168 13258
imp 4126 3727
imp 13260 89
imp 13261 89
all 13262
imp 13263 89
imp 13264 89
all 13265
imp 13266 89
imp 13267 89
all 13268
imp 13269 89
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
all 13274
imp 13275 89
imp 13276 89
all 13277
imp 13278 89
imp 13279 89
all 13280
imp 13281 89
imp 13282 89
all 13283
imp 13284 89
+ 747 5
= 1 13286
imp 13285 13287
all 13288
spec 3757 747 4973
spec 13289 747 13290
spec 13259 1 13291
mp 13168 13292 4973
subst 109 13172 3996 13257 13293
intro 13294
gen 13295
mp 13170 13171 13296
+ 4251 1
= 13298 2973
imp 13299 89
all 13300
imp 13301 89
+ 2978 3427
= 695 13303
imp 13304 89
all 13305
imp 13306 89
imp 13307 89
imp 13302 13308
imp 13309 89
imp 13310 4073
imp 13311 89
imp 13312 89
imp 384 13313
imp 13314 89
imp 13315 89
imp 4126 13316
imp 13317 89
imp 13318 89
all 13319
imp 13320 89
imp 13321 89
all 13322
imp 13323 89
imp 13324 89
all 13325
imp 13326 89
imp 13327 89
all 13328
imp 13329 89
imp 13330 89
all 13331
imp 13332 89
imp 13333 89
all 13334
imp 13335 89
imp 13336 89
all 13337
imp 13338 89
imp 13339 89
all 13340
imp 13341 89
imp 3542 3629
imp 13343 89
imp 13344 89
imp 384 13345
imp 13346 89
imp 13347 89
imp 4126 13348
imp 13349 89
imp 13350 89
all 13351
imp 13352 89
imp 13353 89
all 13354
imp 13355 89
imp 13356 89
all 13357
imp 13358 89
imp 13359 89
all 13360
imp 13361 89
imp 13362 89
all 13363
imp 13364 89
imp 13365 89
all 13366
imp 13367 89
imp 13368 89
all 13369
imp 13370 89
imp 13371 89
all 13372
imp 13373 89
imp 13374 89
imp 13342 13375
imp 13376 89
imp 13377 89
all 13378
imp 13310 4153
imp 13380 89
imp 13381 89
imp 384 13382
imp 13383 89
imp 13384 89
imp 4126 13385
imp 13386 89
imp 13387 89
all 13388
imp 13389 89
imp 13390 89
all 13391
imp 13392 89
imp 13393 89
all 13394
imp 13395 89
imp 13396 89
all 13397
imp 13398 89
imp 13399 89
all 13400
imp 13401 89
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
all 13409
imp 13410 89
+ 5890 1
= 13412 2973
imp 13413 89
all 13414
imp 13415 89
+ 2978 3290
= 695 13417
imp 13418 89
all 13419
imp 13420 89
imp 13421 89
imp 13416 13422
imp 13423 89
imp 13424 4073
imp 13425 89
imp 13426 89
imp 384 13427
imp 13428 89
imp 13429 89
imp 4126 13430
imp 13431 89
imp 13432 89
all 13433
imp 13434 89
imp 13435 89
all 13436
imp 13437 89
imp 13438 89
all 13439
imp 13440 89
imp 13441 89
all 13442
imp 13443 89
imp 13444 89
all 13445
imp 13446 89
imp 13447 89
all 13448
imp 13449 89
imp 13450 89
all 13451
imp 13452 89
imp 13453 89
all 13454
imp 13455 89
imp 3303 3629
imp 13457 89
imp 13458 89
imp 384 13459
imp 13460 89
imp 13461 89
imp 4126 13462
imp 13463 89
imp 13464 89
all 13465
imp 13466 89
imp 13467 89
all 13468
imp 13469 89
imp 13470 89
all 13471
imp 13472 89
imp 13473 89
all 13474
imp 13475 89
imp 13476 89
all 13477
imp 13478 89
imp 13479 89
all 13480
imp 13481 89
imp 13482 89
all 13483
imp 13484 89
imp 13485 89
all 13486
imp 13487 89
imp 13488 89
imp 13456 13489
imp 13490 89
imp 13491 89
all 13492
imp 13493 89
imp 13411 13494
imp 13424 3559
imp 13496 89
imp 13497 89
imp 384 13498
imp 13499 89
imp 13500 89
imp 4126 13501
imp 13502 89
imp 13503 89
all 13504
imp 13505 89
imp 13506 89
all 13507
imp 13508 89
imp 13509 89
all 13510
imp 13511 89
imp 13512 89
all 13513
imp 13514 89
imp 13515 89
all 13516
imp 13517 89
imp 13518 89
all 13519
imp 13520 89
imp 13521 89
all 13522
imp 13523 89
imp 13524 89
all 13525
imp 13526 89
+ 6020 1
= 13528 2973
imp 13529 89
all 13530
imp 13531 89
+ 2978 5067
= 695 13533
imp 13534 89
all 13535
imp 13536 89
imp 13537 89
imp 13532 13538
imp 13539 89
imp 13540 3594
imp 13541 89
imp 13542 89
imp 384 13543
imp 13544 89
imp 13545 89
imp 4126 13546
imp 13547 89
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
all 13552
imp 13553 89
imp 13554 89
all 13555
imp 13556 89
imp 13557 89
all 13558
imp 13559 89
imp 13560 89
all 13561
imp 13562 89
imp 13563 89
all 13564
imp 13565 89
imp 13566 89
all 13567
imp 13568 89
imp 13569 89
all 13570
imp 13571 89
imp 5080 3629
imp 13573 89
imp 13574 89
imp 384 13575
imp 13576 89
imp 13577 89
imp 4126 13578
imp 13579 89
imp 13580 89
all 13581
imp 13582 89
imp 13583 89
all 13584
imp 13585 89
imp 13586 89
all 13587
imp 13588 89
imp 13589 89
all 13590
imp 13591 89
imp 13592 89
all 13593
imp 13594 89
imp 13595 89
all 13596
imp 13597 89
imp 13598 89
all 13599
imp 13600 89
imp 13601 89
all 13602
imp 13603 89
imp 13604 89
imp 13572 13605
imp 13606 89
imp 13607 89
all 13608
imp 13609 89
imp 13527 13610
all 13611
imp 4126 3565
imp 13613 89
imp 13614 89
all 13615
imp 13616 89
imp 13617 89
all 13618
imp 13619 89
imp 13620 89
all 13621
imp 13622 89
imp 13623 89
all 13624
imp 13625 89
imp 13626 89
all 13627
imp 13628 89
imp 13629 89
all 13630
imp 13631 89
imp 13632 89
all 13633
imp 13634 89
imp 13635 89
all 13636
imp 13637 89
imp 4126 3600
imp 13639 89
imp 13640 89
all 13641
imp 13642 89
imp 13643 89
all 13644
imp 13645 89
imp 13646 89
all 13647
imp 13648 89
imp 13649 89
all 13650
imp 13651 89
imp 13652 89
all 13653
imp 13654 89
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
all 13662
imp 13663 89
imp 4126 3635
imp 13665 89
imp 13666 89
all 13667
imp 13668 89
imp 13669 89
all 13670
imp 13671 89
imp 13672 89
all 13673
imp 13674 89
imp 13675 89
all 13676
imp 13677 89
imp 13678 89
all 13679
imp 13680 89
imp 13681 89
all 13682
imp 13683 89
imp 13684 89
all 13685
imp 13686 89
imp 13687 89
all 13688
imp 13689 89
imp 13690 89
imp 13664 13691
imp 13692 89
imp 13693 89
all 13694
imp 13695 89
imp 13638 13696
all 13697
all 13698
spec 3671 747 4973
spec 13699 6 13700
spec 13612 51 13701
spec 13495 1 13702
mp 13132 13703 4973
= 5 3996
imp 4150 3331
imp 13706 89
imp 13707 89
imp 3542 13708
imp 13709 89
imp 13710 89
imp 384 13711
imp 13712 89
imp 13713 89
imp 4126 13714
imp 13715 89
imp 13716 89
all 13717
imp 13718 89
imp 13719 89
all 13720
imp 13721 89
imp 13722 89
all 13723
imp 13724 89
imp 13725 89
all 13726
imp 13727 89
imp 13728 89
all 13729
imp 13730 89
imp 13731 89
all 13732
imp 13733 89
imp 13734 89
all 13735
imp 13736 89
imp 13737 89
all 13738
imp 13739 89
imp 3303 4153
imp 13741 89
imp 13742 89
imp 384 13743
imp 13744 89
imp 13745 89
imp 4126 13746
imp 13747 89
imp 13748 89
all 13749
imp 13750 89
imp 13751 89
all 13752
imp 13753 89
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
all 13758
imp 13759 89
imp 13760 89
all 13761
imp 13762 89
imp 13763 89
all 13764
imp 13765 89
imp 13766 89
all 13767
imp 13768 89
imp 13769 89
all 13770
imp 13771 89
imp 13772 4186
spec 13773 5 4973
imp 3303 6437
imp 13775 89
imp 13776 89
imp 384 13777
imp 13778 89
imp 13779 89
imp 4126 13780
imp 13781 89
imp 13782 89
all 13783
imp 13784 89
imp 13785 89
all 13786
imp 13787 89
imp 13788 89
all 13789
imp 13790 89
imp 13791 89
all 13792
imp 13793 89
imp 13794 89
all 13795
imp 13796 89
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
all 13801
imp 13802 89
imp 13803 89
all 13804
imp 13805 89
imp 13456 4111
imp 4126 4079
imp 13808 89
imp 13809 89
all 13810
imp 13811 89
imp 13812 89
all 13813
imp 13814 89
imp 13815 89
all 13816
imp 13817 89
imp 13818 89
all 13819
imp 13820 89
imp 13821 89
all 13822
imp 13823 89
imp 13824 89
all 13825
imp 13826 89
imp 13827 89
all 13828
imp 13829 89
imp 13830 89
all 13831
imp 13832 89
imp 13833 4111
all 13834
spec 4109 747 4973
spec 13835 17 13836
spec 13807 1 13837
mp 13342 13838 4973
subst 13806 1 747 13839 4973
mp 13740 13774 13840
intro 13841
mp 13374 4973 4973
intro 13843
intro 13844
mp 13376 4973 13845
intro 13846
dne 13847
mp 13374 13842 13848
intro 13849
mp 13342 4973 4973
intro 13851
intro 13852
mp 13376 4973 13853
intro 13854
dne 13855
mp 13342 13850 13856
intro 13857
mp 13377 13858 4973
mp 13705 4973 13859
intro 13860
gen 13861
mp 13379 13704 13862
intro 13863
dne 13864
intro 13865
gen 13866
intro 13867
gen 13868
mp 13136 13297 13869
mp 4189 13100 13870
intro 13871
imp 3845 4073
imp 13873 89
imp 13874 89
imp 384 13875
imp 13876 89
imp 13877 89
imp 3685 13878
imp 13879 89
imp 13880 89
all 13881
imp 13882 89
imp 13883 89
all 13884
imp 13885 89
imp 13886 89
all 13887
imp 13888 89
imp 13889 89
all 13890
imp 13891 89
imp 13892 89
all 13893
imp 13894 89
imp 13895 89
all 13896
imp 13897 89
imp 13898 89
all 13899
imp 13900 89
imp 13901 89
all 13902
imp 13903 89
imp 13904 4106
all 13905
imp 4108 13906
all 13907
imp 3159 4073
imp 13909 89
imp 13910 89
imp 384 13911
imp 13912 89
imp 13913 89
imp 2971 13914
imp 13915 89
imp 13916 89
all 13917
imp 13918 89
imp 13919 89
all 13920
imp 13921 89
imp 13922 89
all 13923
imp 13924 89
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
all 13929
imp 13930 89
imp 13931 89
all 13932
imp 13933 89
imp 13934 89
all 13935
imp 13936 89
imp 13937 89
all 13938
imp 13939 89
imp 13940 3511
all 13941
ind 4108
spec 53 5 4973
imp 3685 13914
imp 13945 89
imp 13946 89
all 13947
imp 13948 89
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
all 13953
imp 13954 89
imp 13955 89
all 13956
imp 13957 89
imp 13958 89
all 13959
imp 13960 89
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
all 13965
imp 13966 89
imp 13967 89
all 13968
imp 13969 89
* 17 51
= 1 13971
imp 13970 13972
imp 3530 3799
imp 13974 89
imp 13975 89
all 13976
imp 13977 89
imp 13978 89
all 13979
imp 13980 89
imp 13981 89
all 13982
imp 13983 89
imp 13984 89
all 13985
imp 13986 89
imp 13987 89
all 13988
imp 13989 89
imp 13990 89
all 13991
imp 13992 89
imp 13993 89
all 13994
imp 13995 89
imp 13996 89
all 13997
imp 13998 89
imp 13999 10334
all 14000
spec 3829 5 4973
spec 14001 51 14002
spec 13973 1 14003
mp 13940 14004 4973
subst 109 4190 5 13944 14005
intro 14006
gen 14007
mp 13942 13943 14008
imp 4265 3113
imp 14010 89
imp 14011 89
imp 384 14012
imp 14013 89
imp 14014 89
imp 3530 14015
imp 14016 89
imp 14017 89
all 14018
imp 14019 89
imp 14020 89
all 14021
imp 14022 89
imp 14023 89
all 14024
imp 14025 89
imp 14026 89
all 14027
imp 14028 89
imp 14029 89
all 14030
imp 14031 89
imp 14032 89
all 14033
imp 14034 89
imp 14035 89
all 14036
imp 14037 89
imp 14038 89
all 14039
imp 14040 89
imp 13310 3629
imp 14042 89
imp 14043 89
imp 384 14044
imp 14045 89
imp 14046 89
imp 3530 14047
imp 14048 89
imp 14049 89
all 14050
imp 14051 89
imp 14052 89
all 14053
imp 14054 89
imp 14055 89
all 14056
imp 14057 89
imp 14058 89
all 14059
imp 14060 89
imp 14061 89
all 14062
imp 14063 89
imp 14064 89
all 14065
imp 14066 89
imp 14067 89
all 14068
imp 14069 89
imp 14070 89
all 14071
imp 14072 89
imp 14073 89
imp 14041 14074
imp 14075 89
imp 14076 89
all 14077
imp 4265 4073
imp 14079 89
imp 14080 89
imp 384 14081
imp 14082 89
imp 14083 89
imp 3530 14084
imp 14085 89
imp 14086 89
all 14087
imp 14088 89
imp 14089 89
all 14090
imp 14091 89
imp 14092 89
all 14093
imp 14094 89
imp 14095 89
all 14096
imp 14097 89
imp 14098 89
all 14099
imp 14100 89
imp 14101 89
all 14102
imp 14103 89
imp 14104 89
all 14105
imp 14106 89
imp 14107 89
all 14108
imp 14109 89
imp 5950 3113
imp 14111 89
imp 14112 89
imp 384 14113
imp 14114 89
imp 14115 89
imp 3288 14116
imp 14117 89
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
all 14122
imp 14123 89
imp 14124 89
all 14125
imp 14126 89
imp 14127 89
all 14128
imp 14129 89
imp 14130 89
all 14131
imp 14132 89
imp 14133 89
all 14134
imp 14135 89
imp 14136 89
all 14137
imp 14138 89
imp 14139 89
all 14140
imp 14141 89
imp 13424 3629
imp 14143 89
imp 14144 89
imp 384 14145
imp 14146 89
imp 14147 89
imp 3288 14148
imp 14149 89
imp 14150 89
all 14151
imp 14152 89
imp 14153 89
all 14154
imp 14155 89
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
all 14160
imp 14161 89
imp 14162 89
all 14163
imp 14164 89
imp 14165 89
all 14166
imp 14167 89
imp 14168 89
all 14169
imp 14170 89
imp 14171 89
all 14172
imp 14173 89
imp 14174 89
imp 14142 14175
imp 14176 89
imp 14177 89
all 14178
imp 14179 89
imp 14110 14180
imp 5950 3559
imp 14182 89
imp 14183 89
imp 384 14184
imp 14185 89
imp 14186 89
imp 3288 14187
imp 14188 89
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
all 14193
imp 14194 89
imp 14195 89
all 14196
imp 14197 89
imp 14198 89
all 14199
imp 14200 89
imp 14201 89
all 14202
imp 14203 89
imp 14204 89
all 14205
imp 14206 89
imp 14207 89
all 14208
imp 14209 89
imp 14210 89
all 14211
imp 14212 89
imp 6083 3594
imp 14214 89
imp 14215 89
imp 384 14216
imp 14217 89
imp 14218 89
imp 5065 14219
imp 14220 89
imp 14221 89
all 14222
imp 14223 89
imp 14224 89
all 14225
imp 14226 89
imp 14227 89
all 14228
imp 14229 89
imp 14230 89
all 14231
imp 14232 89
imp 14233 89
all 14234
imp 14235 89
imp 14236 89
all 14237
imp 14238 89
imp 14239 89
all 14240
imp 14241 89
imp 14242 89
all 14243
imp 14244 89
imp 13540 3629
imp 14246 89
imp 14247 89
imp 384 14248
imp 14249 89
imp 14250 89
imp 5065 14251
imp 14252 89
imp 14253 89
all 14254
imp 14255 89
imp 14256 89
all 14257
imp 14258 89
imp 14259 89
all 14260
imp 14261 89
imp 14262 89
all 14263
imp 14264 89
imp 14265 89
all 14266
imp 14267 89
imp 14268 89
all 14269
imp 14270 89
imp 14271 89
all 14272
imp 14273 89
imp 14274 89
all 14275
imp 14276 89
imp 14277 89
imp 14245 14278
imp 14279 89
imp 14280 89
all 14281
imp 14282 89
imp 14213 14283
all 14284
imp 5065 3565
imp 14286 89
imp 14287 89
all 14288
imp 14289 89
imp 14290 89
all 14291
imp 14292 89
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
all 14297
imp 14298 89
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
all 14303
imp 14304 89
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
all 14309
imp 14310 89
imp 5241 3600
imp 14312 89
imp 14313 89
all 14314
imp 14315 89
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
all 14320
imp 14321 89
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
all 14326
imp 14327 89
imp 14328 89
all 14329
imp 14330 89
imp 14331 89
all 14332
imp 14333 89
imp 14334 89
all 14335
imp 14336 89
imp 5241 3635
imp 14338 89
imp 14339 89
all 14340
imp 14341 89
imp 14342 89
all 14343
imp 14344 89
imp 14345 89
all 14346
imp 14347 89
imp 14348 89
all 14349
imp 14350 89
imp 14351 89
all 14352
imp 14353 89
imp 14354 89
all 14355
imp 14356 89
imp 14357 89
all 14358
imp 14359 89
imp 14360 89
all 14361
imp 14362 89
imp 14363 89
imp 14337 14364
imp 14365 89
imp 14366 89
all 14367
imp 14368 89
imp 14311 14369
all 14370
all 14371
s 6
spec 3671 17 4973
spec 14372 14373 14374
spec 14285 0 14375
spec 14181 1 14376
mp 13904 14377 4973
imp 13310 6790
imp 14379 89
imp 14380 89
imp 384 14381
imp 14382 89
imp 14383 89
imp 3530 14384
imp 14385 89
imp 14386 89
all 14387
imp 14388 89
imp 14389 89
all 14390
imp 14391 89
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
all 14396
imp 14397 89
imp 14398 89
all 14399
imp 14400 89
imp 14401 89
all 14402
imp 14403 89
imp 14404 89
all 14405
imp 14406 89
imp 14407 89
all 14408
imp 14409 89
imp 3288 13430
imp 14411 89
imp 14412 89
all 14413
imp 14414 89
imp 14415 89
all 14416
imp 14417 89
imp 14418 89
all 14419
imp 14420 89
imp 14421 89
all 14422
imp 14423 89
imp 14424 89
all 14425
imp 14426 89
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
all 14431
imp 14432 89
imp 14433 89
all 14434
imp 14435 89
imp 14436 7034
spec 14437 5 4973
imp 13424 6437
imp 14439 89
imp 14440 89
imp 384 14441
imp 14442 89
imp 14443 89
imp 3288 14444
imp 14445 89
imp 14446 89
all 14447
imp 14448 89
imp 14449 89
all 14450
imp 14451 89
imp 14452 89
all 14453
imp 14454 89
imp 14455 89
all 14456
imp 14457 89
imp 14458 89
all 14459
imp 14460 89
imp 14461 89
all 14462
imp 14463 89
imp 14464 89
all 14465
imp 14466 89
imp 14467 89
all 14468
imp 14469 89
imp 14142 757
imp 5065 3851
imp 14472 89
imp 14473 89
all 14474
imp 14475 89
imp 14476 89
all 14477
imp 14478 89
imp 14479 89
all 14480
imp 14481 89
imp 14482 89
all 14483
imp 14484 89
imp 14485 89
all 14486
imp 14487 89
imp 14488 89
all 14489
imp 14490 89
imp 14491 89
all 14492
imp 14493 89
imp 14494 89
all 14495
imp 14496 89
imp 14497 757
all 14498
spec 3880 117 4973
spec 14499 17 14500
spec 14471 1 14501
mp 14041 14502 4973
subst 14470 1 51 14503 4973
mp 14410 14438 14504
intro 14505
mp 14073 4973 4973
intro 14507
intro 14508
mp 14075 4973 14509
intro 14510
dne 14511
mp 14073 14506 14512
intro 14513
mp 14041 4973 4973
intro 14515
intro 14516
mp 14075 4973 14517
intro 14518
dne 14519
mp 14041 14514 14520
intro 14521
mp 14076 14522 4973
mp 4679 4973 14523
intro 14524
gen 14525
mp 14078 14378 14526
intro 14527
dne 14528
intro 14529
gen 14530
intro 14531
gen 14532
mp 13908 14009 14533
gen 14534
mp 4110 13872 14535
intro 14536
imp 4009 3559
imp 14538 89
imp 14539 89
imp 384 14540
imp 14541 89
imp 14542 89
imp 3685 14543
imp 14544 89
imp 14545 89
all 14546
imp 14547 89
imp 14548 89
all 14549
imp 14550 89
imp 14551 89
all 14552
imp 14553 89
imp 14554 89
all 14555
imp 14556 89
imp 14557 89
all 14558
imp 14559 89
imp 14560 89
all 14561
imp 14562 89
imp 14563 89
all 14564
imp 14565 89
imp 14566 89
all 14567
imp 14568 89
imp 14569 2867
all 14570
imp 4043 14571
all 14572
imp 4009 3113
imp 14574 89
imp 14575 89
imp 384 14576
imp 14577 89
imp 14578 89
imp 2971 14579
imp 14580 89
imp 14581 89
all 14582
imp 14583 89
imp 14584 89
all 14585
imp 14586 89
imp 14587 89
all 14588
imp 14589 89
imp 14590 89
all 14591
imp 14592 89
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
all 14597
imp 14598 89
imp 14599 89
all 14600
imp 14601 89
imp 14602 89
all 14603
imp 14604 89
imp 14605 2813
all 14606
ind 4043
imp 2766 2836
all 14609
all 14610
imp 14611 2802
imp 14612 89
imp 14613 89
imp 2762 14614
imp 14615 89
imp 14616 89
all 14617
imp 14618 89
imp 14619 89
all 14620
imp 14621 89
imp 3685 14579
imp 14623 89
imp 14624 89
all 14625
imp 14626 89
imp 14627 89
all 14628
imp 14629 89
imp 14630 89
all 14631
imp 14632 89
imp 14633 89
all 14634
imp 14635 89
imp 14636 89
all 14637
imp 14638 89
imp 14639 89
all 14640
imp 14641 89
imp 14642 89
all 14643
imp 14644 89
imp 14645 89
all 14646
imp 14647 89
imp 14648 757
imp 3530 3851
imp 14650 89
imp 14651 89
all 14652
imp 14653 89
imp 14654 89
all 14655
imp 14656 89
imp 14657 89
all 14658
imp 14659 89
imp 14660 89
all 14661
imp 14662 89
imp 14663 89
all 14664
imp 14665 89
imp 14666 89
all 14667
imp 14668 89
imp 14669 89
all 14670
imp 14671 89
imp 14672 89
all 14673
imp 14674 89
imp 14675 757
all 14676
spec 3880 5 4973
spec 14677 0 14678
spec 14649 1 14679
mp 14605 14680 4973
subst 3511 1 51 14681 7104
spec 3912 5 4973
subst 14622 51 1 14682 14683
intro 14684
gen 14685
mp 14607 14608 14686
imp 3530 12358
imp 14688 89
imp 14689 89
all 14690
imp 14691 89
imp 14692 89
all 14693
imp 14694 89
imp 14695 89
all 14696
imp 14697 89
imp 14698 89
all 14699
imp 14700 89
imp 14701 89
all 14702
imp 14703 89
imp 14704 89
all 14705
imp 14706 89
imp 14707 89
all 14708
imp 14709 89
imp 14710 89
all 14711
imp 14712 89
imp 3159 3629
imp 14714 89
imp 14715 89
imp 384 14716
imp 14717 89
imp 14718 89
imp 3530 14719
imp 14720 89
imp 14721 89
all 14722
imp 14723 89
imp 14724 89
all 14725
imp 14726 89
imp 14727 89
all 14728
imp 14729 89
imp 14730 89
all 14731
imp 14732 89
imp 14733 89
all 14734
imp 14735 89
imp 14736 89
all 14737
imp 14738 89
imp 14739 89
all 14740
imp 14741 89
imp 14742 89
all 14743
imp 14744 89
imp 14745 89
imp 14713 14746
imp 14747 89
imp 14748 89
all 14749
imp 4009 3443
imp 14751 89
imp 14752 89
imp 384 14753
imp 14754 89
imp 14755 89
imp 3530 14756
imp 14757 89
imp 14758 89
all 14759
imp 14760 89
imp 14761 89
all 14762
imp 14763 89
imp 14764 89
all 14765
imp 14766 89
imp 14767 89
all 14768
imp 14769 89
imp 14770 89
all 14771
imp 14772 89
imp 14773 89
all 14774
imp 14775 89
imp 14776 89
all 14777
imp 14778 89
imp 14779 89
all 14780
imp 14781 89
imp 4009 6038
imp 14783 89
imp 14784 89
imp 384 14785
imp 14786 89
imp 14787 89
imp 3288 14788
imp 14789 89
imp 14790 89
all 14791
imp 14792 89
imp 14793 89
all 14794
imp 14795 89
imp 14796 89
all 14797
imp 14798 89
imp 14799 89
all 14800
imp 14801 89
imp 14802 89
all 14803
imp 14804 89
imp 14805 89
all 14806
imp 14807 89
imp 14808 89
all 14809
imp 14810 89
imp 14811 89
all 14812
imp 14813 89
imp 3288 14719
imp 14815 89
imp 14816 89
all 14817
imp 14818 89
imp 14819 89
all 14820
imp 14821 89
imp 14822 89
all 14823
imp 14824 89
imp 14825 89
all 14826
imp 14827 89
imp 14828 89
all 14829
imp 14830 89
imp 14831 89
all 14832
imp 14833 89
imp 14834 89
all 14835
imp 14836 89
imp 14837 89
all 14838
imp 14839 89
imp 14840 89
imp 14814 14841
imp 14842 89
imp 14843 89
all 14844
imp 14845 89
imp 14782 14846
imp 3288 14543
imp 14848 89
imp 14849 89
all 14850
imp 14851 89
imp 14852 89
all 14853
imp 14854 89
imp 14855 89
all 14856
imp 14857 89
imp 14858 89
all 14859
imp 14860 89
imp 14861 89
all 14862
imp 14863 89
imp 14864 89
all 14865
imp 14866 89
imp 14867 89
all 14868
imp 14869 89
imp 14870 89
all 14871
imp 14872 89
imp 5065 12358
imp 14874 89
imp 14875 89
all 14876
imp 14877 89
imp 14878 89
all 14879
imp 14880 89
imp 14881 89
all 14882
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
imp 14887 89
all 14888
imp 14889 89
imp 14890 89
all 14891
imp 14892 89
imp 14893 89
all 14894
imp 14895 89
imp 14896 89
all 14897
imp 14898 89
imp 5065 14719
imp 14900 89
imp 14901 89
all 14902
imp 14903 89
imp 14904 89
all 14905
imp 14906 89
imp 14907 89
all 14908
imp 14909 89
imp 14910 89
all 14911
imp 14912 89
imp 14913 89
all 14914
imp 14915 89
imp 14916 89
all 14917
imp 14918 89
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
all 14923
imp 14924 89
imp 14925 89
imp 14899 14926
imp 14927 89
imp 14928 89
all 14929
imp 14930 89
imp 14873 14931
all 14932
spec 14372 747 14374
spec 14933 5 14934
spec 14847 1 14935
mp 14569 14936 4973
= 174 2006
imp 14938 89
all 14939
imp 14940 89
imp 14941 2883
all 14942
all 14943
s 568
* 14945 5
s 14946
= 567 14947
imp 14948 89
all 14949
imp 14950 89
* 1 14947
+ 14952 132
= 17 14953
imp 14954 89
all 14955
imp 14956 89
imp 14957 89
imp 14951 14958
imp 14959 89
imp 14960 89
imp 14944 14961
imp 14962 89
imp 14963 89
imp 2762 14964
imp 14965 89
imp 14966 89
all 14967
imp 14968 89
imp 14969 89
all 14970
imp 14971 89
= 174 771
imp 14973 89
all 14974
imp 14975 89
* 5 762
s 14977
+ 14978 1
= 14979 2772
imp 14980 89
all 14981
imp 14982 89
+ 2777 14977
= 132 14984
imp 14985 89
all 14986
imp 14987 89
imp 14988 89
imp 14983 14989
imp 14990 89
imp 330 14991
imp 14976 14992
all 14993
all 14994
s 854
* 14996 5
s 14997
= 670 14998
imp 14999 89
all 15000
imp 15001 89
* 1 14998
+ 15003 117
= 17 15004
imp 15005 89
all 15006
imp 15007 89
imp 15008 89
imp 15002 15009
imp 15010 89
imp 15011 89
imp 14995 15012
imp 15013 89
imp 15014 89
imp 2762 15015
imp 15016 89
imp 15017 89
all 15018
imp 15019 89
imp 15020 89
all 15021
imp 15022 89
* 5 132
= 15024 1
imp 3288 3799
imp 15026 89
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
all 15031
imp 15032 89
imp 15033 89
all 15034
imp 15035 89
imp 15036 89
all 15037
imp 15038 89
imp 15039 89
all 15040
imp 15041 89
imp 15042 89
all 15043
imp 15044 89
imp 15045 89
all 15046
imp 15047 89
imp 15048 89
all 15049
imp 15050 89
= 1 4466
imp 15051 15052
imp 5065 3799
imp 15054 89
imp 15055 89
all 15056
imp 15057 89
imp 15058 89
all 15059
imp 15060 89
imp 15061 89
all 15062
imp 15063 89
imp 15064 89
all 15065
imp 15066 89
imp 15067 89
all 15068
imp 15069 89
imp 15070 89
all 15071
imp 15072 89
imp 15073 89
all 15074
imp 15075 89
imp 15076 89
all 15077
imp 15078 89
imp 15079 11596
all 15080
spec 3829 117 4973
spec 15081 1 15082
spec 15053 5 15083
mp 14745 15084 4973
subst 4106 5 243 15085 7128
refl 243
law 15087
subst 15052 243 2914 11378 15088
subst 15025 243 5 15086 15089
imp 2066 14992
all 15091
all 15092
imp 15093 12332
imp 15094 89
imp 15095 89
imp 2762 15096
imp 15097 89
imp 15098 89
all 15099
imp 15100 89
imp 15101 89
all 15102
imp 15103 89
s 9599
+ 15105 1
= 15106 14998
imp 15107 89
all 15108
imp 15109 89
+ 15003 9599
= 17 15111
imp 15112 89
all 15113
imp 15114 89
imp 15115 89
imp 15110 15116
imp 15117 89
imp 15118 89
imp 14995 15119
imp 15120 89
imp 15121 89
imp 2762 15122
imp 15123 89
imp 15124 89
all 15125
imp 15126 89
imp 15127 89
all 15128
imp 15129 89
imp 15104 15130
* 5 1023
s 15132
+ 15133 1
= 15134 2772
imp 15135 89
all 15136
imp 15137 89
+ 2777 15132
= 132 15139
imp 15140 89
all 15141
imp 15142 89
imp 15143 89
imp 15138 15144
imp 15145 89
imp 330 15146
imp 688 15147
all 15148
all 15149
imp 15150 3953
imp 15151 89
imp 15152 89
imp 2762 15153
imp 15154 89
imp 15155 89
all 15156
imp 15157 89
imp 15158 89
all 15159
imp 15160 89
imp 2820 15147
all 15162
all 15163
s 9359
+ 15165 1
= 15166 2842
imp 15167 89
all 15168
imp 15169 89
+ 2847 9359
= 17 15171
imp 15172 89
all 15173
imp 15174 89
imp 15175 89
imp 15170 15176
imp 15177 89
imp 15178 89
imp 15164 15179
imp 15180 89
imp 15181 89
imp 2762 15182
imp 15183 89
imp 15184 89
all 15185
imp 15186 89
imp 15187 89
all 15188
imp 15189 89
imp 15161 15190
all 15191
spec 3994 117 4973
spec 15192 17 15193
spec 15131 1 15194
imp 14814 15104
spec 15196 1 4973
mp 14713 15197 4973
mp 2913 15195 15198
subst 15023 2914 5 15090 15199
intro 15200
mp 14745 4973 4973
intro 15202
intro 15203
mp 14747 4973 15204
intro 15205
dne 15206
mp 14745 15201 15207
intro 15208
mp 14713 4973 4973
intro 15210
intro 15211
mp 14747 4973 15212
intro 15213
dne 15214
mp 14713 15209 15215
intro 15216
mp 14748 15217 4973
mp 14972 4973 15218
intro 15219
gen 15220
mp 14750 14937 15221
intro 15222
dne 15223
intro 15224
gen 15225
intro 15226
gen 15227
mp 14573 14687 15228
gen 15229
mp 4045 14537 15230
intro 15231
* 132 517
s 15233
+ 15234 1
= 15235 14947
imp 15236 89
all 15237
imp 15238 89
+ 14952 15233
= 17 15240
imp 15241 89
all 15242
imp 15243 89
imp 15244 89
imp 15239 15245
imp 15246 89
imp 15247 89
imp 14944 15248
imp 15249 89
imp 15250 89
imp 2762 15251
imp 15252 89
imp 15253 89
all 15254
imp 15255 89
imp 15256 89
all 15257
imp 15258 89
* 369 524
s 15260
+ 15261 1
= 15262 14998
imp 15263 89
all 15264
imp 15265 89
+ 15003 15260
= 17 15267
imp 15268 89
all 15269
imp 15270 89
imp 15271 89
imp 15266 15272
imp 15273 89
imp 15274 89
imp 14995 15275
imp 15276 89
imp 15277 89
imp 2762 15278
imp 15279 89
imp 15280 89
all 15281
imp 15282 89
imp 15283 89
all 15284
imp 15285 89
imp 2406 330
imp 14976 15287
all 15288
all 15289
imp 15290 89
imp 15274 15291
imp 15292 89
imp 15293 89
all 15294
imp 15295 89
imp 15296 89
all 15297
s 2006
* 15299 5
s 15300
= 670 15301
imp 15302 89
all 15303
imp 15304 89
* 1 15301
+ 15306 117
= 17 15307
imp 15308 89
all 15309
imp 15310 89
imp 15311 89
imp 15305 15312
imp 15313 89
= 174 1973
imp 15315 89
all 15316
imp 15317 89
imp 533 330
imp 15318 15319
all 15320
all 15321
imp 15322 89
imp 15314 15323
imp 15324 89
imp 15325 89
all 15326
imp 15327 89
imp 15328 89
all 15329
imp 15330 89
* 17 132
= 762 697
imp 15333 89
all 15334
imp 15335 89
imp 15336 89
imp 694 15337
imp 15338 89
imp 15339 330
imp 688 15340
all 15341
all 15342
imp 15343 89
imp 684 15344
imp 15345 89
imp 15346 89
all 15347
imp 15348 89
imp 15349 89
all 15350
imp 15351 89
all 15352
all 15353
spec 720 5 4973
spec 15354 1 15355
spec 718 288 15356
spec 15331 15332 15357
imp 15318 15147
all 15359
all 15360
* 517 695
s 15362
+ 15363 1
= 15364 15301
imp 15365 89
all 15366
imp 15367 89
+ 15306 15362
= 17 15369
imp 15370 89
all 15371
imp 15372 89
imp 15373 89
imp 15368 15374
imp 15375 89
imp 15376 89
imp 15361 15377
imp 15378 89
imp 15379 89
imp 2762 15380
imp 15381 89
imp 15382 89
all 15383
imp 15384 89
imp 15385 89
all 15386
imp 15387 89
= 174 1975
imp 15389 89
all 15390
imp 15391 89
* 5 979
s 15393
+ 15394 1
= 15395 2772
imp 15396 89
all 15397
imp 15398 89
+ 2777 15393
= 132 15400
imp 15401 89
all 15402
imp 15403 89
imp 15404 89
imp 15399 15405
imp 15406 89
imp 330 15407
imp 15392 15408
all 15409
all 15410
* 524 762
s 15412
+ 15413 1
s 771
* 15415 5
s 15416
= 15414 15417
imp 15418 89
all 15419
imp 15420 89
* 1 15417
+ 15422 15412
= 17 15423
imp 15424 89
all 15425
imp 15426 89
imp 15427 89
imp 15421 15428
imp 15429 89
imp 15430 89
imp 15411 15431
imp 15432 89
imp 15433 89
imp 2762 15434
imp 15435 89
imp 15436 89
all 15437
imp 15438 89
imp 15439 89
all 15440
imp 15441 89
= 117 2755
imp 15443 89
all 15444
imp 15445 89
imp 15446 89
imp 2753 15447
imp 15448 89
= 369 323
imp 15450 89
all 15451
imp 15452 89
imp 15453 89
imp 312 15454
imp 15455 89
= 369 15139
imp 15457 89
all 15458
imp 15459 89
imp 15460 89
imp 15138 15461
imp 15462 89
imp 15456 15463
imp 15318 15464
all 15465
all 15466
= 117 15369
imp 15468 89
all 15469
imp 15470 89
imp 15471 89
imp 15368 15472
imp 15473 89
imp 15474 89
imp 15467 15475
imp 15476 89
imp 15477 89
imp 15449 15478
imp 15479 89
imp 15480 89
all 15481
imp 15482 89
spec 15440 5 4973
spec 15481 1 4973
* 51 117
s 15486
= 2747 15487
imp 15488 89
all 15489
imp 15490 89
* 1 15487
+ 15492 51
= 132 15493
imp 15494 89
all 15495
imp 15496 89
imp 15497 89
imp 15491 15498
imp 15499 89
= 221 854
imp 15501 89
all 15502
imp 15503 89
= 221 2006
imp 15505 89
all 15506
imp 15507 89
* 51 132
s 15509
= 7 15510
imp 15511 89
all 15512
imp 15513 89
* 1 15510
+ 15515 5
= 369 15516
imp 15517 89
all 15518
imp 15519 89
imp 15520 89
imp 15514 15521
imp 15522 89
s 7297
= 7 15524
imp 15525 89
all 15526
imp 15527 89
* 1 15524
+ 15529 5
= 117 15530
imp 15531 89
all 15532
imp 15533 89
imp 15534 89
imp 15528 15535
imp 15536 89
imp 15523 15537
imp 15508 15538
spec 15289 0 4973
spec 15539 51 15540
spec 225 369 4973
mp 15504 15541 15542
mp 15500 15543 4973
mp 2762 4973 15544
= 5 524
imp 15546 89
* 2770 369
s 15548
= 14979 15549
imp 15550 89
all 15551
imp 15552 89
* 1 15549
+ 15554 14977
= 517 15555
imp 15556 89
all 15557
imp 15558 89
imp 15559 89
imp 15553 15560
imp 15561 89
+ 2770 1
= 15563 771
imp 15564 89
all 15565
imp 15566 89
+ 13001 1
= 15568 1973
imp 15569 89
all 15570
imp 15571 89
* 13001 517
s 15573
= 7 15574
imp 15575 89
all 15576
imp 15577 89
* 1 15574
+ 15579 5
= 524 15580
imp 15581 89
all 15582
imp 15583 89
imp 15584 89
imp 15578 15585
imp 15586 89
* 13001 132
s 15588
= 7 15589
imp 15590 89
all 15591
imp 15592 89
* 1 15589
+ 15594 5
= 369 15595
imp 15596 89
all 15597
imp 15598 89
imp 15599 89
imp 15593 15600
imp 15601 89
imp 15587 15602
imp 15572 15603
imp 704 2406
imp 15392 15605
all 15606
spec 15607 6 4973
spec 15604 9400 15608
= 15568 6
imp 15610 89
all 15611
imp 15612 89
imp 7497 15613
spec 180 6 4973
spec 15614 524 15615
mp 2066 15616 4973
mp 15567 15609 15617
* 288 517
s 15619
= 7 15620
imp 15621 89
all 15622
imp 15623 89
* 1 15620
+ 15625 5
= 524 15626
imp 15627 89
all 15628
imp 15629 89
imp 15630 89
imp 15624 15631
imp 15632 89
= 15134 15574
imp 15634 89
all 15635
imp 15636 89
+ 15579 15132
= 524 15638
imp 15639 89
all 15640
imp 15641 89
imp 15642 89
imp 15637 15643
imp 15644 89
imp 15633 15645
imp 8616 15646
* 2770 524
s 15648
= 15395 15649
imp 15650 89
all 15651
imp 15652 89
* 1 15649
+ 15654 15393
= 695 15655
imp 15656 89
all 15657
imp 15658 89
imp 15659 89
imp 15653 15660
imp 15661 89
imp 704 15662
imp 2622 15663
all 15664
spec 15665 5 4973
spec 15647 1 15666
mp 2066 15667 4973
all 15607
= 174 3304
imp 15670 89
all 15671
imp 15672 89
imp 15673 3929
all 15674
all 15675
= 670 1973
imp 15677 89
all 15678
imp 15679 89
imp 629 15633
imp 15680 15681
imp 15676 15682
= 174 3289
imp 15684 89
all 15685
imp 15686 89
imp 1546 704
imp 15687 15688
all 15689
all 15690
imp 2406 704
imp 15392 15692
imp 15691 15693
all 15694
= 7 1856
imp 15696 89
all 15697
imp 15698 89
+ 1861 5
= 979 15700
imp 15701 89
all 15702
imp 15703 89
imp 15704 89
imp 15699 15705
imp 15706 89
imp 15707 3928
imp 516 15708
all 15709
all 15710
imp 533 3928
imp 2414 15712
imp 15711 15713
all 15714
all 15715
= 1023 526
imp 15717 89
all 15718
imp 15719 89
imp 15720 89
imp 523 15721
imp 15722 89
imp 1527 15723
imp 516 15724
all 15725
all 15726
= 695 648
imp 15728 89
all 15729
imp 15730 89
imp 15731 89
imp 646 15732
imp 15733 89
imp 15734 1546
imp 2414 15735
imp 15727 15736
all 15737
all 15738
all 15739
= 7 1077
imp 15741 89
all 15742
imp 15743 89
+ 1082 5
= 942 15745
imp 15746 89
all 15747
imp 15748 89
imp 15749 89
imp 15744 15750
imp 15751 89
imp 15752 533
imp 516 15753
all 15754
all 15755
imp 3939 15707
imp 2414 15757
imp 15756 15758
all 15759
all 15760
all 15761
all 15762
= 949 3921
imp 15764 89
all 15765
imp 15766 89
imp 15767 89
imp 3919 15768
imp 15769 89
imp 15770 533
imp 516 15771
all 15772
all 15773
= 986 526
imp 15775 89
all 15776
imp 15777 89
imp 15778 89
imp 523 15779
imp 15780 89
imp 3939 15781
imp 2414 15782
imp 15774 15783
all 15784
all 15785
all 15786
all 15787
all 15788
spec 3948 369 4973
spec 15789 132 15790
spec 15763 117 15791
spec 15740 17 15792
spec 15716 2006 15793
spec 15695 5 15794
spec 15683 1 15795
mp 15669 15796 4973
mp 14976 15797 4973
mp 330 15798 4973
mp 2406 15668 15799
mp 15562 15618 15800
intro 15801
= 25 695
imp 15803 89
all 15804
imp 15805 89
imp 4511 7497
imp 126 15807
spec 215 5 4973
spec 15808 524 15809
= 670 6
imp 15811 89
all 15812
imp 15813 89
imp 15814 126
spec 257 5 4973
spec 15815 524 15816
mp 14976 15817 4973
mp 15806 15810 15818
mp 15547 15819 4973
mp 2066 15802 15820
mp 14991 4973 15821
intro 15822
* 17 1023
s 15824
+ 15825 1
* 14373 132
s 15827
= 15826 15828
imp 15829 89
all 15830
imp 15831 89
* 1 15828
+ 15833 15824
= 369 15834
imp 15835 89
all 15836
imp 15837 89
imp 15838 89
imp 15832 15839
imp 15840 89
subst 4106 5 524 4973 7128
* 3002 132
s 15843
= 15134 15844
imp 15845 89
all 15846
imp 15847 89
* 1 15844
+ 15849 15132
= 369 15850
imp 15851 89
all 15852
imp 15853 89
imp 15854 89
imp 15848 15855
imp 15856 89
* 771 117
s 15858
= 7 15859
imp 15860 89
all 15861
imp 15862 89
* 1 15859
+ 15864 5
= 132 15865
imp 15866 89
all 15867
imp 15868 89
imp 15869 89
imp 15863 15870
imp 15871 89
= 2007 15859
imp 15873 89
all 15874
imp 15875 89
+ 15864 524
= 132 15877
imp 15878 89
all 15879
imp 15880 89
imp 15881 89
imp 15876 15882
imp 15883 89
* 1973 132
s 15885
= 772 15886
imp 15887 89
all 15888
imp 15889 89
* 1 15886
+ 15891 695
= 369 15892
imp 15893 89
all 15894
imp 15895 89
imp 15896 89
imp 15890 15897
imp 15898 89
= 7 15886
imp 15900 89
all 15901
imp 15902 89
+ 15891 5
= 369 15904
imp 15905 89
all 15906
imp 15907 89
imp 15908 89
imp 15903 15909
imp 15910 89
imp 15911 11191
imp 15899 15912
= 174 1977
imp 15914 89
all 15915
imp 15916 89
+ 1982 17
= 517 15918
imp 15919 89
all 15920
imp 15921 89
imp 15922 89
imp 15917 15923
imp 15924 89
= 7 1977
imp 15926 89
all 15927
imp 15928 89
+ 1982 5
= 517 15930
imp 15931 89
all 15932
imp 15933 89
imp 15934 89
imp 15929 15935
imp 15936 89
imp 15937 109
imp 15925 15938
all 15939
= 174 15620
imp 15941 89
all 15942
imp 15943 89
+ 15625 17
= 524 15945
imp 15946 89
all 15947
imp 15948 89
imp 15949 89
imp 15944 15950
imp 15951 89
imp 15633 109
imp 15952 15953
all 15954
all 15955
= 695 467
imp 15957 89
all 15958
imp 15959 89
imp 15960 89
imp 465 15961
imp 15962 89
= 695 622
imp 15964 89
all 15965
imp 15966 89
imp 15967 89
imp 621 15968
imp 15969 89
imp 15970 109
imp 15963 15971
all 15972
all 15973
all 15974
spec 635 117 4973
spec 15975 17 15976
spec 15956 524 15977
spec 15940 517 15978
spec 15913 1 15979
* 771 369
s 15981
= 2007 15982
imp 15983 89
all 15984
imp 15985 89
* 1 15982
+ 15987 524
= 517 15988
imp 15989 89
all 15990
imp 15991 89
imp 15992 89
imp 15986 15993
imp 15994 89
= 772 771
imp 15996 89
all 15997
imp 15998 89
= 1974 1973
imp 16000 89
all 16001
imp 16002 89
* 1973 517
s 16004
= 7 16005
imp 16006 89
all 16007
imp 16008 89
* 1 16005
+ 16010 5
= 524 16011
imp 16012 89
all 16013
imp 16014 89
imp 16015 89
imp 16009 16016
imp 16017 89
imp 16018 15911
imp 16003 16019
spec 15607 524 4973
spec 16020 517 16021
spec 97 2006 4973
mp 15999 16022 16023
mp 15995 16024 4973
mp 15884 15980 16025
= 174 430
imp 16027 89
all 16028
imp 16029 89
* 1 430
+ 16031 17
= 369 16032
imp 16033 89
all 16034
imp 16035 89
imp 16036 89
imp 16030 16037
imp 16038 89
subst 16039 5 524 4973 4973
mp 15872 16026 16040
subst 15857 517 1 16041 4973
subst 15841 524 5 15842 16042
mp 14991 4973 16043
intro 16044
mp 15547 15823 16045
intro 16046
dne 16047
intro 16048
intro 16049
gen 16050
gen 16051
mp 14995 4973 16052
mp 15274 16053 4973
intro 16054
mp 15277 15545 16055
intro 16056
mp 15280 15485 16057
intro 16058
mp 15483 15484 16059
intro 16060
intro 16061
mp 15290 4973 4973
intro 16063
intro 16064
mp 15292 4973 16065
intro 16066
dne 16067
mp 15290 16062 16068
intro 16069
mp 15274 4973 4973
intro 16071
intro 16072
mp 15292 4973 16073
intro 16074
dne 16075
mp 15274 16070 16076
intro 16077
mp 15293 16078 4973
mp 15442 4973 16079
intro 16080
gen 16081
mp 15295 4973 16082
intro 16083
dne 16084
mp 15388 4973 16085
intro 16086
gen 16087
mp 15298 15358 16088
intro 16089
dne 16090
intro 16091
mp 684 4973 4973
intro 16093
intro 16094
mp 3954 4973 16095
intro 16096
dne 16097
mp 684 16092 16098
intro 16099
mp 3952 4973 4973
intro 16101
intro 16102
mp 3954 4973 16103
intro 16104
dne 16105
mp 3952 16100 16106
intro 16107
mp 3955 4973 4973
intro 16109
intro 16110
mp 3957 4973 16111
intro 16112
dne 16113
mp 3955 16108 16114
intro 16115
mp 2762 4973 4973
intro 16117
intro 16118
mp 3957 4973 16119
intro 16120
dne 16121
mp 2762 16116 16122
intro 16123
mp 3958 16124 4973
mp 15286 4973 16125
intro 16126
gen 16127
mp 3960 4973 16128
intro 16129
dne 16130
mp 15259 4973 16131
intro 16132
gen 16133
mp 3963 4973 16134
intro 16135
dne 16136
intro 16137
gen 16138
gen 16139
gen 16140
mp 3995 15232 16141
intro 16142
* 288 524
s 16144
= 7 16145
imp 16146 89
all 16147
imp 16148 89
* 1 16145
+ 16150 5
= 695 16151
imp 16152 89
all 16153
imp 16154 89
imp 16155 89
imp 16149 16156
imp 16157 89
imp 16158 89
all 16159
imp 3928 89
all 16161
imp 16162 89
= 1023 323
imp 16164 89
all 16165
imp 16166 89
imp 16167 89
imp 312 16168
imp 16169 89
imp 16170 89
all 16171
imp 16172 89
all 16173
spec 340 517 4973
spec 16174 369 16175
spec 16163 5 16176
= 174 16145
imp 16178 89
all 16179
imp 16180 89
+ 16150 17
= 695 16182
imp 16183 89
all 16184
imp 16185 89
imp 16186 89
imp 16181 16187
imp 16188 89
* 566 695
s 16190
= 7 16191
imp 16192 89
all 16193
imp 16194 89
* 1 16191
+ 16196 5
= 762 16197
imp 16198 89
all 16199
imp 16200 89
imp 16201 89
imp 16195 16202
imp 16203 89
= 174 389
imp 16205 89
all 16206
imp 16207 89
* 1 389
+ 16209 17
= 517 16210
imp 16211 89
all 16212
imp 16213 89
imp 16214 89
imp 16208 16215
imp 16216 89
= 7 389
imp 16218 89
all 16219
imp 16220 89
+ 16209 5
= 517 16222
imp 16223 89
all 16224
imp 16225 89
imp 16226 89
imp 16221 16227
imp 16228 89
* 566 517
s 16230
= 174 16231
imp 16232 89
all 16233
imp 16234 89
* 1 16231
+ 16236 17
= 524 16237
imp 16238 89
all 16239
imp 16240 89
imp 16241 89
imp 16235 16242
imp 16243 89
= 7 16231
imp 16245 89
all 16246
imp 16247 89
+ 16236 5
= 524 16249
imp 16250 89
all 16251
imp 16252 89
imp 16253 89
imp 16248 16254
imp 16255 89
imp 16256 109
imp 16244 16257
* 568 524
s 16259
= 174 16260
imp 16261 89
all 16262
imp 16263 89
* 1 16260
+ 16265 17
= 695 16266
imp 16267 89
all 16268
imp 16269 89
imp 16270 89
imp 16264 16271
imp 16272 89
= 7 16260
imp 16274 89
all 16275
imp 16276 89
+ 16265 5
= 695 16278
imp 16279 89
all 16280
imp 16281 89
imp 16282 89
imp 16277 16283
imp 16284 89
imp 16285 109
imp 16273 16286
all 16287
* 288 695
s 16289
= 174 16290
imp 16291 89
all 16292
imp 16293 89
* 1 16290
+ 16295 17
= 762 16296
imp 16297 89
all 16298
imp 16299 89
imp 16300 89
imp 16294 16301
imp 16302 89
= 7 16290
imp 16304 89
all 16305
imp 16306 89
+ 16295 5
= 762 16308
imp 16309 89
all 16310
imp 16311 89
imp 16312 89
imp 16307 16313
imp 16314 89
imp 16315 109
imp 16303 16316
all 16317
all 16318
= 1023 467
imp 16320 89
all 16321
imp 16322 89
imp 16323 89
imp 465 16324
imp 16325 89
= 1023 622
imp 16327 89
all 16328
imp 16329 89
imp 16330 89
imp 621 16331
imp 16332 89
imp 16333 109
imp 16326 16334
all 16335
all 16336
all 16337
spec 635 369 4973
spec 16338 132 16339
spec 16319 17 16340
spec 16288 1 16341
spec 16258 5 16342
imp 16204 16256
imp 2317 16344
imp 688 15688
all 16346
spec 16347 17 4973
spec 16345 1 16348
mp 8210 16349 4973
mp 16158 16350 4973
mp 16229 16343 16351
mp 16217 16352 4973
subst 16204 1 5 16353 4973
mp 16189 4973 16354
intro 16355
gen 16356
mp 16160 16177 16357
intro 16358
dne 16359
intro 16360
intro 16361
intro 16362
gen 16363
gen 16364
gen 16365
gen 16366
gen 16367
gen 16368
gen 16369
mp 3949 16143 16370
intro 16371
= 51 2755
imp 16373 89
all 16374
imp 16375 89
imp 16376 89
imp 2753 16377
imp 16378 89
= 51 323
imp 16380 89
all 16381
imp 16382 89
imp 16383 89
imp 312 16384
imp 16385 89
s 15024
+ 16387 1
= 16388 2772
imp 16389 89
all 16390
imp 16391 89
+ 2777 15024
= 51 16393
imp 16394 89
all 16395
imp 16396 89
imp 16397 89
imp 16392 16398
imp 16399 89
imp 16386 16400
imp 2766 16401
all 16402
all 16403
imp 16379 89
imp 16404 16405
imp 16406 89
imp 16407 89
imp 16379 16408
imp 16409 89
imp 16410 89
all 16411
imp 16412 89
spec 3910 51 4973
s 7295
= 2747 16415
imp 16416 89
all 16417
imp 16418 89
* 1 16415
+ 16420 51
= 51 16421
imp 16422 89
all 16423
imp 16424 89
imp 16425 89
imp 16419 16426
imp 16427 89
* 173 51
s 16429
= 7 16430
imp 16431 89
all 16432
imp 16433 89
* 1 16430
+ 16435 5
= 51 16436
imp 16437 89
all 16438
imp 16439 89
imp 16440 89
imp 16434 16441
imp 16442 89
* 5 117
s 16444
+ 16445 1
* 2770 51
s 16447
= 16446 16448
imp 16449 89
all 16450
imp 16451 89
* 1 16448
+ 16453 16444
= 51 16454
imp 16455 89
all 16456
imp 16457 89
imp 16458 89
imp 16452 16459
imp 16460 89
imp 16443 16461
imp 2766 16462
all 16463
all 16464
imp 16428 89
imp 16465 16466
imp 16467 89
imp 16468 89
imp 16428 16469
imp 16470 89
spec 16411 51 4973
+ 747 0
= 16473 16415
spec 16417 0 4973
= 16473 1
= 1 16415
= 16415 1
= 16415 198
refl 16415
law 16480
subst 16479 7295 51 7309 16481
subst 16478 747 6649 6694 16482
subst 16477 16415 6649 16483 16481
= 16473 6565
refl 16473
law 16486
subst 16485 747 6649 6694 16487
subst 16476 13217 6649 13221 16488
subst 16476 6649 16415 16484 16489
mp 16474 16475 16490
intro 16491
mp 16419 4973 16492
* 0 16415
+ 16494 51
= 51 16495
spec 16423 0 4973
= 1 16495
= 16495 1
+ 0 51
spec 3 51 4973
= 16495 6559
= 16494 1
* 0 6649
spec 49 6649 4973
= 16494 48
refl 16494
law 16507
subst 16506 16415 6649 16483 16508
subst 16503 16504 0 16505 16509
refl 16495
law 16511
subst 16502 16494 0 16510 16512
subst 16499 16500 51 16501 16513
subst 16498 16495 51 16514 16512
mp 16496 16497 16515
intro 16516
mp 16425 16493 16517
intro 16518
mp 16428 4973 16519
= 2 17
imp 16521 89
all 16522
imp 16523 89
= 670 0
imp 16525 89
all 16526
imp 16527 89
imp 102 7497
imp 16528 16529
spec 9803 0 9804
spec 16530 5 16531
mp 2766 16532 4973
spec 102 5 4973
mp 16524 16533 16534
mp 9882 9883 16535
intro 16536
dne 16537
intro 16538
intro 16539
gen 16540
gen 16541
mp 16465 4973 16542
mp 16428 16543 16519
intro 16544
mp 16468 16520 16545
intro 16546
mp 16471 16472 16547
intro 16548
mp 16413 16414 16549
intro 16550
gen 16551
mp 3913 16372 16552
intro 16553
= 117 51
= 132 51
= 369 51
= 517 51
= 524 51
= 695 51
= 3210 0
imp 16561 16560
= 3210 51
= 695 1023
imp 8442 16564
imp 16563 16565
= 3210 747
= 695 0
imp 8442 16568
imp 16567 16569
= 752 3831
imp 16571 89
all 16572
imp 16573 89
imp 8442 16560
imp 16574 16575
= 4251 6
= 0 198
s 5417
s 16579
+ 16580 1
= 16581 1077
imp 16582 89
all 16583
imp 16584 89
+ 1082 16579
= 942 16586
imp 16587 89
all 16588
imp 16589 89
imp 16590 89
imp 16585 16591
imp 16592 89
= 567 1856
imp 16594 89
all 16595
imp 16596 89
+ 1861 132
= 979 16598
imp 16599 89
all 16600
imp 16601 89
imp 16602 89
imp 16597 16603
imp 16604 89
= 670 3915
imp 16606 89
all 16607
imp 16608 89
+ 3920 117
= 762 16610
imp 16611 89
all 16612
imp 16613 89
imp 16614 89
imp 16609 16615
imp 16616 89
= 823 1122
imp 16618 89
all 16619
imp 16620 89
+ 1127 369
= 942 16622
imp 16623 89
all 16624
imp 16625 89
imp 16626 89
imp 16621 16627
imp 16628 89
= 670 1895
imp 16630 89
all 16631
imp 16632 89
+ 1900 117
= 979 16634
imp 16635 89
all 16636
imp 16637 89
imp 16638 89
imp 16633 16639
imp 16640 89
* 6 695
s 16642
= 5303 16643
imp 16644 89
all 16645
imp 16646 89
* 1 16643
+ 16648 949
= 762 16649
imp 16650 89
all 16651
imp 16652 89
imp 16653 89
imp 16647 16654
imp 16655 89
imp 16656 89
imp 16641 16657
imp 16658 89
imp 16659 89
imp 16629 16660
imp 16661 89
imp 16662 89
imp 16617 16663
imp 16664 89
imp 16665 89
imp 16605 16666
imp 16667 89
imp 16668 89
imp 16593 16669
imp 16670 89
imp 16671 89
imp 8304 16672
imp 16673 89
imp 16674 89
imp 688 16675
imp 16676 89
imp 16677 89
all 16678
imp 16679 89
imp 16680 89
all 16681
imp 16682 89
imp 16683 89
all 16684
imp 16685 89
imp 16578 16686
imp 16577 16687
all 16688
all 16689
imp 16690 89
imp 16576 16691
imp 16692 89
imp 16693 89
imp 16570 16694
imp 16695 89
imp 16696 89
imp 16566 16697
imp 16698 89
imp 16699 89
imp 16562 16700
imp 16701 89
+ 751 762
= 16703 3210
spec 16572 762 4973
+ 751 1023
= 16706 1
+ 51 762
+ 51 16708
+ 51 16709
= 1 3831
= 3831 1
+ 16709 51
+ 51 1023
+ 51 16714
+ 16715 51
= 16716 1
+ 16708 51
+ 51 16718
+ 16714 51
+ 51 16720
= 16721 221
= 16720 1
+ 762 51
+ 51 16724
+ 1023 51
+ 51 16726
= 16727 221
+ 1023 1
+ 1 1023
= 16729 16730
spec 15 762 4973
spec 16731 51 16732
refl 16725
law 16734
subst 16728 16724 16708 16733 16735
+ 16714 1
+ 51 16729
= 16737 16738
spec 6550 762 6551
spec 16739 51 16740
subst 16723 16725 16709 16736 16741
refl 16719
law 16743
subst 16722 16718 16709 16742 16744
+ 16715 1
+ 51 16737
= 16746 16747
spec 6550 16708 6551
spec 16748 51 16749
subst 16717 16719 16710 16745 16750
s 16709
= 1 16716
+ 16709 0
s 16754
+ 16715 0
s 16756
= 16757 198
add0 16709
law 16759
refl 16755
law 16761
subst 16758 16754 16709 16760 16762
addS 16709 0
law 16764
subst 16717 16755 16752 16763 16765
refl 16713
law 16767
subst 16753 16713 16752 16766 16768
= 3831 198
= 3543 1
s 16708
= 1 16720
+ 16708 0
s 16774
+ 16714 0
s 16776
= 16777 198
add0 16708
law 16779
refl 16775
law 16781
subst 16778 16774 16708 16780 16782
addS 16708 0
law 16784
subst 16723 16775 16772 16783 16785
refl 16718
law 16787
subst 16773 16718 16772 16786 16788
= 3543 198
= 1975 1
= 1 16726
= 16726 1
+ 762 0
s 16794
+ 1023 0
s 16796
= 16797 198
add0 762
law 16799
refl 16795
law 16801
subst 16798 16794 762 16800 16802
addS 762 0
law 16804
subst 16793 16795 1973 16803 16805
refl 16724
law 16807
subst 16792 16724 1973 16806 16808
subst 16791 16724 16708 16733 16809
refl 3002
law 16811
subst 16790 1973 16708 16810 16812
subst 16771 16772 16718 16789 16813
subst 16771 16718 16709 16742 16814
refl 3210
law 16816
subst 16770 3002 16709 16815 16817
subst 16712 16752 16713 16769 16818
subst 16712 16713 16710 16751 16819
subst 16711 3210 16710 16820 16817
+ 13174 762
+ 13174 1023
= 16823 1
+ 6649 762
+ 51 16825
+ 6649 1023
+ 51 16827
= 16828 221
spec 13184 762 13185
refl 16826
law 16831
subst 16829 16825 16709 16830 16832
spec 13192 762 13193
subst 16824 16826 16710 16833 16834
= 16706 16730
refl 16703
law 16837
subst 16836 751 13174 13236 16838
subst 16707 16822 16710 16835 16839
subst 16707 16710 3210 16821 16840
mp 16704 16705 16841
intro 16842
mp 16574 4973 16843
mp 8442 16844 8493
intro 16845
mp 16690 4973 4973
intro 16847
intro 16848
mp 16692 4973 16849
intro 16850
dne 16851
mp 16690 16846 16852
intro 16853
mp 16576 4973 4973
intro 16855
intro 16856
mp 16692 4973 16857
intro 16858
dne 16859
mp 16576 16854 16860
intro 16861
mp 16693 4973 4973
intro 16863
intro 16864
mp 16695 4973 16865
intro 16866
dne 16867
mp 16693 16862 16868
intro 16869
mp 16570 4973 4973
intro 16871
intro 16872
mp 16695 4973 16873
intro 16874
dne 16875
mp 16570 16870 16876
intro 16877
mp 16696 4973 4973
intro 16879
intro 16880
mp 16698 4973 16881
intro 16882
dne 16883
mp 16696 16878 16884
intro 16885
mp 16566 4973 4973
intro 16887
intro 16888
mp 16698 4973 16889
intro 16890
dne 16891
mp 16566 16886 16892
intro 16893
mp 16699 4973 4973
intro 16895
intro 16896
mp 16701 4973 16897
intro 16898
dne 16899
mp 16699 16894 16900
intro 16901
mp 16562 4973 4973
intro 16903
intro 16904
mp 16701 4973 16905
intro 16906
dne 16907
mp 16562 16902 16908
intro 16909
= 4253 3915
imp 16911 89
all 16912
imp 16913 89
+ 3920 4251
= 762 16915
imp 16916 89
all 16917
imp 16918 89
imp 16919 89
imp 16914 16920
imp 16921 89
= 221 519
imp 16923 89
all 16924
imp 16925 89
+ 525 0
= 524 16927
imp 16928 89
all 16929
imp 16930 89
imp 16931 89
imp 16926 16932
imp 16933 89
= 3831 0
imp 16935 757
= 3831 51
= 1 979
imp 8442 16938
imp 16937 16939
= 3831 747
imp 8442 196
imp 16941 16942
= 752 4251
imp 16944 89
all 16945
imp 16946 89
imp 8442 757
imp 16947 16948
= 5890 6
s 1007
s 16951
s 16952
s 16953
+ 16954 1
= 16955 1552
imp 16956 89
all 16957
imp 16958 89
+ 1557 16953
= 949 16960
imp 16961 89
all 16962
imp 16963 89
imp 16964 89
imp 16959 16965
imp 16966 89
= 567 1514
imp 16968 89
all 16969
imp 16970 89
+ 1519 132
= 986 16972
imp 16973 89
all 16974
imp 16975 89
imp 16976 89
imp 16971 16977
imp 16978 89
= 670 1533
imp 16980 89
all 16981
imp 16982 89
+ 1538 117
= 1023 16984
imp 16985 89
all 16986
imp 16987 89
imp 16988 89
imp 16983 16989
imp 16990 89
* 6 942
s 16992
= 823 16993
imp 16994 89
all 16995
imp 16996 89
* 1 16993
+ 16998 369
= 949 16999
imp 17000 89
all 17001
imp 17002 89
imp 17003 89
imp 16997 17004
imp 17005 89
* 6 979
s 17007
= 670 17008
imp 17009 89
all 17010
imp 17011 89
* 1 17008
+ 17013 117
= 986 17014
imp 17015 89
all 17016
imp 17017 89
imp 17018 89
imp 17012 17019
imp 17020 89
* 6 762
s 17022
= 855 17023
imp 17024 89
all 17025
imp 17026 89
* 1 17023
+ 17028 517
= 1023 17029
imp 17030 89
all 17031
imp 17032 89
imp 17033 89
imp 17027 17034
imp 17035 89
imp 17036 89
imp 17021 17037
imp 17038 89
imp 17039 89
imp 17006 17040
imp 17041 89
imp 17042 89
imp 16991 17043
imp 17044 89
imp 17045 89
imp 16979 17046
imp 17047 89
imp 17048 89
imp 16967 17049
imp 17050 89
imp 17051 89
imp 8359 17052
imp 17053 89
imp 17054 89
imp 924 17055
imp 17056 89
imp 17057 89
all 17058
imp 17059 89
imp 17060 89
all 17061
imp 17062 89
imp 17063 89
all 17064
imp 17065 89
imp 16578 17066
imp 16950 17067
all 17068
all 17069
imp 17070 89
imp 16949 17071
imp 17072 89
imp 17073 89
imp 16943 17074
imp 17075 89
imp 17076 89
imp 16940 17077
imp 17078 89
imp 17079 89
imp 16936 17080
imp 17081 89
imp 3939 17082
imp 16934 17083
imp 16922 17084
imp 2414 17085
* 288 762
s 17087
= 5938 17088
imp 17089 89
all 17090
imp 17091 89
* 1 17088
+ 17093 5890
= 1023 17094
imp 17095 89
all 17096
imp 17097 89
imp 17098 89
imp 17092 17099
imp 17100 89
= 4251 0
imp 17102 739
= 4251 51
imp 17104 3059
= 4251 747
imp 17106 749
= 752 5890
imp 17108 89
all 17109
imp 17110 89
imp 17111 758
= 6020 6
s 963
s 17114
s 17115
s 17116
+ 17117 1
= 17118 1062
imp 17119 89
all 17120
imp 17121 89
+ 1067 17116
= 1000 17123
imp 17124 89
all 17125
imp 17126 89
imp 17127 89
imp 17122 17128
imp 17129 89
imp 17130 1921
imp 17131 89
imp 17132 89
imp 8600 17133
imp 17134 89
imp 17135 89
imp 2066 17136
imp 17137 89
imp 17138 89
all 17139
imp 17140 89
imp 17141 89
all 17142
imp 17143 89
imp 17144 89
all 17145
imp 17146 89
imp 761 17147
imp 17113 17148
all 17149
all 17150
imp 17151 89
imp 17112 17152
imp 17153 89
imp 17154 89
imp 17107 17155
imp 17156 89
imp 17157 89
imp 17105 17158
imp 17159 89
imp 17160 89
imp 17103 17161
imp 17162 89
imp 16229 17163
imp 16189 17164
imp 17101 17165
imp 8210 17166
all 17167
* 566 1023
s 17169
= 670 17170
imp 17171 89
all 17172
imp 17173 89
* 1 17170
+ 17175 117
= 979 17176
imp 17177 89
all 17178
imp 17179 89
imp 17180 89
imp 17174 17181
imp 17182 89
= 174 16191
imp 17184 89
all 17185
imp 17186 89
+ 16196 17
= 762 17188
imp 17189 89
all 17190
imp 17191 89
imp 17192 89
imp 17187 17193
imp 17194 89
= 772 1002
imp 17196 89
all 17197
imp 17198 89
+ 1008 695
= 1007 17200
imp 17201 89
all 17202
imp 17203 89
imp 17204 89
imp 17199 17205
imp 17206 89
= 567 1552
imp 17208 89
all 17209
imp 17210 89
+ 1557 132
= 949 17212
imp 17213 89
all 17214
imp 17215 89
imp 17216 89
imp 17211 17217
imp 17218 89
= 670 1514
imp 17220 89
all 17221
imp 17222 89
+ 1519 117
= 986 17224
imp 17225 89
all 17226
imp 17227 89
imp 17228 89
imp 17223 17229
imp 17230 89
* 6 1000
s 17232
= 823 17233
imp 17234 89
all 17235
imp 17236 89
* 1 17233
+ 17238 369
= 1007 17239
imp 17240 89
all 17241
imp 17242 89
imp 17243 89
imp 17237 17244
imp 17245 89
= 670 16993
imp 17247 89
all 17248
imp 17249 89
+ 16998 117
= 949 17251
imp 17252 89
all 17253
imp 17254 89
imp 17255 89
imp 17250 17256
imp 17257 89
= 855 17008
imp 17259 89
all 17260
imp 17261 89
+ 17013 517
= 986 17263
imp 17264 89
all 17265
imp 17266 89
imp 17267 89
imp 17262 17268
imp 17269 89
imp 17270 89
imp 17258 17271
imp 17272 89
imp 17273 89
imp 17246 17274
imp 17275 89
imp 17276 89
imp 17231 17277
imp 17278 89
imp 17279 89
imp 17219 17280
imp 17281 89
imp 17282 89
imp 17207 17283
imp 17284 89
imp 17285 89
imp 770 17286
imp 17287 89
imp 17288 89
imp 766 17289
imp 17290 89
imp 17291 89
all 17292
imp 17293 89
imp 17294 89
all 17295
imp 17296 89
imp 17297 89
all 17298
imp 17299 89
imp 761 17300
imp 760 17301
all 17302
all 17303
imp 17304 89
imp 759 17305
imp 17306 89
imp 17307 89
imp 750 17308
imp 17309 89
imp 17310 89
imp 2958 17311
imp 17312 89
imp 17313 89
imp 740 17314
imp 17315 89
imp 16256 17316
imp 17195 17317
imp 17183 17318
imp 2317 17319
all 17320
all 17321
spec 3684 1 4973
spec 17322 3210 17323
spec 17168 0 17324
spec 17086 695 17325
mp 384 17326 4973
mp 3845 17327 4973
mp 3097 17328 4973
mp 3109 17329 4973
mp 16702 16910 17330
intro 17331
mp 3109 4973 4973
intro 17333
intro 17334
mp 3111 4973 17335
intro 17336
dne 17337
mp 3109 17332 17338
intro 17339
mp 3097 4973 4973
intro 17341
intro 17342
mp 3111 4973 17343
intro 17344
dne 17345
mp 3097 17340 17346
intro 17347
mp 3112 4973 4973
intro 17349
intro 17350
mp 3846 4973 17351
intro 17352
dne 17353
mp 3112 17348 17354
intro 17355
mp 3845 4973 4973
intro 17357
intro 17358
mp 3846 4973 17359
intro 17360
dne 17361
mp 3845 17356 17362
intro 17363
mp 3847 4973 4973
intro 17365
intro 17366
mp 3849 4973 17367
intro 17368
dne 17369
mp 3847 17364 17370
intro 17371
mp 3849 4973 8062
intro 17373
dne 17374
mp 384 17372 17375
intro 17376
mp 3850 4973 4973
intro 17378
intro 17379
mp 3852 4973 17380
intro 17381
dne 17382
mp 3850 17377 17383
intro 17384
mp 3685 4973 4973
intro 17386
intro 17387
mp 3852 4973 17388
intro 17389
dne 17390
mp 3685 17385 17391
intro 17392
mp 3853 17393 4973
mp 16560 4973 17394
intro 17395
gen 17396
mp 3855 4973 17397
intro 17398
dne 17399
mp 16559 4973 17400
intro 17401
gen 17402
mp 3858 4973 17403
intro 17404
dne 17405
mp 16558 4973 17406
intro 17407
gen 17408
mp 3861 4973 17409
intro 17410
dne 17411
mp 16557 4973 17412
intro 17413
gen 17414
mp 3864 4973 17415
intro 17416
dne 17417
mp 16556 4973 17418
intro 17419
gen 17420
mp 3867 4973 17421
intro 17422
dne 17423
mp 16555 4973 17424
intro 17425
gen 17426
mp 3870 4973 17427
intro 17428
dne 17429
mp 741 4973 17430
intro 17431
gen 17432
mp 3873 4973 17433
intro 17434
dne 17435
mp 6353 4973 17436
intro 17437
gen 17438
mp 3876 4973 17439
intro 17440
dne 17441
intro 17442
gen 17443
gen 17444
gen 17445
mp 3881 16554 17446
intro 17447
imp 3159 3559
imp 17449 89
imp 17450 89
imp 384 17451
imp 17452 89
imp 17453 89
imp 3685 17454
imp 17455 89
imp 17456 89
all 17457
imp 17458 89
imp 17459 89
all 17460
imp 17461 89
imp 17462 89
all 17463
imp 17464 89
imp 17465 89
all 17466
imp 17467 89
imp 17468 89
all 17469
imp 17470 89
imp 17471 89
all 17472
imp 17473 89
imp 17474 89
all 17475
imp 17476 89
imp 17477 89
all 17478
imp 17479 89
* 17 6
= 1 17481
imp 17480 17482
all 17483
imp 3828 17484
all 17485
= 1 8497
imp 3790 17487
all 17488
ind 3828
= 1 8501
refl 8497
law 17492
subst 17491 8497 0 8506 17493
imp 3685 3764
imp 17495 89
imp 17496 89
all 17497
imp 17498 89
imp 17499 89
all 17500
imp 17501 89
imp 17502 89
all 17503
imp 17504 89
imp 17505 89
all 17506
imp 17507 89
imp 17508 89
all 17509
imp 17510 89
imp 17511 89
all 17512
imp 17513 89
imp 17514 89
all 17515
imp 17516 89
imp 17517 89
all 17518
imp 17519 89
imp 17520 196
spec 3792 5 4973
spec 17521 1 17522
mp 3790 17523 4973
subst 109 0 8497 17494 17524
intro 17525
gen 17526
mp 17489 17490 17527
imp 3159 3594
imp 17529 89
imp 17530 89
imp 384 17531
imp 17532 89
imp 17533 89
imp 3530 17534
imp 17535 89
imp 17536 89
all 17537
imp 17538 89
imp 17539 89
all 17540
imp 17541 89
imp 17542 89
all 17543
imp 17544 89
imp 17545 89
all 17546
imp 17547 89
imp 17548 89
all 17549
imp 17550 89
imp 17551 89
all 17552
imp 17553 89
imp 17554 89
all 17555
imp 17556 89
imp 17557 89
all 17558
imp 17559 89
imp 3085 3629
imp 17561 89
imp 17562 89
imp 384 17563
imp 17564 89
imp 17565 89
imp 3530 17566
imp 17567 89
imp 17568 89
all 17569
imp 17570 89
imp 17571 89
all 17572
imp 17573 89
imp 17574 89
all 17575
imp 17576 89
imp 17577 89
all 17578
imp 17579 89
imp 17580 89
all 17581
imp 17582 89
imp 17583 89
all 17584
imp 17585 89
imp 17586 89
all 17587
imp 17588 89
imp 17589 89
all 17590
imp 17591 89
imp 17592 89
imp 17560 17593
imp 17594 89
imp 17595 89
all 17596
imp 3159 3443
imp 17598 89
imp 17599 89
imp 384 17600
imp 17601 89
imp 17602 89
imp 3530 17603
imp 17604 89
imp 17605 89
all 17606
imp 17607 89
imp 17608 89
all 17609
imp 17610 89
imp 17611 89
all 17612
imp 17613 89
imp 17614 89
all 17615
imp 17616 89
imp 17617 89
all 17618
imp 17619 89
imp 17620 89
all 17621
imp 17622 89
imp 17623 89
all 17624
imp 17625 89
imp 17626 89
all 17627
imp 17628 89
imp 3159 6038
imp 17630 89
imp 17631 89
imp 384 17632
imp 17633 89
imp 17634 89
imp 3288 17635
imp 17636 89
imp 17637 89
all 17638
imp 17639 89
imp 17640 89
all 17641
imp 17642 89
imp 17643 89
all 17644
imp 17645 89
imp 17646 89
all 17647
imp 17648 89
imp 17649 89
all 17650
imp 17651 89
imp 17652 89
all 17653
imp 17654 89
imp 17655 89
all 17656
imp 17657 89
imp 17658 89
all 17659
imp 17660 89
imp 3288 17566
imp 17662 89
imp 17663 89
all 17664
imp 17665 89
imp 17666 89
all 17667
imp 17668 89
imp 17669 89
all 17670
imp 17671 89
imp 17672 89
all 17673
imp 17674 89
imp 17675 89
all 17676
imp 17677 89
imp 17678 89
all 17679
imp 17680 89
imp 17681 89
all 17682
imp 17683 89
imp 17684 89
all 17685
imp 17686 89
imp 17687 89
imp 17661 17688
imp 17689 89
imp 17690 89
all 17691
imp 17692 89
imp 17629 17693
imp 3288 17454
imp 17695 89
imp 17696 89
all 17697
imp 17698 89
imp 17699 89
all 17700
imp 17701 89
imp 17702 89
all 17703
imp 17704 89
imp 17705 89
all 17706
imp 17707 89
imp 17708 89
all 17709
imp 17710 89
imp 17711 89
all 17712
imp 17713 89
imp 17714 89
all 17715
imp 17716 89
imp 17717 89
all 17718
imp 17719 89
imp 5065 17534
imp 17721 89
imp 17722 89
all 17723
imp 17724 89
imp 17725 89
all 17726
imp 17727 89
imp 17728 89
all 17729
imp 17730 89
imp 17731 89
all 17732
imp 17733 89
imp 17734 89
all 17735
imp 17736 89
imp 17737 89
all 17738
imp 17739 89
imp 17740 89
all 17741
imp 17742 89
imp 17743 89
all 17744
imp 17745 89
imp 5065 17566
imp 17747 89
imp 17748 89
all 17749
imp 17750 89
imp 17751 89
all 17752
imp 17753 89
imp 17754 89
all 17755
imp 17756 89
imp 17757 89
all 17758
imp 17759 89
imp 17760 89
all 17761
imp 17762 89
imp 17763 89
all 17764
imp 17765 89
imp 17766 89
all 17767
imp 17768 89
imp 17769 89
all 17770
imp 17771 89
imp 17772 89
imp 17746 17773
imp 17774 89
imp 17775 89
all 17776
imp 17777 89
imp 17720 17778
all 17779
spec 14372 51 14374
spec 17780 5 17781
spec 17694 1 17782
mp 17480 17783 4973
* 117 173
= 5 17785
= 10015 1
+ 117 353
+ 132 4494
= 17789 1
* 17 117
+ 17791 117
* 132 288
= 1 17793
= 17793 1
* 117 7260
+ 51 117
* 132 17797
= 17798 1
+ 117 17791
spec 9719 17791 9720
+ 13062 353
* 132 51
+ 17803 4494
= 17804 1
= 17789 133
spec 11376 17 11377
refl 17788
law 17808
subst 17806 353 17791 17807 17809
+ 1 4494
= 17804 17811
spec 53 117 4973
refl 17802
law 17814
subst 17812 13062 117 17813 17815
subst 17805 17788 17800 17810 17816
* 132 221
+ 17803 4468
= 17818 17819
* 369 8
+ 4552 4555
= 17821 17822
all 17823
spec 74 117 4973
spec 17824 51 17825
spec 17820 17 17826
subst 17799 17802 17800 17817 17827
subst 17799 17800 17792 17801 17828
= 17793 4468
= 288 1
spec 9427 51 9428
+ 117 51
= 1 17833
= 17833 1
s 9220
= 17836 198
refl 7348
law 17838
subst 17837 7347 17 9211 17839
addS 17 0
law 17841
subst 17835 7348 173 17840 17842
refl 7344
law 17844
subst 17834 7344 173 17843 17845
subst 17831 7344 7260 17832 17846
refl 17785
law 17848
subst 17830 173 7260 17847 17849
subst 17795 17796 17792 17829 17850
subst 17794 17785 17792 17851 17849
subst 17790 17800 17792 17801 17810
subst 17790 17792 17785 17852 17853
= 10015 133
= 1 4494
imp 17661 17856
spec 17857 1 4973
mp 17560 17858 4973
refl 118
law 17860
subst 17855 1 353 17859 17861
subst 17787 17788 17785 17854 17862
imp 3288 3727
imp 17864 89
imp 17865 89
all 17866
imp 17867 89
imp 17868 89
all 17869
imp 17870 89
imp 17871 89
all 17872
imp 17873 89
imp 17874 89
all 17875
imp 17876 89
imp 17877 89
all 17878
imp 17879 89
imp 17880 89
all 17881
imp 17882 89
imp 17883 89
all 17884
imp 17885 89
imp 17886 89
all 17887
imp 17888 89
= 1 10015
imp 17889 17890
imp 5065 3727
imp 17892 89
imp 17893 89
all 17894
imp 17895 89
imp 17896 89
all 17897
imp 17898 89
imp 17899 89
all 17900
imp 17901 89
imp 17902 89
all 17903
imp 17904 89
imp 17905 89
all 17906
imp 17907 89
imp 17908 89
all 17909
imp 17910 89
imp 17911 89
all 17912
imp 17913 89
imp 17914 89
all 17915
imp 17916 89
= 1 480
imp 17917 17918
all 17919
spec 3757 117 4973
spec 17920 1 17921
spec 17891 5 17922
mp 17592 17923 4973
subst 4510 118 17785 17863 17924
intro 17925
mp 17592 4973 4973
intro 17927
intro 17928
mp 17594 4973 17929
intro 17930
dne 17931
mp 17592 17926 17932
intro 17933
mp 17560 4973 4973
intro 17935
intro 17936
mp 17594 4973 17937
intro 17938
dne 17939
mp 17560 17934 17940
intro 17941
mp 17595 17942 4973
mp 17786 4973 17943
intro 17944
gen 17945
mp 17597 17784 17946
intro 17947
dne 17948
intro 17949
gen 17950
intro 17951
gen 17952
mp 17486 17528 17953
gen 17954
mp 3830 17448 17955
intro 17956
= 524 0
imp 4384 16560
= 747 51
= 695 762
imp 8442 17961
imp 17960 17962
= 747 747
imp 17964 16569
= 752 747
imp 17966 89
all 17967
imp 17968 89
imp 17969 16575
= 747 6
= 752 1077
imp 17972 89
all 17973
imp 17974 89
+ 1082 747
= 942 17976
imp 17977 89
all 17978
imp 17979 89
imp 17980 89
imp 17975 17981
imp 17982 89
imp 17983 16669
imp 17984 89
imp 17985 89
imp 8304 17986
imp 17987 89
imp 17988 89
imp 688 17989
imp 17990 89
imp 17991 89
all 17992
imp 17993 89
imp 17994 89
all 17995
imp 17996 89
imp 17997 89
all 17998
imp 17999 89
imp 16578 18000
imp 17971 18001
all 18002
all 18003
imp 18004 89
imp 17970 18005
imp 18006 89
imp 18007 89
imp 17965 18008
imp 18009 89
imp 18010 89
imp 17963 18011
imp 18012 89
imp 18013 89
imp 17959 18014
imp 18015 89
mp 17964 4973 7813
mp 8442 18017 8493
intro 18018
mp 18004 4973 4973
intro 18020
intro 18021
mp 18006 4973 18022
intro 18023
dne 18024
mp 18004 18019 18025
intro 18026
mp 17970 4973 4973
intro 18028
intro 18029
mp 18006 4973 18030
intro 18031
dne 18032
mp 17970 18027 18033
intro 18034
mp 18007 4973 4973
intro 18036
intro 18037
mp 18009 4973 18038
intro 18039
dne 18040
mp 18007 18035 18041
intro 18042
mp 17965 4973 4973
intro 18044
intro 18045
mp 18009 4973 18046
intro 18047
dne 18048
mp 17965 18043 18049
intro 18050
mp 18010 4973 4973
intro 18052
intro 18053
mp 18012 4973 18054
intro 18055
dne 18056
mp 18010 18051 18057
intro 18058
mp 17963 4973 4973
intro 18060
intro 18061
mp 18012 4973 18062
intro 18063
dne 18064
mp 17963 18059 18065
intro 18066
mp 18013 4973 4973
intro 18068
intro 18069
mp 18015 4973 18070
intro 18071
dne 18072
mp 18013 18067 18073
intro 18074
mp 17959 4973 4973
intro 18076
intro 18077
mp 18015 4973 18078
intro 18079
dne 18080
mp 17959 18075 18081
intro 18082
= 752 3915
imp 18084 89
all 18085
imp 18086 89
+ 3920 747
= 762 18088
imp 18089 89
all 18090
imp 18091 89
imp 18092 89
imp 18087 18093
imp 18094 89
imp 4384 757
imp 8442 1828
imp 17960 18097
imp 17964 16942
imp 17969 16948
= 752 1552
imp 18101 89
all 18102
imp 18103 89
+ 1557 747
= 949 18105
imp 18106 89
all 18107
imp 18108 89
imp 18109 89
imp 18104 18110
imp 18111 89
imp 18112 17049
imp 18113 89
imp 18114 89
imp 8359 18115
imp 18116 89
imp 18117 89
imp 924 18118
imp 18119 89
imp 18120 89
all 18121
imp 18122 89
imp 18123 89
all 18124
imp 18125 89
imp 18126 89
all 18127
imp 18128 89
imp 16578 18129
imp 17971 18130
all 18131
all 18132
imp 18133 89
imp 18100 18134
imp 18135 89
imp 18136 89
imp 18099 18137
imp 18138 89
imp 18139 89
imp 18098 18140
imp 18141 89
imp 18142 89
imp 18096 18143
imp 18144 89
imp 3939 18145
imp 16934 18146
imp 18095 18147
imp 2414 18148
= 752 17088
imp 18150 89
all 18151
imp 18152 89
+ 17093 747
= 1023 18154
imp 18155 89
all 18156
imp 18157 89
imp 18158 89
imp 18153 18159
imp 18160 89
imp 4384 739
imp 742 16938
imp 17960 18163
imp 17964 749
imp 17969 758
= 752 1062
imp 18167 89
all 18168
imp 18169 89
+ 1067 747
= 1000 18171
imp 18172 89
all 18173
imp 18174 89
imp 18175 89
imp 18170 18176
imp 18177 89
imp 18178 1921
imp 18179 89
imp 18180 89
imp 8600 18181
imp 18182 89
imp 18183 89
imp 2066 18184
imp 18185 89
imp 18186 89
all 18187
imp 18188 89
imp 18189 89
all 18190
imp 18191 89
imp 18192 89
all 18193
imp 18194 89
imp 761 18195
imp 17971 18196
all 18197
all 18198
imp 18199 89
imp 18166 18200
imp 18201 89
imp 18202 89
imp 18165 18203
imp 18204 89
imp 18205 89
imp 18164 18206
imp 18207 89
imp 18208 89
imp 18162 18209
imp 18210 89
imp 16229 18211
imp 16189 18212
imp 18161 18213
imp 8210 18214
all 18215
imp 3060 17311
imp 18217 89
imp 18218 89
imp 740 18219
imp 18220 89
imp 16256 18221
imp 17195 18222
imp 17183 18223
imp 2317 18224
all 18225
all 18226
spec 2970 1 4973
spec 18227 747 18228
spec 18216 0 18229
spec 18149 695 18230
mp 384 18231 4973
mp 3159 18232 4973
mp 3097 18233 4973
mp 3109 18234 4973
mp 18016 18083 18235
intro 18236
mp 3109 18237 17338
intro 18238
mp 3097 18239 17346
intro 18240
mp 3759 4973 17351
intro 18242
dne 18243
mp 3112 18241 18244
intro 18245
mp 3159 4973 4973
intro 18247
intro 18248
mp 3759 4973 18249
intro 18250
dne 18251
mp 3159 18246 18252
intro 18253
mp 3760 4973 4973
intro 18255
intro 18256
mp 3762 4973 18257
intro 18258
dne 18259
mp 3760 18254 18260
intro 18261
mp 3762 4973 8062
intro 18263
dne 18264
mp 384 18262 18265
intro 18266
mp 3763 4973 4973
intro 18268
intro 18269
mp 3765 4973 18270
intro 18271
dne 18272
mp 3763 18267 18273
intro 18274
mp 2971 4973 4973
intro 18276
intro 18277
mp 3765 4973 18278
intro 18279
dne 18280
mp 2971 18275 18281
intro 18282
mp 3766 18283 4973
mp 16568 4973 18284
intro 18285
gen 18286
mp 3768 4973 18287
intro 18288
dne 18289
mp 17958 4973 18290
intro 18291
gen 18292
mp 3771 4973 18293
intro 18294
dne 18295
mp 8337 4973 18296
intro 18297
gen 18298
mp 3774 4973 18299
intro 18300
dne 18301
mp 8281 4973 18302
intro 18303
gen 18304
mp 3777 4973 18305
intro 18306
dne 18307
mp 4678 4973 18308
intro 18309
gen 18310
mp 3780 4973 18311
intro 18312
dne 18313
mp 8176 4973 18314
intro 18315
gen 18316
mp 3783 4973 18317
intro 18318
dne 18319
mp 738 4973 18320
intro 18321
gen 18322
mp 3786 4973 18323
intro 18324
dne 18325
mp 742 4973 18326
intro 18327
gen 18328
mp 3789 4973 18329
intro 18330
dne 18331
intro 18332
gen 18333
gen 18334
mp 3793 17957 18335
intro 18336
imp 3085 3559
imp 18338 89
imp 18339 89
imp 384 18340
imp 18341 89
imp 18342 89
imp 3685 18343
imp 18344 89
imp 18345 89
all 18346
imp 18347 89
imp 18348 89
all 18349
imp 18350 89
imp 18351 89
all 18352
imp 18353 89
imp 18354 89
all 18355
imp 18356 89
imp 18357 89
all 18358
imp 18359 89
imp 18360 89
all 18361
imp 18362 89
imp 18363 89
all 18364
imp 18365 89
imp 18366 89
all 18367
imp 18368 89
+ 17 6
= 1 18370
imp 18369 18371
all 18372
imp 3756 18373
all 18374
= 1 6567
imp 3510 18376
all 18377
ind 3756
imp 3685 3119
imp 18380 89
imp 18381 89
all 18382
imp 18383 89
imp 18384 89
all 18385
imp 18386 89
imp 18387 89
all 18388
imp 18389 89
imp 18390 89
all 18391
imp 18392 89
imp 18393 89
all 18394
imp 18395 89
imp 18396 89
all 18397
imp 18398 89
imp 18399 89
all 18400
imp 18401 89
imp 18402 89
all 18403
imp 18404 89
imp 18405 4106
spec 3513 5 4973
spec 18406 1 18407
mp 3510 18408 4973
subst 109 5 6567 10239 18409
intro 18410
gen 18411
mp 18378 18379 18412
imp 3085 3594
imp 18414 89
imp 18415 89
imp 384 18416
imp 18417 89
imp 18418 89
imp 3530 18419
imp 18420 89
imp 18421 89
all 18422
imp 18423 89
imp 18424 89
all 18425
imp 18426 89
imp 18427 89
all 18428
imp 18429 89
imp 18430 89
all 18431
imp 18432 89
imp 18433 89
all 18434
imp 18435 89
imp 18436 89
all 18437
imp 18438 89
imp 18439 89
all 18440
imp 18441 89
imp 18442 89
all 18443
imp 18444 89
imp 2986 3629
imp 18446 89
imp 18447 89
imp 384 18448
imp 18449 89
imp 18450 89
imp 3530 18451
imp 18452 89
imp 18453 89
all 18454
imp 18455 89
imp 18456 89
all 18457
imp 18458 89
imp 18459 89
all 18460
imp 18461 89
imp 18462 89
all 18463
imp 18464 89
imp 18465 89
all 18466
imp 18467 89
imp 18468 89
all 18469
imp 18470 89
imp 18471 89
all 18472
imp 18473 89
imp 18474 89
all 18475
imp 18476 89
imp 18477 89
imp 18445 18478
imp 18479 89
imp 18480 89
all 18481
imp 3085 3443
imp 18483 89
imp 18484 89
imp 384 18485
imp 18486 89
imp 18487 89
imp 3530 18488
imp 18489 89
imp 18490 89
all 18491
imp 18492 89
imp 18493 89
all 18494
imp 18495 89
imp 18496 89
all 18497
imp 18498 89
imp 18499 89
all 18500
imp 18501 89
imp 18502 89
all 18503
imp 18504 89
imp 18505 89
all 18506
imp 18507 89
imp 18508 89
all 18509
imp 18510 89
imp 18511 89
all 18512
imp 18513 89
imp 3085 6038
imp 18515 89
imp 18516 89
imp 384 18517
imp 18518 89
imp 18519 89
imp 3288 18520
imp 18521 89
imp 18522 89
all 18523
imp 18524 89
imp 18525 89
all 18526
imp 18527 89
imp 18528 89
all 18529
imp 18530 89
imp 18531 89
all 18532
imp 18533 89
imp 18534 89
all 18535
imp 18536 89
imp 18537 89
all 18538
imp 18539 89
imp 18540 89
all 18541
imp 18542 89
imp 18543 89
all 18544
imp 18545 89
imp 3288 18451
imp 18547 89
imp 18548 89
all 18549
imp 18550 89
imp 18551 89
all 18552
imp 18553 89
imp 18554 89
all 18555
imp 18556 89
imp 18557 89
all 18558
imp 18559 89
imp 18560 89
all 18561
imp 18562 89
imp 18563 89
all 18564
imp 18565 89
imp 18566 89
all 18567
imp 18568 89
imp 18569 89
all 18570
imp 18571 89
imp 18572 89
imp 18546 18573
imp 18574 89
imp 18575 89
all 18576
imp 18577 89
imp 18514 18578
imp 3288 18343
imp 18580 89
imp 18581 89
all 18582
imp 18583 89
imp 18584 89
all 18585
imp 18586 89
imp 18587 89
all 18588
imp 18589 89
imp 18590 89
all 18591
imp 18592 89
imp 18593 89
all 18594
imp 18595 89
imp 18596 89
all 18597
imp 18598 89
imp 18599 89
all 18600
imp 18601 89
imp 18602 89
all 18603
imp 18604 89
imp 5065 18419
imp 18606 89
imp 18607 89
all 18608
imp 18609 89
imp 18610 89
all 18611
imp 18612 89
imp 18613 89
all 18614
imp 18615 89
imp 18616 89
all 18617
imp 18618 89
imp 18619 89
all 18620
imp 18621 89
imp 18622 89
all 18623
imp 18624 89
imp 18625 89
all 18626
imp 18627 89
imp 18628 89
all 18629
imp 18630 89
imp 5065 18451
imp 18632 89
imp 18633 89
all 18634
imp 18635 89
imp 18636 89
all 18637
imp 18638 89
imp 18639 89
all 18640
imp 18641 89
imp 18642 89
all 18643
imp 18644 89
imp 18645 89
all 18646
imp 18647 89
imp 18648 89
all 18649
imp 18650 89
imp 18651 89
all 18652
imp 18653 89
imp 18654 89
all 18655
imp 18656 89
imp 18657 89
imp 18631 18658
imp 18659 89
imp 18660 89
all 18661
imp 18662 89
imp 18605 18663
all 18664
spec 14372 0 14374
spec 18665 5 18666
spec 18579 1 18667
mp 18369 18668 4973
+ 117 173
= 5 18670
s 4586
s 10227
= 18673 1
+ 51 4554
+ 132 288
= 1 18676
= 18676 1
+ 117 7260
+ 132 17797
= 18680 1
+ 51 4586
+ 51 10227
= 18683 221
refl 18682
law 18685
subst 18684 4586 4554 11522 18686
+ 132 221
+ 51 133
= 18688 18689
+ 369 8
+ 5 9369
= 18691 18692
all 18693
spec 34 117 4973
spec 18694 51 18695
spec 18690 17 18696
subst 18681 18682 18675 18687 18697
= 18676 133
refl 18670
law 18700
subst 18699 173 7260 17847 18701
subst 18678 18679 18675 18698 18702
subst 18677 18670 18675 18703 18701
+ 4554 51
+ 9957 51
= 18706 1
+ 17 17797
+ 117 221
+ 51 118
= 18709 18710
spec 10415 51 10416
spec 18711 117 18712
+ 17 17833
+ 132 51
+ 117 18715
= 18716 118
spec 9719 51 9720
refl 18714
law 18719
subst 18717 17833 17797 18718 18720
spec 10429 51 10434
subst 18707 18714 18708 18721 18722
subst 18707 18708 18675 18713 18723
s 4554
= 1 18706
+ 4554 0
s 18727
+ 9957 0
s 18729
= 18730 198
add0 4554
law 18732
refl 18728
law 18734
subst 18731 18727 4554 18733 18735
addS 4554 0
law 18737
subst 18707 18728 18725 18736 18738
refl 18705
law 18740
subst 18726 18705 18725 18739 18741
= 18673 198
refl 18672
law 18744
subst 18743 4586 4554 11522 18745
subst 18674 18725 18705 18742 18746
subst 18674 18705 18675 18724 18747
subst 18674 18675 18670 18704 18748
= 6 198
imp 18546 11521
spec 18751 1 4973
mp 18445 18752 4973
refl 198
law 18754
subst 18750 1 4586 18753 18755
subst 6558 18672 18670 18749 18756
imp 3288 3691
imp 18758 89
imp 18759 89
all 18760
imp 18761 89
imp 18762 89
all 18763
imp 18764 89
imp 18765 89
all 18766
imp 18767 89
imp 18768 89
all 18769
imp 18770 89
imp 18771 89
all 18772
imp 18773 89
imp 18774 89
all 18775
imp 18776 89
imp 18777 89
all 18778
imp 18779 89
imp 18780 89
all 18781
imp 18782 89
imp 18783 739
imp 5065 3691
imp 18785 89
imp 18786 89
all 18787
imp 18788 89
imp 18789 89
all 18790
imp 18791 89
imp 18792 89
all 18793
imp 18794 89
imp 18795 89
all 18796
imp 18797 89
imp 18798 89
all 18799
imp 18800 89
imp 18801 89
all 18802
imp 18803 89
imp 18804 89
all 18805
imp 18806 89
imp 18807 89
all 18808
imp 18809 89
imp 18810 739
all 18811
spec 3720 117 4973
spec 18812 1 18813
spec 18784 5 18814
mp 18477 18815 4973
subst 4510 198 18670 18757 18816
intro 18817
mp 18477 4973 4973
intro 18819
intro 18820
mp 18479 4973 18821
intro 18822
dne 18823
mp 18477 18818 18824
intro 18825
mp 18445 4973 4973
intro 18827
intro 18828
mp 18479 4973 18829
intro 18830
dne 18831
mp 18445 18826 18832
intro 18833
mp 18480 18834 4973
mp 18671 4973 18835
intro 18836
gen 18837
mp 18482 18669 18838
intro 18839
dne 18840
intro 18841
gen 18842
intro 18843
gen 18844
mp 18375 18413 18845
gen 18846
mp 3758 18337 18847
intro 18848
= 5 173
= 17 288
= 117 566
= 132 568
= 369 854
= 517 2006
= 524 771
= 695 1973
imp 8442 18857
= 762 0
imp 18859 16564
imp 7725 18860
= 0 747
imp 18859 16568
imp 18862 18863
= 752 0
imp 18865 89
all 18866
imp 18867 89
imp 18859 16560
imp 18868 18869
= 0 6
= 979 198
= 221 1077
imp 18873 89
all 18874
imp 18875 89
+ 1082 0
= 942 18877
imp 18878 89
all 18879
imp 18880 89
imp 18881 89
imp 18876 18882
imp 18883 89
imp 18884 16669
imp 18885 89
imp 18886 89
imp 8304 18887
imp 18888 89
imp 18889 89
imp 688 18890
imp 18891 89
imp 18892 89
all 18893
imp 18894 89
imp 18895 89
all 18896
imp 18897 89
imp 18898 89
all 18899
imp 18900 89
imp 18872 18901
imp 18871 18902
all 18903
all 18904
imp 18905 89
imp 18870 18906
imp 18907 89
imp 18908 89
imp 18864 18909
imp 18910 89
imp 18911 89
imp 18861 18912
imp 18913 89
imp 18914 89
imp 18858 18915
imp 18916 89
mp 8442 4973 8493
intro 18918
mp 18905 4973 4973
intro 18920
intro 18921
mp 18907 4973 18922
intro 18923
dne 18924
mp 18905 18919 18925
intro 18926
mp 18870 4973 4973
intro 18928
intro 18929
mp 18907 4973 18930
intro 18931
dne 18932
mp 18870 18927 18933
intro 18934
mp 18908 4973 4973
intro 18936
intro 18937
mp 18910 4973 18938
intro 18939
dne 18940
mp 18908 18935 18941
intro 18942
mp 18864 4973 4973
intro 18944
intro 18945
mp 18910 4973 18946
intro 18947
dne 18948
mp 18864 18943 18949
intro 18950
mp 18911 4973 4973
intro 18952
intro 18953
mp 18913 4973 18954
intro 18955
dne 18956
mp 18911 18951 18957
intro 18958
mp 18861 4973 4973
intro 18960
intro 18961
mp 18913 4973 18962
intro 18963
dne 18964
mp 18861 18959 18965
intro 18966
mp 18914 4973 4973
intro 18968
intro 18969
mp 18916 4973 18970
intro 18971
dne 18972
mp 18914 18967 18973
intro 18974
mp 18858 4973 4973
intro 18976
intro 18977
mp 18916 4973 18978
intro 18979
dne 18980
mp 18858 18975 18981
intro 18982
= 221 3915
imp 18984 89
all 18985
imp 18986 89
+ 3920 0
= 762 18988
imp 18989 89
all 18990
imp 18991 89
imp 18992 89
imp 18987 18993
imp 18994 89
= 3305 519
imp 18996 89
all 18997
imp 18998 89
+ 525 979
= 524 19000
imp 19001 89
all 19002
imp 19003 89
imp 19004 89
imp 18999 19005
imp 19006 89
= 1 1975
imp 8442 19008
= 1023 0
imp 19010 16938
imp 7725 19011
imp 19010 196
imp 18862 19013
imp 19010 757
imp 18868 19015
= 986 198
= 221 1552
imp 19018 89
all 19019
imp 19020 89
+ 1557 0
= 949 19022
imp 19023 89
all 19024
imp 19025 89
imp 19026 89
imp 19021 19027
imp 19028 89
imp 19029 17049
imp 19030 89
imp 19031 89
imp 8359 19032
imp 19033 89
imp 19034 89
imp 924 19035
imp 19036 89
imp 19037 89
all 19038
imp 19039 89
imp 19040 89
all 19041
imp 19042 89
imp 19043 89
all 19044
imp 19045 89
imp 19017 19046
imp 18871 19047
all 19048
all 19049
imp 19050 89
imp 19016 19051
imp 19052 89
imp 19053 89
imp 19014 19054
imp 19055 89
imp 19056 89
imp 19012 19057
imp 19058 89
imp 19059 89
imp 19009 19060
imp 19061 89
imp 3939 19062
imp 19007 19063
imp 18995 19064
imp 2414 19065
= 221 17088
imp 19067 89
all 19068
imp 19069 89
+ 17093 0
= 1023 19071
imp 19072 89
all 19073
imp 19074 89
imp 19075 89
imp 19070 19076
imp 19077 89
imp 8442 739
imp 7725 3059
imp 18862 749
imp 18868 758
= 221 1062
imp 19083 89
all 19084
imp 19085 89
+ 1067 0
= 1000 19087
imp 19088 89
all 19089
imp 19090 89
imp 19091 89
imp 19086 19092
imp 19093 89
imp 19094 1921
imp 19095 89
imp 19096 89
imp 8600 19097
imp 19098 89
imp 19099 89
imp 2066 19100
imp 19101 89
imp 19102 89
all 19103
imp 19104 89
imp 19105 89
all 19106
imp 19107 89
imp 19108 89
all 19109
imp 19110 89
imp 761 19111
imp 18871 19112
all 19113
all 19114
imp 19115 89
imp 19082 19116
imp 19117 89
imp 19118 89
imp 19081 19119
imp 19120 89
imp 19121 89
imp 19080 19122
imp 19123 89
imp 19124 89
imp 19079 19125
imp 19126 89
imp 16229 19127
imp 16189 19128
imp 19078 19129
imp 8210 19130
all 19131
spec 17322 0 17323
spec 19132 762 19133
spec 19066 695 19134
mp 384 19135 4973
mp 2986 19136 4973
mp 3391 19137 4973
mp 3109 19138 4973
mp 18917 18983 19139
intro 19140
mp 3392 4973 17335
intro 19142
dne 19143
mp 3109 19141 19144
intro 19145
mp 3391 4973 4973
intro 19147
intro 19148
mp 3392 4973 19149
intro 19150
dne 19151
mp 3391 19146 19152
intro 19153
mp 3393 4973 4973
intro 19155
intro 19156
mp 3686 4973 19157
intro 19158
dne 19159
mp 3393 19154 19160
intro 19161
mp 2986 4973 4973
intro 19163
intro 19164
mp 3686 4973 19165
intro 19166
dne 19167
mp 2986 19162 19168
intro 19169
mp 3687 4973 4973
intro 19171
intro 19172
mp 3689 4973 19173
intro 19174
dne 19175
mp 3687 19170 19176
intro 19177
mp 3689 4973 8062
intro 19179
dne 19180
mp 384 19178 19181
intro 19182
mp 3690 4973 4973
intro 19184
intro 19185
mp 3692 4973 19186
intro 19187
dne 19188
mp 3690 19183 19189
intro 19190
mp 3692 4973 17388
intro 19192
dne 19193
mp 3685 19191 19194
intro 19195
mp 3693 19196 4973
mp 18857 4973 19197
intro 19198
gen 19199
mp 3695 4973 19200
intro 19201
dne 19202
mp 18856 4973 19203
intro 19204
gen 19205
mp 3698 4973 19206
intro 19207
dne 19208
mp 18855 4973 19209
intro 19210
gen 19211
mp 3701 4973 19212
intro 19213
dne 19214
mp 18854 4973 19215
intro 19216
gen 19217
mp 3704 4973 19218
intro 19219
dne 19220
mp 18853 4973 19221
intro 19222
gen 19223
mp 3707 4973 19224
intro 19225
dne 19226
mp 18852 4973 19227
intro 19228
gen 19229
mp 3710 4973 19230
intro 19231
dne 19232
mp 18851 4973 19233
intro 19234
gen 19235
mp 3713 4973 19236
intro 19237
dne 19238
mp 18850 4973 19239
intro 19240
gen 19241
mp 3716 4973 19242
intro 19243
dne 19244
intro 19245
gen 19246
gen 19247
gen 19248
mp 3721 18849 19249
intro 19250
imp 5080 6038
imp 19252 89
imp 19253 89
imp 384 19254
imp 19255 89
imp 19256 89
imp 5065 19257
imp 19258 89
imp 19259 89
all 19260
imp 19261 89
imp 19262 89
all 19263
imp 19264 89
imp 19265 89
all 19266
imp 19267 89
imp 19268 89
all 19269
imp 19270 89
imp 19271 89
all 19272
imp 19273 89
imp 19274 89
all 19275
imp 19276 89
imp 19277 89
all 19278
imp 19279 89
imp 19280 89
all 19281
imp 19282 89
imp 5153 6437
imp 19284 89
imp 19285 89
imp 384 19286
imp 19287 89
imp 19288 89
imp 5065 19289
imp 19290 89
imp 19291 89
all 19292
imp 19293 89
imp 19294 89
all 19295
imp 19296 89
imp 19297 89
all 19298
imp 19299 89
imp 19300 89
all 19301
imp 19302 89
imp 19303 89
all 19304
imp 19305 89
imp 19306 89
all 19307
imp 19308 89
imp 19309 89
all 19310
imp 19311 89
imp 19312 89
all 19313
imp 19314 89
imp 19315 89
imp 19283 19316
imp 19317 89
imp 19318 89
all 19319
imp 19320 89
imp 5267 3110
imp 19322 89
imp 19323 89
imp 5255 19324
imp 19325 89
imp 19326 89
imp 384 19327
imp 19328 89
imp 19329 89
imp 5241 19330
imp 19331 89
imp 19332 89
all 19333
imp 19334 89
imp 19335 89
all 19336
imp 19337 89
imp 19338 89
all 19339
imp 19340 89
imp 19341 89
all 19342
imp 19343 89
imp 19344 89
all 19345
imp 19346 89
imp 19347 89
all 19348
imp 19349 89
imp 19350 89
all 19351
imp 19352 89
imp 19353 89
all 19354
imp 19355 89
= 3367 3005
imp 19357 89
all 19358
imp 19359 89
+ 3010 986
= 132 19361
imp 19362 89
all 19363
imp 19364 89
imp 19365 89
imp 19360 19366
imp 19367 89
imp 19368 89
imp 3001 19369
imp 19370 89
imp 19371 89
imp 5315 19372
imp 19373 89
imp 19374 89
imp 384 19375
imp 19376 89
imp 19377 89
imp 5241 19378
imp 19379 89
imp 19380 89
all 19381
imp 19382 89
imp 19383 89
all 19384
imp 19385 89
imp 19386 89
all 19387
imp 19388 89
imp 19389 89
all 19390
imp 19391 89
imp 19392 89
all 19393
imp 19394 89
imp 19395 89
all 19396
imp 19397 89
imp 19398 89
all 19399
imp 19400 89
imp 19401 89
all 19402
imp 19403 89
imp 19404 89
imp 19356 19405
imp 19406 89
imp 19407 89
all 19408
imp 19409 89
= 5303 2988
imp 19411 89
all 19412
imp 19413 89
+ 2993 949
= 517 19415
imp 19416 89
all 19417
imp 19418 89
imp 19419 89
imp 19414 19420
imp 19421 89
imp 19422 3110
imp 19423 89
imp 19424 89
imp 5430 19425
imp 19426 89
imp 19427 89
imp 384 19428
imp 19429 89
imp 19430 89
imp 5415 19431
imp 19432 89
imp 19433 89
all 19434
imp 19435 89
imp 19436 89
all 19437
imp 19438 89
imp 19439 89
all 19440
imp 19441 89
imp 19442 89
all 19443
imp 19444 89
imp 19445 89
all 19446
imp 19447 89
imp 19448 89
all 19449
imp 19450 89
imp 19451 89
all 19452
imp 19453 89
imp 19454 89
all 19455
imp 19456 89
= 5141 3005
imp 19458 89
all 19459
imp 19460 89
+ 3010 942
= 132 19462
imp 19463 89
all 19464
imp 19465 89
imp 19466 89
imp 19461 19467
imp 19468 89
imp 19469 89
imp 3001 19470
imp 19471 89
imp 19472 89
imp 5475 19473
imp 19474 89
imp 19475 89
imp 384 19476
imp 19477 89
imp 19478 89
imp 5415 19479
imp 19480 89
imp 19481 89
all 19482
imp 19483 89
imp 19484 89
all 19485
imp 19486 89
imp 19487 89
all 19488
imp 19489 89
imp 19490 89
all 19491
imp 19492 89
imp 19493 89
all 19494
imp 19495 89
imp 19496 89
all 19497
imp 19498 89
imp 19499 89
all 19500
imp 19501 89
imp 19502 89
all 19503
imp 19504 89
imp 19505 89
imp 19457 19506
imp 19507 89
imp 19508 89
all 19509
imp 19510 89
+ 16952 1
= 19512 2973
imp 19513 89
all 19514
imp 19515 89
+ 2978 16951
= 695 19517
imp 19518 89
all 19519
imp 19520 89
imp 19521 89
imp 19516 19522
imp 19523 89
= 5463 2988
imp 19525 89
all 19526
imp 19527 89
+ 2993 1000
= 517 19529
imp 19530 89
all 19531
imp 19532 89
imp 19533 89
imp 19528 19534
imp 19535 89
imp 19536 3110
imp 19537 89
imp 19538 89
imp 19524 19539
imp 19540 89
imp 19541 89
imp 384 19542
imp 19543 89
imp 19544 89
imp 5558 19545
imp 19546 89
imp 19547 89
all 19548
imp 19549 89
imp 19550 89
all 19551
imp 19552 89
imp 19553 89
all 19554
imp 19555 89
imp 19556 89
all 19557
imp 19558 89
imp 19559 89
all 19560
imp 19561 89
imp 19562 89
all 19563
imp 19564 89
imp 19565 89
all 19566
imp 19567 89
imp 19568 89
all 19569
imp 19570 89
+ 16951 1
= 19572 2973
imp 19573 89
all 19574
imp 19575 89
+ 2978 1007
= 695 19577
imp 19578 89
all 19579
imp 19580 89
imp 19581 89
imp 19576 19582
imp 19583 89
= 5303 3005
imp 19585 89
all 19586
imp 19587 89
+ 3010 949
= 132 19589
imp 19590 89
all 19591
imp 19592 89
imp 19593 89
imp 19588 19594
imp 19595 89
imp 19596 89
imp 3001 19597
imp 19598 89
imp 19599 89
imp 19584 19600
imp 19601 89
imp 19602 89
imp 384 19603
imp 19604 89
imp 19605 89
imp 5558 19606
imp 19607 89
imp 19608 89
all 19609
imp 19610 89
imp 19611 89
all 19612
imp 19613 89
imp 19614 89
all 19615
imp 19616 89
imp 19617 89
all 19618
imp 19619 89
imp 19620 89
all 19621
imp 19622 89
imp 19623 89
all 19624
imp 19625 89
imp 19626 89
all 19627
imp 19628 89
imp 19629 89
all 19630
imp 19631 89
imp 19632 89
imp 19571 19633
imp 19634 89
imp 19635 89
all 19636
imp 19637 89
= 1 797
imp 742 19639
imp 741 19640
imp 19641 2537
imp 19642 89
imp 19643 89
imp 740 19644
imp 19645 89
imp 2512 19646
imp 2500 19647
imp 2488 19648
imp 2126 19649
all 19650
all 19651
all 19652
all 19653
+ 17115 1
= 19655 2973
imp 19656 89
all 19657
imp 19658 89
+ 2978 17114
= 695 19660
imp 19661 89
all 19662
imp 19663 89
imp 19664 89
imp 19659 19665
imp 19666 89
= 19572 2988
imp 19668 89
all 19669
imp 19670 89
+ 2993 1007
= 517 19672
imp 19673 89
all 19674
imp 19675 89
imp 19676 89
imp 19671 19677
imp 19678 89
imp 19679 3110
imp 19680 89
imp 19681 89
imp 19667 19682
imp 19683 89
imp 19684 89
imp 384 19685
imp 19686 89
imp 19687 89
imp 19654 19688
imp 19689 89
imp 19690 89
all 19691
imp 19692 89
imp 19693 89
all 19694
imp 19695 89
imp 19696 89
all 19697
imp 19698 89
imp 19699 89
all 19700
imp 19701 89
imp 19702 89
all 19703
imp 19704 89
imp 19705 89
all 19706
imp 19707 89
imp 19708 89
all 19709
imp 19710 89
imp 19711 89
all 19712
imp 19713 89
+ 17114 1
= 19715 2973
imp 19716 89
all 19717
imp 19718 89
+ 2978 963
= 695 19720
imp 19721 89
all 19722
imp 19723 89
imp 19724 89
imp 19719 19725
imp 19726 89
= 5463 3005
imp 19728 89
all 19729
imp 19730 89
+ 3010 1000
= 132 19732
imp 19733 89
all 19734
imp 19735 89
imp 19736 89
imp 19731 19737
imp 19738 89
imp 19739 89
imp 3001 19740
imp 19741 89
imp 19742 89
imp 19727 19743
imp 19744 89
imp 19745 89
imp 384 19746
imp 19747 89
imp 19748 89
imp 19654 19749
imp 19750 89
imp 19751 89
all 19752
imp 19753 89
imp 19754 89
all 19755
imp 19756 89
imp 19757 89
all 19758
imp 19759 89
imp 19760 89
all 19761
imp 19762 89
imp 19763 89
all 19764
imp 19765 89
imp 19766 89
all 19767
imp 19768 89
imp 19769 89
all 19770
imp 19771 89
imp 19772 89
all 19773
imp 19774 89
imp 19775 89
imp 19714 19776
imp 19777 89
imp 19778 89
all 19779
imp 19780 89
= 1 773
imp 742 19782
imp 741 19783
imp 19784 2537
imp 19785 89
imp 19786 89
imp 740 19787
imp 19788 89
imp 2512 19789
imp 2500 19790
imp 2488 19791
imp 2126 19792
all 19793
all 19794
all 19795
all 19796
s 743
s 19798
+ 19799 1
= 19800 2973
imp 19801 89
all 19802
imp 19803 89
+ 2978 19798
= 695 19805
imp 19806 89
all 19807
imp 19808 89
imp 19809 89
imp 19804 19810
imp 19811 89
= 19715 2988
imp 19813 89
all 19814
imp 19815 89
+ 2993 963
= 517 19817
imp 19818 89
all 19819
imp 19820 89
imp 19821 89
imp 19816 19822
imp 19823 89
imp 19824 3110
imp 19825 89
imp 19826 89
imp 19812 19827
imp 19828 89
imp 19829 89
imp 384 19830
imp 19831 89
imp 19832 89
imp 19797 19833
imp 19834 89
imp 19835 89
all 19836
imp 19837 89
imp 19838 89
all 19839
imp 19840 89
imp 19841 89
all 19842
imp 19843 89
imp 19844 89
all 19845
imp 19846 89
imp 19847 89
all 19848
imp 19849 89
imp 19850 89
all 19851
imp 19852 89
imp 19853 89
all 19854
imp 19855 89
imp 19856 89
all 19857
imp 19858 89
+ 19798 1
= 19860 2973
imp 19861 89
all 19862
imp 19863 89
+ 2978 743
= 695 19865
imp 19866 89
all 19867
imp 19868 89
imp 19869 89
imp 19864 19870
imp 19871 89
= 19572 3005
imp 19873 89
all 19874
imp 19875 89
+ 3010 1007
= 132 19877
imp 19878 89
all 19879
imp 19880 89
imp 19881 89
imp 19876 19882
imp 19883 89
imp 19884 89
imp 3001 19885
imp 19886 89
imp 19887 89
imp 19872 19888
imp 19889 89
imp 19890 89
imp 384 19891
imp 19892 89
imp 19893 89
imp 19797 19894
imp 19895 89
imp 19896 89
all 19897
imp 19898 89
imp 19899 89
all 19900
imp 19901 89
imp 19902 89
all 19903
imp 19904 89
imp 19905 89
all 19906
imp 19907 89
imp 19908 89
all 19909
imp 19910 89
imp 19911 89
all 19912
imp 19913 89
imp 19914 89
all 19915
imp 19916 89
imp 19917 89
all 19918
imp 19919 89
imp 19920 89
imp 19859 19921
imp 19922 89
imp 19923 89
all 19924
imp 19925 89
= 1 780
imp 742 19927
imp 741 19928
imp 19929 2537
imp 19930 89
imp 19931 89
imp 740 19932
imp 19933 89
imp 2512 19934
imp 2500 19935
imp 2488 19936
imp 2126 19937
all 19938
all 19939
all 19940
all 19941
s 813
s 19943
+ 19944 1
= 19945 2973
imp 19946 89
all 19947
imp 19948 89
+ 2978 19943
= 695 19950
imp 19951 89
all 19952
imp 19953 89
imp 19954 89
imp 19949 19955
imp 19956 89
= 19860 2988
imp 19958 89
all 19959
imp 19960 89
+ 2993 743
= 517 19962
imp 19963 89
all 19964
imp 19965 89
imp 19966 89
imp 19961 19967
imp 19968 89
imp 19969 3110
imp 19970 89
imp 19971 89
imp 19957 19972
imp 19973 89
imp 19974 89
imp 384 19975
imp 19976 89
imp 19977 89
imp 19942 19978
imp 19979 89
imp 19980 89
all 19981
imp 19982 89
imp 19983 89
all 19984
imp 19985 89
imp 19986 89
all 19987
imp 19988 89
imp 19989 89
all 19990
imp 19991 89
imp 19992 89
all 19993
imp 19994 89
imp 19995 89
all 19996
imp 19997 89
imp 19998 89
all 19999
imp 20000 89
imp 20001 89
all 20002
imp 20003 89
+ 19943 1
= 20005 2973
imp 20006 89
all 20007
imp 20008 89
+ 2978 813
= 695 20010
imp 20011 89
all 20012
imp 20013 89
imp 20014 89
imp 20009 20015
imp 20016 89
= 19715 3005
imp 20018 89
all 20019
imp 20020 89
+ 3010 963
= 132 20022
imp 20023 89
all 20024
imp 20025 89
imp 20026 89
imp 20021 20027
imp 20028 89
imp 20029 89
imp 3001 20030
imp 20031 89
imp 20032 89
imp 20017 20033
imp 20034 89
imp 20035 89
imp 384 20036
imp 20037 89
imp 20038 89
imp 19942 20039
imp 20040 89
imp 20041 89
all 20042
imp 20043 89
imp 20044 89
all 20045
imp 20046 89
imp 20047 89
all 20048
imp 20049 89
imp 20050 89
all 20051
imp 20052 89
imp 20053 89
all 20054
imp 20055 89
imp 20056 89
all 20057
imp 20058 89
imp 20059 89
all 20060
imp 20061 89
imp 20062 89
all 20063
imp 20064 89
imp 20065 89
imp 20004 20066
imp 20067 89
imp 20068 89
all 20069
imp 20070 89
imp 2126 2545
all 20072
all 20073
all 20074
all 20075
s 790
s 20077
+ 20078 1
= 20079 2973
imp 20080 89
all 20081
imp 20082 89
+ 2978 20077
= 695 20084
imp 20085 89
all 20086
imp 20087 89
imp 20088 89
imp 20083 20089
imp 20090 89
= 20005 2988
imp 20092 89
all 20093
imp 20094 89
+ 2993 813
= 517 20096
imp 20097 89
all 20098
imp 20099 89
imp 20100 89
imp 20095 20101
imp 20102 89
imp 20103 3110
imp 20104 89
imp 20105 89
imp 20091 20106
imp 20107 89
imp 20108 89
imp 384 20109
imp 20110 89
imp 20111 89
imp 20076 20112
imp 20113 89
imp 20114 89
all 20115
imp 20116 89
imp 20117 89
all 20118
imp 20119 89
imp 20120 89
all 20121
imp 20122 89
imp 20123 89
all 20124
imp 20125 89
imp 20126 89
all 20127
imp 20128 89
imp 20129 89
all 20130
imp 20131 89
imp 20132 89
all 20133
imp 20134 89
imp 20135 89
all 20136
imp 20137 89
+ 20077 1
= 20139 2973
imp 20140 89
all 20141
imp 20142 89
+ 2978 790
= 695 20144
imp 20145 89
all 20146
imp 20147 89
imp 20148 89
imp 20143 20149
imp 20150 89
= 19860 3005
imp 20152 89
all 20153
imp 20154 89
+ 3010 743
= 132 20156
imp 20157 89
all 20158
imp 20159 89
imp 20160 89
imp 20155 20161
imp 20162 89
imp 20163 89
imp 3001 20164
imp 20165 89
imp 20166 89
imp 20151 20167
imp 20168 89
imp 20169 89
imp 384 20170
imp 20171 89
imp 20172 89
imp 20076 20173
imp 20174 89
imp 20175 89
all 20176
imp 20177 89
imp 20178 89
all 20179
imp 20180 89
imp 20181 89
all 20182
imp 20183 89
imp 20184 89
all 20185
imp 20186 89
imp 20187 89
all 20188
imp 20189 89
imp 20190 89
all 20191
imp 20192 89
imp 20193 89
all 20194
imp 20195 89
imp 20196 89
all 20197
imp 20198 89
imp 20199 89
imp 20138 20200
imp 20201 89
imp 20202 89
all 20203
imp 20204 89
= 1975 0
= 695 3002
imp 20206 20207
= 1975 51
= 1973 0
= 695 979
imp 20210 20211
imp 20209 20212
= 1975 747
imp 20210 16568
imp 20214 20215
= 752 3304
imp 20217 89
all 20218
imp 20219 89
imp 20210 16560
imp 20220 20221
= 3289 6
= 3304 198
= 19512 1077
imp 20225 89
all 20226
imp 20227 89
+ 1082 16951
= 942 20229
imp 20230 89
all 20231
imp 20232 89
imp 20233 89
imp 20228 20234
imp 20235 89
imp 20236 16669
imp 20237 89
imp 20238 89
imp 8304 20239
imp 20240 89
imp 20241 89
imp 688 20242
imp 20243 89
imp 20244 89
all 20245
imp 20246 89
imp 20247 89
all 20248
imp 20249 89
imp 20250 89
all 20251
imp 20252 89
imp 20224 20253
imp 20223 20254
all 20255
all 20256
imp 20257 89
imp 20222 20258
imp 20259 89
imp 20260 89
imp 20216 20261
imp 20262 89
imp 20263 89
imp 20213 20264
imp 20265 89
imp 20266 89
imp 20208 20267
imp 20268 89
= 1975 1975
= 1973 1973
= 5243 1856
imp 20272 89
all 20273
imp 20274 89
+ 1861 1955
= 979 20276
imp 20277 89
all 20278
imp 20279 89
imp 20280 89
imp 20275 20281
imp 20282 89
= 5141 3915
imp 20284 89
all 20285
imp 20286 89
+ 3920 942
= 762 20288
imp 20289 89
all 20290
imp 20291 89
imp 20292 89
imp 20287 20293
imp 20294 89
= 670 519
imp 20296 89
all 20297
imp 20298 89
+ 525 117
= 524 20300
imp 20301 89
all 20302
imp 20303 89
imp 20304 89
imp 20299 20305
imp 20306 89
= 5303 1895
imp 20308 89
all 20309
imp 20310 89
+ 1900 949
= 979 20312
imp 20313 89
all 20314
imp 20315 89
imp 20316 89
imp 20311 20317
imp 20318 89
= 670 16643
imp 20320 89
all 20321
imp 20322 89
+ 16648 117
= 762 20324
imp 20325 89
all 20326
imp 20327 89
imp 20328 89
imp 20323 20329
imp 20330 89
* 6 517
s 20332
= 3367 20333
imp 20334 89
all 20335
imp 20336 89
* 1 20333
+ 20338 986
= 524 20339
imp 20340 89
all 20341
imp 20342 89
imp 20343 89
imp 20337 20344
imp 20345 89
imp 20346 89
imp 20331 20347
imp 20348 89
imp 20349 89
imp 20319 20350
imp 20351 89
imp 20352 89
imp 20307 20353
imp 20354 89
imp 20355 89
imp 20295 20356
imp 20357 89
imp 20358 89
imp 20283 20359
imp 20360 89
imp 20361 89
imp 4320 20362
imp 20363 89
imp 20364 89
imp 2370 20365
imp 20366 89
imp 20367 89
all 20368
imp 20369 89
imp 20370 89
all 20371
imp 20372 89
imp 20373 89
all 20374
= 3304 3304
= 1975 198
= 5418 1514
imp 20378 89
all 20379
imp 20380 89
+ 1519 5416
= 986 20382
imp 20383 89
all 20384
imp 20385 89
imp 20386 89
imp 20381 20387
imp 20388 89
= 567 1533
imp 20390 89
all 20391
imp 20392 89
+ 1538 132
= 1023 20394
imp 20395 89
all 20396
imp 20397 89
imp 20398 89
imp 20393 20399
imp 20400 89
= 670 690
imp 20402 89
all 20403
imp 20404 89
+ 696 117
= 695 20406
imp 20407 89
all 20408
imp 20409 89
imp 20410 89
imp 20405 20411
imp 20412 89
= 5463 17008
imp 20414 89
all 20415
imp 20416 89
+ 17013 1000
= 986 20418
imp 20419 89
all 20420
imp 20421 89
imp 20422 89
imp 20417 20423
imp 20424 89
= 670 17023
imp 20426 89
all 20427
imp 20428 89
+ 17028 117
= 1023 20430
imp 20431 89
all 20432
imp 20433 89
imp 20434 89
imp 20429 20435
imp 20436 89
imp 5153 89
imp 20437 20438
imp 20439 89
imp 20440 89
imp 20425 20441
imp 20442 89
imp 20443 89
imp 20413 20444
imp 20445 89
imp 20446 89
imp 20401 20447
imp 20448 89
imp 20449 89
imp 20389 20450
imp 20451 89
imp 20452 89
imp 4503 20453
imp 20454 89
imp 20455 89
imp 516 20456
imp 20457 89
imp 20458 89
all 20459
imp 20460 89
imp 20461 89
all 20462
imp 20463 89
imp 20464 89
all 20465
imp 20466 89
imp 20377 20467
imp 20376 20468
spec 20256 1023 4973
spec 20469 762 20470
mp 20270 20471 4973
mp 20271 20472 4973
= 1 1265
imp 742 20474
imp 741 20475
imp 20476 2537
imp 20477 89
imp 20478 89
imp 740 20479
imp 20480 89
imp 2512 20481
imp 2500 20482
imp 2488 20483
imp 2126 20484
all 20485
all 20486
all 20487
all 20488
s 797
s 20490
+ 20491 1
= 20492 2973
imp 20493 89
all 20494
imp 20495 89
+ 2978 20490
= 695 20497
imp 20498 89
all 20499
imp 20500 89
imp 20501 89
imp 20496 20502
imp 20503 89
= 20139 2988
imp 20505 89
all 20506
imp 20507 89
+ 2993 790
= 517 20509
imp 20510 89
all 20511
imp 20512 89
imp 20513 89
imp 20508 20514
imp 20515 89
imp 20516 3110
imp 20517 89
imp 20518 89
imp 20504 20519
imp 20520 89
imp 20521 89
imp 384 20522
imp 20523 89
imp 20524 89
imp 20489 20525
imp 20526 89
imp 20527 89
all 20528
imp 20529 89
imp 20530 89
all 20531
imp 20532 89
imp 20533 89
all 20534
imp 20535 89
imp 20536 89
all 20537
imp 20538 89
imp 20539 89
all 20540
imp 20541 89
imp 20542 89
all 20543
imp 20544 89
imp 20545 89
all 20546
imp 20547 89
imp 20548 89
all 20549
imp 20550 89
+ 20490 1
= 20552 2973
imp 20553 89
all 20554
imp 20555 89
+ 2978 797
= 695 20557
imp 20558 89
all 20559
imp 20560 89
imp 20561 89
imp 20556 20562
imp 20563 89
= 20005 3005
imp 20565 89
all 20566
imp 20567 89
+ 3010 813
= 132 20569
imp 20570 89
all 20571
imp 20572 89
imp 20573 89
imp 20568 20574
imp 20575 89
imp 20576 89
imp 3001 20577
imp 20578 89
imp 20579 89
imp 20564 20580
imp 20581 89
imp 20582 89
imp 384 20583
imp 20584 89
imp 20585 89
imp 20489 20586
imp 20587 89
imp 20588 89
all 20589
imp 20590 89
imp 20591 89
all 20592
imp 20593 89
imp 20594 89
all 20595
imp 20596 89
imp 20597 89
all 20598
imp 20599 89
imp 20600 89
all 20601
imp 20602 89
imp 20603 89
all 20604
imp 20605 89
imp 20606 89
all 20607
imp 20608 89
imp 20609 89
all 20610
imp 20611 89
imp 20612 89
imp 20551 20613
imp 20614 89
imp 20615 89
all 20616
imp 20617 89
= 1 2189
imp 742 20619
imp 741 20620
imp 20621 2537
imp 20622 89
imp 20623 89
imp 740 20624
imp 20625 89
imp 2512 20626
imp 2500 20627
imp 2488 20628
imp 2126 20629
all 20630
all 20631
all 20632
all 20633
s 773
s 20635
+ 20636 1
= 20637 2973
imp 20638 89
all 20639
imp 20640 89
+ 2978 20635
= 695 20642
imp 20643 89
all 20644
imp 20645 89
imp 20646 89
imp 20641 20647
imp 20648 89
= 20552 2988
imp 20650 89
all 20651
imp 20652 89
+ 2993 797
= 517 20654
imp 20655 89
all 20656
imp 20657 89
imp 20658 89
imp 20653 20659
imp 20660 89
imp 20661 3110
imp 20662 89
imp 20663 89
imp 20649 20664
imp 20665 89
imp 20666 89
imp 384 20667
imp 20668 89
imp 20669 89
imp 20634 20670
imp 20671 89
imp 20672 89
all 20673
imp 20674 89
imp 20675 89
all 20676
imp 20677 89
imp 20678 89
all 20679
imp 20680 89
imp 20681 89
all 20682
imp 20683 89
imp 20684 89
all 20685
imp 20686 89
imp 20687 89
all 20688
imp 20689 89
imp 20690 89
all 20691
imp 20692 89
imp 20693 89
all 20694
imp 20695 89
+ 20635 1
= 20697 2973
imp 20698 89
all 20699
imp 20700 89
+ 2978 773
= 695 20702
imp 20703 89
all 20704
imp 20705 89
imp 20706 89
imp 20701 20707
imp 20708 89
= 20139 3005
imp 20710 89
all 20711
imp 20712 89
+ 3010 790
= 132 20714
imp 20715 89
all 20716
imp 20717 89
imp 20718 89
imp 20713 20719
imp 20720 89
imp 20721 89
imp 3001 20722
imp 20723 89
imp 20724 89
imp 20709 20725
imp 20726 89
imp 20727 89
imp 384 20728
imp 20729 89
imp 20730 89
imp 20634 20731
imp 20732 89
imp 20733 89
all 20734
imp 20735 89
imp 20736 89
all 20737
imp 20738 89
imp 20739 89
all 20740
imp 20741 89
imp 20742 89
all 20743
imp 20744 89
imp 20745 89
all 20746
imp 20747 89
imp 20748 89
all 20749
imp 20750 89
imp 20751 89
all 20752
imp 20753 89
imp 20754 89
all 20755
imp 20756 89
imp 20757 89
imp 20696 20758
imp 20759 89
imp 20760 89
all 20761
imp 20762 89
= 1 2196
imp 742 20764
imp 741 20765
imp 20766 2537
imp 20767 89
imp 20768 89
imp 740 20769
imp 20770 89
imp 2512 20771
imp 2500 20772
imp 2488 20773
imp 2126 20774
all 20775
all 20776
all 20777
all 20778
s 780
s 20780
+ 20781 1
= 20782 2973
imp 20783 89
all 20784
imp 20785 89
+ 2978 20780
= 695 20787
imp 20788 89
all 20789
imp 20790 89
imp 20791 89
imp 20786 20792
imp 20793 89
= 20697 2988
imp 20795 89
all 20796
imp 20797 89
+ 2993 773
= 517 20799
imp 20800 89
all 20801
imp 20802 89
imp 20803 89
imp 20798 20804
imp 20805 89
imp 20806 3110
imp 20807 89
imp 20808 89
imp 20794 20809
imp 20810 89
imp 20811 89
imp 384 20812
imp 20813 89
imp 20814 89
imp 20779 20815
imp 20816 89
imp 20817 89
all 20818
imp 20819 89
imp 20820 89
all 20821
imp 20822 89
imp 20823 89
all 20824
imp 20825 89
imp 20826 89
all 20827
imp 20828 89
imp 20829 89
all 20830
imp 20831 89
imp 20832 89
all 20833
imp 20834 89
imp 20835 89
all 20836
imp 20837 89
imp 20838 89
all 20839
imp 20840 89
+ 20780 1
= 20842 2973
imp 20843 89
all 20844
imp 20845 89
+ 2978 780
= 695 20847
imp 20848 89
all 20849
imp 20850 89
imp 20851 89
imp 20846 20852
imp 20853 89
= 20552 3005
imp 20855 89
all 20856
imp 20857 89
+ 3010 797
= 132 20859
imp 20860 89
all 20861
imp 20862 89
imp 20863 89
imp 20858 20864
imp 20865 89
imp 20866 89
imp 3001 20867
imp 20868 89
imp 20869 89
imp 20854 20870
imp 20871 89
imp 20872 89
imp 384 20873
imp 20874 89
imp 20875 89
imp 20779 20876
imp 20877 89
imp 20878 89
all 20879
imp 20880 89
imp 20881 89
all 20882
imp 20883 89
imp 20884 89
all 20885
imp 20886 89
imp 20887 89
all 20888
imp 20889 89
imp 20890 89
all 20891
imp 20892 89
imp 20893 89
all 20894
imp 20895 89
imp 20896 89
all 20897
imp 20898 89
imp 20899 89
all 20900
imp 20901 89
imp 20902 89
imp 20841 20903
imp 20904 89
imp 20905 89
all 20906
imp 20907 89
imp 20661 5105
imp 20909 89
imp 20910 89
imp 20649 20911
imp 20912 89
imp 20913 89
imp 384 20914
imp 20915 89
imp 20916 89
imp 20634 20917
imp 20918 89
imp 20919 89
all 20920
imp 20921 89
imp 20922 89
all 20923
imp 20924 89
imp 20925 89
all 20926
imp 20927 89
imp 20928 89
all 20929
imp 20930 89
imp 20931 89
all 20932
imp 20933 89
imp 20934 89
all 20935
imp 20936 89
imp 20937 89
all 20938
imp 20939 89
imp 20940 89
all 20941
imp 20942 89
imp 3317 20722
imp 20944 89
imp 20945 89
imp 20709 20946
imp 20947 89
imp 20948 89
imp 384 20949
imp 20950 89
imp 20951 89
imp 20634 20952
imp 20953 89
imp 20954 89
all 20955
imp 20956 89
imp 20957 89
all 20958
imp 20959 89
imp 20960 89
all 20961
imp 20962 89
imp 20963 89
all 20964
imp 20965 89
imp 20966 89
all 20967
imp 20968 89
imp 20969 89
all 20970
imp 20971 89
imp 20972 89
all 20973
imp 20974 89
imp 20975 89
all 20976
imp 20977 89
imp 20978 89
imp 20943 20979
imp 20980 89
spec 20906 17 4973
= 773 2481
imp 20983 89
all 20984
imp 20985 89
imp 20986 89
imp 2480 20987
imp 20988 89
= 2196 1053
imp 20990 89
all 20991
imp 20992 89
imp 20993 89
imp 1051 20994
imp 20995 89
= 2196 1098
imp 20997 89
all 20998
imp 20999 89
imp 21000 89
imp 1096 21001
imp 21002 89
imp 21003 1139
imp 21004 89
imp 21005 89
imp 1090 21006
imp 21007 89
imp 21008 89
imp 1075 21009
imp 21010 89
imp 21011 89
imp 20996 21012
imp 21013 89
imp 21014 89
imp 770 21015
imp 21016 89
imp 21017 89
imp 766 21018
imp 21019 89
imp 21020 89
all 21021
imp 21022 89
imp 21023 89
all 21024
imp 21025 89
imp 21026 89
all 21027
imp 21028 89
imp 761 21029
imp 760 21030
all 21031
all 21032
imp 21033 89
imp 759 21034
imp 21035 89
imp 21036 89
imp 750 21037
imp 21038 89
imp 21039 89
imp 20476 21040
imp 21041 89
imp 21042 89
imp 740 21043
imp 21044 89
imp 2512 21045
imp 2500 21046
imp 20989 21047
imp 2126 21048
all 21049
all 21050
all 21051
all 21052
= 743 20497
imp 21054 89
all 21055
imp 21056 89
imp 21057 89
imp 20496 21058
imp 21059 89
imp 20516 3331
imp 21061 89
imp 21062 89
imp 21060 21063
imp 21064 89
imp 21065 89
imp 384 21066
imp 21067 89
imp 21068 89
imp 21053 21069
imp 21070 89
imp 21071 89
all 21072
imp 21073 89
imp 21074 89
all 21075
imp 21076 89
imp 21077 89
all 21078
imp 21079 89
imp 21080 89
all 21081
imp 21082 89
imp 21083 89
all 21084
imp 21085 89
imp 21086 89
all 21087
imp 21088 89
imp 21089 89
all 21090
imp 21091 89
spec 20941 1023 4973
* 566 790
s 21094
= 670 21095
imp 21096 89
all 21097
imp 21098 89
* 1 21095
+ 21100 117
= 797 21101
imp 21102 89
all 21103
imp 21104 89
imp 21105 89
imp 21099 21106
imp 21107 89
* 173 1265
s 21109
= 772 21110
imp 21111 89
all 21112
imp 21113 89
* 1 21110
+ 21115 695
= 2189 21116
imp 21117 89
all 21118
imp 21119 89
imp 21120 89
imp 21114 21121
imp 21122 89
* 6 1265
s 21124
= 823 21125
imp 21126 89
all 21127
imp 21128 89
* 1 21125
+ 21130 369
= 2189 21131
imp 21132 89
all 21133
imp 21134 89
imp 21135 89
imp 21129 21136
imp 21137 89
imp 21138 1139
imp 21139 89
imp 21140 89
imp 1090 21141
imp 21142 89
imp 21143 89
imp 1075 21144
imp 21145 89
imp 21146 89
imp 21123 21147
imp 21148 89
imp 21149 89
imp 770 21150
imp 21151 89
imp 21152 89
imp 766 21153
imp 21154 89
imp 21155 89
all 21156
imp 21157 89
imp 21158 89
all 21159
imp 21160 89
imp 21161 89
all 21162
imp 21163 89
imp 761 21164
imp 760 21165
all 21166
all 21167
imp 21168 89
imp 759 21169
imp 21170 89
imp 21171 89
imp 750 21172
imp 21173 89
imp 21174 89
imp 2171 21175
imp 21176 89
imp 21177 89
imp 740 21178
imp 21179 89
imp 2512 21180
imp 2500 21181
imp 21108 21182
imp 2126 21183
all 21184
all 21185
all 21186
all 21187
= 20079 1092
imp 21189 89
all 21190
imp 21191 89
+ 1097 20077
= 963 21193
imp 21194 89
all 21195
imp 21196 89
imp 21197 89
imp 21192 21198
imp 21199 89
imp 21200 20106
imp 21201 89
imp 21202 89
imp 384 21203
imp 21204 89
imp 21205 89
imp 21188 21206
imp 21207 89
imp 21208 89
all 21209
imp 21210 89
imp 21211 89
all 21212
imp 21213 89
imp 21214 89
all 21215
imp 21216 89
imp 21217 89
all 21218
imp 21219 89
imp 21220 89
all 21221
imp 21222 89
imp 21223 89
all 21224
imp 21225 89
spec 21090 762 4973
= 743 2493
imp 21228 89
all 21229
imp 21230 89
imp 21231 89
imp 2492 21232
imp 21233 89
= 780 1068
imp 21235 89
all 21236
imp 21237 89
imp 21238 89
imp 1066 21239
imp 21240 89
= 780 1113
imp 21242 89
all 21243
imp 21244 89
imp 21245 89
imp 1111 21246
imp 21247 89
imp 21248 1136
imp 21249 89
imp 21250 89
imp 1313 21251
imp 21252 89
imp 21253 89
imp 1090 21254
imp 21255 89
imp 21256 89
imp 21241 21257
imp 21258 89
imp 21259 89
imp 1274 21260
imp 21261 89
imp 21262 89
imp 770 21263
imp 21264 89
imp 21265 89
imp 766 21266
imp 21267 89
imp 21268 89
all 21269
imp 21270 89
imp 21271 89
all 21272
imp 21273 89
imp 21274 89
all 21275
imp 21276 89
imp 761 21277
imp 760 21278
all 21279
all 21280
imp 21281 89
imp 759 21282
imp 21283 89
imp 21284 89
imp 750 21285
imp 21286 89
imp 21287 89
imp 19929 21288
imp 21289 89
imp 21290 89
imp 740 21291
imp 21292 89
imp 2512 21293
imp 21234 21294
imp 1224 21295
imp 2126 21296
all 21297
all 21298
all 21299
all 21300
= 19945 17233
imp 21302 89
all 21303
imp 21304 89
+ 17238 19943
= 1007 21306
imp 21307 89
all 21308
imp 21309 89
imp 21310 89
imp 21305 21311
imp 21312 89
= 949 19962
imp 21314 89
all 21315
imp 21316 89
imp 21317 89
imp 19961 21318
imp 21319 89
= 772 3005
imp 21321 89
all 21322
imp 21323 89
+ 3010 695
= 132 21325
imp 21326 89
all 21327
imp 21328 89
imp 21329 89
imp 21324 21330
imp 21331 89
imp 21332 89
imp 21320 21333
imp 21334 89
imp 21335 89
imp 21313 21336
imp 21337 89
imp 21338 89
imp 384 21339
imp 21340 89
imp 21341 89
imp 21301 21342
imp 21343 89
imp 21344 89
all 21345
imp 21346 89
imp 21347 89
all 21348
imp 21349 89
imp 21350 89
all 21351
imp 21352 89
imp 21353 89
all 21354
imp 21355 89
imp 21356 89
all 21357
imp 21358 89
spec 21224 695 4973
* 566 743
s 21361
= 670 21362
imp 21363 89
all 21364
imp 21365 89
* 1 21362
+ 21367 117
= 813 21368
imp 21369 89
all 21370
imp 21371 89
imp 21372 89
imp 21366 21373
imp 21374 89
* 566 1007
s 21376
= 174 21377
imp 21378 89
all 21379
imp 21380 89
* 1 21377
+ 21382 17
= 963 21383
imp 21384 89
all 21385
imp 21386 89
imp 21387 89
imp 21381 21388
imp 21389 89
* 173 780
s 21391
= 772 21392
imp 21393 89
all 21394
imp 21395 89
* 1 21392
+ 21397 695
= 1258 21398
imp 21399 89
all 21400
imp 21401 89
imp 21402 89
imp 21396 21403
imp 21404 89
= 567 2372
imp 21406 89
all 21407
imp 21408 89
+ 2377 132
= 773 21410
imp 21411 89
all 21412
imp 21413 89
imp 21414 89
imp 21409 21415
imp 21416 89
* 6 780
s 21418
= 823 21419
imp 21420 89
all 21421
imp 21422 89
* 1 21419
+ 21424 369
= 1258 21425
imp 21426 89
all 21427
imp 21428 89
imp 21429 89
imp 21423 21430
imp 21431 89
* 6 797
s 21433
= 670 21434
imp 21435 89
all 21436
imp 21437 89
* 1 21434
+ 21439 117
= 773 21440
imp 21441 89
all 21442
imp 21443 89
imp 21444 89
imp 21438 21445
imp 21446 89
imp 21447 1136
imp 21448 89
imp 21449 89
imp 21432 21450
imp 21451 89
imp 21452 89
imp 1090 21453
imp 21454 89
imp 21455 89
imp 21417 21456
imp 21457 89
imp 21458 89
imp 21405 21459
imp 21460 89
imp 21461 89
imp 770 21462
imp 21463 89
imp 21464 89
imp 766 21465
imp 21466 89
imp 21467 89
all 21468
imp 21469 89
imp 21470 89
all 21471
imp 21472 89
imp 21473 89
all 21474
imp 21475 89
imp 761 21476
imp 760 21477
all 21478
all 21479
imp 21480 89
imp 759 21481
imp 21482 89
imp 21483 89
imp 750 21484
imp 21485 89
imp 21486 89
imp 19784 21487
imp 21488 89
imp 21489 89
imp 740 21490
imp 21491 89
imp 2512 21492
imp 21390 21493
imp 21375 21494
imp 2126 21495
all 21496
all 21497
all 21498
all 21499
= 19800 1107
imp 21501 89
all 21502
imp 21503 89
+ 1112 19798
= 1000 21505
imp 21506 89
all 21507
imp 21508 89
imp 21509 89
imp 21504 21510
imp 21511 89
= 19715 1122
imp 21513 89
all 21514
imp 21515 89
+ 1127 963
= 942 21517
imp 21518 89
all 21519
imp 21520 89
imp 21521 89
imp 21516 21522
imp 21523 89
= 2007 3005
imp 21525 89
all 21526
imp 21527 89
+ 3010 524
= 132 21529
imp 21530 89
all 21531
imp 21532 89
imp 21533 89
imp 21528 21534
imp 21535 89
imp 21536 89
imp 21524 21537
imp 21538 89
imp 21539 89
imp 21512 21540
imp 21541 89
imp 21542 89
imp 384 21543
imp 21544 89
imp 21545 89
imp 21500 21546
imp 21547 89
imp 21548 89
all 21549
imp 21550 89
imp 21551 89
all 21552
imp 21553 89
imp 21554 89
all 21555
imp 21556 89
imp 21557 89
all 21558
imp 21559 89
spec 21357 524 4973
= 949 2505
imp 21562 89
all 21563
imp 21564 89
imp 21565 89
imp 2504 21566
imp 21567 89
= 813 1083
imp 21569 89
all 21570
imp 21571 89
imp 21572 89
imp 1081 21573
imp 21574 89
= 813 1128
imp 21576 89
all 21577
imp 21578 89
imp 21579 89
imp 1126 21580
imp 21581 89
imp 21582 89
imp 853 21583
imp 21584 89
imp 21585 89
imp 838 21586
imp 21587 89
imp 21588 89
imp 21575 21589
imp 21590 89
imp 21591 89
imp 806 21592
imp 21593 89
imp 21594 89
imp 789 21595
imp 21596 89
imp 21597 89
imp 770 21598
imp 21599 89
imp 21600 89
imp 766 21601
imp 21602 89
imp 21603 89
all 21604
imp 21605 89
imp 21606 89
all 21607
imp 21608 89
imp 21609 89
all 21610
imp 21611 89
imp 761 21612
imp 760 21613
all 21614
all 21615
imp 21616 89
imp 759 21617
imp 21618 89
imp 21619 89
imp 750 21620
imp 21621 89
imp 21622 89
imp 19641 21623
imp 21624 89
imp 21625 89
imp 740 21626
imp 21627 89
imp 21568 21628
imp 2341 21629
imp 2329 21630
imp 2126 21631
all 21632
all 21633
all 21634
all 21635
= 19655 16993
imp 21637 89
all 21638
imp 21639 89
+ 16998 17114
= 949 21641
imp 21642 89
all 21643
imp 21644 89
imp 21645 89
imp 21640 21646
imp 21647 89
= 19572 17008
imp 21649 89
all 21650
imp 21651 89
+ 17013 1007
= 986 21653
imp 21654 89
all 21655
imp 21656 89
imp 21657 89
imp 21652 21658
imp 21659 89
= 855 3005
imp 21661 89
all 21662
imp 21663 89
+ 3010 517
= 1023 21665
imp 21666 89
all 21667
imp 21668 89
imp 21669 89
imp 21664 21670
imp 21671 89
imp 21672 89
imp 21660 21673
imp 21674 89
imp 21675 89
imp 21648 21676
imp 21677 89
imp 21678 89
imp 384 21679
imp 21680 89
imp 21681 89
imp 21636 21682
imp 21683 89
imp 21684 89
all 21685
imp 21686 89
imp 21687 89
all 21688
imp 21689 89
imp 21690 89
all 21691
imp 21692 89
spec 21558 517 4973
= 670 21377
imp 21695 89
all 21696
imp 21697 89
+ 21382 117
= 963 21699
imp 21700 89
all 21701
imp 21702 89
imp 21703 89
imp 21698 21704
imp 21705 89
* 566 949
s 21707
= 174 21708
imp 21709 89
all 21710
imp 21711 89
* 1 21708
+ 21713 17
= 1000 21714
imp 21715 89
all 21716
imp 21717 89
imp 21718 89
imp 21712 21719
imp 21720 89
* 566 986
s 21722
= 7 21723
imp 21724 89
all 21725
imp 21726 89
* 1 21723
+ 21728 5
= 942 21729
imp 21730 89
all 21731
imp 21732 89
imp 21733 89
imp 21727 21734
imp 21735 89
= 772 2372
imp 21737 89
all 21738
imp 21739 89
+ 2377 695
= 773 21741
imp 21742 89
all 21743
imp 21744 89
imp 21745 89
imp 21740 21746
imp 21747 89
= 567 926
imp 21749 89
all 21750
imp 21751 89
+ 931 132
= 790 21753
imp 21754 89
all 21755
imp 21756 89
imp 21757 89
imp 21752 21758
imp 21759 89
= 670 965
imp 21761 89
all 21762
imp 21763 89
+ 970 117
= 743 21765
imp 21766 89
all 21767
imp 21768 89
imp 21769 89
imp 21764 21770
imp 21771 89
= 823 21434
imp 21773 89
all 21774
imp 21775 89
+ 21439 369
= 773 21777
imp 21778 89
all 21779
imp 21780 89
imp 21781 89
imp 21776 21782
imp 21783 89
* 6 813
s 21785
= 670 21786
imp 21787 89
all 21788
imp 21789 89
* 1 21786
+ 21791 117
= 790 21792
imp 21793 89
all 21794
imp 21795 89
imp 21796 89
imp 21790 21797
imp 21798 89
* 6 963
s 21800
= 855 21801
imp 21802 89
all 21803
imp 21804 89
* 1 21801
+ 21806 517
= 743 21807
imp 21808 89
all 21809
imp 21810 89
imp 21811 89
imp 21805 21812
imp 21813 89
imp 21814 89
imp 21799 21815
imp 21816 89
imp 21817 89
imp 21784 21818
imp 21819 89
imp 21820 89
imp 21772 21821
imp 21822 89
imp 21823 89
imp 21760 21824
imp 21825 89
imp 21826 89
imp 21748 21827
imp 21828 89
imp 21829 89
imp 770 21830
imp 21831 89
imp 21832 89
imp 766 21833
imp 21834 89
imp 21835 89
all 21836
imp 21837 89
imp 21838 89
all 21839
imp 21840 89
imp 21841 89
all 21842
imp 21843 89
imp 761 21844
imp 760 21845
all 21846
all 21847
imp 21848 89
imp 759 21849
imp 21850 89
imp 21851 89
imp 750 21852
imp 21853 89
imp 21854 89
imp 1257 21855
imp 21856 89
imp 21857 89
imp 740 21858
imp 21859 89
imp 21736 21860
imp 21721 21861
imp 21706 21862
imp 2126 21863
all 21864
all 21865
all 21866
all 21867
= 19512 1122
imp 21869 89
all 21870
imp 21871 89
+ 1127 16951
= 942 21873
imp 21874 89
all 21875
imp 21876 89
imp 21877 89
imp 21872 21878
imp 21879 89
= 5463 1895
imp 21881 89
all 21882
imp 21883 89
+ 1900 1000
= 979 21885
imp 21886 89
all 21887
imp 21888 89
imp 21889 89
imp 21884 21890
imp 21891 89
= 823 16643
imp 21893 89
all 21894
imp 21895 89
+ 16648 369
= 762 21897
imp 21898 89
all 21899
imp 21900 89
imp 21901 89
imp 21896 21902
imp 21903 89
imp 21904 89
imp 21892 21905
imp 21906 89
imp 21907 89
imp 21880 21908
imp 21909 89
imp 21910 89
imp 384 21911
imp 21912 89
imp 21913 89
imp 21868 21914
imp 21915 89
imp 21916 89
all 21917
imp 21918 89
imp 21919 89
all 21920
imp 21921 89
spec 21691 369 4973
= 567 1023
imp 21924 89
all 21925
imp 21926 89
= 670 1241
imp 21928 89
all 21929
imp 21930 89
+ 1246 117
= 1007 21932
imp 21933 89
all 21934
imp 21935 89
imp 21936 89
imp 21931 21937
imp 21938 89
= 174 1620
imp 21940 89
all 21941
imp 21942 89
+ 1625 17
= 949 21944
imp 21945 89
all 21946
imp 21947 89
imp 21948 89
imp 21943 21949
imp 21950 89
= 7 1635
imp 21952 89
all 21953
imp 21954 89
+ 1640 5
= 986 21956
imp 21957 89
all 21958
imp 21959 89
imp 21960 89
imp 21955 21961
imp 21962 89
imp 5402 1507
imp 21964 89
imp 21965 89
imp 740 21966
imp 21967 89
imp 21963 21968
imp 21951 21969
imp 21939 21970
imp 21927 21971
all 21972
all 21973
all 21974
all 21975
= 5418 17008
imp 21977 89
all 21978
imp 21979 89
+ 17013 5416
= 986 21981
imp 21982 89
all 21983
imp 21984 89
imp 21985 89
imp 21980 21986
imp 21987 89
= 5303 17023
imp 21989 89
all 21990
imp 21991 89
+ 17028 949
= 1023 21993
imp 21994 89
all 21995
imp 21996 89
imp 21997 89
imp 21992 21998
imp 21999 89
= 567 2973
imp 22001 89
all 22002
imp 22003 89
+ 2978 132
= 695 22005
imp 22006 89
all 22007
imp 22008 89
imp 22009 89
imp 22004 22010
imp 22011 89
imp 22012 89
imp 22000 22013
imp 22014 89
imp 22015 89
imp 21988 22016
imp 22017 89
imp 22018 89
imp 8304 22019
imp 22020 89
imp 22021 89
imp 21976 22022
imp 22023 89
imp 22024 89
all 22025
imp 22026 89
spec 21920 132 4973
= 567 762
imp 22029 89
all 22030
imp 22031 89
= 670 21708
imp 22033 89
all 22034
imp 22035 89
+ 21713 117
= 1000 22037
imp 22038 89
all 22039
imp 22040 89
imp 22041 89
imp 22036 22042
imp 22043 89
= 174 21723
imp 22045 89
all 22046
imp 22047 89
+ 21728 17
= 942 22049
imp 22050 89
all 22051
imp 22052 89
imp 22053 89
imp 22048 22054
imp 22055 89
= 7 17170
imp 22057 89
all 22058
imp 22059 89
+ 17175 5
= 979 22061
imp 22062 89
all 22063
imp 22064 89
imp 22065 89
imp 22060 22066
imp 22067 89
= 772 926
imp 22069 89
all 22070
imp 22071 89
+ 931 695
= 790 22073
imp 22074 89
all 22075
imp 22076 89
imp 22077 89
imp 22072 22078
imp 22079 89
= 567 965
imp 22081 89
all 22082
imp 22083 89
+ 970 132
= 743 22085
imp 22086 89
all 22087
imp 22088 89
imp 22089 89
imp 22084 22090
imp 22091 89
= 670 1002
imp 22093 89
all 22094
imp 22095 89
+ 1008 117
= 1007 22097
imp 22098 89
all 22099
imp 22100 89
imp 22101 89
imp 22096 22102
imp 22103 89
= 823 21786
imp 22105 89
all 22106
imp 22107 89
+ 21791 369
= 790 22109
imp 22110 89
all 22111
imp 22112 89
imp 22113 89
imp 22108 22114
imp 22115 89
= 670 21801
imp 22117 89
all 22118
imp 22119 89
+ 21806 117
= 743 22121
imp 22122 89
all 22123
imp 22124 89
imp 22125 89
imp 22120 22126
imp 22127 89
= 855 17233
imp 22129 89
all 22130
imp 22131 89
+ 17238 517
= 1007 22133
imp 22134 89
all 22135
imp 22136 89
imp 22137 89
imp 22132 22138
imp 22139 89
imp 22140 89
imp 22128 22141
imp 22142 89
imp 22143 89
imp 22116 22144
imp 22145 89
imp 22146 89
imp 22104 22147
imp 22148 89
imp 22149 89
imp 22092 22150
imp 22151 89
imp 22152 89
imp 22080 22153
imp 22154 89
imp 22155 89
imp 770 22156
imp 22157 89
imp 22158 89
imp 766 22159
imp 22160 89
imp 22161 89
all 22162
imp 22163 89
imp 22164 89
all 22165
imp 22166 89
imp 22167 89
all 22168
imp 22169 89
imp 761 22170
imp 760 22171
all 22172
all 22173
imp 22174 89
imp 759 22175
imp 22176 89
imp 22177 89
imp 750 22178
imp 22179 89
imp 22180 89
imp 746 22181
imp 22182 89
imp 22183 89
imp 740 22184
imp 22185 89
imp 22068 22186
imp 22056 22187
imp 22044 22188
imp 22032 22189
all 22190
all 22191
all 22192
all 22193
imp 20307 89
imp 20295 22195
imp 22196 89
imp 22197 89
imp 20283 22198
imp 22199 89
imp 22200 89
imp 516 22201
imp 22202 89
imp 22203 89
imp 22194 22204
imp 22205 89
spec 22025 5 4973
mp 22194 4973 4973
imp 10014 7497
imp 4493 22209
spec 9803 117 9804
spec 22210 132 22211
mp 2370 22212 4973
= 133 566
imp 22214 89
all 22215
imp 22216 89
= 9369 568
imp 22218 89
all 22219
imp 22220 89
imp 11250 10014
imp 22221 22222
= 9381 17
imp 22224 89
all 22225
imp 22226 89
imp 113 11065
imp 22227 22228
all 22229
spec 130 117 4973
spec 22230 288 22231
spec 22223 132 22232
spec 107 117 4973
mp 22217 22233 22234
mp 2317 22235 4973
mp 920 22213 22236
mp 516 4973 22237
mp 20283 4973 4973
mp 20295 4973 4973
mp 20307 22240 4973
intro 22241
mp 22197 22239 22242
intro 22243
mp 22200 22238 22244
intro 22245
mp 22203 22208 22246
intro 22247
mp 22206 22207 22248
intro 22249
mp 22027 22028 22250
intro 22251
mp 21922 21923 22252
intro 22253
mp 21693 21694 22254
intro 22255
mp 21560 21561 22256
intro 22257
mp 21359 21360 22258
intro 22259
mp 21226 21227 22260
intro 22261
mp 21092 21093 22262
intro 22263
mp 20943 4973 22264
= 743 20557
imp 22266 89
all 22267
imp 22268 89
imp 22269 89
imp 20556 22270
imp 22271 89
imp 3391 20577
imp 22273 89
imp 22274 89
imp 22272 22275
imp 22276 89
imp 22277 89
imp 384 22278
imp 22279 89
imp 22280 89
imp 21053 22281
imp 22282 89
imp 22283 89
all 22284
imp 22285 89
imp 22286 89
all 22287
imp 22288 89
imp 22289 89
all 22290
imp 22291 89
imp 22292 89
all 22293
imp 22294 89
imp 22295 89
all 22296
imp 22297 89
imp 22298 89
all 22299
imp 22300 89
imp 22301 89
all 22302
imp 22303 89
spec 20976 1023 4973
= 20139 1092
imp 22306 89
all 22307
imp 22308 89
+ 1097 790
= 963 22310
imp 22311 89
all 22312
imp 22313 89
imp 22314 89
imp 22309 22315
imp 22316 89
imp 22317 20167
imp 22318 89
imp 22319 89
imp 384 22320
imp 22321 89
imp 22322 89
imp 21188 22323
imp 22324 89
imp 22325 89
all 22326
imp 22327 89
imp 22328 89
all 22329
imp 22330 89
imp 22331 89
all 22332
imp 22333 89
imp 22334 89
all 22335
imp 22336 89
imp 22337 89
all 22338
imp 22339 89
imp 22340 89
all 22341
imp 22342 89
spec 22302 762 4973
= 20005 17233
imp 22345 89
all 22346
imp 22347 89
+ 17238 813
= 1007 22349
imp 22350 89
all 22351
imp 22352 89
imp 22353 89
imp 22348 22354
imp 22355 89
= 772 2988
imp 22357 89
all 22358
imp 22359 89
+ 2993 695
= 949 22361
imp 22362 89
all 22363
imp 22364 89
imp 22365 89
imp 22360 22366
imp 22367 89
imp 22368 20030
imp 22369 89
imp 22370 89
imp 22356 22371
imp 22372 89
imp 22373 89
imp 384 22374
imp 22375 89
imp 22376 89
imp 21301 22377
imp 22378 89
imp 22379 89
all 22380
imp 22381 89
imp 22382 89
all 22383
imp 22384 89
imp 22385 89
all 22386
imp 22387 89
imp 22388 89
all 22389
imp 22390 89
imp 22391 89
all 22392
imp 22393 89
spec 22341 695 4973
= 19860 1107
imp 22396 89
all 22397
imp 22398 89
+ 1112 743
= 1000 22400
imp 22401 89
all 22402
imp 22403 89
imp 22404 89
imp 22399 22405
imp 22406 89
= 2007 1122
imp 22408 89
all 22409
imp 22410 89
+ 1127 524
= 942 22412
imp 22413 89
all 22414
imp 22415 89
imp 22416 89
imp 22411 22417
imp 22418 89
imp 22419 19885
imp 22420 89
imp 22421 89
imp 22407 22422
imp 22423 89
imp 22424 89
imp 384 22425
imp 22426 89
imp 22427 89
imp 21500 22428
imp 22429 89
imp 22430 89
all 22431
imp 22432 89
imp 22433 89
all 22434
imp 22435 89
imp 22436 89
all 22437
imp 22438 89
imp 22439 89
all 22440
imp 22441 89
spec 22392 524 4973
= 19715 16993
imp 22444 89
all 22445
imp 22446 89
+ 16998 963
= 949 22448
imp 22449 89
all 22450
imp 22451 89
imp 22452 89
imp 22447 22453
imp 22454 89
= 1023 19732
imp 22456 89
all 22457
imp 22458 89
imp 22459 89
imp 19731 22460
imp 22461 89
imp 22462 89
imp 17270 22463
imp 22464 89
imp 22465 89
imp 22455 22466
imp 22467 89
imp 22468 89
imp 384 22469
imp 22470 89
imp 22471 89
imp 21636 22472
imp 22473 89
imp 22474 89
all 22475
imp 22476 89
imp 22477 89
all 22478
imp 22479 89
imp 22480 89
all 22481
imp 22482 89
spec 22440 517 4973
= 19572 1122
imp 22485 89
all 22486
imp 22487 89
+ 1127 1007
= 942 22489
imp 22490 89
all 22491
imp 22492 89
imp 22493 89
imp 22488 22494
imp 22495 89
= 823 1895
imp 22497 89
all 22498
imp 22499 89
+ 1900 369
= 979 22501
imp 22502 89
all 22503
imp 22504 89
imp 22505 89
imp 22500 22506
imp 22507 89
imp 22508 16657
imp 22509 89
imp 22510 89
imp 22496 22511
imp 22512 89
imp 22513 89
imp 384 22514
imp 22515 89
imp 22516 89
imp 21868 22517
imp 22518 89
imp 22519 89
all 22520
imp 22521 89
imp 22522 89
all 22523
imp 22524 89
spec 22481 369 4973
= 567 17023
imp 22527 89
all 22528
imp 22529 89
+ 17028 132
= 1023 22531
imp 22532 89
all 22533
imp 22534 89
imp 22535 89
imp 22530 22536
imp 22537 89
imp 22538 20438
imp 22539 89
imp 22540 89
imp 20425 22541
imp 22542 89
imp 22543 89
imp 8304 22544
imp 22545 89
imp 22546 89
imp 21976 22547
imp 22548 89
imp 22549 89
all 22550
imp 22551 89
spec 22523 132 4973
imp 4503 20353
imp 22554 89
imp 22555 89
imp 22194 22556
imp 22557 89
spec 22550 1 4973
imp 10014 191
imp 516 22560
spec 9858 117 9859
spec 22561 132 22562
mp 4320 22563 4973
mp 920 22564 22236
mp 4503 4973 22565
mp 20319 4973 4973
mp 20331 4973 4973
mp 20346 22568 4973
intro 22569
mp 20349 22567 22570
intro 22571
mp 20352 22566 22572
intro 22573
mp 22555 22208 22574
intro 22575
mp 22558 22559 22576
intro 22577
mp 22552 22553 22578
intro 22579
mp 22525 22526 22580
intro 22581
mp 22483 22484 22582
intro 22583
mp 22442 22443 22584
intro 22585
mp 22394 22395 22586
intro 22587
mp 22343 22344 22588
intro 22589
mp 22304 22305 22590
intro 22591
mp 20978 22265 22592
intro 22593
mp 20981 20982 22594
intro 22595
intro 22596
mp 20346 4973 4973
intro 22598
intro 22599
mp 20348 4973 22600
intro 22601
dne 22602
mp 20346 22597 22603
intro 22604
intro 22568
intro 22606
mp 20348 4973 22607
intro 22608
dne 22609
mp 20331 22605 22610
intro 22611
mp 20349 4973 4973
intro 22613
intro 22614
mp 20351 4973 22615
intro 22616
dne 22617
mp 20349 22612 22618
intro 22619
intro 22567
intro 22621
mp 20351 4973 22622
intro 22623
dne 22624
mp 20319 22620 22625
intro 22626
mp 20352 4973 4973
intro 22628
intro 22629
mp 20354 4973 22630
intro 22631
dne 22632
mp 20352 22627 22633
intro 22634
mp 20307 4973 4973
intro 22636
intro 22637
mp 20354 4973 22638
intro 22639
dne 22640
mp 20307 22635 22641
intro 22642
mp 20355 4973 4973
intro 22644
intro 22645
mp 20357 4973 22646
intro 22647
dne 22648
mp 20355 22643 22649
intro 22650
intro 22240
intro 22652
mp 20357 4973 22653
intro 22654
dne 22655
mp 20295 22651 22656
intro 22657
mp 20358 4973 4973
intro 22659
intro 22660
mp 20360 4973 22661
intro 22662
dne 22663
mp 20358 22658 22664
intro 22665
intro 22239
intro 22667
mp 20360 4973 22668
intro 22669
dne 22670
mp 20283 22666 22671
intro 22672
mp 20361 4973 4973
intro 22674
intro 22675
mp 20363 4973 22676
intro 22677
dne 22678
mp 20361 22673 22679
intro 22680
mp 20363 4973 10999
intro 22682
dne 22683
mp 4320 22681 22684
intro 22685
mp 20364 4973 4973
intro 22687
intro 22688
mp 20366 4973 22689
intro 22690
dne 22691
mp 20364 22686 22692
intro 22693
mp 20366 4973 8683
intro 22695
dne 22696
mp 2370 22694 22697
intro 22698
mp 20367 22699 4973
mp 20908 4973 22700
intro 22701
gen 22702
mp 20369 4973 22703
intro 22704
dne 22705
mp 20763 4973 22706
intro 22707
gen 22708
mp 20372 4973 22709
intro 22710
dne 22711
mp 20618 4973 22712
intro 22713
gen 22714
mp 20375 20473 22715
intro 22716
dne 22717
intro 22718
refl 1973
law 22720
mp 20271 22719 22721
intro 22722
refl 1975
law 22724
mp 20270 22723 22725
intro 22726
mp 20257 4973 4973
intro 22728
intro 22729
mp 20259 4973 22730
intro 22731
dne 22732
mp 20257 22727 22733
intro 22734
mp 20222 4973 4973
intro 22736
intro 22737
mp 20259 4973 22738
intro 22739
dne 22740
mp 20222 22735 22741
intro 22742
mp 20260 4973 4973
intro 22744
intro 22745
mp 20262 4973 22746
intro 22747
dne 22748
mp 20260 22743 22749
intro 22750
mp 20216 4973 4973
intro 22752
intro 22753
mp 20262 4973 22754
intro 22755
dne 22756
mp 20216 22751 22757
intro 22758
mp 20263 4973 4973
intro 22760
intro 22761
mp 20265 4973 22762
intro 22763
dne 22764
mp 20263 22759 22765
intro 22766
mp 20213 4973 4973
intro 22768
intro 22769
mp 20265 4973 22770
intro 22771
dne 22772
mp 20213 22767 22773
intro 22774
mp 20266 4973 4973
intro 22776
intro 22777
mp 20268 4973 22778
intro 22779
dne 22780
mp 20266 22775 22781
intro 22782
mp 20208 4973 4973
intro 22784
intro 22785
mp 20268 4973 22786
intro 22787
dne 22788
mp 20208 22783 22789
intro 22790
= 3291 3915
imp 22792 89
all 22793
imp 22794 89
+ 3920 3289
= 762 22796
imp 22797 89
all 22798
imp 22799 89
imp 22800 89
imp 22795 22801
imp 22802 89
= 3428 519
imp 22804 89
all 22805
imp 22806 89
+ 525 3304
= 524 22808
imp 22809 89
all 22810
imp 22811 89
imp 22812 89
imp 22807 22813
imp 22814 89
= 3304 0
= 1 3543
imp 22816 22817
= 3304 51
imp 20206 3058
imp 22819 22820
= 3304 747
imp 20206 196
imp 22822 22823
= 752 3289
imp 22825 89
all 22826
imp 22827 89
imp 20206 757
imp 22828 22829
= 5066 6
= 3289 198
= 19655 1552
imp 22833 89
all 22834
imp 22835 89
+ 1557 17114
= 949 22837
imp 22838 89
all 22839
imp 22840 89
imp 22841 89
imp 22836 22842
imp 22843 89
imp 22844 17049
imp 22845 89
imp 22846 89
imp 8359 22847
imp 22848 89
imp 22849 89
imp 924 22850
imp 22851 89
imp 22852 89
all 22853
imp 22854 89
imp 22855 89
all 22856
imp 22857 89
imp 22858 89
all 22859
imp 22860 89
imp 22832 22861
imp 22831 22862
all 22863
all 22864
imp 22865 89
imp 22830 22866
imp 22867 89
imp 22868 89
imp 22824 22869
imp 22870 89
imp 22871 89
imp 22821 22872
imp 22873 89
imp 22874 89
imp 22818 22875
imp 22876 89
imp 3939 22877
imp 22815 22878
imp 22803 22879
imp 2414 22880
= 5068 17088
imp 22882 89
all 22883
imp 22884 89
+ 17093 5066
= 1023 22886
imp 22887 89
all 22888
imp 22889 89
imp 22890 89
imp 22885 22891
imp 22892 89
= 3289 0
imp 22894 739
= 3289 51
imp 22896 2957
= 3289 747
imp 22898 749
= 752 5066
imp 22900 89
all 22901
imp 22902 89
imp 22903 758
= 1955 6
= 19800 1062
imp 22906 89
all 22907
imp 22908 89
+ 1067 19798
= 1000 22910
imp 22911 89
all 22912
imp 22913 89
imp 22914 89
imp 22909 22915
imp 22916 89
imp 22917 1921
imp 22918 89
imp 22919 89
imp 8600 22920
imp 22921 89
imp 22922 89
imp 2066 22923
imp 22924 89
imp 22925 89
all 22926
imp 22927 89
imp 22928 89
all 22929
imp 22930 89
imp 22931 89
all 22932
imp 22933 89
imp 761 22934
imp 22905 22935
all 22936
all 22937
imp 22938 89
imp 22904 22939
imp 22940 89
imp 22941 89
imp 22899 22942
imp 22943 89
imp 22944 89
imp 22897 22945
imp 22946 89
imp 22947 89
imp 22895 22948
imp 22949 89
imp 16229 22950
imp 16189 22951
imp 22893 22952
imp 8210 22953
all 22954
imp 1814 17311
imp 22956 89
imp 22957 89
imp 740 22958
imp 22959 89
imp 16256 22960
imp 17195 22961
imp 17183 22962
imp 2317 22963
all 22964
all 22965
spec 3529 1 4973
spec 22966 1975 22967
spec 22955 1973 22968
spec 22881 695 22969
mp 384 22970 4973
mp 3542 22971 4973
mp 3556 22972 4973
mp 3109 22973 4973
mp 20269 22791 22974
intro 22975
mp 3557 4973 17335
intro 22977
dne 22978
mp 3109 22976 22979
intro 22980
mp 3556 4973 4973
intro 22982
intro 22983
mp 3557 4973 22984
intro 22985
dne 22986
mp 3556 22981 22987
intro 22988
mp 3558 4973 4973
intro 22990
intro 22991
mp 3560 4973 22992
intro 22993
dne 22994
mp 3558 22989 22995
intro 22996
mp 3542 4973 4973
intro 22998
intro 22999
mp 3560 4973 23000
intro 23001
dne 23002
mp 3542 22997 23003
intro 23004
mp 3561 4973 4973
intro 23006
intro 23007
mp 3563 4973 23008
intro 23009
dne 23010
mp 3561 23005 23011
intro 23012
mp 3563 4973 8062
intro 23014
dne 23015
mp 384 23013 23016
intro 23017
mp 3564 4973 4973
intro 23019
intro 23020
mp 3566 4973 23021
intro 23022
dne 23023
mp 3564 23018 23024
intro 23025
mp 3530 4973 4973
intro 23027
intro 23028
mp 3566 4973 23029
intro 23030
dne 23031
mp 3530 23026 23032
intro 23033
mp 3567 23034 4973
mp 20205 4973 23035
intro 23036
gen 23037
mp 3569 4973 23038
intro 23039
dne 23040
mp 20071 4973 23041
intro 23042
gen 23043
mp 3572 4973 23044
intro 23045
dne 23046
mp 19926 4973 23047
intro 23048
gen 23049
mp 3575 4973 23050
intro 23051
dne 23052
mp 19781 4973 23053
intro 23054
gen 23055
mp 3578 4973 23056
intro 23057
dne 23058
mp 19638 4973 23059
intro 23060
gen 23061
mp 3581 4973 23062
intro 23063
dne 23064
mp 19511 4973 23065
intro 23066
gen 23067
mp 3584 4973 23068
intro 23069
dne 23070
mp 19410 4973 23071
intro 23072
gen 23073
mp 3587 4973 23074
intro 23075
dne 23076
mp 19321 4973 23077
intro 23078
gen 23079
mp 3590 4973 23080
intro 23081
dne 23082
intro 23083
gen 23084
gen 23085
gen 23086
gen 23087
mp 3672 19251 23088
intro 23089
= 17 117
= 117 132
= 132 369
= 369 517
= 517 524
= 524 695
= 51 0
imp 23097 16560
= 51 51
imp 23099 17962
= 51 747
imp 23101 16569
= 752 51
imp 23103 89
all 23104
imp 23105 89
imp 23106 16575
= 51 6
= 2747 1077
imp 23109 89
all 23110
imp 23111 89
+ 1082 51
= 942 23113
imp 23114 89
all 23115
imp 23116 89
imp 23117 89
imp 23112 23118
imp 23119 89
imp 23120 16669
imp 23121 89
imp 23122 89
imp 8304 23123
imp 23124 89
imp 23125 89
imp 688 23126
imp 23127 89
imp 23128 89
all 23129
imp 23130 89
imp 23131 89
all 23132
imp 23133 89
imp 23134 89
all 23135
imp 23136 89
imp 16578 23137
imp 23108 23138
all 23139
all 23140
imp 23141 89
imp 23107 23142
imp 23143 89
imp 23144 89
imp 23102 23145
imp 23146 89
imp 23147 89
imp 23100 23148
imp 23149 89
imp 23150 89
imp 23098 23151
imp 23152 89
refl 51
law 23154
mp 23099 4973 23155
mp 8442 23156 8493
intro 23157
mp 23141 4973 4973
intro 23159
intro 23160
mp 23143 4973 23161
intro 23162
dne 23163
mp 23141 23158 23164
intro 23165
mp 23107 4973 4973
intro 23167
intro 23168
mp 23143 4973 23169
intro 23170
dne 23171
mp 23107 23166 23172
intro 23173
mp 23144 4973 4973
intro 23175
intro 23176
mp 23146 4973 23177
intro 23178
dne 23179
mp 23144 23174 23180
intro 23181
mp 23102 4973 4973
intro 23183
intro 23184
mp 23146 4973 23185
intro 23186
dne 23187
mp 23102 23182 23188
intro 23189
mp 23147 4973 4973
intro 23191
intro 23192
mp 23149 4973 23193
intro 23194
dne 23195
mp 23147 23190 23196
intro 23197
mp 23100 4973 4973
intro 23199
intro 23200
mp 23149 4973 23201
intro 23202
dne 23203
mp 23100 23198 23204
intro 23205
mp 23150 4973 4973
intro 23207
intro 23208
mp 23152 4973 23209
intro 23210
dne 23211
mp 23150 23206 23212
intro 23213
mp 23098 4973 4973
intro 23215
intro 23216
mp 23152 4973 23217
intro 23218
dne 23219
mp 23098 23214 23220
intro 23221
= 2747 3915
imp 23223 89
all 23224
imp 23225 89
+ 3920 51
= 762 23227
imp 23228 89
all 23229
imp 23230 89
imp 23231 89
imp 23226 23232
imp 23233 89
imp 23097 757
imp 23099 18097
imp 23101 16942
imp 23106 16948
= 2747 1552
imp 23239 89
all 23240
imp 23241 89
+ 1557 51
= 949 23243
imp 23244 89
all 23245
imp 23246 89
imp 23247 89
imp 23242 23248
imp 23249 89
imp 23250 17049
imp 23251 89
imp 23252 89
imp 8359 23253
imp 23254 89
imp 23255 89
imp 924 23256
imp 23257 89
imp 23258 89
all 23259
imp 23260 89
imp 23261 89
all 23262
imp 23263 89
imp 23264 89
all 23265
imp 23266 89
imp 16578 23267
imp 23108 23268
all 23269
all 23270
imp 23271 89
imp 23238 23272
imp 23273 89
imp 23274 89
imp 23237 23275
imp 23276 89
imp 23277 89
imp 23236 23278
imp 23279 89
imp 23280 89
imp 23235 23281
imp 23282 89
imp 3939 23283
imp 16934 23284
imp 23234 23285
imp 2414 23286
= 2747 17088
imp 23288 89
all 23289
imp 23290 89
+ 17093 51
= 1023 23292
imp 23293 89
all 23294
imp 23295 89
imp 23296 89
imp 23291 23297
imp 23298 89
imp 23097 739
imp 23099 18163
imp 23101 749
imp 23106 758
= 2747 1062
imp 23304 89
all 23305
imp 23306 89
+ 1067 51
= 1000 23308
imp 23309 89
all 23310
imp 23311 89
imp 23312 89
imp 23307 23313
imp 23314 89
imp 23315 1921
imp 23316 89
imp 23317 89
imp 8600 23318
imp 23319 89
imp 23320 89
imp 2066 23321
imp 23322 89
imp 23323 89
all 23324
imp 23325 89
imp 23326 89
all 23327
imp 23328 89
imp 23329 89
all 23330
imp 23331 89
imp 761 23332
imp 23108 23333
all 23334
all 23335
imp 23336 89
imp 23303 23337
imp 23338 89
imp 23339 89
imp 23302 23340
imp 23341 89
imp 23342 89
imp 23301 23343
imp 23344 89
imp 23345 89
imp 23300 23346
imp 23347 89
imp 16229 23348
imp 16189 23349
imp 23299 23350
imp 8210 23351
all 23352
spec 18227 51 18228
spec 23353 0 23354
spec 23287 695 23355
mp 384 23356 4973
mp 3085 23357 4973
mp 3097 23358 4973
mp 3109 23359 4973
mp 23153 23222 23360
intro 23361
mp 3109 23362 17338
intro 23363
mp 3097 23364 17346
intro 23365
mp 3114 4973 17351
intro 23367
dne 23368
mp 3112 23366 23369
intro 23370
mp 3085 4973 4973
intro 23372
intro 23373
mp 3114 4973 23374
intro 23375
dne 23376
mp 3085 23371 23377
intro 23378
mp 3115 4973 4973
intro 23380
intro 23381
mp 3117 4973 23382
intro 23383
dne 23384
mp 3115 23379 23385
intro 23386
mp 3117 4973 8062
intro 23388
dne 23389
mp 384 23387 23390
intro 23391
mp 3118 4973 4973
intro 23393
intro 23394
mp 3485 4973 23395
intro 23396
dne 23397
mp 3118 23392 23398
intro 23399
mp 3485 4973 18278
intro 23401
dne 23402
mp 2971 23400 23403
intro 23404
mp 3486 23405 4973
mp 17961 4973 23406
intro 23407
gen 23408
mp 3488 4973 23409
intro 23410
dne 23411
mp 23096 4973 23412
intro 23413
gen 23414
mp 3491 4973 23415
intro 23416
dne 23417
mp 23095 4973 23418
intro 23419
gen 23420
mp 3494 4973 23421
intro 23422
dne 23423
mp 23094 4973 23424
intro 23425
gen 23426
mp 3497 4973 23427
intro 23428
dne 23429
mp 23093 4973 23430
intro 23431
gen 23432
mp 3500 4973 23433
intro 23434
dne 23435
mp 23092 4973 23436
intro 23437
gen 23438
mp 3503 4973 23439
intro 23440
dne 23441
mp 23091 4973 23442
intro 23443
gen 23444
mp 3506 4973 23445
intro 23446
dne 23447
mp 10916 4973 23448
intro 23449
gen 23450
mp 3509 4973 23451
intro 23452
dne 23453
intro 23454
gen 23455
gen 23456
mp 3514 23090 23457
intro 23458
imp 5197 3331
imp 23460 89
imp 23461 89
imp 5080 23462
imp 23463 89
imp 23464 89
imp 384 23465
imp 23466 89
imp 23467 89
imp 5065 23468
imp 23469 89
imp 23470 89
all 23471
imp 23472 89
imp 23473 89
all 23474
imp 23475 89
imp 23476 89
all 23477
imp 23478 89
imp 23479 89
all 23480
imp 23481 89
imp 23482 89
all 23483
imp 23484 89
imp 23485 89
all 23486
imp 23487 89
imp 23488 89
all 23489
imp 23490 89
imp 23491 89
all 23492
imp 23493 89
imp 5359 5105
imp 23495 89
imp 23496 89
imp 5255 23497
imp 23498 89
imp 23499 89
imp 384 23500
imp 23501 89
imp 23502 89
imp 5241 23503
imp 23504 89
imp 23505 89
all 23506
imp 23507 89
imp 23508 89
all 23509
imp 23510 89
imp 23511 89
all 23512
imp 23513 89
imp 23514 89
all 23515
imp 23516 89
imp 23517 89
all 23518
imp 23519 89
imp 23520 89
all 23521
imp 23522 89
imp 23523 89
all 23524
imp 23525 89
imp 23526 89
all 23527
imp 23528 89
= 5243 2988
imp 23530 89
all 23531
imp 23532 89
+ 2993 1955
= 517 23534
imp 23535 89
all 23536
imp 23537 89
imp 23538 89
imp 23533 23539
imp 23540 89
imp 23541 19369
imp 23542 89
imp 23543 89
imp 5430 23544
imp 23545 89
imp 23546 89
imp 384 23547
imp 23548 89
imp 23549 89
imp 5415 23550
imp 23551 89
imp 23552 89
all 23553
imp 23554 89
imp 23555 89
all 23556
imp 23557 89
imp 23558 89
all 23559
imp 23560 89
imp 23561 89
all 23562
imp 23563 89
imp 23564 89
all 23565
imp 23566 89
imp 23567 89
all 23568
imp 23569 89
imp 23570 89
all 23571
imp 23572 89
imp 23573 89
all 23574
imp 23575 89
= 5418 2988
imp 23577 89
all 23578
imp 23579 89
+ 2993 5416
= 517 23581
imp 23582 89
all 23583
imp 23584 89
imp 23585 89
imp 23580 23586
imp 23587 89
imp 23588 19470
imp 23589 89
imp 23590 89
imp 19524 23591
imp 23592 89
imp 23593 89
imp 384 23594
imp 23595 89
imp 23596 89
imp 5558 23597
imp 23598 89
imp 23599 89
all 23600
imp 23601 89
imp 23602 89
all 23603
imp 23604 89
imp 23605 89
all 23606
imp 23607 89
imp 23608 89
all 23609
imp 23610 89
imp 23611 89
all 23612
imp 23613 89
imp 23614 89
all 23615
imp 23616 89
imp 23617 89
all 23618
imp 23619 89
imp 23620 89
all 23621
imp 23622 89
= 19512 2988
imp 23624 89
all 23625
imp 23626 89
+ 2993 16951
= 517 23628
imp 23629 89
all 23630
imp 23631 89
imp 23632 89
imp 23627 23633
imp 23634 89
imp 23635 19597
imp 23636 89
imp 23637 89
imp 19667 23638
imp 23639 89
imp 23640 89
imp 384 23641
imp 23642 89
imp 23643 89
imp 19654 23644
imp 23645 89
imp 23646 89
all 23647
imp 23648 89
imp 23649 89
all 23650
imp 23651 89
imp 23652 89
all 23653
imp 23654 89
imp 23655 89
all 23656
imp 23657 89
imp 23658 89
all 23659
imp 23660 89
imp 23661 89
all 23662
imp 23663 89
imp 23664 89
all 23665
imp 23666 89
imp 23667 89
all 23668
imp 23669 89
= 19655 2988
imp 23671 89
all 23672
imp 23673 89
+ 2993 17114
= 517 23675
imp 23676 89
all 23677
imp 23678 89
imp 23679 89
imp 23674 23680
imp 23681 89
imp 23682 19740
imp 23683 89
imp 23684 89
imp 19812 23685
imp 23686 89
imp 23687 89
imp 384 23688
imp 23689 89
imp 23690 89
imp 19797 23691
imp 23692 89
imp 23693 89
all 23694
imp 23695 89
imp 23696 89
all 23697
imp 23698 89
imp 23699 89
all 23700
imp 23701 89
imp 23702 89
all 23703
imp 23704 89
imp 23705 89
all 23706
imp 23707 89
imp 23708 89
all 23709
imp 23710 89
imp 23711 89
all 23712
imp 23713 89
imp 23714 89
all 23715
imp 23716 89
= 19800 2988
imp 23718 89
all 23719
imp 23720 89
+ 2993 19798
= 517 23722
imp 23723 89
all 23724
imp 23725 89
imp 23726 89
imp 23721 23727
imp 23728 89
imp 23729 19885
imp 23730 89
imp 23731 89
imp 19957 23732
imp 23733 89
imp 23734 89
imp 384 23735
imp 23736 89
imp 23737 89
imp 19942 23738
imp 23739 89
imp 23740 89
all 23741
imp 23742 89
imp 23743 89
all 23744
imp 23745 89
imp 23746 89
all 23747
imp 23748 89
imp 23749 89
all 23750
imp 23751 89
imp 23752 89
all 23753
imp 23754 89
imp 23755 89
all 23756
imp 23757 89
imp 23758 89
all 23759
imp 23760 89
imp 23761 89
all 23762
imp 23763 89
= 19945 2988
imp 23765 89
all 23766
imp 23767 89
+ 2993 19943
= 517 23769
imp 23770 89
all 23771
imp 23772 89
imp 23773 89
imp 23768 23774
imp 23775 89
imp 23776 20030
imp 23777 89
imp 23778 89
imp 20091 23779
imp 23780 89
imp 23781 89
imp 384 23782
imp 23783 89
imp 23784 89
imp 20076 23785
imp 23786 89
imp 23787 89
all 23788
imp 23789 89
imp 23790 89
all 23791
imp 23792 89
imp 23793 89
all 23794
imp 23795 89
imp 23796 89
all 23797
imp 23798 89
imp 23799 89
all 23800
imp 23801 89
imp 23802 89
all 23803
imp 23804 89
imp 23805 89
all 23806
imp 23807 89
imp 23808 89
all 23809
imp 23810 89
imp 19969 20030
imp 23812 89
imp 23813 89
imp 20151 23814
imp 23815 89
imp 23816 89
imp 384 23817
imp 23818 89
imp 23819 89
imp 20076 23820
imp 23821 89
imp 23822 89
all 23823
imp 23824 89
imp 23825 89
all 23826
imp 23827 89
imp 23828 89
all 23829
imp 23830 89
imp 23831 89
all 23832
imp 23833 89
imp 23834 89
all 23835
imp 23836 89
imp 23837 89
all 23838
imp 23839 89
imp 23840 89
all 23841
imp 23842 89
imp 23843 89
all 23844
= 20079 2988
imp 23846 89
all 23847
imp 23848 89
+ 2993 20077
= 517 23850
imp 23851 89
all 23852
imp 23853 89
imp 23854 89
imp 23849 23855
imp 23856 89
imp 23857 20164
imp 23858 89
imp 23859 89
imp 20504 23860
imp 23861 89
imp 23862 89
imp 384 23863
imp 23864 89
imp 23865 89
imp 20489 23866
imp 23867 89
imp 23868 89
all 23869
imp 23870 89
imp 23871 89
all 23872
imp 23873 89
imp 23874 89
all 23875
imp 23876 89
imp 23877 89
all 23878
imp 23879 89
imp 23880 89
all 23881
imp 23882 89
imp 23883 89
all 23884
imp 23885 89
imp 23886 89
all 23887
imp 23888 89
imp 23889 89
all 23890
imp 23891 89
= 20492 2988
imp 23893 89
all 23894
imp 23895 89
+ 2993 20490
= 517 23897
imp 23898 89
all 23899
imp 23900 89
imp 23901 89
imp 23896 23902
imp 23903 89
imp 23904 20577
imp 23905 89
imp 23906 89
imp 20649 23907
imp 23908 89
imp 23909 89
imp 384 23910
imp 23911 89
imp 23912 89
imp 20634 23913
imp 23914 89
imp 23915 89
all 23916
imp 23917 89
imp 23918 89
all 23919
imp 23920 89
imp 23921 89
all 23922
imp 23923 89
imp 23924 89
all 23925
imp 23926 89
imp 23927 89
all 23928
imp 23929 89
imp 23930 89
all 23931
imp 23932 89
imp 23933 89
all 23934
imp 23935 89
imp 23936 89
all 23937
imp 23938 89
= 20637 2988
imp 23940 89
all 23941
imp 23942 89
+ 2993 20635
= 517 23944
imp 23945 89
all 23946
imp 23947 89
imp 23948 89
imp 23943 23949
imp 23950 89
imp 23951 20722
imp 23952 89
imp 23953 89
imp 20794 23954
imp 23955 89
imp 23956 89
imp 384 23957
imp 23958 89
imp 23959 89
imp 20779 23960
imp 23961 89
imp 23962 89
all 23963
imp 23964 89
imp 23965 89
all 23966
imp 23967 89
imp 23968 89
all 23969
imp 23970 89
imp 23971 89
all 23972
imp 23973 89
imp 23974 89
all 23975
imp 23976 89
imp 23977 89
all 23978
imp 23979 89
imp 23980 89
all 23981
imp 23982 89
imp 23983 89
all 23984
imp 23985 89
= 1 2172
imp 742 23987
imp 741 23988
imp 23989 2537
imp 23990 89
imp 23991 89
imp 740 23992
imp 23993 89
imp 2512 23994
imp 2500 23995
imp 2488 23996
imp 2126 23997
all 23998
all 23999
all 24000
all 24001
s 1258
s 24003
+ 24004 1
= 24005 2973
imp 24006 89
all 24007
imp 24008 89
+ 2978 24003
= 695 24010
imp 24011 89
all 24012
imp 24013 89
imp 24014 89
imp 24009 24015
imp 24016 89
= 20782 2988
imp 24018 89
all 24019
imp 24020 89
+ 2993 20780
= 517 24022
imp 24023 89
all 24024
imp 24025 89
imp 24026 89
imp 24021 24027
imp 24028 89
imp 24029 20867
imp 24030 89
imp 24031 89
imp 24017 24032
imp 24033 89
imp 24034 89
imp 384 24035
imp 24036 89
imp 24037 89
imp 24002 24038
imp 24039 89
imp 24040 89
all 24041
imp 24042 89
imp 24043 89
all 24044
imp 24045 89
imp 24046 89
all 24047
imp 24048 89
imp 24049 89
all 24050
imp 24051 89
imp 24052 89
all 24053
imp 24054 89
imp 24055 89
all 24056
imp 24057 89
imp 24058 89
all 24059
imp 24060 89
imp 24061 89
all 24062
imp 24063 89
= 1 2179
imp 742 24065
imp 741 24066
imp 24067 2537
imp 24068 89
imp 24069 89
imp 740 24070
imp 24071 89
imp 2512 24072
imp 2500 24073
imp 2488 24074
imp 2126 24075
all 24076
all 24077
all 24078
all 24079
s 1265
s 24081
+ 24082 1
= 24083 2973
imp 24084 89
all 24085
imp 24086 89
+ 2978 24081
= 695 24088
imp 24089 89
all 24090
imp 24091 89
imp 24092 89
imp 24087 24093
imp 24094 89
= 24005 2988
imp 24096 89
all 24097
imp 24098 89
+ 2993 24003
= 517 24100
imp 24101 89
all 24102
imp 24103 89
imp 24104 89
imp 24099 24105
imp 24106 89
= 20697 3005
imp 24108 89
all 24109
imp 24110 89
+ 3010 773
= 132 24112
imp 24113 89
all 24114
imp 24115 89
imp 24116 89
imp 24111 24117
imp 24118 89
imp 24119 89
imp 24107 24120
imp 24121 89
imp 24122 89
imp 24095 24123
imp 24124 89
imp 24125 89
imp 384 24126
imp 24127 89
imp 24128 89
imp 24080 24129
imp 24130 89
imp 24131 89
all 24132
imp 24133 89
imp 24134 89
all 24135
imp 24136 89
imp 24137 89
all 24138
imp 24139 89
imp 24140 89
all 24141
imp 24142 89
imp 24143 89
all 24144
imp 24145 89
imp 24146 89
all 24147
imp 24148 89
imp 24149 89
all 24150
imp 24151 89
imp 24152 89
all 24153
imp 24154 89
v n30
= 1 24156
imp 742 24157
imp 741 24158
imp 24159 2537
imp 24160 89
imp 24161 89
imp 740 24162
imp 24163 89
imp 2512 24164
imp 2500 24165
imp 2488 24166
imp 2126 24167
all 24168
all 24169
all 24170
all 24171
s 2189
s 24173
+ 24174 1
= 24175 2973
imp 24176 89
all 24177
imp 24178 89
+ 2978 24173
= 695 24180
imp 24181 89
all 24182
imp 24183 89
imp 24184 89
imp 24179 24185
imp 24186 89
= 24083 2988
imp 24188 89
all 24189
imp 24190 89
+ 2993 24081
= 517 24192
imp 24193 89
all 24194
imp 24195 89
imp 24196 89
imp 24191 24197
imp 24198 89
= 20842 3005
imp 24200 89
all 24201
imp 24202 89
+ 3010 780
= 132 24204
imp 24205 89
all 24206
imp 24207 89
imp 24208 89
imp 24203 24209
imp 24210 89
imp 24211 89
imp 24199 24212
imp 24213 89
imp 24214 89
imp 24187 24215
imp 24216 89
imp 24217 89
imp 384 24218
imp 24219 89
imp 24220 89
imp 24172 24221
imp 24222 89
imp 24223 89
all 24224
imp 24225 89
imp 24226 89
all 24227
imp 24228 89
imp 24229 89
all 24230
imp 24231 89
imp 24232 89
all 24233
imp 24234 89
imp 24235 89
all 24236
imp 24237 89
imp 24238 89
all 24239
imp 24240 89
imp 24241 89
all 24242
imp 24243 89
imp 24244 89
all 24245
imp 24246 89
v n31
= 1 24248
imp 742 24249
imp 741 24250
imp 24251 2537
imp 24252 89
imp 24253 89
imp 740 24254
imp 24255 89
imp 2512 24256
imp 2500 24257
imp 2488 24258
imp 2126 24259
all 24260
all 24261
all 24262
all 24263
s 2196
s 24265
+ 24266 1
= 24267 2973
imp 24268 89
all 24269
imp 24270 89
+ 2978 24265
= 695 24272
imp 24273 89
all 24274
imp 24275 89
imp 24276 89
imp 24271 24277
imp 24278 89
= 24175 2988
imp 24280 89
all 24281
imp 24282 89
+ 2993 24173
= 517 24284
imp 24285 89
all 24286
imp 24287 89
imp 24288 89
imp 24283 24289
imp 24290 89
+ 24003 1
= 24292 3005
imp 24293 89
all 24294
imp 24295 89
+ 3010 1258
= 132 24297
imp 24298 89
all 24299
imp 24300 89
imp 24301 89
imp 24296 24302
imp 24303 89
imp 24304 89
imp 24291 24305
imp 24306 89
imp 24307 89
imp 24279 24308
imp 24309 89
imp 24310 89
imp 384 24311
imp 24312 89
imp 24313 89
imp 24264 24314
imp 24315 89
imp 24316 89
all 24317
imp 24318 89
imp 24319 89
all 24320
imp 24321 89
imp 24322 89
all 24323
imp 24324 89
imp 24325 89
all 24326
imp 24327 89
imp 24328 89
all 24329
imp 24330 89
imp 24331 89
all 24332
imp 24333 89
imp 24334 89
all 24335
imp 24336 89
imp 24337 89
all 24338
imp 24339 89
v n32
= 1 24341
imp 742 24342
imp 741 24343
imp 24344 2537
imp 24345 89
imp 24346 89
imp 740 24347
imp 24348 89
imp 2512 24349
imp 2500 24350
imp 2488 24351
imp 2126 24352
all 24353
all 24354
all 24355
all 24356
s 2172
s 24358
+ 24359 1
= 24360 2973
imp 24361 89
all 24362
imp 24363 89
+ 2978 24358
= 695 24365
imp 24366 89
all 24367
imp 24368 89
imp 24369 89
imp 24364 24370
imp 24371 89
= 24267 2988
imp 24373 89
all 24374
imp 24375 89
+ 2993 24265
= 517 24377
imp 24378 89
all 24379
imp 24380 89
imp 24381 89
imp 24376 24382
imp 24383 89
+ 24081 1
= 24385 3005
imp 24386 89
all 24387
imp 24388 89
+ 3010 1265
= 132 24390
imp 24391 89
all 24392
imp 24393 89
imp 24394 89
imp 24389 24395
imp 24396 89
imp 24397 89
imp 24384 24398
imp 24399 89
imp 24400 89
imp 24372 24401
imp 24402 89
imp 24403 89
imp 384 24404
imp 24405 89
imp 24406 89
imp 24357 24407
imp 24408 89
imp 24409 89
all 24410
imp 24411 89
imp 24412 89
all 24413
imp 24414 89
imp 24415 89
all 24416
imp 24417 89
imp 24418 89
all 24419
imp 24420 89
imp 24421 89
all 24422
imp 24423 89
imp 24424 89
all 24425
imp 24426 89
imp 24427 89
all 24428
imp 24429 89
imp 24430 89
all 24431
imp 24432 89
+ 790 986
= 567 24434
imp 24435 89
all 24436
imp 24437 89
imp 24159 1949
imp 24439 89
imp 24440 89
imp 740 24441
imp 24442 89
imp 1614 24443
imp 1599 24444
imp 1584 24445
imp 24438 24446
all 24447
all 24448
all 24449
all 24450
= 174 743
imp 24452 89
all 24453
imp 24454 89
= 7 21392
imp 24456 89
all 24457
imp 24458 89
+ 21397 5
= 1258 24460
imp 24461 89
all 24462
imp 24463 89
imp 24464 89
imp 24459 24465
imp 24466 89
imp 24467 704
imp 24455 24468
all 24469
all 24470
imp 2385 2406
imp 24455 24472
all 24473
all 24474
imp 939 330
imp 24455 24476
all 24477
all 24478
+ 743 17
s 24480
* 24481 524
s 24482
= 7 24483
imp 24484 89
all 24485
imp 24486 89
* 1 24483
+ 24488 5
= 695 24489
imp 24490 89
all 24491
imp 24492 89
imp 24493 89
imp 24487 24494
imp 24495 89
imp 1016 24496
imp 2622 24497
all 24498
all 24499
* 24481 369
s 24501
= 7 24502
imp 24503 89
all 24504
imp 24505 89
* 1 24502
+ 24507 5
= 517 24508
imp 24509 89
all 24510
imp 24511 89
imp 24512 89
imp 24506 24513
imp 24514 89
imp 1565 24515
imp 2622 24516
all 24517
all 24518
* 24481 117
s 24520
= 7 24521
imp 24522 89
all 24523
imp 24524 89
* 1 24521
+ 24526 5
= 132 24527
imp 24528 89
all 24529
imp 24530 89
imp 24531 89
imp 24525 24532
imp 24533 89
imp 1527 24534
imp 2622 24535
all 24536
all 24537
imp 24538 89
imp 24519 24539
imp 24540 89
imp 24541 89
imp 24500 24542
imp 24543 89
imp 24544 89
imp 24479 24545
imp 24546 89
imp 24547 89
imp 24475 24548
imp 24549 89
imp 24550 89
imp 24471 24551
imp 24552 89
imp 24553 89
imp 24451 24554
imp 24555 89
imp 24556 89
all 24557
imp 24558 89
imp 24559 89
all 24560
imp 24561 89
imp 24562 89
all 24563
imp 24564 89
imp 24565 89
all 24566
imp 24567 89
imp 24568 89
all 24569
imp 24570 89
imp 24571 89
all 24572
= 567 949
imp 24574 89
all 24575
imp 24576 89
imp 2171 1378
imp 24578 89
imp 24579 89
imp 740 24580
imp 24581 89
imp 1254 24582
imp 1239 24583
imp 1224 24584
imp 24577 24585
all 24586
all 24587
all 24588
all 24589
= 567 1000
imp 24591 89
all 24592
imp 24593 89
= 174 21362
imp 24595 89
all 24596
imp 24597 89
+ 21367 17
= 813 24599
imp 24600 89
all 24601
imp 24602 89
imp 24603 89
imp 24598 24604
imp 24605 89
= 7 21377
imp 24607 89
all 24608
imp 24609 89
+ 21382 5
= 963 24611
imp 24612 89
all 24613
imp 24614 89
imp 24615 89
imp 24610 24616
imp 24617 89
= 567 21392
imp 24619 89
all 24620
imp 24621 89
+ 21397 132
= 1258 24623
imp 24624 89
all 24625
imp 24626 89
imp 24627 89
imp 24622 24628
imp 24629 89
= 670 2372
imp 24631 89
all 24632
imp 24633 89
+ 2377 117
= 773 24635
imp 24636 89
all 24637
imp 24638 89
imp 24639 89
imp 24634 24640
imp 24641 89
= 670 21419
imp 24643 89
all 24644
imp 24645 89
+ 21424 117
= 1258 24647
imp 24648 89
all 24649
imp 24650 89
imp 24651 89
imp 24646 24652
imp 24653 89
= 855 21434
imp 24655 89
all 24656
imp 24657 89
+ 21439 517
= 773 24659
imp 24660 89
all 24661
imp 24662 89
imp 24663 89
imp 24658 24664
imp 24665 89
imp 24666 89
imp 24654 24667
imp 24668 89
imp 24669 89
imp 21138 24670
imp 24671 89
imp 24672 89
imp 24642 24673
imp 24674 89
imp 24675 89
imp 24630 24676
imp 24677 89
imp 24678 89
imp 21123 24679
imp 24680 89
imp 24681 89
imp 770 24682
imp 24683 89
imp 24684 89
imp 766 24685
imp 24686 89
imp 24687 89
all 24688
imp 24689 89
imp 24690 89
all 24691
imp 24692 89
imp 24693 89
all 24694
imp 24695 89
imp 761 24696
imp 760 24697
all 24698
all 24699
imp 24700 89
imp 759 24701
imp 24702 89
imp 24703 89
imp 750 24704
imp 24705 89
imp 24706 89
imp 20476 24707
imp 24708 89
imp 24709 89
imp 740 24710
imp 24711 89
imp 24618 24712
imp 24606 24713
imp 21108 24714
imp 24594 24715
all 24716
all 24717
all 24718
all 24719
= 670 21723
imp 24721 89
all 24722
imp 24723 89
+ 21728 117
= 942 24725
imp 24726 89
all 24727
imp 24728 89
imp 24729 89
imp 24724 24730
imp 24731 89
= 174 17170
imp 24733 89
all 24734
imp 24735 89
+ 17175 17
= 979 24737
imp 24738 89
all 24739
imp 24740 89
imp 24741 89
imp 24736 24742
imp 24743 89
= 772 965
imp 24745 89
all 24746
imp 24747 89
+ 970 695
= 743 24749
imp 24750 89
all 24751
imp 24752 89
imp 24753 89
imp 24748 24754
imp 24755 89
= 567 1002
imp 24757 89
all 24758
imp 24759 89
+ 1008 132
= 1007 24761
imp 24762 89
all 24763
imp 24764 89
imp 24765 89
imp 24760 24766
imp 24767 89
= 670 1552
imp 24769 89
all 24770
imp 24771 89
+ 1557 117
= 949 24773
imp 24774 89
all 24775
imp 24776 89
imp 24777 89
imp 24772 24778
imp 24779 89
= 823 21801
imp 24781 89
all 24782
imp 24783 89
+ 21806 369
= 743 24785
imp 24786 89
all 24787
imp 24788 89
imp 24789 89
imp 24784 24790
imp 24791 89
= 670 17233
imp 24793 89
all 24794
imp 24795 89
+ 17238 117
= 1007 24797
imp 24798 89
all 24799
imp 24800 89
imp 24801 89
imp 24796 24802
imp 24803 89
= 855 16993
imp 24805 89
all 24806
imp 24807 89
+ 16998 517
= 949 24809
imp 24810 89
all 24811
imp 24812 89
imp 24813 89
imp 24808 24814
imp 24815 89
imp 24816 89
imp 24804 24817
imp 24818 89
imp 24819 89
imp 24792 24820
imp 24821 89
imp 24822 89
imp 24780 24823
imp 24824 89
imp 24825 89
imp 24768 24826
imp 24827 89
imp 24828 89
imp 24756 24829
imp 24830 89
imp 24831 89
imp 770 24832
imp 24833 89
imp 24834 89
imp 766 24835
imp 24836 89
imp 24837 89
all 24838
imp 24839 89
imp 24840 89
all 24841
imp 24842 89
imp 24843 89
all 24844
imp 24845 89
imp 761 24846
imp 760 24847
all 24848
all 24849
imp 24850 89
imp 759 24851
imp 24852 89
imp 24853 89
imp 750 24854
imp 24855 89
imp 24856 89
imp 20476 24857
imp 24858 89
imp 24859 89
imp 740 24860
imp 24861 89
imp 16204 24862
imp 24744 24863
imp 24732 24864
imp 2317 24865
all 24866
all 24867
all 24868
all 24869
+ 797 979
= 567 24871
imp 24872 89
all 24873
imp 24874 89
imp 24251 1949
imp 24876 89
imp 24877 89
imp 740 24878
imp 24879 89
imp 1614 24880
imp 1599 24881
imp 1584 24882
imp 24875 24883
all 24884
all 24885
all 24886
all 24887
= 174 813
imp 24889 89
all 24890
imp 24891 89
= 7 1260
imp 24893 89
all 24894
imp 24895 89
+ 1266 5
= 1265 24897
imp 24898 89
all 24899
imp 24900 89
imp 24901 89
imp 24896 24902
imp 24903 89
imp 24904 704
imp 24892 24905
all 24906
all 24907
= 7 775
imp 24909 89
all 24910
imp 24911 89
+ 781 5
= 780 24913
imp 24914 89
all 24915
imp 24916 89
imp 24917 89
imp 24912 24918
imp 24919 89
imp 24920 2406
imp 24892 24921
all 24922
all 24923
= 7 792
imp 24925 89
all 24926
imp 24927 89
+ 798 5
= 797 24929
imp 24930 89
all 24931
imp 24932 89
imp 24933 89
imp 24928 24934
imp 24935 89
imp 24936 330
imp 24892 24937
all 24938
all 24939
= 7 1047
imp 24941 89
all 24942
imp 24943 89
+ 1052 5
= 963 24945
imp 24946 89
all 24947
imp 24948 89
imp 24949 89
imp 24944 24950
imp 24951 89
+ 813 17
s 24953
* 24954 524
s 24955
= 7 24956
imp 24957 89
all 24958
imp 24959 89
* 1 24956
+ 24961 5
= 695 24962
imp 24963 89
all 24964
imp 24965 89
imp 24966 89
imp 24960 24967
imp 24968 89
imp 24952 24969
imp 766 24970
all 24971
all 24972
= 7 1062
imp 24974 89
all 24975
imp 24976 89
+ 1067 5
= 1000 24978
imp 24979 89
all 24980
imp 24981 89
imp 24982 89
imp 24977 24983
imp 24984 89
* 24954 369
s 24986
= 7 24987
imp 24988 89
all 24989
imp 24990 89
* 1 24987
+ 24992 5
= 517 24993
imp 24994 89
all 24995
imp 24996 89
imp 24997 89
imp 24991 24998
imp 24999 89
imp 24985 25000
imp 766 25001
all 25002
all 25003
* 24954 117
s 25005
= 7 25006
imp 25007 89
all 25008
imp 25009 89
* 1 25006
+ 25011 5
= 132 25012
imp 25013 89
all 25014
imp 25015 89
imp 25016 89
imp 25010 25017
imp 25018 89
imp 15752 25019
imp 766 25020
all 25021
all 25022
imp 25023 89
imp 25004 25024
imp 25025 89
imp 25026 89
imp 24973 25027
imp 25028 89
imp 25029 89
imp 24940 25030
imp 25031 89
imp 25032 89
imp 24924 25033
imp 25034 89
imp 25035 89
imp 24908 25036
imp 25037 89
imp 25038 89
imp 24888 25039
imp 25040 89
imp 25041 89
all 25042
imp 25043 89
imp 25044 89
all 25045
imp 25046 89
imp 25047 89
all 25048
imp 25049 89
imp 25050 89
all 25051
imp 25052 89
imp 25053 89
all 25054
imp 25055 89
imp 25056 89
all 25057
imp 25058 89
imp 24870 25059
imp 24720 25060
= 670 2143
imp 25062 89
all 25063
imp 25064 89
+ 2148 117
= 773 25066
imp 25067 89
all 25068
imp 25069 89
imp 25070 89
imp 25065 25071
imp 25072 89
= 174 1211
imp 25074 89
all 25075
imp 25076 89
+ 1216 17
= 790 25078
imp 25079 89
all 25080
imp 25081 89
imp 25082 89
imp 25077 25083
imp 25084 89
= 7 1226
imp 25086 89
all 25087
imp 25088 89
+ 1231 5
= 743 25090
imp 25091 89
all 25092
imp 25093 89
imp 25094 89
imp 25089 25095
imp 25096 89
= 772 2191
imp 25098 89
all 25099
imp 25100 89
+ 2197 695
= 2196 25102
imp 25103 89
all 25104
imp 25105 89
imp 25106 89
imp 25101 25107
imp 25108 89
= 567 1260
imp 25110 89
all 25111
imp 25112 89
+ 1266 132
= 1265 25114
imp 25115 89
all 25116
imp 25117 89
imp 25118 89
imp 25113 25119
imp 25120 89
= 670 775
imp 25122 89
all 25123
imp 25124 89
+ 781 117
= 780 25126
imp 25127 89
all 25128
imp 25129 89
imp 25130 89
imp 25125 25131
imp 25132 89
= 823 2234
imp 25134 89
all 25135
imp 25136 89
+ 2239 369
= 2196 25138
imp 25139 89
all 25140
imp 25141 89
imp 25142 89
imp 25137 25143
imp 25144 89
= 670 1300
imp 25146 89
all 25147
imp 25148 89
+ 1305 117
= 1265 25150
imp 25151 89
all 25152
imp 25153 89
imp 25154 89
imp 25149 25155
imp 25156 89
= 855 825
imp 25158 89
all 25159
imp 25160 89
+ 830 517
= 780 25162
imp 25163 89
all 25164
imp 25165 89
imp 25166 89
imp 25161 25167
imp 25168 89
imp 25169 89
imp 25157 25170
imp 25171 89
imp 25172 89
imp 25145 25173
imp 25174 89
imp 25175 89
imp 25133 25176
imp 25177 89
imp 25178 89
imp 25121 25179
imp 25180 89
imp 25181 89
imp 25109 25182
imp 25183 89
imp 25184 89
imp 770 25185
imp 25186 89
imp 25187 89
imp 766 25188
imp 25189 89
imp 25190 89
all 25191
imp 25192 89
imp 25193 89
all 25194
imp 25195 89
imp 25196 89
all 25197
imp 25198 89
imp 761 25199
imp 760 25200
all 25201
all 25202
imp 25203 89
imp 759 25204
imp 25205 89
imp 25206 89
imp 750 25207
imp 25208 89
imp 25209 89
imp 20621 25210
imp 25211 89
imp 25212 89
imp 740 25213
imp 25214 89
imp 25097 25215
imp 25085 25216
imp 25073 25217
imp 2126 25218
all 25219
all 25220
all 25221
all 25222
imp 20621 1773
imp 25224 89
imp 25225 89
imp 740 25226
imp 25227 89
imp 1660 25228
imp 1648 25229
imp 1633 25230
imp 2317 25231
all 25232
all 25233
all 25234
all 25235
imp 24344 1949
imp 25237 89
imp 25238 89
imp 740 25239
imp 25240 89
imp 1614 25241
imp 1599 25242
imp 1584 25243
imp 2605 25244
all 25245
all 25246
all 25247
all 25248
= 7 21110
imp 25250 89
all 25251
imp 25252 89
+ 21115 5
= 2189 25254
imp 25255 89
all 25256
imp 25257 89
imp 25258 89
imp 25253 25259
imp 25260 89
imp 25261 704
imp 2622 25262
all 25263
all 25264
imp 24467 2406
imp 2622 25266
all 25267
all 25268
imp 2385 330
imp 2622 25270
all 25271
all 25272
imp 978 2651
imp 766 25274
all 25275
all 25276
imp 1016 2670
imp 766 25278
all 25279
all 25280
imp 1565 2689
imp 766 25282
all 25283
all 25284
imp 25285 89
imp 25281 25286
imp 25287 89
imp 25288 89
imp 25277 25289
imp 25290 89
imp 25291 89
imp 25273 25292
imp 25293 89
imp 25294 89
imp 25269 25295
imp 25296 89
imp 25297 89
imp 25265 25298
imp 25299 89
imp 25300 89
imp 25249 25301
imp 25302 89
imp 25303 89
all 25304
imp 25305 89
imp 25306 89
all 25307
imp 25308 89
imp 25309 89
all 25310
imp 25311 89
imp 25312 89
all 25313
imp 25314 89
imp 25315 89
all 25316
imp 25317 89
imp 25318 89
all 25319
imp 25320 89
imp 25236 25321
imp 25223 25322
all 25323
* 566 773
s 25325
= 670 25326
imp 25327 89
all 25328
imp 25329 89
* 1 25326
+ 25331 117
= 780 25332
imp 25333 89
all 25334
imp 25335 89
imp 25336 89
imp 25330 25337
imp 25338 89
= 174 21095
imp 25340 89
all 25341
imp 25342 89
+ 21100 17
= 797 25344
imp 25345 89
all 25346
imp 25347 89
imp 25348 89
imp 25343 25349
imp 25350 89
= 7 21362
imp 25352 89
all 25353
imp 25354 89
+ 21367 5
= 813 25356
imp 25357 89
all 25358
imp 25359 89
imp 25360 89
imp 25355 25361
imp 25362 89
* 173 2196
s 25364
= 772 25365
imp 25366 89
all 25367
imp 25368 89
* 1 25365
+ 25370 695
= 2172 25371
imp 25372 89
all 25373
imp 25374 89
imp 25375 89
imp 25369 25376
imp 25377 89
= 567 21110
imp 25379 89
all 25380
imp 25381 89
+ 21115 132
= 2189 25383
imp 25384 89
all 25385
imp 25386 89
imp 25387 89
imp 25382 25388
imp 25389 89
= 670 21392
imp 25391 89
all 25392
imp 25393 89
+ 21397 117
= 1258 25395
imp 25396 89
all 25397
imp 25398 89
imp 25399 89
imp 25394 25400
imp 25401 89
* 6 2196
s 25403
= 823 25404
imp 25405 89
all 25406
imp 25407 89
* 1 25404
+ 25409 369
= 2172 25410
imp 25411 89
all 25412
imp 25413 89
imp 25414 89
imp 25408 25415
imp 25416 89
= 670 21125
imp 25418 89
all 25419
imp 25420 89
+ 21130 117
= 2189 25422
imp 25423 89
all 25424
imp 25425 89
imp 25426 89
imp 25421 25427
imp 25428 89
= 855 21419
imp 25430 89
all 25431
imp 25432 89
+ 21424 517
= 1258 25434
imp 25435 89
all 25436
imp 25437 89
imp 25438 89
imp 25433 25439
imp 25440 89
imp 25441 89
imp 25429 25442
imp 25443 89
imp 25444 89
imp 25417 25445
imp 25446 89
imp 25447 89
imp 25402 25448
imp 25449 89
imp 25450 89
imp 25390 25451
imp 25452 89
imp 25453 89
imp 25378 25454
imp 25455 89
imp 25456 89
imp 770 25457
imp 25458 89
imp 25459 89
imp 766 25460
imp 25461 89
imp 25462 89
all 25463
imp 25464 89
imp 25465 89
all 25466
imp 25467 89
imp 25468 89
all 25469
imp 25470 89
imp 761 25471
imp 760 25472
all 25473
all 25474
imp 25475 89
imp 759 25476
imp 25477 89
imp 25478 89
imp 750 25479
imp 25480 89
imp 25481 89
imp 20766 25482
imp 25483 89
imp 25484 89
imp 740 25485
imp 25486 89
imp 25363 25487
imp 25351 25488
imp 25339 25489
imp 2126 25490
all 25491
all 25492
all 25493
all 25494
= 979 2505
imp 25496 89
all 25497
imp 25498 89
imp 25499 89
imp 2504 25500
imp 25501 89
= 1007 1083
imp 25503 89
all 25504
imp 25505 89
imp 25506 89
imp 1081 25507
imp 25508 89
= 1007 1128
imp 25510 89
all 25511
imp 25512 89
imp 25513 89
imp 1126 25514
imp 25515 89
imp 25516 89
imp 22128 25517
imp 25518 89
imp 25519 89
imp 22116 25520
imp 25521 89
imp 25522 89
imp 25509 25523
imp 25524 89
imp 25525 89
imp 22092 25526
imp 25527 89
imp 25528 89
imp 22080 25529
imp 25530 89
imp 25531 89
imp 770 25532
imp 25533 89
imp 25534 89
imp 766 25535
imp 25536 89
imp 25537 89
all 25538
imp 25539 89
imp 25540 89
all 25541
imp 25542 89
imp 25543 89
all 25544
imp 25545 89
imp 761 25546
imp 760 25547
all 25548
all 25549
imp 25550 89
imp 759 25551
imp 25552 89
imp 25553 89
imp 750 25554
imp 25555 89
imp 25556 89
imp 20766 25557
imp 25558 89
imp 25559 89
imp 740 25560
imp 25561 89
imp 25502 25562
imp 22056 25563
imp 22044 25564
imp 2317 25565
all 25566
all 25567
all 25568
all 25569
v n33
= 1 25571
imp 742 25572
imp 741 25573
imp 25574 1949
imp 25575 89
imp 25576 89
imp 740 25577
imp 25578 89
imp 1614 25579
imp 1599 25580
imp 1584 25581
imp 2605 25582
all 25583
all 25584
all 25585
all 25586
= 7 2191
imp 25588 89
all 25589
imp 25590 89
+ 2197 5
= 2196 25592
imp 25593 89
all 25594
imp 25595 89
imp 25596 89
imp 25591 25597
imp 25598 89
imp 25599 704
imp 2622 25600
all 25601
all 25602
imp 24904 2406
imp 2622 25604
all 25605
all 25606
imp 24920 330
imp 2622 25608
all 25609
all 25610
= 7 808
imp 25612 89
all 25613
imp 25614 89
+ 814 5
= 813 25616
imp 25617 89
all 25618
imp 25619 89
imp 25620 89
imp 25615 25621
imp 25622 89
imp 25623 2651
imp 766 25624
all 25625
all 25626
imp 24952 2670
imp 766 25628
all 25629
all 25630
= 1000 1520
imp 25632 89
all 25633
imp 25634 89
imp 25635 89
imp 1518 25636
imp 25637 89
imp 25638 2689
imp 766 25639
all 25640
all 25641
imp 25642 89
imp 25631 25643
imp 25644 89
imp 25645 89
imp 25627 25646
imp 25647 89
imp 25648 89
imp 25611 25649
imp 25650 89
imp 25651 89
imp 25607 25652
imp 25653 89
imp 25654 89
imp 25603 25655
imp 25656 89
imp 25657 89
imp 25587 25658
imp 25659 89
imp 25660 89
all 25661
imp 25662 89
imp 25663 89
all 25664
imp 25665 89
imp 25666 89
all 25667
imp 25668 89
imp 25669 89
all 25670
imp 25671 89
imp 25672 89
all 25673
imp 25674 89
imp 25675 89
all 25676
imp 25677 89
imp 25570 25678
imp 25495 25679
all 25680
all 25681
imp 23989 2300
imp 25683 89
imp 25684 89
imp 740 25685
imp 25686 89
imp 2168 25687
imp 2156 25688
imp 2141 25689
imp 2126 25690
all 25691
all 25692
all 25693
all 25694
imp 1454 1136
imp 25696 89
imp 25697 89
imp 1442 25698
imp 25699 89
imp 25700 89
imp 1090 25701
imp 25702 89
imp 25703 89
imp 1418 25704
imp 25705 89
imp 25706 89
imp 1406 25707
imp 25708 89
imp 25709 89
imp 770 25710
imp 25711 89
imp 25712 89
imp 766 25713
imp 25714 89
imp 25715 89
all 25716
imp 25717 89
imp 25718 89
all 25719
imp 25720 89
imp 25721 89
all 25722
imp 25723 89
imp 761 25724
imp 760 25725
all 25726
all 25727
imp 25728 89
imp 759 25729
imp 25730 89
imp 25731 89
imp 750 25732
imp 25733 89
imp 25734 89
imp 23989 25735
imp 25736 89
imp 25737 89
imp 740 25738
imp 25739 89
imp 2512 25740
imp 21951 25741
imp 21939 25742
imp 2317 25743
all 25744
all 25745
all 25746
all 25747
v n34
= 1 25749
imp 742 25750
imp 741 25751
imp 25752 1949
imp 25753 89
imp 25754 89
imp 740 25755
imp 25756 89
imp 1614 25757
imp 1599 25758
imp 1584 25759
imp 2605 25760
all 25761
all 25762
all 25763
all 25764
= 7 25365
imp 25766 89
all 25767
imp 25768 89
+ 25370 5
= 2172 25770
imp 25771 89
all 25772
imp 25773 89
imp 25774 89
imp 25769 25775
imp 25776 89
imp 25777 704
imp 2622 25778
all 25779
all 25780
imp 25261 2406
imp 2622 25782
all 25783
all 25784
imp 24467 330
imp 2622 25786
all 25787
all 25788
imp 939 2651
imp 766 25790
all 25791
all 25792
imp 978 2670
imp 766 25794
all 25795
all 25796
imp 25797 2694
imp 25798 89
imp 25799 89
imp 25793 25800
imp 25801 89
imp 25802 89
imp 25789 25803
imp 25804 89
imp 25805 89
imp 25785 25806
imp 25807 89
imp 25808 89
imp 25781 25809
imp 25810 89
imp 25811 89
imp 25765 25812
imp 25813 89
imp 25814 89
all 25815
imp 25816 89
imp 25817 89
all 25818
imp 25819 89
imp 25820 89
all 25821
imp 25822 89
imp 25823 89
all 25824
imp 25825 89
imp 25826 89
all 25827
imp 25828 89
imp 25829 89
all 25830
imp 25831 89
imp 25748 25832
imp 25695 25833
all 25834
all 25835
all 25836
* 566 1258
s 25838
= 670 25839
imp 25840 89
all 25841
imp 25842 89
* 1 25839
+ 25844 117
= 1265 25845
imp 25846 89
all 25847
imp 25848 89
imp 25849 89
imp 25843 25850
imp 25851 89
= 174 25326
imp 25853 89
all 25854
imp 25855 89
+ 25331 17
= 780 25857
imp 25858 89
all 25859
imp 25860 89
imp 25861 89
imp 25856 25862
imp 25863 89
= 7 21095
imp 25865 89
all 25866
imp 25867 89
+ 21100 5
= 797 25869
imp 25870 89
all 25871
imp 25872 89
imp 25873 89
imp 25868 25874
imp 25875 89
* 173 2179
s 25877
= 772 25878
imp 25879 89
all 25880
imp 25881 89
* 1 25878
+ 25883 695
= 24156 25884
imp 25885 89
all 25886
imp 25887 89
imp 25888 89
imp 25882 25889
imp 25890 89
= 567 25365
imp 25892 89
all 25893
imp 25894 89
+ 25370 132
= 2172 25896
imp 25897 89
all 25898
imp 25899 89
imp 25900 89
imp 25895 25901
imp 25902 89
= 670 21110
imp 25904 89
all 25905
imp 25906 89
+ 21115 117
= 2189 25908
imp 25909 89
all 25910
imp 25911 89
imp 25912 89
imp 25907 25913
imp 25914 89
* 6 2179
s 25916
= 823 25917
imp 25918 89
all 25919
imp 25920 89
* 1 25917
+ 25922 369
= 24156 25923
imp 25924 89
all 25925
imp 25926 89
imp 25927 89
imp 25921 25928
imp 25929 89
= 670 25404
imp 25931 89
all 25932
imp 25933 89
+ 25409 117
= 2172 25935
imp 25936 89
all 25937
imp 25938 89
imp 25939 89
imp 25934 25940
imp 25941 89
= 855 21125
imp 25943 89
all 25944
imp 25945 89
+ 21130 517
= 2189 25947
imp 25948 89
all 25949
imp 25950 89
imp 25951 89
imp 25946 25952
imp 25953 89
imp 25954 89
imp 25942 25955
imp 25956 89
imp 25957 89
imp 25930 25958
imp 25959 89
imp 25960 89
imp 25915 25961
imp 25962 89
imp 25963 89
imp 25903 25964
imp 25965 89
imp 25966 89
imp 25891 25967
imp 25968 89
imp 25969 89
imp 770 25970
imp 25971 89
imp 25972 89
imp 766 25973
imp 25974 89
imp 25975 89
all 25976
imp 25977 89
imp 25978 89
all 25979
imp 25980 89
imp 25981 89
all 25982
imp 25983 89
imp 761 25984
imp 760 25985
all 25986
all 25987
imp 25988 89
imp 759 25989
imp 25990 89
imp 25991 89
imp 750 25992
imp 25993 89
imp 25994 89
imp 24067 25995
imp 25996 89
imp 25997 89
imp 740 25998
imp 25999 89
imp 25876 26000
imp 25864 26001
imp 25852 26002
imp 2126 26003
all 26004
all 26005
all 26006
all 26007
= 1000 2493
imp 26009 89
all 26010
imp 26011 89
imp 26012 89
imp 2492 26013
imp 26014 89
= 790 1068
imp 26016 89
all 26017
imp 26018 89
imp 26019 89
imp 1066 26020
imp 26021 89
= 790 1113
imp 26023 89
all 26024
imp 26025 89
imp 26026 89
imp 1111 26027
imp 26028 89
imp 26029 1136
imp 26030 89
imp 26031 89
imp 21784 26032
imp 26033 89
imp 26034 89
imp 1090 26035
imp 26036 89
imp 26037 89
imp 26022 26038
imp 26039 89
imp 26040 89
imp 21748 26041
imp 26042 89
imp 26043 89
imp 770 26044
imp 26045 89
imp 26046 89
imp 766 26047
imp 26048 89
imp 26049 89
all 26050
imp 26051 89
imp 26052 89
all 26053
imp 26054 89
imp 26055 89
all 26056
imp 26057 89
imp 761 26058
imp 760 26059
all 26060
all 26061
imp 26062 89
imp 759 26063
imp 26064 89
imp 26065 89
imp 750 26066
imp 26067 89
imp 26068 89
imp 24067 26069
imp 26070 89
imp 26071 89
imp 740 26072
imp 26073 89
imp 2512 26074
imp 26015 26075
imp 21706 26076
imp 2317 26077
all 26078
all 26079
all 26080
all 26081
v n35
= 1 26083
imp 742 26084
imp 741 26085
imp 26086 1949
imp 26087 89
imp 26088 89
imp 740 26089
imp 26090 89
imp 1614 26091
imp 1599 26092
imp 1584 26093
imp 2605 26094
all 26095
all 26096
all 26097
all 26098
= 7 2174
imp 26100 89
all 26101
imp 26102 89
+ 2180 5
= 2179 26104
imp 26105 89
all 26106
imp 26107 89
imp 26108 89
imp 26103 26109
imp 26110 89
imp 26111 704
imp 2622 26112
all 26113
all 26114
imp 25599 2406
imp 2622 26116
all 26117
all 26118
imp 24904 330
imp 2622 26120
all 26121
all 26122
imp 24936 2651
imp 766 26124
all 26125
all 26126
= 813 1558
imp 26128 89
all 26129
imp 26130 89
imp 26131 89
imp 1556 26132
imp 26133 89
imp 26134 2670
imp 766 26135
all 26136
all 26137
imp 26138 2694
imp 26139 89
imp 26140 89
imp 26127 26141
imp 26142 89
imp 26143 89
imp 26123 26144
imp 26145 89
imp 26146 89
imp 26119 26147
imp 26148 89
imp 26149 89
imp 26115 26150
imp 26151 89
imp 26152 89
imp 26099 26153
imp 26154 89
imp 26155 89
all 26156
imp 26157 89
imp 26158 89
all 26159
imp 26160 89
imp 26161 89
all 26162
imp 26163 89
imp 26164 89
all 26165
imp 26166 89
imp 26167 89
all 26168
imp 26169 89
imp 26170 89
all 26171
imp 26172 89
imp 26082 26173
imp 26008 26174
all 26175
all 26176
all 26177
all 26178
* 566 1265
s 26180
= 670 26181
imp 26182 89
all 26183
imp 26184 89
* 1 26181
+ 26186 117
= 2189 26187
imp 26188 89
all 26189
imp 26190 89
imp 26191 89
imp 26185 26192
imp 26193 89
= 174 2128
imp 26195 89
all 26196
imp 26197 89
+ 2133 17
= 1258 26199
imp 26200 89
all 26201
imp 26202 89
imp 26203 89
imp 26198 26204
imp 26205 89
= 7 2143
imp 26207 89
all 26208
imp 26209 89
+ 2148 5
= 773 26211
imp 26212 89
all 26213
imp 26214 89
imp 26215 89
imp 26210 26216
imp 26217 89
* 173 24156
s 26219
= 772 26220
imp 26221 89
all 26222
imp 26223 89
* 1 26220
+ 26225 695
= 24248 26226
imp 26227 89
all 26228
imp 26229 89
imp 26230 89
imp 26224 26231
imp 26232 89
= 567 2174
imp 26234 89
all 26235
imp 26236 89
+ 2180 132
= 2179 26238
imp 26239 89
all 26240
imp 26241 89
imp 26242 89
imp 26237 26243
imp 26244 89
= 670 2191
imp 26246 89
all 26247
imp 26248 89
+ 2197 117
= 2196 26250
imp 26251 89
all 26252
imp 26253 89
imp 26254 89
imp 26249 26255
imp 26256 89
* 6 24156
s 26258
= 823 26259
imp 26260 89
all 26261
imp 26262 89
* 1 26259
+ 26264 369
= 24248 26265
imp 26266 89
all 26267
imp 26268 89
imp 26269 89
imp 26263 26270
imp 26271 89
= 670 2219
imp 26273 89
all 26274
imp 26275 89
+ 2224 117
= 2179 26277
imp 26278 89
all 26279
imp 26280 89
imp 26281 89
imp 26276 26282
imp 26283 89
= 855 2234
imp 26285 89
all 26286
imp 26287 89
+ 2239 517
= 2196 26289
imp 26290 89
all 26291
imp 26292 89
imp 26293 89
imp 26288 26294
imp 26295 89
imp 26296 89
imp 26284 26297
imp 26298 89
imp 26299 89
imp 26272 26300
imp 26301 89
imp 26302 89
imp 26257 26303
imp 26304 89
imp 26305 89
imp 26245 26306
imp 26307 89
imp 26308 89
imp 26233 26309
imp 26310 89
imp 26311 89
imp 770 26312
imp 26313 89
imp 26314 89
imp 766 26315
imp 26316 89
imp 26317 89
all 26318
imp 26319 89
imp 26320 89
all 26321
imp 26322 89
imp 26323 89
all 26324
imp 26325 89
imp 761 26326
imp 760 26327
all 26328
all 26329
imp 26330 89
imp 759 26331
imp 26332 89
imp 26333 89
imp 750 26334
imp 26335 89
imp 26336 89
imp 24159 26337
imp 26338 89
imp 26339 89
imp 740 26340
imp 26341 89
imp 26218 26342
imp 26206 26343
imp 26194 26344
imp 2126 26345
all 26346
all 26347
all 26348
all 26349
imp 838 1139
imp 26351 89
imp 26352 89
imp 1090 26353
imp 26354 89
imp 26355 89
imp 1075 26356
imp 26357 89
imp 26358 89
imp 789 26359
imp 26360 89
imp 26361 89
imp 770 26362
imp 26363 89
imp 26364 89
imp 766 26365
imp 26366 89
imp 26367 89
all 26368
imp 26369 89
imp 26370 89
all 26371
imp 26372 89
imp 26373 89
all 26374
imp 26375 89
imp 761 26376
imp 760 26377
all 26378
all 26379
imp 26380 89
imp 759 26381
imp 26382 89
imp 26383 89
imp 750 26384
imp 26385 89
imp 26386 89
imp 24159 26387
imp 26388 89
imp 26389 89
imp 740 26390
imp 26391 89
imp 2512 26392
imp 2500 26393
imp 2329 26394
imp 2317 26395
all 26396
all 26397
all 26398
all 26399
v n36
= 1 26401
imp 742 26402
imp 741 26403
imp 26404 1949
imp 26405 89
imp 26406 89
imp 740 26407
imp 26408 89
imp 1614 26409
imp 1599 26410
imp 1584 26411
imp 2605 26412
all 26413
all 26414
all 26415
all 26416
= 7 25878
imp 26418 89
all 26419
imp 26420 89
+ 25883 5
= 24156 26422
imp 26423 89
all 26424
imp 26425 89
imp 26426 89
imp 26421 26427
imp 26428 89
imp 26429 704
imp 2622 26430
all 26431
all 26432
imp 25777 2406
imp 2622 26434
all 26435
all 26436
imp 25261 330
imp 2622 26438
all 26439
all 26440
imp 2385 2651
imp 766 26442
all 26443
all 26444
imp 26445 2697
imp 26446 89
imp 26447 89
imp 26441 26448
imp 26449 89
imp 26450 89
imp 26437 26451
imp 26452 89
imp 26453 89
imp 26433 26454
imp 26455 89
imp 26456 89
imp 26417 26457
imp 26458 89
imp 26459 89
all 26460
imp 26461 89
imp 26462 89
all 26463
imp 26464 89
imp 26465 89
all 26466
imp 26467 89
imp 26468 89
all 26469
imp 26470 89
imp 26471 89
all 26472
imp 26473 89
imp 26474 89
all 26475
imp 26476 89
imp 26400 26477
imp 26350 26478
all 26479
all 26480
all 26481
all 26482
all 26483
* 566 2189
s 26485
= 670 26486
imp 26487 89
all 26488
imp 26489 89
* 1 26486
+ 26491 117
= 2196 26492
imp 26493 89
all 26494
imp 26495 89
imp 26496 89
imp 26490 26497
imp 26498 89
= 174 25839
imp 26500 89
all 26501
imp 26502 89
+ 25844 17
= 1265 26504
imp 26505 89
all 26506
imp 26507 89
imp 26508 89
imp 26503 26509
imp 26510 89
= 7 25326
imp 26512 89
all 26513
imp 26514 89
+ 25331 5
= 780 26516
imp 26517 89
all 26518
imp 26519 89
imp 26520 89
imp 26515 26521
imp 26522 89
* 173 24248
s 26524
= 772 26525
imp 26526 89
all 26527
imp 26528 89
* 1 26525
+ 26530 695
= 24341 26531
imp 26532 89
all 26533
imp 26534 89
imp 26535 89
imp 26529 26536
imp 26537 89
= 567 25878
imp 26539 89
all 26540
imp 26541 89
+ 25883 132
= 24156 26543
imp 26544 89
all 26545
imp 26546 89
imp 26547 89
imp 26542 26548
imp 26549 89
= 670 25365
imp 26551 89
all 26552
imp 26553 89
+ 25370 117
= 2172 26555
imp 26556 89
all 26557
imp 26558 89
imp 26559 89
imp 26554 26560
imp 26561 89
* 6 24248
s 26563
= 823 26564
imp 26565 89
all 26566
imp 26567 89
* 1 26564
+ 26569 369
= 24341 26570
imp 26571 89
all 26572
imp 26573 89
imp 26574 89
imp 26568 26575
imp 26576 89
= 670 25917
imp 26578 89
all 26579
imp 26580 89
+ 25922 117
= 24156 26582
imp 26583 89
all 26584
imp 26585 89
imp 26586 89
imp 26581 26587
imp 26588 89
= 855 25404
imp 26590 89
all 26591
imp 26592 89
+ 25409 517
= 2172 26594
imp 26595 89
all 26596
imp 26597 89
imp 26598 89
imp 26593 26599
imp 26600 89
imp 26601 89
imp 26589 26602
imp 26603 89
imp 26604 89
imp 26577 26605
imp 26606 89
imp 26607 89
imp 26562 26608
imp 26609 89
imp 26610 89
imp 26550 26611
imp 26612 89
imp 26613 89
imp 26538 26614
imp 26615 89
imp 26616 89
imp 770 26617
imp 26618 89
imp 26619 89
imp 766 26620
imp 26621 89
imp 26622 89
all 26623
imp 26624 89
imp 26625 89
all 26626
imp 26627 89
imp 26628 89
all 26629
imp 26630 89
imp 761 26631
imp 760 26632
all 26633
all 26634
imp 26635 89
imp 759 26636
imp 26637 89
imp 26638 89
imp 750 26639
imp 26640 89
imp 26641 89
imp 24251 26642
imp 26643 89
imp 26644 89
imp 740 26645
imp 26646 89
imp 26523 26647
imp 26511 26648
imp 26499 26649
imp 2126 26650
all 26651
all 26652
all 26653
all 26654
= 813 2481
imp 26656 89
all 26657
imp 26658 89
imp 26659 89
imp 2480 26660
imp 26661 89
= 1258 1053
imp 26663 89
all 26664
imp 26665 89
imp 26666 89
imp 1051 26667
imp 26668 89
= 1258 1098
imp 26670 89
all 26671
imp 26672 89
imp 26673 89
imp 1096 26674
imp 26675 89
imp 26676 1139
imp 26677 89
imp 26678 89
imp 1090 26679
imp 26680 89
imp 26681 89
imp 1075 26682
imp 26683 89
imp 26684 89
imp 26669 26685
imp 26686 89
imp 26687 89
imp 770 26688
imp 26689 89
imp 26690 89
imp 766 26691
imp 26692 89
imp 26693 89
all 26694
imp 26695 89
imp 26696 89
all 26697
imp 26698 89
imp 26699 89
all 26700
imp 26701 89
imp 761 26702
imp 760 26703
all 26704
all 26705
imp 26706 89
imp 759 26707
imp 26708 89
imp 26709 89
imp 750 26710
imp 26711 89
imp 26712 89
imp 24251 26713
imp 26714 89
imp 26715 89
imp 740 26716
imp 26717 89
imp 2512 26718
imp 2500 26719
imp 26662 26720
imp 2317 26721
all 26722
all 26723
all 26724
all 26725
v n37
= 1 26727
imp 742 26728
imp 741 26729
imp 26730 1949
imp 26731 89
imp 26732 89
imp 740 26733
imp 26734 89
imp 1614 26735
imp 1599 26736
imp 1584 26737
imp 2605 26738
all 26739
all 26740
all 26741
all 26742
= 7 26220
imp 26744 89
all 26745
imp 26746 89
+ 26225 5
= 24248 26748
imp 26749 89
all 26750
imp 26751 89
imp 26752 89
imp 26747 26753
imp 26754 89
imp 26755 704
imp 2622 26756
all 26757
all 26758
imp 26111 2406
imp 2622 26760
all 26761
all 26762
imp 25599 330
imp 2622 26764
all 26765
all 26766
= 780 1009
imp 26768 89
all 26769
imp 26770 89
imp 26771 89
imp 1006 26772
imp 26773 89
imp 26774 2651
imp 766 26775
all 26776
all 26777
imp 26778 2697
imp 26779 89
imp 26780 89
imp 26767 26781
imp 26782 89
imp 26783 89
imp 26763 26784
imp 26785 89
imp 26786 89
imp 26759 26787
imp 26788 89
imp 26789 89
imp 26743 26790
imp 26791 89
imp 26792 89
all 26793
imp 26794 89
imp 26795 89
all 26796
imp 26797 89
imp 26798 89
all 26799
imp 26800 89
imp 26801 89
all 26802
imp 26803 89
imp 26804 89
all 26805
imp 26806 89
imp 26807 89
all 26808
imp 26809 89
imp 26726 26810
imp 26655 26811
all 26812
all 26813
all 26814
all 26815
all 26816
all 26817
* 566 2196
s 26819
= 670 26820
imp 26821 89
all 26822
imp 26823 89
* 1 26820
+ 26825 117
= 2172 26826
imp 26827 89
all 26828
imp 26829 89
imp 26830 89
imp 26824 26831
imp 26832 89
= 174 26181
imp 26834 89
all 26835
imp 26836 89
+ 26186 17
= 2189 26838
imp 26839 89
all 26840
imp 26841 89
imp 26842 89
imp 26837 26843
imp 26844 89
= 7 2128
imp 26846 89
all 26847
imp 26848 89
+ 2133 5
= 1258 26850
imp 26851 89
all 26852
imp 26853 89
imp 26854 89
imp 26849 26855
imp 26856 89
* 173 24341
s 26858
= 772 26859
imp 26860 89
all 26861
imp 26862 89
* 1 26859
+ 26864 695
= 25571 26865
imp 26866 89
all 26867
imp 26868 89
imp 26869 89
imp 26863 26870
imp 26871 89
= 567 26220
imp 26873 89
all 26874
imp 26875 89
+ 26225 132
= 24248 26877
imp 26878 89
all 26879
imp 26880 89
imp 26881 89
imp 26876 26882
imp 26883 89
= 670 2174
imp 26885 89
all 26886
imp 26887 89
+ 2180 117
= 2179 26889
imp 26890 89
all 26891
imp 26892 89
imp 26893 89
imp 26888 26894
imp 26895 89
* 6 24341
s 26897
= 823 26898
imp 26899 89
all 26900
imp 26901 89
* 1 26898
+ 26903 369
= 25571 26904
imp 26905 89
all 26906
imp 26907 89
imp 26908 89
imp 26902 26909
imp 26910 89
= 670 26259
imp 26912 89
all 26913
imp 26914 89
+ 26264 117
= 24248 26916
imp 26917 89
all 26918
imp 26919 89
imp 26920 89
imp 26915 26921
imp 26922 89
= 855 2219
imp 26924 89
all 26925
imp 26926 89
+ 2224 517
= 2179 26928
imp 26929 89
all 26930
imp 26931 89
imp 26932 89
imp 26927 26933
imp 26934 89
imp 26935 89
imp 26923 26936
imp 26937 89
imp 26938 89
imp 26911 26939
imp 26940 89
imp 26941 89
imp 26896 26942
imp 26943 89
imp 26944 89
imp 26884 26945
imp 26946 89
imp 26947 89
imp 26872 26948
imp 26949 89
imp 26950 89
imp 770 26951
imp 26952 89
imp 26953 89
imp 766 26954
imp 26955 89
imp 26956 89
all 26957
imp 26958 89
imp 26959 89
all 26960
imp 26961 89
imp 26962 89
all 26963
imp 26964 89
imp 761 26965
imp 760 26966
all 26967
all 26968
imp 26969 89
imp 759 26970
imp 26971 89
imp 26972 89
imp 750 26973
imp 26974 89
imp 26975 89
imp 24344 26976
imp 26977 89
imp 26978 89
imp 740 26979
imp 26980 89
imp 26857 26981
imp 26845 26982
imp 26833 26983
imp 2126 26984
all 26985
all 26986
all 26987
all 26988
imp 2317 24352
all 26990
all 26991
all 26992
all 26993
v n38
= 1 26995
imp 742 26996
imp 741 26997
imp 26998 1949
imp 26999 89
imp 27000 89
imp 740 27001
imp 27002 89
imp 1614 27003
imp 1599 27004
imp 1584 27005
imp 2605 27006
all 27007
all 27008
all 27009
all 27010
= 7 26525
imp 27012 89
all 27013
imp 27014 89
+ 26530 5
= 24341 27016
imp 27017 89
all 27018
imp 27019 89
imp 27020 89
imp 27015 27021
imp 27022 89
imp 27023 704
imp 2622 27024
all 27025
all 27026
imp 26429 2406
imp 2622 27028
all 27029
all 27030
imp 25777 330
imp 2622 27032
all 27033
all 27034
imp 27035 2700
imp 27036 89
imp 27037 89
imp 27031 27038
imp 27039 89
imp 27040 89
imp 27027 27041
imp 27042 89
imp 27043 89
imp 27011 27044
imp 27045 89
imp 27046 89
all 27047
imp 27048 89
imp 27049 89
all 27050
imp 27051 89
imp 27052 89
all 27053
imp 27054 89
imp 27055 89
all 27056
imp 27057 89
imp 27058 89
all 27059
imp 27060 89
imp 27061 89
all 27062
imp 27063 89
imp 26994 27064
imp 26989 27065
all 27066
all 27067
all 27068
all 27069
all 27070
all 27071
all 27072
* 566 2172
s 27074
= 670 27075
imp 27076 89
all 27077
imp 27078 89
* 1 27075
+ 27080 117
= 2179 27081
imp 27082 89
all 27083
imp 27084 89
imp 27085 89
imp 27079 27086
imp 27087 89
= 174 26486
imp 27089 89
all 27090
imp 27091 89
+ 26491 17
= 2196 27093
imp 27094 89
all 27095
imp 27096 89
imp 27097 89
imp 27092 27098
imp 27099 89
= 1265 2346
imp 27101 89
all 27102
imp 27103 89
imp 27104 89
imp 2345 27105
imp 27106 89
* 173 25571
s 27108
= 772 27109
imp 27110 89
all 27111
imp 27112 89
* 1 27109
+ 27114 695
= 25749 27115
imp 27116 89
all 27117
imp 27118 89
imp 27119 89
imp 27113 27120
imp 27121 89
= 567 26525
imp 27123 89
all 27124
imp 27125 89
+ 26530 132
= 24341 27127
imp 27128 89
all 27129
imp 27130 89
imp 27131 89
imp 27126 27132
imp 27133 89
= 24156 815
imp 27135 89
all 27136
imp 27137 89
imp 27138 89
imp 812 27139
imp 27140 89
* 6 25571
s 27142
= 823 27143
imp 27144 89
all 27145
imp 27146 89
* 1 27143
+ 27148 369
= 25749 27149
imp 27150 89
all 27151
imp 27152 89
imp 27153 89
imp 27147 27154
imp 27155 89
= 670 26564
imp 27157 89
all 27158
imp 27159 89
+ 26569 117
= 24341 27161
imp 27162 89
all 27163
imp 27164 89
imp 27165 89
imp 27160 27166
imp 27167 89
= 24156 863
imp 27169 89
all 27170
imp 27171 89
imp 27172 89
imp 861 27173
imp 27174 89
imp 27175 89
imp 27168 27176
imp 27177 89
imp 27178 89
imp 27156 27179
imp 27180 89
imp 27181 89
imp 27141 27182
imp 27183 89
imp 27184 89
imp 27134 27185
imp 27186 89
imp 27187 89
imp 27122 27188
imp 27189 89
imp 27190 89
imp 770 27191
imp 27192 89
imp 27193 89
imp 766 27194
imp 27195 89
imp 27196 89
all 27197
imp 27198 89
imp 27199 89
all 27200
imp 27201 89
imp 27202 89
all 27203
imp 27204 89
imp 761 27205
imp 760 27206
all 27207
all 27208
imp 27209 89
imp 759 27210
imp 27211 89
imp 27212 89
imp 750 27213
imp 27214 89
imp 27215 89
imp 25574 27216
imp 27217 89
imp 27218 89
imp 740 27219
imp 27220 89
imp 27107 27221
imp 27100 27222
imp 27088 27223
imp 2126 27224
all 27225
all 27226
all 27227
all 27228
imp 25574 2537
imp 27230 89
imp 27231 89
imp 740 27232
imp 27233 89
imp 2512 27234
imp 2500 27235
imp 2488 27236
imp 2317 27237
all 27238
all 27239
all 27240
all 27241
v n39
= 1 27243
imp 742 27244
imp 741 27245
imp 27246 1949
imp 27247 89
imp 27248 89
imp 740 27249
imp 27250 89
imp 1614 27251
imp 1599 27252
imp 1584 27253
imp 2605 27254
all 27255
all 27256
all 27257
all 27258
= 7 26859
imp 27260 89
all 27261
imp 27262 89
+ 26864 5
= 25571 27264
imp 27265 89
all 27266
imp 27267 89
imp 27268 89
imp 27263 27269
imp 27270 89
imp 27271 704
imp 2622 27272
all 27273
all 27274
imp 26755 2406
imp 2622 27276
all 27277
all 27278
= 2179 971
imp 27280 89
all 27281
imp 27282 89
imp 27283 89
imp 969 27284
imp 27285 89
imp 27286 330
imp 2622 27287
all 27288
all 27289
imp 27290 2700
imp 27291 89
imp 27292 89
imp 27279 27293
imp 27294 89
imp 27295 89
imp 27275 27296
imp 27297 89
imp 27298 89
imp 27259 27299
imp 27300 89
imp 27301 89
all 27302
imp 27303 89
imp 27304 89
all 27305
imp 27306 89
imp 27307 89
all 27308
imp 27309 89
imp 27310 89
all 27311
imp 27312 89
imp 27313 89
all 27314
imp 27315 89
imp 27316 89
all 27317
imp 27318 89
imp 27242 27319
imp 27229 27320
all 27321
all 27322
all 27323
all 27324
all 27325
all 27326
all 27327
all 27328
* 566 2179
s 27330
= 670 27331
imp 27332 89
all 27333
imp 27334 89
* 1 27331
+ 27336 117
= 24156 27337
imp 27338 89
all 27339
imp 27340 89
imp 27341 89
imp 27335 27342
imp 27343 89
= 174 26820
imp 27345 89
all 27346
imp 27347 89
+ 26825 17
= 2172 27349
imp 27350 89
all 27351
imp 27352 89
imp 27353 89
imp 27348 27354
imp 27355 89
* 173 25749
s 27357
= 772 27358
imp 27359 89
all 27360
imp 27361 89
* 1 27358
+ 27363 695
= 26083 27364
imp 27365 89
all 27366
imp 27367 89
imp 27368 89
imp 27362 27369
imp 27370 89
= 567 26859
imp 27372 89
all 27373
imp 27374 89
+ 26864 132
= 25571 27376
imp 27377 89
all 27378
imp 27379 89
imp 27380 89
imp 27375 27381
imp 27382 89
* 6 25749
s 27384
= 823 27385
imp 27386 89
all 27387
imp 27388 89
* 1 27385
+ 27390 369
= 26083 27391
imp 27392 89
all 27393
imp 27394 89
imp 27395 89
imp 27389 27396
imp 27397 89
= 670 26898
imp 27399 89
all 27400
imp 27401 89
+ 26903 117
= 25571 27403
imp 27404 89
all 27405
imp 27406 89
imp 27407 89
imp 27402 27408
imp 27409 89
imp 27410 871
imp 27411 89
imp 27412 89
imp 27398 27413
imp 27414 89
imp 27415 89
imp 822 27416
imp 27417 89
imp 27418 89
imp 27383 27419
imp 27420 89
imp 27421 89
imp 27371 27422
imp 27423 89
imp 27424 89
imp 770 27425
imp 27426 89
imp 27427 89
imp 766 27428
imp 27429 89
imp 27430 89
all 27431
imp 27432 89
imp 27433 89
all 27434
imp 27435 89
imp 27436 89
all 27437
imp 27438 89
imp 761 27439
imp 760 27440
all 27441
all 27442
imp 27443 89
imp 759 27444
imp 27445 89
imp 27446 89
imp 750 27447
imp 27448 89
imp 27449 89
imp 25752 27450
imp 27451 89
imp 27452 89
imp 740 27453
imp 27454 89
imp 2353 27455
imp 27356 27456
imp 27344 27457
imp 2126 27458
all 27459
all 27460
all 27461
all 27462
imp 25752 2537
imp 27464 89
imp 27465 89
imp 740 27466
imp 27467 89
imp 2512 27468
imp 2500 27469
imp 2488 27470
imp 2317 27471
all 27472
all 27473
all 27474
all 27475
v n40
= 1 27477
imp 742 27478
imp 741 27479
imp 27480 1949
imp 27481 89
imp 27482 89
imp 740 27483
imp 27484 89
imp 1614 27485
imp 1599 27486
imp 1584 27487
imp 2605 27488
all 27489
all 27490
all 27491
all 27492
= 7 27109
imp 27494 89
all 27495
imp 27496 89
+ 27114 5
= 25749 27498
imp 27499 89
all 27500
imp 27501 89
imp 27502 89
imp 27497 27503
imp 27504 89
imp 27505 704
imp 2622 27506
all 27507
all 27508
imp 27023 2406
imp 2622 27510
all 27511
all 27512
imp 27513 2703
imp 27514 89
imp 27515 89
imp 27509 27516
imp 27517 89
imp 27518 89
imp 27493 27519
imp 27520 89
imp 27521 89
all 27522
imp 27523 89
imp 27524 89
all 27525
imp 27526 89
imp 27527 89
all 27528
imp 27529 89
imp 27530 89
all 27531
imp 27532 89
imp 27533 89
all 27534
imp 27535 89
imp 27536 89
all 27537
imp 27538 89
imp 27476 27539
imp 27463 27540
all 27541
all 27542
all 27543
all 27544
all 27545
all 27546
all 27547
all 27548
all 27549
* 566 24156
s 27551
= 670 27552
imp 27553 89
all 27554
imp 27555 89
* 1 27552
+ 27557 117
= 24248 27558
imp 27559 89
all 27560
imp 27561 89
imp 27562 89
imp 27556 27563
imp 27564 89
= 2179 2334
imp 27566 89
all 27567
imp 27568 89
imp 27569 89
imp 2333 27570
imp 27571 89
* 173 26083
s 27573
= 772 27574
imp 27575 89
all 27576
imp 27577 89
* 1 27574
+ 27579 695
= 26401 27580
imp 27581 89
all 27582
imp 27583 89
imp 27584 89
imp 27578 27585
imp 27586 89
= 25749 799
imp 27588 89
all 27589
imp 27590 89
imp 27591 89
imp 796 27592
imp 27593 89
* 6 26083
s 27595
= 823 27596
imp 27597 89
all 27598
imp 27599 89
* 1 27596
+ 27601 369
= 26401 27602
imp 27603 89
all 27604
imp 27605 89
imp 27606 89
imp 27600 27607
imp 27608 89
= 25749 846
imp 27610 89
all 27611
imp 27612 89
imp 27613 89
imp 844 27614
imp 27615 89
imp 27616 871
imp 27617 89
imp 27618 89
imp 27609 27619
imp 27620 89
imp 27621 89
imp 822 27622
imp 27623 89
imp 27624 89
imp 27594 27625
imp 27626 89
imp 27627 89
imp 27587 27628
imp 27629 89
imp 27630 89
imp 770 27631
imp 27632 89
imp 27633 89
imp 766 27634
imp 27635 89
imp 27636 89
all 27637
imp 27638 89
imp 27639 89
all 27640
imp 27641 89
imp 27642 89
all 27643
imp 27644 89
imp 761 27645
imp 760 27646
all 27647
all 27648
imp 27649 89
imp 759 27650
imp 27651 89
imp 27652 89
imp 750 27653
imp 27654 89
imp 27655 89
imp 26086 27656
imp 27657 89
imp 27658 89
imp 740 27659
imp 27660 89
imp 2353 27661
imp 27572 27662
imp 27565 27663
imp 2126 27664
all 27665
all 27666
all 27667
all 27668
imp 26086 2537
imp 27670 89
imp 27671 89
imp 740 27672
imp 27673 89
imp 2512 27674
imp 2500 27675
imp 2488 27676
imp 2317 27677
all 27678
all 27679
all 27680
all 27681
v n41
= 1 27683
imp 742 27684
imp 741 27685
imp 27686 1949
imp 27687 89
imp 27688 89
imp 740 27689
imp 27690 89
imp 1614 27691
imp 1599 27692
imp 1584 27693
imp 2605 27694
all 27695
all 27696
all 27697
all 27698
= 7 27358
imp 27700 89
all 27701
imp 27702 89
+ 27363 5
= 26083 27704
imp 27705 89
all 27706
imp 27707 89
imp 27708 89
imp 27703 27709
imp 27710 89
imp 27711 704
imp 2622 27712
all 27713
all 27714
= 25571 932
imp 27716 89
all 27717
imp 27718 89
imp 27719 89
imp 930 27720
imp 27721 89
imp 27722 2406
imp 2622 27723
all 27724
all 27725
imp 27726 2703
imp 27727 89
imp 27728 89
imp 27715 27729
imp 27730 89
imp 27731 89
imp 27699 27732
imp 27733 89
imp 27734 89
all 27735
imp 27736 89
imp 27737 89
all 27738
imp 27739 89
imp 27740 89
all 27741
imp 27742 89
imp 27743 89
all 27744
imp 27745 89
imp 27746 89
all 27747
imp 27748 89
imp 27749 89
all 27750
imp 27751 89
imp 27682 27752
imp 27669 27753
all 27754
all 27755
all 27756
all 27757
all 27758
all 27759
all 27760
all 27761
all 27762
all 27763
* 566 24248
s 27765
= 670 27766
imp 27767 89
all 27768
imp 27769 89
* 1 27766
+ 27771 117
= 24341 27772
imp 27773 89
all 27774
imp 27775 89
imp 27776 89
imp 27770 27777
imp 27778 89
* 173 26401
s 27780
= 772 27781
imp 27782 89
all 27783
imp 27784 89
* 1 27781
+ 27786 695
= 26727 27787
imp 27788 89
all 27789
imp 27790 89
imp 27791 89
imp 27785 27792
imp 27793 89
* 6 26401
s 27795
= 823 27796
imp 27797 89
all 27798
imp 27799 89
* 1 27796
+ 27801 369
= 26727 27802
imp 27803 89
all 27804
imp 27805 89
imp 27806 89
imp 27800 27807
imp 27808 89
imp 27809 874
imp 27810 89
imp 27811 89
imp 822 27812
imp 27813 89
imp 27814 89
imp 806 27815
imp 27816 89
imp 27817 89
imp 27794 27818
imp 27819 89
imp 27820 89
imp 770 27821
imp 27822 89
imp 27823 89
imp 766 27824
imp 27825 89
imp 27826 89
all 27827
imp 27828 89
imp 27829 89
all 27830
imp 27831 89
imp 27832 89
all 27833
imp 27834 89
imp 761 27835
imp 760 27836
all 27837
all 27838
imp 27839 89
imp 759 27840
imp 27841 89
imp 27842 89
imp 750 27843
imp 27844 89
imp 27845 89
imp 26404 27846
imp 27847 89
imp 27848 89
imp 740 27849
imp 27850 89
imp 2353 27851
imp 2341 27852
imp 27779 27853
imp 2126 27854
all 27855
all 27856
all 27857
all 27858
imp 26404 2537
imp 27860 89
imp 27861 89
imp 740 27862
imp 27863 89
imp 2512 27864
imp 2500 27865
imp 2488 27866
imp 2317 27867
all 27868
all 27869
all 27870
all 27871
v n42
= 1 27873
imp 742 27874
imp 741 27875
imp 27876 1949
imp 27877 89
imp 27878 89
imp 740 27879
imp 27880 89
imp 1614 27881
imp 1599 27882
imp 1584 27883
imp 2605 27884
all 27885
all 27886
all 27887
all 27888
= 7 27574
imp 27890 89
all 27891
imp 27892 89
+ 27579 5
= 26401 27894
imp 27895 89
all 27896
imp 27897 89
imp 27898 89
imp 27893 27899
imp 27900 89
imp 27901 704
imp 2622 27902
all 27903
all 27904
imp 27905 2706
imp 27906 89
imp 27907 89
imp 27889 27908
imp 27909 89
imp 27910 89
all 27911
imp 27912 89
imp 27913 89
all 27914
imp 27915 89
imp 27916 89
all 27917
imp 27918 89
imp 27919 89
all 27920
imp 27921 89
imp 27922 89
all 27923
imp 27924 89
imp 27925 89
all 27926
imp 27927 89
imp 27872 27928
imp 27859 27929
all 27930
all 27931
all 27932
all 27933
all 27934
all 27935
all 27936
all 27937
all 27938
all 27939
all 27940
= 25571 2322
imp 27942 89
all 27943
imp 27944 89
imp 27945 89
imp 2321 27946
imp 27947 89
= 26995 782
imp 27949 89
all 27950
imp 27951 89
imp 27952 89
imp 779 27953
imp 27954 89
= 26995 831
imp 27956 89
all 27957
imp 27958 89
imp 27959 89
imp 829 27960
imp 27961 89
imp 27962 874
imp 27963 89
imp 27964 89
imp 822 27965
imp 27966 89
imp 27967 89
imp 806 27968
imp 27969 89
imp 27970 89
imp 27955 27971
imp 27972 89
imp 27973 89
imp 770 27974
imp 27975 89
imp 27976 89
imp 766 27977
imp 27978 89
imp 27979 89
all 27980
imp 27981 89
imp 27982 89
all 27983
imp 27984 89
imp 27985 89
all 27986
imp 27987 89
imp 761 27988
imp 760 27989
all 27990
all 27991
imp 27992 89
imp 759 27993
imp 27994 89
imp 27995 89
imp 750 27996
imp 27997 89
imp 27998 89
imp 26730 27999
imp 28000 89
imp 28001 89
imp 740 28002
imp 28003 89
imp 2353 28004
imp 2341 28005
imp 27948 28006
imp 2126 28007
all 28008
all 28009
all 28010
all 28011
imp 26730 2537
imp 28013 89
imp 28014 89
imp 740 28015
imp 28016 89
imp 2512 28017
imp 2500 28018
imp 2488 28019
imp 2317 28020
all 28021
all 28022
all 28023
all 28024
v n43
= 1 28026
imp 742 28027
imp 741 28028
imp 28029 1949
imp 28030 89
imp 28031 89
imp 740 28032
imp 28033 89
imp 1614 28034
imp 1599 28035
imp 1584 28036
imp 2605 28037
all 28038
all 28039
all 28040
all 28041
= 26727 2378
imp 28043 89
all 28044
imp 28045 89
imp 28046 89
imp 2376 28047
imp 28048 89
imp 28049 704
imp 2622 28050
all 28051
all 28052
imp 28053 2706
imp 28054 89
imp 28055 89
imp 28042 28056
imp 28057 89
imp 28058 89
all 28059
imp 28060 89
imp 28061 89
all 28062
imp 28063 89
imp 28064 89
all 28065
imp 28066 89
imp 28067 89
all 28068
imp 28069 89
imp 28070 89
all 28071
imp 28072 89
imp 28073 89
all 28074
imp 28075 89
imp 28025 28076
imp 28012 28077
all 28078
all 28079
all 28080
all 28081
all 28082
all 28083
all 28084
all 28085
all 28086
all 28087
all 28088
all 28089
imp 26998 911
imp 28091 89
imp 28092 89
imp 740 28093
imp 28094 89
imp 2353 28095
imp 2341 28096
imp 2329 28097
imp 2126 28098
all 28099
all 28100
all 28101
all 28102
imp 26998 2537
imp 28104 89
imp 28105 89
imp 740 28106
imp 28107 89
imp 2512 28108
imp 2500 28109
imp 2488 28110
imp 2317 28111
all 28112
all 28113
all 28114
all 28115
v n44
= 1 28117
imp 742 28118
imp 741 28119
imp 28120 1949
imp 28121 89
imp 28122 89
imp 740 28123
imp 28124 89
imp 1614 28125
imp 1599 28126
imp 1584 28127
imp 2605 28128
all 28129
all 28130
all 28131
all 28132
imp 28133 2709
imp 28134 89
imp 28135 89
all 28136
imp 28137 89
imp 28138 89
all 28139
imp 28140 89
imp 28141 89
all 28142
imp 28143 89
imp 28144 89
all 28145
imp 28146 89
imp 28147 89
all 28148
imp 28149 89
imp 28150 89
all 28151
imp 28152 89
imp 28116 28153
imp 28103 28154
all 28155
all 28156
all 28157
all 28158
all 28159
all 28160
all 28161
all 28162
all 28163
all 28164
all 28165
all 28166
all 28167
spec 2745 790 4973
spec 28168 1000 28169
spec 28090 949 28170
spec 27941 942 28171
spec 27764 986 28172
spec 27550 979 28173
spec 27329 1023 28174
spec 27073 524 28175
spec 26818 517 28176
spec 26484 369 28177
spec 26179 132 28178
spec 25837 117 28179
spec 25682 17 28180
spec 25324 762 28181
spec 25061 5 28182
mp 24590 28183 4973
mp 20076 28184 4973
imp 2126 27237
all 28186
all 28187
all 28188
all 28189
s 2179
s 28191
+ 28192 1
= 28193 2973
imp 28194 89
all 28195
imp 28196 89
+ 2978 28191
= 695 28198
imp 28199 89
all 28200
imp 28201 89
imp 28202 89
imp 28197 28203
imp 28204 89
= 24360 2988
imp 28206 89
all 28207
imp 28208 89
+ 2993 24358
= 517 28210
imp 28211 89
all 28212
imp 28213 89
imp 28214 89
imp 28209 28215
imp 28216 89
+ 24173 1
= 28218 3005
imp 28219 89
all 28220
imp 28221 89
+ 3010 2189
= 132 28223
imp 28224 89
all 28225
imp 28226 89
imp 28227 89
imp 28222 28228
imp 28229 89
imp 28230 89
imp 28217 28231
imp 28232 89
imp 28233 89
imp 28205 28234
imp 28235 89
imp 28236 89
imp 384 28237
imp 28238 89
imp 28239 89
imp 28190 28240
imp 28241 89
imp 28242 89
all 28243
imp 28244 89
imp 28245 89
all 28246
imp 28247 89
imp 28248 89
all 28249
imp 28250 89
imp 28251 89
all 28252
imp 28253 89
imp 28254 89
all 28255
imp 28256 89
imp 28257 89
all 28258
imp 28259 89
imp 28260 89
all 28261
imp 28262 89
imp 28263 89
all 28264
imp 28265 89
imp 2126 27471
all 28267
all 28268
all 28269
all 28270
s 24156
s 28272
+ 28273 1
= 28274 2973
imp 28275 89
all 28276
imp 28277 89
+ 2978 28272
= 695 28279
imp 28280 89
all 28281
imp 28282 89
imp 28283 89
imp 28278 28284
imp 28285 89
= 28193 2988
imp 28287 89
all 28288
imp 28289 89
+ 2993 28191
= 517 28291
imp 28292 89
all 28293
imp 28294 89
imp 28295 89
imp 28290 28296
imp 28297 89
+ 24265 1
= 28299 3005
imp 28300 89
all 28301
imp 28302 89
+ 3010 2196
= 132 28304
imp 28305 89
all 28306
imp 28307 89
imp 28308 89
imp 28303 28309
imp 28310 89
imp 28311 89
imp 28298 28312
imp 28313 89
imp 28314 89
imp 28286 28315
imp 28316 89
imp 28317 89
imp 384 28318
imp 28319 89
imp 28320 89
imp 28271 28321
imp 28322 89
imp 28323 89
all 28324
imp 28325 89
imp 28326 89
all 28327
imp 28328 89
imp 28329 89
all 28330
imp 28331 89
imp 28332 89
all 28333
imp 28334 89
imp 28335 89
all 28336
imp 28337 89
imp 28338 89
all 28339
imp 28340 89
imp 28341 89
all 28342
imp 28343 89
imp 28344 89
all 28345
imp 28346 89
imp 2126 27677
all 28348
all 28349
all 28350
all 28351
s 24248
s 28353
+ 28354 1
= 28355 2973
imp 28356 89
all 28357
imp 28358 89
+ 2978 28353
= 695 28360
imp 28361 89
all 28362
imp 28363 89
imp 28364 89
imp 28359 28365
imp 28366 89
= 28274 2988
imp 28368 89
all 28369
imp 28370 89
+ 2993 28272
= 517 28372
imp 28373 89
all 28374
imp 28375 89
imp 28376 89
imp 28371 28377
imp 28378 89
+ 24358 1
= 28380 3005
imp 28381 89
all 28382
imp 28383 89
+ 3010 2172
= 132 28385
imp 28386 89
all 28387
imp 28388 89
imp 28389 89
imp 28384 28390
imp 28391 89
imp 28392 89
imp 28379 28393
imp 28394 89
imp 28395 89
imp 28367 28396
imp 28397 89
imp 28398 89
imp 384 28399
imp 28400 89
imp 28401 89
imp 28352 28402
imp 28403 89
imp 28404 89
all 28405
imp 28406 89
imp 28407 89
all 28408
imp 28409 89
imp 28410 89
all 28411
imp 28412 89
imp 28413 89
all 28414
imp 28415 89
imp 28416 89
all 28417
imp 28418 89
imp 28419 89
all 28420
imp 28421 89
imp 28422 89
all 28423
imp 28424 89
imp 28425 89
all 28426
imp 28427 89
imp 2126 27867
all 28429
all 28430
all 28431
all 28432
s 24341
s 28434
+ 28435 1
= 28436 2973
imp 28437 89
all 28438
imp 28439 89
+ 2978 28434
= 695 28441
imp 28442 89
all 28443
imp 28444 89
imp 28445 89
imp 28440 28446
imp 28447 89
= 28355 2988
imp 28449 89
all 28450
imp 28451 89
+ 2993 28353
= 517 28453
imp 28454 89
all 28455
imp 28456 89
imp 28457 89
imp 28452 28458
imp 28459 89
+ 28191 1
= 28461 3005
imp 28462 89
all 28463
imp 28464 89
+ 3010 2179
= 132 28466
imp 28467 89
all 28468
imp 28469 89
imp 28470 89
imp 28465 28471
imp 28472 89
imp 28473 89
imp 28460 28474
imp 28475 89
imp 28476 89
imp 28448 28477
imp 28478 89
imp 28479 89
imp 384 28480
imp 28481 89
imp 28482 89
imp 28433 28483
imp 28484 89
imp 28485 89
all 28486
imp 28487 89
imp 28488 89
all 28489
imp 28490 89
imp 28491 89
all 28492
imp 28493 89
imp 28494 89
all 28495
imp 28496 89
imp 28497 89
all 28498
imp 28499 89
imp 28500 89
all 28501
imp 28502 89
imp 28503 89
all 28504
imp 28505 89
imp 28506 89
all 28507
imp 28508 89
imp 2126 28020
all 28510
all 28511
all 28512
all 28513
s 25571
s 28515
+ 28516 1
= 28517 2973
imp 28518 89
all 28519
imp 28520 89
+ 2978 28515
= 695 28522
imp 28523 89
all 28524
imp 28525 89
imp 28526 89
imp 28521 28527
imp 28528 89
= 28436 2988
imp 28530 89
all 28531
imp 28532 89
+ 2993 28434
= 517 28534
imp 28535 89
all 28536
imp 28537 89
imp 28538 89
imp 28533 28539
imp 28540 89
+ 28272 1
= 28542 3005
imp 28543 89
all 28544
imp 28545 89
+ 3010 24156
= 132 28547
imp 28548 89
all 28549
imp 28550 89
imp 28551 89
imp 28546 28552
imp 28553 89
imp 28554 89
imp 28541 28555
imp 28556 89
imp 28557 89
imp 28529 28558
imp 28559 89
imp 28560 89
imp 384 28561
imp 28562 89
imp 28563 89
imp 28514 28564
imp 28565 89
imp 28566 89
all 28567
imp 28568 89
imp 28569 89
all 28570
imp 28571 89
imp 28572 89
all 28573
imp 28574 89
imp 28575 89
all 28576
imp 28577 89
imp 28578 89
all 28579
imp 28580 89
imp 28581 89
all 28582
imp 28583 89
imp 28584 89
all 28585
imp 28586 89
imp 28587 89
all 28588
imp 28589 89
imp 2126 28111
all 28591
all 28592
all 28593
all 28594
s 25749
s 28596
+ 28597 1
= 28598 2973
imp 28599 89
all 28600
imp 28601 89
+ 2978 28596
= 695 28603
imp 28604 89
all 28605
imp 28606 89
imp 28607 89
imp 28602 28608
imp 28609 89
= 28517 2988
imp 28611 89
all 28612
imp 28613 89
+ 2993 28515
= 517 28615
imp 28616 89
all 28617
imp 28618 89
imp 28619 89
imp 28614 28620
imp 28621 89
+ 28353 1
= 28623 3005
imp 28624 89
all 28625
imp 28626 89
+ 3010 24248
= 132 28628
imp 28629 89
all 28630
imp 28631 89
imp 28632 89
imp 28627 28633
imp 28634 89
imp 28635 89
imp 28622 28636
imp 28637 89
imp 28638 89
imp 28610 28639
imp 28640 89
imp 28641 89
imp 384 28642
imp 28643 89
imp 28644 89
imp 28595 28645
imp 28646 89
imp 28647 89
all 28648
imp 28649 89
imp 28650 89
all 28651
imp 28652 89
imp 28653 89
all 28654
imp 28655 89
imp 28656 89
all 28657
imp 28658 89
imp 28659 89
all 28660
imp 28661 89
imp 28662 89
all 28663
imp 28664 89
imp 28665 89
all 28666
imp 28667 89
imp 28668 89
all 28669
imp 28670 89
+ 2189 743
s 28672
= 567 28673
imp 28674 89
all 28675
imp 28676 89
imp 28677 26412
all 28678
all 28679
all 28680
all 28681
+ 773 949
s 28683
* 28684 369
s 28685
= 28436 28686
imp 28687 89
all 28688
imp 28689 89
* 1 28686
+ 28691 28434
= 517 28692
imp 28693 89
all 28694
imp 28695 89
imp 28696 89
imp 28690 28697
imp 28698 89
* 28684 117
s 28700
= 28355 28701
imp 28702 89
all 28703
imp 28704 89
* 1 28701
+ 28706 28353
= 132 28707
imp 28708 89
all 28709
imp 28710 89
imp 28711 89
imp 28705 28712
imp 28713 89
* 28684 5
s 28715
= 28461 28716
imp 28717 89
all 28718
imp 28719 89
* 1 28716
+ 28721 2179
= 17 28722
imp 28723 89
all 28724
imp 28725 89
imp 28726 89
imp 28720 28727
imp 28728 89
imp 28729 89
imp 28714 28730
imp 28731 89
imp 28732 89
imp 28699 28733
imp 28734 89
imp 28735 89
imp 28682 28736
imp 28737 89
imp 28738 89
all 28739
imp 28740 89
imp 28741 89
all 28742
imp 28743 89
imp 28744 89
all 28745
imp 28746 89
imp 28747 89
all 28748
imp 28749 89
imp 28750 89
all 28751
imp 28752 89
imp 28753 89
all 28754
= 24081 0
= 773 24004
imp 28756 28757
= 24081 51
= 24003 0
= 773 2189
imp 28760 28761
imp 28759 28762
= 24081 747
= 773 0
imp 28760 28765
imp 28764 28766
= 752 24173
imp 28768 89
all 28769
imp 28770 89
= 773 51
imp 28760 28772
imp 28771 28773
= 24265 6
= 24173 198
+ 797 942
= 174 28777
imp 28778 89
all 28779
imp 28780 89
= 7 28777
imp 28782 89
all 28783
imp 28784 89
= 28355 1856
imp 28786 89
all 28787
imp 28788 89
+ 1861 28353
= 979 28790
imp 28791 89
all 28792
imp 28793 89
imp 28794 89
imp 28789 28795
imp 28796 89
= 567 3915
imp 28798 89
all 28799
imp 28800 89
+ 3920 132
= 762 28802
imp 28803 89
all 28804
imp 28805 89
imp 28806 89
imp 28801 28807
imp 28808 89
= 28380 20333
imp 28810 89
all 28811
imp 28812 89
+ 20338 2172
= 524 28814
imp 28815 89
all 28816
imp 28817 89
imp 28818 89
imp 28813 28819
imp 28820 89
imp 28821 89
imp 20331 28822
imp 28823 89
imp 28824 89
imp 22508 28825
imp 28826 89
imp 28827 89
imp 20307 28828
imp 28829 89
imp 28830 89
imp 28809 28831
imp 28832 89
imp 28833 89
imp 28797 28834
imp 28835 89
imp 28836 89
imp 28785 28837
imp 28838 89
imp 28839 89
imp 28781 28840
imp 28841 89
imp 28842 89
all 28843
imp 28844 89
imp 28845 89
all 28846
imp 28847 89
imp 28848 89
all 28849
imp 28850 89
imp 28776 28851
imp 28775 28852
all 28853
all 28854
imp 28855 89
imp 28774 28856
imp 28857 89
imp 28858 89
imp 28767 28859
imp 28860 89
imp 28861 89
imp 28763 28862
imp 28863 89
imp 28864 89
imp 28758 28865
imp 28866 89
= 567 28777
imp 28868 89
all 28869
imp 28870 89
imp 24251 17311
imp 28872 89
imp 28873 89
imp 740 28874
imp 28875 89
imp 16256 28876
imp 17195 28877
imp 17183 28878
imp 28871 28879
all 28880
all 28881
all 28882
all 28883
= 24173 0
= 1 24082
imp 28885 28886
= 24173 51
imp 28756 20764
imp 28888 28889
= 24173 747
imp 28756 196
imp 28891 28892
= 752 24265
imp 28894 89
all 28895
imp 28896 89
imp 28756 757
imp 28897 28898
= 24358 6
= 24265 198
= 174 28683
imp 28902 89
all 28903
imp 28904 89
= 7 28683
imp 28906 89
all 28907
imp 28908 89
= 28436 1514
imp 28910 89
all 28911
imp 28912 89
+ 1519 28434
= 986 28914
imp 28915 89
all 28916
imp 28917 89
imp 28918 89
imp 28913 28919
imp 28920 89
= 823 17008
imp 28922 89
all 28923
imp 28924 89
+ 17013 369
= 986 28926
imp 28927 89
all 28928
imp 28929 89
imp 28930 89
imp 28925 28931
imp 28932 89
= 855 2973
imp 28934 89
all 28935
imp 28936 89
+ 2978 517
= 695 28938
imp 28939 89
all 28940
imp 28941 89
imp 28942 89
imp 28937 28943
imp 28944 89
imp 28945 89
imp 20437 28946
imp 28947 89
imp 28948 89
imp 28933 28949
imp 28950 89
imp 28951 89
imp 20413 28952
imp 28953 89
imp 28954 89
imp 20401 28955
imp 28956 89
imp 28957 89
imp 28921 28958
imp 28959 89
imp 28960 89
imp 28909 28961
imp 28962 89
imp 28963 89
imp 28905 28964
imp 28965 89
imp 28966 89
all 28967
imp 28968 89
imp 28969 89
all 28970
imp 28971 89
imp 28972 89
all 28973
imp 28974 89
imp 28901 28975
imp 28900 28976
all 28977
all 28978
imp 28979 89
imp 28899 28980
imp 28981 89
imp 28982 89
imp 28893 28983
imp 28984 89
imp 28985 89
imp 28890 28986
imp 28987 89
imp 28988 89
imp 28887 28989
imp 28990 89
+ 2196 813
s 28992
= 567 28993
imp 28994 89
all 28995
imp 28996 89
imp 28997 26738
all 28998
all 28999
all 29000
all 29001
+ 780 1000
s 29003
* 29004 369
s 29005
= 28517 29006
imp 29007 89
all 29008
imp 29009 89
* 1 29006
+ 29011 28515
= 517 29012
imp 29013 89
all 29014
imp 29015 89
imp 29016 89
imp 29010 29017
imp 29018 89
* 29004 117
s 29020
= 28436 29021
imp 29022 89
all 29023
imp 29024 89
* 1 29021
+ 29026 28434
= 132 29027
imp 29028 89
all 29029
imp 29030 89
imp 29031 89
imp 29025 29032
imp 29033 89
* 29004 5
s 29035
= 2007 29036
imp 29037 89
all 29038
imp 29039 89
* 1 29036
+ 29041 524
= 17 29042
imp 29043 89
all 29044
imp 29045 89
imp 29046 89
imp 29040 29047
imp 29048 89
imp 29049 89
imp 29034 29050
imp 29051 89
imp 29052 89
imp 29019 29053
imp 29054 89
imp 29055 89
imp 29002 29056
imp 29057 89
imp 29058 89
all 29059
imp 29060 89
imp 29061 89
all 29062
imp 29063 89
imp 29064 89
all 29065
imp 29066 89
imp 29067 89
all 29068
imp 29069 89
imp 29070 89
all 29071
imp 29072 89
imp 29073 89
all 29074
imp 29075 89
imp 28991 29076
imp 28884 29077
= 567 28683
imp 29079 89
all 29080
imp 29081 89
imp 29082 24352
all 29083
all 29084
all 29085
all 29086
= 24265 0
imp 29088 739
= 24265 51
imp 29090 23988
= 24265 747
imp 29092 749
= 752 24358
imp 29094 89
all 29095
imp 29096 89
imp 29097 758
= 28191 6
= 174 29003
imp 29100 89
all 29101
imp 29102 89
= 7 29003
imp 29104 89
all 29105
imp 29106 89
= 28517 1077
imp 29108 89
all 29109
imp 29110 89
+ 1082 28515
= 942 29112
imp 29113 89
all 29114
imp 29115 89
imp 29116 89
imp 29111 29117
imp 29118 89
= 855 16643
imp 29120 89
all 29121
imp 29122 89
+ 16648 517
= 762 29124
imp 29125 89
all 29126
imp 29127 89
imp 29128 89
imp 29123 29129
imp 29130 89
imp 29131 89
imp 16641 29132
imp 29133 89
imp 29134 89
imp 16629 29135
imp 29136 89
imp 29137 89
imp 16617 29138
imp 29139 89
imp 29140 89
imp 16605 29141
imp 29142 89
imp 29143 89
imp 29119 29144
imp 29145 89
imp 29146 89
imp 29107 29147
imp 29148 89
imp 29149 89
imp 29103 29150
imp 29151 89
imp 29152 89
all 29153
imp 29154 89
imp 29155 89
all 29156
imp 29157 89
imp 29158 89
all 29159
imp 29160 89
imp 761 29161
imp 29099 29162
all 29163
all 29164
imp 29165 89
imp 29098 29166
imp 29167 89
imp 29168 89
imp 29093 29169
imp 29170 89
imp 29171 89
imp 29091 29172
imp 29173 89
imp 29174 89
imp 29089 29175
imp 29176 89
+ 2172 790
s 29178
= 567 29179
imp 29180 89
all 29181
imp 29182 89
imp 29183 27006
all 29184
all 29185
all 29186
all 29187
+ 1258 1007
s 29189
* 29190 369
s 29191
= 28598 29192
imp 29193 89
all 29194
imp 29195 89
* 1 29192
+ 29197 28596
= 517 29198
imp 29199 89
all 29200
imp 29201 89
imp 29202 89
imp 29196 29203
imp 29204 89
* 29190 117
s 29206
= 772 29207
imp 29208 89
all 29209
imp 29210 89
* 1 29207
+ 29212 695
= 132 29213
imp 29214 89
all 29215
imp 29216 89
imp 29217 89
imp 29211 29218
imp 29219 89
* 29190 5
s 29221
= 2007 29222
imp 29223 89
all 29224
imp 29225 89
* 1 29222
+ 29227 524
= 17 29228
imp 29229 89
all 29230
imp 29231 89
imp 29232 89
imp 29226 29233
imp 29234 89
imp 29235 89
imp 29220 29236
imp 29237 89
imp 29238 89
imp 29205 29239
imp 29240 89
imp 29241 89
imp 29188 29242
imp 29243 89
imp 29244 89
all 29245
imp 29246 89
imp 29247 89
all 29248
imp 29249 89
imp 29250 89
all 29251
imp 29252 89
imp 29253 89
all 29254
imp 29255 89
imp 29256 89
all 29257
imp 29258 89
imp 29259 89
all 29260
imp 29261 89
imp 29177 29262
imp 29087 29263
all 29264
= 567 29003
imp 29266 89
all 29267
imp 29268 89
imp 25574 24857
imp 29270 89
imp 29271 89
imp 740 29272
imp 29273 89
imp 16204 29274
imp 24744 29275
imp 24732 29276
imp 29269 29277
all 29278
all 29279
all 29280
all 29281
= 174 29189
imp 29283 89
all 29284
imp 29285 89
= 7 29189
imp 29287 89
all 29288
imp 29289 89
= 772 1552
imp 29291 89
all 29292
imp 29293 89
+ 1557 695
= 949 29295
imp 29296 89
all 29297
imp 29298 89
imp 29299 89
imp 29294 29300
imp 29301 89
imp 29302 17049
imp 29303 89
imp 29304 89
imp 29290 29305
imp 29306 89
imp 29307 89
imp 29286 29308
imp 29309 89
imp 29310 89
all 29311
imp 29312 89
imp 29313 89
all 29314
imp 29315 89
imp 29316 89
all 29317
imp 29318 89
imp 761 29319
imp 760 29320
all 29321
all 29322
imp 29323 89
imp 759 29324
imp 29325 89
imp 29326 89
imp 750 29327
imp 29328 89
imp 29329 89
imp 24067 29330
imp 29331 89
imp 29332 89
imp 740 29333
imp 29334 89
+ 2179 797
s 29336
= 567 29337
imp 29338 89
all 29339
imp 29340 89
imp 29341 27254
all 29342
all 29343
all 29344
all 29345
+ 1265 963
s 29347
* 29348 369
s 29349
= 1974 29350
imp 29351 89
all 29352
imp 29353 89
* 1 29350
+ 29355 762
= 517 29356
imp 29357 89
all 29358
imp 29359 89
imp 29360 89
imp 29354 29361
imp 29362 89
* 29348 117
s 29364
= 772 29365
imp 29366 89
all 29367
imp 29368 89
* 1 29365
+ 29370 695
= 132 29371
imp 29372 89
all 29373
imp 29374 89
imp 29375 89
imp 29369 29376
imp 29377 89
* 29348 5
s 29379
= 2007 29380
imp 29381 89
all 29382
imp 29383 89
* 1 29380
+ 29385 524
= 17 29386
imp 29387 89
all 29388
imp 29389 89
imp 29390 89
imp 29384 29391
imp 29392 89
imp 29393 89
imp 29378 29394
imp 29395 89
imp 29396 89
imp 29363 29397
imp 29398 89
imp 29399 89
imp 29346 29400
imp 29401 89
imp 29402 89
all 29403
imp 29404 89
imp 29405 89
all 29406
imp 29407 89
imp 29408 89
all 29409
imp 29410 89
imp 29411 89
all 29412
imp 29413 89
imp 29414 89
all 29415
imp 29416 89
imp 29417 89
all 29418
imp 29419 89
imp 29335 29420
imp 29282 29421
all 29422
all 29423
imp 25752 1773
imp 29425 89
imp 29426 89
imp 740 29427
imp 29428 89
imp 1660 29429
imp 1648 29430
imp 1633 29431
imp 1209 29432
all 29433
all 29434
all 29435
all 29436
imp 1959 27488
all 29438
all 29439
all 29440
all 29441
imp 29442 2029
imp 29443 89
imp 29444 89
all 29445
imp 29446 89
imp 29447 89
all 29448
imp 29449 89
imp 29450 89
all 29451
imp 29452 89
imp 29453 89
all 29454
imp 29455 89
imp 29456 89
all 29457
imp 29458 89
imp 29459 89
all 29460
imp 29461 89
imp 24443 29462
imp 29437 29463
all 29464
all 29465
all 29466
+ 1000 524
= 979 1653
imp 29469 89
all 29470
imp 29471 89
imp 29472 89
imp 1652 29473
imp 29474 89
= 1007 1689
imp 29476 89
all 29477
imp 29478 89
imp 29479 89
imp 1688 29480
imp 29481 89
= 1007 1725
imp 29483 89
all 29484
imp 29485 89
imp 29486 89
imp 1724 29487
imp 29488 89
imp 29489 89
imp 22128 29490
imp 29491 89
imp 29492 89
imp 22116 29493
imp 29494 89
imp 29495 89
imp 29482 29496
imp 29497 89
imp 29498 89
imp 22092 29499
imp 29500 89
imp 29501 89
imp 22080 29502
imp 29503 89
imp 29504 89
imp 770 29505
imp 29506 89
imp 29507 89
imp 766 29508
imp 29509 89
imp 29510 89
all 29511
imp 29512 89
imp 29513 89
all 29514
imp 29515 89
imp 29516 89
all 29517
imp 29518 89
imp 761 29519
imp 760 29520
all 29521
all 29522
imp 29523 89
imp 759 29524
imp 29525 89
imp 29526 89
imp 750 29527
imp 29528 89
imp 29529 89
imp 26086 29530
imp 29531 89
imp 29532 89
imp 740 29533
imp 29534 89
imp 29475 29535
imp 22056 29536
imp 22044 29537
imp 1209 29538
all 29539
all 29540
all 29541
all 29542
= 986 1862
imp 29544 89
all 29545
imp 29546 89
imp 29547 89
imp 1860 29548
imp 29549 89
= 986 1901
imp 29551 89
all 29552
imp 29553 89
imp 29554 89
imp 1899 29555
imp 29556 89
imp 29557 89
imp 17258 29558
imp 29559 89
imp 29560 89
imp 17246 29561
imp 29562 89
imp 29563 89
imp 29550 29564
imp 29565 89
imp 29566 89
imp 17219 29567
imp 29568 89
imp 29569 89
imp 17207 29570
imp 29571 89
imp 29572 89
imp 770 29573
imp 29574 89
imp 29575 89
imp 766 29576
imp 29577 89
imp 29578 89
all 29579
imp 29580 89
imp 29581 89
all 29582
imp 29583 89
imp 29584 89
all 29585
imp 29586 89
imp 761 29587
imp 760 29588
all 29589
all 29590
imp 29591 89
imp 759 29592
imp 29593 89
imp 29594 89
imp 750 29595
imp 29596 89
imp 29597 89
imp 24251 29598
imp 29599 89
imp 29600 89
imp 740 29601
imp 29602 89
imp 1959 27694
all 29604
all 29605
all 29606
all 29607
imp 29608 2029
imp 29609 89
imp 29610 89
all 29611
imp 29612 89
imp 29613 89
all 29614
imp 29615 89
imp 29616 89
all 29617
imp 29618 89
imp 29619 89
all 29620
imp 29621 89
imp 29622 89
all 29623
imp 29624 89
imp 29625 89
all 29626
imp 29627 89
imp 29603 29628
imp 29543 29629
all 29630
all 29631
all 29632
all 29633
imp 1454 1733
imp 29635 89
imp 29636 89
imp 1442 29637
imp 29638 89
imp 29639 89
imp 1696 29640
imp 29641 89
imp 29642 89
imp 1418 29643
imp 29644 89
imp 29645 89
imp 1406 29646
imp 29647 89
imp 29648 89
imp 770 29649
imp 29650 89
imp 29651 89
imp 766 29652
imp 29653 89
imp 29654 89
all 29655
imp 29656 89
imp 29657 89
all 29658
imp 29659 89
imp 29660 89
all 29661
imp 29662 89
imp 761 29663
imp 760 29664
all 29665
all 29666
imp 29667 89
imp 759 29668
imp 29669 89
imp 29670 89
imp 750 29671
imp 29672 89
imp 29673 89
imp 26404 29674
imp 29675 89
imp 29676 89
imp 740 29677
imp 29678 89
imp 1660 29679
imp 21951 29680
imp 21939 29681
imp 1209 29682
all 29683
all 29684
all 29685
all 29686
imp 1120 1909
imp 29688 89
imp 29689 89
imp 1105 29690
imp 29691 89
imp 29692 89
imp 1869 29693
imp 29694 89
imp 29695 89
imp 1075 29696
imp 29697 89
imp 29698 89
imp 1060 29699
imp 29700 89
imp 29701 89
imp 770 29702
imp 29703 89
imp 29704 89
imp 766 29705
imp 29706 89
imp 29707 89
all 29708
imp 29709 89
imp 29710 89
all 29711
imp 29712 89
imp 29713 89
all 29714
imp 29715 89
imp 761 29716
imp 760 29717
all 29718
all 29719
imp 29720 89
imp 759 29721
imp 29722 89
imp 29723 89
imp 750 29724
imp 29725 89
imp 29726 89
imp 24344 29727
imp 29728 89
imp 29729 89
imp 740 29730
imp 29731 89
imp 1959 27884
all 29733
all 29734
all 29735
all 29736
imp 29737 2029
imp 29738 89
imp 29739 89
all 29740
imp 29741 89
imp 29742 89
all 29743
imp 29744 89
imp 29745 89
all 29746
imp 29747 89
imp 29748 89
all 29749
imp 29750 89
imp 29751 89
all 29752
imp 29753 89
imp 29754 89
all 29755
imp 29756 89
imp 29732 29757
imp 29687 29758
all 29759
all 29760
all 29761
all 29762
all 29763
= 1000 1641
imp 29765 89
all 29766
imp 29767 89
imp 29768 89
imp 1639 29769
imp 29770 89
= 790 1677
imp 29772 89
all 29773
imp 29774 89
imp 29775 89
imp 1676 29776
imp 29777 89
= 790 1713
imp 29779 89
all 29780
imp 29781 89
imp 29782 89
imp 1712 29783
imp 29784 89
imp 29785 1733
imp 29786 89
imp 29787 89
imp 21784 29788
imp 29789 89
imp 29790 89
imp 1696 29791
imp 29792 89
imp 29793 89
imp 29778 29794
imp 29795 89
imp 29796 89
imp 21748 29797
imp 29798 89
imp 29799 89
imp 770 29800
imp 29801 89
imp 29802 89
imp 766 29803
imp 29804 89
imp 29805 89
all 29806
imp 29807 89
imp 29808 89
all 29809
imp 29810 89
imp 29811 89
all 29812
imp 29813 89
imp 761 29814
imp 760 29815
all 29816
all 29817
imp 29818 89
imp 759 29819
imp 29820 89
imp 29821 89
imp 750 29822
imp 29823 89
imp 29824 89
imp 26730 29825
imp 29826 89
imp 29827 89
imp 740 29828
imp 29829 89
imp 1660 29830
imp 29771 29831
imp 21706 29832
imp 1209 29833
all 29834
all 29835
all 29836
all 29837
= 1007 1847
imp 29839 89
all 29840
imp 29841 89
imp 29842 89
imp 1846 29843
imp 29844 89
= 1007 1886
imp 29846 89
all 29847
imp 29848 89
imp 29849 89
imp 1885 29850
imp 29851 89
imp 29852 1909
imp 29853 89
imp 29854 89
imp 24792 29855
imp 29856 89
imp 29857 89
imp 1869 29858
imp 29859 89
imp 29860 89
imp 29845 29861
imp 29862 89
imp 29863 89
imp 24756 29864
imp 29865 89
imp 29866 89
imp 770 29867
imp 29868 89
imp 29869 89
imp 766 29870
imp 29871 89
imp 29872 89
all 29873
imp 29874 89
imp 29875 89
all 29876
imp 29877 89
imp 29878 89
all 29879
imp 29880 89
imp 761 29881
imp 760 29882
all 29883
all 29884
imp 29885 89
imp 759 29886
imp 29887 89
imp 29888 89
imp 750 29889
imp 29890 89
imp 29891 89
imp 25574 29892
imp 29893 89
imp 29894 89
imp 740 29895
imp 29896 89
imp 1959 28037
all 29898
all 29899
all 29900
all 29901
imp 29902 2029
imp 29903 89
imp 29904 89
all 29905
imp 29906 89
imp 29907 89
all 29908
imp 29909 89
imp 29910 89
all 29911
imp 29912 89
imp 29913 89
all 29914
imp 29915 89
imp 29916 89
all 29917
imp 29918 89
imp 29919 89
all 29920
imp 29921 89
imp 29897 29922
imp 29838 29923
all 29924
all 29925
all 29926
all 29927
all 29928
all 29929
imp 838 1736
imp 29931 89
imp 29932 89
imp 1696 29933
imp 29934 89
imp 29935 89
imp 1684 29936
imp 29937 89
imp 29938 89
imp 789 29939
imp 29940 89
imp 29941 89
imp 770 29942
imp 29943 89
imp 29944 89
imp 766 29945
imp 29946 89
imp 29947 89
all 29948
imp 29949 89
imp 29950 89
all 29951
imp 29952 89
imp 29953 89
all 29954
imp 29955 89
imp 761 29956
imp 760 29957
all 29958
all 29959
imp 29960 89
imp 759 29961
imp 29962 89
imp 29963 89
imp 750 29964
imp 29965 89
imp 29966 89
imp 26998 29967
imp 29968 89
imp 29969 89
imp 740 29970
imp 29971 89
imp 1660 29972
imp 1648 29973
imp 2329 29974
imp 1209 29975
all 29976
all 29977
all 29978
all 29979
imp 1708 1912
imp 29981 89
imp 29982 89
imp 1869 29983
imp 29984 89
imp 29985 89
imp 1854 29986
imp 29987 89
imp 29988 89
imp 1672 29989
imp 29990 89
imp 29991 89
imp 770 29992
imp 29993 89
imp 29994 89
imp 766 29995
imp 29996 89
imp 29997 89
all 29998
imp 29999 89
imp 30000 89
all 30001
imp 30002 89
imp 30003 89
all 30004
imp 30005 89
imp 761 30006
imp 760 30007
all 30008
all 30009
imp 30010 89
imp 759 30011
imp 30012 89
imp 30013 89
imp 750 30014
imp 30015 89
imp 30016 89
imp 25752 30017
imp 30018 89
imp 30019 89
imp 740 30020
imp 30021 89
imp 1959 28128
all 30023
all 30024
all 30025
all 30026
imp 30027 2029
imp 30028 89
imp 30029 89
all 30030
imp 30031 89
imp 30032 89
all 30033
imp 30034 89
imp 30035 89
all 30036
imp 30037 89
imp 30038 89
all 30039
imp 30040 89
imp 30041 89
all 30042
imp 30043 89
imp 30044 89
all 30045
imp 30046 89
imp 30022 30047
imp 29980 30048
all 30049
all 30050
all 30051
all 30052
all 30053
all 30054
all 30055
= 813 1626
imp 30057 89
all 30058
imp 30059 89
imp 30060 89
imp 1624 30061
imp 30062 89
= 1258 1665
imp 30064 89
all 30065
imp 30066 89
imp 30067 89
imp 1664 30068
imp 30069 89
= 1258 1701
imp 30071 89
all 30072
imp 30073 89
imp 30074 89
imp 1700 30075
imp 30076 89
imp 30077 1736
imp 30078 89
imp 30079 89
imp 1696 30080
imp 30081 89
imp 30082 89
imp 1684 30083
imp 30084 89
imp 30085 89
imp 30070 30086
imp 30087 89
imp 30088 89
imp 770 30089
imp 30090 89
imp 30091 89
imp 766 30092
imp 30093 89
imp 30094 89
all 30095
imp 30096 89
imp 30097 89
all 30098
imp 30099 89
imp 30100 89
all 30101
imp 30102 89
imp 761 30103
imp 760 30104
all 30105
all 30106
imp 30107 89
imp 759 30108
imp 30109 89
imp 30110 89
imp 750 30111
imp 30112 89
imp 30113 89
imp 27246 30114
imp 30115 89
imp 30116 89
imp 740 30117
imp 30118 89
imp 1660 30119
imp 1648 30120
imp 30063 30121
imp 1209 30122
all 30123
all 30124
all 30125
all 30126
= 790 1835
imp 30128 89
all 30129
imp 30130 89
imp 30131 89
imp 1834 30132
imp 30133 89
= 790 1874
imp 30135 89
all 30136
imp 30137 89
imp 30138 89
imp 1873 30139
imp 30140 89
imp 30141 1912
imp 30142 89
imp 30143 89
imp 1869 30144
imp 30145 89
imp 30146 89
imp 1854 30147
imp 30148 89
imp 30149 89
imp 30134 30150
imp 30151 89
imp 30152 89
imp 770 30153
imp 30154 89
imp 30155 89
imp 766 30156
imp 30157 89
imp 30158 89
all 30159
imp 30160 89
imp 30161 89
all 30162
imp 30163 89
imp 30164 89
all 30165
imp 30166 89
imp 761 30167
imp 760 30168
all 30169
all 30170
imp 30171 89
imp 759 30172
imp 30173 89
imp 30174 89
imp 750 30175
imp 30176 89
imp 30177 89
imp 26086 30178
imp 30179 89
imp 30180 89
imp 740 30181
imp 30182 89
v n45
= 1 30184
imp 742 30185
imp 741 30186
imp 30187 1949
imp 30188 89
imp 30189 89
imp 740 30190
imp 30191 89
imp 1614 30192
imp 1599 30193
imp 1584 30194
imp 1959 30195
all 30196
all 30197
all 30198
all 30199
imp 30200 2029
imp 30201 89
imp 30202 89
all 30203
imp 30204 89
imp 30205 89
all 30206
imp 30207 89
imp 30208 89
all 30209
imp 30210 89
imp 30211 89
all 30212
imp 30213 89
imp 30214 89
all 30215
imp 30216 89
imp 30217 89
all 30218
imp 30219 89
imp 30183 30220
imp 30127 30221
all 30222
all 30223
all 30224
all 30225
all 30226
all 30227
all 30228
all 30229
imp 27480 1773
imp 30231 89
imp 30232 89
imp 740 30233
imp 30234 89
imp 1660 30235
imp 1648 30236
imp 1633 30237
imp 1209 30238
all 30239
all 30240
all 30241
all 30242
v n46
= 1 30244
imp 742 30245
imp 741 30246
imp 30247 1949
imp 30248 89
imp 30249 89
imp 740 30250
imp 30251 89
imp 1614 30252
imp 1599 30253
imp 1584 30254
imp 1959 30255
all 30256
all 30257
all 30258
all 30259
imp 30260 2029
imp 30261 89
imp 30262 89
all 30263
imp 30264 89
imp 30265 89
all 30266
imp 30267 89
imp 30268 89
all 30269
imp 30270 89
imp 30271 89
all 30272
imp 30273 89
imp 30274 89
all 30275
imp 30276 89
imp 30277 89
all 30278
imp 30279 89
imp 26409 30280
imp 30243 30281
all 30282
all 30283
all 30284
all 30285
all 30286
all 30287
all 30288
all 30289
all 30290
spec 2061 2189 4973
spec 30291 369 30292
spec 30230 132 30293
spec 30056 117 30294
spec 29930 17 30295
spec 29764 5 30296
spec 29634 1 30297
spec 29467 29468 30298
spec 29424 24081 30299
spec 29265 24003 30300
spec 29078 773 30301
mp 24451 30302 4973
= 0 24081
= 221 24173
imp 30305 89
all 30306
imp 30307 89
spec 7732 24081 7733
spec 225 1265 4973
mp 30308 30309 30310
= 1 24173
refl 24081
law 30313
subst 30312 24081 0 4973 30314
mp 30304 30311 30315
intro 30316
dne 30317
intro 30318
mp 28758 4973 30319
= 0 24003
= 221 24081
imp 30322 89
all 30323
imp 30324 89
spec 7732 24003 7733
spec 225 1258 4973
mp 30325 30326 30327
= 1 24081
refl 24003
law 30330
subst 30329 24003 0 4973 30331
mp 30321 30328 30332
intro 30333
dne 30334
intro 30335
intro 30336
mp 28763 4973 30337
mp 28767 4973 30337
mp 28774 4973 30337
= 174 24434
imp 30341 89
all 30342
imp 30343 89
= 7 24434
imp 30345 89
all 30346
imp 30347 89
= 28274 1533
imp 30349 89
all 30350
imp 30351 89
+ 1538 28272
= 1023 30353
imp 30354 89
all 30355
imp 30356 89
imp 30357 89
imp 30352 30358
imp 30359 89
= 28380 386
imp 30361 89
all 30362
imp 30363 89
+ 2398 2172
= 517 30365
imp 30366 89
all 30367
imp 30368 89
imp 30369 89
imp 30364 30370
imp 30371 89
= 28380 2973
imp 30373 89
all 30374
imp 30375 89
+ 2978 2172
= 695 30377
imp 30378 89
all 30379
imp 30380 89
imp 30381 89
imp 30376 30382
imp 30383 89
= 28299 2988
imp 30385 89
all 30386
imp 30387 89
+ 2993 2196
= 517 30389
imp 30390 89
all 30391
imp 30392 89
imp 30393 89
imp 30388 30394
imp 30395 89
imp 30396 89
imp 30384 30397
imp 30398 89
imp 30399 89
imp 22538 30400
imp 30401 89
imp 30402 89
imp 30372 30403
imp 30404 89
imp 30405 89
imp 20413 30406
imp 30407 89
imp 30408 89
imp 30360 30409
imp 30410 89
imp 30411 89
imp 30348 30412
imp 30413 89
imp 30414 89
imp 30344 30415
imp 30416 89
imp 30417 89
all 30418
imp 30419 89
imp 30420 89
all 30421
imp 30422 89
spec 28849 1265 4973
+ 813 979
= 19860 30425
imp 30426 89
all 30427
imp 30428 89
= 7 30425
imp 30430 89
all 30431
imp 30432 89
* 19798 695
s 30434
= 28193 30435
imp 30436 89
all 30437
imp 30438 89
* 1 30435
+ 30440 28191
= 762 30441
imp 30442 89
all 30443
imp 30444 89
imp 30445 89
imp 30439 30446
imp 30447 89
* 19798 517
s 30449
= 174 30450
imp 30451 89
all 30452
imp 30453 89
* 1 30450
+ 30455 17
= 524 30456
imp 30457 89
all 30458
imp 30459 89
imp 30460 89
imp 30454 30461
imp 30462 89
* 19798 132
s 30464
= 28299 30465
imp 30466 89
all 30467
imp 30468 89
* 1 30465
+ 30470 2196
= 369 30471
imp 30472 89
all 30473
imp 30474 89
imp 30475 89
imp 30469 30476
imp 30477 89
= 28299 20333
imp 30479 89
all 30480
imp 30481 89
+ 20338 2196
= 524 30483
imp 30484 89
all 30485
imp 30486 89
imp 30487 89
imp 30482 30488
imp 30489 89
= 28218 430
imp 30491 89
all 30492
imp 30493 89
+ 16031 2189
= 369 30495
imp 30496 89
all 30497
imp 30498 89
imp 30499 89
imp 30494 30500
imp 30501 89
imp 30502 89
imp 30490 30503
imp 30504 89
imp 30505 89
imp 20331 30506
imp 30507 89
imp 30508 89
imp 30478 30509
imp 30510 89
imp 30511 89
imp 30463 30512
imp 30513 89
imp 30514 89
imp 30448 30515
imp 30516 89
imp 30517 89
imp 30433 30518
imp 30519 89
imp 30520 89
imp 30429 30521
imp 30522 89
imp 30523 89
all 30524
imp 30525 89
spec 30421 1007 4973
+ 743 1023
= 19715 30528
imp 30529 89
all 30530
imp 30531 89
+ 743 762
s 30533
+ 30534 1
= 30535 30528
imp 30536 89
all 30537
imp 30538 89
* 17114 524
s 30540
= 24360 30541
imp 30542 89
all 30543
imp 30544 89
* 1 30541
+ 30546 24358
= 695 30547
imp 30548 89
all 30549
imp 30550 89
imp 30551 89
imp 30545 30552
imp 30553 89
* 17114 369
s 30555
= 7 30556
imp 30557 89
all 30558
imp 30559 89
* 1 30556
+ 30561 5
= 517 30562
imp 30563 89
all 30564
imp 30565 89
imp 30566 89
imp 30560 30567
imp 30568 89
* 17114 117
s 30570
= 28218 30571
imp 30572 89
all 30573
imp 30574 89
* 1 30571
+ 30576 2189
= 132 30577
imp 30578 89
all 30579
imp 30580 89
imp 30581 89
imp 30575 30582
imp 30583 89
* 30534 524
s 30585
= 174 30586
imp 30587 89
all 30588
imp 30589 89
* 1 30586
+ 30591 17
= 695 30592
imp 30593 89
all 30594
imp 30595 89
imp 30596 89
imp 30590 30597
imp 30598 89
* 30534 369
s 30600
= 28218 30601
imp 30602 89
all 30603
imp 30604 89
* 1 30601
+ 30606 2189
= 517 30607
imp 30608 89
all 30609
imp 30610 89
imp 30611 89
imp 30605 30612
imp 30613 89
* 30534 117
s 30615
= 24385 30616
imp 30617 89
all 30618
imp 30619 89
* 1 30616
+ 30621 1265
= 132 30622
imp 30623 89
all 30624
imp 30625 89
imp 30626 89
imp 30620 30627
imp 30628 89
imp 30629 89
imp 30614 30630
imp 30631 89
imp 30632 89
imp 30599 30633
imp 30634 89
imp 30635 89
imp 30584 30636
imp 30637 89
imp 30638 89
imp 30569 30639
imp 30640 89
imp 30641 89
imp 30554 30642
imp 30643 89
imp 30644 89
imp 30539 30645
imp 30646 89
imp 30647 89
imp 30532 30648
imp 30649 89
+ 963 695
spec 30524 30651 4973
+ 743 1
= 30653 30528
imp 30654 89
all 30655
imp 30656 89
= 19715 743
imp 30658 89
all 30659
imp 30660 89
= 19860 813
imp 30662 89
all 30663
imp 30664 89
+ 813 1
= 30666 5
imp 30667 89
all 30668
imp 30669 89
= 19860 5
imp 30671 89
all 30672
imp 30673 89
imp 30670 30674
imp 30665 30675
+ 963 762
= 20005 17
imp 30678 89
all 30679
imp 30680 89
= 20005 5
imp 30682 89
all 30683
imp 30684 89
imp 113 30685
imp 30681 30686
all 30687
spec 130 16951 4973
spec 30688 963 30689
spec 30676 30677 30690
mp 30661 30691 4973
= 30677 30677
spec 30655 762 4973
refl 30677
law 30695
mp 30693 30694 30696
intro 30697
mp 30657 30692 30698
mp 30532 4973 30699
+ 762 743
s 30701
+ 30702 1
= 30703 30528
imp 30704 89
all 30705
imp 30706 89
= 30535 30702
imp 30708 89
all 30709
imp 30710 89
+ 813 1023
s 30712
+ 30713 1
+ 1023 813
s 30715
= 30714 30716
imp 30717 89
all 30718
imp 30719 89
+ 30716 1
= 30721 5
imp 30722 89
all 30723
imp 30724 89
= 30714 5
imp 30726 89
all 30727
imp 30728 89
imp 30725 30729
imp 30720 30730
+ 790 979
s 30732
+ 30733 1
= 30734 17
imp 30735 89
all 30736
imp 30737 89
= 30734 5
imp 30739 89
all 30740
imp 30741 89
imp 113 30742
imp 30738 30743
all 30744
+ 695 963
s 30746
s 30651
spec 130 30748 4973
spec 30745 30747 30749
spec 30731 30677 30750
= 30748 30747
= 30534 1
imp 30753 30729
spec 115 30748 4973
spec 30754 30747 30755
+ 51 30746
= 1 30702
= 30702 1
+ 30746 51
+ 30701 51
= 30761 1
+ 51 963
+ 695 30763
+ 762 221
+ 762 1
+ 51 30766
= 30765 30767
+ 1023 8
+ 5 16729
= 30769 30770
all 30771
spec 34 695 4973
spec 30772 51 30773
spec 30768 963 30774
+ 963 51
+ 695 30776
+ 743 51
+ 762 30778
= 30779 30766
+ 1 743
= 30653 30781
spec 15 963 4973
spec 30782 51 30783
refl 30777
law 30785
subst 30780 30776 30763 30784 30786
+ 30701 1
+ 762 30653
= 30788 30789
+ 1023 5
+ 30791 1
= 30792 30769
all 30793
spec 23 695 4973
spec 30794 963 30795
spec 30790 51 30796
subst 30762 30777 30764 30787 30797
subst 30762 30764 30757 30775 30798
= 1 30761
+ 30746 0
s 30801
+ 30701 0
s 30803
= 30804 198
add0 30746
law 30806
refl 30802
law 30808
subst 30805 30801 30746 30807 30809
addS 30746 0
law 30811
subst 30762 30802 30747 30810 30812
refl 30760
law 30814
subst 30800 30760 30747 30813 30815
subst 30759 30760 30757 30799 30816
refl 30747
law 30818
subst 30758 30747 30757 30817 30819
= 30534 198
spec 30782 695 30783
refl 30748
law 30823
subst 30821 30651 30746 30822 30824
subst 30753 30747 30760 30816 30825
subst 30753 30760 30757 30799 30826
subst 30753 30757 30747 30820 30827
mp 30752 30756 30828
mp 30711 30751 30829
+ 1023 743
+ 30831 1
= 30832 30528
imp 30833 89
all 30834
imp 30835 89
= 30703 30831
imp 30837 89
all 30838
imp 30839 89
+ 979 813
= 30721 30841
imp 30842 89
all 30843
imp 30844 89
+ 30841 1
= 30846 5
imp 30847 89
all 30848
imp 30849 89
imp 30850 30725
imp 30845 30851
+ 979 790
s 30853
+ 30854 1
= 30855 17
imp 30856 89
all 30857
imp 30858 89
= 30855 5
imp 30860 89
all 30861
imp 30862 89
imp 113 30863
imp 30859 30864
all 30865
+ 762 963
spec 130 30747 4973
spec 30866 30867 30868
spec 30852 30677 30869
= 30653 743
imp 30871 89
all 30872
imp 30873 89
= 1974 1023
imp 30875 89
all 30876
imp 30877 89
= 3318 979
imp 30879 89
all 30880
imp 30881 89
+ 979 5
= 30721 30883
imp 30884 89
all 30885
imp 30886 89
imp 30670 30887
imp 30882 30888
= 3305 986
imp 30890 89
all 30891
imp 30892 89
+ 979 17
s 30894
+ 30895 1
+ 986 5
= 30896 30897
imp 30898 89
all 30899
imp 30900 89
imp 113 30901
imp 30893 30902
all 30903
= 3367 117
imp 30905 89
all 30906
imp 30907 89
+ 986 17
s 30909
+ 30910 1
= 30911 140
imp 30912 89
all 30913
imp 30914 89
imp 113 30915
imp 30908 30916
all 30917
all 30918
spec 736 695 4973
spec 30919 762 30920
spec 30904 963 30921
spec 30889 963 30922
mp 30878 30923 4973
spec 97 963 4973
mp 30874 30924 30925
mp 30840 30870 30926
= 30867 30677
= 30831 1
imp 30929 30850
spec 115 30867 4973
spec 30930 30677 30931
= 1 30528
spec 30782 762 30783
subst 30933 30677 30867 30934 30696
mp 30928 30932 30935
mp 30836 30927 30936
mp 30707 30830 30937
mp 30539 4973 30938
* 17114 780
s 30940
= 24360 30941
imp 30942 89
all 30943
imp 30944 89
* 1 30941
+ 30946 24358
= 1258 30947
imp 30948 89
all 30949
imp 30950 89
imp 30951 89
imp 30945 30952
imp 30953 89
* 19798 1258
s 30955
= 7 30956
imp 30957 89
all 30958
imp 30959 89
* 1 30956
+ 30961 5
= 1265 30962
imp 30963 89
all 30964
imp 30965 89
imp 30966 89
imp 30960 30967
imp 30968 89
= 7 30435
imp 30970 89
all 30971
imp 30972 89
+ 30440 5
= 762 30974
imp 30975 89
all 30976
imp 30977 89
imp 30978 89
imp 30973 30979
imp 30980 89
imp 30969 30981
imp 30665 30982
= 174 790
imp 30984 89
all 30985
imp 30986 89
imp 25261 1546
imp 30987 30988
all 30989
spec 30990 1007 4973
spec 30983 24265 30991
mp 30661 30992 4973
mp 30954 30993 4973
mp 30554 4973 30994
= 7 30450
imp 30996 89
all 30997
imp 30998 89
+ 30455 5
= 524 31000
imp 31001 89
all 31002
imp 31003 89
imp 31004 89
imp 30999 31005
imp 31006 89
= 8 2196
imp 31008 89
all 31009
imp 31010 89
+ 2196 1
= 31012 5
imp 31013 89
all 31014
imp 31015 89
+ 2172 1
= 31017 5
imp 31018 89
all 31019
imp 31020 89
= 8 2172
imp 31022 89
all 31023
imp 31024 89
= 2196 1
imp 31025 31026
imp 31021 31027
spec 219 2189 4973
spec 31028 1 31029
= 28299 6
imp 31031 89
all 31032
imp 31033 89
= 28380 6
imp 31035 89
all 31036
imp 31037 89
imp 31038 31021
spec 257 2189 4973
spec 31039 1 31040
= 24265 1
= 28380 5
imp 31043 89
all 31044
imp 31045 89
imp 31042 31046
spec 115 24173 4973
spec 31047 198 31048
mp 28776 31049 4973
mp 31034 31041 31050
mp 31016 31030 31051
= 7 24265
imp 31053 89
all 31054
imp 31055 89
spec 256 2189 11822
= 198 24173
imp 6558 191
spec 115 198 4973
spec 31059 24173 31060
= 1 24265
refl 24173
law 31063
subst 31062 24173 198 4973 31064
mp 31058 31061 31065
mp 31056 31057 31066
mp 31011 31052 31067
* 17114 797
s 31069
= 28299 31070
imp 31071 89
all 31072
imp 31073 89
* 1 31070
+ 31075 2196
= 773 31076
imp 31077 89
all 31078
imp 31079 89
imp 31080 89
imp 31074 31081
imp 31082 89
* 19798 773
s 31084
= 7 31085
imp 31086 89
all 31087
imp 31088 89
* 1 31085
+ 31090 5
= 780 31091
imp 31092 89
all 31093
imp 31094 89
imp 31095 89
imp 31089 31096
imp 31097 89
imp 31098 31007
imp 30665 31099
imp 30987 24468
all 31101
spec 31102 1007 4973
spec 31100 2189 31103
mp 30661 31104 4973
mp 31083 31105 4973
subst 31007 2189 1 31068 31106
mp 30569 4973 31107
* 17114 813
s 31109
= 28218 31110
imp 31111 89
all 31112
imp 31113 89
* 1 31110
+ 31115 2189
= 790 31116
imp 31117 89
all 31118
imp 31119 89
imp 31120 89
imp 31114 31121
imp 31122 89
* 19798 790
s 31124
= 7 31125
imp 31126 89
all 31127
imp 31128 89
* 1 31125
+ 31130 5
= 797 31131
imp 31132 89
all 31133
imp 31134 89
imp 31135 89
imp 31129 31136
imp 31137 89
= 7 30465
imp 31139 89
all 31140
imp 31141 89
+ 30470 5
= 369 31143
imp 31144 89
all 31145
imp 31146 89
imp 31147 89
imp 31142 31148
imp 31149 89
imp 31138 31150
imp 30665 31151
imp 30987 24472
all 31153
spec 31154 1007 4973
spec 31152 1265 31155
mp 30661 31156 4973
mp 31123 31157 4973
mp 30584 4973 31158
* 30713 695
s 31160
= 7 31161
imp 31162 89
all 31163
imp 31164 89
* 1 31161
+ 31166 5
= 762 31167
imp 31168 89
all 31169
imp 31170 89
imp 31171 89
imp 31165 31172
imp 31173 89
= 25 2172
imp 31175 89
all 31176
imp 31177 89
= 31017 17
imp 31179 89
all 31180
imp 31181 89
+ 2179 1
= 31183 5
imp 31184 89
all 31185
imp 31186 89
= 8 2179
imp 31188 89
all 31189
imp 31190 89
= 2172 1
imp 31191 31192
imp 31187 31193
spec 219 2196 4973
spec 31194 5 31195
= 28380 173
imp 31197 89
all 31198
imp 31199 89
= 28461 6
imp 31201 89
all 31202
imp 31203 89
imp 31204 31187
spec 257 2196 4973
spec 31205 5 31206
= 24358 1
= 28461 5
imp 31209 89
all 31210
imp 31211 89
imp 31208 31212
spec 115 24265 4973
spec 31213 6 31214
mp 28775 31215 4973
mp 31200 31207 31216
mp 31182 31196 31217
= 174 24358
imp 31219 89
all 31220
imp 31221 89
spec 15815 2196 15816
= 6 24265
imp 7340 7497
spec 115 6 4973
spec 31225 24265 31226
= 1 24358
refl 24265
law 31229
subst 31228 24265 6 4973 31230
mp 31224 31227 31231
mp 31222 31223 31232
mp 31178 31218 31233
* 1973 1000
s 31235
= 28380 31236
imp 31237 89
all 31238
imp 31239 89
* 1 31236
+ 31241 2172
= 1007 31242
imp 31243 89
all 31244
imp 31245 89
imp 31246 89
imp 31240 31247
imp 31248 89
* 1975 1007
s 31250
= 7 31251
imp 31252 89
all 31253
imp 31254 89
* 1 31251
+ 31256 5
= 963 31257
imp 31258 89
all 31259
imp 31260 89
imp 31261 89
imp 31255 31262
imp 31263 89
imp 31264 31174
imp 30882 31265
= 174 986
imp 31267 89
all 31268
imp 31269 89
+ 790 17
s 31271
* 31272 762
s 31273
= 7 31274
imp 31275 89
all 31276
imp 31277 89
* 1 31274
+ 31279 5
= 1023 31280
imp 31281 89
all 31282
imp 31283 89
imp 31284 89
imp 31278 31285
imp 31286 89
imp 978 31287
imp 31270 31288
all 31289
spec 31290 695 4973
spec 31266 2196 31291
mp 30878 31292 4973
mp 31249 31293 4973
subst 31174 2196 5 31234 31294
mp 30599 4973 31295
* 1973 942
s 31297
= 28218 31298
imp 31299 89
all 31300
imp 31301 89
* 1 31298
+ 31303 2189
= 949 31304
imp 31305 89
all 31306
imp 31307 89
imp 31308 89
imp 31302 31309
imp 31310 89
* 1975 949
s 31312
= 7 31313
imp 31314 89
all 31315
imp 31316 89
* 1 31313
+ 31318 5
= 1000 31319
imp 31320 89
all 31321
imp 31322 89
imp 31323 89
imp 31317 31324
imp 31325 89
* 30713 517
s 31327
= 7 31328
imp 31329 89
all 31330
imp 31331 89
* 1 31328
+ 31333 5
= 524 31334
imp 31335 89
all 31336
imp 31337 89
imp 31338 89
imp 31332 31339
imp 31340 89
imp 31326 31341
imp 30882 31342
* 31272 524
s 31344
= 7 31345
imp 31346 89
all 31347
imp 31348 89
* 1 31345
+ 31350 5
= 695 31351
imp 31352 89
all 31353
imp 31354 89
imp 31355 89
imp 31349 31356
imp 31357 89
imp 1016 31358
imp 31270 31359
all 31360
spec 31361 695 4973
spec 31343 1265 31362
mp 30878 31363 4973
mp 31311 31364 4973
mp 30614 4973 31365
* 1973 979
s 31367
= 24385 31368
imp 31369 89
all 31370
imp 31371 89
* 1 31368
+ 31373 1265
= 986 31374
imp 31375 89
all 31376
imp 31377 89
imp 31378 89
imp 31372 31379
imp 31380 89
* 1975 986
s 31382
= 7 31383
imp 31384 89
all 31385
imp 31386 89
* 1 31383
+ 31388 5
= 942 31389
imp 31390 89
all 31391
imp 31392 89
imp 31393 89
imp 31387 31394
imp 31395 89
* 30713 132
s 31397
= 7 31398
imp 31399 89
all 31400
imp 31401 89
* 1 31398
+ 31403 5
= 369 31404
imp 31405 89
all 31406
imp 31407 89
imp 31408 89
imp 31402 31409
imp 31410 89
imp 31396 31411
imp 30882 31412
* 31272 369
s 31414
= 7 31415
imp 31416 89
all 31417
imp 31418 89
* 1 31415
+ 31420 5
= 517 31421
imp 31422 89
all 31423
imp 31424 89
imp 31425 89
imp 31419 31426
imp 31427 89
imp 1565 31428
imp 31270 31429
all 31430
spec 31431 695 4973
spec 31413 1258 31432
mp 30878 31433 4973
mp 31381 31434 4973
mp 30629 31366 31435
intro 31436
mp 30632 31296 31437
intro 31438
mp 30635 31159 31439
intro 31440
mp 30638 31108 31441
intro 31442
mp 30641 30995 31443
intro 31444
mp 30644 30939 31445
intro 31446
mp 30647 30700 31447
intro 31448
mp 30650 30652 31449
intro 31450
mp 30526 30527 31451
intro 31452
mp 30423 30424 31453
intro 31454
intro 31455
intro 31456
gen 31457
gen 31458
mp 28855 30340 31459
intro 31460
mp 28858 30339 31461
intro 31462
mp 28861 30338 31463
intro 31464
mp 28864 30320 31465
intro 31466
mp 28867 30303 31467
imp 27246 2537
imp 31469 89
imp 31470 89
imp 740 31471
imp 31472 89
imp 2512 31473
imp 2500 31474
imp 2488 31475
imp 2126 31476
all 31477
all 31478
all 31479
all 31480
s 26083
s 31482
+ 31483 1
= 31484 2973
imp 31485 89
all 31486
imp 31487 89
+ 2978 31482
= 695 31489
imp 31490 89
all 31491
imp 31492 89
imp 31493 89
imp 31488 31494
imp 31495 89
= 28598 2988
imp 31497 89
all 31498
imp 31499 89
+ 2993 28596
= 517 31501
imp 31502 89
all 31503
imp 31504 89
imp 31505 89
imp 31500 31506
imp 31507 89
+ 28434 1
= 31509 3005
imp 31510 89
all 31511
imp 31512 89
+ 3010 24341
= 132 31514
imp 31515 89
all 31516
imp 31517 89
imp 31518 89
imp 31513 31519
imp 31520 89
imp 31521 89
imp 31508 31522
imp 31523 89
imp 31524 89
imp 31496 31525
imp 31526 89
imp 31527 89
imp 384 31528
imp 31529 89
imp 31530 89
imp 31481 31531
imp 31532 89
imp 31533 89
all 31534
imp 31535 89
imp 31536 89
all 31537
imp 31538 89
imp 31539 89
all 31540
imp 31541 89
imp 31542 89
all 31543
imp 31544 89
imp 31545 89
all 31546
imp 31547 89
imp 31548 89
all 31549
imp 31550 89
imp 31551 89
all 31552
imp 31553 89
imp 31554 89
all 31555
imp 31556 89
imp 27480 2537
imp 31558 89
imp 31559 89
imp 740 31560
imp 31561 89
imp 2512 31562
imp 2500 31563
imp 2488 31564
imp 2126 31565
all 31566
all 31567
all 31568
all 31569
s 26401
s 31571
+ 31572 1
= 31573 2973
imp 31574 89
all 31575
imp 31576 89
+ 2978 31571
= 695 31578
imp 31579 89
all 31580
imp 31581 89
imp 31582 89
imp 31577 31583
imp 31584 89
= 31484 2988
imp 31586 89
all 31587
imp 31588 89
+ 2993 31482
= 517 31590
imp 31591 89
all 31592
imp 31593 89
imp 31594 89
imp 31589 31595
imp 31596 89
+ 28515 1
= 31598 3005
imp 31599 89
all 31600
imp 31601 89
+ 3010 25571
= 132 31603
imp 31604 89
all 31605
imp 31606 89
imp 31607 89
imp 31602 31608
imp 31609 89
imp 31610 89
imp 31597 31611
imp 31612 89
imp 31613 89
imp 31585 31614
imp 31615 89
imp 31616 89
imp 384 31617
imp 31618 89
imp 31619 89
imp 31570 31620
imp 31621 89
imp 31622 89
all 31623
imp 31624 89
imp 31625 89
all 31626
imp 31627 89
imp 31628 89
all 31629
imp 31630 89
imp 31631 89
all 31632
imp 31633 89
imp 31634 89
all 31635
imp 31636 89
imp 31637 89
all 31638
imp 31639 89
imp 31640 89
all 31641
imp 31642 89
imp 31643 89
all 31644
imp 31645 89
imp 27686 2537
imp 31647 89
imp 31648 89
imp 740 31649
imp 31650 89
imp 2512 31651
imp 2500 31652
imp 2488 31653
imp 2126 31654
all 31655
all 31656
all 31657
all 31658
s 26727
s 31660
+ 31661 1
= 31662 2973
imp 31663 89
all 31664
imp 31665 89
+ 2978 31660
= 695 31667
imp 31668 89
all 31669
imp 31670 89
imp 31671 89
imp 31666 31672
imp 31673 89
= 31573 2988
imp 31675 89
all 31676
imp 31677 89
+ 2993 31571
= 517 31679
imp 31680 89
all 31681
imp 31682 89
imp 31683 89
imp 31678 31684
imp 31685 89
+ 28596 1
= 31687 3005
imp 31688 89
all 31689
imp 31690 89
+ 3010 25749
= 132 31692
imp 31693 89
all 31694
imp 31695 89
imp 31696 89
imp 31691 31697
imp 31698 89
imp 31699 89
imp 31686 31700
imp 31701 89
imp 31702 89
imp 31674 31703
imp 31704 89
imp 31705 89
imp 384 31706
imp 31707 89
imp 31708 89
imp 31659 31709
imp 31710 89
imp 31711 89
all 31712
imp 31713 89
imp 31714 89
all 31715
imp 31716 89
imp 31717 89
all 31718
imp 31719 89
imp 31720 89
all 31721
imp 31722 89
imp 31723 89
all 31724
imp 31725 89
imp 31726 89
all 31727
imp 31728 89
imp 31729 89
all 31730
imp 31731 89
imp 31732 89
all 31733
imp 31734 89
imp 27876 2537
imp 31736 89
imp 31737 89
imp 740 31738
imp 31739 89
imp 2512 31740
imp 2500 31741
imp 2488 31742
imp 2126 31743
all 31744
all 31745
all 31746
all 31747
s 26995
s 31749
+ 31750 1
= 31751 2973
imp 31752 89
all 31753
imp 31754 89
+ 2978 31749
= 695 31756
imp 31757 89
all 31758
imp 31759 89
imp 31760 89
imp 31755 31761
imp 31762 89
= 31662 2988
imp 31764 89
all 31765
imp 31766 89
+ 2993 31660
= 517 31768
imp 31769 89
all 31770
imp 31771 89
imp 31772 89
imp 31767 31773
imp 31774 89
+ 31482 1
= 31776 3005
imp 31777 89
all 31778
imp 31779 89
+ 3010 26083
= 132 31781
imp 31782 89
all 31783
imp 31784 89
imp 31785 89
imp 31780 31786
imp 31787 89
imp 31788 89
imp 31775 31789
imp 31790 89
imp 31791 89
imp 31763 31792
imp 31793 89
imp 31794 89
imp 384 31795
imp 31796 89
imp 31797 89
imp 31748 31798
imp 31799 89
imp 31800 89
all 31801
imp 31802 89
imp 31803 89
all 31804
imp 31805 89
imp 31806 89
all 31807
imp 31808 89
imp 31809 89
all 31810
imp 31811 89
imp 31812 89
all 31813
imp 31814 89
imp 31815 89
all 31816
imp 31817 89
imp 31818 89
all 31819
imp 31820 89
imp 31821 89
all 31822
imp 31823 89
imp 28029 2537
imp 31825 89
imp 31826 89
imp 740 31827
imp 31828 89
imp 2512 31829
imp 2500 31830
imp 2488 31831
imp 2126 31832
all 31833
all 31834
all 31835
all 31836
s 27243
s 31838
+ 31839 1
= 31840 2973
imp 31841 89
all 31842
imp 31843 89
+ 2978 31838
= 695 31845
imp 31846 89
all 31847
imp 31848 89
imp 31849 89
imp 31844 31850
imp 31851 89
= 31751 2988
imp 31853 89
all 31854
imp 31855 89
+ 2993 31749
= 517 31857
imp 31858 89
all 31859
imp 31860 89
imp 31861 89
imp 31856 31862
imp 31863 89
+ 31571 1
= 31865 3005
imp 31866 89
all 31867
imp 31868 89
+ 3010 26401
= 132 31870
imp 31871 89
all 31872
imp 31873 89
imp 31874 89
imp 31869 31875
imp 31876 89
imp 31877 89
imp 31864 31878
imp 31879 89
imp 31880 89
imp 31852 31881
imp 31882 89
imp 31883 89
imp 384 31884
imp 31885 89
imp 31886 89
imp 31837 31887
imp 31888 89
imp 31889 89
all 31890
imp 31891 89
imp 31892 89
all 31893
imp 31894 89
imp 31895 89
all 31896
imp 31897 89
imp 31898 89
all 31899
imp 31900 89
imp 31901 89
all 31902
imp 31903 89
imp 31904 89
all 31905
imp 31906 89
imp 31907 89
all 31908
imp 31909 89
imp 31910 89
all 31911
imp 31912 89
imp 28120 2537
imp 31914 89
imp 31915 89
imp 740 31916
imp 31917 89
imp 2512 31918
imp 2500 31919
imp 2488 31920
imp 2126 31921
all 31922
all 31923
all 31924
all 31925
s 27477
s 31927
+ 31928 1
= 31929 2973
imp 31930 89
all 31931
imp 31932 89
+ 2978 31927
= 695 31934
imp 31935 89
all 31936
imp 31937 89
imp 31938 89
imp 31933 31939
imp 31940 89
= 31840 2988
imp 31942 89
all 31943
imp 31944 89
+ 2993 31838
= 517 31946
imp 31947 89
all 31948
imp 31949 89
imp 31950 89
imp 31945 31951
imp 31952 89
+ 31660 1
= 31954 3005
imp 31955 89
all 31956
imp 31957 89
+ 3010 26727
= 132 31959
imp 31960 89
all 31961
imp 31962 89
imp 31963 89
imp 31958 31964
imp 31965 89
imp 31966 89
imp 31953 31967
imp 31968 89
imp 31969 89
imp 31941 31970
imp 31971 89
imp 31972 89
imp 384 31973
imp 31974 89
imp 31975 89
imp 31926 31976
imp 31977 89
imp 31978 89
all 31979
imp 31980 89
imp 31981 89
all 31982
imp 31983 89
imp 31984 89
all 31985
imp 31986 89
imp 31987 89
all 31988
imp 31989 89
imp 31990 89
all 31991
imp 31992 89
imp 31993 89
all 31994
imp 31995 89
imp 31996 89
all 31997
imp 31998 89
imp 31999 89
all 32000
imp 32001 89
= 963 2481
imp 32003 89
all 32004
imp 32005 89
imp 32006 89
imp 2480 32007
imp 32008 89
= 773 1053
imp 32010 89
all 32011
imp 32012 89
imp 32013 89
imp 1051 32014
imp 32015 89
= 773 1098
imp 32017 89
all 32018
imp 32019 89
imp 32020 89
imp 1096 32021
imp 32022 89
imp 32023 1139
imp 32024 89
imp 32025 89
imp 1090 32026
imp 32027 89
imp 32028 89
imp 1075 32029
imp 32030 89
imp 32031 89
imp 32016 32032
imp 32033 89
imp 32034 89
imp 770 32035
imp 32036 89
imp 32037 89
imp 766 32038
imp 32039 89
imp 32040 89
all 32041
imp 32042 89
imp 32043 89
all 32044
imp 32045 89
imp 32046 89
all 32047
imp 32048 89
imp 761 32049
imp 760 32050
all 32051
all 32052
imp 32053 89
imp 759 32054
imp 32055 89
imp 32056 89
imp 750 32057
imp 32058 89
imp 32059 89
imp 28029 32060
imp 32061 89
imp 32062 89
imp 740 32063
imp 32064 89
imp 2512 32065
imp 2500 32066
imp 32009 32067
imp 2126 32068
all 32069
all 32070
all 32071
all 32072
= 942 31845
imp 32074 89
all 32075
imp 32076 89
imp 32077 89
imp 31844 32078
imp 32079 89
imp 32080 31881
imp 32081 89
imp 32082 89
imp 384 32083
imp 32084 89
imp 32085 89
imp 32073 32086
imp 32087 89
imp 32088 89
all 32089
imp 32090 89
imp 32091 89
all 32092
imp 32093 89
imp 32094 89
all 32095
imp 32096 89
imp 32097 89
all 32098
imp 32099 89
imp 32100 89
all 32101
imp 32102 89
imp 32103 89
all 32104
imp 32105 89
imp 32106 89
all 32107
imp 32108 89
spec 32000 369 4973
imp 1442 1139
imp 32111 89
imp 32112 89
imp 1090 32113
imp 32114 89
imp 32115 89
imp 1075 32116
imp 32117 89
imp 32118 89
imp 1406 32119
imp 32120 89
imp 32121 89
imp 770 32122
imp 32123 89
imp 32124 89
imp 766 32125
imp 32126 89
imp 32127 89
all 32128
imp 32129 89
imp 32130 89
all 32131
imp 32132 89
imp 32133 89
all 32134
imp 32135 89
imp 761 32136
imp 760 32137
all 32138
all 32139
imp 32140 89
imp 759 32141
imp 32142 89
imp 32143 89
imp 750 32144
imp 32145 89
imp 32146 89
imp 27876 32147
imp 32148 89
imp 32149 89
imp 740 32150
imp 32151 89
imp 2512 32152
imp 2500 32153
imp 21939 32154
imp 2126 32155
all 32156
all 32157
all 32158
all 32159
= 31751 17008
imp 32161 89
all 32162
imp 32163 89
+ 17013 31749
= 986 32165
imp 32166 89
all 32167
imp 32168 89
imp 32169 89
imp 32164 32170
imp 32171 89
imp 32172 31792
imp 32173 89
imp 32174 89
imp 384 32175
imp 32176 89
imp 32177 89
imp 32160 32178
imp 32179 89
imp 32180 89
all 32181
imp 32182 89
imp 32183 89
all 32184
imp 32185 89
imp 32186 89
all 32187
imp 32188 89
imp 32189 89
all 32190
imp 32191 89
imp 32192 89
all 32193
imp 32194 89
imp 32195 89
all 32196
imp 32197 89
spec 32107 132 4973
= 942 2493
imp 32200 89
all 32201
imp 32202 89
imp 32203 89
imp 2492 32204
imp 32205 89
= 743 1068
imp 32207 89
all 32208
imp 32209 89
imp 32210 89
imp 1066 32211
imp 32212 89
= 743 1113
imp 32214 89
all 32215
imp 32216 89
imp 32217 89
imp 1111 32218
imp 32219 89
imp 32220 1136
imp 32221 89
imp 32222 89
imp 22116 32223
imp 32224 89
imp 32225 89
imp 1090 32226
imp 32227 89
imp 32228 89
imp 32213 32229
imp 32230 89
imp 32231 89
imp 22080 32232
imp 32233 89
imp 32234 89
imp 770 32235
imp 32236 89
imp 32237 89
imp 766 32238
imp 32239 89
imp 32240 89
all 32241
imp 32242 89
imp 32243 89
all 32244
imp 32245 89
imp 32246 89
all 32247
imp 32248 89
imp 761 32249
imp 760 32250
all 32251
all 32252
imp 32253 89
imp 759 32254
imp 32255 89
imp 32256 89
imp 750 32257
imp 32258 89
imp 32259 89
imp 27686 32260
imp 32261 89
imp 32262 89
imp 740 32263
imp 32264 89
imp 2512 32265
imp 32206 32266
imp 22044 32267
imp 2126 32268
all 32269
all 32270
all 32271
all 32272
= 31662 1895
imp 32274 89
all 32275
imp 32276 89
+ 1900 31660
= 979 32278
imp 32279 89
all 32280
imp 32281 89
imp 32282 89
imp 32277 32283
imp 32284 89
= 762 31679
imp 32286 89
all 32287
imp 32288 89
imp 32289 89
imp 31678 32290
imp 32291 89
imp 32292 31700
imp 32293 89
imp 32294 89
imp 32285 32295
imp 32296 89
imp 32297 89
imp 384 32298
imp 32299 89
imp 32300 89
imp 32273 32301
imp 32302 89
imp 32303 89
all 32304
imp 32305 89
imp 32306 89
all 32307
imp 32308 89
imp 32309 89
all 32310
imp 32311 89
imp 32312 89
all 32313
imp 32314 89
imp 32315 89
all 32316
imp 32317 89
spec 32196 117 4973
imp 1720 1136
imp 32320 89
imp 32321 89
imp 1708 32322
imp 32323 89
imp 32324 89
imp 1090 32325
imp 32326 89
imp 32327 89
imp 1684 32328
imp 32329 89
imp 32330 89
imp 1672 32331
imp 32332 89
imp 32333 89
imp 770 32334
imp 32335 89
imp 32336 89
imp 766 32337
imp 32338 89
imp 32339 89
all 32340
imp 32341 89
imp 32342 89
all 32343
imp 32344 89
imp 32345 89
all 32346
imp 32347 89
imp 761 32348
imp 760 32349
all 32350
all 32351
imp 32352 89
imp 759 32353
imp 32354 89
imp 32355 89
imp 750 32356
imp 32357 89
imp 32358 89
imp 27480 32359
imp 32360 89
imp 32361 89
imp 740 32362
imp 32363 89
imp 2512 32364
imp 1648 32365
imp 1633 32366
imp 2126 32367
all 32368
all 32369
all 32370
all 32371
= 31573 17023
imp 32373 89
all 32374
imp 32375 89
+ 17028 31571
= 1023 32377
imp 32378 89
all 32379
imp 32380 89
imp 32381 89
imp 32376 32382
imp 32383 89
imp 31496 31611
imp 32385 89
imp 32386 89
imp 32384 32387
imp 32388 89
imp 32389 89
imp 384 32390
imp 32391 89
imp 32392 89
imp 32372 32393
imp 32394 89
imp 32395 89
all 32396
imp 32397 89
imp 32398 89
all 32399
imp 32400 89
imp 32401 89
all 32402
imp 32403 89
imp 32404 89
all 32405
imp 32406 89
spec 32316 17 4973
= 762 2505
imp 32409 89
all 32410
imp 32411 89
imp 32412 89
imp 2504 32413
imp 32414 89
= 949 1083
imp 32416 89
all 32417
imp 32418 89
imp 32419 89
imp 1081 32420
imp 32421 89
= 949 1128
imp 32423 89
all 32424
imp 32425 89
imp 32426 89
imp 1126 32427
imp 32428 89
imp 32429 89
imp 24804 32430
imp 32431 89
imp 32432 89
imp 24792 32433
imp 32434 89
imp 32435 89
imp 32422 32436
imp 32437 89
imp 32438 89
imp 24768 32439
imp 32440 89
imp 32441 89
imp 24756 32442
imp 32443 89
imp 32444 89
imp 770 32445
imp 32446 89
imp 32447 89
imp 766 32448
imp 32449 89
imp 32450 89
all 32451
imp 32452 89
imp 32453 89
all 32454
imp 32455 89
imp 32456 89
all 32457
imp 32458 89
imp 761 32459
imp 760 32460
all 32461
all 32462
imp 32463 89
imp 759 32464
imp 32465 89
imp 32466 89
imp 750 32467
imp 32468 89
imp 32469 89
imp 27246 32470
imp 32471 89
imp 32472 89
imp 740 32473
imp 32474 89
imp 32415 32475
imp 24744 32476
imp 24732 32477
imp 2126 32478
all 32479
all 32480
all 32481
all 32482
= 31484 16643
imp 32484 89
all 32485
imp 32486 89
+ 16648 31482
= 762 32488
imp 32489 89
all 32490
imp 32491 89
imp 32492 89
imp 32487 32493
imp 32494 89
= 28598 20333
imp 32496 89
all 32497
imp 32498 89
+ 20338 28596
= 524 32500
imp 32501 89
all 32502
imp 32503 89
imp 32504 89
imp 32499 32505
imp 32506 89
= 369 31514
imp 32508 89
all 32509
imp 32510 89
imp 32511 89
imp 31513 32512
imp 32513 89
imp 32514 89
imp 32507 32515
imp 32516 89
imp 32517 89
imp 32495 32518
imp 32519 89
imp 32520 89
imp 384 32521
imp 32522 89
imp 32523 89
imp 32483 32524
imp 32525 89
imp 32526 89
all 32527
imp 32528 89
imp 32529 89
all 32530
imp 32531 89
imp 32532 89
all 32533
imp 32534 89
spec 32405 5 4973
spec 32533 1 4973
imp 26730 17311
imp 32538 89
imp 32539 89
imp 740 32540
imp 32541 89
imp 16256 32542
imp 17195 32543
imp 17183 32544
imp 28997 32545
all 32546
all 32547
all 32548
all 32549
= 7 29004
imp 32551 89
all 32552
imp 32553 89
= 28517 20333
imp 32555 89
all 32556
imp 32557 89
+ 20338 28515
= 524 32559
imp 32560 89
all 32561
imp 32562 89
imp 32563 89
imp 32558 32564
imp 32565 89
= 28436 430
imp 32567 89
all 32568
imp 32569 89
+ 16031 28434
= 369 32571
imp 32572 89
all 32573
imp 32574 89
imp 32575 89
imp 32570 32576
imp 32577 89
* 6 17
s 32579
= 28542 32580
imp 32581 89
all 32582
imp 32583 89
* 1 32580
+ 32585 24156
= 117 32586
imp 32587 89
all 32588
imp 32589 89
imp 32590 89
imp 32584 32591
imp 32592 89
imp 32593 89
imp 32578 32594
imp 32595 89
imp 32596 89
imp 32566 32597
imp 32598 89
imp 32599 89
imp 32554 32600
imp 32601 89
imp 32602 89
imp 32550 32603
imp 32604 89
imp 32605 89
all 32606
imp 32607 89
s 28777
spec 28651 32609 4973
+ 28684 1
= 32611 28684
imp 32612 89
all 32613
imp 32614 89
imp 32615 28736
imp 32616 89
imp 32617 89
imp 28682 32618
imp 32619 89
spec 32606 28777 4973
mp 28682 4973 4973
spec 97 32609 4973
mp 32615 4973 32623
mp 28699 4973 4973
mp 28714 4973 4973
mp 28729 32626 4973
intro 32627
mp 28732 32625 32628
intro 32629
mp 28735 32624 32630
intro 32631
mp 32617 32622 32632
intro 32633
mp 32620 32621 32634
intro 32635
mp 32608 32610 32636
intro 32637
mp 28653 32537 32638
intro 32639
mp 32535 32536 32640
intro 32641
mp 32407 32408 32642
intro 32643
mp 32318 32319 32644
intro 32645
mp 32198 32199 32646
intro 32647
mp 32109 32110 32648
intro 32649
intro 32650
mp 28729 4973 4973
intro 32652
intro 32653
mp 28731 4973 32654
intro 32655
dne 32656
mp 28729 32651 32657
intro 32658
intro 32626
intro 32660
mp 28731 4973 32661
intro 32662
dne 32663
mp 28714 32659 32664
intro 32665
mp 28732 4973 4973
intro 32667
intro 32668
mp 28734 4973 32669
intro 32670
dne 32671
mp 28732 32666 32672
intro 32673
intro 32625
intro 32675
mp 28734 4973 32676
intro 32677
dne 32678
mp 28699 32674 32679
intro 32680
mp 28735 4973 4973
intro 32682
intro 32683
mp 28737 4973 32684
intro 32685
dne 32686
mp 28735 32681 32687
intro 32688
intro 32622
intro 32690
mp 28737 4973 32691
intro 32692
dne 32693
mp 28682 32689 32694
intro 32695
mp 28738 32696 4973
mp 32002 4973 32697
intro 32698
gen 32699
mp 28740 4973 32700
intro 32701
dne 32702
mp 31913 4973 32703
intro 32704
gen 32705
mp 28743 4973 32706
intro 32707
dne 32708
mp 31824 4973 32709
intro 32710
gen 32711
mp 28746 4973 32712
intro 32713
dne 32714
mp 31735 4973 32715
intro 32716
gen 32717
mp 28749 4973 32718
intro 32719
dne 32720
mp 31646 4973 32721
intro 32722
gen 32723
mp 28752 4973 32724
intro 32725
dne 32726
mp 31557 4973 32727
intro 32728
gen 32729
mp 28755 31468 32730
intro 32731
dne 32732
intro 32733
mp 24538 4973 4973
intro 32735
intro 32736
mp 24540 4973 32737
intro 32738
dne 32739
mp 24538 32734 32740
intro 32741
mp 24519 4973 4973
intro 32743
intro 32744
mp 24540 4973 32745
intro 32746
dne 32747
mp 24519 32742 32748
intro 32749
mp 24541 4973 4973
intro 32751
intro 32752
mp 24543 4973 32753
intro 32754
dne 32755
mp 24541 32750 32756
intro 32757
mp 24500 4973 4973
intro 32759
intro 32760
mp 24543 4973 32761
intro 32762
dne 32763
mp 24500 32758 32764
intro 32765
mp 24544 4973 4973
intro 32767
intro 32768
mp 24546 4973 32769
intro 32770
dne 32771
mp 24544 32766 32772
intro 32773
mp 24479 4973 4973
intro 32775
intro 32776
mp 24546 4973 32777
intro 32778
dne 32779
mp 24479 32774 32780
intro 32781
mp 24547 4973 4973
intro 32783
intro 32784
mp 24549 4973 32785
intro 32786
dne 32787
mp 24547 32782 32788
intro 32789
mp 24475 4973 4973
intro 32791
intro 32792
mp 24549 4973 32793
intro 32794
dne 32795
mp 24475 32790 32796
intro 32797
mp 24550 4973 4973
intro 32799
intro 32800
mp 24552 4973 32801
intro 32802
dne 32803
mp 24550 32798 32804
intro 32805
mp 24471 4973 4973
intro 32807
intro 32808
mp 24552 4973 32809
intro 32810
dne 32811
mp 24471 32806 32812
intro 32813
mp 24553 4973 4973
intro 32815
intro 32816
mp 24555 4973 32817
intro 32818
dne 32819
mp 24553 32814 32820
intro 32821
mp 24451 4973 4973
intro 32823
intro 32824
mp 24555 4973 32825
intro 32826
dne 32827
mp 24451 32822 32828
intro 32829
mp 24556 32830 4973
mp 28671 4973 32831
intro 32832
gen 32833
mp 24558 4973 32834
intro 32835
dne 32836
mp 28590 4973 32837
intro 32838
gen 32839
mp 24561 4973 32840
intro 32841
dne 32842
mp 28509 4973 32843
intro 32844
gen 32845
mp 24564 4973 32846
intro 32847
dne 32848
mp 28428 4973 32849
intro 32850
gen 32851
mp 24567 4973 32852
intro 32853
dne 32854
mp 28347 4973 32855
intro 32856
gen 32857
mp 24570 4973 32858
intro 32859
dne 32860
mp 28266 4973 32861
intro 32862
gen 32863
mp 24573 28185 32864
intro 32865
dne 32866
intro 32867
mp 20029 4973 4973
intro 32869
intro 32870
mp 23812 4973 32871
intro 32872
dne 32873
mp 20029 32868 32874
intro 32875
mp 19969 4973 4973
intro 32877
intro 32878
mp 23812 4973 32879
intro 32880
dne 32881
mp 19969 32876 32882
intro 32883
mp 23813 4973 4973
intro 32885
intro 32886
mp 23815 4973 32887
intro 32888
dne 32889
mp 23813 32884 32890
intro 32891
mp 20151 4973 4973
intro 32893
intro 32894
mp 23815 4973 32895
intro 32896
dne 32897
mp 20151 32892 32898
intro 32899
mp 23816 4973 4973
intro 32901
intro 32902
mp 23818 4973 32903
intro 32904
dne 32905
mp 23816 32900 32906
intro 32907
mp 23818 4973 8062
intro 32909
dne 32910
mp 384 32908 32911
intro 32912
mp 23819 4973 4973
intro 32914
intro 32915
mp 23821 4973 32916
intro 32917
dne 32918
mp 23819 32913 32919
intro 32920
mp 20076 4973 4973
intro 32922
intro 32923
mp 23821 4973 32924
intro 32925
dne 32926
mp 20076 32921 32927
intro 32928
mp 23822 32929 4973
mp 24433 4973 32930
intro 32931
gen 32932
mp 23824 4973 32933
intro 32934
dne 32935
mp 24340 4973 32936
intro 32937
gen 32938
mp 23827 4973 32939
intro 32940
dne 32941
mp 24247 4973 32942
intro 32943
gen 32944
mp 23830 4973 32945
intro 32946
dne 32947
mp 24155 4973 32948
intro 32949
gen 32950
mp 23833 4973 32951
intro 32952
dne 32953
mp 24064 4973 32954
intro 32955
gen 32956
mp 23836 4973 32957
intro 32958
dne 32959
mp 23986 4973 32960
intro 32961
gen 32962
mp 23839 4973 32963
intro 32964
dne 32965
mp 23939 4973 32966
intro 32967
gen 32968
mp 23842 4973 32969
intro 32970
dne 32971
mp 23892 4973 32972
intro 32973
gen 32974
mp 23845 4973 32975
intro 32976
dne 32977
intro 32978
mp 3330 4973 4973
intro 32980
intro 32981
mp 3332 4973 32982
intro 32983
dne 32984
mp 3330 32979 32985
intro 32986
mp 3317 4973 4973
intro 32988
intro 32989
mp 3332 4973 32990
intro 32991
dne 32992
mp 3317 32987 32993
intro 32994
mp 3333 4973 4973
intro 32996
intro 32997
mp 3335 4973 32998
intro 32999
dne 33000
mp 3333 32995 33001
intro 33002
mp 3303 4973 4973
intro 33004
intro 33005
mp 3335 4973 33006
intro 33007
dne 33008
mp 3303 33003 33009
intro 33010
mp 3336 4973 4973
intro 33012
intro 33013
mp 3338 4973 33014
intro 33015
dne 33016
mp 3336 33011 33017
intro 33018
mp 3338 4973 8062
intro 33020
dne 33021
mp 384 33019 33022
intro 33023
mp 3339 4973 4973
intro 33025
intro 33026
mp 3341 4973 33027
intro 33028
dne 33029
mp 3339 33024 33030
intro 33031
mp 3288 4973 4973
intro 33033
intro 33034
mp 3341 4973 33035
intro 33036
dne 33037
mp 3288 33032 33038
intro 33039
mp 3342 33040 4973
mp 23811 4973 33041
intro 33042
gen 33043
mp 3344 4973 33044
intro 33045
dne 33046
mp 23764 4973 33047
intro 33048
gen 33049
mp 3347 4973 33050
intro 33051
dne 33052
mp 23717 4973 33053
intro 33054
gen 33055
mp 3350 4973 33056
intro 33057
dne 33058
mp 23670 4973 33059
intro 33060
gen 33061
mp 3353 4973 33062
intro 33063
dne 33064
mp 23623 4973 33065
intro 33066
gen 33067
mp 3356 4973 33068
intro 33069
dne 33070
mp 23576 4973 33071
intro 33072
gen 33073
mp 3359 4973 33074
intro 33075
dne 33076
mp 23529 4973 33077
intro 33078
gen 33079
mp 3362 4973 33080
intro 33081
dne 33082
mp 23494 4973 33083
intro 33084
gen 33085
mp 3365 4973 33086
intro 33087
dne 33088
intro 33089
intro 33090
intro 33091
intro 33092
gen 33093
gen 33094
gen 33095
gen 33096
gen 33097
mp 3484 23459 33098
intro 33099
= 567 51
imp 33101 89
all 33102
imp 33103 89
imp 741 18163
imp 33105 1949
imp 33106 89
imp 33107 89
imp 740 33108
imp 33109 89
imp 1614 33110
imp 1599 33111
imp 1584 33112
imp 33104 33113
all 33114
all 33115
all 33116
all 33117
s 15299
s 33119
+ 33120 1
* 51 369
s 33122
= 33121 33123
imp 33124 89
all 33125
imp 33126 89
* 1 33123
+ 33128 33119
= 517 33129
imp 33130 89
all 33131
imp 33132 89
imp 33133 89
imp 33127 33134
imp 33135 89
= 221 15487
imp 33137 89
all 33138
imp 33139 89
+ 15492 0
= 132 33141
imp 33142 89
all 33143
imp 33144 89
imp 33145 89
imp 33140 33146
imp 33147 89
imp 33148 3901
imp 33149 89
imp 33150 89
imp 33136 33151
imp 33152 89
imp 33153 89
imp 33118 33154
imp 33155 89
imp 33156 89
all 33157
imp 33158 89
imp 33159 89
all 33160
imp 33161 89
imp 33162 89
all 33163
imp 33164 89
imp 33165 89
all 33166
imp 33167 89
imp 33168 89
all 33169
imp 33170 89
imp 33171 89
all 33172
s 198
s 33174
= 33175 0
imp 33176 23099
= 33175 51
= 51 5
imp 8442 33179
imp 33178 33180
= 33175 747
imp 8442 23097
imp 33182 33183
s 14373
= 752 33185
imp 33186 89
all 33187
imp 33188 89
imp 8442 23099
imp 33189 33190
= 6343 6
= 7 0
imp 33193 89
all 33194
imp 33195 89
s 14996
s 33197
+ 33198 1
* 173 0
s 33200
= 33199 33201
imp 33202 89
all 33203
imp 33204 89
* 1 33201
+ 33206 33197
= 0 33207
imp 33208 89
all 33209
imp 33210 89
imp 33211 89
imp 33205 33212
imp 33213 89
= 567 33201
imp 33215 89
all 33216
imp 33217 89
+ 33206 132
= 0 33219
imp 33220 89
all 33221
imp 33222 89
imp 33223 89
imp 33218 33224
imp 33225 89
= 670 33201
imp 33227 89
all 33228
imp 33229 89
+ 33206 117
= 0 33231
imp 33232 89
all 33233
imp 33234 89
imp 33235 89
imp 33230 33236
imp 33237 89
* 6 0
s 33239
= 823 33240
imp 33241 89
all 33242
imp 33243 89
* 1 33240
+ 33245 369
= 0 33246
imp 33247 89
all 33248
imp 33249 89
imp 33250 89
imp 33244 33251
imp 33252 89
= 670 33240
imp 33254 89
all 33255
imp 33256 89
+ 33245 117
= 0 33258
imp 33259 89
all 33260
imp 33261 89
imp 33262 89
imp 33257 33263
imp 33264 89
= 2747 33240
imp 33266 89
all 33267
imp 33268 89
+ 33245 51
= 0 33270
imp 33271 89
all 33272
imp 33273 89
imp 33274 89
imp 33269 33275
imp 33276 89
imp 33277 89
imp 33265 33278
imp 33279 89
imp 33280 89
imp 33253 33281
imp 33282 89
imp 33283 89
imp 33238 33284
imp 33285 89
imp 33286 89
imp 33226 33287
imp 33288 89
imp 33289 89
imp 33214 33290
imp 33291 89
imp 33292 89
imp 33196 33293
imp 33294 89
imp 33295 89
imp 2766 33296
imp 33297 89
imp 33298 89
all 33299
imp 33300 89
imp 33301 89
all 33302
imp 33303 89
imp 33304 89
all 33305
imp 33306 89
imp 16578 33307
imp 33192 33308
all 33309
all 33310
imp 33311 89
imp 33191 33312
imp 33313 89
imp 33314 89
imp 33184 33315
imp 33316 89
imp 33317 89
imp 33181 33318
imp 33319 89
imp 33320 89
imp 33177 33321
imp 33322 89
= 567 0
imp 33324 89
all 33325
imp 33326 89
* 566 0
s 33328
= 670 33329
imp 33330 89
all 33331
imp 33332 89
* 1 33329
+ 33334 117
= 0 33335
imp 33336 89
all 33337
imp 33338 89
imp 33339 89
imp 33333 33340
imp 33341 89
= 174 33329
imp 33343 89
all 33344
imp 33345 89
+ 33334 17
= 0 33347
imp 33348 89
all 33349
imp 33350 89
imp 33351 89
imp 33346 33352
imp 33353 89
= 7 33329
imp 33355 89
all 33356
imp 33357 89
+ 33334 5
= 0 33359
imp 33360 89
all 33361
imp 33362 89
imp 33363 89
imp 33358 33364
imp 33365 89
imp 741 7993
= 772 33201
imp 33368 89
all 33369
imp 33370 89
+ 33206 695
= 0 33372
imp 33373 89
all 33374
imp 33375 89
imp 33376 89
imp 33371 33377
imp 33378 89
= 855 33240
imp 33380 89
all 33381
imp 33382 89
+ 33245 517
= 0 33384
imp 33385 89
all 33386
imp 33387 89
imp 33388 89
imp 33383 33389
imp 33390 89
imp 33391 89
imp 33265 33392
imp 33393 89
imp 33394 89
imp 33253 33395
imp 33396 89
imp 33397 89
imp 33238 33398
imp 33399 89
imp 33400 89
imp 33226 33401
imp 33402 89
imp 33403 89
imp 33379 33404
imp 33405 89
imp 33406 89
imp 770 33407
imp 33408 89
imp 33409 89
imp 766 33410
imp 33411 89
imp 33412 89
all 33413
imp 33414 89
imp 33415 89
all 33416
imp 33417 89
imp 33418 89
all 33419
imp 33420 89
imp 761 33421
imp 760 33422
all 33423
all 33424
imp 33425 89
imp 759 33426
imp 33427 89
imp 33428 89
imp 750 33429
imp 33430 89
imp 33431 89
imp 33367 33432
imp 33433 89
imp 33434 89
imp 740 33435
imp 33436 89
imp 33366 33437
imp 33354 33438
imp 33342 33439
imp 33327 33440
all 33441
all 33442
all 33443
all 33444
imp 742 10772
imp 741 33446
imp 33447 33432
imp 33448 89
imp 33449 89
imp 740 33450
imp 33451 89
imp 33366 33452
imp 33354 33453
imp 33342 33454
imp 33327 33455
all 33456
all 33457
all 33458
all 33459
= 33185 0
imp 33461 757
= 33185 51
imp 8442 4106
imp 33463 33464
= 33185 747
imp 33466 16942
= 752 6343
imp 33468 89
all 33469
imp 33470 89
imp 33471 16948
s 13001
= 33473 6
= 33121 33201
imp 33475 89
all 33476
imp 33477 89
+ 33206 33119
= 0 33479
imp 33480 89
all 33481
imp 33482 89
imp 33483 89
imp 33478 33484
imp 33485 89
imp 33486 33404
imp 33487 89
imp 33488 89
imp 33196 33489
imp 33490 89
imp 33491 89
imp 2766 33492
imp 33493 89
imp 33494 89
all 33495
imp 33496 89
imp 33497 89
all 33498
imp 33499 89
imp 33500 89
all 33501
imp 33502 89
imp 16578 33503
imp 33474 33504
all 33505
all 33506
imp 33507 89
imp 33472 33508
imp 33509 89
imp 33510 89
imp 33467 33511
imp 33512 89
imp 33513 89
imp 33465 33514
imp 33515 89
imp 33516 89
imp 33462 33517
imp 33518 89
imp 3060 1949
imp 33520 89
imp 33521 89
imp 740 33522
imp 33523 89
imp 1614 33524
imp 1599 33525
imp 1584 33526
imp 33104 33527
all 33528
all 33529
all 33530
all 33531
s 15415
s 33533
+ 33534 1
= 33535 33123
imp 33536 89
all 33537
imp 33538 89
+ 33128 33533
= 517 33540
imp 33541 89
all 33542
imp 33543 89
imp 33544 89
imp 33539 33545
imp 33546 89
= 2007 2749
imp 33548 89
all 33549
imp 33550 89
+ 2754 524
= 17 33552
imp 33553 89
all 33554
imp 33555 89
imp 33556 89
imp 33551 33557
imp 33558 89
imp 33559 89
imp 33148 33560
imp 33561 89
imp 33562 89
imp 33547 33563
imp 33564 89
imp 33565 89
imp 33532 33566
imp 33567 89
imp 33568 89
all 33569
imp 33570 89
imp 33571 89
all 33572
imp 33573 89
imp 33574 89
all 33575
imp 33576 89
imp 33577 89
all 33578
imp 33579 89
imp 33580 89
all 33581
imp 33582 89
imp 33583 89
all 33584
imp 33585 89
imp 33519 33586
imp 33460 33587
= 1 524
imp 742 33589
imp 741 33590
imp 33591 33432
imp 33592 89
imp 33593 89
imp 740 33594
imp 33595 89
imp 33366 33596
imp 33354 33597
imp 33342 33598
imp 33327 33599
all 33600
all 33601
all 33602
all 33603
= 6343 0
imp 33605 739
= 6343 51
imp 33607 4788
= 6343 747
imp 33609 749
= 752 33473
imp 33611 89
all 33612
imp 33613 89
imp 33614 758
s 2840
= 33616 6
= 33535 33201
imp 33618 89
all 33619
imp 33620 89
+ 33206 33533
= 0 33622
imp 33623 89
all 33624
imp 33625 89
imp 33626 89
imp 33621 33627
imp 33628 89
imp 33629 33404
imp 33630 89
imp 33631 89
imp 33196 33632
imp 33633 89
imp 33634 89
imp 2766 33635
imp 33636 89
imp 33637 89
all 33638
imp 33639 89
imp 33640 89
all 33641
imp 33642 89
imp 33643 89
all 33644
imp 33645 89
imp 761 33646
imp 33617 33647
all 33648
all 33649
imp 33650 89
imp 33615 33651
imp 33652 89
imp 33653 89
imp 33610 33654
imp 33655 89
imp 33656 89
imp 33608 33657
imp 33658 89
imp 33659 89
imp 33606 33660
imp 33661 89
imp 2958 1949
imp 33663 89
imp 33664 89
imp 740 33665
imp 33666 89
imp 1614 33667
imp 1599 33668
imp 1584 33669
imp 33104 33670
all 33671
all 33672
all 33673
all 33674
= 3212 33123
imp 33676 89
all 33677
imp 33678 89
+ 33128 3210
= 517 33680
imp 33681 89
all 33682
imp 33683 89
imp 33684 89
imp 33679 33685
imp 33686 89
= 772 15487
imp 33688 89
all 33689
imp 33690 89
+ 15492 695
= 132 33692
imp 33693 89
all 33694
imp 33695 89
imp 33696 89
imp 33691 33697
imp 33698 89
imp 33699 33560
imp 33700 89
imp 33701 89
imp 33687 33702
imp 33703 89
imp 33704 89
imp 33675 33705
imp 33706 89
imp 33707 89
all 33708
imp 33709 89
imp 33710 89
all 33711
imp 33712 89
imp 33713 89
all 33714
imp 33715 89
imp 33716 89
all 33717
imp 33718 89
imp 33719 89
all 33720
imp 33721 89
imp 33722 89
all 33723
imp 33724 89
imp 33662 33725
imp 33604 33726
all 33727
= 1 695
imp 742 33729
imp 741 33730
imp 33731 33432
imp 33732 89
imp 33733 89
imp 740 33734
imp 33735 89
imp 33366 33736
imp 33354 33737
imp 33342 33738
imp 33327 33739
all 33740
all 33741
all 33742
all 33743
imp 741 8126
imp 33196 33407
imp 33746 89
imp 33747 89
imp 2766 33748
imp 33749 89
imp 33750 89
all 33751
imp 33752 89
imp 33753 89
all 33754
imp 33755 89
imp 33756 89
all 33757
imp 33758 89
imp 761 33759
imp 760 33760
all 33761
all 33762
imp 33763 89
imp 759 33764
imp 33765 89
imp 33766 89
imp 750 33767
imp 33768 89
imp 33769 89
imp 33745 33770
imp 33771 89
imp 33772 89
imp 740 33773
imp 33774 89
imp 1814 1949
imp 33776 89
imp 33777 89
imp 740 33778
imp 33779 89
imp 1614 33780
imp 1599 33781
imp 1584 33782
imp 33104 33783
all 33784
all 33785
all 33786
all 33787
= 1974 33123
imp 33789 89
all 33790
imp 33791 89
+ 33128 762
= 517 33793
imp 33794 89
all 33795
imp 33796 89
imp 33797 89
imp 33792 33798
imp 33799 89
imp 33800 33702
imp 33801 89
imp 33802 89
imp 33788 33803
imp 33804 89
imp 33805 89
all 33806
imp 33807 89
imp 33808 89
all 33809
imp 33810 89
imp 33811 89
all 33812
imp 33813 89
imp 33814 89
all 33815
imp 33816 89
imp 33817 89
all 33818
imp 33819 89
imp 33820 89
all 33821
imp 33822 89
imp 33775 33823
imp 33744 33824
all 33825
all 33826
= 1 762
imp 742 33828
imp 741 33829
imp 33830 33432
imp 33831 89
imp 33832 89
imp 740 33833
imp 33834 89
imp 33366 33835
imp 33354 33836
imp 33342 33837
imp 1209 33838
all 33839
all 33840
all 33841
all 33842
imp 3517 1949
imp 33844 89
imp 33845 89
imp 740 33846
imp 33847 89
imp 1614 33848
imp 1599 33849
imp 1584 33850
imp 1959 33851
all 33852
all 33853
all 33854
all 33855
imp 33856 2029
imp 33857 89
imp 33858 89
all 33859
imp 33860 89
imp 33861 89
all 33862
imp 33863 89
imp 33864 89
all 33865
imp 33866 89
imp 33867 89
all 33868
imp 33869 89
imp 33870 89
all 33871
imp 33872 89
imp 33873 89
all 33874
imp 33875 89
imp 33437 33876
imp 33843 33877
all 33878
all 33879
all 33880
= 0 1653
imp 33882 89
all 33883
imp 33884 89
imp 33885 89
imp 1652 33886
imp 33887 89
= 0 1689
imp 33889 89
all 33890
imp 33891 89
imp 33892 89
imp 1688 33893
imp 33894 89
= 0 1725
imp 33896 89
all 33897
imp 33898 89
imp 33899 89
imp 1724 33900
imp 33901 89
imp 33902 89
imp 33265 33903
imp 33904 89
imp 33905 89
imp 33253 33906
imp 33907 89
imp 33908 89
imp 33895 33909
imp 33910 89
imp 33911 89
imp 33226 33912
imp 33913 89
imp 33914 89
imp 33379 33915
imp 33916 89
imp 33917 89
imp 770 33918
imp 33919 89
imp 33920 89
imp 766 33921
imp 33922 89
imp 33923 89
all 33924
imp 33925 89
imp 33926 89
all 33927
imp 33928 89
imp 33929 89
all 33930
imp 33931 89
imp 761 33932
imp 760 33933
all 33934
all 33935
imp 33936 89
imp 759 33937
imp 33938 89
imp 33939 89
imp 750 33940
imp 33941 89
imp 33942 89
imp 1830 33943
imp 33944 89
imp 33945 89
imp 740 33946
imp 33947 89
imp 33888 33948
imp 33354 33949
imp 33342 33950
imp 1209 33951
all 33952
all 33953
all 33954
all 33955
= 0 1862
imp 33957 89
all 33958
imp 33959 89
imp 33960 89
imp 1860 33961
imp 33962 89
= 0 1901
imp 33964 89
all 33965
imp 33966 89
imp 33967 89
imp 1899 33968
imp 33969 89
imp 33970 89
imp 33265 33971
imp 33972 89
imp 33973 89
imp 33253 33974
imp 33975 89
imp 33976 89
imp 33963 33977
imp 33978 89
imp 33979 89
imp 33226 33980
imp 33981 89
imp 33982 89
imp 33379 33983
imp 33984 89
imp 33985 89
imp 770 33986
imp 33987 89
imp 33988 89
imp 766 33989
imp 33990 89
imp 33991 89
all 33992
imp 33993 89
imp 33994 89
all 33995
imp 33996 89
imp 33997 89
all 33998
imp 33999 89
imp 761 34000
imp 760 34001
all 34002
all 34003
imp 34004 89
imp 759 34005
imp 34006 89
imp 34007 89
imp 750 34008
imp 34009 89
imp 34010 89
imp 33447 34011
imp 34012 89
imp 34013 89
imp 740 34014
imp 34015 89
imp 1394 1949
imp 34017 89
imp 34018 89
imp 740 34019
imp 34020 89
imp 1614 34021
imp 1599 34022
imp 1584 34023
imp 1959 34024
all 34025
all 34026
all 34027
all 34028
imp 34029 2029
imp 34030 89
imp 34031 89
all 34032
imp 34033 89
imp 34034 89
all 34035
imp 34036 89
imp 34037 89
all 34038
imp 34039 89
imp 34040 89
all 34041
imp 34042 89
imp 34043 89
all 34044
imp 34045 89
imp 34046 89
all 34047
imp 34048 89
imp 34016 34049
imp 33956 34050
all 34051
all 34052
all 34053
all 34054
imp 33265 1733
imp 34056 89
imp 34057 89
imp 33253 34058
imp 34059 89
imp 34060 89
imp 1696 34061
imp 34062 89
imp 34063 89
imp 33226 34064
imp 34065 89
imp 34066 89
imp 33379 34067
imp 34068 89
imp 34069 89
imp 770 34070
imp 34071 89
imp 34072 89
imp 766 34073
imp 34074 89
imp 34075 89
all 34076
imp 34077 89
imp 34078 89
all 34079
imp 34080 89
imp 34081 89
all 34082
imp 34083 89
imp 761 34084
imp 760 34085
all 34086
all 34087
imp 34088 89
imp 759 34089
imp 34090 89
imp 34091 89
imp 750 34092
imp 34093 89
imp 34094 89
imp 33105 34095
imp 34096 89
imp 34097 89
imp 740 34098
imp 34099 89
imp 1660 34100
imp 33354 34101
imp 33342 34102
imp 1209 34103
all 34104
all 34105
all 34106
all 34107
imp 33265 1909
imp 34109 89
imp 34110 89
imp 33253 34111
imp 34112 89
imp 34113 89
imp 1869 34114
imp 34115 89
imp 34116 89
imp 33226 34117
imp 34118 89
imp 34119 89
imp 33379 34120
imp 34121 89
imp 34122 89
imp 770 34123
imp 34124 89
imp 34125 89
imp 766 34126
imp 34127 89
imp 34128 89
all 34129
imp 34130 89
imp 34131 89
all 34132
imp 34133 89
imp 34134 89
all 34135
imp 34136 89
imp 761 34137
imp 760 34138
all 34139
all 34140
imp 34141 89
imp 759 34142
imp 34143 89
imp 34144 89
imp 750 34145
imp 34146 89
imp 34147 89
imp 33591 34148
imp 34149 89
imp 34150 89
imp 740 34151
imp 34152 89
imp 5052 1949
imp 34154 89
imp 34155 89
imp 740 34156
imp 34157 89
imp 1614 34158
imp 1599 34159
imp 1584 34160
imp 1959 34161
all 34162
all 34163
all 34164
all 34165
imp 34166 2029
imp 34167 89
imp 34168 89
all 34169
imp 34170 89
imp 34171 89
all 34172
imp 34173 89
imp 34174 89
all 34175
imp 34176 89
imp 34177 89
all 34178
imp 34179 89
imp 34180 89
all 34181
imp 34182 89
imp 34183 89
all 34184
imp 34185 89
imp 34153 34186
imp 34108 34187
all 34188
all 34189
all 34190
all 34191
all 34192
= 0 1641
imp 34194 89
all 34195
imp 34196 89
imp 34197 89
imp 1639 34198
imp 34199 89
= 0 1677
imp 34201 89
all 34202
imp 34203 89
imp 34204 89
imp 1676 34205
imp 34206 89
= 0 1713
imp 34208 89
all 34209
imp 34210 89
imp 34211 89
imp 1712 34212
imp 34213 89
imp 34214 1733
imp 34215 89
imp 34216 89
imp 33253 34217
imp 34218 89
imp 34219 89
imp 1696 34220
imp 34221 89
imp 34222 89
imp 34207 34223
imp 34224 89
imp 34225 89
imp 33379 34226
imp 34227 89
imp 34228 89
imp 770 34229
imp 34230 89
imp 34231 89
imp 766 34232
imp 34233 89
imp 34234 89
all 34235
imp 34236 89
imp 34237 89
all 34238
imp 34239 89
imp 34240 89
all 34241
imp 34242 89
imp 761 34243
imp 760 34244
all 34245
all 34246
imp 34247 89
imp 759 34248
imp 34249 89
imp 34250 89
imp 750 34251
imp 34252 89
imp 34253 89
imp 3060 34254
imp 34255 89
imp 34256 89
imp 740 34257
imp 34258 89
imp 1660 34259
imp 34200 34260
imp 33342 34261
imp 1209 34262
all 34263
all 34264
all 34265
all 34266
= 0 1847
imp 34268 89
all 34269
imp 34270 89
imp 34271 89
imp 1846 34272
imp 34273 89
= 0 1886
imp 34275 89
all 34276
imp 34277 89
imp 34278 89
imp 1885 34279
imp 34280 89
imp 34281 1909
imp 34282 89
imp 34283 89
imp 33253 34284
imp 34285 89
imp 34286 89
imp 1869 34287
imp 34288 89
imp 34289 89
imp 34274 34290
imp 34291 89
imp 34292 89
imp 33379 34293
imp 34294 89
imp 34295 89
imp 770 34296
imp 34297 89
imp 34298 89
imp 766 34299
imp 34300 89
imp 34301 89
all 34302
imp 34303 89
imp 34304 89
all 34305
imp 34306 89
imp 34307 89
all 34308
imp 34309 89
imp 761 34310
imp 760 34311
all 34312
all 34313
imp 34314 89
imp 759 34315
imp 34316 89
imp 34317 89
imp 750 34318
imp 34319 89
imp 34320 89
imp 33731 34321
imp 34322 89
imp 34323 89
imp 740 34324
imp 34325 89
imp 746 1949
imp 34327 89
imp 34328 89
imp 740 34329
imp 34330 89
imp 1614 34331
imp 1599 34332
imp 1584 34333
imp 1959 34334
all 34335
all 34336
all 34337
all 34338
imp 34339 2029
imp 34340 89
imp 34341 89
all 34342
imp 34343 89
imp 34344 89
all 34345
imp 34346 89
imp 34347 89
all 34348
imp 34349 89
imp 34350 89
all 34351
imp 34352 89
imp 34353 89
all 34354
imp 34355 89
imp 34356 89
all 34357
imp 34358 89
imp 34326 34359
imp 34267 34360
all 34361
all 34362
all 34363
all 34364
all 34365
all 34366
imp 33253 1736
imp 34368 89
imp 34369 89
imp 1696 34370
imp 34371 89
imp 34372 89
imp 1684 34373
imp 34374 89
imp 34375 89
imp 33379 34376
imp 34377 89
imp 34378 89
imp 770 34379
imp 34380 89
imp 34381 89
imp 766 34382
imp 34383 89
imp 34384 89
all 34385
imp 34386 89
imp 34387 89
all 34388
imp 34389 89
imp 34390 89
all 34391
imp 34392 89
imp 761 34393
imp 760 34394
all 34395
all 34396
imp 34397 89
imp 759 34398
imp 34399 89
imp 34400 89
imp 750 34401
imp 34402 89
imp 34403 89
imp 2958 34404
imp 34405 89
imp 34406 89
imp 740 34407
imp 34408 89
imp 1660 34409
imp 1648 34410
imp 33342 34411
imp 1209 34412
all 34413
all 34414
all 34415
all 34416
imp 33253 1912
imp 34418 89
imp 34419 89
imp 1869 34420
imp 34421 89
imp 34422 89
imp 1854 34423
imp 34424 89
imp 34425 89
imp 33379 34426
imp 34427 89
imp 34428 89
imp 770 34429
imp 34430 89
imp 34431 89
imp 766 34432
imp 34433 89
imp 34434 89
all 34435
imp 34436 89
imp 34437 89
all 34438
imp 34439 89
imp 34440 89
all 34441
imp 34442 89
imp 761 34443
imp 760 34444
all 34445
all 34446
imp 34447 89
imp 759 34448
imp 34449 89
imp 34450 89
imp 750 34451
imp 34452 89
imp 34453 89
imp 33830 34454
imp 34455 89
imp 34456 89
imp 740 34457
imp 34458 89
imp 5402 1949
imp 34460 89
imp 34461 89
imp 740 34462
imp 34463 89
imp 1614 34464
imp 1599 34465
imp 1584 34466
imp 1959 34467
all 34468
all 34469
all 34470
all 34471
imp 34472 2029
imp 34473 89
imp 34474 89
all 34475
imp 34476 89
imp 34477 89
all 34478
imp 34479 89
imp 34480 89
all 34481
imp 34482 89
imp 34483 89
all 34484
imp 34485 89
imp 34486 89
all 34487
imp 34488 89
imp 34489 89
all 34490
imp 34491 89
imp 34459 34492
imp 34417 34493
all 34494
all 34495
all 34496
all 34497
all 34498
all 34499
all 34500
= 0 1626
imp 34502 89
all 34503
imp 34504 89
imp 34505 89
imp 1624 34506
imp 34507 89
= 0 1665
imp 34509 89
all 34510
imp 34511 89
imp 34512 89
imp 1664 34513
imp 34514 89
= 0 1701
imp 34516 89
all 34517
imp 34518 89
imp 34519 89
imp 1700 34520
imp 34521 89
imp 34522 1736
imp 34523 89
imp 34524 89
imp 1696 34525
imp 34526 89
imp 34527 89
imp 1684 34528
imp 34529 89
imp 34530 89
imp 34515 34531
imp 34532 89
imp 34533 89
imp 770 34534
imp 34535 89
imp 34536 89
imp 766 34537
imp 34538 89
imp 34539 89
all 34540
imp 34541 89
imp 34542 89
all 34543
imp 34544 89
imp 34545 89
all 34546
imp 34547 89
imp 761 34548
imp 760 34549
all 34550
all 34551
imp 34552 89
imp 759 34553
imp 34554 89
imp 34555 89
imp 750 34556
imp 34557 89
imp 34558 89
imp 1814 34559
imp 34560 89
imp 34561 89
imp 740 34562
imp 34563 89
imp 1660 34564
imp 1648 34565
imp 34508 34566
imp 1209 34567
all 34568
all 34569
all 34570
all 34571
= 0 1835
imp 34573 89
all 34574
imp 34575 89
imp 34576 89
imp 1834 34577
imp 34578 89
= 0 1874
imp 34580 89
all 34581
imp 34582 89
imp 34583 89
imp 1873 34584
imp 34585 89
imp 34586 1912
imp 34587 89
imp 34588 89
imp 1869 34589
imp 34590 89
imp 34591 89
imp 1854 34592
imp 34593 89
imp 34594 89
imp 34579 34595
imp 34596 89
imp 34597 89
imp 770 34598
imp 34599 89
imp 34600 89
imp 766 34601
imp 34602 89
imp 34603 89
all 34604
imp 34605 89
imp 34606 89
all 34607
imp 34608 89
imp 34609 89
all 34610
imp 34611 89
imp 761 34612
imp 760 34613
all 34614
all 34615
imp 34616 89
imp 759 34617
imp 34618 89
imp 34619 89
imp 750 34620
imp 34621 89
imp 34622 89
imp 1830 34623
imp 34624 89
imp 34625 89
imp 740 34626
imp 34627 89
imp 34628 2049
imp 34572 34629
all 34630
all 34631
all 34632
all 34633
all 34634
all 34635
all 34636
all 34637
imp 3517 1773
imp 34639 89
imp 34640 89
imp 740 34641
imp 34642 89
imp 1660 34643
imp 1648 34644
imp 1633 34645
imp 1209 34646
all 34647
all 34648
all 34649
all 34650
imp 19641 1949
imp 34652 89
imp 34653 89
imp 740 34654
imp 34655 89
imp 1614 34656
imp 1599 34657
imp 1584 34658
imp 1959 34659
all 34660
all 34661
all 34662
all 34663
imp 34664 2029
imp 34665 89
imp 34666 89
all 34667
imp 34668 89
imp 34669 89
all 34670
imp 34671 89
imp 34672 89
all 34673
imp 34674 89
imp 34675 89
all 34676
imp 34677 89
imp 34678 89
all 34679
imp 34680 89
imp 34681 89
all 34682
imp 34683 89
imp 33110 34684
imp 34651 34685
all 34686
all 34687
all 34688
all 34689
all 34690
all 34691
all 34692
all 34693
all 34694
spec 2061 5 4973
spec 34695 0 34696
spec 34638 0 34697
spec 34501 0 34698
spec 34367 0 34699
spec 34193 0 34700
spec 34055 0 34701
spec 33881 0 34702
spec 33827 33175 34703
spec 33728 0 34704
spec 33588 51 34705
= 567 132
imp 34707 89
all 34708
imp 34709 89
spec 186 117 4973
= 823 0
imp 34712 89
all 34713
imp 34714 89
imp 102 11250
imp 34715 34716
= 855 17
imp 34718 89
all 34719
imp 34720 89
= 855 5
imp 34722 89
all 34723
imp 34724 89
imp 113 34725
imp 34721 34726
all 34727
spec 130 288 4973
spec 34728 0 34729
spec 34717 117 34730
mp 33327 34731 4973
mp 8705 34732 8710
mp 34710 34711 34733
intro 34734
dne 34735
intro 34736
intro 34737
intro 34738
intro 34739
gen 34740
gen 34741
gen 34742
gen 34743
mp 33445 34706 34744
= 0 33175
= 221 33185
imp 34747 89
all 34748
imp 34749 89
spec 7732 33175 7733
= 221 751
imp 34752 89
all 34753
imp 34754 89
= 752 5
imp 34756 89
all 34757
imp 34758 89
imp 34759 234
imp 34755 34760
spec 8044 751 8045
spec 34761 33175 34762
= 2 747
imp 34764 89
all 34765
imp 34766 89
spec 8052 747 8053
spec 102 747 4973
mp 34767 34768 34769
mp 34755 34763 34770
= 752 33175
spec 33187 1 4973
+ 751 5
= 34774 1
+ 51 13183
= 1 33185
= 33185 1
+ 13183 51
+ 51 6531
+ 34780 51
= 34781 1
+ 221 51
+ 51 34783
+ 6531 51
+ 51 34785
= 34786 221
= 34785 1
+ 51 6559
+ 51 6562
= 34790 221
refl 34789
law 34792
subst 34791 6559 221 6561 34793
spec 6549 51 6552
subst 34788 34789 13183 34794 34795
refl 34784
law 34797
subst 34787 34783 13183 34796 34798
+ 34780 1
+ 51 6548
= 34800 34801
spec 6550 221 6551
spec 34802 51 34803
subst 34782 34784 34776 34799 34804
s 13183
= 1 34781
+ 13183 0
s 34808
+ 34780 0
s 34810
= 34811 198
add0 13183
law 34813
refl 34809
law 34815
subst 34812 34808 13183 34814 34816
addS 13183 0
law 34818
subst 34782 34809 34806 34817 34819
refl 34779
law 34821
subst 34807 34779 34806 34820 34822
= 33185 198
= 14373 1
s 221
= 1 34785
+ 221 0
s 34828
+ 6531 0
s 34830
= 34831 198
add0 221
law 34833
refl 34829
law 34835
subst 34832 34828 221 34834 34836
addS 221 0
law 34838
subst 34788 34829 34826 34837 34839
refl 34783
law 34841
subst 34827 34783 34826 34840 34842
= 14373 198
refl 33174
law 34845
subst 34844 198 221 6581 34846
subst 34825 34826 34783 34843 34847
subst 34825 34783 13183 34796 34848
refl 33175
law 34850
subst 34824 33174 13183 34849 34851
subst 34778 34806 34779 34823 34852
subst 34778 34779 34776 34805 34853
subst 34777 33175 34776 34854 34851
+ 13174 5
= 34856 1
+ 6649 5
+ 51 34858
= 34859 221
spec 13184 1 13185
refl 13191
law 34862
subst 34860 13182 13183 34861 34863
spec 13192 1 13193
subst 34857 13191 34776 34864 34865
= 34774 13
refl 752
law 34868
subst 34867 751 13174 13236 34869
subst 34775 13190 34776 34866 34870
subst 34775 34776 33175 34855 34871
mp 34772 34773 34872
intro 34873
mp 33189 34771 34874
mp 34750 34751 34875
subst 34777 33175 0 4973 34851
mp 34746 34876 34877
intro 34878
dne 34879
intro 34880
mp 33177 4973 34881
= 51 33175
= 2747 33185
imp 34884 89
all 34885
imp 34886 89
= 2747 5
imp 34888 89
all 34889
imp 34890 89
= 51 1
imp 34892 89
imp 34891 34893
spec 194 51 4973
spec 34894 33175 34895
= 2747 751
imp 34897 89
all 34898
imp 34899 89
imp 34759 34891
imp 34900 34901
= 2747 17
imp 34903 89
all 34904
imp 34905 89
imp 113 34891
imp 34906 34907
all 34908
spec 130 747 4973
spec 34909 751 34910
spec 34902 33175 34911
= 2747 6
imp 34913 89
all 34914
imp 34915 89
imp 234 34916
spec 180 51 4973
spec 34917 747 34918
spec 107 51 4973
mp 4389 34919 34920
mp 34900 34912 34921
mp 33189 34922 34874
mp 34887 34896 34923
subst 34777 33175 51 4973 34851
mp 34883 34924 34925
intro 34926
dne 34927
intro 34928
intro 34929
mp 33181 4973 34930
= 747 33175
= 747 1
imp 34933 89
imp 34759 34934
spec 194 747 4973
spec 34935 33175 34936
mp 33189 34937 34874
subst 34777 33175 747 4973 34851
mp 34932 34938 34939
intro 34940
dne 34941
intro 34942
intro 34943
mp 33184 4973 34944
intro 23155
intro 34946
mp 33191 4973 34947
spec 7732 198 7733
spec 225 1 4973
mp 225 34949 34950
mp 16578 34951 4973
intro 34952
dne 34953
intro 34954
intro 34955
gen 34956
gen 34957
mp 33311 34948 34958
intro 34959
mp 33314 34945 34960
intro 34961
mp 33317 34931 34962
intro 34963
mp 33320 34882 34964
intro 34965
mp 33323 34745 34966
imp 3845 3240
imp 34968 89
imp 34969 89
imp 384 34970
imp 34971 89
imp 34972 89
imp 3685 34973
imp 34974 89
imp 34975 89
all 34976
imp 34977 89
imp 34978 89
all 34979
imp 34980 89
imp 34981 89
all 34982
imp 34983 89
imp 34984 89
all 34985
imp 34986 89
imp 34987 89
all 34988
imp 34989 89
imp 34990 89
all 34991
imp 34992 89
imp 34993 89
all 34994
imp 34995 89
imp 34996 89
all 34997
imp 34998 89
imp 4265 3240
imp 35000 89
imp 35001 89
imp 384 35002
imp 35003 89
imp 35004 89
imp 3530 35005
imp 35006 89
imp 35007 89
all 35008
imp 35009 89
imp 35010 89
all 35011
imp 35012 89
imp 35013 89
all 35014
imp 35015 89
imp 35016 89
all 35017
imp 35018 89
imp 35019 89
all 35020
imp 35021 89
imp 35022 89
all 35023
imp 35024 89
imp 35025 89
all 35026
imp 35027 89
imp 35028 89
all 35029
imp 35030 89
imp 5950 3240
imp 35032 89
imp 35033 89
imp 384 35034
imp 35035 89
imp 35036 89
imp 3288 35037
imp 35038 89
imp 35039 89
all 35040
imp 35041 89
imp 35042 89
all 35043
imp 35044 89
imp 35045 89
all 35046
imp 35047 89
imp 35048 89
all 35049
imp 35050 89
imp 35051 89
all 35052
imp 35053 89
imp 35054 89
all 35055
imp 35056 89
imp 35057 89
all 35058
imp 35059 89
imp 35060 89
all 35061
imp 35062 89
imp 6083 3240
imp 35064 89
imp 35065 89
imp 384 35066
imp 35067 89
imp 35068 89
imp 5065 35069
imp 35070 89
imp 35071 89
all 35072
imp 35073 89
imp 35074 89
all 35075
imp 35076 89
imp 35077 89
all 35078
imp 35079 89
imp 35080 89
all 35081
imp 35082 89
imp 35083 89
all 35084
imp 35085 89
imp 35086 89
all 35087
imp 35088 89
imp 35089 89
all 35090
imp 35091 89
imp 35092 89
all 35093
imp 35094 89
imp 6215 3240
imp 35096 89
imp 35097 89
imp 384 35098
imp 35099 89
imp 35100 89
imp 5241 35101
imp 35102 89
imp 35103 89
all 35104
imp 35105 89
imp 35106 89
all 35107
imp 35108 89
imp 35109 89
all 35110
imp 35111 89
imp 35112 89
all 35113
imp 35114 89
imp 35115 89
all 35116
imp 35117 89
imp 35118 89
all 35119
imp 35120 89
imp 35121 89
all 35122
imp 35123 89
imp 35124 89
all 35125
imp 35126 89
= 16581 2973
imp 35128 89
all 35129
imp 35130 89
+ 2978 16579
= 695 35132
imp 35133 89
all 35134
imp 35135 89
imp 35136 89
imp 35131 35137
imp 35138 89
imp 35139 3240
imp 35140 89
imp 35141 89
imp 384 35142
imp 35143 89
imp 35144 89
imp 5415 35145
imp 35146 89
imp 35147 89
all 35148
imp 35149 89
imp 35150 89
all 35151
imp 35152 89
imp 35153 89
all 35154
imp 35155 89
imp 35156 89
all 35157
imp 35158 89
imp 35159 89
all 35160
imp 35161 89
imp 35162 89
all 35163
imp 35164 89
imp 35165 89
all 35166
imp 35167 89
imp 35168 89
all 35169
imp 35170 89
imp 746 32060
imp 35172 89
imp 35173 89
imp 740 35174
imp 35175 89
imp 2512 35176
imp 2500 35177
imp 32009 35178
imp 2126 35179
all 35180
all 35181
all 35182
all 35183
= 942 6208
imp 35185 89
all 35186
imp 35187 89
imp 35188 89
imp 6207 35189
imp 35190 89
imp 35191 3240
imp 35192 89
imp 35193 89
imp 384 35194
imp 35195 89
imp 35196 89
imp 35184 35197
imp 35198 89
imp 35199 89
all 35200
imp 35201 89
imp 35202 89
all 35203
imp 35204 89
imp 35205 89
all 35206
imp 35207 89
imp 35208 89
all 35209
imp 35210 89
imp 35211 89
all 35212
imp 35213 89
imp 35214 89
all 35215
imp 35216 89
imp 35217 89
all 35218
imp 35219 89
spec 35169 369 4973
imp 5052 32147
imp 35222 89
imp 35223 89
imp 740 35224
imp 35225 89
imp 2512 35226
imp 2500 35227
imp 21939 35228
imp 2126 35229
all 35230
all 35231
all 35232
all 35233
= 6071 17008
imp 35235 89
all 35236
imp 35237 89
+ 17013 6020
= 986 35239
imp 35240 89
all 35241
imp 35242 89
imp 35243 89
imp 35238 35244
imp 35245 89
imp 35246 3240
imp 35247 89
imp 35248 89
imp 384 35249
imp 35250 89
imp 35251 89
imp 35234 35252
imp 35253 89
imp 35254 89
all 35255
imp 35256 89
imp 35257 89
all 35258
imp 35259 89
imp 35260 89
all 35261
imp 35262 89
imp 35263 89
all 35264
imp 35265 89
imp 35266 89
all 35267
imp 35268 89
imp 35269 89
all 35270
imp 35271 89
spec 35218 132 4973
imp 1394 32260
imp 35274 89
imp 35275 89
imp 740 35276
imp 35277 89
imp 2512 35278
imp 32206 35279
imp 22044 35280
imp 2126 35281
all 35282
all 35283
all 35284
all 35285
= 5938 1895
imp 35287 89
all 35288
imp 35289 89
+ 1900 5890
= 979 35291
imp 35292 89
all 35293
imp 35294 89
imp 35295 89
imp 35290 35296
imp 35297 89
= 762 3090
imp 35299 89
all 35300
imp 35301 89
imp 35302 89
imp 3089 35303
imp 35304 89
imp 35305 3237
imp 35306 89
imp 35307 89
imp 35298 35308
imp 35309 89
imp 35310 89
imp 384 35311
imp 35312 89
imp 35313 89
imp 35286 35314
imp 35315 89
imp 35316 89
all 35317
imp 35318 89
imp 35319 89
all 35320
imp 35321 89
imp 35322 89
all 35323
imp 35324 89
imp 35325 89
all 35326
imp 35327 89
imp 35328 89
all 35329
imp 35330 89
spec 35270 117 4973
imp 3517 32359
imp 35333 89
imp 35334 89
imp 740 35335
imp 35336 89
imp 2512 35337
imp 1648 35338
imp 1633 35339
imp 2126 35340
all 35341
all 35342
all 35343
all 35344
= 4253 17023
imp 35346 89
all 35347
imp 35348 89
+ 17028 4251
= 1023 35350
imp 35351 89
all 35352
imp 35353 89
imp 35354 89
imp 35349 35355
imp 35356 89
imp 2986 3237
imp 35358 89
imp 35359 89
imp 35357 35360
imp 35361 89
imp 35362 89
imp 384 35363
imp 35364 89
imp 35365 89
imp 35345 35366
imp 35367 89
imp 35368 89
all 35369
imp 35370 89
imp 35371 89
all 35372
imp 35373 89
imp 35374 89
all 35375
imp 35376 89
imp 35377 89
all 35378
imp 35379 89
spec 35329 17 4973
imp 1814 32470
imp 35382 89
imp 35383 89
imp 740 35384
imp 35385 89
imp 32415 35386
imp 24744 35387
imp 24732 35388
imp 2126 35389
all 35390
all 35391
all 35392
all 35393
= 3833 16643
imp 35395 89
all 35396
imp 35397 89
+ 16648 3831
= 762 35399
imp 35400 89
all 35401
imp 35402 89
imp 35403 89
imp 35398 35404
imp 35405 89
= 221 20333
imp 35407 89
all 35408
imp 35409 89
+ 20338 0
= 524 35411
imp 35412 89
all 35413
imp 35414 89
imp 35415 89
imp 35410 35416
imp 35417 89
= 369 3229
imp 35419 89
all 35420
imp 35421 89
imp 35422 89
imp 3228 35423
imp 35424 89
imp 35425 89
imp 35418 35426
imp 35427 89
imp 35428 89
imp 35406 35429
imp 35430 89
imp 35431 89
imp 384 35432
imp 35433 89
imp 35434 89
imp 35394 35435
imp 35436 89
imp 35437 89
all 35438
imp 35439 89
imp 35440 89
all 35441
imp 35442 89
imp 35443 89
all 35444
imp 35445 89
spec 35378 5 4973
spec 35444 1 4973
imp 33104 18224
all 35449
all 35450
all 35451
all 35452
= 7 51
imp 35454 89
all 35455
imp 35456 89
= 33535 20333
imp 35458 89
all 35459
imp 35460 89
+ 20338 33533
= 524 35462
imp 35463 89
all 35464
imp 35465 89
imp 35466 89
imp 35461 35467
imp 35468 89
= 221 430
imp 35470 89
all 35471
imp 35472 89
+ 16031 0
= 369 35474
imp 35475 89
all 35476
imp 35477 89
imp 35478 89
imp 35473 35479
imp 35480 89
= 2747 32580
imp 35482 89
all 35483
imp 35484 89
+ 32585 51
= 117 35486
imp 35487 89
all 35488
imp 35489 89
imp 35490 89
imp 35485 35491
imp 35492 89
imp 35493 89
imp 35481 35494
imp 35495 89
imp 35496 89
imp 35469 35497
imp 35498 89
imp 35499 89
imp 35457 35500
imp 35501 89
imp 35502 89
imp 35453 35503
imp 35504 89
imp 35505 89
all 35506
imp 35507 89
spec 3252 51 4973
imp 7729 33154
imp 35510 89
imp 35511 89
imp 33118 35512
imp 35513 89
spec 35506 0 4973
mp 33118 4973 4973
mp 7729 4973 7735
mp 33136 4973 4973
mp 33148 4973 4973
mp 2762 35519 4973
intro 35520
mp 33150 35518 35521
intro 35522
mp 33153 35517 35523
intro 35524
mp 35511 35516 35525
intro 35526
mp 35514 35515 35527
intro 35528
mp 35508 35509 35529
intro 35530
mp 3254 35448 35531
intro 35532
mp 35446 35447 35533
intro 35534
mp 35380 35381 35535
intro 35536
mp 35331 35332 35537
intro 35538
mp 35272 35273 35539
intro 35540
mp 35220 35221 35541
intro 35542
intro 35543
mp 33149 4973 16119
intro 35545
dne 35546
mp 2762 35544 35547
intro 35548
intro 35519
intro 35550
mp 33149 4973 35551
intro 35552
dne 35553
mp 33148 35549 35554
intro 35555
mp 33150 4973 4973
intro 35557
intro 35558
mp 33152 4973 35559
intro 35560
dne 35561
mp 33150 35556 35562
intro 35563
intro 35518
intro 35565
mp 33152 4973 35566
intro 35567
dne 35568
mp 33136 35564 35569
intro 35570
mp 33153 4973 4973
intro 35572
intro 35573
mp 33155 4973 35574
intro 35575
dne 35576
mp 33153 35571 35577
intro 35578
intro 35516
intro 35580
mp 33155 4973 35581
intro 35582
dne 35583
mp 33118 35579 35584
intro 35585
mp 33156 35586 4973
mp 35171 4973 35587
intro 35588
gen 35589
mp 33158 4973 35590
intro 35591
dne 35592
mp 35127 4973 35593
intro 35594
gen 35595
mp 33161 4973 35596
intro 35597
dne 35598
mp 35095 4973 35599
intro 35600
gen 35601
mp 33164 4973 35602
intro 35603
dne 35604
mp 35063 4973 35605
intro 35606
gen 35607
mp 33167 4973 35608
intro 35609
dne 35610
mp 35031 4973 35611
intro 35612
gen 35613
mp 33170 4973 35614
intro 35615
dne 35616
mp 34999 4973 35617
intro 35618
gen 35619
mp 33173 34967 35620
intro 35621
dne 35622
intro 35623
gen 35624
gen 35625
mp 3275 33100 35626
intro 35627
imp 1614 1954
imp 1599 35629
imp 1584 35630
imp 33104 35631
all 35632
all 35633
all 35634
all 35635
= 752 33123
imp 35637 89
all 35638
imp 35639 89
+ 33128 747
= 517 35641
imp 35642 89
all 35643
imp 35644 89
imp 35645 89
imp 35640 35646
imp 35647 89
= 221 2749
imp 35649 89
all 35650
imp 35651 89
+ 2754 0
= 17 35653
imp 35654 89
all 35655
imp 35656 89
imp 35657 89
imp 35652 35658
imp 35659 89
imp 35660 89
imp 33148 35661
imp 35662 89
imp 35663 89
imp 35648 35664
imp 35665 89
imp 35666 89
imp 35636 35667
imp 35668 89
imp 35669 89
all 35670
imp 35671 89
imp 35672 89
all 35673
imp 35674 89
imp 35675 89
all 35676
imp 35677 89
imp 35678 89
all 35679
imp 35680 89
imp 35681 89
all 35682
imp 35683 89
imp 35684 89
all 35685
imp 4384 7725
imp 8442 7730
imp 17960 35688
imp 8442 8442
imp 17964 35690
imp 8442 7725
imp 17969 35692
= 752 33201
imp 35694 89
all 35695
imp 35696 89
+ 33206 747
= 0 35698
imp 35699 89
all 35700
imp 35701 89
imp 35702 89
imp 35697 35703
imp 35704 89
= 221 33240
imp 35706 89
all 35707
imp 35708 89
+ 33245 0
= 0 35710
imp 35711 89
all 35712
imp 35713 89
imp 35714 89
imp 35709 35715
imp 35716 89
imp 35717 89
imp 33265 35718
imp 35719 89
imp 35720 89
imp 33253 35721
imp 35722 89
imp 35723 89
imp 33238 35724
imp 35725 89
imp 35726 89
imp 33226 35727
imp 35728 89
imp 35729 89
imp 35705 35730
imp 35731 89
imp 35732 89
imp 33196 35733
imp 35734 89
imp 35735 89
imp 2766 35736
imp 35737 89
imp 35738 89
all 35739
imp 35740 89
imp 35741 89
all 35742
imp 35743 89
imp 35744 89
all 35745
imp 35746 89
imp 16578 35747
imp 17971 35748
all 35749
all 35750
imp 35751 89
imp 35693 35752
imp 35753 89
imp 35754 89
imp 35691 35755
imp 35756 89
imp 35757 89
imp 35689 35758
imp 35759 89
imp 35760 89
imp 35687 35761
imp 35762 89
imp 33745 33432
imp 35764 89
imp 35765 89
imp 740 35766
imp 35767 89
imp 33366 35768
imp 33354 35769
imp 33342 35770
imp 33327 35771
all 35772
all 35773
all 35774
all 35775
imp 8442 3511
imp 17960 35777
imp 35705 33404
imp 35779 89
imp 35780 89
imp 33196 35781
imp 35782 89
imp 35783 89
imp 2766 35784
imp 35785 89
imp 35786 89
all 35787
imp 35788 89
imp 35789 89
all 35790
imp 35791 89
imp 35792 89
all 35793
imp 35794 89
imp 16578 35795
imp 17971 35796
all 35797
all 35798
imp 35799 89
imp 18100 35800
imp 35801 89
imp 35802 89
imp 18099 35803
imp 35804 89
imp 35805 89
imp 35778 35806
imp 35807 89
imp 35808 89
imp 18096 35809
imp 35810 89
imp 35648 33563
imp 35812 89
imp 35813 89
imp 33118 35814
imp 35815 89
imp 35816 89
all 35817
imp 35818 89
imp 35819 89
all 35820
imp 35821 89
imp 35822 89
all 35823
imp 35824 89
imp 35825 89
all 35826
imp 35827 89
imp 35828 89
all 35829
imp 35830 89
imp 35831 89
all 35832
imp 35833 89
imp 35811 35834
imp 33445 35835
imp 17960 4366
imp 761 35795
imp 17971 35838
all 35839
all 35840
imp 35841 89
imp 18166 35842
imp 35843 89
imp 35844 89
imp 18165 35845
imp 35846 89
imp 35847 89
imp 35837 35848
imp 35849 89
imp 35850 89
imp 18162 35851
imp 35852 89
imp 35648 33702
imp 35854 89
imp 35855 89
imp 33532 35856
imp 35857 89
imp 35858 89
all 35859
imp 35860 89
imp 35861 89
all 35862
imp 35863 89
imp 35864 89
all 35865
imp 35866 89
imp 35867 89
all 35868
imp 35869 89
imp 35870 89
all 35871
imp 35872 89
imp 35873 89
all 35874
imp 35875 89
imp 35853 35876
imp 33460 35877
all 35878
imp 741 4788
imp 35880 33770
imp 35881 89
imp 35882 89
imp 740 35883
imp 35884 89
imp 33675 33803
imp 35886 89
imp 35887 89
all 35888
imp 35889 89
imp 35890 89
all 35891
imp 35892 89
imp 35893 89
all 35894
imp 35895 89
imp 35896 89
all 35897
imp 35898 89
imp 35899 89
all 35900
imp 35901 89
imp 35902 89
all 35903
imp 35904 89
imp 35885 35905
imp 33604 35906
all 35907
all 35908
imp 1209 33739
all 35910
all 35911
all 35912
all 35913
imp 1959 33783
all 35915
all 35916
all 35917
all 35918
imp 35919 2029
imp 35920 89
imp 35921 89
all 35922
imp 35923 89
imp 35924 89
all 35925
imp 35926 89
imp 35927 89
all 35928
imp 35929 89
imp 35930 89
all 35931
imp 35932 89
imp 35933 89
all 35934
imp 35935 89
imp 35936 89
all 35937
imp 35938 89
imp 35768 35939
imp 35914 35940
all 35941
all 35942
all 35943
imp 33830 33943
imp 35945 89
imp 35946 89
imp 740 35947
imp 35948 89
imp 33888 35949
imp 33354 35950
imp 33342 35951
imp 1209 35952
all 35953
all 35954
all 35955
all 35956
imp 33367 34011
imp 35958 89
imp 35959 89
imp 740 35960
imp 35961 89
imp 35962 33876
imp 35957 35963
all 35964
all 35965
all 35966
all 35967
imp 1830 34095
imp 35969 89
imp 35970 89
imp 740 35971
imp 35972 89
imp 1660 35973
imp 33354 35974
imp 33342 35975
imp 1209 35976
all 35977
all 35978
all 35979
all 35980
imp 33447 34148
imp 35982 89
imp 35983 89
imp 740 35984
imp 35985 89
imp 35986 34049
imp 35981 35987
all 35988
all 35989
all 35990
all 35991
all 35992
imp 33105 34254
imp 35994 89
imp 35995 89
imp 740 35996
imp 35997 89
imp 1660 35998
imp 34200 35999
imp 33342 36000
imp 1209 36001
all 36002
all 36003
all 36004
all 36005
imp 33591 34321
imp 36007 89
imp 36008 89
imp 740 36009
imp 36010 89
imp 36011 34186
imp 36006 36012
all 36013
all 36014
all 36015
all 36016
all 36017
all 36018
imp 3060 34404
imp 36020 89
imp 36021 89
imp 740 36022
imp 36023 89
imp 1660 36024
imp 1648 36025
imp 33342 36026
imp 1209 36027
all 36028
all 36029
all 36030
all 36031
imp 33731 34454
imp 36033 89
imp 36034 89
imp 740 36035
imp 36036 89
imp 36037 34359
imp 36032 36038
all 36039
all 36040
all 36041
all 36042
all 36043
all 36044
all 36045
imp 2958 34559
imp 36047 89
imp 36048 89
imp 740 36049
imp 36050 89
imp 1660 36051
imp 1648 36052
imp 34508 36053
imp 1209 36054
all 36055
all 36056
all 36057
all 36058
imp 33830 34623
imp 36060 89
imp 36061 89
imp 740 36062
imp 36063 89
imp 36064 34492
imp 36059 36065
all 36066
all 36067
all 36068
all 36069
all 36070
all 36071
all 36072
all 36073
spec 2061 1 4973
spec 2060 0 36075
spec 36074 0 36076
spec 36046 0 36077
spec 36019 0 36078
spec 35993 0 36079
spec 35968 0 36080
spec 35944 0 36081
spec 35909 747 36082
spec 35879 0 36083
spec 35836 0 36084
mp 35776 36085 34744
spec 7732 747 7733
mp 4389 36087 7816
subst 4111 747 0 4973 7813
mp 18862 36088 36089
intro 36090
dne 36091
intro 36092
mp 35687 4973 36093
spec 34894 747 34895
mp 7493 36095 7527
subst 4111 747 51 4973 7813
mp 23101 36096 36097
intro 36098
dne 36099
intro 36100
intro 36101
mp 35689 4973 36102
intro 4973
intro 36104
mp 35691 4973 36105
spec 186 747 4973
imp 34891 34759
imp 17969 36108
= 752 17
imp 36110 89
all 36111
imp 36112 89
imp 113 34759
imp 36113 36114
all 36115
spec 130 751 4973
spec 36116 747 36117
spec 36109 747 36118
mp 17969 36119 4973
mp 7493 36120 7527
mp 17969 36107 36121
intro 36122
dne 36123
intro 36124
intro 36125
mp 35693 4973 36126
mp 35751 36127 34958
intro 36128
mp 35754 36106 36129
intro 36130
mp 35757 36103 36131
intro 36132
mp 35760 36094 36133
intro 36134
mp 35763 36086 36135
imp 2971 3181
imp 36137 89
imp 36138 89
all 36139
imp 36140 89
imp 36141 89
all 36142
imp 36143 89
imp 36144 89
all 36145
imp 36146 89
imp 36147 89
all 36148
imp 36149 89
imp 36150 89
all 36151
imp 36152 89
imp 36153 89
all 36154
imp 36155 89
imp 36156 89
all 36157
imp 36158 89
imp 36159 89
all 36160
imp 36161 89
imp 3685 3181
imp 36163 89
imp 36164 89
all 36165
imp 36166 89
imp 36167 89
all 36168
imp 36169 89
imp 36170 89
all 36171
imp 36172 89
imp 36173 89
all 36174
imp 36175 89
imp 36176 89
all 36177
imp 36178 89
imp 36179 89
all 36180
imp 36181 89
imp 36182 89
all 36183
imp 36184 89
imp 36185 89
all 36186
imp 36187 89
imp 3530 3181
imp 36189 89
imp 36190 89
all 36191
imp 36192 89
imp 36193 89
all 36194
imp 36195 89
imp 36196 89
all 36197
imp 36198 89
imp 36199 89
all 36200
imp 36201 89
imp 36202 89
all 36203
imp 36204 89
imp 36205 89
all 36206
imp 36207 89
imp 36208 89
all 36209
imp 36210 89
imp 36211 89
all 36212
imp 36213 89
imp 3288 3181
imp 36215 89
imp 36216 89
all 36217
imp 36218 89
imp 36219 89
all 36220
imp 36221 89
imp 36222 89
all 36223
imp 36224 89
imp 36225 89
all 36226
imp 36227 89
imp 36228 89
all 36229
imp 36230 89
imp 36231 89
all 36232
imp 36233 89
imp 36234 89
all 36235
imp 36236 89
imp 36237 89
all 36238
imp 36239 89
imp 5065 3181
imp 36241 89
imp 36242 89
all 36243
imp 36244 89
imp 36245 89
all 36246
imp 36247 89
imp 36248 89
all 36249
imp 36250 89
imp 36251 89
all 36252
imp 36253 89
imp 36254 89
all 36255
imp 36256 89
imp 36257 89
all 36258
imp 36259 89
imp 36260 89
all 36261
imp 36262 89
imp 36263 89
all 36264
imp 36265 89
imp 5241 3181
imp 36267 89
imp 36268 89
all 36269
imp 36270 89
imp 36271 89
all 36272
imp 36273 89
imp 36274 89
all 36275
imp 36276 89
imp 36277 89
all 36278
imp 36279 89
imp 36280 89
all 36281
imp 36282 89
imp 36283 89
all 36284
imp 36285 89
imp 36286 89
all 36287
imp 36288 89
imp 36289 89
all 36290
imp 36291 89
imp 5052 32060
imp 36293 89
imp 36294 89
imp 740 36295
imp 36296 89
imp 2512 36297
imp 2500 36298
imp 32009 36299
imp 2126 36300
all 36301
all 36302
all 36303
all 36304
= 942 3152
imp 36306 89
all 36307
imp 36308 89
imp 36309 89
imp 3151 36310
imp 36311 89
imp 36312 3175
imp 36313 89
imp 36314 89
imp 384 36315
imp 36316 89
imp 36317 89
imp 36305 36318
imp 36319 89
imp 36320 89
all 36321
imp 36322 89
imp 36323 89
all 36324
imp 36325 89
imp 36326 89
all 36327
imp 36328 89
imp 36329 89
all 36330
imp 36331 89
imp 36332 89
all 36333
imp 36334 89
imp 36335 89
all 36336
imp 36337 89
imp 36338 89
all 36339
imp 36340 89
spec 36290 369 4973
imp 1394 32147
imp 36343 89
imp 36344 89
imp 740 36345
imp 36346 89
imp 2512 36347
imp 2500 36348
imp 21939 36349
imp 2126 36350
all 36351
all 36352
all 36353
all 36354
= 752 17008
imp 36356 89
all 36357
imp 36358 89
+ 17013 747
= 986 36360
imp 36361 89
all 36362
imp 36363 89
imp 36364 89
imp 36359 36365
imp 36366 89
imp 36367 3175
imp 36368 89
imp 36369 89
imp 384 36370
imp 36371 89
imp 36372 89
imp 36355 36373
imp 36374 89
imp 36375 89
all 36376
imp 36377 89
imp 36378 89
all 36379
imp 36380 89
imp 36381 89
all 36382
imp 36383 89
imp 36384 89
all 36385
imp 36386 89
imp 36387 89
all 36388
imp 36389 89
imp 36390 89
all 36391
imp 36392 89
spec 36339 132 4973
imp 3517 32260
imp 36395 89
imp 36396 89
imp 740 36397
imp 36398 89
imp 2512 36399
imp 32206 36400
imp 22044 36401
imp 2126 36402
all 36403
all 36404
all 36405
all 36406
= 752 1895
imp 36408 89
all 36409
imp 36410 89
+ 1900 747
= 979 36412
imp 36413 89
all 36414
imp 36415 89
imp 36416 89
imp 36411 36417
imp 36418 89
imp 35305 3172
imp 36420 89
imp 36421 89
imp 36419 36422
imp 36423 89
imp 36424 89
imp 384 36425
imp 36426 89
imp 36427 89
imp 36407 36428
imp 36429 89
imp 36430 89
all 36431
imp 36432 89
imp 36433 89
all 36434
imp 36435 89
imp 36436 89
all 36437
imp 36438 89
imp 36439 89
all 36440
imp 36441 89
imp 36442 89
all 36443
imp 36444 89
spec 36391 117 4973
imp 1814 32359
imp 36447 89
imp 36448 89
imp 740 36449
imp 36450 89
imp 2512 36451
imp 1648 36452
imp 1633 36453
imp 2126 36454
all 36455
all 36456
all 36457
all 36458
= 752 17023
imp 36460 89
all 36461
imp 36462 89
+ 17028 747
= 1023 36464
imp 36465 89
all 36466
imp 36467 89
imp 36468 89
imp 36463 36469
imp 36470 89
imp 2986 3172
imp 36472 89
imp 36473 89
imp 36471 36474
imp 36475 89
imp 36476 89
imp 384 36477
imp 36478 89
imp 36479 89
imp 36459 36480
imp 36481 89
imp 36482 89
all 36483
imp 36484 89
imp 36485 89
all 36486
imp 36487 89
imp 36488 89
all 36489
imp 36490 89
imp 36491 89
all 36492
imp 36493 89
spec 36443 17 4973
imp 2958 32470
imp 36496 89
imp 36497 89
imp 740 36498
imp 36499 89
imp 32415 36500
imp 24744 36501
imp 24732 36502
imp 2126 36503
all 36504
all 36505
all 36506
all 36507
= 752 16643
imp 36509 89
all 36510
imp 36511 89
+ 16648 747
= 762 36513
imp 36514 89
all 36515
imp 36516 89
imp 36517 89
imp 36512 36518
imp 36519 89
= 369 3164
imp 36521 89
all 36522
imp 36523 89
imp 36524 89
imp 3163 36525
imp 36526 89
imp 36527 89
imp 35418 36528
imp 36529 89
imp 36530 89
imp 36520 36531
imp 36532 89
imp 36533 89
imp 384 36534
imp 36535 89
imp 36536 89
imp 36508 36537
imp 36538 89
imp 36539 89
all 36540
imp 36541 89
imp 36542 89
all 36543
imp 36544 89
imp 36545 89
all 36546
imp 36547 89
spec 36492 5 4973
spec 36546 1 4973
imp 33105 17311
imp 36551 89
imp 36552 89
imp 740 36553
imp 36554 89
imp 16256 36555
imp 17195 36556
imp 17183 36557
imp 33104 36558
all 36559
all 36560
all 36561
all 36562
= 752 20333
imp 36564 89
all 36565
imp 36566 89
+ 20338 747
= 524 36568
imp 36569 89
all 36570
imp 36571 89
imp 36572 89
imp 36567 36573
imp 36574 89
= 221 32580
imp 36576 89
all 36577
imp 36578 89
+ 32585 0
= 117 36580
imp 36581 89
all 36582
imp 36583 89
imp 36584 89
imp 36579 36585
imp 36586 89
imp 36587 89
imp 35481 36588
imp 36589 89
imp 36590 89
imp 36575 36591
imp 36592 89
imp 36593 89
imp 35457 36594
imp 36595 89
imp 36596 89
imp 36563 36597
imp 36598 89
imp 36599 89
all 36600
imp 36601 89
spec 3187 51 4973
imp 7729 35667
imp 36604 89
imp 36605 89
imp 35636 36606
imp 36607 89
spec 36600 0 4973
mp 35636 4973 4973
mp 35648 4973 4973
mp 35660 35519 4973
intro 36612
mp 35663 36611 36613
intro 36614
mp 35666 35517 36615
intro 36616
mp 36605 36610 36617
intro 36618
mp 36608 36609 36619
intro 36620
mp 36602 36603 36621
intro 36622
mp 3189 36550 36623
intro 36624
mp 36548 36549 36625
intro 36626
mp 36494 36495 36627
intro 36628
mp 36445 36446 36629
intro 36630
mp 36393 36394 36631
intro 36632
mp 36341 36342 36633
intro 36634
intro 36635
mp 35660 4973 4973
intro 36637
intro 36638
mp 35662 4973 36639
intro 36640
dne 36641
mp 35660 36636 36642
intro 36643
mp 35662 4973 35551
intro 36645
dne 36646
mp 33148 36644 36647
intro 36648
mp 35663 4973 4973
intro 36650
intro 36651
mp 35665 4973 36652
intro 36653
dne 36654
mp 35663 36649 36655
intro 36656
intro 36611
intro 36658
mp 35665 4973 36659
intro 36660
dne 36661
mp 35648 36657 36662
intro 36663
mp 35666 4973 4973
intro 36665
intro 36666
mp 35668 4973 36667
intro 36668
dne 36669
mp 35666 36664 36670
intro 36671
intro 36610
intro 36673
mp 35668 4973 36674
intro 36675
dne 36676
mp 35636 36672 36677
intro 36678
mp 35669 36679 4973
mp 36292 4973 36680
intro 36681
gen 36682
mp 35671 4973 36683
intro 36684
dne 36685
mp 36266 4973 36686
intro 36687
gen 36688
mp 35674 4973 36689
intro 36690
dne 36691
mp 36240 4973 36692
intro 36693
gen 36694
mp 35677 4973 36695
intro 36696
dne 36697
mp 36214 4973 36698
intro 36699
gen 36700
mp 35680 4973 36701
intro 36702
dne 36703
mp 36188 4973 36704
intro 36705
gen 36706
mp 35683 4973 36707
intro 36708
dne 36709
mp 36162 4973 36710
intro 36711
gen 36712
mp 35686 36136 36713
intro 36714
dne 36715
intro 36716
gen 36717
mp 3209 35628 36718
intro 36719
= 2747 33123
imp 36721 89
all 36722
imp 36723 89
+ 33128 51
= 517 36725
imp 36726 89
all 36727
imp 36728 89
imp 36729 89
imp 36724 36730
imp 36731 89
imp 36732 33563
imp 36733 89
imp 36734 89
imp 35636 36735
imp 36736 89
imp 36737 89
all 36738
imp 36739 89
imp 36740 89
all 36741
imp 36742 89
imp 36743 89
all 36744
imp 36745 89
imp 36746 89
all 36747
imp 36748 89
imp 36749 89
all 36750
imp 36751 89
imp 36752 89
all 36753
= 1 1
imp 8442 36755
imp 23099 36756
= 2747 33201
imp 36758 89
all 36759
imp 36760 89
+ 33206 51
= 0 36762
imp 36763 89
all 36764
imp 36765 89
imp 36766 89
imp 36761 36767
imp 36768 89
imp 36769 33404
imp 36770 89
imp 36771 89
imp 33196 36772
imp 36773 89
imp 36774 89
imp 2766 36775
imp 36776 89
imp 36777 89
all 36778
imp 36779 89
imp 36780 89
all 36781
imp 36782 89
imp 36783 89
all 36784
imp 36785 89
imp 16578 36786
imp 23108 36787
all 36788
all 36789
imp 36790 89
imp 23238 36791
imp 36792 89
imp 36793 89
imp 23237 36794
imp 36795 89
imp 36796 89
imp 36757 36797
imp 36798 89
imp 36799 89
imp 23235 36800
imp 36801 89
imp 23099 35777
imp 36803 36797
imp 36804 89
imp 36805 89
imp 23235 36806
imp 36807 89
imp 33118 36735
imp 36809 89
imp 36810 89
all 36811
imp 36812 89
imp 36813 89
all 36814
imp 36815 89
imp 36816 89
all 36817
imp 36818 89
imp 36819 89
all 36820
imp 36821 89
imp 36822 89
all 36823
imp 36824 89
imp 36825 89
all 36826
imp 36827 89
imp 36808 36828
imp 33445 36829
imp 23099 4366
imp 761 36786
imp 23108 36832
all 36833
all 36834
imp 36835 89
imp 23303 36836
imp 36837 89
imp 36838 89
imp 23302 36839
imp 36840 89
imp 36841 89
imp 36831 36842
imp 36843 89
imp 36844 89
imp 23300 36845
imp 36846 89
imp 36732 33702
imp 36848 89
imp 36849 89
imp 33532 36850
imp 36851 89
imp 36852 89
all 36853
imp 36854 89
imp 36855 89
all 36856
imp 36857 89
imp 36858 89
all 36859
imp 36860 89
imp 36861 89
all 36862
imp 36863 89
imp 36864 89
all 36865
imp 36866 89
imp 36867 89
all 36868
imp 36869 89
imp 36847 36870
imp 33460 36871
all 36872
spec 35909 51 36082
spec 36873 0 36874
spec 36830 1 36875
mp 35776 36876 34744
subst 757 51 0 4973 23155
mp 7725 7736 36878
intro 36879
dne 36880
intro 36881
mp 23235 4973 36882
intro 7104
intro 36884
mp 36757 4973 36885
mp 23101 36096 4973
intro 36887
dne 36888
intro 36889
intro 36890
mp 23237 4973 36891
imp 234 34759
imp 23106 36893
spec 36116 51 36117
spec 36894 747 36895
mp 23106 36896 4973
mp 4389 36897 34920
mp 17969 36107 36898
intro 36899
dne 36900
intro 36901
intro 36902
mp 23238 4973 36903
mp 36790 36904 34958
intro 36905
mp 36793 36892 36906
intro 36907
mp 36796 36886 36908
intro 36909
mp 36799 36883 36910
intro 36911
mp 36802 36877 36912
imp 3085 6367
imp 36914 89
imp 36915 89
imp 384 36916
imp 36917 89
imp 36918 89
imp 2971 36919
imp 36920 89
imp 36921 89
all 36922
imp 36923 89
imp 36924 89
all 36925
imp 36926 89
imp 36927 89
all 36928
imp 36929 89
imp 36930 89
all 36931
imp 36932 89
imp 36933 89
all 36934
imp 36935 89
imp 36936 89
all 36937
imp 36938 89
imp 36939 89
all 36940
imp 36941 89
imp 36942 89
all 36943
imp 36944 89
imp 3097 5105
imp 36946 89
imp 36947 89
imp 3085 36948
imp 36949 89
imp 36950 89
imp 384 36951
imp 36952 89
imp 36953 89
imp 3685 36954
imp 36955 89
imp 36956 89
all 36957
imp 36958 89
imp 36959 89
all 36960
imp 36961 89
imp 36962 89
all 36963
imp 36964 89
imp 36965 89
all 36966
imp 36967 89
imp 36968 89
all 36969
imp 36970 89
imp 36971 89
all 36972
imp 36973 89
imp 36974 89
all 36975
imp 36976 89
imp 36977 89
all 36978
imp 36979 89
imp 3097 19369
imp 36981 89
imp 36982 89
imp 3085 36983
imp 36984 89
imp 36985 89
imp 384 36986
imp 36987 89
imp 36988 89
imp 3530 36989
imp 36990 89
imp 36991 89
all 36992
imp 36993 89
imp 36994 89
all 36995
imp 36996 89
imp 36997 89
all 36998
imp 36999 89
imp 37000 89
all 37001
imp 37002 89
imp 37003 89
all 37004
imp 37005 89
imp 37006 89
all 37007
imp 37008 89
imp 37009 89
all 37010
imp 37011 89
imp 37012 89
all 37013
imp 37014 89
imp 3097 19470
imp 37016 89
imp 37017 89
imp 3085 37018
imp 37019 89
imp 37020 89
imp 384 37021
imp 37022 89
imp 37023 89
imp 3288 37024
imp 37025 89
imp 37026 89
all 37027
imp 37028 89
imp 37029 89
all 37030
imp 37031 89
imp 37032 89
all 37033
imp 37034 89
imp 37035 89
all 37036
imp 37037 89
imp 37038 89
all 37039
imp 37040 89
imp 37041 89
all 37042
imp 37043 89
imp 37044 89
all 37045
imp 37046 89
imp 37047 89
all 37048
imp 37049 89
imp 3097 19597
imp 37051 89
imp 37052 89
imp 3085 37053
imp 37054 89
imp 37055 89
imp 384 37056
imp 37057 89
imp 37058 89
imp 5065 37059
imp 37060 89
imp 37061 89
all 37062
imp 37063 89
imp 37064 89
all 37065
imp 37066 89
imp 37067 89
all 37068
imp 37069 89
imp 37070 89
all 37071
imp 37072 89
imp 37073 89
all 37074
imp 37075 89
imp 37076 89
all 37077
imp 37078 89
imp 37079 89
all 37080
imp 37081 89
imp 37082 89
all 37083
imp 37084 89
imp 3097 19740
imp 37086 89
imp 37087 89
imp 3085 37088
imp 37089 89
imp 37090 89
imp 384 37091
imp 37092 89
imp 37093 89
imp 5241 37094
imp 37095 89
imp 37096 89
all 37097
imp 37098 89
imp 37099 89
all 37100
imp 37101 89
imp 37102 89
all 37103
imp 37104 89
imp 37105 89
all 37106
imp 37107 89
imp 37108 89
all 37109
imp 37110 89
imp 37111 89
all 37112
imp 37113 89
imp 37114 89
all 37115
imp 37116 89
imp 37117 89
all 37118
imp 37119 89
= 942 3078
imp 37121 89
all 37122
imp 37123 89
imp 37124 89
imp 3077 37125
imp 37126 89
imp 37127 37053
imp 37128 89
imp 37129 89
imp 384 37130
imp 37131 89
imp 37132 89
imp 36305 37133
imp 37134 89
imp 37135 89
all 37136
imp 37137 89
imp 37138 89
all 37139
imp 37140 89
imp 37141 89
all 37142
imp 37143 89
imp 37144 89
all 37145
imp 37146 89
imp 37147 89
all 37148
imp 37149 89
imp 37150 89
all 37151
imp 37152 89
imp 37153 89
all 37154
imp 37155 89
spec 37118 369 4973
= 2747 17008
imp 37158 89
all 37159
imp 37160 89
+ 17013 51
= 986 37162
imp 37163 89
all 37164
imp 37165 89
imp 37166 89
imp 37161 37167
imp 37168 89
imp 37169 37018
imp 37170 89
imp 37171 89
imp 384 37172
imp 37173 89
imp 37174 89
imp 36355 37175
imp 37176 89
imp 37177 89
all 37178
imp 37179 89
imp 37180 89
all 37181
imp 37182 89
imp 37183 89
all 37184
imp 37185 89
imp 37186 89
all 37187
imp 37188 89
imp 37189 89
all 37190
imp 37191 89
imp 37192 89
all 37193
imp 37194 89
spec 37154 132 4973
= 2747 1895
imp 37197 89
all 37198
imp 37199 89
+ 1900 51
= 979 37201
imp 37202 89
all 37203
imp 37204 89
imp 37205 89
imp 37200 37206
imp 37207 89
imp 35305 19369
imp 37209 89
imp 37210 89
imp 37208 37211
imp 37212 89
imp 37213 89
imp 384 37214
imp 37215 89
imp 37216 89
imp 36407 37217
imp 37218 89
imp 37219 89
all 37220
imp 37221 89
imp 37222 89
all 37223
imp 37224 89
imp 37225 89
all 37226
imp 37227 89
imp 37228 89
all 37229
imp 37230 89
imp 37231 89
all 37232
imp 37233 89
spec 37193 117 4973
= 2747 17023
imp 37236 89
all 37237
imp 37238 89
+ 17028 51
= 1023 37240
imp 37241 89
all 37242
imp 37243 89
imp 37244 89
imp 37239 37245
imp 37246 89
imp 2986 5105
imp 37248 89
imp 37249 89
imp 37247 37250
imp 37251 89
imp 37252 89
imp 384 37253
imp 37254 89
imp 37255 89
imp 36459 37256
imp 37257 89
imp 37258 89
all 37259
imp 37260 89
imp 37261 89
all 37262
imp 37263 89
imp 37264 89
all 37265
imp 37266 89
imp 37267 89
all 37268
imp 37269 89
spec 37232 17 4973
= 2747 16643
imp 37272 89
all 37273
imp 37274 89
+ 16648 51
= 762 37276
imp 37277 89
all 37278
imp 37279 89
imp 37280 89
imp 37275 37281
imp 37282 89
= 369 3323
imp 37284 89
all 37285
imp 37286 89
imp 37287 89
imp 3322 37288
imp 37289 89
imp 37290 89
imp 35418 37291
imp 37292 89
imp 37293 89
imp 37283 37294
imp 37295 89
imp 37296 89
imp 384 37297
imp 37298 89
imp 37299 89
imp 36508 37300
imp 37301 89
imp 37302 89
all 37303
imp 37304 89
imp 37305 89
all 37306
imp 37307 89
imp 37308 89
all 37309
imp 37310 89
spec 37268 5 4973
spec 37309 1 4973
= 2747 20333
imp 37314 89
all 37315
imp 37316 89
+ 20338 51
= 524 37318
imp 37319 89
all 37320
imp 37321 89
imp 37322 89
imp 37317 37323
imp 37324 89
= 772 32580
imp 37326 89
all 37327
imp 37328 89
+ 32585 695
= 117 37330
imp 37331 89
all 37332
imp 37333 89
imp 37334 89
imp 37329 37335
imp 37336 89
imp 37337 89
imp 35481 37338
imp 37339 89
imp 37340 89
imp 37325 37341
imp 37342 89
imp 37343 89
imp 35457 37344
imp 37345 89
imp 37346 89
imp 36563 37347
imp 37348 89
imp 37349 89
all 37350
imp 37351 89
spec 3125 51 4973
imp 7729 36735
imp 37354 89
imp 37355 89
imp 35636 37356
imp 37357 89
spec 37350 0 4973
mp 36732 4973 4973
mp 33559 35519 4973
intro 37361
mp 33562 37360 37362
intro 37363
mp 36734 35517 37364
intro 37365
mp 37355 36610 37366
intro 37367
mp 37358 37359 37368
intro 37369
mp 37352 37353 37370
intro 37371
mp 3127 37313 37372
intro 37373
mp 37311 37312 37374
intro 37375
mp 37270 37271 37376
intro 37377
mp 37234 37235 37378
intro 37379
mp 37195 37196 37380
intro 37381
mp 37156 37157 37382
intro 37383
intro 37384
mp 33559 4973 4973
intro 37386
intro 37387
mp 33561 4973 37388
intro 37389
dne 37390
mp 33559 37385 37391
intro 37392
mp 33561 4973 35551
intro 37394
dne 37395
mp 33148 37393 37396
intro 37397
mp 33562 4973 4973
intro 37399
intro 37400
mp 36733 4973 37401
intro 37402
dne 37403
mp 33562 37398 37404
intro 37405
intro 37360
intro 37407
mp 36733 4973 37408
intro 37409
dne 37410
mp 36732 37406 37411
intro 37412
mp 36734 4973 4973
intro 37414
intro 37415
mp 36736 4973 37416
intro 37417
dne 37418
mp 36734 37413 37419
intro 37420
mp 36736 4973 36674
intro 37422
dne 37423
mp 35636 37421 37424
intro 37425
mp 36737 37426 4973
mp 37120 4973 37427
intro 37428
gen 37429
mp 36739 4973 37430
intro 37431
dne 37432
mp 37085 4973 37433
intro 37434
gen 37435
mp 36742 4973 37436
intro 37437
dne 37438
mp 37050 4973 37439
intro 37440
gen 37441
mp 36745 4973 37442
intro 37443
dne 37444
mp 37015 4973 37445
intro 37446
gen 37447
mp 36748 4973 37448
intro 37449
dne 37450
mp 36980 4973 37451
intro 37452
gen 37453
mp 36751 4973 37454
intro 37455
dne 37456
mp 36945 4973 37457
intro 37458
gen 37459
mp 36754 36913 37460
intro 37461
dne 37462
intro 37463
gen 37464
mp 3147 36720 37465
intro 37466
= 221 33123
imp 37468 89
all 37469
imp 37470 89
+ 33128 0
= 517 37472
imp 37473 89
all 37474
imp 37475 89
imp 37476 89
imp 37471 37477
imp 37478 89
= 2007 15487
imp 37480 89
all 37481
imp 37482 89
+ 15492 524
= 132 37484
imp 37485 89
all 37486
imp 37487 89
imp 37488 89
imp 37483 37489
imp 37490 89
+ 15299 1
= 37492 2749
imp 37493 89
all 37494
imp 37495 89
+ 2754 2006
= 17 37497
imp 37498 89
all 37499
imp 37500 89
imp 37501 89
imp 37496 37502
imp 37503 89
imp 37504 89
imp 37491 37505
imp 37506 89
imp 37507 89
imp 37479 37508
imp 37509 89
imp 37510 89
imp 33118 37511
imp 37512 89
imp 37513 89
all 37514
imp 37515 89
imp 37516 89
all 37517
imp 37518 89
imp 37519 89
all 37520
imp 37521 89
imp 37522 89
all 37523
imp 37524 89
imp 37525 89
all 37526
imp 37527 89
imp 37528 89
all 37529
= 198 198
imp 8442 37531
= 198 5
imp 196 37533
imp 7725 37534
= 198 0
imp 196 37536
imp 18862 37537
= 198 51
imp 196 37539
imp 18868 37540
= 17 198
= 221 33201
imp 37543 89
all 37544
imp 37545 89
+ 33206 0
= 0 37547
imp 37548 89
all 37549
imp 37550 89
imp 37551 89
imp 37546 37552
imp 37553 89
+ 14996 1
= 37555 33240
imp 37556 89
all 37557
imp 37558 89
+ 33245 854
= 0 37560
imp 37561 89
all 37562
imp 37563 89
imp 37564 89
imp 37559 37565
imp 37566 89
imp 37567 89
imp 33265 37568
imp 37569 89
imp 37570 89
imp 33253 37571
imp 37572 89
imp 37573 89
imp 33238 37574
imp 37575 89
imp 37576 89
imp 33226 37577
imp 37578 89
imp 37579 89
imp 37554 37580
imp 37581 89
imp 37582 89
imp 33196 37583
imp 37584 89
imp 37585 89
imp 2766 37586
imp 37587 89
imp 37588 89
all 37589
imp 37590 89
imp 37591 89
all 37592
imp 37593 89
imp 37594 89
all 37595
imp 37596 89
imp 37542 37597
imp 18871 37598
all 37599
all 37600
imp 37601 89
imp 37541 37602
imp 37603 89
imp 37604 89
imp 37538 37605
imp 37606 89
imp 37607 89
imp 37535 37608
imp 37609 89
imp 37610 89
imp 37532 37611
imp 37612 89
imp 7725 4366
imp 37554 33404
imp 37615 89
imp 37616 89
imp 33196 37617
imp 37618 89
imp 37619 89
imp 2766 37620
imp 37621 89
imp 37622 89
all 37623
imp 37624 89
imp 37625 89
all 37626
imp 37627 89
imp 37628 89
all 37629
imp 37630 89
imp 761 37631
imp 18871 37632
all 37633
all 37634
imp 37635 89
imp 19082 37636
imp 37637 89
imp 37638 89
imp 19081 37639
imp 37640 89
imp 37641 89
imp 37614 37642
imp 37643 89
imp 37644 89
imp 19079 37645
imp 37646 89
imp 37479 33702
imp 37648 89
imp 37649 89
imp 33532 37650
imp 37651 89
imp 37652 89
all 37653
imp 37654 89
imp 37655 89
all 37656
imp 37657 89
imp 37658 89
all 37659
imp 37660 89
imp 37661 89
all 37662
imp 37663 89
imp 37664 89
all 37665
imp 37666 89
imp 37667 89
all 37668
imp 37669 89
imp 37647 37670
imp 33460 37671
imp 7725 4788
imp 37673 37642
imp 37674 89
imp 37675 89
imp 19079 37676
imp 37677 89
imp 33675 37650
imp 37679 89
imp 37680 89
all 37681
imp 37682 89
imp 37683 89
all 37684
imp 37685 89
imp 37686 89
all 37687
imp 37688 89
imp 37689 89
all 37690
imp 37691 89
imp 37692 89
all 37693
imp 37694 89
imp 37695 89
all 37696
imp 37697 89
imp 37678 37698
imp 33604 37699
all 37700
spec 33827 0 34703
spec 37701 1 37702
spec 37672 198 37703
mp 33445 37704 34744
intro 18755
mp 37532 4973 37706
mp 7725 7736 4973
intro 37708
dne 37709
intro 37710
intro 37711
mp 37535 4973 37712
mp 18862 36088 4973
intro 37714
dne 37715
intro 37716
intro 37717
mp 37538 4973 37718
imp 102 34759
imp 18868 37720
spec 36116 0 36117
spec 37721 747 37722
mp 18868 37723 4973
mp 34767 37724 34769
mp 17969 36107 37725
intro 37726
dne 37727
intro 37728
intro 37729
mp 37541 4973 37730
spec 7732 6 7733
spec 225 5 4973
mp 11935 37732 37733
mp 18871 37734 4973
intro 37735
dne 37736
intro 37737
intro 37738
gen 37739
gen 37740
mp 37601 37731 37741
intro 37742
mp 37604 37719 37743
intro 37744
mp 37607 37713 37745
intro 37746
mp 37610 37707 37747
intro 37748
mp 37613 37705 37749
= 3544 3005
imp 37751 89
all 37752
imp 37753 89
+ 3010 1975
= 132 37755
imp 37756 89
all 37757
imp 37758 89
imp 37759 89
imp 37754 37760
imp 37761 89
imp 37762 89
imp 3391 37763
imp 37764 89
imp 37765 89
imp 2986 37766
imp 37767 89
imp 37768 89
imp 384 37769
imp 37770 89
imp 37771 89
imp 3685 37772
imp 37773 89
imp 37774 89
all 37775
imp 37776 89
imp 37777 89
all 37778
imp 37779 89
imp 37780 89
all 37781
imp 37782 89
imp 37783 89
all 37784
imp 37785 89
imp 37786 89
all 37787
imp 37788 89
imp 37789 89
all 37790
imp 37791 89
imp 37792 89
all 37793
imp 37794 89
imp 37795 89
all 37796
imp 37797 89
= 3428 3005
imp 37799 89
all 37800
imp 37801 89
+ 3010 3304
= 132 37803
imp 37804 89
all 37805
imp 37806 89
imp 37807 89
imp 37802 37808
imp 37809 89
imp 37810 89
imp 3317 37811
imp 37812 89
imp 37813 89
imp 2986 37814
imp 37815 89
imp 37816 89
imp 384 37817
imp 37818 89
imp 37819 89
imp 3530 37820
imp 37821 89
imp 37822 89
all 37823
imp 37824 89
imp 37825 89
all 37826
imp 37827 89
imp 37828 89
all 37829
imp 37830 89
imp 37831 89
all 37832
imp 37833 89
imp 37834 89
all 37835
imp 37836 89
imp 37837 89
all 37838
imp 37839 89
imp 37840 89
all 37841
imp 37842 89
imp 37843 89
all 37844
imp 37845 89
= 3291 3005
imp 37847 89
all 37848
imp 37849 89
+ 3010 3289
= 132 37851
imp 37852 89
all 37853
imp 37854 89
imp 37855 89
imp 37850 37856
imp 37857 89
imp 37858 89
imp 5092 37859
imp 37860 89
imp 37861 89
imp 2986 37862
imp 37863 89
imp 37864 89
imp 384 37865
imp 37866 89
imp 37867 89
imp 3288 37868
imp 37869 89
imp 37870 89
all 37871
imp 37872 89
imp 37873 89
all 37874
imp 37875 89
imp 37876 89
all 37877
imp 37878 89
imp 37879 89
all 37880
imp 37881 89
imp 37882 89
all 37883
imp 37884 89
imp 37885 89
all 37886
imp 37887 89
imp 37888 89
all 37889
imp 37890 89
imp 37891 89
all 37892
imp 37893 89
= 5068 3005
imp 37895 89
all 37896
imp 37897 89
+ 3010 5066
= 132 37899
imp 37900 89
all 37901
imp 37902 89
imp 37903 89
imp 37898 37904
imp 37905 89
imp 37906 89
imp 5267 37907
imp 37908 89
imp 37909 89
imp 2986 37910
imp 37911 89
imp 37912 89
imp 384 37913
imp 37914 89
imp 37915 89
imp 5065 37916
imp 37917 89
imp 37918 89
all 37919
imp 37920 89
imp 37921 89
all 37922
imp 37923 89
imp 37924 89
all 37925
imp 37926 89
imp 37927 89
all 37928
imp 37929 89
imp 37930 89
all 37931
imp 37932 89
imp 37933 89
all 37934
imp 37935 89
imp 37936 89
all 37937
imp 37938 89
imp 37939 89
all 37940
imp 37941 89
= 5243 3005
imp 37943 89
all 37944
imp 37945 89
+ 3010 1955
= 132 37947
imp 37948 89
all 37949
imp 37950 89
imp 37951 89
imp 37946 37952
imp 37953 89
imp 37954 89
imp 19422 37955
imp 37956 89
imp 37957 89
imp 2986 37958
imp 37959 89
imp 37960 89
imp 384 37961
imp 37962 89
imp 37963 89
imp 5241 37964
imp 37965 89
imp 37966 89
all 37967
imp 37968 89
imp 37969 89
all 37970
imp 37971 89
imp 37972 89
all 37973
imp 37974 89
imp 37975 89
all 37976
imp 37977 89
imp 37978 89
all 37979
imp 37980 89
imp 37981 89
all 37982
imp 37983 89
imp 37984 89
all 37985
imp 37986 89
imp 37987 89
all 37988
imp 37989 89
= 5418 3005
imp 37991 89
all 37992
imp 37993 89
+ 3010 5416
= 132 37995
imp 37996 89
all 37997
imp 37998 89
imp 37999 89
imp 37994 38000
imp 38001 89
imp 38002 89
imp 19536 38003
imp 38004 89
imp 38005 89
imp 2986 38006
imp 38007 89
imp 38008 89
imp 384 38009
imp 38010 89
imp 38011 89
imp 5415 38012
imp 38013 89
imp 38014 89
all 38015
imp 38016 89
imp 38017 89
all 38018
imp 38019 89
imp 38020 89
all 38021
imp 38022 89
imp 38023 89
all 38024
imp 38025 89
imp 38026 89
all 38027
imp 38028 89
imp 38029 89
all 38030
imp 38031 89
imp 38032 89
all 38033
imp 38034 89
imp 38035 89
all 38036
imp 38037 89
= 942 2979
imp 38039 89
all 38040
imp 38041 89
imp 38042 89
imp 2977 38043
imp 38044 89
imp 38045 37958
imp 38046 89
imp 38047 89
imp 384 38048
imp 38049 89
imp 38050 89
imp 35184 38051
imp 38052 89
imp 38053 89
all 38054
imp 38055 89
imp 38056 89
all 38057
imp 38058 89
imp 38059 89
all 38060
imp 38061 89
imp 38062 89
all 38063
imp 38064 89
imp 38065 89
all 38066
imp 38067 89
imp 38068 89
all 38069
imp 38070 89
imp 38071 89
all 38072
imp 38073 89
spec 38036 369 4973
= 221 17008
imp 38076 89
all 38077
imp 38078 89
+ 17013 0
= 986 38080
imp 38081 89
all 38082
imp 38083 89
imp 38084 89
imp 38079 38085
imp 38086 89
imp 38087 37910
imp 38088 89
imp 38089 89
imp 384 38090
imp 38091 89
imp 38092 89
imp 35234 38093
imp 38094 89
imp 38095 89
all 38096
imp 38097 89
imp 38098 89
all 38099
imp 38100 89
imp 38101 89
all 38102
imp 38103 89
imp 38104 89
all 38105
imp 38106 89
imp 38107 89
all 38108
imp 38109 89
imp 38110 89
all 38111
imp 38112 89
spec 38072 132 4973
= 221 1895
imp 38115 89
all 38116
imp 38117 89
+ 1900 0
= 979 38119
imp 38120 89
all 38121
imp 38122 89
imp 38123 89
imp 38118 38124
imp 38125 89
= 762 5085
imp 38127 89
all 38128
imp 38129 89
imp 38130 89
imp 5084 38131
imp 38132 89
imp 38133 37859
imp 38134 89
imp 38135 89
imp 38126 38136
imp 38137 89
imp 38138 89
imp 384 38139
imp 38140 89
imp 38141 89
imp 35286 38142
imp 38143 89
imp 38144 89
all 38145
imp 38146 89
imp 38147 89
all 38148
imp 38149 89
imp 38150 89
all 38151
imp 38152 89
imp 38153 89
all 38154
imp 38155 89
imp 38156 89
all 38157
imp 38158 89
spec 38111 117 4973
= 221 17023
imp 38161 89
all 38162
imp 38163 89
+ 17028 0
= 1023 38165
imp 38166 89
all 38167
imp 38168 89
imp 38169 89
imp 38164 38170
imp 38171 89
= 3305 2973
imp 38173 89
all 38174
imp 38175 89
+ 2978 979
= 695 38177
imp 38178 89
all 38179
imp 38180 89
imp 38181 89
imp 38176 38182
imp 38183 89
imp 38184 37811
imp 38185 89
imp 38186 89
imp 38172 38187
imp 38188 89
imp 38189 89
imp 384 38190
imp 38191 89
imp 38192 89
imp 35345 38193
imp 38194 89
imp 38195 89
all 38196
imp 38197 89
imp 38198 89
all 38199
imp 38200 89
imp 38201 89
all 38202
imp 38203 89
imp 38204 89
all 38205
imp 38206 89
spec 38157 17 4973
= 221 16643
imp 38209 89
all 38210
imp 38211 89
+ 16648 0
= 762 38213
imp 38214 89
all 38215
imp 38216 89
imp 38217 89
imp 38212 38218
imp 38219 89
= 3318 20333
imp 38221 89
all 38222
imp 38223 89
+ 20338 1023
= 524 38225
imp 38226 89
all 38227
imp 38228 89
imp 38229 89
imp 38224 38230
imp 38231 89
= 369 37755
imp 38233 89
all 38234
imp 38235 89
imp 38236 89
imp 37754 38237
imp 38238 89
imp 38239 89
imp 38232 38240
imp 38241 89
imp 38242 89
imp 38220 38243
imp 38244 89
imp 38245 89
imp 384 38246
imp 38247 89
imp 38248 89
imp 35394 38249
imp 38250 89
imp 38251 89
all 38252
imp 38253 89
imp 38254 89
all 38255
imp 38256 89
imp 38257 89
all 38258
imp 38259 89
spec 38205 5 4973
spec 38258 1 4973
= 772 430
imp 38263 89
all 38264
imp 38265 89
+ 16031 695
= 369 38267
imp 38268 89
all 38269
imp 38270 89
imp 38271 89
imp 38266 38272
imp 38273 89
+ 15415 1
= 38275 32580
imp 38276 89
all 38277
imp 38278 89
+ 32585 771
= 117 38280
imp 38281 89
all 38282
imp 38283 89
imp 38284 89
imp 38279 38285
imp 38286 89
imp 38287 89
imp 38274 38288
imp 38289 89
imp 38290 89
imp 35418 38291
imp 38292 89
imp 38293 89
imp 35457 38294
imp 38295 89
imp 38296 89
imp 35453 38297
imp 38298 89
imp 38299 89
all 38300
imp 38301 89
spec 3034 51 4973
imp 7729 37511
imp 38304 89
imp 38305 89
imp 33118 38306
imp 38307 89
spec 38300 0 4973
mp 37479 4973 4973
mp 37491 4973 4973
mp 37504 38311 4973
intro 38312
mp 37507 38310 38313
intro 38314
mp 37510 35517 38315
intro 38316
mp 38305 35516 38317
intro 38318
mp 38308 38309 38319
intro 38320
mp 38302 38303 38321
intro 38322
mp 3036 38262 38323
intro 38324
mp 38260 38261 38325
intro 38326
mp 38207 38208 38327
intro 38328
mp 38159 38160 38329
intro 38330
mp 38113 38114 38331
intro 38332
mp 38074 38075 38333
intro 38334
intro 38335
mp 37504 4973 4973
intro 38337
intro 38338
mp 37506 4973 38339
intro 38340
dne 38341
mp 37504 38336 38342
intro 38343
intro 38311
intro 38345
mp 37506 4973 38346
intro 38347
dne 38348
mp 37491 38344 38349
intro 38350
mp 37507 4973 4973
intro 38352
intro 38353
mp 37509 4973 38354
intro 38355
dne 38356
mp 37507 38351 38357
intro 38358
intro 38310
intro 38360
mp 37509 4973 38361
intro 38362
dne 38363
mp 37479 38359 38364
intro 38365
mp 37510 4973 4973
intro 38367
intro 38368
mp 37512 4973 38369
intro 38370
dne 38371
mp 37510 38366 38372
intro 38373
mp 37512 4973 35581
intro 38375
dne 38376
mp 33118 38374 38377
intro 38378
mp 37513 38379 4973
mp 38038 4973 38380
intro 38381
gen 38382
mp 37515 4973 38383
intro 38384
dne 38385
mp 37990 4973 38386
intro 38387
gen 38388
mp 37518 4973 38389
intro 38390
dne 38391
mp 37942 4973 38392
intro 38393
gen 38394
mp 37521 4973 38395
intro 38396
dne 38397
mp 37894 4973 38398
intro 38399
gen 38400
mp 37524 4973 38401
intro 38402
dne 38403
mp 37846 4973 38404
intro 38405
gen 38406
mp 37527 4973 38407
intro 38408
dne 38409
mp 37798 4973 38410
intro 38411
gen 38412
mp 37530 37750 38413
intro 38414
dne 38415
intro 38416
gen 38417
gen 38418
mp 3057 37467 38419
intro 38420
= 670 14947
imp 38422 89
all 38423
imp 38424 89
+ 14952 117
= 17 38426
imp 38427 89
all 38428
imp 38429 89
imp 38430 89
imp 38425 38431
imp 38432 89
imp 38433 89
imp 14944 38434
imp 38435 89
imp 38436 89
imp 2762 38437
imp 38438 89
imp 38439 89
all 38440
imp 38441 89
imp 38442 89
all 38443
imp 38444 89
imp 38445 109
imp 14972 38446
all 38447
all 38448
imp 2953 38449
all 38450
= 567 2749
imp 38452 89
all 38453
imp 38454 89
+ 2754 132
= 17 38456
imp 38457 89
all 38458
imp 38459 89
imp 38460 89
imp 38455 38461
imp 38462 89
imp 38463 89
imp 14611 38464
imp 38465 89
imp 38466 89
imp 2762 38467
imp 38468 89
imp 38469 89
all 38470
imp 38471 89
imp 38472 89
all 38473
imp 38474 89
imp 14622 109
imp 38475 38476
all 38477
all 38478
ind 2953
imp 2766 2883
all 38481
all 38482
imp 38483 2802
imp 38484 89
imp 38485 89
imp 2762 38486
imp 38487 89
imp 38488 89
all 38489
imp 38490 89
imp 38491 89
all 38492
imp 38493 89
imp 38494 757
spec 2815 17 4973
spec 38495 1 38496
mp 14622 38497 4973
subst 3511 1 51 38498 7104
spec 38495 5 38496
mp 38475 38500 4973
subst 4510 51 1 38499 38501
intro 38502
intro 38503
gen 38504
gen 38505
mp 38479 38480 38506
= 17 11375
imp 38508 89
imp 15104 38509
imp 38510 89
imp 38511 89
all 38512
imp 766 15147
all 38514
all 38515
* 2006 5
s 38517
= 670 38518
imp 38519 89
all 38520
imp 38521 89
* 1 38518
+ 38523 117
= 17 38524
imp 38525 89
all 38526
imp 38527 89
imp 38528 89
imp 38522 38529
imp 38530 89
imp 38531 89
imp 38516 38532
imp 38533 89
imp 38534 89
imp 2762 38535
imp 38536 89
imp 38537 89
all 38538
imp 38539 89
imp 38540 89
all 38541
imp 38542 89
= 5 10398
imp 38544 89
imp 38543 38545
imp 38546 89
imp 38547 89
all 38548
imp 38549 89
imp 15023 38550
imp 15164 2856
imp 38552 89
imp 38553 89
imp 2762 38554
imp 38555 89
imp 38556 89
all 38557
imp 38558 89
imp 38559 89
all 38560
imp 38561 89
imp 924 15408
all 38563
all 38564
imp 38565 2902
imp 38566 89
imp 38567 89
imp 2762 38568
imp 38569 89
imp 38570 89
all 38571
imp 38572 89
imp 38573 89
all 38574
imp 38575 89
= 5 10439
imp 38577 89
imp 38576 38578
imp 38579 89
imp 38580 89
all 38581
imp 38582 89
imp 38562 38583
all 38584
spec 2924 117 4973
spec 38585 17 38586
spec 38551 5 38587
mp 14972 38588 4973
= 17 10398
imp 38590 89
imp 38543 38591
imp 38592 89
imp 38593 89
all 38594
= 567 14998
imp 38596 89
all 38597
imp 38598 89
+ 15003 132
= 17 38600
imp 38601 89
all 38602
imp 38603 89
imp 38604 89
imp 38599 38605
imp 38606 89
imp 38607 89
imp 14995 38608
imp 38609 89
imp 38610 89
imp 2762 38611
imp 38612 89
imp 38613 89
all 38614
imp 38615 89
imp 38616 89
all 38617
imp 38618 89
imp 15314 89
imp 15361 38620
imp 38621 89
imp 38622 89
imp 2762 38623
imp 38624 89
imp 38625 89
all 38626
imp 38627 89
imp 38628 89
all 38629
imp 38630 89
imp 2622 15408
all 38632
all 38633
* 771 5
s 38635
= 670 38636
imp 38637 89
all 38638
imp 38639 89
* 1 38636
+ 38641 117
= 17 38642
imp 38643 89
all 38644
imp 38645 89
imp 38646 89
imp 38640 38647
imp 38648 89
imp 38649 89
imp 38634 38650
imp 38651 89
imp 38652 89
imp 2762 38653
imp 38654 89
imp 38655 89
all 38656
imp 38657 89
imp 38658 89
all 38659
imp 38660 89
imp 38661 38578
imp 38662 89
imp 38663 89
all 38664
imp 38665 89
imp 38631 38666
imp 2820 15408
all 38668
all 38669
imp 38670 2856
imp 38671 89
imp 38672 89
imp 2762 38673
imp 38674 89
imp 38675 89
all 38676
imp 38677 89
imp 38678 89
all 38679
imp 38680 89
* 5 986
s 38682
+ 38683 1
= 38684 2772
imp 38685 89
all 38686
imp 38687 89
+ 2777 38682
= 132 38689
imp 38690 89
all 38691
imp 38692 89
imp 38693 89
imp 38688 38694
imp 38695 89
imp 330 38696
imp 924 38697
all 38698
all 38699
imp 38700 2902
imp 38701 89
imp 38702 89
imp 2762 38703
imp 38704 89
imp 38705 89
all 38706
imp 38707 89
imp 38708 89
all 38709
imp 38710 89
= 5 9349
imp 38712 89
imp 38711 38713
imp 38714 89
imp 38715 89
all 38716
imp 38717 89
imp 38681 38718
all 38719
spec 2924 132 4973
spec 38720 117 38721
spec 38667 5 38722
mp 38619 38723 4973
= 10469 1
mp 38590 4973 4973
intro 38726
intro 38727
mp 38592 4973 38728
intro 38729
dne 38730
subst 4347 17 10398 38731 11458
= 10469 10439
= 567 38518
imp 38734 89
all 38735
imp 38736 89
+ 38523 132
= 17 38738
imp 38739 89
all 38740
imp 38741 89
imp 38742 89
imp 38737 38743
imp 38744 89
imp 38745 89
imp 38516 38746
imp 38747 89
imp 38748 89
imp 2762 38749
imp 38750 89
imp 38751 89
all 38752
imp 38753 89
imp 38754 89
all 38755
imp 38756 89
= 823 38636
imp 38758 89
all 38759
imp 38760 89
+ 38641 369
= 17 38762
imp 38763 89
all 38764
imp 38765 89
imp 38766 89
imp 38761 38767
imp 38768 89
imp 38769 89
imp 38634 38770
imp 38771 89
imp 38772 89
imp 2762 38773
imp 38774 89
imp 38775 89
all 38776
imp 38777 89
imp 38778 89
all 38779
imp 38780 89
imp 38661 4510
imp 38781 38782
= 174 979
imp 38784 89
all 38785
imp 38786 89
imp 38787 38697
all 38788
all 38789
* 1973 5
s 38791
= 567 38792
imp 38793 89
all 38794
imp 38795 89
* 1 38792
+ 38797 132
= 17 38798
imp 38799 89
all 38800
imp 38801 89
imp 38802 89
imp 38796 38803
imp 38804 89
imp 38805 89
imp 38790 38806
imp 38807 89
imp 38808 89
imp 2762 38809
imp 38810 89
imp 38811 89
all 38812
imp 38813 89
imp 38814 89
all 38815
imp 38816 89
= 670 38792
imp 38818 89
all 38819
imp 38820 89
+ 38797 117
= 17 38822
imp 38823 89
all 38824
imp 38825 89
imp 38826 89
imp 38821 38827
imp 38828 89
imp 38829 89
imp 38790 38830
imp 38831 89
imp 38832 89
imp 2762 38833
imp 38834 89
imp 38835 89
all 38836
imp 38837 89
imp 38838 89
all 38839
imp 38840 89
imp 38841 109
imp 38817 38842
all 38843
spec 38844 5 4973
spec 38783 1 38845
= 117 3882
imp 38847 89
imp 38757 38848
mp 38757 4973 4973
intro 38850
intro 38851
mp 38849 4973 38852
intro 38853
dne 38854
mp 38757 38846 38855
mp 38543 4973 4973
intro 38857
intro 38858
mp 38592 4973 38859
intro 38860
dne 38861
mp 38543 38856 38862
refl 3882
law 38864
subst 38733 5 1 38863 38865
subst 38725 10398 17 38732 38866
mp 38847 4973 4973
intro 38868
intro 38869
mp 38849 4973 38870
intro 38871
dne 38872
subst 8559 3882 17 38867 38873
mp 8534 4973 38874
intro 38875
gen 38876
mp 38595 38724 38877
intro 38878
dne 38879
mp 37 4973 38880
intro 38881
gen 38882
mp 38513 38589 38883
intro 38884
dne 38885
intro 38886
intro 38887
gen 38888
gen 38889
intro 38890
gen 38891
mp 38451 38507 38892
gen 38893
mp 2955 38421 38894
intro 38895
imp 38513 89
= 117 10398
imp 38898 89
imp 38543 38899
imp 38900 89
imp 38901 89
all 38902
imp 38903 89
* 568 17
s 38905
= 7 38906
imp 38907 89
all 38908
imp 38909 89
* 1 38906
+ 38911 5
= 117 38912
imp 38913 89
all 38914
imp 38915 89
imp 38916 89
imp 38910 38917
imp 38918 89
imp 38919 89
all 38920
imp 15456 89
all 38922
imp 38923 89
all 38924
spec 340 5 4973
spec 38925 1 38926
spec 338 117 38927
= 132 10439
imp 38929 89
imp 38661 38930
imp 38931 89
imp 38932 89
all 38933
imp 38934 89
spec 38933 1 4973
= 132 2755
imp 38937 89
all 38938
imp 38939 89
imp 38940 89
imp 2753 38941
imp 38942 89
= 517 323
imp 38944 89
all 38945
imp 38946 89
imp 38947 89
imp 312 38948
imp 38949 89
= 517 14984
imp 38951 89
all 38952
imp 38953 89
imp 38954 89
imp 14983 38955
imp 38956 89
imp 38950 38957
imp 2066 38958
all 38959
all 38960
= 174 12294
imp 38962 89
all 38963
imp 38964 89
+ 12299 17
= 132 38966
imp 38967 89
all 38968
imp 38969 89
imp 38970 89
imp 38965 38971
imp 38972 89
imp 38973 89
imp 38961 38974
imp 38975 89
imp 38976 89
imp 38943 38977
imp 38978 89
imp 38979 89
all 38980
imp 38981 89
spec 38541 17 4973
= 2747 15524
imp 38984 89
all 38985
imp 38986 89
+ 15529 51
= 117 38988
imp 38989 89
all 38990
imp 38991 89
imp 38992 89
imp 38987 38993
imp 38994 89
* 2770 132
s 38996
= 2870 38997
imp 38998 89
all 38999
imp 39000 89
* 1 38997
+ 39002 2868
= 369 39003
imp 39004 89
all 39005
imp 39006 89
imp 39007 89
imp 39001 39008
imp 39009 89
imp 3939 39010
imp 924 39011
all 39012
all 39013
imp 39014 38920
imp 39015 89
imp 39016 89
imp 38995 39017
imp 39018 89
spec 38980 5 4973
mp 38995 4973 4973
= 670 771
imp 39022 89
all 39023
imp 39024 89
* 13001 369
s 39026
= 14979 39027
imp 39028 89
all 39029
imp 39030 89
* 1 39027
+ 39032 14977
= 517 39033
imp 39034 89
all 39035
imp 39036 89
imp 39037 89
imp 39031 39038
imp 39039 89
imp 16229 39040
imp 39025 39041
* 2770 517
s 39043
= 15134 39044
imp 39045 89
all 39046
imp 39047 89
* 1 39044
+ 39049 15132
= 524 39050
imp 39051 89
all 39052
imp 39053 89
imp 39054 89
imp 39048 39055
imp 39056 89
imp 533 39057
imp 15318 39058
all 39059
spec 39060 5 4973
spec 39042 1 39061
= 9628 2006
imp 39063 89
all 39064
imp 39065 89
= 9683 5
imp 39067 89
all 39068
imp 39069 89
imp 39070 7497
imp 8590 39071
spec 9803 517 9804
spec 39072 854 39073
mp 924 39074 4973
spec 107 517 4973
mp 39066 39075 39076
mp 14941 39062 39077
mp 3939 39078 4973
intro 39079
intro 39080
gen 39081
gen 39082
mp 39014 4973 39083
mp 38919 39084 4973
intro 39085
mp 39016 39021 39086
intro 39087
mp 39019 39020 39088
intro 39089
mp 38982 38983 39090
intro 39091
mp 38543 4973 39092
* 14945 17
s 39094
= 2769 39095
imp 39096 89
all 39097
imp 39098 89
* 1 39095
+ 39100 2767
= 117 39101
imp 39102 89
all 39103
imp 39104 89
imp 39105 89
imp 39099 39106
imp 39107 89
= 567 39095
imp 39109 89
all 39110
imp 39111 89
+ 39100 132
= 117 39113
imp 39114 89
all 39115
imp 39116 89
imp 39117 89
imp 39112 39118
imp 39119 89
* 14996 117
s 39121
= 823 39122
imp 39123 89
all 39124
imp 39125 89
* 1 39122
+ 39127 369
= 132 39128
imp 39129 89
all 39130
imp 39131 89
imp 39132 89
imp 39126 39133
imp 39134 89
= 7 39122
imp 39136 89
all 39137
imp 39138 89
+ 39127 5
= 132 39140
imp 39141 89
all 39142
imp 39143 89
imp 39144 89
imp 39139 39145
imp 39146 89
imp 39147 8559
imp 39135 39148
* 15299 132
s 39150
= 174 39151
imp 39152 89
all 39153
imp 39154 89
* 1 39151
+ 39156 17
= 369 39157
imp 39158 89
all 39159
imp 39160 89
imp 39161 89
imp 39155 39162
imp 39163 89
= 7 39151
imp 39165 89
all 39166
imp 39167 89
+ 39156 5
= 369 39169
imp 39170 89
all 39171
imp 39172 89
imp 39173 89
imp 39168 39174
imp 39175 89
imp 39176 109
imp 39164 39177
all 39178
imp 16229 109
imp 16217 39180
all 39181
all 39182
= 524 467
imp 39184 89
all 39185
imp 39186 89
imp 39187 89
imp 465 39188
imp 39189 89
= 524 622
imp 39191 89
all 39192
imp 39193 89
imp 39194 89
imp 621 39195
imp 39196 89
imp 39197 109
imp 39190 39198
all 39199
all 39200
all 39201
spec 635 17 4973
spec 39202 5 39203
spec 39183 566 39204
spec 39179 117 39205
spec 39149 10398 39206
mp 39120 39207 4973
= 823 568
imp 39209 89
all 39210
imp 39211 89
= 855 854
imp 39213 89
all 39214
imp 39215 89
* 854 117
s 39217
= 7 39218
imp 39219 89
all 39220
imp 39221 89
* 1 39218
+ 39223 5
= 132 39224
imp 39225 89
all 39226
imp 39227 89
imp 39228 89
imp 39222 39229
imp 39230 89
= 2823 39122
imp 39232 89
all 39233
imp 39234 89
+ 39127 2821
= 132 39236
imp 39237 89
all 39238
imp 39239 89
imp 39240 89
imp 39235 39241
imp 39242 89
imp 39231 39243
imp 39216 39244
imp 14941 39011
all 39246
spec 39247 132 4973
spec 39245 1 39248
spec 97 566 4973
mp 39212 39249 39250
mp 38919 39251 4973
mp 39108 39208 39252
mp 38898 39093 39253
intro 39254
mp 38901 38936 39255
intro 39256
mp 38935 4973 39257
intro 39258
gen 39259
mp 38921 38928 39260
intro 39261
dne 39262
intro 39263
mp 2855 4973 4973
intro 39265
intro 39266
mp 2857 4973 39267
intro 39268
dne 39269
mp 2855 39264 39270
intro 39271
mp 2839 4973 4973
intro 39273
intro 39274
mp 2857 4973 39275
intro 39276
dne 39277
mp 2839 39272 39278
intro 39279
mp 2858 4973 4973
intro 39281
intro 39282
mp 2860 4973 39283
intro 39284
dne 39285
mp 2858 39280 39286
intro 39287
mp 2860 4973 16119
intro 39289
dne 39290
mp 2762 39288 39291
intro 39292
mp 2861 39293 4973
mp 38904 4973 39294
intro 39295
gen 39296
mp 2863 4973 39297
intro 39298
dne 39299
mp 38897 4973 39300
intro 39301
gen 39302
mp 2866 4973 39303
intro 39304
dne 39305
intro 39306
gen 39307
gen 39308
gen 39309
mp 2925 38896 39310
intro 39311
= 567 15524
imp 39313 89
all 39314
imp 39315 89
+ 15529 132
= 117 39317
imp 39318 89
all 39319
imp 39320 89
imp 39321 89
imp 39316 39322
imp 39323 89
imp 15537 10132
imp 39324 39325
= 174 15487
imp 39327 89
all 39328
imp 39329 89
+ 15492 17
= 132 39331
imp 39332 89
all 39333
imp 39334 89
imp 39335 89
imp 39330 39336
imp 39337 89
= 7 15487
imp 39339 89
all 39340
imp 39341 89
+ 15492 5
= 132 39343
imp 39344 89
all 39345
imp 39346 89
imp 39347 89
imp 39342 39348
imp 39349 89
imp 39350 109
imp 39338 39351
all 39352
= 517 467
imp 39354 89
all 39355
imp 39356 89
imp 39357 89
imp 465 39358
imp 39359 89
= 517 622
imp 39361 89
all 39362
imp 39363 89
imp 39364 89
imp 621 39365
imp 39366 89
imp 39367 109
imp 39360 39368
all 39369
all 39370
all 39371
spec 635 5 4973
spec 39372 1 39373
spec 633 0 39374
spec 39353 17 39375
spec 39326 51 39376
mp 2801 39377 4973
mp 2762 39378 4973
intro 39379
mp 2801 4973 4973
intro 39381
intro 39382
mp 2803 4973 39383
intro 39384
dne 39385
mp 2801 39380 39386
intro 39387
mp 2789 4973 4973
intro 39389
intro 39390
mp 2803 4973 39391
intro 39392
dne 39393
mp 2789 39388 39394
intro 39395
mp 2804 4973 4973
intro 39397
intro 39398
mp 2806 4973 39399
intro 39400
dne 39401
mp 2804 39396 39402
intro 39403
mp 2806 4973 16119
intro 39405
dne 39406
mp 2762 39404 39407
intro 39408
mp 2807 39409 4973
mp 741 4973 39410
intro 39411
gen 39412
mp 2809 4973 39413
intro 39414
dne 39415
mp 6353 4973 39416
intro 39417
gen 39418
mp 2812 4973 39419
intro 39420
dne 39421
intro 39422
gen 39423
gen 39424
mp 2816 39312 39425
intro 39426
imp 688 2631
all 39428
all 39429
s 10039
* 39431 117
s 39432
= 7 39433
imp 39434 89
all 39435
imp 39436 89
* 1 39433
+ 39438 5
= 132 39439
imp 39440 89
all 39441
imp 39442 89
imp 39443 89
imp 39437 39444
imp 39445 89
imp 1527 39446
imp 516 39447
all 39448
all 39449
imp 39450 89
imp 39430 39451
imp 39452 89
imp 39453 89
all 39454
imp 39455 89
imp 39456 89
all 39457
imp 25623 330
imp 924 39459
all 39460
all 39461
+ 524 17
s 39463
* 39464 117
s 39465
= 7 39466
imp 39467 89
all 39468
imp 39469 89
* 1 39466
+ 39471 5
= 132 39472
imp 39473 89
all 39474
imp 39475 89
imp 39476 89
imp 39470 39477
imp 39478 89
imp 15752 39479
imp 516 39480
all 39481
all 39482
imp 39483 89
imp 39462 39484
imp 39485 89
imp 39486 89
all 39487
imp 39488 89
imp 39489 89
all 39490
imp 39491 89
imp 2066 24476
all 39493
all 39494
= 949 526
imp 39496 89
all 39497
imp 39498 89
imp 39499 89
imp 523 39500
imp 39501 89
imp 39502 2085
imp 516 39503
all 39504
all 39505
imp 39506 89
imp 39495 39507
imp 39508 89
imp 39509 89
all 39510
imp 39511 89
imp 39512 89
all 39513
imp 39514 89
all 39515
imp 766 24937
all 39517
all 39518
+ 762 17
s 39520
* 39521 117
s 39522
= 7 39523
imp 39524 89
all 39525
imp 39526 89
* 1 39523
+ 39528 5
= 132 39529
imp 39530 89
all 39531
imp 39532 89
imp 39533 89
imp 39527 39534
imp 39535 89
imp 533 39536
imp 516 39537
all 39538
all 39539
imp 39540 89
imp 39519 39541
imp 39542 89
imp 39543 89
all 39544
imp 39545 89
imp 39546 89
all 39547
imp 39548 89
all 39549
all 39550
imp 2066 25270
all 39552
all 39553
imp 39554 2090
imp 39555 89
imp 39556 89
all 39557
imp 39558 89
imp 39559 89
all 39560
imp 39561 89
all 39562
all 39563
all 39564
= 780 1539
imp 39566 89
all 39567
imp 39568 89
imp 39569 89
imp 1537 39570
imp 39571 89
imp 39572 330
imp 2066 39573
all 39574
all 39575
imp 39576 2090
imp 39577 89
imp 39578 89
all 39579
imp 39580 89
imp 39581 89
all 39582
imp 39583 89
all 39584
all 39585
all 39586
all 39587
spec 2103 942 4973
spec 39588 986 39589
spec 39565 5 39590
spec 39551 524 39591
spec 39516 517 39592
spec 39492 1 39593
+ 942 986
= 567 39595
imp 39596 89
all 39597
imp 39598 89
imp 20476 1949
imp 39600 89
imp 39601 89
imp 740 39602
imp 39603 89
imp 1614 39604
imp 1599 39605
imp 1584 39606
imp 39599 39607
all 39608
all 39609
all 39610
all 39611
imp 24920 704
imp 38787 39613
all 39614
all 39615
imp 24936 2406
imp 38787 39617
all 39618
all 39619
imp 38787 39459
all 39621
all 39622
* 30895 524
s 39624
= 7 39625
imp 39626 89
all 39627
imp 39628 89
* 1 39625
+ 39630 5
= 695 39631
imp 39632 89
all 39633
imp 39634 89
imp 39635 89
imp 39629 39636
imp 39637 89
imp 24952 39638
imp 2622 39639
all 39640
all 39641
* 30895 369
s 39643
= 7 39644
imp 39645 89
all 39646
imp 39647 89
* 1 39644
+ 39649 5
= 517 39650
imp 39651 89
all 39652
imp 39653 89
imp 39654 89
imp 39648 39655
imp 39656 89
imp 24985 39657
imp 2622 39658
all 39659
all 39660
* 30895 117
s 39662
= 7 39663
imp 39664 89
all 39665
imp 39666 89
* 1 39663
+ 39668 5
= 132 39669
imp 39670 89
all 39671
imp 39672 89
imp 39673 89
imp 39667 39674
imp 39675 89
imp 15752 39676
imp 2622 39677
all 39678
all 39679
imp 39680 89
imp 39661 39681
imp 39682 89
imp 39683 89
imp 39642 39684
imp 39685 89
imp 39686 89
imp 39623 39687
imp 39688 89
imp 39689 89
imp 39620 39690
imp 39691 89
imp 39692 89
imp 39616 39693
imp 39694 89
imp 39695 89
imp 39612 39696
imp 39697 89
imp 39698 89
all 39699
imp 39700 89
imp 39701 89
all 39702
imp 39703 89
imp 39704 89
all 39705
imp 39706 89
imp 39707 89
all 39708
imp 39709 89
imp 39710 89
all 39711
imp 39712 89
imp 39713 89
all 39714
imp 39715 89
+ 949 942
= 567 39717
imp 39718 89
all 39719
imp 39720 89
imp 20621 1949
imp 39722 89
imp 39723 89
imp 740 39724
imp 39725 89
imp 1614 39726
imp 1599 39727
imp 1584 39728
imp 39721 39729
all 39730
all 39731
all 39732
all 39733
imp 31270 24468
all 39735
all 39736
imp 31270 24472
all 39738
all 39739
imp 31270 24476
all 39741
all 39742
* 30910 524
s 39744
= 7 39745
imp 39746 89
all 39747
imp 39748 89
* 1 39745
+ 39750 5
= 695 39751
imp 39752 89
all 39753
imp 39754 89
imp 39755 89
imp 39749 39756
imp 39757 89
imp 978 39758
imp 38787 39759
all 39760
all 39761
* 30910 369
s 39763
= 7 39764
imp 39765 89
all 39766
imp 39767 89
* 1 39764
+ 39769 5
= 517 39770
imp 39771 89
all 39772
imp 39773 89
imp 39774 89
imp 39768 39775
imp 39776 89
imp 1016 39777
imp 38787 39778
all 39779
all 39780
* 30910 117
s 39782
= 7 39783
imp 39784 89
all 39785
imp 39786 89
* 1 39783
+ 39788 5
= 132 39789
imp 39790 89
all 39791
imp 39792 89
imp 39793 89
imp 39787 39794
imp 39795 89
imp 1565 39796
imp 38787 39797
all 39798
all 39799
imp 39800 89
imp 39781 39801
imp 39802 89
imp 39803 89
imp 39762 39804
imp 39805 89
imp 39806 89
imp 39743 39807
imp 39808 89
imp 39809 89
imp 39740 39810
imp 39811 89
imp 39812 89
imp 39737 39813
imp 39814 89
imp 39815 89
imp 39734 39816
imp 39817 89
imp 39818 89
all 39819
imp 39820 89
imp 39821 89
all 39822
imp 39823 89
imp 39824 89
all 39825
imp 39826 89
imp 39827 89
all 39828
imp 39829 89
imp 39830 89
all 39831
imp 39832 89
imp 39833 89
all 39834
imp 39835 89
imp 2066 2631
all 39837
all 39838
imp 1527 2085
imp 924 39840
all 39841
all 39842
imp 39843 89
imp 39839 39844
imp 39845 89
imp 39846 89
all 39847
imp 39848 89
imp 39849 89
all 39850
imp 766 39459
all 39852
all 39853
imp 15752 39536
imp 516 39855
all 39856
all 39857
imp 39858 89
imp 39854 39859
imp 39860 89
imp 39861 89
all 39862
imp 39863 89
imp 39864 89
all 39865
imp 39866 89
imp 2622 24476
all 39868
all 39869
imp 39502 2689
imp 516 39871
all 39872
all 39873
imp 39874 89
imp 39870 39875
imp 39876 89
imp 39877 89
all 39878
imp 39879 89
imp 39880 89
all 39881
imp 39882 89
all 39883
imp 38787 24937
all 39885
all 39886
imp 533 39676
imp 516 39888
all 39889
all 39890
imp 39891 89
imp 39887 39892
imp 39893 89
imp 39894 89
all 39895
imp 39896 89
imp 39897 89
all 39898
imp 39899 89
all 39900
all 39901
spec 39565 117 39590
spec 39902 524 39903
spec 39884 517 39904
spec 39867 17 39905
+ 1000 949
= 567 39907
imp 39908 89
all 39909
imp 39910 89
imp 20766 1949
imp 39912 89
imp 39913 89
imp 740 39914
imp 39915 89
imp 1614 39916
imp 1599 39917
imp 1584 39918
imp 39911 39919
all 39920
all 39921
all 39922
all 39923
= 174 942
imp 39925 89
all 39926
imp 39927 89
imp 39928 24905
all 39929
all 39930
imp 39928 24921
all 39932
all 39933
imp 39928 24937
all 39935
all 39936
+ 942 17
s 39938
* 39939 524
s 39940
= 7 39941
imp 39942 89
all 39943
imp 39944 89
* 1 39941
+ 39946 5
= 695 39947
imp 39948 89
all 39949
imp 39950 89
imp 39951 89
imp 39945 39952
imp 39953 89
imp 25623 39954
imp 31270 39955
all 39956
all 39957
* 39939 369
s 39959
= 7 39960
imp 39961 89
all 39962
imp 39963 89
* 1 39960
+ 39965 5
= 517 39966
imp 39967 89
all 39968
imp 39969 89
imp 39970 89
imp 39964 39971
imp 39972 89
imp 24952 39973
imp 31270 39974
all 39975
all 39976
* 39939 117
s 39978
= 7 39979
imp 39980 89
all 39981
imp 39982 89
* 1 39979
+ 39984 5
= 132 39985
imp 39986 89
all 39987
imp 39988 89
imp 39989 89
imp 39983 39990
imp 39991 89
imp 24985 39992
imp 31270 39993
all 39994
all 39995
imp 39996 89
imp 39977 39997
imp 39998 89
imp 39999 89
imp 39958 40000
imp 40001 89
imp 40002 89
imp 39937 40003
imp 40004 89
imp 40005 89
imp 39934 40006
imp 40007 89
imp 40008 89
imp 39931 40009
imp 40010 89
imp 40011 89
imp 39924 40012
imp 40013 89
imp 40014 89
all 40015
imp 40016 89
imp 40017 89
all 40018
imp 40019 89
imp 40020 89
all 40021
imp 40022 89
imp 40023 89
all 40024
imp 40025 89
imp 40026 89
all 40027
imp 40028 89
imp 40029 89
all 40030
imp 40031 89
+ 1007 1000
= 567 40033
imp 40034 89
all 40035
imp 40036 89
imp 23989 1949
imp 40038 89
imp 40039 89
imp 740 40040
imp 40041 89
imp 1614 40042
imp 1599 40043
imp 1584 40044
imp 40037 40045
all 40046
all 40047
all 40048
all 40049
= 174 949
imp 40051 89
all 40052
imp 40053 89
imp 40054 25262
all 40055
all 40056
imp 40054 25266
all 40058
all 40059
imp 40054 25270
all 40061
all 40062
+ 949 17
s 40064
* 40065 524
s 40066
= 7 40067
imp 40068 89
all 40069
imp 40070 89
* 1 40067
+ 40072 5
= 695 40073
imp 40074 89
all 40075
imp 40076 89
imp 40077 89
imp 40071 40078
imp 40079 89
imp 939 40080
imp 39928 40081
all 40082
all 40083
* 40065 369
s 40085
= 7 40086
imp 40087 89
all 40088
imp 40089 89
* 1 40086
+ 40091 5
= 517 40092
imp 40093 89
all 40094
imp 40095 89
imp 40096 89
imp 40090 40097
imp 40098 89
imp 978 40099
imp 39928 40100
all 40101
all 40102
* 40065 117
s 40104
= 7 40105
imp 40106 89
all 40107
imp 40108 89
* 1 40105
+ 40110 5
= 132 40111
imp 40112 89
all 40113
imp 40114 89
imp 40115 89
imp 40109 40116
imp 40117 89
imp 1016 40118
imp 39928 40119
all 40120
all 40121
imp 40122 89
imp 40103 40123
imp 40124 89
imp 40125 89
imp 40084 40126
imp 40127 89
imp 40128 89
imp 40063 40129
imp 40130 89
imp 40131 89
imp 40060 40132
imp 40133 89
imp 40134 89
imp 40057 40135
imp 40136 89
imp 40137 89
imp 40050 40138
imp 40139 89
imp 40140 89
all 40141
imp 40142 89
imp 40143 89
all 40144
imp 40145 89
imp 40146 89
all 40147
imp 40148 89
imp 40149 89
all 40150
imp 40151 89
imp 40152 89
all 40153
imp 40154 89
imp 40155 89
all 40156
imp 40157 89
imp 2634 2694
imp 40159 89
imp 40160 89
all 40161
imp 40162 89
imp 40163 89
all 40164
imp 516 39677
all 40166
all 40167
imp 40168 89
imp 39623 40169
imp 40170 89
imp 40171 89
all 40172
imp 40173 89
imp 40174 89
all 40175
imp 40176 89
imp 39502 39796
imp 516 40178
all 40179
all 40180
imp 40181 89
imp 39743 40182
imp 40183 89
imp 40184 89
all 40185
imp 40186 89
imp 40187 89
all 40188
imp 40189 89
all 40190
imp 533 39992
imp 516 40192
all 40193
all 40194
imp 40195 89
imp 39937 40196
imp 40197 89
imp 40198 89
all 40199
imp 40200 89
imp 40201 89
all 40202
imp 40203 89
all 40204
all 40205
spec 39565 369 39590
spec 40206 524 40207
spec 40191 517 40208
spec 40177 132 40209
+ 963 1007
= 567 40211
imp 40212 89
all 40213
imp 40214 89
imp 24067 1949
imp 40216 89
imp 40217 89
imp 740 40218
imp 40219 89
imp 1614 40220
imp 1599 40221
imp 1584 40222
imp 40215 40223
all 40224
all 40225
all 40226
all 40227
= 174 1000
imp 40229 89
all 40230
imp 40231 89
imp 40232 25600
all 40233
all 40234
imp 40232 25604
all 40236
all 40237
imp 40232 25608
all 40239
all 40240
+ 1000 17
s 40242
* 40243 524
s 40244
= 7 40245
imp 40246 89
all 40247
imp 40248 89
* 1 40245
+ 40250 5
= 695 40251
imp 40252 89
all 40253
imp 40254 89
imp 40255 89
imp 40249 40256
imp 40257 89
imp 24936 40258
imp 40054 40259
all 40260
all 40261
* 40243 369
s 40263
= 7 40264
imp 40265 89
all 40266
imp 40267 89
* 1 40264
+ 40269 5
= 517 40270
imp 40271 89
all 40272
imp 40273 89
imp 40274 89
imp 40268 40275
imp 40276 89
imp 25623 40277
imp 40054 40278
all 40279
all 40280
* 40243 117
s 40282
= 7 40283
imp 40284 89
all 40285
imp 40286 89
* 1 40283
+ 40288 5
= 132 40289
imp 40290 89
all 40291
imp 40292 89
imp 40293 89
imp 40287 40294
imp 40295 89
imp 24952 40296
imp 40054 40297
all 40298
all 40299
imp 40300 89
imp 40281 40301
imp 40302 89
imp 40303 89
imp 40262 40304
imp 40305 89
imp 40306 89
imp 40241 40307
imp 40308 89
imp 40309 89
imp 40238 40310
imp 40311 89
imp 40312 89
imp 40235 40313
imp 40314 89
imp 40315 89
imp 40228 40316
imp 40317 89
imp 40318 89
all 40319
imp 40320 89
imp 40321 89
all 40322
imp 40323 89
imp 40324 89
all 40325
imp 40326 89
imp 40327 89
all 40328
imp 40329 89
imp 40330 89
all 40331
imp 40332 89
imp 40333 89
all 40334
imp 40335 89
+ 743 963
= 567 40337
imp 40338 89
all 40339
imp 40340 89
imp 40341 24446
all 40342
all 40343
all 40344
all 40345
= 174 1007
imp 40347 89
all 40348
imp 40349 89
imp 40350 25778
all 40351
all 40352
imp 40350 25782
all 40354
all 40355
imp 40350 25786
all 40357
all 40358
+ 1007 17
s 40360
* 40361 524
s 40362
= 7 40363
imp 40364 89
all 40365
imp 40366 89
* 1 40363
+ 40368 5
= 695 40369
imp 40370 89
all 40371
imp 40372 89
imp 40373 89
imp 40367 40374
imp 40375 89
imp 2385 40376
imp 40232 40377
all 40378
all 40379
* 40361 369
s 40381
= 7 40382
imp 40383 89
all 40384
imp 40385 89
* 1 40382
+ 40387 5
= 517 40388
imp 40389 89
all 40390
imp 40391 89
imp 40392 89
imp 40386 40393
imp 40394 89
imp 939 40395
imp 40232 40396
all 40397
all 40398
* 40361 117
s 40400
= 7 40401
imp 40402 89
all 40403
imp 40404 89
* 1 40401
+ 40406 5
= 132 40407
imp 40408 89
all 40409
imp 40410 89
imp 40411 89
imp 40405 40412
imp 40413 89
imp 978 40414
imp 40232 40415
all 40416
all 40417
imp 40418 89
imp 40399 40419
imp 40420 89
imp 40421 89
imp 40380 40422
imp 40423 89
imp 40424 89
imp 40359 40425
imp 40426 89
imp 40427 89
imp 40356 40428
imp 40429 89
imp 40430 89
imp 40353 40431
imp 40432 89
imp 40433 89
imp 40346 40434
imp 40435 89
imp 40436 89
all 40437
imp 40438 89
imp 40439 89
all 40440
imp 40441 89
imp 40442 89
all 40443
imp 40444 89
imp 40445 89
all 40446
imp 40447 89
imp 40448 89
all 40449
imp 40450 89
imp 40451 89
all 40452
imp 40453 89
= 1000 1577
imp 40455 89
all 40456
imp 40457 89
imp 40458 89
imp 1575 40459
imp 40460 89
imp 24067 30178
imp 40462 89
imp 40463 89
imp 740 40464
imp 40465 89
imp 1614 40466
imp 1599 40467
imp 40461 40468
imp 40215 40469
all 40470
all 40471
all 40472
all 40473
= 942 697
imp 40475 89
all 40476
imp 40477 89
imp 40478 89
imp 694 40479
imp 40480 89
imp 25599 40481
imp 40232 40482
all 40483
all 40484
= 942 40251
imp 40486 89
all 40487
imp 40488 89
imp 40489 89
imp 40249 40490
imp 40491 89
imp 24936 40492
imp 40054 40493
all 40494
all 40495
imp 40496 40304
imp 40497 89
imp 40498 89
imp 40241 40499
imp 40500 89
imp 40501 89
imp 40238 40502
imp 40503 89
imp 40504 89
imp 40485 40505
imp 40506 89
imp 40507 89
imp 40474 40508
imp 40509 89
imp 40510 89
all 40511
imp 40512 89
imp 40513 89
all 40514
imp 40515 89
imp 40516 89
all 40517
imp 40518 89
imp 40519 89
all 40520
imp 40521 89
imp 40522 89
all 40523
imp 40524 89
spec 40452 369 4973
imp 23989 30017
imp 40527 89
imp 40528 89
imp 740 40529
imp 40530 89
imp 1614 40531
imp 1599 40532
imp 1633 40533
imp 40037 40534
all 40535
all 40536
all 40537
all 40538
imp 25261 1527
imp 40054 40540
all 40541
all 40542
* 40065 979
s 40544
= 7 40545
imp 40546 89
all 40547
imp 40548 89
* 1 40545
+ 40550 5
= 986 40551
imp 40552 89
all 40553
imp 40554 89
imp 40555 89
imp 40549 40556
imp 40557 89
imp 939 40558
imp 39928 40559
all 40560
all 40561
imp 40562 40126
imp 40563 89
imp 40564 89
imp 40063 40565
imp 40566 89
imp 40567 89
imp 40060 40568
imp 40569 89
imp 40570 89
imp 40543 40571
imp 40572 89
imp 40573 89
imp 40539 40574
imp 40575 89
imp 40576 89
all 40577
imp 40578 89
imp 40579 89
all 40580
imp 40581 89
imp 40582 89
all 40583
imp 40584 89
imp 40585 89
all 40586
imp 40587 89
spec 40523 132 4973
= 979 1592
imp 40590 89
all 40591
imp 40592 89
imp 40593 89
imp 1590 40594
imp 40595 89
imp 20766 29892
imp 40597 89
imp 40598 89
imp 740 40599
imp 40600 89
imp 1614 40601
imp 40596 40602
imp 24732 40603
imp 39911 40604
all 40605
all 40606
all 40607
all 40608
imp 24904 15707
imp 39928 40610
all 40611
all 40612
= 762 2399
imp 40614 89
all 40615
imp 40616 89
imp 40617 89
imp 2397 40618
imp 40619 89
imp 24920 40620
imp 39928 40621
all 40622
all 40623
* 39939 1023
s 40625
= 7 40626
imp 40627 89
all 40628
imp 40629 89
* 1 40626
+ 40631 5
= 979 40632
imp 40633 89
all 40634
imp 40635 89
imp 40636 89
imp 40630 40637
imp 40638 89
imp 25623 40639
imp 31270 40640
all 40641
all 40642
= 762 39966
imp 40644 89
all 40645
imp 40646 89
imp 40647 89
imp 39964 40648
imp 40649 89
imp 24952 40650
imp 31270 40651
all 40652
all 40653
imp 40654 39997
imp 40655 89
imp 40656 89
imp 40643 40657
imp 40658 89
imp 40659 89
imp 39937 40660
imp 40661 89
imp 40662 89
imp 40624 40663
imp 40664 89
imp 40665 89
imp 40613 40666
imp 40667 89
imp 40668 89
imp 40609 40669
imp 40670 89
imp 40671 89
all 40672
imp 40673 89
imp 40674 89
all 40675
imp 40676 89
imp 40677 89
all 40678
imp 40679 89
spec 40586 117 4973
imp 20621 29727
imp 40682 89
imp 40683 89
imp 740 40684
imp 40685 89
imp 1614 40686
imp 2500 40687
imp 2488 40688
imp 39721 40689
all 40690
all 40691
all 40692
all 40693
imp 24467 1546
imp 31270 40695
all 40696
all 40697
imp 31270 2623
all 40699
all 40700
* 30910 762
s 40702
= 7 40703
imp 40704 89
all 40705
imp 40706 89
* 1 40703
+ 40708 5
= 1023 40709
imp 40710 89
all 40711
imp 40712 89
imp 40713 89
imp 40707 40714
imp 40715 89
imp 978 40716
imp 38787 40717
all 40718
all 40719
imp 1016 39758
imp 38787 40721
all 40722
all 40723
imp 40724 39801
imp 40725 89
imp 40726 89
imp 40720 40727
imp 40728 89
imp 40729 89
imp 39743 40730
imp 40731 89
imp 40732 89
imp 40701 40733
imp 40734 89
imp 40735 89
imp 40698 40736
imp 40737 89
imp 40738 89
imp 40694 40739
imp 40740 89
imp 40741 89
all 40742
imp 40743 89
imp 40744 89
all 40745
imp 40746 89
spec 40678 17 4973
= 524 1607
imp 40749 89
all 40750
imp 40751 89
imp 40752 89
imp 1605 40753
imp 40754 89
imp 20476 29598
imp 40756 89
imp 40757 89
imp 740 40758
imp 40759 89
imp 40755 40760
imp 17195 40761
imp 17183 40762
imp 39599 40763
all 40764
all 40765
all 40766
all 40767
imp 24920 3928
imp 38787 40769
all 40770
all 40771
imp 24936 533
imp 38787 40773
all 40774
all 40775
imp 25623 15456
imp 38787 40777
all 40778
all 40779
* 30895 695
s 40781
= 7 40782
imp 40783 89
all 40784
imp 40785 89
* 1 40782
+ 40787 5
= 762 40788
imp 40789 89
all 40790
imp 40791 89
imp 40792 89
imp 40786 40793
imp 40794 89
imp 24952 40795
imp 2622 40796
all 40797
all 40798
* 30895 517
s 40800
= 7 40801
imp 40802 89
all 40803
imp 40804 89
* 1 40801
+ 40806 5
= 524 40807
imp 40808 89
all 40809
imp 40810 89
imp 40811 89
imp 40805 40812
imp 40813 89
imp 24985 40814
imp 2622 40815
all 40816
all 40817
= 369 39669
imp 40819 89
all 40820
imp 40821 89
imp 40822 89
imp 39667 40823
imp 40824 89
imp 15752 40825
imp 2622 40826
all 40827
all 40828
imp 40829 89
imp 40818 40830
imp 40831 89
imp 40832 89
imp 40799 40833
imp 40834 89
imp 40835 89
imp 40780 40836
imp 40837 89
imp 40838 89
imp 40776 40839
imp 40840 89
imp 40841 89
imp 40772 40842
imp 40843 89
imp 40844 89
imp 40768 40845
imp 40846 89
imp 40847 89
all 40848
imp 40849 89
spec 40745 5 4973
spec 40848 1 4973
= 567 979
imp 40853 89
all 40854
imp 40855 89
imp 40856 2361
all 40857
all 40858
all 40859
all 40860
= 567 986
imp 40862 89
all 40863
imp 40864 89
imp 40865 2308
all 40866
all 40867
all 40868
all 40869
= 567 942
imp 40871 89
all 40872
imp 40873 89
imp 20476 25995
imp 40875 89
imp 40876 89
imp 740 40877
imp 40878 89
imp 25876 40879
imp 25864 40880
imp 25852 40881
imp 40874 40882
all 40883
all 40884
all 40885
all 40886
= 7 21708
imp 40888 89
all 40889
imp 40890 89
+ 21713 5
= 1000 40892
imp 40893 89
all 40894
imp 40895 89
imp 40896 89
imp 40891 40897
imp 40898 89
= 670 926
imp 40900 89
all 40901
imp 40902 89
+ 931 117
= 790 40904
imp 40905 89
all 40906
imp 40907 89
imp 40908 89
imp 40903 40909
imp 40910 89
= 855 21786
imp 40912 89
all 40913
imp 40914 89
+ 21791 517
= 790 40916
imp 40917 89
all 40918
imp 40919 89
imp 40920 89
imp 40915 40921
imp 40922 89
imp 40923 89
imp 21447 40924
imp 40925 89
imp 40926 89
imp 21432 40927
imp 40928 89
imp 40929 89
imp 40911 40930
imp 40931 89
imp 40932 89
imp 21417 40933
imp 40934 89
imp 40935 89
imp 21405 40936
imp 40937 89
imp 40938 89
imp 770 40939
imp 40940 89
imp 40941 89
imp 766 40942
imp 40943 89
imp 40944 89
all 40945
imp 40946 89
imp 40947 89
all 40948
imp 40949 89
imp 40950 89
all 40951
imp 40952 89
imp 761 40953
imp 760 40954
all 40955
all 40956
imp 40957 89
imp 759 40958
imp 40959 89
imp 40960 89
imp 750 40961
imp 40962 89
imp 40963 89
imp 20476 40964
imp 40965 89
imp 40966 89
imp 740 40967
imp 40968 89
imp 40899 40969
imp 21390 40970
imp 21375 40971
imp 2317 40972
all 40973
all 40974
all 40975
all 40976
imp 25623 3939
imp 38787 40978
all 40979
all 40980
imp 2414 40796
all 40982
all 40983
imp 2414 40815
all 40985
all 40986
* 30895 132
s 40988
= 7 40989
imp 40990 89
all 40991
imp 40992 89
* 1 40989
+ 40994 5
= 369 40995
imp 40996 89
all 40997
imp 40998 89
imp 40999 89
imp 40993 41000
imp 41001 89
imp 15752 41002
imp 2414 41003
all 41004
all 41005
+ 942 369
= 567 41007
imp 41008 89
all 41009
imp 41010 89
imp 20476 17311
imp 41012 89
imp 41013 89
imp 740 41014
imp 41015 89
imp 16256 41016
imp 17195 41017
imp 17183 41018
imp 41011 41019
all 41020
all 41021
all 41022
all 41023
imp 41006 41024
imp 40987 41025
imp 40984 41026
imp 40981 41027
imp 40776 41028
imp 40772 41029
imp 40977 41030
imp 40887 41031
imp 20621 26337
imp 41033 89
imp 41034 89
imp 740 41035
imp 41036 89
imp 26218 41037
imp 26206 41038
imp 26194 41039
imp 2126 41040
all 41041
all 41042
all 41043
all 41044
imp 20621 1378
imp 41046 89
imp 41047 89
imp 740 41048
imp 41049 89
imp 1254 41050
imp 1239 41051
imp 1224 41052
imp 2317 41053
all 41054
all 41055
all 41056
all 41057
imp 2370 40695
all 41059
all 41060
imp 2370 2623
all 41062
all 41063
imp 2370 2627
all 41065
all 41066
imp 978 2429
imp 2414 41068
all 41069
all 41070
imp 1016 2448
imp 2414 41072
all 41073
all 41074
imp 1565 2467
imp 2414 41076
all 41077
all 41078
imp 2476 20629
all 41080
all 41081
all 41082
all 41083
imp 41079 41084
imp 41075 41085
imp 41071 41086
imp 41067 41087
imp 41064 41088
imp 41061 41089
imp 41058 41090
imp 41045 41091
all 41092
imp 20766 26642
imp 41094 89
imp 41095 89
imp 740 41096
imp 41097 89
imp 26523 41098
imp 26511 41099
imp 26499 41100
imp 2126 41101
all 41102
all 41103
all 41104
all 41105
imp 20766 24707
imp 41107 89
imp 41108 89
imp 740 41109
imp 41110 89
imp 24618 41111
imp 24606 41112
imp 21108 41113
imp 2317 41114
all 41115
all 41116
all 41117
all 41118
imp 2370 40610
all 41120
all 41121
imp 2370 40769
all 41123
all 41124
= 524 2399
imp 41126 89
all 41127
imp 41128 89
imp 41129 89
imp 2397 41130
imp 41131 89
imp 24936 41132
imp 2370 41133
all 41134
all 41135
* 726 1023
s 41137
= 7 41138
imp 41139 89
all 41140
imp 41141 89
* 1 41138
+ 41143 5
= 979 41144
imp 41145 89
all 41146
imp 41147 89
imp 41148 89
imp 41142 41149
imp 41150 89
imp 25623 41151
imp 2414 41152
all 41153
all 41154
* 726 695
s 41156
= 7 41157
imp 41158 89
all 41159
imp 41160 89
* 1 41157
+ 41162 5
= 762 41163
imp 41164 89
all 41165
imp 41166 89
imp 41167 89
imp 41161 41168
imp 41169 89
imp 24952 41170
imp 2414 41171
all 41172
all 41173
= 524 2460
imp 41175 89
all 41176
imp 41177 89
imp 41178 89
imp 2458 41179
imp 41180 89
imp 24985 41181
imp 2414 41182
all 41183
all 41184
imp 20766 32470
imp 41186 89
imp 41187 89
imp 740 41188
imp 41189 89
imp 32415 41190
imp 24744 41191
imp 24732 41192
imp 2476 41193
all 41194
all 41195
all 41196
all 41197
imp 41185 41198
imp 41174 41199
imp 41155 41200
imp 41136 41201
imp 41125 41202
imp 41122 41203
imp 41119 41204
imp 41106 41205
all 41206
all 41207
imp 23989 26976
imp 41209 89
imp 41210 89
imp 740 41211
imp 41212 89
imp 26857 41213
imp 26845 41214
imp 26833 41215
imp 2126 41216
all 41217
all 41218
all 41219
all 41220
imp 23989 25210
imp 41222 89
imp 41223 89
imp 740 41224
imp 41225 89
imp 25097 41226
imp 25085 41227
imp 25073 41228
imp 2317 41229
all 41230
all 41231
all 41232
all 41233
imp 2370 40540
all 41235
all 41236
imp 2370 24472
all 41238
all 41239
* 726 979
s 41241
= 7 41242
imp 41243 89
all 41244
imp 41245 89
* 1 41242
+ 41247 5
= 986 41248
imp 41249 89
all 41250
imp 41251 89
imp 41252 89
imp 41246 41253
imp 41254 89
imp 939 41255
imp 2414 41256
all 41257
all 41258
imp 1016 2467
imp 2414 41260
all 41261
all 41262
imp 23989 32359
imp 41264 89
imp 41265 89
imp 740 41266
imp 41267 89
imp 2512 41268
imp 1648 41269
imp 1633 41270
imp 2476 41271
all 41272
all 41273
all 41274
all 41275
imp 41263 41276
imp 41071 41277
imp 41259 41278
imp 41240 41279
imp 41061 41280
imp 41237 41281
imp 41234 41282
imp 41221 41283
all 41284
all 41285
all 41286
= 7 25839
imp 41288 89
all 41289
imp 41290 89
+ 25844 5
= 1265 41292
imp 41293 89
all 41294
imp 41295 89
imp 41296 89
imp 41291 41297
imp 41298 89
= 670 25878
imp 41300 89
all 41301
imp 41302 89
+ 25883 117
= 24156 41304
imp 41305 89
all 41306
imp 41307 89
imp 41308 89
imp 41303 41309
imp 41310 89
= 855 25917
imp 41312 89
all 41313
imp 41314 89
+ 25922 517
= 24156 41316
imp 41317 89
all 41318
imp 41319 89
imp 41320 89
imp 41315 41321
imp 41322 89
imp 41323 89
imp 27168 41324
imp 41325 89
imp 41326 89
imp 27156 41327
imp 41328 89
imp 41329 89
imp 41311 41330
imp 41331 89
imp 41332 89
imp 27134 41333
imp 41334 89
imp 41335 89
imp 27122 41336
imp 41337 89
imp 41338 89
imp 770 41339
imp 41340 89
imp 41341 89
imp 766 41342
imp 41343 89
imp 41344 89
all 41345
imp 41346 89
imp 41347 89
all 41348
imp 41349 89
imp 41350 89
all 41351
imp 41352 89
imp 761 41353
imp 760 41354
all 41355
all 41356
imp 41357 89
imp 759 41358
imp 41359 89
imp 41360 89
imp 750 41361
imp 41362 89
imp 41363 89
imp 24067 41364
imp 41365 89
imp 41366 89
imp 740 41367
imp 41368 89
imp 41299 41369
imp 27100 41370
imp 27088 41371
imp 2126 41372
all 41373
all 41374
all 41375
all 41376
imp 24067 25482
imp 41378 89
imp 41379 89
imp 740 41380
imp 41381 89
imp 25363 41382
imp 25351 41383
imp 25339 41384
imp 2317 41385
all 41386
all 41387
all 41388
all 41389
imp 25599 15752
imp 2370 41391
all 41392
all 41393
= 979 697
imp 41395 89
all 41396
imp 41397 89
imp 41398 89
imp 694 41399
imp 41400 89
imp 24904 41401
imp 2370 41402
all 41403
all 41404
imp 2370 24921
all 41406
all 41407
* 726 986
s 41409
= 7 41410
imp 41411 89
all 41412
imp 41413 89
* 1 41410
+ 41415 5
= 942 41416
imp 41417 89
all 41418
imp 41419 89
imp 41420 89
imp 41414 41421
imp 41422 89
imp 24936 41423
imp 2414 41424
all 41425
all 41426
= 979 2441
imp 41428 89
all 41429
imp 41430 89
imp 41431 89
imp 2439 41432
imp 41433 89
imp 25623 41434
imp 2414 41435
all 41436
all 41437
imp 24952 2467
imp 2414 41439
all 41440
all 41441
imp 24067 32260
imp 41443 89
imp 41444 89
imp 740 41445
imp 41446 89
imp 2512 41447
imp 32206 41448
imp 22044 41449
imp 2476 41450
all 41451
all 41452
all 41453
all 41454
imp 41442 41455
imp 41438 41456
imp 41427 41457
imp 41408 41458
imp 41405 41459
imp 41394 41460
imp 41390 41461
imp 41377 41462
all 41463
all 41464
all 41465
all 41466
= 7 26181
imp 41468 89
all 41469
imp 41470 89
+ 26186 5
= 2189 41472
imp 41473 89
all 41474
imp 41475 89
imp 41476 89
imp 41471 41477
imp 41478 89
= 670 26220
imp 41480 89
all 41481
imp 41482 89
+ 26225 117
= 24248 41484
imp 41485 89
all 41486
imp 41487 89
imp 41488 89
imp 41483 41489
imp 41490 89
= 855 26259
imp 41492 89
all 41493
imp 41494 89
+ 26264 517
= 24248 41496
imp 41497 89
all 41498
imp 41499 89
imp 41500 89
imp 41495 41501
imp 41502 89
imp 41503 89
imp 27410 41504
imp 41505 89
imp 41506 89
imp 27398 41507
imp 41508 89
imp 41509 89
imp 41491 41510
imp 41511 89
imp 41512 89
imp 27383 41513
imp 41514 89
imp 41515 89
imp 27371 41516
imp 41517 89
imp 41518 89
imp 770 41519
imp 41520 89
imp 41521 89
imp 766 41522
imp 41523 89
imp 41524 89
all 41525
imp 41526 89
imp 41527 89
all 41528
imp 41529 89
imp 41530 89
all 41531
imp 41532 89
imp 761 41533
imp 760 41534
all 41535
all 41536
imp 41537 89
imp 759 41538
imp 41539 89
imp 41540 89
imp 750 41541
imp 41542 89
imp 41543 89
imp 24159 41544
imp 41545 89
imp 41546 89
imp 740 41547
imp 41548 89
imp 41479 41549
imp 27356 41550
imp 27344 41551
imp 2126 41552
all 41553
all 41554
all 41555
all 41556
imp 24159 2300
imp 41558 89
imp 41559 89
imp 740 41560
imp 41561 89
imp 2168 41562
imp 2156 41563
imp 2141 41564
imp 2317 41565
all 41566
all 41567
all 41568
all 41569
imp 25777 1565
imp 2370 41571
all 41572
all 41573
imp 2370 25262
all 41575
all 41576
imp 2370 25266
all 41578
all 41579
* 726 942
s 41581
= 7 41582
imp 41583 89
all 41584
imp 41585 89
* 1 41582
+ 41587 5
= 949 41588
imp 41589 89
all 41590
imp 41591 89
imp 41592 89
imp 41586 41593
imp 41594 89
imp 2385 41595
imp 2414 41596
all 41597
all 41598
imp 939 2448
imp 2414 41600
all 41601
all 41602
imp 978 2467
imp 2414 41604
all 41605
all 41606
imp 24159 32147
imp 41608 89
imp 41609 89
imp 740 41610
imp 41611 89
imp 2512 41612
imp 2500 41613
imp 21939 41614
imp 2476 41615
all 41616
all 41617
all 41618
all 41619
imp 41607 41620
imp 41603 41621
imp 41599 41622
imp 41580 41623
imp 41577 41624
imp 41574 41625
imp 41570 41626
imp 41557 41627
all 41628
all 41629
all 41630
all 41631
all 41632
= 174 27075
imp 41634 89
all 41635
imp 41636 89
+ 27080 17
= 2179 41638
imp 41639 89
all 41640
imp 41641 89
imp 41642 89
imp 41637 41643
imp 41644 89
= 7 26486
imp 41646 89
all 41647
imp 41648 89
+ 26491 5
= 2196 41650
imp 41651 89
all 41652
imp 41653 89
imp 41654 89
imp 41649 41655
imp 41656 89
= 567 27109
imp 41658 89
all 41659
imp 41660 89
+ 27114 132
= 25749 41662
imp 41663 89
all 41664
imp 41665 89
imp 41666 89
imp 41661 41667
imp 41668 89
= 670 26525
imp 41670 89
all 41671
imp 41672 89
+ 26530 117
= 24341 41674
imp 41675 89
all 41676
imp 41677 89
imp 41678 89
imp 41673 41679
imp 41680 89
= 670 27143
imp 41682 89
all 41683
imp 41684 89
+ 27148 117
= 25749 41686
imp 41687 89
all 41688
imp 41689 89
imp 41690 89
imp 41685 41691
imp 41692 89
= 855 26564
imp 41694 89
all 41695
imp 41696 89
+ 26569 517
= 24341 41698
imp 41699 89
all 41700
imp 41701 89
imp 41702 89
imp 41697 41703
imp 41704 89
imp 41705 89
imp 41693 41706
imp 41707 89
imp 41708 89
imp 27609 41709
imp 41710 89
imp 41711 89
imp 41681 41712
imp 41713 89
imp 41714 89
imp 41669 41715
imp 41716 89
imp 41717 89
imp 27587 41718
imp 41719 89
imp 41720 89
imp 770 41721
imp 41722 89
imp 41723 89
imp 766 41724
imp 41725 89
imp 41726 89
all 41727
imp 41728 89
imp 41729 89
all 41730
imp 41731 89
imp 41732 89
all 41733
imp 41734 89
imp 761 41735
imp 760 41736
all 41737
all 41738
imp 41739 89
imp 759 41740
imp 41741 89
imp 41742 89
imp 750 41743
imp 41744 89
imp 41745 89
imp 24251 41746
imp 41747 89
imp 41748 89
imp 740 41749
imp 41750 89
imp 41657 41751
imp 41645 41752
imp 27565 41753
imp 2126 41754
all 41755
all 41756
all 41757
all 41758
imp 24251 25995
imp 41760 89
imp 41761 89
imp 740 41762
imp 41763 89
imp 25876 41764
imp 25864 41765
imp 25852 41766
imp 2317 41767
all 41768
all 41769
all 41770
all 41771
= 1000 1539
imp 41773 89
all 41774
imp 41775 89
imp 41776 89
imp 1537 41777
imp 41778 89
imp 26111 41779
imp 2370 41780
all 41781
all 41782
imp 2370 25600
all 41784
all 41785
imp 2370 25604
all 41787
all 41788
= 1000 2422
imp 41790 89
all 41791
imp 41792 89
imp 41793 89
imp 2420 41794
imp 41795 89
imp 24920 41796
imp 2414 41797
all 41798
all 41799
imp 24936 2448
imp 2414 41801
all 41802
all 41803
imp 25623 2467
imp 2414 41805
all 41806
all 41807
imp 24251 32060
imp 41809 89
imp 41810 89
imp 740 41811
imp 41812 89
imp 2512 41813
imp 2500 41814
imp 32009 41815
imp 2476 41816
all 41817
all 41818
all 41819
all 41820
imp 41808 41821
imp 41804 41822
imp 41800 41823
imp 41789 41824
imp 41786 41825
imp 41783 41826
imp 41772 41827
imp 41759 41828
all 41829
all 41830
all 41831
all 41832
all 41833
all 41834
= 174 27331
imp 41836 89
all 41837
imp 41838 89
+ 27336 17
= 24156 41840
imp 41841 89
all 41842
imp 41843 89
imp 41844 89
imp 41839 41845
imp 41846 89
= 7 26820
imp 41848 89
all 41849
imp 41850 89
+ 26825 5
= 2172 41852
imp 41853 89
all 41854
imp 41855 89
imp 41856 89
imp 41851 41857
imp 41858 89
= 567 27358
imp 41860 89
all 41861
imp 41862 89
+ 27363 132
= 26083 41864
imp 41865 89
all 41866
imp 41867 89
imp 41868 89
imp 41863 41869
imp 41870 89
= 670 26859
imp 41872 89
all 41873
imp 41874 89
+ 26864 117
= 25571 41876
imp 41877 89
all 41878
imp 41879 89
imp 41880 89
imp 41875 41881
imp 41882 89
= 670 27385
imp 41884 89
all 41885
imp 41886 89
+ 27390 117
= 26083 41888
imp 41889 89
all 41890
imp 41891 89
imp 41892 89
imp 41887 41893
imp 41894 89
= 855 26898
imp 41896 89
all 41897
imp 41898 89
+ 26903 517
= 25571 41900
imp 41901 89
all 41902
imp 41903 89
imp 41904 89
imp 41899 41905
imp 41906 89
imp 41907 89
imp 41895 41908
imp 41909 89
imp 41910 89
imp 27809 41911
imp 41912 89
imp 41913 89
imp 41883 41914
imp 41915 89
imp 41916 89
imp 41871 41917
imp 41918 89
imp 41919 89
imp 27794 41920
imp 41921 89
imp 41922 89
imp 770 41923
imp 41924 89
imp 41925 89
imp 766 41926
imp 41927 89
imp 41928 89
all 41929
imp 41930 89
imp 41931 89
all 41932
imp 41933 89
imp 41934 89
all 41935
imp 41936 89
imp 761 41937
imp 760 41938
all 41939
all 41940
imp 41941 89
imp 759 41942
imp 41943 89
imp 41944 89
imp 750 41945
imp 41946 89
imp 41947 89
imp 24344 41948
imp 41949 89
imp 41950 89
imp 740 41951
imp 41952 89
imp 41859 41953
imp 41847 41954
imp 27779 41955
imp 2126 41956
all 41957
all 41958
all 41959
all 41960
imp 24344 26337
imp 41962 89
imp 41963 89
imp 740 41964
imp 41965 89
imp 26218 41966
imp 26206 41967
imp 26194 41968
imp 2317 41969
all 41970
all 41971
all 41972
all 41973
imp 26429 1546
imp 2370 41975
all 41976
all 41977
imp 2370 25778
all 41979
all 41980
imp 2370 25782
all 41982
all 41983
imp 24467 2429
imp 2414 41985
all 41986
all 41987
imp 2385 2448
imp 2414 41989
all 41990
all 41991
imp 939 2467
imp 2414 41993
all 41994
all 41995
imp 2476 24352
all 41997
all 41998
all 41999
all 42000
imp 41996 42001
imp 41992 42002
imp 41988 42003
imp 41984 42004
imp 41981 42005
imp 41978 42006
imp 41974 42007
imp 41961 42008
all 42009
all 42010
all 42011
all 42012
all 42013
all 42014
all 42015
* 566 24341
s 42017
= 670 42018
imp 42019 89
all 42020
imp 42021 89
* 1 42018
+ 42023 117
= 25571 42024
imp 42025 89
all 42026
imp 42027 89
imp 42028 89
imp 42022 42029
imp 42030 89
= 174 27552
imp 42032 89
all 42033
imp 42034 89
+ 27557 17
= 24248 42036
imp 42037 89
all 42038
imp 42039 89
imp 42040 89
imp 42035 42041
imp 42042 89
= 7 27075
imp 42044 89
all 42045
imp 42046 89
+ 27080 5
= 2179 42048
imp 42049 89
all 42050
imp 42051 89
imp 42052 89
imp 42047 42053
imp 42054 89
* 173 26727
s 42056
= 772 42057
imp 42058 89
all 42059
imp 42060 89
* 1 42057
+ 42062 695
= 26995 42063
imp 42064 89
all 42065
imp 42066 89
imp 42067 89
imp 42061 42068
imp 42069 89
= 567 27574
imp 42071 89
all 42072
imp 42073 89
+ 27579 132
= 26401 42075
imp 42076 89
all 42077
imp 42078 89
imp 42079 89
imp 42074 42080
imp 42081 89
= 670 27109
imp 42083 89
all 42084
imp 42085 89
+ 27114 117
= 25749 42087
imp 42088 89
all 42089
imp 42090 89
imp 42091 89
imp 42086 42092
imp 42093 89
* 6 26727
s 42095
= 823 42096
imp 42097 89
all 42098
imp 42099 89
* 1 42096
+ 42101 369
= 26995 42102
imp 42103 89
all 42104
imp 42105 89
imp 42106 89
imp 42100 42107
imp 42108 89
= 670 27596
imp 42110 89
all 42111
imp 42112 89
+ 27601 117
= 26401 42114
imp 42115 89
all 42116
imp 42117 89
imp 42118 89
imp 42113 42119
imp 42120 89
= 855 27143
imp 42122 89
all 42123
imp 42124 89
+ 27148 517
= 25749 42126
imp 42127 89
all 42128
imp 42129 89
imp 42130 89
imp 42125 42131
imp 42132 89
imp 42133 89
imp 42121 42134
imp 42135 89
imp 42136 89
imp 42109 42137
imp 42138 89
imp 42139 89
imp 42094 42140
imp 42141 89
imp 42142 89
imp 42082 42143
imp 42144 89
imp 42145 89
imp 42070 42146
imp 42147 89
imp 42148 89
imp 770 42149
imp 42150 89
imp 42151 89
imp 766 42152
imp 42153 89
imp 42154 89
all 42155
imp 42156 89
imp 42157 89
all 42158
imp 42159 89
imp 42160 89
all 42161
imp 42162 89
imp 761 42163
imp 760 42164
all 42165
all 42166
imp 42167 89
imp 759 42168
imp 42169 89
imp 42170 89
imp 750 42171
imp 42172 89
imp 42173 89
imp 25574 42174
imp 42175 89
imp 42176 89
imp 740 42177
imp 42178 89
imp 42055 42179
imp 42043 42180
imp 42031 42181
imp 2126 42182
all 42183
all 42184
all 42185
all 42186
= 780 2346
imp 42188 89
all 42189
imp 42190 89
imp 42191 89
imp 2345 42192
imp 42193 89
= 2172 815
imp 42195 89
all 42196
imp 42197 89
imp 42198 89
imp 812 42199
imp 42200 89
= 2172 863
imp 42202 89
all 42203
imp 42204 89
imp 42205 89
imp 861 42206
imp 42207 89
imp 42208 89
imp 26589 42209
imp 42210 89
imp 42211 89
imp 26577 42212
imp 42213 89
imp 42214 89
imp 42201 42215
imp 42216 89
imp 42217 89
imp 26550 42218
imp 42219 89
imp 42220 89
imp 26538 42221
imp 42222 89
imp 42223 89
imp 770 42224
imp 42225 89
imp 42226 89
imp 766 42227
imp 42228 89
imp 42229 89
all 42230
imp 42231 89
imp 42232 89
all 42233
imp 42234 89
imp 42235 89
all 42236
imp 42237 89
imp 761 42238
imp 760 42239
all 42240
all 42241
imp 42242 89
imp 759 42243
imp 42244 89
imp 42245 89
imp 750 42246
imp 42247 89
imp 42248 89
imp 25574 42249
imp 42250 89
imp 42251 89
imp 740 42252
imp 42253 89
imp 42194 42254
imp 26511 42255
imp 26499 42256
imp 2317 42257
all 42258
all 42259
all 42260
all 42261
imp 26755 1546
imp 2370 42263
all 42264
all 42265
imp 2370 26112
all 42267
all 42268
imp 2370 26116
all 42270
all 42271
imp 24904 2429
imp 2414 42273
all 42274
all 42275
imp 24920 2448
imp 2414 42277
all 42278
all 42279
= 797 1520
imp 42281 89
all 42282
imp 42283 89
imp 42284 89
imp 1518 42285
imp 42286 89
imp 42287 2467
imp 2414 42288
all 42289
all 42290
imp 2476 27237
all 42292
all 42293
all 42294
all 42295
imp 42291 42296
imp 42280 42297
imp 42276 42298
imp 42272 42299
imp 42269 42300
imp 42266 42301
imp 42262 42302
imp 42187 42303
all 42304
all 42305
all 42306
all 42307
all 42308
all 42309
all 42310
all 42311
* 566 25571
s 42313
= 670 42314
imp 42315 89
all 42316
imp 42317 89
* 1 42314
+ 42319 117
= 25749 42320
imp 42321 89
all 42322
imp 42323 89
imp 42324 89
imp 42318 42325
imp 42326 89
= 174 27766
imp 42328 89
all 42329
imp 42330 89
+ 27771 17
= 24341 42332
imp 42333 89
all 42334
imp 42335 89
imp 42336 89
imp 42331 42337
imp 42338 89
= 7 27331
imp 42340 89
all 42341
imp 42342 89
+ 27336 5
= 24156 42344
imp 42345 89
all 42346
imp 42347 89
imp 42348 89
imp 42343 42349
imp 42350 89
* 173 26995
s 42352
= 772 42353
imp 42354 89
all 42355
imp 42356 89
* 1 42353
+ 42358 695
= 27243 42359
imp 42360 89
all 42361
imp 42362 89
imp 42363 89
imp 42357 42364
imp 42365 89
= 567 27781
imp 42367 89
all 42368
imp 42369 89
+ 27786 132
= 26727 42371
imp 42372 89
all 42373
imp 42374 89
imp 42375 89
imp 42370 42376
imp 42377 89
= 670 27358
imp 42379 89
all 42380
imp 42381 89
+ 27363 117
= 26083 42383
imp 42384 89
all 42385
imp 42386 89
imp 42387 89
imp 42382 42388
imp 42389 89
* 6 26995
s 42391
= 823 42392
imp 42393 89
all 42394
imp 42395 89
* 1 42392
+ 42397 369
= 27243 42398
imp 42399 89
all 42400
imp 42401 89
imp 42402 89
imp 42396 42403
imp 42404 89
= 670 27796
imp 42406 89
all 42407
imp 42408 89
+ 27801 117
= 26727 42410
imp 42411 89
all 42412
imp 42413 89
imp 42414 89
imp 42409 42415
imp 42416 89
= 855 27385
imp 42418 89
all 42419
imp 42420 89
+ 27390 517
= 26083 42422
imp 42423 89
all 42424
imp 42425 89
imp 42426 89
imp 42421 42427
imp 42428 89
imp 42429 89
imp 42417 42430
imp 42431 89
imp 42432 89
imp 42405 42433
imp 42434 89
imp 42435 89
imp 42390 42436
imp 42437 89
imp 42438 89
imp 42378 42439
imp 42440 89
imp 42441 89
imp 42366 42442
imp 42443 89
imp 42444 89
imp 770 42445
imp 42446 89
imp 42447 89
imp 766 42448
imp 42449 89
imp 42450 89
all 42451
imp 42452 89
imp 42453 89
all 42454
imp 42455 89
imp 42456 89
all 42457
imp 42458 89
imp 761 42459
imp 760 42460
all 42461
all 42462
imp 42463 89
imp 759 42464
imp 42465 89
imp 42466 89
imp 750 42467
imp 42468 89
imp 42469 89
imp 25752 42470
imp 42471 89
imp 42472 89
imp 740 42473
imp 42474 89
imp 42351 42475
imp 42339 42476
imp 42327 42477
imp 2126 42478
all 42479
all 42480
all 42481
all 42482
imp 26923 871
imp 42484 89
imp 42485 89
imp 26911 42486
imp 42487 89
imp 42488 89
imp 822 42489
imp 42490 89
imp 42491 89
imp 26884 42492
imp 42493 89
imp 42494 89
imp 26872 42495
imp 42496 89
imp 42497 89
imp 770 42498
imp 42499 89
imp 42500 89
imp 766 42501
imp 42502 89
imp 42503 89
all 42504
imp 42505 89
imp 42506 89
all 42507
imp 42508 89
imp 42509 89
all 42510
imp 42511 89
imp 761 42512
imp 760 42513
all 42514
all 42515
imp 42516 89
imp 759 42517
imp 42518 89
imp 42519 89
imp 750 42520
imp 42521 89
imp 42522 89
imp 25752 42523
imp 42524 89
imp 42525 89
imp 740 42526
imp 42527 89
imp 2353 42528
imp 26845 42529
imp 26833 42530
imp 2317 42531
all 42532
all 42533
all 42534
all 42535
imp 27023 1546
imp 2370 42537
all 42538
all 42539
imp 2370 26430
all 42541
all 42542
imp 2370 26434
all 42544
all 42545
imp 25261 2429
imp 2414 42547
all 42548
all 42549
imp 24467 2448
imp 2414 42551
all 42552
all 42553
imp 2476 27471
all 42555
all 42556
all 42557
all 42558
imp 2471 42559
imp 42554 42560
imp 42550 42561
imp 42546 42562
imp 42543 42563
imp 42540 42564
imp 42536 42565
imp 42483 42566
all 42567
all 42568
all 42569
all 42570
all 42571
all 42572
all 42573
all 42574
all 42575
* 566 25749
s 42577
= 670 42578
imp 42579 89
all 42580
imp 42581 89
* 1 42578
+ 42583 117
= 26083 42584
imp 42585 89
all 42586
imp 42587 89
imp 42588 89
imp 42582 42589
imp 42590 89
= 174 42018
imp 42592 89
all 42593
imp 42594 89
+ 42023 17
= 25571 42596
imp 42597 89
all 42598
imp 42599 89
imp 42600 89
imp 42595 42601
imp 42602 89
= 7 27552
imp 42604 89
all 42605
imp 42606 89
+ 27557 5
= 24248 42608
imp 42609 89
all 42610
imp 42611 89
imp 42612 89
imp 42607 42613
imp 42614 89
* 173 27243
s 42616
= 772 42617
imp 42618 89
all 42619
imp 42620 89
* 1 42617
+ 42622 695
= 27477 42623
imp 42624 89
all 42625
imp 42626 89
imp 42627 89
imp 42621 42628
imp 42629 89
= 567 42057
imp 42631 89
all 42632
imp 42633 89
+ 42062 132
= 26995 42635
imp 42636 89
all 42637
imp 42638 89
imp 42639 89
imp 42634 42640
imp 42641 89
= 670 27574
imp 42643 89
all 42644
imp 42645 89
+ 27579 117
= 26401 42647
imp 42648 89
all 42649
imp 42650 89
imp 42651 89
imp 42646 42652
imp 42653 89
* 6 27243
s 42655
= 823 42656
imp 42657 89
all 42658
imp 42659 89
* 1 42656
+ 42661 369
= 27477 42662
imp 42663 89
all 42664
imp 42665 89
imp 42666 89
imp 42660 42667
imp 42668 89
= 670 42096
imp 42670 89
all 42671
imp 42672 89
+ 42101 117
= 26995 42674
imp 42675 89
all 42676
imp 42677 89
imp 42678 89
imp 42673 42679
imp 42680 89
= 855 27596
imp 42682 89
all 42683
imp 42684 89
+ 27601 517
= 26401 42686
imp 42687 89
all 42688
imp 42689 89
imp 42690 89
imp 42685 42691
imp 42692 89
imp 42693 89
imp 42681 42694
imp 42695 89
imp 42696 89
imp 42669 42697
imp 42698 89
imp 42699 89
imp 42654 42700
imp 42701 89
imp 42702 89
imp 42642 42703
imp 42704 89
imp 42705 89
imp 42630 42706
imp 42707 89
imp 42708 89
imp 770 42709
imp 42710 89
imp 42711 89
imp 766 42712
imp 42713 89
imp 42714 89
all 42715
imp 42716 89
imp 42717 89
all 42718
imp 42719 89
imp 42720 89
all 42721
imp 42722 89
imp 761 42723
imp 760 42724
all 42725
all 42726
imp 42727 89
imp 759 42728
imp 42729 89
imp 42730 89
imp 750 42731
imp 42732 89
imp 42733 89
imp 26086 42734
imp 42735 89
imp 42736 89
imp 740 42737
imp 42738 89
imp 42615 42739
imp 42603 42740
imp 42591 42741
imp 2126 42742
all 42743
all 42744
all 42745
all 42746
= 2196 2334
imp 42748 89
all 42749
imp 42750 89
imp 42751 89
imp 2333 42752
imp 42753 89
= 24341 799
imp 42755 89
all 42756
imp 42757 89
imp 42758 89
imp 796 42759
imp 42760 89
= 24341 846
imp 42762 89
all 42763
imp 42764 89
imp 42765 89
imp 844 42766
imp 42767 89
imp 42768 871
imp 42769 89
imp 42770 89
imp 27156 42771
imp 42772 89
imp 42773 89
imp 822 42774
imp 42775 89
imp 42776 89
imp 42761 42777
imp 42778 89
imp 42779 89
imp 27122 42780
imp 42781 89
imp 42782 89
imp 770 42783
imp 42784 89
imp 42785 89
imp 766 42786
imp 42787 89
imp 42788 89
all 42789
imp 42790 89
imp 42791 89
all 42792
imp 42793 89
imp 42794 89
all 42795
imp 42796 89
imp 761 42797
imp 760 42798
all 42799
all 42800
imp 42801 89
imp 759 42802
imp 42803 89
imp 42804 89
imp 750 42805
imp 42806 89
imp 42807 89
imp 26086 42808
imp 42809 89
imp 42810 89
imp 740 42811
imp 42812 89
imp 2353 42813
imp 42754 42814
imp 27088 42815
imp 2317 42816
all 42817
all 42818
all 42819
all 42820
imp 27271 1546
imp 2370 42822
all 42823
all 42824
imp 2370 26756
all 42826
all 42827
imp 2370 26760
all 42829
all 42830
imp 25599 2429
imp 2414 42832
all 42833
all 42834
= 1265 1558
imp 42836 89
all 42837
imp 42838 89
imp 42839 89
imp 1556 42840
imp 42841 89
imp 42842 2448
imp 2414 42843
all 42844
all 42845
imp 2476 27677
all 42847
all 42848
all 42849
all 42850
imp 2471 42851
imp 42846 42852
imp 42835 42853
imp 42831 42854
imp 42828 42855
imp 42825 42856
imp 42821 42857
imp 42747 42858
all 42859
all 42860
all 42861
all 42862
all 42863
all 42864
all 42865
all 42866
all 42867
all 42868
* 566 26083
s 42870
= 670 42871
imp 42872 89
all 42873
imp 42874 89
* 1 42871
+ 42876 117
= 26401 42877
imp 42878 89
all 42879
imp 42880 89
imp 42881 89
imp 42875 42882
imp 42883 89
= 174 42314
imp 42885 89
all 42886
imp 42887 89
+ 42319 17
= 25749 42889
imp 42890 89
all 42891
imp 42892 89
imp 42893 89
imp 42888 42894
imp 42895 89
= 7 27766
imp 42897 89
all 42898
imp 42899 89
+ 27771 5
= 24341 42901
imp 42902 89
all 42903
imp 42904 89
imp 42905 89
imp 42900 42906
imp 42907 89
* 173 27477
s 42909
= 772 42910
imp 42911 89
all 42912
imp 42913 89
* 1 42910
+ 42915 695
= 27683 42916
imp 42917 89
all 42918
imp 42919 89
imp 42920 89
imp 42914 42921
imp 42922 89
= 567 42353
imp 42924 89
all 42925
imp 42926 89
+ 42358 132
= 27243 42928
imp 42929 89
all 42930
imp 42931 89
imp 42932 89
imp 42927 42933
imp 42934 89
= 670 27781
imp 42936 89
all 42937
imp 42938 89
+ 27786 117
= 26727 42940
imp 42941 89
all 42942
imp 42943 89
imp 42944 89
imp 42939 42945
imp 42946 89
* 6 27477
s 42948
= 823 42949
imp 42950 89
all 42951
imp 42952 89
* 1 42949
+ 42954 369
= 27683 42955
imp 42956 89
all 42957
imp 42958 89
imp 42959 89
imp 42953 42960
imp 42961 89
= 670 42392
imp 42963 89
all 42964
imp 42965 89
+ 42397 117
= 27243 42967
imp 42968 89
all 42969
imp 42970 89
imp 42971 89
imp 42966 42972
imp 42973 89
= 855 27796
imp 42975 89
all 42976
imp 42977 89
+ 27801 517
= 26727 42979
imp 42980 89
all 42981
imp 42982 89
imp 42983 89
imp 42978 42984
imp 42985 89
imp 42986 89
imp 42974 42987
imp 42988 89
imp 42989 89
imp 42962 42990
imp 42991 89
imp 42992 89
imp 42947 42993
imp 42994 89
imp 42995 89
imp 42935 42996
imp 42997 89
imp 42998 89
imp 42923 42999
imp 43000 89
imp 43001 89
imp 770 43002
imp 43003 89
imp 43004 89
imp 766 43005
imp 43006 89
imp 43007 89
all 43008
imp 43009 89
imp 43010 89
all 43011
imp 43012 89
imp 43013 89
all 43014
imp 43015 89
imp 761 43016
imp 760 43017
all 43018
all 43019
imp 43020 89
imp 759 43021
imp 43022 89
imp 43023 89
imp 750 43024
imp 43025 89
imp 43026 89
imp 26404 43027
imp 43028 89
imp 43029 89
imp 740 43030
imp 43031 89
imp 42908 43032
imp 42896 43033
imp 42884 43034
imp 2126 43035
all 43036
all 43037
all 43038
all 43039
imp 27398 874
imp 43041 89
imp 43042 89
imp 822 43043
imp 43044 89
imp 43045 89
imp 806 43046
imp 43047 89
imp 43048 89
imp 27371 43049
imp 43050 89
imp 43051 89
imp 770 43052
imp 43053 89
imp 43054 89
imp 766 43055
imp 43056 89
imp 43057 89
all 43058
imp 43059 89
imp 43060 89
all 43061
imp 43062 89
imp 43063 89
all 43064
imp 43065 89
imp 761 43066
imp 760 43067
all 43068
all 43069
imp 43070 89
imp 759 43071
imp 43072 89
imp 43073 89
imp 750 43074
imp 43075 89
imp 43076 89
imp 26404 43077
imp 43078 89
imp 43079 89
imp 740 43080
imp 43081 89
imp 2353 43082
imp 2341 43083
imp 27344 43084
imp 2317 43085
all 43086
all 43087
all 43088
all 43089
imp 27505 1546
imp 2370 43091
all 43092
all 43093
imp 2370 27024
all 43095
all 43096
imp 2370 27028
all 43098
all 43099
imp 25777 2429
imp 2414 43101
all 43102
all 43103
imp 2476 27867
all 43105
all 43106
all 43107
all 43108
imp 2471 43109
imp 2452 43110
imp 43104 43111
imp 43100 43112
imp 43097 43113
imp 43094 43114
imp 43090 43115
imp 43040 43116
all 43117
all 43118
all 43119
all 43120
all 43121
all 43122
all 43123
all 43124
all 43125
all 43126
all 43127
* 566 26401
s 43129
= 670 43130
imp 43131 89
all 43132
imp 43133 89
* 1 43130
+ 43135 117
= 26727 43136
imp 43137 89
all 43138
imp 43139 89
imp 43140 89
imp 43134 43141
imp 43142 89
= 174 42578
imp 43144 89
all 43145
imp 43146 89
+ 42583 17
= 26083 43148
imp 43149 89
all 43150
imp 43151 89
imp 43152 89
imp 43147 43153
imp 43154 89
= 7 42018
imp 43156 89
all 43157
imp 43158 89
+ 42023 5
= 25571 43160
imp 43161 89
all 43162
imp 43163 89
imp 43164 89
imp 43159 43165
imp 43166 89
* 173 27683
s 43168
= 772 43169
imp 43170 89
all 43171
imp 43172 89
* 1 43169
+ 43174 695
= 27873 43175
imp 43176 89
all 43177
imp 43178 89
imp 43179 89
imp 43173 43180
imp 43181 89
= 567 42617
imp 43183 89
all 43184
imp 43185 89
+ 42622 132
= 27477 43187
imp 43188 89
all 43189
imp 43190 89
imp 43191 89
imp 43186 43192
imp 43193 89
= 670 42057
imp 43195 89
all 43196
imp 43197 89
+ 42062 117
= 26995 43199
imp 43200 89
all 43201
imp 43202 89
imp 43203 89
imp 43198 43204
imp 43205 89
* 6 27683
s 43207
= 823 43208
imp 43209 89
all 43210
imp 43211 89
* 1 43208
+ 43213 369
= 27873 43214
imp 43215 89
all 43216
imp 43217 89
imp 43218 89
imp 43212 43219
imp 43220 89
= 670 42656
imp 43222 89
all 43223
imp 43224 89
+ 42661 117
= 27477 43226
imp 43227 89
all 43228
imp 43229 89
imp 43230 89
imp 43225 43231
imp 43232 89
= 855 42096
imp 43234 89
all 43235
imp 43236 89
+ 42101 517
= 26995 43238
imp 43239 89
all 43240
imp 43241 89
imp 43242 89
imp 43237 43243
imp 43244 89
imp 43245 89
imp 43233 43246
imp 43247 89
imp 43248 89
imp 43221 43249
imp 43250 89
imp 43251 89
imp 43206 43252
imp 43253 89
imp 43254 89
imp 43194 43255
imp 43256 89
imp 43257 89
imp 43182 43258
imp 43259 89
imp 43260 89
imp 770 43261
imp 43262 89
imp 43263 89
imp 766 43264
imp 43265 89
imp 43266 89
all 43267
imp 43268 89
imp 43269 89
all 43270
imp 43271 89
imp 43272 89
all 43273
imp 43274 89
imp 761 43275
imp 760 43276
all 43277
all 43278
imp 43279 89
imp 759 43280
imp 43281 89
imp 43282 89
imp 750 43283
imp 43284 89
imp 43285 89
imp 26730 43286
imp 43287 89
imp 43288 89
imp 740 43289
imp 43290 89
imp 43167 43291
imp 43155 43292
imp 43143 43293
imp 2126 43294
all 43295
all 43296
all 43297
all 43298
= 24248 2322
imp 43300 89
all 43301
imp 43302 89
imp 43303 89
imp 2321 43304
imp 43305 89
= 26401 782
imp 43307 89
all 43308
imp 43309 89
imp 43310 89
imp 779 43311
imp 43312 89
= 26401 831
imp 43314 89
all 43315
imp 43316 89
imp 43317 89
imp 829 43318
imp 43319 89
imp 43320 874
imp 43321 89
imp 43322 89
imp 822 43323
imp 43324 89
imp 43325 89
imp 806 43326
imp 43327 89
imp 43328 89
imp 43313 43329
imp 43330 89
imp 43331 89
imp 770 43332
imp 43333 89
imp 43334 89
imp 766 43335
imp 43336 89
imp 43337 89
all 43338
imp 43339 89
imp 43340 89
all 43341
imp 43342 89
imp 43343 89
all 43344
imp 43345 89
imp 761 43346
imp 760 43347
all 43348
all 43349
imp 43350 89
imp 759 43351
imp 43352 89
imp 43353 89
imp 750 43354
imp 43355 89
imp 43356 89
imp 26730 43357
imp 43358 89
imp 43359 89
imp 740 43360
imp 43361 89
imp 2353 43362
imp 2341 43363
imp 43306 43364
imp 2317 43365
all 43366
all 43367
all 43368
all 43369
imp 27711 1546
imp 2370 43371
all 43372
all 43373
imp 2370 27272
all 43375
all 43376
imp 2370 27276
all 43378
all 43379
= 2179 1009
imp 43381 89
all 43382
imp 43383 89
imp 43384 89
imp 1006 43385
imp 43386 89
imp 43387 2429
imp 2414 43388
all 43389
all 43390
imp 2476 28020
all 43392
all 43393
all 43394
all 43395
imp 2471 43396
imp 2452 43397
imp 43391 43398
imp 43380 43399
imp 43377 43400
imp 43374 43401
imp 43370 43402
imp 43299 43403
all 43404
all 43405
all 43406
all 43407
all 43408
all 43409
all 43410
all 43411
all 43412
all 43413
all 43414
all 43415
* 566 26727
s 43417
= 670 43418
imp 43419 89
all 43420
imp 43421 89
* 1 43418
+ 43423 117
= 26995 43424
imp 43425 89
all 43426
imp 43427 89
imp 43428 89
imp 43422 43429
imp 43430 89
= 174 42871
imp 43432 89
all 43433
imp 43434 89
+ 42876 17
= 26401 43436
imp 43437 89
all 43438
imp 43439 89
imp 43440 89
imp 43435 43441
imp 43442 89
= 7 42314
imp 43444 89
all 43445
imp 43446 89
+ 42319 5
= 25749 43448
imp 43449 89
all 43450
imp 43451 89
imp 43452 89
imp 43447 43453
imp 43454 89
* 173 27873
s 43456
= 772 43457
imp 43458 89
all 43459
imp 43460 89
* 1 43457
+ 43462 695
= 28026 43463
imp 43464 89
all 43465
imp 43466 89
imp 43467 89
imp 43461 43468
imp 43469 89
= 567 42910
imp 43471 89
all 43472
imp 43473 89
+ 42915 132
= 27683 43475
imp 43476 89
all 43477
imp 43478 89
imp 43479 89
imp 43474 43480
imp 43481 89
= 670 42353
imp 43483 89
all 43484
imp 43485 89
+ 42358 117
= 27243 43487
imp 43488 89
all 43489
imp 43490 89
imp 43491 89
imp 43486 43492
imp 43493 89
* 6 27873
s 43495
= 823 43496
imp 43497 89
all 43498
imp 43499 89
* 1 43496
+ 43501 369
= 28026 43502
imp 43503 89
all 43504
imp 43505 89
imp 43506 89
imp 43500 43507
imp 43508 89
= 670 42949
imp 43510 89
all 43511
imp 43512 89
+ 42954 117
= 27683 43514
imp 43515 89
all 43516
imp 43517 89
imp 43518 89
imp 43513 43519
imp 43520 89
= 855 42392
imp 43522 89
all 43523
imp 43524 89
+ 42397 517
= 27243 43526
imp 43527 89
all 43528
imp 43529 89
imp 43530 89
imp 43525 43531
imp 43532 89
imp 43533 89
imp 43521 43534
imp 43535 89
imp 43536 89
imp 43509 43537
imp 43538 89
imp 43539 89
imp 43494 43540
imp 43541 89
imp 43542 89
imp 43482 43543
imp 43544 89
imp 43545 89
imp 43470 43546
imp 43547 89
imp 43548 89
imp 770 43549
imp 43550 89
imp 43551 89
imp 766 43552
imp 43553 89
imp 43554 89
all 43555
imp 43556 89
imp 43557 89
all 43558
imp 43559 89
imp 43560 89
all 43561
imp 43562 89
imp 761 43563
imp 760 43564
all 43565
all 43566
imp 43567 89
imp 759 43568
imp 43569 89
imp 43570 89
imp 750 43571
imp 43572 89
imp 43573 89
imp 26998 43574
imp 43575 89
imp 43576 89
imp 740 43577
imp 43578 89
imp 43455 43579
imp 43443 43580
imp 43431 43581
imp 2126 43582
all 43583
all 43584
all 43585
all 43586
imp 2317 28098
all 43588
all 43589
all 43590
all 43591
imp 27901 1546
imp 2370 43593
all 43594
all 43595
imp 2370 27506
all 43597
all 43598
imp 2370 27510
all 43600
all 43601
imp 2476 28111
all 43603
all 43604
all 43605
all 43606
imp 2471 43607
imp 2452 43608
imp 2433 43609
imp 43602 43610
imp 43599 43611
imp 43596 43612
imp 43592 43613
imp 43587 43614
all 43615
all 43616
all 43617
all 43618
all 43619
all 43620
all 43621
all 43622
all 43623
all 43624
all 43625
all 43626
all 43627
* 566 26995
s 43629
= 670 43630
imp 43631 89
all 43632
imp 43633 89
* 1 43630
+ 43635 117
= 27243 43636
imp 43637 89
all 43638
imp 43639 89
imp 43640 89
imp 43634 43641
imp 43642 89
= 174 43130
imp 43644 89
all 43645
imp 43646 89
+ 43135 17
= 26727 43648
imp 43649 89
all 43650
imp 43651 89
imp 43652 89
imp 43647 43653
imp 43654 89
= 26083 2161
imp 43656 89
all 43657
imp 43658 89
imp 43659 89
imp 2160 43660
imp 43661 89
* 173 28026
s 43663
= 772 43664
imp 43665 89
all 43666
imp 43667 89
* 1 43664
+ 43669 695
= 28117 43670
imp 43671 89
all 43672
imp 43673 89
imp 43674 89
imp 43668 43675
imp 43676 89
= 567 43169
imp 43678 89
all 43679
imp 43680 89
+ 43174 132
= 27873 43682
imp 43683 89
all 43684
imp 43685 89
imp 43686 89
imp 43681 43687
imp 43688 89
= 27477 2210
imp 43690 89
all 43691
imp 43692 89
imp 43693 89
imp 2209 43694
imp 43695 89
* 6 28026
s 43697
= 823 43698
imp 43699 89
all 43700
imp 43701 89
* 1 43698
+ 43703 369
= 28117 43704
imp 43705 89
all 43706
imp 43707 89
imp 43708 89
imp 43702 43709
imp 43710 89
= 670 43208
imp 43712 89
all 43713
imp 43714 89
+ 43213 117
= 27873 43716
imp 43717 89
all 43718
imp 43719 89
imp 43720 89
imp 43715 43721
imp 43722 89
= 27477 2252
imp 43724 89
all 43725
imp 43726 89
imp 43727 89
imp 2251 43728
imp 43729 89
imp 43730 89
imp 43723 43731
imp 43732 89
imp 43733 89
imp 43711 43734
imp 43735 89
imp 43736 89
imp 43696 43737
imp 43738 89
imp 43739 89
imp 43689 43740
imp 43741 89
imp 43742 89
imp 43677 43743
imp 43744 89
imp 43745 89
imp 770 43746
imp 43747 89
imp 43748 89
imp 766 43749
imp 43750 89
imp 43751 89
all 43752
imp 43753 89
imp 43754 89
all 43755
imp 43756 89
imp 43757 89
all 43758
imp 43759 89
imp 761 43760
imp 760 43761
all 43762
all 43763
imp 43764 89
imp 759 43765
imp 43766 89
imp 43767 89
imp 750 43768
imp 43769 89
imp 43770 89
imp 27246 43771
imp 43772 89
imp 43773 89
imp 740 43774
imp 43775 89
imp 43662 43776
imp 43655 43777
imp 43643 43778
imp 2126 43779
all 43780
all 43781
all 43782
all 43783
imp 27246 911
imp 43785 89
imp 43786 89
imp 740 43787
imp 43788 89
imp 2353 43789
imp 2341 43790
imp 2329 43791
imp 2317 43792
all 43793
all 43794
all 43795
all 43796
= 7 27781
imp 43798 89
all 43799
imp 43800 89
+ 27786 5
= 26727 43802
imp 43803 89
all 43804
imp 43805 89
imp 43806 89
imp 43801 43807
imp 43808 89
imp 43809 1546
imp 2370 43810
all 43811
all 43812
imp 2370 27712
all 43814
all 43815
= 25571 971
imp 43817 89
all 43818
imp 43819 89
imp 43820 89
imp 969 43821
imp 43822 89
imp 43823 2406
imp 2370 43824
all 43825
all 43826
imp 2476 31476
all 43828
all 43829
all 43830
all 43831
imp 2471 43832
imp 2452 43833
imp 2433 43834
imp 43827 43835
imp 43816 43836
imp 43813 43837
imp 43797 43838
imp 43784 43839
all 43840
all 43841
all 43842
all 43843
all 43844
all 43845
all 43846
all 43847
all 43848
all 43849
all 43850
all 43851
all 43852
all 43853
* 566 27243
s 43855
= 670 43856
imp 43857 89
all 43858
imp 43859 89
* 1 43856
+ 43861 117
= 27477 43862
imp 43863 89
all 43864
imp 43865 89
imp 43866 89
imp 43860 43867
imp 43868 89
= 174 43418
imp 43870 89
all 43871
imp 43872 89
+ 43423 17
= 26995 43874
imp 43875 89
all 43876
imp 43877 89
imp 43878 89
imp 43873 43879
imp 43880 89
* 173 28117
s 43882
= 772 43883
imp 43884 89
all 43885
imp 43886 89
* 1 43883
+ 43888 695
= 30184 43889
imp 43890 89
all 43891
imp 43892 89
imp 43893 89
imp 43887 43894
imp 43895 89
= 567 43457
imp 43897 89
all 43898
imp 43899 89
+ 43462 132
= 28026 43901
imp 43902 89
all 43903
imp 43904 89
imp 43905 89
imp 43900 43906
imp 43907 89
* 6 28117
s 43909
= 823 43910
imp 43911 89
all 43912
imp 43913 89
* 1 43910
+ 43915 369
= 30184 43916
imp 43917 89
all 43918
imp 43919 89
imp 43920 89
imp 43914 43921
imp 43922 89
= 670 43496
imp 43924 89
all 43925
imp 43926 89
+ 43501 117
= 28026 43928
imp 43929 89
all 43930
imp 43931 89
imp 43932 89
imp 43927 43933
imp 43934 89
imp 43935 2260
imp 43936 89
imp 43937 89
imp 43923 43938
imp 43939 89
imp 43940 89
imp 2217 43941
imp 43942 89
imp 43943 89
imp 43908 43944
imp 43945 89
imp 43946 89
imp 43896 43947
imp 43948 89
imp 43949 89
imp 770 43950
imp 43951 89
imp 43952 89
imp 766 43953
imp 43954 89
imp 43955 89
all 43956
imp 43957 89
imp 43958 89
all 43959
imp 43960 89
imp 43961 89
all 43962
imp 43963 89
imp 761 43964
imp 760 43965
all 43966
all 43967
imp 43968 89
imp 759 43969
imp 43970 89
imp 43971 89
imp 750 43972
imp 43973 89
imp 43974 89
imp 27480 43975
imp 43976 89
imp 43977 89
imp 740 43978
imp 43979 89
imp 2168 43980
imp 43881 43981
imp 43869 43982
imp 2126 43983
all 43984
all 43985
all 43986
all 43987
imp 27480 911
imp 43989 89
imp 43990 89
imp 740 43991
imp 43992 89
imp 2353 43993
imp 2341 43994
imp 2329 43995
imp 2317 43996
all 43997
all 43998
all 43999
all 44000
= 7 42057
imp 44002 89
all 44003
imp 44004 89
+ 42062 5
= 26995 44006
imp 44007 89
all 44008
imp 44009 89
imp 44010 89
imp 44005 44011
imp 44012 89
imp 44013 1546
imp 2370 44014
all 44015
all 44016
imp 2370 27902
all 44018
all 44019
imp 2476 31565
all 44021
all 44022
all 44023
all 44024
imp 2471 44025
imp 2452 44026
imp 2433 44027
imp 2410 44028
imp 44020 44029
imp 44017 44030
imp 44001 44031
imp 43988 44032
all 44033
all 44034
all 44035
all 44036
all 44037
all 44038
all 44039
all 44040
all 44041
all 44042
all 44043
all 44044
all 44045
all 44046
all 44047
* 566 27477
s 44049
= 670 44050
imp 44051 89
all 44052
imp 44053 89
* 1 44050
+ 44055 117
= 27683 44056
imp 44057 89
all 44058
imp 44059 89
imp 44060 89
imp 44054 44061
imp 44062 89
= 27243 2149
imp 44064 89
all 44065
imp 44066 89
imp 44067 89
imp 2147 44068
imp 44069 89
* 173 30184
s 44071
= 772 44072
imp 44073 89
all 44074
imp 44075 89
* 1 44072
+ 44077 695
= 30244 44078
imp 44079 89
all 44080
imp 44081 89
imp 44082 89
imp 44076 44083
imp 44084 89
= 28117 2198
imp 44086 89
all 44087
imp 44088 89
imp 44089 89
imp 2195 44090
imp 44091 89
* 6 30184
s 44093
= 823 44094
imp 44095 89
all 44096
imp 44097 89
* 1 44094
+ 44099 369
= 30244 44100
imp 44101 89
all 44102
imp 44103 89
imp 44104 89
imp 44098 44105
imp 44106 89
= 28117 2240
imp 44108 89
all 44109
imp 44110 89
imp 44111 89
imp 2238 44112
imp 44113 89
imp 44114 2260
imp 44115 89
imp 44116 89
imp 44107 44117
imp 44118 89
imp 44119 89
imp 2217 44120
imp 44121 89
imp 44122 89
imp 44092 44123
imp 44124 89
imp 44125 89
imp 44085 44126
imp 44127 89
imp 44128 89
imp 770 44129
imp 44130 89
imp 44131 89
imp 766 44132
imp 44133 89
imp 44134 89
all 44135
imp 44136 89
imp 44137 89
all 44138
imp 44139 89
imp 44140 89
all 44141
imp 44142 89
imp 761 44143
imp 760 44144
all 44145
all 44146
imp 44147 89
imp 759 44148
imp 44149 89
imp 44150 89
imp 750 44151
imp 44152 89
imp 44153 89
imp 27686 44154
imp 44155 89
imp 44156 89
imp 740 44157
imp 44158 89
imp 2168 44159
imp 44070 44160
imp 44063 44161
imp 2126 44162
all 44163
all 44164
all 44165
all 44166
imp 27686 911
imp 44168 89
imp 44169 89
imp 740 44170
imp 44171 89
imp 2353 44172
imp 2341 44173
imp 2329 44174
imp 2317 44175
all 44176
all 44177
all 44178
all 44179
= 7 42353
imp 44181 89
all 44182
imp 44183 89
+ 42358 5
= 27243 44185
imp 44186 89
all 44187
imp 44188 89
imp 44189 89
imp 44184 44190
imp 44191 89
imp 44192 1546
imp 2370 44193
all 44194
all 44195
= 26727 932
imp 44197 89
all 44198
imp 44199 89
imp 44200 89
imp 930 44201
imp 44202 89
imp 44203 704
imp 2370 44204
all 44205
all 44206
imp 2476 31654
all 44208
all 44209
all 44210
all 44211
imp 2471 44212
imp 2452 44213
imp 2433 44214
imp 2410 44215
imp 44207 44216
imp 44196 44217
imp 44180 44218
imp 44167 44219
all 44220
all 44221
all 44222
all 44223
all 44224
all 44225
all 44226
all 44227
all 44228
all 44229
all 44230
all 44231
all 44232
all 44233
all 44234
all 44235
* 566 27683
s 44237
= 670 44238
imp 44239 89
all 44240
imp 44241 89
* 1 44238
+ 44243 117
= 27873 44244
imp 44245 89
all 44246
imp 44247 89
imp 44248 89
imp 44242 44249
imp 44250 89
* 173 30244
s 44252
= 772 44253
imp 44254 89
all 44255
imp 44256 89
v n47
* 1 44253
+ 44259 695
= 44258 44260
imp 44261 89
all 44262
imp 44263 89
imp 44264 89
imp 44257 44265
imp 44266 89
* 6 30244
s 44268
= 823 44269
imp 44270 89
all 44271
imp 44272 89
* 1 44269
+ 44274 369
= 44258 44275
imp 44276 89
all 44277
imp 44278 89
imp 44279 89
imp 44273 44280
imp 44281 89
imp 44282 2263
imp 44283 89
imp 44284 89
imp 2217 44285
imp 44286 89
imp 44287 89
imp 2205 44288
imp 44289 89
imp 44290 89
imp 44267 44291
imp 44292 89
imp 44293 89
imp 770 44294
imp 44295 89
imp 44296 89
imp 766 44297
imp 44298 89
imp 44299 89
all 44300
imp 44301 89
imp 44302 89
all 44303
imp 44304 89
imp 44305 89
all 44306
imp 44307 89
imp 761 44308
imp 760 44309
all 44310
all 44311
imp 44312 89
imp 759 44313
imp 44314 89
imp 44315 89
imp 750 44316
imp 44317 89
imp 44318 89
imp 27876 44319
imp 44320 89
imp 44321 89
imp 740 44322
imp 44323 89
imp 2168 44324
imp 2156 44325
imp 44251 44326
imp 2126 44327
all 44328
all 44329
all 44330
all 44331
imp 27876 911
imp 44333 89
imp 44334 89
imp 740 44335
imp 44336 89
imp 2353 44337
imp 2341 44338
imp 2329 44339
imp 2317 44340
all 44341
all 44342
all 44343
all 44344
= 7 42617
imp 44346 89
all 44347
imp 44348 89
+ 42622 5
= 27477 44350
imp 44351 89
all 44352
imp 44353 89
imp 44354 89
imp 44349 44355
imp 44356 89
imp 44357 1546
imp 2370 44358
all 44359
all 44360
imp 2476 31743
all 44362
all 44363
all 44364
all 44365
imp 2471 44366
imp 2452 44367
imp 2433 44368
imp 2410 44369
imp 2393 44370
imp 44361 44371
imp 44345 44372
imp 44332 44373
all 44374
all 44375
all 44376
all 44377
all 44378
all 44379
all 44380
all 44381
all 44382
all 44383
all 44384
all 44385
all 44386
all 44387
all 44388
all 44389
all 44390
= 28026 2134
imp 44392 89
all 44393
imp 44394 89
imp 44395 89
imp 2132 44396
imp 44397 89
v n48
= 44399 2181
imp 44400 89
all 44401
imp 44402 89
imp 44403 89
imp 2178 44404
imp 44405 89
= 44399 2225
imp 44407 89
all 44408
imp 44409 89
imp 44410 89
imp 2223 44411
imp 44412 89
imp 44413 2263
imp 44414 89
imp 44415 89
imp 2217 44416
imp 44417 89
imp 44418 89
imp 2205 44419
imp 44420 89
imp 44421 89
imp 44406 44422
imp 44423 89
imp 44424 89
imp 770 44425
imp 44426 89
imp 44427 89
imp 766 44428
imp 44429 89
imp 44430 89
all 44431
imp 44432 89
imp 44433 89
all 44434
imp 44435 89
imp 44436 89
all 44437
imp 44438 89
imp 761 44439
imp 760 44440
all 44441
all 44442
imp 44443 89
imp 759 44444
imp 44445 89
imp 44446 89
imp 750 44447
imp 44448 89
imp 44449 89
imp 28029 44450
imp 44451 89
imp 44452 89
imp 740 44453
imp 44454 89
imp 2168 44455
imp 2156 44456
imp 44398 44457
imp 2126 44458
all 44459
all 44460
all 44461
all 44462
imp 28029 911
imp 44464 89
imp 44465 89
imp 740 44466
imp 44467 89
imp 2353 44468
imp 2341 44469
imp 2329 44470
imp 2317 44471
all 44472
all 44473
all 44474
all 44475
= 27683 2378
imp 44477 89
all 44478
imp 44479 89
imp 44480 89
imp 2376 44481
imp 44482 89
imp 44483 1546
imp 2370 44484
all 44485
all 44486
imp 2476 31832
all 44488
all 44489
all 44490
all 44491
imp 2471 44492
imp 2452 44493
imp 2433 44494
imp 2410 44495
imp 2393 44496
imp 44487 44497
imp 44476 44498
imp 44463 44499
all 44500
all 44501
all 44502
all 44503
all 44504
all 44505
all 44506
all 44507
all 44508
all 44509
all 44510
all 44511
all 44512
all 44513
all 44514
all 44515
all 44516
all 44517
imp 28120 2300
imp 44519 89
imp 44520 89
imp 740 44521
imp 44522 89
imp 2168 44523
imp 2156 44524
imp 2141 44525
imp 2126 44526
all 44527
all 44528
all 44529
all 44530
imp 28120 911
imp 44532 89
imp 44533 89
imp 740 44534
imp 44535 89
imp 2353 44536
imp 2341 44537
imp 2329 44538
imp 2317 44539
all 44540
all 44541
all 44542
all 44543
imp 2476 31921
all 44545
all 44546
all 44547
all 44548
imp 2471 44549
imp 2452 44550
imp 2433 44551
imp 2410 44552
imp 2393 44553
imp 2389 44554
imp 44544 44555
imp 44531 44556
all 44557
all 44558
all 44559
all 44560
all 44561
all 44562
all 44563
all 44564
all 44565
all 44566
all 44567
all 44568
all 44569
all 44570
all 44571
all 44572
all 44573
all 44574
all 44575
spec 2578 790 4973
spec 44576 813 44577
spec 44518 743 44578
spec 44391 963 44579
spec 44236 1007 44580
spec 44048 1000 44581
spec 43854 949 44582
spec 43628 942 44583
spec 43416 986 44584
spec 43128 979 44585
spec 42869 1023 44586
spec 42576 762 44587
spec 42312 695 44588
spec 42016 369 44589
spec 41835 132 44590
spec 41633 117 44591
spec 41467 17 44592
spec 41287 5 44593
spec 41208 1 44594
spec 41093 524 44595
spec 41032 517 44596
mp 40870 44597 4973
mp 40861 44598 4973
mp 2626 44599 4973
mp 2630 44600 4973
mp 2634 44601 4973
mp 2655 44602 4973
mp 2674 44603 4973
mp 2693 44604 4973
mp 2618 4973 44605
mp 2626 4973 4973
mp 2630 4973 4973
mp 2634 4973 4973
mp 2655 4973 4973
mp 2674 4973 4973
mp 2693 44611 4973
intro 44612
mp 2696 44610 44613
intro 44614
mp 2699 44609 44615
intro 44616
mp 2702 44608 44617
intro 44618
mp 2705 44607 44619
intro 44620
mp 2708 44606 44621
intro 44622
mp 2711 40852 44623
intro 44624
mp 40850 40851 44625
intro 44626
mp 40747 40748 44627
intro 44628
mp 40680 40681 44629
intro 44630
mp 40588 40589 44631
intro 44632
mp 40525 40526 44633
intro 44634
intro 44635
mp 2693 4973 4973
intro 44637
intro 44638
mp 40159 4973 44639
intro 44640
dne 44641
mp 2693 44636 44642
intro 44643
intro 44609
intro 44645
mp 40159 4973 44646
intro 44647
dne 44648
mp 2634 44644 44649
intro 44650
mp 40160 44651 4973
mp 40454 4973 44652
intro 44653
gen 44654
mp 40162 4973 44655
intro 44656
dne 44657
mp 40336 4973 44658
intro 44659
gen 44660
mp 40165 40210 44661
intro 44662
dne 44663
intro 44664
mp 39843 4973 4973
intro 44666
intro 44667
mp 39845 4973 44668
intro 44669
dne 44670
mp 39843 44665 44671
intro 44672
mp 39839 4973 4973
intro 44674
intro 44675
mp 39845 4973 44676
intro 44677
dne 44678
mp 39839 44673 44679
intro 44680
mp 39846 44681 4973
mp 40158 4973 44682
intro 44683
gen 44684
mp 39848 4973 44685
intro 44686
dne 44687
mp 40032 4973 44688
intro 44689
gen 44690
mp 39851 39906 44691
intro 44692
dne 44693
intro 44694
mp 39450 4973 4973
intro 44696
intro 44697
mp 39452 4973 44698
intro 44699
dne 44700
mp 39450 44695 44701
intro 44702
mp 39430 4973 4973
intro 44704
intro 44705
mp 39452 4973 44706
intro 44707
dne 44708
mp 39430 44703 44709
intro 44710
mp 39453 44711 4973
mp 39836 4973 44712
intro 44713
gen 44714
mp 39455 4973 44715
intro 44716
dne 44717
mp 39716 4973 44718
intro 44719
gen 44720
mp 39458 39594 44721
intro 44722
dne 44723
intro 44724
intro 44725
gen 44726
gen 44727
gen 44728
gen 44729
gen 44730
gen 44731
gen 44732
gen 44733
gen 44734
gen 44735
gen 44736
gen 44737
gen 44738
gen 44739
gen 44740
mp 2746 39427 44741
intro 44742
imp 2126 89
= 9381 132
imp 44745 89
all 44746
imp 11250 89
= 8 369
imp 44749 89
all 44750
imp 44751 89
imp 44748 44752
spec 2107 117 4973
spec 44753 369 44754
mp 44744 44755 4973
imp 8176 18850
= 5 1265
imp 738 44758
imp 16555 44759
= 117 747
imp 44761 4316
= 752 132
imp 44763 89
all 44764
imp 44765 89
imp 738 6353
imp 44766 44767
= 369 6
= 132 198
= 7 1023
imp 44771 89
all 44772
imp 44773 89
= 1974 965
imp 44775 89
all 44776
imp 44777 89
+ 970 762
= 743 44779
imp 44780 89
all 44781
imp 44782 89
imp 44783 89
imp 44778 44784
imp 44785 89
= 2007 16993
imp 44787 89
all 44788
imp 44789 89
+ 16998 524
= 949 44791
imp 44792 89
all 44793
imp 44794 89
imp 44795 89
imp 44790 44796
imp 44797 89
imp 44798 89
imp 24804 44799
imp 44800 89
imp 44801 89
imp 24792 44802
imp 44803 89
imp 44804 89
imp 24780 44805
imp 44806 89
imp 44807 89
imp 24768 44808
imp 44809 89
imp 44810 89
imp 44786 44811
imp 44812 89
imp 44813 89
imp 44774 44814
imp 44815 89
imp 44816 89
imp 2622 44817
imp 44818 89
imp 44819 89
all 44820
imp 44821 89
imp 44822 89
all 44823
imp 44824 89
imp 44825 89
all 44826
imp 44827 89
imp 44770 44828
imp 44769 44829
all 44830
all 44831
imp 44832 89
imp 44768 44833
imp 44834 89
imp 44835 89
imp 44762 44836
imp 44837 89
imp 44838 89
imp 44760 44839
imp 44840 89
imp 44841 89
imp 44757 44842
imp 44843 89
imp 939 89
all 44845
imp 24936 89
all 44847
imp 44848 89
= 773 323
imp 44850 89
all 44851
imp 44852 89
imp 44853 89
imp 312 44854
imp 44855 89
imp 44856 89
all 44857
imp 44858 89
all 44859
spec 340 743 4973
spec 44860 963 44861
spec 44849 1 44862
imp 4678 18851
= 17 2189
imp 8176 44865
imp 16556 44866
= 132 747
imp 44868 10829
= 752 369
imp 44870 89
all 44871
imp 44872 89
imp 8176 741
imp 44873 44874
= 517 6
= 7 979
imp 44877 89
all 44878
imp 44879 89
= 3318 808
imp 44881 89
all 44882
imp 44883 89
+ 814 1023
= 813 44885
imp 44886 89
all 44887
imp 44888 89
imp 44889 89
imp 44884 44890
imp 44891 89
= 772 1107
imp 44893 89
all 44894
imp 44895 89
+ 1112 695
= 1000 44897
imp 44898 89
all 44899
imp 44900 89
imp 44901 89
imp 44896 44902
imp 44903 89
imp 44904 89
imp 1720 44905
imp 44906 89
imp 44907 89
imp 1708 44908
imp 44909 89
imp 44910 89
imp 1696 44911
imp 44912 89
imp 44913 89
imp 1684 44914
imp 44915 89
imp 44916 89
imp 44892 44917
imp 44918 89
imp 44919 89
imp 44880 44920
imp 44921 89
imp 44922 89
imp 38787 44923
imp 44924 89
imp 44925 89
all 44926
imp 44927 89
imp 44928 89
all 44929
imp 44930 89
imp 44931 89
all 44932
imp 44933 89
imp 11021 44934
imp 44876 44935
all 44936
all 44937
imp 44938 89
imp 44875 44939
imp 44940 89
imp 44941 89
imp 44869 44942
imp 44943 89
imp 44944 89
imp 44867 44945
imp 44946 89
imp 44947 89
imp 44864 44948
imp 44949 89
* 288 743
s 44951
= 7 44952
imp 44953 89
all 44954
imp 44955 89
* 1 44952
+ 44957 5
= 813 44958
imp 44959 89
all 44960
imp 44961 89
imp 44962 89
imp 44956 44963
imp 44964 89
imp 44965 89
all 44966
imp 44846 89
= 797 323
imp 44969 89
all 44970
imp 44971 89
imp 44972 89
imp 312 44973
imp 44974 89
imp 44975 89
all 44976
imp 44977 89
all 44978
spec 340 963 4973
spec 44979 1007 44980
spec 44968 5 44981
imp 8281 18852
= 117 2196
imp 4678 44984
imp 16557 44985
= 369 747
imp 4678 8176
imp 44987 44988
= 752 517
imp 44990 89
all 44991
imp 44992 89
imp 4678 16555
imp 44993 44994
= 524 6
= 517 198
= 7 986
imp 44998 89
all 44999
imp 45000 89
= 3305 926
imp 45002 89
all 45003
imp 45004 89
+ 931 979
= 790 45006
imp 45007 89
all 45008
imp 45009 89
imp 45010 89
imp 45005 45011
imp 45012 89
= 1974 17233
imp 45014 89
all 45015
imp 45016 89
+ 17238 762
= 1007 45018
imp 45019 89
all 45020
imp 45021 89
imp 45022 89
imp 45017 45023
imp 45024 89
imp 45025 89
imp 22128 45026
imp 45027 89
imp 45028 89
imp 22116 45029
imp 45030 89
imp 45031 89
imp 22104 45032
imp 45033 89
imp 45034 89
imp 22092 45035
imp 45036 89
imp 45037 89
imp 45013 45038
imp 45039 89
imp 45040 89
imp 45001 45041
imp 45042 89
imp 45043 89
imp 31270 45044
imp 45045 89
imp 45046 89
all 45047
imp 45048 89
imp 45049 89
all 45050
imp 45051 89
imp 45052 89
all 45053
imp 45054 89
imp 44997 45055
imp 44996 45056
all 45057
all 45058
imp 45059 89
imp 44995 45060
imp 45061 89
imp 45062 89
imp 44989 45063
imp 45064 89
imp 45065 89
imp 44986 45066
imp 45067 89
imp 45068 89
imp 44983 45069
imp 45070 89
imp 25097 89
all 45072
imp 25623 89
all 45074
imp 45075 89
= 790 323
imp 45077 89
all 45078
imp 45079 89
imp 45080 89
imp 312 45081
imp 45082 89
imp 45083 89
all 45084
imp 45085 89
all 45086
spec 340 1007 4973
spec 45087 1000 45088
spec 45076 17 45089
imp 8337 18853
= 132 2172
imp 8281 45092
imp 16558 45093
= 517 747
imp 8281 4678
imp 45095 45096
= 752 524
imp 45098 89
all 45099
imp 45100 89
imp 8281 16556
imp 45101 45102
= 695 6
= 524 198
= 7 942
imp 45106 89
all 45107
imp 45108 89
= 3367 792
imp 45110 89
all 45111
imp 45112 89
+ 798 986
= 797 45114
imp 45115 89
all 45116
imp 45117 89
imp 45118 89
imp 45113 45119
imp 45120 89
= 3318 1092
imp 45122 89
all 45123
imp 45124 89
+ 1097 1023
= 963 45126
imp 45127 89
all 45128
imp 45129 89
imp 45130 89
imp 45125 45131
imp 45132 89
imp 45133 89
imp 1454 45134
imp 45135 89
imp 45136 89
imp 1442 45137
imp 45138 89
imp 45139 89
imp 1430 45140
imp 45141 89
imp 45142 89
imp 1418 45143
imp 45144 89
imp 45145 89
imp 45121 45146
imp 45147 89
imp 45148 89
imp 45109 45149
imp 45150 89
imp 45151 89
imp 39928 45152
imp 45153 89
imp 45154 89
all 45155
imp 45156 89
imp 45157 89
all 45158
imp 45159 89
imp 45160 89
all 45161
imp 45162 89
imp 45105 45163
imp 45104 45164
all 45165
all 45166
imp 45167 89
imp 45103 45168
imp 45169 89
imp 45170 89
imp 45097 45171
imp 45172 89
imp 45173 89
imp 45094 45174
imp 45175 89
imp 45176 89
imp 45091 45177
imp 45178 89
= 2007 2143
imp 45180 89
all 45181
imp 45182 89
+ 2148 524
= 773 45184
imp 45185 89
all 45186
imp 45187 89
imp 45188 89
imp 45183 45189
imp 45190 89
= 855 1211
imp 45192 89
all 45193
imp 45194 89
+ 1216 517
= 790 45196
imp 45197 89
all 45198
imp 45199 89
imp 45200 89
imp 45195 45201
imp 45202 89
= 823 1226
imp 45204 89
all 45205
imp 45206 89
+ 1231 369
= 743 45208
imp 45209 89
all 45210
imp 45211 89
imp 45212 89
imp 45207 45213
imp 45214 89
imp 17958 18854
= 369 2179
imp 8337 45217
imp 16559 45218
= 524 747
imp 8337 8281
imp 45220 45221
= 752 695
imp 45223 89
all 45224
imp 45225 89
imp 8337 16557
imp 45226 45227
= 762 6
= 695 198
= 5141 2372
imp 45231 89
all 45232
imp 45233 89
+ 2377 942
= 773 45235
imp 45236 89
all 45237
imp 45238 89
imp 45239 89
imp 45234 45240
imp 45241 89
= 3305 21801
imp 45243 89
all 45244
imp 45245 89
+ 21806 979
= 743 45247
imp 45248 89
all 45249
imp 45250 89
imp 45251 89
imp 45246 45252
imp 45253 89
imp 45254 89
imp 21799 45255
imp 45256 89
imp 45257 89
imp 21784 45258
imp 45259 89
imp 45260 89
imp 21772 45261
imp 45262 89
imp 45263 89
imp 21760 45264
imp 45265 89
imp 45266 89
imp 45242 45267
imp 45268 89
imp 45269 89
imp 8304 45270
imp 45271 89
imp 45272 89
imp 688 45273
imp 45274 89
imp 45275 89
all 45276
imp 45277 89
imp 45278 89
all 45279
imp 45280 89
imp 45281 89
all 45282
imp 45283 89
imp 45230 45284
imp 45229 45285
all 45286
all 45287
imp 45288 89
imp 45228 45289
imp 45290 89
imp 45291 89
imp 45222 45292
imp 45293 89
imp 45294 89
imp 45219 45295
imp 45296 89
imp 45297 89
imp 45216 45298
imp 45299 89
+ 762 117
* 30910 942
s 45302
= 7 45303
imp 45304 89
all 45305
imp 45306 89
* 1 45303
+ 45308 5
= 949 45309
imp 45310 89
all 45311
imp 45312 89
imp 45313 89
imp 45307 45314
imp 45315 89
imp 939 45316
imp 38787 45317
all 45318
all 45319
* 30910 1000
s 45321
= 7 45322
imp 45323 89
all 45324
imp 45325 89
* 1 45322
+ 45327 5
= 1007 45328
imp 45329 89
all 45330
imp 45331 89
imp 45332 89
imp 45326 45333
imp 45334 89
imp 2385 45335
imp 38787 45336
all 45337
all 45338
* 30910 963
s 45340
= 7 45341
imp 45342 89
all 45343
imp 45344 89
* 1 45341
+ 45346 5
= 743 45347
imp 45348 89
all 45349
imp 45350 89
imp 45351 89
imp 45345 45352
imp 45353 89
imp 24467 45354
imp 38787 45355
all 45356
all 45357
= 133 762
imp 45359 89
all 45360
imp 45361 89
= 3367 2191
imp 45363 89
all 45364
imp 45365 89
+ 2197 986
= 2196 45367
imp 45368 89
all 45369
imp 45370 89
imp 45371 89
imp 45366 45372
imp 45373 89
= 3318 825
imp 45375 89
all 45376
imp 45377 89
+ 830 1023
= 780 45379
imp 45380 89
all 45381
imp 45382 89
imp 45383 89
imp 45378 45384
imp 45385 89
imp 45386 89
imp 25157 45387
imp 45388 89
imp 45389 89
imp 25145 45390
imp 45391 89
imp 45392 89
imp 25133 45393
imp 45394 89
imp 45395 89
imp 25121 45396
imp 45397 89
imp 45398 89
imp 45374 45399
imp 45400 89
imp 45401 89
imp 770 45402
imp 45403 89
imp 45404 89
imp 766 45405
imp 45406 89
imp 45407 89
all 45408
imp 45409 89
imp 45410 89
all 45411
imp 45412 89
imp 45413 89
all 45414
imp 45415 89
imp 45105 45416
imp 45104 45417
all 45418
all 45419
imp 45420 89
imp 45103 45421
imp 45422 89
imp 45423 89
imp 45097 45424
imp 45425 89
imp 45426 89
imp 45094 45427
imp 45428 89
imp 45429 89
imp 45091 45430
imp 45431 89
= 1 854
imp 17958 45433
imp 8337 24065
imp 16559 45435
imp 8337 196
imp 45220 45437
imp 8337 757
imp 45226 45439
= 5141 25365
imp 45441 89
all 45442
imp 45443 89
+ 25370 942
= 2172 45445
imp 45446 89
all 45447
imp 45448 89
imp 45449 89
imp 45444 45450
imp 45451 89
imp 45452 25454
imp 45453 89
imp 45454 89
imp 44774 45455
imp 45456 89
imp 45457 89
imp 2622 45458
imp 45459 89
imp 45460 89
all 45461
imp 45462 89
imp 45463 89
all 45464
imp 45465 89
imp 45466 89
all 45467
imp 45468 89
imp 45230 45469
imp 45229 45470
all 45471
all 45472
imp 45473 89
imp 45440 45474
imp 45475 89
imp 45476 89
imp 45438 45477
imp 45478 89
imp 45479 89
imp 45436 45480
imp 45481 89
imp 45482 89
imp 45434 45483
imp 45484 89
= 9369 1023
imp 45486 89
all 45487
imp 45488 89
* 39939 743
s 45490
= 7 45491
imp 45492 89
all 45493
imp 45494 89
* 1 45491
+ 45496 5
= 813 45497
imp 45498 89
all 45499
imp 45500 89
imp 45501 89
imp 45495 45502
imp 45503 89
imp 24904 45504
imp 31270 45505
all 45506
all 45507
* 39939 1007
s 45509
= 7 45510
imp 45511 89
all 45512
imp 45513 89
* 1 45510
+ 45515 5
= 963 45516
imp 45517 89
all 45518
imp 45519 89
imp 45520 89
imp 45514 45521
imp 45522 89
imp 24920 45523
imp 31270 45524
all 45525
all 45526
* 39939 949
s 45528
= 7 45529
imp 45530 89
all 45531
imp 45532 89
* 1 45529
+ 45534 5
= 1000 45535
imp 45536 89
all 45537
imp 45538 89
imp 45539 89
imp 45533 45540
imp 45541 89
imp 24936 45542
imp 31270 45543
all 45544
all 45545
+ 1007 1023
= 174 45547
imp 45548 89
all 45549
imp 45550 89
= 7 45547
imp 45552 89
all 45553
imp 45554 89
imp 45242 21827
imp 45556 89
imp 45557 89
imp 45555 45558
imp 45559 89
imp 45560 89
imp 45551 45561
imp 45562 89
imp 45563 89
all 45564
imp 45565 89
imp 45566 89
all 45567
imp 45568 89
imp 45569 89
all 45570
imp 45571 89
imp 45230 45572
imp 45229 45573
all 45574
all 45575
imp 45576 89
imp 45440 45577
imp 45578 89
imp 45579 89
imp 45438 45580
imp 45581 89
imp 45582 89
imp 45436 45583
imp 45584 89
imp 45585 89
imp 45434 45586
imp 45587 89
imp 45546 45588
imp 45527 45589
imp 45508 45590
imp 45489 45591
imp 45485 45592
imp 16568 739
imp 16560 24158
= 695 747
imp 45596 749
= 752 762
imp 45598 89
all 45599
imp 45600 89
imp 45601 758
= 1023 6
= 5303 2174
imp 45604 89
all 45605
imp 45606 89
+ 2180 949
= 2179 45608
imp 45609 89
all 45610
imp 45611 89
imp 45612 89
imp 45607 45613
imp 45614 89
imp 45615 2272
imp 45616 89
imp 45617 89
imp 44880 45618
imp 45619 89
imp 45620 89
imp 38787 45621
imp 45622 89
imp 45623 89
all 45624
imp 45625 89
imp 45626 89
all 45627
imp 45628 89
imp 45629 89
all 45630
imp 45631 89
imp 761 45632
imp 45603 45633
all 45634
all 45635
imp 45636 89
imp 45602 45637
imp 45638 89
imp 45639 89
imp 45597 45640
imp 45641 89
imp 45642 89
imp 45595 45643
imp 45644 89
imp 45645 89
imp 45594 45646
imp 45647 89
= 9381 979
imp 45649 89
all 45650
imp 45651 89
* 40065 813
s 45653
= 7 45654
imp 45655 89
all 45656
imp 45657 89
* 1 45654
+ 45659 5
= 790 45660
imp 45661 89
all 45662
imp 45663 89
imp 45664 89
imp 45658 45665
imp 45666 89
imp 25261 45667
imp 39928 45668
all 45669
all 45670
* 40065 963
s 45672
= 7 45673
imp 45674 89
all 45675
imp 45676 89
* 1 45673
+ 45678 5
= 743 45679
imp 45680 89
all 45681
imp 45682 89
imp 45683 89
imp 45677 45684
imp 45685 89
imp 24467 45686
imp 39928 45687
all 45688
all 45689
* 40065 1000
s 45691
= 7 45692
imp 45693 89
all 45694
imp 45695 89
* 1 45692
+ 45697 5
= 1007 45698
imp 45699 89
all 45700
imp 45701 89
imp 45702 89
imp 45696 45703
imp 45704 89
imp 2385 45705
imp 39928 45706
all 45707
all 45708
+ 963 979
= 174 45710
imp 45711 89
all 45712
imp 45713 89
= 7 45710
imp 45715 89
all 45716
imp 45717 89
= 5303 775
imp 45719 89
all 45720
imp 45721 89
+ 781 949
= 780 45723
imp 45724 89
all 45725
imp 45726 89
imp 45727 89
imp 45722 45728
imp 45729 89
imp 45730 883
imp 45731 89
imp 45732 89
imp 45718 45733
imp 45734 89
imp 45735 89
imp 45714 45736
imp 45737 89
imp 45738 89
all 45739
imp 45740 89
imp 45741 89
all 45742
imp 45743 89
imp 45744 89
all 45745
imp 45746 89
imp 761 45747
imp 45603 45748
all 45749
all 45750
imp 45751 89
imp 45602 45752
imp 45753 89
imp 45754 89
imp 45597 45755
imp 45756 89
imp 45757 89
imp 45595 45758
imp 45759 89
imp 45760 89
imp 45594 45761
imp 45762 89
imp 45709 45763
imp 45690 45764
imp 45671 45765
imp 45652 45766
imp 45648 45767
all 45768
imp 45001 25970
imp 45770 89
imp 45771 89
imp 31270 45772
imp 45773 89
imp 45774 89
all 45775
imp 45776 89
imp 45777 89
all 45778
imp 45779 89
imp 45780 89
all 45781
imp 45782 89
imp 761 45783
imp 760 45784
all 45785
all 45786
imp 45787 89
imp 759 45788
imp 45789 89
imp 45790 89
imp 750 45791
imp 45792 89
imp 45793 89
imp 24251 45794
imp 45795 89
imp 45796 89
imp 740 45797
imp 45798 89
= 9628 986
imp 45800 89
all 45801
imp 45802 89
* 40243 790
s 45804
= 7 45805
imp 45806 89
all 45807
imp 45808 89
* 1 45805
+ 45810 5
= 797 45811
imp 45812 89
all 45813
imp 45814 89
imp 45815 89
imp 45809 45816
imp 45817 89
imp 25599 45818
imp 40054 45819
all 45820
all 45821
* 40243 743
s 45823
= 7 45824
imp 45825 89
all 45826
imp 45827 89
* 1 45824
+ 45829 5
= 813 45830
imp 45831 89
all 45832
imp 45833 89
imp 45834 89
imp 45828 45835
imp 45836 89
imp 24904 45837
imp 40054 45838
all 45839
all 45840
* 40243 1007
s 45842
= 7 45843
imp 45844 89
all 45845
imp 45846 89
* 1 45843
+ 45848 5
= 963 45849
imp 45850 89
all 45851
imp 45852 89
imp 45853 89
imp 45847 45854
imp 45855 89
imp 24920 45856
imp 40054 45857
all 45858
all 45859
+ 743 986
= 174 45861
imp 45862 89
all 45863
imp 45864 89
= 7 45861
imp 45866 89
all 45867
imp 45868 89
imp 45869 40939
imp 45870 89
imp 45871 89
imp 45865 45872
imp 45873 89
imp 45874 89
all 45875
imp 45876 89
imp 45877 89
all 45878
imp 45879 89
imp 45880 89
all 45881
imp 45882 89
imp 761 45883
imp 760 45884
all 45885
all 45886
imp 45887 89
imp 759 45888
imp 45889 89
imp 45890 89
imp 750 45891
imp 45892 89
imp 45893 89
imp 24251 45894
imp 45895 89
imp 45896 89
imp 740 45897
imp 45898 89
imp 45860 45899
imp 45841 45900
imp 45822 45901
imp 45803 45902
imp 45799 45903
all 45904
all 45905
= 133 942
imp 45907 89
all 45908
imp 45909 89
* 40361 797
s 45911
= 7 45912
imp 45913 89
all 45914
imp 45915 89
* 1 45912
+ 45917 5
= 773 45918
imp 45919 89
all 45920
imp 45921 89
imp 45922 89
imp 45916 45923
imp 45924 89
imp 25777 45925
imp 40232 45926
all 45927
all 45928
* 40361 813
s 45930
= 7 45931
imp 45932 89
all 45933
imp 45934 89
* 1 45931
+ 45936 5
= 790 45937
imp 45938 89
all 45939
imp 45940 89
imp 45941 89
imp 45935 45942
imp 45943 89
imp 25261 45944
imp 40232 45945
all 45946
all 45947
* 40361 963
s 45949
= 7 45950
imp 45951 89
all 45952
imp 45953 89
* 1 45950
+ 45955 5
= 743 45956
imp 45957 89
all 45958
imp 45959 89
imp 45960 89
imp 45954 45961
imp 45962 89
imp 24467 45963
imp 40232 45964
all 45965
all 45966
+ 813 762
= 174 45968
imp 45969 89
all 45970
imp 45971 89
= 7 45968
imp 45973 89
all 45974
imp 45975 89
imp 45976 1353
imp 45977 89
imp 45978 89
imp 45972 45979
imp 45980 89
imp 45981 89
all 45982
imp 45983 89
imp 45984 89
all 45985
imp 45986 89
imp 45987 89
all 45988
imp 45989 89
imp 761 45990
imp 760 45991
all 45992
all 45993
imp 45994 89
imp 759 45995
imp 45996 89
imp 45997 89
imp 750 45998
imp 45999 89
imp 46000 89
imp 24344 46001
imp 46002 89
imp 46003 89
imp 740 46004
imp 46005 89
imp 45967 46006
imp 45948 46007
imp 45929 46008
imp 45910 46009
imp 41966 46010
all 46011
all 46012
all 46013
imp 25574 26642
imp 46015 89
imp 46016 89
imp 740 46017
imp 46018 89
+ 963 17
s 46020
* 46021 773
s 46022
= 7 46023
imp 46024 89
all 46025
imp 46026 89
* 1 46023
+ 46028 5
= 780 46029
imp 46030 89
all 46031
imp 46032 89
imp 46033 89
imp 46027 46034
imp 46035 89
imp 26111 46036
imp 924 46037
all 46038
all 46039
* 46021 790
s 46041
= 7 46042
imp 46043 89
all 46044
imp 46045 89
* 1 46042
+ 46047 5
= 797 46048
imp 46049 89
all 46050
imp 46051 89
imp 46052 89
imp 46046 46053
imp 46054 89
imp 25599 46055
imp 924 46056
all 46057
all 46058
* 46021 743
s 46060
= 7 46061
imp 46062 89
all 46063
imp 46064 89
* 1 46061
+ 46066 5
= 813 46067
imp 46068 89
all 46069
imp 46070 89
imp 46071 89
imp 46065 46072
imp 46073 89
imp 24904 46074
imp 924 46075
all 46076
all 46077
+ 790 762
= 174 46079
imp 46080 89
all 46081
imp 46082 89
= 7 46079
imp 46084 89
all 46085
imp 46086 89
imp 46087 24682
imp 46088 89
imp 46089 89
imp 46083 46090
imp 46091 89
imp 46092 89
all 46093
imp 46094 89
imp 46095 89
all 46096
imp 46097 89
imp 46098 89
all 46099
imp 46100 89
imp 761 46101
imp 760 46102
all 46103
all 46104
imp 46105 89
imp 759 46106
imp 46107 89
imp 46108 89
imp 750 46109
imp 46110 89
imp 46111 89
imp 25574 46112
imp 46113 89
imp 46114 89
imp 740 46115
imp 46116 89
imp 46078 46117
imp 46059 46118
imp 46040 46119
imp 920 46120
imp 46019 46121
all 46122
all 46123
all 46124
all 46125
imp 25752 26976
imp 46127 89
imp 46128 89
imp 740 46129
imp 46130 89
* 941 780
s 46132
= 7 46133
imp 46134 89
all 46135
imp 46136 89
* 1 46133
+ 46138 5
= 1258 46139
imp 46140 89
all 46141
imp 46142 89
imp 46143 89
imp 46137 46144
imp 46145 89
imp 26429 46146
imp 924 46147
all 46148
all 46149
* 941 797
s 46151
= 7 46152
imp 46153 89
all 46154
imp 46155 89
* 1 46152
+ 46157 5
= 773 46158
imp 46159 89
all 46160
imp 46161 89
imp 46162 89
imp 46156 46163
imp 46164 89
imp 25777 46165
imp 924 46166
all 46167
all 46168
* 941 813
s 46170
= 7 46171
imp 46172 89
all 46173
imp 46174 89
* 1 46171
+ 46176 5
= 790 46177
imp 46178 89
all 46179
imp 46180 89
imp 46181 89
imp 46175 46182
imp 46183 89
imp 25261 46184
imp 924 46185
all 46186
all 46187
imp 1045 25185
imp 46189 89
imp 46190 89
imp 1041 46191
imp 46192 89
imp 46193 89
all 46194
imp 46195 89
imp 46196 89
all 46197
imp 46198 89
imp 46199 89
all 46200
imp 46201 89
imp 761 46202
imp 760 46203
all 46204
all 46205
imp 46206 89
imp 759 46207
imp 46208 89
imp 46209 89
imp 750 46210
imp 46211 89
imp 46212 89
imp 25752 46213
imp 46214 89
imp 46215 89
imp 740 46216
imp 46217 89
imp 46188 46218
imp 46169 46219
imp 46150 46220
imp 920 46221
imp 46131 46222
all 46223
all 46224
all 46225
all 46226
all 46227
imp 26086 41364
imp 46229 89
imp 46230 89
imp 740 46231
imp 46232 89
* 941 1258
s 46234
= 7 46235
imp 46236 89
all 46237
imp 46238 89
* 1 46235
+ 46240 5
= 1265 46241
imp 46242 89
all 46243
imp 46244 89
imp 46245 89
imp 46239 46246
imp 46247 89
imp 26755 46248
imp 924 46249
all 46250
all 46251
* 941 773
s 46253
= 7 46254
imp 46255 89
all 46256
imp 46257 89
* 1 46254
+ 46259 5
= 780 46260
imp 46261 89
all 46262
imp 46263 89
imp 46264 89
imp 46258 46265
imp 46266 89
imp 26111 46267
imp 924 46268
all 46269
all 46270
= 797 1025
imp 46272 89
all 46273
imp 46274 89
imp 46275 89
imp 1022 46276
imp 46277 89
imp 25599 46278
imp 924 46279
all 46280
all 46281
= 1258 1083
imp 46283 89
all 46284
imp 46285 89
imp 46286 89
imp 1081 46287
imp 46288 89
= 1258 1128
imp 46290 89
all 46291
imp 46292 89
imp 46293 89
imp 1126 46294
imp 46295 89
imp 46296 89
imp 25429 46297
imp 46298 89
imp 46299 89
imp 25417 46300
imp 46301 89
imp 46302 89
imp 46289 46303
imp 46304 89
imp 46305 89
imp 25390 46306
imp 46307 89
imp 46308 89
imp 25378 46309
imp 46310 89
imp 46311 89
imp 1045 46312
imp 46313 89
imp 46314 89
imp 1041 46315
imp 46316 89
imp 46317 89
all 46318
imp 46319 89
imp 46320 89
all 46321
imp 46322 89
imp 46323 89
all 46324
imp 46325 89
imp 761 46326
imp 760 46327
all 46328
all 46329
imp 46330 89
imp 759 46331
imp 46332 89
imp 46333 89
imp 750 46334
imp 46335 89
imp 46336 89
imp 26086 46337
imp 46338 89
imp 46339 89
imp 740 46340
imp 46341 89
imp 46282 46342
imp 46271 46343
imp 46252 46344
imp 920 46345
imp 46233 46346
all 46347
all 46348
all 46349
all 46350
all 46351
all 46352
imp 26404 41544
imp 46354 89
imp 46355 89
imp 740 46356
imp 46357 89
* 941 1265
s 46359
= 7 46360
imp 46361 89
all 46362
imp 46363 89
* 1 46360
+ 46365 5
= 2189 46366
imp 46367 89
all 46368
imp 46369 89
imp 46370 89
imp 46364 46371
imp 46372 89
imp 27023 46373
imp 924 46374
all 46375
all 46376
imp 25777 1032
imp 924 46378
all 46379
all 46380
imp 2247 1136
imp 46382 89
imp 46383 89
imp 2232 46384
imp 46385 89
imp 46386 89
imp 1090 46387
imp 46388 89
imp 46389 89
imp 2205 46390
imp 46391 89
imp 46392 89
imp 2188 46393
imp 46394 89
imp 46395 89
imp 1045 46396
imp 46397 89
imp 46398 89
imp 1041 46399
imp 46400 89
imp 46401 89
all 46402
imp 46403 89
imp 46404 89
all 46405
imp 46406 89
imp 46407 89
all 46408
imp 46409 89
imp 761 46410
imp 760 46411
all 46412
all 46413
imp 46414 89
imp 759 46415
imp 46416 89
imp 46417 89
imp 750 46418
imp 46419 89
imp 46420 89
imp 26404 46421
imp 46422 89
imp 46423 89
imp 740 46424
imp 46425 89
imp 46381 46426
imp 46150 46427
imp 46377 46428
imp 920 46429
imp 46358 46430
all 46431
all 46432
all 46433
all 46434
all 46435
all 46436
all 46437
imp 26730 41746
imp 46439 89
imp 46440 89
imp 740 46441
imp 46442 89
* 941 2189
s 46444
= 7 46445
imp 46446 89
all 46447
imp 46448 89
* 1 46445
+ 46450 5
= 2196 46451
imp 46452 89
all 46453
imp 46454 89
imp 46455 89
imp 46449 46456
imp 46457 89
imp 27271 46458
imp 924 46459
all 46460
all 46461
= 1265 988
imp 46463 89
all 46464
imp 46465 89
imp 46466 89
imp 985 46467
imp 46468 89
imp 26755 46469
imp 924 46470
all 46471
all 46472
imp 26111 1032
imp 924 46474
all 46475
all 46476
= 2172 1068
imp 46478 89
all 46479
imp 46480 89
imp 46481 89
imp 1066 46482
imp 46483 89
= 2172 1113
imp 46485 89
all 46486
imp 46487 89
imp 46488 89
imp 1111 46489
imp 46490 89
imp 46491 1136
imp 46492 89
imp 46493 89
imp 25930 46494
imp 46495 89
imp 46496 89
imp 1090 46497
imp 46498 89
imp 46499 89
imp 46484 46500
imp 46501 89
imp 46502 89
imp 25891 46503
imp 46504 89
imp 46505 89
imp 1045 46506
imp 46507 89
imp 46508 89
imp 1041 46509
imp 46510 89
imp 46511 89
all 46512
imp 46513 89
imp 46514 89
all 46515
imp 46516 89
imp 46517 89
all 46518
imp 46519 89
imp 761 46520
imp 760 46521
all 46522
all 46523
imp 46524 89
imp 759 46525
imp 46526 89
imp 46527 89
imp 750 46528
imp 46529 89
imp 46530 89
imp 26730 46531
imp 46532 89
imp 46533 89
imp 740 46534
imp 46535 89
imp 46477 46536
imp 46473 46537
imp 46462 46538
imp 920 46539
imp 46443 46540
all 46541
all 46542
all 46543
all 46544
all 46545
all 46546
all 46547
all 46548
imp 26998 41948
imp 46550 89
imp 46551 89
imp 740 46552
imp 46553 89
* 941 2196
s 46555
= 7 46556
imp 46557 89
all 46558
imp 46559 89
* 1 46556
+ 46561 5
= 2172 46562
imp 46563 89
all 46564
imp 46565 89
imp 46566 89
imp 46560 46567
imp 46568 89
imp 27505 46569
imp 924 46570
all 46571
all 46572
imp 27023 995
imp 924 46574
all 46575
all 46576
imp 26429 1032
imp 924 46578
all 46579
all 46580
imp 26272 1139
imp 46582 89
imp 46583 89
imp 1090 46584
imp 46585 89
imp 46586 89
imp 1075 46587
imp 46588 89
imp 46589 89
imp 26233 46590
imp 46591 89
imp 46592 89
imp 1045 46593
imp 46594 89
imp 46595 89
imp 1041 46596
imp 46597 89
imp 46598 89
all 46599
imp 46600 89
imp 46601 89
all 46602
imp 46603 89
imp 46604 89
all 46605
imp 46606 89
imp 761 46607
imp 760 46608
all 46609
all 46610
imp 46611 89
imp 759 46612
imp 46613 89
imp 46614 89
imp 750 46615
imp 46616 89
imp 46617 89
imp 26998 46618
imp 46619 89
imp 46620 89
imp 740 46621
imp 46622 89
imp 46581 46623
imp 46577 46624
imp 46573 46625
imp 920 46626
imp 46554 46627
all 46628
all 46629
all 46630
all 46631
all 46632
all 46633
all 46634
all 46635
all 46636
imp 27246 42174
imp 46638 89
imp 46639 89
imp 740 46640
imp 46641 89
= 2179 951
imp 46643 89
all 46644
imp 46645 89
imp 46646 89
imp 948 46647
imp 46648 89
imp 27711 46649
imp 924 46650
all 46651
all 46652
imp 27271 995
imp 924 46654
all 46655
all 46656
imp 26755 1032
imp 924 46658
all 46659
all 46660
= 24341 1053
imp 46662 89
all 46663
imp 46664 89
imp 46665 89
imp 1051 46666
imp 46667 89
= 24341 1098
imp 46669 89
all 46670
imp 46671 89
imp 46672 89
imp 1096 46673
imp 46674 89
imp 46675 1139
imp 46676 89
imp 46677 89
imp 1090 46678
imp 46679 89
imp 46680 89
imp 1075 46681
imp 46682 89
imp 46683 89
imp 46668 46684
imp 46685 89
imp 46686 89
imp 1045 46687
imp 46688 89
imp 46689 89
imp 1041 46690
imp 46691 89
imp 46692 89
all 46693
imp 46694 89
imp 46695 89
all 46696
imp 46697 89
imp 46698 89
all 46699
imp 46700 89
imp 761 46701
imp 760 46702
all 46703
all 46704
imp 46705 89
imp 759 46706
imp 46707 89
imp 46708 89
imp 750 46709
imp 46710 89
imp 46711 89
imp 27246 46712
imp 46713 89
imp 46714 89
imp 740 46715
imp 46716 89
imp 46661 46717
imp 46657 46718
imp 46653 46719
imp 920 46720
imp 46642 46721
all 46722
all 46723
all 46724
all 46725
all 46726
all 46727
all 46728
all 46729
all 46730
all 46731
imp 27480 42470
imp 46733 89
imp 46734 89
imp 740 46735
imp 46736 89
imp 27901 958
imp 924 46738
all 46739
all 46740
imp 27505 995
imp 924 46742
all 46743
all 46744
imp 27023 1032
imp 924 46746
all 46747
all 46748
imp 27480 1176
imp 46750 89
imp 46751 89
imp 740 46752
imp 46753 89
imp 46749 46754
imp 46745 46755
imp 46741 46756
imp 920 46757
imp 46737 46758
all 46759
all 46760
all 46761
all 46762
all 46763
all 46764
all 46765
all 46766
all 46767
all 46768
all 46769
= 26401 815
imp 46771 89
all 46772
imp 46773 89
imp 46774 89
imp 812 46775
imp 46776 89
= 26401 863
imp 46778 89
all 46779
imp 46780 89
imp 46781 89
imp 861 46782
imp 46783 89
imp 46784 89
imp 42681 46785
imp 46786 89
imp 46787 89
imp 42669 46788
imp 46789 89
imp 46790 89
imp 46777 46791
imp 46792 89
imp 46793 89
imp 42642 46794
imp 46795 89
imp 46796 89
imp 42630 46797
imp 46798 89
imp 46799 89
imp 770 46800
imp 46801 89
imp 46802 89
imp 766 46803
imp 46804 89
imp 46805 89
all 46806
imp 46807 89
imp 46808 89
all 46809
imp 46810 89
imp 46811 89
all 46812
imp 46813 89
imp 761 46814
imp 760 46815
all 46816
all 46817
imp 46818 89
imp 759 46819
imp 46820 89
imp 46821 89
imp 750 46822
imp 46823 89
imp 46824 89
imp 27686 46825
imp 46826 89
imp 46827 89
imp 740 46828
imp 46829 89
imp 43809 958
imp 924 46831
all 46832
all 46833
imp 27711 995
imp 924 46835
all 46836
all 46837
= 25571 1009
imp 46839 89
all 46840
imp 46841 89
imp 46842 89
imp 1006 46843
imp 46844 89
imp 46845 1032
imp 924 46846
all 46847
all 46848
imp 27686 1176
imp 46850 89
imp 46851 89
imp 740 46852
imp 46853 89
imp 46849 46854
imp 46838 46855
imp 46834 46856
imp 920 46857
imp 46830 46858
all 46859
all 46860
all 46861
all 46862
all 46863
all 46864
all 46865
all 46866
all 46867
all 46868
all 46869
all 46870
imp 42974 871
imp 46872 89
imp 46873 89
imp 42962 46874
imp 46875 89
imp 46876 89
imp 822 46877
imp 46878 89
imp 46879 89
imp 42935 46880
imp 46881 89
imp 46882 89
imp 42923 46883
imp 46884 89
imp 46885 89
imp 770 46886
imp 46887 89
imp 46888 89
imp 766 46889
imp 46890 89
imp 46891 89
all 46892
imp 46893 89
imp 46894 89
all 46895
imp 46896 89
imp 46897 89
all 46898
imp 46899 89
imp 761 46900
imp 760 46901
all 46902
all 46903
imp 46904 89
imp 759 46905
imp 46906 89
imp 46907 89
imp 750 46908
imp 46909 89
imp 46910 89
imp 27876 46911
imp 46912 89
imp 46913 89
imp 740 46914
imp 46915 89
imp 44013 958
imp 924 46917
all 46918
all 46919
imp 27901 995
imp 924 46921
all 46922
all 46923
imp 27876 1176
imp 46925 89
imp 46926 89
imp 740 46927
imp 46928 89
imp 1036 46929
imp 46924 46930
imp 46920 46931
imp 920 46932
imp 46916 46933
all 46934
all 46935
all 46936
all 46937
all 46938
all 46939
all 46940
all 46941
all 46942
all 46943
all 46944
all 46945
all 46946
= 27477 799
imp 46948 89
all 46949
imp 46950 89
imp 46951 89
imp 796 46952
imp 46953 89
= 27477 846
imp 46955 89
all 46956
imp 46957 89
imp 46958 89
imp 844 46959
imp 46960 89
imp 46961 871
imp 46962 89
imp 46963 89
imp 43221 46964
imp 46965 89
imp 46966 89
imp 822 46967
imp 46968 89
imp 46969 89
imp 46954 46970
imp 46971 89
imp 46972 89
imp 43182 46973
imp 46974 89
imp 46975 89
imp 770 46976
imp 46977 89
imp 46978 89
imp 766 46979
imp 46980 89
imp 46981 89
all 46982
imp 46983 89
imp 46984 89
all 46985
imp 46986 89
imp 46987 89
all 46988
imp 46989 89
imp 761 46990
imp 760 46991
all 46992
all 46993
imp 46994 89
imp 759 46995
imp 46996 89
imp 46997 89
imp 750 46998
imp 46999 89
imp 47000 89
imp 28029 47001
imp 47002 89
imp 47003 89
imp 740 47004
imp 47005 89
imp 44192 958
imp 924 47007
all 47008
all 47009
= 26727 971
imp 47011 89
all 47012
imp 47013 89
imp 47014 89
imp 969 47015
imp 47016 89
imp 47017 995
imp 924 47018
all 47019
all 47020
imp 28029 1176
imp 47022 89
imp 47023 89
imp 740 47024
imp 47025 89
imp 1036 47026
imp 47021 47027
imp 47010 47028
imp 920 47029
imp 47006 47030
all 47031
all 47032
all 47033
all 47034
all 47035
all 47036
all 47037
all 47038
all 47039
all 47040
all 47041
all 47042
all 47043
all 47044
imp 43509 874
imp 47046 89
imp 47047 89
imp 822 47048
imp 47049 89
imp 47050 89
imp 806 47051
imp 47052 89
imp 47053 89
imp 43470 47054
imp 47055 89
imp 47056 89
imp 770 47057
imp 47058 89
imp 47059 89
imp 766 47060
imp 47061 89
imp 47062 89
all 47063
imp 47064 89
imp 47065 89
all 47066
imp 47067 89
imp 47068 89
all 47069
imp 47070 89
imp 761 47071
imp 760 47072
all 47073
all 47074
imp 47075 89
imp 759 47076
imp 47077 89
imp 47078 89
imp 750 47079
imp 47080 89
imp 47081 89
imp 28120 47082
imp 47083 89
imp 47084 89
imp 740 47085
imp 47086 89
imp 44357 958
imp 924 47088
all 47089
all 47090
imp 28120 1176
imp 47092 89
imp 47093 89
imp 740 47094
imp 47095 89
imp 1036 47096
imp 999 47097
imp 47091 47098
imp 920 47099
imp 47087 47100
all 47101
all 47102
all 47103
all 47104
all 47105
all 47106
all 47107
all 47108
all 47109
all 47110
all 47111
all 47112
all 47113
all 47114
all 47115
= 28117 782
imp 47117 89
all 47118
imp 47119 89
imp 47120 89
imp 779 47121
imp 47122 89
= 28117 831
imp 47124 89
all 47125
imp 47126 89
imp 47127 89
imp 829 47128
imp 47129 89
imp 47130 874
imp 47131 89
imp 47132 89
imp 822 47133
imp 47134 89
imp 47135 89
imp 806 47136
imp 47137 89
imp 47138 89
imp 47123 47139
imp 47140 89
imp 47141 89
imp 770 47142
imp 47143 89
imp 47144 89
imp 766 47145
imp 47146 89
imp 47147 89
all 47148
imp 47149 89
imp 47150 89
all 47151
imp 47152 89
imp 47153 89
all 47154
imp 47155 89
imp 761 47156
imp 760 47157
all 47158
all 47159
imp 47160 89
imp 759 47161
imp 47162 89
imp 47163 89
imp 750 47164
imp 47165 89
imp 47166 89
imp 30187 47167
imp 47168 89
imp 47169 89
imp 740 47170
imp 47171 89
= 27683 932
imp 47173 89
all 47174
imp 47175 89
imp 47176 89
imp 930 47177
imp 47178 89
imp 47179 958
imp 924 47180
all 47181
all 47182
imp 30187 1176
imp 47184 89
imp 47185 89
imp 740 47186
imp 47187 89
imp 1036 47188
imp 999 47189
imp 47183 47190
imp 920 47191
imp 47172 47192
all 47193
all 47194
all 47195
all 47196
all 47197
all 47198
all 47199
all 47200
all 47201
all 47202
all 47203
all 47204
all 47205
all 47206
all 47207
all 47208
imp 30247 911
imp 47210 89
imp 47211 89
imp 740 47212
imp 47213 89
imp 30247 1176
imp 47215 89
imp 47216 89
imp 740 47217
imp 47218 89
imp 1036 47219
imp 999 47220
imp 962 47221
imp 920 47222
imp 47214 47223
all 47224
all 47225
all 47226
all 47227
all 47228
all 47229
all 47230
all 47231
all 47232
all 47233
all 47234
all 47235
all 47236
all 47237
all 47238
all 47239
all 47240
spec 1204 2172 4973
spec 47241 797 47242
spec 47209 790 47243
spec 47116 813 47244
spec 47045 743 47245
spec 46947 963 47246
spec 46871 1007 47247
spec 46770 1000 47248
spec 46732 949 47249
spec 46637 942 47250
spec 46549 986 47251
spec 46438 979 47252
spec 46353 1023 47253
spec 46228 762 47254
spec 46126 695 47255
spec 46014 117 47256
spec 45906 517 47257
spec 45769 369 47258
spec 45593 132 47259
= 823 1023
imp 47261 89
all 47262
imp 47263 89
* 568 773
s 47265
= 772 47266
imp 47267 89
all 47268
imp 47269 89
* 1 47266
+ 47271 695
= 780 47272
imp 47273 89
all 47274
imp 47275 89
imp 47276 89
imp 47270 47277
imp 47278 89
* 568 790
s 47280
= 2007 47281
imp 47282 89
all 47283
imp 47284 89
* 1 47281
+ 47286 524
= 797 47287
imp 47288 89
all 47289
imp 47290 89
imp 47291 89
imp 47285 47292
imp 47293 89
* 568 743
s 47295
= 7 47296
imp 47297 89
all 47298
imp 47299 89
* 1 47296
+ 47301 5
= 813 47302
imp 47303 89
all 47304
imp 47305 89
imp 47306 89
imp 47300 47307
imp 47308 89
imp 47309 45485
imp 47294 47310
imp 47279 47311
imp 47264 47312
= 855 979
imp 47314 89
all 47315
imp 47316 89
* 854 780
s 47318
= 1974 47319
imp 47320 89
all 47321
imp 47322 89
* 1 47319
+ 47324 762
= 1258 47325
imp 47326 89
all 47327
imp 47328 89
imp 47329 89
imp 47323 47330
imp 47331 89
* 854 797
s 47333
= 174 47334
imp 47335 89
all 47336
imp 47337 89
* 1 47334
+ 47339 17
= 773 47340
imp 47341 89
all 47342
imp 47343 89
imp 47344 89
imp 47338 47345
imp 47346 89
* 854 813
s 47348
= 7 47349
imp 47350 89
all 47351
imp 47352 89
* 1 47349
+ 47354 5
= 790 47355
imp 47356 89
all 47357
imp 47358 89
imp 47359 89
imp 47353 47360
imp 47361 89
imp 47362 45648
imp 47347 47363
imp 47332 47364
imp 47317 47365
all 47366
= 2007 986
imp 47368 89
all 47369
imp 47370 89
* 2006 1258
s 47372
= 670 47373
imp 47374 89
all 47375
imp 47376 89
* 1 47373
+ 47378 117
= 1265 47379
imp 47380 89
all 47381
imp 47382 89
imp 47383 89
imp 47377 47384
imp 47385 89
* 2006 773
s 47387
= 174 47388
imp 47389 89
all 47390
imp 47391 89
* 1 47388
+ 47393 17
= 780 47394
imp 47395 89
all 47396
imp 47397 89
imp 47398 89
imp 47392 47399
imp 47400 89
* 2006 790
s 47402
= 7 47403
imp 47404 89
all 47405
imp 47406 89
* 1 47403
+ 47408 5
= 797 47409
imp 47410 89
all 47411
imp 47412 89
imp 47413 89
imp 47407 47414
imp 47415 89
imp 47416 45799
imp 47401 47417
imp 47386 47418
imp 47371 47419
all 47420
all 47421
imp 40874 41969
all 47423
all 47424
all 47425
spec 47426 117 4973
spec 47422 517 47427
spec 47367 369 47428
spec 47313 132 47429
+ 132 1023
s 47431
+ 47432 1
+ 762 1023
= 47433 47434
imp 47435 89
all 47436
imp 47437 89
s 480
+ 47439 1
= 47440 30791
imp 47441 89
all 47442
imp 47443 89
imp 47444 47264
+ 517 5
s 47446
+ 47447 1
= 47448 18
imp 47449 89
all 47450
imp 47451 89
imp 47452 34721
all 47453
spec 2121 117 4973
spec 47454 695 47455
spec 47445 762 47456
= 772 47434
imp 47458 89
all 47459
imp 47460 89
= 47433 771
imp 47462 89
all 47463
imp 47464 89
+ 369 979
s 47466
+ 47467 1
= 47468 1973
imp 47469 89
all 47470
imp 47471 89
= 1974 5
imp 47473 89
all 47474
imp 47475 89
= 47468 5
imp 47477 89
all 47478
imp 47479 89
imp 47476 47480
imp 47472 47481
+ 695 762
+ 517 986
s 47484
+ 47485 1
= 47486 17
imp 47487 89
all 47488
imp 47489 89
= 47486 5
imp 47491 89
all 47492
imp 47493 89
imp 113 47494
imp 47490 47495
all 47496
+ 117 762
s 47498
spec 130 47499 4973
spec 47497 2006 47500
spec 47482 47483 47501
= 47499 2006
= 47432 1
imp 47504 47480
spec 115 47499 4973
spec 47505 2006 47506
= 47432 198
= 47431 1
+ 1023 132
= 1 47510
spec 16731 117 16732
refl 45301
law 47513
subst 47511 45301 47498 47512 47514
subst 47509 45301 524 4973 47515
refl 47499
law 47517
subst 47508 47498 524 47516 47518
mp 47503 47507 47519
mp 47465 47502 47520
+ 1023 762
+ 47522 1
= 47523 47434
imp 47524 89
all 47525
imp 47526 89
= 772 47522
imp 47528 89
all 47529
imp 47530 89
+ 979 1023
= 1974 47532
imp 47533 89
all 47534
imp 47535 89
+ 47532 1
= 47537 5
imp 47538 89
all 47539
imp 47540 89
imp 47541 47476
imp 47536 47542
= 3318 17
imp 47544 89
all 47545
imp 47546 89
= 3318 5
imp 47548 89
all 47549
imp 47550 89
imp 113 47551
imp 47547 47552
all 47553
+ 762 695
spec 130 2006 4973
spec 47554 47555 47556
spec 47543 47483 47557
mp 47531 47558 4973
= 47555 47483
= 47522 1
imp 47561 47541
spec 115 47555 4973
spec 47562 47483 47563
spec 16731 695 16732
mp 47560 47564 47565
mp 47527 47559 47566
mp 47461 47521 47567
mp 47438 47457 47568
mp 22032 47430 47569
mp 45191 47570 4973
mp 45203 47571 4973
mp 45215 47572 4973
mp 45432 47260 47573
spec 22223 695 22232
mp 22217 47575 22234
mp 22032 47576 47569
mp 45362 47574 47577
mp 45358 47578 4973
mp 45339 47579 4973
mp 45320 47580 4973
subst 45300 45301 524 4973 47581
intro 47582
* 771 979
s 47584
= 823 47585
imp 47586 89
all 47587
imp 47588 89
* 1 47585
+ 47590 369
= 986 47591
imp 47592 89
all 47593
imp 47594 89
imp 47595 89
imp 47589 47596
imp 47597 89
= 7 47585
imp 47599 89
all 47600
imp 47601 89
+ 47590 5
= 986 47603
imp 47604 89
all 47605
imp 47606 89
imp 47607 89
imp 47602 47608
imp 47609 89
* 1973 986
s 47611
= 174 47612
imp 47613 89
all 47614
imp 47615 89
* 1 47612
+ 47617 17
= 942 47618
imp 47619 89
all 47620
imp 47621 89
imp 47622 89
imp 47616 47623
imp 47624 89
= 7 47612
imp 47626 89
all 47627
imp 47628 89
+ 47617 5
= 942 47630
imp 47631 89
all 47632
imp 47633 89
imp 47634 89
imp 47629 47635
imp 47636 89
imp 47637 109
imp 47625 47638
* 1975 942
s 47640
= 174 47641
imp 47642 89
all 47643
imp 47644 89
* 1 47641
+ 47646 17
= 949 47647
imp 47648 89
all 47649
imp 47650 89
imp 47651 89
imp 47645 47652
imp 47653 89
= 7 47641
imp 47655 89
all 47656
imp 47657 89
+ 47646 5
= 949 47659
imp 47660 89
all 47661
imp 47662 89
imp 47663 89
imp 47658 47664
imp 47665 89
imp 47666 109
imp 47654 47667
all 47668
* 288 949
s 47670
= 174 47671
imp 47672 89
all 47673
imp 47674 89
* 1 47671
+ 47676 17
= 1000 47677
imp 47678 89
all 47679
imp 47680 89
imp 47681 89
imp 47675 47682
imp 47683 89
= 7 47671
imp 47685 89
all 47686
imp 47687 89
+ 47676 5
= 1000 47689
imp 47690 89
all 47691
imp 47692 89
imp 47693 89
imp 47688 47694
imp 47695 89
imp 47696 109
imp 47684 47697
all 47698
all 47699
= 1007 467
imp 47701 89
all 47702
imp 47703 89
imp 47704 89
imp 465 47705
imp 47706 89
= 1007 622
imp 47708 89
all 47709
imp 47710 89
imp 47711 89
imp 621 47712
imp 47713 89
imp 47714 109
imp 47707 47715
all 47716
all 47717
all 47718
spec 635 979 4973
spec 47719 1023 47720
spec 47700 524 47721
spec 47669 1 47722
spec 47639 132 47723
= 174 1122
imp 47725 89
all 47726
imp 47727 89
+ 1127 17
= 942 47729
imp 47730 89
all 47731
imp 47732 89
imp 47733 89
imp 47728 47734
imp 47735 89
+ 979 369
s 47737
* 47738 986
s 47739
= 7 47740
imp 47741 89
all 47742
imp 47743 89
* 1 47740
+ 47745 5
= 942 47746
imp 47747 89
all 47748
imp 47749 89
imp 47750 89
imp 47744 47751
imp 47752 89
imp 47309 47753
imp 47264 47754
spec 45319 117 4973
spec 47755 1 47756
mp 22032 47757 47569
mp 25097 47758 4973
subst 47736 45301 524 4973 47759
mp 47610 47724 47760
mp 47598 47761 4973
subst 47309 1 132 47762 4973
mp 45215 47583 47763
intro 47764
= 7 47281
imp 47766 89
all 47767
imp 47768 89
+ 47286 5
= 797 47770
imp 47771 89
all 47772
imp 47773 89
imp 47774 89
imp 47769 47775
imp 47776 89
* 771 942
s 47778
= 855 47779
imp 47780 89
all 47781
imp 47782 89
* 1 47779
+ 47784 517
= 949 47785
imp 47786 89
all 47787
imp 47788 89
imp 47789 89
imp 47783 47790
imp 47791 89
= 174 47779
imp 47793 89
all 47794
imp 47795 89
+ 47784 17
= 949 47797
imp 47798 89
all 47799
imp 47800 89
imp 47801 89
imp 47796 47802
imp 47803 89
* 1973 949
s 47805
= 670 47806
imp 47807 89
all 47808
imp 47809 89
* 1 47806
+ 47811 117
= 1000 47812
imp 47813 89
all 47814
imp 47815 89
imp 47816 89
imp 47810 47817
imp 47818 89
= 7 47806
imp 47820 89
all 47821
imp 47822 89
+ 47811 5
= 1000 47824
imp 47825 89
all 47826
imp 47827 89
imp 47828 89
imp 47823 47829
imp 47830 89
imp 47831 4510
imp 47819 47832
* 1975 1000
s 47834
= 174 47835
imp 47836 89
all 47837
imp 47838 89
* 1 47835
+ 47840 17
= 1007 47841
imp 47842 89
all 47843
imp 47844 89
imp 47845 89
imp 47839 47846
imp 47847 89
= 7 47835
imp 47849 89
all 47850
imp 47851 89
+ 47840 5
= 1007 47853
imp 47854 89
all 47855
imp 47856 89
imp 47857 89
imp 47852 47858
imp 47859 89
imp 47860 109
imp 47848 47861
all 47862
* 288 1007
s 47864
= 174 47865
imp 47866 89
all 47867
imp 47868 89
* 1 47865
+ 47870 17
= 963 47871
imp 47872 89
all 47873
imp 47874 89
imp 47875 89
imp 47869 47876
imp 47877 89
= 7 47865
imp 47879 89
all 47880
imp 47881 89
+ 47870 5
= 963 47883
imp 47884 89
all 47885
imp 47886 89
imp 47887 89
imp 47882 47888
imp 47889 89
imp 47890 109
imp 47878 47891
all 47892
all 47893
= 743 467
imp 47895 89
all 47896
imp 47897 89
imp 47898 89
imp 465 47899
imp 47900 89
= 743 622
imp 47902 89
all 47903
imp 47904 89
imp 47905 89
imp 621 47906
imp 47907 89
imp 47908 109
imp 47901 47909
all 47910
all 47911
all 47912
spec 635 942 4973
spec 47913 986 47914
spec 47894 524 47915
spec 47863 5 47916
spec 47833 369 47917
* 47738 949
s 47919
= 7 47920
imp 47921 89
all 47922
imp 47923 89
* 1 47920
+ 47925 5
= 1000 47926
imp 47927 89
all 47928
imp 47929 89
imp 47930 89
imp 47924 47931
imp 47932 89
imp 47777 47933
imp 47264 47934
spec 45338 117 4973
spec 47935 5 47936
mp 22032 47937 47569
mp 25085 47938 4973
subst 1120 45301 524 4973 47939
mp 47804 47918 47940
mp 47792 47941 4973
subst 47777 5 369 47942 4973
mp 45203 47765 47943
intro 47944
= 7 47266
imp 47946 89
all 47947
imp 47948 89
+ 47271 5
= 780 47950
imp 47951 89
all 47952
imp 47953 89
imp 47954 89
imp 47949 47955
imp 47956 89
* 771 1000
s 47958
= 2007 47959
imp 47960 89
all 47961
imp 47962 89
* 1 47959
+ 47964 524
= 1007 47965
imp 47966 89
all 47967
imp 47968 89
imp 47969 89
imp 47963 47970
imp 47971 89
= 670 47959
imp 47973 89
all 47974
imp 47975 89
+ 47964 117
= 1007 47977
imp 47978 89
all 47979
imp 47980 89
imp 47981 89
imp 47976 47982
imp 47983 89
* 1973 1007
s 47985
= 567 47986
imp 47987 89
all 47988
imp 47989 89
* 1 47986
+ 47991 132
= 963 47992
imp 47993 89
all 47994
imp 47995 89
imp 47996 89
imp 47990 47997
imp 47998 89
= 7 47986
imp 48000 89
all 48001
imp 48002 89
+ 47991 5
= 963 48004
imp 48005 89
all 48006
imp 48007 89
imp 48008 89
imp 48003 48009
imp 48010 89
imp 48011 10132
imp 47999 48012
* 1975 963
s 48014
= 174 48015
imp 48016 89
all 48017
imp 48018 89
* 1 48015
+ 48020 17
= 743 48021
imp 48022 89
all 48023
imp 48024 89
imp 48025 89
imp 48019 48026
imp 48027 89
= 7 48015
imp 48029 89
all 48030
imp 48031 89
+ 48020 5
= 743 48033
imp 48034 89
all 48035
imp 48036 89
imp 48037 89
imp 48032 48038
imp 48039 89
imp 48040 109
imp 48028 48041
all 48042
= 174 44952
imp 48044 89
all 48045
imp 48046 89
+ 44957 17
= 813 48048
imp 48049 89
all 48050
imp 48051 89
imp 48052 89
imp 48047 48053
imp 48054 89
imp 44965 109
imp 48055 48056
all 48057
all 48058
= 790 467
imp 48060 89
all 48061
imp 48062 89
imp 48063 89
imp 465 48064
imp 48065 89
= 790 622
imp 48067 89
all 48068
imp 48069 89
imp 48070 89
imp 621 48071
imp 48072 89
imp 48073 109
imp 48066 48074
all 48075
all 48076
all 48077
spec 635 1000 4973
spec 48078 949 48079
spec 48059 524 48080
spec 48043 17 48081
spec 48013 517 48082
= 567 1092
imp 48084 89
all 48085
imp 48086 89
+ 1097 132
= 963 48088
imp 48089 89
all 48090
imp 48091 89
imp 48092 89
imp 48087 48093
imp 48094 89
* 47738 1007
s 48096
= 7 48097
imp 48098 89
all 48099
imp 48100 89
* 1 48097
+ 48102 5
= 963 48103
imp 48104 89
all 48105
imp 48106 89
imp 48107 89
imp 48101 48108
imp 48109 89
imp 47957 48110
imp 47264 48111
spec 45357 117 4973
spec 48112 17 48113
mp 22032 48114 47569
mp 25073 48115 4973
subst 48095 45301 524 4973 48116
mp 47984 48083 48117
mp 47972 48118 4973
subst 47957 17 517 48119 4973
mp 45191 47945 48120
mp 45179 4973 48121
intro 48122
gen 48123
mp 45073 45090 48124
intro 48125
dne 48126
mp 45071 4973 48127
intro 48128
gen 48129
mp 44967 44982 48130
intro 48131
dne 48132
mp 44950 4973 48133
intro 48134
gen 48135
mp 44846 44863 48136
intro 48137
dne 48138
mp 44844 4973 48139
intro 48140
gen 48141
mp 44747 44756 48142
intro 48143
dne 48144
mp 2542 4973 48145
intro 48146
+ 0 17
s 48148
* 48149 942
s 48150
= 7 48151
imp 48152 89
all 48153
imp 48154 89
* 1 48151
+ 48156 5
= 949 48157
imp 48158 89
all 48159
imp 48160 89
imp 48161 89
imp 48155 48162
imp 48163 89
imp 25261 48164
imp 2066 48165
all 48166
all 48167
* 48149 979
s 48169
= 7 48170
imp 48171 89
all 48172
imp 48173 89
* 1 48170
+ 48175 5
= 986 48176
imp 48177 89
all 48178
imp 48179 89
imp 48180 89
imp 48174 48181
imp 48182 89
imp 24467 48183
imp 2066 48184
all 48185
all 48186
* 48149 762
s 48188
= 7 48189
imp 48190 89
all 48191
imp 48192 89
* 1 48189
+ 48194 5
= 1023 48195
imp 48196 89
all 48197
imp 48198 89
imp 48199 89
imp 48193 48200
imp 48201 89
imp 2385 48202
imp 2066 48203
all 48204
all 48205
* 568 1258
s 48207
= 7 48208
imp 48209 89
all 48210
imp 48211 89
* 1 48208
+ 48213 5
= 1265 48214
imp 48215 89
all 48216
imp 48217 89
imp 48218 89
imp 48212 48219
imp 48220 89
imp 48221 89
all 48222
imp 25261 89
all 48224
imp 48225 89
= 2196 323
imp 48227 89
all 48228
imp 48229 89
imp 48230 89
imp 312 48231
imp 48232 89
imp 48233 89
all 48234
imp 48235 89
all 48236
spec 340 780 4973
spec 48237 773 48238
spec 48226 117 48239
= 7 47319
imp 48241 89
all 48242
imp 48243 89
+ 47324 5
= 1258 48245
imp 48246 89
all 48247
imp 48248 89
imp 48249 89
imp 48244 48250
imp 48251 89
imp 48252 89
all 48253
imp 24904 89
all 48255
imp 48256 89
= 2189 323
imp 48258 89
all 48259
imp 48260 89
imp 48261 89
imp 312 48262
imp 48263 89
imp 48264 89
all 48265
imp 48266 89
all 48267
spec 340 773 4973
spec 48268 797 48269
spec 48257 132 48270
= 7 47388
imp 48272 89
all 48273
imp 48274 89
+ 47393 5
= 780 48276
imp 48277 89
all 48278
imp 48279 89
imp 48280 89
imp 48275 48281
imp 48282 89
imp 48283 89
all 48284
imp 24467 89
all 48286
imp 48287 89
= 1265 323
imp 48289 89
all 48290
imp 48291 89
imp 48292 89
imp 312 48293
imp 48294 89
imp 48295 89
all 48296
imp 48297 89
all 48298
spec 340 797 4973
spec 48299 790 48300
spec 48288 369 48301
* 2006 2189
s 48303
= 855 48304
imp 48305 89
all 48306
imp 48307 89
* 1 48304
+ 48309 517
= 2196 48310
imp 48311 89
all 48312
imp 48313 89
imp 48314 89
imp 48308 48315
imp 48316 89
= 823 47373
imp 48318 89
all 48319
imp 48320 89
+ 47378 369
= 1265 48322
imp 48323 89
all 48324
imp 48325 89
imp 48326 89
imp 48321 48327
imp 48328 89
= 567 47388
imp 48330 89
all 48331
imp 48332 89
+ 47393 132
= 780 48334
imp 48335 89
all 48336
imp 48337 89
imp 48338 89
imp 48333 48339
imp 48340 89
imp 8304 45149
imp 48342 89
imp 48343 89
imp 688 48344
imp 48345 89
imp 48346 89
all 48347
imp 48348 89
imp 48349 89
all 48350
imp 48351 89
imp 48352 89
all 48353
imp 48354 89
imp 45105 48355
imp 45104 48356
all 48357
all 48358
imp 48359 89
imp 45103 48360
imp 48361 89
imp 48362 89
imp 45097 48363
imp 48364 89
imp 48365 89
imp 45094 48366
imp 48367 89
imp 48368 89
imp 45091 48369
imp 48370 89
+ 0 517
spec 3 517 4973
* 48149 986
s 48374
= 7 48375
imp 48376 89
all 48377
imp 48378 89
* 1 48375
+ 48380 5
= 942 48381
imp 48382 89
all 48383
imp 48384 89
imp 48385 89
imp 48379 48386
imp 48387 89
imp 24904 48388
imp 38787 48389
all 48390
all 48391
* 48149 949
s 48393
= 7 48394
imp 48395 89
all 48396
imp 48397 89
* 1 48394
+ 48399 5
= 1000 48400
imp 48401 89
all 48402
imp 48403 89
imp 48404 89
imp 48398 48405
imp 48406 89
imp 25599 48407
imp 38787 48408
all 48409
all 48410
* 48149 1007
s 48412
= 7 48413
imp 48414 89
all 48415
imp 48416 89
* 1 48413
+ 48418 5
= 963 48419
imp 48420 89
all 48421
imp 48422 89
imp 48423 89
imp 48417 48424
imp 48425 89
imp 26111 48426
imp 38787 48427
all 48428
all 48429
= 9628 762
imp 48431 89
all 48432
imp 48433 89
= 3305 26525
imp 48435 89
all 48436
imp 48437 89
+ 26530 979
= 24341 48439
imp 48440 89
all 48441
imp 48442 89
imp 48443 89
imp 48438 48444
imp 48445 89
= 1974 25404
imp 48447 89
all 48448
imp 48449 89
+ 25409 762
= 2172 48451
imp 48452 89
all 48453
imp 48454 89
imp 48455 89
imp 48450 48456
imp 48457 89
imp 48458 89
imp 26589 48459
imp 48460 89
imp 48461 89
imp 26577 48462
imp 48463 89
imp 48464 89
imp 26562 48465
imp 48466 89
imp 48467 89
imp 26550 48468
imp 48469 89
imp 48470 89
imp 48446 48471
imp 48472 89
imp 48473 89
imp 45001 48474
imp 48475 89
imp 48476 89
imp 31270 48477
imp 48478 89
imp 48479 89
all 48480
imp 48481 89
imp 48482 89
all 48483
imp 48484 89
imp 48485 89
all 48486
imp 48487 89
imp 44997 48488
imp 44996 48489
all 48490
all 48491
imp 48492 89
imp 44995 48493
imp 48494 89
imp 48495 89
imp 44989 48496
imp 48497 89
imp 48498 89
imp 44986 48499
imp 48500 89
imp 48501 89
imp 44983 48502
imp 48503 89
= 1 568
imp 8337 48505
imp 8281 23987
imp 16558 48507
imp 8281 196
imp 45095 48509
imp 8281 757
imp 45101 48511
= 3367 26859
imp 48513 89
all 48514
imp 48515 89
+ 26864 986
= 25571 48517
imp 48518 89
all 48519
imp 48520 89
imp 48521 89
imp 48516 48522
imp 48523 89
imp 48524 26948
imp 48525 89
imp 48526 89
imp 45109 48527
imp 48528 89
imp 48529 89
imp 39928 48530
imp 48531 89
imp 48532 89
all 48533
imp 48534 89
imp 48535 89
all 48536
imp 48537 89
imp 48538 89
all 48539
imp 48540 89
imp 45105 48541
imp 45104 48542
all 48543
all 48544
imp 48545 89
imp 48512 48546
imp 48547 89
imp 48548 89
imp 48510 48549
imp 48550 89
imp 48551 89
imp 48508 48552
imp 48553 89
imp 48554 89
imp 48506 48555
imp 48556 89
= 9683 1023
imp 48558 89
all 48559
imp 48560 89
* 48149 963
s 48562
= 7 48563
imp 48564 89
all 48565
imp 48566 89
* 1 48563
+ 48568 5
= 743 48569
imp 48570 89
all 48571
imp 48572 89
imp 48573 89
imp 48567 48574
imp 48575 89
imp 26429 48576
imp 31270 48577
all 48578
all 48579
* 48149 1000
s 48581
= 7 48582
imp 48583 89
all 48584
imp 48585 89
* 1 48582
+ 48587 5
= 1007 48588
imp 48589 89
all 48590
imp 48591 89
imp 48592 89
imp 48586 48593
imp 48594 89
imp 25777 48595
imp 31270 48596
all 48597
all 48598
imp 31270 48165
all 48600
all 48601
+ 0 942
= 174 48603
imp 48604 89
all 48605
imp 48606 89
= 7 48603
imp 48608 89
all 48609
imp 48610 89
imp 45121 1479
imp 48612 89
imp 48613 89
imp 48611 48614
imp 48615 89
imp 48616 89
imp 48607 48617
imp 48618 89
imp 48619 89
all 48620
imp 48621 89
imp 48622 89
all 48623
imp 48624 89
imp 48625 89
all 48626
imp 48627 89
imp 45105 48628
imp 45104 48629
all 48630
all 48631
imp 48632 89
imp 48512 48633
imp 48634 89
imp 48635 89
imp 48510 48636
imp 48637 89
imp 48638 89
imp 48508 48639
imp 48640 89
imp 48641 89
imp 48506 48642
imp 48643 89
imp 48602 48644
imp 48599 48645
imp 48580 48646
imp 48561 48647
imp 48557 48648
imp 17958 739
imp 16559 24066
imp 45220 749
imp 45226 758
= 7 949
imp 48654 89
all 48655
imp 48656 89
= 5141 27109
imp 48658 89
all 48659
imp 48660 89
+ 27114 942
= 25749 48662
imp 48663 89
all 48664
imp 48665 89
imp 48666 89
imp 48661 48667
imp 48668 89
imp 48669 41336
imp 48670 89
imp 48671 89
imp 48657 48672
imp 48673 89
imp 48674 89
imp 40054 48675
imp 48676 89
imp 48677 89
all 48678
imp 48679 89
imp 48680 89
all 48681
imp 48682 89
imp 48683 89
all 48684
imp 48685 89
imp 761 48686
imp 45229 48687
all 48688
all 48689
imp 48690 89
imp 48653 48691
imp 48692 89
imp 48693 89
imp 48652 48694
imp 48695 89
imp 48696 89
imp 48651 48697
imp 48698 89
imp 48699 89
imp 48650 48700
imp 48701 89
= 30766 979
imp 48703 89
all 48704
imp 48705 89
* 48149 743
s 48707
= 7 48708
imp 48709 89
all 48710
imp 48711 89
* 1 48708
+ 48713 5
= 813 48714
imp 48715 89
all 48716
imp 48717 89
imp 48718 89
imp 48712 48719
imp 48720 89
imp 26755 48721
imp 39928 48722
all 48723
all 48724
imp 39928 48427
all 48726
all 48727
imp 39928 48408
all 48729
all 48730
+ 0 949
= 174 48732
imp 48733 89
all 48734
imp 48735 89
= 7 48732
imp 48737 89
all 48738
imp 48739 89
imp 48740 45558
imp 48741 89
imp 48742 89
imp 48736 48743
imp 48744 89
imp 48745 89
all 48746
imp 48747 89
imp 48748 89
all 48749
imp 48750 89
imp 48751 89
all 48752
imp 48753 89
imp 761 48754
imp 45229 48755
all 48756
all 48757
imp 48758 89
imp 48653 48759
imp 48760 89
imp 48761 89
imp 48652 48762
imp 48763 89
imp 48764 89
imp 48651 48765
imp 48766 89
imp 48767 89
imp 48650 48768
imp 48769 89
imp 48731 48770
imp 48728 48771
imp 48725 48772
imp 48706 48773
imp 48702 48774
all 48775
= 7 1000
imp 48777 89
all 48778
imp 48779 89
imp 48780 41519
imp 48781 89
imp 48782 89
imp 40232 48783
imp 48784 89
imp 48785 89
all 48786
imp 48787 89
imp 48788 89
all 48789
imp 48790 89
imp 48791 89
all 48792
imp 48793 89
imp 761 48794
imp 760 48795
all 48796
all 48797
imp 48798 89
imp 759 48799
imp 48800 89
imp 48801 89
imp 750 48802
imp 48803 89
imp 48804 89
imp 24159 48805
imp 48806 89
imp 48807 89
imp 740 48808
imp 48809 89
= 16729 986
imp 48811 89
all 48812
imp 48813 89
* 48149 813
s 48815
= 7 48816
imp 48817 89
all 48818
imp 48819 89
* 1 48816
+ 48821 5
= 790 48822
imp 48823 89
all 48824
imp 48825 89
imp 48826 89
imp 48820 48827
imp 48828 89
imp 27023 48829
imp 40054 48830
all 48831
all 48832
imp 40054 48577
all 48834
all 48835
imp 40054 48596
all 48837
all 48838
+ 0 1000
= 174 48840
imp 48841 89
all 48842
imp 48843 89
= 7 48840
imp 48845 89
all 48846
imp 48847 89
imp 48848 886
imp 48849 89
imp 48850 89
imp 48844 48851
imp 48852 89
imp 48853 89
all 48854
imp 48855 89
imp 48856 89
all 48857
imp 48858 89
imp 48859 89
all 48860
imp 48861 89
imp 761 48862
imp 760 48863
all 48864
all 48865
imp 48866 89
imp 759 48867
imp 48868 89
imp 48869 89
imp 750 48870
imp 48871 89
imp 48872 89
imp 24159 48873
imp 48874 89
imp 48875 89
imp 740 48876
imp 48877 89
imp 48839 48878
imp 48836 48879
imp 48833 48880
imp 48814 48881
imp 48810 48882
all 48883
all 48884
* 48149 790
s 48886
= 7 48887
imp 48888 89
all 48889
imp 48890 89
* 1 48887
+ 48892 5
= 797 48893
imp 48894 89
all 48895
imp 48896 89
imp 48897 89
imp 48891 48898
imp 48899 89
imp 27271 48900
imp 40232 48901
all 48902
all 48903
imp 40232 48722
all 48905
all 48906
imp 40232 48427
all 48908
all 48909
+ 0 762
= 174 48911
imp 48912 89
all 48913
imp 48914 89
= 7 48911
imp 48916 89
all 48917
imp 48918 89
imp 48919 40939
imp 48920 89
imp 48921 89
imp 48915 48922
imp 48923 89
imp 48924 89
all 48925
imp 48926 89
imp 48927 89
all 48928
imp 48929 89
imp 48930 89
all 48931
imp 48932 89
imp 761 48933
imp 760 48934
all 48935
all 48936
imp 48937 89
imp 759 48938
imp 48939 89
imp 48940 89
imp 750 48941
imp 48942 89
imp 48943 89
imp 24251 48944
imp 48945 89
imp 48946 89
imp 740 48947
imp 48948 89
imp 48910 48949
imp 48907 48950
imp 48904 48951
imp 45910 48952
imp 41751 48953
all 48954
all 48955
all 48956
* 48149 797
s 48958
= 7 48959
imp 48960 89
all 48961
imp 48962 89
* 1 48959
+ 48964 5
= 773 48965
imp 48966 89
all 48967
imp 48968 89
imp 48969 89
imp 48963 48970
imp 48971 89
imp 27505 48972
imp 924 48973
all 48974
all 48975
imp 924 48830
all 48977
all 48978
imp 924 48577
all 48980
all 48981
imp 48919 1353
imp 48983 89
imp 48984 89
imp 48915 48985
imp 48986 89
imp 48987 89
all 48988
imp 48989 89
imp 48990 89
all 48991
imp 48992 89
imp 48993 89
all 48994
imp 48995 89
imp 761 48996
imp 760 48997
all 48998
all 48999
imp 49000 89
imp 759 49001
imp 49002 89
imp 49003 89
imp 750 49004
imp 49005 89
imp 49006 89
imp 24344 49007
imp 49008 89
imp 49009 89
imp 740 49010
imp 49011 89
imp 48982 49012
imp 48979 49013
imp 48976 49014
imp 920 49015
imp 41953 49016
all 49017
all 49018
all 49019
all 49020
imp 27711 46267
imp 924 49022
all 49023
all 49024
* 941 790
s 49026
= 7 49027
imp 49028 89
all 49029
imp 49030 89
* 1 49027
+ 49032 5
= 797 49033
imp 49034 89
all 49035
imp 49036 89
imp 49037 89
imp 49031 49038
imp 49039 89
imp 27271 49040
imp 924 49041
all 49042
all 49043
* 941 743
s 49045
= 7 49046
imp 49047 89
all 49048
imp 49049 89
* 1 49046
+ 49051 5
= 813 49052
imp 49053 89
all 49054
imp 49055 89
imp 49056 89
imp 49050 49057
imp 49058 89
imp 26755 49059
imp 924 49060
all 49061
all 49062
imp 1045 24682
imp 49064 89
imp 49065 89
imp 1041 49066
imp 49067 89
imp 49068 89
all 49069
imp 49070 89
imp 49071 89
all 49072
imp 49073 89
imp 49074 89
all 49075
imp 49076 89
imp 761 49077
imp 760 49078
all 49079
all 49080
imp 49081 89
imp 759 49082
imp 49083 89
imp 49084 89
imp 750 49085
imp 49086 89
imp 49087 89
imp 25574 49088
imp 49089 89
imp 49090 89
imp 740 49091
imp 49092 89
imp 49063 49093
imp 49044 49094
imp 49025 49095
imp 920 49096
imp 42179 49097
all 49098
all 49099
all 49100
all 49101
all 49102
imp 27901 46146
imp 924 49104
all 49105
all 49106
imp 27505 46165
imp 924 49108
all 49109
all 49110
= 790 1025
imp 49112 89
all 49113
imp 49114 89
imp 49115 89
imp 1022 49116
imp 49117 89
imp 27023 49118
imp 924 49119
all 49120
all 49121
= 780 1083
imp 49123 89
all 49124
imp 49125 89
imp 49126 89
imp 1081 49127
imp 49128 89
= 780 1128
imp 49130 89
all 49131
imp 49132 89
imp 49133 89
imp 1126 49134
imp 49135 89
imp 49136 89
imp 25157 49137
imp 49138 89
imp 49139 89
imp 25145 49140
imp 49141 89
imp 49142 89
imp 49129 49143
imp 49144 89
imp 49145 89
imp 25121 49146
imp 49147 89
imp 49148 89
imp 25109 49149
imp 49150 89
imp 49151 89
imp 1045 49152
imp 49153 89
imp 49154 89
imp 1041 49155
imp 49156 89
imp 49157 89
all 49158
imp 49159 89
imp 49160 89
all 49161
imp 49162 89
imp 49163 89
all 49164
imp 49165 89
imp 761 49166
imp 760 49167
all 49168
all 49169
imp 49170 89
imp 759 49171
imp 49172 89
imp 49173 89
imp 750 49174
imp 49175 89
imp 49176 89
imp 25752 49177
imp 49178 89
imp 49179 89
imp 740 49180
imp 49181 89
imp 49122 49182
imp 49111 49183
imp 49107 49184
imp 920 49185
imp 42475 49186
all 49187
all 49188
all 49189
all 49190
all 49191
all 49192
imp 43809 46248
imp 924 49194
all 49195
all 49196
imp 27271 1032
imp 924 49198
all 49199
all 49200
imp 25429 1136
imp 49202 89
imp 49203 89
imp 25417 49204
imp 49205 89
imp 49206 89
imp 1090 49207
imp 49208 89
imp 49209 89
imp 25390 49210
imp 49211 89
imp 49212 89
imp 25378 49213
imp 49214 89
imp 49215 89
imp 1045 49216
imp 49217 89
imp 49218 89
imp 1041 49219
imp 49220 89
imp 49221 89
all 49222
imp 49223 89
imp 49224 89
all 49225
imp 49226 89
imp 49227 89
all 49228
imp 49229 89
imp 761 49230
imp 760 49231
all 49232
all 49233
imp 49234 89
imp 759 49235
imp 49236 89
imp 49237 89
imp 750 49238
imp 49239 89
imp 49240 89
imp 26086 49241
imp 49242 89
imp 49243 89
imp 740 49244
imp 49245 89
imp 49201 49246
imp 49025 49247
imp 49197 49248
imp 920 49249
imp 42739 49250
all 49251
all 49252
all 49253
all 49254
all 49255
all 49256
all 49257
imp 44013 46373
imp 924 49259
all 49260
all 49261
= 1258 988
imp 49263 89
all 49264
imp 49265 89
imp 49266 89
imp 985 49267
imp 49268 89
imp 27901 49269
imp 924 49270
all 49271
all 49272
imp 27505 1032
imp 924 49274
all 49275
all 49276
= 2196 1068
imp 49278 89
all 49279
imp 49280 89
imp 49281 89
imp 1066 49282
imp 49283 89
= 2196 1113
imp 49285 89
all 49286
imp 49287 89
imp 49288 89
imp 1111 49289
imp 49290 89
imp 49291 1136
imp 49292 89
imp 49293 89
imp 2232 49294
imp 49295 89
imp 49296 89
imp 1090 49297
imp 49298 89
imp 49299 89
imp 49284 49300
imp 49301 89
imp 49302 89
imp 2188 49303
imp 49304 89
imp 49305 89
imp 1045 49306
imp 49307 89
imp 49308 89
imp 1041 49309
imp 49310 89
imp 49311 89
all 49312
imp 49313 89
imp 49314 89
all 49315
imp 49316 89
imp 49317 89
all 49318
imp 49319 89
imp 761 49320
imp 760 49321
all 49322
all 49323
imp 49324 89
imp 759 49325
imp 49326 89
imp 49327 89
imp 750 49328
imp 49329 89
imp 49330 89
imp 26404 49331
imp 49332 89
imp 49333 89
imp 740 49334
imp 49335 89
imp 49277 49336
imp 49273 49337
imp 49262 49338
imp 920 49339
imp 43032 49340
all 49341
all 49342
all 49343
all 49344
all 49345
all 49346
all 49347
all 49348
imp 44192 46458
imp 924 49350
all 49351
all 49352
imp 43809 995
imp 924 49354
all 49355
all 49356
imp 27711 1032
imp 924 49358
all 49359
all 49360
imp 25930 1139
imp 49362 89
imp 49363 89
imp 1090 49364
imp 49365 89
imp 49366 89
imp 1075 49367
imp 49368 89
imp 49369 89
imp 25891 49370
imp 49371 89
imp 49372 89
imp 1045 49373
imp 49374 89
imp 49375 89
imp 1041 49376
imp 49377 89
imp 49378 89
all 49379
imp 49380 89
imp 49381 89
all 49382
imp 49383 89
imp 49384 89
all 49385
imp 49386 89
imp 761 49387
imp 760 49388
all 49389
all 49390
imp 49391 89
imp 759 49392
imp 49393 89
imp 49394 89
imp 750 49395
imp 49396 89
imp 49397 89
imp 26730 49398
imp 49399 89
imp 49400 89
imp 740 49401
imp 49402 89
imp 49361 49403
imp 49357 49404
imp 49353 49405
imp 920 49406
imp 43291 49407
all 49408
all 49409
all 49410
all 49411
all 49412
all 49413
all 49414
all 49415
all 49416
= 2172 951
imp 49418 89
all 49419
imp 49420 89
imp 49421 89
imp 948 49422
imp 49423 89
imp 44357 49424
imp 924 49425
all 49426
all 49427
imp 44013 995
imp 924 49429
all 49430
all 49431
imp 27901 1032
imp 924 49433
all 49434
all 49435
= 24248 1053
imp 49437 89
all 49438
imp 49439 89
imp 49440 89
imp 1051 49441
imp 49442 89
= 24248 1098
imp 49444 89
all 49445
imp 49446 89
imp 49447 89
imp 1096 49448
imp 49449 89
imp 49450 1139
imp 49451 89
imp 49452 89
imp 1090 49453
imp 49454 89
imp 49455 89
imp 1075 49456
imp 49457 89
imp 49458 89
imp 49443 49459
imp 49460 89
imp 49461 89
imp 1045 49462
imp 49463 89
imp 49464 89
imp 1041 49465
imp 49466 89
imp 49467 89
all 49468
imp 49469 89
imp 49470 89
all 49471
imp 49472 89
imp 49473 89
all 49474
imp 49475 89
imp 761 49476
imp 760 49477
all 49478
all 49479
imp 49480 89
imp 759 49481
imp 49482 89
imp 49483 89
imp 750 49484
imp 49485 89
imp 49486 89
imp 26998 49487
imp 49488 89
imp 49489 89
imp 740 49490
imp 49491 89
imp 49436 49492
imp 49432 49493
imp 49428 49494
imp 920 49495
imp 43579 49496
all 49497
all 49498
all 49499
all 49500
all 49501
all 49502
all 49503
all 49504
all 49505
all 49506
= 670 42617
imp 49508 89
all 49509
imp 49510 89
+ 42622 117
= 27477 49512
imp 49513 89
all 49514
imp 49515 89
imp 49516 89
imp 49511 49517
imp 49518 89
= 855 42656
imp 49520 89
all 49521
imp 49522 89
+ 42661 517
= 27477 49524
imp 49525 89
all 49526
imp 49527 89
imp 49528 89
imp 49523 49529
imp 49530 89
imp 49531 89
imp 43723 49532
imp 49533 89
imp 49534 89
imp 43711 49535
imp 49536 89
imp 49537 89
imp 49519 49538
imp 49539 89
imp 49540 89
imp 43689 49541
imp 49542 89
imp 49543 89
imp 43677 49544
imp 49545 89
imp 49546 89
imp 770 49547
imp 49548 89
imp 49549 89
imp 766 49550
imp 49551 89
imp 49552 89
all 49553
imp 49554 89
imp 49555 89
all 49556
imp 49557 89
imp 49558 89
all 49559
imp 49560 89
imp 761 49561
imp 760 49562
all 49563
all 49564
imp 49565 89
imp 759 49566
imp 49567 89
imp 49568 89
imp 750 49569
imp 49570 89
imp 49571 89
imp 27246 49572
imp 49573 89
imp 49574 89
imp 740 49575
imp 49576 89
= 7 42910
imp 49578 89
all 49579
imp 49580 89
+ 42915 5
= 27683 49582
imp 49583 89
all 49584
imp 49585 89
imp 49586 89
imp 49581 49587
imp 49588 89
imp 49589 958
imp 924 49590
all 49591
all 49592
imp 44192 995
imp 924 49594
all 49595
all 49596
imp 43809 1032
imp 924 49598
all 49599
all 49600
imp 27246 1176
imp 49602 89
imp 49603 89
imp 740 49604
imp 49605 89
imp 49601 49606
imp 49597 49607
imp 49593 49608
imp 920 49609
imp 49577 49610
all 49611
all 49612
all 49613
all 49614
all 49615
all 49616
all 49617
all 49618
all 49619
all 49620
all 49621
= 27683 815
imp 49623 89
all 49624
imp 49625 89
imp 49626 89
imp 812 49627
imp 49628 89
= 27683 863
imp 49630 89
all 49631
imp 49632 89
imp 49633 89
imp 861 49634
imp 49635 89
imp 49636 89
imp 43935 49637
imp 49638 89
imp 49639 89
imp 43923 49640
imp 49641 89
imp 49642 89
imp 49629 49643
imp 49644 89
imp 49645 89
imp 43908 49646
imp 49647 89
imp 49648 89
imp 43896 49649
imp 49650 89
imp 49651 89
imp 770 49652
imp 49653 89
imp 49654 89
imp 766 49655
imp 49656 89
imp 49657 89
all 49658
imp 49659 89
imp 49660 89
all 49661
imp 49662 89
imp 49663 89
all 49664
imp 49665 89
imp 761 49666
imp 760 49667
all 49668
all 49669
imp 49670 89
imp 759 49671
imp 49672 89
imp 49673 89
imp 750 49674
imp 49675 89
imp 49676 89
imp 27480 49677
imp 49678 89
imp 49679 89
imp 740 49680
imp 49681 89
= 7 43169
imp 49683 89
all 49684
imp 49685 89
+ 43174 5
= 27873 49687
imp 49688 89
all 49689
imp 49690 89
imp 49691 89
imp 49686 49692
imp 49693 89
imp 49694 958
imp 924 49695
all 49696
all 49697
imp 44357 995
imp 924 49699
all 49700
all 49701
= 26995 1009
imp 49703 89
all 49704
imp 49705 89
imp 49706 89
imp 1006 49707
imp 49708 89
imp 49709 1032
imp 924 49710
all 49711
all 49712
imp 49713 46754
imp 49702 49714
imp 49698 49715
imp 920 49716
imp 49682 49717
all 49718
all 49719
all 49720
all 49721
all 49722
all 49723
all 49724
all 49725
all 49726
all 49727
all 49728
all 49729
= 567 43664
imp 49731 89
all 49732
imp 49733 89
+ 43669 132
= 28117 49735
imp 49736 89
all 49737
imp 49738 89
imp 49739 89
imp 49734 49740
imp 49741 89
= 670 43698
imp 49743 89
all 49744
imp 49745 89
+ 43703 117
= 28117 49747
imp 49748 89
all 49749
imp 49750 89
imp 49751 89
imp 49746 49752
imp 49753 89
imp 49754 871
imp 49755 89
imp 49756 89
imp 44107 49757
imp 49758 89
imp 49759 89
imp 822 49760
imp 49761 89
imp 49762 89
imp 49742 49763
imp 49764 89
imp 49765 89
imp 44085 49766
imp 49767 89
imp 49768 89
imp 770 49769
imp 49770 89
imp 49771 89
imp 766 49772
imp 49773 89
imp 49774 89
all 49775
imp 49776 89
imp 49777 89
all 49778
imp 49779 89
imp 49780 89
all 49781
imp 49782 89
imp 761 49783
imp 760 49784
all 49785
all 49786
imp 49787 89
imp 759 49788
imp 49789 89
imp 49790 89
imp 750 49791
imp 49792 89
imp 49793 89
imp 27686 49794
imp 49795 89
imp 49796 89
imp 740 49797
imp 49798 89
= 7 43457
imp 49800 89
all 49801
imp 49802 89
+ 43462 5
= 28026 49804
imp 49805 89
all 49806
imp 49807 89
imp 49808 89
imp 49803 49809
imp 49810 89
imp 49811 958
imp 924 49812
all 49813
all 49814
imp 49589 995
imp 924 49816
all 49817
all 49818
imp 1036 46854
imp 49819 49820
imp 49815 49821
imp 920 49822
imp 49799 49823
all 49824
all 49825
all 49826
all 49827
all 49828
all 49829
all 49830
all 49831
all 49832
all 49833
all 49834
all 49835
all 49836
= 30184 799
imp 49838 89
all 49839
imp 49840 89
imp 49841 89
imp 796 49842
imp 49843 89
= 30184 846
imp 49845 89
all 49846
imp 49847 89
imp 49848 89
imp 844 49849
imp 49850 89
imp 49851 871
imp 49852 89
imp 49853 89
imp 44282 49854
imp 49855 89
imp 49856 89
imp 822 49857
imp 49858 89
imp 49859 89
imp 49844 49860
imp 49861 89
imp 49862 89
imp 44267 49863
imp 49864 89
imp 49865 89
imp 770 49866
imp 49867 89
imp 49868 89
imp 766 49869
imp 49870 89
imp 49871 89
all 49872
imp 49873 89
imp 49874 89
all 49875
imp 49876 89
imp 49877 89
all 49878
imp 49879 89
imp 761 49880
imp 760 49881
all 49882
all 49883
imp 49884 89
imp 759 49885
imp 49886 89
imp 49887 89
imp 750 49888
imp 49889 89
imp 49890 89
imp 27876 49891
imp 49892 89
imp 49893 89
imp 740 49894
imp 49895 89
= 7 43664
imp 49897 89
all 49898
imp 49899 89
+ 43669 5
= 28117 49901
imp 49902 89
all 49903
imp 49904 89
imp 49905 89
imp 49900 49906
imp 49907 89
imp 49908 958
imp 924 49909
all 49910
all 49911
= 27873 971
imp 49913 89
all 49914
imp 49915 89
imp 49916 89
imp 969 49917
imp 49918 89
imp 49919 995
imp 924 49920
all 49921
all 49922
imp 49923 46930
imp 49912 49924
imp 920 49925
imp 49896 49926
all 49927
all 49928
all 49929
all 49930
all 49931
all 49932
all 49933
all 49934
all 49935
all 49936
all 49937
all 49938
all 49939
all 49940
* 173 44258
s 49942
= 772 49943
imp 49944 89
all 49945
imp 49946 89
* 1 49943
+ 49948 695
= 44399 49949
imp 49950 89
all 49951
imp 49952 89
imp 49953 89
imp 49947 49954
imp 49955 89
* 6 44258
s 49957
= 823 49958
imp 49959 89
all 49960
imp 49961 89
* 1 49958
+ 49963 369
= 44399 49964
imp 49965 89
all 49966
imp 49967 89
imp 49968 89
imp 49962 49969
imp 49970 89
imp 49971 874
imp 49972 89
imp 49973 89
imp 822 49974
imp 49975 89
imp 49976 89
imp 806 49977
imp 49978 89
imp 49979 89
imp 49956 49980
imp 49981 89
imp 49982 89
imp 770 49983
imp 49984 89
imp 49985 89
imp 766 49986
imp 49987 89
imp 49988 89
all 49989
imp 49990 89
imp 49991 89
all 49992
imp 49993 89
imp 49994 89
all 49995
imp 49996 89
imp 761 49997
imp 760 49998
all 49999
all 50000
imp 50001 89
imp 759 50002
imp 50003 89
imp 50004 89
imp 750 50005
imp 50006 89
imp 50007 89
imp 28029 50008
imp 50009 89
imp 50010 89
imp 740 50011
imp 50012 89
= 7 43883
imp 50014 89
all 50015
imp 50016 89
+ 43888 5
= 30184 50018
imp 50019 89
all 50020
imp 50021 89
imp 50022 89
imp 50017 50023
imp 50024 89
imp 50025 958
imp 924 50026
all 50027
all 50028
imp 999 47027
imp 50029 50030
imp 920 50031
imp 50013 50032
all 50033
all 50034
all 50035
all 50036
all 50037
all 50038
all 50039
all 50040
all 50041
all 50042
all 50043
all 50044
all 50045
all 50046
all 50047
v n49
= 50049 782
imp 50050 89
all 50051
imp 50052 89
imp 50053 89
imp 779 50054
imp 50055 89
= 50049 831
imp 50057 89
all 50058
imp 50059 89
imp 50060 89
imp 829 50061
imp 50062 89
imp 50063 874
imp 50064 89
imp 50065 89
imp 822 50066
imp 50067 89
imp 50068 89
imp 806 50069
imp 50070 89
imp 50071 89
imp 50056 50072
imp 50073 89
imp 50074 89
imp 770 50075
imp 50076 89
imp 50077 89
imp 766 50078
imp 50079 89
imp 50080 89
all 50081
imp 50082 89
imp 50083 89
all 50084
imp 50085 89
imp 50086 89
all 50087
imp 50088 89
imp 761 50089
imp 760 50090
all 50091
all 50092
imp 50093 89
imp 759 50094
imp 50095 89
imp 50096 89
imp 750 50097
imp 50098 89
imp 50099 89
imp 28120 50100
imp 50101 89
imp 50102 89
imp 740 50103
imp 50104 89
= 30244 932
imp 50106 89
all 50107
imp 50108 89
imp 50109 89
imp 930 50110
imp 50111 89
imp 50112 958
imp 924 50113
all 50114
all 50115
imp 50116 47098
imp 920 50117
imp 50105 50118
all 50119
all 50120
all 50121
all 50122
all 50123
all 50124
all 50125
all 50126
all 50127
all 50128
all 50129
all 50130
all 50131
all 50132
all 50133
all 50134
imp 30187 911
imp 50136 89
imp 50137 89
imp 740 50138
imp 50139 89
imp 962 47190
imp 920 50141
imp 50140 50142
all 50143
all 50144
all 50145
all 50146
all 50147
all 50148
all 50149
all 50150
all 50151
all 50152
all 50153
all 50154
all 50155
all 50156
all 50157
all 50158
all 50159
spec 1204 2196 4973
spec 50160 2189 50161
spec 50135 1265 50162
spec 50048 1258 50163
spec 49941 780 50164
spec 49837 773 50165
spec 49730 797 50166
spec 49622 949 50167
spec 49507 942 50168
spec 49417 986 50169
spec 49349 979 50170
spec 49258 1023 50171
spec 49193 762 50172
spec 49103 0 50173
spec 49021 695 50174
spec 48957 517 50175
spec 48885 369 50176
spec 48776 132 50177
spec 48649 117 50178
= 2007 762
imp 50180 89
all 50181
imp 50182 89
= 772 1023
imp 50184 89
all 50185
imp 50186 89
* 771 2196
s 50188
= 2007 50189
imp 50190 89
all 50191
imp 50192 89
* 1 50189
+ 50194 524
= 2172 50195
imp 50196 89
all 50197
imp 50198 89
imp 50199 89
imp 50193 50200
imp 50201 89
* 771 1265
s 50203
= 855 50204
imp 50205 89
all 50206
imp 50207 89
* 1 50204
+ 50209 517
= 2189 50210
imp 50211 89
all 50212
imp 50213 89
imp 50214 89
imp 50208 50215
imp 50216 89
* 771 780
s 50218
= 7 50219
imp 50220 89
all 50221
imp 50222 89
* 1 50219
+ 50224 5
= 1258 50225
imp 50226 89
all 50227
imp 50228 89
imp 50229 89
imp 50223 50230
imp 50231 89
imp 50232 48557
imp 50217 50233
imp 50202 50234
imp 50187 50235
= 1974 979
imp 50237 89
all 50238
imp 50239 89
* 1973 2172
s 50241
= 772 50242
imp 50243 89
all 50244
imp 50245 89
* 1 50242
+ 50247 695
= 2179 50248
imp 50249 89
all 50250
imp 50251 89
imp 50252 89
imp 50246 50253
imp 50254 89
* 1973 2189
s 50256
= 174 50257
imp 50258 89
all 50259
imp 50260 89
* 1 50257
+ 50262 17
= 2196 50263
imp 50264 89
all 50265
imp 50266 89
imp 50267 89
imp 50261 50268
imp 50269 89
* 1973 1258
s 50271
= 7 50272
imp 50273 89
all 50274
imp 50275 89
* 1 50272
+ 50277 5
= 1265 50278
imp 50279 89
all 50280
imp 50281 89
imp 50282 89
imp 50276 50283
imp 50284 89
imp 50285 48702
imp 50270 50286
imp 50255 50287
imp 50240 50288
all 50289
= 3318 986
imp 50291 89
all 50292
imp 50293 89
* 1975 2179
s 50295
= 670 50296
imp 50297 89
all 50298
imp 50299 89
* 1 50296
+ 50301 117
= 24156 50302
imp 50303 89
all 50304
imp 50305 89
imp 50306 89
imp 50300 50307
imp 50308 89
* 1975 2196
s 50310
= 174 50311
imp 50312 89
all 50313
imp 50314 89
* 1 50311
+ 50316 17
= 2172 50317
imp 50318 89
all 50319
imp 50320 89
imp 50321 89
imp 50315 50322
imp 50323 89
* 1975 1265
s 50325
= 7 50326
imp 50327 89
all 50328
imp 50329 89
* 1 50326
+ 50331 5
= 2189 50332
imp 50333 89
all 50334
imp 50335 89
imp 50336 89
imp 50330 50337
imp 50338 89
imp 50339 48810
imp 50324 50340
imp 50309 50341
imp 50294 50342
all 50343
all 50344
imp 40874 41754
all 50346
all 50347
all 50348
spec 50349 517 4973
spec 50345 369 50350
spec 50290 132 50351
spec 50236 117 50352
mp 50183 50353 4973
mp 48317 50354 4973
mp 48329 50355 4973
mp 48341 50356 4973
mp 48504 50179 50357
= 9683 771
imp 50359 89
all 50360
imp 50361 89
= 772 5
imp 50363 89
all 50364
imp 50365 89
imp 50366 39070
imp 50362 50367
= 30766 17
imp 50369 89
all 50370
imp 50371 89
= 30766 5
imp 50373 89
all 50374
imp 50375 89
imp 113 50376
imp 50372 50377
all 50378
spec 130 517 4973
spec 50379 854 50380
spec 50368 695 50381
mp 39066 50382 39076
mp 50183 50383 4973
mp 48434 50358 50384
= 174 21801
imp 50386 89
all 50387
imp 50388 89
+ 21806 17
= 743 50390
imp 50391 89
all 50392
imp 50393 89
imp 50394 89
imp 50389 50395
imp 50396 89
= 1 48148
spec 3 5 4973
refl 11473
law 50400
subst 50398 11473 5 50399 50401
= 670 986
imp 50403 89
all 50404
imp 50405 89
* 288 2179
s 50407
= 7 50408
imp 50409 89
all 50410
imp 50411 89
* 1 50408
+ 50413 5
= 24156 50414
imp 50415 89
all 50416
imp 50417 89
imp 50418 89
imp 50412 50419
imp 50420 89
* 288 963
s 50422
= 7 50423
imp 50424 89
all 50425
imp 50426 89
* 1 50423
+ 50428 5
= 743 50429
imp 50430 89
all 50431
imp 50432 89
imp 50433 89
imp 50427 50434
imp 50435 89
imp 50421 50436
imp 50406 50437
imp 26755 25623
imp 39928 50439
all 50440
spec 50441 5 4973
spec 50438 1 50442
mp 38787 50443 4973
mp 26111 50444 4973
subst 50397 5 11473 50402 50445
intro 50446
intro 50447
gen 50448
gen 50449
mp 48430 50385 50450
= 174 17233
imp 50452 89
all 50453
imp 50454 89
+ 17238 17
= 1007 50456
imp 50457 89
all 50458
imp 50459 89
imp 50460 89
imp 50455 50461
imp 50462 89
* 288 2196
s 50464
= 7 50465
imp 50466 89
all 50467
imp 50468 89
* 1 50465
+ 50470 5
= 2172 50471
imp 50472 89
all 50473
imp 50474 89
imp 50475 89
imp 50469 50476
imp 50477 89
* 288 1000
s 50479
= 7 50480
imp 50481 89
all 50482
imp 50483 89
* 1 50480
+ 50485 5
= 1007 50486
imp 50487 89
all 50488
imp 50489 89
imp 50490 89
imp 50484 50491
imp 50492 89
imp 50478 50493
imp 50406 50494
imp 26111 24952
imp 39928 50496
all 50497
spec 50498 5 4973
spec 50495 1 50499
mp 38787 50500 4973
mp 25599 50501 4973
subst 50463 5 11473 50402 50502
intro 50503
intro 50504
gen 50505
gen 50506
mp 48411 50451 50507
= 174 16993
imp 50509 89
all 50510
imp 50511 89
+ 16998 17
= 949 50513
imp 50514 89
all 50515
imp 50516 89
imp 50517 89
imp 50512 50518
imp 50519 89
* 288 1265
s 50521
= 7 50522
imp 50523 89
all 50524
imp 50525 89
* 1 50522
+ 50527 5
= 2189 50528
imp 50529 89
all 50530
imp 50531 89
imp 50532 89
imp 50526 50533
imp 50534 89
* 288 942
s 50536
= 7 50537
imp 50538 89
all 50539
imp 50540 89
* 1 50537
+ 50542 5
= 949 50543
imp 50544 89
all 50545
imp 50546 89
imp 50547 89
imp 50541 50548
imp 50549 89
imp 50535 50550
imp 50406 50551
imp 25599 24985
imp 39928 50553
all 50554
spec 50555 5 4973
spec 50552 1 50556
mp 38787 50557 4973
mp 24904 50558 4973
subst 50520 5 11473 50402 50559
intro 50560
intro 50561
gen 50562
gen 50563
mp 48392 50508 50564
subst 48371 48372 517 48373 50565
intro 50566
* 2006 1023
s 50568
= 567 50569
imp 50570 89
all 50571
imp 50572 89
* 1 50569
+ 50574 132
= 979 50575
imp 50576 89
all 50577
imp 50578 89
imp 50579 89
imp 50573 50580
imp 50581 89
= 7 50569
imp 50583 89
all 50584
imp 50585 89
+ 50574 5
= 979 50587
imp 50588 89
all 50589
imp 50590 89
imp 50591 89
imp 50586 50592
imp 50593 89
= 174 47585
imp 50595 89
all 50596
imp 50597 89
+ 47590 17
= 986 50599
imp 50600 89
all 50601
imp 50602 89
imp 50603 89
imp 50598 50604
imp 50605 89
imp 47610 109
imp 50606 50607
all 47639
= 174 50537
imp 50610 89
all 50611
imp 50612 89
+ 50542 17
= 949 50614
imp 50615 89
all 50616
imp 50617 89
imp 50618 89
imp 50613 50619
imp 50620 89
imp 50550 109
imp 50621 50622
all 50623
all 50624
= 1000 467
imp 50626 89
all 50627
imp 50628 89
imp 50629 89
imp 465 50630
imp 50631 89
= 1000 622
imp 50633 89
all 50634
imp 50635 89
imp 50636 89
imp 621 50637
imp 50638 89
imp 50639 109
imp 50632 50640
all 50641
all 50642
all 50643
spec 635 1023 4973
spec 50644 762 50645
spec 50625 517 50646
spec 50609 1 50647
spec 50608 117 50648
= 174 17008
imp 50650 89
all 50651
imp 50652 89
+ 17013 17
= 986 50654
imp 50655 89
all 50656
imp 50657 89
imp 50658 89
imp 50653 50659
imp 50660 89
+ 0 695
s 50662
* 50663 979
s 50664
= 7 50665
imp 50666 89
all 50667
imp 50668 89
* 1 50665
+ 50670 5
= 986 50671
imp 50672 89
all 50673
imp 50674 89
imp 50675 89
imp 50669 50676
imp 50677 89
imp 50232 50678
imp 50187 50679
spec 48391 517 4973
spec 50680 1 50681
mp 50183 50682 4973
mp 48283 50683 4973
subst 50661 48372 517 48373 50684
mp 50594 50649 50685
mp 50582 50686 4973
subst 50232 1 117 50687 4973
mp 48341 50567 50688
intro 50689
= 7 50204
imp 50691 89
all 50692
imp 50693 89
+ 50209 5
= 2189 50695
imp 50696 89
all 50697
imp 50698 89
imp 50699 89
imp 50694 50700
imp 50701 89
* 2006 986
s 50703
= 823 50704
imp 50705 89
all 50706
imp 50707 89
* 1 50704
+ 50709 369
= 942 50710
imp 50711 89
all 50712
imp 50713 89
imp 50714 89
imp 50708 50715
imp 50716 89
= 174 50704
imp 50718 89
all 50719
imp 50720 89
+ 50709 17
= 942 50722
imp 50723 89
all 50724
imp 50725 89
imp 50726 89
imp 50721 50727
imp 50728 89
= 670 47779
imp 50730 89
all 50731
imp 50732 89
+ 47784 117
= 949 50734
imp 50735 89
all 50736
imp 50737 89
imp 50738 89
imp 50733 50739
imp 50740 89
= 7 47779
imp 50742 89
all 50743
imp 50744 89
+ 47784 5
= 949 50746
imp 50747 89
all 50748
imp 50749 89
imp 50750 89
imp 50745 50751
imp 50752 89
imp 50753 4510
imp 50741 50754
= 174 47806
imp 50756 89
all 50757
imp 50758 89
+ 47811 17
= 1000 50760
imp 50761 89
all 50762
imp 50763 89
imp 50764 89
imp 50759 50765
imp 50766 89
imp 47831 109
imp 50767 50768
all 50769
= 174 50480
imp 50771 89
all 50772
imp 50773 89
+ 50485 17
= 1007 50775
imp 50776 89
all 50777
imp 50778 89
imp 50779 89
imp 50774 50780
imp 50781 89
imp 50493 109
imp 50782 50783
all 50784
all 50785
= 963 467
imp 50787 89
all 50788
imp 50789 89
imp 50790 89
imp 465 50791
imp 50792 89
= 963 622
imp 50794 89
all 50795
imp 50796 89
imp 50797 89
imp 621 50798
imp 50799 89
imp 50800 109
imp 50793 50801
all 50802
all 50803
all 50804
spec 635 986 4973
spec 50805 979 50806
spec 50786 517 50807
spec 50770 5 50808
spec 50755 132 50809
= 174 47373
imp 50811 89
all 50812
imp 50813 89
+ 47378 17
= 1265 50815
imp 50816 89
all 50817
imp 50818 89
imp 50819 89
imp 50814 50820
imp 50821 89
* 50663 942
s 50823
= 7 50824
imp 50825 89
all 50826
imp 50827 89
* 1 50824
+ 50829 5
= 949 50830
imp 50831 89
all 50832
imp 50833 89
imp 50834 89
imp 50828 50835
imp 50836 89
imp 50702 50837
imp 50187 50838
spec 48410 517 4973
spec 50839 5 50840
mp 50183 50841 4973
mp 50822 50842 4973
subst 17258 48372 517 48373 50843
mp 50729 50810 50844
mp 50717 50845 4973
subst 50702 5 132 50846 4973
mp 48329 50690 50847
intro 50848
= 7 50189
imp 50850 89
all 50851
imp 50852 89
+ 50194 5
= 2172 50854
imp 50855 89
all 50856
imp 50857 89
imp 50858 89
imp 50853 50859
imp 50860 89
* 2006 949
s 50862
= 855 50863
imp 50864 89
all 50865
imp 50866 89
* 1 50863
+ 50868 517
= 1000 50869
imp 50870 89
all 50871
imp 50872 89
imp 50873 89
imp 50867 50874
imp 50875 89
= 670 50863
imp 50877 89
all 50878
imp 50879 89
+ 50868 117
= 1000 50881
imp 50882 89
all 50883
imp 50884 89
imp 50885 89
imp 50880 50886
imp 50887 89
= 567 47959
imp 50889 89
all 50890
imp 50891 89
+ 47964 132
= 1007 50893
imp 50894 89
all 50895
imp 50896 89
imp 50897 89
imp 50892 50898
imp 50899 89
= 7 47959
imp 50901 89
all 50902
imp 50903 89
+ 47964 5
= 1007 50905
imp 50906 89
all 50907
imp 50908 89
imp 50909 89
imp 50904 50910
imp 50911 89
imp 50912 10132
imp 50900 50913
= 174 47986
imp 50915 89
all 50916
imp 50917 89
+ 47991 17
= 963 50919
imp 50920 89
all 50921
imp 50922 89
imp 50923 89
imp 50918 50924
imp 50925 89
imp 48011 109
imp 50926 50927
all 50928
= 174 50423
imp 50930 89
all 50931
imp 50932 89
+ 50428 17
= 743 50934
imp 50935 89
all 50936
imp 50937 89
imp 50938 89
imp 50933 50939
imp 50940 89
imp 50436 109
imp 50941 50942
all 50943
all 50944
= 813 467
imp 50946 89
all 50947
imp 50948 89
imp 50949 89
imp 465 50950
imp 50951 89
= 813 622
imp 50953 89
all 50954
imp 50955 89
imp 50956 89
imp 621 50957
imp 50958 89
imp 50959 109
imp 50952 50960
all 50961
all 50962
all 50963
spec 635 949 4973
spec 50964 942 50965
spec 50945 517 50966
spec 50929 17 50967
spec 50914 369 50968
= 567 17233
imp 50970 89
all 50971
imp 50972 89
+ 17238 132
= 1007 50974
imp 50975 89
all 50976
imp 50977 89
imp 50978 89
imp 50973 50979
imp 50980 89
= 670 48304
imp 50982 89
all 50983
imp 50984 89
+ 48309 117
= 2196 50986
imp 50987 89
all 50988
imp 50989 89
imp 50990 89
imp 50985 50991
imp 50992 89
* 50663 1000
s 50994
= 7 50995
imp 50996 89
all 50997
imp 50998 89
* 1 50995
+ 51000 5
= 1007 51001
imp 51002 89
all 51003
imp 51004 89
imp 51005 89
imp 50999 51006
imp 51007 89
imp 50861 51008
imp 50187 51009
spec 48429 517 4973
spec 51010 17 51011
mp 50183 51012 4973
mp 50993 51013 4973
subst 50981 48372 517 48373 51014
mp 50888 50969 51015
mp 50876 51016 4973
subst 50861 17 369 51017 4973
mp 48317 50849 51018
mp 45071 4973 51019
intro 51020
gen 51021
mp 48285 48302 51022
intro 51023
dne 51024
mp 44950 4973 51025
intro 51026
gen 51027
mp 48254 48271 51028
intro 51029
dne 51030
mp 44844 4973 51031
intro 51032
gen 51033
mp 48223 48240 51034
intro 51035
dne 51036
intro 51037
= 174 1895
imp 51039 89
all 51040
imp 51041 89
+ 1900 17
= 979 51043
imp 51044 89
all 51045
imp 51046 89
imp 51047 89
imp 51042 51048
imp 51049 89
* 288 773
s 51051
= 7 51052
imp 51053 89
all 51054
imp 51055 89
* 1 51052
+ 51057 5
= 780 51058
imp 51059 89
all 51060
imp 51061 89
imp 51062 89
imp 51056 51063
imp 51064 89
* 288 1023
s 51066
= 7 51067
imp 51068 89
all 51069
imp 51070 89
* 1 51067
+ 51072 5
= 979 51073
imp 51074 89
all 51075
imp 51076 89
imp 51077 89
imp 51071 51078
imp 51079 89
imp 51065 51080
imp 8616 51081
imp 24467 1527
imp 2622 51083
all 51084
spec 51085 5 4973
spec 51082 1 51086
mp 2066 51087 4973
mp 2385 51088 4973
subst 51050 5 11473 50402 51089
intro 51090
intro 51091
gen 51092
gen 51093
mp 48206 51038 51094
intro 51095
* 288 1258
s 51097
= 7 51098
imp 51099 89
all 51100
imp 51101 89
* 1 51098
+ 51103 5
= 1265 51104
imp 51105 89
all 51106
imp 51107 89
imp 51108 89
imp 51102 51109
imp 51110 89
* 288 986
s 51112
= 7 51113
imp 51114 89
all 51115
imp 51116 89
* 1 51113
+ 51118 5
= 942 51119
imp 51120 89
all 51121
imp 51122 89
imp 51123 89
imp 51117 51124
imp 51125 89
imp 51111 51126
imp 8616 51127
imp 25261 1565
imp 2622 51129
all 51130
spec 51131 5 4973
spec 51128 1 51132
mp 2066 51133 4973
mp 24467 51134 4973
subst 47736 5 11473 50402 51135
intro 51136
intro 51137
gen 51138
gen 51139
mp 48187 51096 51140
intro 51141
= 174 1107
imp 51143 89
all 51144
imp 51145 89
+ 1112 17
= 1000 51147
imp 51148 89
all 51149
imp 51150 89
imp 51151 89
imp 51146 51152
imp 51153 89
* 288 2189
s 51155
= 7 51156
imp 51157 89
all 51158
imp 51159 89
* 1 51156
+ 51161 5
= 2196 51162
imp 51163 89
all 51164
imp 51165 89
imp 51166 89
imp 51160 51167
imp 51168 89
imp 51169 47696
imp 8616 51170
imp 25777 1016
imp 2622 51172
all 51173
spec 51174 5 4973
spec 51171 1 51175
mp 2066 51176 4973
mp 25261 51177 4973
subst 51154 5 11473 50402 51178
intro 51179
intro 51180
gen 51181
gen 51182
mp 48168 51142 51183
mp 2542 4973 51184
intro 51185
mp 44744 48147 51186
intro 51187
dne 51188
intro 51189
intro 51190
intro 51191
intro 51192
gen 51193
gen 51194
gen 51195
gen 51196
intro 51197
intro 51198
intro 51199
intro 51200
intro 51201
intro 51202
intro 51203
intro 51204
gen 51205
gen 51206
gen 51207
gen 51208
gen 51209
gen 51210
gen 51211
gen 51212
gen 51213
gen 51214
gen 51215
gen 51216
gen 51217
gen 51218
gen 51219
gen 51220
gen 51221
gen 51222
gen 51223
gen 51224
gen 51225
mp 2579 44743 51226
intro 51227
+ 288 5
+ 51229 1
= 51230 18
imp 51231 89
all 51232
imp 51233 89
+ 566 5
+ 51235 1
= 51236 140
imp 51237 89
all 51238
imp 51239 89
imp 51240 725
+ 568 5
+ 51242 1
= 51243 18
imp 51244 89
all 51245
imp 51246 89
= 823 17
imp 51248 89
all 51249
imp 51250 89
imp 51247 51251
all 51252
spec 171 173 4973
spec 51253 5 51254
spec 51241 1 51255
= 51230 2109
imp 51257 89
all 51258
imp 51259 89
+ 566 17
+ 51261 1
= 51262 726
imp 51263 89
all 51264
imp 51265 89
= 727 5
imp 51267 89
all 51268
imp 51269 89
= 51262 5
imp 51271 89
all 51272
imp 51273 89
imp 51270 51274
imp 51266 51275
+ 568 117
+ 51277 1
= 51278 17
imp 51279 89
all 51280
imp 51281 89
= 51278 5
imp 51283 89
all 51284
imp 51285 89
imp 113 51286
imp 51282 51287
all 51288
s 25
spec 130 174 4973
spec 51289 51290 51291
spec 51276 8 51292
= 174 51290
= 51229 1
imp 51295 51274
spec 115 174 4973
spec 51296 51290 51297
s 118
= 670 51299
spec 11 17 4973
spec 51300 1 51301
mp 51294 51298 51302
mp 51260 51293 51303
mp 2114 51304 4973
mp 51234 51256 51305
intro 51306
gen 51307
gen 51308
gen 51309
mp 2122 51228 51310
intro 51311
mp 191 4973 7531
intro 51313
dne 51314
intro 51315
gen 51316
gen 51317
mp 2108 51312 51318
intro 51319
imp 15707 330
imp 766 51321
all 51322
all 51323
imp 704 39536
imp 516 51325
all 51326
all 51327
imp 51328 89
imp 51324 51329
imp 51330 89
imp 51331 89
all 51332
imp 51333 89
imp 51334 89
all 51335
imp 51336 89
imp 12997 51325
all 51338
all 51339
imp 51340 89
imp 51324 51341
imp 51342 89
imp 51343 89
all 51344
imp 51345 89
imp 51346 89
all 51347
imp 51348 89
imp 51337 51349
all 51350
imp 2766 2086
all 51352
all 51353
imp 51354 89
imp 2070 51355
imp 51356 89
imp 51357 89
all 51358
imp 51359 89
imp 51360 89
all 51361
imp 51362 89
ind 51337
= 762 323
imp 51365 89
all 51366
imp 51367 89
imp 51368 89
imp 312 51369
imp 51370 89
imp 3928 51371
imp 924 51372
all 51373
all 51374
= 762 39472
imp 51376 89
all 51377
imp 51378 89
imp 51379 89
imp 39470 51380
imp 51381 89
imp 2406 51382
imp 2766 51383
all 51384
all 51385
imp 51386 89
imp 51375 51387
imp 51388 89
imp 51389 89
all 51390
imp 51391 89
spec 51361 369 4973
imp 704 704
imp 688 51394
all 51395
all 51396
* 39431 524
s 51398
= 7 51399
imp 51400 89
all 51401
imp 51402 89
* 1 51399
+ 51404 5
= 695 51405
imp 51406 89
all 51407
imp 51408 89
imp 51409 89
imp 51403 51410
imp 51411 89
imp 3939 51412
imp 2766 51413
all 51414
all 51415
imp 51416 89
imp 51397 51417
imp 51418 89
spec 51390 132 4973
gen 36105
gen 51421
mp 51397 4973 51422
mp 51416 51423 16542
intro 51424
mp 51419 51420 51425
intro 51426
mp 51392 51393 51427
intro 51428
mp 51363 51364 51429
imp 1527 330
imp 2622 51431
all 51432
all 51433
imp 3928 2689
imp 2820 51435
all 51436
all 51437
imp 51438 89
imp 51434 51439
imp 51440 89
imp 51441 89
all 51442
imp 51443 89
imp 51444 89
all 51445
imp 51446 89
imp 15752 330
imp 38787 51448
all 51449
all 51450
imp 1546 39676
imp 14941 51452
all 51453
all 51454
imp 51455 89
imp 51451 51456
imp 51457 89
imp 51458 89
all 51459
imp 51460 89
imp 51461 89
all 51462
imp 51463 89
imp 16256 89
all 51465
imp 704 89
all 51467
imp 51468 89
imp 51371 89
all 51470
imp 51471 89
all 51472
spec 340 369 4973
spec 51473 132 51474
spec 51469 17 51475
imp 1565 330
imp 31270 51477
all 51478
all 51479
imp 15707 39796
imp 14976 51481
all 51482
all 51483
imp 51484 89
imp 51480 51485
imp 51486 89
imp 51487 89
all 51488
imp 51489 89
imp 51490 89
all 51491
imp 51492 89
+ 1023 517
s 51494
* 51495 5
s 51496
= 670 51497
imp 51498 89
all 51499
imp 51500 89
* 1 51497
+ 51502 117
= 17 51503
imp 51504 89
all 51505
imp 51506 89
imp 51507 89
imp 51501 51508
imp 51509 89
+ 986 695
= 174 51511
imp 51512 89
all 51513
imp 51514 89
imp 51515 15319
all 51516
all 51517
imp 51518 89
imp 51510 51519
imp 51520 89
imp 51521 89
all 51522
imp 51523 89
imp 51524 89
all 51525
+ 979 524
s 51527
* 51528 5
s 51529
= 670 51530
imp 51531 89
all 51532
imp 51533 89
* 1 51530
+ 51535 117
= 17 51536
imp 51537 89
all 51538
imp 51539 89
imp 51540 89
imp 51534 51541
imp 51542 89
+ 942 762
= 174 51544
imp 51545 89
all 51546
imp 51547 89
imp 51548 705
all 51549
all 51550
imp 51551 89
imp 51543 51552
imp 51553 89
imp 51554 89
all 51555
imp 51556 89
imp 51557 89
all 51558
imp 51559 89
imp 3928 330
imp 688 51561
all 51562
all 51563
imp 51564 89
imp 684 51565
imp 51566 89
imp 51567 89
all 51568
imp 51569 89
imp 51570 89
all 51571
imp 51572 89
all 51573
+ 524 117
= 1023 697
imp 51576 89
all 51577
imp 51578 89
imp 51579 89
imp 694 51580
imp 51581 89
imp 51582 330
imp 688 51583
all 51584
all 51585
imp 51586 89
imp 684 51587
imp 51588 89
imp 51589 89
all 51590
imp 51591 89
imp 51592 89
all 51593
imp 51594 89
all 51595
all 51596
spec 720 17 4973
spec 51597 5 51598
spec 51574 51575 51599
spec 51560 1 51600
imp 24985 330
imp 39928 51602
all 51603
all 51604
imp 1527 39992
imp 15318 51606
all 51607
all 51608
imp 51609 89
imp 51605 51610
imp 51611 89
imp 51612 89
all 51613
imp 51614 89
imp 51615 89
all 51616
imp 51617 89
imp 1016 330
imp 40054 51619
all 51620
all 51621
imp 15752 40118
imp 15392 51623
all 51624
all 51625
imp 51626 89
imp 51622 51627
imp 51628 89
imp 51629 89
all 51630
imp 51631 89
imp 51632 89
all 51633
imp 51634 89
imp 24985 15456
imp 39928 51636
all 51637
all 51638
= 369 39985
imp 51640 89
all 51641
imp 51642 89
imp 51643 89
imp 39983 51644
imp 51645 89
imp 1527 51646
imp 15318 51647
all 51648
all 51649
imp 51650 89
imp 51639 51651
imp 51652 89
imp 51653 89
all 51654
imp 51655 89
spec 51633 5 4973
spec 51654 1 4973
= 670 51544
imp 51659 89
all 51660
imp 51661 89
imp 16158 629
imp 51662 51663
+ 949 1023
= 174 51665
imp 51666 89
all 51667
imp 51668 89
imp 3928 2406
imp 51669 51670
all 51671
spec 51672 5 4973
spec 51664 1 51673
+ 986 1
= 51675 51511
imp 51676 89
all 51677
imp 51678 89
= 670 942
imp 51680 89
all 51681
imp 51682 89
+ 942 1
= 51684 5
imp 51685 89
all 51686
imp 51687 89
imp 51688 7497
imp 51683 51689
spec 9803 979 9804
spec 51690 51527 51691
mp 31270 51692 4973
= 51527 51527
spec 51677 524 4973
refl 51527
law 51696
mp 51694 51695 51697
intro 51698
mp 51679 51693 51699
mp 51515 51674 51700
imp 47696 16158
imp 51683 51702
imp 1016 3928
imp 40054 51704
all 51705
spec 51706 5 4973
spec 51703 1 51707
mp 31270 51708 4973
mp 1565 51709 4973
mp 533 51701 51710
intro 51711
intro 51712
gen 51713
gen 51714
mp 51480 4973 51715
* 30910 517
s 51717
= 7 51718
imp 51719 89
all 51720
imp 51721 89
* 1 51718
+ 51723 5
= 524 51724
imp 51725 89
all 51726
imp 51727 89
imp 51728 89
imp 51722 51729
imp 51730 89
= 30911 51511
imp 51732 89
all 51733
imp 51734 89
+ 942 117
s 51736
+ 51737 1
= 51738 51544
imp 51739 89
all 51740
imp 51741 89
* 51737 524
s 51743
= 7 51744
imp 51745 89
all 51746
imp 51747 89
* 1 51744
+ 51749 5
= 695 51750
imp 51751 89
all 51752
imp 51753 89
imp 51754 89
imp 51748 51755
imp 51756 89
* 51737 132
s 51758
= 7 51759
imp 51760 89
all 51761
imp 51762 89
* 1 51759
+ 51764 5
= 369 51765
imp 51766 89
all 51767
imp 51768 89
imp 51769 89
imp 51763 51770
imp 51771 89
imp 51757 51772
imp 51742 51773
spec 51672 30883 4973
spec 51774 1 51775
+ 17 986
s 51777
+ 51778 1
= 51779 51511
imp 51780 89
all 51781
imp 51782 89
= 30911 51778
imp 51784 89
all 51785
imp 51786 89
+ 117 942
s 51788
= 51738 51789
imp 51790 89
all 51791
imp 51792 89
+ 51789 1
= 51794 5
imp 51795 89
all 51796
imp 51797 89
= 51738 5
imp 51799 89
all 51800
imp 51801 89
imp 51798 51802
imp 51793 51803
+ 949 132
s 51805
+ 51806 1
= 51807 17
imp 51808 89
all 51809
imp 51810 89
= 51807 5
imp 51812 89
all 51813
imp 51814 89
imp 113 51815
imp 51811 51816
all 51817
+ 5 979
s 51819
s 30883
spec 130 51821 4973
spec 51818 51820 51822
spec 51804 51527 51823
= 51821 51820
= 30910 1
imp 51826 51802
spec 115 51821 4973
spec 51827 51820 51828
+ 51 51819
= 1 51778
= 51778 1
+ 51819 51
+ 51777 51
= 51834 1
+ 51 979
+ 5 51836
spec 7270 979 7276
+ 979 51
+ 5 51839
+ 986 51
+ 17 51841
= 51842 25
+ 1 986
= 51675 51844
spec 15 979 4973
spec 51845 51 51846
refl 51840
law 51848
subst 51843 51839 51836 51847 51849
+ 51777 1
+ 17 51675
= 51851 51852
spec 7390 979 7391
spec 51853 51 51854
subst 51835 51840 51837 51850 51855
subst 51835 51837 51830 51838 51856
= 1 51834
+ 51819 0
s 51859
+ 51777 0
s 51861
= 51862 198
add0 51819
law 51864
refl 51860
law 51866
subst 51863 51859 51819 51865 51867
addS 51819 0
law 51869
subst 51835 51860 51820 51868 51870
refl 51833
law 51872
subst 51858 51833 51820 51871 51873
subst 51832 51833 51830 51857 51874
refl 51820
law 51876
subst 51831 51820 51830 51875 51877
= 30910 198
spec 51845 5 51846
refl 51821
law 51881
subst 51879 30883 51819 51880 51882
subst 51826 51820 51833 51874 51883
subst 51826 51833 51830 51857 51884
subst 51826 51830 51820 51878 51885
mp 51825 51829 51886
mp 51787 51824 51887
+ 695 986
+ 51889 1
= 51890 51511
imp 51891 89
all 51892
imp 51893 89
= 51779 51889
imp 51895 89
all 51896
imp 51897 89
+ 762 942
= 51794 51899
imp 51900 89
all 51901
imp 51902 89
+ 51899 1
= 51904 5
imp 51905 89
all 51906
imp 51907 89
imp 51908 51798
imp 51903 51909
+ 132 949
s 51911
+ 51912 1
= 51913 17
imp 51914 89
all 51915
imp 51916 89
= 51913 5
imp 51918 89
all 51919
imp 51920 89
imp 113 51921
imp 51917 51922
all 51923
+ 524 979
spec 130 51820 4973
spec 51924 51925 51926
spec 51910 51527 51927
= 51675 986
imp 51929 89
all 51930
imp 51931 89
+ 762 5
= 51794 51933
imp 51934 89
all 51935
imp 51936 89
imp 51688 51937
imp 8616 51938
= 727 30791
imp 51940 89
all 51941
imp 51942 89
imp 113 51943
imp 21927 51944
all 51945
= 823 117
imp 51947 89
all 51948
imp 51949 89
s 10026
+ 51951 1
= 51952 140
imp 51953 89
all 51954
imp 51955 89
imp 113 51956
imp 51950 51957
all 51958
all 51959
spec 736 5 4973
spec 51960 524 51961
spec 51946 979 51962
spec 51939 979 51963
mp 2066 51964 4973
spec 97 979 4973
mp 51932 51965 51966
mp 51898 51928 51967
= 51925 51527
= 51889 1
imp 51970 51908
spec 115 51925 4973
spec 51971 51527 51972
= 1 51511
spec 51845 524 51846
subst 51974 51527 51925 51975 51697
mp 51969 51973 51976
mp 51894 51968 51977
mp 51783 51888 51978
mp 51735 51776 51979
* 288 979
s 51981
= 7 51982
imp 51983 89
all 51984
imp 51985 89
* 1 51982
+ 51987 5
= 986 51988
imp 51989 89
all 51990
imp 51991 89
imp 51992 89
imp 51986 51993
imp 51994 89
imp 51995 51757
imp 8616 51996
* 40065 695
s 51998
= 7 51999
imp 52000 89
all 52001
imp 52002 89
* 1 51999
+ 52004 5
= 762 52005
imp 52006 89
all 52007
imp 52008 89
imp 52009 89
imp 52003 52010
imp 52011 89
imp 15752 52012
imp 2622 52013
all 52014
spec 52015 5 4973
spec 51997 1 52016
mp 2066 52017 4973
mp 15707 52018 4973
mp 51731 51980 52019
intro 52020
mp 2066 52021 15820
mp 39796 4973 52022
intro 52023
+ 942 5
s 52025
* 52026 132
s 52027
= 174 52028
imp 52029 89
all 52030
imp 52031 89
* 1 52028
+ 52033 17
= 369 52034
imp 52035 89
all 52036
imp 52037 89
imp 52038 89
imp 52032 52039
imp 52040 89
s 51544
* 52042 132
s 52043
= 7 52044
imp 52045 89
all 52046
imp 52047 89
* 1 52044
+ 52049 5
= 369 52050
imp 52051 89
all 52052
imp 52053 89
imp 52054 89
imp 52048 52055
imp 52056 89
* 771 1023
s 52058
= 7 52059
imp 52060 89
all 52061
imp 52062 89
* 1 52059
+ 52064 5
= 979 52065
imp 52066 89
all 52067
imp 52068 89
imp 52069 89
imp 52063 52070
imp 52071 89
= 823 52059
imp 52073 89
all 52074
imp 52075 89
+ 52064 369
= 979 52077
imp 52078 89
all 52079
imp 52080 89
imp 52081 89
imp 52076 52082
imp 52083 89
= 855 31368
imp 52085 89
all 52086
imp 52087 89
+ 31373 517
= 986 52089
imp 52090 89
all 52091
imp 52092 89
imp 52093 89
imp 52088 52094
imp 52095 89
= 7 31368
imp 52097 89
all 52098
imp 52099 89
+ 31373 5
= 986 52101
imp 52102 89
all 52103
imp 52104 89
imp 52105 89
imp 52100 52106
imp 52107 89
imp 52108 8580
imp 52096 52109
= 174 31383
imp 52111 89
all 52112
imp 52113 89
+ 31388 17
= 942 52115
imp 52116 89
all 52117
imp 52118 89
imp 52119 89
imp 52114 52120
imp 52121 89
imp 31396 109
imp 52122 52123
all 52124
spec 50625 524 50646
spec 52125 132 52126
spec 52110 1 52127
mp 52084 52128 4973
subst 50661 5 524 4973 4973
mp 52072 52129 52130
subst 52057 132 1 52131 4973
subst 52041 524 5 15842 52132
mp 39796 4973 52133
intro 52134
mp 15547 52024 52135
intro 52136
dne 52137
intro 52138
intro 52139
gen 52140
gen 52141
mp 51484 51716 52142
intro 52143
mp 51487 51658 52144
intro 52145
mp 51656 51657 52146
intro 52147
intro 52148
mp 51518 4973 4973
intro 52150
intro 52151
mp 51520 4973 52152
intro 52153
dne 52154
mp 51518 52149 52155
intro 52156
mp 51510 4973 4973
intro 52158
intro 52159
mp 51520 4973 52160
intro 52161
dne 52162
mp 51510 52157 52163
intro 52164
mp 51521 52165 4973
mp 51635 4973 52166
intro 52167
gen 52168
mp 51523 4973 52169
intro 52170
dne 52171
mp 51618 4973 52172
intro 52173
gen 52174
mp 51526 51601 52175
intro 52176
dne 52177
mp 51493 4973 52178
intro 52179
gen 52180
mp 51466 51476 52181
intro 52182
dne 52183
intro 52184
mp 51328 4973 4973
intro 52186
intro 52187
mp 51330 4973 52188
intro 52189
dne 52190
mp 51328 52185 52191
intro 52192
mp 51324 4973 4973
intro 52194
intro 52195
mp 51330 4973 52196
intro 52197
dne 52198
mp 51324 52193 52199
intro 52200
mp 51331 52201 4973
mp 51464 4973 52202
intro 52203
gen 52204
mp 51333 4973 52205
intro 52206
dne 52207
mp 51447 4973 52208
intro 52209
gen 52210
mp 51336 4973 52211
intro 52212
dne 52213
intro 52214
gen 52215
mp 51351 51430 52216
spec 51337 1 52217
gen 52218
gen 52219
gen 52220
gen 52221
gen 52222
gen 52223
mp 2104 51320 52224
intro 52225
= 823 12294
imp 52227 89
all 52228
imp 52229 89
+ 12299 369
= 17 52231
imp 52232 89
all 52233
imp 52234 89
imp 52235 89
imp 52230 52236
imp 52237 89
imp 2066 51477
all 52239
all 52240
imp 52241 89
imp 52238 52242
imp 52243 89
imp 52244 89
all 52245
imp 52246 89
imp 52247 89
all 52248
imp 766 51602
all 52250
all 52251
imp 52252 89
imp 38531 52253
imp 52254 89
imp 52255 89
all 52256
imp 52257 89
imp 52258 89
all 52259
imp 52260 89
imp 688 51619
all 52262
all 52263
imp 52264 89
imp 684 52265
imp 52266 89
imp 52267 89
all 52268
imp 52269 89
imp 52270 89
all 52271
imp 52272 89
all 52273
= 963 697
imp 52275 89
all 52276
imp 52277 89
imp 52278 89
imp 694 52279
imp 52280 89
imp 52281 330
imp 688 52282
all 52283
all 52284
imp 52285 89
imp 684 52286
imp 52287 89
imp 52288 89
all 52289
imp 52290 89
imp 52291 89
all 52292
imp 52293 89
all 52294
all 52295
spec 720 762 4973
spec 52296 695 52297
spec 52274 117 52298
spec 52261 17 52299
= 567 5416
imp 52301 89
all 52302
imp 52303 89
imp 52304 34659
all 52305
all 52306
all 52307
all 52308
* 3304 369
s 52310
= 3318 52311
imp 52312 89
all 52313
imp 52314 89
* 1 52311
+ 52316 1023
= 517 52317
imp 52318 89
all 52319
imp 52320 89
imp 52321 89
imp 52315 52322
imp 52323 89
* 3304 117
s 52325
= 1974 52326
imp 52327 89
all 52328
imp 52329 89
* 1 52326
+ 52331 762
= 132 52332
imp 52333 89
all 52334
imp 52335 89
imp 52336 89
imp 52330 52337
imp 52338 89
* 3304 5
s 52340
= 772 52341
imp 52342 89
all 52343
imp 52344 89
* 1 52341
+ 52346 695
= 17 52347
imp 52348 89
all 52349
imp 52350 89
imp 52351 89
imp 52345 52352
imp 52353 89
imp 52354 89
imp 52339 52355
imp 52356 89
imp 52357 89
imp 52324 52358
imp 52359 89
imp 52360 89
imp 52309 52361
imp 52362 89
imp 52363 89
all 52364
imp 52365 89
imp 52366 89
all 52367
imp 52368 89
imp 52369 89
all 52370
imp 52371 89
imp 52372 89
all 52373
imp 52374 89
imp 52375 89
all 52376
imp 52377 89
imp 52378 89
all 52379
imp 52380 89
= 567 16951
imp 52382 89
all 52383
imp 52384 89
imp 19784 1949
imp 52386 89
imp 52387 89
imp 740 52388
imp 52389 89
imp 1614 52390
imp 1599 52391
imp 1584 52392
imp 52385 52393
all 52394
all 52395
all 52396
all 52397
* 3289 369
s 52399
= 3305 52400
imp 52401 89
all 52402
imp 52403 89
* 1 52400
+ 52405 979
= 517 52406
imp 52407 89
all 52408
imp 52409 89
imp 52410 89
imp 52404 52411
imp 52412 89
* 3289 117
s 52414
= 3318 52415
imp 52416 89
all 52417
imp 52418 89
* 1 52415
+ 52420 1023
= 132 52421
imp 52422 89
all 52423
imp 52424 89
imp 52425 89
imp 52419 52426
imp 52427 89
* 3289 5
s 52429
= 1974 52430
imp 52431 89
all 52432
imp 52433 89
* 1 52430
+ 52435 762
= 17 52436
imp 52437 89
all 52438
imp 52439 89
imp 52440 89
imp 52434 52441
imp 52442 89
imp 52443 89
imp 52428 52444
imp 52445 89
imp 52446 89
imp 52413 52447
imp 52448 89
imp 52449 89
imp 52398 52450
imp 52451 89
imp 52452 89
all 52453
imp 52454 89
imp 52455 89
all 52456
imp 52457 89
imp 52458 89
all 52459
imp 52460 89
imp 52461 89
all 52462
imp 52463 89
imp 52464 89
all 52465
imp 52466 89
imp 52467 89
all 52468
imp 52469 89
= 855 38636
imp 52471 89
all 52472
imp 52473 89
+ 38641 517
= 17 52475
imp 52476 89
all 52477
imp 52478 89
imp 52479 89
imp 52474 52480
imp 52481 89
imp 2622 51477
all 52483
all 52484
imp 52485 89
imp 52482 52486
imp 52487 89
imp 52488 89
all 52489
imp 52490 89
imp 52491 89
all 52492
imp 38787 51602
all 52494
all 52495
imp 52496 89
imp 38829 52497
imp 52498 89
imp 52499 89
all 52500
imp 52501 89
imp 52502 89
all 52503
imp 52504 89
spec 52274 369 52298
spec 52505 117 52506
= 567 17114
imp 52508 89
all 52509
imp 52510 89
imp 19929 1949
imp 52512 89
imp 52513 89
imp 740 52514
imp 52515 89
imp 1614 52516
imp 1599 52517
imp 1584 52518
imp 52511 52519
all 52520
all 52521
all 52522
all 52523
* 5066 369
s 52525
= 3367 52526
imp 52527 89
all 52528
imp 52529 89
* 1 52526
+ 52531 986
= 517 52532
imp 52533 89
all 52534
imp 52535 89
imp 52536 89
imp 52530 52537
imp 52538 89
* 5066 117
s 52540
= 3305 52541
imp 52542 89
all 52543
imp 52544 89
* 1 52541
+ 52546 979
= 132 52547
imp 52548 89
all 52549
imp 52550 89
imp 52551 89
imp 52545 52552
imp 52553 89
* 5066 5
s 52555
= 3318 52556
imp 52557 89
all 52558
imp 52559 89
* 1 52556
+ 52561 1023
= 17 52562
imp 52563 89
all 52564
imp 52565 89
imp 52566 89
imp 52560 52567
imp 52568 89
imp 52569 89
imp 52554 52570
imp 52571 89
imp 52572 89
imp 52539 52573
imp 52574 89
imp 52575 89
imp 52524 52576
imp 52577 89
imp 52578 89
all 52579
imp 52580 89
imp 52581 89
all 52582
imp 52583 89
imp 52584 89
all 52585
imp 52586 89
imp 52587 89
all 52588
imp 52589 89
imp 52590 89
all 52591
imp 52592 89
imp 52593 89
all 52594
imp 52595 89
= 567 19798
imp 52597 89
all 52598
imp 52599 89
imp 52600 2613
all 52601
all 52602
all 52603
all 52604
* 1955 369
s 52606
= 5141 52607
imp 52608 89
all 52609
imp 52610 89
* 1 52607
+ 52612 942
= 517 52613
imp 52614 89
all 52615
imp 52616 89
imp 52617 89
imp 52611 52618
imp 52619 89
* 1955 117
s 52621
= 3367 52622
imp 52623 89
all 52624
imp 52625 89
* 1 52622
+ 52627 986
= 132 52628
imp 52629 89
all 52630
imp 52631 89
imp 52632 89
imp 52626 52633
imp 52634 89
* 1955 5
s 52636
= 3305 52637
imp 52638 89
all 52639
imp 52640 89
* 1 52637
+ 52642 979
= 17 52643
imp 52644 89
all 52645
imp 52646 89
imp 52647 89
imp 52641 52648
imp 52649 89
imp 52650 89
imp 52635 52651
imp 52652 89
imp 52653 89
imp 52620 52654
imp 52655 89
imp 52656 89
imp 52605 52657
imp 52658 89
imp 52659 89
all 52660
imp 52661 89
imp 52662 89
all 52663
imp 52664 89
imp 52665 89
all 52666
imp 52667 89
imp 52668 89
all 52669
imp 52670 89
imp 52671 89
all 52672
imp 52673 89
imp 52674 89
all 52675
imp 52676 89
imp 51480 89
imp 2022 52678
imp 52679 89
imp 52680 89
all 52681
imp 52682 89
imp 52683 89
all 52684
= 670 52341
imp 52686 89
all 52687
imp 52688 89
+ 52346 117
= 17 52690
imp 52691 89
all 52692
imp 52693 89
imp 52694 89
imp 52689 52695
imp 52696 89
imp 51605 89
imp 52697 52698
imp 52699 89
imp 52700 89
all 52701
imp 52702 89
imp 52703 89
all 52704
imp 52705 89
spec 52274 524 52298
spec 52706 132 52707
= 567 19943
imp 52709 89
all 52710
imp 52711 89
imp 52712 39607
all 52713
all 52714
all 52715
all 52716
* 5416 369
s 52718
= 5303 52719
imp 52720 89
all 52721
imp 52722 89
* 1 52719
+ 52724 949
= 517 52725
imp 52726 89
all 52727
imp 52728 89
imp 52729 89
imp 52723 52730
imp 52731 89
* 5416 117
s 52733
= 5141 52734
imp 52735 89
all 52736
imp 52737 89
* 1 52734
+ 52739 942
= 132 52740
imp 52741 89
all 52742
imp 52743 89
imp 52744 89
imp 52738 52745
imp 52746 89
* 5416 5
s 52748
= 3367 52749
imp 52750 89
all 52751
imp 52752 89
* 1 52749
+ 52754 986
= 17 52755
imp 52756 89
all 52757
imp 52758 89
imp 52759 89
imp 52753 52760
imp 52761 89
imp 52762 89
imp 52747 52763
imp 52764 89
imp 52765 89
imp 52732 52766
imp 52767 89
imp 52768 89
imp 52717 52769
imp 52770 89
imp 52771 89
all 52772
imp 52773 89
imp 52774 89
all 52775
imp 52776 89
imp 52777 89
all 52778
imp 52779 89
imp 52780 89
all 52781
imp 52782 89
imp 52783 89
all 52784
imp 52785 89
imp 52786 89
all 52787
imp 52788 89
= 567 20077
imp 52790 89
all 52791
imp 52792 89
imp 52793 39729
all 52794
all 52795
all 52796
all 52797
* 16951 369
s 52799
= 5463 52800
imp 52801 89
all 52802
imp 52803 89
* 1 52800
+ 52805 1000
= 517 52806
imp 52807 89
all 52808
imp 52809 89
imp 52810 89
imp 52804 52811
imp 52812 89
* 16951 117
s 52814
= 5303 52815
imp 52816 89
all 52817
imp 52818 89
* 1 52815
+ 52820 949
= 132 52821
imp 52822 89
all 52823
imp 52824 89
imp 52825 89
imp 52819 52826
imp 52827 89
* 16951 5
s 52829
= 5141 52830
imp 52831 89
all 52832
imp 52833 89
* 1 52830
+ 52835 942
= 17 52836
imp 52837 89
all 52838
imp 52839 89
imp 52840 89
imp 52834 52841
imp 52842 89
imp 52843 89
imp 52828 52844
imp 52845 89
imp 52846 89
imp 52813 52847
imp 52848 89
imp 52849 89
imp 52798 52850
imp 52851 89
imp 52852 89
all 52853
imp 52854 89
imp 52855 89
all 52856
imp 52857 89
imp 52858 89
all 52859
imp 52860 89
imp 52861 89
all 52862
imp 52863 89
imp 52864 89
all 52865
imp 52866 89
imp 52867 89
all 52868
imp 52869 89
imp 20476 30178
imp 52871 89
imp 52872 89
imp 740 52873
imp 52874 89
imp 1614 52875
imp 1599 52876
imp 40461 52877
imp 52712 52878
all 52879
all 52880
all 52881
all 52882
= 979 52725
imp 52884 89
all 52885
imp 52886 89
imp 52887 89
imp 52723 52888
imp 52889 89
imp 52890 52766
imp 52891 89
imp 52892 89
imp 52883 52893
imp 52894 89
imp 52895 89
all 52896
imp 52897 89
imp 52898 89
all 52899
imp 52900 89
imp 52901 89
all 52902
imp 52903 89
imp 52904 89
all 52905
imp 52906 89
imp 52907 89
all 52908
imp 52909 89
spec 52868 369 4973
imp 2171 30017
imp 52912 89
imp 52913 89
imp 740 52914
imp 52915 89
imp 1614 52916
imp 1599 52917
imp 1633 52918
imp 52600 52919
all 52920
all 52921
all 52922
all 52923
* 1955 762
s 52925
= 5141 52926
imp 52927 89
all 52928
imp 52929 89
* 1 52926
+ 52931 942
= 1023 52932
imp 52933 89
all 52934
imp 52935 89
imp 52936 89
imp 52930 52937
imp 52938 89
imp 52939 52654
imp 52940 89
imp 52941 89
imp 52924 52942
imp 52943 89
imp 52944 89
all 52945
imp 52946 89
imp 52947 89
all 52948
imp 52949 89
imp 52950 89
all 52951
imp 52952 89
imp 52953 89
all 52954
imp 52955 89
spec 52908 132 4973
imp 19929 29892
imp 52958 89
imp 52959 89
imp 740 52960
imp 52961 89
imp 1614 52962
imp 40596 52963
imp 24732 52964
imp 52511 52965
all 52966
all 52967
all 52968
all 52969
* 5066 695
s 52971
= 3367 52972
imp 52973 89
all 52974
imp 52975 89
* 1 52972
+ 52977 986
= 762 52978
imp 52979 89
all 52980
imp 52981 89
imp 52982 89
imp 52976 52983
imp 52984 89
= 524 52547
imp 52986 89
all 52987
imp 52988 89
imp 52989 89
imp 52545 52990
imp 52991 89
imp 52992 52570
imp 52993 89
imp 52994 89
imp 52985 52995
imp 52996 89
imp 52997 89
imp 52970 52998
imp 52999 89
imp 53000 89
all 53001
imp 53002 89
imp 53003 89
all 53004
imp 53005 89
imp 53006 89
all 53007
imp 53008 89
spec 52954 117 4973
imp 19784 29727
imp 53011 89
imp 53012 89
imp 740 53013
imp 53014 89
imp 1614 53015
imp 2500 53016
imp 2488 53017
imp 52385 53018
all 53019
all 53020
all 53021
all 53022
* 3289 524
s 53024
= 3305 53025
imp 53026 89
all 53027
imp 53028 89
* 1 53025
+ 53030 979
= 695 53031
imp 53032 89
all 53033
imp 53034 89
imp 53035 89
imp 53029 53036
imp 53037 89
= 3318 52400
imp 53039 89
all 53040
imp 53041 89
+ 52405 1023
= 517 53043
imp 53044 89
all 53045
imp 53046 89
imp 53047 89
imp 53042 53048
imp 53049 89
imp 53050 52444
imp 53051 89
imp 53052 89
imp 53038 53053
imp 53054 89
imp 53055 89
imp 53023 53056
imp 53057 89
imp 53058 89
all 53059
imp 53060 89
imp 53061 89
all 53062
imp 53063 89
spec 53007 17 4973
imp 19641 29598
imp 53066 89
imp 53067 89
imp 740 53068
imp 53069 89
imp 40755 53070
imp 17195 53071
imp 17183 53072
imp 52304 53073
all 53074
all 53075
all 53076
all 53077
* 3304 517
s 53079
= 3318 53080
imp 53081 89
all 53082
imp 53083 89
* 1 53080
+ 53085 1023
= 524 53086
imp 53087 89
all 53088
imp 53089 89
imp 53090 89
imp 53084 53091
imp 53092 89
* 3304 132
s 53094
= 1974 53095
imp 53096 89
all 53097
imp 53098 89
* 1 53095
+ 53100 762
= 369 53101
imp 53102 89
all 53103
imp 53104 89
imp 53105 89
imp 53099 53106
imp 53107 89
= 117 52347
imp 53109 89
all 53110
imp 53111 89
imp 53112 89
imp 52345 53113
imp 53114 89
imp 53115 89
imp 53108 53116
imp 53117 89
imp 53118 89
imp 53093 53119
imp 53120 89
imp 53121 89
imp 53078 53122
imp 53123 89
imp 53124 89
all 53125
imp 53126 89
spec 53062 5 4973
spec 53125 1 4973
imp 1016 2406
imp 31270 53130
all 53131
all 53132
imp 978 704
imp 31270 53134
all 53135
all 53136
imp 16568 18855
= 517 1007
imp 17958 53139
imp 16560 53140
imp 17958 8337
imp 45596 53142
imp 17958 16558
imp 45601 53144
= 762 198
= 5303 792
imp 53147 89
all 53148
imp 53149 89
+ 798 949
= 797 53151
imp 53152 89
all 53153
imp 53154 89
imp 53155 89
imp 53150 53156
imp 53157 89
= 3367 1092
imp 53159 89
all 53160
imp 53161 89
+ 1097 986
= 963 53163
imp 53164 89
all 53165
imp 53166 89
imp 53167 89
imp 53162 53168
imp 53169 89
imp 53170 89
imp 1454 53171
imp 53172 89
imp 53173 89
imp 1442 53174
imp 53175 89
imp 53176 89
imp 1430 53177
imp 53178 89
imp 53179 89
imp 1418 53180
imp 53181 89
imp 53182 89
imp 53158 53183
imp 53184 89
imp 53185 89
imp 48780 53186
imp 53187 89
imp 53188 89
imp 40232 53189
imp 53190 89
imp 53191 89
all 53192
imp 53193 89
imp 53194 89
all 53195
imp 53196 89
imp 53197 89
all 53198
imp 53199 89
imp 53146 53200
imp 45603 53201
all 53202
all 53203
imp 53204 89
imp 53145 53205
imp 53206 89
imp 53207 89
imp 53143 53208
imp 53209 89
imp 53210 89
imp 53141 53211
imp 53212 89
imp 53213 89
imp 53138 53214
imp 53215 89
imp 24577 1386
all 53217
all 53218
all 53219
all 53220
imp 19641 24707
imp 53222 89
imp 53223 89
imp 740 53224
imp 53225 89
imp 24618 53226
imp 24606 53227
imp 21108 53228
imp 24594 53229
all 53230
all 53231
all 53232
all 53233
= 1 771
imp 18859 53235
= 762 51
imp 16568 5050
imp 53237 53238
= 762 747
imp 16568 196
imp 53240 53241
= 752 1023
imp 53243 89
all 53244
imp 53245 89
imp 16568 757
imp 53246 53247
= 979 6
= 1023 198
= 7 1007
imp 53251 89
all 53252
imp 53253 89
= 5463 2372
imp 53255 89
all 53256
imp 53257 89
+ 2377 1000
= 773 53259
imp 53260 89
all 53261
imp 53262 89
imp 53263 89
imp 53258 53264
imp 53265 89
imp 53266 21827
imp 53267 89
imp 53268 89
imp 53254 53269
imp 53270 89
imp 53271 89
imp 40350 53272
imp 53273 89
imp 53274 89
all 53275
imp 53276 89
imp 53277 89
all 53278
imp 53279 89
imp 53280 89
all 53281
imp 53282 89
imp 53250 53283
imp 53249 53284
all 53285
all 53286
imp 53287 89
imp 53248 53288
imp 53289 89
imp 53290 89
imp 53242 53291
imp 53292 89
imp 53293 89
imp 53239 53294
imp 53295 89
imp 53296 89
imp 53236 53297
imp 53298 89
imp 25623 3928
imp 39928 53300
all 53301
all 53302
imp 24952 533
imp 39928 53304
all 53305
all 53306
imp 24985 3939
imp 39928 53308
all 53309
all 53310
* 3304 17
s 53312
= 7 53313
imp 53314 89
all 53315
imp 53316 89
* 1 53313
+ 53318 5
= 117 53319
imp 53320 89
all 53321
imp 53322 89
imp 53323 89
imp 53317 53324
imp 53325 89
imp 19641 17311
imp 53327 89
imp 53328 89
imp 740 53329
imp 53330 89
imp 16256 53331
imp 17195 53332
imp 17183 53333
imp 52304 53334
all 53335
all 53336
all 53337
all 53338
imp 53326 53339
imp 53108 53340
imp 53093 53341
imp 53311 53342
imp 53307 53343
imp 53303 53344
imp 53299 53345
imp 53234 53346
= 567 1007
imp 53348 89
all 53349
imp 53350 89
imp 19784 25210
imp 53352 89
imp 53353 89
imp 740 53354
imp 53355 89
imp 25097 53356
imp 25085 53357
imp 25073 53358
imp 53351 53359
all 53360
all 53361
all 53362
all 53363
imp 19010 739
= 1023 51
imp 53366 745
= 1023 747
imp 53368 749
= 752 979
imp 53370 89
all 53371
imp 53372 89
imp 53373 758
= 986 6
= 174 963
imp 53376 89
all 53377
imp 53378 89
= 7 963
imp 53380 89
all 53381
imp 53382 89
= 19572 775
imp 53384 89
all 53385
imp 53386 89
+ 781 1007
= 780 53388
imp 53389 89
all 53390
imp 53391 89
imp 53392 89
imp 53387 53393
imp 53394 89
imp 53395 883
imp 53396 89
imp 53397 89
imp 53383 53398
imp 53399 89
imp 53400 89
imp 53379 53401
imp 53402 89
imp 53403 89
all 53404
imp 53405 89
imp 53406 89
all 53407
imp 53408 89
imp 53409 89
all 53410
imp 53411 89
imp 761 53412
imp 53375 53413
all 53414
all 53415
imp 53416 89
imp 53374 53417
imp 53418 89
imp 53419 89
imp 53369 53420
imp 53421 89
imp 53422 89
imp 53367 53423
imp 53424 89
imp 53425 89
imp 53365 53426
imp 53427 89
imp 939 1546
imp 40054 53429
all 53430
all 53431
imp 40054 53134
all 53433
all 53434
imp 40054 53130
all 53436
all 53437
= 174 52400
imp 53439 89
all 53440
imp 53441 89
+ 52405 17
= 517 53443
imp 53444 89
all 53445
imp 53446 89
imp 53447 89
imp 53442 53448
imp 53449 89
= 7 52415
imp 53451 89
all 53452
imp 53453 89
+ 52420 5
= 132 53455
imp 53456 89
all 53457
imp 53458 89
imp 53459 89
imp 53454 53460
imp 53461 89
imp 52385 19792
all 53463
all 53464
all 53465
all 53466
imp 53462 53467
imp 53450 53468
imp 53038 53469
imp 53438 53470
imp 53435 53471
imp 53432 53472
imp 53428 53473
imp 53364 53474
all 53475
= 567 963
imp 53477 89
all 53478
imp 53479 89
imp 19929 25482
imp 53481 89
imp 53482 89
imp 740 53483
imp 53484 89
imp 25363 53485
imp 25351 53486
imp 25339 53487
imp 53480 53488
all 53489
all 53490
all 53491
all 53492
= 7 743
imp 53494 89
all 53495
imp 53496 89
imp 53497 40939
imp 53498 89
imp 53499 89
imp 24455 53500
imp 53501 89
imp 53502 89
all 53503
imp 53504 89
imp 53505 89
all 53506
imp 53507 89
imp 53508 89
all 53509
imp 53510 89
imp 761 53511
imp 760 53512
all 53513
all 53514
imp 53515 89
imp 759 53516
imp 53517 89
imp 53518 89
imp 750 53519
imp 53520 89
imp 53521 89
imp 5402 53522
imp 53523 89
imp 53524 89
imp 740 53525
imp 53526 89
imp 24936 15707
imp 40232 53528
all 53529
all 53530
imp 40232 53300
all 53532
all 53533
imp 40232 53304
all 53535
all 53536
= 670 52972
imp 53538 89
all 53539
imp 53540 89
+ 52977 117
= 762 53542
imp 53543 89
all 53544
imp 53545 89
imp 53546 89
imp 53541 53547
imp 53548 89
* 5066 517
s 53550
= 174 53551
imp 53552 89
all 53553
imp 53554 89
* 1 53551
+ 53556 17
= 524 53557
imp 53558 89
all 53559
imp 53560 89
imp 53561 89
imp 53555 53562
imp 53563 89
* 5066 132
s 53565
= 7 53566
imp 53567 89
all 53568
imp 53569 89
* 1 53566
+ 53571 5
= 369 53572
imp 53573 89
all 53574
imp 53575 89
imp 53576 89
imp 53570 53577
imp 53578 89
imp 19929 24857
imp 53580 89
imp 53581 89
imp 740 53582
imp 53583 89
imp 16204 53584
imp 24744 53585
imp 24732 53586
imp 52511 53587
all 53588
all 53589
all 53590
all 53591
imp 53579 53592
imp 53564 53593
imp 53549 53594
imp 53537 53595
imp 53534 53596
imp 53531 53597
imp 53527 53598
imp 53493 53599
all 53600
all 53601
imp 1209 2308
all 53603
all 53604
all 53605
all 53606
imp 2385 1527
imp 688 53608
all 53609
all 53610
imp 688 53429
all 53612
all 53613
imp 688 53134
all 53615
all 53616
imp 2171 1773
imp 53618 89
imp 53619 89
imp 740 53620
imp 53621 89
imp 1660 53622
imp 1648 53623
imp 1633 53624
imp 1618 53625
all 53626
all 53627
all 53628
all 53629
imp 1614 53630
imp 1599 53631
imp 1584 53632
imp 53617 53633
imp 53614 53634
imp 53611 53635
imp 1383 53636
imp 53607 53637
all 53638
all 53639
all 53640
imp 1209 40882
all 53642
all 53643
all 53644
all 53645
imp 24920 15752
imp 688 53647
all 53648
all 53649
imp 688 53528
all 53651
all 53652
imp 25623 15339
imp 688 53654
all 53655
all 53656
imp 20476 29530
imp 53658 89
imp 53659 89
imp 740 53660
imp 53661 89
imp 29475 53662
imp 22056 53663
imp 22044 53664
imp 1618 53665
all 53666
all 53667
all 53668
all 53669
imp 40755 53670
imp 17195 53671
imp 17183 53672
imp 53657 53673
imp 53653 53674
imp 53650 53675
imp 53226 53676
imp 53646 53677
all 53678
all 53679
all 53680
all 53681
imp 1209 41040
all 53683
all 53684
all 53685
all 53686
imp 24467 1565
imp 688 53688
all 53689
all 53690
imp 688 2390
all 53692
all 53693
imp 20621 29674
imp 53695 89
imp 53696 89
imp 740 53697
imp 53698 89
imp 1660 53699
imp 21951 53700
imp 21939 53701
imp 1618 53702
all 53703
all 53704
all 53705
all 53706
imp 1614 53707
imp 2500 53708
imp 2488 53709
imp 53694 53710
imp 53611 53711
imp 53691 53712
imp 53356 53713
imp 53687 53714
all 53715
all 53716
all 53717
all 53718
all 53719
imp 1209 41101
all 53721
all 53722
all 53723
all 53724
imp 24904 24985
imp 688 53726
all 53727
all 53728
= 942 1539
imp 53730 89
all 53731
imp 53732 89
imp 53733 89
imp 1537 53734
imp 53735 89
imp 24920 53736
imp 688 53737
all 53738
all 53739
imp 24936 704
imp 688 53741
all 53742
all 53743
imp 20766 29825
imp 53745 89
imp 53746 89
imp 740 53747
imp 53748 89
imp 1660 53749
imp 29771 53750
imp 21706 53751
imp 1618 53752
all 53753
all 53754
all 53755
all 53756
imp 1614 53757
imp 40596 53758
imp 24732 53759
imp 53744 53760
imp 53740 53761
imp 53729 53762
imp 53485 53763
imp 53725 53764
all 53765
all 53766
all 53767
all 53768
all 53769
all 53770
imp 1209 41216
all 53772
all 53773
all 53774
all 53775
imp 25261 1016
imp 688 53777
all 53778
all 53779
imp 688 40695
all 53781
all 53782
imp 688 2623
all 53784
all 53785
imp 23989 29967
imp 53787 89
imp 53788 89
imp 740 53789
imp 53790 89
imp 1660 53791
imp 1648 53792
imp 2329 53793
imp 1618 53794
all 53795
all 53796
all 53797
all 53798
imp 1614 53799
imp 1599 53800
imp 1633 53801
imp 53786 53802
imp 53783 53803
imp 53780 53804
imp 2305 53805
imp 53776 53806
all 53807
all 53808
all 53809
all 53810
all 53811
all 53812
all 53813
imp 1209 41372
all 53815
all 53816
all 53817
all 53818
= 963 1520
imp 53820 89
all 53821
imp 53822 89
imp 53823 89
imp 1518 53824
imp 53825 89
imp 25599 53826
imp 688 53827
all 53828
all 53829
imp 24904 1546
imp 688 53831
all 53832
all 53833
imp 688 39613
all 53835
all 53836
imp 24067 30114
imp 53838 89
imp 53839 89
imp 740 53840
imp 53841 89
imp 1660 53842
imp 1648 53843
imp 30063 53844
imp 1618 53845
all 53846
all 53847
all 53848
all 53849
imp 1614 53850
imp 1599 53851
imp 40461 53852
imp 53837 53853
imp 53834 53854
imp 53830 53855
imp 40879 53856
imp 53819 53857
all 53858
all 53859
all 53860
all 53861
all 53862
all 53863
all 53864
all 53865
imp 1209 41552
all 53867
all 53868
all 53869
all 53870
imp 25777 1527
imp 688 53872
all 53873
all 53874
imp 688 30988
all 53876
all 53877
imp 688 24468
all 53879
all 53880
imp 24159 1773
imp 53882 89
imp 53883 89
imp 740 53884
imp 53885 89
imp 1660 53886
imp 1648 53887
imp 1633 53888
imp 1618 53889
all 53890
all 53891
all 53892
all 53893
imp 1614 53894
imp 1599 53895
imp 1584 53896
imp 53881 53897
imp 53878 53898
imp 53875 53899
imp 41037 53900
imp 53871 53901
all 53902
all 53903
all 53904
all 53905
all 53906
all 53907
all 53908
all 53909
all 53910
= 2196 1247
imp 53912 89
all 53913
imp 53914 89
imp 53915 89
imp 1245 53916
imp 53917 89
= 24341 1291
imp 53919 89
all 53920
imp 53921 89
imp 53922 89
imp 1290 53923
imp 53924 89
= 24341 1330
imp 53926 89
all 53927
imp 53928 89
imp 53929 89
imp 1329 53930
imp 53931 89
imp 53932 89
imp 41693 53933
imp 53934 89
imp 53935 89
imp 27609 53936
imp 53937 89
imp 53938 89
imp 53925 53939
imp 53940 89
imp 53941 89
imp 41669 53942
imp 53943 89
imp 53944 89
imp 27587 53945
imp 53946 89
imp 53947 89
imp 770 53948
imp 53949 89
imp 53950 89
imp 766 53951
imp 53952 89
imp 53953 89
all 53954
imp 53955 89
imp 53956 89
all 53957
imp 53958 89
imp 53959 89
all 53960
imp 53961 89
imp 761 53962
imp 760 53963
all 53964
all 53965
imp 53966 89
imp 759 53967
imp 53968 89
imp 53969 89
imp 750 53970
imp 53971 89
imp 53972 89
imp 24251 53973
imp 53974 89
imp 53975 89
imp 740 53976
imp 53977 89
imp 53918 53978
imp 41645 53979
imp 27565 53980
imp 1209 53981
all 53982
all 53983
all 53984
all 53985
= 2172 1423
imp 53987 89
all 53988
imp 53989 89
imp 53990 89
imp 1422 53991
imp 53992 89
= 2172 1459
imp 53994 89
all 53995
imp 53996 89
imp 53997 89
imp 1458 53998
imp 53999 89
imp 54000 89
imp 26589 54001
imp 54002 89
imp 54003 89
imp 26577 54004
imp 54005 89
imp 54006 89
imp 53993 54007
imp 54008 89
imp 54009 89
imp 26550 54010
imp 54011 89
imp 54012 89
imp 26538 54013
imp 54014 89
imp 54015 89
imp 770 54016
imp 54017 89
imp 54018 89
imp 766 54019
imp 54020 89
imp 54021 89
all 54022
imp 54023 89
imp 54024 89
all 54025
imp 54026 89
imp 54027 89
all 54028
imp 54029 89
imp 761 54030
imp 760 54031
all 54032
all 54033
imp 54034 89
imp 759 54035
imp 54036 89
imp 54037 89
imp 750 54038
imp 54039 89
imp 54040 89
imp 20766 54041
imp 54042 89
imp 54043 89
imp 740 54044
imp 54045 89
imp 26111 1527
imp 688 54047
all 54048
all 54049
imp 25599 1546
imp 688 54051
all 54052
all 54053
imp 42842 704
imp 688 54055
all 54056
all 54057
imp 24251 1773
imp 54059 89
imp 54060 89
imp 740 54061
imp 54062 89
imp 1660 54063
imp 1648 54064
imp 1633 54065
imp 1618 54066
all 54067
all 54068
all 54069
all 54070
imp 1614 54071
imp 1599 54072
imp 1584 54073
imp 54058 54074
imp 54054 54075
imp 54050 54076
imp 54046 54077
imp 53986 54078
all 54079
all 54080
all 54081
all 54082
all 54083
all 54084
all 54085
all 54086
all 54087
all 54088
imp 41895 1338
imp 54090 89
imp 54091 89
imp 27809 54092
imp 54093 89
imp 54094 89
imp 1298 54095
imp 54096 89
imp 54097 89
imp 41871 54098
imp 54099 89
imp 54100 89
imp 27794 54101
imp 54102 89
imp 54103 89
imp 770 54104
imp 54105 89
imp 54106 89
imp 766 54107
imp 54108 89
imp 54109 89
all 54110
imp 54111 89
imp 54112 89
all 54113
imp 54114 89
imp 54115 89
all 54116
imp 54117 89
imp 761 54118
imp 760 54119
all 54120
all 54121
imp 54122 89
imp 759 54123
imp 54124 89
imp 54125 89
imp 750 54126
imp 54127 89
imp 54128 89
imp 24344 54129
imp 54130 89
imp 54131 89
imp 740 54132
imp 54133 89
imp 1254 54134
imp 41847 54135
imp 27779 54136
imp 1209 54137
all 54138
all 54139
all 54140
all 54141
imp 26923 1467
imp 54143 89
imp 54144 89
imp 26911 54145
imp 54146 89
imp 54147 89
imp 1430 54148
imp 54149 89
imp 54150 89
imp 26884 54151
imp 54152 89
imp 54153 89
imp 26872 54154
imp 54155 89
imp 54156 89
imp 770 54157
imp 54158 89
imp 54159 89
imp 766 54160
imp 54161 89
imp 54162 89
all 54163
imp 54164 89
imp 54165 89
all 54166
imp 54167 89
imp 54168 89
all 54169
imp 54170 89
imp 761 54171
imp 760 54172
all 54173
all 54174
imp 54175 89
imp 759 54176
imp 54177 89
imp 54178 89
imp 750 54179
imp 54180 89
imp 54181 89
imp 23989 54182
imp 54183 89
imp 54184 89
imp 740 54185
imp 54186 89
imp 26429 1527
imp 688 54188
all 54189
all 54190
imp 25777 1546
imp 688 54192
all 54193
all 54194
imp 24344 1773
imp 54196 89
imp 54197 89
imp 740 54198
imp 54199 89
imp 1660 54200
imp 1648 54201
imp 1633 54202
imp 1618 54203
all 54204
all 54205
all 54206
all 54207
imp 1614 54208
imp 1599 54209
imp 1584 54210
imp 1569 54211
imp 54195 54212
imp 54191 54213
imp 54187 54214
imp 54142 54215
all 54216
all 54217
all 54218
all 54219
all 54220
all 54221
all 54222
all 54223
all 54224
all 54225
all 54226
= 24248 1232
imp 54228 89
all 54229
imp 54230 89
imp 54231 89
imp 1230 54232
imp 54233 89
= 26401 1279
imp 54235 89
all 54236
imp 54237 89
imp 54238 89
imp 1278 54239
imp 54240 89
= 26401 1318
imp 54242 89
all 54243
imp 54244 89
imp 54245 89
imp 1317 54246
imp 54247 89
imp 54248 1338
imp 54249 89
imp 54250 89
imp 42109 54251
imp 54252 89
imp 54253 89
imp 1298 54254
imp 54255 89
imp 54256 89
imp 54241 54257
imp 54258 89
imp 54259 89
imp 42070 54260
imp 54261 89
imp 54262 89
imp 770 54263
imp 54264 89
imp 54265 89
imp 766 54266
imp 54267 89
imp 54268 89
all 54269
imp 54270 89
imp 54271 89
all 54272
imp 54273 89
imp 54274 89
all 54275
imp 54276 89
imp 761 54277
imp 760 54278
all 54279
all 54280
imp 54281 89
imp 759 54282
imp 54283 89
imp 54284 89
imp 750 54285
imp 54286 89
imp 54287 89
imp 25574 54288
imp 54289 89
imp 54290 89
imp 740 54291
imp 54292 89
imp 1254 54293
imp 54234 54294
imp 42031 54295
imp 1209 54296
all 54297
all 54298
all 54299
all 54300
= 24341 1411
imp 54302 89
all 54303
imp 54304 89
imp 54305 89
imp 1410 54306
imp 54307 89
= 24341 1447
imp 54309 89
all 54310
imp 54311 89
imp 54312 89
imp 1446 54313
imp 54314 89
imp 54315 1467
imp 54316 89
imp 54317 89
imp 27156 54318
imp 54319 89
imp 54320 89
imp 1430 54321
imp 54322 89
imp 54323 89
imp 54308 54324
imp 54325 89
imp 54326 89
imp 27122 54327
imp 54328 89
imp 54329 89
imp 770 54330
imp 54331 89
imp 54332 89
imp 766 54333
imp 54334 89
imp 54335 89
all 54336
imp 54337 89
imp 54338 89
all 54339
imp 54340 89
imp 54341 89
all 54342
imp 54343 89
imp 761 54344
imp 760 54345
all 54346
all 54347
imp 54348 89
imp 759 54349
imp 54350 89
imp 54351 89
imp 750 54352
imp 54353 89
imp 54354 89
imp 24067 54355
imp 54356 89
imp 54357 89
imp 740 54358
imp 54359 89
imp 26755 1527
imp 688 54361
all 54362
all 54363
imp 43387 1546
imp 688 54365
all 54366
all 54367
imp 25574 1773
imp 54369 89
imp 54370 89
imp 740 54371
imp 54372 89
imp 1660 54373
imp 1648 54374
imp 1633 54375
imp 1618 54376
all 54377
all 54378
all 54379
all 54380
imp 1614 54381
imp 1599 54382
imp 1584 54383
imp 1569 54384
imp 54368 54385
imp 54364 54386
imp 54360 54387
imp 54301 54388
all 54389
all 54390
all 54391
all 54392
all 54393
all 54394
all 54395
all 54396
all 54397
all 54398
all 54399
all 54400
imp 42405 1341
imp 54402 89
imp 54403 89
imp 1298 54404
imp 54405 89
imp 54406 89
imp 1286 54407
imp 54408 89
imp 54409 89
imp 42366 54410
imp 54411 89
imp 54412 89
imp 770 54413
imp 54414 89
imp 54415 89
imp 766 54416
imp 54417 89
imp 54418 89
all 54419
imp 54420 89
imp 54421 89
all 54422
imp 54423 89
imp 54424 89
all 54425
imp 54426 89
imp 761 54427
imp 760 54428
all 54429
all 54430
imp 54431 89
imp 759 54432
imp 54433 89
imp 54434 89
imp 750 54435
imp 54436 89
imp 54437 89
imp 25752 54438
imp 54439 89
imp 54440 89
imp 740 54441
imp 54442 89
imp 1254 54443
imp 1239 54444
imp 42327 54445
imp 1209 54446
all 54447
all 54448
all 54449
all 54450
imp 27398 1470
imp 54452 89
imp 54453 89
imp 1430 54454
imp 54455 89
imp 54456 89
imp 1418 54457
imp 54458 89
imp 54459 89
imp 27371 54460
imp 54461 89
imp 54462 89
imp 770 54463
imp 54464 89
imp 54465 89
imp 766 54466
imp 54467 89
imp 54468 89
all 54469
imp 54470 89
imp 54471 89
all 54472
imp 54473 89
imp 54474 89
all 54475
imp 54476 89
imp 761 54477
imp 760 54478
all 54479
all 54480
imp 54481 89
imp 759 54482
imp 54483 89
imp 54484 89
imp 750 54485
imp 54486 89
imp 54487 89
imp 24159 54488
imp 54489 89
imp 54490 89
imp 740 54491
imp 54492 89
imp 27023 1527
imp 688 54494
all 54495
all 54496
imp 1618 29432
all 54498
all 54499
all 54500
all 54501
imp 1614 54502
imp 1599 54503
imp 1584 54504
imp 1569 54505
imp 1550 54506
imp 54497 54507
imp 54493 54508
imp 54451 54509
all 54510
all 54511
all 54512
all 54513
all 54514
all 54515
all 54516
all 54517
all 54518
all 54519
all 54520
all 54521
all 54522
= 26083 1217
imp 54524 89
all 54525
imp 54526 89
imp 54527 89
imp 1215 54528
imp 54529 89
= 27477 1267
imp 54531 89
all 54532
imp 54533 89
imp 54534 89
imp 1264 54535
imp 54536 89
= 27477 1306
imp 54538 89
all 54539
imp 54540 89
imp 54541 89
imp 1304 54542
imp 54543 89
imp 54544 1341
imp 54545 89
imp 54546 89
imp 1298 54547
imp 54548 89
imp 54549 89
imp 1286 54550
imp 54551 89
imp 54552 89
imp 54537 54553
imp 54554 89
imp 54555 89
imp 770 54556
imp 54557 89
imp 54558 89
imp 766 54559
imp 54560 89
imp 54561 89
all 54562
imp 54563 89
imp 54564 89
all 54565
imp 54566 89
imp 54567 89
all 54568
imp 54569 89
imp 761 54570
imp 760 54571
all 54572
all 54573
imp 54574 89
imp 759 54575
imp 54576 89
imp 54577 89
imp 750 54578
imp 54579 89
imp 54580 89
imp 26086 54581
imp 54582 89
imp 54583 89
imp 740 54584
imp 54585 89
imp 1254 54586
imp 1239 54587
imp 54530 54588
imp 1209 54589
all 54590
all 54591
all 54592
all 54593
= 26401 1399
imp 54595 89
all 54596
imp 54597 89
imp 54598 89
imp 1398 54599
imp 54600 89
= 26401 1435
imp 54602 89
all 54603
imp 54604 89
imp 54605 89
imp 1434 54606
imp 54607 89
imp 54608 1470
imp 54609 89
imp 54610 89
imp 1430 54611
imp 54612 89
imp 54613 89
imp 1418 54614
imp 54615 89
imp 54616 89
imp 54601 54617
imp 54618 89
imp 54619 89
imp 770 54620
imp 54621 89
imp 54622 89
imp 766 54623
imp 54624 89
imp 54625 89
all 54626
imp 54627 89
imp 54628 89
all 54629
imp 54630 89
imp 54631 89
all 54632
imp 54633 89
imp 761 54634
imp 760 54635
all 54636
all 54637
imp 54638 89
imp 759 54639
imp 54640 89
imp 54641 89
imp 750 54642
imp 54643 89
imp 54644 89
imp 24251 54645
imp 54646 89
imp 54647 89
imp 740 54648
imp 54649 89
imp 43823 1527
imp 688 54651
all 54652
all 54653
imp 26086 1773
imp 54655 89
imp 54656 89
imp 740 54657
imp 54658 89
imp 1660 54659
imp 1648 54660
imp 1633 54661
imp 1618 54662
all 54663
all 54664
all 54665
all 54666
imp 1614 54667
imp 1599 54668
imp 1584 54669
imp 1569 54670
imp 1550 54671
imp 54654 54672
imp 54650 54673
imp 54594 54674
all 54675
all 54676
all 54677
all 54678
all 54679
all 54680
all 54681
all 54682
all 54683
all 54684
all 54685
all 54686
all 54687
all 54688
imp 26404 1378
imp 54690 89
imp 54691 89
imp 740 54692
imp 54693 89
imp 1254 54694
imp 1239 54695
imp 1224 54696
imp 1209 54697
all 54698
all 54699
all 54700
all 54701
imp 24344 1507
imp 54703 89
imp 54704 89
imp 740 54705
imp 54706 89
imp 26404 1773
imp 54708 89
imp 54709 89
imp 740 54710
imp 54711 89
imp 1660 54712
imp 1648 54713
imp 1633 54714
imp 1618 54715
all 54716
all 54717
all 54718
all 54719
imp 1614 54720
imp 1599 54721
imp 1584 54722
imp 1569 54723
imp 1550 54724
imp 1531 54725
imp 54707 54726
imp 54702 54727
all 54728
all 54729
all 54730
all 54731
all 54732
all 54733
all 54734
all 54735
all 54736
all 54737
all 54738
all 54739
all 54740
all 54741
all 54742
spec 1810 1007 4973
spec 54743 1000 54744
spec 54689 949 54745
spec 54523 942 54746
spec 54401 986 54747
spec 54227 979 54748
spec 54089 1023 54749
spec 53911 369 54750
spec 53866 132 54751
spec 53814 117 54752
spec 53771 17 54753
spec 53720 5 54754
spec 53682 1 54755
spec 53641 762 54756
spec 53602 695 54757
spec 53476 524 54758
spec 53347 517 54759
mp 53221 54760 4973
mp 53216 54761 4973
mp 53137 54762 4973
mp 53133 54763 4973
mp 51480 54764 4973
mp 1990 54765 4973
mp 2005 54766 4973
mp 2022 54767 4973
mp 1972 4973 54768
mp 1990 4973 4973
mp 2005 4973 4973
mp 2022 54771 4973
intro 54772
mp 2025 54770 54773
intro 54774
mp 2028 54769 54775
intro 54776
mp 2031 53129 54777
intro 54778
mp 53127 53128 54779
intro 54780
mp 53064 53065 54781
intro 54782
mp 53009 53010 54783
intro 54784
mp 52956 52957 54785
intro 54786
mp 52910 52911 54787
intro 54788
intro 54789
mp 51480 4973 4973
intro 54791
intro 54792
mp 52679 4973 54793
intro 54794
dne 54795
mp 51480 54790 54796
intro 54797
mp 2022 4973 4973
intro 54799
intro 54800
mp 52679 4973 54801
intro 54802
dne 54803
mp 2022 54798 54804
intro 54805
mp 52680 54806 4973
mp 52870 4973 54807
intro 54808
gen 54809
mp 52682 4973 54810
intro 54811
dne 54812
mp 52789 4973 54813
intro 54814
gen 54815
mp 52685 52708 54816
intro 54817
dne 54818
intro 54819
mp 52485 4973 4973
intro 54821
intro 54822
mp 52487 4973 54823
intro 54824
dne 54825
mp 52485 54820 54826
intro 54827
mp 52482 4973 4973
intro 54829
intro 54830
mp 52487 4973 54831
intro 54832
dne 54833
mp 52482 54828 54834
intro 54835
mp 52488 54836 4973
mp 52677 4973 54837
intro 54838
gen 54839
mp 52490 4973 54840
intro 54841
dne 54842
mp 52596 4973 54843
intro 54844
gen 54845
mp 52493 52507 54846
intro 54847
dne 54848
intro 54849
mp 52241 4973 4973
intro 54851
intro 54852
mp 52243 4973 54853
intro 54854
dne 54855
mp 52241 54850 54856
intro 54857
mp 52238 4973 4973
intro 54859
intro 54860
mp 52243 4973 54861
intro 54862
dne 54863
mp 52238 54858 54864
intro 54865
mp 52244 54866 4973
mp 52470 4973 54867
intro 54868
gen 54869
mp 52246 4973 54870
intro 54871
dne 54872
mp 52381 4973 54873
intro 54874
gen 54875
mp 52249 52300 54876
intro 54877
dne 54878
intro 54879
intro 54880
gen 54881
gen 54882
gen 54883
gen 54884
gen 54885
gen 54886
gen 54887
gen 54888
gen 54889
gen 54890
gen 54891
mp 2062 52226 54892
intro 54893
= 117 524
imp 54895 89
imp 2385 48595
imp 2622 54897
all 54898
all 54899
imp 939 48164
imp 2622 54901
all 54902
all 54903
imp 978 48183
imp 2622 54905
all 54906
all 54907
imp 47777 89
all 54909
imp 2385 89
all 54911
imp 54912 89
= 780 323
imp 54914 89
all 54915
imp 54916 89
imp 54917 89
imp 312 54918
imp 54919 89
imp 54920 89
all 54921
imp 54922 89
all 54923
spec 340 813 4973
spec 54924 743 54925
spec 54913 117 54926
= 5 797
imp 738 54928
imp 16555 54929
= 1974 926
imp 54931 89
all 54932
imp 54933 89
+ 931 762
= 790 54935
imp 54936 89
all 54937
imp 54938 89
imp 54939 89
imp 54934 54940
imp 54941 89
= 2007 17233
imp 54943 89
all 54944
imp 54945 89
+ 17238 524
= 1007 54947
imp 54948 89
all 54949
imp 54950 89
imp 54951 89
imp 54946 54952
imp 54953 89
imp 54954 89
imp 22128 54955
imp 54956 89
imp 54957 89
imp 22116 54958
imp 54959 89
imp 54960 89
imp 22104 54961
imp 54962 89
imp 54963 89
imp 22092 54964
imp 54965 89
imp 54966 89
imp 54942 54967
imp 54968 89
imp 54969 89
imp 44774 54970
imp 54971 89
imp 54972 89
imp 2622 54973
imp 54974 89
imp 54975 89
all 54976
imp 54977 89
imp 54978 89
all 54979
imp 54980 89
imp 54981 89
all 54982
imp 54983 89
imp 44770 54984
imp 44769 54985
all 54986
all 54987
imp 54988 89
imp 44768 54989
imp 54990 89
imp 54991 89
imp 44762 54992
imp 54993 89
imp 54994 89
imp 54930 54995
imp 54996 89
imp 54997 89
imp 44757 54998
imp 54999 89
imp 47362 89
all 55001
spec 44849 132 44862
= 17 773
imp 8176 55004
imp 16556 55005
= 3318 792
imp 55007 89
all 55008
imp 55009 89
+ 798 1023
= 797 55011
imp 55012 89
all 55013
imp 55014 89
imp 55015 89
imp 55010 55016
imp 55017 89
= 772 1092
imp 55019 89
all 55020
imp 55021 89
+ 1097 695
= 963 55023
imp 55024 89
all 55025
imp 55026 89
imp 55027 89
imp 55022 55028
imp 55029 89
imp 55030 89
imp 1454 55031
imp 55032 89
imp 55033 89
imp 1442 55034
imp 55035 89
imp 55036 89
imp 1430 55037
imp 55038 89
imp 55039 89
imp 1418 55040
imp 55041 89
imp 55042 89
imp 55018 55043
imp 55044 89
imp 55045 89
imp 44880 55046
imp 55047 89
imp 55048 89
imp 38787 55049
imp 55050 89
imp 55051 89
all 55052
imp 55053 89
imp 55054 89
all 55055
imp 55056 89
imp 55057 89
all 55058
imp 55059 89
imp 11021 55060
imp 44876 55061
all 55062
all 55063
imp 55064 89
imp 44875 55065
imp 55066 89
imp 55067 89
imp 44869 55068
imp 55069 89
imp 55070 89
imp 55006 55071
imp 55072 89
imp 55073 89
imp 44864 55074
imp 55075 89
* 2006 743
s 55077
= 7 55078
imp 55079 89
all 55080
imp 55081 89
* 1 55078
+ 55083 5
= 813 55084
imp 55085 89
all 55086
imp 55087 89
imp 55088 89
imp 55082 55089
imp 55090 89
imp 55091 89
all 55092
spec 44968 369 44981
= 117 780
imp 4678 55095
imp 16557 55096
= 3305 2372
imp 55098 89
all 55099
imp 55100 89
+ 2377 979
= 773 55102
imp 55103 89
all 55104
imp 55105 89
imp 55106 89
imp 55101 55107
imp 55108 89
= 1974 21801
imp 55110 89
all 55111
imp 55112 89
+ 21806 762
= 743 55114
imp 55115 89
all 55116
imp 55117 89
imp 55118 89
imp 55113 55119
imp 55120 89
imp 55121 89
imp 21799 55122
imp 55123 89
imp 55124 89
imp 21784 55125
imp 55126 89
imp 55127 89
imp 21772 55128
imp 55129 89
imp 55130 89
imp 21760 55131
imp 55132 89
imp 55133 89
imp 55109 55134
imp 55135 89
imp 55136 89
imp 45001 55137
imp 55138 89
imp 55139 89
imp 31270 55140
imp 55141 89
imp 55142 89
all 55143
imp 55144 89
imp 55145 89
all 55146
imp 55147 89
imp 55148 89
all 55149
imp 55150 89
imp 44997 55151
imp 44996 55152
all 55153
all 55154
imp 55155 89
imp 44995 55156
imp 55157 89
imp 55158 89
imp 44989 55159
imp 55160 89
imp 55161 89
imp 55097 55162
imp 55163 89
imp 55164 89
imp 44983 55165
imp 55166 89
= 855 47388
imp 55168 89
all 55169
imp 55170 89
+ 47393 517
= 780 55172
imp 55173 89
all 55174
imp 55175 89
imp 55176 89
imp 55171 55177
imp 55178 89
= 823 47403
imp 55180 89
all 55181
imp 55182 89
+ 47408 369
= 797 55184
imp 55185 89
all 55186
imp 55187 89
imp 55188 89
imp 55183 55189
imp 55190 89
= 567 55078
imp 55192 89
all 55193
imp 55194 89
+ 55083 132
= 813 55196
imp 55197 89
all 55198
imp 55199 89
imp 55200 89
imp 55195 55201
imp 55202 89
= 132 1258
imp 8281 55204
imp 16558 55205
= 3367 775
imp 55207 89
all 55208
imp 55209 89
+ 781 986
= 780 55211
imp 55212 89
all 55213
imp 55214 89
imp 55215 89
imp 55210 55216
imp 55217 89
= 3318 857
imp 55219 89
all 55220
imp 55221 89
+ 862 1023
= 813 55223
imp 55224 89
all 55225
imp 55226 89
imp 55227 89
imp 55222 55228
imp 55229 89
imp 55230 89
imp 853 55231
imp 55232 89
imp 55233 89
imp 838 55234
imp 55235 89
imp 55236 89
imp 822 55237
imp 55238 89
imp 55239 89
imp 806 55240
imp 55241 89
imp 55242 89
imp 55218 55243
imp 55244 89
imp 55245 89
imp 8304 55246
imp 55247 89
imp 55248 89
imp 688 55249
imp 55250 89
imp 55251 89
all 55252
imp 55253 89
imp 55254 89
all 55255
imp 55256 89
imp 55257 89
all 55258
imp 55259 89
imp 45105 55260
imp 45104 55261
all 55262
all 55263
imp 55264 89
imp 45103 55265
imp 55266 89
imp 55267 89
imp 45097 55268
imp 55269 89
imp 55270 89
imp 55206 55271
imp 55272 89
imp 55273 89
imp 45091 55274
imp 55275 89
imp 24936 48407
imp 39928 55277
all 55278
all 55279
imp 24920 48426
imp 39928 55281
all 55282
all 55283
imp 24904 48721
imp 39928 55285
all 55286
all 55287
= 9628 979
imp 55289 89
all 55290
imp 55291 89
= 3305 25365
imp 55293 89
all 55294
imp 55295 89
+ 25370 979
= 2172 55297
imp 55298 89
all 55299
imp 55300 89
imp 55301 89
imp 55296 55302
imp 55303 89
= 1974 21419
imp 55305 89
all 55306
imp 55307 89
+ 21424 762
= 1258 55309
imp 55310 89
all 55311
imp 55312 89
imp 55313 89
imp 55308 55314
imp 55315 89
imp 55316 89
imp 25429 55317
imp 55318 89
imp 55319 89
imp 25417 55320
imp 55321 89
imp 55322 89
imp 25402 55323
imp 55324 89
imp 55325 89
imp 25390 55326
imp 55327 89
imp 55328 89
imp 55304 55329
imp 55330 89
imp 55331 89
imp 45001 55332
imp 55333 89
imp 55334 89
imp 31270 55335
imp 55336 89
imp 55337 89
all 55338
imp 55339 89
imp 55340 89
all 55341
imp 55342 89
imp 55343 89
all 55344
imp 55345 89
imp 44997 55346
imp 44996 55347
all 55348
all 55349
imp 55350 89
imp 44995 55351
imp 55352 89
imp 55353 89
imp 44989 55354
imp 55355 89
imp 55356 89
imp 55097 55357
imp 55358 89
imp 55359 89
imp 44983 55360
imp 55361 89
imp 8281 2169
imp 16558 55363
= 3367 2174
imp 55365 89
all 55366
imp 55367 89
+ 2180 986
= 2179 55369
imp 55370 89
all 55371
imp 55372 89
imp 55373 89
imp 55368 55374
imp 55375 89
imp 55376 2272
imp 55377 89
imp 55378 89
imp 45109 55379
imp 55380 89
imp 55381 89
imp 39928 55382
imp 55383 89
imp 55384 89
all 55385
imp 55386 89
imp 55387 89
all 55388
imp 55389 89
imp 55390 89
all 55391
imp 55392 89
imp 45105 55393
imp 45104 55394
all 55395
all 55396
imp 55397 89
imp 48512 55398
imp 55399 89
imp 55400 89
imp 48510 55401
imp 55402 89
imp 55403 89
imp 55364 55404
imp 55405 89
imp 55406 89
imp 48506 55407
imp 55408 89
= 9683 986
imp 55410 89
all 55411
imp 55412 89
imp 25261 48829
imp 40054 55414
all 55415
all 55416
imp 24467 48576
imp 40054 55418
all 55419
all 55420
imp 40054 54897
all 55422
all 55423
imp 55218 883
imp 55425 89
imp 55426 89
imp 48611 55427
imp 55428 89
imp 55429 89
imp 48607 55430
imp 55431 89
imp 55432 89
all 55433
imp 55434 89
imp 55435 89
all 55436
imp 55437 89
imp 55438 89
all 55439
imp 55440 89
imp 45105 55441
imp 45104 55442
all 55443
all 55444
imp 55445 89
imp 48512 55446
imp 55447 89
imp 55448 89
imp 48510 55449
imp 55450 89
imp 55451 89
imp 55364 55452
imp 55453 89
imp 55454 89
imp 48506 55455
imp 55456 89
imp 55424 55457
imp 55421 55458
imp 55417 55459
imp 55413 55460
imp 55409 55461
imp 16559 20475
= 5141 25878
imp 55464 89
all 55465
imp 55466 89
+ 25883 942
= 24156 55468
imp 55469 89
all 55470
imp 55471 89
imp 55472 89
imp 55467 55473
imp 55474 89
imp 55475 25967
imp 55476 89
imp 55477 89
imp 48657 55478
imp 55479 89
imp 55480 89
imp 40054 55481
imp 55482 89
imp 55483 89
all 55484
imp 55485 89
imp 55486 89
all 55487
imp 55488 89
imp 55489 89
all 55490
imp 55491 89
imp 761 55492
imp 45229 55493
all 55494
all 55495
imp 55496 89
imp 48653 55497
imp 55498 89
imp 55499 89
imp 48652 55500
imp 55501 89
imp 55502 89
imp 55463 55503
imp 55504 89
imp 55505 89
imp 48650 55506
imp 55507 89
= 30766 942
imp 55509 89
all 55510
imp 55511 89
imp 25599 48900
imp 40232 55513
all 55514
all 55515
imp 40232 55285
all 55517
all 55518
imp 40232 55281
all 55520
all 55521
= 5141 21392
imp 55523 89
all 55524
imp 55525 89
+ 21397 942
= 1258 55527
imp 55528 89
all 55529
imp 55530 89
imp 55531 89
imp 55526 55532
imp 55533 89
imp 55534 40936
imp 55535 89
imp 55536 89
imp 48740 55537
imp 55538 89
imp 55539 89
imp 48736 55540
imp 55541 89
imp 55542 89
all 55543
imp 55544 89
imp 55545 89
all 55546
imp 55547 89
imp 55548 89
all 55549
imp 55550 89
imp 761 55551
imp 45229 55552
all 55553
all 55554
imp 55555 89
imp 48653 55556
imp 55557 89
imp 55558 89
imp 48652 55559
imp 55560 89
imp 55561 89
imp 55463 55562
imp 55563 89
imp 55564 89
imp 48650 55565
imp 55566 89
imp 55522 55567
imp 55519 55568
imp 55516 55569
imp 55512 55570
imp 55508 55571
all 55572
imp 48780 26312
imp 55574 89
imp 55575 89
imp 40232 55576
imp 55577 89
imp 55578 89
all 55579
imp 55580 89
imp 55581 89
all 55582
imp 55583 89
imp 55584 89
all 55585
imp 55586 89
imp 761 55587
imp 760 55588
all 55589
all 55590
imp 55591 89
imp 759 55592
imp 55593 89
imp 55594 89
imp 750 55595
imp 55596 89
imp 55597 89
imp 20621 55598
imp 55599 89
imp 55600 89
imp 740 55601
imp 55602 89
= 16729 949
imp 55604 89
all 55605
imp 55606 89
imp 25777 48972
imp 40350 55608
all 55609
all 55610
imp 40350 55414
all 55612
all 55613
imp 40350 55418
all 55615
all 55616
imp 48848 1353
imp 55618 89
imp 55619 89
imp 48844 55620
imp 55621 89
imp 55622 89
all 55623
imp 55624 89
imp 55625 89
all 55626
imp 55627 89
imp 55628 89
all 55629
imp 55630 89
imp 761 55631
imp 760 55632
all 55633
all 55634
imp 55635 89
imp 759 55636
imp 55637 89
imp 55638 89
imp 750 55639
imp 55640 89
imp 55641 89
imp 20621 55642
imp 55643 89
imp 55644 89
imp 740 55645
imp 55646 89
imp 55617 55647
imp 55614 55648
imp 55611 55649
imp 55607 55650
imp 55603 55651
all 55652
all 55653
= 133 1000
imp 55655 89
all 55656
imp 55657 89
* 48149 773
s 55659
= 7 55660
imp 55661 89
all 55662
imp 55663 89
* 1 55660
+ 55665 5
= 780 55666
imp 55667 89
all 55668
imp 55669 89
imp 55670 89
imp 55664 55671
imp 55672 89
imp 26111 55673
imp 53379 55674
all 55675
all 55676
imp 53379 55513
all 55678
all 55679
imp 53379 55285
all 55681
all 55682
imp 48919 24682
imp 55684 89
imp 55685 89
imp 48915 55686
imp 55687 89
imp 55688 89
all 55689
imp 55690 89
imp 55691 89
all 55692
imp 55693 89
imp 55694 89
all 55695
imp 55696 89
imp 761 55697
imp 760 55698
all 55699
all 55700
imp 55701 89
imp 759 55702
imp 55703 89
imp 55704 89
imp 750 55705
imp 55706 89
imp 55707 89
imp 20766 55708
imp 55709 89
imp 55710 89
imp 740 55711
imp 55712 89
imp 55683 55713
imp 55680 55714
imp 55677 55715
imp 55658 55716
imp 41098 55717
all 55718
all 55719
all 55720
* 48149 780
s 55722
= 7 55723
imp 55724 89
all 55725
imp 55726 89
* 1 55723
+ 55728 5
= 1258 55729
imp 55730 89
all 55731
imp 55732 89
imp 55733 89
imp 55727 55734
imp 55735 89
imp 26429 55736
imp 924 55737
all 55738
all 55739
imp 924 55608
all 55741
all 55742
imp 924 55414
all 55744
all 55745
imp 48919 25185
imp 55747 89
imp 55748 89
imp 48915 55749
imp 55750 89
imp 55751 89
all 55752
imp 55753 89
imp 55754 89
all 55755
imp 55756 89
imp 55757 89
all 55758
imp 55759 89
imp 761 55760
imp 760 55761
all 55762
all 55763
imp 55764 89
imp 759 55765
imp 55766 89
imp 55767 89
imp 750 55768
imp 55769 89
imp 55770 89
imp 23989 55771
imp 55772 89
imp 55773 89
imp 740 55774
imp 55775 89
imp 55746 55776
imp 55743 55777
imp 55740 55778
imp 920 55779
imp 41213 55780
all 55781
all 55782
all 55783
all 55784
imp 25599 49040
imp 924 55786
all 55787
all 55788
imp 1045 25457
imp 55790 89
imp 55791 89
imp 1041 55792
imp 55793 89
imp 55794 89
all 55795
imp 55796 89
imp 55797 89
all 55798
imp 55799 89
imp 55800 89
all 55801
imp 55802 89
imp 761 55803
imp 760 55804
all 55805
all 55806
imp 55807 89
imp 759 55808
imp 55809 89
imp 55810 89
imp 750 55811
imp 55812 89
imp 55813 89
imp 24067 55814
imp 55815 89
imp 55816 89
imp 740 55817
imp 55818 89
imp 55789 55819
imp 46271 55820
imp 46252 55821
imp 920 55822
imp 41369 55823
all 55824
all 55825
all 55826
all 55827
all 55828
= 773 1025
imp 55830 89
all 55831
imp 55832 89
imp 55833 89
imp 1022 55834
imp 55835 89
imp 25777 55836
imp 924 55837
all 55838
all 55839
= 1265 1083
imp 55841 89
all 55842
imp 55843 89
imp 55844 89
imp 1081 55845
imp 55846 89
= 1265 1128
imp 55848 89
all 55849
imp 55850 89
imp 55851 89
imp 1126 55852
imp 55853 89
imp 55854 89
imp 2247 55855
imp 55856 89
imp 55857 89
imp 2232 55858
imp 55859 89
imp 55860 89
imp 55847 55861
imp 55862 89
imp 55863 89
imp 2205 55864
imp 55865 89
imp 55866 89
imp 2188 55867
imp 55868 89
imp 55869 89
imp 1045 55870
imp 55871 89
imp 55872 89
imp 1041 55873
imp 55874 89
imp 55875 89
all 55876
imp 55877 89
imp 55878 89
all 55879
imp 55880 89
imp 55881 89
all 55882
imp 55883 89
imp 761 55884
imp 760 55885
all 55886
all 55887
imp 55888 89
imp 759 55889
imp 55890 89
imp 55891 89
imp 750 55892
imp 55893 89
imp 55894 89
imp 24159 55895
imp 55896 89
imp 55897 89
imp 740 55898
imp 55899 89
imp 55840 55900
imp 46150 55901
imp 46377 55902
imp 920 55903
imp 41549 55904
all 55905
all 55906
all 55907
all 55908
all 55909
all 55910
imp 25942 1136
imp 55912 89
imp 55913 89
imp 25930 55914
imp 55915 89
imp 55916 89
imp 1090 55917
imp 55918 89
imp 55919 89
imp 25903 55920
imp 55921 89
imp 55922 89
imp 25891 55923
imp 55924 89
imp 55925 89
imp 1045 55926
imp 55927 89
imp 55928 89
imp 1041 55929
imp 55930 89
imp 55931 89
all 55932
imp 55933 89
imp 55934 89
all 55935
imp 55936 89
imp 55937 89
all 55938
imp 55939 89
imp 761 55940
imp 760 55941
all 55942
all 55943
imp 55944 89
imp 759 55945
imp 55946 89
imp 55947 89
imp 750 55948
imp 55949 89
imp 55950 89
imp 24251 55951
imp 55952 89
imp 55953 89
imp 740 55954
imp 55955 89
imp 46477 55956
imp 46252 55957
imp 46462 55958
imp 920 55959
imp 41751 55960
all 55961
all 55962
all 55963
all 55964
all 55965
all 55966
all 55967
= 2189 988
imp 55969 89
all 55970
imp 55971 89
imp 55972 89
imp 985 55973
imp 55974 89
imp 27023 55975
imp 924 55976
all 55977
all 55978
= 2179 1068
imp 55980 89
all 55981
imp 55982 89
imp 55983 89
imp 1066 55984
imp 55985 89
= 2179 1113
imp 55987 89
all 55988
imp 55989 89
imp 55990 89
imp 1111 55991
imp 55992 89
imp 55993 1136
imp 55994 89
imp 55995 89
imp 26272 55996
imp 55997 89
imp 55998 89
imp 1090 55999
imp 56000 89
imp 56001 89
imp 55986 56002
imp 56003 89
imp 56004 89
imp 26233 56005
imp 56006 89
imp 56007 89
imp 1045 56008
imp 56009 89
imp 56010 89
imp 1041 56011
imp 56012 89
imp 56013 89
all 56014
imp 56015 89
imp 56016 89
all 56017
imp 56018 89
imp 56019 89
all 56020
imp 56021 89
imp 761 56022
imp 760 56023
all 56024
all 56025
imp 56026 89
imp 759 56027
imp 56028 89
imp 56029 89
imp 750 56030
imp 56031 89
imp 56032 89
imp 24344 56033
imp 56034 89
imp 56035 89
imp 740 56036
imp 56037 89
imp 46581 56038
imp 55979 56039
imp 46573 56040
imp 920 56041
imp 41953 56042
all 56043
all 56044
all 56045
all 56046
all 56047
all 56048
all 56049
all 56050
* 941 2172
s 56052
= 7 56053
imp 56054 89
all 56055
imp 56056 89
* 1 56053
+ 56058 5
= 2179 56059
imp 56060 89
all 56061
imp 56062 89
imp 56063 89
imp 56057 56064
imp 56065 89
imp 27711 56066
imp 924 56067
all 56068
all 56069
imp 26577 1139
imp 56071 89
imp 56072 89
imp 1090 56073
imp 56074 89
imp 56075 89
imp 1075 56076
imp 56077 89
imp 56078 89
imp 26538 56079
imp 56080 89
imp 56081 89
imp 1045 56082
imp 56083 89
imp 56084 89
imp 1041 56085
imp 56086 89
imp 56087 89
all 56088
imp 56089 89
imp 56090 89
all 56091
imp 56092 89
imp 56093 89
all 56094
imp 56095 89
imp 761 56096
imp 760 56097
all 56098
all 56099
imp 56100 89
imp 759 56101
imp 56102 89
imp 56103 89
imp 750 56104
imp 56105 89
imp 56106 89
imp 25574 56107
imp 56108 89
imp 56109 89
imp 740 56110
imp 56111 89
imp 46661 56112
imp 46657 56113
imp 56070 56114
imp 920 56115
imp 42179 56116
all 56117
all 56118
all 56119
all 56120
all 56121
all 56122
all 56123
all 56124
all 56125
= 24156 951
imp 56127 89
all 56128
imp 56129 89
imp 56130 89
imp 948 56131
imp 56132 89
imp 27901 56133
imp 924 56134
all 56135
all 56136
= 25571 1053
imp 56138 89
all 56139
imp 56140 89
imp 56141 89
imp 1051 56142
imp 56143 89
= 25571 1098
imp 56145 89
all 56146
imp 56147 89
imp 56148 89
imp 1096 56149
imp 56150 89
imp 56151 1139
imp 56152 89
imp 56153 89
imp 1090 56154
imp 56155 89
imp 56156 89
imp 1075 56157
imp 56158 89
imp 56159 89
imp 56144 56160
imp 56161 89
imp 56162 89
imp 1045 56163
imp 56164 89
imp 56165 89
imp 1041 56166
imp 56167 89
imp 56168 89
all 56169
imp 56170 89
imp 56171 89
all 56172
imp 56173 89
imp 56174 89
all 56175
imp 56176 89
imp 761 56177
imp 760 56178
all 56179
all 56180
imp 56181 89
imp 759 56182
imp 56183 89
imp 56184 89
imp 750 56185
imp 56186 89
imp 56187 89
imp 25752 56188
imp 56189 89
imp 56190 89
imp 740 56191
imp 56192 89
imp 46749 56193
imp 46745 56194
imp 56137 56195
imp 920 56196
imp 42475 56197
all 56198
all 56199
all 56200
all 56201
all 56202
all 56203
all 56204
all 56205
all 56206
all 56207
imp 26086 1176
imp 56209 89
imp 56210 89
imp 740 56211
imp 56212 89
imp 49201 56213
imp 46838 56214
imp 46834 56215
imp 920 56216
imp 42739 56217
all 56218
all 56219
all 56220
all 56221
all 56222
all 56223
all 56224
all 56225
all 56226
all 56227
all 56228
= 26727 815
imp 56230 89
all 56231
imp 56232 89
imp 56233 89
imp 812 56234
imp 56235 89
= 26727 863
imp 56237 89
all 56238
imp 56239 89
imp 56240 89
imp 861 56241
imp 56242 89
imp 56243 89
imp 42974 56244
imp 56245 89
imp 56246 89
imp 42962 56247
imp 56248 89
imp 56249 89
imp 56236 56250
imp 56251 89
imp 56252 89
imp 42935 56253
imp 56254 89
imp 56255 89
imp 42923 56256
imp 56257 89
imp 56258 89
imp 770 56259
imp 56260 89
imp 56261 89
imp 766 56262
imp 56263 89
imp 56264 89
all 56265
imp 56266 89
imp 56267 89
all 56268
imp 56269 89
imp 56270 89
all 56271
imp 56272 89
imp 761 56273
imp 760 56274
all 56275
all 56276
imp 56277 89
imp 759 56278
imp 56279 89
imp 56280 89
imp 750 56281
imp 56282 89
imp 56283 89
imp 26404 56284
imp 56285 89
imp 56286 89
imp 740 56287
imp 56288 89
= 25749 1009
imp 56290 89
all 56291
imp 56292 89
imp 56293 89
imp 1006 56294
imp 56295 89
imp 56296 1032
imp 924 56297
all 56298
all 56299
imp 26404 1176
imp 56301 89
imp 56302 89
imp 740 56303
imp 56304 89
imp 56300 56305
imp 46924 56306
imp 46920 56307
imp 920 56308
imp 56289 56309
all 56310
all 56311
all 56312
all 56313
all 56314
all 56315
all 56316
all 56317
all 56318
all 56319
all 56320
all 56321
imp 43233 871
imp 56323 89
imp 56324 89
imp 43221 56325
imp 56326 89
imp 56327 89
imp 822 56328
imp 56329 89
imp 56330 89
imp 43194 56331
imp 56332 89
imp 56333 89
imp 43182 56334
imp 56335 89
imp 56336 89
imp 770 56337
imp 56338 89
imp 56339 89
imp 766 56340
imp 56341 89
imp 56342 89
all 56343
imp 56344 89
imp 56345 89
all 56346
imp 56347 89
imp 56348 89
all 56349
imp 56350 89
imp 761 56351
imp 760 56352
all 56353
all 56354
imp 56355 89
imp 759 56356
imp 56357 89
imp 56358 89
imp 750 56359
imp 56360 89
imp 56361 89
imp 26730 56362
imp 56363 89
imp 56364 89
imp 740 56365
imp 56366 89
imp 26730 1176
imp 56368 89
imp 56369 89
imp 740 56370
imp 56371 89
imp 1036 56372
imp 49357 56373
imp 47010 56374
imp 920 56375
imp 56367 56376
all 56377
all 56378
all 56379
all 56380
all 56381
all 56382
all 56383
all 56384
all 56385
all 56386
all 56387
all 56388
all 56389
= 27683 799
imp 56391 89
all 56392
imp 56393 89
imp 56394 89
imp 796 56395
imp 56396 89
= 27683 846
imp 56398 89
all 56399
imp 56400 89
imp 56401 89
imp 844 56402
imp 56403 89
imp 56404 871
imp 56405 89
imp 56406 89
imp 43509 56407
imp 56408 89
imp 56409 89
imp 822 56410
imp 56411 89
imp 56412 89
imp 56397 56413
imp 56414 89
imp 56415 89
imp 43470 56416
imp 56417 89
imp 56418 89
imp 770 56419
imp 56420 89
imp 56421 89
imp 766 56422
imp 56423 89
imp 56424 89
all 56425
imp 56426 89
imp 56427 89
all 56428
imp 56429 89
imp 56430 89
all 56431
imp 56432 89
imp 761 56433
imp 760 56434
all 56435
all 56436
imp 56437 89
imp 759 56438
imp 56439 89
imp 56440 89
imp 750 56441
imp 56442 89
imp 56443 89
imp 26998 56444
imp 56445 89
imp 56446 89
imp 740 56447
imp 56448 89
= 26995 971
imp 56450 89
all 56451
imp 56452 89
imp 56453 89
imp 969 56454
imp 56455 89
imp 56456 995
imp 924 56457
all 56458
all 56459
imp 26998 1176
imp 56461 89
imp 56462 89
imp 740 56463
imp 56464 89
imp 1036 56465
imp 56460 56466
imp 47091 56467
imp 920 56468
imp 56449 56469
all 56470
all 56471
all 56472
all 56473
all 56474
all 56475
all 56476
all 56477
all 56478
all 56479
all 56480
all 56481
all 56482
all 56483
imp 43711 874
imp 56485 89
imp 56486 89
imp 822 56487
imp 56488 89
imp 56489 89
imp 806 56490
imp 56491 89
imp 56492 89
imp 43677 56493
imp 56494 89
imp 56495 89
imp 770 56496
imp 56497 89
imp 56498 89
imp 766 56499
imp 56500 89
imp 56501 89
all 56502
imp 56503 89
imp 56504 89
all 56505
imp 56506 89
imp 56507 89
all 56508
imp 56509 89
imp 761 56510
imp 760 56511
all 56512
all 56513
imp 56514 89
imp 759 56515
imp 56516 89
imp 56517 89
imp 750 56518
imp 56519 89
imp 56520 89
imp 27246 56521
imp 56522 89
imp 56523 89
imp 740 56524
imp 56525 89
imp 1036 49606
imp 999 56527
imp 49593 56528
imp 920 56529
imp 56526 56530
all 56531
all 56532
all 56533
all 56534
all 56535
all 56536
all 56537
all 56538
all 56539
all 56540
all 56541
all 56542
all 56543
all 56544
all 56545
= 30184 782
imp 56547 89
all 56548
imp 56549 89
imp 56550 89
imp 779 56551
imp 56552 89
= 30184 831
imp 56554 89
all 56555
imp 56556 89
imp 56557 89
imp 829 56558
imp 56559 89
imp 56560 874
imp 56561 89
imp 56562 89
imp 822 56563
imp 56564 89
imp 56565 89
imp 806 56566
imp 56567 89
imp 56568 89
imp 56553 56569
imp 56570 89
imp 56571 89
imp 770 56572
imp 56573 89
imp 56574 89
imp 766 56575
imp 56576 89
imp 56577 89
all 56578
imp 56579 89
imp 56580 89
all 56581
imp 56582 89
imp 56583 89
all 56584
imp 56585 89
imp 761 56586
imp 760 56587
all 56588
all 56589
imp 56590 89
imp 759 56591
imp 56592 89
imp 56593 89
imp 750 56594
imp 56595 89
imp 56596 89
imp 27480 56597
imp 56598 89
imp 56599 89
imp 740 56600
imp 56601 89
= 27873 932
imp 56603 89
all 56604
imp 56605 89
imp 56606 89
imp 930 56607
imp 56608 89
imp 56609 958
imp 924 56610
all 56611
all 56612
imp 1036 46754
imp 999 56614
imp 56613 56615
imp 920 56616
imp 56602 56617
all 56618
all 56619
all 56620
all 56621
all 56622
all 56623
all 56624
all 56625
all 56626
all 56627
all 56628
all 56629
all 56630
all 56631
all 56632
all 56633
imp 999 49820
imp 962 56635
imp 920 56636
imp 44172 56637
all 56638
all 56639
all 56640
all 56641
all 56642
all 56643
all 56644
all 56645
all 56646
all 56647
all 56648
all 56649
all 56650
all 56651
all 56652
all 56653
all 56654
spec 1204 780 4973
spec 56655 773 56656
spec 56634 797 56657
spec 56546 790 56658
spec 56484 813 56659
spec 56390 743 56660
spec 56322 963 56661
spec 56229 1007 56662
spec 56208 1000 56663
spec 56126 949 56664
spec 56051 942 56665
spec 55968 986 56666
spec 55911 979 56667
spec 55829 0 56668
spec 55785 1023 56669
spec 55721 517 56670
spec 55654 369 56671
spec 55573 132 56672
spec 55462 117 56673
= 2007 979
imp 56675 89
all 56676
imp 56677 89
= 772 986
imp 56679 89
all 56680
imp 56681 89
= 2007 50219
imp 56683 89
all 56684
imp 56685 89
+ 50224 524
= 1258 56687
imp 56688 89
all 56689
imp 56690 89
imp 56691 89
imp 56686 56692
imp 56693 89
* 771 797
s 56695
= 855 56696
imp 56697 89
all 56698
imp 56699 89
* 1 56696
+ 56701 517
= 773 56702
imp 56703 89
all 56704
imp 56705 89
imp 56706 89
imp 56700 56707
imp 56708 89
* 771 813
s 56710
= 7 56711
imp 56712 89
all 56713
imp 56714 89
* 1 56711
+ 56716 5
= 790 56717
imp 56718 89
all 56719
imp 56720 89
imp 56721 89
imp 56715 56722
imp 56723 89
imp 56724 55409
imp 56709 56725
imp 56694 56726
imp 56682 56727
= 1974 942
imp 56729 89
all 56730
imp 56731 89
= 772 50272
imp 56733 89
all 56734
imp 56735 89
+ 50277 695
= 1265 56737
imp 56738 89
all 56739
imp 56740 89
imp 56741 89
imp 56736 56742
imp 56743 89
* 1973 773
s 56745
= 174 56746
imp 56747 89
all 56748
imp 56749 89
* 1 56746
+ 56751 17
= 780 56752
imp 56753 89
all 56754
imp 56755 89
imp 56756 89
imp 56750 56757
imp 56758 89
* 1973 790
s 56760
= 7 56761
imp 56762 89
all 56763
imp 56764 89
* 1 56761
+ 56766 5
= 797 56767
imp 56768 89
all 56769
imp 56770 89
imp 56771 89
imp 56765 56772
imp 56773 89
imp 56774 55508
imp 56759 56775
imp 56744 56776
imp 56732 56777
all 56778
= 3318 949
imp 56780 89
all 56781
imp 56782 89
= 670 50326
imp 56784 89
all 56785
imp 56786 89
+ 50331 117
= 2189 56788
imp 56789 89
all 56790
imp 56791 89
imp 56792 89
imp 56787 56793
imp 56794 89
* 1975 780
s 56796
= 174 56797
imp 56798 89
all 56799
imp 56800 89
* 1 56797
+ 56802 17
= 1258 56803
imp 56804 89
all 56805
imp 56806 89
imp 56807 89
imp 56801 56808
imp 56809 89
* 1975 797
s 56811
= 7 56812
imp 56813 89
all 56814
imp 56815 89
* 1 56812
+ 56817 5
= 773 56818
imp 56819 89
all 56820
imp 56821 89
imp 56822 89
imp 56816 56823
imp 56824 89
imp 56825 55603
imp 56810 56826
imp 56795 56827
imp 56783 56828
all 56829
all 56830
imp 24594 41101
all 56832
all 56833
all 56834
spec 56835 517 4973
spec 56831 369 56836
spec 56779 132 56837
spec 56728 117 56838
mp 56678 56839 4973
mp 55179 56840 4973
mp 55191 56841 4973
mp 55203 56842 4973
mp 55362 56674 56843
spec 50368 1023 50381
mp 39066 56845 39076
mp 56678 56846 4973
mp 55292 56844 56847
= 174 21786
imp 56849 89
all 56850
imp 56851 89
+ 21791 17
= 790 56853
imp 56854 89
all 56855
imp 56856 89
imp 56857 89
imp 56852 56858
imp 56859 89
= 670 949
imp 56861 89
all 56862
imp 56863 89
* 288 813
s 56865
= 7 56866
imp 56867 89
all 56868
imp 56869 89
* 1 56866
+ 56871 5
= 790 56872
imp 56873 89
all 56874
imp 56875 89
imp 56876 89
imp 56870 56877
imp 56878 89
imp 50535 56879
imp 56864 56880
imp 25599 24936
imp 40232 56882
all 56883
spec 56884 5 4973
spec 56881 1 56885
mp 39928 56886 4973
mp 24904 56887 4973
subst 56860 5 11473 50402 56888
intro 56889
intro 56890
gen 56891
gen 56892
mp 55288 56848 56893
* 288 780
s 56895
= 7 56896
imp 56897 89
all 56898
imp 56899 89
* 1 56896
+ 56901 5
= 1258 56902
imp 56903 89
all 56904
imp 56905 89
imp 56906 89
imp 56900 56907
imp 56908 89
imp 56909 50436
imp 56864 56910
imp 24904 25623
imp 40232 56912
all 56913
spec 56914 5 4973
spec 56911 1 56915
mp 39928 56916 4973
mp 24920 56917 4973
subst 50397 5 11473 50402 56918
intro 56919
intro 56920
gen 56921
gen 56922
mp 55284 56894 56923
* 288 797
s 56925
= 7 56926
imp 56927 89
all 56928
imp 56929 89
* 1 56926
+ 56931 5
= 773 56932
imp 56933 89
all 56934
imp 56935 89
imp 56936 89
imp 56930 56937
imp 56938 89
imp 56939 50493
imp 56864 56940
imp 24920 24952
imp 40232 56942
all 56943
spec 56944 5 4973
spec 56941 1 56945
mp 39928 56946 4973
mp 24936 56947 4973
subst 50463 5 11473 50402 56948
intro 56949
intro 56950
gen 56951
gen 56952
mp 55280 56924 56953
subst 55276 48372 517 48373 56954
intro 56955
= 567 50704
imp 56957 89
all 56958
imp 56959 89
+ 50709 132
= 942 56961
imp 56962 89
all 56963
imp 56964 89
imp 56965 89
imp 56960 56966
imp 56967 89
= 7 50704
imp 56969 89
all 56970
imp 56971 89
+ 50709 5
= 942 56973
imp 56974 89
all 56975
imp 56976 89
imp 56977 89
imp 56972 56978
imp 56979 89
imp 50753 109
imp 47804 56981
spec 50770 1 50808
spec 56982 117 56983
imp 56724 50837
imp 56682 56985
spec 55279 517 4973
spec 56986 1 56987
mp 56678 56988 4973
mp 55091 56989 4973
subst 50520 48372 517 48373 56990
mp 56980 56984 56991
mp 56968 56992 4973
subst 56724 1 117 56993 4973
mp 55203 56956 56994
intro 56995
= 7 56696
imp 56997 89
all 56998
imp 56999 89
+ 56701 5
= 773 57001
imp 57002 89
all 57003
imp 57004 89
imp 57005 89
imp 57000 57006
imp 57007 89
= 823 50863
imp 57009 89
all 57010
imp 57011 89
+ 50868 369
= 1000 57013
imp 57014 89
all 57015
imp 57016 89
imp 57017 89
imp 57012 57018
imp 57019 89
= 174 50863
imp 57021 89
all 57022
imp 57023 89
+ 50868 17
= 1000 57025
imp 57026 89
all 57027
imp 57028 89
imp 57029 89
imp 57024 57030
imp 57031 89
imp 50912 4510
imp 47984 57033
spec 50929 5 50967
spec 57034 132 57035
= 174 47403
imp 57037 89
all 57038
imp 57039 89
+ 47408 17
= 797 57041
imp 57042 89
all 57043
imp 57044 89
imp 57045 89
imp 57040 57046
imp 57047 89
imp 57008 51008
imp 56682 57049
spec 55283 517 4973
spec 57050 5 57051
mp 56678 57052 4973
mp 57048 57053 4973
subst 24804 48372 517 48373 57054
mp 57032 57036 57055
mp 57020 57056 4973
subst 57008 5 132 57057 4973
mp 55191 56996 57058
intro 57059
* 2006 1007
s 57061
= 855 57062
imp 57063 89
all 57064
imp 57065 89
* 1 57062
+ 57067 517
= 963 57068
imp 57069 89
all 57070
imp 57071 89
imp 57072 89
imp 57066 57073
imp 57074 89
= 670 57062
imp 57076 89
all 57077
imp 57078 89
+ 57067 117
= 963 57080
imp 57081 89
all 57082
imp 57083 89
imp 57084 89
imp 57079 57085
imp 57086 89
* 771 963
s 57088
= 567 57089
imp 57090 89
all 57091
imp 57092 89
* 1 57089
+ 57094 132
= 743 57095
imp 57096 89
all 57097
imp 57098 89
imp 57099 89
imp 57093 57100
imp 57101 89
= 7 57089
imp 57103 89
all 57104
imp 57105 89
+ 57094 5
= 743 57107
imp 57108 89
all 57109
imp 57110 89
imp 57111 89
imp 57106 57112
imp 57113 89
imp 57114 10132
imp 57102 57115
* 1973 743
s 57117
= 174 57118
imp 57119 89
all 57120
imp 57121 89
* 1 57118
+ 57123 17
= 813 57124
imp 57125 89
all 57126
imp 57127 89
imp 57128 89
imp 57122 57129
imp 57130 89
= 7 57118
imp 57132 89
all 57133
imp 57134 89
+ 57123 5
= 813 57136
imp 57137 89
all 57138
imp 57139 89
imp 57140 89
imp 57135 57141
imp 57142 89
imp 57143 109
imp 57131 57144
all 57145
= 174 56866
imp 57147 89
all 57148
imp 57149 89
+ 56871 17
= 790 57151
imp 57152 89
all 57153
imp 57154 89
imp 57155 89
imp 57150 57156
imp 57157 89
imp 56879 109
imp 57158 57159
all 57160
all 57161
= 797 467
imp 57163 89
all 57164
imp 57165 89
imp 57166 89
imp 465 57167
imp 57168 89
= 797 622
imp 57170 89
all 57171
imp 57172 89
imp 57173 89
imp 621 57174
imp 57175 89
imp 57176 109
imp 57169 57177
all 57178
all 57179
all 57180
spec 635 1007 4973
spec 57181 1000 57182
spec 57162 517 57183
spec 57146 17 57184
spec 57116 369 57185
= 567 21801
imp 57187 89
all 57188
imp 57189 89
+ 21806 132
= 743 57191
imp 57192 89
all 57193
imp 57194 89
imp 57195 89
imp 57190 57196
imp 57197 89
= 670 47388
imp 57199 89
all 57200
imp 57201 89
+ 47393 117
= 780 57203
imp 57204 89
all 57205
imp 57206 89
imp 57207 89
imp 57202 57208
imp 57209 89
* 50663 963
s 57211
= 7 57212
imp 57213 89
all 57214
imp 57215 89
* 1 57212
+ 57217 5
= 743 57218
imp 57219 89
all 57220
imp 57221 89
imp 57222 89
imp 57216 57223
imp 57224 89
imp 50232 57225
imp 56682 57226
spec 55287 517 4973
spec 57227 17 57228
mp 56678 57229 4973
mp 57210 57230 4973
subst 57198 48372 517 48373 57231
mp 57087 57186 57232
mp 57075 57233 4973
subst 50232 17 369 57234 4973
mp 55179 57060 57235
mp 55167 4973 57236
intro 57237
gen 57238
mp 55093 55094 57239
intro 57240
dne 57241
mp 55076 4973 57242
intro 57243
gen 57244
mp 55002 55003 57245
intro 57246
dne 57247
mp 55000 4973 57248
intro 57249
gen 57250
mp 54910 54927 57251
intro 57252
dne 57253
intro 57254
= 670 979
imp 57256 89
all 57257
imp 57258 89
imp 44965 51126
imp 57259 57260
imp 939 1565
imp 31270 57262
all 57263
spec 57264 5 4973
spec 57261 1 57265
mp 2622 57266 4973
mp 978 57267 4973
subst 47736 5 11473 50402 57268
intro 57269
intro 57270
gen 57271
gen 57272
mp 54908 57255 57273
intro 57274
* 288 790
s 57276
= 7 57277
imp 57278 89
all 57279
imp 57280 89
* 1 57277
+ 57282 5
= 797 57283
imp 57284 89
all 57285
imp 57286 89
imp 57287 89
imp 57281 57288
imp 57289 89
imp 57290 47696
imp 57259 57291
imp 2385 1016
imp 31270 57293
all 57294
spec 57295 5 4973
spec 57292 1 57296
mp 2622 57297 4973
mp 939 57298 4973
subst 51154 5 11473 50402 57299
intro 57300
intro 57301
gen 57302
gen 57303
mp 54904 57275 57304
intro 57305
= 174 1092
imp 57307 89
all 57308
imp 57309 89
+ 1097 17
= 963 57311
imp 57312 89
all 57313
imp 57314 89
imp 57315 89
imp 57310 57316
imp 57317 89
imp 51065 47890
imp 57259 57319
imp 24467 978
imp 31270 57321
all 57322
spec 57323 5 4973
spec 57320 1 57324
mp 2622 57325 4973
mp 2385 57326 4973
subst 57318 5 11473 50402 57327
intro 57328
intro 57329
gen 57330
gen 57331
mp 54900 57306 57332
intro 57333
= 133 695
imp 57335 89
all 57336
imp 57337 89
imp 8560 11250
imp 10014 57339
spec 215 117 4973
spec 57340 524 57341
= 823 6
imp 57343 89
all 57344
imp 57345 89
imp 57346 10014
spec 257 117 4973
spec 57347 524 57348
mp 1618 57349 4973
mp 57338 57342 57350
mp 54896 57351 4973
mp 1209 57334 57352
mp 1778 4973 57353
intro 57354
= 1 173
imp 8176 57356
imp 738 19639
imp 16555 57358
imp 44761 8157
imp 738 757
imp 44766 57361
imp 54942 22153
imp 57363 89
imp 57364 89
imp 44774 57365
imp 57366 89
imp 57367 89
imp 2622 57368
imp 57369 89
imp 57370 89
all 57371
imp 57372 89
imp 57373 89
all 57374
imp 57375 89
imp 57376 89
all 57377
imp 57378 89
imp 44770 57379
imp 44769 57380
all 57381
all 57382
imp 57383 89
imp 57362 57384
imp 57385 89
imp 57386 89
imp 57360 57387
imp 57388 89
imp 57389 89
imp 57359 57390
imp 57391 89
imp 57392 89
imp 57357 57393
imp 57394 89
* 771 762
s 57396
= 7 57397
imp 57398 89
all 57399
imp 57400 89
* 1 57397
+ 57402 5
= 1023 57403
imp 57404 89
all 57405
imp 57406 89
imp 57407 89
imp 57401 57408
imp 57409 89
= 823 57397
imp 57411 89
all 57412
imp 57413 89
+ 57402 369
= 1023 57415
imp 57416 89
all 57417
imp 57418 89
imp 57419 89
imp 57414 57420
imp 57421 89
* 1973 1023
s 57423
= 855 57424
imp 57425 89
all 57426
imp 57427 89
* 1 57424
+ 57429 517
= 979 57430
imp 57431 89
all 57432
imp 57433 89
imp 57434 89
imp 57428 57435
imp 57436 89
= 7 57424
imp 57438 89
all 57439
imp 57440 89
+ 57429 5
= 979 57442
imp 57443 89
all 57444
imp 57445 89
imp 57446 89
imp 57441 57447
imp 57448 89
imp 57449 8580
imp 57437 57450
* 1975 979
s 57452
= 174 57453
imp 57454 89
all 57455
imp 57456 89
* 1 57453
+ 57458 17
= 986 57459
imp 57460 89
all 57461
imp 57462 89
imp 57463 89
imp 57457 57464
imp 57465 89
= 7 57453
imp 57467 89
all 57468
imp 57469 89
+ 57458 5
= 986 57471
imp 57472 89
all 57473
imp 57474 89
imp 57475 89
imp 57470 57476
imp 57477 89
imp 57478 109
imp 57466 57479
all 57480
= 174 51113
imp 57482 89
all 57483
imp 57484 89
+ 51118 17
= 942 57486
imp 57487 89
all 57488
imp 57489 89
imp 57490 89
imp 57485 57491
imp 57492 89
imp 51126 109
imp 57493 57494
all 57495
all 57496
= 949 467
imp 57498 89
all 57499
imp 57500 89
imp 57501 89
imp 465 57502
imp 57503 89
= 949 622
imp 57505 89
all 57506
imp 57507 89
imp 57508 89
imp 621 57509
imp 57510 89
imp 57511 109
imp 57504 57512
all 57513
all 57514
all 57515
spec 635 762 4973
spec 57516 695 57517
spec 57497 524 57518
spec 57481 132 57519
spec 57451 1 57520
mp 57422 57521 4973
subst 51050 117 524 4973 4973
mp 57410 57522 57523
imp 8176 11021
= 369 797
imp 196 57526
imp 16555 57527
imp 196 8281
imp 44761 57529
imp 196 16557
imp 44766 57531
= 3305 17233
imp 57533 89
all 57534
imp 57535 89
+ 17238 979
= 1007 57537
imp 57538 89
all 57539
imp 57540 89
imp 57541 89
imp 57536 57542
imp 57543 89
imp 57544 89
imp 22128 57545
imp 57546 89
imp 57547 89
imp 22116 57548
imp 57549 89
imp 57550 89
imp 22104 57551
imp 57552 89
imp 57553 89
imp 22092 57554
imp 57555 89
imp 57556 89
imp 54942 57557
imp 57558 89
imp 57559 89
imp 44774 57560
imp 57561 89
imp 57562 89
imp 2622 57563
imp 57564 89
imp 57565 89
all 57566
imp 57567 89
imp 57568 89
all 57569
imp 57570 89
imp 57571 89
all 57572
imp 57573 89
imp 37542 57574
imp 44769 57575
all 57576
all 57577
imp 57578 89
imp 57532 57579
imp 57580 89
imp 57581 89
imp 57530 57582
imp 57583 89
imp 57584 89
imp 57528 57585
imp 57586 89
imp 57587 89
imp 57525 57588
imp 57589 89
= 855 47585
imp 57591 89
all 57592
imp 57593 89
+ 47590 517
= 986 57595
imp 57596 89
all 57597
imp 57598 89
imp 57599 89
imp 57594 57600
imp 57601 89
= 2007 47612
imp 57603 89
all 57604
imp 57605 89
+ 47617 524
= 942 57607
imp 57608 89
all 57609
imp 57610 89
imp 57611 89
imp 57606 57612
imp 57613 89
= 517 1
imp 47637 57615
imp 57614 57616
spec 47669 369 47722
spec 57617 5 57618
mp 57602 57619 4973
subst 1893 117 524 4973 4973
mp 50606 57620 57621
imp 196 18854
imp 8337 57526
imp 757 57624
imp 4111 45221
imp 34759 45227
= 17 6
= 855 926
imp 57629 89
all 57630
imp 57631 89
+ 931 517
= 790 57633
imp 57634 89
all 57635
imp 57636 89
imp 57637 89
imp 57632 57638
imp 57639 89
imp 57640 57557
imp 57641 89
imp 57642 89
imp 44774 57643
imp 57644 89
imp 57645 89
imp 2622 57646
imp 57647 89
imp 57648 89
all 57649
imp 57650 89
imp 57651 89
all 57652
imp 57653 89
imp 57654 89
all 57655
imp 57656 89
imp 45230 57657
imp 57628 57658
all 57659
all 57660
imp 57661 89
imp 57627 57662
imp 57663 89
imp 57664 89
imp 57626 57665
imp 57666 89
imp 57667 89
imp 57625 57668
imp 57669 89
imp 57670 89
imp 57623 57671
imp 57672 89
= 2007 47779
imp 57674 89
all 57675
imp 57676 89
+ 47784 524
= 949 57678
imp 57679 89
all 57680
imp 57681 89
imp 57682 89
imp 57677 57683
imp 57684 89
= 772 47806
imp 57686 89
all 57687
imp 57688 89
+ 47811 695
= 1000 57690
imp 57691 89
all 57692
imp 57693 89
imp 57694 89
imp 57689 57695
imp 57696 89
imp 47831 11191
imp 57697 57698
spec 47863 517 47916
spec 57699 17 57700
mp 57685 57701 4973
= 567 1107
imp 57703 89
all 57704
imp 57705 89
+ 1112 132
= 1000 57707
imp 57708 89
all 57709
imp 57710 89
imp 57711 89
imp 57706 57712
imp 57713 89
subst 57714 117 524 4973 4973
mp 50741 57702 57715
imp 16559 57624
= 5141 926
imp 57718 89
all 57719
imp 57720 89
+ 931 942
= 790 57722
imp 57723 89
all 57724
imp 57725 89
imp 57726 89
imp 57721 57727
imp 57728 89
imp 57729 57557
imp 57730 89
imp 57731 89
imp 8304 57732
imp 57733 89
imp 57734 89
imp 688 57735
imp 57736 89
imp 57737 89
all 57738
imp 57739 89
imp 57740 89
all 57741
imp 57742 89
imp 57743 89
all 57744
imp 57745 89
imp 45230 57746
imp 45229 57747
all 57748
all 57749
imp 57750 89
imp 45228 57751
imp 57752 89
imp 57753 89
imp 45222 57754
imp 57755 89
imp 57756 89
imp 57717 57757
imp 57758 89
imp 57759 89
imp 45216 57760
imp 57761 89
+ 0 524
= 50662 1
refl 117
law 57765
subst 7034 117 524 4973 57766
spec 3 524 4973
subst 57764 524 117 57767 57768
= 9683 695
imp 57770 89
all 57771
imp 57772 89
= 132 790
imp 8281 57774
imp 16558 57775
= 3367 1260
imp 57777 89
all 57778
imp 57779 89
+ 1266 986
= 1265 57781
imp 57782 89
all 57783
imp 57784 89
imp 57785 89
imp 57780 57786
imp 57787 89
= 3318 840
imp 57789 89
all 57790
imp 57791 89
+ 845 1023
= 797 57793
imp 57794 89
all 57795
imp 57796 89
imp 57797 89
imp 57792 57798
imp 57799 89
imp 57800 89
imp 1325 57801
imp 57802 89
imp 57803 89
imp 1313 57804
imp 57805 89
imp 57806 89
imp 1298 57807
imp 57808 89
imp 57809 89
imp 1286 57810
imp 57811 89
imp 57812 89
imp 57788 57813
imp 57814 89
imp 57815 89
imp 45109 57816
imp 57817 89
imp 57818 89
imp 39928 57819
imp 57820 89
imp 57821 89
all 57822
imp 57823 89
imp 57824 89
all 57825
imp 57826 89
imp 57827 89
all 57828
imp 57829 89
imp 45105 57830
imp 45104 57831
all 57832
all 57833
imp 57834 89
imp 45103 57835
imp 57836 89
imp 57837 89
imp 45097 57838
imp 57839 89
imp 57840 89
imp 57776 57841
imp 57842 89
imp 57843 89
imp 45091 57844
imp 57845 89
imp 8337 19639
imp 16559 57847
= 5141 21110
imp 57849 89
all 57850
imp 57851 89
+ 21115 942
= 2189 57853
imp 57854 89
all 57855
imp 57856 89
imp 57857 89
imp 57852 57858
imp 57859 89
imp 57860 24679
imp 57861 89
imp 57862 89
imp 48657 57863
imp 57864 89
imp 57865 89
imp 40054 57866
imp 57867 89
imp 57868 89
all 57869
imp 57870 89
imp 57871 89
all 57872
imp 57873 89
imp 57874 89
all 57875
imp 57876 89
imp 45230 57877
imp 45229 57878
all 57879
all 57880
imp 57881 89
imp 45440 57882
imp 57883 89
imp 57884 89
imp 45438 57885
imp 57886 89
imp 57887 89
imp 57848 57888
imp 57889 89
imp 57890 89
imp 45434 57891
imp 57892 89
= 30766 762
imp 57894 89
all 57895
imp 57896 89
imp 38787 55281
all 57898
all 57899
imp 38787 55277
all 57901
all 57902
imp 25623 48388
imp 38787 57904
all 57905
all 57906
imp 57729 22153
imp 57908 89
imp 57909 89
imp 48740 57910
imp 57911 89
imp 57912 89
imp 48736 57913
imp 57914 89
imp 57915 89
all 57916
imp 57917 89
imp 57918 89
all 57919
imp 57920 89
imp 57921 89
all 57922
imp 57923 89
imp 45230 57924
imp 45229 57925
all 57926
all 57927
imp 57928 89
imp 45440 57929
imp 57930 89
imp 57931 89
imp 45438 57932
imp 57933 89
imp 57934 89
imp 57848 57935
imp 57936 89
imp 57937 89
imp 45434 57938
imp 57939 89
imp 57907 57940
imp 57903 57941
imp 57900 57942
imp 57897 57943
imp 57893 57944
imp 16560 19783
= 5303 2191
imp 57947 89
all 57948
imp 57949 89
+ 2197 949
= 2196 57951
imp 57952 89
all 57953
imp 57954 89
imp 57955 89
imp 57950 57956
imp 57957 89
imp 57958 25182
imp 57959 89
imp 57960 89
imp 48780 57961
imp 57962 89
imp 57963 89
imp 40232 57964
imp 57965 89
imp 57966 89
all 57967
imp 57968 89
imp 57969 89
all 57970
imp 57971 89
imp 57972 89
all 57973
imp 57974 89
imp 761 57975
imp 45603 57976
all 57977
all 57978
imp 57979 89
imp 45602 57980
imp 57981 89
imp 57982 89
imp 45597 57983
imp 57984 89
imp 57985 89
imp 57946 57986
imp 57987 89
imp 57988 89
imp 45594 57989
imp 57990 89
= 16729 1023
imp 57992 89
all 57993
imp 57994 89
imp 31270 55418
all 57996
all 57997
imp 31270 54897
all 57999
all 58000
imp 31270 54901
all 58002
all 58003
imp 53158 1479
imp 58005 89
imp 58006 89
imp 48848 58007
imp 58008 89
imp 58009 89
imp 48844 58010
imp 58011 89
imp 58012 89
all 58013
imp 58014 89
imp 58015 89
all 58016
imp 58017 89
imp 58018 89
all 58019
imp 58020 89
imp 761 58021
imp 45603 58022
all 58023
all 58024
imp 58025 89
imp 45602 58026
imp 58027 89
imp 58028 89
imp 45597 58029
imp 58030 89
imp 58031 89
imp 57946 58032
imp 58033 89
imp 58034 89
imp 45594 58035
imp 58036 89
imp 58004 58037
imp 58001 58038
imp 57998 58039
imp 57995 58040
imp 57991 58041
all 58042
imp 53254 25457
imp 58044 89
imp 58045 89
imp 40350 58046
imp 58047 89
imp 58048 89
all 58049
imp 58050 89
imp 58051 89
all 58052
imp 58053 89
imp 58054 89
all 58055
imp 58056 89
imp 761 58057
imp 760 58058
all 58059
all 58060
imp 58061 89
imp 759 58062
imp 58063 89
imp 58064 89
imp 750 58065
imp 58066 89
imp 58067 89
imp 19929 58068
imp 58069 89
imp 58070 89
imp 740 58071
imp 58072 89
+ 979 1
= 58074 979
imp 58075 89
all 58076
imp 58077 89
+ 0 1007
= 174 58079
imp 58080 89
all 58081
imp 58082 89
= 7 58079
imp 58084 89
all 58085
imp 58086 89
imp 58087 21830
imp 58088 89
imp 58089 89
imp 58083 58090
imp 58091 89
imp 58092 89
all 58093
imp 58094 89
imp 58095 89
all 58096
imp 58097 89
imp 58098 89
all 58099
imp 58100 89
imp 761 58101
imp 760 58102
all 58103
all 58104
imp 58105 89
imp 759 58106
imp 58107 89
imp 58108 89
imp 750 58109
imp 58110 89
imp 58111 89
imp 19929 58112
imp 58113 89
imp 58114 89
imp 740 58115
imp 58116 89
imp 55280 58117
imp 55284 58118
imp 55288 58119
imp 58078 58120
imp 58073 58121
all 58122
all 58123
= 133 986
imp 58125 89
all 58126
imp 58127 89
imp 48919 886
imp 58129 89
imp 58130 89
imp 48915 58131
imp 58132 89
imp 58133 89
all 58134
imp 58135 89
imp 58136 89
all 58137
imp 58138 89
imp 58139 89
all 58140
imp 58141 89
imp 761 58142
imp 760 58143
all 58144
all 58145
imp 58146 89
imp 759 58147
imp 58148 89
imp 58149 89
imp 750 58150
imp 58151 89
imp 58152 89
imp 2171 58153
imp 58154 89
imp 58155 89
imp 740 58156
imp 58157 89
imp 55424 58158
imp 55421 58159
imp 55417 58160
imp 58128 58161
imp 2305 58162
all 58163
all 58164
all 58165
imp 924 55513
all 58167
all 58168
imp 924 55285
all 58170
all 58171
imp 924 55281
all 58173
all 58174
imp 20476 48944
imp 58176 89
imp 58177 89
imp 740 58178
imp 58179 89
imp 58175 58180
imp 58172 58181
imp 58169 58182
imp 920 58183
imp 40879 58184
all 58185
all 58186
all 58187
all 58188
* 941 963
s 58190
= 7 58191
imp 58192 89
all 58193
imp 58194 89
* 1 58191
+ 58196 5
= 743 58197
imp 58198 89
all 58199
imp 58200 89
imp 58201 89
imp 58195 58202
imp 58203 89
imp 24467 58204
imp 924 58205
all 58206
all 58207
imp 1045 1353
imp 58209 89
imp 58210 89
imp 1041 58211
imp 58212 89
imp 58213 89
all 58214
imp 58215 89
imp 58216 89
all 58217
imp 58218 89
imp 58219 89
all 58220
imp 58221 89
imp 761 58222
imp 760 58223
all 58224
all 58225
imp 58226 89
imp 759 58227
imp 58228 89
imp 58229 89
imp 750 58230
imp 58231 89
imp 58232 89
imp 20621 58233
imp 58234 89
imp 58235 89
imp 740 58236
imp 58237 89
imp 58208 58238
imp 46188 58239
imp 46169 58240
imp 920 58241
imp 41037 58242
all 58243
all 58244
all 58245
all 58246
all 58247
= 813 1025
imp 58249 89
all 58250
imp 58251 89
imp 58252 89
imp 1022 58253
imp 58254 89
imp 24904 58255
imp 924 58256
all 58257
all 58258
= 773 1083
imp 58260 89
all 58261
imp 58262 89
imp 58263 89
imp 1081 58264
imp 58265 89
= 773 1128
imp 58267 89
all 58268
imp 58269 89
imp 58270 89
imp 1126 58271
imp 58272 89
imp 58273 89
imp 24654 58274
imp 58275 89
imp 58276 89
imp 21138 58277
imp 58278 89
imp 58279 89
imp 58266 58280
imp 58281 89
imp 58282 89
imp 24630 58283
imp 58284 89
imp 58285 89
imp 21123 58286
imp 58287 89
imp 58288 89
imp 1045 58289
imp 58290 89
imp 58291 89
imp 1041 58292
imp 58293 89
imp 58294 89
all 58295
imp 58296 89
imp 58297 89
all 58298
imp 58299 89
imp 58300 89
all 58301
imp 58302 89
imp 761 58303
imp 760 58304
all 58305
all 58306
imp 58307 89
imp 759 58308
imp 58309 89
imp 58310 89
imp 750 58311
imp 58312 89
imp 58313 89
imp 20766 58314
imp 58315 89
imp 58316 89
imp 740 58317
imp 58318 89
imp 58259 58319
imp 55789 58320
imp 46271 58321
imp 920 58322
imp 41098 58323
all 58324
all 58325
all 58326
all 58327
all 58328
all 58329
imp 25261 1032
imp 924 58331
all 58332
all 58333
imp 25157 1136
imp 58335 89
imp 58336 89
imp 25145 58337
imp 58338 89
imp 58339 89
imp 1090 58340
imp 58341 89
imp 58342 89
imp 25121 58343
imp 58344 89
imp 58345 89
imp 25109 58346
imp 58347 89
imp 58348 89
imp 1045 58349
imp 58350 89
imp 58351 89
imp 1041 58352
imp 58353 89
imp 58354 89
all 58355
imp 58356 89
imp 58357 89
all 58358
imp 58359 89
imp 58360 89
all 58361
imp 58362 89
imp 761 58363
imp 760 58364
all 58365
all 58366
imp 58367 89
imp 759 58368
imp 58369 89
imp 58370 89
imp 750 58371
imp 58372 89
imp 58373 89
imp 23989 58374
imp 58375 89
imp 58376 89
imp 740 58377
imp 58378 89
imp 58334 58379
imp 46169 58380
imp 46150 58381
imp 920 58382
imp 41213 58383
all 58384
all 58385
all 58386
all 58387
all 58388
all 58389
all 58390
= 780 988
imp 58392 89
all 58393
imp 58394 89
imp 58395 89
imp 985 58396
imp 58397 89
imp 26111 58398
imp 924 58399
all 58400
all 58401
imp 25599 1032
imp 924 58403
all 58404
all 58405
= 2189 1068
imp 58407 89
all 58408
imp 58409 89
imp 58410 89
imp 1066 58411
imp 58412 89
= 2189 1113
imp 58414 89
all 58415
imp 58416 89
imp 58417 89
imp 1111 58418
imp 58419 89
imp 58420 1136
imp 58421 89
imp 58422 89
imp 25417 58423
imp 58424 89
imp 58425 89
imp 1090 58426
imp 58427 89
imp 58428 89
imp 58413 58429
imp 58430 89
imp 58431 89
imp 25378 58432
imp 58433 89
imp 58434 89
imp 1045 58435
imp 58436 89
imp 58437 89
imp 1041 58438
imp 58439 89
imp 58440 89
all 58441
imp 58442 89
imp 58443 89
all 58444
imp 58445 89
imp 58446 89
all 58447
imp 58448 89
imp 761 58449
imp 760 58450
all 58451
all 58452
imp 58453 89
imp 759 58454
imp 58455 89
imp 58456 89
imp 750 58457
imp 58458 89
imp 58459 89
imp 24067 58460
imp 58461 89
imp 58462 89
imp 740 58463
imp 58464 89
imp 58406 58465
imp 58402 58466
imp 46252 58467
imp 920 58468
imp 41369 58469
all 58470
all 58471
all 58472
all 58473
all 58474
all 58475
all 58476
all 58477
imp 26429 995
imp 924 58479
all 58480
all 58481
imp 2232 1139
imp 58483 89
imp 58484 89
imp 1090 58485
imp 58486 89
imp 58487 89
imp 1075 58488
imp 58489 89
imp 58490 89
imp 2188 58491
imp 58492 89
imp 58493 89
imp 1045 58494
imp 58495 89
imp 58496 89
imp 1041 58497
imp 58498 89
imp 58499 89
all 58500
imp 58501 89
imp 58502 89
all 58503
imp 58504 89
imp 58505 89
all 58506
imp 58507 89
imp 761 58508
imp 760 58509
all 58510
all 58511
imp 58512 89
imp 759 58513
imp 58514 89
imp 58515 89
imp 750 58516
imp 58517 89
imp 58518 89
imp 24159 58519
imp 58520 89
imp 58521 89
imp 740 58522
imp 58523 89
imp 46381 58524
imp 58482 58525
imp 46377 58526
imp 920 58527
imp 41549 58528
all 58529
all 58530
all 58531
all 58532
all 58533
all 58534
all 58535
all 58536
all 58537
= 2196 951
imp 58539 89
all 58540
imp 58541 89
imp 58542 89
imp 948 58543
imp 58544 89
imp 27271 58545
imp 924 58546
all 58547
all 58548
imp 26755 995
imp 924 58550
all 58551
all 58552
= 24156 1053
imp 58554 89
all 58555
imp 58556 89
imp 58557 89
imp 1051 58558
imp 58559 89
= 24156 1098
imp 58561 89
all 58562
imp 58563 89
imp 58564 89
imp 1096 58565
imp 58566 89
imp 58567 1139
imp 58568 89
imp 58569 89
imp 1090 58570
imp 58571 89
imp 58572 89
imp 1075 58573
imp 58574 89
imp 58575 89
imp 58560 58576
imp 58577 89
imp 58578 89
imp 1045 58579
imp 58580 89
imp 58581 89
imp 1041 58582
imp 58583 89
imp 58584 89
all 58585
imp 58586 89
imp 58587 89
all 58588
imp 58589 89
imp 58590 89
all 58591
imp 58592 89
imp 761 58593
imp 760 58594
all 58595
all 58596
imp 58597 89
imp 759 58598
imp 58599 89
imp 58600 89
imp 750 58601
imp 58602 89
imp 58603 89
imp 24251 58604
imp 58605 89
imp 58606 89
imp 740 58607
imp 58608 89
imp 46477 58609
imp 58553 58610
imp 58549 58611
imp 920 58612
imp 41751 58613
all 58614
all 58615
all 58616
all 58617
all 58618
all 58619
all 58620
all 58621
all 58622
all 58623
imp 27505 958
imp 924 58625
all 58626
all 58627
imp 24344 1176
imp 58629 89
imp 58630 89
imp 740 58631
imp 58632 89
imp 46581 58633
imp 46577 58634
imp 58628 58635
imp 920 58636
imp 41953 58637
all 58638
all 58639
all 58640
all 58641
all 58642
all 58643
all 58644
all 58645
all 58646
all 58647
all 58648
= 25749 815
imp 58650 89
all 58651
imp 58652 89
imp 58653 89
imp 812 58654
imp 58655 89
= 25749 863
imp 58657 89
all 58658
imp 58659 89
imp 58660 89
imp 861 58661
imp 58662 89
imp 58663 89
imp 42121 58664
imp 58665 89
imp 58666 89
imp 42109 58667
imp 58668 89
imp 58669 89
imp 58656 58670
imp 58671 89
imp 58672 89
imp 42082 58673
imp 58674 89
imp 58675 89
imp 42070 58676
imp 58677 89
imp 58678 89
imp 770 58679
imp 58680 89
imp 58681 89
imp 766 58682
imp 58683 89
imp 58684 89
all 58685
imp 58686 89
imp 58687 89
all 58688
imp 58689 89
imp 58690 89
all 58691
imp 58692 89
imp 761 58693
imp 760 58694
all 58695
all 58696
imp 58697 89
imp 759 58698
imp 58699 89
imp 58700 89
imp 750 58701
imp 58702 89
imp 58703 89
imp 25574 58704
imp 58705 89
imp 58706 89
imp 740 58707
imp 58708 89
imp 27711 958
imp 924 58710
all 58711
all 58712
= 24248 1009
imp 58714 89
all 58715
imp 58716 89
imp 58717 89
imp 1006 58718
imp 58719 89
imp 58720 1032
imp 924 58721
all 58722
all 58723
imp 25574 1176
imp 58725 89
imp 58726 89
imp 740 58727
imp 58728 89
imp 58724 58729
imp 46657 58730
imp 58713 58731
imp 920 58732
imp 58709 58733
all 58734
all 58735
all 58736
all 58737
all 58738
all 58739
all 58740
all 58741
all 58742
all 58743
all 58744
all 58745
imp 42417 871
imp 58747 89
imp 58748 89
imp 42405 58749
imp 58750 89
imp 58751 89
imp 822 58752
imp 58753 89
imp 58754 89
imp 42378 58755
imp 58756 89
imp 58757 89
imp 42366 58758
imp 58759 89
imp 58760 89
imp 770 58761
imp 58762 89
imp 58763 89
imp 766 58764
imp 58765 89
imp 58766 89
all 58767
imp 58768 89
imp 58769 89
all 58770
imp 58771 89
imp 58772 89
all 58773
imp 58774 89
imp 761 58775
imp 760 58776
all 58777
all 58778
imp 58779 89
imp 759 58780
imp 58781 89
imp 58782 89
imp 750 58783
imp 58784 89
imp 58785 89
imp 25752 58786
imp 58787 89
imp 58788 89
imp 740 58789
imp 58790 89
imp 25752 1176
imp 58792 89
imp 58793 89
imp 740 58794
imp 58795 89
imp 1036 58796
imp 46745 58797
imp 46741 58798
imp 920 58799
imp 58791 58800
all 58801
all 58802
all 58803
all 58804
all 58805
all 58806
all 58807
all 58808
all 58809
all 58810
all 58811
all 58812
all 58813
= 26995 799
imp 58815 89
all 58816
imp 58817 89
imp 58818 89
imp 796 58819
imp 58820 89
= 26995 846
imp 58822 89
all 58823
imp 58824 89
imp 58825 89
imp 844 58826
imp 58827 89
imp 58828 871
imp 58829 89
imp 58830 89
imp 42669 58831
imp 58832 89
imp 58833 89
imp 822 58834
imp 58835 89
imp 58836 89
imp 58821 58837
imp 58838 89
imp 58839 89
imp 42630 58840
imp 58841 89
imp 58842 89
imp 770 58843
imp 58844 89
imp 58845 89
imp 766 58846
imp 58847 89
imp 58848 89
all 58849
imp 58850 89
imp 58851 89
all 58852
imp 58853 89
imp 58854 89
all 58855
imp 58856 89
imp 761 58857
imp 760 58858
all 58859
all 58860
imp 58861 89
imp 759 58862
imp 58863 89
imp 58864 89
imp 750 58865
imp 58866 89
imp 58867 89
imp 26086 58868
imp 58869 89
imp 58870 89
imp 740 58871
imp 58872 89
= 26083 971
imp 58874 89
all 58875
imp 58876 89
imp 58877 89
imp 969 58878
imp 58879 89
imp 58880 995
imp 924 58881
all 58882
all 58883
imp 1036 56213
imp 58884 58885
imp 46834 58886
imp 920 58887
imp 58873 58888
all 58889
all 58890
all 58891
all 58892
all 58893
all 58894
all 58895
all 58896
all 58897
all 58898
all 58899
all 58900
all 58901
all 58902
imp 42962 874
imp 58904 89
imp 58905 89
imp 822 58906
imp 58907 89
imp 58908 89
imp 806 58909
imp 58910 89
imp 58911 89
imp 42923 58912
imp 58913 89
imp 58914 89
imp 770 58915
imp 58916 89
imp 58917 89
imp 766 58918
imp 58919 89
imp 58920 89
all 58921
imp 58922 89
imp 58923 89
all 58924
imp 58925 89
imp 58926 89
all 58927
imp 58928 89
imp 761 58929
imp 760 58930
all 58931
all 58932
imp 58933 89
imp 759 58934
imp 58935 89
imp 58936 89
imp 750 58937
imp 58938 89
imp 58939 89
imp 26404 58940
imp 58941 89
imp 58942 89
imp 740 58943
imp 58944 89
imp 1036 56305
imp 999 58946
imp 46920 58947
imp 920 58948
imp 58945 58949
all 58950
all 58951
all 58952
all 58953
all 58954
all 58955
all 58956
all 58957
all 58958
all 58959
all 58960
all 58961
all 58962
all 58963
all 58964
= 27873 782
imp 58966 89
all 58967
imp 58968 89
imp 58969 89
imp 779 58970
imp 58971 89
= 27873 831
imp 58973 89
all 58974
imp 58975 89
imp 58976 89
imp 829 58977
imp 58978 89
imp 58979 874
imp 58980 89
imp 58981 89
imp 822 58982
imp 58983 89
imp 58984 89
imp 806 58985
imp 58986 89
imp 58987 89
imp 58972 58988
imp 58989 89
imp 58990 89
imp 770 58991
imp 58992 89
imp 58993 89
imp 766 58994
imp 58995 89
imp 58996 89
all 58997
imp 58998 89
imp 58999 89
all 59000
imp 59001 89
imp 59002 89
all 59003
imp 59004 89
imp 761 59005
imp 760 59006
all 59007
all 59008
imp 59009 89
imp 759 59010
imp 59011 89
imp 59012 89
imp 750 59013
imp 59014 89
imp 59015 89
imp 26730 59016
imp 59017 89
imp 59018 89
imp 740 59019
imp 59020 89
= 27243 932
imp 59022 89
all 59023
imp 59024 89
imp 59025 89
imp 930 59026
imp 59027 89
imp 59028 958
imp 924 59029
all 59030
all 59031
imp 999 56373
imp 59032 59033
imp 920 59034
imp 59021 59035
all 59036
all 59037
all 59038
all 59039
all 59040
all 59041
all 59042
all 59043
all 59044
all 59045
all 59046
all 59047
all 59048
all 59049
all 59050
all 59051
imp 999 56466
imp 962 59053
imp 920 59054
imp 28095 59055
all 59056
all 59057
all 59058
all 59059
all 59060
all 59061
all 59062
all 59063
all 59064
all 59065
all 59066
all 59067
all 59068
all 59069
all 59070
all 59071
all 59072
spec 1204 790 4973
spec 59073 813 59074
spec 59052 743 59075
spec 58965 963 59076
spec 58903 1007 59077
spec 58814 1000 59078
spec 58746 949 59079
spec 58649 942 59080
spec 58624 986 59081
spec 58538 979 59082
spec 58478 1023 59083
spec 58391 762 59084
spec 58330 695 59085
spec 58248 0 59086
spec 58189 524 59087
spec 58166 524 59088
spec 58124 517 59089
spec 58043 369 59090
spec 57945 132 59091
mp 57846 59092 4973
spec 97 524 4973
mp 57773 59093 59094
mp 54900 59095 57332
mp 54904 59096 57304
mp 54908 59097 57273
subst 57762 57763 117 57769 59098
subst 57673 517 17 57716 59099
subst 57590 369 5 57622 59100
subst 57395 132 1 57524 59101
mp 1778 4973 59102
intro 59103
mp 54896 57355 59104
intro 59105
dne 59106
intro 59107
intro 59108
intro 59109
intro 59110
gen 59111
gen 59112
gen 59113
gen 59114
intro 59115
intro 59116
intro 59117
intro 59118
intro 59119
intro 59120
intro 59121
intro 59122
gen 59123
gen 59124
gen 59125
gen 59126
gen 59127
gen 59128
gen 59129
gen 59130
gen 59131
gen 59132
gen 59133
gen 59134
gen 59135
gen 59136
gen 59137
gen 59138
gen 59139
mp 1811 54894 59140
intro 59141
mp 740 4973 4973
mp 746 4973 4973
mp 750 4973 4973
mp 759 4973 4973
= 369 173
= 1974 21392
imp 59148 89
all 59149
imp 59150 89
+ 21397 762
= 1258 59152
imp 59153 89
all 59154
imp 59155 89
imp 59156 89
imp 59151 59157
imp 59158 89
= 2007 21786
imp 59160 89
all 59161
imp 59162 89
+ 21791 524
= 790 59164
imp 59165 89
all 59166
imp 59167 89
imp 59168 89
imp 59163 59169
imp 59170 89
imp 59171 89
imp 21447 59172
imp 59173 89
imp 59174 89
imp 25441 59175
imp 59176 89
imp 59177 89
imp 40911 59178
imp 59179 89
imp 59180 89
imp 21417 59181
imp 59182 89
imp 59183 89
imp 59159 59184
imp 59185 89
imp 59186 89
imp 44774 59187
imp 59188 89
imp 59189 89
imp 2622 59190
imp 59191 89
imp 59192 89
all 59193
imp 59194 89
imp 59195 89
all 59196
imp 59197 89
imp 59198 89
all 59199
imp 59200 89
imp 44770 59201
imp 59147 59202
= 3318 1260
imp 59204 89
all 59205
imp 59206 89
+ 1266 1023
= 1265 59208
imp 59209 89
all 59210
imp 59211 89
imp 59212 89
imp 59207 59213
imp 59214 89
= 772 840
imp 59216 89
all 59217
imp 59218 89
+ 845 695
= 797 59220
imp 59221 89
all 59222
imp 59223 89
imp 59224 89
imp 59219 59225
imp 59226 89
imp 59227 89
imp 1325 59228
imp 59229 89
imp 59230 89
imp 1313 59231
imp 59232 89
imp 59233 89
imp 1298 59234
imp 59235 89
imp 59236 89
imp 1286 59237
imp 59238 89
imp 59239 89
imp 59215 59240
imp 59241 89
imp 59242 89
imp 44880 59243
imp 59244 89
imp 59245 89
imp 38787 59246
imp 59247 89
imp 59248 89
all 59249
imp 59250 89
imp 59251 89
all 59252
imp 59253 89
imp 59254 89
all 59255
imp 59256 89
imp 11021 59257
imp 44876 59258
all 59259
spec 59260 5 4973
spec 59203 1 59261
mp 760 59262 4973
mp 761 59263 4973
+ 986 1023
= 174 59265
imp 59266 89
all 59267
imp 59268 89
= 7 59265
imp 59270 89
all 59271
imp 59272 89
= 823 1002
imp 59274 89
all 59275
imp 59276 89
+ 1008 369
= 1007 59278
imp 59279 89
all 59280
imp 59281 89
imp 59282 89
imp 59277 59283
imp 59284 89
imp 21814 44802
imp 59286 89
imp 59287 89
imp 24780 59288
imp 59289 89
imp 59290 89
imp 59285 59291
imp 59292 89
imp 59293 89
imp 44786 59294
imp 59295 89
imp 59296 89
imp 59273 59297
imp 59298 89
imp 59299 89
imp 59269 59300
imp 59301 89
imp 59302 89
all 59303
imp 59304 89
imp 59305 89
all 59306
imp 59307 89
imp 59308 89
all 59309
imp 59310 89
+ 942 979
= 174 59312
imp 59313 89
all 59314
imp 59315 89
= 7 59312
imp 59317 89
all 59318
imp 59319 89
= 855 1047
imp 59321 89
all 59322
imp 59323 89
+ 1052 517
= 963 59325
imp 59326 89
all 59327
imp 59328 89
imp 59329 89
imp 59324 59330
imp 59331 89
= 2007 857
imp 59333 89
all 59334
imp 59335 89
+ 862 524
= 813 59337
imp 59338 89
all 59339
imp 59340 89
imp 59341 89
imp 59336 59342
imp 59343 89
imp 59344 44908
imp 59345 89
imp 59346 89
imp 1696 59347
imp 59348 89
imp 59349 89
imp 59332 59350
imp 59351 89
imp 59352 89
imp 44892 59353
imp 59354 89
imp 59355 89
imp 59320 59356
imp 59357 89
imp 59358 89
imp 59316 59359
imp 59360 89
imp 59361 89
all 59362
imp 59363 89
imp 59364 89
all 59365
imp 59366 89
imp 59367 89
all 59368
imp 59369 89
+ 949 986
= 174 59371
imp 59372 89
all 59373
imp 59374 89
= 7 59371
imp 59376 89
all 59377
imp 59378 89
= 2007 965
imp 59380 89
all 59381
imp 59382 89
+ 970 524
= 743 59384
imp 59385 89
all 59386
imp 59387 89
imp 59388 89
imp 59383 59389
imp 59390 89
= 772 21786
imp 59392 89
all 59393
imp 59394 89
+ 21791 695
= 790 59396
imp 59397 89
all 59398
imp 59399 89
imp 59400 89
imp 59395 59401
imp 59402 89
imp 59403 45029
imp 59404 89
imp 59405 89
imp 22104 59406
imp 59407 89
imp 59408 89
imp 59391 59409
imp 59410 89
imp 59411 89
imp 45013 59412
imp 59413 89
imp 59414 89
imp 59379 59415
imp 59416 89
imp 59417 89
imp 59375 59418
imp 59419 89
imp 59420 89
all 59421
imp 59422 89
imp 59423 89
all 59424
imp 59425 89
imp 59426 89
all 59427
imp 59428 89
= 823 1062
imp 59430 89
all 59431
imp 59432 89
+ 1067 369
= 1000 59434
imp 59435 89
all 59436
imp 59437 89
imp 59438 89
imp 59433 59439
imp 59440 89
imp 1105 44905
imp 59442 89
imp 59443 89
imp 59344 59444
imp 59445 89
imp 59446 89
imp 59441 59447
imp 59448 89
imp 59449 89
imp 59332 59450
imp 59451 89
imp 59452 89
imp 44892 59453
imp 59454 89
imp 59455 89
imp 59320 59456
imp 59457 89
imp 59458 89
imp 59316 59459
imp 59460 89
imp 59461 89
all 59462
imp 59463 89
imp 59464 89
all 59465
imp 59466 89
spec 59427 17 4973
+ 986 117
s 59469
+ 59470 1
= 59471 59265
imp 59472 89
all 59473
imp 59474 89
* 59470 963
s 59476
= 1974 59477
imp 59478 89
all 59479
imp 59480 89
* 1 59477
+ 59482 762
= 743 59483
imp 59484 89
all 59485
imp 59486 89
imp 59487 89
imp 59481 59488
imp 59489 89
* 59470 1000
s 59491
= 823 59492
imp 59493 89
all 59494
imp 59495 89
* 1 59492
+ 59497 369
= 1007 59498
imp 59499 89
all 59500
imp 59501 89
imp 59502 89
imp 59496 59503
imp 59504 89
* 59470 942
s 59506
= 567 59507
imp 59508 89
all 59509
imp 59510 89
* 1 59507
+ 59512 132
= 949 59513
imp 59514 89
all 59515
imp 59516 89
imp 59517 89
imp 59511 59518
imp 59519 89
imp 50981 44799
imp 59521 89
imp 59522 89
imp 21814 59523
imp 59524 89
imp 59525 89
imp 59520 59526
imp 59527 89
imp 59528 89
imp 59505 59529
imp 59530 89
imp 59531 89
imp 59490 59532
imp 59533 89
imp 59534 89
imp 59273 59535
imp 59536 89
imp 59537 89
imp 59475 59538
imp 59539 89
imp 59540 89
all 59541
imp 59542 89
spec 59465 30791 4973
= 30896 1037
imp 59545 89
all 59546
imp 59547 89
+ 51821 1
= 59549 1037
imp 59550 89
all 59551
imp 59552 89
* 30895 1007
s 59554
= 772 59555
imp 59556 89
all 59557
imp 59558 89
* 1 59555
+ 59560 695
= 963 59561
imp 59562 89
all 59563
imp 59564 89
imp 59565 89
imp 59559 59566
imp 59567 89
* 30895 949
s 59569
= 567 59570
imp 59571 89
all 59572
imp 59573 89
* 1 59570
+ 59575 132
= 1000 59576
imp 59577 89
all 59578
imp 59579 89
imp 59580 89
imp 59574 59581
imp 59582 89
* 30895 986
s 59584
= 670 59585
imp 59586 89
all 59587
imp 59588 89
* 1 59585
+ 59590 117
= 942 59591
imp 59592 89
all 59593
imp 59594 89
imp 59595 89
imp 59589 59596
imp 59597 89
* 51821 1007
s 59599
= 823 59600
imp 59601 89
all 59602
imp 59603 89
* 1 59600
+ 59605 369
= 963 59606
imp 59607 89
all 59608
imp 59609 89
imp 59610 89
imp 59604 59611
imp 59612 89
* 51821 949
s 59614
= 670 59615
imp 59616 89
all 59617
imp 59618 89
* 1 59615
+ 59620 117
= 1000 59621
imp 59622 89
all 59623
imp 59624 89
imp 59625 89
imp 59619 59626
imp 59627 89
* 51821 986
s 59629
= 855 59630
imp 59631 89
all 59632
imp 59633 89
* 1 59630
+ 59635 517
= 942 59636
imp 59637 89
all 59638
imp 59639 89
imp 59640 89
imp 59634 59641
imp 59642 89
imp 59643 89
imp 59628 59644
imp 59645 89
imp 59646 89
imp 59613 59647
imp 59648 89
imp 59649 89
imp 59598 59650
imp 59651 89
imp 59652 89
imp 59583 59653
imp 59654 89
imp 59655 89
imp 59568 59656
imp 59657 89
imp 59658 89
imp 59553 59659
imp 59660 89
imp 59661 89
imp 59548 59662
imp 59663 89
spec 59541 16729 4973
+ 17 979
s 59666
+ 59667 1
= 59668 1037
imp 59669 89
all 59670
imp 59671 89
= 30896 59667
imp 59673 89
all 59674
imp 59675 89
+ 117 986
s 59677
= 59471 59678
imp 59679 89
all 59680
imp 59681 89
+ 59678 1
= 59683 5
imp 59684 89
all 59685
imp 59686 89
= 59471 5
imp 59688 89
all 59689
imp 59690 89
imp 59687 59691
imp 59682 59692
+ 1023 695
+ 942 132
s 59695
+ 59696 1
= 59697 17
imp 59698 89
all 59699
imp 59700 89
= 59697 5
imp 59702 89
all 59703
imp 59704 89
imp 113 59705
imp 59701 59706
all 59707
+ 5 1023
s 59709
s 30791
spec 130 59711 4973
spec 59708 59710 59712
spec 59693 59694 59713
= 59711 59710
= 30895 1
imp 59716 59691
spec 115 59711 4973
spec 59717 59710 59718
+ 51 59709
= 1 59667
= 59667 1
+ 59709 51
+ 59666 51
= 59724 1
+ 5 16714
spec 7270 1023 7276
+ 5 16726
+ 17 51839
= 59729 25
+ 1 979
= 58074 59731
spec 15 1023 4973
spec 59732 51 59733
refl 59728
law 59735
subst 59730 16726 16714 59734 59736
+ 59666 1
+ 17 58074
= 59738 59739
spec 7390 1023 7391
spec 59740 51 59741
subst 59725 59728 59726 59737 59742
subst 59725 59726 59720 59727 59743
= 1 59724
+ 59709 0
s 59746
+ 59666 0
s 59748
= 59749 198
add0 59709
law 59751
refl 59747
law 59753
subst 59750 59746 59709 59752 59754
addS 59709 0
law 59756
subst 59725 59747 59710 59755 59757
refl 59723
law 59759
subst 59745 59723 59710 59758 59760
subst 59722 59723 59720 59744 59761
refl 59710
law 59763
subst 59721 59710 59720 59762 59764
= 30895 198
spec 59732 5 59733
refl 59711
law 59768
subst 59766 30791 59709 59767 59769
subst 59716 59710 59723 59761 59770
subst 59716 59723 59720 59744 59771
subst 59716 59720 59710 59765 59772
mp 59715 59719 59773
mp 59676 59714 59774
+ 762 979
+ 59776 1
= 59777 1037
imp 59778 89
all 59779
imp 59780 89
= 59668 59776
imp 59782 89
all 59783
imp 59784 89
+ 1023 986
= 59683 59786
imp 59787 89
all 59788
imp 59789 89
+ 59786 1
= 59791 5
imp 59792 89
all 59793
imp 59794 89
imp 59795 59687
imp 59790 59796
+ 132 942
s 59798
+ 59799 1
= 59800 17
imp 59801 89
all 59802
imp 59803 89
= 59800 5
imp 59805 89
all 59806
imp 59807 89
imp 113 59808
imp 59804 59809
all 59810
+ 695 1023
spec 130 59710 4973
spec 59811 59812 59813
spec 59797 59694 59814
= 670 1023
imp 59816 89
all 59817
imp 59818 89
= 51675 5
imp 59820 89
all 59821
imp 59822 89
= 59683 30791
imp 59824 89
all 59825
imp 59826 89
imp 59823 59827
imp 59819 59828
= 727 30883
imp 59830 89
all 59831
imp 59832 89
imp 113 59833
imp 40856 59834
all 59835
spec 51960 695 51961
spec 59836 1023 59837
spec 59829 1023 59838
mp 766 59839 4973
spec 97 1023 4973
mp 58078 59840 59841
mp 59785 59815 59842
= 59812 59694
= 59776 1
imp 59845 59795
spec 115 59812 4973
spec 59846 59694 59847
= 1 1037
spec 59732 695 59733
refl 59694
law 59851
subst 59849 59694 59812 59850 59852
mp 59844 59848 59853
mp 59781 59843 59854
mp 59672 59775 59855
mp 59548 4973 59856
+ 51820 1
= 59858 1037
imp 59859 89
all 59860
imp 59861 89
= 59549 51820
imp 59863 89
all 59864
imp 59865 89
= 51779 5
imp 59867 89
all 59868
imp 59869 89
= 30911 5
imp 59871 89
all 59872
imp 59873 89
imp 59870 59874
imp 51787 59875
= 51738 17
imp 59877 89
all 59878
imp 59879 89
imp 113 51802
imp 59880 59881
all 59882
s 16730
s 16729
spec 130 59885 4973
spec 59883 59884 59886
spec 59876 59694 59887
= 59885 59884
= 51821 1
imp 59890 59874
spec 115 59885 4973
spec 59891 59884 59892
+ 51 16730
= 1 51820
= 51820 1
+ 16730 51
= 51833 1
+ 1 16714
spec 6541 1023 6543
+ 1 16726
= 51840 8
refl 59901
law 59903
subst 59902 16726 16714 59734 59904
+ 51819 1
+ 5 58074
= 59906 59907
spec 22 1023 6613
spec 59908 51 59909
subst 59898 59901 59899 59905 59910
subst 59898 59899 59894 59900 59911
= 1 51833
+ 16730 0
s 59914
= 51860 198
add0 16730
law 59917
refl 59915
law 59919
subst 59916 59914 16730 59918 59920
addS 16730 0
law 59922
subst 59898 59915 59884 59921 59923
refl 59897
law 59925
subst 59913 59897 59884 59924 59926
subst 59896 59897 59894 59912 59927
refl 59884
law 59929
subst 59895 59884 59894 59928 59930
= 51821 198
spec 59732 1 59733
refl 59885
law 59934
subst 59932 16729 16730 59933 59935
subst 59890 59884 59897 59927 59936
subst 59890 59897 59894 59912 59937
subst 59890 59894 59884 59931 59938
mp 59889 59893 59939
mp 59866 59888 59940
= 59858 59776
imp 59942 89
all 59943
imp 59944 89
= 51779 59786
imp 59946 89
all 59947
imp 59948 89
imp 59795 59870
imp 59949 59950
= 51794 17
imp 59952 89
all 59953
imp 59954 89
imp 113 51798
imp 59955 59956
all 59957
spec 130 59884 4973
spec 59958 59812 59959
spec 59951 59694 59960
= 51779 30791
imp 59962 89
all 59963
imp 59964 89
imp 59823 59965
imp 2622 59966
+ 18672 1
= 59968 30883
imp 59969 89
all 59970
imp 59971 89
imp 113 59972
imp 57259 59973
all 59974
spec 736 1 4973
spec 735 695 59976
spec 59975 1023 59977
spec 59967 1023 59978
mp 770 59979 4973
mp 58078 59980 59841
mp 59945 59961 59981
mp 59781 59982 59854
mp 59862 59941 59983
mp 59553 4973 59984
= 7 59477
imp 59986 89
all 59987
imp 59988 89
+ 59482 5
= 743 59990
imp 59991 89
all 59992
imp 59993 89
imp 59994 89
imp 59989 59995
imp 59996 89
imp 56909 59997
imp 57259 59998
spec 45507 5 4973
spec 59999 524 60000
= 30766 1023
imp 60002 89
all 60003
imp 60004 89
= 16729 5
imp 60006 89
all 60007
imp 60008 89
imp 60009 7497
imp 59819 60010
spec 9803 695 9804
spec 60011 762 60012
mp 766 60013 4973
mp 60005 60014 4973
mp 2622 60001 60015
mp 789 60016 4973
mp 59568 4973 60017
= 7 59492
imp 60019 89
all 60020
imp 60021 89
+ 59497 5
= 1007 60023
imp 60024 89
all 60025
imp 60026 89
imp 60027 89
imp 60022 60028
imp 60029 89
imp 56939 60030
imp 57259 60031
spec 45526 5 4973
spec 60032 117 60033
mp 2622 60034 60015
mp 806 60035 4973
mp 59583 4973 60036
= 7 59507
imp 60038 89
all 60039
imp 60040 89
+ 59512 5
= 949 60042
imp 60043 89
all 60044
imp 60045 89
imp 60046 89
imp 60041 60047
imp 60048 89
imp 56879 60049
imp 57259 60050
spec 45545 5 4973
spec 60051 17 60052
mp 2622 60053 60015
mp 822 60054 4973
mp 59598 4973 60055
spec 45507 1 4973
spec 45356 132 60057
imp 60009 191
imp 2622 60059
spec 9858 695 9859
spec 60060 762 60061
mp 770 60062 4973
mp 60005 60063 4973
mp 44774 60058 60064
mp 838 60065 4973
mp 59613 4973 60066
spec 45526 1 4973
spec 45337 17 60068
mp 44774 60069 60064
mp 853 60070 4973
mp 59628 4973 60071
spec 45545 1 4973
spec 45318 369 60073
mp 44774 60074 60064
mp 870 60075 4973
mp 59643 60072 60076
intro 60077
mp 59646 60067 60078
intro 60079
mp 59649 60056 60080
intro 60081
mp 59652 60037 60082
intro 60083
mp 59655 60018 60084
intro 60085
mp 59658 59985 60086
intro 60087
mp 59661 59857 60088
intro 60089
mp 59664 59665 60090
intro 60091
mp 59543 59544 60092
intro 60093
mp 59467 59468 60094
intro 60095
intro 60096
mp 870 4973 4973
intro 60098
intro 60099
mp 872 4973 60100
intro 60101
dne 60102
mp 870 60097 60103
intro 60104
mp 853 4973 4973
intro 60106
intro 60107
mp 872 4973 60108
intro 60109
dne 60110
mp 853 60105 60111
intro 60112
mp 873 4973 4973
intro 60114
intro 60115
mp 875 4973 60116
intro 60117
dne 60118
mp 873 60113 60119
intro 60120
mp 838 4973 4973
intro 60122
intro 60123
mp 875 4973 60124
intro 60125
dne 60126
mp 838 60121 60127
intro 60128
mp 876 4973 4973
intro 60130
intro 60131
mp 878 4973 60132
intro 60133
dne 60134
mp 876 60129 60135
intro 60136
mp 822 4973 4973
intro 60138
intro 60139
mp 878 4973 60140
intro 60141
dne 60142
mp 822 60137 60143
intro 60144
mp 879 4973 4973
intro 60146
intro 60147
mp 881 4973 60148
intro 60149
dne 60150
mp 879 60145 60151
intro 60152
mp 806 4973 4973
intro 60154
intro 60155
mp 881 4973 60156
intro 60157
dne 60158
mp 806 60153 60159
intro 60160
mp 882 4973 4973
intro 60162
intro 60163
mp 884 4973 60164
intro 60165
dne 60166
mp 882 60161 60167
intro 60168
mp 789 4973 4973
intro 60170
intro 60171
mp 884 4973 60172
intro 60173
dne 60174
mp 789 60169 60175
intro 60176
mp 885 4973 4973
intro 60178
intro 60179
mp 887 4973 60180
intro 60181
dne 60182
mp 885 60177 60183
intro 60184
mp 770 4973 4973
intro 60186
intro 60187
mp 887 4973 60188
intro 60189
dne 60190
mp 770 60185 60191
intro 60192
mp 888 4973 4973
intro 60194
intro 60195
mp 890 4973 60196
intro 60197
dne 60198
mp 888 60193 60199
intro 60200
mp 766 4973 4973
intro 60202
intro 60203
mp 890 4973 60204
intro 60205
dne 60206
mp 766 60201 60207
intro 60208
mp 891 60209 4973
mp 59429 4973 60210
intro 60211
gen 60212
mp 893 4973 60213
intro 60214
dne 60215
mp 59370 4973 60216
intro 60217
gen 60218
mp 896 4973 60219
intro 60220
dne 60221
mp 59311 4973 60222
intro 60223
gen 60224
mp 899 59264 60225
intro 60226
dne 60227
intro 60228
intro 60229
gen 60230
gen 60231
mp 1169 59146 60232
intro 60233
mp 1172 59145 60234
intro 60235
mp 1175 59144 60236
intro 60237
mp 1178 59143 60238
intro 60239
intro 60240
mp 904 4973 4973
intro 60242
intro 60243
mp 906 4973 60244
intro 60245
dne 60246
mp 904 60241 60247
intro 60248
intro 59146
intro 60250
mp 906 4973 60251
intro 60252
dne 60253
mp 759 60249 60254
intro 60255
mp 907 4973 4973
intro 60257
intro 60258
mp 909 4973 60259
intro 60260
dne 60261
mp 907 60256 60262
intro 60263
intro 59145
intro 60265
mp 909 4973 60266
intro 60267
dne 60268
mp 750 60264 60269
intro 60270
mp 910 4973 4973
intro 60272
intro 60273
mp 912 4973 60274
intro 60275
dne 60276
mp 910 60271 60277
intro 60278
intro 59144
intro 60280
mp 912 4973 60281
intro 60282
dne 60283
mp 746 60279 60284
intro 60285
mp 913 4973 4973
intro 60287
intro 60288
mp 915 4973 60289
intro 60290
dne 60291
mp 913 60286 60292
intro 60293
intro 59143
intro 60295
mp 915 4973 60296
intro 60297
dne 60298
mp 740 60294 60299
intro 60300
mp 916 60301 4973
intro 60302
intro 60303
intro 60304
intro 60305
intro 60306
gen 60307
gen 60308
gen 60309
gen 60310
gen 60311
gen 60312
gen 60313
gen 60314
gen 60315
gen 60316
gen 60317
gen 60318
gen 60319
gen 60320
gen 60321
gen 60322
gen 60323
gen 60324
gen 60325
mp 1205 59142 60326
intro 60327
= 51262 140
imp 60329 89
all 60330
imp 60331 89
= 727 51261
imp 60333 89
all 60334
imp 60335 89
+ 369 117
s 60337
+ 60338 1
= 60339 51277
imp 60340 89
all 60341
imp 60342 89
= 60339 5
imp 60344 89
all 60345
imp 60346 89
imp 51286 60347
imp 60343 60348
+ 517 132
s 60350
+ 60351 1
= 60352 17
imp 60353 89
all 60354
imp 60355 89
= 60352 5
imp 60357 89
all 60358
imp 60359 89
imp 113 60360
imp 60356 60361
all 60362
spec 130 2109 4973
spec 60363 51229 60364
spec 60349 25 60365
= 2109 51229
= 726 1
imp 60368 60347
spec 115 2109 4973
spec 60369 51229 60370
= 1 51261
s 133
= 567 60373
spec 11 117 4973
spec 60374 5 60375
refl 51229
law 60377
subst 60372 51229 2109 60376 60378
mp 60367 60371 60379
mp 60336 60366 60380
= 823 132
imp 60382 89
all 60383
imp 60384 89
= 51278 10015
imp 60386 89
all 60387
imp 60388 89
imp 126 60389
imp 60385 60390
= 855 369
imp 60392 89
all 60393
imp 60394 89
+ 854 17
+ 60396 1
= 60397 480
imp 60398 89
all 60399
imp 60400 89
imp 113 60401
imp 60395 60402
all 60403
= 2007 117
imp 60405 89
all 60406
imp 60407 89
+ 2006 17
+ 60409 1
= 60410 140
imp 60411 89
all 60412
imp 60413 89
imp 113 60414
imp 60408 60415
all 60416
all 60417
spec 149 288 4973
spec 60418 17 60419
spec 60404 5 60420
spec 60391 1 60421
mp 725 60422 4973
mp 113 60423 4973
mp 60332 60381 60424
intro 60425
intro 60426
gen 60427
gen 60428
gen 60429
gen 60430
mp 737 60328 60431
intro 60432
imp 368 273
imp 234 60434
all 60435
= 10027 5
imp 60437 89
all 60438
imp 60439 89
imp 60440 89
imp 60436 60441
imp 60442 89
imp 60443 89
imp 234 60444
imp 60445 89
imp 60446 89
all 60447
+ 517 117
+ 60449 1
= 60450 5
imp 60451 89
all 60452
imp 60453 89
imp 60454 89
imp 276 60455
imp 60456 89
imp 60457 89
imp 234 60458
imp 60459 89
imp 60460 89
all 60461
imp 60462 89
spec 286 118 4973
spec 60463 5 60464
imp 924 51561
all 60466
all 60467
imp 60468 89
imp 2937 60469
imp 60470 89
imp 60471 89
all 60472
imp 60473 89
imp 60474 89
all 60475
imp 60476 89
imp 704 655
imp 688 60478
all 60479
all 60480
imp 60481 89
all 60482
imp 44752 273
imp 234 60484
all 60485
imp 3928 655
imp 924 60487
all 60488
all 60489
imp 60490 89
all 60491
imp 60492 89
imp 11065 60493
imp 60486 60494
imp 234 60495
= 9628 5
imp 60497 89
all 60498
imp 60499 89
imp 1546 655
imp 516 60501
all 60502
all 60503
imp 60504 89
all 60505
imp 60506 89
imp 60500 60507
imp 276 60508
imp 234 60509
all 60510
= 979 526
imp 60512 89
all 60513
imp 60514 89
imp 60515 89
imp 523 60516
imp 60517 89
imp 60518 655
imp 516 60519
all 60520
all 60521
imp 60522 89
all 60523
imp 60524 89
imp 39070 60525
imp 276 60526
imp 234 60527
all 60528
all 60529
spec 668 132 4973
spec 60530 117 60531
spec 60511 17 60532
spec 60496 1 60533
mp 234 60534 4973
mp 60436 60535 4973
= 9369 10026
imp 60537 89
all 60538
imp 60539 89
= 9381 60449
imp 60541 89
all 60542
imp 60543 89
imp 60454 11065
imp 60544 60545
= 9628 17
imp 60547 89
all 60548
imp 60549 89
imp 113 60500
imp 60550 60551
all 60552
spec 130 132 4973
spec 60553 10015 60554
spec 60546 1 60555
= 10015 10015
spec 60538 5 4973
refl 10015
law 60559
mp 60557 60558 60560
intro 60561
mp 60540 60556 60562
mp 60440 60563 4973
mp 10014 60536 60564
imp 2070 89
imp 52238 60566
imp 60567 89
imp 60568 89
all 60569
imp 60570 89
imp 60571 89
all 60572
imp 60573 89
* 568 117
s 60575
= 567 60576
imp 60577 89
all 60578
imp 60579 89
* 1 60576
+ 60581 132
= 5 60582
imp 60583 89
all 60584
imp 60585 89
imp 60586 89
imp 60580 60587
imp 60588 89
= 132 2399
imp 60590 89
all 60591
imp 60592 89
imp 60593 89
imp 2397 60594
imp 60595 89
= 117 2399
imp 60597 89
all 60598
imp 60599 89
imp 60600 89
imp 2397 60601
imp 60602 89
imp 60596 60603
imp 924 60604
all 60605
all 60606
imp 60607 89
imp 60589 60608
imp 60609 89
imp 60610 89
all 60611
imp 44752 421
imp 234 60613
all 60614
imp 11069 502
imp 234 60616
all 60617
* 854 132
s 60619
= 174 60620
imp 60621 89
all 60622
imp 60623 89
* 1 60620
+ 60625 17
= 5 60626
imp 60627 89
all 60628
imp 60629 89
imp 60630 89
imp 60624 60631
imp 60632 89
= 369 526
imp 60634 89
all 60635
imp 60636 89
imp 60637 89
imp 523 60638
imp 60639 89
imp 60640 540
imp 2066 60641
all 60642
all 60643
imp 60644 89
imp 60633 60645
imp 60646 89
imp 60647 89
all 60648
imp 60649 89
imp 269 60650
imp 60618 60651
imp 498 60652
imp 269 373
imp 234 60654
all 60655
= 5 16210
imp 60657 89
all 60658
imp 60659 89
imp 60660 89
imp 16208 60661
imp 60662 89
= 517 697
imp 60664 89
all 60665
imp 60666 89
imp 60667 89
imp 694 60668
imp 60669 89
= 117 697
imp 60671 89
all 60672
imp 60673 89
imp 60674 89
imp 694 60675
imp 60676 89
imp 60670 60677
imp 516 60678
all 60679
all 60680
imp 60681 89
imp 60663 60682
imp 60683 89
imp 60684 89
all 60685
imp 60686 89
imp 368 60687
imp 60656 60688
imp 364 60689
all 60690
spec 556 1 4973
spec 555 5 60692
spec 60691 117 60693
spec 60653 17 60694
mp 230 60695 4973
mp 60615 60696 4973
= 60450 17
imp 60698 89
all 60699
imp 60700 89
= 118 60449
imp 60702 89
all 60703
imp 60704 89
+ 524 132
= 133 60706
imp 60707 89
all 60708
imp 60709 89
+ 60706 1
= 60711 5
imp 60712 89
all 60713
imp 60714 89
imp 60715 640
imp 60710 60716
spec 10612 10026 10613
spec 60717 5 60718
= 9905 10026
spec 60703 369 4973
spec 9427 369 9428
mp 60720 60721 60722
intro 60723
mp 60705 60719 60724
mp 60701 60725 4973
mp 122 60697 60726
= 855 38518
imp 60728 89
all 60729
imp 60730 89
+ 38523 517
= 17 60732
imp 60733 89
all 60734
imp 60735 89
imp 60736 89
imp 60731 60737
imp 60738 89
imp 51324 89
imp 60739 60740
imp 60741 89
imp 60742 89
all 60743
imp 60744 89
imp 60745 89
all 60746
imp 60747 89
spec 60746 1 4973
imp 3928 60603
imp 924 60750
all 60751
all 60752
imp 60753 89
imp 60589 60754
imp 60755 89
spec 60569 17 4973
mp 60589 4973 4973
= 369 15626
imp 60759 89
all 60760
imp 60761 89
imp 60762 89
imp 15624 60763
imp 60764 89
= 132 15626
imp 60766 89
all 60767
imp 60768 89
imp 60769 89
imp 15624 60770
imp 60771 89
imp 60765 60772
imp 8590 60773
= 369 697
imp 60775 89
all 60776
imp 60777 89
imp 60778 89
imp 694 60779
imp 60780 89
imp 60670 60781
imp 766 60782
all 60783
spec 60784 5 4973
spec 60774 1 60785
mp 924 60786 4973
= 7 17088
imp 60788 89
all 60789
imp 60790 89
+ 17093 5
= 1023 60792
imp 60793 89
all 60794
imp 60795 89
imp 60796 89
imp 60791 60797
imp 60798 89
imp 60799 60765
imp 8590 60800
imp 15707 60670
imp 766 60802
all 60803
spec 60804 5 4973
spec 60801 1 60805
mp 924 60806 4973
mp 3928 60807 4973
mp 60596 60787 60808
intro 60809
intro 60810
gen 60811
gen 60812
mp 60753 60758 60813
intro 60814
mp 60756 60757 60815
intro 60816
mp 60571 60749 60817
intro 60818
intro 60819
mp 60607 4973 4973
intro 60821
intro 60822
mp 60609 4973 60823
intro 60824
dne 60825
mp 60607 60820 60826
intro 60827
intro 60758
intro 60829
mp 60609 4973 60830
intro 60831
dne 60832
mp 60589 60828 60833
intro 60834
mp 60610 60835 4973
mp 60748 4973 60836
intro 60837
gen 60838
mp 60612 60727 60839
intro 60840
dne 60841
mp 60574 4973 60842
intro 60843
gen 60844
mp 60483 60565 60845
intro 60846
dne 60847
intro 60848
mp 60440 4973 4973
intro 60850
intro 60851
mp 60442 4973 60852
intro 60853
dne 60854
mp 60440 60849 60855
intro 60856
mp 60436 4973 4973
intro 60858
intro 60859
mp 60442 4973 60860
intro 60861
dne 60862
mp 60436 60857 60863
intro 60864
mp 60443 4973 4973
intro 60866
intro 60867
mp 60445 4973 60868
intro 60869
dne 60870
mp 60443 60865 60871
intro 60872
mp 234 4973 4973
intro 60874
intro 60875
mp 60445 4973 60876
intro 60877
dne 60878
mp 234 60873 60879
intro 60880
mp 60446 60881 4973
mp 60477 4973 60882
intro 60883
gen 60884
mp 60448 60465 60885
intro 60886
dne 60887
gen 60888
gen 60889
gen 60890
gen 60891
mp 721 60433 60892
intro 60893
imp 704 60603
imp 2370 60895
all 60896
all 60897
imp 60898 89
all 60899
imp 60900 89
imp 269 60901
all 60902
= 25 17
imp 60904 89
all 60905
imp 60906 89
spec 60902 5 4973
spec 97 5 4973
mp 60907 60908 60909
intro 60910
= 174 566
imp 60912 89
all 60913
imp 60914 89
imp 60915 60895
all 60916
all 60917
imp 60918 89
all 60919
imp 60920 89
imp 428 60921
imp 60902 60922
all 60923
imp 2766 656
all 60925
all 60926
imp 60927 89
all 60928
imp 60929 89
imp 16524 60930
ind 60902
= 0 323
imp 60933 89
all 60934
imp 60935 89
imp 60936 89
imp 312 60937
imp 60938 89
imp 2406 60939
imp 2766 60940
all 60941
all 60942
spec 60928 0 4973
mp 60943 60944 16542
intro 60945
intro 60946
mp 60931 60932 60947
mp 269 4973 4973
imp 3928 540
imp 12997 60950
all 60951
all 60952
imp 60953 89
all 60954
imp 60955 89
imp 15633 89
all 60957
spec 51469 5 51475
imp 1546 60677
imp 2820 60960
all 60961
all 60962
imp 60963 89
all 60964
imp 60965 89
= 174 1601
imp 60967 89
all 60968
imp 60969 89
+ 1606 17
= 5 60971
imp 60972 89
all 60973
imp 60974 89
imp 60975 89
imp 60970 60976
imp 60977 89
imp 60781 60677
imp 688 60979
all 60980
all 60981
imp 60982 89
imp 60978 60983
imp 60984 89
imp 60985 89
all 60986
= 59 517
imp 60988 89
all 60989
imp 60990 89
imp 44752 60991
imp 234 60992
all 60993
* 568 517
s 60995
= 174 60996
imp 60997 89
all 60998
imp 60999 89
* 1 60996
+ 61001 17
= 5 61002
imp 61003 89
all 61004
imp 61005 89
imp 61006 89
imp 61000 61007
imp 61008 89
= 517 3921
imp 61010 89
all 61011
imp 61012 89
imp 61013 89
imp 3919 61014
imp 61015 89
= 117 3921
imp 61017 89
all 61018
imp 61019 89
imp 61020 89
imp 3919 61021
imp 61022 89
imp 61016 61023
imp 924 61024
all 61025
all 61026
imp 61027 89
imp 61009 61028
imp 61029 89
imp 61030 89
all 61031
imp 61032 89
imp 44752 61033
imp 60994 61034
imp 4684 61035
= 59 524
imp 61037 89
all 61038
imp 61039 89
imp 269 61040
imp 234 61041
all 61042
= 5 16182
imp 61044 89
all 61045
imp 61046 89
imp 61047 89
imp 16181 61048
imp 61049 89
= 524 1539
imp 61051 89
all 61052
imp 61053 89
imp 61054 89
imp 1537 61055
imp 61056 89
= 117 1539
imp 61058 89
all 61059
imp 61060 89
imp 61061 89
imp 1537 61062
imp 61063 89
imp 61057 61064
imp 516 61065
all 61066
all 61067
imp 61068 89
imp 61050 61069
imp 61070 89
imp 61071 89
all 61072
imp 61073 89
imp 11069 61074
imp 61043 61075
imp 8287 61076
all 61077
= 695 526
imp 61079 89
all 61080
imp 61081 89
imp 61082 89
imp 523 61083
imp 61084 89
imp 61085 540
imp 516 61086
all 61087
all 61088
imp 61089 89
imp 512 61090
imp 61091 89
imp 61092 89
all 61093
imp 61094 89
imp 269 61095
imp 505 61096
imp 498 61097
all 61098
all 61099
spec 556 5 4973
spec 61100 117 61101
spec 61078 17 61102
spec 61036 1 61103
mp 364 61104 4973
= 8 524
imp 61106 89
all 61107
imp 61108 89
imp 61109 60991
imp 234 61110
spec 61111 1 4973
mp 234 61112 4973
= 133 517
imp 61114 89
all 61115
imp 61116 89
= 25 369
imp 61118 89
all 61119
imp 61120 89
imp 10014 113
imp 61121 61122
spec 130 1 4973
spec 129 117 61124
spec 61123 369 61125
mp 368 61126 4973
mp 61117 61127 4973
mp 11069 61113 61128
intro 61129
intro 61130
gen 61131
mp 376 61105 61132
= 9628 132
imp 61134 89
all 61135
imp 61136 89
imp 39070 113
imp 15806 61138
spec 129 517 61124
spec 61139 117 61140
= 8 695
imp 61142 89
all 61143
imp 61144 89
imp 2512 61145
= 8 762
imp 61147 89
all 61148
imp 61149 89
imp 3928 61150
all 61151
= 8 1023
imp 61153 89
all 61154
imp 61155 89
imp 16170 61156
all 61157
all 61158
spec 561 517 4973
spec 61159 369 61160
spec 61152 17 61161
spec 61146 1 61162
mp 15633 61163 4973
mp 61109 61141 61164
mp 61137 61165 4973
mp 368 61133 61166
imp 15707 61023
imp 14941 61168
all 61169
all 61170
imp 61171 89
all 61172
imp 61173 89
spec 61172 1 4973
imp 8239 89
= 670 524
imp 61177 89
all 61178
imp 61179 89
= 517 16308
imp 61181 89
all 61182
imp 61183 89
imp 61184 89
imp 16307 61185
imp 61186 89
= 132 16308
imp 61188 89
all 61189
imp 61190 89
imp 61191 89
imp 16307 61192
imp 61193 89
imp 61187 61194
imp 61180 61195
= 369 1539
imp 61197 89
all 61198
imp 61199 89
imp 61200 89
imp 1537 61201
imp 61202 89
imp 61057 61203
imp 2066 61204
all 61205
spec 61206 5 4973
spec 61196 1 61207
mp 688 61208 4973
imp 51080 61187
imp 61180 61210
imp 1527 61057
imp 2066 61212
all 61213
spec 61214 5 4973
spec 61211 1 61215
mp 688 61216 4973
mp 1546 61217 4973
mp 60781 61209 61218
intro 61219
= 25 517
imp 61221 89
all 61222
imp 61223 89
spec 15808 369 15809
spec 15815 369 15816
mp 2820 61226 4973
mp 61224 61225 61227
mp 61176 61228 4973
mp 688 61220 61229
mp 60677 4973 61230
intro 61231
= 174 16643
imp 61233 89
all 61234
imp 61235 89
+ 16648 17
= 132 61237
imp 61238 89
all 61239
imp 61240 89
imp 61241 89
imp 61236 61242
imp 61243 89
subst 4106 5 369 4973 7128
* 854 762
s 61246
= 7 61247
imp 61248 89
all 61249
imp 61250 89
* 1 61247
+ 61252 5
= 1023 61253
imp 61254 89
all 61255
imp 61256 89
imp 61257 89
imp 61251 61258
imp 61259 89
* 2006 695
s 61261
= 7 61262
imp 61263 89
all 61264
imp 61265 89
* 1 61262
+ 61267 5
= 132 61268
imp 61269 89
all 61270
imp 61271 89
imp 61272 89
imp 61266 61273
imp 61274 89
= 567 61247
imp 61276 89
all 61277
imp 61278 89
+ 61252 132
= 1023 61280
imp 61281 89
all 61282
imp 61283 89
imp 61284 89
imp 61279 61285
imp 61286 89
= 823 50569
imp 61288 89
all 61289
imp 61290 89
+ 50574 369
= 979 61292
imp 61293 89
all 61294
imp 61295 89
imp 61296 89
imp 61291 61297
imp 61298 89
imp 50594 8559
imp 61299 61300
all 50608
spec 57497 369 57518
spec 61302 117 61303
spec 61301 1 61304
mp 61287 61305 4973
mp 61260 61306 4973
subst 61275 117 1 61307 4973
intro 61308
refl 369
law 61310
subst 10772 369 5 61245 61311
subst 51050 5 369 61312 4973
mp 61260 61309 61313
subst 61244 369 5 61245 61314
mp 60677 4973 61315
intro 61316
mp 61176 61232 61317
intro 61318
dne 61319
intro 61320
intro 61321
gen 61322
gen 61323
mp 60963 61175 61324
intro 61325
intro 61326
mp 60982 4973 4973
intro 61328
intro 61329
mp 60984 4973 61330
intro 61331
dne 61332
mp 60982 61327 61333
intro 61334
mp 60978 4973 4973
intro 61336
intro 61337
mp 60984 4973 61338
intro 61339
dne 61340
mp 60978 61335 61341
intro 61342
mp 60985 61343 4973
mp 61174 4973 61344
intro 61345
gen 61346
mp 60987 61167 61347
intro 61348
dne 61349
mp 60966 4973 61350
intro 61351
gen 61352
mp 60958 60959 61353
intro 61354
dne 61355
mp 60956 4973 61356
intro 61357
gen 61358
mp 60900 60949 61359
intro 61360
dne 61361
intro 61362
imp 191 113
imp 9937 61364
spec 129 198 61124
spec 61365 17 61366
spec 107 1 4973
mp 107 61367 61368
mp 428 61369 4973
mp 269 61363 61370
intro 61371
intro 61372
gen 61373
mp 60924 60948 61374
mp 60903 60911 61375
intro 61376
intro 61377
intro 61378
gen 61379
gen 61380
gen 61381
gen 61382
mp 669 60894 61383
intro 61384
+ 475 5
= 61386 369
imp 61387 89
all 61388
imp 61389 89
imp 61390 89
imp 621 61391
imp 61392 89
+ 475 17
= 61394 369
imp 61395 89
all 61396
imp 61397 89
imp 61398 89
imp 465 61399
imp 61400 89
= 670 1601
imp 61402 89
all 61403
imp 61404 89
* 1601 1
+ 61406 117
= 61407 517
imp 61408 89
all 61409
imp 61410 89
imp 61411 89
imp 61405 61412
imp 61413 89
+ 61406 5
= 61415 517
imp 61416 89
all 61417
imp 61418 89
imp 61419 89
imp 1605 61420
imp 61421 89
imp 61422 4510
imp 61414 61423
* 60996 1
+ 61425 17
= 61426 524
imp 61427 89
all 61428
imp 61429 89
imp 61430 89
imp 61000 61431
imp 61432 89
= 7 60996
imp 61434 89
all 61435
imp 61436 89
+ 61425 5
= 61438 524
imp 61439 89
all 61440
imp 61441 89
imp 61442 89
imp 61437 61443
imp 61444 89
imp 61445 109
imp 61433 61446
all 61447
= 592 695
imp 61449 89
all 61450
imp 61451 89
imp 61452 89
imp 591 61453
imp 61454 89
= 294 695
imp 61456 89
all 61457
imp 61458 89
imp 61459 89
imp 292 61460
imp 61461 89
imp 61462 109
imp 61455 61463
all 61464
all 61465
spec 611 132 4973
spec 61466 307 61467
spec 61448 5 61468
spec 61424 1 61469
imp 1614 61422
* 519 1
+ 61472 5
= 61473 524
imp 61474 89
all 61475
imp 61476 89
imp 61477 89
imp 523 61478
imp 61479 89
imp 533 61480
all 61481
= 695 323
imp 61483 89
all 61484
imp 61485 89
imp 61486 89
imp 312 61487
imp 61488 89
= 314 695
imp 61490 89
all 61491
imp 61492 89
imp 61493 89
imp 312 61494
imp 61495 89
imp 61489 61496
all 61497
all 61498
spec 616 132 4973
spec 61499 117 61500
spec 61482 17 61501
spec 61471 5 61502
mp 474 61503 4973
mp 61401 61470 61504
spec 61471 1 61502
mp 629 61506 4973
mp 61393 61505 61507
intro 61508
intro 61509
gen 61510
gen 61511
gen 61512
gen 61513
gen 61514
mp 636 61385 61515
intro 61516
mp 312 4973 4973
intro 61518
intro 61519
mp 329 4973 61520
intro 61521
dne 61522
mp 312 4973 61523
mp 327 4973 4973
intro 61525
intro 61526
mp 329 4973 61527
intro 61528
dne 61529
spec 61396 1 4973
* 433 5
+ 61532 17
= 61533 1
subst 7062 132 323 4973 11194
= 61533 42
= 475 466
spec 66 308 4973
spec 61537 1 61538
refl 314
law 61540
subst 61536 313 322 61539 61541
subst 61534 323 132 61535 61542
mp 315 61531 61543
intro 61544
mp 61398 4973 61545
intro 61546
gen 61547
mp 326 61530 61548
intro 61549
dne 61550
mp 318 61524 61551
intro 61552
intro 61553
gen 61554
gen 61555
gen 61556
gen 61557
mp 617 61517 61558
intro 61559
imp 578 89
all 61561
+ 573 17
= 574 61563
= 9718 9426
= 132 117
imp 61565 61566
spec 11186 17 11187
spec 61567 573 61568
+ 38905 132
= 61570 1
* 568 1
+ 61572 117
+ 38905 117
= 61573 61574
= 670 568
imp 61576 89
all 61577
imp 61578 89
= 567 854
imp 61580 89
all 61581
imp 61582 89
+ 2887 117
= 61584 517
+ 61572 132
= 61586 517
imp 61587 209
imp 61585 61588
imp 61583 61589
= 823 2006
imp 61591 89
all 61592
imp 61593 89
+ 12293 132
= 61595 524
* 854 1
+ 61597 369
= 61598 524
imp 61599 209
imp 61596 61600
imp 61594 61601
all 61602
= 855 771
imp 61604 89
all 61605
imp 61606 89
+ 38517 369
= 61608 695
* 2006 1
+ 61610 17
= 61611 695
imp 61612 209
imp 61609 61613
imp 61607 61614
all 61615
all 61616
= 567 1973
imp 61618 89
all 61619
imp 61620 89
+ 38635 117
= 61622 762
* 771 1
+ 61624 17
= 61625 762
imp 61626 209
imp 61623 61627
imp 61621 61628
all 61629
all 61630
all 61631
all 11118
spec 586 369 4973
spec 61633 132 61634
spec 61632 17 61635
spec 61617 117 61636
spec 61603 1 61637
spec 61590 5 61638
mp 61579 61639 4973
mp 578 61640 4973
mp 575 61641 4973
mp 113 9771 61642
= 823 854
imp 61644 89
all 61645
imp 61646 89
= 61570 517
= 61573 517
imp 61649 269
imp 61648 61650
imp 61647 61651
= 855 2006
imp 61653 89
all 61654
imp 61655 89
+ 12293 369
= 61657 524
+ 61597 132
= 61659 524
imp 61660 209
imp 61658 61661
imp 61656 61662
all 61663
= 2007 771
imp 61665 89
all 61666
imp 61667 89
+ 38517 517
= 61669 695
imp 61670 61613
imp 61668 61671
all 61672
all 61673
spec 61632 117 61635
spec 61674 17 61675
spec 61664 5 61676
spec 61652 1 61677
mp 572 61678 4973
mp 575 61679 4973
mp 578 61680 4973
mp 209 61643 61681
subst 4106 5 1 61682 7128
subst 3511 1 5 61683 7104
refl 61563
law 61685
subst 61575 5 1 61684 61686
= 1 61584
refl 577
law 61689
subst 61688 577 369 4973 61690
subst 57615 577 61563 61687 61691
subst 61571 369 61563 61692 4973
mp 61564 61569 61693
mp 8534 4973 61694
intro 61695
gen 61696
mp 61562 4973 61697
intro 61698
dne 61699
mp 37 4973 61700
intro 61701
gen 61702
mp 595 4973 61703
intro 61704
dne 61705
intro 61706
mp 603 4973 4973
intro 61708
intro 61709
mp 605 4973 61710
intro 61711
dne 61712
mp 603 61707 61713
intro 61714
mp 292 4973 4973
intro 61716
intro 61717
mp 605 4973 61718
intro 61719
dne 61720
mp 292 61715 61721
intro 61722
mp 606 61723 4973
intro 61724
mp 596 4973 4973
intro 61726
intro 61727
mp 598 4973 61728
intro 61729
dne 61730
mp 596 61725 61731
intro 61732
intro 12115
intro 61734
mp 598 4973 61735
intro 61736
dne 61737
mp 591 61733 61738
intro 61739
mp 599 61740 4973
intro 61741
intro 61742
gen 61743
gen 61744
gen 61745
gen 61746
mp 612 61560 61747
intro 61748
s 61570
+ 61750 1
= 61751 61570
imp 61752 89
all 61753
imp 61754 89
spec 186 574 4973
+ 61584 1
= 61757 61570
imp 61758 89
all 61759
imp 61760 89
= 61751 61584
imp 61762 89
all 61763
imp 61764 89
+ 39217 369
s 61766
+ 61767 1
* 854 17
+ 61769 132
= 61768 61770
imp 61771 89
all 61772
imp 61773 89
+ 61770 1
= 61775 5
imp 61776 89
all 61777
imp 61778 89
= 61768 5
imp 61780 89
all 61781
imp 61782 89
imp 61779 61783
imp 61774 61784
* 2006 132
+ 61786 517
s 61787
+ 61788 1
= 61789 17
imp 61790 89
all 61791
imp 61792 89
= 61789 5
imp 61794 89
all 61795
imp 61796 89
imp 113 61797
imp 61793 61798
all 61799
s 574
spec 130 61801 4973
spec 61800 577 61802
spec 61785 574 61803
+ 38905 568
+ 61805 1
= 61806 61584
imp 61807 89
all 61808
imp 61809 89
= 61751 61805
imp 61811 89
all 61812
imp 61813 89
+ 39217 854
= 61768 61815
imp 61816 89
all 61817
imp 61818 89
+ 61815 1
= 61820 5
imp 61821 89
all 61822
imp 61823 89
imp 61824 61783
imp 61819 61825
+ 573 566
spec 61800 61827 61802
spec 61826 577 61828
+ 38905 566
+ 61830 1
= 61831 61805
imp 61832 89
all 61833
imp 61834 89
= 61751 61830
imp 61836 89
all 61837
imp 61838 89
+ 39217 568
= 61768 61840
imp 61841 89
all 61842
imp 61843 89
+ 61840 1
= 61845 5
imp 61846 89
all 61847
imp 61848 89
imp 61849 61783
imp 61844 61850
+ 573 288
spec 61800 61852 61802
spec 61851 61827 61853
= 61801 61852
= 61750 1
imp 61856 61783
spec 115 61801 4973
spec 61857 61852 61858
= 1 61830
addS 573 117
law 61861
refl 61852
law 61863
subst 61860 61852 61801 61862 61864
mp 61855 61859 61865
mp 61839 61854 61866
+ 38905 1
= 61868 38905
imp 61869 89
all 61870
imp 61871 89
+ 39217 1
= 61873 39217
imp 61874 89
all 61875
imp 61876 89
+ 39217 5
= 61845 61878
imp 61879 89
all 61880
imp 61881 89
imp 11250 61882
imp 61877 61883
+ 61786 1
= 61885 61786
imp 61886 89
all 61887
imp 61888 89
+ 61786 17
+ 61890 1
+ 61786 5
= 61891 61892
imp 61893 89
all 61894
imp 61895 89
imp 113 61896
imp 61889 61897
all 61898
+ 15981 1
= 61900 117
imp 61901 89
all 61902
imp 61903 89
+ 15981 17
+ 61905 1
= 61906 140
imp 61907 89
all 61908
imp 61909 89
imp 113 61910
imp 61904 61911
all 61912
all 61913
spec 149 573 4973
spec 61914 573 61915
spec 61899 288 61916
spec 61884 566 61917
spec 97 573 4973
mp 61872 61918 61919
mp 572 61920 4973
mp 61835 61867 61921
mp 61814 61829 61922
+ 2887 1
= 61924 61584
imp 61925 89
all 61926
imp 61927 89
= 61806 2887
imp 61929 89
all 61930
imp 61931 89
= 61820 61769
imp 61933 89
all 61934
imp 61935 89
+ 61769 1
= 61937 5
imp 61938 89
all 61939
imp 61940 89
imp 61941 61824
imp 61936 61942
+ 61786 2006
+ 61944 1
= 61945 17
imp 61946 89
all 61947
imp 61948 89
= 61945 5
imp 61950 89
all 61951
imp 61952 89
imp 113 61953
imp 61949 61954
all 61955
spec 130 61827 4973
spec 61956 576 61957
spec 61943 577 61958
* 568 173
+ 61960 1
= 61961 2887
imp 61962 89
all 61963
imp 61964 89
= 61806 61960
imp 61966 89
all 61967
imp 61968 89
* 854 288
= 61820 61970
imp 61971 89
all 61972
imp 61973 89
+ 61970 1
= 61975 5
imp 61976 89
all 61977
imp 61978 89
imp 61979 61824
imp 61974 61980
* 566 6
spec 61956 61982 61957
spec 61981 576 61983
= 61827 61982
= 61805 1
imp 61986 61824
spec 115 61827 4973
spec 61987 61982 61988
= 1 61960
mulS 566 5
law 61991
refl 61982
law 61993
subst 61990 61982 61827 61992 61994
mp 61985 61989 61995
mp 61969 61984 61996
= 61975 12293
imp 61998 89
all 61999
imp 62000 89
imp 7497 62001
imp 39216 62002
= 2007 2006
imp 62004 89
all 62005
imp 62006 89
* 2006 17
+ 62008 1
= 62009 38517
imp 62010 89
all 62011
imp 62012 89
imp 113 62013
imp 62007 62014
all 62015
= 772 117
imp 62017 89
all 62018
imp 62019 89
* 771 17
+ 62021 1
= 62022 153
imp 62023 89
all 62024
imp 62025 89
imp 113 62026
imp 62020 62027
all 62028
all 62029
spec 162 566 4973
spec 62030 566 62031
spec 62016 6 62032
spec 62003 1 62033
mp 39212 62034 39250
mp 191 62035 4973
mp 61965 61997 62036
mp 61932 61959 62037
= 577 577
spec 61926 17 4973
mp 62039 62040 61690
intro 62041
mp 61928 62038 62042
mp 61810 61923 62043
mp 61765 61804 62044
= 577 574
= 61584 1
imp 62047 61779
spec 115 577 4973
spec 62048 574 62049
= 1 61570
refl 574
law 62052
subst 62051 574 369 4973 62053
subst 62047 369 574 62054 4973
mp 62046 62050 62055
mp 61761 62045 62056
mp 61755 61756 62057
intro 62058
mp 191 62059 7531
intro 62060
dne 62061
intro 62062
intro 62063
intro 62064
gen 62065
gen 62066
gen 62067
gen 62068
gen 62069
gen 62070
mp 587 61749 62071
intro 62072
imp 3511 89
spec 215 1 4973
spec 214 5 62075
mp 209 62076 11680
imp 4510 126
spec 115 5 4973
spec 62078 1 62079
subst 3511 1 5 4973 7104
mp 109 62080 62081
mp 113 4973 62082
intro 62083
mp 62074 62077 62084
intro 62085
gen 62086
gen 62087
mp 565 62073 62088
intro 62089
+ 5 322
= 62091 132
spec 61119 322 4973
* 5 433
+ 17 62094
= 62095 1
spec 7341 322 7342
subst 62096 323 132 61535 62097
mp 62092 62093 62098
intro 62099
mp 61121 4973 62100
intro 62101
gen 62102
mp 326 61530 62103
intro 62104
dne 62105
intro 62106
gen 62107
gen 62108
gen 62109
gen 62110
mp 562 62090 62111
intro 62112
* 2988 1
* 1601 17
s 62115
= 62114 62116
imp 62117 89
all 62118
imp 62119 89
imp 4320 62120
all 62121
imp 62122 89
all 62123
imp 209 373
imp 234 62125
all 62126
* 20333 1
* 15620 17
s 62129
= 62128 62130
imp 62131 89
all 62132
imp 62133 89
imp 428 62134
all 62135
imp 62136 89
all 62137
imp 62138 89
imp 62127 62139
imp 364 62140
spec 447 17 4973
spec 62141 5 62142
mp 498 62143 4973
mp 505 62144 4973
+ 1606 117
= 5 62146
imp 62147 89
all 62148
imp 62149 89
imp 62150 89
imp 61405 62151
imp 62152 89
imp 704 60677
imp 688 62154
all 62155
all 62156
imp 62157 89
imp 62153 62158
imp 62159 89
imp 62160 89
all 62161
imp 62162 89
s 61532
* 432 369
+ 62165 17
* 62164 62166
+ 369 62167
= 62168 467
imp 62169 89
all 62170
imp 62171 89
imp 62172 89
imp 465 62173
imp 62174 89
* 60996 117
s 62176
* 60995 524
+ 62178 132
* 62177 62179
+ 524 62180
= 62181 526
imp 62182 89
all 62183
imp 62184 89
imp 62185 89
imp 523 62186
imp 62187 89
imp 533 62188
imp 516 62189
all 62190
all 62191
imp 62192 89
imp 62175 62193
imp 62194 89
s 313
* 307 132
+ 62197 5
* 62196 62198
+ 132 62199
spec 62161 62200 4973
= 25 432
imp 62202 89
all 62203
imp 62204 89
imp 126 15814
spec 180 5 4973
spec 62206 307 62207
= 133 432
imp 62209 89
all 62210
imp 62211 89
= 25 132
imp 62213 89
all 62214
imp 62215 89
imp 10014 126
imp 11057 62217
spec 9950 117 9951
spec 62218 307 62219
mp 62216 62220 4973
+ 15509 1
= 62222 432
imp 62223 89
all 62224
imp 62225 89
= 133 15509
imp 62227 89
all 62228
imp 62229 89
= 9369 33122
imp 62231 89
all 62232
imp 62233 89
+ 33122 1
= 62235 5
imp 62236 89
all 62237
imp 62238 89
imp 62239 10014
imp 62234 62240
spec 22230 15486 22231
spec 62241 307 62242
= 117 15486
spec 11555 15486 11556
= 1 15509
spec 56 117 4973
refl 15486
law 62248
subst 62246 15486 117 62247 62249
mp 62244 62245 62250
mp 62230 62243 62251
= 62235 573
imp 62253 89
all 62254
imp 62255 89
imp 10014 62256
imp 8035 62257
= 221 568
imp 62259 89
all 62260
imp 62261 89
+ 7297 1
= 62263 2887
imp 62264 89
all 62265
imp 62266 89
imp 113 62267
imp 62262 62268
all 62269
= 62263 153
imp 62271 89
all 62272
imp 62273 89
imp 113 62274
imp 498 62275
all 62276
all 62277
spec 162 51 4973
spec 62278 173 62279
spec 62270 117 62280
spec 62258 117 62281
spec 225 17 4973
mp 8031 62282 62283
spec 97 117 4973
mp 10010 62284 62285
mp 62226 62252 62286
mp 62212 62221 62287
mp 62205 62208 62288
mp 465 4973 62289
* 1 62198
+ 62291 132
* 62292 308
+ 62293 5
= 62200 62294
spec 62170 62292 4973
s 475
* 62297 62166
+ 369 62298
* 1 62166
+ 62300 369
* 62301 433
+ 62302 17
= 62299 62303
s 61406
* 1600 517
+ 62306 5
* 62305 62307
+ 517 62308
* 1 62307
+ 62310 517
* 62311 1601
+ 62312 5
= 62309 62313
all 62314
s 61425
* 60995 17
+ 62317 5
* 62316 62318
+ 17 62319
* 1 62318
+ 62321 17
* 62322 60996
+ 62323 5
= 62320 62324
all 62325
all 62326
spec 460 307 4973
spec 62327 132 62328
spec 62315 5 62329
spec 62304 1 62330
mp 62295 62296 62331
intro 62332
mp 62172 62290 62333
intro 62334
mp 62175 4973 62335
= 61472 62180
imp 62337 89
all 62338
imp 62339 89
* 16145 1
= 62341 5
imp 62342 89
all 62343
imp 62344 89
+ 695 5
= 62346 16182
imp 62347 89
all 62348
imp 62349 89
imp 62350 89
imp 16181 62351
imp 62352 89
imp 62345 62353
imp 16189 62354
+ 62306 117
* 62116 62356
* 16191 1
= 62358 5
imp 62359 89
all 62360
imp 62361 89
= 51933 17188
imp 62363 89
all 62364
imp 62365 89
imp 62366 89
imp 17187 62367
imp 62368 89
imp 62362 62369
imp 17195 62370
all 62371
= 174 17088
imp 62373 89
all 62374
imp 62375 89
+ 17093 17
= 1023 62377
imp 62378 89
all 62379
imp 62380 89
imp 62381 89
imp 62376 62382
imp 62383 89
* 17088 1
= 62385 5
imp 62386 89
all 62387
imp 62388 89
= 30791 62377
imp 62390 89
all 62391
imp 62392 89
imp 62393 89
imp 62376 62394
imp 62395 89
imp 62389 62396
imp 62384 62397
all 62398
all 62399
= 979 467
imp 62401 89
all 62402
imp 62403 89
imp 62404 89
imp 465 62405
imp 62406 89
= 30883 467
imp 62408 89
all 62409
imp 62410 89
imp 62411 89
imp 465 62412
imp 62413 89
imp 479 62414
imp 62407 62415
all 62416
all 62417
all 62418
spec 493 517 4973
spec 62419 369 62420
spec 62400 5 62421
spec 62372 1 62422
spec 62355 62357 62423
mp 533 62424 4973
= 61472 62177
imp 62426 89
all 62427
imp 62428 89
* 854 524
s 62430
* 62431 132
s 62432
= 62341 62433
imp 62434 89
all 62435
imp 62436 89
* 62433 5
= 62341 62438
imp 62439 89
all 62440
imp 62441 89
imp 62437 62442
= 62358 17
imp 62444 89
all 62445
imp 62446 89
= 62358 69
imp 62448 89
all 62449
imp 62450 89
imp 62447 62451
all 62452
spec 254 2988 4973
spec 62453 62116 62454
spec 62443 62356 62455
* 2973 1
= 62457 62433
imp 62458 89
all 62459
imp 62460 89
imp 8304 62461
spec 62462 5 4973
mp 516 62463 4973
mp 62429 62456 62464
mp 62340 62425 62465
intro 62466
intro 62467
gen 62468
gen 62469
mp 62192 62336 62470
intro 62471
mp 62195 62201 62472
intro 62473
mp 62163 4973 62474
intro 62475
gen 62476
mp 62124 62145 62477
intro 62478
dne 62479
intro 62480
intro 62481
intro 62482
gen 62483
gen 62484
gen 62485
gen 62486
mp 557 62113 62487
intro 62488
mp 465 4973 4973
intro 62490
intro 62491
mp 473 4973 62492
intro 62493
dne 62494
mp 465 4973 62495
mp 471 4973 4973
intro 62497
intro 62498
mp 473 4973 62499
intro 62500
dne 62501
= 10039 62146
imp 62503 89
all 62504
imp 62505 89
= 61406 17
imp 62507 89
all 62508
+ 61001 132
= 51575 62510
imp 62511 89
all 62512
imp 62513 89
* 8 1601
+ 62515 117
= 10039 62516
spec 62512 8 4973
* 18 60996
+ 62519 132
= 9426 62520
* 5 1601
+ 62522 117
refl 517
law 62524
subst 33589 517 62523 4973 62525
* 17 60996
+ 62527 132
+ 62528 1
= 62529 62520
* 60996 5
= 1 62531
refl 61406
law 62533
subst 62532 61406 17 4973 62534
subst 4347 17 61406 62535 11458
+ 62528 62531
= 62537 1
* 132 369
* 1 62539
* 5 62539
+ 3882 117
+ 62541 62542
+ 5 62543
+ 10398 62544
+ 62540 62545
+ 1 62546
= 1 62520
= 62520 1
+ 62541 3882
+ 5 62550
+ 10398 62551
+ 62540 62552
+ 1 62553
+ 62554 117
* 369 517
* 5 62556
* 17 62556
+ 62558 10469
+ 17 62559
+ 2767 62560
+ 62557 62561
+ 5 62562
+ 62563 132
= 62564 1
+ 62553 117
+ 1 62566
+ 62562 132
+ 5 62568
= 62569 8
= 62568 1
+ 62552 117
+ 62540 62572
+ 62561 132
+ 62557 62574
+ 62557 1
= 62575 62576
= 62574 1
+ 62551 117
+ 10398 62579
+ 62560 132
+ 2767 62581
= 62582 10408
= 62581 1
+ 62550 117
+ 5 62585
+ 62559 132
+ 17 62587
= 62588 25
+ 62559 1
+ 62558 10470
= 62590 62591
* 517 524
* 117 62593
+ 62594 5
+ 62595 1
+ 62594 8
= 62596 62597
all 62598
spec 23 62541 4973
spec 62599 3882 62600
spec 62592 117 62601
refl 62586
law 62603
subst 62589 62585 62543 62602 62604
+ 62560 1
+ 17 62590
= 62606 62607
spec 7390 62550 7391
spec 62608 117 62609
subst 62584 62586 62544 62605 62610
refl 62580
law 62612
subst 62583 62579 62544 62611 62613
+ 62561 1
+ 2767 62606
= 62615 62616
+ 9350 5
+ 62618 1
+ 9350 8
= 62619 62620
all 62621
spec 23 10398 4973
spec 62622 62551 62623
spec 62617 117 62624
subst 62578 62580 62545 62614 62625
refl 62573
law 62627
subst 62577 62572 62545 62626 62628
+ 62562 1
+ 62557 62615
= 62630 62631
* 17 62593
+ 62633 5
+ 62634 1
+ 62633 8
= 62635 62636
all 62637
spec 23 62540 4973
spec 62638 62552 62639
spec 62632 117 62640
subst 62571 62573 62546 62629 62641
refl 62567
law 62643
subst 62570 62566 62546 62642 62644
+ 62563 1
+ 5 62630
= 62646 62647
spec 22 62553 6613
spec 62648 117 62649
subst 62565 62567 62547 62645 62650
= 62520 9718
= 62519 1
+ 62539 369
+ 51 62654
* 13 62655
+ 62556 517
+ 51 62657
* 9855 62658
= 62659 1
+ 62540 10398
+ 1 62661
+ 62662 62551
+ 62557 2767
+ 5 62664
+ 62665 62560
= 62666 1
+ 62661 62551
+ 1 62668
+ 62664 62560
+ 5 62670
= 62671 8
+ 62664 1
+ 62557 10408
= 62673 62674
spec 62638 10398 62639
spec 62675 62551 62676
refl 62669
law 62678
subst 62672 62668 62553 62677 62679
+ 62665 1
+ 5 62673
= 62681 62682
spec 22 62661 6613
spec 62683 62551 62684
subst 62667 62669 62554 62680 62685
* 1 62655
* 5 62655
+ 62687 62688
* 5 62658
* 17 62658
+ 62690 62691
= 62692 1
+ 62662 62688
+ 62665 62691
= 62695 62681
= 62691 1
* 5 62654
+ 4190 62698
* 17 62657
+ 13971 62700
= 62701 1
+ 5 62698
+ 17 62700
= 62704 25
+ 62556 1
* 17 62706
+ 62558 70
= 62707 62708
* 117 8
+ 153 243
= 62710 62711
all 62712
spec 74 5 4973
spec 62713 62539 62714
spec 62709 369 62715
refl 62703
law 62717
subst 62705 62698 62550 62716 62718
+ 1 62700
= 62701 62720
refl 62699
law 62722
subst 62721 4190 5 13944 62723
subst 62702 62703 62551 62719 62724
* 17 221
+ 13971 70
= 62726 62727
spec 62713 51 62714
spec 62728 62654 62729
subst 62697 62699 62551 62725 62730
refl 62694
law 62732
subst 62696 62688 62551 62731 62733
+ 1 62691
= 62692 62735
= 62690 1
* 1 62654
+ 52 62738
* 5 62657
+ 4190 62740
= 62741 1
+ 1 62738
+ 5 62740
= 62744 8
* 5 62706
+ 62557 59
= 62746 62747
spec 74 1 4973
spec 73 62539 62749
spec 62748 369 62750
refl 62743
law 62752
subst 62745 62738 62661 62751 62753
+ 1 62740
= 62741 62755
spec 53 1 4973
refl 62739
law 62758
subst 62756 52 1 62757 62759
subst 62742 62743 62662 62754 62760
* 5 221
+ 4190 59
= 62762 62763
spec 73 51 62749
spec 62764 62654 62765
subst 62737 62739 62662 62761 62766
refl 62689
law 62768
subst 62736 62687 62662 62767 62769
subst 62693 62694 62663 62734 62770
* 9855 1
+ 59 70
= 62772 62773
spec 80 1 4973
spec 79 5 62775
spec 62774 62655 62776
subst 62660 62689 62663 62771 62777
subst 62660 62663 62554 62686 62778
* 13 1601
* 9855 60996
= 62781 62772
= 60996 1
+ 62654 51
+ 62657 51
= 62785 1
+ 51 369
+ 62539 62787
+ 62556 221
+ 51 62706
= 62789 62790
+ 62593 8
+ 62593 1
+ 5 62793
= 62792 62794
all 62795
spec 34 62539 4973
spec 62796 51 62797
spec 62791 369 62798
+ 369 51
+ 62539 62800
+ 517 51
+ 62556 62802
= 62803 62706
spec 9498 51 9499
refl 62801
law 62806
subst 62804 62800 62787 62805 62807
+ 62657 1
+ 62556 9381
= 62809 62810
+ 62593 5
+ 62812 1
= 62813 62792
all 62814
spec 23 62539 4973
spec 62815 369 62816
spec 62811 51 62817
subst 62786 62801 62788 62808 62818
subst 62786 62788 62655 62799 62819
s 62654
= 1 62785
+ 62654 0
s 62823
+ 62657 0
s 62825
= 62826 198
add0 62654
law 62828
refl 62824
law 62830
subst 62827 62823 62654 62829 62831
addS 62654 0
law 62833
subst 62786 62824 62821 62832 62834
refl 62784
law 62836
subst 62822 62784 62821 62835 62837
= 60996 198
= 60995 1
+ 51 132
* 62841 369
* 62787 517
= 62843 1
+ 369 62539
spec 9498 62539 9499
+ 33122 62539
* 51 517
+ 62848 62556
+ 1 62556
= 62849 62850
spec 56 369 4973
refl 62847
law 62853
subst 62851 33122 369 62852 62854
* 62787 1
+ 55 4555
= 62856 62857
spec 6673 132 6674
spec 62858 369 62859
subst 62844 62847 62845 62855 62860
subst 62844 62845 62654 62846 62861
= 60995 10439
= 568 1
spec 9371 51 9372
= 1 62800
= 62800 1
s 10268
+ 369 0
s 62869
= 62870 198
add0 132
law 62872
refl 62868
law 62874
subst 62871 10268 132 62873 62875
addS 132 0
law 62877
subst 62867 62868 566 62876 62878
refl 18715
law 62880
subst 62866 18715 566 62879 62881
subst 62864 18715 62841 62865 62882
refl 1600
law 62884
subst 62863 566 62841 62883 62885
subst 62840 62842 62654 62862 62886
refl 1601
law 62888
subst 62839 1600 62654 62887 62889
subst 62783 62821 62784 62838 62890
subst 62783 62784 62655 62820 62891
refl 62780
law 62893
subst 62782 1601 62655 62892 62894
= 62519 61001
refl 62515
law 62897
subst 62896 8 13 11435 62898
subst 62653 62780 62656 62895 62899
subst 62653 62656 62554 62779 62900
refl 62516
law 62902
subst 62652 62515 62554 62901 62903
subst 62549 62555 62547 62651 62904
subst 62548 62516 62547 62905 62903
+ 62544 62662
+ 10469 132
+ 62558 62908
+ 17 62909
+ 62910 62665
= 62911 1
+ 10398 62543
+ 62540 62913
+ 1 62914
+ 5 62915
+ 2767 62909
+ 62557 62917
+ 5 62918
+ 17 62919
= 62920 1
+ 5 62914
+ 1 62922
+ 17 62918
+ 5 62924
= 62925 8
= 62924 1
+ 5 62913
+ 62540 62928
+ 17 62917
+ 62557 62930
= 62931 62576
+ 17 10408
+ 2767 25
= 62933 62934
spec 7274 10398 7275
spec 62935 62543 62936
refl 62929
law 62938
subst 62932 62928 62545 62937 62939
+ 17 62576
+ 62557 25
= 62941 62942
spec 7274 62540 7275
spec 62943 62913 62944
subst 62927 62929 62546 62940 62945
refl 62923
law 62947
subst 62926 62922 62546 62946 62948
spec 7274 1 7275
spec 32 62914 62950
subst 62921 62923 62547 62949 62951
+ 62543 62662
+ 5 62953
+ 62909 62665
+ 17 62955
= 62956 25
= 62955 1
+ 10398 62542
+ 62540 62959
+ 1 62960
+ 62541 62961
+ 2767 62908
+ 62557 62963
+ 5 62964
+ 62558 62965
= 62966 1
+ 62541 62960
+ 1 62968
+ 62558 62964
+ 5 62970
= 62971 8
= 62970 1
+ 62541 62959
+ 62540 62974
+ 62558 62963
+ 62557 62976
= 62977 62576
+ 62558 10408
+ 62558 1
+ 2767 62980
= 62979 62981
+ 62594 1
+ 5 62983
= 62597 62984
all 62985
spec 34 62541 4973
spec 62986 10398 62987
spec 62982 62542 62988
refl 62975
law 62990
subst 62978 62974 62913 62989 62991
+ 62558 62576
+ 62557 62980
= 62993 62994
spec 62986 62540 62987
spec 62995 62959 62996
subst 62973 62975 62914 62992 62997
refl 62969
law 62999
subst 62972 62968 62914 62998 63000
+ 62558 8
+ 5 62980
= 63002 63003
spec 62986 1 62987
spec 63004 62960 63005
subst 62967 62969 62915 63001 63006
+ 62542 62662
+ 62541 63008
+ 62908 62665
+ 62558 63010
= 63011 62980
= 63010 1
+ 62540 10406
+ 1 63014
+ 3882 63015
+ 2767 132
+ 62557 63017
+ 5 63018
+ 10469 63019
= 63020 1
+ 3882 63014
+ 1 63022
+ 10469 63018
+ 5 63024
= 63025 8
= 63024 1
+ 3882 10406
+ 62540 63028
+ 10469 63017
+ 62557 63030
= 63031 62576
+ 10469 10408
+ 2767 10470
= 63033 63034
+ 9599 8
+ 9599 1
+ 5 63037
= 63036 63038
all 63039
spec 34 3882 4973
spec 63040 10398 63041
spec 63035 117 63042
refl 63029
law 63044
subst 63032 63028 62959 63043 63045
+ 10469 62576
+ 62557 10470
= 63047 63048
spec 63040 62540 63041
spec 63049 10406 63050
subst 63027 63029 62960 63046 63051
refl 63023
law 63053
subst 63026 63022 62960 63052 63054
+ 10469 8
+ 5 10470
= 63056 63057
spec 63040 1 63041
spec 63058 63014 63059
subst 63021 63023 62961 63055 63060
+ 117 62662
+ 3882 63062
+ 132 62665
+ 10469 63064
= 63065 10470
= 63064 1
+ 117 62661
+ 1 63068
+ 132 62664
+ 5 63070
= 63071 8
= 63070 1
+ 62540 10419
+ 62557 10421
= 63075 62576
refl 63074
law 63077
subst 63076 10419 10406 10424 63078
+ 132 62576
+ 62557 133
= 63080 63081
spec 18694 62540 18695
spec 63082 10398 63083
subst 63073 63074 63014 63079 63084
refl 63069
law 63086
subst 63072 63068 63014 63085 63087
spec 18694 1 18695
spec 10414 62661 63089
subst 63067 63069 63015 63088 63090
refl 63063
law 63092
subst 63066 63062 63015 63091 63093
+ 62908 1
+ 10469 133
= 63095 63096
+ 9599 5
+ 63098 1
= 63099 63036
all 63100
spec 23 3882 4973
spec 63101 117 63102
spec 63097 62662 63103
subst 63013 63063 63016 63094 63104
subst 63013 63016 62961 63061 63105
refl 63009
law 63107
subst 63012 63008 62961 63106 63108
+ 62909 1
+ 62558 63095
= 63110 63111
spec 62599 62542 62600
spec 63112 62662 63113
subst 62958 63009 62962 63109 63114
subst 62958 62962 62915 63007 63115
refl 62954
law 63117
subst 62957 62953 62915 63116 63118
+ 62910 1
+ 17 63110
= 63120 63121
spec 7390 62543 7391
spec 63122 62662 63123
subst 62912 62954 62916 63119 63124
subst 62912 62916 62547 62952 63125
+ 62544 61406
+ 62910 62531
= 63128 63120
= 62531 1
* 62655 1
* 62658 5
= 63132 1
* 62654 1
+ 55 63134
* 62657 5
+ 2748 63136
= 63137 1
+ 1 63134
+ 5 63136
= 63140 8
= 63136 1
* 62539 1
+ 63143 4555
* 62556 5
+ 63145 4710
= 63146 1
+ 62540 4555
+ 62557 4710
= 63149 62576
refl 63148
law 63151
subst 63150 4555 10398 10442 63152
= 63146 11700
= 63145 1
* 132 10398
* 369 2767
= 63157 1
* 11375 369
* 3882 1
* 5 4555
= 63160 63161
spec 86 1 4973
spec 85 132 63163
spec 63162 369 63164
* 4468 369
* 4552 517
= 63167 10439
= 4555 10398
spec 66 132 4973
spec 63169 1 63170
refl 63166
law 63172
subst 63168 4468 11375 63171 63173
= 1 63167
* 4552 1
* 369 59
= 63176 63177
* 4710 1
* 517 59
= 63179 63180
all 63181
spec 86 132 4973
spec 63182 1 63183
spec 63178 369 63184
subst 63175 63166 63156 63185 63173
subst 63158 63166 63159 63174 63186
subst 63158 63159 62540 63165 63187
* 132 4555
* 369 4710
= 63190 4555
refl 63189
law 63192
subst 63191 4555 10398 10442 63193
* 62556 1
* 369 4712
= 63195 63196
spec 63182 369 63183
spec 63197 1 63198
subst 63155 63189 63156 63194 63199
subst 63155 63156 62540 63188 63200
refl 63144
law 63202
subst 63154 63143 62540 63201 63203
subst 63147 63148 62661 63153 63204
* 62657 1
+ 63195 4712
= 63206 63207
* 62812 1
* 62593 1
+ 63210 59
= 63209 63211
all 63212
spec 80 62539 4973
spec 63213 369 63214
spec 63208 1 63215
subst 63142 63144 62661 63205 63216
refl 63139
law 63218
subst 63141 63134 62661 63217 63219
+ 1 63136
= 63137 63221
refl 63135
law 63223
subst 63222 55 1 6659 63224
subst 63138 63139 62662 63220 63225
* 62658 1
+ 55 63206
= 63227 63228
spec 6673 62654 6674
spec 63229 1 63230
subst 63133 63135 62662 63226 63231
= 62531 64
subst 63233 1601 62655 62892 62534
subst 63130 63131 62662 63232 63234
refl 63127
law 63236
subst 63129 61406 62662 63235 63237
+ 1 62531
= 62537 63239
= 62528 1
= 62528 9718
= 62527 1
= 62527 70
refl 62522
law 63245
subst 63244 1601 62655 62892 63246
subst 63243 62688 62551 62731 63247
refl 62523
law 63249
subst 63242 62522 62551 63248 63250
subst 63241 62579 62544 62611 63251
+ 62523 61406
refl 63253
law 63254
subst 63240 62523 62544 63252 63255
subst 62538 63127 62907 63238 63256
subst 62538 62907 62547 63126 63257
subst 62538 62547 62516 62906 63258
subst 62530 61406 17 62536 63259
subst 62521 62523 517 62526 63260
mp 62517 62518 63261
intro 63262
mp 62514 4973 63263
intro 63264
gen 63265
mp 62509 4973 63266
intro 63267
dne 63268
mp 62506 4973 63269
intro 63270
gen 63271
mp 470 62502 63272
intro 63273
dne 63274
mp 484 62496 63275
intro 63276
intro 63277
intro 63278
gen 63279
gen 63280
gen 63281
gen 63282
gen 63283
mp 494 62489 63284
intro 63285
* 671 4495
+ 117 63287
= 63288 1
* 1 16444
* 1 17791
* 117 117
* 17 63292
* 1 63293
+ 17 17791
+ 5 63295
+ 63294 63296
+ 63291 63297
+ 63290 63298
+ 64 63299
* 5 4495
+ 63301 117
* 63302 566
+ 63303 17
= 1 63304
= 63304 1
+ 63294 63295
+ 63291 63307
+ 63290 63308
+ 64 63309
+ 63310 5
* 5 17
* 5 15332
* 117 132
* 5 63314
* 132 132
* 117 63316
* 5 63317
+ 117 63314
+ 63318 63319
+ 63315 63320
+ 63313 63321
+ 63312 63322
+ 63323 17
= 63324 1
+ 63309 5
+ 64 63326
+ 63322 17
+ 63312 63328
+ 63312 1
= 63329 63330
= 63328 1
+ 63308 5
+ 63290 63333
+ 63321 17
+ 63313 63335
+ 63313 1
= 63336 63337
= 63335 1
+ 63307 5
+ 63291 63340
+ 63320 17
+ 63315 63342
+ 63315 1
= 63343 63344
= 63342 1
+ 63295 5
+ 63294 63347
+ 63319 17
+ 63318 63349
+ 63318 1
= 63350 63351
= 63349 1
+ 5 17791
+ 17 63354
+ 117 25
+ 17 118
= 63356 63357
spec 10415 5 10416
spec 63358 17791 63359
+ 17791 5
+ 17 63361
+ 63314 17
+ 117 63363
= 63364 118
+ 63314 1
+ 1 63314
= 63366 63367
spec 15 17791 4973
spec 63368 5 63369
refl 63362
law 63371
subst 63365 63361 63354 63370 63372
+ 63319 1
+ 117 63366
= 63374 63375
spec 10432 17791 10433
spec 63376 5 63377
subst 63353 63362 63355 63373 63378
subst 63353 63355 63296 63360 63379
refl 63348
law 63381
subst 63352 63347 63296 63380 63382
+ 63320 1
+ 63318 63374
= 63384 63385
* 369 369
* 132 63387
* 17 63388
+ 63389 5
+ 63390 1
+ 63389 8
= 63391 63392
all 63393
spec 23 63294 4973
spec 63394 63295 63395
spec 63386 5 63396
subst 63346 63348 63297 63383 63397
refl 63341
law 63399
subst 63345 63340 63297 63398 63400
+ 63321 1
+ 63315 63384
= 63402 63403
* 17 62539
+ 63405 5
+ 63406 1
+ 63405 8
= 63407 63408
all 63409
spec 23 63291 4973
spec 63410 63307 63411
spec 63404 5 63412
subst 63339 63341 63298 63401 63413
refl 63334
law 63415
subst 63338 63333 63298 63414 63416
+ 63322 1
+ 63313 63402
= 63418 63419
* 17 3965
+ 63421 5
+ 63422 1
+ 63421 8
= 63423 63424
all 63425
spec 23 63290 4973
spec 63426 63308 63427
spec 63420 5 63428
subst 63332 63334 63299 63417 63429
refl 63327
law 63431
subst 63331 63326 63299 63430 63432
+ 63323 1
+ 63312 63418
= 63434 63435
+ 63361 1
+ 17791 8
= 63437 63438
all 63439
spec 23 64 4973
spec 63440 63309 63441
spec 63436 5 63442
subst 63325 63327 63300 63433 63443
= 63304 42
= 63303 1
+ 63291 17
+ 64 63447
* 63448 17797
+ 63315 117
+ 63312 63450
* 63451 62841
= 63452 1
+ 64 63290
+ 63454 63308
+ 63312 63313
+ 63456 1
+ 63312 63337
= 63457 63458
spec 63440 63290 63441
spec 63459 63308 63460
* 64 17797
* 63447 17797
+ 63462 63463
* 63312 62841
* 63450 62841
+ 63465 63466
= 63467 1
+ 63454 63463
+ 63456 63466
= 63470 63457
= 63466 1
+ 63291 63294
+ 63473 63295
+ 63315 63318
+ 63475 1
+ 63315 63351
= 63476 63477
spec 63410 63294 63411
spec 63478 63295 63479
* 63291 17797
* 17 17797
+ 63481 63482
* 63315 62841
* 117 62841
+ 63484 63485
= 63486 1
+ 63473 63482
+ 63475 63485
= 63489 63476
= 63485 1
+ 13971 17791
+ 13062 63314
= 63493 63367
spec 53 17 4973
refl 63492
law 63496
subst 63494 13971 17 63495 63497
* 117 221
+ 13062 243
= 63499 63500
* 132 8
+ 4466 4468
= 63502 63503
all 63504
spec 74 17 4973
spec 63505 51 63506
spec 63501 117 63507
subst 63491 63492 63295 63498 63508
refl 63488
law 63510
subst 63490 63482 63295 63509 63511
+ 1 63485
= 63486 63513
= 63484 1
* 63291 51
* 63291 117
+ 63516 63517
* 63315 51
* 63315 132
+ 63519 63520
= 63521 1
+ 63291 63517
+ 63315 63520
= 63524 63344
= 63520 1
* 17791 117
* 1 63527
* 63314 132
* 5 63529
= 63530 59
* 63314 1
* 117 4468
= 63532 63533
* 4466 1
* 132 59
= 63535 63536
all 63537
spec 86 17 4973
spec 63538 117 63539
spec 63534 117 63540
refl 63528
law 63542
subst 63531 63527 63293 63541 63543
* 63315 1
* 5 63532
= 63545 63546
spec 85 17791 63163
spec 63547 117 63548
subst 63526 63528 63294 63544 63549
refl 63523
law 63551
subst 63525 63517 63294 63550 63552
+ 1 63520
= 63521 63554
spec 53 63291 4973
refl 63518
law 63557
subst 63555 63516 63291 63556 63558
subst 63522 63523 63473 63553 63559
* 63315 221
+ 63519 63545
= 63561 63562
* 63405 8
* 63405 5
* 63405 1
+ 63565 63566
= 63564 63567
all 63568
spec 74 63291 4973
spec 63569 51 63570
spec 63563 117 63571
subst 63515 63518 63473 63560 63572
refl 63483
law 63574
subst 63514 63481 63473 63573 63575
subst 63487 63488 63474 63512 63576
* 63450 1
+ 63545 243
= 63578 63579
* 63406 1
+ 63566 59
= 63581 63582
all 63583
spec 80 63291 4973
spec 63584 17 63585
spec 63580 17797 63586
subst 63472 63483 63474 63577 63587
subst 63472 63474 63308 63480 63588
refl 63469
law 63590
subst 63471 63463 63308 63589 63591
+ 1 63466
= 63467 63593
= 63465 1
* 64 51
* 64 117
+ 63596 63597
* 63312 51
* 63312 132
+ 63599 63600
= 63601 1
+ 64 63597
+ 63312 63600
= 63604 63330
* 63312 1
* 5 70
= 63606 63607
spec 85 5 63163
spec 63608 117 63609
refl 63603
law 63611
subst 63605 63597 63290 63610 63612
+ 1 63600
= 63601 63614
spec 53 64 4973
refl 63598
law 63617
subst 63615 63596 64 63616 63618
subst 63602 63603 63454 63613 63619
* 63312 221
+ 63599 63606
= 63621 63622
* 17791 8
* 17791 5
* 17791 1
+ 63625 63626
= 63624 63627
all 63628
spec 74 64 4973
spec 63629 51 63630
spec 63623 117 63631
subst 63595 63598 63454 63620 63632
refl 63464
law 63634
subst 63594 63462 63454 63633 63635
subst 63468 63469 63455 63592 63636
* 63451 1
+ 63606 63578
= 63638 63639
* 63361 1
+ 63626 59
= 63641 63642
all 63643
spec 80 64 4973
spec 63644 63447 63645
spec 63640 17797 63646
subst 63453 63464 63455 63637 63647
subst 63453 63455 63310 63461 63648
* 63448 288
* 63451 566
= 63651 63638
= 1 18715
= 18715 1
= 62868 198
refl 17836
law 63656
subst 63655 9220 117 9222 63657
addS 117 0
law 63659
subst 63654 17836 288 63658 63660
refl 17833
law 63662
subst 63653 17833 288 63661 63663
subst 6521 17833 17797 18718 63664
refl 63650
law 63666
subst 63652 288 17797 63665 63667
* 1 566
= 63303 63669
= 63302 1
+ 64 63291
+ 63672 17
+ 63312 63315
+ 63674 1
+ 63312 63344
= 63675 63676
spec 63440 63291 63441
spec 63677 17 63678
= 63302 9426
= 63301 1
* 1 63354
* 5 25
+ 63312 59
= 63683 63684
spec 73 5 62749
spec 63685 17791 63686
= 63301 59
= 4495 1
= 4495 42
refl 450
law 63691
subst 63690 353 17791 17807 63692
subst 63689 63361 63354 63370 63693
refl 453
law 63695
subst 63688 450 63354 63694 63696
subst 63681 63682 63672 63687 63697
refl 454
law 63699
subst 63680 453 63672 63698 63700
subst 63671 63673 63448 63679 63701
refl 455
law 63703
subst 63670 454 63448 63702 63704
subst 63446 63650 63449 63668 63705
subst 63446 63449 63310 63649 63706
refl 456
law 63708
subst 63445 455 63310 63707 63709
subst 63306 63311 63300 63444 63710
subst 63305 456 63300 63711 63709
+ 63294 63354
+ 63291 63713
+ 63290 63714
+ 64 63715
+ 17 63716
+ 17 63314
+ 63318 63718
+ 63315 63719
+ 63313 63720
+ 63312 63721
+ 117 63722
= 63723 1
+ 17 63715
+ 64 63725
+ 117 63721
+ 63312 63727
= 63728 63330
= 63727 1
+ 17 63714
+ 63290 63731
+ 117 63720
+ 63313 63733
= 63734 63337
= 63733 1
+ 17 63713
+ 63291 63737
+ 117 63719
+ 63315 63739
= 63740 63344
= 63739 1
+ 63294 63355
+ 117 63718
+ 63318 63744
= 63745 63351
refl 63743
law 63747
subst 63746 63355 63296 63360 63748
+ 117 63351
+ 63318 118
= 63750 63751
spec 10415 63294 10416
spec 63752 63354 63753
subst 63742 63743 63297 63749 63754
refl 63738
law 63756
subst 63741 63737 63297 63755 63757
+ 117 63344
+ 63315 118
= 63759 63760
spec 10415 63291 10416
spec 63761 63713 63762
subst 63736 63738 63298 63758 63763
refl 63732
law 63765
subst 63735 63731 63298 63764 63766
+ 117 63337
+ 63313 118
= 63768 63769
spec 10415 63290 10416
spec 63770 63714 63771
subst 63730 63732 63299 63767 63772
refl 63726
law 63774
subst 63729 63725 63299 63773 63775
+ 117 63330
+ 63312 118
= 63777 63778
spec 10415 64 10416
spec 63779 63715 63780
subst 63724 63726 63300 63776 63781
= 63288 118
= 63287 1
+ 1 2914
+ 51 63785
* 63786 63354
+ 5 15024
+ 51 63788
* 63789 63718
= 63790 1
+ 63290 63473
+ 64 63792
+ 63354 63793
+ 63313 63475
+ 63312 63795
+ 63718 63796
= 63797 1
+ 63294 17791
+ 63291 63799
+ 63290 63800
+ 64 63801
+ 5 63802
+ 63318 63314
+ 63315 63804
+ 63313 63805
+ 63312 63806
+ 17 63807
= 63808 1
+ 5 63801
+ 64 63810
+ 17 63806
+ 63312 63812
= 63813 63330
= 63812 1
+ 5 63800
+ 63290 63816
+ 17 63805
+ 63313 63818
= 63819 63337
= 63818 1
+ 5 63799
+ 63291 63822
+ 17 63804
+ 63315 63824
= 63825 63344
+ 17 63351
+ 63318 25
= 63827 63828
spec 7274 63294 7275
spec 63829 17791 63830
refl 63823
law 63832
subst 63826 63822 63713 63831 63833
+ 17 63344
+ 63315 25
= 63835 63836
spec 7274 63291 7275
spec 63837 63799 63838
subst 63821 63823 63714 63834 63839
refl 63817
law 63841
subst 63820 63816 63714 63840 63842
+ 17 63337
+ 63313 25
= 63844 63845
spec 7274 63290 7275
spec 63846 63800 63847
subst 63815 63817 63715 63843 63848
refl 63811
law 63850
subst 63814 63810 63715 63849 63851
+ 17 63330
+ 63312 25
= 63853 63854
spec 7274 64 7275
spec 63855 63801 63856
subst 63809 63811 63716 63852 63857
+ 17791 63793
+ 5 63859
+ 63314 63796
+ 17 63861
= 63862 25
= 63861 1
+ 17791 63792
+ 64 63865
+ 63314 63795
+ 63312 63867
= 63868 63330
= 63867 1
+ 17791 63473
+ 63290 63871
+ 63314 63475
+ 63313 63873
= 63874 63337
= 63873 1
+ 17791 63294
+ 63291 63877
+ 63314 63318
+ 63315 63879
= 63880 63344
spec 63368 63294 63369
refl 63878
law 63883
subst 63881 63877 63799 63882 63884
+ 63314 63344
+ 63315 63366
= 63886 63887
+ 62539 8
+ 62539 1
+ 5 63890
= 63889 63891
all 63892
spec 34 17791 4973
spec 63893 63291 63894
spec 63888 63294 63895
subst 63876 63878 63800 63885 63896
refl 63872
law 63898
subst 63875 63871 63800 63897 63899
+ 63314 63337
+ 63313 63366
= 63901 63902
spec 63893 63290 63894
spec 63903 63473 63904
subst 63870 63872 63801 63900 63905
refl 63866
law 63907
subst 63869 63865 63801 63906 63908
+ 63314 63330
+ 63312 63366
= 63910 63911
spec 63893 64 63894
spec 63912 63792 63913
subst 63864 63866 63802 63909 63914
refl 63860
law 63916
subst 63863 63859 63802 63915 63917
+ 63718 1
+ 17 63366
= 63919 63920
spec 7390 17791 7391
spec 63921 63793 63922
subst 63798 63860 63803 63918 63923
subst 63798 63803 63716 63858 63924
* 51 63354
* 63785 63354
+ 63926 63927
* 51 63718
* 63788 63718
+ 63929 63930
= 63931 1
+ 63354 63927
+ 63718 63930
= 63934 63919
= 63930 1
+ 63290 63294
+ 63672 63937
+ 63313 63318
+ 63674 63939
= 63940 1
+ 63291 63937
+ 64 63942
+ 63315 63939
+ 63312 63944
= 63945 63330
+ 63315 63337
+ 63313 63344
= 63947 63948
+ 63405 1
+ 5 63950
= 63408 63951
all 63952
spec 34 63291 4973
spec 63953 63290 63954
spec 63949 63294 63955
refl 63943
law 63957
subst 63946 63942 63792 63956 63958
spec 63677 63937 63678
subst 63941 63943 63793 63959 63960
* 2914 63354
+ 63682 63962
* 5 63718
* 15024 63718
+ 63964 63965
= 63966 1
+ 63672 63962
+ 63674 63965
= 63969 63675
= 63965 1
* 2914 5
* 2914 17791
+ 63972 63973
* 15024 17
* 15024 63314
+ 63975 63976
= 63977 1
+ 63290 63973
+ 63313 63976
= 63980 63337
= 63976 1
* 117 17791
* 1 63983
* 132 63314
* 5 63985
= 63986 59
= 63985 1
* 353 117
* 4494 132
= 63990 11375
refl 63989
law 63992
subst 63991 353 17791 17807 63993
= 1 63990
* 4494 1
* 132 243
= 63996 63997
all 63178
spec 86 117 4973
spec 63999 17 64000
spec 63998 117 64001
subst 63995 63989 63983 64002 63993
subst 63988 63989 63527 63994 64003
subst 63988 63527 63293 63541 64004
refl 63984
law 64006
subst 63987 63983 63293 64005 64007
* 15024 1
* 5 4468
= 64009 64010
spec 85 117 63163
spec 64011 17791 64012
subst 63982 63984 63294 64008 64013
refl 63979
law 64015
subst 63981 63973 63294 64014 64016
+ 1 63976
= 63977 64018
= 63975 1
* 1 153
* 5 151
= 64022 59
spec 11376 5 11377
refl 64021
law 64025
subst 64023 153 16444 64024 64026
spec 64011 5 64012
subst 64020 64021 63290 64027 64028
refl 63974
law 64030
subst 64019 63972 63290 64029 64031
subst 63978 63979 63937 64017 64032
* 15024 25
+ 63975 64009
= 64034 64035
* 17 369
* 64037 8
* 64037 5
* 64037 1
+ 64039 64040
= 64038 64041
all 64042
spec 74 2914 4973
spec 64043 5 64044
spec 64036 17791 64045
subst 63971 63974 63937 64033 64046
refl 63968
law 64048
subst 63970 63962 63937 64047 64049
+ 1 63965
= 63966 64051
refl 63963
law 64053
subst 64052 63682 63672 63687 64054
subst 63967 63968 63938 64050 64055
* 63788 1
+ 59 64009
= 64057 64058
spec 79 2914 62775
spec 64059 63354 64060
subst 63936 63963 63938 64056 64061
subst 63936 63938 63793 63961 64062
refl 63933
law 64064
subst 63935 63927 63793 64063 64065
+ 1 63930
= 63931 64067
= 63929 1
* 51 17791
+ 2748 64070
* 51 63314
+ 7297 64072
= 64073 1
+ 5 64070
+ 17 64072
= 64076 25
spec 56 17791 4973
refl 64075
law 64079
subst 64077 64070 17791 64078 64080
+ 1 64072
= 64073 64082
refl 64071
law 64084
subst 64083 2748 5 7303 64085
subst 64074 64075 63354 64081 64086
* 51 25
+ 7297 55
= 64088 64089
spec 7320 5 7321
spec 64090 17791 64091
subst 64069 64071 63354 64087 64092
refl 63928
law 64094
subst 64068 63926 63354 64093 64095
subst 63932 63933 63794 64066 64096
* 63789 1
+ 55 64057
= 64098 64099
spec 6673 63785 6674
spec 64100 63354 64101
subst 63791 63928 63794 64097 64102
subst 63791 63794 63716 63925 64103
* 63786 450
* 63789 4495
= 64106 64098
refl 64105
law 64108
subst 64107 450 63354 63694 64109
* 1 4495
= 63287 64111
= 671 1
+ 63785 51
+ 63788 51
= 64115 1
+ 51 2914
+ 1 64117
spec 6541 2914 6543
+ 2914 51
+ 1 64120
+ 15024 51
+ 5 64122
= 64123 8
+ 15024 1
+ 1 15024
= 64125 64126
spec 15 2914 4973
spec 64127 51 64128
refl 64121
law 64130
subst 64124 64120 64117 64129 64131
+ 63788 1
+ 5 64125
= 64133 64134
spec 22 2914 6613
spec 64135 51 64136
subst 64116 64121 64118 64132 64137
subst 64116 64118 63786 64119 64138
s 63785
= 1 64115
+ 63785 0
s 64142
+ 63788 0
s 64144
= 64145 198
add0 63785
law 64147
refl 64143
law 64149
subst 64146 64142 63785 64148 64150
addS 63785 0
law 64152
subst 64116 64143 64140 64151 64153
refl 64114
law 64155
subst 64141 64114 64140 64154 64156
= 671 198
= 573 1
* 17797 1
* 62841 5
= 64161 1
+ 55 243
+ 2748 4466
= 64164 1
+ 1 243
+ 5 4466
= 64167 8
refl 64166
law 64169
subst 64168 243 2914 11378 64170
+ 1 4466
= 64164 64172
refl 64163
law 64174
subst 64173 55 1 6659 64175
subst 64165 64166 63785 64171 64176
* 62841 1
+ 55 4468
= 64178 64179
spec 6673 117 6674
spec 64180 1 64181
subst 64162 64163 63785 64177 64182
= 573 64
refl 293
law 64185
subst 64184 288 17797 63665 64186
subst 64159 64160 63785 64183 64187
refl 449
law 64189
subst 64158 293 63785 64188 64190
subst 64113 64140 64114 64157 64191
subst 64113 64114 63786 64139 64192
refl 451
law 64194
subst 64112 449 63786 64193 64195
subst 63784 64105 63787 64110 64196
subst 63784 63787 63716 64104 64197
refl 452
law 64199
subst 63783 451 63716 64198 64200
subst 63289 63717 63300 63782 64201
subst 63289 63300 456 63712 64202
gen 64203
gen 64204
gen 64205
gen 64206
mp 461 63286 64207
intro 64208
imp 428 62120
all 64210
imp 64211 89
all 64212
imp 64213 89
imp 209 64214
all 64215
spec 64215 1 4973
spec 97 1 4973
mp 97 64217 64218
intro 64219
imp 292 62120
all 64221
imp 64222 89
all 64223
imp 64224 89
imp 384 64225
imp 64215 64226
all 64227
imp 33196 439
all 64229
imp 64230 89
all 64231
imp 64232 89
imp 102 64233
ind 64215
* 3005 1
* 308 0
s 64237
= 64236 64238
imp 64239 89
all 64240
imp 64241 89
imp 33196 64242
all 64243
spec 64231 0 4973
spec 186 1 4973
imp 102 191
imp 2766 64247
spec 9858 0 9859
spec 64248 1 64249
mp 33196 64250 4973
mp 102 64251 10624
mp 185 64246 64252
intro 64253
dne 64254
intro 64255
gen 64256
mp 64244 64245 64257
intro 64258
intro 64259
mp 64234 64235 64260
spec 61365 5 61366
mp 107 64262 61368
mp 384 64263 4973
mp 209 4973 64264
* 60996 17
s 64266
= 62128 64267
imp 64268 89
all 64269
imp 64270 89
imp 12084 64271
all 64272
imp 64273 89
all 64274
imp 64275 89
* 389 5
= 64277 62305
imp 64278 89
all 64279
imp 64280 89
imp 64281 89
all 64282
* 519 5
= 64284 62316
imp 64285 89
all 64286
imp 64287 89
imp 64288 89
all 64289
imp 64290 89
imp 4320 64291
imp 10010 64292
imp 60994 64293
imp 4684 64294
imp 11069 61040
imp 234 64296
all 64297
* 690 5
s 62341
= 64299 64300
imp 64301 89
all 64302
imp 64303 89
imp 64304 89
all 64305
imp 64306 89
imp 384 64307
imp 61121 64308
imp 64298 64309
imp 8287 64310
all 64311
= 59 695
imp 64313 89
all 64314
imp 64315 89
imp 368 64316
imp 234 64317
all 64318
* 3915 5
* 16290 1
s 64321
= 64320 64322
imp 64323 89
all 64324
imp 64325 89
imp 64326 89
all 64327
imp 64328 89
imp 384 64329
imp 380 64330
imp 64319 64331
imp 8342 64332
all 64333
all 64334
spec 405 117 4973
spec 64335 17 64336
spec 64312 17 64337
spec 64295 5 64338
mp 364 64339 4973
mp 376 64340 4973
mp 10006 64341 10053
mp 2414 64342 4973
* 62431 17
s 64344
= 62457 64345
imp 64346 89
all 64347
imp 64348 89
imp 12099 64349
all 64350
imp 64351 89
all 64352
imp 64353 89
= 7 854
imp 64355 89
all 64356
imp 64357 89
* 16643 1
* 61262 17
s 64360
= 64359 64361
imp 64362 89
all 64363
imp 64364 89
imp 64358 64365
all 64366
imp 64367 89
all 64368
imp 64369 89
* 132 64345
+ 64371 17
* 62431 64372
s 64373
= 62457 64374
imp 64375 89
all 64376
imp 64377 89
imp 12099 64378
all 64379
* 17 62305
+ 64381 1
spec 64368 64382 4973
* 3915 1
= 64384 5
imp 64385 89
all 64386
imp 64387 89
s 62531
* 62177 64389
* 117 64389
+ 64391 5
* 60996 64392
s 64393
= 1 64374
* 62431 1
s 64396
* 132 64397
+ 64398 1
* 62431 64399
s 64400
* 62433 64397
= 64401 64402
* 61262 1
s 64404
* 5 64405
+ 64406 1
* 61262 64407
s 64408
* 61262 5
s 64410
* 64411 64405
= 64409 64412
all 64413
spec 416 60996 4973
spec 64414 117 64415
spec 64403 5 64416
refl 64394
law 64418
subst 64395 64394 64390 64417 64419
imp 7034 89
* 62433 64345
= 62457 64422
imp 64423 89
all 64424
imp 64425 89
* 61262 369
s 64427
= 64384 64428
imp 64429 89
all 64430
imp 64431 89
* 64428 5
= 64384 64433
imp 64434 89
all 64435
imp 64436 89
imp 64432 64437
= 62385 17
imp 64439 89
all 64440
imp 64441 89
= 62385 69
imp 64443 89
all 64444
imp 64445 89
imp 64442 64446
all 64447
* 198 517
s 64449
spec 254 64450 4973
spec 64448 62177 64451
spec 64438 64389 64452
= 64359 64428
imp 64454 89
all 64455
imp 64456 89
imp 8304 64457
spec 64458 1 4973
spec 214 132 62075
spec 256 132 11822
mp 12099 64461 4973
mp 44752 64460 64462
mp 64421 64463 4973
mp 4503 64459 64464
mp 62461 64453 64465
mp 64426 4973 64466
intro 64467
* 61262 117
s 64469
* 64428 64470
= 64359 64471
imp 64472 89
all 64473
imp 64474 89
subst 3511 1 132 4973 7104
* 854 695
s 64477
* 64478 1
= 64479 5
imp 64480 89
all 64481
imp 64482 89
* 64389 62177
= 1 64422
* 62433 1
* 1 62433
= 64486 64487
spec 66 62177 4973
spec 64488 64389 64489
refl 64390
law 64491
subst 64485 64390 64484 64490 64492
* 16260 1
= 64494 64345
imp 64495 89
all 64496
imp 64497 89
= 64479 64470
imp 64499 89
all 64500
imp 64501 89
* 64470 5
= 64479 64503
imp 64504 89
all 64505
imp 64506 89
imp 64502 64507
* 2006 762
s 64509
* 64510 1
= 64511 17
imp 64512 89
all 64513
imp 64514 89
= 64511 69
imp 64516 89
all 64517
imp 64518 89
imp 64515 64519
all 64520
spec 254 16231 4973
spec 64521 64389 64522
spec 64508 62177 64523
* 16231 17
= 64525 64389
spec 64496 17 4973
mp 64526 64527 4973
intro 64528
mp 64498 64524 64529
subst 64483 64484 64390 64493 64530
subst 64475 132 1 64476 64531
mp 64426 4973 64532
intro 64533
mp 64421 64468 64534
intro 64535
dne 64536
subst 64388 64390 64394 64420 64537
intro 64538
gen 64539
mp 64380 64383 64540
intro 64541
mp 64370 4973 64542
intro 64543
gen 64544
mp 64280 4973 64545
intro 64546
dne 64547
mp 64354 4973 64548
intro 64549
gen 64550
mp 64283 64343 64551
intro 64552
dne 64553
mp 64276 4973 64554
intro 64555
gen 64556
mp 64213 64265 64557
intro 64558
dne 64559
intro 64560
intro 64561
gen 64562
mp 64228 64261 64563
mp 64216 64220 64564
intro 64565
intro 64566
gen 64567
gen 64568
mp 448 64209 64569
intro 64570
s 153
* 17 64572
+ 64573 5
* 117 64574
s 64575
= 64576 1
* 17 17
* 5 64578
* 1 64579
+ 7440 63312
+ 64580 64581
+ 51 64582
s 353
* 64584 64572
= 1 64585
= 64585 1
+ 51 63312
+ 51 7440
* 64588 64589
+ 51 17791
+ 51 16444
* 64591 64592
= 64593 1
+ 64580 63312
+ 64589 64595
* 5 63293
+ 64597 17791
+ 64592 64598
= 64599 1
+ 7440 64595
+ 51 64601
+ 16444 64598
+ 51 64603
= 64604 221
+ 64597 1
+ 16444 64606
+ 16444 1
+ 64597 64608
= 64607 64609
+ 15332 8
+ 15332 1
+ 5 64612
= 64611 64613
all 64614
spec 34 7440 4973
spec 64615 64580 64616
spec 64610 63312 64617
refl 64602
law 64619
subst 64605 64601 64582 64618 64620
+ 64592 1
+ 51 64608
= 64622 64623
spec 6550 7440 6551
spec 64624 64595 64625
subst 64600 64602 64583 64621 64626
* 51 64589
* 63312 64589
+ 64628 64629
* 51 64592
* 17791 64592
+ 64631 64632
= 64633 1
+ 64589 64629
+ 64592 64632
= 64636 64622
= 64632 1
+ 63312 64580
+ 17791 1
+ 1 17791
= 64640 64641
spec 15 63312 4973
spec 64642 64580 64643
* 63312 7440
+ 63599 64645
* 17791 51
* 17791 16444
+ 64647 64648
= 64649 1
+ 63312 64645
+ 17791 64648
= 64652 64640
= 64648 1
* 1 64578
* 5 64655
* 5 63292
* 17 64657
= 64658 1
* 64 64578
spec 63608 64578 63609
* 59 64578
* 69 63292
* 1 63292
= 64663 64664
= 70 7440
spec 66 5 4973
spec 64666 1 64667
refl 64662
law 64669
subst 64665 59 64 64668 64670
= 1 64663
* 153 1
* 117 59
= 64673 64674
all 64675
spec 86 5 4973
spec 64676 1 64677
spec 84 64578 64678
subst 64672 64662 64656 64679 64670
subst 64659 64662 64660 64671 64680
subst 64659 64660 64580 64661 64681
* 17 7440
* 5 64683
* 117 16444
* 17 64685
= 64686 70
= 64685 1
* 7440 17
* 16444 1
* 5 243
= 64690 64691
spec 85 17 63163
spec 64692 17 64693
* 70 17
* 153 117
= 64696 2914
refl 64695
law 64698
subst 64697 70 7440 10327 64699
= 1 64696
spec 63538 1 63539
spec 64675 17 64702
subst 64701 64695 64683 64703 64699
subst 64688 64695 64689 64700 64704
subst 64688 64689 64655 64694 64705
refl 64684
law 64707
subst 64687 64683 64655 64706 64708
* 17 243
= 63626 64710
spec 64676 17 64677
spec 64711 7440 64712
subst 64654 64684 64656 64709 64713
subst 64654 64656 64580 64682 64714
refl 64651
law 64716
subst 64653 64645 64580 64715 64717
+ 1 64648
= 64649 64719
spec 53 63312 4973
refl 64646
law 64722
subst 64720 63599 63312 64721 64723
subst 64650 64651 64639 64718 64724
* 17791 221
+ 64647 63626
= 64726 64727
* 63314 8
* 63314 5
+ 64730 63532
= 64729 64731
all 64732
spec 74 63312 4973
spec 64733 51 64734
spec 64728 7440 64735
subst 64638 64646 64639 64725 64736
subst 64638 64639 64595 64644 64737
refl 64635
law 64739
subst 64637 64629 64595 64738 64740
+ 1 64632
= 64633 64742
= 64631 1
* 51 7440
+ 7295 64745
* 51 16444
+ 7295 64747
= 64748 1
+ 51 64745
+ 51 64747
= 64751 221
spec 56 7440 4973
refl 64750
law 64754
subst 64752 64745 7440 64753 64755
+ 1 64747
= 64748 64757
refl 64746
law 64759
subst 64758 7295 51 7309 64760
subst 64749 64750 64589 64756 64761
spec 7316 7440 7322
subst 64744 64746 64589 64762 64763
refl 64630
law 64765
subst 64743 64628 64589 64764 64766
subst 64634 64635 64596 64741 64767
* 64591 1
+ 55 63626
= 64769 64770
spec 6673 63312 6674
spec 64771 64589 64772
subst 64594 64630 64596 64768 64773
subst 64594 64596 64583 64627 64774
* 64588 407
* 64591 64572
= 64777 64769
= 64572 1
+ 7440 51
+ 1 16444
= 64608 64781
spec 15 7440 4973
spec 64782 51 64783
s 7440
+ 16444 51
= 1 64786
= 64786 1
+ 7440 0
s 64789
+ 16444 0
s 64791
= 64792 198
add0 7440
law 64794
refl 64790
law 64796
subst 64793 64789 7440 64795 64797
addS 7440 0
law 64799
subst 64788 64790 64785 64798 64800
refl 64780
law 64802
subst 64787 64780 64785 64801 64803
= 64572 198
refl 407
law 64806
subst 64805 70 7440 10327 64807
subst 64779 64785 64780 64804 64808
subst 64779 64780 64589 64784 64809
refl 64776
law 64811
subst 64778 407 64589 64810 64812
* 1 64572
= 64585 64814
= 64584 1
+ 63312 51
spec 64642 51 64643
s 63312
+ 17791 51
= 1 64820
= 64820 1
+ 63312 0
s 64823
+ 17791 0
s 64825
= 64826 198
add0 63312
law 64828
refl 64824
law 64830
subst 64827 64823 63312 64829 64831
addS 63312 0
law 64833
subst 64822 64824 64819 64832 64834
refl 64817
law 64836
subst 64821 64817 64819 64835 64837
= 64584 198
spec 10325 5 10326
refl 412
law 64841
subst 64839 69 63312 64840 64842
subst 64816 64819 64817 64838 64843
subst 64816 64817 64588 64818 64844
refl 413
law 64846
subst 64815 412 64588 64845 64847
subst 64587 64776 64590 64813 64848
subst 64587 64590 64583 64775 64849
subst 64586 413 64583 64850 64847
+ 64582 51
+ 16444 17791
+ 64597 64853
+ 64854 51
= 64855 1
+ 51 64581
+ 64580 64857
+ 64597 221
+ 51 64606
= 64859 64860
* 17 63317
+ 64862 8
+ 64862 1
+ 5 64864
= 64863 64865
all 64866
spec 34 64580 4973
spec 64867 51 64868
spec 64861 64581 64869
+ 64581 51
+ 64580 64871
+ 64853 51
+ 64597 64873
= 64874 64606
= 64873 1
+ 7440 64588
+ 16444 221
= 64878 64623
spec 64615 51 64616
spec 64879 63312 64880
+ 7440 64817
+ 16444 64820
= 64883 64608
refl 64882
law 64885
subst 64884 64817 64588 64818 64886
+ 64853 1
+ 16444 64640
= 64888 64889
+ 15332 5
+ 64891 1
= 64892 64611
all 64893
spec 23 7440 4973
spec 64894 63312 64895
spec 64890 51 64896
subst 64876 64882 64877 64887 64897
subst 64876 64877 64857 64881 64898
refl 64872
law 64900
subst 64875 64871 64857 64899 64901
+ 64854 1
+ 64597 64888
= 64903 64904
+ 64862 5
+ 64906 1
= 64907 64863
all 64908
spec 23 64580 4973
spec 64909 64581 64910
spec 64905 51 64911
subst 64856 64872 64858 64902 64912
subst 64856 64858 64583 64870 64913
s 64582
= 1 64855
+ 64582 0
s 64917
+ 64854 0
s 64919
= 64920 198
add0 64582
law 64922
refl 64918
law 64924
subst 64921 64917 64582 64923 64925
addS 64582 0
law 64927
subst 64856 64918 64915 64926 64928
refl 64852
law 64930
subst 64916 64852 64915 64929 64931
= 64576 198
= 64575 1
* 1 63312
+ 64935 5
+ 1 64936
* 17 64937
* 5 17791
+ 64939 17
+ 5 64940
* 117 64941
= 64942 1
* 17 64936
+ 70 64944
* 117 64940
+ 153 64946
= 64947 1
+ 7440 64944
+ 16444 64946
= 64950 64608
= 64946 1
* 17 64935
+ 64953 69
* 117 64939
+ 64955 353
= 64956 1
+ 64580 69
+ 64597 353
= 64959 64606
refl 64958
law 64961
subst 64960 69 63312 64840 64962
+ 1 353
= 64956 64964
= 64955 1
* 17 63312
* 1 64967
* 5 63983
= 64969 59
= 63983 1
* 63312 17
spec 64711 17 64712
* 69 17
= 63989 2914
refl 64974
law 64976
subst 64975 69 63312 64840 64977
= 1 63989
* 353 1
* 117 70
= 64980 64981
spec 63538 5 63539
spec 64982 17 64983
subst 64979 64974 64967 64984 64977
subst 64971 64974 64972 64978 64985
subst 64971 64972 64579 64973 64986
refl 64968
law 64988
subst 64970 64967 64579 64987 64989
* 7440 63312
spec 64692 63312 64693
* 70 63312
* 153 17791
= 64994 63291
refl 64993
law 64996
subst 64995 70 7440 10327 64997
= 1 64994
spec 64675 63312 64702
subst 64999 64993 64953 65000 64997
subst 64966 64993 64991 64998 65001
subst 64966 64991 64968 64992 65002
subst 64966 64968 64580 64990 65003
refl 64954
law 65005
subst 64965 64953 64580 65004 65006
subst 64957 64958 64595 64963 65007
+ 64939 1
* 117 65009
+ 64955 243
= 65010 65011
spec 63505 64935 63506
spec 65012 5 65013
subst 64952 64954 64595 65008 65014
refl 64949
law 65016
subst 64951 64944 64595 65015 65017
+ 1 64946
= 64947 65019
refl 64945
law 65021
subst 65020 70 7440 10327 65022
subst 64948 64949 64601 65018 65023
spec 63505 1 63506
spec 62712 64936 65025
subst 64943 64945 64601 65024 65026
subst 64943 64601 64582 64618 65027
= 64575 243
= 64574 1
+ 64936 1
+ 64940 5
= 65032 1
+ 64935 13
+ 64939 8
+ 5 65009
= 65035 65036
* 17 63314
+ 65038 8
+ 65038 1
+ 5 65040
= 65039 65041
all 65042
spec 34 64935 4973
spec 65043 1 65044
spec 65037 5 65045
+ 64935 8
+ 64939 18
= 65048 65009
refl 65047
law 65050
subst 65049 8 13 11435 65051
+ 64940 1
+ 64939 25
= 65053 65054
+ 65038 5
+ 65056 1
= 65057 65039
all 65058
spec 23 64935 4973
spec 65059 5 65060
spec 65055 1 65061
subst 65033 65047 65034 65052 65062
subst 65033 65034 64937 65046 65063
= 64574 13
= 64573 1
* 5 64589
* 17 64592
= 65068 1
+ 5 64935
spec 7341 64935 7342
* 5 7440
+ 4190 65072
* 17 16444
+ 13971 65074
= 65075 1
+ 5 65072
+ 17 65074
= 65078 25
= 65074 1
* 64 17
spec 63608 17 63609
* 59 17
* 69 117
= 65084 2914
refl 65083
law 65086
subst 65085 59 64 64668 65087
= 1 65084
spec 84 17 64678
subst 65089 65083 65072 65090 65087
subst 65080 65083 65081 65088 65091
subst 65080 65081 64935 65082 65092
refl 65077
law 65094
subst 65079 65072 64935 65093 65095
+ 1 65074
= 65075 65097
refl 65073
law 65099
subst 65098 4190 5 13944 65100
subst 65076 65077 65070 65096 65101
spec 62728 7440 62729
subst 65069 65073 65070 65102 65103
subst 65069 65070 64936 65071 65104
= 64573 70
refl 408
law 65107
subst 65106 407 64589 64810 65108
subst 65066 65067 64936 65105 65109
refl 409
law 65111
subst 65065 408 64936 65110 65112
subst 65030 65031 64937 65064 65113
refl 410
law 65115
subst 65029 409 64937 65114 65116
subst 64934 64938 64582 65028 65117
refl 411
law 65119
subst 64933 410 64582 65118 65120
subst 64577 64915 64852 64932 65121
subst 64577 64852 64583 64914 65122
subst 64577 64583 413 64851 65123
gen 65124
gen 65125
gen 65126
mp 417 64571 65127
intro 65128
* 15620 5
* 16231 1
s 65131
= 65130 65132
imp 65133 89
all 65134
imp 65135 89
imp 65136 89
all 65137
imp 65138 89
= 58 369
imp 65140 89
all 65141
spec 60993 198 4973
mp 225 65143 34950
= 118 132
imp 65145 89
all 65146
imp 65147 89
spec 9854 117 9860
+ 198 5
= 65150 17
spec 426 5 4973
+ 6 17
= 65153 1
+ 51 13
+ 173 5
= 1 65156
= 65156 1
+ 7260 5
= 65159 1
+ 51 18
= 65161 221
refl 6540
law 65163
subst 65162 8 13 11435 65164
spec 7282 1 7283
subst 65160 6540 65155 65165 65166
= 65156 13
refl 7
law 65169
subst 65168 6 6531 7361 65170
subst 65158 6548 65155 65167 65171
subst 65157 7 65155 65172 65170
+ 221 5
spec 6549 5 6552
= 65153 42
refl 65150
law 65177
subst 65176 198 221 6581 65178
subst 65154 65174 65155 65175 65179
subst 65154 65155 7 65173 65180
subst 65154 7 17 4973 65181
mp 65151 65152 65182
intro 65183
mp 428 65149 65184
mp 65148 65185 4973
mp 4320 65144 65186
* 1586 5
s 64494
= 65188 65189
imp 65190 89
all 65191
imp 65192 89
imp 65193 89
all 65194
imp 65195 89
* 15620 1
* 15619 15619
* 15619 65198
s 65199
= 65197 65200
imp 65201 89
all 65202
= 221 15619
imp 65204 89
all 65205
imp 65206 89
spec 351 385 4973
= 221 573
imp 65209 89
all 65210
imp 65211 89
imp 234 65212
imp 8035 65213
spec 241 173 4973
spec 65214 369 65215
mp 8031 65216 62283
mp 8287 65217 4973
mp 65207 65208 65218
* 568 695
s 65220
* 65221 5
s 64479
= 65222 65223
imp 65224 89
all 65225
imp 65226 89
imp 65227 89
all 65228
imp 65229 89
* 566 17
* 566 1585
* 65231 65232
+ 65233 5
* 1586 65234
= 65235 65189
imp 65236 89
all 65237
imp 65238 89
* 288 15619
* 4209 65240
+ 65241 1
spec 65228 65242 4973
* 15620 65242
* 16231 65241
s 65245
= 65244 65246
spec 65237 65241 4973
= 65235 1
* 15620 65241
+ 65250 65197
* 1586 65233
+ 65252 65188
= 65253 1
+ 65250 65200
* 1585 1585
* 1585 65256
s 65257
+ 65252 65258
= 65259 1
* 518 65241
s 65261
+ 65250 65262
* 16144 65233
s 65264
+ 65252 65265
= 65266 1
+ 15620 518
* 65268 65241
s 65269
+ 1586 16144
* 65271 65233
s 65272
* 1 65233
s 65274
= 65273 65275
= 1 16260
= 16260 1
+ 288 173
* 65279 517
s 65280
+ 566 288
* 65282 524
s 65283
= 65284 1
+ 15619 518
s 65286
= 1 65271
+ 1586 1
+ 1585 1
s 65290
= 65289 65291
spec 11 15619 4973
spec 65292 518 65293
refl 65268
law 65295
subst 65288 65268 65287 65294 65296
= 65284 198
* 65282 1
+ 576 293
= 65299 65300
* 51242 1
+ 61572 59
= 65302 65303
all 65304
spec 80 288 4973
spec 65305 173 65306
spec 65301 517 65307
refl 65281
law 65309
subst 65298 65280 65286 65308 65310
subst 65285 65287 65268 65297 65311
s 9349
= 16260 65313
+ 288 17
s 65315
= 1 65282
addS 288 17
law 65318
refl 65279
law 65320
subst 65317 65279 65316 65319 65321
= 568 198
+ 566 117
= 1 65324
refl 65315
law 65326
subst 65325 65315 132 4973 65327
refl 566
law 65329
subst 65323 132 65315 65328 65330
subst 62864 65316 65279 65322 65331
refl 16231
law 65333
subst 65314 566 65279 65332 65334
subst 65278 65281 65268 65312 65335
subst 65277 16231 65268 65336 65334
refl 65270
law 65338
subst 65276 65268 16231 65337 65339
+ 65250 65261
s 65341
+ 65252 65264
s 65343
= 65344 198
= 1 65272
* 65271 1
* 1586 1
* 16144 1
+ 65348 65349
= 65347 65350
+ 65221 5
* 65352 1
* 65221 1
+ 65354 59
= 65353 65355
all 65356
spec 80 15620 4973
spec 65357 518 65358
spec 65351 65241 65359
refl 65269
law 65361
subst 65346 65269 65341 65360 65362
refl 65342
law 65364
subst 65345 65341 65269 65363 65365
addS 65250 65261
law 65367
subst 65267 65342 65270 65366 65368
subst 65267 65270 65246 65340 65369
+ 65252 198
= 65259 65371
= 1 65264
= 65264 1
* 173 4209
* 517 65240
* 65375 65376
* 524 65232
* 1 65378
= 65379 65257
* 288 65231
= 1 65381
= 65381 1
* 288 11089
* 288 17
* 566 65385
= 65386 576
refl 65384
law 65388
subst 65387 11089 517 4973 65389
+ 64939 16444
+ 63312 65391
+ 5 65392
= 1 65386
= 65386 1
+ 5 63312
* 17797 65396
* 62841 63295
= 65398 1
+ 65396 65391
+ 63295 1
+ 17 64640
= 65401 65402
spec 7390 63312 7391
spec 65403 65391 65404
* 51 65396
* 117 65396
+ 65406 65407
* 51 63295
* 132 63295
+ 65409 65410
= 65411 1
+ 65396 65407
+ 63295 65410
= 65414 65401
= 65410 1
+ 16444 64939
+ 1 15332
= 64612 65418
spec 15 16444 4973
spec 65419 64939 65420
* 117 63312
+ 153 65422
* 132 17791
+ 151 65424
= 65425 1
+ 16444 65422
+ 15332 65424
= 65428 64612
= 65424 1
* 5 353
* 17 4494
= 65432 70
refl 65431
law 65434
subst 65433 353 17791 17807 65435
* 16444 17
* 15332 1
* 17 4468
= 65438 65439
spec 64676 117 64677
spec 65440 17 65441
* 153 17
* 151 117
= 65444 2914
refl 65443
law 65446
subst 65445 153 16444 64024 65447
= 1 65444
* 151 1
* 132 70
= 65450 65451
spec 63999 5 64000
spec 65452 17 65453
subst 65449 65443 65422 65454 65447
subst 65430 65443 65437 65448 65455
subst 65430 65437 65431 65442 65456
subst 65430 65431 64939 65436 65457
refl 65427
law 65459
subst 65429 65422 64939 65458 65460
+ 1 65424
= 65425 65462
refl 65423
law 65464
subst 65463 153 16444 64024 65465
subst 65426 65427 65417 65461 65466
* 132 25
+ 151 4468
= 65468 65469
spec 17824 5 17825
spec 65470 63312 65471
subst 65416 65423 65417 65467 65472
subst 65416 65417 65391 65421 65473
refl 65413
law 65475
subst 65415 65407 65391 65474 65476
+ 1 65410
= 65411 65478
= 65409 1
* 51 63312
+ 2748 65481
+ 7297 64070
= 65483 1
+ 5 65481
+ 17 64070
= 65486 25
spec 56 63312 4973
refl 65485
law 65489
subst 65487 65481 63312 65488 65490
+ 1 64070
= 65483 65492
refl 65482
law 65494
subst 65493 2748 5 7303 65495
subst 65484 65485 65396 65491 65496
spec 64090 63312 64091
subst 65480 65482 65396 65497 65498
refl 65408
law 65500
subst 65479 65406 65396 65499 65501
subst 65412 65413 65400 65477 65502
spec 64180 65396 64181
subst 65399 65408 65400 65503 65504
subst 65399 65400 65393 65405 65505
* 17797 11089
* 62841 65385
= 65508 64178
= 65385 1
* 7260 5
* 17797 17
= 65512 1
+ 2748 69
+ 7297 353
= 65515 1
+ 5 69
+ 17 353
= 65518 25
refl 65517
law 65520
subst 65519 69 63312 64840 65521
= 65515 64964
refl 65514
law 65524
subst 65523 2748 5 7303 65525
subst 65516 65517 65396 65522 65526
= 64160 64163
spec 6673 17 6674
spec 65528 5 65529
subst 65513 65514 65396 65527 65530
= 65385 7440
refl 11089
law 65533
subst 65532 173 7260 17847 65534
subst 65510 65511 65396 65531 65535
refl 65507
law 65537
subst 65509 11089 65396 65536 65538
* 1 65385
= 65386 65540
subst 65541 288 17797 63665 65389
subst 65395 65507 65397 65539 65542
subst 65395 65397 65393 65506 65543
subst 65394 65384 65393 65544 65389
+ 5 16444
* 7260 65546
+ 17 15332
* 17797 65548
= 65549 1
+ 63312 64939
+ 65546 65551
+ 17791 65038
+ 65548 65553
= 65554 1
+ 16444 65551
+ 5 65556
+ 15332 65553
+ 17 65558
= 65559 25
= 65558 1
+ 63312 65417
+ 15332 65038
+ 17791 65563
= 65564 64640
refl 65562
law 65566
subst 65565 65417 65391 65421 65567
+ 15332 64640
+ 17791 64612
= 65569 65570
+ 3965 8
+ 3965 1
+ 5 65573
= 65572 65574
all 65575
spec 34 16444 4973
spec 65576 63312 65577
spec 65571 64939 65578
subst 65561 65562 65392 65568 65579
refl 65557
law 65581
subst 65560 65556 65392 65580 65582
+ 65548 1
+ 17 64612
= 65584 65585
spec 7390 16444 7391
spec 65586 65551 65587
subst 65555 65557 65393 65583 65588
* 51 65546
* 17 65546
+ 65590 65591
* 51 65548
* 117 65548
+ 65593 65594
= 65595 1
+ 65546 65591
+ 65548 65594
= 65598 65584
= 65594 1
+ 69 65074
* 117 15332
+ 353 65602
= 65603 1
+ 63312 65074
+ 17791 65602
= 65606 64640
= 65602 1
* 63312 117
spec 64711 117 64712
* 353 132
= 65611 11375
refl 65084
law 65613
subst 65612 69 63312 64840 65614
= 1 65611
spec 64982 117 64983
subst 65616 65084 65074 65617 65614
subst 65608 65084 65609 65615 65618
subst 65608 65609 64939 65610 65619
refl 65605
law 65621
subst 65607 65074 64939 65620 65622
+ 1 65602
= 65603 65624
refl 65601
law 65626
subst 65625 69 63312 64840 65627
subst 65604 65605 65551 65623 65628
* 117 25
+ 353 243
= 65630 65631
spec 63505 5 63506
spec 65632 16444 65633
subst 65600 65601 65551 65629 65634
refl 65597
law 65636
subst 65599 65591 65551 65635 65637
+ 1 65594
= 65595 65639
= 65593 1
+ 2748 64747
* 51 15332
+ 7297 65643
= 65644 1
+ 5 64747
+ 17 65643
= 65647 25
spec 56 16444 4973
refl 65646
law 65650
subst 65648 64747 16444 65649 65651
+ 1 65643
= 65644 65653
refl 65642
law 65655
subst 65654 2748 5 7303 65656
subst 65645 65646 65546 65652 65657
spec 64090 16444 64091
subst 65641 65642 65546 65658 65659
refl 65592
law 65661
subst 65640 65590 65546 65660 65662
subst 65596 65597 65552 65638 65663
spec 65528 65546 65529
subst 65550 65592 65552 65664 65665
subst 65550 65552 65393 65589 65666
* 7260 4209
* 17797 65231
= 65669 64160
= 65231 1
* 17797 5
* 62841 17
= 65673 1
+ 2748 153
+ 7297 151
= 65676 1
+ 5 153
+ 17 151
= 65679 25
refl 65678
law 65681
subst 65680 153 16444 64024 65682
+ 1 151
= 65676 65684
refl 65675
law 65686
subst 65685 2748 5 7303 65687
subst 65677 65678 65546 65683 65688
spec 64180 5 64181
subst 65674 65675 65546 65689 65690
= 65231 7440
refl 4209
law 65693
subst 65692 288 17797 63665 65694
subst 65671 65672 65546 65691 65695
refl 65668
law 65697
subst 65670 4209 65546 65696 65698
* 1 65231
= 65381 65700
refl 65375
law 65702
subst 65701 173 7260 17847 65703
subst 65383 65668 65547 65699 65704
subst 65383 65547 65393 65667 65705
subst 65383 65393 65384 65545 65706
subst 65383 65384 15619 65390 65707
subst 65382 65375 15619 65708 65703
* 1585 1
= 65710 65257
= 1 65378
= 65378 1
* 517 288
* 65714 15619
* 524 566
* 65716 1585
* 1 1585
= 65717 65718
= 8319 9349
spec 66 517 4973
spec 65720 288 65721
refl 65715
law 65723
subst 65719 65714 15619 65722 65724
= 1 65717
* 65716 1
* 524 576
= 65727 65728
* 8372 1
* 695 59
= 65730 65731
all 65732
spec 86 517 4973
spec 65733 288 65734
spec 65729 15619 65735
subst 65726 65715 65376 65736 65724
subst 65713 65715 65198 65725 65737
refl 65376
law 65739
subst 65712 65376 65198 65738 65740
refl 65199
law 65742
subst 65711 65198 65376 65741 65743
subst 65380 15619 65375 65709 65744
* 65231 1
* 16144 65746
* 65381 8319
= 65747 65748
* 16190 59
* 573 8374
= 65750 65751
all 65752
* 38905 59
* 2887 70
= 65754 65755
all 65756
all 65757
spec 359 173 4973
spec 65758 517 65759
spec 65753 4209 65760
spec 65749 65240 65761
subst 65374 65377 65199 65745 65762
refl 65261
law 65764
subst 65373 65261 65199 65763 65765
refl 65255
law 65767
subst 65372 65199 65261 65766 65768
subst 65260 65263 65246 65370 65769
+ 65252 1
= 65253 65771
refl 65251
law 65773
subst 65772 65197 65200 4973 65774
subst 65254 65255 65246 65770 65775
+ 65233 1
* 1586 65777
+ 65252 65348
= 65778 65779
* 65221 8
+ 65222 65354
= 65781 65782
all 65783
spec 74 15620 4973
spec 65784 65241 65785
spec 65780 1 65786
subst 65249 65251 65246 65776 65787
mp 65247 65248 65788
intro 65789
mp 65239 65243 65790
intro 65791
mp 65230 4973 65792
intro 65793
gen 65794
mp 65203 65219 65795
intro 65796
dne 65797
mp 65196 4973 65798
intro 65799
gen 65800
mp 65142 65187 65801
intro 65802
dne 65803
mp 65139 4973 65804
intro 65805
gen 65806
mp 383 4973 65807
intro 65808
dne 65809
intro 65810
intro 65811
intro 65812
intro 65813
gen 65814
gen 65815
gen 65816
gen 65817
mp 406 65129 65818
intro 65819
* 4494 69
= 65821 1
* 117 83
* 117 69
* 132 65824
= 65825 1
* 117 63607
* 151 153
= 1 65828
spec 65452 70 65453
refl 355
law 65831
subst 65829 355 65827 65830 65832
= 65825 4468
= 65824 1
* 17 153
= 1 65836
= 65836 1
= 65836 70
refl 63607
law 65840
subst 65839 70 7440 10327 65841
subst 65838 65072 64935 65093 65842
subst 65837 63607 64935 65843 65841
* 17 64
= 65422 1
* 1 69
= 65431 59
refl 65847
law 65849
subst 65848 69 63312 64840 65850
* 7440 5
spec 64692 5 64693
* 70 5
= 65443 7440
refl 65854
law 65856
subst 65855 70 7440 10327 65857
= 1 65443
spec 64675 5 64702
subst 65859 65854 65845 65860 65857
subst 65846 65854 65852 65858 65861
subst 65846 65852 65847 65853 65862
subst 65846 65847 64935 65851 65863
= 65824 243
refl 83
law 65866
subst 65865 59 64 64668 65867
subst 65835 65845 64935 65864 65868
subst 65835 64935 63607 65844 65869
refl 65823
law 65871
subst 65834 83 63607 65870 65872
subst 65826 65827 355 65833 65873
spec 63998 59 64001
subst 65822 65823 355 65874 65875
gen 65876
gen 65877
gen 65878
gen 65879
mp 360 65820 65880
intro 65881
* 17 64578
s 65883
= 11092 65884
imp 65885 89
all 65886
imp 65887 89
s 59
* 6 65889
= 65890 346
spec 65886 65889 4973
s 64
* 198 65893
* 1 1
* 1 65895
s 65896
= 65894 65897
* 6 5
s 65899
* 14373 65900
= 65901 1
+ 65895 65896
+ 65895 65903
+ 65895 65904
+ 1 65905
+ 1 65906
+ 1 65907
+ 51 65908
+ 51 65909
* 198 198
* 198 65911
s 65912
* 6 6
* 6 65914
s 65915
= 1 65916
= 65916 1
+ 65909 51
+ 344 345
+ 344 65920
+ 344 65921
+ 5 65922
+ 5 65923
+ 5 65924
+ 51 65925
+ 65926 51
= 65927 1
+ 65908 51
+ 51 65929
+ 65925 51
+ 51 65931
= 65932 221
= 65931 1
+ 51 65907
+ 1 65935
spec 6541 65907 6543
+ 65907 51
+ 1 65938
+ 65924 51
+ 5 65940
= 65941 8
= 65940 1
+ 51 65906
+ 1 65944
spec 6541 65906 6543
+ 65906 51
+ 1 65947
+ 65923 51
+ 5 65949
= 65950 8
= 65949 1
+ 51 65905
+ 1 65953
spec 6541 65905 6543
+ 65905 51
+ 1 65956
+ 65922 51
+ 5 65958
= 65959 8
= 65958 1
+ 51 65904
+ 65895 65962
+ 344 221
+ 344 1
+ 51 65965
= 65964 65966
+ 64578 8
+ 64578 1
+ 5 65969
= 65968 65970
all 65971
spec 34 65895 4973
spec 65972 51 65973
spec 65967 65904 65974
+ 65904 51
+ 65895 65976
+ 65921 51
+ 344 65978
= 65979 65965
= 65978 1
+ 51 65903
+ 65895 65982
spec 65967 65903 65974
+ 65903 51
+ 65895 65985
+ 65920 51
+ 344 65987
= 65988 65965
= 65987 1
+ 51 65896
+ 65895 65991
spec 65967 65896 65974
+ 65896 51
+ 65895 65994
+ 345 51
+ 344 65996
= 65997 65965
+ 345 1
+ 1 345
= 65999 66000
spec 15 65896 4973
spec 66001 51 66002
refl 65995
law 66004
subst 65998 65994 65991 66003 66005
+ 65920 1
+ 344 65999
= 66007 66008
+ 64578 5
+ 66010 1
= 66011 65968
all 66012
spec 23 65895 4973
spec 66013 65896 66014
spec 66009 51 66015
subst 65990 65995 65992 66006 66016
subst 65990 65992 65982 65993 66017
refl 65986
law 66019
subst 65989 65985 65982 66018 66020
+ 65921 1
+ 344 66007
= 66022 66023
spec 66013 65903 66014
spec 66024 51 66025
subst 65981 65986 65983 66021 66026
subst 65981 65983 65962 65984 66027
refl 65977
law 66029
subst 65980 65976 65962 66028 66030
+ 65922 1
+ 344 66022
= 66032 66033
spec 66013 65904 66014
spec 66034 51 66035
subst 65961 65977 65963 66031 66036
subst 65961 65963 65953 65975 66037
refl 65957
law 66039
subst 65960 65956 65953 66038 66040
+ 65923 1
+ 5 66032
= 66042 66043
spec 22 65905 6613
spec 66044 51 66045
subst 65952 65957 65954 66041 66046
subst 65952 65954 65944 65955 66047
refl 65948
law 66049
subst 65951 65947 65944 66048 66050
+ 65924 1
+ 5 66042
= 66052 66053
spec 22 65906 6613
spec 66054 51 66055
subst 65943 65948 65945 66051 66056
subst 65943 65945 65935 65946 66057
refl 65939
law 66059
subst 65942 65938 65935 66058 66060
+ 65925 1
+ 5 66052
= 66062 66063
spec 22 65907 6613
spec 66064 51 66065
subst 65934 65939 65936 66061 66066
subst 65934 65936 65909 65937 66067
refl 65930
law 66069
subst 65933 65929 65909 66068 66070
+ 65926 1
+ 51 66062
= 66072 66073
spec 6550 65908 6551
spec 66074 51 66075
subst 65928 65930 65910 66071 66076
s 65909
= 1 65927
+ 65909 0
s 66080
+ 65926 0
s 66082
= 66083 198
add0 65909
law 66085
refl 66081
law 66087
subst 66084 66080 65909 66086 66088
addS 65909 0
law 66090
subst 65928 66081 66078 66089 66091
refl 65919
law 66093
subst 66079 65919 66078 66092 66094
= 65916 198
= 65915 1
+ 1 65895
+ 1 66098
+ 51 66099
* 221 66100
+ 5 344
+ 5 66102
+ 51 66103
* 6531 66104
= 66105 1
+ 1 65904
+ 66100 66107
+ 5 65921
+ 66104 66109
= 66110 1
+ 66099 66107
+ 51 66112
+ 66103 66109
+ 51 66114
= 66115 221
= 66114 1
+ 66098 66107
+ 1 66118
+ 66102 66109
+ 5 66120
= 66121 8
= 66120 1
+ 65895 66107
+ 1 66124
+ 344 66109
+ 5 66126
= 66127 8
+ 344 8
+ 5 65965
= 66129 66130
spec 65972 1 65973
spec 66131 65904 66132
refl 66125
law 66134
subst 66128 66124 65906 66133 66135
+ 66102 1
= 66137 66130
spec 22 65895 6613
spec 66138 66107 66139
subst 66123 66125 65907 66136 66140
refl 66119
law 66142
subst 66122 66118 65907 66141 66143
+ 66103 1
+ 5 66137
= 66145 66146
spec 22 66098 6613
spec 66147 66107 66148
subst 66117 66119 65908 66144 66149
refl 66113
law 66151
subst 66116 66112 65908 66150 66152
+ 66104 1
+ 51 66145
= 66154 66155
spec 6550 66099 6551
spec 66156 66107 66157
subst 66111 66113 65909 66153 66158
* 51 66100
* 1 66100
+ 66160 66161
* 51 66104
* 5 66104
+ 66163 66164
= 66165 1
+ 66100 66161
+ 66104 66164
= 66168 66154
= 66164 1
* 1 66099
+ 52 66171
* 5 66103
+ 4190 66173
= 66174 1
+ 1 66171
+ 5 66173
= 66177 8
= 66173 1
* 1 66098
+ 65895 66180
* 5 66102
+ 344 66182
= 66183 65965
* 5 8
+ 344 59
= 66185 66186
spec 73 1 62749
spec 66187 65895 66188
refl 66181
law 66190
subst 66184 66180 65903 66189 66191
spec 66187 66098 66188
subst 66179 66181 65904 66192 66193
refl 66176
law 66195
subst 66178 66171 65904 66194 66196
+ 1 66173
= 66174 66198
refl 66172
law 66200
subst 66199 52 1 62757 66201
subst 66175 66176 66107 66197 66202
spec 62764 66099 62765
subst 66170 66172 66107 66203 66204
refl 66167
law 66206
subst 66169 66161 66107 66205 66207
+ 1 66164
= 66165 66209
= 66163 1
* 51 66099
+ 7295 66212
* 51 66103
+ 7295 66214
= 66215 1
+ 51 66212
+ 51 66214
= 66218 221
= 66214 1
* 51 66098
+ 55 66221
* 51 66102
+ 2748 66223
= 66224 1
+ 1 66221
+ 5 66223
= 66227 8
= 66223 1
* 51 65895
+ 55 66230
* 51 344
+ 2748 66232
= 66233 1
+ 1 66230
+ 5 66232
= 66236 8
spec 56 65895 4973
refl 66235
law 66239
subst 66237 66230 65895 66238 66240
+ 1 66232
= 66233 66242
refl 66231
law 66244
subst 66243 55 1 6659 66245
subst 66234 66235 66098 66241 66246
spec 7320 1 7321
spec 7319 65895 66248
subst 66229 66231 66098 66247 66249
refl 66226
law 66251
subst 66228 66221 66098 66250 66252
+ 1 66223
= 66224 66254
refl 66222
law 66256
subst 66255 55 1 6659 66257
subst 66225 66226 66099 66253 66258
spec 7319 66098 66248
subst 66220 66222 66099 66259 66260
refl 66217
law 66262
subst 66219 66212 66099 66261 66263
+ 1 66214
= 66215 66265
refl 66213
law 66267
subst 66266 7295 51 7309 66268
subst 66216 66217 66100 66264 66269
spec 7316 66099 7322
subst 66211 66213 66100 66270 66271
refl 66162
law 66273
subst 66210 66160 66100 66272 66274
subst 66166 66167 66108 66208 66275
spec 6673 1 6674
spec 6672 66100 66277
subst 66106 66162 66108 66276 66278
subst 66106 66108 65909 66159 66279
* 221 65911
* 6531 65914
= 66282 6670
= 65914 1
* 221 221
* 6531 6531
= 66286 1
+ 221 66098
spec 6549 66098 6552
* 1 221
+ 7314 66290
* 5 6531
+ 7286 66292
= 66293 1
+ 221 66290
+ 6531 66292
= 66296 6548
= 66292 1
+ 52 65895
+ 4190 344
+ 1 344
= 66300 66301
refl 66299
law 66303
subst 66302 52 1 62757 66304
spec 62764 1 62765
subst 66298 66299 66098 66305 66306
refl 66295
law 66308
subst 66297 66290 66098 66307 66309
+ 1 66292
= 66293 66311
= 7286 1
= 7296 1
+ 51 55
= 7300 221
refl 66315
law 66317
subst 66316 55 1 6659 66318
= 7296 6663
refl 7315
law 66321
subst 66320 7295 51 7309 66322
subst 66314 66315 221 66319 66323
spec 7316 1 7322
subst 66313 7315 221 66324 66325
refl 66291
law 66327
subst 66312 7314 221 66326 66328
subst 66294 66295 66288 66310 66329
spec 6672 221 66277
subst 66287 66291 66288 66330 66331
subst 66287 66288 66100 66289 66332
* 221 198
* 6531 6
= 66335 6670
refl 66334
law 66337
subst 66336 198 221 6581 66338
* 1 6
= 65914 66340
refl 65911
law 66342
subst 66341 198 221 6581 66343
subst 66284 66334 66285 66339 66344
subst 66284 66285 66100 66333 66345
refl 66281
law 66347
subst 66283 65911 66100 66346 66348
* 1 65914
= 65915 66350
refl 65912
law 66352
subst 66351 198 221 6581 66353
subst 66097 66281 66101 66349 66354
subst 66097 66101 65909 66280 66355
refl 65913
law 66357
subst 66096 65912 65909 66356 66358
subst 65918 66078 65919 66095 66359
subst 65918 65919 65910 66077 66360
subst 65917 65913 65910 66361 66358
+ 51 66098
* 13183 66363
+ 51 66102
* 34780 66365
= 66366 1
+ 1 66107
+ 51 66368
+ 66363 66369
+ 5 66109
+ 51 66371
+ 66365 66372
= 66373 1
+ 66098 66369
+ 51 66375
+ 66102 66372
+ 51 66377
= 66378 221
= 66377 1
+ 65895 66369
+ 1 66381
+ 344 66372
+ 5 66383
= 66384 8
= 66383 1
+ 65895 66368
+ 51 66387
+ 344 66371
+ 51 66389
= 66390 221
= 66389 1
spec 66131 66107 66132
subst 66392 66125 65907 66136 66393
refl 66388
law 66395
subst 66391 66387 65907 66394 66396
spec 65967 66368 65974
subst 66386 66388 65935 66397 66398
refl 66382
law 66400
subst 66385 66381 65935 66399 66401
spec 66138 66369 66139
subst 66380 66382 65936 66402 66403
subst 66380 65936 65909 65937 66404
refl 66376
law 66406
subst 66379 66375 65909 66405 66407
+ 66365 1
+ 51 66137
= 66409 66410
spec 6550 66098 6551
spec 66411 66369 66412
subst 66374 66376 65910 66408 66413
* 51 66363
* 221 66363
+ 66415 66416
* 51 66365
* 6531 66365
+ 66418 66419
= 66420 1
+ 66363 66416
+ 66365 66419
= 66423 66409
= 66419 1
+ 1 65903
+ 66363 66426
+ 5 65920
+ 66365 66428
= 66429 1
+ 66098 66426
+ 51 66431
+ 66102 66428
+ 51 66433
= 66434 221
= 66433 1
+ 65895 66426
+ 1 66437
+ 344 66428
+ 5 66439
= 66440 8
spec 66131 65903 66132
refl 66438
law 66443
subst 66441 66437 66107 66442 66444
spec 66138 66426 66139
subst 66436 66438 66368 66445 66446
refl 66432
law 66448
subst 66435 66431 66368 66447 66449
spec 66411 66426 66412
subst 66430 66432 66369 66450 66451
* 1 66363
+ 66415 66453
* 5 66365
+ 66418 66455
= 66456 1
+ 66363 66453
+ 66365 66455
= 66459 66409
= 66455 1
+ 52 66180
+ 4190 66182
= 66463 1
+ 1 66180
+ 5 66182
= 66466 8
refl 66465
law 66468
subst 66467 66180 65903 66189 66469
+ 1 66182
= 66463 66471
refl 66462
law 66473
subst 66472 52 1 62757 66474
subst 66464 66465 66426 66470 66475
spec 62764 66098 62765
subst 66461 66462 66426 66476 66477
refl 66458
law 66479
subst 66460 66453 66426 66478 66480
+ 1 66455
= 66456 66482
= 66418 1
+ 7295 66221
+ 7295 66223
= 66486 1
+ 51 66221
+ 51 66223
= 66489 221
refl 66488
law 66491
subst 66490 66221 66098 66250 66492
= 66486 66254
refl 66485
law 66495
subst 66494 7295 51 7309 66496
subst 66487 66488 66363 66493 66497
spec 7316 66098 7322
subst 66484 66485 66363 66498 66499
refl 66454
law 66501
subst 66483 66415 66363 66500 66502
subst 66457 66458 66427 66481 66503
spec 6672 66363 66277
subst 66425 66454 66427 66504 66505
subst 66425 66427 66369 66452 66506
refl 66422
law 66508
subst 66424 66416 66369 66507 66509
+ 1 66419
= 66420 66511
refl 66417
law 66513
subst 66512 66415 66363 66500 66514
subst 66421 66422 66370 66510 66515
* 34780 1
+ 55 6670
= 66517 66518
spec 6673 221 6674
spec 66519 66363 66520
subst 66367 66417 66370 66516 66521
subst 66367 66370 65910 66414 66522
* 198 1
s 66524
* 13183 66525
* 34780 65900
= 66527 66517
= 65900 1
+ 66098 51
+ 66102 51
= 66531 1
+ 51 65895
+ 1 66533
spec 6541 65895 6543
+ 65895 51
+ 1 66536
+ 344 51
+ 5 66538
= 66539 8
= 65965 66301
spec 15 65895 4973
spec 66541 51 66542
refl 66537
law 66544
subst 66540 66536 66533 66543 66545
spec 66138 51 66139
subst 66532 66537 66534 66546 66547
subst 66532 66534 66363 66535 66548
s 66098
= 1 66531
+ 66098 0
s 66552
+ 66102 0
s 66554
= 66555 198
add0 66098
law 66557
refl 66553
law 66559
subst 66556 66552 66098 66558 66560
addS 66098 0
law 66562
subst 66532 66553 66550 66561 66563
refl 66530
law 66565
subst 66551 66530 66550 66564 66566
= 65900 198
= 65899 1
* 221 1
* 6531 5
= 66571 1
+ 55 65895
+ 2748 344
= 66574 66301
refl 66573
law 66576
subst 66575 55 1 6659 66577
spec 6672 1 66277
subst 66572 66573 66098 66578 66579
= 65899 64
refl 66524
law 66582
subst 66581 198 221 6581 66583
subst 66569 66570 66098 66580 66584
refl 66525
law 66586
subst 66568 66524 66098 66585 66587
subst 66529 66550 66530 66567 66588
subst 66529 66530 66363 66549 66589
refl 66526
law 66591
subst 66528 66525 66363 66590 66592
* 1 65900
= 65901 66594
* 33174 66525
refl 66596
law 66597
subst 66595 33174 13183 34849 66598
subst 65902 66526 66364 66593 66599
subst 65902 66364 65910 66523 66600
subst 65902 65910 65913 66362 66601
subst 65898 198 5 12064 66602
mp 65891 65892 66603
intro 66604
mp 65888 4973 66605
intro 66606
gen 66607
mp 201 12057 66608
intro 66609
dne 66610
intro 66611
gen 66612
mp 352 65882 66613
intro 66614
spec 203 1 4973
mp 197 66616 11915
intro 66617
gen 66618
mp 343 66615 66619
intro 66620
imp 321 89
all 66622
= 61386 17
imp 66624 89
all 66625
imp 66626 89
imp 66627 89
imp 621 66628
imp 66629 89
imp 66630 89
all 66631
imp 66632 89
* 198 5
spec 305 66634 4973
spec 66633 17 66635
imp 629 89
all 66637
imp 66638 89
spec 66637 1 4973
imp 61393 629
* 386 1
+ 66642 5
= 66643 517
imp 66644 89
all 66645
imp 66646 89
imp 66647 89
imp 2397 66648
imp 66649 89
imp 66650 2406
all 66651
= 314 524
imp 66653 89
all 66654
imp 66655 89
imp 66656 89
imp 312 66657
imp 66658 89
= 524 323
imp 66660 89
all 66661
imp 66662 89
imp 66663 89
imp 312 66664
imp 66665 89
imp 66659 66666
all 66667
all 66668
spec 334 117 4973
spec 66669 17 66670
spec 66652 5 66671
spec 66641 1 66672
mp 321 66673 4973
mp 330 66640 66674
intro 66675
mp 66639 4973 66676
intro 66677
gen 66678
mp 66623 66636 66679
intro 66680
dne 66681
gen 66682
gen 66683
gen 66684
mp 341 66621 66685
intro 66686
mp 320 4973 61520
intro 66688
dne 66689
mp 312 4973 66690
mp 318 4973 4973
intro 66692
intro 66693
mp 320 4973 66694
intro 66695
dne 66696
spec 469 1 4973
= 1 61533
subst 66699 314 132 4973 61541
subst 8580 314 323 61542 66700
mp 324 66698 66701
intro 66702
mp 471 4973 66703
intro 66704
gen 66705
mp 317 66697 66706
intro 66707
dne 66708
mp 327 66691 66709
intro 66710
intro 66711
gen 66712
gen 66713
gen 66714
gen 66715
mp 335 66687 66716
intro 66717
= 294 173
imp 66719 89
all 66720
imp 66721 89
imp 66722 89
imp 292 66723
imp 66724 89
imp 66725 89
all 66726
imp 66727 89
imp 304 66728
all 66729
= 12069 0
imp 66731 89
all 66732
imp 66733 89
imp 66734 89
imp 12068 66735
imp 66736 89
imp 66737 89
all 66738
imp 66739 89
ind 304
+ 58 0
= 66742 0
imp 66743 89
all 66744
imp 66745 89
imp 66746 89
imp 225 66747
imp 66748 89
spec 66738 0 4973
mp 225 4973 34950
* 198 0
+ 66752 0
= 66753 0
spec 66744 0 4973
+ 33239 0
= 66756 1
mul0 198
law 66758
add0 66752
law 66760
subst 66757 66752 0 66759 66761
mp 66754 66755 66762
intro 66763
mp 66746 66751 66764
intro 66765
mp 66749 66750 66766
intro 66767
mp 66740 66741 66768
+ 576 5
= 66770 288
imp 66771 89
all 66772
imp 66773 89
imp 66774 89
imp 12084 66775
imp 66776 89
imp 66777 89
all 66778
imp 66779 89
mp 298 4973 4973
intro 66781
intro 66782
mp 300 4973 66783
intro 66784
dne 66785
+ 61572 5
= 66787 566
imp 66788 89
all 66789
imp 66790 89
imp 66791 89
imp 12099 66792
imp 66793 89
imp 66794 89
all 66795
imp 66796 89
= 6 288
imp 66798 89
= 15563 566
imp 66800 89
all 66801
imp 66802 89
+ 576 173
= 66804 288
imp 66805 89
all 66806
imp 66807 89
imp 66808 89
imp 66803 66809
imp 66810 89
spec 66795 6 4973
imp 7340 89
= 15568 5
imp 66814 89
all 66815
imp 66816 89
imp 66813 66817
imp 7497 66818
spec 215 6 4973
spec 66819 288 66820
mp 60915 66821 4973
mp 66799 66822 4973
mp 66803 4973 66823
+ 293 6
= 66825 173
spec 66806 1 4973
+ 573 173
= 66828 1
s 294
s 61563
= 66831 198
refl 66830
law 66833
subst 66832 294 17 4973 66834
addS 293 5
law 66836
subst 66829 66830 173 66835 66837
mp 66826 66827 66838
intro 66839
mp 66808 66824 66840
intro 66841
mp 66811 66812 66842
intro 66843
mp 66797 4973 66844
intro 66845
+ 576 0
= 66847 288
imp 66848 89
all 66849
imp 66850 89
imp 66851 89
imp 8035 66852
imp 66853 89
spec 66795 0 4973
spec 225 117 4973
mp 8035 4973 66856
* 288 198
+ 66858 0
= 66859 173
spec 66849 198 4973
+ 61982 0
= 66862 1
+ 293 288
= 61827 1
+ 64 1
+ 64 173
= 66866 66867
= 1 566
refl 6
law 66870
subst 57356 6 288 4973 66871
subst 66869 288 6 66872 6711
+ 58 6
refl 66874
law 66875
subst 66868 6 288 66873 66876
subst 66865 66825 173 66838 66877
mulS 288 1
law 66879
add0 66858
law 66881
subst 66863 66858 66864 66880 66882
subst 66863 66864 173 66878 66883
mp 66860 66861 66884
intro 66885
mp 66851 66857 66886
intro 66887
mp 66854 66855 66888
intro 66889
mp 66797 4973 66890
intro 66891
mp 66799 66846 66892
intro 66893
dne 66894
mp 66797 4973 66895
intro 66896
gen 66897
mp 297 66786 66898
intro 66899
dne 66900
intro 66901
mp 300 4973 61718
intro 66903
dne 66904
mp 292 66902 66905
mp 66780 4973 66906
intro 66907
gen 66908
mp 303 4973 66909
intro 66910
dne 66911
intro 66912
gen 66913
mp 66730 66769 66914
gen 66915
mp 306 66718 66916
intro 66917
= 8 288
imp 66919 89
all 66920
imp 66921 89
imp 66922 273
imp 234 66923
all 66924
imp 66925 277
imp 66926 89
imp 66927 89
imp 234 66928
imp 66929 89
imp 66930 89
all 66931
imp 66932 89
imp 285 66933
all 66934
imp 4429 273
imp 234 66936
all 66937
imp 66938 205
imp 66939 89
imp 66940 89
imp 234 66941
imp 66942 89
imp 66943 89
all 66944
imp 66945 89
ind 285
= 59 173
imp 66948 89
all 66949
imp 66950 89
imp 4429 66951
imp 234 66952
all 66953
imp 107 89
imp 66954 66955
imp 66956 89
imp 66957 89
imp 225 66958
imp 66959 89
spec 66944 198 4973
= 221 0
imp 66962 89
all 66963
imp 66964 89
spec 186 0 4973
spec 8044 1 8045
spec 8043 0 66967
mp 234 66968 4973
mp 4429 66969 4973
mp 66965 66966 66970
intro 66971
dne 66972
intro 66973
intro 66974
gen 66975
mp 66954 4973 66976
mp 107 66977 61368
intro 66978
mp 66957 66751 66979
intro 66980
mp 66960 66961 66981
intro 66982
mp 66946 66947 66983
= 8 566
imp 66985 89
all 66986
imp 66987 89
imp 66988 273
imp 234 66989
all 66990
imp 640 89
imp 66991 66992
imp 66993 89
imp 66994 89
imp 234 66995
imp 66996 89
imp 66997 89
all 66998
imp 66999 89
* 5 173
= 221 67001
imp 67002 89
all 67003
imp 67004 89
* 17 288
= 59 67006
imp 67007 89
all 67008
imp 67009 89
imp 66922 67010
imp 234 67011
all 67012
= 118 67001
imp 67014 89
all 67015
imp 67016 89
imp 67017 89
imp 67013 67018
imp 67019 89
imp 67020 89
imp 67005 67021
imp 67022 89
spec 66998 66340 4973
spec 241 1 4973
spec 240 6 67025
mp 234 67026 4973
mp 11935 67027 37733
mp 67005 4973 67028
imp 57356 89
= 70 153
imp 67031 89
all 67032
imp 67033 89
imp 4769 67034
spec 254 1 4973
spec 253 5 67036
spec 67035 173 67037
imp 368 421
imp 234 67039
spec 67040 1 4973
mp 234 67041 4973
spec 256 17 11822
spec 214 173 62075
mp 66922 67044 4973
mp 67030 67045 4973
mp 292 67043 67046
mp 269 67042 67047
mp 273 67038 67048
mp 67010 4973 67049
intro 67050
= 64 67001
spec 67008 5 4973
= 7440 67006
subst 3511 1 173 4973 7104
* 1 288
= 293 67056
spec 66 173 4973
spec 67057 5 67058
subst 67054 173 1 67055 67059
mp 67052 67053 67060
intro 67061
mp 67010 4973 67062
intro 67063
mp 67030 67051 67064
intro 67065
dne 67066
intro 67067
intro 67068
gen 67069
mp 67013 4973 67070
= 8 67001
imp 67072 89
all 67073
imp 67074 89
spec 10612 1 10613
spec 9949 66340 67076
mp 126 67077 4973
spec 264 1 4973
spec 263 6 67079
mp 11935 67080 37733
mp 67075 67078 67081
mp 67017 67071 67082
intro 67083
mp 67020 67029 67084
intro 67085
mp 67023 67024 67086
intro 67087
intro 67088
mp 126 4973 4973
intro 67090
intro 67091
mp 278 4973 67092
intro 67093
dne 67094
mp 126 67089 67095
intro 67096
mp 276 4973 4973
intro 67098
intro 67099
mp 278 4973 67100
intro 67101
dne 67102
mp 276 67097 67103
intro 67104
mp 279 4973 4973
intro 67106
intro 67107
mp 281 4973 67108
intro 67109
dne 67110
mp 279 67105 67111
intro 67112
mp 281 4973 60876
intro 67114
dne 67115
mp 234 67113 67116
intro 67117
mp 282 67118 4973
mp 67000 4973 67119
intro 67120
gen 67121
mp 284 4973 67122
intro 67123
dne 67124
intro 67125
gen 67126
mp 66935 66984 67127
gen 67128
mp 287 66918 67129
intro 67130
+ 13971 1
= 67132 69
imp 67133 89
all 67134
imp 67135 89
= 25 13971
imp 67137 89
all 67138
imp 67139 89
= 118 13062
imp 67141 89
all 67142
imp 67143 89
+ 13062 1
= 67145 5
imp 67146 89
all 67147
imp 67148 89
imp 67149 126
imp 67144 67150
spec 9950 4190 9951
spec 67151 59 67152
= 5 4190
spec 62078 4190 62079
refl 4190
law 67156
subst 13972 4190 5 13944 67157
mp 67154 67155 67158
mp 67140 67153 67159
= 67145 153
imp 67161 89
all 67162
imp 67163 89
imp 234 67164
imp 10006 67165
= 152 4466
imp 67167 89
all 67168
imp 67169 89
imp 113 67170
imp 10010 67171
all 67172
= 10734 153
imp 67174 89
all 67175
imp 67176 89
imp 113 67177
imp 11061 67178
all 67179
all 67180
spec 162 5 4973
spec 67181 5 67182
spec 67173 51 67183
spec 67166 1 67184
mp 60907 67185 60909
mp 234 67186 4973
mp 67136 67160 67187
intro 67188
gen 67189
gen 67190
mp 265 67131 67191
intro 67192
+ 7344 1
= 67194 6562
imp 67195 89
all 67196
imp 67197 89
= 10430 18
imp 67199 89
all 67200
imp 67201 89
imp 67202 9947
all 67203
spec 171 5 4973
spec 67204 1 67205
spec 169 51 67206
= 174 6562
imp 67208 89
all 67209
imp 67210 89
= 67194 173
imp 67212 89
all 67213
imp 67214 89
+ 17833 1
= 67216 288
imp 67217 89
all 67218
imp 67219 89
= 67216 5
imp 67221 89
all 67222
imp 67223 89
imp 7497 67224
imp 67220 67225
+ 18715 1
= 67227 17
imp 67228 89
all 67229
imp 67230 89
= 67227 5
imp 67232 89
all 67233
imp 67234 89
imp 113 67235
imp 67231 67236
all 67237
spec 130 6562 4973
spec 67238 6 67239
spec 67226 6559 67240
= 6562 6
imp 7346 67224
spec 115 6562 4973
spec 67243 6 67244
subst 57356 6 6531 7361 66871
subst 7346 6531 6 67246 7343
mp 67242 67245 67247
mp 67215 67241 67248
= 7 6562
imp 67250 89
all 67251
imp 67252 89
imp 191 7497
imp 11077 67254
spec 9803 198 9804
spec 67255 6559 67256
mp 178 67257 4973
= 198 6559
spec 31059 6559 31060
subst 6563 6559 221 6561 6579
subst 6558 221 6559 67261 6581
mp 67259 67260 67262
mp 67253 67258 67263
mp 67211 67249 67264
mp 67198 67207 67265
intro 67266
gen 67267
gen 67268
mp 258 67193 67269
intro 67270
= 4468 353
imp 67272 89
all 67273
imp 67274 89
* 117 64
= 67276 69
spec 67273 64 4973
* 132 63312
= 67279 1
* 243 5
* 4466 17
= 67282 7440
refl 67281
law 67284
subst 67283 243 17 4973 67285
= 1 67282
spec 63999 1 64000
spec 63537 5 67288
subst 67287 67281 67276 67289 67285
subst 67280 67281 69 67286 67290
mp 67277 67278 67291
intro 67292
mp 67275 4973 67293
intro 67294
gen 67295
mp 246 4973 67296
intro 67297
dne 67298
intro 67299
gen 67300
gen 67301
gen 67302
mp 255 67271 67303
intro 67304
+ 7295 1
= 67306 69
imp 67307 89
all 67308
imp 67309 89
= 221 7295
imp 67311 89
all 67312
imp 67313 89
= 67306 5
imp 67315 89
all 67316
imp 67317 89
imp 67318 234
imp 67314 67319
spec 8044 7295 8045
spec 67320 59 67321
= 51 7295
imp 34892 234
spec 115 51 4973
spec 67324 7295 67325
= 1 7295
refl 7295
law 67328
subst 67327 7295 51 7309 67329
mp 67323 67326 67330
mp 67314 67322 67331
= 67306 153
imp 67333 89
all 67334
imp 67335 89
imp 234 67336
imp 498 67337
= 62263 4466
imp 67339 89
all 67340
imp 67341 89
imp 113 67342
imp 364 67343
all 67344
spec 62278 5 62279
spec 67345 51 67346
spec 67338 1 67347
mp 230 67348 4973
mp 234 67349 4973
mp 67310 67332 67350
intro 67351
intro 67352
gen 67353
gen 67354
mp 242 67305 67355
intro 67356
gen 11941
mp 226 67357 67358
intro 67359
spec 9803 1 9804
spec 9857 5 67361
spec 15808 1 15809
mp 113 67363 4973
mp 192 67364 4973
mp 191 67362 67365
mp 209 67366 4973
mp 9882 9883 67367
intro 67368
dne 67369
intro 67370
intro 67371
gen 67372
gen 67373
mp 220 67360 67374
intro 67375
mp 197 66616 4973
spec 723 1 4973
= 51235 1
= 1 138
refl 140
law 67381
subst 67380 140 17 4973 67382
subst 4347 17 140 67383 11458
= 51235 133
+ 51 9426
+ 117 198
+ 132 6
= 1 67388
= 67388 1
+ 132 6531
= 67391 1
+ 51 10015
= 67393 221
spec 9719 1 9720
refl 18710
law 67396
subst 67394 118 9426 67395 67397
spec 18690 1 18696
subst 67392 18710 67386 67398 67399
= 67388 133
refl 67387
law 67402
subst 67401 198 221 6581 67403
subst 67390 18709 67386 67400 67404
subst 67389 67387 67386 67405 67403
+ 17797 1
+ 62841 5
= 67408 1
+ 62841 1
= 67410 18689
spec 6550 117 6551
spec 67411 1 67412
subst 67409 18710 67386 67398 67413
= 51235 13
refl 670
law 67416
subst 67415 288 17797 63665 67417
subst 67379 67407 67386 67414 67418
subst 67379 67386 67387 67406 67419
subst 67385 198 5 12064 67420
subst 67379 140 17 67384 67421
mp 2115 67378 67422
intro 67423
mp 725 4973 67424
intro 67425
gen 67426
mp 201 67377 67427
intro 67428
dne 67429
mp 2118 4973 67430
intro 67431
= 117 118
subst 67433 0 1 10140 10146
subst 10132 25 5 4973 67434
mp 37 4973 67435
intro 67436
dne 67437
mp 2118 4973 67438
intro 67439
mp 197 67432 67440
intro 67441
dne 67442
mp 2118 4973 67443
intro 67444
gen 67445
mp 112 4973 67446
intro 67447
dne 67448
intro 67449
intro 67450
gen 67451
gen 67452
mp 216 67376 67453
intro 67454
= 8 173
imp 67456 89
all 67457
imp 67458 89
imp 2105 67459
all 67460
imp 211 67461
all 67462
imp 102 89
imp 67464 4429
all 67465
ind 211
mp 102 4973 10624
intro 67468
dne 67469
intro 67470
gen 67471
mp 67466 67467 67472
= 25 288
imp 67474 89
all 67475
imp 67476 89
spec 180 1 4973
spec 179 17 67478
imp 66992 368
spec 67480 1 4973
imp 640 11041
spec 180 17 4973
spec 67482 1 67483
mp 126 67484 4973
subst 8039 198 5 12064 67485
mp 2118 4973 67486
intro 67487
mp 277 67481 67488
mp 269 67479 67489
subst 66988 198 5 12064 67490
mp 67477 4973 67491
intro 67492
gen 67493
mp 201 67377 67494
intro 67495
dne 67496
mp 67459 4973 67497
intro 67498
spec 102 6 4973
subst 66922 0 1 10140 67500
mp 67459 4973 67501
intro 67502
mp 197 67499 67503
intro 67504
dne 67505
intro 67506
gen 67507
intro 67508
gen 67509
mp 67463 67473 67510
mp 212 67455 67511
intro 67512
imp 37536 89
imp 18750 89
all 67515
imp 67516 89
imp 67514 67517
imp 203 67518
all 67519
imp 8442 89
imp 16578 89
all 67522
imp 67523 89
imp 67521 67524
ind 203
dne 18919
intro 67527
mp 67525 67526 67528
spec 67515 1 4973
mp 37531 67530 18755
intro 67531
intro 67532
intro 67533
gen 67534
mp 67520 67529 67535
mp 204 67513 67536
intro 67537
mp 191 67362 4973
spec 115 1 4973
spec 114 5 67540
mp 3511 67541 9191
mp 209 67539 67542
mp 9882 9883 67543
intro 67544
intro 67545
gen 67546
gen 67547
mp 195 67538 67548
intro 67549
nz 1
law 67551
+ 5 198
= 67553 6567
= 6585 6565
= 6 0
imp 67555 67556
+ 1 173
= 67558 13
= 173 5
imp 67559 67560
all 67561
spec 46 198 4973
spec 67562 0 67563
spec 67557 5 67564
= 18370 1
subst 65158 5 6567 10239 4973
+ 17 6531
= 67568 1
spec 7270 1 7276
subst 67569 6540 65155 65165 67570
= 18370 25
refl 67553
law 67573
subst 67572 198 221 6581 67574
subst 67566 6539 65155 67571 67575
subst 67566 65155 7 65173 67576
subst 67566 7 6567 67567 67577
mp 67554 67565 67578
mp 37536 67552 67579
mp 89 4973 67580
intro 67581
gen 67582
mp 184 4973 67583
intro 67584
dne 67585
intro 67586
gen 67587
mp 187 67550 67588
intro 67589
spec 11075 1 4973
= 51229 198
subst 4106 5 25 10118 7128
+ 51 42
= 1 2109
= 2109 1
+ 42 51
+ 4613 51
= 67598 1
+ 1 7260
spec 6541 17 6543
+ 1 7344
+ 5 17833
= 67603 8
refl 67602
law 67605
subst 67604 7344 7260 17832 67606
= 9884 7272
spec 22 17 6613
spec 67608 51 67609
subst 67599 67602 67600 67607 67610
subst 67599 67600 67594 67601 67611
s 42
= 1 67598
+ 42 0
s 67615
+ 4613 0
s 67617
= 67618 198
add0 42
law 67620
refl 67616
law 67622
subst 67619 67615 42 67621 67623
addS 42 0
law 67625
subst 67599 67616 67613 67624 67626
refl 67597
law 67628
subst 67614 67597 67613 67627 67629
= 2109 198
refl 51290
law 67632
subst 67631 25 42 9429 67633
subst 67596 67613 67597 67630 67634
subst 67596 67597 67594 67612 67635
subst 67595 51290 67594 67636 67633
+ 17797 5
= 67638 1
+ 51 140
= 67640 221
refl 7269
law 67642
subst 67641 25 42 9429 67643
= 67407 18710
spec 6550 17 6551
spec 67645 1 67646
subst 67639 7269 67594 67644 67647
= 51229 13
refl 174
law 67650
subst 67649 173 7260 17847 67651
subst 51295 7281 67594 67648 67652
subst 51295 67594 51290 67637 67653
subst 67592 25 5 67593 67654
mp 175 67591 67655
intro 67656
mp 11077 4973 67657
intro 67658
gen 67659
mp 112 4973 67660
intro 67661
dne 67662
intro 67663
gen 67664
gen 67665
mp 181 67590 67666
intro 67667
spec 135 1 4973
+ 118 5
= 67670 18
= 10430 118
= 10015 117
imp 67672 67673
= 10027 8
= 10026 5
imp 67675 67676
all 67677
spec 40 118 4973
spec 67678 17 67679
spec 67674 5 67680
+ 10015 17
= 67682 1
+ 1 4613
+ 138 5
= 1 67685
= 67685 1
+ 4551 5
= 67688 1
+ 5 9426
spec 32 117 62950
+ 17 10015
= 67692 25
refl 7272
law 67694
subst 67693 118 9426 67395 67695
+ 17 133
= 9893 67697
spec 7390 117 7391
spec 67698 1 67699
subst 67689 7272 67690 67696 67700
subst 67689 67690 67684 67691 67701
= 67685 13
refl 164
law 67704
subst 67703 140 4613 9721 67705
subst 67687 9884 67684 67702 67706
subst 67686 164 67684 67707 67705
+ 9426 5
+ 9772 17
= 67710 1
+ 1 140
+ 5 138
= 67713 8
refl 67712
law 67715
subst 67714 140 4613 9721 67716
+ 9772 1
= 67718 10413
spec 22 117 6613
spec 67719 5 67720
subst 67711 67712 67684 67717 67721
= 67682 42
refl 67670
law 67724
subst 67723 118 9426 67395 67725
subst 67683 67709 67684 67722 67726
subst 67683 67684 164 67708 67727
subst 67683 164 18 4973 67728
mp 67671 67681 67729
mp 119 67669 67730
intro 67731
mp 137 4973 67732
intro 67733
gen 67734
mp 167 4973 67735
intro 67736
dne 67737
intro 67738
gen 67739
gen 67740
gen 67741
mp 172 67668 67742
intro 67743
* 369 117
+ 67745 1
= 67746 151
imp 67747 89
all 67748
imp 67749 89
* 517 132
+ 67751 1
= 67752 67745
imp 67753 89
all 67754
imp 67755 89
+ 16444 4468
+ 67745 67757
= 67758 151
spec 67754 67757 4973
+ 15332 64
+ 67751 67761
= 67762 2914
= 1 10039
refl 480
law 67765
subst 67764 480 132 4973 67766
subst 7062 132 480 67767 11194
* 10039 5
+ 15332 67769
+ 67751 67770
* 10039 1
= 67771 67772
subst 17890 118 17 4973 17861
subst 4347 17 118 67774 11458
= 67771 1
+ 16444 3965
+ 10398 67777
+ 64 67778
* 480 118
* 10039 10015
= 1 67781
= 67781 1
* 9779 9426
+ 17 517
* 67785 9772
= 67786 1
+ 64 16444
+ 10398 3965
+ 67788 67789
+ 63312 15332
+ 2767 15233
+ 67791 67792
= 67793 1
+ 16444 67789
+ 64 67795
+ 15332 67792
+ 63312 67797
= 67798 63330
+ 15332 10408
+ 2767 64612
= 67800 67801
spec 65576 10398 65577
spec 67802 3965 67803
refl 67796
law 67805
subst 67799 67795 67778 67804 67806
+ 67791 1
+ 63312 64612
= 67808 67809
spec 63440 16444 63441
spec 67810 67789 67811
subst 67794 67796 67779 67807 67812
* 5 9426
* 369 9426
+ 67814 67815
* 17 9772
* 517 9772
+ 67817 67818
= 67819 1
+ 67788 67815
+ 67791 67818
= 67822 67808
= 67818 1
+ 4555 67745
+ 4710 67751
= 67826 1
+ 10398 67745
+ 2767 67751
= 67829 10408
spec 10440 117 10441
refl 67828
law 67832
subst 67830 67745 3965 67831 67833
+ 1 67751
= 67826 67835
refl 67825
law 67837
subst 67836 4555 10398 10442 67838
subst 67827 67828 67789 67834 67839
* 517 8
+ 4710 4712
= 67841 67842
spec 11731 1 11732
spec 67843 117 67844
subst 67824 67825 67789 67840 67845
refl 67821
law 67847
subst 67823 67815 67789 67846 67848
+ 1 67818
= 67819 67850
= 67817 1
+ 59 16444
+ 69 15332
= 67854 65418
refl 67853
law 67856
subst 67855 59 64 64668 67857
spec 62713 1 62714
spec 72 117 67859
subst 67852 67853 67788 67858 67860
refl 67816
law 67862
subst 67851 67814 67788 67861 67863
subst 67820 67821 67790 67849 67864
* 67785 1
+ 70 4712
= 67866 67867
* 140 1
+ 243 59
= 67869 67870
all 67871
spec 80 5 4973
spec 67872 369 67873
spec 67868 9426 67874
subst 67787 67816 67790 67865 67875
subst 67787 67790 67779 67813 67876
* 9779 118
* 67785 10015
= 67879 67866
refl 67878
law 67881
subst 67880 118 9426 67395 67882
* 1 10015
= 67781 67884
spec 9498 5 9499
refl 67780
law 67887
subst 67885 480 9779 67886 67888
subst 67783 67878 67784 67883 67889
subst 67783 67784 67779 67877 67890
subst 67782 67780 67779 67891 67888
+ 10398 16444
+ 64 67893
+ 3965 67894
+ 2767 15332
+ 63312 67896
+ 15233 67897
= 67898 1
+ 3965 67893
+ 64 67900
+ 15233 67896
+ 63312 67902
= 67903 63330
= 67902 1
+ 3965 16444
+ 10398 67906
+ 15233 15332
+ 2767 67908
= 67909 10408
+ 15233 1
+ 1 15233
= 67911 67912
spec 15 3965 4973
spec 67913 16444 67914
refl 67907
law 67916
subst 67910 67906 67777 67915 67917
+ 15233 10408
+ 2767 67911
= 67919 67920
+ 15260 8
+ 15260 1
+ 5 67923
= 67922 67924
all 67925
spec 34 3965 4973
spec 67926 10398 67927
spec 67921 16444 67928
subst 67905 67907 67778 67918 67929
refl 67901
law 67931
subst 67904 67900 67778 67930 67932
+ 15233 63330
+ 63312 67911
= 67934 67935
spec 67926 64 67927
spec 67936 67893 67937
subst 67899 67901 67779 67933 67938
* 480 1
+ 16444 67940
+ 3965 67941
+ 15233 67770
= 67943 67911
= 67770 1
+ 64 10398
+ 16444 67946
+ 63312 2767
+ 15332 67948
= 67949 1
+ 16444 10398
+ 64 67951
+ 15332 2767
+ 63312 67953
= 67954 63330
spec 65419 10398 65420
refl 67952
law 67957
subst 67955 67951 67893 67956 67958
+ 15332 63330
= 67960 67809
spec 65576 64 65577
spec 67961 10398 67962
subst 67950 67952 67894 67959 67963
= 67770 64612
= 67769 1
* 9779 1
* 67785 5
= 67968 1
+ 59 4555
+ 69 4710
= 67971 1
+ 64 4555
+ 63312 4710
= 67974 63330
refl 67973
law 67976
subst 67975 4555 10398 10442 67977
= 67971 11700
refl 67970
law 67980
subst 67979 59 64 64668 67981
subst 67972 67973 67946 67978 67982
spec 67868 1 67874
subst 67969 67970 67946 67983 67984
= 67769 64
refl 67940
law 67987
subst 67986 480 9779 67886 67988
subst 67966 67967 67946 67985 67989
refl 67941
law 67991
subst 67965 67940 67946 67990 67992
subst 67945 67947 67894 67964 67993
refl 67942
law 67995
subst 67944 67941 67894 67994 67996
+ 1 67770
= 67771 67998
+ 67745 67941
refl 68000
law 68001
subst 67999 67745 3965 67831 68002
subst 67776 67942 67895 67997 68003
subst 67776 67895 67779 67939 68004
subst 67776 67779 67780 67892 68005
subst 67773 118 17 67775 68006
subst 67763 480 132 67768 68007
mp 67759 67760 68008
intro 68009
mp 67756 4973 68010
intro 68011
gen 68012
mp 121 4973 68013
intro 68014
dne 68015
mp 67750 4973 68016
intro 68017
gen 68018
mp 136 4973 68019
intro 68020
dne 68021
intro 68022
intro 68023
gen 68024
gen 68025
gen 68026
gen 68027
mp 163 67744 68028
intro 68029
+ 60337 1
= 68031 138
imp 68032 89
all 68033
imp 68034 89
+ 60350 1
= 68036 60337
imp 68037 89
all 68038
imp 68039 89
+ 60337 8
= 68041 138
spec 68038 8 4973
+ 60350 18
= 68044 9426
= 68044 10040
= 68044 1
+ 5 10362
+ 1 68048
+ 480 118
+ 10039 10015
= 1 68051
= 68051 1
+ 9779 9426
+ 67785 9772
= 68055 1
+ 1 10362
+ 5 68057
spec 32 10362 62950
+ 369 9426
+ 5 68060
+ 517 9772
+ 17 68062
= 68063 25
= 68062 1
+ 1 60337
+ 5 60350
= 68067 8
spec 9498 117 9499
refl 68066
law 68070
subst 68068 60337 10362 68069 68071
+ 524 8
+ 5 9628
= 68073 68074
all 68075
spec 34 369 4973
spec 68076 1 68077
spec 9383 117 68078
subst 68065 68066 68057 68072 68079
refl 68061
law 68081
subst 68064 68060 68057 68080 68082
+ 67785 1
+ 17 9381
= 68084 68085
spec 7390 369 7391
spec 68086 9426 68087
subst 68056 68061 68058 68083 68088
subst 68056 68058 68049 68059 68089
+ 9779 118
+ 67785 10015
= 68092 68084
refl 68091
law 68094
subst 68093 118 9426 67395 68095
+ 1 10015
= 68051 68097
refl 68050
law 68099
subst 68098 480 9779 67886 68100
subst 68053 68091 68054 68096 68101
subst 68053 68054 68049 68090 68102
subst 68052 68050 68049 68103 68100
+ 10362 13
+ 10372 9855
= 68106 1
+ 1 9779
+ 117 68108
+ 5 67785
+ 132 68110
= 68111 1
+ 117 9779
+ 1 68113
+ 132 67785
+ 5 68115
= 68116 8
+ 132 25
= 68118 67697
spec 18694 5 18695
spec 68119 369 68120
refl 68114
law 68122
subst 68117 68113 68048 68121 68123
spec 10414 9779 63089
subst 68112 68114 68049 68124 68125
+ 369 13
+ 117 68127
+ 517 9855
+ 132 68129
= 68130 133
= 68129 1
+ 1 480
+ 5 10039
= 68134 8
refl 68133
law 68136
subst 68135 480 9779 67886 68137
spec 9383 5 68078
subst 68132 68133 68108 68138 68139
refl 68128
law 68141
subst 68131 68127 68108 68140 68142
+ 10372 1
+ 132 9381
= 68144 68145
= 11483 18691
all 68147
spec 23 117 4973
spec 68148 369 68149
spec 68146 13 68150
subst 68107 68128 68109 68143 68151
subst 68107 68109 68049 68126 68152
+ 10362 8
+ 10372 18
= 68155 68144
refl 68154
law 68157
subst 68156 8 13 11435 68158
+ 1 18
= 68044 68160
refl 68041
law 68162
subst 68161 60337 10362 68069 68163
subst 68047 68154 68105 68159 68164
subst 68047 68105 68049 68153 68165
subst 68047 68049 68050 68104 68166
subst 68046 118 17 67775 68167
subst 68045 480 132 67768 68168
mp 68042 68043 68169
intro 68170
mp 68040 4973 68171
intro 68172
gen 68173
mp 121 4973 68174
intro 68175
dne 68176
mp 68035 4973 68177
intro 68178
gen 68179
mp 136 4973 68180
intro 68181
dne 68182
intro 68183
intro 68184
gen 68185
gen 68186
gen 68187
gen 68188
mp 150 68030 68189
intro 68190
= 10412 17
spec 11059 8 4973
+ 369 18
= 68194 1
= 68194 13
= 1 10026
subst 68197 10015 117 4973 60560
subst 7034 117 10015 68198 57766
+ 1 9772
+ 10026 5
= 1 68201
= 68201 1
+ 9905 5
= 68204 1
+ 5 9718
spec 32 132 62950
+ 17 480
= 68208 25
spec 9371 1 9372
refl 10413
law 68211
subst 68209 133 9718 68210 68212
+ 17 9369
= 9906 68214
spec 7390 132 7391
spec 68215 1 68216
subst 68205 10413 68206 68213 68217
subst 68205 68206 68200 68207 68218
= 68201 13
spec 9371 5 9372
refl 10430
law 68222
subst 68220 10015 9772 68221 68223
subst 68203 67718 68200 68219 68224
subst 68202 10430 68200 68225 68223
+ 132 13
+ 369 9855
= 68228 1
+ 5 10026
= 68230 8
refl 68097
law 68232
subst 68231 10015 9772 68221 68233
spec 9384 1 9385
spec 18693 5 68235
subst 68229 68097 68200 68234 68236
= 68194 9369
refl 10412
law 68239
subst 68238 8 13 11435 68240
subst 68195 68227 68200 68237 68241
subst 68195 68200 10430 68226 68242
subst 68196 10015 117 68199 68243
subst 68195 118 17 67775 68244
mp 68192 68193 68245
intro 68246
mp 11061 4973 68247
intro 68248
gen 68249
mp 121 4973 68250
intro 68251
dne 68252
mp 9947 4973 68253
intro 68254
gen 68255
mp 121 4973 68256
intro 68257
dne 68258
intro 68259
intro 68260
gen 68261
gen 68262
gen 68263
mp 131 68191 68264
intro 68265
= 6567 1
spec 111 0 4973
= 7347 1
subst 68269 5 1 4973 7351
mp 68267 68268 68270
intro 68271
intro 68272
gen 68273
gen 68274
mp 116 68266 68275
intro 68276
= 6559 198
spec 105 51 4973
subst 739 198 221 6581 18755
subst 6564 221 198 68280 6561
mp 68278 68279 68281
intro 68282
gen 68283
mp 108 68277 68284
intro 68285
spec 100 1 4973
mp 3 68287 10873
intro 68288
gen 68289
mp 103 68286 68290
intro 68291
= 6565 1
spec 95 0 4973
mp 68293 68294 6571
intro 68295
gen 68296
mp 98 68292 68297
intro 68298
* 1 0
= 68300 0
spec 90 0 4973
mul0 1
law 68303
mp 68301 68302 68304
intro 68305
gen 68306
mp 93 68299 68307
intro 68308
* 69 198
* 5 198
* 17 68311
= 68310 68312
imp 84 68313
all 68314
* 59 0
* 5 68300
= 68316 68317
ind 84
* 69 0
= 68320 1
= 8501 70
refl 68300
law 68323
subst 17487 68300 0 68304 68324
subst 68322 0 68300 68325 17493
subst 7730 8497 68317 68326 17494
mul0 59
law 68328
subst 68321 0 68317 68327 68329
mp 68318 68319 68330
* 353 6
= 68332 1
+ 82 69
* 353 5
+ 68335 353
= 68336 1
+ 83 69
+ 65824 353
= 68339 1
+ 59 5
* 17 68341
+ 69 17
* 117 68343
= 68344 243
mulS 5 1
law 68346
refl 68311
law 68348
subst 17482 68311 68341 68347 68349
refl 68342
law 68351
subst 68345 68341 68311 68350 68352
= 1 68344
* 117 4302
+ 65824 243
= 68355 68356
spec 63505 59 63506
spec 68357 5 68358
subst 68354 68342 68338 68359 68352
subst 68340 68342 68312 68353 68360
= 68336 64964
refl 68334
law 68363
subst 68362 82 83 4973 68364
subst 68337 68338 68312 68361 68365
mulS 69 1
law 68367
subst 68333 68334 68312 68366 68368
intro 68369
gen 68370
mp 68315 68331 68371
gen 68372
gen 68373
mp 87 68309 68374
intro 68375
* 4586 5
= 68377 1
* 1 18
* 5 4586
= 68380 1
+ 7440 64
+ 16444 63312
= 68383 1
+ 70 64
+ 153 63312
= 68386 10587
spec 66 1 4973
spec 65 5 68388
refl 68385
law 68390
subst 68387 64 59 68389 68391
+ 1 63312
= 68383 68393
spec 65 17 68388
refl 68382
law 68396
subst 68394 7440 70 68395 68397
subst 68384 68385 77 68392 68398
* 5 118
+ 16444 59
= 68400 68401
spec 73 17 62749
spec 68402 5 68403
subst 68381 68382 77 68399 68404
* 4586 1
* 1 4586
= 68406 68407
spec 66 18 4973
spec 68408 1 68409
subst 68378 68379 77 68405 68410
gen 68411
gen 68412
gen 68413
mp 81 68376 68414
intro 68415
* 17 67553
* 17 198
+ 69 68418
= 68417 68419
imp 72 68420
all 68421
* 5 6565
+ 59 8497
= 68423 68424
ind 72
* 17 6567
= 68427 1
= 69 1
+ 59 0
+ 69 0
= 68431 4302
refl 68430
law 68433
subst 68432 0 8497 17494 68434
= 1 68431
add0 59
law 68437
subst 68436 68430 59 68438 68434
subst 68429 68430 68424 68435 68439
= 68427 70
refl 68423
law 68442
subst 68441 6565 1 6571 68443
subst 68428 59 68424 68440 68444
mp 68425 68426 68445
* 117 18370
= 68447 1
* 17 9
s 18
* 117 68450
= 68451 1
+ 68 17
* 117 18
+ 68454 117
= 68455 1
+ 71 17
+ 353 153
+ 68458 117
= 68459 1
+ 70 17
+ 69 68461
+ 153 117
+ 353 68463
= 68464 4321
* 117 6
= 1 68466
mulS 17 1
law 68468
refl 68418
law 68470
subst 68467 68418 68461 68469 68471
refl 68462
law 68473
subst 68465 68461 68418 68472 68474
+ 68458 1
+ 353 10587
= 68476 68477
+ 10919 1
+ 4494 8
= 68479 68480
all 68481
spec 23 69 4973
spec 68482 70 68483
spec 68478 17 68484
subst 68460 68462 68419 68475 68485
= 68455 9426
refl 68453
law 68488
subst 68487 68 71 4973 68489
subst 68456 68457 68419 68486 68490
mulS 17 8
law 68492
subst 68452 68453 68419 68491 68493
= 68447 243
addS 5 1
law 68496
refl 68417
law 68498
subst 68495 67553 9 68497 68499
subst 68448 68449 68419 68494 68500
intro 68501
gen 68502
mp 68422 68446 68503
gen 68504
gen 68505
mp 75 68416 68506
intro 68507
= 68311 66634
imp 65 68509
all 68510
= 68300 48
ind 65
= 8497 1
= 1 4661
refl 48
law 68516
subst 68515 48 0 9213 68517
subst 68514 0 48 68518 68304
mp 68512 68513 68519
= 17481 1
= 68343 1
+ 64 5
= 1 32579
spec 62 1 4973
spec 61 5 68525
refl 66634
law 68527
subst 68524 66634 68523 68526 68528
= 68343 42
refl 68341
law 68531
subst 68530 59 64 4973 68532
subst 68522 68523 66634 68529 68533
subst 68521 68341 66634 68534 68347
intro 68535
gen 68536
mp 68511 68520 68537
gen 68538
mp 67 68508 68539
intro 68540
* 6 198
+ 68311 198
= 68542 68543
imp 61 68544
all 68545
+ 68300 0
= 66752 68547
ind 61
= 33239 1
= 1 8498
add0 68300
law 68552
refl 68547
law 68554
subst 68551 68547 68300 68553 68555
subst 7730 68300 68547 68556 68325
subst 68550 0 68547 68557 66759
mp 68548 68549 68558
* 173 6
= 68560 1
+ 11089 173
= 68562 1
+ 60 6
+ 69 5
+ 68565 173
= 68566 1
+ 60 5
s 68568
+ 68565 17
s 68570
= 68571 1
+ 68341 1
s 68573
+ 68343 5
s 68575
= 68576 1
+ 68341 198
+ 68343 6
= 68579 6585
refl 68578
law 68581
subst 68580 68341 68311 68350 68582
= 1 68579
addS 68341 1
law 68585
subst 68584 68578 68574 68586 68582
subst 68577 68578 68543 68583 68587
= 68571 198
+ 68565 1
+ 4302 5
= 68590 68591
+ 450 1
+ 4321 5
= 68593 68594
all 68595
spec 29 59 4973
spec 68596 1 68597
spec 68592 5 68598
refl 68569
law 68600
subst 68589 68568 68573 68599 68601
subst 68572 68574 68543 68588 68602
addS 60 5
law 68604
subst 68567 68569 68543 68603 68605
= 68562 67558
subst 68607 58 60 4973 66876
subst 68563 68564 68543 68606 68608
mulS 6 1
law 68610
subst 68561 66874 68543 68609 68611
intro 68612
gen 68613
mp 68546 68559 68614
gen 68615
mp 63 68541 68616
intro 68617
* 51 198
= 68619 198
imp 56 68620
all 68621
* 51 0
= 68623 0
ind 56
mul0 51
law 68626
mp 68624 68625 68627
* 51 6
= 68629 1
+ 55 51
+ 2748 51
= 68632 1
+ 55 0
s 68634
+ 2748 0
s 68636
= 68637 1
s 55
= 2749 198
refl 68639
law 68641
subst 68640 55 1 4973 68642
= 68637 198
add0 55
law 68645
refl 68635
law 68647
subst 68644 68634 55 68646 68648
subst 68638 68639 198 68643 68649
addS 55 0
law 68651
subst 68633 68635 198 68650 68652
mulS 51 1
law 68654
subst 68630 68631 198 68653 68655
intro 68656
gen 68657
mp 68622 68628 68658
mp 57 68618 68659
intro 68660
= 4190 1
+ 68300 1
+ 8497 5
= 68664 1
= 68664 13
refl 68663
law 68667
subst 68666 68300 0 68304 68668
subst 68665 2 1 10873 68669
mulS 1 0
law 68671
subst 68662 68663 1 68670 68672
gen 68673
mp 54 68661 68674
intro 68675
* 0 198
= 68677 0
imp 49 68678
all 68679
* 0 0
= 68681 0
ind 49
mul0 0
law 68684
mp 68682 68683 68685
* 0 6
= 68687 1
+ 48 0
+ 4661 0
= 68690 1
add0 48
law 68692
subst 68691 48 0 4973 68693
mulS 0 1
law 68695
subst 68688 68689 0 68694 68696
intro 68697
gen 68698
mp 68680 68686 68699
mp 50 68676 68700
intro 68701
= 118 25
imp 68703 8534
= 133 8
imp 68705 8606
all 68706
spec 40 17 4973
spec 68707 5 68708
spec 68704 1 68709
= 4613 1
spec 14 5 6560
subst 68711 13 8 68712 4973
subst 10125 42 8 68713 9429
mp 36 68710 68714
intro 68715
gen 68716
gen 68717
gen 68718
mp 47 68702 68719
intro 68720
+ 17 198
= 68722 67553
imp 68723 37
imp 38 68724
all 68725
= 6567 6565
imp 68727 109
ind 38
subst 68269 6565 1 6571 4973
subst 4510 6567 1 68730 10239
intro 68731
mp 68728 68729 68732
= 51290 9
inj 25 8
law 68735
+ 117 6
= 68737 1
subst 68738 67553 9 68497 4973
= 1 68737
addS 17 1
law 68741
refl 68722
law 68743
subst 68740 68722 51290 68742 68744
subst 67596 68722 9 68739 68745
mp 68734 68736 68746
mp 36 4973 68747
intro 68748
intro 68749
gen 68750
mp 68726 68733 68751
gen 68752
gen 68753
mp 41 68721 68754
intro 68755
+ 117 18
= 68757 1
+ 4586 5
= 68759 1
+ 9855 1
= 4603 63357
spec 7390 17 7391
spec 68762 1 68763
= 68759 13
refl 19
law 68766
subst 68765 18 9855 9865 68767
subst 68760 68761 31 68764 68768
= 1 68759
+ 4586 1
= 68771 63356
spec 10432 5 10433
spec 68772 1 68773
subst 68770 19 20 68774 68767
subst 68758 19 31 68769 68775
gen 68776
gen 68777
gen 68778
mp 35 68756 68779
intro 68780
+ 17 13
+ 140 17
= 1 68783
spec 10432 1 10433
spec 7389 5 68785
refl 26
law 68787
subst 68784 26 68782 68786 68788
= 68757 118
refl 20
law 68791
subst 68790 8 13 11435 68792
subst 68758 68782 26 68789 68793
subst 68760 20 26 68794 68774
gen 68795
gen 68796
gen 68797
mp 30 68781 68798
intro 68799
+ 18 198
+ 17 67553
= 68801 68802
imp 21 68803
all 68804
+ 8 0
+ 5 6565
= 68806 68807
ind 21
+ 18 0
= 68810 1
= 18 25
refl 6565
law 68813
subst 18376 6565 1 6571 68814
subst 68812 1 6565 68815 10241
add0 8
law 68817
subst 68811 8 68807 68816 68818
mp 68808 68809 68819
+ 4586 6
= 68821 1
s 19
s 68759
= 68824 1
s 20
s 68757
= 68827 1
+ 17 9
+ 117 68450
= 68830 118
subst 18371 67553 9 68497 67574
refl 68829
law 68833
subst 68831 9 67553 68832 68834
= 1 68830
addS 17 8
law 68837
subst 68836 68829 68826 68838 68834
subst 68828 68829 68802 68835 68839
= 68824 198
refl 68823
law 68842
subst 68841 19 20 4973 68843
subst 68825 68826 68802 68840 68844
addS 18 1
law 68846
subst 68822 68823 68802 68845 68847
intro 68848
gen 68849
mp 68805 68820 68850
gen 68851
gen 68852
mp 24 68800 68853
intro 68854
= 67553 65150
imp 14 68856
all 68857
= 6565 2
ind 14
= 1 11473
refl 2
law 68862
subst 68861 2 1 10873 68863
subst 68267 1 2 68864 6571
mp 68859 68860 68865
= 68450 1
s 13
= 1 65153
spec 11 1 4973
spec 10 5 68870
subst 68869 65150 68868 68871 65178
= 68450 198
refl 9
law 68874
subst 68873 8 13 4973 68875
subst 68867 68868 65150 68872 68876
subst 67566 9 65150 68877 68497
intro 68878
gen 68879
mp 68858 68866 68880
gen 68881
mp 16 68855 68882
intro 68883
+ 6 198
s 67553
= 68885 68886
imp 10 68887
all 68888
+ 198 0
= 68890 6566
ind 10
+ 6 0
= 68893 1
subst 18750 1 6565 68815 18755
add0 198
law 68896
subst 68894 198 6566 68895 68897
mp 68891 68892 68898
+ 173 6
= 68900 1
s 7
s 65156
= 68903 1
s 9
s 68450
= 68906 198
refl 68905
law 68908
subst 68907 9 67553 68832 68909
= 68903 198
refl 68902
law 68912
subst 68911 7 9 4973 68913
subst 68904 68905 68886 68910 68914
addS 6 1
law 68916
subst 68901 68902 68886 68915 68917
intro 68918
gen 68919
mp 68889 68899 68920
gen 68921
mp 12 68884 68922
intro 68923
+ 0 198
= 68925 198
imp 3 68926
all 68927
= 5870 0
ind 3
mp 68929 68930 5875
+ 0 6
= 68932 1
s 2
s 11473
= 68935 198
refl 68934
law 68937
subst 68936 2 1 4973 68938
addS 0 1
law 68940
subst 68933 68934 198 68939 68941
intro 68942
gen 68943
mp 68928 68931 68944
mp 4 68924 68945"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
