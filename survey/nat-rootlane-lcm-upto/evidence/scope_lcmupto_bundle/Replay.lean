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
* 83 4
s 86
= 85 87
imp 88 10
all 89
imp 90 10
v n5
* 2 87
+ 93 83
= 92 94
imp 95 10
all 96
imp 97 10
imp 98 10
imp 91 99
imp 100 10
* 1 4
s 102
= 25 103
imp 104 10
all 105
imp 106 10
* 2 103
+ 108 14
= 92 109
imp 110 10
all 111
imp 112 10
imp 113 10
imp 107 114
imp 115 10
= 3 26
imp 117 10
all 118
imp 119 10
* 1 33
s 121
= 25 122
imp 123 10
all 124
imp 125 10
* 2 122
+ 127 14
= 40 128
imp 129 10
all 130
imp 131 10
imp 132 10
imp 126 133
imp 134 10
s 1
* 136 33
s 137
= 32 138
imp 139 10
all 140
imp 141 10
* 2 138
+ 143 6
= 40 144
imp 145 10
all 146
imp 147 10
imp 148 10
imp 142 149
imp 150 10
* 1 2
= 152 6
imp 153 10
all 154
imp 155 10
* 14 2
= 157 6
imp 158 10
all 159
imp 160 10
* 5 2
= 162 6
imp 163 10
all 164
imp 165 10
* 0 2
= 167 6
imp 168 10
all 169
imp 170 10
imp 171 161
imp 166 172
all 173
imp 174 10
imp 161 175
imp 176 10
imp 177 10
imp 156 178
imp 179 10
imp 151 180
imp 135 181
imp 120 182
all 183
all 184
all 185
+ 83 2
= 187 6
imp 188 10
all 189
imp 190 10
+ 6 2
= 192 0
imp 193 10
all 194
imp 195 10
* 6 2
= 197 14
imp 198 10
all 199
imp 200 10
imp 196 201
imp 191 202
imp 186 203
imp 116 204
imp 101 205
all 206
all 207
all 208
all 209
all 210
= 192 4
imp 212 10
all 213
imp 214 10
imp 215 201
imp 191 216
all 217
imp 218 161
imp 186 219
imp 116 220
imp 101 221
all 222
all 223
all 224
all 225
all 226
* 83 6
s 228
= 85 229
imp 230 10
all 231
imp 232 10
* 2 229
+ 234 83
= 14 235
imp 236 10
all 237
imp 238 10
imp 239 10
imp 233 240
imp 241 10
= 25 33
imp 243 10
all 244
imp 245 10
* 24 6
s 247
+ 248 2
s 24
* 250 0
s 251
= 249 252
imp 253 10
all 254
imp 255 10
* 2 252
+ 257 247
= 4 258
imp 259 10
all 260
imp 261 10
imp 262 10
imp 256 263
imp 264 10
imp 64 265
imp 246 266
all 267
all 268
s 92
* 270 6
s 271
= 3 272
imp 273 10
all 274
imp 275 10
* 2 272
+ 277 0
= 14 278
imp 279 10
all 280
imp 281 10
imp 282 10
imp 276 283
imp 284 10
imp 285 10
imp 269 286
imp 287 10
imp 288 10
imp 242 289
imp 290 10
imp 291 10
all 292
imp 293 10
imp 294 10
all 295
imp 296 10
imp 297 161
imp 186 298
imp 116 299
imp 101 300
all 301
all 302
all 303
all 304
all 305
= 187 14
imp 307 10
all 308
imp 309 10
imp 297 310
imp 186 311
imp 116 312
imp 101 313
all 314
all 315
all 316
all 317
all 318
imp 319 10
imp 306 320
imp 321 10
imp 322 10
imp 227 323
imp 324 10
imp 325 10
imp 211 326
imp 327 10
imp 328 10
imp 81 329
imp 330 10"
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
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 8 6
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
+ 51 1
= 226 6
imp 227 89
all 228
imp 229 89
all 230
= 226 17
imp 232 89
all 233
imp 234 89
= 226 5
imp 236 89
all 237
imp 238 89
= 226 69
imp 240 89
all 241
imp 242 89
imp 239 243
imp 235 244
all 245
all 246
* 122 1
= 248 17
imp 249 89
all 250
imp 251 89
= 248 69
imp 253 89
all 254
imp 255 89
imp 252 256
all 257
all 258
all 259
imp 183 118
all 261
all 262
= 25 69
imp 264 89
all 265
imp 266 89
imp 239 267
all 268
all 269
= 8 122
imp 271 89
all 272
imp 273 89
= 59 17
imp 275 89
all 276
imp 277 89
imp 274 278
imp 239 279
all 280
imp 131 89
imp 281 282
imp 283 89
imp 284 89
imp 239 285
imp 286 89
imp 287 89
all 288
imp 289 89
all 290
all 291
s 122
= 7 293
imp 294 89
all 295
imp 296 89
* 293 1
+ 298 5
= 299 17
imp 300 89
all 301
imp 302 89
imp 303 89
imp 297 304
imp 305 89
imp 306 89
all 307
imp 308 89
all 309
all 310
* 178 122
s 312
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 137
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
* 1 313
+ 327 5
= 137 328
imp 329 89
all 330
imp 331 89
imp 332 89
imp 317 333
imp 334 89
imp 326 335
all 336
all 337
all 338
all 339
imp 335 89
all 341
imp 342 89
all 343
all 344
all 345
imp 239 207
all 347
* 5 5
* 5 349
s 350
= 58 351
imp 352 89
all 353
imp 354 89
imp 239 355
all 356
* 122 17
* 358 59
* 158 70
= 359 360
all 361
all 362
all 363
all 364
= 226 137
imp 366 89
all 367
imp 368 89
= 8 137
imp 370 89
all 371
imp 372 89
v n5
= 59 374
imp 375 89
all 376
imp 377 89
imp 373 378
imp 239 379
all 380
= 25 122
imp 382 89
all 383
imp 384 89
= 7 17
imp 386 89
all 387
imp 388 89
* 178 374
s 390
* 391 5
* 293 374
s 393
* 394 1
s 395
= 392 396
imp 397 89
all 398
imp 399 89
imp 400 89
all 401
imp 402 89
imp 389 403
imp 385 404
imp 381 405
imp 369 406
all 407
all 408
all 409
all 410
s 70
* 5 412
+ 413 1
* 17 414
s 415
s 69
* 417 412
= 416 418
all 419
all 420
all 421
= 59 122
imp 423 89
all 424
imp 425 89
imp 214 426
imp 239 427
all 428
= 7 122
imp 430 89
all 431
imp 432 89
* 6 137
s 434
* 435 1
* 293 137
s 437
* 438 17
s 439
= 436 440
imp 441 89
all 442
imp 443 89
imp 433 444
all 445
imp 446 89
all 447
imp 448 89
imp 429 449
imp 235 450
all 451
all 452
s 298
+ 358 5
* 454 455
+ 17 456
* 1 455
+ 458 17
* 459 293
+ 460 5
= 457 461
all 462
all 463
all 464
all 465
= 179 438
imp 467 89
all 468
imp 469 89
* 1 438
+ 471 17
= 374 472
imp 473 89
all 474
imp 475 89
imp 476 89
imp 470 477
imp 478 89
* 438 1
= 480 5
imp 481 89
all 482
imp 483 89
+ 374 5
= 485 472
imp 486 89
all 487
imp 488 89
imp 489 89
imp 470 490
imp 491 89
imp 484 492
imp 479 493
all 494
all 495
all 496
all 497
all 498
= 226 122
imp 500 89
all 501
imp 502 89
= 59 137
imp 504 89
all 505
imp 506 89
imp 274 507
imp 239 508
all 509
= 5 472
imp 511 89
all 512
imp 513 89
imp 514 89
imp 470 515
imp 516 89
= 179 374
imp 518 89
all 519
imp 520 89
v n6
* 178 522
s 523
= 7 524
imp 525 89
all 526
imp 527 89
v n7
* 1 524
+ 530 5
= 529 531
imp 532 89
all 533
imp 534 89
imp 535 89
imp 528 536
imp 537 89
= 122 531
imp 539 89
all 540
imp 541 89
imp 542 89
imp 528 543
imp 544 89
imp 538 545
imp 521 546
all 547
all 548
imp 549 89
imp 517 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 274 555
imp 510 556
imp 503 557
all 558
all 559
all 560
all 561
imp 335 373
all 563
all 564
all 565
all 566
imp 210 389
all 568
all 569
s 137
+ 571 1
s 374
= 572 573
imp 574 89
all 575
imp 576 89
* 571 5
+ 578 122
= 579 374
* 571 1
+ 581 17
= 582 374
imp 583 214
imp 580 584
imp 577 585
all 586
all 587
all 588
all 589
all 590
all 591
= 179 293
imp 593 89
all 594
imp 595 89
+ 298 17
= 597 137
imp 598 89
all 599
imp 600 89
imp 601 89
imp 596 602
imp 603 89
= 299 137
imp 605 89
all 606
imp 607 89
imp 608 89
imp 297 609
imp 610 89
imp 611 114
imp 604 612
all 613
all 614
all 615
all 616
imp 335 326
all 618
all 619
all 620
all 621
= 7 438
imp 623 89
all 624
imp 625 89
+ 471 5
= 374 627
imp 628 89
all 629
imp 630 89
imp 631 89
imp 626 632
imp 633 89
imp 634 114
imp 479 635
all 636
all 637
all 638
all 639
all 640
= 138 5
imp 642 89
all 643
imp 644 89
* 178 137
s 646
= 7 647
imp 648 89
all 649
imp 650 89
* 1 647
+ 652 5
= 122 653
imp 654 89
all 655
imp 656 89
imp 657 89
imp 651 658
imp 659 89
imp 538 660
imp 521 661
all 662
all 663
imp 664 89
all 665
imp 666 89
imp 645 667
imp 281 668
imp 239 669
all 670
all 671
all 672
all 673
+ 293 1
s 578
= 675 676
imp 677 89
all 678
imp 679 89
* 1 676
+ 681 122
= 17 682
imp 683 89
all 684
imp 685 89
imp 686 89
imp 680 687
imp 688 89
= 179 522
imp 690 89
all 691
imp 692 89
* 178 529
s 694
= 7 695
imp 696 89
all 697
imp 698 89
v n8
* 1 695
+ 701 5
= 700 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 699 707
imp 708 89
imp 709 335
imp 693 710
all 711
all 712
imp 713 89
imp 689 714
imp 715 89
imp 716 89
all 717
imp 718 89
imp 719 89
all 720
imp 721 89
all 722
all 723
all 724
all 725
= 70 5
imp 727 89
all 728
imp 729 89
= 248 5
imp 731 89
all 732
imp 733 89
imp 730 734
imp 252 735
all 736
all 737
all 738
* 137 1
= 740 5
imp 741 89
all 742
imp 743 89
imp 734 730
imp 744 745
all 746
imp 747 89
imp 730 748
imp 749 89
imp 750 89
imp 734 751
imp 752 89
imp 753 730
all 754
all 755
all 756
imp 753 734
all 758
all 759
all 760
s 51
+ 762 1
* 51 137
s 764
= 763 765
imp 766 89
all 767
imp 768 89
* 1 765
+ 770 51
= 374 771
imp 772 89
all 773
imp 774 89
imp 775 89
imp 769 776
imp 777 89
= 675 522
imp 779 89
all 780
imp 781 89
* 293 529
s 783
= 179 784
imp 785 89
all 786
imp 787 89
* 1 784
+ 789 17
= 700 790
imp 791 89
all 792
imp 793 89
imp 794 89
imp 788 795
imp 796 89
s 293
* 798 529
s 799
= 7 800
imp 801 89
all 802
imp 803 89
* 1 800
+ 805 5
= 700 806
imp 807 89
all 808
imp 809 89
imp 810 89
imp 804 811
imp 812 89
= 298 5
imp 814 89
all 815
imp 816 89
= 581 5
imp 818 89
all 819
imp 820 89
imp 821 745
all 822
imp 823 89
imp 730 824
imp 825 89
imp 826 89
imp 817 827
imp 828 89
imp 813 829
imp 797 830
imp 782 831
all 832
all 833
all 834
imp 835 280
imp 479 836
imp 778 837
all 838
all 839
all 840
all 841
all 842
= 740 17
imp 844 89
all 845
imp 846 89
* 374 1
= 848 5
imp 849 89
all 850
imp 851 89
imp 744 734
imp 852 853
all 854
imp 855 89
imp 252 856
imp 857 89
imp 858 89
imp 847 859
imp 860 89
imp 861 746
all 862
all 863
all 864
all 865
imp 373 278
imp 239 867
all 868
imp 869 730
imp 835 870
imp 479 871
imp 778 872
all 873
all 874
all 875
all 876
all 877
* 51 5
s 879
= 763 880
imp 881 89
all 882
imp 883 89
* 1 880
+ 885 51
= 17 886
imp 887 89
all 888
imp 889 89
imp 890 89
imp 884 891
imp 892 89
= 179 0
imp 894 89
all 895
imp 896 89
* 178 5
s 898
+ 899 1
s 178
* 901 122
s 902
= 900 903
imp 904 89
all 905
imp 906 89
* 1 903
+ 908 898
= 137 909
imp 910 89
all 911
imp 912 89
imp 913 89
imp 907 914
imp 915 89
imp 335 916
imp 897 917
all 918
all 919
imp 893 89
imp 920 921
imp 922 89
imp 923 89
imp 893 924
imp 925 89
imp 926 89
all 927
imp 928 89
imp 929 89
all 930
imp 931 89
* 178 700
s 933
= 7 934
imp 935 89
all 936
imp 937 89
v n9
* 1 934
+ 940 5
= 939 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 938 946
imp 947 89
imp 948 538
imp 521 949
all 950
all 951
= 179 122
imp 953 89
all 954
imp 955 89
= 374 653
imp 957 89
all 958
imp 959 89
imp 960 89
imp 651 961
imp 962 89
imp 963 538
imp 956 964
imp 952 965
all 966
all 967
all 968
all 969
all 970
all 971
all 972
imp 693 917
all 974
all 975
imp 689 89
imp 976 977
imp 978 89
imp 979 89
imp 893 980
imp 981 89
imp 982 89
all 983
imp 984 89
imp 985 89
all 986
imp 987 89
s 522
= 179 989
imp 990 89
all 991
imp 992 89
imp 993 917
all 994
all 995
* 571 122
s 997
+ 998 1
s 571
* 1000 5
s 1001
= 999 1002
imp 1003 89
all 1004
imp 1005 89
* 1 1002
+ 1007 997
= 17 1008
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
imp 1006 1013
imp 1014 89
imp 1015 89
imp 996 1016
imp 1017 89
imp 1018 89
imp 893 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 988 1027
all 1028
all 1029
imp 988 89
all 1031
imp 1032 89
all 1033
= 675 1002
imp 1035 89
all 1036
imp 1037 89
+ 1007 122
= 17 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1038 1044
imp 1045 89
imp 1046 89
imp 996 1047
imp 1048 89
imp 1049 89
imp 893 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
= 179 529
imp 1059 89
all 1060
imp 1061 89
imp 1062 917
all 1063
all 1064
* 573 5
s 1066
= 675 1067
imp 1068 89
all 1069
imp 1070 89
* 1 1067
+ 1072 122
= 17 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
imp 1071 1078
imp 1079 89
imp 1080 89
imp 1065 1081
imp 1082 89
imp 1083 89
imp 893 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
* 178 1
= 5 1093
imp 1094 89
imp 1092 1095
imp 1096 89
imp 1097 89
all 1098
imp 1099 89
imp 1058 1100
all 1101
all 1102
imp 988 730
imp 235 1104
all 1105
all 1106
imp 114 730
all 1108
all 1109
= 675 880
imp 1111 89
all 1112
imp 1113 89
+ 885 122
= 17 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
imp 1114 1120
imp 1121 89
imp 1122 89
imp 920 1123
imp 1124 89
imp 1125 89
imp 893 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
= 1 51
imp 1134 1135
all 1136
= 572 1067
imp 1138 89
all 1139
imp 1140 89
+ 1072 137
= 17 1142
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
imp 1141 1147
imp 1148 89
imp 1149 89
imp 1065 1150
imp 1151 89
imp 1152 89
imp 893 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 1092 114
imp 1161 1162
all 1163
all 1164
all 1165
+ 700 522
= 179 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 917
all 1172
all 1173
+ 522 137
s 1175
* 1176 5
s 1177
= 675 1178
imp 1179 89
all 1180
imp 1181 89
* 1 1178
+ 1183 122
= 17 1184
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
imp 1182 1189
imp 1190 89
imp 1191 89
imp 1174 1192
imp 1193 89
imp 1194 89
imp 893 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 1203 734
all 1204
all 1205
imp 988 1206
all 1207
all 1208
= 179 700
imp 1210 89
all 1211
imp 1212 89
imp 1213 917
all 1214
all 1215
* 989 5
s 1217
= 572 1218
imp 1219 89
all 1220
imp 1221 89
* 1 1218
+ 1223 137
= 17 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 1222 1229
imp 1230 89
imp 1231 89
imp 1216 1232
imp 1233 89
imp 1234 89
imp 893 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1092 730
imp 1243 1244
all 1245
all 1246
imp 118 1247
all 1248
all 1249
imp 988 734
all 1251
imp 118 1252
imp 235 1253
all 1254
all 1255
imp 835 1244
imp 479 1257
imp 778 1258
all 1259
all 1260
all 1261
all 1262
all 1263
imp 988 239
all 1265
all 1266
= 48 5
imp 1268 89
all 1269
imp 1270 89
imp 1271 201
all 1272
imp 1092 235
imp 835 1274
imp 479 1275
imp 778 1276
all 1277
all 1278
all 1279
all 1280
all 1281
imp 1282 89
imp 1264 1283
imp 1284 89
imp 1285 89
imp 878 1286
imp 1287 89
imp 1288 89
imp 843 1289
imp 1290 89
hyp
mp 726 1292 1292
mp 843 1292 1292
mp 878 1292 1292
mp 1264 1292 1292
mp 1282 1296 1292
intro 1297
mp 1285 1295 1298
intro 1299
mp 1288 1294 1300
intro 1301
mp 1291 1293 1302
intro 1303
intro 1304
= 0 5
imp 1306 89
= 2 17
imp 1308 89
all 1309
imp 1310 89
= 0 1
imp 1312 89
imp 1313 239
imp 107 1314
spec 220 0 1292
spec 1315 5 1316
spec 107 5 1292
mp 1311 1317 1318
= 5 0
imp 239 1313
spec 199 0 1292
spec 1321 1 1322
= 675 1218
imp 1324 89
all 1325
imp 1326 89
+ 1223 122
= 17 1328
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
imp 1327 1333
imp 1334 89
imp 1335 89
imp 1216 1336
imp 1337 89
imp 1338 89
imp 893 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 1347 239
spec 1266 17 1292
spec 1348 1 1349
mp 1092 1350 1292
mp 239 1323 1351
= 1 5
refl 1
law 1354
subst 1353 1 0 1292 1355
mp 1312 1352 1356
intro 1357
spec 1272 1 1292
* 51 374
s 1360
= 763 1361
imp 1362 89
all 1363
imp 1364 89
* 1 1361
+ 1366 51
= 522 1367
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
imp 1365 1372
imp 1373 89
* 571 374
s 1375
= 675 1376
imp 1377 89
all 1378
imp 1379 89
* 1 1376
+ 1381 122
= 522 1382
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
imp 1380 1387
imp 1388 89
= 675 529
imp 1390 89
all 1391
imp 1392 89
* 293 700
s 1394
= 179 1395
imp 1396 89
all 1397
imp 1398 89
* 1 1395
+ 1400 17
= 939 1401
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
imp 1399 1406
imp 1407 89
* 798 700
s 1409
= 7 1410
imp 1411 89
all 1412
imp 1413 89
* 1 1410
+ 1415 5
= 939 1416
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
imp 1414 1421
imp 1422 89
imp 1423 829
imp 1408 1424
imp 1393 1425
all 1426
all 1427
all 1428
imp 1347 734
imp 1429 1430
imp 1389 1431
imp 1374 1432
* 51 522
s 1434
= 763 1435
imp 1436 89
all 1437
imp 1438 89
* 1 1435
+ 1440 51
= 529 1441
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
imp 1439 1446
imp 1447 89
* 573 522
s 1449
= 179 1450
imp 1451 89
all 1452
imp 1453 89
* 1 1450
+ 1455 17
= 529 1456
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 1454 1461
imp 1462 89
= 675 700
imp 1464 89
all 1465
imp 1466 89
* 293 939
s 1468
= 179 1469
imp 1470 89
all 1471
imp 1472 89
v n10
* 1 1469
+ 1475 17
= 1474 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1473 1481
imp 1482 89
* 798 939
s 1484
= 7 1485
imp 1486 89
all 1487
imp 1488 89
* 1 1485
+ 1490 5
= 1474 1491
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
imp 1489 1496
imp 1497 89
imp 1498 829
imp 1483 1499
imp 1467 1500
all 1501
all 1502
all 1503
= 179 939
imp 1505 89
all 1506
imp 1507 89
imp 1508 917
all 1509
all 1510
s 529
* 1512 5
s 1513
= 675 1514
imp 1515 89
all 1516
imp 1517 89
* 1 1514
+ 1519 122
= 17 1520
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
imp 1518 1525
imp 1526 89
imp 1527 89
imp 1511 1528
imp 1529 89
imp 1530 89
imp 893 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 1539 730
imp 1504 1540
imp 1463 1541
imp 1448 1542
all 1543
* 51 529
s 1545
= 763 1546
imp 1547 89
all 1548
imp 1549 89
* 1 1546
+ 1551 51
= 700 1552
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
imp 1550 1557
imp 1558 89
* 293 1474
s 1560
= 179 1561
imp 1562 89
all 1563
imp 1564 89
v n11
* 1 1561
+ 1567 17
= 1566 1568
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
imp 1565 1573
imp 1574 89
* 798 1474
s 1576
= 7 1577
imp 1578 89
all 1579
imp 1580 89
* 1 1577
+ 1582 5
= 1566 1583
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
imp 1581 1588
imp 1589 89
imp 1590 829
imp 1575 1591
imp 782 1592
all 1593
all 1594
all 1595
imp 1596 1244
imp 797 1597
imp 1559 1598
all 1599
all 1600
= 939 771
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
imp 769 1606
imp 1607 89
= 939 472
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 470 1613
imp 1614 89
v n12
= 1616 790
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
imp 788 1621
imp 1622 89
= 1616 806
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
imp 804 1628
imp 1629 89
imp 1630 829
imp 1623 1631
imp 782 1632
all 1633
all 1634
all 1635
imp 1636 1244
imp 1615 1637
imp 1608 1638
all 1639
all 1640
all 1641
spec 1263 137 1292
spec 1642 122 1643
spec 1601 17 1644
spec 1544 5 1645
spec 1433 1 1646
mp 778 1647 1292
mp 479 1648 1292
mp 835 1649 1292
mp 1092 1650 1292
subst 278 5 0 1292 1651
mp 1271 1359 1652
mp 201 1358 1653
intro 1654
refl 0
law 1656
subst 201 0 5 1292 1657
mp 1320 1655 1658
intro 1659
mp 1307 1319 1660
intro 1661
intro 1662
intro 1663
intro 1664
gen 1665
gen 1666
gen 1667
gen 1668
gen 1669
mp 1282 1305 1670
intro 1671
= 17 1
spec 49 1 1292
* 0 5
= 1 1675
refl 48
law 1677
subst 1676 48 5 1292 1678
subst 1673 48 0 1674 1679
mp 1320 1292 1680
intro 1681
gen 1682
mp 1270 1292 1683
intro 1684
dne 1685
intro 1686
gen 1687
mp 1273 1672 1688
intro 1689
imp 1058 239
all 1691
imp 1266 1692
all 1693
imp 1134 239
all 1695
ind 1266
spec 1136 1 1292
mp 1134 1698 1292
subst 1353 1 51 1699 1355
spec 230 0 1292
subst 239 51 1 1700 1701
intro 1702
gen 1703
mp 1696 1697 1704
= 179 1512
imp 1706 89
all 1707
imp 1708 89
imp 1709 917
all 1710
all 1711
s 573
* 1713 5
s 1714
= 675 1715
imp 1716 89
all 1717
imp 1718 89
* 1 1715
+ 1720 122
= 17 1721
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
imp 1719 1726
imp 1727 89
imp 1728 89
imp 1712 1729
imp 1730 89
imp 1731 89
imp 893 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
= 5 298
imp 1741 89
imp 1347 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1740 1747
spec 1102 5 1292
spec 1748 1 1749
mp 1058 1750 1292
= 1 17
refl 5
law 1753
subst 1752 5 1093 1292 1754
= 226 293
imp 1756 89
all 1757
imp 1758 89
= 226 571
imp 1760 89
all 1761
imp 1762 89
= 226 578
imp 1764 89
all 1765
imp 1766 89
imp 239 1767
imp 1763 1768
spec 246 178 1292
spec 1769 1 1770
spec 230 17 1292
mp 1759 1771 1772
spec 1348 1 1292
mp 1092 1774 1292
mp 239 1773 1775
subst 239 1093 5 1755 1776
intro 1777
mp 1094 1292 1292
intro 1779
intro 1780
mp 1096 1292 1781
intro 1782
dne 1783
mp 1094 1778 1784
intro 1785
mp 1092 1292 1292
intro 1787
intro 1788
mp 1096 1292 1789
intro 1790
dne 1791
mp 1092 1786 1792
intro 1793
mp 1097 1794 1292
mp 235 1292 1795
intro 1796
gen 1797
mp 1099 1751 1798
intro 1799
dne 1800
intro 1801
gen 1802
intro 1803
gen 1804
mp 1694 1705 1805
mp 1267 1690 1806
intro 1807
= 8 374
imp 1809 89
all 1810
imp 1811 89
imp 1812 278
imp 239 1813
all 1814
imp 1815 734
imp 1429 1816
imp 1389 1817
imp 1374 1818
= 8 522
imp 1820 89
all 1821
imp 1822 89
imp 1823 278
imp 239 1824
all 1825
imp 1826 730
imp 1504 1827
imp 1463 1828
imp 1448 1829
all 1830
imp 1596 870
imp 797 1832
imp 1559 1833
all 1834
all 1835
imp 1636 870
imp 1615 1837
imp 1608 1838
all 1839
all 1840
all 1841
spec 877 137 1292
spec 1842 122 1843
spec 1836 17 1844
spec 1831 5 1845
spec 1819 1 1846
mp 778 1847 1292
mp 479 1848 1292
mp 835 1849 1292
spec 1255 1 1292
spec 1254 122 1851
mp 239 1852 1292
mp 373 1853 1292
spec 1540 5 1854
mp 1243 1855 1292
intro 1856
intro 1857
gen 1858
mp 869 1850 1859
intro 1860
intro 1861
intro 1862
intro 1863
gen 1864
gen 1865
gen 1866
gen 1867
gen 1868
mp 1264 1808 1869
intro 1870
imp 1347 89
all 1872
spec 1033 17 1292
= 848 17
imp 1875 89
all 1876
imp 1877 89
imp 730 852
imp 1878 1879
* 522 1
= 1881 17
imp 1882 89
all 1883
imp 1884 89
= 1881 5
imp 1886 89
all 1887
imp 1888 89
imp 730 1889
imp 1885 1890
all 1891
spec 738 122 1292
spec 1892 1 1893
spec 1880 5 1894
= 226 374
imp 1896 89
all 1897
imp 1898 89
imp 1539 852
imp 1899 1900
spec 1106 122 1292
spec 1901 1 1902
mp 369 1903 1292
mp 1347 1904 1292
mp 744 1895 1905
= 572 1514
imp 1907 89
all 1908
imp 1909 89
+ 1519 137
= 17 1911
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
imp 1910 1916
imp 1917 89
imp 1918 89
imp 1511 1919
imp 1920 89
imp 1921 89
imp 893 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1347 730
imp 1930 1931
= 179 1474
imp 1933 89
all 1934
imp 1935 89
imp 1936 917
all 1937
all 1938
s 700
* 1940 5
s 1941
= 572 1942
imp 1943 89
all 1944
imp 1945 89
* 1 1942
+ 1947 137
= 17 1948
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
imp 1946 1953
imp 1954 89
imp 1955 89
imp 1939 1956
imp 1957 89
imp 1958 89
imp 893 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 1540
all 1968
+ 374 1
= 1970 5
imp 1971 89
all 1972
imp 1973 89
= 179 1566
imp 1975 89
all 1976
imp 1977 89
imp 1978 917
all 1979
all 1980
s 939
* 1982 5
s 1983
= 572 1984
imp 1985 89
all 1986
imp 1987 89
* 1 1984
+ 1989 137
= 17 1990
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
imp 1988 1995
imp 1996 89
imp 1997 89
imp 1981 1998
imp 1999 89
imp 2000 89
imp 893 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 2009 1244
all 2010
all 2011
imp 1974 2012
spec 1249 122 1292
spec 2013 17 2014
mp 142 2015 1292
spec 1969 1 2016
spec 1932 5 2017
mp 1347 2018 1292
mp 1161 2019 1292
mp 278 1906 2020
mp 847 1292 2021
intro 2022
gen 2023
mp 1873 1874 2024
intro 2025
dne 2026
intro 2027
gen 2028
intro 2029
intro 2030
gen 2031
gen 2032
mp 1256 1871 2033
intro 2034
+ 939 374
= 179 2036
imp 2037 89
all 2038
imp 2039 89
imp 2040 917
all 2041
all 2042
+ 529 122
s 2044
* 2045 5
s 2046
= 572 2047
imp 2048 89
all 2049
imp 2050 89
* 1 2047
+ 2052 137
= 17 2053
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
imp 2051 2058
imp 2059 89
imp 2060 89
imp 2043 2061
imp 2062 89
imp 2063 89
imp 893 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
+ 1474 522
= 179 2073
imp 2074 89
all 2075
imp 2076 89
imp 2077 917
all 2078
all 2079
+ 700 137
s 2081
* 2082 5
s 2083
= 675 2084
imp 2085 89
all 2086
imp 2087 89
* 1 2084
+ 2089 122
= 17 2090
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
imp 2088 2095
imp 2096 89
imp 2097 89
imp 2080 2098
imp 2099 89
imp 2100 89
imp 893 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 744
+ 1566 522
= 179 2111
imp 2112 89
all 2113
imp 2114 89
imp 2115 917
all 2116
all 2117
+ 939 137
s 2119
* 2120 5
s 2121
= 675 2122
imp 2123 89
all 2124
imp 2125 89
* 1 2122
+ 2127 122
= 17 2128
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
imp 2126 2133
imp 2134 89
imp 2135 89
imp 2118 2136
imp 2137 89
imp 2138 89
imp 893 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2147 852
all 2148
+ 573 1
= 2150 1514
imp 2151 89
all 2152
imp 2153 89
+ 1519 374
= 17 2155
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 2154 2160
imp 2161 89
imp 2162 89
imp 1511 2163
imp 2164 89
imp 2165 89
imp 893 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
= 675 1942
imp 2175 89
all 2176
imp 2177 89
+ 1947 122
= 17 2179
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
imp 2178 2184
imp 2185 89
imp 2186 89
imp 1939 2187
imp 2188 89
imp 2189 89
imp 893 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
+ 1616 522
= 179 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 917
all 2204
all 2205
+ 1474 137
s 2207
* 2208 5
s 2209
= 675 2210
imp 2211 89
all 2212
imp 2213 89
* 1 2210
+ 2215 122
= 17 2216
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
imp 2214 2221
imp 2222 89
imp 2223 89
imp 2206 2224
imp 2225 89
imp 2226 89
imp 893 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2235 734
all 2236
all 2237
imp 2198 2238
spec 1208 137 1292
spec 2239 17 2240
mp 2174 2241 1292
spec 2149 1 2242
spec 2110 5 2243
imp 521 917
all 2245
all 2246
* 293 5
s 2248
= 2150 2249
imp 2250 89
all 2251
imp 2252 89
* 1 2249
+ 2254 374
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
imp 893 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
= 1 485
refl 138
law 2276
subst 2275 138 122 1292 2277
subst 2274 122 138 2278 1292
mp 2072 2244 2279
mp 252 1292 2280
intro 2281
gen 2282
mp 141 1292 2283
intro 2284
dne 2285
intro 2286
intro 2287
gen 2288
gen 2289
intro 2290
gen 2291
gen 2292
mp 1250 2035 2293
intro 2294
+ 700 989
= 179 2296
imp 2297 89
all 2298
imp 2299 89
imp 2300 917
all 2301
all 2302
+ 522 571
s 2304
* 2305 5
s 2306
= 675 2307
imp 2308 89
all 2309
imp 2310 89
* 1 2307
+ 2312 122
= 17 2313
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 2311 2318
imp 2319 89
imp 2320 89
imp 2303 2321
imp 2322 89
imp 2323 89
imp 893 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 734
all 2333
imp 1205 2334
all 2335
+ 529 0
= 179 2337
imp 2338 89
all 2339
imp 2340 89
imp 2341 917
all 2342
all 2343
+ 374 0
s 2345
* 2346 5
s 2347
= 675 2348
imp 2349 89
all 2350
imp 2351 89
* 1 2348
+ 2353 122
= 17 2354
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
imp 2352 2359
imp 2360 89
imp 2361 89
imp 2344 2362
imp 2363 89
imp 2364 89
imp 893 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 730
all 2374
ind 1205
imp 1673 734
spec 1109 5 1292
spec 2377 1 2378
= 2150 1218
imp 2380 89
all 2381
imp 2382 89
+ 1223 374
= 17 2384
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
imp 2383 2389
imp 2390 89
imp 2391 89
imp 1216 2392
imp 2393 89
imp 2394 89
imp 893 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 1347 1673
imp 2403 2404
imp 1539 114
imp 1930 2406
all 2407
spec 1165 17 1292
spec 2408 5 2409
spec 2405 1 2410
mp 1161 2411 1292
= 572 2249
imp 2413 89
all 2414
imp 2415 89
+ 2254 137
= 17 2417
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
imp 2416 2422
imp 2423 89
imp 2424 89
imp 2247 2425
imp 2426 89
imp 2427 89
imp 893 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
+ 17 0
add0 17
law 2438
subst 2436 2437 17 2439 1292
mp 1092 2412 2440
mp 114 2379 2441
intro 2442
gen 2443
mp 2375 2376 2444
+ 939 529
= 179 2446
imp 2447 89
all 2448
imp 2449 89
imp 2450 917
all 2451
all 2452
+ 529 374
s 2454
* 2455 5
s 2456
= 675 2457
imp 2458 89
all 2459
imp 2460 89
* 1 2457
+ 2462 122
= 17 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
imp 2461 2468
imp 2469 89
imp 2470 89
imp 2453 2471
imp 2472 89
imp 2473 89
imp 893 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
s 143
* 2483 1
= 5 2484
imp 2485 89
imp 2482 2486
imp 2487 89
imp 2488 89
all 2489
s 1167
= 179 2491
imp 2492 89
all 2493
imp 2494 89
imp 2495 917
all 2496
all 2497
s 1176
* 2499 5
s 2500
= 675 2501
imp 2502 89
all 2503
imp 2504 89
* 1 2501
+ 2506 122
= 17 2507
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
imp 2505 2512
imp 2513 89
imp 2514 89
imp 2498 2515
imp 2516 89
imp 2517 89
imp 893 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
s 2446
= 179 2527
imp 2528 89
all 2529
imp 2530 89
imp 2531 917
all 2532
all 2533
s 2455
* 2535 5
s 2536
= 675 2537
imp 2538 89
all 2539
imp 2540 89
* 1 2537
+ 2542 122
= 17 2543
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
imp 2541 2548
imp 2549 89
imp 2550 89
imp 2534 2551
imp 2552 89
imp 2553 89
imp 893 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
+ 1474 700
= 179 2563
imp 2564 89
all 2565
imp 2566 89
imp 2567 917
all 2568
all 2569
* 2491 5
s 2571
= 675 2572
imp 2573 89
all 2574
imp 2575 89
* 1 2572
+ 2577 122
= 17 2578
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
imp 2576 2583
imp 2584 89
imp 2585 89
imp 2570 2586
imp 2587 89
imp 2588 89
imp 893 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
+ 374 122
s 2598
* 2599 1
= 5 2600
imp 2601 89
imp 2597 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2562 2607
spec 1102 145 1292
spec 2608 1 2609
+ 122 6
s 145
+ 137 178
= 2613 1
+ 5 122
+ 51 2615
= 1 2483
= 2483 1
+ 2615 51
+ 17 137
+ 2620 51
= 2621 1
+ 51 122
+ 5 2623
+ 17 226
+ 51 25
= 2625 2626
+ 122 8
+ 5 123
= 2628 2629
all 2630
spec 34 5 1292
spec 2631 51 2632
spec 2627 122 2633
+ 122 51
+ 5 2635
+ 137 51
+ 17 2637
= 2638 25
+ 1 137
= 138 2640
spec 15 122 1292
spec 2641 51 2642
refl 2636
law 2644
subst 2639 2635 2623 2643 2645
+ 2620 1
+ 17 138
= 2647 2648
= 169 2628
all 2650
spec 23 5 1292
spec 2651 122 2652
spec 2649 51 2653
subst 2622 2636 2624 2646 2654
subst 2622 2624 2616 2634 2655
s 2615
= 1 2621
+ 2615 0
s 2659
+ 2620 0
s 2661
= 2662 203
add0 2615
law 2664
refl 2660
law 2666
subst 2663 2659 2615 2665 2667
addS 2615 0
law 2669
subst 2622 2660 2657 2668 2670
refl 2619
law 2672
subst 2658 2619 2657 2671 2673
= 2483 203
spec 2641 5 2642
refl 2612
law 2677
subst 2675 145 2615 2676 2678
subst 2618 2657 2619 2674 2679
subst 2618 2619 2616 2656 2680
subst 2617 2612 2616 2681 2678
+ 51 5
+ 122 2683
+ 51 17
+ 137 2685
= 2686 1
+ 51 145
+ 51 143
= 2689 226
refl 2688
law 2691
subst 2690 145 2615 2676 2692
+ 137 226
+ 51 138
= 2694 2695
+ 374 8
+ 5 1970
= 2697 2698
all 2699
spec 34 122 1292
spec 2700 51 2701
spec 2696 5 2702
subst 2687 2688 2616 2693 2703
= 2613 138
= 178 1
+ 5 51
= 25 42
spec 15 5 1292
spec 2708 51 2709
+ 17 51
= 1 2711
= 2711 1
+ 5 0
s 2714
s 2437
= 2716 203
add0 5
law 2718
refl 2715
law 2720
subst 2717 2714 5 2719 2721
addS 5 0
law 2723
subst 2713 2715 6 2722 2724
refl 2707
law 2726
subst 2712 2707 6 2725 2727
subst 2706 2707 2683 2710 2728
refl 2611
law 2730
subst 2705 6 2683 2729 2731
subst 2614 2684 2616 2704 2732
subst 2614 2616 2612 2682 2733
subst 2436 2611 2612 2734 1292
mp 2526 2610 2735
subst 1752 5 2484 1292 1754
* 1 2483
* 5 2599
= 2739 1
* 1 17
* 1 137
+ 2741 2742
+ 1 2743
* 2599 5
= 1 2745
= 2745 1
+ 51 2620
* 2748 1
+ 122 374
+ 51 2750
* 2751 5
= 2752 1
* 2620 1
+ 55 2754
* 2750 5
+ 879 2756
= 2757 1
+ 1 2754
+ 5 2756
= 2760 8
= 2756 1
+ 70 740
* 374 5
+ 158 2764
= 2765 1
+ 2741 740
* 5 122
+ 2768 2764
+ 2768 1
= 2769 2770
* 1 374
= 848 2772
spec 66 137 1292
spec 2773 1 2774
refl 2767
law 2776
subst 2771 740 2742 2775 2777
+ 1 2764
= 2765 2779
* 1 122
= 248 2781
spec 66 17 1292
spec 2782 1 2783
refl 2763
law 2785
subst 2780 70 2741 2784 2786
subst 2766 2767 2743 2778 2787
* 2750 1
+ 248 848
= 2789 2790
+ 137 5
* 2792 1
+ 740 59
= 2793 2794
all 2795
spec 80 17 1292
spec 2796 137 2797
spec 2791 1 2798
subst 2762 2763 2743 2788 2799
refl 2759
law 2801
subst 2761 2754 2743 2800 2802
+ 1 2756
= 2757 2804
spec 56 1 1292
refl 2755
law 2807
subst 2805 55 1 2806 2808
subst 2758 2759 2744 2803 2809
* 2751 1
+ 55 2789
= 2811 2812
* 2683 1
+ 55 59
= 2814 2815
all 2816
spec 80 51 1292
spec 2817 2620 2818
spec 2813 1 2819
subst 2753 2755 2744 2810 2820
= 2745 64
= 2599 1
+ 2750 51
= 2824 1
+ 51 137
+ 17 2826
+ 122 226
+ 51 123
= 2828 2829
+ 137 8
+ 5 138
= 2831 2832
all 2833
spec 34 17 1292
spec 2834 51 2835
spec 2830 137 2836
+ 374 51
+ 122 2838
= 2839 123
+ 1 374
= 1970 2841
spec 15 137 1292
spec 2842 51 2843
refl 2638
law 2845
subst 2840 2637 2826 2844 2846
+ 2750 1
+ 122 1970
= 2848 2849
+ 2792 1
= 2851 2831
all 2852
spec 23 17 1292
spec 2853 137 2854
spec 2850 51 2855
subst 2825 2638 2827 2847 2856
subst 2825 2827 2748 2837 2857
s 2620
= 1 2824
+ 2750 0
s 2861
= 2862 203
add0 2620
law 2864
refl 2662
law 2866
subst 2863 2661 2620 2865 2867
addS 2620 0
law 2869
subst 2825 2662 2859 2868 2870
refl 2621
law 2872
subst 2860 2621 2859 2871 2873
= 2599 203
spec 2842 17 2843
refl 2483
law 2877
subst 2875 143 2620 2876 2878
subst 2823 2859 2621 2874 2879
subst 2823 2621 2748 2858 2880
refl 2484
law 2882
subst 2822 2483 2748 2881 2883
subst 2747 2749 2744 2821 2884
subst 2746 2484 2744 2885 2883
* 1 2748
* 5 2751
= 2888 1
* 1 2620
+ 52 2890
* 5 51
* 5 2750
+ 2892 2893
= 2894 1
+ 1 2890
+ 5 2893
= 2897 8
* 5 123
+ 2768 59
= 2899 2900
spec 74 1 1292
spec 73 17 2902
spec 2901 137 2903
refl 2896
law 2905
subst 2898 2890 2743 2904 2906
+ 1 2893
= 2894 2908
spec 53 1 1292
refl 2891
law 2911
subst 2909 52 1 2910 2912
subst 2895 2896 2744 2907 2913
* 5 226
+ 2892 59
= 2915 2916
spec 73 51 2902
spec 2917 2620 2918
subst 2889 2891 2744 2914 2919
= 2739 59
refl 2738
law 2922
subst 2921 2483 2748 2881 2923
subst 2740 2887 2744 2920 2924
subst 2740 2744 2484 2886 2925
= 848 69
imp 2927 89
all 2928
imp 2929 89
imp 1878 2930
= 1881 69
imp 2932 89
all 2933
imp 2934 89
imp 1885 2935
all 2936
spec 259 122 1292
spec 2937 1 2938
spec 2931 2483 2939
imp 2597 852
spec 2941 1 1292
mp 2482 2942 1292
mp 744 2940 2943
subst 852 2738 2484 2926 2944
subst 852 2484 5 2737 2945
intro 2946
mp 2485 1292 1292
intro 2948
intro 2949
mp 2487 1292 2950
intro 2951
dne 2952
mp 2485 2947 2953
intro 2954
mp 2482 1292 1292
intro 2956
intro 2957
mp 2487 1292 2958
intro 2959
dne 2960
mp 2482 2955 2961
intro 2962
mp 2488 2963 1292
mp 847 1292 2964
intro 2965
gen 2966
mp 2490 2736 2967
intro 2968
dne 2969
intro 2970
gen 2971
intro 2972
gen 2973
mp 2336 2445 2974
intro 2975
gen 2976
gen 2977
mp 1209 2295 2978
intro 2979
= 572 1715
imp 2981 89
all 2982
imp 2983 89
+ 1720 137
= 17 2985
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
imp 2984 2990
imp 2991 89
imp 2992 89
imp 1712 2993
imp 2994 89
imp 2995 89
imp 893 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 1740 114
imp 3004 3005
all 3006
all 3007
imp 1165 3008
all 3009
= 572 880
imp 3011 89
all 3012
imp 3013 89
+ 885 137
= 17 3015
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
imp 3014 3020
imp 3021 89
imp 3022 89
imp 920 3023
imp 3024 89
imp 3025 89
imp 893 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 1134 114
imp 3034 3035
all 3036
all 3037
ind 1165
spec 1136 5 1292
mp 3034 3040 1292
subst 1673 51 1 1700 3041
intro 3042
intro 3043
gen 3044
gen 3045
mp 3038 3039 3046
= 17 298
imp 3048 89
imp 1347 3049
imp 3050 89
imp 3051 89
all 3052
= 179 1940
imp 3054 89
all 3055
imp 3056 89
imp 3057 917
all 3058
all 3059
s 989
* 3061 5
s 3062
= 675 3063
imp 3064 89
all 3065
imp 3066 89
* 1 3063
+ 3068 122
= 17 3069
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
imp 3067 3074
imp 3075 89
imp 3076 89
imp 3060 3077
imp 3078 89
imp 3079 89
imp 893 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
= 5 581
imp 3089 89
imp 1539 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 3088 3095
spec 1102 17 1292
spec 3096 5 3097
mp 3004 3098 1292
= 17 581
imp 3100 89
imp 1539 3101
imp 3102 89
imp 3103 89
all 3104
= 572 3063
imp 3106 89
all 3107
imp 3108 89
+ 3068 137
= 17 3110
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 3109 3115
imp 3116 89
imp 3117 89
imp 3060 3118
imp 3119 89
imp 3120 89
imp 893 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
= 179 1982
imp 3130 89
all 3131
imp 3132 89
imp 3133 917
all 3134
all 3135
s 1512
* 3137 5
s 3138
= 675 3139
imp 3140 89
all 3141
imp 3142 89
* 1 3139
+ 3144 122
= 17 3145
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
imp 3143 3150
imp 3151 89
imp 3152 89
imp 3136 3153
imp 3154 89
imp 3155 89
imp 893 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
* 573 1
= 5 3165
imp 3166 89
imp 2198 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3164 3172
spec 1102 122 1292
spec 3173 5 3174
mp 3129 3175 1292
= 122 17
= 137 1
* 573 17
= 3179 1
= 1 122
mp 3100 1292 1292
intro 3182
intro 3183
mp 3102 1292 3184
intro 3185
dne 3186
refl 17
law 3188
subst 3181 17 581 3187 3189
= 3179 3165
= 2150 1942
imp 3192 89
all 3193
imp 3194 89
+ 1947 374
= 17 3196
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
imp 3195 3201
imp 3202 89
imp 3203 89
imp 1939 3204
imp 3205 89
imp 3206 89
imp 893 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 2198 1673
imp 3215 3216
= 675 1984
imp 3218 89
all 3219
imp 3220 89
+ 1989 122
= 17 3222
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
imp 3221 3227
imp 3228 89
imp 3229 89
imp 1981 3230
imp 3231 89
imp 3232 89
imp 893 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3241 114
imp 2009 3242
all 3243
spec 3244 5 1292
spec 3217 1 3245
= 122 578
imp 3247 89
imp 1930 3248
mp 1930 1292 1292
intro 3250
intro 3251
mp 3249 1292 3252
intro 3253
dne 3254
mp 1930 3246 3255
mp 1539 1292 1292
intro 3257
intro 3258
mp 3102 1292 3259
intro 3260
dne 3261
mp 1539 3256 3262
refl 578
law 3264
subst 3191 5 1 3263 3265
subst 3180 581 17 3190 3266
mp 3247 1292 1292
intro 3268
intro 3269
mp 3249 1292 3270
intro 3271
dne 3272
subst 3178 578 17 3267 3273
mp 3177 1292 3274
intro 3275
gen 3276
mp 3105 3176 3277
intro 3278
dne 3279
mp 37 1292 3280
intro 3281
gen 3282
mp 3053 3099 3283
intro 3284
dne 3285
intro 3286
intro 3287
gen 3288
gen 3289
intro 3290
gen 3291
mp 3010 3047 3292
mp 1166 2980 3293
intro 3294
= 5 51
= 17 51
* 51 17
s 3298
= 572 3299
imp 3300 89
all 3301
imp 3302 89
* 1 3299
+ 3304 137
= 122 3305
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
imp 3303 3310
imp 3311 89
= 7 3299
imp 3313 89
all 3314
imp 3315 89
+ 3304 5
= 122 3317
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
imp 3316 3322
imp 3323 89
= 122 1
imp 3324 3325
imp 3312 3326
* 51 122
s 3328
= 179 3329
imp 3330 89
all 3331
imp 3332 89
* 1 3329
+ 3334 17
= 137 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 3333 3340
imp 3341 89
= 7 3329
imp 3343 89
all 3344
imp 3345 89
+ 3334 5
= 137 3347
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
imp 3346 3352
imp 3353 89
imp 3354 114
imp 3342 3355
all 3356
= 522 472
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
imp 470 3362
imp 3363 89
= 522 627
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
imp 626 3369
imp 3370 89
imp 3371 114
imp 3364 3372
all 3373
all 3374
all 3375
spec 640 5 1292
spec 3376 1 3377
spec 638 0 3378
spec 3357 17 3379
spec 3327 51 3380
mp 1122 3381 1292
mp 893 3382 1292
intro 3383
mp 1122 1292 1292
intro 3385
intro 3386
mp 1124 1292 3387
intro 3388
dne 3389
mp 1122 3384 3390
intro 3391
mp 920 1292 1292
intro 3393
intro 3394
mp 1124 1292 3395
intro 3396
dne 3397
mp 920 3392 3398
intro 3399
mp 1125 1292 1292
intro 3401
intro 3402
mp 1127 1292 3403
intro 3404
dne 3405
mp 1125 3400 3406
intro 3407
mp 893 1292 1292
intro 3409
intro 3410
mp 1127 1292 3411
intro 3412
dne 3413
mp 893 3408 3414
intro 3415
mp 1128 3416 1292
mp 3297 1292 3417
intro 3418
gen 3419
mp 1130 1292 3420
intro 3421
dne 3422
mp 3296 1292 3423
intro 3424
gen 3425
mp 1133 1292 3426
intro 3427
dne 3428
intro 3429
gen 3430
mp 1137 3295 3431
intro 3432
spec 92 5 1292
subst 734 5 1 1292 3434
intro 3435
gen 3436
gen 3437
mp 1110 3433 3438
intro 3439
= 17 203
imp 3441 89
all 3442
spec 347 5 1292
mp 235 3444 1292
= 17 58
imp 3446 89
imp 988 3447
imp 3448 89
imp 3449 89
all 3450
= 179 573
imp 3452 89
all 3453
imp 3454 89
imp 3455 917
all 3456
all 3457
* 798 5
s 3459
= 572 3460
imp 3461 89
all 3462
imp 3463 89
* 1 3460
+ 3465 137
= 17 3466
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
imp 3464 3471
imp 3472 89
imp 3473 89
imp 3458 3474
imp 3475 89
imp 3476 89
imp 893 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
spec 1102 1 1292
spec 1101 5 3486
subst 2274 17 203 1292 1292
mp 3485 3487 3488
= 740 122
imp 3490 89
all 3491
imp 3492 89
spec 3491 1 1292
* 137 5
= 3495 1
subst 3181 17 58 1292 3189
= 3495 64
refl 248
law 3499
subst 3498 122 6 1292 3500
subst 3496 58 17 3497 3501
mp 249 3494 3502
intro 3503
intro 3504
mp 3446 1292 1292
intro 3506
intro 3507
mp 3448 1292 3508
intro 3509
dne 3510
mp 3446 3505 3511
intro 3512
mp 988 1292 1292
intro 3514
intro 3515
mp 3448 1292 3516
intro 3517
dne 3518
mp 988 3513 3519
intro 3520
mp 3449 3521 1292
mp 3493 1292 3522
intro 3523
gen 3524
mp 3451 3489 3525
intro 3526
dne 3527
mp 252 1292 3528
intro 3529
gen 3530
mp 3443 3445 3531
intro 3532
dne 3533
intro 3534
intro 3535
gen 3536
gen 3537
mp 1107 3440 3538
intro 3539
imp 3053 89
= 122 581
imp 3542 89
imp 1539 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
s 3179
= 7 3549
imp 3550 89
all 3551
imp 3552 89
* 1 3549
+ 3554 5
= 122 3555
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
imp 3553 3560
imp 3561 89
imp 3562 89
all 3563
= 374 328
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
imp 317 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
all 3574
spec 345 5 1292
spec 3575 1 3576
spec 343 122 3577
= 137 3165
imp 3579 89
imp 2198 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
spec 3583 1 1292
= 137 886
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
imp 884 3591
imp 3592 89
= 522 328
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
imp 317 3598
imp 3599 89
= 522 909
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
imp 907 3605
imp 3606 89
imp 3600 3607
imp 1213 3608
all 3609
all 3610
= 179 1218
imp 3612 89
all 3613
imp 3614 89
+ 1223 17
= 137 3616
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
imp 3615 3621
imp 3622 89
imp 3623 89
imp 3611 3624
imp 3625 89
imp 3626 89
imp 3593 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
spec 1537 17 1292
= 763 3299
imp 3634 89
all 3635
imp 3636 89
+ 3304 51
= 122 3638
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 3637 3643
imp 3644 89
* 901 137
s 3646
= 900 3647
imp 3648 89
all 3649
imp 3650 89
* 1 3647
+ 3652 898
= 374 3653
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
imp 3651 3658
imp 3659 89
imp 963 3660
imp 1062 3661
all 3662
all 3663
imp 3664 3563
imp 3665 89
imp 3666 89
imp 3645 3667
imp 3668 89
spec 3630 5 1292
mp 3645 1292 1292
= 675 1940
imp 3672 89
all 3673
imp 3674 89
= 7 394
imp 3676 89
all 3677
imp 3678 89
* 1 394
+ 3680 5
= 522 3681
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 3679 3686
imp 3687 89
+ 2249 1
* 798 374
s 3690
= 3689 3691
imp 3692 89
all 3693
imp 3694 89
* 1 3691
+ 3696 2248
= 522 3697
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
imp 3695 3702
imp 3703 89
imp 3688 3704
imp 3675 3705
* 901 522
s 3707
= 900 3708
imp 3709 89
all 3710
imp 3711 89
* 1 3708
+ 3713 898
= 529 3714
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
imp 3712 3719
imp 3720 89
imp 538 3721
imp 3133 3722
all 3723
spec 3724 5 1292
spec 3706 1 3725
+ 529 1
= 3727 1512
imp 3728 89
all 3729
imp 3730 89
+ 700 1
= 3732 5
imp 3733 89
all 3734
imp 3735 89
= 675 5
imp 3737 89
all 3738
imp 3739 89
imp 3736 3740
imp 1467 3741
= 572 17
imp 3743 89
all 3744
imp 3745 89
= 572 5
imp 3747 89
all 3748
imp 3749 89
imp 118 3750
imp 3746 3751
all 3752
spec 135 6 1292
spec 3753 522 3754
spec 3742 989 3755
mp 1062 3756 1292
spec 112 522 1292
mp 3731 3757 3758
mp 1709 3726 3759
mp 963 3760 1292
intro 3761
intro 3762
gen 3763
gen 3764
mp 3664 1292 3765
mp 3562 3766 1292
intro 3767
mp 3666 3671 3768
intro 3769
mp 3669 3670 3770
intro 3771
mp 3632 3633 3772
intro 3773
mp 1539 1292 3774
+ 1067 1
* 1713 17
s 3777
= 3776 3778
imp 3779 89
all 3780
imp 3781 89
* 1 3778
+ 3783 1066
= 122 3784
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
imp 3782 3789
imp 3790 89
= 572 3778
imp 3792 89
all 3793
imp 3794 89
+ 3783 137
= 122 3796
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
imp 3795 3801
imp 3802 89
* 3061 122
s 3804
= 2150 3805
imp 3806 89
all 3807
imp 3808 89
* 1 3805
+ 3810 374
= 137 3811
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
imp 3809 3816
imp 3817 89
= 7 3805
imp 3819 89
all 3820
imp 3821 89
+ 3810 5
= 137 3823
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 3822 3828
imp 3829 89
imp 3830 3178
imp 3818 3831
* 3137 137
s 3833
= 179 3834
imp 3835 89
all 3836
imp 3837 89
* 1 3834
+ 3839 17
= 374 3840
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
imp 3838 3845
imp 3846 89
= 7 3834
imp 3848 89
all 3849
imp 3850 89
+ 3839 5
= 374 3852
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
imp 3851 3857
imp 3858 89
imp 3859 114
imp 3847 3860
all 3861
= 179 394
imp 3863 89
all 3864
imp 3865 89
+ 3680 17
= 522 3867
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
imp 3866 3872
imp 3873 89
imp 3688 114
imp 3874 3875
all 3876
all 3877
= 529 472
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
imp 470 3883
imp 3884 89
= 529 627
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
imp 626 3890
imp 3891 89
imp 3892 114
imp 3885 3893
all 3894
all 3895
all 3896
spec 640 17 1292
spec 3897 5 3898
spec 3878 571 3899
spec 3862 122 3900
spec 3832 581 3901
mp 3803 3902 1292
= 2150 573
imp 3904 89
all 3905
imp 3906 89
+ 989 1
= 3908 989
imp 3909 89
all 3910
imp 3911 89
* 989 122
s 3913
= 7 3914
imp 3915 89
all 3916
imp 3917 89
* 1 3914
+ 3919 5
= 137 3920
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
imp 3918 3925
imp 3926 89
+ 1218 1
= 3928 3805
imp 3929 89
all 3930
imp 3931 89
+ 3810 1217
= 137 3933
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
imp 3932 3938
imp 3939 89
imp 3927 3940
imp 3912 3941
imp 1709 3661
all 3943
spec 3944 137 1292
spec 3942 1 3945
spec 102 571 1292
mp 3907 3946 3947
mp 3562 3948 1292
mp 3791 3903 3949
mp 3542 3775 3950
intro 3951
mp 3545 3586 3952
intro 3953
mp 3585 1292 3954
intro 3955
gen 3956
mp 3564 3578 3957
intro 3958
dne 3959
intro 3960
mp 1046 1292 1292
intro 3962
intro 3963
mp 1048 1292 3964
intro 3965
dne 3966
mp 1046 3961 3967
intro 3968
mp 996 1292 1292
intro 3970
intro 3971
mp 1048 1292 3972
intro 3973
dne 3974
mp 996 3969 3975
intro 3976
mp 1049 1292 1292
intro 3978
intro 3979
mp 1051 1292 3980
intro 3981
dne 3982
mp 1049 3977 3983
intro 3984
mp 1051 1292 3411
intro 3986
dne 3987
mp 893 3985 3988
intro 3989
mp 1052 3990 1292
mp 3548 1292 3991
intro 3992
gen 3993
mp 1054 1292 3994
intro 3995
dne 3996
mp 3541 1292 3997
intro 3998
gen 3999
mp 1057 1292 4000
intro 4001
dne 4002
intro 4003
gen 4004
gen 4005
mp 1103 3540 4006
intro 4007
imp 1058 89
all 4009
imp 4010 89
imp 1033 4011
all 4012
imp 1134 89
all 4014
imp 4015 89
ind 1033
spec 4014 51 1292
mp 932 4018 1292
intro 4019
mp 4016 4017 4020
imp 1740 89
all 4022
imp 4023 89
spec 4022 58 1292
* 573 122
s 4026
+ 4027 1
= 4028 1715
imp 4029 89
all 4030
imp 4031 89
+ 1720 4026
= 17 4033
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 4032 4038
imp 4039 89
imp 4040 89
imp 1712 4041
imp 4042 89
imp 4043 89
imp 893 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 1092 4052
spec 1029 5 1292
spec 4053 1 4054
mp 988 4055 1292
mp 1027 4025 4056
intro 4057
mp 4024 1292 4058
intro 4059
gen 4060
mp 1032 1292 4061
intro 4062
dne 4063
intro 4064
gen 4065
mp 4013 4021 4066
mp 1034 4008 4067
intro 4068
* 573 137
s 4070
+ 4071 1
= 4072 1715
imp 4073 89
all 4074
imp 4075 89
+ 1720 4070
= 17 4077
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
imp 4076 4082
imp 4083 89
imp 4084 89
imp 1712 4085
imp 4086 89
imp 4087 89
imp 893 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
* 989 374
s 4097
+ 4098 1
= 4099 3063
imp 4100 89
all 4101
imp 4102 89
+ 3068 4097
= 17 4104
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
imp 4103 4109
imp 4110 89
imp 4111 89
imp 3060 4112
imp 4113 89
imp 4114 89
imp 893 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
= 7 391
imp 4124 89
all 4125
imp 4126 89
* 1 391
+ 4128 5
= 522 4129
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
imp 4127 4134
imp 4135 89
imp 4136 335
imp 3057 4137
all 4138
all 4139
imp 4140 89
imp 4111 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
all 4147
imp 538 335
imp 3133 4149
all 4150
all 4151
imp 4152 89
imp 3152 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
* 293 17
= 939 702
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 699 4167
imp 4168 89
imp 4169 335
imp 693 4170
all 4171
all 4172
imp 4173 89
imp 689 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
all 4182
all 4183
spec 725 5 1292
spec 4184 1 4185
spec 723 293 4186
spec 4161 4162 4187
* 1512 522
s 4189
+ 4190 1
= 4191 3139
imp 4192 89
all 4193
imp 4194 89
+ 3144 4189
= 17 4196
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
imp 4195 4201
imp 4202 89
imp 4203 89
imp 3136 4204
imp 4205 89
imp 4206 89
imp 893 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
s 1474
= 179 4216
imp 4217 89
all 4218
imp 4219 89
imp 4220 917
all 4221
all 4222
* 1940 529
s 4224
+ 4225 1
s 1940
* 4227 5
s 4228
= 4226 4229
imp 4230 89
all 4231
imp 4232 89
* 1 4229
+ 4234 4224
= 17 4235
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
imp 4233 4240
imp 4241 89
imp 4242 89
imp 4223 4243
imp 4244 89
imp 4245 89
imp 893 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
all 4252
imp 4253 89
= 122 886
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
imp 884 4259
imp 4260 89
= 374 909
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
imp 907 4266
imp 4267 89
imp 3571 4268
imp 3133 4269
all 4270
all 4271
= 122 4196
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
imp 4195 4277
imp 4278 89
imp 4279 89
imp 4272 4280
imp 4281 89
imp 4282 89
imp 4261 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
spec 4252 5 1292
spec 4286 1 1292
= 763 3329
imp 4291 89
all 4292
imp 4293 89
+ 3334 51
= 137 4295
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
imp 4294 4300
imp 4301 89
= 226 989
imp 4303 89
all 4304
imp 4305 89
= 226 1512
imp 4307 89
all 4308
imp 4309 89
= 7 765
imp 4311 89
all 4312
imp 4313 89
+ 770 5
= 374 4315
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
imp 4314 4320
imp 4321 89
imp 4322 3324
imp 4310 4323
spec 4139 0 1292
spec 4324 51 4325
spec 230 374 1292
mp 4306 4326 4327
mp 4302 4328 1292
mp 893 1292 4329
= 5 529
imp 4331 89
* 901 374
s 4333
= 900 4334
imp 4335 89
all 4336
imp 4337 89
* 1 4334
+ 4339 898
= 522 4340
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
imp 4338 4345
imp 4346 89
+ 901 1
= 4348 1940
imp 4349 89
all 4350
imp 4351 89
+ 798 1
= 4353 1982
imp 4354 89
all 4355
imp 4356 89
* 798 522
s 4358
= 7 4359
imp 4360 89
all 4361
imp 4362 89
* 1 4359
+ 4364 5
= 529 4365
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
imp 4363 4370
imp 4371 89
* 798 137
s 4373
= 7 4374
imp 4375 89
all 4376
imp 4377 89
* 1 4374
+ 4379 5
= 374 4380
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
imp 4378 4385
imp 4386 89
imp 4372 4387
imp 4357 4388
imp 709 4136
imp 4220 4390
all 4391
spec 4392 6 1292
spec 4389 58 4393
= 4353 6
imp 4395 89
all 4396
imp 4397 89
imp 3740 4398
spec 185 6 1292
spec 4399 529 4400
mp 1213 4401 1292
mp 4352 4394 4402
= 675 939
imp 4404 89
all 4405
imp 4406 89
* 293 522
s 4408
= 7 4409
imp 4410 89
all 4411
imp 4412 89
* 1 4409
+ 4414 5
= 529 4415
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
imp 4413 4420
imp 4421 89
= 3689 4359
imp 4423 89
all 4424
imp 4425 89
+ 4364 2248
= 529 4427
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 4426 4432
imp 4433 89
imp 4422 4434
imp 4407 4435
* 901 529
s 4437
= 900 4438
imp 4439 89
all 4440
imp 4441 89
* 1 4438
+ 4443 898
= 700 4444
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
imp 4442 4449
imp 4450 89
imp 709 4451
imp 1936 4452
all 4453
spec 4454 5 1292
spec 4436 1 4455
mp 1213 4456 1292
all 4392
s 1566
= 179 4459
imp 4460 89
all 4461
imp 4462 89
imp 4463 949
all 4464
all 4465
= 675 1982
imp 4467 89
all 4468
imp 4469 89
imp 634 4422
imp 4470 4471
imp 4466 4472
s 1616
= 179 4474
imp 4475 89
all 4476
imp 4477 89
* 178 939
s 4479
= 7 4480
imp 4481 89
all 4482
imp 4483 89
* 1 4480
+ 4485 5
= 1474 4486
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
imp 4484 4491
imp 4492 89
imp 4493 709
imp 4478 4494
all 4495
all 4496
imp 4136 709
imp 4220 4498
imp 4497 4499
all 4500
* 178 1474
s 4502
= 7 4503
imp 4504 89
all 4505
imp 4506 89
* 1 4503
+ 4508 5
= 1566 4509
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
imp 4507 4514
imp 4515 89
imp 4516 948
imp 521 4517
all 4518
all 4519
imp 538 948
imp 956 4521
imp 4520 4522
all 4523
all 4524
* 178 1566
s 4526
= 7 4527
imp 4528 89
all 4529
imp 4530 89
* 1 4527
+ 4532 5
= 1616 4533
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
imp 4531 4538
imp 4539 89
= 1474 531
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
imp 528 4545
imp 4546 89
imp 4540 4547
imp 521 4548
all 4549
all 4550
= 700 653
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
imp 651 4556
imp 4557 89
imp 4558 4493
imp 956 4559
imp 4551 4560
all 4561
all 4562
all 4563
* 178 1616
s 4565
= 7 4566
imp 4567 89
all 4568
imp 4569 89
v n13
* 1 4566
+ 4572 5
= 4571 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 4570 4578
imp 4579 89
imp 4580 538
imp 521 4581
all 4582
all 4583
imp 963 4516
imp 956 4585
imp 4584 4586
all 4587
all 4588
all 4589
all 4590
v n14
= 4592 941
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
imp 938 4597
imp 4598 89
imp 4599 538
imp 521 4600
all 4601
all 4602
= 1616 531
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
imp 528 4608
imp 4609 89
imp 963 4610
imp 956 4611
imp 4603 4612
all 4613
all 4614
all 4615
all 4616
all 4617
spec 972 374 1292
spec 4618 137 4619
spec 4591 122 4620
spec 4564 17 4621
spec 4525 1512 4622
spec 4501 5 4623
spec 4473 1 4624
mp 4458 4625 1292
mp 3057 4626 1292
mp 335 4627 1292
mp 4136 4457 4628
mp 4347 4403 4629
intro 4630
= 25 700
imp 4632 89
all 4633
imp 4634 89
imp 1673 89
imp 4636 3740
imp 131 4637
spec 220 5 1292
spec 4638 529 4639
= 675 6
imp 4641 89
all 4642
imp 4643 89
imp 4644 131
spec 262 5 1292
spec 4645 529 4646
mp 3057 4647 1292
mp 4635 4640 4648
mp 4332 4649 1292
mp 1213 4631 4650
mp 916 1292 4651
intro 4652
* 6 17
s 4654
+ 4655 1
s 6
* 4657 137
s 4658
= 4656 4659
imp 4660 89
all 4661
imp 4662 89
* 1 4659
+ 4664 4654
= 374 4665
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
imp 4663 4670
imp 4671 89
subst 1752 5 529 1292 1754
+ 1984 1
s 1982
* 4675 137
s 4676
= 4674 4677
imp 4678 89
all 4679
imp 4680 89
* 1 4677
+ 4682 1983
= 374 4683
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
imp 4681 4688
imp 4689 89
* 1940 122
s 4691
= 7 4692
imp 4693 89
all 4694
imp 4695 89
* 1 4692
+ 4697 5
= 137 4698
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
imp 4696 4703
imp 4704 89
+ 1512 1
= 4706 4692
imp 4707 89
all 4708
imp 4709 89
+ 4697 529
= 137 4711
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
imp 4710 4716
imp 4717 89
+ 1940 1
* 1982 137
s 4720
= 4719 4721
imp 4722 89
all 4723
imp 4724 89
* 1 4721
+ 4726 700
= 374 4727
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
imp 4725 4732
imp 4733 89
= 7 4721
imp 4735 89
all 4736
imp 4737 89
+ 4726 5
= 374 4739
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
imp 4738 4744
imp 4745 89
= 529 1
imp 4746 4747
imp 4734 4748
* 4216 374
s 4750
= 179 4751
imp 4752 89
all 4753
imp 4754 89
* 1 4751
+ 4756 17
= 522 4757
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
imp 4755 4762
imp 4763 89
= 7 4751
imp 4765 89
all 4766
imp 4767 89
+ 4756 5
= 522 4769
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
imp 4768 4774
imp 4775 89
imp 4776 114
imp 4764 4777
all 4778
= 179 4409
imp 4780 89
all 4781
imp 4782 89
+ 4414 17
= 529 4784
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
imp 4783 4789
imp 4790 89
imp 4422 114
imp 4791 4792
all 4793
all 4794
= 700 472
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 470 4800
imp 4801 89
= 700 627
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
imp 626 4807
imp 4808 89
imp 4809 114
imp 4802 4810
all 4811
all 4812
all 4813
spec 640 122 1292
spec 4814 17 4815
spec 4795 529 4816
spec 4779 522 4817
spec 4749 1 4818
* 1940 374
s 4820
= 4706 4821
imp 4822 89
all 4823
imp 4824 89
* 1 4821
+ 4826 529
= 522 4827
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
imp 4825 4832
imp 4833 89
= 4719 1940
imp 4835 89
all 4836
imp 4837 89
+ 1982 1
= 4839 1982
imp 4840 89
all 4841
imp 4842 89
* 1982 522
s 4844
= 7 4845
imp 4846 89
all 4847
imp 4848 89
* 1 4845
+ 4850 5
= 529 4851
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
imp 4849 4856
imp 4857 89
imp 4858 4746
imp 4843 4859
spec 4392 529 1292
spec 4860 522 4861
spec 102 1512 1292
mp 4838 4862 4863
mp 4834 4864 1292
mp 4718 4819 4865
= 179 435
imp 4867 89
all 4868
imp 4869 89
* 1 435
+ 4871 17
= 374 4872
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 4870 4877
imp 4878 89
subst 4879 5 529 1292 1292
mp 4705 4866 4880
subst 4690 522 1 4881 1292
subst 4672 529 5 4673 4882
mp 916 1292 4883
intro 4884
mp 4332 4653 4885
intro 4886
dne 4887
intro 4888
intro 4889
gen 4890
gen 4891
mp 3060 1292 4892
mp 4111 4893 1292
intro 4894
mp 4114 4330 4895
intro 4896
mp 4117 4290 4897
intro 4898
mp 4288 4289 4899
intro 4900
intro 4901
mp 4140 1292 1292
intro 4903
intro 4904
mp 4142 1292 4905
intro 4906
dne 4907
mp 4140 4902 4908
intro 4909
mp 4111 1292 1292
intro 4911
intro 4912
mp 4142 1292 4913
intro 4914
dne 4915
mp 4111 4910 4916
intro 4917
mp 4143 4918 1292
mp 4254 1292 4919
intro 4920
gen 4921
mp 4145 1292 4922
intro 4923
dne 4924
mp 4215 1292 4925
intro 4926
gen 4927
mp 4148 4188 4928
intro 4929
dne 4930
intro 4931
mp 689 1292 1292
intro 4933
intro 4934
mp 978 1292 4935
intro 4936
dne 4937
mp 689 4932 4938
intro 4939
mp 976 1292 1292
intro 4941
intro 4942
mp 978 1292 4943
intro 4944
dne 4945
mp 976 4940 4946
intro 4947
mp 979 1292 1292
intro 4949
intro 4950
mp 981 1292 4951
intro 4952
dne 4953
mp 979 4948 4954
intro 4955
mp 981 1292 3411
intro 4957
dne 4958
mp 893 4956 4959
intro 4960
mp 982 4961 1292
mp 4123 1292 4962
intro 4963
gen 4964
mp 984 1292 4965
intro 4966
dne 4967
mp 4096 1292 4968
intro 4969
gen 4970
mp 987 1292 4971
intro 4972
dne 4973
intro 4974
gen 4975
gen 4976
mp 1030 4069 4977
intro 4978
= 7 784
imp 4980 89
all 4981
imp 4982 89
+ 789 5
= 700 4984
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
imp 4983 4989
imp 4990 89
imp 4991 89
all 4992
imp 948 89
all 4994
imp 4995 89
= 1474 328
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
imp 317 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
all 5006
spec 345 522 1292
spec 5007 374 5008
spec 4996 5 5009
* 571 700
s 5011
= 7 5012
imp 5013 89
all 5014
imp 5015 89
* 1 5012
+ 5017 5
= 939 5018
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 5016 5023
imp 5024 89
* 571 522
s 5026
= 179 5027
imp 5028 89
all 5029
imp 5030 89
* 1 5027
+ 5032 17
= 529 5033
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
imp 5031 5038
imp 5039 89
= 7 5027
imp 5041 89
all 5042
imp 5043 89
+ 5032 5
= 529 5045
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
imp 5044 5050
imp 5051 89
imp 5052 114
imp 5040 5053
* 573 529
s 5055
= 179 5056
imp 5057 89
all 5058
imp 5059 89
* 1 5056
+ 5061 17
= 700 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
imp 5060 5067
imp 5068 89
= 7 5056
imp 5070 89
all 5071
imp 5072 89
+ 5061 5
= 700 5074
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 5073 5079
imp 5080 89
imp 5081 114
imp 5069 5082
all 5083
= 7 1395
imp 5085 89
all 5086
imp 5087 89
+ 1400 5
= 939 5089
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
imp 5088 5094
imp 5095 89
imp 5096 114
imp 1408 5097
all 5098
all 5099
= 1474 472
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
imp 470 5105
imp 5106 89
= 1474 627
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
imp 626 5112
imp 5113 89
imp 5114 114
imp 5107 5115
all 5116
all 5117
all 5118
spec 640 374 1292
spec 5119 137 5120
spec 5100 17 5121
spec 5084 1 5122
spec 5054 5 5123
= 675 137
imp 5125 89
all 5126
imp 5127 89
= 572 374
imp 5129 89
all 5130
imp 5131 89
imp 5025 5052
imp 5132 5133
imp 693 4494
all 5135
spec 5136 17 1292
spec 5134 1 5137
mp 5128 5138 1292
mp 4991 5139 1292
mp 3688 5124 5140
mp 3874 5141 1292
subst 5025 1 5 5142 1292
mp 797 1292 5143
intro 5144
gen 5145
mp 4993 5010 5146
intro 5147
dne 5148
intro 5149
intro 5150
intro 5151
gen 5152
gen 5153
gen 5154
gen 5155
gen 5156
gen 5157
gen 5158
mp 973 4979 5159
intro 5160
= 51 886
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
imp 884 5166
imp 5167 89
= 51 328
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
imp 317 5173
imp 5174 89
= 51 909
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
imp 907 5180
imp 5181 89
imp 5175 5182
imp 897 5183
all 5184
all 5185
imp 5168 89
imp 5186 5187
imp 5188 89
imp 5189 89
imp 5168 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
spec 930 51 1292
* 51 51
s 5197
= 763 5198
imp 5199 89
all 5200
imp 5201 89
* 1 5198
+ 5203 51
= 51 5204
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
imp 5202 5209
imp 5210 89
* 178 51
s 5212
= 7 5213
imp 5214 89
all 5215
imp 5216 89
* 1 5213
+ 5218 5
= 51 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
imp 5217 5224
imp 5225 89
* 901 51
s 5227
= 900 5228
imp 5229 89
all 5230
imp 5231 89
* 1 5228
+ 5233 898
= 51 5234
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
imp 5232 5239
imp 5240 89
imp 5226 5241
imp 897 5242
all 5243
all 5244
imp 5211 89
imp 5245 5246
imp 5247 89
imp 5248 89
imp 5211 5249
imp 5250 89
spec 5193 51 1292
+ 762 0
= 5253 5198
spec 5200 0 1292
= 5253 1
+ 51 51
= 1 5198
= 5198 1
= 1 5257
= 5257 1
+ 51 0
s 5262
= 5263 203
add0 51
law 5265
refl 5263
law 5267
subst 5264 5262 51 5266 5268
addS 51 0
law 5270
subst 5261 5263 762 5269 5271
refl 5257
law 5273
subst 5260 5257 762 5272 5274
= 5198 203
spec 56 51 1292
refl 5198
law 5278
subst 5276 5197 51 5277 5279
subst 5259 762 5257 5275 5280
subst 5258 5198 5257 5281 5279
+ 5257 0
add0 5257
law 5284
+ 1 0
= 5253 5286
refl 5253
law 5288
subst 5287 762 5257 5275 5289
subst 5256 5283 5257 5285 5290
subst 5256 5257 5198 5282 5291
mp 5254 5255 5292
intro 5293
mp 5202 1292 5294
* 0 5198
+ 5296 51
= 51 5297
spec 5206 0 1292
= 1 5297
= 5297 1
+ 0 51
spec 3 51 1292
+ 1 51
= 5297 5304
= 5296 1
* 0 5257
spec 49 5257 1292
= 5296 48
refl 5296
law 5310
subst 5309 5198 5257 5281 5311
subst 5306 5307 0 5308 5312
refl 5297
law 5314
subst 5305 5296 0 5313 5315
subst 5301 5302 51 5303 5316
subst 5300 5297 51 5317 5315
mp 5298 5299 5318
intro 5319
mp 5208 5295 5320
intro 5321
mp 5211 1292 5322
= 179 17
imp 5324 89
all 5325
imp 5326 89
spec 191 5 1292
= 675 0
imp 5329 89
all 5330
imp 5331 89
imp 107 3740
imp 5332 5333
spec 3753 0 3754
spec 5334 5 5335
mp 897 5336 1292
mp 1311 5337 1318
mp 5327 5328 5338
intro 5339
dne 5340
intro 5341
intro 5342
gen 5343
gen 5344
mp 5245 1292 5345
mp 5211 5346 5322
intro 5347
mp 5248 5323 5348
intro 5349
mp 5251 5252 5350
intro 5351
mp 5195 5196 5352
intro 5353
mp 932 5161 5354
intro 5355
= 123 122
imp 5357 89
all 5358
imp 5359 89
= 138 137
imp 5361 89
all 5362
imp 5363 89
= 7 1376
imp 5365 89
all 5366
imp 5367 89
+ 1381 5
= 522 5369
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
imp 5368 5374
imp 5375 89
imp 5376 278
imp 5364 5377
= 25 374
imp 5379 89
all 5380
imp 5381 89
imp 538 426
imp 5382 5383
all 5384
= 7 3708
imp 5386 89
all 5387
imp 5388 89
+ 3713 5
= 529 5390
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
imp 5389 5395
imp 5396 89
imp 5397 426
imp 521 5398
all 5399
imp 5385 5400
all 5401
= 2 137
imp 5403 89
all 5404
imp 5405 89
= 7 1361
imp 5407 89
all 5408
imp 5409 89
+ 1366 5
= 522 5411
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
imp 5410 5416
imp 5417 89
imp 5418 278
imp 5406 5419
all 5420
ind 5385
= 179 1435
imp 5423 89
all 5424
imp 5425 89
+ 1440 17
= 529 5427
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
imp 5426 5432
imp 5433 89
= 7 1435
imp 5435 89
all 5436
imp 5437 89
+ 1440 5
= 529 5439
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
imp 5438 5444
imp 5445 89
imp 5446 114
imp 5434 5447
= 179 1546
imp 5449 89
all 5450
imp 5451 89
+ 1551 17
= 700 5453
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
imp 5452 5458
imp 5459 89
= 7 1546
imp 5461 89
all 5462
imp 5463 89
+ 1551 5
= 700 5465
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
imp 5464 5470
imp 5471 89
imp 5472 114
imp 5460 5473
all 5474
spec 5100 0 5121
spec 5475 1 5476
spec 5448 51 5477
mp 5418 5478 1292
mp 1374 5479 1292
subst 1353 1 51 5480 1355
spec 97 5 1292
subst 426 51 1 5481 5482
intro 5483
intro 5484
gen 5485
mp 5421 5422 5486
= 70 137
imp 5488 89
all 5489
imp 5490 89
= 298 137
imp 5492 89
all 5493
imp 5494 89
= 298 17
imp 5496 89
all 5497
imp 5498 89
imp 821 735
all 5500
imp 5501 89
imp 278 5502
imp 5503 89
imp 5504 89
imp 5499 5505
imp 5506 89
= 581 122
imp 5508 89
all 5509
imp 5510 89
= 70 122
imp 5512 89
all 5513
imp 5514 89
= 3165 5
imp 5516 89
all 5517
imp 5518 89
imp 734 744
imp 5519 5520
all 5521
imp 5522 89
imp 5515 5523
imp 5524 89
imp 5525 89
imp 5511 5526
imp 5527 89
imp 5528 5500
= 3165 17
imp 5530 89
all 5531
imp 5532 89
* 989 1
= 5534 5
imp 5535 89
all 5536
imp 5537 89
imp 5538 853
all 5539
imp 5540 89
imp 252 5541
imp 5542 89
imp 5543 89
imp 5533 5544
imp 5545 89
imp 5519 745
imp 5546 5547
all 5548
= 5534 17
imp 5550 89
all 5551
imp 5552 89
* 1512 1
= 5554 5
imp 5555 89
all 5556
imp 5557 89
imp 5558 853
all 5559
imp 5560 89
imp 252 5561
imp 5562 89
imp 5563 89
imp 5553 5564
imp 5565 89
imp 5538 745
imp 5566 5567
all 5568
all 5569
spec 865 178 1292
spec 5570 1 5571
spec 5549 5 5572
spec 5529 122 5573
= 179 800
imp 5575 89
all 5576
imp 5577 89
+ 805 17
= 700 5579
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
imp 5578 5584
imp 5585 89
= 572 529
imp 5587 89
all 5588
imp 5589 89
= 179 5012
imp 5591 89
all 5592
imp 5593 89
+ 5017 17
= 939 5595
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
imp 5594 5600
imp 5601 89
* 1000 700
s 5603
= 7 5604
imp 5605 89
all 5606
imp 5607 89
* 1 5604
+ 5609 5
= 939 5610
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
imp 5608 5615
imp 5616 89
all 5547
imp 5618 89
imp 730 5619
imp 5620 89
imp 5621 89
imp 821 5622
imp 5623 89
imp 5617 5624
imp 5602 5625
imp 5590 5626
= 2150 700
imp 5628 89
all 5629
imp 5630 89
* 573 939
s 5632
= 179 5633
imp 5634 89
all 5635
imp 5636 89
* 1 5633
+ 5638 17
= 1474 5639
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
imp 5637 5644
imp 5645 89
* 1713 939
s 5647
= 7 5648
imp 5649 89
all 5650
imp 5651 89
* 1 5648
+ 5653 5
= 1474 5654
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
imp 5652 5659
imp 5660 89
all 5567
imp 5662 89
imp 730 5663
imp 5664 89
imp 5665 89
imp 5519 5666
imp 5667 89
imp 5661 5668
imp 5646 5669
imp 5631 5670
all 5671
imp 4407 1592
all 5673
all 5674
spec 5675 17 1292
spec 5672 1 5676
spec 5627 5 5677
mp 782 5678 1292
mp 4991 5679 1292
mp 5586 5680 1292
mp 5507 5574 5681
= 8 529
imp 5683 89
all 5684
imp 5685 89
imp 5686 378
imp 239 5687
spec 5688 178 1292
mp 1759 5689 1772
mp 782 5690 1292
mp 5495 5682 5691
= 123 522
imp 5693 89
all 5694
imp 5695 89
= 138 529
imp 5697 89
all 5698
imp 5699 89
imp 5025 378
imp 5700 5701
spec 5702 1 1292
= 123 293
imp 5704 89
all 5705
imp 5706 89
= 138 571
imp 5708 89
all 5709
imp 5710 89
imp 3750 645
imp 5711 5712
= 1970 17
imp 5714 89
all 5715
imp 5716 89
imp 118 1974
imp 5717 5718
all 5719
spec 135 17 1292
spec 5720 178 5721
spec 5713 374 5722
spec 112 17 1292
mp 5707 5723 5724
mp 782 5725 1292
mp 5696 5703 5726
mp 4991 5727 1292
mp 507 5692 5728
mp 5491 1292 5729
intro 5730
gen 5731
mp 4993 5010 5732
intro 5733
dne 5734
intro 5735
intro 5736
gen 5737
intro 5738
gen 5739
mp 5402 5487 5740
spec 5385 17 5741
spec 5378 5 5742
spec 102 17 1292
mp 5360 5743 5744
mp 479 5745 1292
intro 5746
intro 5747
intro 5748
intro 5749
gen 5750
gen 5751
gen 5752
gen 5753
gen 5754
mp 878 5356 5755
intro 5756
mp 858 1292 1292
intro 5758
intro 5759
mp 860 1292 5760
intro 5761
dne 5762
mp 855 1292 1292
intro 5764
intro 5765
mp 857 5763 5766
intro 5767
dne 5768
spec 854 1 5769
mp 744 5770 1292
mp 734 5771 1292
intro 5772
intro 5773
intro 5774
gen 5775
gen 5776
gen 5777
gen 5778
mp 866 5757 5779
intro 5780
= 25 137
imp 5782 89
all 5783
imp 5784 89
imp 5785 730
imp 5376 5786
imp 5364 5787
imp 127 734
imp 538 5789
imp 5382 5790
all 5791
= 123 178
imp 5793 89
all 5794
imp 5795 89
imp 5796 734
imp 5397 5797
imp 521 5798
all 5799
imp 5792 5800
all 5801
= 25 0
imp 5803 89
all 5804
imp 5805 89
imp 5806 730
imp 5418 5807
imp 5406 5808
all 5809
ind 5792
= 226 0
imp 5812 89
all 5813
imp 5814 89
spec 191 0 1292
imp 131 239
imp 503 5817
imp 118 239
imp 235 5819
all 5820
spec 135 51 1292
spec 5821 5 5822
spec 5818 0 5823
mp 235 5824 1292
mp 5806 5825 1292
mp 5815 5816 5826
intro 5827
dne 5828
intro 5829
intro 5830
intro 5831
gen 5832
mp 5810 5811 5833
= 122 178
imp 5835 89
= 1970 137
imp 5837 89
all 5838
imp 5839 89
imp 5840 852
imp 5025 5841
imp 5700 5842
spec 5843 1 1292
mp 5696 5844 5726
mp 4991 5845 1292
= 572 293
imp 5847 89
all 5848
imp 5849 89
= 2150 6
imp 5851 89
all 5852
imp 5853 89
imp 5854 1974
spec 262 122 1292
spec 5855 17 5856
= 138 293
imp 5858 89
all 5859
imp 5860 89
imp 3178 89
= 2150 5
imp 5863 89
all 5864
imp 5865 89
imp 5862 5866
imp 1974 5867
spec 220 122 1292
spec 5868 178 5869
mp 5861 5870 1292
mp 5836 5871 1292
mp 5850 5857 5872
mp 142 5846 5873
mp 744 1895 5874
imp 5624 730
imp 5668 730
all 5877
spec 756 178 1292
spec 5878 1 5879
spec 5876 5 5880
mp 5507 5881 5681
mp 278 5875 5882
mp 847 1292 5883
intro 5884
= 1 137
refl 122
law 5887
subst 5886 122 178 1292 5888
imp 5624 821
imp 5668 5519
all 5891
spec 760 178 1292
spec 5892 1 5893
spec 5890 5 5894
mp 5507 5895 5681
subst 426 178 122 5889 5896
mp 847 1292 5897
intro 5898
mp 5836 5885 5899
intro 5900
dne 5901
mp 847 1292 5902
intro 5903
gen 5904
mp 4993 5010 5905
intro 5906
dne 5907
intro 5908
intro 5909
intro 5910
gen 5911
intro 5912
gen 5913
mp 5802 5834 5914
spec 5792 17 5915
spec 5788 5 5916
mp 5360 5917 5744
mp 479 5918 1292
mp 274 5919 1292
intro 5920
intro 5921
intro 5922
intro 5923
intro 5924
gen 5925
gen 5926
gen 5927
gen 5928
gen 5929
mp 843 5781 5930
intro 5931
mp 734 1292 1292
intro 5933
intro 5934
mp 752 1292 5935
intro 5936
dne 5937
intro 5938
gen 5939
gen 5940
gen 5941
mp 761 5932 5942
intro 5943
mp 750 1292 1292
intro 5945
intro 5946
mp 752 1292 5947
intro 5948
dne 5949
mp 730 1292 1292
intro 5951
intro 5952
mp 749 5950 5953
intro 5954
dne 5955
intro 5956
gen 5957
gen 5958
gen 5959
mp 757 5944 5960
intro 5961
= 848 122
imp 5963 89
all 5964
imp 5965 89
* 137 59
= 5967 17
spec 5964 59 1292
* 374 69
= 5970 1
* 3495 1
* 374 17
* 5973 5
= 5974 1
= 5974 64
refl 5972
law 5977
subst 5976 3495 122 1292 5978
subst 5975 248 17 1292 5979
= 1 5974
* 5973 1
* 374 70
= 5982 5983
* 522 5
* 5985 1
* 522 59
= 5986 5987
all 5988
spec 86 137 1292
spec 5989 5 5990
spec 5984 1 5991
subst 5981 5972 5967 5992 5978
subst 5971 5972 17 5980 5993
mp 5968 5969 5994
intro 5995
mp 5966 1292 5996
intro 5997
gen 5998
mp 251 1292 5999
intro 6000
dne 6001
mp 847 1292 6002
intro 6003
gen 6004
mp 251 1292 6005
intro 6006
dne 6007
intro 6008
intro 6009
gen 6010
gen 6011
gen 6012
mp 739 5962 6013
intro 6014
+ 374 17
+ 6016 1
= 6017 5
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
imp 869 6022
imp 6023 89
imp 6024 89
imp 239 6025
imp 6026 89
imp 6027 89
all 6028
+ 522 122
+ 6030 1
= 6031 5
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
imp 281 6036
imp 6037 89
imp 6038 89
imp 239 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
spec 291 123 1292
spec 6044 5 6045
imp 948 335
imp 1062 6047
all 6048
all 6049
imp 6050 89
imp 1149 6051
imp 6052 89
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 709 660
imp 693 6060
all 6061
all 6062
imp 6063 89
all 6064
+ 522 1
= 6066 5
imp 6067 89
all 6068
imp 6069 89
imp 948 660
imp 1062 6071
all 6072
all 6073
imp 6074 89
all 6075
imp 6076 89
imp 6070 6077
imp 1815 6078
imp 239 6079
= 3727 5
imp 6081 89
all 6082
imp 6083 89
imp 4493 660
imp 521 6085
all 6086
all 6087
imp 6088 89
all 6089
imp 6090 89
imp 6084 6091
imp 281 6092
imp 239 6093
all 6094
= 1566 531
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
imp 528 6100
imp 6101 89
imp 6102 660
imp 521 6103
all 6104
all 6105
imp 6106 89
all 6107
imp 6108 89
imp 3736 6109
imp 281 6110
imp 239 6111
all 6112
all 6113
spec 673 137 1292
spec 6114 122 6115
spec 6095 17 6116
spec 6080 1 6117
mp 239 6118 1292
mp 869 6119 1292
= 1970 6016
imp 6121 89
all 6122
imp 6123 89
= 6066 6030
imp 6125 89
all 6126
imp 6127 89
imp 6035 6070
imp 6128 6129
= 3727 17
imp 6131 89
all 6132
imp 6133 89
imp 118 6084
imp 6134 6135
all 6136
spec 135 137 1292
spec 6137 2792 6138
spec 6130 1 6139
= 2792 2792
spec 6122 5 1292
refl 2792
law 6143
mp 6141 6142 6144
intro 6145
mp 6124 6140 6146
mp 6021 6147 1292
mp 1974 6120 6148
imp 4493 335
imp 1213 6150
all 6151
all 6152
imp 6153 89
imp 2391 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
= 572 4027
imp 6163 89
all 6164
imp 6165 89
* 1 4027
+ 6167 137
= 5 6168
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 6166 6173
imp 6174 89
= 137 4129
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 4127 6180
imp 6181 89
= 122 4129
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
imp 4127 6187
imp 6188 89
imp 6182 6189
imp 1062 6190
all 6191
all 6192
imp 6193 89
imp 6175 6194
imp 6195 89
imp 6196 89
all 6197
imp 1812 426
imp 239 6199
all 6200
imp 1823 507
imp 239 6202
all 6203
* 989 137
s 6205
= 179 6206
imp 6207 89
all 6208
imp 6209 89
* 1 6206
+ 6211 17
= 5 6212
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
imp 6210 6217
imp 6218 89
= 374 531
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
imp 528 6224
imp 6225 89
imp 6226 545
imp 1213 6227
all 6228
all 6229
imp 6230 89
imp 6219 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 274 6236
imp 6204 6237
imp 503 6238
imp 274 378
imp 239 6240
all 6241
= 5 3867
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
imp 3866 6247
imp 6248 89
= 522 702
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
imp 699 6254
imp 6255 89
= 122 702
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
imp 699 6261
imp 6262 89
imp 6256 6263
imp 521 6264
all 6265
all 6266
imp 6267 89
imp 6249 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 373 6273
imp 6242 6274
imp 369 6275
all 6276
spec 561 1 1292
spec 560 5 6278
spec 6277 122 6279
spec 6239 17 6280
mp 235 6281 1292
mp 6201 6282 1292
= 6031 17
imp 6284 89
all 6285
imp 6286 89
= 123 6030
imp 6288 89
all 6289
imp 6290 89
+ 529 137
= 138 6292
imp 6293 89
all 6294
imp 6295 89
+ 6292 1
= 6297 5
imp 6298 89
all 6299
imp 6300 89
imp 6301 645
imp 6296 6302
spec 5720 6016 5721
spec 6303 5 6304
+ 17 374
= 6306 6016
spec 6289 374 1292
+ 1 122
= 123 6309
spec 15 17 1292
spec 6310 374 6311
mp 6307 6308 6312
intro 6313
mp 6291 6305 6314
mp 6287 6315 1292
mp 127 6283 6316
= 3908 1514
imp 6318 89
all 6319
imp 6320 89
+ 1519 522
= 17 6322
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
imp 6321 6327
imp 6328 89
imp 4516 335
imp 1508 6330
all 6331
all 6332
imp 6333 89
imp 6329 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
spec 6340 1 1292
imp 948 6189
imp 1062 6344
all 6345
all 6346
imp 6347 89
imp 6175 6348
imp 6349 89
spec 6157 17 1292
mp 6175 1292 1292
= 374 4415
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
imp 4413 6357
imp 6358 89
= 137 4415
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
imp 4413 6364
imp 6365 89
imp 6359 6366
imp 1467 6367
= 374 702
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
imp 699 6373
imp 6374 89
imp 6256 6375
imp 1508 6376
all 6377
spec 6378 5 1292
spec 6368 1 6379
mp 1062 6380 1292
= 7 1469
imp 6382 89
all 6383
imp 6384 89
+ 1475 5
= 1474 6386
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
imp 6385 6391
imp 6392 89
imp 6393 6359
imp 1467 6394
imp 4516 6256
imp 1508 6396
all 6397
spec 6398 5 1292
spec 6395 1 6399
mp 1062 6400 1292
mp 948 6401 1292
mp 6182 6381 6402
intro 6403
intro 6404
gen 6405
gen 6406
mp 6347 6352 6407
intro 6408
mp 6350 6351 6409
intro 6410
mp 6159 6343 6411
intro 6412
intro 6413
mp 6193 1292 1292
intro 6415
intro 6416
mp 6195 1292 6417
intro 6418
dne 6419
mp 6193 6414 6420
intro 6421
intro 6352
intro 6423
mp 6195 1292 6424
intro 6425
dne 6426
mp 6175 6422 6427
intro 6428
mp 6196 6429 1292
mp 6342 1292 6430
intro 6431
gen 6432
mp 6198 6317 6433
intro 6434
dne 6435
mp 6162 1292 6436
intro 6437
gen 6438
mp 6065 6149 6439
intro 6440
dne 6441
intro 6442
mp 6021 1292 1292
intro 6444
intro 6445
mp 6023 1292 6446
intro 6447
dne 6448
mp 6021 6443 6449
intro 6450
mp 869 1292 1292
intro 6452
intro 6453
mp 6023 1292 6454
intro 6455
dne 6456
mp 869 6451 6457
intro 6458
mp 6024 1292 1292
intro 6460
intro 6461
mp 6026 1292 6462
intro 6463
dne 6464
mp 6024 6459 6465
intro 6466
mp 239 1292 1292
intro 6468
intro 6469
mp 6026 1292 6470
intro 6471
dne 6472
mp 239 6467 6473
intro 6474
mp 6027 6475 1292
mp 6059 1292 6476
intro 6477
gen 6478
mp 6029 6046 6479
intro 6480
dne 6481
gen 6482
gen 6483
gen 6484
gen 6485
mp 726 6015 6486
intro 6487
= 179 137
imp 6489 89
all 6490
imp 6491 89
imp 709 6189
imp 6492 6493
all 6494
all 6495
imp 6496 89
all 6497
imp 6498 89
imp 274 6499
all 6500
= 25 17
imp 6502 89
all 6503
imp 6504 89
spec 6500 5 1292
spec 102 5 1292
mp 6505 6506 6507
intro 6508
= 179 571
imp 6510 89
all 6511
imp 6512 89
imp 6513 6493
all 6514
all 6515
imp 6516 89
all 6517
imp 6518 89
imp 433 6519
imp 6500 6520
all 6521
imp 897 661
all 6523
all 6524
imp 6525 89
all 6526
imp 6527 89
imp 1311 6528
ind 6500
= 0 328
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
imp 317 6535
imp 6536 89
imp 4136 6537
imp 897 6538
all 6539
all 6540
spec 6526 0 1292
mp 6541 6542 5345
intro 6543
intro 6544
mp 6529 6530 6545
mp 274 1292 1292
imp 948 545
imp 3455 6548
all 6549
all 6550
imp 6551 89
all 6552
imp 6553 89
imp 4422 89
all 6555
imp 709 89
all 6557
imp 6558 89
= 939 328
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
imp 317 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
all 6569
spec 345 374 1292
spec 6570 137 6571
spec 6559 5 6572
imp 4493 6263
imp 993 6574
all 6575
all 6576
imp 6577 89
all 6578
imp 6579 89
= 179 1376
imp 6581 89
all 6582
imp 6583 89
+ 1381 17
= 5 6585
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
imp 6584 6590
imp 6591 89
imp 6375 6263
imp 693 6593
all 6594
all 6595
imp 6596 89
imp 6592 6597
imp 6598 89
imp 6599 89
all 6600
= 59 522
imp 6602 89
all 6603
imp 6604 89
imp 1812 6605
imp 239 6606
all 6607
= 5 1456
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
imp 1454 6613
imp 6614 89
= 522 941
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
imp 938 6620
imp 6621 89
= 122 941
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
imp 938 6627
imp 6628 89
imp 6622 6629
imp 1062 6630
all 6631
all 6632
imp 6633 89
imp 6615 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
imp 1812 6639
imp 6608 6640
imp 1899 6641
= 226 522
imp 6643 89
all 6644
imp 6645 89
= 59 529
imp 6647 89
all 6648
imp 6649 89
imp 274 6650
imp 239 6651
all 6652
= 5 790
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 788 6658
imp 6659 89
= 529 4486
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
imp 4484 6665
imp 6666 89
= 122 4486
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
imp 4484 6672
imp 6673 89
imp 6667 6674
imp 521 6675
all 6676
all 6677
imp 6678 89
imp 6660 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
imp 1823 6684
imp 6653 6685
imp 6646 6686
all 6687
= 700 531
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 528 6693
imp 6694 89
imp 6695 545
imp 521 6696
all 6697
all 6698
imp 6699 89
imp 517 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
imp 274 6705
imp 510 6706
imp 503 6707
all 6708
all 6709
spec 561 5 1292
spec 6710 122 6711
spec 6688 17 6712
spec 6642 1 6713
mp 369 6714 1292
imp 5686 6605
imp 239 6716
spec 6717 1 1292
mp 239 6718 1292
= 138 522
imp 6720 89
all 6721
imp 6722 89
imp 1974 118
imp 5382 6724
spec 135 1 1292
spec 134 122 6726
spec 6725 374 6727
mp 373 6728 1292
mp 6723 6729 1292
mp 1823 6719 6730
intro 6731
intro 6732
gen 6733
mp 381 6715 6734
= 3727 137
imp 6736 89
all 6737
imp 6738 89
imp 3736 118
imp 4635 6740
spec 134 522 6726
spec 6741 122 6742
* 571 529
s 6744
= 7 6745
imp 6746 89
all 6747
imp 6748 89
* 1 6745
+ 6750 5
= 700 6751
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
imp 6749 6756
imp 6757 89
= 8 700
imp 6759 89
all 6760
imp 6761 89
imp 6758 6762
= 8 939
imp 6764 89
all 6765
imp 6766 89
imp 948 6767
all 6768
= 8 1474
imp 6770 89
all 6771
imp 6772 89
imp 5003 6773
all 6774
all 6775
spec 566 522 1292
spec 6776 374 6777
spec 6769 17 6778
spec 6763 1 6779
mp 4422 6780 1292
mp 5686 6743 6781
mp 6739 6782 1292
mp 373 6735 6783
imp 4516 6629
imp 1709 6785
all 6786
all 6787
imp 6788 89
all 6789
imp 6790 89
spec 6789 1 1292
= 5 374
imp 6793 89
= 522 5089
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
imp 5088 6799
imp 6800 89
= 137 5089
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
imp 5088 6806
imp 6807 89
imp 6801 6808
imp 1393 6809
= 374 4486
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
imp 4484 6815
imp 6816 89
imp 6667 6817
imp 1213 6818
all 6819
spec 6820 5 1292
spec 6810 1 6821
mp 693 6822 1292
= 7 1561
imp 6824 89
all 6825
imp 6826 89
+ 1567 5
= 1566 6828
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
imp 6827 6833
imp 6834 89
imp 6835 6801
imp 1393 6836
imp 4540 6667
imp 1213 6838
all 6839
spec 6840 5 1292
spec 6837 1 6841
mp 693 6842 1292
mp 4493 6843 1292
mp 6375 6823 6844
intro 6845
= 25 522
imp 6847 89
all 6848
imp 6849 89
spec 4638 374 4639
spec 4645 374 4646
mp 993 6852 1292
mp 6850 6851 6853
mp 6794 6854 1292
mp 693 6846 6855
mp 6263 1292 6856
intro 6857
* 6 700
s 6859
= 179 6860
imp 6861 89
all 6862
imp 6863 89
* 1 6860
+ 6865 17
= 137 6866
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 6864 6871
imp 6872 89
subst 1752 5 374 1292 1754
* 989 939
s 6875
= 7 6876
imp 6877 89
all 6878
imp 6879 89
* 1 6876
+ 6881 5
= 1474 6882
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
imp 6880 6887
imp 6888 89
* 1512 700
s 6890
= 7 6891
imp 6892 89
all 6893
imp 6894 89
* 1 6891
+ 6896 5
= 137 6897
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
imp 6895 6902
imp 6903 89
= 572 6876
imp 6905 89
all 6906
imp 6907 89
+ 6881 137
= 1474 6909
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
imp 6908 6914
imp 6915 89
* 1512 1474
s 6917
= 2150 6918
imp 6919 89
all 6920
imp 6921 89
* 1 6918
+ 6923 374
= 1566 6924
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
imp 6922 6929
imp 6930 89
= 7 6918
imp 6932 89
all 6933
imp 6934 89
+ 6923 5
= 1566 6936
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
imp 6935 6941
imp 6942 89
imp 6943 3178
imp 6931 6944
* 1940 1566
s 6946
= 179 6947
imp 6948 89
all 6949
imp 6950 89
* 1 6947
+ 6952 17
= 1616 6953
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
imp 6951 6958
imp 6959 89
= 7 6947
imp 6961 89
all 6962
imp 6963 89
+ 6952 5
= 1616 6965
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
imp 6964 6970
imp 6971 89
imp 6972 114
imp 6960 6973
all 6974
* 293 1616
s 6976
= 179 6977
imp 6978 89
all 6979
imp 6980 89
* 1 6977
+ 6982 17
= 4571 6983
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
imp 6981 6988
imp 6989 89
= 7 6977
imp 6991 89
all 6992
imp 6993 89
+ 6982 5
= 4571 6995
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
imp 6994 7000
imp 7001 89
imp 7002 114
imp 6990 7003
all 7004
all 7005
= 4592 472
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
imp 470 7011
imp 7012 89
= 4592 627
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
imp 626 7018
imp 7019 89
imp 7020 114
imp 7013 7021
all 7022
all 7023
all 7024
spec 640 939 1292
spec 7025 700 7026
spec 7006 374 7027
spec 6975 122 7028
spec 6945 1 7029
mp 6916 7030 1292
mp 6889 7031 1292
subst 6904 122 1 7032 1292
intro 7033
* 6 1474
s 7035
= 179 7036
imp 7037 89
all 7038
imp 7039 89
* 1 7036
+ 7041 17
= 1566 7042
imp 7043 89
all 7044
imp 7045 89
imp 7046 89
imp 7040 7047
imp 7048 89
= 1 522
refl 374
law 7051
subst 7050 374 5 6874 7052
subst 7049 5 374 7053 1292
mp 6889 7034 7054
subst 6873 374 5 6874 7055
mp 6263 1292 7056
intro 7057
mp 6794 6858 7058
intro 7059
dne 7060
intro 7061
intro 7062
gen 7063
gen 7064
mp 6577 6792 7065
intro 7066
intro 7067
mp 6596 1292 1292
intro 7069
intro 7070
mp 6598 1292 7071
intro 7072
dne 7073
mp 6596 7068 7074
intro 7075
mp 6592 1292 1292
intro 7077
intro 7078
mp 6598 1292 7079
intro 7080
dne 7081
mp 6592 7076 7082
intro 7083
mp 6599 7084 1292
mp 6791 1292 7085
intro 7086
gen 7087
mp 6601 6784 7088
intro 7089
dne 7090
mp 6580 1292 7091
intro 7092
gen 7093
mp 6556 6573 7094
intro 7095
dne 7096
mp 6554 1292 7097
intro 7098
gen 7099
mp 6498 6547 7100
intro 7101
dne 7102
intro 7103
= 25 178
imp 7105 89
all 7106
imp 7107 89
imp 196 118
imp 7108 7109
spec 134 203 6726
spec 7110 17 7111
spec 112 1 1292
mp 112 7112 7113
mp 433 7114 1292
mp 274 7104 7115
intro 7116
intro 7117
gen 7118
mp 6522 6546 7119
mp 6501 6509 7120
intro 7121
intro 7122
intro 7123
gen 7124
gen 7125
gen 7126
gen 7127
mp 674 6488 7128
intro 7129
+ 480 5
= 7131 374
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
imp 626 7136
imp 7137 89
+ 480 17
= 7139 374
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 470 7144
imp 7145 89
* 1376 1
+ 7147 122
= 7148 522
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
imp 1380 7153
imp 7154 89
+ 7147 5
= 7156 522
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 5368 7161
imp 7162 89
imp 7163 1673
imp 7155 7164
* 1450 1
+ 7166 17
= 7167 529
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
imp 1454 7172
imp 7173 89
= 7 1450
imp 7175 89
all 7176
imp 7177 89
+ 7166 5
= 7179 529
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
imp 7178 7184
imp 7185 89
imp 7186 114
imp 7174 7187
all 7188
= 597 700
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
imp 596 7194
imp 7195 89
= 299 700
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
imp 297 7201
imp 7202 89
imp 7203 114
imp 7196 7204
all 7205
all 7206
spec 616 137 1292
spec 7207 312 7208
spec 7189 5 7209
spec 7165 1 7210
imp 5376 7163
* 524 1
+ 7213 5
= 7214 529
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
imp 528 7219
imp 7220 89
imp 538 7221
all 7222
= 700 328
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
imp 317 7228
imp 7229 89
= 319 700
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
imp 317 7235
imp 7236 89
imp 7230 7237
all 7238
all 7239
spec 621 137 1292
spec 7240 122 7241
spec 7223 17 7242
spec 7212 5 7243
mp 479 7244 1292
mp 7146 7211 7245
spec 7212 1 7243
mp 634 7247 1292
mp 7138 7246 7248
intro 7249
intro 7250
gen 7251
gen 7252
gen 7253
gen 7254
gen 7255
mp 641 7130 7256
intro 7257
mp 317 1292 1292
intro 7259
intro 7260
mp 334 1292 7261
intro 7262
dne 7263
mp 317 1292 7264
mp 332 1292 1292
intro 7266
intro 7267
mp 334 1292 7268
intro 7269
dne 7270
spec 7141 1 1292
* 438 5
+ 7273 17
= 7274 1
= 1 374
refl 137
law 7277
subst 7276 137 328 1292 7278
= 7274 42
= 480 471
spec 66 313 1292
spec 7281 1 7282
refl 319
law 7284
subst 7280 318 327 7283 7285
subst 7275 328 137 7279 7286
mp 320 7272 7287
intro 7288
mp 7143 1292 7289
intro 7290
gen 7291
mp 331 7271 7292
intro 7293
dne 7294
mp 323 7265 7295
intro 7296
intro 7297
gen 7298
gen 7299
gen 7300
gen 7301
mp 622 7258 7302
intro 7303
imp 583 89
all 7305
+ 578 17
= 579 7307
= 2640 6309
= 137 122
imp 7309 7310
= 2841 13
= 374 5
imp 7312 7313
all 7314
spec 46 122 1292
spec 7315 17 7316
spec 7311 578 7317
+ 3179 137
= 7319 1
= 522 1
+ 3165 122
+ 3179 122
= 7322 7323
imp 274 1673
imp 131 7325
spec 224 5 1292
spec 7326 1 7327
= 675 573
imp 7329 89
all 7330
imp 7331 89
= 572 989
imp 7333 89
all 7334
imp 7335 89
+ 1066 122
= 7337 522
+ 3165 137
= 7339 522
imp 7340 214
imp 7338 7341
imp 7336 7342
= 2150 1512
imp 7344 89
all 7345
imp 7346 89
+ 1217 137
= 7348 529
+ 5534 374
= 7350 529
imp 7351 214
imp 7349 7352
imp 7347 7353
all 7354
= 3908 1940
imp 7356 89
all 7357
imp 7358 89
+ 1513 374
= 7360 700
+ 5554 17
= 7362 700
imp 7363 214
imp 7361 7364
imp 7359 7365
all 7366
all 7367
= 572 1982
imp 7369 89
all 7370
imp 7371 89
+ 1941 122
= 7373 939
* 1940 1
+ 7375 17
= 7376 939
imp 7377 214
imp 7374 7378
imp 7372 7379
all 7380
all 7381
all 7382
= 579 1474
= 582 1474
imp 7385 214
imp 7384 7386
imp 577 7387
all 7388
all 7389
all 7390
all 7391
spec 591 374 1292
spec 7392 137 7393
spec 7383 17 7394
spec 7368 122 7395
spec 7355 1 7396
spec 7343 5 7397
mp 7332 7398 1292
mp 583 7399 1292
mp 580 7400 1292
mp 118 7328 7401
= 2150 989
imp 7403 89
all 7404
imp 7405 89
= 7319 522
= 7322 522
imp 7408 274
imp 7407 7409
imp 7406 7410
= 3908 1512
imp 7412 89
all 7413
imp 7414 89
+ 1217 374
= 7416 529
+ 5534 137
= 7418 529
imp 7419 214
imp 7417 7420
imp 7415 7421
all 7422
= 4706 1940
imp 7424 89
all 7425
imp 7426 89
+ 1513 522
= 7428 700
imp 7429 7364
imp 7427 7430
all 7431
all 7432
spec 7383 122 7394
spec 7433 17 7434
spec 7423 5 7435
spec 7411 1 7436
mp 577 7437 1292
mp 580 7438 1292
mp 583 7439 1292
mp 214 7402 7440
subst 1752 5 1 7441 1754
subst 1353 1 5 7442 1355
refl 7307
law 7444
subst 7324 5 1 7443 7445
= 1 7337
refl 582
law 7448
subst 7447 582 374 1292 7449
subst 7321 582 7307 7446 7450
subst 7320 374 7307 7451 1292
mp 7308 7318 7452
mp 3177 1292 7453
intro 7454
gen 7455
mp 7306 1292 7456
intro 7457
dne 7458
mp 37 1292 7459
intro 7460
gen 7461
mp 600 1292 7462
intro 7463
dne 7464
intro 7465
mp 608 1292 1292
intro 7467
intro 7468
mp 610 1292 7469
intro 7470
dne 7471
mp 608 7466 7472
intro 7473
mp 297 1292 1292
intro 7475
intro 7476
mp 610 1292 7477
intro 7478
dne 7479
mp 297 7474 7480
intro 7481
mp 611 7482 1292
intro 7483
mp 601 1292 1292
intro 7485
intro 7486
mp 603 1292 7487
intro 7488
dne 7489
mp 601 7484 7490
intro 7491
mp 596 1292 1292
intro 7493
intro 7494
mp 603 1292 7495
intro 7496
dne 7497
mp 596 7492 7498
intro 7499
mp 604 7500 1292
intro 7501
intro 7502
gen 7503
gen 7504
gen 7505
gen 7506
mp 617 7304 7507
intro 7508
s 7319
+ 7510 1
= 7511 7319
imp 7512 89
all 7513
imp 7514 89
spec 191 579 1292
+ 7337 1
= 7517 7319
imp 7518 89
all 7519
imp 7520 89
= 7511 7337
imp 7522 89
all 7523
imp 7524 89
+ 3913 374
s 7526
+ 7527 1
* 989 17
+ 7529 137
= 7528 7530
imp 7531 89
all 7532
imp 7533 89
+ 7530 1
= 7535 5
imp 7536 89
all 7537
imp 7538 89
= 7528 5
imp 7540 89
all 7541
imp 7542 89
imp 7539 7543
imp 7534 7544
* 1512 137
+ 7546 522
s 7547
+ 7548 1
= 7549 17
imp 7550 89
all 7551
imp 7552 89
= 7549 5
imp 7554 89
all 7555
imp 7556 89
imp 118 7557
imp 7553 7558
all 7559
s 579
spec 135 7561 1292
spec 7560 582 7562
spec 7545 579 7563
+ 3179 573
+ 7565 1
= 7566 7337
imp 7567 89
all 7568
imp 7569 89
= 7511 7565
imp 7571 89
all 7572
imp 7573 89
+ 3913 989
= 7528 7575
imp 7576 89
all 7577
imp 7578 89
+ 7575 1
= 7580 5
imp 7581 89
all 7582
imp 7583 89
imp 7584 7543
imp 7579 7585
+ 578 571
spec 7560 7587 7562
spec 7586 582 7588
+ 3179 571
+ 7590 1
= 7591 7565
imp 7592 89
all 7593
imp 7594 89
= 7511 7590
imp 7596 89
all 7597
imp 7598 89
+ 3913 573
= 7528 7600
imp 7601 89
all 7602
imp 7603 89
+ 7600 1
= 7605 5
imp 7606 89
all 7607
imp 7608 89
imp 7609 7543
imp 7604 7610
+ 578 293
spec 7560 7612 7562
spec 7611 7587 7613
= 7561 7612
= 7510 1
imp 7616 7543
spec 120 7561 1292
spec 7617 7612 7618
= 1 7590
addS 578 122
law 7621
refl 7612
law 7623
subst 7620 7612 7561 7622 7624
mp 7615 7619 7625
mp 7599 7614 7626
+ 3179 1
= 7628 3179
imp 7629 89
all 7630
imp 7631 89
+ 3913 1
= 7633 3913
imp 7634 89
all 7635
imp 7636 89
+ 3913 5
= 7605 7638
imp 7639 89
all 7640
imp 7641 89
imp 5866 7642
imp 7637 7643
+ 7546 1
= 7645 7546
imp 7646 89
all 7647
imp 7648 89
+ 7546 17
+ 7650 1
+ 7546 5
= 7651 7652
imp 7653 89
all 7654
imp 7655 89
imp 118 7656
imp 7649 7657
all 7658
+ 4820 1
= 7660 122
imp 7661 89
all 7662
imp 7663 89
+ 4820 17
+ 7665 1
= 7666 145
imp 7667 89
all 7668
imp 7669 89
imp 118 7670
imp 7664 7671
all 7672
all 7673
spec 154 578 1292
spec 7674 578 7675
spec 7659 293 7676
spec 7644 571 7677
spec 102 578 1292
mp 7632 7678 7679
mp 577 7680 1292
mp 7595 7627 7681
mp 7574 7589 7682
+ 1066 1
= 7684 7337
imp 7685 89
all 7686
imp 7687 89
= 7566 1066
imp 7689 89
all 7690
imp 7691 89
= 7580 7529
imp 7693 89
all 7694
imp 7695 89
+ 7529 1
= 7697 5
imp 7698 89
all 7699
imp 7700 89
imp 7701 7584
imp 7696 7702
+ 7546 1512
+ 7704 1
= 7705 17
imp 7706 89
all 7707
imp 7708 89
= 7705 5
imp 7710 89
all 7711
imp 7712 89
imp 118 7713
imp 7709 7714
all 7715
spec 135 7587 1292
spec 7716 581 7717
spec 7703 582 7718
* 573 178
+ 7720 1
= 7721 1066
imp 7722 89
all 7723
imp 7724 89
= 7566 7720
imp 7726 89
all 7727
imp 7728 89
* 989 293
= 7580 7730
imp 7731 89
all 7732
imp 7733 89
+ 7730 1
= 7735 5
imp 7736 89
all 7737
imp 7738 89
imp 7739 7584
imp 7734 7740
* 571 6
spec 7716 7742 7717
spec 7741 581 7743
= 7587 7742
= 7565 1
imp 7746 7584
spec 120 7587 1292
spec 7747 7742 7748
= 1 7720
mulS 571 5
law 7751
refl 7742
law 7753
subst 7750 7742 7587 7752 7754
mp 7745 7749 7755
mp 7729 7744 7756
= 7735 1217
imp 7758 89
all 7759
imp 7760 89
imp 3740 7761
imp 3912 7762
= 4706 1512
imp 7764 89
all 7765
imp 7766 89
* 1512 17
+ 7768 1
= 7769 1513
imp 7770 89
all 7771
imp 7772 89
imp 118 7773
imp 7767 7774
all 7775
= 4719 122
imp 7777 89
all 7778
imp 7779 89
* 1940 17
+ 7781 1
= 7782 158
imp 7783 89
all 7784
imp 7785 89
imp 118 7786
imp 7780 7787
all 7788
all 7789
spec 167 571 1292
spec 7790 571 7791
spec 7776 6 7792
spec 7763 1 7793
mp 3907 7794 3947
mp 196 7795 1292
mp 7725 7757 7796
mp 7692 7719 7797
= 582 582
spec 7686 17 1292
mp 7799 7800 7449
intro 7801
mp 7688 7798 7802
mp 7570 7683 7803
mp 7525 7564 7804
= 582 579
= 7337 1
imp 7807 7539
spec 120 582 1292
spec 7808 579 7809
= 1 7319
refl 579
law 7812
subst 7811 579 374 1292 7813
subst 7807 374 579 7814 1292
mp 7806 7810 7815
mp 7521 7805 7816
mp 7515 7516 7817
intro 7818
imp 214 89
spec 569 1 1292
spec 568 5 7821
mp 7820 7822 1292
mp 196 7819 7823
intro 7824
dne 7825
intro 7826
intro 7827
intro 7828
gen 7829
gen 7830
gen 7831
gen 7832
gen 7833
gen 7834
mp 592 7509 7835
intro 7836
imp 1353 89
spec 220 1 1292
spec 219 5 7839
imp 282 274
spec 216 5 1292
spec 7841 1 7842
mp 210 7843 1292
mp 214 7840 7844
imp 1673 131
spec 120 5 1292
spec 7846 1 7847
subst 1353 1 5 1292 1355
mp 114 7848 7849
mp 118 1292 7850
intro 7851
mp 7838 7845 7852
intro 7853
gen 7854
gen 7855
mp 570 7837 7856
intro 7857
+ 5 327
= 7859 137
spec 5380 327 1292
* 5 438
+ 17 7862
= 7863 1
spec 2708 327 2709
subst 7864 328 137 7279 7865
mp 7860 7861 7866
intro 7867
mp 5382 1292 7868
intro 7869
gen 7870
mp 331 7271 7871
intro 7872
dne 7873
intro 7874
gen 7875
gen 7876
gen 7877
gen 7878
mp 567 7858 7879
intro 7880
= 7 137
imp 7882 89
all 7883
imp 7884 89
* 6 374
s 7886
* 7887 1
* 1376 17
s 7889
= 7888 7890
imp 7891 89
all 7892
imp 7893 89
imp 7885 7894
all 7895
imp 7896 89
all 7897
imp 214 378
imp 239 7899
all 7900
* 6 522
s 7902
* 7903 1
* 4409 17
s 7905
= 7904 7906
imp 7907 89
all 7908
imp 7909 89
imp 433 7910
all 7911
imp 7912 89
all 7913
imp 7914 89
imp 7901 7915
imp 369 7916
spec 452 17 1292
spec 7917 5 7918
mp 503 7919 1292
mp 510 7920 1292
= 5 1382
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
imp 1380 7926
imp 7927 89
imp 709 6263
imp 693 7929
all 7930
all 7931
imp 7932 89
imp 7928 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
s 7273
* 437 374
+ 7940 17
* 7939 7941
+ 374 7942
= 7943 472
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
imp 470 7948
imp 7949 89
* 1450 122
s 7951
* 1449 529
+ 7953 137
* 7952 7954
+ 529 7955
= 7956 531
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
imp 528 7961
imp 7962 89
imp 538 7963
imp 521 7964
all 7965
all 7966
imp 7967 89
imp 7950 7968
imp 7969 89
s 318
* 312 137
+ 7972 5
* 7971 7973
+ 137 7974
spec 7936 7975 1292
= 25 437
imp 7977 89
all 7978
imp 7979 89
imp 131 4644
spec 185 5 1292
spec 7981 312 7982
= 138 437
imp 7984 89
all 7985
imp 7986 89
= 123 374
imp 7988 89
all 7989
imp 7990 89
imp 1974 131
imp 7991 7992
= 138 17
imp 7994 89
all 7995
imp 7996 89
imp 118 645
imp 7997 7998
all 7999
spec 135 5 1292
spec 8000 122 8001
spec 7993 312 8002
mp 5785 8003 1292
+ 764 1
= 8005 437
imp 8006 89
all 8007
imp 8008 89
= 138 764
imp 8010 89
all 8011
imp 8012 89
= 1970 1360
imp 8014 89
all 8015
imp 8016 89
+ 1360 1
= 8018 5
imp 8019 89
all 8020
imp 8021 89
imp 8022 1974
imp 8017 8023
= 6066 17
imp 8025 89
all 8026
imp 8027 89
imp 118 6070
imp 8028 8029
all 8030
spec 135 122 1292
spec 8031 3328 8032
spec 8024 312 8033
= 122 3328
imp 3178 1974
spec 120 122 1292
spec 8036 3328 8037
= 1 764
spec 56 122 1292
refl 3328
law 8041
subst 8039 3328 122 8040 8042
mp 8035 8038 8043
mp 8013 8034 8044
= 8018 578
imp 8046 89
all 8047
imp 8048 89
imp 1974 8049
imp 1763 8050
= 226 573
imp 8052 89
all 8053
imp 8054 89
+ 3298 1
= 8056 1066
imp 8057 89
all 8058
imp 8059 89
imp 118 8060
imp 8055 8061
all 8062
= 8056 158
imp 8064 89
all 8065
imp 8066 89
imp 118 8067
imp 503 8068
all 8069
all 8070
spec 167 51 1292
spec 8071 178 8072
spec 8063 122 8073
spec 8051 122 8074
mp 1759 8075 1772
spec 102 122 1292
mp 5364 8076 8077
mp 8009 8045 8078
mp 7987 8004 8079
mp 7980 7983 8080
mp 470 1292 8081
* 1 7973
+ 8083 137
* 8084 313
+ 8085 5
= 7975 8086
spec 7945 8084 1292
s 480
* 8089 7941
+ 374 8090
* 1 7941
+ 8092 374
* 8093 438
+ 8094 17
= 8091 8095
s 7147
* 1375 522
+ 8098 5
* 8097 8099
+ 522 8100
* 1 8099
+ 8102 522
* 8103 1376
+ 8104 5
= 8101 8105
all 8106
s 7166
* 1449 17
+ 8109 5
* 8108 8110
+ 17 8111
* 1 8110
+ 8113 17
* 8114 1450
+ 8115 5
= 8112 8116
all 8117
all 8118
spec 465 312 1292
spec 8119 137 8120
spec 8107 5 8121
spec 8096 1 8122
mp 8087 8088 8123
intro 8124
mp 7947 8082 8125
intro 8126
mp 7950 1292 8127
= 7213 7955
imp 8129 89
all 8130
imp 8131 89
* 784 1
= 8133 5
imp 8134 89
all 8135
imp 8136 89
+ 700 5
= 8138 790
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
imp 788 8143
imp 8144 89
imp 8137 8145
imp 797 8146
+ 8098 122
* 7890 8148
* 5012 1
= 8150 5
imp 8151 89
all 8152
imp 8153 89
+ 939 5
= 8155 5595
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
imp 5594 8160
imp 8161 89
imp 8154 8162
imp 5602 8163
all 8164
* 1469 1
= 8166 5
imp 8167 89
all 8168
imp 8169 89
+ 1474 5
= 8171 1476
imp 8172 89
all 8173
imp 8174 89
imp 8175 89
imp 1473 8176
imp 8177 89
imp 8170 8178
imp 1483 8179
all 8180
all 8181
= 1566 472
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
imp 470 8187
imp 8188 89
+ 1566 5
= 8190 472
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
imp 470 8195
imp 8196 89
imp 484 8197
imp 8189 8198
all 8199
all 8200
all 8201
spec 498 522 1292
spec 8202 374 8203
spec 8182 5 8204
spec 8165 1 8205
spec 8147 8149 8206
mp 538 8207 1292
= 7213 7952
imp 8209 89
all 8210
imp 8211 89
* 989 529
s 8213
* 8214 137
s 8215
= 8133 8216
imp 8217 89
all 8218
imp 8219 89
* 8216 5
= 8133 8221
imp 8222 89
all 8223
imp 8224 89
imp 8220 8225
= 8150 17
imp 8227 89
all 8228
imp 8229 89
= 8150 69
imp 8231 89
all 8232
imp 8233 89
imp 8230 8234
all 8235
spec 259 7887 1292
spec 8236 7890 8237
spec 8226 8148 8238
= 7 522
imp 8240 89
all 8241
imp 8242 89
* 6 529
s 8244
* 8245 1
= 8246 8216
imp 8247 89
all 8248
imp 8249 89
imp 8243 8250
spec 8251 5 1292
mp 521 8252 1292
mp 8212 8239 8253
mp 8132 8208 8254
intro 8255
intro 8256
gen 8257
gen 8258
mp 7967 8128 8259
intro 8260
mp 7970 7976 8261
intro 8262
mp 7938 1292 8263
intro 8264
gen 8265
mp 7898 7921 8266
intro 8267
dne 8268
intro 8269
intro 8270
intro 8271
gen 8272
gen 8273
gen 8274
gen 8275
mp 562 7881 8276
intro 8277
mp 470 1292 1292
intro 8279
intro 8280
mp 478 1292 8281
intro 8282
dne 8283
mp 470 1292 8284
mp 476 1292 1292
intro 8286
intro 8287
mp 478 1292 8288
intro 8289
dne 8290
+ 522 17
= 8292 1382
imp 8293 89
all 8294
imp 8295 89
= 7147 17
imp 8297 89
all 8298
+ 1455 137
= 2044 8300
imp 8301 89
all 8302
imp 8303 89
* 8 1376
+ 8305 122
= 8292 8306
spec 8302 8 1292
* 18 1450
+ 8309 137
= 6309 8310
* 5 1376
+ 8312 122
= 1 529
refl 522
law 8315
subst 8314 522 8313 1292 8316
* 17 1450
+ 8318 137
+ 8319 1
= 8320 8310
* 1450 5
= 1 8322
refl 7147
law 8324
subst 8323 7147 17 1292 8325
subst 3181 17 7147 8326 3189
+ 8319 8322
= 8328 1
* 137 374
* 1 8330
* 5 8330
* 5 374
+ 8333 122
+ 8332 8334
+ 5 8335
+ 2772 8336
+ 8331 8337
+ 1 8338
= 1 8310
= 8310 1
+ 8332 8333
+ 5 8342
+ 2772 8343
+ 8331 8344
+ 1 8345
+ 8346 122
* 374 522
* 5 8348
* 5 522
* 17 8348
* 17 522
+ 8351 8352
+ 17 8353
+ 8350 8354
+ 8349 8355
+ 5 8356
+ 8357 137
= 8358 1
+ 8345 122
+ 1 8360
+ 8356 137
+ 5 8362
= 8363 8
= 8362 1
+ 8344 122
+ 8331 8366
+ 8355 137
+ 8349 8368
+ 8349 1
= 8369 8370
= 8368 1
+ 8343 122
+ 2772 8373
+ 8354 137
+ 8350 8375
+ 8350 1
= 8376 8377
= 8375 1
+ 8342 122
+ 5 8380
+ 8353 137
+ 17 8382
= 8383 25
+ 8353 1
+ 8352 1
+ 8351 8386
= 8385 8387
* 522 529
* 122 8389
+ 8390 5
+ 8391 1
+ 8390 8
= 8392 8393
all 8394
spec 23 8332 1292
spec 8395 8333 8396
spec 8388 122 8397
refl 8381
law 8399
subst 8384 8380 8335 8398 8400
+ 8354 1
+ 17 8385
= 8402 8403
spec 2651 8342 2652
spec 8404 122 8405
subst 8379 8381 8336 8401 8406
refl 8374
law 8408
subst 8378 8373 8336 8407 8409
+ 8355 1
+ 8350 8402
= 8411 8412
* 17 529
+ 8414 5
+ 8415 1
+ 8414 8
= 8416 8417
all 8418
spec 23 2772 1292
spec 8419 8343 8420
spec 8413 122 8421
subst 8372 8374 8337 8410 8422
refl 8367
law 8424
subst 8371 8366 8337 8423 8425
+ 8356 1
+ 8349 8411
= 8427 8428
* 17 8389
+ 8430 5
+ 8431 1
+ 8430 8
= 8432 8433
all 8434
spec 23 8331 1292
spec 8435 8344 8436
spec 8429 122 8437
subst 8365 8367 8338 8426 8438
refl 8361
law 8440
subst 8364 8360 8338 8439 8441
+ 8357 1
+ 5 8427
= 8443 8444
spec 23 1 1292
spec 22 8345 8446
spec 8445 122 8447
subst 8359 8361 8339 8442 8448
= 8310 2640
= 8309 1
+ 8330 374
+ 51 8452
* 13 8453
+ 5 17
+ 8348 522
+ 51 8456
* 8455 8457
= 8458 1
+ 8331 2772
+ 1 8460
+ 8461 8343
+ 8349 8350
+ 5 8463
+ 8464 8354
= 8465 1
+ 8460 8343
+ 1 8467
+ 8463 8354
+ 5 8469
= 8470 8
+ 8463 1
+ 8349 8377
= 8472 8473
spec 8435 2772 8436
spec 8474 8343 8475
refl 8468
law 8477
subst 8471 8467 8345 8476 8478
+ 8464 1
+ 5 8472
= 8480 8481
spec 22 8460 8446
spec 8482 8343 8483
subst 8466 8468 8346 8479 8484
* 1 8453
* 5 8453
+ 8486 8487
* 5 8457
* 17 8457
+ 8489 8490
= 8491 1
+ 8461 8487
+ 8464 8490
= 8494 8480
= 8490 1
* 5 8452
+ 2892 8497
* 17 51
* 17 8456
+ 8499 8500
= 8501 1
+ 5 8497
+ 17 8500
= 8504 25
+ 8348 1
* 17 8506
+ 8351 70
= 8507 8508
* 122 8
+ 158 248
= 8510 8511
all 8512
spec 74 5 1292
spec 8513 8330 8514
spec 8509 374 8515
refl 8503
law 8517
subst 8505 8497 8342 8516 8518
+ 1 8500
= 8501 8520
spec 53 5 1292
refl 8498
law 8523
subst 8521 2892 5 8522 8524
subst 8502 8503 8343 8519 8525
* 17 226
+ 8499 70
= 8527 8528
spec 8513 51 8514
spec 8529 8452 8530
subst 8496 8498 8343 8526 8531
refl 8493
law 8533
subst 8495 8487 8343 8532 8534
+ 1 8490
= 8491 8536
= 8489 1
* 1 8452
+ 52 8539
* 5 8456
+ 2892 8541
= 8542 1
+ 1 8539
+ 5 8541
= 8545 8
* 5 8506
+ 8349 59
= 8547 8548
spec 73 8330 2902
spec 8549 374 8550
refl 8544
law 8552
subst 8546 8539 8460 8551 8553
+ 1 8541
= 8542 8555
refl 8540
law 8557
subst 8556 52 1 2910 8558
subst 8543 8544 8461 8554 8559
spec 2917 8452 2918
subst 8538 8540 8461 8560 8561
refl 8488
law 8563
subst 8537 8486 8461 8562 8564
subst 8492 8493 8462 8535 8565
* 8455 1
+ 59 70
= 8567 8568
spec 80 1 1292
spec 79 5 8570
spec 8569 8453 8571
subst 8459 8488 8462 8566 8572
subst 8459 8462 8346 8485 8573
* 13 1376
* 8455 1450
= 8576 8567
= 1450 1
+ 8452 51
+ 8456 51
= 8580 1
+ 51 374
+ 8330 8582
+ 8348 226
+ 51 8506
= 8584 8585
+ 8389 8
+ 8389 1
+ 5 8588
= 8587 8589
all 8590
spec 34 8330 1292
spec 8591 51 8592
spec 8586 374 8593
+ 8330 2838
+ 522 51
+ 8348 8596
= 8597 8506
+ 1 522
= 6066 8599
spec 15 374 1292
spec 8600 51 8601
refl 8595
law 8603
subst 8598 2838 8582 8602 8604
+ 8456 1
+ 8348 6066
= 8606 8607
+ 8389 5
+ 8609 1
= 8610 8587
all 8611
spec 23 8330 1292
spec 8612 374 8613
spec 8608 51 8614
subst 8581 8595 8583 8605 8615
subst 8581 8583 8453 8594 8616
s 8452
= 1 8580
+ 8452 0
s 8620
+ 8456 0
s 8622
= 8623 203
add0 8452
law 8625
refl 8621
law 8627
subst 8624 8620 8452 8626 8628
addS 8452 0
law 8630
subst 8581 8621 8618 8629 8631
refl 8579
law 8633
subst 8619 8579 8618 8632 8634
= 1450 203
= 1449 1
* 2826 374
* 8582 522
= 8639 1
+ 374 8330
spec 8600 8330 8601
+ 1360 8330
+ 1434 8348
+ 1 8348
= 8644 8645
spec 56 374 1292
refl 8643
law 8648
subst 8646 1360 374 8647 8649
* 8582 1
+ 55 848
= 8651 8652
spec 2817 137 2818
spec 8653 374 8654
subst 8640 8643 8641 8650 8655
subst 8640 8641 8452 8642 8656
* 1 522
= 1449 8658
= 573 1
= 1 2838
= 2838 1
+ 137 0
s 8663
= 2346 203
add0 137
law 8666
refl 8664
law 8668
subst 8665 8663 137 8667 8669
addS 137 0
law 8671
subst 8662 8664 571 8670 8672
refl 2637
law 8674
subst 8661 2637 571 8673 8675
subst 8660 2637 2826 2844 8676
refl 1375
law 8678
subst 8659 571 2826 8677 8679
subst 8637 8638 8452 8657 8680
refl 1376
law 8682
subst 8636 1375 8452 8681 8683
subst 8578 8618 8579 8635 8684
subst 8578 8579 8453 8617 8685
refl 8575
law 8687
subst 8577 1376 8453 8686 8688
= 8309 1455
spec 2708 1 2709
refl 8305
law 8692
subst 8690 8 13 8691 8693
subst 8451 8575 8454 8689 8694
subst 8451 8454 8346 8574 8695
refl 8306
law 8697
subst 8450 8305 8346 8696 8698
subst 8341 8347 8339 8449 8699
subst 8340 8306 8339 8700 8698
+ 8336 8461
+ 8352 137
+ 8351 8703
+ 17 8704
+ 8705 8464
= 8706 1
+ 2772 8335
+ 8331 8708
+ 1 8709
+ 5 8710
+ 8350 8704
+ 8349 8712
+ 5 8713
+ 17 8714
= 8715 1
+ 5 8709
+ 1 8717
+ 17 8713
+ 5 8719
= 8720 8
= 8719 1
+ 5 8708
+ 8331 8723
+ 17 8712
+ 8349 8725
= 8726 8370
+ 17 8377
+ 8350 25
= 8728 8729
spec 2631 2772 2632
spec 8730 8335 8731
refl 8724
law 8733
subst 8727 8723 8337 8732 8734
+ 17 8370
+ 8349 25
= 8736 8737
spec 2631 8331 2632
spec 8738 8708 8739
subst 8722 8724 8338 8735 8740
refl 8718
law 8742
subst 8721 8717 8338 8741 8743
spec 2631 1 2632
spec 32 8709 8745
subst 8716 8718 8339 8744 8746
+ 8335 8461
+ 5 8748
+ 8704 8464
+ 17 8750
= 8751 25
= 8750 1
+ 2772 8334
+ 8331 8754
+ 1 8755
+ 8332 8756
+ 8350 8703
+ 8349 8758
+ 5 8759
+ 8351 8760
= 8761 1
+ 8332 8755
+ 1 8763
+ 8351 8759
+ 5 8765
= 8766 8
= 8765 1
+ 8332 8754
+ 8331 8769
+ 8351 8758
+ 8349 8771
= 8772 8370
+ 8351 8377
+ 8351 1
+ 8350 8775
= 8774 8776
+ 8390 1
+ 5 8778
= 8393 8779
all 8780
spec 34 8332 1292
spec 8781 2772 8782
spec 8777 8334 8783
refl 8770
law 8785
subst 8773 8769 8708 8784 8786
+ 8351 8370
+ 8349 8775
= 8788 8789
spec 8781 8331 8782
spec 8790 8754 8791
subst 8768 8770 8709 8787 8792
refl 8764
law 8794
subst 8767 8763 8709 8793 8795
+ 8351 8
+ 5 8775
= 8797 8798
spec 8781 1 8782
spec 8799 8755 8800
subst 8762 8764 8710 8796 8801
+ 8334 8461
+ 8332 8803
+ 8703 8464
+ 8351 8805
= 8806 8775
= 8805 1
+ 2772 122
+ 8331 8809
+ 1 8810
+ 8333 8811
+ 8350 137
+ 8349 8813
+ 5 8814
+ 8352 8815
= 8816 1
+ 8333 8810
+ 1 8818
+ 8352 8814
+ 5 8820
= 8821 8
= 8820 1
+ 8333 8809
+ 8331 8824
+ 8352 8813
+ 8349 8826
= 8827 8370
+ 8352 8377
+ 8350 8386
= 8829 8830
* 122 529
+ 8832 8
+ 8832 1
+ 5 8834
= 8833 8835
all 8836
spec 34 8333 1292
spec 8837 2772 8838
spec 8831 122 8839
refl 8825
law 8841
subst 8828 8824 8754 8840 8842
+ 8352 8370
+ 8349 8386
= 8844 8845
spec 8837 8331 8838
spec 8846 8809 8847
subst 8823 8825 8755 8843 8848
refl 8819
law 8850
subst 8822 8818 8755 8849 8851
+ 8352 8
+ 5 8386
= 8853 8854
spec 8837 1 8838
spec 8855 8810 8856
subst 8817 8819 8756 8852 8857
+ 122 8461
+ 8333 8859
+ 137 8464
+ 8352 8861
= 8862 8386
= 8861 1
+ 122 8460
+ 1 8865
+ 137 8463
+ 5 8867
= 8868 8
= 8867 1
+ 122 2772
+ 8331 8871
+ 137 8350
+ 8349 8873
= 8874 8370
spec 2641 2772 2642
refl 8872
law 8877
subst 8875 8871 8809 8876 8878
+ 137 8370
+ 8349 138
= 8880 8881
spec 2700 8331 2701
spec 8882 2772 8883
subst 8870 8872 8810 8879 8884
refl 8866
law 8886
subst 8869 8865 8810 8885 8887
spec 2700 1 2701
spec 2833 8460 8889
subst 8864 8866 8811 8888 8890
refl 8860
law 8892
subst 8863 8859 8811 8891 8893
+ 8703 1
+ 8352 138
= 8895 8896
+ 8832 5
+ 8898 1
= 8899 8833
all 8900
spec 23 8333 1292
spec 8901 122 8902
spec 8897 8461 8903
subst 8808 8860 8812 8894 8904
subst 8808 8812 8756 8858 8905
refl 8804
law 8907
subst 8807 8803 8756 8906 8908
+ 8704 1
+ 8351 8895
= 8910 8911
spec 8395 8334 8396
spec 8912 8461 8913
subst 8753 8804 8757 8909 8914
subst 8753 8757 8710 8802 8915
refl 8749
law 8917
subst 8752 8748 8710 8916 8918
+ 8705 1
+ 17 8910
= 8920 8921
spec 2651 8335 2652
spec 8922 8461 8923
subst 8707 8749 8711 8919 8924
subst 8707 8711 8339 8747 8925
+ 8336 7147
+ 8705 8322
= 8928 8920
= 8322 1
* 8453 1
* 8457 5
= 8932 1
* 8452 1
+ 55 8934
* 8456 5
+ 879 8936
= 8937 1
+ 1 8934
+ 5 8936
= 8940 8
= 8936 1
* 8330 1
+ 8943 848
* 8348 5
+ 8945 5985
= 8946 1
+ 8331 848
+ 8349 5985
= 8949 8370
= 1881 8658
spec 66 374 1292
spec 8951 1 8952
refl 8948
law 8954
subst 8950 848 2772 8953 8955
+ 1 5985
= 8946 8957
= 8945 1
* 137 2772
* 374 8350
= 8961 1
* 2742 374
* 8333 1
* 5 848
= 8964 8965
spec 86 1 1292
spec 85 137 8967
spec 8966 374 8968
* 740 374
* 2764 522
= 8971 8658
refl 8970
law 8973
subst 8972 740 2742 2775 8974
= 1 8971
* 2764 1
* 374 59
= 8977 8978
spec 5989 1 5990
spec 8979 374 8980
subst 8976 8970 8960 8981 8974
subst 8962 8970 8963 8975 8982
subst 8962 8963 8331 8969 8983
* 137 848
* 374 5985
= 8986 848
refl 8985
law 8988
subst 8987 848 2772 8953 8989
* 8348 1
* 374 1881
= 8991 8992
spec 5989 374 5990
spec 8993 1 8994
subst 8959 8985 8960 8990 8995
subst 8959 8960 8331 8984 8996
refl 8944
law 8998
subst 8958 8943 8331 8997 8999
subst 8947 8948 8460 8956 9000
* 8456 1
+ 8991 1881
= 9002 9003
* 8609 1
* 8389 1
+ 9006 59
= 9005 9007
all 9008
spec 80 8330 1292
spec 9009 374 9010
spec 9004 1 9011
subst 8942 8944 8460 9001 9012
refl 8939
law 9014
subst 8941 8934 8460 9013 9015
+ 1 8936
= 8937 9017
refl 8935
law 9019
subst 9018 55 1 2806 9020
subst 8938 8939 8461 9016 9021
* 8457 1
+ 55 9002
= 9023 9024
spec 2817 8452 2818
spec 9025 1 9026
subst 8933 8935 8461 9022 9027
= 8322 64
subst 9029 1376 8453 8686 8325
subst 8930 8931 8461 9028 9030
refl 8927
law 9032
subst 8929 7147 8461 9031 9033
+ 1 8322
= 8328 9035
= 8319 1
= 8319 2640
= 8318 1
= 8318 70
refl 8312
law 9041
subst 9040 1376 8453 8686 9042
subst 9039 8487 8343 8532 9043
refl 8313
law 9045
subst 9038 8312 8343 9044 9046
subst 9037 8373 8336 8407 9047
+ 8313 7147
refl 9049
law 9050
subst 9036 8313 8336 9048 9051
subst 8329 8927 8702 9034 9052
subst 8329 8702 8339 8926 9053
subst 8329 8339 8306 8701 9054
subst 8321 7147 17 8327 9055
subst 8311 8313 522 8317 9056
mp 8307 8308 9057
intro 9058
mp 8304 1292 9059
intro 9060
gen 9061
mp 8299 1292 9062
intro 9063
dne 9064
mp 8296 1292 9065
intro 9066
gen 9067
mp 475 8291 9068
intro 9069
dne 9070
mp 489 8285 9071
intro 9072
intro 9073
intro 9074
gen 9075
gen 9076
gen 9077
gen 9078
gen 9079
mp 499 8278 9080
intro 9081
* 137 122
+ 9083 17
* 676 9084
+ 122 9085
= 9086 1
* 1 2768
* 17 122
* 1 9089
* 122 122
* 17 9091
* 1 9092
+ 17 9089
+ 5 9094
+ 9093 9095
+ 9090 9096
+ 9088 9097
+ 64 9098
* 5 9084
+ 9100 122
* 9101 571
+ 9102 17
= 1 9103
= 9103 1
+ 9093 9094
+ 9090 9106
+ 9088 9107
+ 64 9108
+ 9109 5
* 5 17
* 17 137
* 5 9112
* 122 137
* 5 9114
* 137 137
* 122 9116
* 5 9117
+ 122 9114
+ 9118 9119
+ 9115 9120
+ 9113 9121
+ 9111 9122
+ 9123 17
= 9124 1
+ 9108 5
+ 64 9126
+ 9122 17
+ 9111 9128
+ 9111 1
= 9129 9130
= 9128 1
+ 9107 5
+ 9088 9133
+ 9121 17
+ 9113 9135
+ 9113 1
= 9136 9137
= 9135 1
+ 9106 5
+ 9090 9140
+ 9120 17
+ 9115 9142
+ 9115 1
= 9143 9144
= 9142 1
+ 9094 5
+ 9093 9147
+ 9119 17
+ 9118 9149
+ 9118 1
= 9150 9151
= 9149 1
+ 5 9089
+ 17 9154
+ 122 25
+ 17 123
= 9156 9157
spec 2834 5 2835
spec 9158 9089 9159
+ 9089 5
+ 17 9161
+ 9114 17
+ 122 9163
= 9164 123
+ 9114 1
+ 1 9114
= 9166 9167
spec 15 9089 1292
spec 9168 5 9169
refl 9162
law 9171
subst 9165 9161 9154 9170 9172
+ 9119 1
+ 122 9166
= 9174 9175
spec 2853 9089 2854
spec 9176 5 9177
subst 9153 9162 9155 9173 9178
subst 9153 9155 9095 9160 9179
refl 9148
law 9181
subst 9152 9147 9095 9180 9182
+ 9120 1
+ 9118 9174
= 9184 9185
* 374 374
* 137 9187
* 17 9188
+ 9189 5
+ 9190 1
+ 9189 8
= 9191 9192
all 9193
spec 23 9093 1292
spec 9194 9094 9195
spec 9186 5 9196
subst 9146 9148 9096 9183 9197
refl 9141
law 9199
subst 9145 9140 9096 9198 9200
+ 9121 1
+ 9115 9184
= 9202 9203
* 17 8330
+ 9205 5
+ 9206 1
+ 9205 8
= 9207 9208
all 9209
spec 23 9090 1292
spec 9210 9106 9211
spec 9204 5 9212
subst 9139 9141 9097 9201 9213
refl 9134
law 9215
subst 9138 9133 9097 9214 9216
+ 9122 1
+ 9113 9202
= 9218 9219
* 122 374
* 17 9221
+ 9222 5
+ 9223 1
+ 9222 8
= 9224 9225
all 9226
spec 23 9088 1292
spec 9227 9107 9228
spec 9220 5 9229
subst 9132 9134 9098 9217 9230
refl 9127
law 9232
subst 9131 9126 9098 9231 9233
+ 9123 1
+ 9111 9218
= 9235 9236
+ 9161 1
+ 9089 8
= 9238 9239
all 9240
spec 23 64 1292
spec 9241 9108 9242
spec 9237 5 9243
subst 9125 9127 9099 9234 9244
= 9103 42
= 9102 1
+ 9090 17
+ 64 9248
* 9249 2623
+ 9115 122
+ 9111 9251
* 9252 2826
= 9253 1
+ 64 9088
+ 9255 9107
+ 9111 9113
+ 9257 1
+ 9111 9137
= 9258 9259
spec 9241 9088 9242
spec 9260 9107 9261
* 64 2623
* 9248 2623
+ 9263 9264
* 9111 2826
* 9251 2826
+ 9266 9267
= 9268 1
+ 9255 9264
+ 9257 9267
= 9271 9258
= 9267 1
+ 9090 9093
+ 9274 9094
+ 9115 9118
+ 9276 1
+ 9115 9151
= 9277 9278
spec 9210 9093 9211
spec 9279 9094 9280
* 9090 2623
* 17 2623
+ 9282 9283
* 9115 2826
* 122 2826
+ 9285 9286
= 9287 1
+ 9274 9283
+ 9276 9286
= 9290 9277
= 9286 1
+ 8499 9089
* 122 51
+ 9294 9114
= 9295 9167
spec 53 17 1292
refl 9293
law 9298
subst 9296 8499 17 9297 9299
* 122 226
+ 9294 248
= 9301 9302
* 137 8
+ 3495 740
= 9304 9305
all 9306
spec 74 17 1292
spec 9307 51 9308
spec 9303 122 9309
subst 9292 9293 9094 9300 9310
refl 9289
law 9312
subst 9291 9283 9094 9311 9313
+ 1 9286
= 9287 9315
= 9285 1
* 9090 51
* 9090 122
+ 9318 9319
* 9115 51
* 9115 137
+ 9321 9322
= 9323 1
+ 9090 9319
+ 9115 9322
= 9326 9144
= 9322 1
* 9089 122
* 1 9329
* 9114 137
* 5 9331
= 9332 59
* 9114 1
* 122 740
= 9334 9335
= 5972 5967
all 9337
spec 86 17 1292
spec 9338 122 9339
spec 9336 122 9340
refl 9330
law 9342
subst 9333 9329 9092 9341 9343
* 9115 1
* 5 9334
= 9345 9346
spec 85 9089 8967
spec 9347 122 9348
subst 9328 9330 9093 9344 9349
refl 9325
law 9351
subst 9327 9319 9093 9350 9352
+ 1 9322
= 9323 9354
spec 53 9090 1292
refl 9320
law 9357
subst 9355 9318 9090 9356 9358
subst 9324 9325 9274 9353 9359
* 9115 226
+ 9321 9345
= 9361 9362
* 9205 8
* 9205 5
* 9205 1
+ 9365 9366
= 9364 9367
all 9368
spec 74 9090 1292
spec 9369 51 9370
spec 9363 122 9371
subst 9317 9320 9274 9360 9372
refl 9284
law 9374
subst 9316 9282 9274 9373 9375
subst 9288 9289 9275 9314 9376
* 9251 1
+ 9345 248
= 9378 9379
* 9206 1
+ 9366 59
= 9381 9382
all 9383
spec 80 9090 1292
spec 9384 17 9385
spec 9380 2623 9386
subst 9273 9284 9275 9377 9387
subst 9273 9275 9107 9281 9388
refl 9270
law 9390
subst 9272 9264 9107 9389 9391
+ 1 9267
= 9268 9393
= 9266 1
* 64 51
* 64 122
+ 9396 9397
* 9111 51
* 9111 137
+ 9399 9400
= 9401 1
+ 64 9397
+ 9111 9400
= 9404 9130
* 9111 1
* 5 70
= 9406 9407
spec 85 5 8967
spec 9408 122 9409
refl 9403
law 9411
subst 9405 9397 9088 9410 9412
+ 1 9400
= 9401 9414
spec 53 64 1292
refl 9398
law 9417
subst 9415 9396 64 9416 9418
subst 9402 9403 9255 9413 9419
* 9111 226
+ 9399 9406
= 9421 9422
* 9089 8
* 9089 5
* 9089 1
+ 9425 9426
= 9424 9427
all 9428
spec 74 64 1292
spec 9429 51 9430
spec 9423 122 9431
subst 9395 9398 9255 9420 9432
refl 9265
law 9434
subst 9394 9263 9255 9433 9435
subst 9269 9270 9256 9392 9436
* 9252 1
+ 9406 9378
= 9438 9439
* 9161 1
+ 9426 59
= 9441 9442
all 9443
spec 80 64 1292
spec 9444 9248 9445
spec 9440 2623 9446
subst 9254 9265 9256 9437 9447
subst 9254 9256 9109 9262 9448
* 9249 293
* 9252 571
= 9451 9438
= 571 1
= 1 2637
= 2637 1
+ 122 0
s 9456
= 8664 203
add0 122
law 9459
refl 9457
law 9461
subst 9458 9456 122 9460 9462
addS 122 0
law 9464
subst 9455 9457 293 9463 9465
refl 2635
law 9467
subst 9454 2635 293 9466 9468
subst 9453 2635 2623 2643 9469
refl 9450
law 9471
subst 9452 293 2623 9470 9472
* 1 571
= 9102 9474
= 9101 1
+ 64 9090
+ 9477 17
+ 9111 9115
+ 9479 1
+ 9111 9144
= 9480 9481
spec 9241 9090 9242
spec 9482 17 9483
= 9101 6309
= 9100 1
* 1 9154
* 5 25
+ 9111 59
= 9488 9489
spec 73 5 2902
spec 9490 9089 9491
= 9100 59
= 9084 1
= 9084 42
= 740 2742
spec 66 122 1292
spec 9496 17 9497
refl 455
law 9499
subst 9495 358 9089 9498 9500
subst 9494 9161 9154 9170 9501
refl 458
law 9503
subst 9493 455 9154 9502 9504
subst 9486 9487 9477 9492 9505
refl 459
law 9507
subst 9485 458 9477 9506 9508
subst 9476 9478 9249 9484 9509
refl 460
law 9511
subst 9475 459 9249 9510 9512
subst 9247 9450 9250 9473 9513
subst 9247 9250 9109 9449 9514
refl 461
law 9516
subst 9246 460 9109 9515 9517
subst 9105 9110 9099 9245 9518
subst 9104 461 9099 9519 9517
+ 9093 9154
+ 9090 9521
+ 9088 9522
+ 64 9523
+ 17 9524
+ 17 9114
+ 9118 9526
+ 9115 9527
+ 9113 9528
+ 9111 9529
+ 122 9530
= 9531 1
+ 17 9523
+ 64 9533
+ 122 9529
+ 9111 9535
= 9536 9130
= 9535 1
+ 17 9522
+ 9088 9539
+ 122 9528
+ 9113 9541
= 9542 9137
= 9541 1
+ 17 9521
+ 9090 9545
+ 122 9527
+ 9115 9547
= 9548 9144
= 9547 1
+ 9093 9155
+ 122 9526
+ 9118 9552
= 9553 9151
refl 9551
law 9555
subst 9554 9155 9095 9160 9556
+ 122 9151
+ 9118 123
= 9558 9559
spec 2834 9093 2835
spec 9560 9154 9561
subst 9550 9551 9096 9557 9562
refl 9546
law 9564
subst 9549 9545 9096 9563 9565
+ 122 9144
+ 9115 123
= 9567 9568
spec 2834 9090 2835
spec 9569 9521 9570
subst 9544 9546 9097 9566 9571
refl 9540
law 9573
subst 9543 9539 9097 9572 9574
+ 122 9137
+ 9113 123
= 9576 9577
spec 2834 9088 2835
spec 9578 9522 9579
subst 9538 9540 9098 9575 9580
refl 9534
law 9582
subst 9537 9533 9098 9581 9583
+ 122 9130
+ 9111 123
= 9585 9586
spec 2834 64 2835
spec 9587 9523 9588
subst 9532 9534 9099 9584 9589
= 9086 123
= 9085 1
+ 1 2781
+ 51 9593
* 9594 9154
* 5 137
+ 5 9596
+ 51 9597
* 9598 9526
= 9599 1
+ 9088 9274
+ 64 9601
+ 9154 9602
+ 9113 9276
+ 9111 9604
+ 9526 9605
= 9606 1
+ 9093 9089
+ 9090 9608
+ 9088 9609
+ 64 9610
+ 5 9611
+ 9118 9114
+ 9115 9613
+ 9113 9614
+ 9111 9615
+ 17 9616
= 9617 1
+ 5 9610
+ 64 9619
+ 17 9615
+ 9111 9621
= 9622 9130
= 9621 1
+ 5 9609
+ 9088 9625
+ 17 9614
+ 9113 9627
= 9628 9137
= 9627 1
+ 5 9608
+ 9090 9631
+ 17 9613
+ 9115 9633
= 9634 9144
+ 17 9151
+ 9118 25
= 9636 9637
spec 2631 9093 2632
spec 9638 9089 9639
refl 9632
law 9641
subst 9635 9631 9521 9640 9642
+ 17 9144
+ 9115 25
= 9644 9645
spec 2631 9090 2632
spec 9646 9608 9647
subst 9630 9632 9522 9643 9648
refl 9626
law 9650
subst 9629 9625 9522 9649 9651
+ 17 9137
+ 9113 25
= 9653 9654
spec 2631 9088 2632
spec 9655 9609 9656
subst 9624 9626 9523 9652 9657
refl 9620
law 9659
subst 9623 9619 9523 9658 9660
+ 17 9130
+ 9111 25
= 9662 9663
spec 2631 64 2632
spec 9664 9610 9665
subst 9618 9620 9524 9661 9666
+ 9089 9602
+ 5 9668
+ 9114 9605
+ 17 9670
= 9671 25
= 9670 1
+ 9089 9601
+ 64 9674
+ 9114 9604
+ 9111 9676
= 9677 9130
= 9676 1
+ 9089 9274
+ 9088 9680
+ 9114 9276
+ 9113 9682
= 9683 9137
= 9682 1
+ 9089 9093
+ 9090 9686
+ 9114 9118
+ 9115 9688
= 9689 9144
spec 9168 9093 9169
refl 9687
law 9692
subst 9690 9686 9608 9691 9693
+ 9114 9144
+ 9115 9166
= 9695 9696
+ 8330 8
+ 8330 1
+ 5 9699
= 9698 9700
all 9701
spec 34 9089 1292
spec 9702 9090 9703
spec 9697 9093 9704
subst 9685 9687 9609 9694 9705
refl 9681
law 9707
subst 9684 9680 9609 9706 9708
+ 9114 9137
+ 9113 9166
= 9710 9711
spec 9702 9088 9703
spec 9712 9274 9713
subst 9679 9681 9610 9709 9714
refl 9675
law 9716
subst 9678 9674 9610 9715 9717
+ 9114 9130
+ 9111 9166
= 9719 9720
spec 9702 64 9703
spec 9721 9601 9722
subst 9673 9675 9611 9718 9723
refl 9669
law 9725
subst 9672 9668 9611 9724 9726
+ 9526 1
+ 17 9166
= 9728 9729
spec 2651 9089 2652
spec 9730 9602 9731
subst 9607 9669 9612 9727 9732
subst 9607 9612 9524 9667 9733
* 51 9154
* 9593 9154
+ 9735 9736
* 51 9526
* 9597 9526
+ 9738 9739
= 9740 1
+ 9154 9736
+ 9526 9739
= 9743 9728
= 9739 1
+ 9088 9093
+ 9477 9746
+ 9113 9118
+ 9479 9748
= 9749 1
+ 9090 9746
+ 64 9751
+ 9115 9748
+ 9111 9753
= 9754 9130
+ 9115 9137
+ 9113 9144
= 9756 9757
+ 9205 1
+ 5 9759
= 9208 9760
all 9761
spec 34 9090 1292
spec 9762 9088 9763
spec 9758 9093 9764
refl 9752
law 9766
subst 9755 9751 9601 9765 9767
spec 9482 9746 9483
subst 9750 9752 9602 9768 9769
* 2781 9154
+ 9487 9771
* 5 9526
* 9596 9526
+ 9773 9774
= 9775 1
+ 9477 9771
+ 9479 9774
= 9778 9480
= 9774 1
* 2781 5
* 2781 9089
+ 9781 9782
* 9596 17
* 9596 9114
+ 9784 9785
= 9786 1
+ 9088 9782
+ 9113 9785
= 9789 9137
= 9785 1
* 122 9089
* 1 9792
* 137 9114
* 5 9794
= 9795 59
= 9794 1
* 358 122
* 9083 137
= 9799 2742
refl 9798
law 9801
subst 9800 358 9089 9498 9802
= 1 9799
* 9083 1
* 137 248
= 9805 9806
all 8979
spec 86 122 1292
spec 9808 17 9809
spec 9807 122 9810
subst 9804 9798 9792 9811 9802
subst 9797 9798 9329 9803 9812
subst 9797 9329 9092 9341 9813
refl 9793
law 9815
subst 9796 9792 9092 9814 9816
* 9596 1
* 5 740
= 9818 9819
spec 85 122 8967
spec 9820 9089 9821
subst 9791 9793 9093 9817 9822
refl 9788
law 9824
subst 9790 9782 9093 9823 9825
+ 1 9785
= 9786 9827
= 9784 1
* 1 158
* 5 156
= 9831 59
spec 9496 5 9497
refl 9830
law 9834
subst 9832 158 2768 9833 9835
spec 9820 5 9821
subst 9829 9830 9088 9836 9837
refl 9783
law 9839
subst 9828 9781 9088 9838 9840
subst 9787 9788 9746 9826 9841
* 9596 25
+ 9784 9818
= 9843 9844
* 17 374
* 9846 8
* 9846 5
* 9846 1
+ 9848 9849
= 9847 9850
all 9851
spec 74 2781 1292
spec 9852 5 9853
spec 9845 9089 9854
subst 9780 9783 9746 9842 9855
refl 9777
law 9857
subst 9779 9771 9746 9856 9858
+ 1 9774
= 9775 9860
refl 9772
law 9862
subst 9861 9487 9477 9492 9863
subst 9776 9777 9747 9859 9864
* 9597 1
+ 59 9818
= 9866 9867
spec 79 2781 8570
spec 9868 9154 9869
subst 9745 9772 9747 9865 9870
subst 9745 9747 9602 9770 9871
refl 9742
law 9873
subst 9744 9736 9602 9872 9874
+ 1 9739
= 9740 9876
= 9738 1
* 51 9089
+ 879 9879
* 51 9114
+ 3298 9881
= 9882 1
+ 5 9879
+ 17 9881
= 9885 25
spec 56 9089 1292
refl 9884
law 9888
subst 9886 9879 9089 9887 9889
+ 1 9881
= 9882 9891
spec 56 5 1292
refl 9880
law 9894
subst 9892 879 5 9893 9895
subst 9883 9884 9154 9890 9896
* 51 25
+ 3298 55
= 9898 9899
* 51 8
+ 879 55
= 9901 9902
all 9903
spec 74 51 1292
spec 9904 5 9905
spec 9900 9089 9906
subst 9878 9880 9154 9897 9907
refl 9737
law 9909
subst 9877 9735 9154 9908 9910
subst 9741 9742 9603 9875 9911
* 9598 1
+ 55 9866
= 9913 9914
spec 2817 9593 2818
spec 9915 9154 9916
subst 9600 9737 9603 9912 9917
subst 9600 9603 9524 9734 9918
* 9594 455
* 9598 9084
= 9921 9913
refl 9920
law 9923
subst 9922 455 9154 9502 9924
* 1 9084
= 9085 9926
= 676 1
+ 9593 51
+ 9597 51
= 9930 1
+ 51 2781
+ 1 9932
+ 5 226
+ 51 8
= 9934 9935
spec 34 1 1292
spec 33 51 9937
spec 9936 2781 9938
+ 2781 51
+ 1 9940
+ 9596 51
+ 5 9942
= 9943 8
+ 9596 1
+ 1 9596
= 9945 9946
spec 15 2781 1292
spec 9947 51 9948
refl 9941
law 9950
subst 9944 9940 9932 9949 9951
+ 9597 1
+ 5 9945
= 9953 9954
spec 22 2781 8446
spec 9955 51 9956
subst 9931 9941 9933 9952 9957
subst 9931 9933 9594 9939 9958
s 9593
= 1 9930
+ 9593 0
s 9962
+ 9597 0
s 9964
= 9965 203
add0 9593
law 9967
refl 9963
law 9969
subst 9966 9962 9593 9968 9970
addS 9593 0
law 9972
subst 9931 9963 9960 9971 9973
refl 9929
law 9975
subst 9961 9929 9960 9974 9976
= 676 203
= 578 1
* 2623 1
* 2826 5
= 9981 1
+ 55 248
+ 879 3495
= 9984 1
+ 1 248
+ 5 3495
= 9987 8
spec 9496 1 9497
refl 9986
law 9990
subst 9988 248 2781 9989 9991
+ 1 3495
= 9984 9993
refl 9983
law 9995
subst 9994 55 1 2806 9996
subst 9985 9986 9593 9992 9997
* 2826 1
+ 55 740
= 9999 10000
spec 2817 122 2818
spec 10001 1 10002
subst 9982 9983 9593 9998 10003
= 578 64
refl 298
law 10006
subst 10005 293 2623 9470 10007
subst 9979 9980 9593 10004 10008
refl 454
law 10010
subst 9978 298 9593 10009 10011
subst 9928 9960 9929 9977 10012
subst 9928 9929 9594 9959 10013
refl 456
law 10015
subst 9927 454 9594 10014 10016
subst 9592 9920 9595 9925 10017
subst 9592 9595 9524 9919 10018
refl 457
law 10020
subst 9591 456 9524 10019 10021
subst 9087 9525 9099 9590 10022
subst 9087 9099 461 9520 10023
gen 10024
gen 10025
gen 10026
gen 10027
mp 466 9082 10028
intro 10029
imp 433 7894
all 10031
imp 10032 89
all 10033
imp 10034 89
imp 214 10035
all 10036
spec 10036 1 1292
spec 102 1 1292
mp 102 10038 10039
intro 10040
imp 297 7894
all 10042
imp 10043 89
all 10044
imp 10045 89
imp 389 10046
imp 10036 10047
all 10048
= 7 0
imp 10050 89
all 10051
imp 10052 89
imp 10053 444
all 10054
imp 10055 89
all 10056
imp 10057 89
imp 107 10058
ind 10036
* 6 122
s 10061
* 10062 1
* 313 0
s 10064
= 10063 10065
imp 10066 89
all 10067
imp 10068 89
imp 10053 10069
all 10070
spec 10056 0 1292
spec 191 1 1292
imp 107 196
imp 897 10074
= 675 17
imp 10076 89
all 10077
imp 10078 89
imp 118 3740
imp 10079 10080
all 10081
spec 135 203 1292
spec 10082 0 10083
spec 10075 1 10084
mp 10053 10085 1292
spec 107 1 1292
mp 107 10086 10087
mp 190 10073 10088
intro 10089
dne 10090
intro 10091
gen 10092
mp 10071 10072 10093
intro 10094
intro 10095
mp 10059 10060 10096
spec 7110 5 7111
mp 112 10098 7113
mp 389 10099 1292
mp 214 1292 10100
= 7 571
imp 10102 89
all 10103
imp 10104 89
* 1450 17
s 10106
= 7904 10107
imp 10108 89
all 10109
imp 10110 89
imp 10105 10111
all 10112
imp 10113 89
all 10114
imp 10115 89
* 394 5
= 10117 8097
imp 10118 89
all 10119
imp 10120 89
imp 10121 89
all 10122
* 524 5
= 10124 8108
imp 10125 89
all 10126
imp 10127 89
imp 10128 89
all 10129
imp 10130 89
imp 7885 10131
imp 5364 10132
imp 6608 10133
imp 1899 10134
imp 1823 6650
imp 239 10136
all 10137
* 695 5
s 8133
= 10139 10140
imp 10141 89
all 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
imp 389 10147
imp 5382 10148
imp 10138 10149
imp 6646 10150
all 10151
= 226 529
imp 10153 89
all 10154
imp 10155 89
= 59 700
imp 10157 89
all 10158
imp 10159 89
imp 373 10160
imp 239 10161
all 10162
* 934 5
* 1395 1
s 10165
= 10164 10166
imp 10167 89
all 10168
imp 10169 89
imp 10170 89
all 10171
imp 10172 89
imp 389 10173
imp 385 10174
imp 10163 10175
imp 10156 10176
all 10177
all 10178
spec 410 122 1292
spec 10179 17 10180
spec 10152 17 10181
spec 10135 5 10182
mp 369 10183 1292
mp 381 10184 1292
mp 5360 10185 5744
mp 956 10186 1292
= 7 573
imp 10188 89
all 10189
imp 10190 89
* 8214 17
s 10192
= 8246 10193
imp 10194 89
all 10195
imp 10196 89
imp 10191 10197
all 10198
imp 10199 89
all 10200
imp 10201 89
= 7 989
imp 10203 89
all 10204
imp 10205 89
* 6860 1
* 6891 17
s 10208
= 10207 10209
imp 10210 89
all 10211
imp 10212 89
imp 10206 10213
all 10214
imp 10215 89
all 10216
imp 10217 89
* 137 10193
+ 10219 17
* 8214 10220
s 10221
= 8246 10222
imp 10223 89
all 10224
imp 10225 89
imp 10191 10226
all 10227
* 17 8097
+ 10229 1
spec 10216 10230 1292
* 934 1
= 10232 5
imp 10233 89
all 10234
imp 10235 89
s 8322
* 7952 10237
* 122 10237
+ 10239 5
* 1450 10240
s 10241
= 1 10222
* 8214 1
s 10244
* 137 10245
+ 10246 1
* 8214 10247
s 10248
* 8216 10245
= 10249 10250
* 6891 1
s 10252
* 5 10253
+ 10254 1
* 6891 10255
s 10256
* 6891 5
s 10258
* 10259 10253
= 10257 10260
all 10261
spec 421 1450 1292
spec 10262 122 10263
spec 10251 5 10264
refl 10242
law 10266
subst 10243 10242 10238 10265 10267
imp 5886 89
* 8216 10193
= 8246 10270
imp 10271 89
all 10272
imp 10273 89
* 6891 374
s 10275
= 10232 10276
imp 10277 89
all 10278
imp 10279 89
* 10276 5
= 10232 10281
imp 10282 89
all 10283
imp 10284 89
imp 10280 10285
= 8166 17
imp 10287 89
all 10288
imp 10289 89
= 8166 69
imp 10291 89
all 10292
imp 10293 89
imp 10290 10294
all 10295
* 203 522
s 10297
spec 259 10298 1292
spec 10296 7952 10299
spec 10286 10237 10300
= 7 374
imp 10302 89
all 10303
imp 10304 89
= 10207 10276
imp 10306 89
all 10307
imp 10308 89
imp 8243 10309
spec 10310 1 1292
spec 219 137 7839
spec 262 1 1292
spec 261 137 10313
mp 10191 10314 1292
mp 1812 10312 10315
mp 10269 10316 1292
mp 10305 10311 10317
mp 8250 10301 10318
mp 10274 1292 10319
intro 10320
* 6891 122
s 10322
* 10276 10323
= 10207 10324
imp 10325 89
all 10326
imp 10327 89
subst 1353 1 137 1292 1355
* 989 700
s 10330
* 10331 1
= 10332 5
imp 10333 89
all 10334
imp 10335 89
* 10237 7952
= 1 10270
* 8216 1
* 1 8216
= 10339 10340
spec 66 7952 1292
spec 10341 10237 10342
refl 10238
law 10344
subst 10338 10238 10337 10343 10345
* 5056 1
= 10347 10193
imp 10348 89
all 10349
imp 10350 89
= 10332 10323
imp 10352 89
all 10353
imp 10354 89
* 10323 5
= 10332 10356
imp 10357 89
all 10358
imp 10359 89
imp 10355 10360
* 1512 939
s 10362
* 10363 1
= 10364 17
imp 10365 89
all 10366
imp 10367 89
= 10364 69
imp 10369 89
all 10370
imp 10371 89
imp 10368 10372
all 10373
spec 259 5027 1292
spec 10374 10237 10375
spec 10361 7952 10376
* 5027 17
= 10378 10237
spec 10349 17 1292
mp 10379 10380 1292
intro 10381
mp 10351 10377 10382
subst 10336 10337 10238 10346 10383
subst 10328 137 1 10329 10384
mp 10274 1292 10385
intro 10386
mp 10269 10321 10387
intro 10388
dne 10389
subst 10236 10238 10242 10268 10390
intro 10391
gen 10392
mp 10228 10231 10393
intro 10394
mp 10218 1292 10395
intro 10396
gen 10397
mp 10120 1292 10398
intro 10399
dne 10400
mp 10202 1292 10401
intro 10402
gen 10403
mp 10123 10187 10404
intro 10405
dne 10406
mp 10116 1292 10407
intro 10408
gen 10409
mp 10034 10101 10410
intro 10411
dne 10412
intro 10413
intro 10414
gen 10415
mp 10049 10097 10416
mp 10037 10041 10417
intro 10418
intro 10419
gen 10420
gen 10421
mp 453 10030 10422
intro 10423
s 158
* 17 10425
+ 10426 5
* 122 10427
s 10428
= 10429 1
* 17 17
* 5 10431
* 1 10432
+ 2741 9111
+ 10433 10434
+ 51 10435
s 358
* 10437 10425
= 1 10438
= 10438 1
+ 51 9111
+ 51 2741
* 10441 10442
+ 51 9089
+ 51 2768
* 10444 10445
= 10446 1
+ 10433 9111
+ 10442 10448
* 5 9092
+ 10450 9089
+ 10445 10451
= 10452 1
+ 2741 10448
+ 51 10454
+ 2768 10451
+ 51 10456
= 10457 226
+ 10450 1
+ 2768 10459
+ 10450 2770
= 10460 10461
+ 9112 8
+ 9112 1
+ 5 10464
= 10463 10465
all 10466
spec 34 2741 1292
spec 10467 10433 10468
spec 10462 9111 10469
refl 10455
law 10471
subst 10458 10454 10435 10470 10472
+ 10445 1
+ 51 2770
= 10474 10475
+ 2683 1
= 10477 9935
all 10478
spec 23 51 1292
spec 10479 2741 10480
spec 10476 10448 10481
subst 10453 10455 10436 10473 10482
* 51 10442
* 9111 10442
+ 10484 10485
* 51 10445
* 9089 10445
+ 10487 10488
= 10489 1
+ 10442 10485
+ 10445 10488
= 10492 10474
= 10488 1
+ 9111 10433
+ 9089 1
+ 1 9089
= 10496 10497
spec 15 9111 1292
spec 10498 10433 10499
* 9111 2741
+ 9399 10501
* 9089 51
* 9089 2768
+ 10503 10504
= 10505 1
+ 9111 10501
+ 9089 10504
= 10508 10496
= 10504 1
* 1 10431
* 5 10511
* 5 9091
* 17 10513
= 10514 1
* 64 10431
spec 9408 10431 9409
* 59 10431
* 69 9091
* 1 9091
= 10519 10520
= 70 2741
spec 66 5 1292
spec 10522 1 10523
refl 10518
law 10525
subst 10521 59 64 10524 10526
= 1 10519
* 158 1
* 122 59
= 10529 10530
all 10531
spec 86 5 1292
spec 10532 1 10533
spec 84 10431 10534
subst 10528 10518 10512 10535 10526
subst 10515 10518 10516 10527 10536
subst 10515 10516 10433 10517 10537
* 17 2741
* 5 10539
* 122 2768
* 17 10541
= 10542 70
= 10541 1
* 2741 17
* 2768 1
* 5 248
= 10546 10547
spec 85 17 8967
spec 10548 17 10549
* 70 17
* 158 122
= 10552 2781
refl 10551
law 10554
subst 10553 70 2741 2784 10555
= 1 10552
spec 9338 1 9339
spec 10531 17 10558
subst 10557 10551 10539 10559 10555
subst 10544 10551 10545 10556 10560
subst 10544 10545 10511 10550 10561
refl 10540
law 10563
subst 10543 10539 10511 10562 10564
* 17 248
= 9426 10566
spec 10532 17 10533
spec 10567 2741 10568
subst 10510 10540 10512 10565 10569
subst 10510 10512 10433 10538 10570
refl 10507
law 10572
subst 10509 10501 10433 10571 10573
+ 1 10504
= 10505 10575
spec 53 9111 1292
refl 10502
law 10578
subst 10576 9399 9111 10577 10579
subst 10506 10507 10495 10574 10580
* 9089 226
+ 10503 9426
= 10582 10583
* 9114 8
* 9114 5
+ 10586 9334
= 10585 10587
all 10588
spec 74 9111 1292
spec 10589 51 10590
spec 10584 2741 10591
subst 10494 10502 10495 10581 10592
subst 10494 10495 10448 10500 10593
refl 10491
law 10595
subst 10493 10485 10448 10594 10596
+ 1 10488
= 10489 10598
= 10487 1
* 51 2741
+ 5197 10601
* 51 2768
+ 5197 10603
= 10604 1
+ 51 10601
+ 51 10603
= 10607 226
spec 56 2741 1292
refl 10606
law 10610
subst 10608 10601 2741 10609 10611
+ 1 10603
= 10604 10613
refl 10602
law 10615
subst 10614 5197 51 5277 10616
subst 10605 10606 10442 10612 10617
* 51 226
+ 5197 55
= 10619 10620
spec 9904 51 9905
spec 10621 2741 10622
subst 10600 10602 10442 10618 10623
refl 10486
law 10625
subst 10599 10484 10442 10624 10626
subst 10490 10491 10449 10597 10627
* 10444 1
+ 55 9426
= 10629 10630
spec 2817 9111 2818
spec 10631 10442 10632
subst 10447 10486 10449 10628 10633
subst 10447 10449 10436 10483 10634
* 10441 412
* 10444 10425
= 10637 10629
= 10425 1
+ 2741 51
+ 1 2768
= 2770 10641
spec 15 2741 1292
spec 10642 51 10643
s 2741
+ 2768 51
= 1 10646
= 10646 1
+ 2741 0
s 10649
+ 2768 0
s 10651
= 10652 203
add0 2741
law 10654
refl 10650
law 10656
subst 10653 10649 2741 10655 10657
addS 2741 0
law 10659
subst 10648 10650 10645 10658 10660
refl 10640
law 10662
subst 10647 10640 10645 10661 10663
= 10425 203
refl 412
law 10666
subst 10665 70 2741 2784 10667
subst 10639 10645 10640 10664 10668
subst 10639 10640 10442 10644 10669
refl 10636
law 10671
subst 10638 412 10442 10670 10672
* 1 10425
= 10438 10674
= 10437 1
+ 9111 51
spec 10498 51 10499
s 9111
+ 9089 51
= 1 10680
= 10680 1
+ 9111 0
s 10683
+ 9089 0
s 10685
= 10686 203
add0 9111
law 10688
refl 10684
law 10690
subst 10687 10683 9111 10689 10691
addS 9111 0
law 10693
subst 10682 10684 10679 10692 10694
refl 10677
law 10696
subst 10681 10677 10679 10695 10697
= 10437 203
spec 2782 5 2783
refl 417
law 10701
subst 10699 69 9111 10700 10702
subst 10676 10679 10677 10698 10703
subst 10676 10677 10441 10678 10704
refl 418
law 10706
subst 10675 417 10441 10705 10707
subst 10440 10636 10443 10673 10708
subst 10440 10443 10436 10635 10709
subst 10439 418 10436 10710 10707
+ 10435 51
+ 2768 9089
+ 10450 10713
+ 10714 51
= 10715 1
+ 51 10434
+ 10433 10717
+ 10450 226
+ 51 10459
= 10719 10720
* 17 9117
+ 10722 8
+ 10722 1
+ 5 10724
= 10723 10725
all 10726
spec 34 10433 1292
spec 10727 51 10728
spec 10721 10434 10729
+ 10434 51
+ 10433 10731
+ 10713 51
+ 10450 10733
= 10734 10459
= 10733 1
+ 2741 10441
+ 2768 226
= 10738 10475
spec 10467 51 10468
spec 10739 9111 10740
+ 2741 10677
+ 2768 10680
= 10743 2770
refl 10742
law 10745
subst 10744 10677 10441 10678 10746
+ 10713 1
+ 2768 10496
= 10748 10749
+ 9112 5
+ 10751 1
= 10752 10463
all 10753
spec 23 2741 1292
spec 10754 9111 10755
spec 10750 51 10756
subst 10736 10742 10737 10747 10757
subst 10736 10737 10717 10741 10758
refl 10732
law 10760
subst 10735 10731 10717 10759 10761
+ 10714 1
+ 10450 10748
= 10763 10764
+ 10722 5
+ 10766 1
= 10767 10723
all 10768
spec 23 10433 1292
spec 10769 10434 10770
spec 10765 51 10771
subst 10716 10732 10718 10762 10772
subst 10716 10718 10436 10730 10773
s 10435
= 1 10715
+ 10435 0
s 10777
+ 10714 0
s 10779
= 10780 203
add0 10435
law 10782
refl 10778
law 10784
subst 10781 10777 10435 10783 10785
addS 10435 0
law 10787
subst 10716 10778 10775 10786 10788
refl 10712
law 10790
subst 10776 10712 10775 10789 10791
= 10429 203
= 10428 1
* 1 9111
+ 10795 5
+ 1 10796
* 17 10797
* 5 9089
+ 10799 17
+ 5 10800
* 122 10801
= 10802 1
* 17 10796
+ 70 10804
* 122 10800
+ 158 10806
= 10807 1
+ 2741 10804
+ 2768 10806
= 10810 2770
= 10806 1
* 17 10795
+ 10813 69
* 122 10799
+ 10815 358
= 10816 1
+ 10433 69
+ 10450 358
= 10819 10459
refl 10818
law 10821
subst 10820 69 9111 10700 10822
+ 1 358
= 10816 10824
= 10815 1
* 17 9111
* 1 10827
* 5 9792
= 10829 59
= 9792 1
* 9111 17
spec 10567 17 10568
* 69 17
= 9798 2781
refl 10834
law 10836
subst 10835 69 9111 10700 10837
= 1 9798
* 358 1
* 122 70
= 10840 10841
spec 9338 5 9339
spec 10842 17 10843
subst 10839 10834 10827 10844 10837
subst 10831 10834 10832 10838 10845
subst 10831 10832 10432 10833 10846
refl 10828
law 10848
subst 10830 10827 10432 10847 10849
* 2741 9111
spec 10548 9111 10549
* 70 9111
* 158 9089
= 10854 9090
refl 10853
law 10856
subst 10855 70 2741 2784 10857
= 1 10854
spec 10531 9111 10558
subst 10859 10853 10813 10860 10857
subst 10826 10853 10851 10858 10861
subst 10826 10851 10828 10852 10862
subst 10826 10828 10433 10850 10863
refl 10814
law 10865
subst 10825 10813 10433 10864 10866
subst 10817 10818 10448 10823 10867
+ 10799 1
* 122 10869
+ 10815 248
= 10870 10871
spec 9307 10795 9308
spec 10872 5 10873
subst 10812 10814 10448 10868 10874
refl 10809
law 10876
subst 10811 10804 10448 10875 10877
+ 1 10806
= 10807 10879
refl 10805
law 10881
subst 10880 70 2741 2784 10882
subst 10808 10809 10454 10878 10883
spec 9307 1 9308
spec 8512 10796 10885
subst 10803 10805 10454 10884 10886
subst 10803 10454 10435 10470 10887
= 10428 248
= 10427 1
+ 10796 1
+ 10800 5
= 10892 1
+ 10795 13
+ 10799 8
+ 5 10869
= 10895 10896
* 17 9114
+ 10898 8
+ 10898 1
+ 5 10900
= 10899 10901
all 10902
spec 34 10795 1292
spec 10903 1 10904
spec 10897 5 10905
+ 10795 8
+ 10799 18
= 10908 10869
refl 10907
law 10910
subst 10909 8 13 8691 10911
+ 10800 1
+ 10799 25
= 10913 10914
+ 10898 5
+ 10916 1
= 10917 10899
all 10918
spec 23 10795 1292
spec 10919 5 10920
spec 10915 1 10921
subst 10893 10907 10894 10912 10922
subst 10893 10894 10797 10906 10923
= 10427 13
= 10426 1
* 5 10442
* 17 10445
= 10928 1
+ 5 10795
spec 2708 10795 2709
* 5 2741
+ 2892 10932
* 17 2768
+ 8499 10934
= 10935 1
+ 5 10932
+ 17 10934
= 10938 25
= 10934 1
* 64 17
spec 9408 17 9409
* 59 17
* 69 122
= 10944 2781
refl 10943
law 10946
subst 10945 59 64 10524 10947
= 1 10944
spec 84 17 10534
subst 10949 10943 10932 10950 10947
subst 10940 10943 10941 10948 10951
subst 10940 10941 10795 10942 10952
refl 10937
law 10954
subst 10939 10932 10795 10953 10955
+ 1 10934
= 10935 10957
refl 10933
law 10959
subst 10958 2892 5 8522 10960
subst 10936 10937 10930 10956 10961
spec 8529 2741 8530
subst 10929 10933 10930 10962 10963
subst 10929 10930 10796 10931 10964
= 10426 70
refl 413
law 10967
subst 10966 412 10442 10670 10968
subst 10926 10927 10796 10965 10969
refl 414
law 10971
subst 10925 413 10796 10970 10972
subst 10890 10891 10797 10924 10973
refl 415
law 10975
subst 10889 414 10797 10974 10976
subst 10794 10798 10435 10888 10977
refl 416
law 10979
subst 10793 415 10435 10978 10980
subst 10430 10775 10712 10792 10981
subst 10430 10712 10436 10774 10982
subst 10430 10436 418 10711 10983
gen 10984
gen 10985
gen 10986
mp 422 10424 10987
intro 10988
* 4409 5
* 5027 1
s 10991
= 10990 10992
imp 10993 89
all 10994
imp 10995 89
imp 10996 89
all 10997
imp 10998 89
= 58 374
imp 11000 89
all 11001
spec 6607 203 1292
spec 230 1 1292
mp 230 11003 11004
= 123 137
imp 11006 89
all 11007
imp 11008 89
imp 645 196
imp 6492 11010
spec 10082 17 10083
spec 11011 122 11012
+ 203 5
= 11014 17
spec 431 5 1292
+ 6 17
= 11017 1
+ 51 13
+ 178 5
= 1 11020
= 11020 1
+ 2685 5
= 11023 1
+ 51 18
= 11025 226
refl 9935
law 11027
subst 11026 8 13 8691 11028
+ 2685 1
= 11030 2626
spec 10479 5 10480
spec 11031 1 11032
subst 11024 9935 11019 11029 11033
= 11020 13
refl 7
law 11036
subst 11035 6 2683 2729 11037
subst 11022 10477 11019 11034 11038
subst 11021 7 11019 11039 11037
+ 226 5
spec 10479 1 10480
spec 10478 5 11042
= 11017 42
= 6 1
spec 15 1 1292
spec 14 51 11046
= 1 2707
= 2707 1
s 5286
= 2715 203
add0 1
law 11052
refl 11050
law 11054
subst 11051 5286 1 11053 11055
addS 1 0
law 11057
subst 11049 11050 203 11056 11058
refl 5304
law 11060
subst 11048 5304 203 11059 11061
subst 11045 5304 226 11047 11062
refl 11014
law 11064
subst 11044 203 226 11063 11065
subst 11018 11041 11019 11043 11066
subst 11018 11019 7 11040 11067
subst 11018 7 17 1292 11068
mp 11015 11016 11069
intro 11070
mp 433 11013 11071
mp 11009 11072 1292
mp 7885 11005 11073
* 6745 5
s 10347
= 11075 11076
imp 11077 89
all 11078
imp 11079 89
imp 11080 89
all 11081
imp 11082 89
* 4409 1
* 4408 4408
* 4408 11085
s 11086
= 11084 11087
imp 11088 89
all 11089
= 226 4408
imp 11091 89
all 11092
imp 11093 89
spec 356 390 1292
spec 1769 374 1770
mp 1759 11096 1772
mp 6646 11097 1292
mp 11094 11095 11098
* 573 700
s 11100
* 11101 5
s 10332
= 11102 11103
imp 11104 89
all 11105
imp 11106 89
imp 11107 89
all 11108
imp 11109 89
* 571 17
* 571 6744
* 11111 11112
+ 11113 5
* 6745 11114
= 11115 11076
imp 11116 89
all 11117
imp 11118 89
* 293 4408
* 2248 11120
+ 11121 1
spec 11108 11122 1292
* 4409 11122
* 5027 11121
s 11125
= 11124 11126
spec 11117 11121 1292
= 11115 1
* 4409 11121
+ 11130 11084
* 6745 11113
+ 11132 11075
= 11133 1
+ 11130 11087
* 6744 6744
* 6744 11136
s 11137
+ 11132 11138
= 11139 1
* 523 11121
s 11141
+ 11130 11142
* 783 11113
s 11144
+ 11132 11145
= 11146 1
+ 4409 523
* 11148 11121
s 11149
+ 6745 783
* 11151 11113
s 11152
* 1 11113
s 11154
= 11153 11155
= 1 5056
= 5056 1
+ 293 178
* 11159 522
s 11160
+ 571 293
* 11162 529
s 11163
= 11164 1
+ 4408 523
s 11166
= 1 11151
+ 6745 1
+ 6744 1
s 11170
= 11169 11171
spec 11 4408 1292
spec 11172 523 11173
refl 11148
law 11175
subst 11168 11148 11167 11174 11176
= 11164 203
* 11162 1
+ 581 298
= 11179 11180
+ 573 5
* 11182 1
+ 3165 59
= 11183 11184
all 11185
spec 80 293 1292
spec 11186 178 11187
spec 11181 522 11188
refl 11161
law 11190
subst 11178 11160 11166 11189 11191
subst 11165 11167 11148 11177 11192
* 1 529
s 11194
= 5056 11195
+ 293 17
s 11197
= 1 11162
addS 293 17
law 11200
refl 11159
law 11202
subst 11199 11159 11198 11201 11203
= 573 203
+ 571 122
= 1 11206
refl 11197
law 11208
subst 11207 11197 137 1292 11209
refl 571
law 11211
subst 11205 137 11197 11210 11212
subst 8660 11198 11159 11204 11213
refl 5027
law 11215
subst 11196 571 11159 11214 11216
subst 11158 11161 11148 11193 11217
subst 11157 5027 11148 11218 11216
refl 11150
law 11220
subst 11156 11148 5027 11219 11221
+ 11130 11141
s 11223
+ 11132 11144
s 11225
= 11226 203
= 1 11152
* 11151 1
* 6745 1
* 783 1
+ 11230 11231
= 11229 11232
+ 11101 5
* 11234 1
* 11101 1
+ 11236 59
= 11235 11237
all 11238
spec 80 4409 1292
spec 11239 523 11240
spec 11233 11121 11241
refl 11149
law 11243
subst 11228 11149 11223 11242 11244
refl 11224
law 11246
subst 11227 11223 11149 11245 11247
addS 11130 11141
law 11249
subst 11147 11224 11150 11248 11250
subst 11147 11150 11126 11222 11251
+ 11132 203
= 11139 11253
= 1 11144
= 11144 1
* 178 2248
* 522 11120
* 11257 11258
* 529 11112
* 1 11260
= 11261 11137
* 293 11111
= 1 11263
= 11263 1
* 293 898
* 571 4162
= 11267 581
refl 11266
law 11269
subst 11268 898 522 1292 11270
+ 10799 2768
+ 9111 11272
+ 5 11273
= 1 11267
= 11267 1
+ 5 9111
* 2623 11277
* 2826 9094
= 11279 1
+ 11277 11272
+ 9094 1
+ 17 10496
= 11282 11283
spec 2651 9111 2652
spec 11284 11272 11285
* 51 11277
* 122 11277
+ 11287 11288
* 51 9094
* 137 9094
+ 11290 11291
= 11292 1
+ 11277 11288
+ 9094 11291
= 11295 11282
= 11291 1
+ 2768 10799
+ 1 9112
= 10464 11299
spec 15 2768 1292
spec 11300 10799 11301
* 122 9111
+ 158 11303
* 137 9089
+ 156 11305
= 11306 1
+ 2768 11303
+ 9112 11305
= 11309 10464
= 11305 1
* 5 358
* 17 9083
= 11313 70
refl 11312
law 11315
subst 11314 358 9089 9498 11316
* 2768 17
* 9112 1
* 17 740
= 11319 11320
spec 10532 122 10533
spec 11321 17 11322
* 158 17
* 156 122
= 11325 2781
refl 11324
law 11327
subst 11326 158 2768 9833 11328
= 1 11325
* 156 1
* 137 70
= 11331 11332
spec 9808 5 9809
spec 11333 17 11334
subst 11330 11324 11303 11335 11328
subst 11311 11324 11318 11329 11336
subst 11311 11318 11312 11323 11337
subst 11311 11312 10799 11317 11338
refl 11308
law 11340
subst 11310 11303 10799 11339 11341
+ 1 11305
= 11306 11343
refl 11304
law 11345
subst 11344 158 2768 9833 11346
subst 11307 11308 11298 11342 11347
* 137 25
+ 156 740
= 11349 11350
* 374 8
+ 2764 848
= 11352 11353
all 11354
spec 74 122 1292
spec 11355 5 11356
spec 11351 9111 11357
subst 11297 11304 11298 11348 11358
subst 11297 11298 11272 11302 11359
refl 11294
law 11361
subst 11296 11288 11272 11360 11362
+ 1 11291
= 11292 11364
= 11290 1
* 51 9111
+ 879 11367
+ 3298 9879
= 11369 1
+ 5 11367
+ 17 9879
= 11372 25
spec 56 9111 1292
refl 11371
law 11375
subst 11373 11367 9111 11374 11376
+ 1 9879
= 11369 11378
refl 11368
law 11380
subst 11379 879 5 9893 11381
subst 11370 11371 11277 11377 11382
spec 9900 9111 9906
subst 11366 11368 11277 11383 11384
refl 11289
law 11386
subst 11365 11287 11277 11385 11387
subst 11293 11294 11281 11363 11388
spec 10001 11277 10002
subst 11280 11289 11281 11389 11390
subst 11280 11281 11274 11286 11391
* 2623 898
* 2826 4162
= 11394 9999
= 4162 1
* 2685 5
* 2623 17
= 11398 1
+ 879 69
+ 3298 358
= 11401 1
+ 5 69
+ 17 358
= 11404 25
refl 11403
law 11406
subst 11405 69 9111 10700 11407
= 11401 10824
refl 11400
law 11410
subst 11409 879 5 9893 11411
subst 11402 11403 11277 11408 11412
= 9980 9983
spec 2817 17 2818
spec 11414 5 11415
subst 11399 11400 11277 11413 11416
= 4162 2741
= 293 1
spec 6310 51 6311
= 1 2635
= 2635 1
= 9457 203
refl 2716
law 11424
subst 11423 2437 17 2439 11425
addS 17 0
law 11427
subst 11422 2716 178 11426 11428
refl 2711
law 11430
subst 11421 2711 178 11429 11431
subst 11419 2711 2685 11420 11432
refl 898
law 11434
subst 11418 178 2685 11433 11435
subst 11396 11397 11277 11417 11436
refl 11393
law 11438
subst 11395 898 11277 11437 11439
* 1 4162
= 11267 11441
subst 11442 293 2623 9470 11270
subst 11276 11393 11278 11440 11443
subst 11276 11278 11274 11392 11444
subst 11275 11266 11274 11445 11270
+ 5 2768
* 2685 11447
+ 17 9112
* 2623 11449
= 11450 1
+ 9111 10799
+ 11447 11452
+ 9089 10898
+ 11449 11454
= 11455 1
+ 2768 11452
+ 5 11457
+ 9112 11454
+ 17 11459
= 11460 25
= 11459 1
+ 9111 11298
+ 9112 10898
+ 9089 11464
= 11465 10496
refl 11463
law 11467
subst 11466 11298 11272 11302 11468
+ 9112 10496
+ 9089 10464
= 11470 11471
+ 9221 8
+ 9221 1
+ 5 11474
= 11473 11475
all 11476
spec 34 2768 1292
spec 11477 9111 11478
spec 11472 10799 11479
subst 11462 11463 11273 11469 11480
refl 11458
law 11482
subst 11461 11457 11273 11481 11483
+ 11449 1
+ 17 10464
= 11485 11486
spec 2651 2768 2652
spec 11487 11452 11488
subst 11456 11458 11274 11484 11489
* 51 11447
* 17 11447
+ 11491 11492
* 51 11449
* 122 11449
+ 11494 11495
= 11496 1
+ 11447 11492
+ 11449 11495
= 11499 11485
= 11495 1
+ 69 10934
* 122 9112
+ 358 11503
= 11504 1
+ 9111 10934
+ 9089 11503
= 11507 10496
= 11503 1
* 9111 122
spec 10567 122 10568
* 358 137
= 11512 2742
refl 10944
law 11514
subst 11513 69 9111 10700 11515
= 1 11512
spec 10842 122 10843
subst 11517 10944 10934 11518 11515
subst 11509 10944 11510 11516 11519
subst 11509 11510 10799 11511 11520
refl 11506
law 11522
subst 11508 10934 10799 11521 11523
+ 1 11503
= 11504 11525
refl 11502
law 11527
subst 11526 69 9111 10700 11528
subst 11505 11506 11452 11524 11529
* 122 25
+ 358 248
= 11531 11532
spec 9307 5 9308
spec 11533 2768 11534
subst 11501 11502 11452 11530 11535
refl 11498
law 11537
subst 11500 11492 11452 11536 11538
+ 1 11495
= 11496 11540
= 11494 1
+ 879 10603
* 51 9112
+ 3298 11544
= 11545 1
+ 5 10603
+ 17 11544
= 11548 25
spec 56 2768 1292
refl 11547
law 11551
subst 11549 10603 2768 11550 11552
+ 1 11544
= 11545 11554
refl 11543
law 11556
subst 11555 879 5 9893 11557
subst 11546 11547 11447 11553 11558
spec 9900 2768 9906
subst 11542 11543 11447 11559 11560
refl 11493
law 11562
subst 11541 11491 11447 11561 11563
subst 11497 11498 11453 11539 11564
spec 11414 11447 11415
subst 11451 11493 11453 11565 11566
subst 11451 11453 11274 11490 11567
* 2685 2248
* 2623 11111
= 11570 9980
= 11111 1
* 2623 5
* 2826 17
= 11574 1
+ 879 158
+ 3298 156
= 11577 1
+ 5 158
+ 17 156
= 11580 25
refl 11579
law 11582
subst 11581 158 2768 9833 11583
+ 1 156
= 11577 11585
refl 11576
law 11587
subst 11586 879 5 9893 11588
subst 11578 11579 11447 11584 11589
spec 10001 5 10002
subst 11575 11576 11447 11590 11591
= 11111 2741
refl 2248
law 11594
subst 11593 293 2623 9470 11595
subst 11572 11573 11447 11592 11596
refl 11569
law 11598
subst 11571 2248 11447 11597 11599
* 1 11111
= 11263 11601
refl 11257
law 11603
subst 11602 178 2685 11433 11604
subst 11265 11569 11448 11600 11605
subst 11265 11448 11274 11568 11606
subst 11265 11274 11266 11446 11607
subst 11265 11266 4408 11271 11608
subst 11264 11257 4408 11609 11604
* 6744 1
= 11611 11137
= 1 11260
= 11260 1
* 522 293
* 11615 4408
* 529 571
* 11617 6744
* 1 6744
= 11618 11619
* 529 1
= 11621 11194
spec 66 522 1292
spec 11622 293 11623
refl 11616
law 11625
subst 11620 11615 4408 11624 11626
= 1 11618
* 11617 1
* 529 581
= 11629 11630
* 700 5
* 11632 1
* 700 59
= 11633 11634
all 11635
spec 86 522 1292
spec 11636 293 11637
spec 11631 4408 11638
subst 11628 11616 11258 11639 11626
subst 11614 11616 11085 11627 11640
refl 11258
law 11642
subst 11613 11258 11085 11641 11643
refl 11086
law 11645
subst 11612 11085 11258 11644 11646
subst 11262 4408 11257 11610 11647
* 11111 1
* 783 11649
* 11263 11621
= 11650 11651
* 5011 59
* 700 1
* 578 11654
= 11653 11655
all 11656
* 3179 59
* 1066 70
= 11658 11659
all 11660
all 11661
spec 364 178 1292
spec 11662 522 11663
spec 11657 2248 11664
spec 11652 11120 11665
subst 11256 11259 11086 11648 11666
refl 11141
law 11668
subst 11255 11141 11086 11667 11669
refl 11135
law 11671
subst 11254 11086 11141 11670 11672
subst 11140 11143 11126 11252 11673
+ 11132 1
= 11133 11675
refl 11131
law 11677
subst 11676 11084 11087 1292 11678
subst 11134 11135 11126 11674 11679
+ 11113 1
* 6745 11681
+ 11132 11230
= 11682 11683
* 11101 8
+ 11102 11236
= 11685 11686
all 11687
spec 74 4409 1292
spec 11688 11121 11689
spec 11684 1 11690
subst 11129 11131 11126 11680 11691
mp 11127 11128 11692
intro 11693
mp 11119 11123 11694
intro 11695
mp 11110 1292 11696
intro 11697
gen 11698
mp 11090 11099 11699
intro 11700
dne 11701
mp 11083 1292 11702
intro 11703
gen 11704
mp 11002 11074 11705
intro 11706
dne 11707
mp 10999 1292 11708
intro 11709
gen 11710
mp 388 1292 11711
intro 11712
dne 11713
intro 11714
intro 11715
intro 11716
intro 11717
gen 11718
gen 11719
gen 11720
gen 11721
mp 411 10989 11722
intro 11723
* 9083 69
= 11725 1
* 122 83
* 122 69
* 137 11728
= 11729 1
* 122 9407
* 156 158
= 1 11732
spec 11333 70 11334
refl 360
law 11735
subst 11733 360 11731 11734 11736
= 11729 740
= 11728 1
* 17 158
= 1 11740
= 11740 1
= 11740 70
refl 9407
law 11744
subst 11743 70 2741 2784 11745
subst 11742 10932 10795 10953 11746
subst 11741 9407 10795 11747 11745
* 17 64
= 11303 1
* 1 69
= 11312 59
refl 11751
law 11753
subst 11752 69 9111 10700 11754
* 2741 5
spec 10548 5 10549
* 70 5
= 11324 2741
refl 11758
law 11760
subst 11759 70 2741 2784 11761
= 1 11324
spec 10531 5 10558
subst 11763 11758 11749 11764 11761
subst 11750 11758 11756 11762 11765
subst 11750 11756 11751 11757 11766
subst 11750 11751 10795 11755 11767
= 11728 248
refl 83
law 11770
subst 11769 59 64 10524 11771
subst 11739 11749 10795 11768 11772
subst 11739 10795 9407 11748 11773
refl 11727
law 11775
subst 11738 83 9407 11774 11776
subst 11730 11731 360 11737 11777
spec 9807 59 9810
subst 11726 11727 360 11778 11779
gen 11780
gen 11781
gen 11782
gen 11783
mp 365 11724 11784
intro 11785
spec 347 1 1292
mp 239 11787 1292
* 17 10431
s 11789
= 1093 11790
imp 11791 89
all 11792
imp 11793 89
s 59
* 6 11795
= 11796 351
spec 11792 11795 1292
s 64
* 203 11799
* 1 1
* 1 11801
s 11802
= 11800 11803
subst 1752 5 203 1292 1754
* 6 5
s 11806
* 4657 11807
= 11808 1
+ 11801 11802
+ 11801 11810
+ 11801 11811
+ 1 11812
+ 1 11813
+ 1 11814
+ 51 11815
+ 51 11816
* 203 203
* 203 11818
s 11819
* 6 6
* 6 11821
s 11822
= 1 11823
= 11823 1
+ 11816 51
+ 349 350
+ 349 11827
+ 349 11828
+ 5 11829
+ 5 11830
+ 5 11831
+ 51 11832
+ 11833 51
= 11834 1
+ 11815 51
+ 51 11836
+ 11832 51
+ 51 11838
= 11839 226
= 11838 1
+ 51 11814
+ 1 11842
spec 9936 11814 9938
+ 11814 51
+ 1 11845
+ 11831 51
+ 5 11847
= 11848 8
= 11847 1
+ 51 11813
+ 1 11851
spec 9936 11813 9938
+ 11813 51
+ 1 11854
+ 11830 51
+ 5 11856
= 11857 8
= 11856 1
+ 51 11812
+ 1 11860
spec 9936 11812 9938
+ 11812 51
+ 1 11863
+ 11829 51
+ 5 11865
= 11866 8
= 11865 1
+ 51 11811
+ 11801 11869
+ 349 226
+ 349 1
+ 51 11872
= 11871 11873
+ 10431 8
+ 10431 1
+ 5 11876
= 11875 11877
all 11878
spec 34 11801 1292
spec 11879 51 11880
spec 11874 11811 11881
+ 11811 51
+ 11801 11883
+ 11828 51
+ 349 11885
= 11886 11872
= 11885 1
+ 51 11810
+ 11801 11889
spec 11874 11810 11881
+ 11810 51
+ 11801 11892
+ 11827 51
+ 349 11894
= 11895 11872
= 11894 1
+ 51 11802
+ 11801 11898
spec 11874 11802 11881
+ 11802 51
+ 11801 11901
+ 350 51
+ 349 11903
= 11904 11872
+ 350 1
+ 1 350
= 11906 11907
spec 15 11802 1292
spec 11908 51 11909
refl 11902
law 11911
subst 11905 11901 11898 11910 11912
+ 11827 1
+ 349 11906
= 11914 11915
+ 10431 5
+ 11917 1
= 11918 11875
all 11919
spec 23 11801 1292
spec 11920 11802 11921
spec 11916 51 11922
subst 11897 11902 11899 11913 11923
subst 11897 11899 11889 11900 11924
refl 11893
law 11926
subst 11896 11892 11889 11925 11927
+ 11828 1
+ 349 11914
= 11929 11930
spec 11920 11810 11921
spec 11931 51 11932
subst 11888 11893 11890 11928 11933
subst 11888 11890 11869 11891 11934
refl 11884
law 11936
subst 11887 11883 11869 11935 11937
+ 11829 1
+ 349 11929
= 11939 11940
spec 11920 11811 11921
spec 11941 51 11942
subst 11868 11884 11870 11938 11943
subst 11868 11870 11860 11882 11944
refl 11864
law 11946
subst 11867 11863 11860 11945 11947
+ 11830 1
+ 5 11939
= 11949 11950
spec 22 11812 8446
spec 11951 51 11952
subst 11859 11864 11861 11948 11953
subst 11859 11861 11851 11862 11954
refl 11855
law 11956
subst 11858 11854 11851 11955 11957
+ 11831 1
+ 5 11949
= 11959 11960
spec 22 11813 8446
spec 11961 51 11962
subst 11850 11855 11852 11958 11963
subst 11850 11852 11842 11853 11964
refl 11846
law 11966
subst 11849 11845 11842 11965 11967
+ 11832 1
+ 5 11959
= 11969 11970
spec 22 11814 8446
spec 11971 51 11972
subst 11841 11846 11843 11968 11973
subst 11841 11843 11816 11844 11974
refl 11837
law 11976
subst 11840 11836 11816 11975 11977
+ 11833 1
+ 51 11969
= 11979 11980
spec 10479 11815 10480
spec 11981 51 11982
subst 11835 11837 11817 11978 11983
s 11816
= 1 11834
+ 11816 0
s 11987
+ 11833 0
s 11989
= 11990 203
add0 11816
law 11992
refl 11988
law 11994
subst 11991 11987 11816 11993 11995
addS 11816 0
law 11997
subst 11835 11988 11985 11996 11998
refl 11826
law 12000
subst 11986 11826 11985 11999 12001
= 11823 203
= 11822 1
+ 1 11801
+ 1 12005
+ 51 12006
* 226 12007
+ 5 349
+ 5 12009
+ 51 12010
* 2683 12011
= 12012 1
+ 1 11811
+ 12007 12014
+ 5 11828
+ 12011 12016
= 12017 1
+ 12006 12014
+ 51 12019
+ 12010 12016
+ 51 12021
= 12022 226
= 12021 1
+ 12005 12014
+ 1 12025
+ 12009 12016
+ 5 12027
= 12028 8
= 12027 1
+ 11801 12014
+ 1 12031
+ 349 12016
+ 5 12033
= 12034 8
+ 349 8
+ 5 11872
= 12036 12037
spec 11879 1 11880
spec 12038 11811 12039
refl 12032
law 12041
subst 12035 12031 11813 12040 12042
+ 12009 1
= 12044 12037
spec 22 11801 8446
spec 12045 12014 12046
subst 12030 12032 11814 12043 12047
refl 12026
law 12049
subst 12029 12025 11814 12048 12050
+ 12010 1
+ 5 12044
= 12052 12053
spec 22 12005 8446
spec 12054 12014 12055
subst 12024 12026 11815 12051 12056
refl 12020
law 12058
subst 12023 12019 11815 12057 12059
+ 12011 1
+ 51 12052
= 12061 12062
spec 10479 12006 10480
spec 12063 12014 12064
subst 12018 12020 11816 12060 12065
* 51 12007
* 1 12007
+ 12067 12068
* 51 12011
* 5 12011
+ 12070 12071
= 12072 1
+ 12007 12068
+ 12011 12071
= 12075 12061
= 12071 1
* 1 12006
+ 52 12078
* 5 12010
+ 2892 12080
= 12081 1
+ 1 12078
+ 5 12080
= 12084 8
= 12080 1
* 1 12005
+ 11801 12087
* 5 12009
+ 349 12089
= 12090 11872
* 5 8
+ 349 59
= 12092 12093
spec 73 1 2902
spec 12094 11801 12095
refl 12088
law 12097
subst 12091 12087 11810 12096 12098
spec 12094 12005 12095
subst 12086 12088 11811 12099 12100
refl 12083
law 12102
subst 12085 12078 11811 12101 12103
+ 1 12080
= 12081 12105
refl 12079
law 12107
subst 12106 52 1 2910 12108
subst 12082 12083 12014 12104 12109
spec 2917 12006 2918
subst 12077 12079 12014 12110 12111
refl 12074
law 12113
subst 12076 12068 12014 12112 12114
+ 1 12071
= 12072 12116
= 12070 1
* 51 12006
+ 5197 12119
* 51 12010
+ 5197 12121
= 12122 1
+ 51 12119
+ 51 12121
= 12125 226
= 12121 1
* 51 12005
+ 55 12128
* 51 12009
+ 879 12130
= 12131 1
+ 1 12128
+ 5 12130
= 12134 8
= 12130 1
* 51 11801
+ 55 12137
* 51 349
+ 879 12139
= 12140 1
+ 1 12137
+ 5 12139
= 12143 8
spec 56 11801 1292
refl 12142
law 12146
subst 12144 12137 11801 12145 12147
+ 1 12139
= 12140 12149
refl 12138
law 12151
subst 12150 55 1 2806 12152
subst 12141 12142 12005 12148 12153
spec 9904 1 9905
spec 9903 11801 12155
subst 12136 12138 12005 12154 12156
refl 12133
law 12158
subst 12135 12128 12005 12157 12159
+ 1 12130
= 12131 12161
refl 12129
law 12163
subst 12162 55 1 2806 12164
subst 12132 12133 12006 12160 12165
spec 9903 12005 12155
subst 12127 12129 12006 12166 12167
refl 12124
law 12169
subst 12126 12119 12006 12168 12170
+ 1 12121
= 12122 12172
refl 12120
law 12174
subst 12173 5197 51 5277 12175
subst 12123 12124 12007 12171 12176
spec 10621 12006 10622
subst 12118 12120 12007 12177 12178
refl 12069
law 12180
subst 12117 12067 12007 12179 12181
subst 12073 12074 12015 12115 12182
spec 2817 1 2818
spec 2816 12007 12184
subst 12013 12069 12015 12183 12185
subst 12013 12015 11816 12066 12186
* 226 11818
* 2683 11821
= 12189 2814
= 11821 1
* 226 226
* 2683 2683
= 12193 1
+ 226 12005
spec 10478 12005 11042
* 1 226
+ 10619 12197
* 51 2683
* 5 2683
+ 12199 12200
= 12201 1
+ 226 12197
+ 2683 12200
= 12204 10477
= 12200 1
+ 52 11801
+ 2892 349
+ 1 349
= 12208 12209
refl 12207
law 12211
subst 12210 52 1 2910 12212
spec 2917 1 2918
subst 12206 12207 12005 12213 12214
refl 12203
law 12216
subst 12205 12197 12005 12215 12217
+ 1 12200
= 12201 12219
= 12199 1
+ 5197 879
= 12222 1
+ 51 55
+ 51 879
= 12225 226
refl 12224
law 12227
subst 12226 55 1 2806 12228
+ 1 879
= 12222 12230
refl 10620
law 12232
subst 12231 5197 51 5277 12233
subst 12223 12224 226 12229 12234
spec 10621 1 10622
subst 12221 10620 226 12235 12236
refl 12198
law 12238
subst 12220 10619 226 12237 12239
subst 12202 12203 12195 12218 12240
spec 2816 226 12184
subst 12194 12198 12195 12241 12242
subst 12194 12195 12007 12196 12243
* 226 203
* 2683 6
= 12246 2814
refl 12245
law 12248
subst 12247 203 226 11063 12249
* 1 6
= 11821 12251
refl 11818
law 12253
subst 12252 203 226 11063 12254
subst 12191 12245 12192 12250 12255
subst 12191 12192 12007 12244 12256
refl 12188
law 12258
subst 12190 11818 12007 12257 12259
* 1 11821
= 11822 12261
refl 11819
law 12263
subst 12262 203 226 11063 12264
subst 12004 12188 12008 12260 12265
subst 12004 12008 11816 12187 12266
refl 11820
law 12268
subst 12003 11819 11816 12267 12269
subst 11825 11985 11826 12002 12270
subst 11825 11826 11817 11984 12271
subst 11824 11820 11817 12272 12269
+ 51 226
+ 51 12005
* 12274 12275
+ 51 2683
+ 51 12009
* 12277 12278
= 12279 1
+ 1 12014
+ 51 12281
+ 12275 12282
+ 5 12016
+ 51 12284
+ 12278 12285
= 12286 1
+ 12005 12282
+ 51 12288
+ 12009 12285
+ 51 12290
= 12291 226
= 12290 1
+ 11801 12282
+ 1 12294
+ 349 12285
+ 5 12296
= 12297 8
= 12296 1
+ 11801 12281
+ 51 12300
+ 349 12284
+ 51 12302
= 12303 226
= 12302 1
spec 12038 12014 12039
subst 12305 12032 11814 12043 12306
refl 12301
law 12308
subst 12304 12300 11814 12307 12309
spec 11874 12281 11881
subst 12299 12301 11842 12310 12311
refl 12295
law 12313
subst 12298 12294 11842 12312 12314
spec 12045 12282 12046
subst 12293 12295 11843 12315 12316
subst 12293 11843 11816 11844 12317
refl 12289
law 12319
subst 12292 12288 11816 12318 12320
+ 12278 1
+ 51 12044
= 12322 12323
spec 10479 12005 10480
spec 12324 12282 12325
subst 12287 12289 11817 12321 12326
* 51 12275
* 226 12275
+ 12328 12329
* 51 12278
* 2683 12278
+ 12331 12332
= 12333 1
+ 12275 12329
+ 12278 12332
= 12336 12322
= 12332 1
+ 1 11810
+ 12275 12339
+ 5 11827
+ 12278 12341
= 12342 1
+ 12005 12339
+ 51 12344
+ 12009 12341
+ 51 12346
= 12347 226
= 12346 1
+ 11801 12339
+ 1 12350
+ 349 12341
+ 5 12352
= 12353 8
spec 12038 11810 12039
refl 12351
law 12356
subst 12354 12350 12014 12355 12357
spec 12045 12339 12046
subst 12349 12351 12281 12358 12359
refl 12345
law 12361
subst 12348 12344 12281 12360 12362
spec 12324 12339 12325
subst 12343 12345 12282 12363 12364
* 1 12275
+ 12328 12366
* 5 12278
+ 12331 12368
= 12369 1
+ 12275 12366
+ 12278 12368
= 12372 12322
= 12368 1
+ 52 12087
+ 2892 12089
= 12376 1
+ 1 12087
+ 5 12089
= 12379 8
refl 12378
law 12381
subst 12380 12087 11810 12096 12382
+ 1 12089
= 12376 12384
refl 12375
law 12386
subst 12385 52 1 2910 12387
subst 12377 12378 12339 12383 12388
spec 2917 12005 2918
subst 12374 12375 12339 12389 12390
refl 12371
law 12392
subst 12373 12366 12339 12391 12393
+ 1 12368
= 12369 12395
= 12331 1
+ 5197 12128
+ 5197 12130
= 12399 1
+ 51 12128
+ 51 12130
= 12402 226
refl 12401
law 12404
subst 12403 12128 12005 12157 12405
= 12399 12161
refl 12398
law 12408
subst 12407 5197 51 5277 12409
subst 12400 12401 12275 12406 12410
spec 10621 12005 10622
subst 12397 12398 12275 12411 12412
refl 12367
law 12414
subst 12396 12328 12275 12413 12415
subst 12370 12371 12340 12394 12416
spec 2816 12275 12184
subst 12338 12367 12340 12417 12418
subst 12338 12340 12282 12365 12419
refl 12335
law 12421
subst 12337 12329 12282 12420 12422
+ 1 12332
= 12333 12424
refl 12330
law 12426
subst 12425 12328 12275 12413 12427
subst 12334 12335 12283 12423 12428
* 12277 1
+ 55 2814
= 12430 12431
spec 2817 226 2818
spec 12432 12275 12433
subst 12280 12330 12283 12429 12434
subst 12280 12283 11817 12327 12435
* 203 1
s 12437
* 12274 12438
* 12277 11807
= 12440 12430
= 11807 1
+ 12005 51
+ 12009 51
= 12444 1
+ 51 11801
+ 1 12446
spec 9936 11801 9938
+ 11801 51
+ 1 12449
+ 349 51
+ 5 12451
= 12452 8
= 11872 12209
spec 15 11801 1292
spec 12454 51 12455
refl 12450
law 12457
subst 12453 12449 12446 12456 12458
spec 12045 51 12046
subst 12445 12450 12447 12459 12460
subst 12445 12447 12275 12448 12461
s 12005
= 1 12444
+ 12005 0
s 12465
+ 12009 0
s 12467
= 12468 203
add0 12005
law 12470
refl 12466
law 12472
subst 12469 12465 12005 12471 12473
addS 12005 0
law 12475
subst 12445 12466 12463 12474 12476
refl 12443
law 12478
subst 12464 12443 12463 12477 12479
= 11807 203
= 11806 1
* 226 1
* 2683 5
= 12484 1
+ 55 11801
+ 879 349
= 12487 12209
refl 12486
law 12489
subst 12488 55 1 2806 12490
spec 2816 1 12184
subst 12485 12486 12005 12491 12492
= 11806 64
refl 12437
law 12495
subst 12494 203 226 11063 12496
subst 12482 12483 12005 12493 12497
refl 12438
law 12499
subst 12481 12437 12005 12498 12500
subst 12442 12463 12443 12480 12501
subst 12442 12443 12275 12462 12502
refl 12439
law 12504
subst 12441 12438 12275 12503 12505
* 1 11807
= 11808 12507
s 203
= 4657 1
+ 226 51
+ 2683 51
= 12512 1
+ 51 5304
+ 51 2707
= 12515 226
refl 12514
law 12517
subst 12516 5304 226 11047 12518
spec 10478 51 11042
subst 12513 12514 12274 12519 12520
s 226
= 1 12512
+ 226 0
s 12524
+ 2683 0
s 12526
= 12527 203
add0 226
law 12529
refl 12525
law 12531
subst 12528 12524 226 12530 12532
addS 226 0
law 12534
subst 12513 12525 12522 12533 12535
refl 12511
law 12537
subst 12523 12511 12522 12536 12538
= 4657 203
refl 12509
law 12541
subst 12540 203 226 11063 12542
subst 12510 12522 12511 12539 12543
subst 12510 12511 12274 12521 12544
* 12509 12438
refl 12546
law 12547
subst 12508 12509 12274 12545 12548
subst 11809 12439 12276 12506 12549
subst 11809 12276 11817 12436 12550
subst 11809 11817 11820 12273 12551
subst 11804 203 5 11805 12552
mp 11797 11798 12553
intro 12554
mp 11794 1292 12555
intro 12556
gen 12557
mp 206 11788 12558
intro 12559
dne 12560
intro 12561
gen 12562
mp 357 11786 12563
intro 12564
spec 208 1 1292
mp 239 1323 1292
mp 1312 12567 1356
intro 12568
mp 202 12566 12569
intro 12570
gen 12571
mp 348 12565 12572
intro 12573
imp 326 89
all 12575
= 7131 17
imp 12577 89
all 12578
imp 12579 89
imp 12580 89
imp 626 12581
imp 12582 89
imp 12583 89
all 12584
imp 12585 89
* 203 5
spec 310 12587 1292
spec 12586 17 12588
imp 634 89
all 12590
imp 12591 89
spec 12590 1 1292
imp 7138 634
* 391 1
+ 12595 5
= 12596 522
imp 12597 89
all 12598
imp 12599 89
imp 12600 89
imp 4127 12601
imp 12602 89
imp 12603 4136
all 12604
= 319 529
imp 12606 89
all 12607
imp 12608 89
imp 12609 89
imp 317 12610
imp 12611 89
= 529 328
imp 12613 89
all 12614
imp 12615 89
imp 12616 89
imp 317 12617
imp 12618 89
imp 12612 12619
all 12620
all 12621
spec 339 122 1292
spec 12622 17 12623
spec 12605 5 12624
spec 12594 1 12625
mp 326 12626 1292
mp 335 12593 12627
intro 12628
mp 12592 1292 12629
intro 12630
gen 12631
mp 12576 12589 12632
intro 12633
dne 12634
gen 12635
gen 12636
gen 12637
mp 346 12574 12638
intro 12639
mp 325 1292 7261
intro 12641
dne 12642
mp 317 1292 12643
mp 323 1292 1292
intro 12645
intro 12646
mp 325 1292 12647
intro 12648
dne 12649
spec 474 1 1292
= 374 1
= 1 7274
subst 12653 319 137 1292 7285
subst 12652 319 328 7286 12654
mp 329 12651 12655
intro 12656
mp 476 1292 12657
intro 12658
gen 12659
mp 322 12650 12660
intro 12661
dne 12662
mp 332 12644 12663
intro 12664
intro 12665
gen 12666
gen 12667
gen 12668
gen 12669
mp 340 12640 12670
intro 12671
= 299 178
imp 12673 89
all 12674
imp 12675 89
imp 12676 89
imp 297 12677
imp 12678 89
imp 12679 89
all 12680
imp 12681 89
imp 309 12682
all 12683
= 7 178
imp 12685 89
all 12686
imp 12687 89
+ 1093 5
= 12689 0
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
imp 12688 12694
imp 12695 89
imp 12696 89
all 12697
imp 12698 89
ind 309
+ 58 0
= 12701 0
imp 12702 89
all 12703
imp 12704 89
imp 12705 89
imp 230 12706
imp 12707 89
spec 12697 0 1292
mp 230 1292 11004
* 203 0
+ 12711 0
= 12712 0
spec 12703 0 1292
* 6 0
+ 12715 0
= 12716 1
mul0 203
law 12718
add0 12711
law 12720
subst 12717 12711 0 12719 12721
mp 12713 12714 12722
intro 12723
mp 12705 12710 12724
intro 12725
mp 12708 12709 12726
intro 12727
mp 12699 12700 12728
+ 581 5
= 12730 293
imp 12731 89
all 12732
imp 12733 89
imp 12734 89
imp 10105 12735
imp 12736 89
imp 12737 89
all 12738
imp 12739 89
mp 303 1292 1292
intro 12741
intro 12742
mp 305 1292 12743
intro 12744
dne 12745
+ 3165 5
= 12747 571
imp 12748 89
all 12749
imp 12750 89
imp 12751 89
imp 10191 12752
imp 12753 89
imp 12754 89
all 12755
imp 12756 89
= 6 293
imp 12758 89
= 4348 571
imp 12760 89
all 12761
imp 12762 89
+ 581 178
= 12764 293
imp 12765 89
all 12766
imp 12767 89
imp 12768 89
imp 12763 12769
imp 12770 89
spec 12755 6 1292
imp 2706 89
= 4353 5
imp 12774 89
all 12775
imp 12776 89
imp 12773 12777
imp 3740 12778
spec 220 6 1292
spec 12779 293 12780
mp 6513 12781 1292
mp 12759 12782 1292
mp 12763 1292 12783
+ 298 6
= 12785 178
spec 12766 1 1292
+ 578 178
= 12788 1
s 299
s 7307
= 12791 203
refl 12790
law 12793
subst 12792 299 17 1292 12794
addS 298 5
law 12796
subst 12789 12790 178 12795 12797
mp 12786 12787 12798
intro 12799
mp 12768 12784 12800
intro 12801
mp 12771 12772 12802
intro 12803
mp 12757 1292 12804
intro 12805
+ 581 0
= 12807 293
imp 12808 89
all 12809
imp 12810 89
imp 12811 89
imp 1763 12812
imp 12813 89
spec 12755 0 1292
spec 230 122 1292
mp 1763 1292 12816
* 293 203
+ 12818 0
= 12819 178
spec 12809 203 1292
+ 7742 0
= 12822 1
+ 298 293
= 7587 1
+ 64 1
+ 64 178
= 12826 12827
= 1 571
= 1 178
refl 6
law 12831
subst 12830 6 293 1292 12832
refl 293
law 12834
subst 12829 293 6 12833 12835
+ 58 6
refl 12837
law 12838
subst 12828 6 293 12836 12839
subst 12825 12785 178 12798 12840
mulS 293 1
law 12842
add0 12818
law 12844
subst 12823 12818 12824 12843 12845
subst 12823 12824 178 12841 12846
mp 12820 12821 12847
intro 12848
mp 12811 12817 12849
intro 12850
mp 12814 12815 12851
intro 12852
mp 12757 1292 12853
intro 12854
mp 12759 12806 12855
intro 12856
dne 12857
mp 12757 1292 12858
intro 12859
gen 12860
mp 302 12746 12861
intro 12862
dne 12863
intro 12864
mp 305 1292 7477
intro 12866
dne 12867
mp 297 12865 12868
mp 12740 1292 12869
intro 12870
gen 12871
mp 308 1292 12872
intro 12873
dne 12874
intro 12875
gen 12876
mp 12684 12729 12877
gen 12878
mp 311 12672 12879
intro 12880
= 8 293
imp 12882 89
all 12883
imp 12884 89
imp 12885 278
imp 239 12886
all 12887
imp 12888 282
imp 12889 89
imp 12890 89
imp 239 12891
imp 12892 89
imp 12893 89
all 12894
imp 12895 89
imp 290 12896
all 12897
= 8 0
imp 12899 89
all 12900
imp 12901 89
imp 12902 278
imp 239 12903
all 12904
imp 12905 210
imp 12906 89
imp 12907 89
imp 239 12908
imp 12909 89
imp 12910 89
all 12911
imp 12912 89
ind 290
= 59 178
imp 12915 89
all 12916
imp 12917 89
imp 12902 12918
imp 239 12919
all 12920
imp 112 89
imp 12921 12922
imp 12923 89
imp 12924 89
imp 230 12925
imp 12926 89
spec 12911 203 1292
spec 5821 1 5822
spec 5820 0 12929
mp 239 12930 1292
mp 12902 12931 1292
mp 5815 5816 12932
intro 12933
dne 12934
intro 12935
intro 12936
gen 12937
mp 12921 1292 12938
mp 112 12939 7113
intro 12940
mp 12924 12710 12941
intro 12942
mp 12927 12928 12943
intro 12944
mp 12913 12914 12945
= 8 571
imp 12947 89
all 12948
imp 12949 89
imp 12950 278
imp 239 12951
all 12952
imp 645 89
imp 12953 12954
imp 12955 89
imp 12956 89
imp 239 12957
imp 12958 89
imp 12959 89
all 12960
imp 12961 89
* 5 178
= 226 12963
imp 12964 89
all 12965
imp 12966 89
* 17 293
= 59 12968
imp 12969 89
all 12970
imp 12971 89
imp 12885 12972
imp 239 12973
all 12974
= 123 12963
imp 12976 89
all 12977
imp 12978 89
imp 12979 89
imp 12975 12980
imp 12981 89
imp 12982 89
imp 12967 12983
imp 12984 89
spec 12960 12251 1292
= 226 178
imp 12987 89
all 12988
imp 12989 89
spec 246 1 1292
spec 245 6 12991
mp 239 12992 1292
spec 230 5 1292
mp 12990 12993 12994
mp 12967 1292 12995
imp 12830 89
= 70 158
imp 12998 89
all 12999
imp 13000 89
imp 5515 13001
spec 259 1 1292
spec 258 5 13003
spec 13002 178 13004
imp 373 426
imp 239 13006
spec 13007 1 1292
mp 239 13008 1292
spec 261 17 10313
spec 219 178 7839
mp 12885 13011 1292
mp 12997 13012 1292
mp 297 13010 13013
mp 274 13009 13014
mp 278 13005 13015
mp 12972 1292 13016
intro 13017
= 64 12963
spec 12970 5 1292
= 2741 12968
subst 1353 1 178 1292 1355
* 1 293
= 298 13023
spec 66 178 1292
spec 13024 5 13025
subst 13021 178 1 13022 13026
mp 13019 13020 13027
intro 13028
mp 12972 1292 13029
intro 13030
mp 12997 13018 13031
intro 13032
dne 13033
intro 13034
intro 13035
gen 13036
mp 12975 1292 13037
= 8 12963
imp 13039 89
all 13040
imp 13041 89
spec 5720 1 5721
spec 7999 12251 13043
mp 131 13044 1292
spec 269 1 1292
spec 268 6 13046
mp 12990 13047 12994
mp 13042 13045 13048
mp 12979 13038 13049
intro 13050
mp 12982 12996 13051
intro 13052
mp 12985 12986 13053
intro 13054
intro 13055
mp 131 1292 1292
intro 13057
intro 13058
mp 283 1292 13059
intro 13060
dne 13061
mp 131 13056 13062
intro 13063
mp 281 1292 1292
intro 13065
intro 13066
mp 283 1292 13067
intro 13068
dne 13069
mp 281 13064 13070
intro 13071
mp 284 1292 1292
intro 13073
intro 13074
mp 286 1292 13075
intro 13076
dne 13077
mp 284 13072 13078
intro 13079
mp 286 1292 6470
intro 13081
dne 13082
mp 239 13080 13083
intro 13084
mp 287 13085 1292
mp 12962 1292 13086
intro 13087
gen 13088
mp 289 1292 13089
intro 13090
dne 13091
intro 13092
gen 13093
mp 12898 12946 13094
gen 13095
mp 292 12881 13096
intro 13097
+ 8499 1
= 13099 69
imp 13100 89
all 13101
imp 13102 89
= 25 8499
imp 13104 89
all 13105
imp 13106 89
= 123 9294
imp 13108 89
all 13109
imp 13110 89
+ 9294 1
= 13112 5
imp 13113 89
all 13114
imp 13115 89
imp 13116 131
imp 13111 13117
spec 8000 2892 8001
spec 13118 59 13119
= 5 2892
spec 7846 2892 7847
= 1 8499
refl 2892
law 13124
subst 13123 2892 5 8522 13125
mp 13121 13122 13126
mp 13107 13120 13127
= 13112 158
imp 13129 89
all 13130
imp 13131 89
imp 239 13132
imp 5360 13133
= 157 3495
imp 13135 89
all 13136
imp 13137 89
imp 118 13138
imp 5364 13139
all 13140
= 1970 122
imp 13142 89
all 13143
imp 13144 89
+ 5973 1
= 13146 158
imp 13147 89
all 13148
imp 13149 89
imp 118 13150
imp 13145 13151
all 13152
all 13153
spec 167 5 1292
spec 13154 5 13155
spec 13141 51 13156
spec 13134 1 13157
mp 6505 13158 6507
mp 239 13159 1292
mp 13103 13128 13160
intro 13161
gen 13162
gen 13163
mp 270 13098 13164
intro 13165
+ 2711 1
= 13167 2707
imp 13168 89
all 13169
imp 13170 89
= 2851 18
imp 13172 89
all 13173
imp 13174 89
imp 13175 7997
all 13176
spec 176 5 1292
spec 13177 1 13178
spec 174 51 13179
= 179 2707
imp 13181 89
all 13182
imp 13183 89
= 13167 178
imp 13185 89
all 13186
imp 13187 89
+ 2635 1
= 13189 293
imp 13190 89
all 13191
imp 13192 89
= 13189 5
imp 13194 89
all 13195
imp 13196 89
imp 3740 13197
imp 13193 13198
+ 2637 1
= 13200 17
imp 13201 89
all 13202
imp 13203 89
= 13200 5
imp 13205 89
all 13206
imp 13207 89
imp 118 13208
imp 13204 13209
all 13210
spec 135 2707 1292
spec 13211 6 13212
spec 13199 5304 13213
= 2707 6
imp 2713 13197
spec 120 2707 1292
spec 13216 6 13217
subst 12830 6 2683 2729 12832
subst 2713 2683 6 13219 2710
mp 13215 13218 13220
mp 13188 13214 13221
= 7 2707
imp 13223 89
all 13224
imp 13225 89
= 675 178
imp 13227 89
all 13228
imp 13229 89
imp 196 3740
imp 13230 13231
spec 3753 203 3754
spec 13232 5304 13233
mp 183 13234 1292
= 203 5304
imp 11045 196
spec 120 203 1292
spec 13237 5304 13238
subst 11048 5304 226 11047 11061
subst 11045 226 5304 13240 11063
mp 13236 13239 13241
mp 13226 13235 13242
mp 13184 13222 13243
mp 13171 13180 13244
intro 13245
gen 13246
gen 13247
mp 263 13166 13248
intro 13249
= 740 358
imp 13251 89
all 13252
imp 13253 89
* 122 64
= 13255 69
spec 13252 64 1292
* 137 9111
= 13258 1
* 248 5
* 3495 17
= 13261 2741
refl 13260
law 13263
subst 13262 248 17 1292 13264
= 1 13261
spec 9808 1 9809
spec 9337 5 13267
subst 13266 13260 13255 13268 13264
subst 13259 13260 69 13265 13269
mp 13256 13257 13270
intro 13271
mp 13254 1292 13272
intro 13273
gen 13274
mp 251 1292 13275
intro 13276
dne 13277
intro 13278
gen 13279
gen 13280
gen 13281
mp 260 13250 13282
intro 13283
+ 5197 1
= 13285 69
imp 13286 89
all 13287
imp 13288 89
= 226 5197
imp 13290 89
all 13291
imp 13292 89
= 13285 5
imp 13294 89
all 13295
imp 13296 89
imp 13297 239
imp 13293 13298
spec 5821 5197 5822
spec 13299 59 13300
= 51 5197
= 51 1
imp 13303 239
spec 120 51 1292
spec 13304 5197 13305
= 1 5197
refl 5197
law 13308
subst 13307 5197 51 5277 13309
mp 13302 13306 13310
mp 13293 13301 13311
= 13285 158
imp 13313 89
all 13314
imp 13315 89
imp 239 13316
imp 503 13317
= 8056 3495
imp 13319 89
all 13320
imp 13321 89
imp 118 13322
imp 369 13323
all 13324
spec 8071 5 8072
spec 13325 51 13326
spec 13318 1 13327
mp 235 13328 1292
mp 239 13329 1292
mp 13289 13312 13330
intro 13331
intro 13332
gen 13333
gen 13334
mp 247 13284 13335
intro 13336
imp 107 230
spec 185 0 1292
spec 13338 1 13339
mp 107 13340 10087
gen 13341
mp 231 13337 13342
intro 13343
spec 3753 1 3754
spec 10081 5 13345
spec 4638 1 4639
mp 118 13347 1292
mp 197 13348 1292
mp 196 13346 13349
mp 214 13350 1292
mp 5327 5328 13351
intro 13352
dne 13353
intro 13354
intro 13355
gen 13356
gen 13357
mp 225 13344 13358
intro 13359
mp 202 12566 1292
= 572 122
imp 13362 89
all 13363
imp 13364 89
spec 13363 1 1292
+ 571 5
= 13367 1
= 1 143
refl 145
law 13370
subst 13369 145 17 1292 13371
subst 3181 17 145 13372 3189
= 13367 138
+ 51 6309
+ 122 203
+ 137 6
= 1 13377
= 13377 1
+ 137 2683
= 13380 1
+ 51 2792
= 13382 226
spec 2641 1 2642
refl 2829
law 13385
subst 13383 123 6309 13384 13386
spec 2696 1 2702
subst 13381 2829 13375 13387 13388
= 13377 138
refl 13376
law 13391
subst 13390 203 226 11063 13392
subst 13379 2828 13375 13389 13393
subst 13378 13376 13375 13394 13392
+ 2623 1
+ 2826 5
= 13397 1
+ 2826 1
= 13399 2695
spec 10479 122 10480
spec 13400 1 13401
subst 13398 2829 13375 13387 13402
= 13367 13
refl 675
law 13405
subst 13404 293 2623 9470 13406
subst 13368 13396 13375 13403 13407
subst 13368 13375 13376 13395 13408
subst 13374 203 5 11805 13409
subst 13368 145 17 13373 13410
mp 10076 13366 13411
intro 13412
mp 13365 1292 13413
intro 13414
gen 13415
mp 206 13361 13416
intro 13417
dne 13418
mp 10079 1292 13419
intro 13420
= 122 123
= 1 9456
refl 2437
law 13424
subst 13423 2437 17 2439 13425
subst 13422 0 1 1356 13426
subst 3325 25 5 1292 13427
mp 37 1292 13428
intro 13429
dne 13430
mp 10079 1292 13431
intro 13432
mp 202 13421 13433
intro 13434
dne 13435
mp 10079 1292 13436
intro 13437
gen 13438
mp 117 1292 13439
intro 13440
dne 13441
intro 13442
intro 13443
gen 13444
gen 13445
mp 221 13360 13446
intro 13447
imp 196 89
= 8 178
imp 13450 89
all 13451
imp 13452 89
imp 13449 13453
all 13454
imp 216 13455
all 13456
imp 107 89
imp 13458 12902
all 13459
ind 216
mp 107 1292 10087
intro 13462
dne 13463
intro 13464
gen 13465
mp 13460 13461 13466
= 25 293
imp 13468 89
all 13469
imp 13470 89
spec 185 1 1292
spec 184 17 13472
imp 12954 373
spec 13474 1 1292
= 572 6
imp 13476 89
all 13477
imp 13478 89
imp 645 13479
spec 185 17 1292
spec 13480 1 13481
mp 131 13482 1292
subst 3750 203 5 11805 13483
mp 10079 1292 13484
intro 13485
mp 282 13475 13486
mp 274 13473 13487
subst 12950 203 5 11805 13488
mp 13471 1292 13489
intro 13490
gen 13491
mp 206 13361 13492
intro 13493
dne 13494
mp 13453 1292 13495
intro 13496
spec 107 6 1292
subst 12885 0 1 1356 13498
mp 13453 1292 13499
intro 13500
mp 202 13497 13501
intro 13502
dne 13503
intro 13504
gen 13505
intro 13506
gen 13507
mp 13457 13467 13508
mp 217 13448 13509
intro 13510
= 203 0
imp 13512 89
= 6 203
imp 13514 89
all 13515
imp 13516 89
imp 13513 13517
imp 208 13518
all 13519
= 0 0
imp 13521 89
= 0 203
imp 13523 89
all 13524
imp 13525 89
imp 13522 13526
ind 208
mp 13521 1292 1657
intro 13529
dne 13530
intro 13531
mp 13527 13528 13532
= 203 203
spec 13515 1 1292
refl 203
law 13536
mp 13534 13535 13537
intro 13538
intro 13539
intro 13540
gen 13541
mp 13520 13533 13542
mp 209 13511 13543
intro 13544
mp 196 13346 1292
spec 120 1 1292
spec 119 5 13547
subst 1752 5 1 1292 1754
mp 1353 13548 13549
mp 214 13546 13550
mp 5327 5328 13551
intro 13552
intro 13553
gen 13554
gen 13555
mp 200 13545 13556
intro 13557
nz 1
law 13559
+ 5 203
= 13561 2714
+ 1 6
= 13563 5286
= 6 0
imp 13564 13565
+ 1 178
= 13567 13
= 178 5
imp 13568 13569
all 13570
spec 46 203 1292
spec 13571 0 13572
spec 13566 5 13573
+ 17 6
= 13575 1
= 1 2437
refl 2714
law 13578
subst 13577 2714 5 2719 13579
subst 11022 5 2714 13580 1292
+ 17 2683
= 13582 1
spec 2627 1 2633
subst 13583 9935 11019 11029 13584
= 13575 25
refl 13561
law 13587
subst 13586 203 226 11063 13588
subst 13576 9934 11019 13585 13589
subst 13576 11019 7 11040 13590
subst 13576 7 2714 13581 13591
mp 13562 13574 13592
mp 13512 13560 13593
mp 89 1292 13594
intro 13595
gen 13596
mp 189 1292 13597
intro 13598
dne 13599
intro 13600
gen 13601
mp 192 13558 13602
intro 13603
spec 13228 1 1292
+ 293 5
= 13606 203
= 1 145
refl 25
law 13609
subst 13608 25 5 1292 13610
subst 1752 5 25 13611 1754
= 13606 1
+ 51 42
s 25
= 1 2612
= 2612 1
+ 42 51
= 2619 1
+ 1 2685
spec 9936 17 9938
+ 1 2711
= 2636 8
refl 13622
law 13624
subst 13623 2711 2685 11420 13625
+ 2615 1
= 13627 2629
spec 22 17 8446
spec 13628 51 13629
subst 13619 13622 13620 13626 13630
subst 13619 13620 13614 13621 13631
s 42
= 1 2619
+ 42 0
s 13635
= 2660 203
add0 42
law 13638
refl 13636
law 13640
subst 13637 13635 42 13639 13641
addS 42 0
law 13643
subst 13619 13636 13633 13642 13644
refl 13618
law 13646
subst 13634 13618 13633 13645 13647
= 2612 203
spec 6310 1 6311
refl 13615
law 13651
subst 13649 25 42 13650 13652
subst 13617 13633 13618 13648 13653
subst 13617 13618 13614 13632 13654
subst 13616 13615 13614 13655 13652
+ 2623 5
= 13657 1
= 2688 226
refl 2626
law 13660
subst 13659 25 42 13650 13661
= 13396 2829
spec 10479 17 10480
spec 13663 1 13664
subst 13658 2626 13614 13662 13665
= 13606 13
refl 179
law 13668
subst 13667 178 2685 11433 13669
subst 13613 11030 13614 13666 13670
subst 13613 13614 13615 13656 13671
subst 13607 25 5 13612 13672
mp 180 13605 13673
intro 13674
mp 13230 1292 13675
intro 13676
gen 13677
mp 117 1292 13678
intro 13679
dne 13680
intro 13681
gen 13682
gen 13683
mp 186 13604 13684
intro 13685
spec 140 1 1292
+ 123 5
= 13688 18
= 2851 123
= 2792 122
imp 13690 13691
= 6017 8
= 6016 5
imp 13693 13694
all 13695
spec 40 123 1292
spec 13696 17 13697
spec 13692 5 13698
+ 2792 17
= 13700 1
+ 1 2615
+ 143 5
= 1 13703
= 13703 1
+ 2620 5
= 13706 1
+ 5 6309
spec 32 122 8745
+ 17 2792
= 13710 25
refl 2629
law 13712
subst 13711 123 6309 13384 13713
spec 2649 1 2653
subst 13707 2629 13708 13714 13715
subst 13707 13708 13702 13709 13716
= 13703 13
refl 169
law 13719
subst 13718 145 2615 2676 13720
subst 13705 13627 13702 13717 13721
subst 13704 169 13702 13722 13720
+ 6309 5
+ 5 137
+ 13725 17
= 13726 1
+ 1 145
+ 5 143
= 13729 8
refl 13728
law 13731
subst 13730 145 2615 2676 13732
+ 13725 1
= 13734 2832
spec 22 122 8446
spec 13735 5 13736
subst 13727 13728 13702 13733 13737
= 13700 42
refl 13688
law 13740
subst 13739 123 6309 13384 13741
subst 13701 13724 13702 13738 13742
subst 13701 13702 169 13723 13743
subst 13701 169 18 1292 13744
mp 13689 13699 13745
mp 124 13687 13746
intro 13747
mp 142 1292 13748
intro 13749
gen 13750
mp 172 1292 13751
intro 13752
dne 13753
intro 13754
gen 13755
gen 13756
gen 13757
mp 177 13686 13758
intro 13759
* 374 122
+ 13761 1
= 13762 156
imp 13763 89
all 13764
imp 13765 89
* 522 137
+ 13767 1
= 13768 13761
imp 13769 89
all 13770
imp 13771 89
+ 2768 740
+ 13761 13773
= 13774 156
spec 13770 13773 1292
+ 9112 64
+ 13767 13777
= 13778 2781
= 1 8292
refl 485
law 13781
subst 13780 485 137 1292 13782
subst 7276 137 485 13783 7278
* 8292 5
+ 9112 13785
+ 13767 13786
* 8292 1
= 13787 13788
= 1 2792
refl 123
law 13791
subst 13790 123 17 1292 13792
subst 3181 17 123 13793 3189
= 13787 1
+ 2768 9221
+ 2772 13796
+ 64 13797
* 485 123
* 8292 2792
= 1 13800
= 13800 1
+ 5 374
* 13803 6309
+ 17 522
* 13805 13725
= 13806 1
+ 64 2768
+ 2772 9221
+ 13808 13809
+ 9111 9112
* 137 522
+ 8350 13812
+ 13811 13813
= 13814 1
+ 2768 13809
+ 64 13816
+ 9112 13813
+ 9111 13818
= 13819 9130
+ 9112 8377
+ 8350 10464
= 13821 13822
spec 11477 2772 11478
spec 13823 9221 13824
refl 13817
law 13826
subst 13820 13816 13797 13825 13827
+ 13811 1
+ 9111 10464
= 13829 13830
spec 9241 2768 9242
spec 13831 13809 13832
subst 13815 13817 13798 13828 13833
* 5 6309
* 374 6309
+ 13835 13836
* 17 13725
* 522 13725
+ 13838 13839
= 13840 1
+ 13808 13836
+ 13811 13839
= 13843 13829
= 13839 1
+ 848 13761
+ 5985 13767
= 13847 1
+ 2772 13761
+ 8350 13767
= 13850 8377
spec 8951 122 8952
refl 13849
law 13853
subst 13851 13761 9221 13852 13854
+ 1 13767
= 13847 13856
refl 13846
law 13858
subst 13857 848 2772 8953 13859
subst 13848 13849 13809 13855 13860
* 522 8
+ 5985 1881
= 13862 13863
* 529 8
* 529 5
+ 13866 11621
= 13865 13867
all 13868
spec 74 374 1292
spec 13869 1 13870
spec 13864 122 13871
subst 13845 13846 13809 13861 13872
refl 13842
law 13874
subst 13844 13836 13809 13873 13875
+ 1 13839
= 13840 13877
= 13838 1
+ 59 2768
+ 69 9112
= 13881 11299
refl 13880
law 13883
subst 13882 59 64 10524 13884
spec 8513 1 8514
spec 72 122 13886
subst 13879 13880 13808 13885 13887
refl 13837
law 13889
subst 13878 13835 13808 13888 13890
subst 13841 13842 13810 13876 13891
* 13805 1
+ 70 1881
= 13893 13894
* 145 1
+ 248 59
= 13896 13897
all 13898
spec 80 5 1292
spec 13899 374 13900
spec 13895 6309 13901
subst 13807 13837 13810 13892 13902
subst 13807 13810 13798 13834 13903
* 13803 123
* 13805 2792
= 13906 13893
refl 13905
law 13908
subst 13907 123 6309 13384 13909
* 1 2792
= 13800 13911
spec 8600 5 8601
refl 13799
law 13914
subst 13912 485 13803 13913 13915
subst 13802 13905 13804 13910 13916
subst 13802 13804 13798 13904 13917
subst 13801 13799 13798 13918 13915
+ 2772 2768
+ 64 13920
+ 9221 13921
+ 8350 9112
+ 9111 13923
+ 13812 13924
= 13925 1
+ 9221 13920
+ 64 13927
+ 13812 13923
+ 9111 13929
= 13930 9130
= 13929 1
+ 9221 2768
+ 2772 13933
+ 13812 9112
+ 8350 13935
= 13936 8377
+ 13812 1
+ 1 13812
= 13938 13939
spec 15 9221 1292
spec 13940 2768 13941
refl 13934
law 13943
subst 13937 13933 13796 13942 13944
+ 13812 8377
+ 8350 13938
= 13946 13947
* 374 529
+ 13949 8
+ 13949 1
+ 5 13951
= 13950 13952
all 13953
spec 34 9221 1292
spec 13954 2772 13955
spec 13948 2768 13956
subst 13932 13934 13797 13945 13957
refl 13928
law 13959
subst 13931 13927 13797 13958 13960
+ 13812 9130
+ 9111 13938
= 13962 13963
spec 13954 64 13955
spec 13964 13920 13965
subst 13926 13928 13798 13961 13966
* 485 1
+ 2768 13968
+ 9221 13969
+ 13812 13786
= 13971 13938
= 13786 1
+ 64 2772
+ 2768 13974
+ 9111 8350
+ 9112 13976
= 13977 1
+ 2768 2772
+ 64 13979
+ 9112 8350
+ 9111 13981
= 13982 9130
spec 11300 2772 11301
refl 13980
law 13985
subst 13983 13979 13920 13984 13986
+ 9112 9130
= 13988 13830
spec 11477 64 11478
spec 13989 2772 13990
subst 13978 13980 13921 13987 13991
= 13786 10464
= 13785 1
* 13803 1
* 13805 5
= 13996 1
+ 59 848
+ 69 5985
= 13999 1
+ 64 848
+ 9111 5985
= 14002 9130
refl 14001
law 14004
subst 14003 848 2772 8953 14005
= 13999 8957
refl 13998
law 14008
subst 14007 59 64 10524 14009
subst 14000 14001 13974 14006 14010
spec 13895 1 13901
subst 13997 13998 13974 14011 14012
= 13785 64
refl 13968
law 14015
subst 14014 485 13803 13913 14016
subst 13994 13995 13974 14013 14017
refl 13969
law 14019
subst 13993 13968 13974 14018 14020
subst 13973 13975 13921 13992 14021
refl 13970
law 14023
subst 13972 13969 13921 14022 14024
+ 1 13786
= 13787 14026
+ 13761 13969
refl 14028
law 14029
subst 14027 13761 9221 13852 14030
subst 13795 13970 13922 14025 14031
subst 13795 13922 13798 13967 14032
subst 13795 13798 13799 13919 14033
subst 13789 123 17 13794 14034
subst 13779 485 137 13784 14035
mp 13775 13776 14036
intro 14037
mp 13772 1292 14038
intro 14039
gen 14040
mp 126 1292 14041
intro 14042
dne 14043
mp 13766 1292 14044
intro 14045
gen 14046
mp 141 1292 14047
intro 14048
dne 14049
intro 14050
intro 14051
gen 14052
gen 14053
gen 14054
gen 14055
mp 168 13760 14056
intro 14057
+ 2598 1
= 14059 143
imp 14060 89
all 14061
imp 14062 89
+ 1175 1
= 14064 2598
imp 14065 89
all 14066
imp 14067 89
+ 2598 8
= 14069 143
spec 14066 8 1292
+ 1175 18
= 14072 6309
+ 8292 1
= 14072 14074
= 14072 1
+ 5 2750
+ 1 14077
+ 485 123
+ 8292 2792
= 1 14080
= 14080 1
+ 13803 6309
+ 13805 13725
= 14084 1
+ 1 2750
+ 5 14086
spec 32 2750 8745
+ 374 6309
+ 5 14089
+ 522 13725
+ 17 14091
= 14092 25
= 14091 1
+ 1 2598
+ 5 1175
= 14096 8
spec 8600 122 8601
refl 14095
law 14099
subst 14097 2598 2750 14098 14100
+ 522 8
+ 5 6066
= 14102 14103
+ 529 8
+ 5 3727
= 14105 14106
all 14107
spec 34 374 1292
spec 14108 1 14109
spec 14104 122 14110
subst 14094 14095 14086 14101 14111
refl 14090
law 14113
subst 14093 14089 14086 14112 14114
+ 13805 1
+ 17 6066
= 14116 14117
spec 2651 374 2652
spec 14118 6309 14119
subst 14085 14090 14087 14115 14120
subst 14085 14087 14078 14088 14121
+ 13803 123
+ 13805 2792
= 14124 14116
refl 14123
law 14126
subst 14125 123 6309 13384 14127
+ 1 2792
= 14080 14129
refl 14079
law 14131
subst 14130 485 13803 13913 14132
subst 14082 14123 14083 14128 14133
subst 14082 14083 14078 14122 14134
subst 14081 14079 14078 14135 14132
+ 2750 13
+ 137 522
+ 14138 8455
= 14139 1
+ 1 13803
+ 122 14141
+ 5 13805
+ 137 14143
= 14144 1
+ 122 13803
+ 1 14146
+ 137 13805
+ 5 14148
= 14149 8
+ 137 25
= 14151 2648
spec 2700 5 2701
spec 14152 374 14153
refl 14147
law 14155
subst 14150 14146 14077 14154 14156
spec 2833 13803 8889
subst 14145 14147 14078 14157 14158
+ 374 13
+ 122 14160
+ 522 8455
+ 137 14162
= 14163 138
= 14162 1
+ 1 485
+ 5 8292
= 14167 8
refl 14166
law 14169
subst 14168 485 13803 13913 14170
spec 14104 5 14110
subst 14165 14166 14141 14171 14172
refl 14161
law 14174
subst 14164 14160 14141 14173 14175
+ 14138 1
+ 137 6066
= 14177 14178
+ 485 1
= 14180 2697
all 14181
spec 23 122 1292
spec 14182 374 14183
spec 14179 13 14184
subst 14140 14161 14142 14176 14185
subst 14140 14142 14078 14159 14186
+ 2750 8
+ 14138 18
= 14189 14177
refl 14188
law 14191
subst 14190 8 13 8691 14192
+ 1 18
= 14072 14194
refl 14069
law 14196
subst 14195 2598 2750 14098 14197
subst 14076 14188 14137 14193 14198
subst 14076 14137 14078 14187 14199
subst 14076 14078 14079 14136 14200
subst 14075 123 17 13794 14201
subst 14073 485 137 13784 14202
mp 14070 14071 14203
intro 14204
mp 14068 1292 14205
intro 14206
gen 14207
mp 126 1292 14208
intro 14209
dne 14210
mp 14063 1292 14211
intro 14212
gen 14213
mp 141 1292 14214
intro 14215
dne 14216
intro 14217
intro 14218
gen 14219
gen 14220
gen 14221
gen 14222
mp 155 14058 14223
intro 14224
= 2831 17
spec 13143 8 1292
+ 374 18
= 14228 1
= 14228 13
= 1 6016
subst 14231 2792 122 1292 6144
subst 5886 122 2792 14232 5888
+ 1 13725
+ 6016 5
= 1 14235
= 14235 1
+ 6306 5
= 14238 1
+ 5 2640
spec 32 137 8745
+ 17 485
= 14242 25
spec 2842 1 2843
refl 2832
law 14245
subst 14243 138 2640 14244 14246
+ 6306 1
+ 17 1970
= 14248 14249
spec 2651 137 2652
spec 14250 1 14251
subst 14239 2832 14240 14247 14252
subst 14239 14240 14234 14241 14253
= 14235 13
spec 2842 5 2843
refl 2851
law 14257
subst 14255 2792 13725 14256 14258
subst 14237 13734 14234 14254 14259
subst 14236 2851 14234 14260 14258
+ 137 13
+ 374 8455
= 14263 1
+ 5 6016
= 14265 8
refl 14129
law 14267
subst 14266 2792 13725 14256 14268
all 14104
spec 34 137 1292
spec 14270 1 14271
spec 2699 5 14272
subst 14264 14129 14234 14269 14273
= 14228 1970
refl 2831
law 14276
subst 14275 8 13 8691 14277
subst 14229 14262 14234 14274 14278
subst 14229 14234 2851 14261 14279
subst 14230 2792 122 14233 14280
subst 14229 123 17 13794 14281
mp 14226 14227 14282
intro 14283
mp 13145 1292 14284
intro 14285
gen 14286
mp 126 1292 14287
intro 14288
dne 14289
mp 7997 1292 14290
intro 14291
gen 14292
mp 126 1292 14293
intro 14294
dne 14295
intro 14296
intro 14297
gen 14298
gen 14299
gen 14300
mp 136 14225 14301
intro 14302
= 2714 1
spec 116 0 1292
= 2437 1
subst 14306 5 1 1292 2719
mp 14304 14305 14307
intro 14308
intro 14309
gen 14310
gen 14311
mp 121 14303 14312
intro 14313
= 5304 203
spec 110 51 1292
= 1 6
subst 14317 203 226 11063 13537
subst 11049 226 203 14318 11047
mp 14315 14316 14319
intro 14320
gen 14321
mp 113 14314 14322
intro 14323
spec 105 1 1292
spec 3 1 1292
mp 3 14325 14326
intro 14327
gen 14328
mp 108 14324 14329
intro 14330
= 5286 1
spec 100 0 1292
mp 14332 14333 11053
intro 14334
gen 14335
mp 103 14331 14336
intro 14337
spec 95 1 1292
mp 56 14339 2806
intro 14340
gen 14341
mp 98 14338 14342
intro 14343
spec 90 51 1292
mp 53 14345 2910
intro 14346
gen 14347
mp 93 14344 14348
intro 14349
* 69 203
* 5 203
* 17 14352
= 14351 14353
imp 84 14354
all 14355
* 59 0
* 1 0
* 5 14358
= 14357 14359
ind 84
* 69 0
= 14362 1
* 5 0
* 17 0
= 14365 70
= 1 14364
mul0 1
law 14368
refl 14358
law 14370
subst 14367 14358 0 14369 14371
refl 14364
law 14373
subst 14366 0 14358 14372 14374
= 1 14365
mul0 5
law 14377
subst 14376 14364 0 14378 14374
subst 1312 14364 14359 14375 14379
mul0 59
law 14381
subst 14363 0 14359 14380 14382
mp 14360 14361 14383
* 358 6
= 14385 1
+ 82 69
* 358 5
+ 14388 358
= 14389 1
+ 83 69
+ 11728 358
= 14392 1
+ 59 5
* 17 14394
+ 69 17
* 122 14396
= 14397 248
* 17 6
= 1 14399
mulS 5 1
law 14401
refl 14352
law 14403
subst 14400 14352 14394 14402 14404
refl 14395
law 14406
subst 14398 14394 14352 14405 14407
= 1 14397
+ 69 1
* 122 14410
+ 11728 248
= 14411 14412
spec 9307 59 9308
spec 14413 5 14414
subst 14409 14395 14391 14415 14407
subst 14393 14395 14353 14408 14416
= 14389 10824
refl 14387
law 14419
subst 14418 82 83 1292 14420
subst 14390 14391 14353 14417 14421
mulS 69 1
law 14423
subst 14386 14387 14353 14422 14424
intro 14425
gen 14426
mp 14356 14384 14427
gen 14428
gen 14429
mp 87 14350 14430
intro 14431
+ 122 17
* 14433 5
= 14434 1
* 1 18
* 5 14433
= 14437 1
+ 2741 64
+ 2768 9111
= 14440 1
+ 70 64
+ 158 9111
+ 158 1
= 14443 14444
spec 66 1 1292
spec 65 5 14446
refl 14442
law 14448
subst 14445 64 59 14447 14449
+ 1 9111
= 14440 14451
spec 65 17 14446
refl 14439
law 14454
subst 14452 2741 70 14453 14455
subst 14441 14442 77 14450 14456
spec 2901 5 2903
subst 14438 14439 77 14457 14458
* 14433 1
* 1 14433
= 14460 14461
spec 66 18 1292
spec 14462 1 14463
subst 14435 14436 77 14459 14464
gen 14465
gen 14466
gen 14467
mp 81 14432 14468
intro 14469
* 17 13561
* 17 203
+ 69 14472
= 14471 14473
imp 72 14474
all 14475
* 5 5286
+ 59 14364
= 14477 14478
ind 72
* 17 2714
= 14481 1
= 69 1
+ 59 0
+ 69 0
= 14485 14410
refl 14484
law 14487
subst 14486 0 14364 14379 14488
= 1 14485
add0 59
law 14491
subst 14490 14484 59 14492 14488
subst 14483 14484 14478 14489 14493
= 14481 70
refl 14477
law 14496
subst 14495 5286 1 11053 14497
subst 14482 59 14478 14494 14498
mp 14479 14480 14499
* 122 13575
= 14501 1
* 17 9
s 18
* 122 14504
= 14505 1
+ 68 17
* 122 18
+ 14508 122
= 14509 1
+ 71 17
+ 358 158
+ 14512 122
= 14513 1
+ 70 17
+ 69 14515
+ 158 122
+ 358 14517
+ 358 1
= 14518 14519
* 122 6
= 1 14521
mulS 17 1
law 14523
refl 14472
law 14525
subst 14522 14472 14515 14524 14526
refl 14516
law 14528
subst 14520 14515 14472 14527 14529
+ 14512 1
+ 358 14444
= 14531 14532
+ 9083 5
+ 14534 1
+ 9083 8
= 14535 14536
all 14537
spec 23 69 1292
spec 14538 70 14539
spec 14533 17 14540
subst 14514 14516 14473 14530 14541
= 14509 6309
refl 14507
law 14544
subst 14543 68 71 1292 14545
subst 14510 14511 14473 14542 14546
mulS 17 8
law 14548
subst 14506 14507 14473 14547 14549
= 14501 248
addS 5 1
law 14552
refl 14471
law 14554
subst 14551 13561 9 14553 14555
subst 14502 14503 14473 14550 14556
intro 14557
gen 14558
mp 14476 14500 14559
gen 14560
gen 14561
mp 75 14470 14562
intro 14563
= 14352 12587
imp 65 14565
all 14566
= 14358 48
ind 65
= 14364 1
subst 1676 48 0 1674 1678
subst 14570 0 48 14571 14369
mp 14568 14569 14572
= 14399 1
= 14396 1
+ 64 5
= 1 4654
spec 62 1 1292
spec 61 5 14578
refl 12587
law 14580
subst 14577 12587 14576 14579 14581
= 14396 42
refl 14394
law 14584
subst 14583 59 64 1292 14585
subst 14575 14576 12587 14582 14586
subst 14574 14394 12587 14587 14402
intro 14588
gen 14589
mp 14567 14573 14590
gen 14591
mp 67 14564 14592
intro 14593
* 6 203
+ 14352 203
= 14595 14596
imp 61 14597
all 14598
+ 14358 0
= 12711 14600
ind 61
= 12715 1
+ 14364 0
= 1 14604
add0 14358
law 14606
refl 14600
law 14608
subst 14605 14600 14358 14607 14609
subst 1312 14358 14600 14610 14372
subst 14603 0 14600 14611 12719
mp 14601 14602 14612
* 178 6
= 14614 1
+ 898 178
= 14616 1
+ 60 6
+ 69 5
+ 14619 178
= 14620 1
+ 60 5
s 14622
+ 14619 17
s 14624
= 14625 1
+ 14394 1
s 14627
+ 14396 5
s 14629
= 14630 1
+ 14394 203
+ 14396 6
= 14633 13563
refl 14632
law 14635
subst 14634 14394 14352 14405 14636
= 1 14633
addS 14394 1
law 14639
subst 14638 14632 14628 14640 14636
subst 14631 14632 14596 14637 14641
= 14625 203
+ 14619 1
+ 14410 5
= 14644 14645
+ 455 1
+ 14519 5
= 14647 14648
all 14649
spec 29 59 1292
spec 14650 1 14651
spec 14646 5 14652
refl 14623
law 14654
subst 14643 14622 14627 14653 14655
subst 14626 14628 14596 14642 14656
addS 60 5
law 14658
subst 14621 14623 14596 14657 14659
= 14616 13567
subst 14661 58 60 1292 12839
subst 14617 14618 14596 14660 14662
mulS 6 1
law 14664
subst 14615 12837 14596 14663 14665
intro 14666
gen 14667
mp 14599 14613 14668
gen 14669
mp 63 14594 14670
intro 14671
* 51 203
= 14673 203
imp 56 14674
all 14675
* 51 0
= 14677 0
ind 56
mul0 51
law 14680
mp 14678 14679 14681
* 51 6
= 14683 1
+ 55 51
+ 879 51
= 14686 1
+ 55 0
s 14688
+ 879 0
s 14690
= 14691 1
s 55
= 880 203
refl 14693
law 14695
subst 14694 55 1 1292 14696
= 14691 203
add0 55
law 14699
refl 14689
law 14701
subst 14698 14688 55 14700 14702
subst 14692 14693 203 14697 14703
addS 55 0
law 14705
subst 14687 14689 203 14704 14706
mulS 51 1
law 14708
subst 14684 14685 203 14707 14709
intro 14710
gen 14711
mp 14676 14682 14712
mp 57 14672 14713
intro 14714
= 2892 1
+ 14358 1
+ 14364 5
= 14718 1
= 14718 13
refl 14717
law 14721
subst 14720 14358 0 14369 14722
subst 14719 2 1 14326 14723
mulS 1 0
law 14725
subst 14716 14717 1 14724 14726
gen 14727
mp 54 14715 14728
intro 14729
* 0 203
= 14731 0
imp 49 14732
all 14733
* 0 0
= 14735 0
ind 49
mul0 0
law 14738
mp 14736 14737 14739
* 0 6
= 14741 1
+ 48 0
+ 1675 0
= 14744 1
add0 48
law 14746
subst 14745 48 0 1292 14747
mulS 0 1
law 14749
subst 14742 14743 0 14748 14750
intro 14751
gen 14752
mp 14734 14740 14753
mp 50 14730 14754
intro 14755
= 123 25
imp 14757 3177
= 138 8
= 137 5
imp 14759 14760
all 14761
spec 40 17 1292
spec 14762 5 14763
spec 14758 1 14764
= 145 1
= 2615 1
spec 14 5 11046
subst 14767 13 8 14768 1292
subst 14766 42 8 14769 13650
mp 36 14765 14770
intro 14771
gen 14772
gen 14773
gen 14774
mp 47 14756 14775
intro 14776
+ 17 203
= 14778 13561
imp 14779 37
imp 38 14780
all 14781
= 2714 5286
imp 14783 114
ind 38
subst 14306 5286 1 11053 1292
subst 1673 2714 1 14786 13580
intro 14787
mp 14784 14785 14788
= 13615 9
inj 25 8
law 14791
= 2611 1
subst 14793 13561 9 14553 1292
= 1 2611
addS 17 1
law 14796
refl 14778
law 14798
subst 14795 14778 13615 14797 14799
subst 13617 14778 9 14794 14800
mp 14790 14792 14801
mp 36 1292 14802
intro 14803
intro 14804
gen 14805
mp 14782 14789 14806
gen 14807
gen 14808
mp 41 14777 14809
intro 14810
+ 122 18
= 14812 1
+ 14433 5
= 14814 1
+ 8455 1
+ 17 122
+ 14817 1
= 14818 9157
spec 2651 17 2652
spec 14819 1 14820
= 14814 13
spec 6310 5 6311
refl 19
law 14824
subst 14822 18 8455 14823 14825
subst 14815 14816 31 14821 14826
= 1 14814
+ 14433 1
= 14829 9156
spec 2853 5 2854
spec 14830 1 14831
subst 14828 19 20 14832 14825
subst 14813 19 31 14827 14833
gen 14834
gen 14835
gen 14836
mp 35 14811 14837
intro 14838
+ 17 13
+ 145 17
= 1 14841
spec 2853 1 2854
spec 2650 5 14843
refl 26
law 14845
subst 14842 26 14840 14844 14846
= 14812 123
refl 20
law 14849
subst 14848 8 13 8691 14850
subst 14813 14840 26 14847 14851
subst 14815 20 26 14852 14832
gen 14853
gen 14854
gen 14855
mp 30 14839 14856
intro 14857
+ 18 203
+ 17 13561
= 14859 14860
imp 21 14861
all 14862
+ 8 0
+ 5 5286
= 14864 14865
ind 21
+ 18 0
= 14868 1
= 18 25
= 1 2714
refl 5286
law 14872
subst 14871 5286 1 11053 14873
refl 8
law 14875
subst 14870 1 5286 14874 14876
add0 8
law 14878
subst 14869 8 14865 14877 14879
mp 14866 14867 14880
+ 14433 6
= 14882 1
s 19
s 14814
= 14885 1
s 20
s 14812
= 14888 1
+ 17 9
+ 122 14504
= 14891 123
= 1 13575
subst 14893 13561 9 14553 13588
refl 14890
law 14895
subst 14892 9 13561 14894 14896
= 1 14891
addS 17 8
law 14899
subst 14898 14890 14887 14900 14896
subst 14889 14890 14860 14897 14901
= 14885 203
refl 14884
law 14904
subst 14903 19 20 1292 14905
subst 14886 14887 14860 14902 14906
addS 18 1
law 14908
subst 14883 14884 14860 14907 14909
intro 14910
gen 14911
mp 14863 14881 14912
gen 14913
gen 14914
mp 24 14858 14915
intro 14916
= 13561 11014
imp 14 14918
all 14919
= 5286 2
ind 14
+ 0 5
= 1 14923
refl 2
law 14925
subst 14924 2 1 14326 14926
subst 14304 1 2 14927 11053
mp 14921 14922 14928
= 14504 1
s 13
= 1 11017
spec 11 1 1292
spec 10 5 14933
subst 14932 11014 14931 14934 11065
= 14504 203
refl 9
law 14937
subst 14936 8 13 1292 14938
subst 14930 14931 11014 14935 14939
subst 13576 9 11014 14940 14553
intro 14941
gen 14942
mp 14920 14929 14943
gen 14944
mp 16 14917 14945
intro 14946
+ 6 203
s 13561
= 14948 14949
imp 10 14950
all 14951
+ 203 0
= 14953 11050
ind 10
+ 6 0
= 14956 1
subst 13514 1 5286 14874 13537
add0 203
law 14959
subst 14957 203 11050 14958 14960
mp 14954 14955 14961
+ 178 6
= 14963 1
s 7
s 11020
= 14966 1
s 9
s 14504
= 14969 203
refl 14968
law 14971
subst 14970 9 13561 14894 14972
= 14966 203
refl 14965
law 14975
subst 14974 7 9 1292 14976
subst 14967 14968 14949 14973 14977
addS 6 1
law 14979
subst 14964 14965 14949 14978 14980
intro 14981
gen 14982
mp 14952 14962 14983
gen 14984
mp 12 14947 14985
intro 14986
+ 0 203
= 14988 203
imp 3 14989
all 14990
+ 0 0
= 14992 0
ind 3
add0 0
law 14995
mp 14993 14994 14996
+ 0 6
= 14998 1
s 2
s 14923
= 15001 203
refl 15000
law 15003
subst 15002 2 1 1292 15004
addS 0 1
law 15006
subst 14999 15000 203 15005 15007
intro 15008
gen 15009
mp 14991 14997 15010
mp 4 14987 15011"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n5) * n8) = n7) → False)) → False) → (((((∀ n8 : Nat, (((n6 * n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n5) * n9) = n8) → False)) → False) → (((∀ n9 : Nat, (((n6 * n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((n7 * n9) = n8) → False)) → False)))) → False)) → False) → False)) → False))))))) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n5) * n8) = n7) → False)) → False) → (((((∀ n8 : Nat, (((n6 * n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n5) * n9) = n8) → False)) → False) → (((∀ n9 : Nat, (((n6 * n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((n7 * n9) = n8) → False)) → False)))) → False)) → False) → False)) → False))))))) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n5) → False)) → False) → (((∀ n6 : Nat, (((n5 + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False)))) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n5) * n8) = n7) → False)) → False) → (((((∀ n8 : Nat, (((n6 * n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n5) * n9) = n8) → False)) → False) → (((∀ n9 : Nat, (((n6 * n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((n7 * n9) = n8) → False)) → False)))) → False)) → False) → False)) → False))))))) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n5) * n8) = n7) → False)) → False) → (((((∀ n8 : Nat, (((n6 * n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n5) * n9) = n8) → False)) → False) → (((∀ n9 : Nat, (((n6 * n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((n7 * n9) = n8) → False)) → False)))) → False)) → False) → False)) → False))))))) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False)))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n5) * n8) = n7)) ∧ ((∃ n8 : Nat, ((n6 * n8) = n7)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n5) * n9) = n8)) → ((∃ n9 : Nat, ((n6 * n9) = n8)) → (∃ n9 : Nat, ((n7 * n9) = n8))))))))))))) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) → ((∃ n5 : Nat, ((n4 + n5) = n2)) → (∃ n5 : Nat, ((n4 * n5) = n3)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n5) * n8) = n7)) ∧ ((∃ n8 : Nat, ((n6 * n8) = n7)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n5) * n9) = n8)) → ((∃ n9 : Nat, ((n6 * n9) = n8)) → (∃ n9 : Nat, ((n7 * n9) = n8))))))))))))) → ((∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n5)) → ((∃ n6 : Nat, ((n5 + n6) = n2)) → (∃ n6 : Nat, ((n5 * n6) = n4))))) → (∃ n5 : Nat, ((n3 * n5) = n4))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n5) * n8) = n7)) ∧ ((∃ n8 : Nat, ((n6 * n8) = n7)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n5) * n9) = n8)) → ((∃ n9 : Nat, ((n6 * n9) = n8)) → (∃ n9 : Nat, ((n7 * n9) = n8))))))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n3 * n5) = n4))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n5) * n8) = n7)) ∧ ((∃ n8 : Nat, ((n6 * n8) = n7)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n5) * n9) = n8)) → ((∃ n9 : Nat, ((n6 * n9) = n8)) → (∃ n9 : Nat, ((n7 * n9) = n8))))))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, (((Nat.succ 0) + n5) = n3))))))))))))))) :=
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
