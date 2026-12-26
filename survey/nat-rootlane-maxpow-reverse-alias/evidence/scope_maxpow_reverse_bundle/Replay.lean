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
= 14 83
imp 84 10
= 6 82
imp 86 10
v n5
+ 88 2
= 89 83
imp 90 10
all 91
imp 92 10
imp 93 86
= 0 82
imp 95 86
s 83
+ 97 2
* 83 6
s 99
= 98 100
imp 101 10
all 102
imp 103 10
* 2 100
+ 105 83
= 14 106
imp 107 10
all 108
imp 109 10
imp 110 10
imp 104 111
imp 112 10
= 25 33
imp 114 10
all 115
imp 116 10
v n10
* 6 118
s 119
+ 120 2
s 24
* 122 0
s 123
= 121 124
imp 125 10
all 126
imp 127 10
* 2 124
+ 129 119
= 4 130
imp 131 10
all 132
imp 133 10
imp 134 10
imp 128 135
imp 136 10
imp 64 137
imp 117 138
all 139
all 140
s 88
* 142 6
s 143
= 3 144
imp 145 10
all 146
imp 147 10
* 2 144
+ 149 0
= 14 150
imp 151 10
all 152
imp 153 10
imp 154 10
imp 148 155
imp 156 10
imp 157 10
imp 141 158
imp 159 10
imp 160 10
imp 113 161
imp 162 10
imp 163 10
all 164
imp 165 10
imp 166 10
all 167
imp 168 10
* 2 6
= 170 4
imp 171 10
imp 169 172
imp 173 10
imp 174 10
all 175
imp 176 10
= 98 88
imp 178 10
all 179
imp 180 10
imp 95 10
* 88 2
= 183 6
imp 184 10
all 185
imp 186 10
imp 187 10
imp 182 188
imp 181 189
imp 190 10
imp 177 191
imp 192 10
imp 193 10
imp 96 194
imp 195 10
imp 196 10
imp 94 197
imp 198 10
imp 199 10
all 200
imp 201 10
+ 14 2
= 203 6
imp 204 10
all 205
imp 206 10
imp 202 207
all 208
* 6 40
s 210
+ 211 2
= 212 124
imp 213 10
all 214
imp 215 10
+ 129 210
= 4 217
imp 218 10
all 219
imp 220 10
imp 221 10
imp 216 222
imp 223 10
imp 64 224
imp 30 225
all 226
all 227
imp 23 10
imp 228 229
imp 230 10
imp 231 10
imp 113 232
imp 233 10
imp 234 10
all 235
imp 236 10
imp 237 10
all 238
imp 239 10
* 6 2
= 241 0
imp 242 10
all 243
imp 244 10
imp 240 245
all 246
imp 209 247
imp 87 248
imp 85 249
all 250
all 251
all 252
imp 253 10
imp 81 254
imp 255 10"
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
= 55 5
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
= 8 0
imp 221 196
all 222
all 223
* 17 198
* 5 198
= 225 226
imp 227 37
imp 122 228
all 229
all 230
all 231
all 228
all 233
all 234
+ 51 1
= 236 6
imp 237 89
all 238
imp 239 89
all 240
= 236 17
imp 242 89
all 243
imp 244 89
= 236 5
imp 246 89
all 247
imp 248 89
= 236 69
imp 250 89
all 251
imp 252 89
imp 249 253
imp 245 254
all 255
all 256
* 117 1
= 258 17
imp 259 89
all 260
imp 261 89
= 258 69
imp 263 89
all 264
imp 265 89
imp 262 266
all 267
all 268
all 269
imp 178 113
all 271
all 272
= 25 69
imp 274 89
all 275
imp 276 89
imp 249 277
all 278
all 279
= 8 117
imp 281 89
all 282
imp 283 89
= 59 17
imp 285 89
all 286
imp 287 89
imp 284 288
imp 249 289
all 290
imp 126 89
imp 291 292
imp 293 89
imp 294 89
imp 249 295
imp 296 89
imp 297 89
all 298
imp 299 89
all 300
all 301
s 117
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 17
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
imp 316 89
all 317
imp 318 89
all 319
all 320
* 173 117
s 322
= 7 323
imp 324 89
all 325
imp 326 89
* 323 1
+ 328 5
= 329 132
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
* 1 323
+ 337 5
= 132 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 327 343
imp 344 89
imp 336 345
all 346
all 347
all 348
all 349
imp 345 89
all 351
imp 352 89
all 353
all 354
all 355
imp 249 202
all 357
* 5 5
* 5 359
s 360
= 58 361
imp 362 89
all 363
imp 364 89
imp 249 365
all 366
* 117 17
* 368 59
* 153 70
= 369 370
all 371
all 372
all 373
all 374
= 236 132
imp 376 89
all 377
imp 378 89
= 8 132
imp 380 89
all 381
imp 382 89
v n5
= 59 384
imp 385 89
all 386
imp 387 89
imp 383 388
imp 249 389
all 390
= 25 117
imp 392 89
all 393
imp 394 89
= 7 17
imp 396 89
all 397
imp 398 89
* 173 384
s 400
* 401 5
* 303 384
s 403
* 404 1
s 405
= 402 406
imp 407 89
all 408
imp 409 89
imp 410 89
all 411
imp 412 89
imp 399 413
imp 395 414
imp 391 415
imp 379 416
all 417
all 418
all 419
all 420
s 70
* 5 422
+ 423 1
* 17 424
s 425
s 69
* 427 422
= 426 428
all 429
all 430
all 431
= 59 117
imp 433 89
all 434
imp 435 89
imp 209 436
imp 249 437
all 438
= 7 117
imp 440 89
all 441
imp 442 89
* 6 132
s 444
* 445 1
* 303 132
s 447
* 448 17
s 449
= 446 450
imp 451 89
all 452
imp 453 89
imp 443 454
all 455
imp 456 89
all 457
imp 458 89
imp 439 459
imp 245 460
all 461
all 462
s 308
+ 368 5
* 464 465
+ 17 466
* 1 465
+ 468 17
* 469 303
+ 470 5
= 467 471
all 472
all 473
all 474
all 475
= 174 448
imp 477 89
all 478
imp 479 89
* 1 448
+ 481 17
= 384 482
imp 483 89
all 484
imp 485 89
imp 486 89
imp 480 487
imp 488 89
* 448 1
= 490 5
imp 491 89
all 492
imp 493 89
+ 384 5
= 495 482
imp 496 89
all 497
imp 498 89
imp 499 89
imp 480 500
imp 501 89
imp 494 502
imp 489 503
all 504
all 505
all 506
all 507
all 508
= 236 117
imp 510 89
all 511
imp 512 89
= 59 132
imp 514 89
all 515
imp 516 89
imp 284 517
imp 249 518
all 519
= 5 482
imp 521 89
all 522
imp 523 89
imp 524 89
imp 480 525
imp 526 89
= 174 384
imp 528 89
all 529
imp 530 89
v n6
* 173 532
s 533
= 7 534
imp 535 89
all 536
imp 537 89
v n7
* 1 534
+ 540 5
= 539 541
imp 542 89
all 543
imp 544 89
imp 545 89
imp 538 546
imp 547 89
= 117 541
imp 549 89
all 550
imp 551 89
imp 552 89
imp 538 553
imp 554 89
imp 548 555
imp 531 556
all 557
all 558
imp 559 89
imp 527 560
imp 561 89
imp 562 89
all 563
imp 564 89
imp 284 565
imp 520 566
imp 513 567
all 568
all 569
all 570
all 571
imp 345 383
all 573
all 574
all 575
all 576
imp 205 399
all 578
all 579
s 132
+ 581 1
s 384
= 582 583
imp 584 89
all 585
imp 586 89
* 581 5
+ 588 117
= 589 384
* 581 1
+ 591 17
= 592 384
imp 593 209
imp 590 594
imp 587 595
all 596
all 597
all 598
all 599
all 600
all 601
= 174 303
imp 603 89
all 604
imp 605 89
+ 308 17
= 607 132
imp 608 89
all 609
imp 610 89
imp 611 89
imp 606 612
imp 613 89
= 309 132
imp 615 89
all 616
imp 617 89
imp 618 89
imp 307 619
imp 620 89
imp 621 109
imp 614 622
all 623
all 624
all 625
all 626
imp 345 336
all 628
all 629
all 630
all 631
= 7 448
imp 633 89
all 634
imp 635 89
+ 481 5
= 384 637
imp 638 89
all 639
imp 640 89
imp 641 89
imp 636 642
imp 643 89
imp 644 109
imp 489 645
all 646
all 647
all 648
all 649
all 650
= 133 5
imp 652 89
all 653
imp 654 89
* 173 132
s 656
= 7 657
imp 658 89
all 659
imp 660 89
* 1 657
+ 662 5
= 117 663
imp 664 89
all 665
imp 666 89
imp 667 89
imp 661 668
imp 669 89
imp 548 670
imp 531 671
all 672
all 673
imp 674 89
all 675
imp 676 89
imp 655 677
imp 291 678
imp 249 679
all 680
all 681
all 682
all 683
+ 303 1
s 588
= 685 686
imp 687 89
all 688
imp 689 89
* 1 686
+ 691 117
= 17 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 690 697
imp 698 89
= 174 532
imp 700 89
all 701
imp 702 89
* 173 539
s 704
= 7 705
imp 706 89
all 707
imp 708 89
v n8
* 1 705
+ 711 5
= 710 712
imp 713 89
all 714
imp 715 89
imp 716 89
imp 709 717
imp 718 89
imp 719 345
imp 703 720
all 721
all 722
imp 723 89
imp 699 724
imp 725 89
imp 726 89
all 727
imp 728 89
imp 729 89
all 730
imp 731 89
all 732
all 733
all 734
all 735
s 51
+ 737 1
* 51 5
s 739
= 738 740
imp 741 89
all 742
imp 743 89
* 1 740
+ 745 51
= 17 746
imp 747 89
all 748
imp 749 89
imp 750 89
imp 744 751
imp 752 89
= 174 0
imp 754 89
all 755
imp 756 89
* 5 384
s 758
+ 759 1
s 173
* 761 117
s 762
= 760 763
imp 764 89
all 765
imp 766 89
* 1 763
+ 768 758
= 132 769
imp 770 89
all 771
imp 772 89
imp 773 89
imp 767 774
imp 775 89
imp 345 776
imp 757 777
all 778
all 779
imp 753 89
imp 780 781
imp 782 89
imp 783 89
imp 753 784
imp 785 89
imp 786 89
all 787
imp 788 89
imp 789 89
all 790
imp 791 89
all 792
* 173 710
s 794
= 7 795
imp 796 89
all 797
imp 798 89
v n9
* 1 795
+ 801 5
= 800 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 799 807
imp 808 89
imp 809 548
imp 531 810
all 811
all 812
= 174 117
imp 814 89
all 815
imp 816 89
= 384 663
imp 818 89
all 819
imp 820 89
imp 821 89
imp 661 822
imp 823 89
imp 824 548
imp 817 825
imp 813 826
all 827
all 828
all 829
all 830
all 831
all 832
all 833
* 5 539
s 835
+ 836 1
= 837 763
imp 838 89
all 839
imp 840 89
+ 768 835
= 132 842
imp 843 89
all 844
imp 845 89
imp 846 89
imp 841 847
imp 848 89
imp 345 849
imp 703 850
all 851
all 852
imp 699 89
imp 853 854
imp 855 89
imp 856 89
imp 753 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
s 532
= 174 866
imp 867 89
all 868
imp 869 89
imp 870 850
all 871
all 872
* 117 384
s 874
+ 875 1
s 581
* 877 5
s 878
= 876 879
imp 880 89
all 881
imp 882 89
* 1 879
+ 884 874
= 17 885
imp 886 89
all 887
imp 888 89
imp 889 89
imp 883 890
imp 891 89
imp 892 89
imp 873 893
imp 894 89
imp 895 89
imp 753 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 865 904
all 905
all 906
all 907
imp 865 89
all 909
imp 910 89
all 911
all 912
= 70 5
imp 914 89
all 915
imp 916 89
= 258 5
imp 918 89
all 919
imp 920 89
imp 917 921
imp 262 922
all 923
all 924
all 925
* 5 532
s 927
+ 928 1
= 929 763
imp 930 89
all 931
imp 932 89
+ 768 927
= 132 934
imp 935 89
all 936
imp 937 89
imp 938 89
imp 933 939
imp 940 89
imp 345 941
imp 757 942
all 943
all 944
= 685 740
imp 946 89
all 947
imp 948 89
+ 745 117
= 17 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 949 955
imp 956 89
imp 957 89
imp 945 958
imp 959 89
imp 960 89
imp 753 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
= 1 51
imp 969 970
all 971
all 972
= 685 879
imp 974 89
all 975
imp 976 89
+ 884 117
= 17 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 984 89
imp 985 89
imp 873 986
imp 987 89
imp 988 89
imp 753 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
= 174 539
imp 998 89
all 999
imp 1000 89
* 5 710
s 1002
+ 1003 1
= 1004 763
imp 1005 89
all 1006
imp 1007 89
+ 768 1002
= 132 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 1008 1014
imp 1015 89
imp 345 1016
imp 1001 1017
all 1018
all 1019
* 583 5
s 1021
= 685 1022
imp 1023 89
all 1024
imp 1025 89
* 1 1022
+ 1027 117
= 17 1028
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 1026 1033
imp 1034 89
imp 1035 89
imp 1020 1036
imp 1037 89
imp 1038 89
imp 753 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
* 1 117
= 5 1048
imp 1049 89
imp 1047 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 997 1055
all 1056
all 1057
all 1058
= 582 1022
imp 1060 89
all 1061
imp 1062 89
+ 1027 132
= 17 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1063 1069
imp 1070 89
imp 1071 89
imp 1020 1072
imp 1073 89
imp 1074 89
imp 753 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 1047 109
imp 1083 1084
all 1085
all 1086
all 1087
all 1088
* 5 800
s 1090
+ 1091 1
= 1092 763
imp 1093 89
all 1094
imp 1095 89
+ 768 1090
= 132 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1096 1102
imp 1103 89
imp 345 1104
imp 703 1105
all 1106
all 1107
imp 1108 854
imp 1109 89
imp 1110 89
imp 753 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
+ 710 532
= 174 1120
imp 1121 89
all 1122
imp 1123 89
imp 1124 1105
all 1125
all 1126
* 384 117
s 1128
+ 1129 1
+ 532 132
s 1131
* 1132 5
s 1133
= 1130 1134
imp 1135 89
all 1136
imp 1137 89
* 1 1134
+ 1139 1128
= 17 1140
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
imp 1138 1145
imp 1146 89
imp 1147 89
imp 1127 1148
imp 1149 89
imp 1150 89
imp 753 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1119 1159
all 1160
all 1161
imp 865 1162
all 1163
all 1164
all 1165
= 174 710
imp 1167 89
all 1168
imp 1169 89
imp 1170 1105
all 1171
all 1172
* 866 5
s 1174
= 582 1175
imp 1176 89
all 1177
imp 1178 89
* 1 1175
+ 1180 132
= 17 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1179 1186
imp 1187 89
imp 1188 89
imp 1173 1189
imp 1190 89
imp 1191 89
imp 753 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 1001 1105
all 1201
all 1202
imp 1203 1036
imp 1204 89
imp 1205 89
imp 753 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 917
imp 1200 1215
imp 137 1216
all 1217
all 1218
all 1219
all 1220
all 1221
= 17 0
imp 1223 89
* 368 1
= 1225 153
imp 1226 89
all 1227
imp 1228 89
imp 1229 917
imp 1224 1230
all 1231
all 1232
all 1233
= 738 384
imp 1235 89
all 1236
imp 1237 89
v n10
* 5 1239
s 1240
+ 1241 1
= 1242 763
imp 1243 89
all 1244
imp 1245 89
+ 768 1240
= 132 1247
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
imp 1246 1252
imp 1253 89
imp 345 1254
imp 1001 1255
all 1256
all 1257
imp 1258 1036
imp 1259 89
imp 1260 89
imp 753 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
= 64 117
imp 1269 1270
all 1271
* 384 1
= 1273 5
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
= 174 800
imp 1279 89
all 1280
imp 1281 89
imp 1282 1255
all 1283
all 1284
s 539
* 1286 5
s 1287
= 685 1288
imp 1289 89
all 1290
imp 1291 89
* 1 1288
+ 1293 117
= 17 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1292 1299
imp 1300 89
imp 1301 89
imp 1285 1302
imp 1303 89
imp 1304 89
imp 753 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
imp 1313 517
all 1314
= 133 17
imp 1316 89
all 1317
imp 1318 89
imp 1315 1319
imp 1319 1315
imp 1321 89
imp 1320 1322
imp 1323 89
imp 1278 1324
imp 1272 1325
imp 1224 1326
imp 1238 1327
all 1328
all 1329
all 1330
all 1331
all 1332
+ 384 1
= 1334 51
imp 1335 89
all 1336
imp 1337 89
imp 1338 1223
= 117 0
imp 1340 1223
imp 1170 1255
all 1342
all 1343
= 685 1175
imp 1345 89
all 1346
imp 1347 89
+ 1180 117
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 1344 1357
imp 1358 89
imp 1359 89
imp 753 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
* 1 17
= 1369 132
imp 1370 89
imp 1368 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1340 89
= 1273 17
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
imp 1377 1382
imp 1238 1383
imp 1384 89
imp 1376 1385
imp 1386 89
imp 1387 89
imp 1341 1388
imp 1389 89
imp 1390 89
imp 1339 1391
imp 1392 89
imp 1214 1270
imp 1393 1394
all 1395
all 1396
all 1397
all 1398
all 1399
= 133 51
imp 1401 89
all 1402
imp 1403 89
= 5 0
imp 1404 1405
imp 1223 1405
imp 1270 89
imp 1214 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
= 738 132
imp 1414 89
all 1415
imp 1416 89
* 132 1
= 1418 5
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1224 1423
imp 1417 1424
imp 1425 89
imp 1413 1426
imp 1427 89
imp 1428 89
imp 1407 1429
imp 1430 89
imp 1431 89
imp 1406 1432
imp 1433 89
all 1394
imp 1434 1435
all 1436
all 1437
all 1438
all 1439
imp 1434 1425
all 1441
all 1442
all 1443
all 1444
= 582 117
imp 1446 89
all 1447
imp 1448 89
s 151
+ 1450 1
= 1451 153
imp 1452 89
all 1453
imp 1454 89
imp 113 1455
imp 245 1456
imp 1449 1457
all 1458
all 1459
all 1460
all 1461
imp 1434 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
all 1468
all 1469
= 738 117
imp 1471 89
all 1472
imp 1473 89
imp 1047 288
all 1475
imp 1338 1405
imp 1269 1408
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1224 1278
imp 1238 1483
imp 1484 89
imp 1482 1485
imp 1486 89
imp 1487 89
imp 1407 1488
imp 1489 89
imp 1490 89
imp 1477 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1496 126
all 1497
imp 1476 1498
imp 1498 1476
imp 1500 89
imp 1499 1501
imp 1502 89
imp 197 1503
imp 1474 1504
all 1505
all 1506
all 1507
= 48 5
imp 1509 89
all 1510
imp 1511 89
imp 1512 196
all 1513
* 5 0
s 1515
+ 1516 1
= 1517 763
imp 1518 89
all 1519
imp 1520 89
+ 768 1515
= 132 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
imp 1521 1527
imp 1528 89
imp 345 1529
imp 870 1530
all 1531
all 1532
imp 1533 986
imp 1534 89
imp 1535 89
imp 753 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
imp 1544 196
all 1545
all 1546
imp 221 89
all 1548
imp 1549 89
imp 1550 196
all 1551
imp 1434 1406
all 1553
all 1554
all 1555
all 1556
= 17 51
imp 1558 89
imp 1559 1504
all 1560
all 1561
all 1562
imp 1405 89
imp 1340 1405
= 64 132
imp 1566 89
imp 1269 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1377 1278
imp 1238 1573
imp 1574 89
imp 1572 1575
imp 1576 89
imp 1577 89
imp 1565 1578
imp 1579 89
imp 1580 89
imp 1477 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 1586 113
all 1587
imp 703 1017
all 1589
all 1590
imp 1591 854
imp 1592 89
imp 1593 89
imp 753 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1602 436
all 1603
imp 1588 1604
imp 1564 1605
imp 1559 1606
all 1607
all 1608
all 1609
hyp
mp 736 1611 1611
mp 1610 1612 1611
intro 1613
intro 1614
imp 1604 1588
imp 1605 89
imp 1616 1617
= 117 51
imp 1619 89
imp 1214 288
all 1621
+ 532 1
= 1623 51
imp 1624 89
all 1625
imp 1626 89
imp 1627 1405
v n11
* 5 1629
s 1630
+ 1631 1
= 1632 763
imp 1633 89
all 1634
imp 1635 89
+ 768 1630
= 132 1637
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
imp 1636 1642
imp 1643 89
imp 345 1644
imp 1001 1645
all 1646
all 1647
imp 1648 1036
imp 1649 89
imp 1650 89
imp 753 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1659 1408
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
= 738 532
imp 1665 89
all 1666
imp 1667 89
* 532 1
= 1669 5
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
imp 1224 1674
imp 1668 1675
imp 1676 89
imp 1664 1677
imp 1678 89
imp 1679 89
imp 1407 1680
imp 1681 89
imp 1682 89
imp 1628 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1688 126
all 1689
imp 1622 1690
imp 1690 1622
imp 1692 89
imp 1691 1693
imp 1694 89
imp 197 1695
imp 1620 1696
= 132 51
imp 1698 89
imp 1269 288
all 1700
+ 539 1
= 1702 51
imp 1703 89
all 1704
imp 1705 89
imp 1706 1405
v n12
* 5 1708
s 1709
+ 1710 1
= 1711 763
imp 1712 89
all 1713
imp 1714 89
+ 768 1709
= 132 1716
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
imp 1715 1721
imp 1722 89
imp 345 1723
imp 1001 1724
all 1725
all 1726
imp 1727 1036
imp 1728 89
imp 1729 89
imp 753 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1738 1408
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
= 738 539
imp 1744 89
all 1745
imp 1746 89
* 539 1
= 1748 5
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 1224 1753
imp 1747 1754
imp 1755 89
imp 1743 1756
imp 1757 89
imp 1758 89
imp 1407 1759
imp 1760 89
imp 1761 89
imp 1707 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1767 126
all 1768
imp 1701 1769
imp 1769 1701
imp 1771 89
imp 1770 1772
imp 1773 89
imp 197 1774
imp 1699 1775
all 1776
spec 1562 17 1611
spec 1777 1 1778
spec 1697 5 1779
mp 1559 1780 1611
mp 1564 1781 1611
mp 1605 1611 1611
intro 1783
intro 1784
mp 1618 1782 1785
intro 1786
dne 1787
mp 1588 1788 1611
intro 1789
intro 1790
intro 1791
gen 1792
gen 1793
gen 1794
mp 1610 1615 1795
intro 1796
imp 1173 1357
imp 1798 89
imp 1799 89
imp 753 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1808 288
all 1809
imp 1688 655
all 1811
imp 1810 1812
imp 1812 1810
imp 1814 89
imp 1813 1815
imp 1816 89
imp 197 1817
imp 1417 1818
imp 1238 1775
all 1820
spec 1507 17 1611
spec 1821 5 1822
spec 1819 1 1823
= 51 17
imp 1825 89
= 51 1
imp 1827 89
= 738 5
imp 1829 89
all 1830
imp 1831 89
imp 1828 1832
imp 249 1833
spec 215 51 1611
spec 1834 17 1835
= 0 17
imp 1837 89
= 2 117
imp 1839 89
all 1840
imp 1841 89
= 0 1
imp 1843 89
imp 1844 249
imp 102 1845
spec 215 0 1611
spec 1846 17 1847
spec 102 17 1611
mp 1842 1848 1849
refl 0
law 1851
subst 196 0 17 1611 1852
mp 1223 1611 1853
intro 1854
mp 1838 1850 1855
mp 513 1836 1856
refl 51
law 1858
subst 970 51 17 1611 1859
mp 1558 1611 1860
intro 1861
mp 1826 1857 1862
mp 1474 1824 1863
mp 197 1864 1611
mp 1503 1611 1865
intro 1866
= 17 198
imp 1868 89
all 1869
spec 203 5 1611
mp 1564 1871 1611
imp 1808 89
all 1873
imp 703 1255
all 1875
all 1876
imp 1877 854
imp 1878 89
imp 1879 89
imp 753 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
spec 912 117 1611
spec 1891 17 1892
= 48 117
imp 1894 89
all 1895
imp 1896 89
spec 1513 17 1611
= 174 1286
imp 1899 89
all 1900
imp 1901 89
imp 1902 1530
all 1903
all 1904
s 583
* 1906 5
s 1907
= 685 1908
imp 1909 89
all 1910
imp 1911 89
* 1 1908
+ 1913 117
= 17 1914
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
imp 1912 1919
imp 1920 89
imp 1921 89
imp 1905 1922
imp 1923 89
imp 1924 89
imp 753 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 196
spec 1546 5 1611
spec 1934 1 1935
imp 1902 777
all 1937
all 1938
= 582 1908
imp 1940 89
all 1941
imp 1942 89
+ 1913 132
= 17 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 1943 1949
imp 1950 89
imp 1951 89
imp 1939 1952
imp 1953 89
imp 1954 89
imp 753 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 531 1255
all 1964
all 1965
* 303 5
s 1967
= 582 1968
imp 1969 89
all 1970
imp 1971 89
* 1 1968
+ 1973 132
= 17 1974
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
imp 1972 1979
imp 1980 89
imp 1981 89
imp 1966 1982
imp 1983 89
imp 1984 89
imp 753 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
subst 1993 117 6 1611 1611
subst 1963 132 0 1611 1994
mp 1544 1936 1995
spec 1314 1 1611
mp 1808 1997 1611
subst 517 1 0 1996 1998
mp 1897 1898 1999
mp 1223 1611 2000
mp 89 1611 2001
intro 2002
gen 2003
mp 1874 1893 2004
intro 2005
dne 2006
mp 89 1611 2007
intro 2008
gen 2009
mp 1870 1872 2010
intro 2011
dne 2012
intro 2013
dne 2014
intro 2015
mp 1499 1611 2016
imp 1496 89
all 2018
imp 1688 89
all 2020
imp 2021 89
spec 1469 17 1611
spec 2022 1 2023
= 133 0
imp 2025 89
all 2026
imp 2027 89
spec 1551 117 1611
= 1334 5
imp 2030 89
all 2031
imp 2032 89
imp 1627 1223
imp 1170 1645
all 2035
all 2036
imp 2037 1357
imp 2038 89
imp 2039 89
imp 753 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 1567
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 1377 1674
imp 1668 2054
imp 2055 89
imp 2053 2056
imp 2057 89
imp 2058 89
imp 1341 2059
imp 2060 89
imp 2061 89
imp 2034 2062
imp 2063 89
imp 2064 2034
= 132 0
imp 2066 1405
= 64 384
imp 2068 89
imp 1738 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2066 89
imp 2075 1753
imp 1747 2076
imp 2077 89
imp 2074 2078
imp 2079 89
imp 2080 89
imp 2067 2081
imp 2082 89
imp 2083 89
imp 1707 2084
imp 2085 89
imp 2086 1707
all 2087
+ 710 1
= 2089 51
imp 2090 89
all 2091
imp 2092 89
imp 2093 1405
v n13
* 5 2095
s 2096
+ 2097 1
= 2098 763
imp 2099 89
all 2100
imp 2101 89
+ 768 2096
= 132 2103
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
imp 2102 2108
imp 2109 89
imp 345 2110
imp 1001 2111
all 2112
all 2113
imp 2114 1036
imp 2115 89
imp 2116 89
imp 753 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 2125 1408
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
= 738 710
imp 2131 89
all 2132
imp 2133 89
* 710 1
= 2135 5
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
imp 1224 2140
imp 2134 2141
imp 2142 89
imp 2130 2143
imp 2144 89
imp 2145 89
imp 1407 2146
imp 2147 89
imp 2148 89
imp 2094 2149
imp 2150 89
imp 2151 2094
all 2152
all 2153
spec 1556 132 1611
spec 2154 17 2155
spec 2088 5 2156
spec 2065 1 2157
mp 1493 2158 1611
= 8 51
imp 2160 89
all 2161
imp 2162 89
= 1 384
refl 132
law 2165
subst 2164 132 0 1611 2166
spec 102 51 1611
subst 2163 0 132 2167 2168
mp 1338 2159 2169
imp 2064 89
all 2171
imp 2172 89
imp 2086 89
all 2174
imp 2175 89
imp 2176 2033
spec 2177 5 1611
spec 2171 1 1611
mp 1493 2179 1611
intro 2180
mp 2173 2178 2181
subst 2033 5 0 2170 2182
mp 2028 2029 2183
mp 1340 1611 2184
mp 89 1611 2185
intro 2186
gen 2187
mp 1495 1611 2188
intro 2189
dne 2190
mp 89 1611 2191
intro 2192
gen 2193
mp 2019 2024 2194
intro 2195
dne 2196
intro 2197
dne 2198
intro 2199
mp 1500 2017 2200
intro 2201
mp 1503 1611 2202
intro 2203
= 1 117
refl 17
law 2206
subst 2205 17 0 1611 2207
spec 102 1 1611
subst 209 0 17 2208 2209
intro 2210
gen 2211
intro 2212
mp 1499 1611 2213
= 1 5
imp 757 1017
all 2216
all 2217
imp 2218 958
imp 2219 89
imp 2220 89
imp 753 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 757 1105
all 2230
all 2231
imp 2232 958
imp 2233 89
imp 2234 89
imp 753 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
imp 2243 970
spec 972 117 1611
spec 2244 1 2245
imp 531 1105
all 2247
all 2248
imp 2249 1982
imp 2250 89
imp 2251 89
imp 753 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
subst 2260 17 0 1611 1611
mp 2229 2246 2261
refl 1
law 2263
subst 2215 1 51 2262 2264
spec 92 5 1611
subst 436 51 1 2265 2266
intro 2267
gen 2268
intro 2269
mp 1500 2214 2270
intro 2271
mp 1503 1611 2272
intro 2273
mp 1564 2204 2274
intro 2275
dne 2276
mp 1503 1611 2277
intro 2278
mp 1224 1867 2279
intro 2280
dne 2281
intro 2282
intro 2283
gen 2284
gen 2285
gen 2286
mp 1563 1797 2287
intro 2288
mp 1404 1611 1611
intro 2290
mp 1425 1611 1611
intro 2292
intro 2293
mp 1427 1611 2294
intro 2295
dne 2296
mp 1425 2291 2297
intro 2298
mp 1413 1611 1611
intro 2300
intro 2301
mp 1427 1611 2302
intro 2303
dne 2304
mp 1413 2299 2305
intro 2306
mp 1428 1611 1611
intro 2308
intro 2309
mp 1430 1611 2310
intro 2311
dne 2312
mp 1428 2307 2313
intro 2314
mp 1407 1611 1611
intro 2316
intro 2317
mp 1430 1611 2318
intro 2319
dne 2320
mp 1407 2315 2321
intro 2322
mp 1431 1611 1611
intro 2324
intro 2325
mp 1433 1611 2326
intro 2327
dne 2328
mp 1431 2323 2329
intro 2330
mp 1406 1611 1611
intro 2332
intro 2333
mp 1433 1611 2334
intro 2335
dne 2336
mp 1406 2331 2337
intro 2338
mp 1434 2339 1611
intro 2340
intro 2341
gen 2342
gen 2343
gen 2344
gen 2345
mp 1557 2289 2346
intro 2347
spec 219 1 1611
spec 218 0 2349
mp 1550 2350 1611
mp 102 2351 2209
intro 2352
gen 2353
mp 1552 2348 2354
intro 2355
imp 1001 1530
all 2357
all 2358
imp 2359 1036
imp 2360 89
imp 2361 89
imp 753 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
* 1 0
= 5 2371
imp 2372 89
imp 2370 2373
imp 2374 89
imp 2375 89
all 2376
imp 1170 1530
all 2378
all 2379
imp 2380 1357
imp 2381 89
imp 2382 89
imp 753 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 2373
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 1933 2396
imp 2377 89
imp 1544 2398
all 2399
spec 1058 0 1611
spec 2400 5 2401
spec 2397 1 2402
mp 1544 2403 1611
= 17 1
mul0 1
law 2406
subst 2405 2371 0 2407 1611
intro 2408
mp 2372 1611 1611
intro 2410
intro 2411
mp 2374 1611 2412
intro 2413
dne 2414
mp 2372 2409 2415
intro 2416
mp 2370 1611 1611
intro 2418
intro 2419
mp 2374 1611 2420
intro 2421
dne 2422
mp 2370 2417 2423
intro 2424
mp 2375 2425 1611
mp 1405 1611 2426
intro 2427
gen 2428
mp 2377 2404 2429
intro 2430
dne 2431
intro 2432
gen 2433
gen 2434
mp 1547 2356 2435
intro 2436
spec 49 1 1611
* 0 5
= 1 2439
refl 48
law 2441
subst 2440 48 5 1611 2442
subst 2405 48 0 2438 2443
mp 1405 1611 2444
intro 2445
gen 2446
mp 1511 1611 2447
intro 2448
dne 2449
intro 2450
gen 2451
mp 1514 2437 2452
intro 2453
imp 2048 1566
all 2455
= 174 1239
imp 2457 89
all 2458
imp 2459 89
imp 2460 1645
all 2461
all 2462
s 710
* 2464 5
s 2465
= 685 2466
imp 2467 89
all 2468
imp 2469 89
* 1 2466
+ 2471 117
= 17 2472
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
imp 2470 2477
imp 2478 89
imp 2479 89
imp 2463 2480
imp 2481 89
imp 2482 89
imp 753 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2491 388
all 2492
= 1334 117
imp 2494 89
all 2495
imp 2496 89
imp 2493 2497
imp 2497 2493
imp 2499 89
imp 2498 2500
imp 2501 89
imp 1674 2502
imp 2456 2503
imp 1377 2504
imp 1668 2505
imp 1738 2068
all 2507
= 174 1629
imp 2509 89
all 2510
imp 2511 89
imp 2512 1724
all 2513
all 2514
s 800
* 2516 5
s 2517
= 685 2518
imp 2519 89
all 2520
imp 2521 89
* 1 2518
+ 2523 117
= 17 2524
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
imp 2522 2529
imp 2530 89
imp 2531 89
imp 2515 2532
imp 2533 89
imp 2534 89
imp 753 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
= 59 532
imp 2544 89
all 2545
imp 2546 89
imp 2543 2547
all 2548
= 1623 17
imp 2550 89
all 2551
imp 2552 89
imp 2549 2553
imp 2553 2549
imp 2555 89
imp 2554 2556
imp 2557 89
imp 1753 2558
imp 2508 2559
imp 2075 2560
imp 1747 2561
all 2562
imp 2125 1270
all 2564
= 174 1708
imp 2566 89
all 2567
imp 2568 89
imp 2569 2111
all 2570
all 2571
s 1239
* 2573 5
s 2574
= 685 2575
imp 2576 89
all 2577
imp 2578 89
* 1 2575
+ 2580 117
= 17 2581
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
imp 2579 2586
imp 2587 89
imp 2588 89
imp 2572 2589
imp 2590 89
imp 2591 89
imp 753 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 517
all 2601
= 1702 17
imp 2603 89
all 2604
imp 2605 89
imp 2602 2606
imp 2606 2602
imp 2608 89
imp 2607 2609
imp 2610 89
imp 2140 2611
imp 2565 2612
imp 1224 2613
imp 2134 2614
all 2615
all 2616
= 738 800
imp 2618 89
all 2619
imp 2620 89
v n14
* 5 2622
s 2623
+ 2624 1
= 2625 763
imp 2626 89
all 2627
imp 2628 89
+ 768 2623
= 132 2630
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
imp 2629 2635
imp 2636 89
imp 345 2637
imp 1001 2638
all 2639
all 2640
imp 2641 1036
imp 2642 89
imp 2643 89
imp 753 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2652 1270
all 2653
* 800 1
= 2655 5
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
imp 1282 2638
all 2661
all 2662
imp 2663 1302
imp 2664 89
imp 2665 89
imp 753 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 517
all 2675
imp 2676 1319
imp 1319 2676
imp 2678 89
imp 2677 2679
imp 2680 89
imp 2660 2681
imp 2654 2682
imp 1224 2683
imp 2621 2684
all 2685
all 2686
all 2687
spec 1332 132 1611
spec 2688 117 2689
spec 2617 17 2690
spec 2563 5 2691
spec 2506 1 2692
mp 1238 2693 1611
mp 1224 2694 1611
imp 2064 2456
imp 2086 2508
all 2697
imp 2151 2565
all 2699
all 2700
spec 1439 132 1611
spec 2701 17 2702
spec 2698 5 2703
spec 2696 1 2704
mp 1493 2705 1611
mp 1272 2695 2706
imp 2064 2055
imp 2086 2077
all 2709
imp 2151 2142
all 2711
all 2712
spec 1444 132 1611
spec 2713 17 2714
spec 2710 5 2715
spec 2708 1 2716
mp 1493 2717 1611
mp 1238 2718 1611
mp 1224 2719 1611
mp 1278 2707 2720
mp 1320 1611 1611
intro 2722
intro 2723
mp 1323 2721 2724
intro 2725
dne 2726
mp 1315 2727 1611
mp 1319 1611 2728
intro 2729
gen 2730
mp 1495 1611 2731
intro 2732
dne 2733
intro 2734
gen 2735
intro 2736
mp 1499 1611 2737
imp 1808 436
all 2739
mp 1321 1611 1611
intro 2741
intro 2742
mp 1323 2721 2743
intro 2744
dne 2745
mp 1319 2746 2182
mp 1315 1611 2747
intro 2748
gen 2749
mp 1495 1611 2750
intro 2751
dne 2752
mp 2740 1611 2753
intro 2754
gen 2755
mp 2019 2024 2756
intro 2757
dne 2758
intro 2759
mp 1500 2738 2760
intro 2761
intro 2762
intro 2763
gen 2764
gen 2765
gen 2766
mp 1508 2454 2767
intro 2768
imp 2019 89
imp 399 2770
all 2771
all 2772
= 7 6
imp 2774 89
all 2775
imp 2776 89
= 7 173
imp 2778 89
all 2779
imp 2780 89
imp 2781 2770
imp 399 2022
all 2783
spec 2784 198 1611
spec 2782 1 2785
spec 97 198 1611
mp 2777 2786 2787
gen 2788
intro 2789
all 2782
imp 2772 2791
all 2792
= 7 0
imp 2794 89
all 2795
imp 2796 89
imp 2797 1468
all 2798
ind 2772
spec 186 1 1611
imp 102 191
imp 757 2802
= 685 17
imp 2804 89
all 2805
imp 2806 89
= 685 5
imp 2808 89
all 2809
imp 2810 89
imp 113 2811
imp 2807 2812
all 2813
spec 130 198 1611
spec 2814 0 2815
spec 2803 1 2816
mp 2797 2817 1611
mp 102 2818 2209
mp 185 2801 2819
intro 2820
dne 2821
intro 2822
gen 2823
mp 2799 2800 2824
= 118 51
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
imp 921 89
= 0 0
imp 1404 2832
imp 1405 2832
= 64 17
imp 2835 89
imp 2243 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 1564 1423
imp 1417 2842
imp 2843 89
imp 2841 2844
imp 2845 89
imp 2846 89
imp 2834 2847
imp 2848 89
imp 2849 89
imp 2833 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
spec 2018 0 1611
imp 2829 2832
imp 196 2832
= 64 5
imp 2859 89
imp 2229 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 197 2831
imp 1474 2866
imp 2867 89
imp 2865 2868
imp 2869 89
imp 2870 89
imp 2858 2871
imp 2872 89
imp 2873 89
imp 2857 2874
imp 2875 89
spec 2853 1 1611
intro 1852
mp 2857 1611 2878
mp 2858 1611 2878
imp 757 850
all 2881
all 2882
imp 2883 781
imp 2884 89
imp 2885 89
imp 753 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 56 89
imp 2894 2895
imp 2896 89
spec 2863 51 1611
spec 792 17 1611
mp 2894 1611 2899
spec 56 1 1611
mp 56 2900 2901
intro 2902
mp 2897 2898 2903
intro 2904
mp 2865 1611 2905
intro 1611
intro 2907
mp 2867 2906 2908
intro 2909
mp 2870 2880 2910
intro 2911
mp 2873 2879 2912
intro 2913
mp 2876 2877 2914
intro 2915
mp 2855 2856 2916
intro 2917
mp 2770 1611 2918
intro 2919
imp 1659 1567
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 2056
imp 2926 89
imp 2927 89
imp 1565 2928
imp 2929 89
imp 2930 89
imp 1628 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 1767 89
all 2940
imp 2941 89
imp 443 2942
spec 2943 1 1611
+ 740 1
= 2945 17
imp 2946 89
all 2947
imp 2948 89
= 7 740
imp 2950 89
all 2951
imp 2952 89
* 51 17
s 2954
= 174 2955
imp 2956 89
all 2957
imp 2958 89
+ 2955 1
= 2960 5
imp 2961 89
all 2962
imp 2963 89
imp 2964 191
imp 2959 2965
s 55
spec 2814 2967 2815
spec 2966 5 2968
= 198 2967
= 6 1
imp 2971 191
spec 115 198 1611
spec 2972 2967 2973
= 1 740
= 740 1
+ 1 51
spec 15 1 1611
spec 14 51 2978
+ 5 51
= 1 2980
= 2980 1
+ 1 0
s 2983
+ 5 0
s 2985
= 2986 198
add0 1
law 2988
refl 2984
law 2990
subst 2987 2983 1 2989 2991
addS 1 0
law 2993
subst 2982 2984 198 2992 2994
refl 2977
law 2996
subst 2981 2977 198 2995 2997
= 740 198
refl 2967
law 3000
subst 2999 55 1 2901 3001
subst 2976 198 2977 2998 3002
subst 2976 2977 236 2979 3003
subst 2975 2967 236 3004 3001
subst 2971 2977 236 2979 2998
subst 2971 236 2967 3005 3006
mp 2970 2974 3007
mp 2953 2969 3008
* 132 5
+ 3010 1
= 3011 17
imp 3012 89
all 3013
imp 3014 89
= 2945 3010
imp 3016 89
all 3017
imp 3018 89
* 384 17
= 2960 3020
imp 3021 89
all 3022
imp 3023 89
+ 3020 1
= 3025 5
imp 3026 89
all 3027
imp 3028 89
imp 3029 2964
imp 3024 3030
* 51 117
s 3032
+ 3033 1
= 3034 17
imp 3035 89
all 3036
imp 3037 89
= 3034 5
imp 3039 89
all 3040
imp 3041 89
imp 113 3042
imp 3038 3043
all 3044
spec 130 2967 1611
spec 3045 258 3046
spec 3031 5 3047
* 384 5
= 2960 3049
imp 3050 89
all 3051
imp 3052 89
imp 113 3053
imp 245 3054
imp 1238 3055
* 532 5
= 2960 3057
imp 3058 89
all 3059
imp 3060 89
imp 113 3061
imp 245 3062
imp 1668 3063
all 3064
= 2960 153
imp 3066 89
all 3067
imp 3068 89
imp 113 3069
imp 245 3070
imp 1474 3071
all 3072
all 3073
spec 1461 51 1611
spec 3074 117 3075
spec 3065 1 3076
spec 3056 1 3077
imp 1404 89
imp 2033 89
= 7 384
imp 3081 89
all 3082
imp 3083 89
imp 3080 3084
spec 579 117 1611
spec 3085 51 3086
mp 3079 3087 1611
mp 1417 3078 3088
spec 1846 1 1847
mp 102 3090 2209
= 1418 0
subst 2215 1 0 1611 2264
mul0 117
law 3094
subst 3092 0 1 3093 3095
= 1 3010
refl 258
law 3098
subst 3097 258 5 1611 3099
subst 2405 258 0 3096 3100
mp 1405 1611 3101
intro 3102
subst 196 0 1 1611 1852
mp 196 3103 3104
intro 3105
mp 1844 3091 3106
mp 249 3089 3107
spec 97 1 1611
mp 97 3108 3109
mp 3019 3048 3110
= 3010 1
imp 3112 3029
spec 115 258 1611
spec 3113 5 3114
mp 918 3115 1611
mp 3015 3111 3116
mp 2949 3009 3117
mp 399 2944 3118
imp 2176 89
all 3120
imp 3121 89
= 384 0
imp 3123 1405
= 64 532
imp 3125 89
imp 2125 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3123 89
imp 3132 2140
imp 2134 3133
imp 3134 89
imp 3131 3135
imp 3136 89
imp 3137 89
imp 3124 3138
imp 3139 89
imp 3140 89
imp 2094 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
+ 800 1
= 3150 51
imp 3151 89
all 3152
imp 3153 89
imp 3154 1405
= 532 0
imp 3156 1405
= 64 539
imp 3158 89
imp 2652 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3156 89
imp 3165 2660
imp 2621 3166
imp 3167 89
imp 3164 3168
imp 3169 89
imp 3170 89
imp 3157 3171
imp 3172 89
imp 3173 89
imp 3155 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
= 303 0
imp 2093 3183
imp 3123 3183
= 174 2516
imp 3186 89
all 3187
imp 3188 89
imp 3189 2111
all 3190
all 3191
s 1286
* 3193 5
s 3194
= 685 3195
imp 3196 89
all 3197
imp 3198 89
* 1 3195
+ 3200 117
= 17 3201
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
imp 3199 3206
imp 3207 89
imp 3208 89
imp 3192 3209
imp 3210 89
imp 3211 89
imp 753 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 3126
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 3135
imp 3226 89
imp 3227 89
imp 3185 3228
imp 3229 89
imp 3230 89
imp 3184 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
spec 3180 173 1611
= 173 0
imp 1706 3238
imp 2066 3238
= 174 2464
imp 3241 89
all 3242
imp 3243 89
imp 3244 1724
all 3245
all 3246
s 866
* 3248 5
s 3249
= 685 3250
imp 3251 89
all 3252
imp 3253 89
* 1 3250
+ 3255 117
= 17 3256
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 3254 3261
imp 3262 89
imp 3263 89
imp 3247 3264
imp 3265 89
imp 3266 89
imp 753 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
= 1369 384
imp 3276 89
imp 3275 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
= 1748 17
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
imp 2075 3287
imp 1747 3288
imp 3289 89
imp 3282 3290
imp 3291 89
imp 3292 89
imp 3240 3293
imp 3294 89
imp 3295 89
imp 3239 3296
imp 3297 89
spec 3234 5 1611
mp 1706 1611 1611
intro 3300
dne 3301
intro 3302
mp 3239 1611 3303
mp 2066 1611 1611
intro 3305
dne 3306
intro 3307
mp 3240 1611 3308
imp 1902 1645
all 3310
all 3311
* 117 800
s 3313
+ 3314 1
= 3315 1908
imp 3316 89
all 3317
imp 3318 89
+ 1913 3313
= 17 3320
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
imp 3319 3325
imp 3326 89
imp 3327 89
imp 3312 3328
imp 3329 89
imp 3330 89
imp 753 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
* 1 532
* 3340 5
= 3341 132
imp 3342 89
imp 3339 3343
imp 3344 89
spec 3280 3340 1611
imp 1170 1724
all 3347
all 3348
imp 3349 1357
imp 3350 89
imp 3351 89
imp 753 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
* 117 1239
s 3361
+ 3362 1
= 3363 3250
imp 3364 89
all 3365
imp 3366 89
+ 3255 3361
= 17 3368
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
imp 3367 3373
imp 3374 89
imp 3375 89
imp 3247 3376
imp 3377 89
imp 3378 89
imp 753 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 3360 3387
imp 703 2111
all 3389
all 3390
imp 3391 854
imp 3392 89
imp 3393 89
imp 753 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 870 2111
all 3403
all 3404
* 117 1629
s 3406
+ 3407 1
= 3408 879
imp 3409 89
all 3410
imp 3411 89
+ 884 3406
= 17 3413
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
imp 3412 3418
imp 3419 89
imp 3420 89
imp 3405 3421
imp 3422 89
imp 3423 89
imp 753 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3402 3432
all 3433
spec 907 532 1611
spec 3434 17 3435
spec 3388 1 3436
mp 1659 3437 1611
mp 3339 1611 3438
* 835 17
= 3440 1
* 532 64
* 5 17
* 539 3443
= 3444 1
* 532 117
= 3444 1748
refl 3442
law 3448
subst 3447 64 117 1611 3449
subst 3445 3446 132 1611 3450
* 1 927
= 1 3444
* 1 3057
* 539 17
* 5 3455
= 3456 59
* 1 539
= 1748 3458
spec 66 532 1611
spec 3459 5 3460
refl 3454
law 3462
subst 3457 3057 927 3461 3463
* 835 1
* 5 1748
= 3465 3466
spec 86 1 1611
spec 85 532 3468
spec 3467 5 3469
* 1669 5
* 539 5
* 3472 17
= 3473 1369
spec 3459 1 3460
refl 3471
law 3476
subst 3474 1669 3340 3475 3477
= 1 3473
* 3472 1
* 539 59
= 3480 3481
* 710 5
* 3483 1
* 710 59
= 3484 3485
all 3486
spec 86 532 1611
spec 3487 1 3488
spec 3482 5 3489
subst 3479 3471 3442 3490 3477
subst 3445 3471 3341 3478 3491
subst 3445 3341 3454 3470 3492
subst 3445 3454 3452 3464 3493
subst 3453 3442 3452 3494 3449
subst 3441 3454 3452 3464 3470
subst 3441 3452 3442 3495 3496
subst 3441 3442 132 3451 3497
mp 3342 3439 3498
intro 3499
mp 3345 3346 3500
intro 3501
mp 3282 1611 3502
mp 1747 1611 1611
= 384 1
= 1748 0
= 1 132
refl 117
law 3508
subst 3507 117 0 1611 3509
mul0 532
law 3511
subst 3506 0 117 3510 3512
* 539 132
= 1 3514
refl 3446
law 3516
subst 3515 3446 132 1611 3517
subst 3505 3446 0 3513 3518
mp 2066 1611 3519
intro 3520
mp 1377 3504 3521
intro 3522
intro 3523
mp 3289 3503 3524
intro 3525
mp 3292 3309 3526
intro 3527
mp 3295 3304 3528
intro 3529
mp 3298 3299 3530
intro 3531
mp 3236 3237 3532
intro 3533
intro 3534
mp 1270 1611 1611
intro 3536
intro 3537
mp 1660 1611 3538
intro 3539
dne 3540
mp 1270 3535 3541
intro 3542
mp 1659 1611 1611
intro 3544
intro 3545
mp 1660 1611 3546
intro 3547
dne 3548
mp 1659 3543 3549
intro 3550
mp 1661 3551 1611
mp 3182 1611 3552
intro 3553
gen 3554
mp 1663 1611 3555
intro 3556
dne 3557
intro 3558
mp 1676 1611 1611
intro 3560
intro 3561
mp 1678 1611 3562
intro 3563
dne 3564
mp 1676 3559 3565
intro 3566
mp 1664 1611 1611
intro 3568
intro 3569
mp 1678 1611 3570
intro 3571
dne 3572
mp 1664 3567 3573
intro 3574
mp 1679 1611 1611
intro 3576
intro 3577
mp 1681 1611 3578
intro 3579
dne 3580
mp 1679 3575 3581
intro 3582
mp 1681 1611 2318
intro 3584
dne 3585
mp 1407 3583 3586
intro 3587
mp 1682 1611 1611
intro 3589
intro 3590
mp 1684 1611 3591
intro 3592
dne 3593
mp 1682 3588 3594
intro 3595
mp 1628 1611 1611
intro 3597
intro 3598
mp 1684 1611 3599
intro 3600
dne 3601
mp 1628 3596 3602
intro 3603
mp 1685 3604 1611
mp 3149 1611 3605
intro 3606
gen 3607
mp 1687 1611 3608
intro 3609
dne 3610
mp 3122 1611 3611
intro 3612
gen 3613
mp 2021 3119 3614
intro 3615
dne 3616
mp 2939 1611 3617
intro 3618
gen 3619
mp 920 1611 3620
intro 3621
dne 3622
mp 2770 1611 3623
intro 3624
mp 2831 2920 3625
intro 3626
dne 3627
mp 2770 1611 3628
intro 3629
mp 196 1611 1611
intro 3631
dne 3632
intro 3633
intro 3634
mp 2867 2906 3635
intro 3636
mp 2870 2880 3637
intro 3638
mp 2873 2879 3639
intro 3640
mp 2876 2877 3641
intro 3642
mp 2855 2856 3643
intro 3644
mp 2770 1611 3645
intro 3646
mp 197 3630 3647
intro 3648
dne 3649
mp 2770 1611 3650
intro 3651
= 738 51
imp 3653 89
all 3654
imp 3655 89
spec 186 51 1611
imp 655 1832
imp 1417 3658
= 738 17
imp 3660 89
all 3661
imp 3662 89
imp 113 1832
imp 3663 3664
all 3665
spec 130 737 1611
spec 3666 17 3667
spec 3659 51 3668
mp 1474 3669 1611
mp 2829 3670 1611
mp 3656 3657 3671
intro 3672
dne 3673
intro 3674
intro 3675
mp 2867 2906 3676
intro 3677
mp 2870 2880 3678
intro 3679
mp 2873 2879 3680
intro 3681
mp 2876 2877 3682
intro 3683
mp 2855 2856 3684
intro 3685
mp 2770 1611 3686
intro 3687
mp 2830 3652 3688
intro 3689
dne 3690
intro 3691
= 7 132
imp 3693 89
all 3694
imp 3695 89
imp 3696 2942
spec 3697 1 1611
imp 126 191
imp 817 3699
spec 2814 5 2815
spec 3700 17 3701
mp 399 3702 1611
= 685 6
imp 3704 89
all 3705
imp 3706 89
imp 3707 126
spec 272 5 1611
spec 3708 17 3709
mp 606 3710 1611
mp 395 3703 3711
mp 443 3698 3712
intro 3713
gen 3714
mp 2784 3692 3715
intro 3716
gen 3717
intro 3718
gen 3719
mp 2793 2825 3720
mp 2773 2790 3721
gen 3722
mp 1470 2769 3723
intro 3724
* 581 17
+ 3726 1
= 3727 153
imp 3728 89
all 3729
imp 3730 89
= 1451 3726
imp 3732 89
all 3733
imp 3734 89
* 583 117
= 1130 3736
imp 3737 89
all 3738
imp 3739 89
+ 3736 1
= 3741 5
imp 3742 89
all 3743
imp 3744 89
= 1130 5
imp 3746 89
all 3747
imp 3748 89
imp 3745 3749
imp 3740 3750
* 532 132
s 3752
+ 3753 1
= 3754 17
imp 3755 89
all 3756
imp 3757 89
= 3754 5
imp 3759 89
all 3760
imp 3761 89
imp 113 3762
imp 3758 3763
all 3764
s 153
spec 130 3766 1611
spec 3765 1967 3767
spec 3751 70 3768
+ 151 51
+ 3770 1
= 3771 3726
imp 3772 89
all 3773
imp 3774 89
= 1451 3770
imp 3776 89
all 3777
imp 3778 89
+ 1128 51
= 1130 3780
imp 3781 89
all 3782
imp 3783 89
+ 3780 1
= 3785 5
imp 3786 89
all 3787
imp 3788 89
imp 3789 3749
imp 3784 3790
+ 153 51
spec 3765 3792 3767
spec 3791 1967 3793
= 3766 3792
= 1450 1
imp 3796 3749
spec 115 3766 1611
spec 3797 3792 3798
* 5 117
+ 51 3800
= 1 3770
= 3770 1
+ 3800 51
* 17 132
+ 3805 1
+ 1 3805
= 3806 3807
spec 15 3800 1611
spec 3808 51 3809
= 3770 2977
* 1 132
= 1418 3812
spec 66 117 1611
spec 3813 5 3814
refl 3792
law 3816
subst 3811 153 3800 3815 3817
subst 3803 3804 3801 3810 3818
subst 3802 3792 3801 3819 3817
s 3800
+ 3805 51
= 1 3822
= 3822 1
+ 3800 0
s 3825
+ 3805 0
s 3827
= 3828 198
add0 3800
law 3830
refl 3826
law 3832
subst 3829 3825 3800 3831 3833
addS 3800 0
law 3835
subst 3824 3826 3821 3834 3836
refl 3804
law 3838
subst 3823 3804 3821 3837 3839
= 1450 198
refl 3766
law 3842
subst 3841 153 3800 3815 3843
subst 3796 3821 3804 3840 3844
subst 3796 3804 3801 3810 3845
subst 3796 3801 3792 3820 3846
mp 3795 3799 3847
mp 3779 3794 3848
+ 151 17
+ 3850 1
= 3851 3726
imp 3852 89
all 3853
imp 3854 89
= 3771 3850
imp 3856 89
all 3857
imp 3858 89
+ 1128 117
= 3785 3860
imp 3861 89
all 3862
imp 3863 89
+ 3860 1
= 3865 5
imp 3866 89
all 3867
imp 3868 89
imp 3869 3789
imp 3864 3870
+ 3752 51
+ 3872 1
= 3873 17
imp 3874 89
all 3875
imp 3876 89
= 3873 5
imp 3878 89
all 3879
imp 3880 89
imp 113 3881
imp 3877 3882
all 3883
+ 153 5
spec 130 3792 1611
spec 3884 3885 3886
spec 3871 1967 3887
= 152 151
imp 3889 89
all 3890
imp 3891 89
+ 1128 1
= 3893 1128
imp 3894 89
all 3895
imp 3896 89
+ 1128 5
= 3785 3898
imp 3899 89
all 3900
imp 3901 89
imp 249 3902
imp 3897 3903
+ 3752 1
= 3905 3752
imp 3906 89
all 3907
imp 3908 89
+ 3752 17
+ 3910 1
+ 3752 5
= 3911 3912
imp 3913 89
all 3914
imp 3915 89
imp 113 3916
imp 3909 3917
all 3918
* 539 384
+ 3920 1
= 3921 117
imp 3922 89
all 3923
imp 3924 89
+ 3920 17
+ 3926 1
= 3927 140
imp 3928 89
all 3929
imp 3930 89
imp 113 3931
imp 3925 3932
all 3933
all 3934
spec 149 153 1611
spec 3935 153 3936
spec 3919 51 3937
spec 3904 5 3938
spec 97 153 1611
mp 3892 3939 3940
mp 245 3941 1611
mp 3859 3888 3942
= 3885 1967
= 3850 1
imp 3945 3869
spec 115 3885 1611
spec 3946 1967 3947
+ 5 3800
= 1 3726
= 3726 1
+ 51 117
* 3952 5
+ 51 132
* 3954 17
= 3955 1
+ 739 153
+ 2954 151
= 3958 1
+ 5 153
+ 17 151
= 3961 25
refl 3960
law 3963
subst 3962 153 3800 3815 3964
+ 1 151
= 3958 3966
spec 56 5 1611
refl 3957
law 3969
subst 3967 739 5 3968 3970
subst 3959 3960 3949 3965 3971
* 3954 1
+ 55 1418
= 3973 3974
+ 51 5
* 3976 1
+ 55 59
= 3977 3978
all 3979
spec 80 51 1611
spec 3980 117 3981
spec 3975 5 3982
subst 3956 3957 3949 3972 3983
= 3726 1369
= 581 1
+ 117 51
+ 1 132
= 133 3988
spec 15 117 1611
spec 3989 51 3990
+ 132 51
= 1 3992
= 3992 1
+ 117 0
s 3995
+ 132 0
s 3997
= 3998 198
add0 117
law 4000
refl 3996
law 4002
subst 3999 3995 117 4001 4003
addS 117 0
law 4005
subst 3994 3996 303 4004 4006
refl 3987
law 4008
subst 3993 3987 303 4007 4009
subst 3986 3987 3952 3991 4010
refl 1967
law 4012
subst 3985 303 3952 4011 4013
subst 3951 3953 3949 3984 4014
subst 3950 1967 3949 4015 4013
+ 3800 5
spec 3808 5 3809
= 3850 42
refl 3885
law 4020
subst 4019 153 3800 3815 4021
subst 3945 4017 3949 4018 4022
subst 3945 3949 1967 4016 4023
mp 3944 3948 4024
mp 3855 3943 4025
mp 3775 3849 4026
mp 3735 3769 4027
+ 583 1
= 4029 132
imp 4030 89
all 4031
imp 4032 89
= 3741 3010
imp 4034 89
all 4035
imp 4036 89
imp 126 4037
imp 4033 4038
+ 866 1
= 4040 384
imp 4041 89
all 4042
imp 4043 89
* 866 17
+ 4045 1
= 4046 3049
imp 4047 89
all 4048
imp 4049 89
imp 113 4050
imp 4044 4051
all 4052
+ 1286 1
= 4054 117
imp 4055 89
all 4056
imp 4057 89
* 1286 17
+ 4059 1
= 4060 153
imp 4061 89
all 4062
imp 4063 89
imp 113 4064
imp 4058 4065
all 4066
all 4067
spec 162 303 1611
spec 4068 17 4069
spec 4053 5 4070
spec 4039 1 4071
mp 1449 4072 1611
mp 113 4073 1611
mp 3731 4028 4074
intro 4075
intro 4076
intro 4077
gen 4078
gen 4079
gen 4080
gen 4081
mp 1462 3725 4082
intro 4083
mp 1417 1611 1611
mp 1224 4085 1611
intro 4086
mp 1425 4087 2297
intro 4088
mp 1413 4089 2305
intro 4090
mp 1428 4091 2313
intro 4092
mp 1407 4093 2321
intro 4094
mp 1431 4095 2329
intro 4096
mp 1406 4097 2337
intro 4098
mp 1434 4099 1611
intro 4100
intro 4101
intro 4102
gen 4103
gen 4104
gen 4105
gen 4106
mp 1445 4084 4107
intro 4108
imp 1627 1340
imp 2066 1340
imp 1282 1645
all 4112
all 4113
imp 4114 1302
imp 4115 89
imp 4116 89
imp 753 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
= 1048 384
imp 4126 89
imp 4125 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
= 1669 117
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
imp 2075 4137
imp 1668 4138
imp 4139 89
imp 4132 4140
imp 4141 89
imp 4142 89
imp 4111 4143
imp 4144 89
imp 4145 89
imp 4110 4146
imp 4147 89
imp 1368 1370
imp 4148 4149
imp 1706 2066
imp 3123 2066
imp 2460 1724
all 4153
all 4154
imp 4155 2480
imp 4156 89
imp 4157 89
imp 753 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
= 1369 532
imp 4167 89
imp 4166 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 3132 3287
imp 1747 4174
imp 4175 89
imp 4173 4176
imp 4177 89
imp 4178 89
imp 4152 4179
imp 4180 89
imp 4181 89
imp 4151 4182
imp 4183 89
imp 4125 2068
imp 4184 4185
all 4186
imp 2093 1223
imp 3156 1223
imp 1170 2111
all 4190
all 4191
imp 4192 1357
imp 4193 89
imp 4194 89
imp 753 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
= 1369 539
imp 4204 89
imp 4203 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
= 2135 17
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
imp 3165 4215
imp 2134 4216
imp 4217 89
imp 4210 4218
imp 4219 89
imp 4220 89
imp 4189 4221
imp 4222 89
imp 4223 89
imp 4188 4224
imp 4225 89
imp 1738 3125
imp 4226 4227
all 4228
all 4229
imp 3154 1223
imp 1170 2638
all 4232
all 4233
imp 4234 1357
imp 4235 89
imp 4236 89
imp 753 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 1371
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
= 2655 17
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
imp 1377 4255
imp 2621 4256
imp 4257 89
imp 4250 4258
imp 4259 89
imp 4260 89
imp 1341 4261
imp 4262 89
imp 4263 89
imp 4231 4264
imp 4265 89
imp 4266 2564
all 4267
all 4268
all 4269
spec 1399 132 1611
spec 4270 117 4271
spec 4230 17 4272
spec 4187 5 4273
spec 4150 1 4274
mp 1393 4275 1611
mp 1214 4276 1611
intro 4277
gen 4278
intro 4279
gen 4280
gen 4281
gen 4282
gen 4283
mp 1440 4109 4284
intro 4285
= 3443 132
imp 1344 1189
imp 4288 89
imp 4289 89
imp 753 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
= 582 1288
imp 4299 89
all 4300
imp 4301 89
+ 1293 132
= 17 4303
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
imp 4302 4308
imp 4309 89
imp 4310 89
imp 4114 4311
imp 4312 89
imp 4313 89
imp 753 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4125 109
imp 4322 4323
= 582 2466
imp 4325 89
all 4326
imp 4327 89
+ 2471 132
= 17 4329
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
imp 4328 4334
imp 4335 89
imp 4336 89
imp 4155 4337
imp 4338 89
imp 4339 89
imp 753 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4166 109
imp 4348 4349
all 4350
imp 2114 1072
imp 4352 89
imp 4353 89
imp 753 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 2125 109
imp 4362 4363
all 4364
all 4365
spec 1088 384 1611
spec 4366 117 4367
spec 4351 1 4368
spec 4324 5 4369
mp 1368 4370 1611
mp 4298 4371 1611
subst 4126 1 5 4372 1611
intro 4373
mp 1370 1611 1611
intro 4375
intro 4376
mp 1372 1611 4377
intro 4378
dne 4379
mp 1370 4374 4380
intro 4381
mp 1368 1611 1611
intro 4383
intro 4384
mp 1372 1611 4385
intro 4386
dne 4387
mp 1368 4382 4388
intro 4389
mp 1373 4390 1611
mp 4287 1611 4391
intro 4392
gen 4393
mp 1375 1611 4394
intro 4395
dne 4396
intro 4397
mp 1384 1611 1611
intro 4399
intro 4400
mp 1386 1611 4401
intro 4402
dne 4403
mp 1384 4398 4404
intro 4405
mp 1376 1611 1611
intro 4407
intro 4408
mp 1386 1611 4409
intro 4410
dne 4411
mp 1376 4406 4412
intro 4413
mp 1387 1611 1611
intro 4415
intro 4416
mp 1389 1611 4417
intro 4418
dne 4419
mp 1387 4414 4420
intro 4421
mp 1341 1611 1611
intro 4423
intro 4424
mp 1389 1611 4425
intro 4426
dne 4427
mp 1341 4422 4428
intro 4429
mp 1390 1611 1611
intro 4431
intro 4432
mp 1392 1611 4433
intro 4434
dne 4435
mp 1390 4430 4436
intro 4437
mp 1339 1611 1611
intro 4439
intro 4440
mp 1392 1611 4441
intro 4442
dne 4443
mp 1339 4438 4444
intro 4445
mp 1393 4446 1611
intro 4447
intro 4448
gen 4449
gen 4450
gen 4451
gen 4452
gen 4453
mp 1400 4286 4454
intro 4455
imp 1269 89
all 4457
imp 703 1645
all 4459
all 4460
imp 4461 854
imp 4462 89
imp 4463 89
imp 753 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
spec 912 132 1611
spec 4475 5 4476
imp 2491 89
all 4478
imp 703 1724
all 4480
all 4481
imp 4482 854
imp 4483 89
imp 4484 89
imp 753 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
spec 912 384 1611
spec 4496 132 4497
* 17 539
* 4499 1
= 4500 384
imp 4501 89
all 4502
imp 4503 89
= 1748 117
imp 4505 89
all 4506
imp 4507 89
* 17 117
= 4500 4509
imp 4510 89
all 4511
imp 4512 89
* 117 710
* 4514 1
= 4515 153
imp 4516 89
all 4517
imp 4518 89
imp 4519 2139
imp 1224 4520
* 151 1
= 4522 3010
imp 4523 89
all 4524
imp 4525 89
imp 4526 917
imp 1377 4527
all 4528
spec 1233 5 1611
spec 4529 532 4530
spec 4521 17 4531
= 1048 0
= 1 17
refl 5
law 4535
subst 4534 5 0 1611 4536
spec 49 17 1611
subst 4533 0 5 4537 4538
= 1 4509
refl 3443
law 4541
subst 4540 3443 132 1611 4542
subst 3505 3443 0 4539 4543
mp 2066 1611 4544
intro 4545
mp 1564 4532 4546
= 4515 5
imp 4548 89
all 4549
imp 4550 89
subst 4551 132 3443 4543 1611
mp 4513 4547 4552
mp 4508 1611 4553
intro 4554
= 4500 5
imp 4556 89
all 4557
imp 4558 89
= 4515 17
imp 4560 89
all 4561
imp 4562 89
imp 917 4551
imp 4563 4564
* 132 800
* 4566 1
= 4567 17
imp 4568 89
all 4569
imp 4570 89
= 4567 5
imp 4572 89
all 4573
imp 4574 89
imp 917 4575
imp 4571 4576
all 4577
spec 925 927 1611
spec 4578 1 4579
spec 4565 132 4580
imp 3244 1645
all 4582
all 4583
s 4566
+ 4585 1
= 4586 3250
imp 4587 89
all 4588
imp 4589 89
+ 3255 4566
= 17 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
imp 4590 4596
imp 4597 89
imp 4598 89
imp 4584 4599
imp 4600 89
imp 4601 89
imp 753 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
= 582 532
imp 4611 89
all 4612
imp 4613 89
= 4029 539
imp 4615 89
all 4616
imp 4617 89
imp 3189 1724
all 4619
all 4620
* 384 1239
s 4622
+ 4623 1
= 4624 3195
imp 4625 89
all 4626
imp 4627 89
+ 3200 4622
= 17 4629
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
imp 4628 4634
imp 4635 89
imp 4636 89
imp 4621 4637
imp 4638 89
imp 4639 89
imp 753 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 2543 4551
imp 4648 4649
imp 4618 4650
= 4040 710
imp 4652 89
all 4653
imp 4654 89
= 174 2573
imp 4656 89
all 4657
imp 4658 89
imp 4659 2111
all 4660
all 4661
s 2464
* 4663 5
s 4664
= 582 4665
imp 4666 89
all 4667
imp 4668 89
* 1 4665
+ 4670 132
= 17 4671
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
imp 4669 4676
imp 4677 89
imp 4678 89
imp 4662 4679
imp 4680 89
imp 4681 89
imp 753 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 2600 917
imp 4690 4691
imp 4655 4692
all 4693
s 1629
= 174 4695
imp 4696 89
all 4697
imp 4698 89
imp 4699 2638
all 4700
all 4701
s 2516
* 4703 5
s 4704
= 582 4705
imp 4706 89
all 4707
imp 4708 89
* 1 4705
+ 4710 132
= 17 4711
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
imp 4709 4716
imp 4717 89
imp 4718 89
imp 4702 4719
imp 4720 89
imp 4721 89
imp 753 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 2652 917
imp 4730 4731
imp 4058 4732
all 4733
all 4734
v n15
* 5 4736
s 4737
+ 4738 1
= 4739 763
imp 4740 89
all 4741
imp 4742 89
+ 768 4737
= 132 4744
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 4743 4749
imp 4750 89
imp 345 4751
imp 1170 4752
all 4753
all 4754
imp 4755 1189
imp 4756 89
imp 4757 89
imp 753 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 1001 4752
all 4767
all 4768
imp 4769 1036
imp 4770 89
imp 4771 89
imp 753 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
imp 4780 917
imp 4766 4781
imp 137 4782
all 4783
all 4784
all 4785
spec 1221 532 1611
spec 4786 303 4787
spec 4735 384 4788
spec 4694 927 4789
spec 4651 1 4790
= 1623 132
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
= 1702 5
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
= 7 539
imp 4802 89
all 4803
imp 4804 89
imp 4801 4805
spec 579 384 1611
spec 4806 117 4807
mp 4796 4808 1611
mp 4614 4791 4809
imp 2037 1189
imp 4811 89
imp 4812 89
imp 753 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 1282 1724
all 4822
all 4823
imp 4824 1302
imp 4825 89
imp 4826 89
imp 753 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
= 3363 3195
imp 4836 89
all 4837
imp 4838 89
+ 3200 3361
= 17 4840
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
imp 4839 4845
imp 4846 89
imp 4847 89
imp 4621 4848
imp 4849 89
imp 4850 89
imp 753 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4835 4859
spec 3434 117 3435
spec 4860 5 4861
mp 4821 4862 1611
mp 4610 4810 4863
mp 2491 4864 1611
mp 4559 4581 4865
spec 2548 1 1611
mp 2491 4867 1611
mp 388 4866 4868
mp 4504 4555 4869
intro 4870
imp 4835 4126
spec 4872 5 1611
mp 4821 4873 1611
mp 4287 4871 4874
mp 89 1611 4875
intro 4876
gen 4877
mp 4479 4498 4878
intro 4879
dne 4880
mp 89 1611 4881
intro 4882
gen 4883
mp 4458 4477 4884
intro 4885
dne 4886
intro 4887
dne 4888
intro 4889
mp 1320 1611 4890
imp 2048 89
all 4892
spec 4496 17 4497
= 70 384
imp 4895 89
all 4896
imp 4897 89
= 1418 17
imp 4899 89
all 4900
imp 4901 89
imp 917 1422
imp 4902 4903
all 4904
spec 925 5 1611
spec 4905 1 4906
spec 923 132 4907
imp 2463 4337
imp 4909 89
imp 4910 89
imp 753 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
= 1702 384
imp 4920 89
all 4921
imp 4922 89
= 4029 2518
imp 4924 89
all 4925
imp 4926 89
+ 2523 384
= 17 4928
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
imp 4927 4933
imp 4934 89
imp 4935 89
imp 2515 4936
imp 4937 89
imp 4938 89
imp 753 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 4835 921
imp 4947 4948
imp 4923 4949
= 2089 532
imp 4951 89
all 4952
imp 4953 89
= 582 2575
imp 4955 89
all 4956
imp 4957 89
+ 2580 132
= 17 4959
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 4958 4964
imp 4965 89
imp 4966 89
imp 2572 4967
imp 4968 89
imp 4969 89
imp 753 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 2460 2111
all 4979
all 4980
imp 4981 2480
imp 4982 89
imp 4983 89
imp 753 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 917
imp 4978 4993
imp 4954 4994
all 4995
= 3150 117
imp 4997 89
all 4998
imp 4999 89
= 174 2095
imp 5001 89
all 5002
imp 5003 89
imp 5004 2638
all 5005
all 5006
* 4695 5
s 5008
= 582 5009
imp 5010 89
all 5011
imp 5012 89
* 1 5009
+ 5014 132
= 17 5015
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
imp 5013 5020
imp 5021 89
imp 5022 89
imp 5007 5023
imp 5024 89
imp 5025 89
imp 753 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 4731
imp 5000 5035
all 5036
all 5037
spec 4786 384 4787
spec 5038 117 5039
spec 4996 5 5040
spec 4950 1 5041
mp 4795 5042 1611
mp 4919 5043 1611
mp 2048 5044 1611
mp 917 4908 5045
spec 386 17 1611
spec 4872 1 1611
mp 2048 5048 1611
mp 1370 5047 5049
intro 5050
mp 388 5046 5051
mp 4898 1611 5052
intro 5053
gen 5054
mp 4893 4894 5055
intro 5056
dne 5057
intro 5058
gen 5059
intro 5060
mp 1321 4891 5061
intro 5062
intro 5063
intro 5064
intro 5065
intro 5066
gen 5067
gen 5068
gen 5069
gen 5070
gen 5071
mp 1333 4456 5072
intro 5073
spec 260 1 1611
= 132 198
imp 5076 89
all 5077
spec 203 117 1611
mp 1377 5079 1611
= 153 17
* 153 198
= 5082 225
* 151 198
* 117 198
= 5084 5085
= 151 117
imp 5086 5087
* 1128 198
= 5089 226
= 1128 5
imp 5090 5091
all 5092
spec 234 153 1611
spec 5093 17 5094
spec 5088 1 5095
= 4522 258
* 151 384
= 5098 1
* 132 117
* 5100 5
* 384 132
* 5102 17
= 5103 1
* 1 384
= 1273 5105
spec 66 132 1611
spec 5106 17 5107
subst 5104 151 3805 5108 1611
* 117 132
* 5 5110
= 1 5103
* 5110 5
* 132 384
* 5114 17
= 5115 1
* 5 132
* 117 5117
* 17 384
* 132 5119
= 5120 1
* 3800 132
* 3805 1
* 17 1418
= 5123 5124
* 153 1
* 117 59
= 5126 5127
all 5128
spec 86 5 1611
spec 5129 117 5130
spec 5125 132 5131
* 153 132
= 5098 5105
refl 5133
law 5135
subst 5134 153 3800 3815 5136
= 1 5098
* 132 70
= 4522 5139
* 3049 1
* 384 59
= 5141 5142
all 5143
spec 86 117 1611
spec 5144 5 5145
spec 5140 132 5146
subst 5138 5133 5118 5147 5136
subst 5121 5133 5122 5137 5148
subst 5121 5122 5111 5132 5149
* 117 3010
* 132 3020
= 5152 1418
spec 5106 5 5107
refl 5151
law 5155
subst 5153 3010 5117 5154 5156
* 5114 1
* 132 1273
= 5158 5159
spec 5144 132 5145
spec 5160 5 5161
subst 5116 5151 5118 5157 5162
subst 5116 5118 5111 5150 5163
= 5103 1369
spec 5106 117 5107
refl 5101
law 5167
subst 5165 5100 5110 5166 5168
subst 5104 5113 5111 5164 5169
subst 5112 5101 5111 5170 5168
subst 5099 5122 5111 5132 5137
subst 5099 5111 5101 5171 5172
subst 5099 5101 3805 5109 5173
subst 5097 132 198 1611 5174
mp 5083 5096 5175
mp 5081 1611 5176
intro 5177
gen 5178
mp 5078 5080 5179
intro 5180
dne 5181
mp 914 5075 5182
intro 5183
mp 262 1611 5184
intro 5185
gen 5186
mp 1228 1611 5187
intro 5188
dne 5189
intro 5190
intro 5191
gen 5192
gen 5193
gen 5194
mp 1234 5074 5195
intro 5196
spec 4496 1 4497
= 1418 117
imp 5199 89
all 5200
imp 5201 89
= 4029 1288
imp 5203 89
all 5204
imp 5205 89
+ 1293 384
= 17 5207
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
imp 5206 5212
imp 5213 89
imp 5214 89
imp 4114 5215
imp 5216 89
imp 5217 89
imp 753 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
s 3446
+ 5227 1
= 5228 1288
imp 5229 89
all 5230
imp 5231 89
+ 1293 3446
= 17 5233
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
imp 5232 5238
imp 5239 89
imp 5240 89
imp 4114 5241
imp 5242 89
imp 5243 89
imp 753 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
s 3514
+ 5253 1
= 5254 2466
imp 5255 89
all 5256
imp 5257 89
+ 2471 3514
= 17 5259
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
imp 5258 5264
imp 5265 89
imp 5266 89
imp 4155 5267
imp 5268 89
imp 5269 89
imp 753 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
imp 4166 3112
imp 5278 5279
imp 2512 2111
all 5281
all 5282
= 582 2518
imp 5284 89
all 5285
imp 5286 89
+ 2523 132
= 17 5288
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
imp 5287 5293
imp 5294 89
imp 5295 89
imp 5283 5296
imp 5297 89
imp 5298 89
imp 753 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 5283 2532
imp 5308 89
imp 5309 89
imp 753 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
imp 5318 109
imp 5307 5319
all 5320
imp 2641 1072
imp 5322 89
imp 5323 89
imp 753 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 2652 109
imp 5332 5333
all 5334
all 5335
spec 1088 532 1611
spec 5336 132 5337
spec 5321 258 5338
spec 5280 17 5339
imp 531 1724
all 5341
all 5342
= 5254 1968
imp 5344 89
all 5345
imp 5346 89
+ 1973 3514
= 17 5348
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
imp 5347 5353
imp 5354 89
imp 5355 89
imp 5343 5356
imp 5357 89
imp 5358 89
imp 753 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
+ 1629 539
= 174 5368
imp 5369 89
all 5370
imp 5371 89
imp 5372 1724
all 5373
all 5374
* 539 117
s 5376
+ 5377 1
+ 800 384
s 5379
* 5380 5
s 5381
= 5378 5382
imp 5383 89
all 5384
imp 5385 89
* 1 5382
+ 5387 5376
= 17 5388
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
imp 5386 5393
imp 5394 89
imp 5395 89
imp 5375 5396
imp 5397 89
imp 5398 89
imp 753 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 1738 5407
+ 1708 532
= 174 5409
imp 5410 89
all 5411
imp 5412 89
imp 5413 2111
all 5414
all 5415
* 710 117
s 5417
+ 5418 1
+ 1239 132
s 5420
* 5421 5
s 5422
= 5419 5423
imp 5424 89
all 5425
imp 5426 89
* 1 5423
+ 5428 5417
= 17 5429
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
imp 5427 5434
imp 5435 89
imp 5436 89
imp 5416 5437
imp 5438 89
imp 5439 89
imp 753 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 3402 5448
all 5449
= 4040 2466
imp 5451 89
all 5452
imp 5453 89
+ 2471 532
= 17 5455
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
imp 5454 5460
imp 5461 89
imp 5462 89
imp 2463 5463
imp 5464 89
imp 5465 89
imp 753 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 703 2638
all 5475
all 5476
imp 5477 854
imp 5478 89
imp 5479 89
imp 753 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
+ 2095 532
= 174 5489
imp 5490 89
all 5491
imp 5492 89
imp 5493 2638
all 5494
all 5495
+ 1629 132
s 5497
* 5498 5
s 5499
= 1130 5500
imp 5501 89
all 5502
imp 5503 89
* 1 5500
+ 5505 1128
= 17 5506
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
imp 5504 5511
imp 5512 89
imp 5513 89
imp 5496 5514
imp 5515 89
imp 5516 89
imp 753 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
imp 5488 5525
all 5526
all 5527
imp 2543 5528
imp 703 4752
all 5530
all 5531
imp 5532 854
imp 5533 89
imp 5534 89
imp 753 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 1124 4752
all 5544
all 5545
imp 5546 1148
imp 5547 89
imp 5548 89
imp 753 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5543 5557
all 5558
all 5559
imp 3402 5560
all 5561
spec 1165 532 1611
spec 5562 384 5563
spec 5529 117 5564
mp 5474 5565 1611
spec 5450 5 5566
spec 5408 1 5567
mp 4472 5568 1611
subst 5367 495 132 1611 5569
mp 5252 5340 5570
mp 5226 5571 1611
= 258 258
= 1418 3010
imp 5574 89
spec 5575 1 1611
mp 5573 5576 3099
intro 5577
subst 1277 258 17 5572 5578
mp 5202 1611 5579
intro 5580
gen 5581
mp 4474 5198 5582
intro 5583
dne 5584
mp 262 1611 5585
intro 5586
gen 5587
mp 136 1611 5588
intro 5589
dne 5590
intro 5591
intro 5592
intro 5593
gen 5594
gen 5595
gen 5596
gen 5597
gen 5598
mp 1222 5197 5599
intro 5600
imp 870 1105
all 5602
all 5603
imp 5604 986
imp 5605 89
imp 5606 89
imp 753 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
+ 710 866
= 174 5616
imp 5617 89
all 5618
imp 5619 89
imp 5620 1105
all 5621
all 5622
+ 532 581
s 5624
* 5625 5
s 5626
= 1130 5627
imp 5628 89
all 5629
imp 5630 89
* 1 5627
+ 5632 1128
= 17 5633
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
imp 5631 5638
imp 5639 89
imp 5640 89
imp 5623 5641
imp 5642 89
imp 5643 89
imp 753 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 5615 5652
all 5653
imp 1161 5654
all 5655
+ 539 0
= 174 5657
imp 5658 89
all 5659
imp 5660 89
imp 5661 1017
all 5662
all 5663
s 5100
+ 5665 1
+ 384 0
s 5667
* 5668 5
s 5669
= 5666 5670
imp 5671 89
all 5672
imp 5673 89
* 1 5670
+ 5675 5100
= 17 5676
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
imp 5674 5681
imp 5682 89
imp 5683 89
imp 5664 5684
imp 5685 89
imp 5686 89
imp 753 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 2229 5695
all 5696
ind 1161
+ 710 0
= 174 5699
imp 5700 89
all 5701
imp 5702 89
imp 5703 1105
all 5704
all 5705
+ 532 0
s 5707
* 5708 5
s 5709
= 685 5710
imp 5711 89
all 5712
imp 5713 89
* 1 5710
+ 5715 117
= 17 5716
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
imp 5714 5721
imp 5722 89
imp 5723 89
imp 5706 5724
imp 5725 89
imp 5726 89
imp 753 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
= 1 69
= 70 17
mp 2229 2246 1611
subst 2215 1 51 5738 2264
spec 53 5 1611
subst 5737 51 1 5739 5740
refl 59
law 5742
subst 5736 59 5 5741 5743
= 4029 1968
imp 5745 89
all 5746
imp 5747 89
+ 1973 384
= 17 5749
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
imp 5748 5754
imp 5755 89
imp 5756 89
imp 2249 5757
imp 5758 89
imp 5759 89
imp 753 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
+ 17 0
= 1 3995
add0 17
law 5771
refl 5769
law 5773
subst 5770 5769 17 5772 5774
subst 5768 17 5769 5775 1611
subst 5735 5 59 5744 5776
intro 5777
gen 5778
mp 5697 5698 5779
= 5 5105
imp 5781 89
imp 1269 5782
imp 5783 89
imp 5784 89
all 5785
imp 1902 1255
all 5787
all 5788
imp 5789 1922
imp 5790 89
imp 5791 89
imp 753 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
= 5 3340
imp 5801 89
imp 2048 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 5800 5807
imp 870 1645
all 5809
all 5810
imp 5811 986
imp 5812 89
imp 5813 89
imp 753 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
= 5 3458
imp 5823 89
imp 1738 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5822 5829
all 5830
spec 1058 132 1611
spec 5831 5 5832
spec 5808 1 5833
mp 5615 5834 1611
+ 800 1286
= 174 5836
imp 5837 89
all 5838
imp 5839 89
imp 5840 1255
all 5841
all 5842
+ 539 583
s 5844
* 5845 5
s 5846
= 3754 5847
imp 5848 89
all 5849
imp 5850 89
* 1 5847
+ 5852 3752
= 17 5853
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
imp 5851 5858
imp 5859 89
imp 5860 89
imp 5843 5861
imp 5862 89
imp 5863 89
imp 753 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
+ 1239 2464
= 174 5873
imp 5874 89
all 5875
imp 5876 89
imp 5877 1645
all 5878
all 5879
s 5616
* 5881 5
s 5882
= 685 5883
imp 5884 89
all 5885
imp 5886 89
* 1 5883
+ 5888 117
= 17 5889
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
imp 5887 5894
imp 5895 89
imp 5896 89
imp 5880 5897
imp 5898 89
imp 5899 89
imp 753 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
* 258 384
* 3010 532
= 5910 1
* 117 5105
* 132 927
= 5913 1418
subst 4534 5 5105 1611 4536
refl 5912
law 5916
subst 5914 5105 5 5915 5917
* 1 874
= 1 5913
= 5913 1
* 1048 384
* 5117 1
* 5 1418
= 5923 5924
spec 85 117 3468
spec 5925 384 5926
= 5910 3340
spec 3813 1 3814
refl 5909
law 5930
subst 5928 258 1048 5929 5931
= 1 5910
* 3010 1
* 132 59
= 5934 5935
spec 5144 1 5145
spec 5936 384 5937
subst 5933 5909 5912 5938 5931
subst 5921 5909 5922 5932 5939
subst 5921 5922 5919 5927 5940
subst 5920 5912 5919 5941 5917
subst 5911 5922 5919 5927 5932
subst 5911 5919 5912 5942 5943
subst 5911 5912 153 5918 5944
imp 531 1645
all 5946
all 5947
* 3514 800
s 5949
+ 5950 1
= 5951 1968
imp 5952 89
all 5953
imp 5954 89
+ 1973 5949
= 17 5956
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
imp 5955 5961
imp 5962 89
imp 5963 89
imp 5948 5964
imp 5965 89
imp 5966 89
imp 753 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
s 138
+ 132 173
+ 384 117
s 5978
= 5979 1
+ 17 132
+ 51 5981
+ 384 303
= 1 5983
= 5983 1
+ 51 17
+ 132 5986
+ 384 3952
= 5988 1
+ 51 138
+ 51 5978
= 5991 236
+ 1 384
= 1334 5993
spec 15 132 1611
spec 5994 17 5995
refl 5990
law 5997
subst 5992 138 5981 5996 5998
+ 384 236
+ 51 1334
= 6000 6001
+ 532 8
+ 5 1623
= 6003 6004
all 6005
spec 34 132 1611
spec 6006 51 6007
spec 6002 17 6008
subst 5989 5990 5982 5999 6009
= 5983 1334
= 303 1
+ 17 51
+ 1 117
= 118 6014
spec 15 17 1611
spec 6015 51 6016
= 1 3987
= 3987 1
s 5769
= 3996 198
refl 6020
law 6022
subst 6021 5769 17 5772 6023
addS 17 0
law 6025
subst 6019 6020 173 6024 6026
refl 6013
law 6028
subst 6018 6013 173 6027 6029
subst 6012 6013 5986 6017 6030
refl 5977
law 6032
subst 6011 173 5986 6031 6033
subst 5985 5987 5982 6010 6034
subst 5984 5977 5982 6035 6033
+ 5981 51
+ 117 384
+ 6038 51
= 6039 1
+ 17 3954
+ 117 236
+ 51 118
= 6042 6043
+ 132 8
+ 5 133
= 6045 6046
all 6047
spec 34 17 1611
spec 6048 51 6049
spec 6044 132 6050
+ 17 3992
+ 384 51
+ 117 6053
= 6054 118
spec 5994 51 5995
refl 6052
law 6057
subst 6055 3992 3954 6056 6058
+ 6038 1
+ 117 1334
= 6060 6061
+ 132 5
+ 6063 1
= 6064 6045
all 6065
spec 23 17 1611
spec 6066 132 6067
spec 6062 51 6068
subst 6040 6052 6041 6059 6069
subst 6040 6041 5982 6051 6070
s 5981
= 1 6039
+ 5981 0
s 6074
+ 6038 0
s 6076
= 6077 198
add0 5981
law 6079
refl 6075
law 6081
subst 6078 6074 5981 6080 6082
addS 5981 0
law 6084
subst 6040 6075 6072 6083 6085
refl 6037
law 6087
subst 6073 6037 6072 6086 6088
= 5979 198
refl 5976
law 6091
subst 6090 138 5981 5996 6092
subst 5980 6072 6037 6089 6093
subst 5980 6037 5982 6071 6094
subst 5980 5982 5977 6036 6095
+ 800 539
= 174 6097
imp 6098 89
all 6099
imp 6100 89
imp 6101 1255
all 6102
all 6103
+ 539 384
s 6105
* 6106 5
s 6107
= 5228 6108
imp 6109 89
all 6110
imp 6111 89
* 1 6108
+ 6113 3446
= 17 6114
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 6112 6119
imp 6120 89
imp 6121 89
imp 6104 6122
imp 6123 89
imp 6124 89
imp 753 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
+ 1239 710
= 174 6134
imp 6135 89
all 6136
imp 6137 89
imp 6138 1645
all 6139
all 6140
s 1120
* 6142 5
s 6143
= 685 6144
imp 6145 89
all 6146
imp 6147 89
* 1 6144
+ 6149 117
= 17 6150
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
imp 6148 6155
imp 6156 89
imp 6157 89
imp 6141 6158
imp 6159 89
imp 6160 89
imp 753 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
s 6134
= 174 6170
imp 6171 89
all 6172
imp 6173 89
imp 6174 1645
all 6175
all 6176
s 6142
* 6178 5
s 6179
= 3315 6180
imp 6181 89
all 6182
imp 6183 89
* 1 6180
+ 6185 3313
= 17 6186
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
imp 6184 6191
imp 6192 89
imp 6193 89
imp 6177 6194
imp 6195 89
imp 6196 89
imp 753 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6169 6205
imp 870 1724
all 6207
all 6208
= 3363 879
imp 6210 89
all 6211
imp 6212 89
+ 884 3361
= 17 6214
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
imp 6213 6219
imp 6220 89
imp 6221 89
imp 6209 6222
imp 6223 89
imp 6224 89
imp 753 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 4493 6233
all 6234
spec 907 384 1611
spec 6235 138 6236
spec 6206 258 6237
= 5378 6144
imp 6239 89
all 6240
imp 6241 89
+ 6149 5376
= 17 6243
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
imp 6242 6248
imp 6249 89
imp 6250 89
imp 6141 6251
imp 6252 89
imp 6253 89
imp 753 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 2048 6262
spec 6263 1 1611
mp 1269 6264 1611
mp 6133 6238 6265
subst 5975 5976 5977 6096 6266
subst 5908 5909 153 5945 6267
intro 6268
mp 5781 1611 1611
intro 6270
intro 6271
mp 5783 1611 6272
intro 6273
dne 6274
mp 5781 6269 6275
intro 6276
mp 1269 1611 1611
intro 6278
intro 6279
mp 5783 1611 6280
intro 6281
dne 6282
mp 1269 6277 6283
intro 6284
mp 5784 6285 1611
mp 5872 1611 6286
intro 6287
gen 6288
mp 5786 5835 6289
intro 6290
dne 6291
intro 6292
gen 6293
intro 6294
gen 6295
mp 5656 5780 6296
intro 6297
gen 6298
gen 6299
gen 6300
mp 1166 5601 6301
intro 6302
imp 1902 1017
all 6304
all 6305
imp 6306 1952
imp 6307 89
imp 6308 89
imp 753 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 6306 1922
imp 6318 89
imp 6319 89
imp 753 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 6328 109
imp 6317 6329
all 6330
all 6331
imp 1087 6332
all 6333
= 582 740
imp 6335 89
all 6336
imp 6337 89
+ 745 132
= 17 6339
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
imp 6338 6344
imp 6345 89
imp 6346 89
imp 2883 6347
imp 6348 89
imp 6349 89
imp 753 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 2883 958
imp 6359 89
imp 6360 89
imp 753 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 6369 109
imp 6358 6370
all 6371
all 6372
ind 1087
imp 2229 970
spec 972 17 1611
spec 6375 1 6376
mp 6369 6377 1611
subst 2215 1 51 6378 2264
spec 6375 5 6376
mp 6358 6380 1611
subst 2405 51 1 6379 6381
intro 6382
intro 6383
gen 6384
gen 6385
mp 6373 6374 6386
= 17 3812
imp 6388 89
imp 1808 6389
imp 6390 89
imp 6391 89
all 6392
imp 3244 1105
all 6394
all 6395
imp 6396 3264
imp 6397 89
imp 6398 89
imp 753 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
all 6405
imp 6406 89
imp 1313 5782
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 6407 6412
imp 870 1255
all 6414
all 6415
imp 6416 986
imp 6417 89
imp 6418 89
imp 753 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 1659 5802
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 6427 6432
all 6433
spec 1058 117 1611
spec 6434 17 6435
spec 6413 5 6436
mp 6317 6437 1611
= 17 5105
imp 6439 89
imp 1313 6440
imp 6441 89
imp 6442 89
all 6443
= 582 3250
imp 6445 89
all 6446
imp 6447 89
+ 3255 132
= 17 6449
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
imp 6448 6454
imp 6455 89
imp 6456 89
imp 6396 6457
imp 6458 89
imp 6459 89
imp 753 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 3189 1255
all 6469
all 6470
imp 6471 3209
imp 6472 89
imp 6473 89
imp 753 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 2491 5802
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6482 6487
spec 5831 117 5832
spec 6488 5 6489
mp 6468 6490 1611
= 117 17
= 132 1
* 17 532
= 6494 1
mp 6439 1611 1611
intro 6496
intro 6497
mp 6441 1611 6498
intro 6499
dne 6500
subst 2205 17 5105 6501 2207
= 6494 3340
imp 1285 4311
imp 6504 89
imp 6505 89
imp 753 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
= 4029 2466
imp 6515 89
all 6516
imp 6517 89
+ 2471 384
= 17 6519
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
imp 6518 6524
imp 6525 89
imp 6526 89
imp 2463 6527
imp 6528 89
imp 6529 89
imp 753 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 2491 2405
imp 6538 6539
imp 2515 5296
imp 6541 89
imp 6542 89
imp 753 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 2543 109
imp 6551 6552
all 6553
spec 6554 5 1611
spec 6540 1 6555
= 117 758
imp 6557 89
imp 6514 6558
mp 6514 1611 1611
intro 6560
intro 6561
mp 6559 1611 6562
intro 6563
dne 6564
mp 6514 6556 6565
mp 1313 1611 1611
intro 6567
intro 6568
mp 6441 1611 6569
intro 6570
dne 6571
mp 1313 6566 6572
refl 758
law 6574
subst 6503 5 1 6573 6575
subst 6495 5105 17 6502 6576
mp 6557 1611 1611
intro 6578
intro 6579
mp 6559 1611 6580
intro 6581
dne 6582
subst 6493 758 17 6577 6583
mp 6492 1611 6584
intro 6585
gen 6586
mp 6444 6491 6587
intro 6588
dne 6589
mp 37 1611 6590
intro 6591
gen 6592
mp 6393 6438 6593
intro 6594
dne 6595
intro 6596
intro 6597
gen 6598
gen 6599
intro 6600
gen 6601
mp 6334 6387 6602
gen 6603
mp 1089 6303 6604
intro 6605
imp 6393 89
= 117 5105
imp 6608 89
imp 1313 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
* 583 17
s 6615
= 7 6616
imp 6617 89
all 6618
imp 6619 89
* 1 6616
+ 6621 5
= 117 6622
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
imp 6620 6627
imp 6628 89
imp 6629 89
all 6630
= 384 338
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
imp 327 6636
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
all 6641
spec 355 5 1611
spec 6642 1 6643
spec 353 117 6644
= 132 3340
imp 6646 89
imp 2491 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
spec 6650 1 1611
= 132 746
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 744 6658
imp 6659 89
= 532 338
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
imp 327 6665
imp 6666 89
= 532 1097
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
imp 1096 6672
imp 6673 89
imp 6667 6674
imp 1170 6675
all 6676
all 6677
= 174 1175
imp 6679 89
all 6680
imp 6681 89
+ 1180 17
= 132 6683
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
imp 6682 6688
imp 6689 89
imp 6690 89
imp 6678 6691
imp 6692 89
imp 6693 89
imp 6660 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
spec 1311 17 1611
= 738 2955
imp 6701 89
all 6702
imp 6703 89
* 1 2955
+ 6705 51
= 117 6706
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
imp 6704 6711
imp 6712 89
* 761 132
s 6714
= 1004 6715
imp 6716 89
all 6717
imp 6718 89
* 1 6715
+ 6720 1002
= 384 6721
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
imp 6719 6726
imp 6727 89
imp 824 6728
imp 1001 6729
all 6730
all 6731
imp 6732 6630
imp 6733 89
imp 6734 89
imp 6713 6735
imp 6736 89
spec 6697 5 1611
mp 6713 1611 1611
= 685 2464
imp 6740 89
all 6741
imp 6742 89
= 7 404
imp 6744 89
all 6745
imp 6746 89
* 1 404
+ 6748 5
= 532 6749
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
imp 6747 6754
imp 6755 89
s 303
* 6757 384
s 6758
= 1092 6759
imp 6760 89
all 6761
imp 6762 89
* 1 6759
+ 6764 1090
= 532 6765
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
imp 6763 6770
imp 6771 89
imp 6756 6772
imp 6743 6773
* 761 532
s 6775
= 1242 6776
imp 6777 89
all 6778
imp 6779 89
* 1 6776
+ 6781 1240
= 539 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 6780 6787
imp 6788 89
imp 548 6789
imp 3189 6790
all 6791
spec 6792 5 1611
spec 6774 1 6793
= 1702 1286
imp 6795 89
all 6796
imp 6797 89
= 685 710
imp 6799 89
all 6800
imp 6801 89
= 2089 5
imp 6803 89
all 6804
imp 6805 89
imp 6806 2811
imp 6802 6807
= 582 17
imp 6809 89
all 6810
imp 6811 89
= 582 5
imp 6813 89
all 6814
imp 6815 89
imp 113 6816
imp 6812 6817
all 6818
spec 130 6 1611
spec 6819 532 6820
spec 6808 866 6821
mp 1001 6822 1611
spec 107 532 1611
mp 6798 6823 6824
mp 1902 6794 6825
mp 824 6826 1611
intro 6827
intro 6828
gen 6829
gen 6830
mp 6732 1611 6831
mp 6629 6832 1611
intro 6833
mp 6734 6739 6834
intro 6835
mp 6737 6738 6836
intro 6837
mp 6699 6700 6838
intro 6839
mp 1313 1611 6840
* 1906 17
s 6842
= 929 6843
imp 6844 89
all 6845
imp 6846 89
* 1 6843
+ 6848 927
= 117 6849
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
imp 6847 6854
imp 6855 89
= 582 6843
imp 6857 89
all 6858
imp 6859 89
+ 6848 132
= 117 6861
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
imp 6860 6866
imp 6867 89
* 3248 117
s 6869
= 4029 6870
imp 6871 89
all 6872
imp 6873 89
* 1 6870
+ 6875 384
= 132 6876
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
imp 6874 6881
imp 6882 89
= 7 6870
imp 6884 89
all 6885
imp 6886 89
+ 6875 5
= 132 6888
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
imp 6887 6893
imp 6894 89
imp 6895 6493
imp 6883 6896
* 3193 132
s 6898
= 174 6899
imp 6900 89
all 6901
imp 6902 89
* 1 6899
+ 6904 17
= 384 6905
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
imp 6903 6910
imp 6911 89
= 7 6899
imp 6913 89
all 6914
imp 6915 89
+ 6904 5
= 384 6917
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
imp 6916 6922
imp 6923 89
imp 6924 109
imp 6912 6925
all 6926
= 174 404
imp 6928 89
all 6929
imp 6930 89
+ 6748 17
= 532 6932
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
imp 6931 6937
imp 6938 89
imp 6756 109
imp 6939 6940
all 6941
all 6942
= 539 482
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
imp 480 6948
imp 6949 89
= 539 637
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
imp 636 6955
imp 6956 89
imp 6957 109
imp 6950 6958
all 6959
all 6960
all 6961
spec 650 17 1611
spec 6962 5 6963
spec 6943 581 6964
spec 6927 117 6965
spec 6897 5105 6966
mp 6868 6967 1611
= 4029 583
imp 6969 89
all 6970
imp 6971 89
= 4040 866
imp 6973 89
all 6974
imp 6975 89
* 866 117
s 6977
= 7 6978
imp 6979 89
all 6980
imp 6981 89
* 1 6978
+ 6983 5
= 132 6984
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
imp 6982 6989
imp 6990 89
= 837 6870
imp 6992 89
all 6993
imp 6994 89
+ 6875 835
= 132 6996
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
imp 6995 7001
imp 7002 89
imp 6991 7003
imp 6976 7004
imp 1902 6729
all 7006
spec 7007 132 1611
spec 7005 1 7008
spec 97 581 1611
mp 6972 7009 7010
mp 6629 7011 1611
mp 6856 6968 7012
mp 6608 6841 7013
intro 7014
mp 6611 6653 7015
intro 7016
mp 6652 1611 7017
intro 7018
gen 7019
mp 6631 6645 7020
intro 7021
dne 7022
intro 7023
mp 985 1611 1611
intro 7025
intro 7026
mp 987 1611 7027
intro 7028
dne 7029
mp 985 7024 7030
intro 7031
mp 873 1611 1611
intro 7033
intro 7034
mp 987 1611 7035
intro 7036
dne 7037
mp 873 7032 7038
intro 7039
mp 988 1611 1611
intro 7041
intro 7042
mp 990 1611 7043
intro 7044
dne 7045
mp 988 7040 7046
intro 7047
mp 753 1611 1611
intro 7049
intro 7050
mp 990 1611 7051
intro 7052
dne 7053
mp 753 7048 7054
intro 7055
mp 991 7056 1611
mp 6614 1611 7057
intro 7058
gen 7059
mp 993 1611 7060
intro 7061
dne 7062
mp 6607 1611 7063
intro 7064
gen 7065
mp 996 1611 7066
intro 7067
dne 7068
intro 7069
gen 7070
gen 7071
gen 7072
mp 1059 6606 7073
intro 7074
= 5 51
= 582 2955
imp 7077 89
all 7078
imp 7079 89
+ 6705 132
= 117 7081
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
imp 7080 7086
imp 7087 89
= 7 2955
imp 7089 89
all 7090
imp 7091 89
+ 6705 5
= 117 7093
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
imp 7092 7098
imp 7099 89
= 117 1
imp 7100 7101
imp 7088 7102
= 174 3033
imp 7104 89
all 7105
imp 7106 89
* 1 3033
+ 7108 17
= 132 7109
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
imp 7107 7114
imp 7115 89
= 7 3033
imp 7117 89
all 7118
imp 7119 89
+ 7108 5
= 132 7121
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
imp 7120 7126
imp 7127 89
imp 7128 109
imp 7116 7129
all 7130
= 532 482
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
imp 480 7136
imp 7137 89
= 532 637
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
imp 636 7143
imp 7144 89
imp 7145 109
imp 7138 7146
all 7147
all 7148
all 7149
spec 650 5 1611
spec 7150 1 7151
spec 648 0 7152
spec 7131 17 7153
spec 7103 51 7154
mp 957 7155 1611
mp 753 7156 1611
intro 7157
mp 957 1611 1611
intro 7159
intro 7160
mp 959 1611 7161
intro 7162
dne 7163
mp 957 7158 7164
intro 7165
mp 945 1611 1611
intro 7167
intro 7168
mp 959 1611 7169
intro 7170
dne 7171
mp 945 7166 7172
intro 7173
mp 960 1611 1611
intro 7175
intro 7176
mp 962 1611 7177
intro 7178
dne 7179
mp 960 7174 7180
intro 7181
mp 962 1611 7051
intro 7183
dne 7184
mp 753 7182 7185
intro 7186
mp 963 7187 1611
mp 1558 1611 7188
intro 7189
gen 7190
mp 965 1611 7191
intro 7192
dne 7193
mp 7076 1611 7194
intro 7195
gen 7196
mp 968 1611 7197
intro 7198
dne 7199
intro 7200
gen 7201
gen 7202
mp 973 7075 7203
intro 7204
= 1273 117
imp 7206 89
all 7207
imp 7208 89
= 5935 17
spec 7207 59 1611
* 384 69
= 7212 1
* 3020 5
= 7214 1
= 7214 64
refl 5934
law 7217
subst 7216 3010 117 1611 7218
subst 7215 258 17 1611 7219
= 1 7214
* 3020 1
* 384 70
= 7222 7223
* 3057 1
* 532 59
= 7225 7226
all 7227
spec 86 132 1611
spec 7228 5 7229
spec 7224 1 7230
subst 7221 5934 5935 7231 7218
subst 7213 5934 17 7220 7232
mp 7210 7211 7233
intro 7234
mp 7209 1611 7235
intro 7236
gen 7237
mp 261 1611 7238
intro 7239
dne 7240
mp 4902 1611 7241
intro 7242
gen 7243
mp 261 1611 7244
intro 7245
dne 7246
intro 7247
intro 7248
gen 7249
gen 7250
gen 7251
mp 926 7205 7252
intro 7253
imp 997 89
all 7255
imp 7256 89
imp 911 7257
all 7258
imp 969 89
all 7260
imp 7261 89
ind 911
spec 7260 51 1611
spec 792 1 1611
mp 792 7264 7265
intro 7266
mp 7262 7263 7267
imp 6328 89
all 7269
imp 7270 89
spec 7269 1369 1611
* 117 532
s 7273
+ 7274 1
= 7275 1908
imp 7276 89
all 7277
imp 7278 89
+ 1913 7273
= 17 7280
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
imp 7279 7285
imp 7286 89
imp 7287 89
imp 6306 7288
imp 7289 89
imp 7290 89
imp 753 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
all 7297
imp 7298 89
imp 1047 7299
* 117 539
s 7301
+ 7302 1
= 7303 879
imp 7304 89
all 7305
imp 7306 89
+ 884 7301
= 17 7308
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
imp 7307 7313
imp 7314 89
imp 7315 89
imp 5604 7316
imp 7317 89
imp 7318 89
imp 753 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
all 7325
imp 7326 89
imp 1119 7327
all 7328
spec 907 17 1611
spec 7329 5 7330
spec 7300 1 7331
mp 865 7332 1611
mp 904 7272 7333
intro 7334
mp 7271 1611 7335
intro 7336
gen 7337
mp 910 1611 7338
intro 7339
dne 7340
intro 7341
gen 7342
mp 7259 7268 7343
gen 7344
mp 913 7254 7345
intro 7346
* 132 532
s 7348
+ 7349 1
= 7350 1908
imp 7351 89
all 7352
imp 7353 89
+ 1913 7348
= 17 7355
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
imp 7354 7360
imp 7361 89
imp 7362 89
imp 6306 7363
imp 7364 89
imp 7365 89
imp 753 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
* 384 539
s 7375
+ 7376 1
= 7377 3250
imp 7378 89
all 7379
imp 7380 89
+ 3255 7375
= 17 7382
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
imp 7381 7387
imp 7388 89
imp 7389 89
imp 6396 7390
imp 7391 89
imp 7392 89
imp 753 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
all 7399
imp 7400 89
= 7 401
imp 7402 89
all 7403
imp 7404 89
* 1 401
+ 7406 5
= 532 7407
imp 7408 89
all 7409
imp 7410 89
imp 7411 89
imp 7405 7412
imp 7413 89
imp 7414 345
imp 3244 7415
all 7416
all 7417
imp 7418 89
imp 7389 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
all 7425
imp 548 345
imp 3189 7427
all 7428
all 7429
imp 7430 89
imp 3208 7431
imp 7432 89
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
all 7437
imp 7438 89
= 800 712
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
imp 709 7444
imp 7445 89
imp 7446 345
imp 703 7447
all 7448
all 7449
imp 7450 89
imp 699 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
all 7459
all 7460
spec 735 5 1611
spec 7461 1 7462
spec 733 303 7463
spec 7439 3805 7464
* 532 710
s 7466
+ 7467 1
= 7468 3195
imp 7469 89
all 7470
imp 7471 89
+ 3200 7466
= 17 7473
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
imp 7472 7478
imp 7479 89
imp 7480 89
imp 6471 7481
imp 7482 89
imp 7483 89
imp 753 7484
imp 7485 89
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
imp 4659 1645
all 7493
all 7494
* 539 800
s 7496
+ 7497 1
= 7498 4665
imp 7499 89
all 7500
imp 7501 89
+ 4670 7496
= 17 7503
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
imp 7502 7508
imp 7509 89
imp 7510 89
imp 7495 7511
imp 7512 89
imp 7513 89
imp 753 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
= 117 746
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
imp 744 7527
imp 7528 89
= 384 1247
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
imp 1246 7534
imp 7535 89
imp 6638 7536
imp 3189 7537
all 7538
all 7539
= 117 7473
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
imp 7472 7545
imp 7546 89
imp 7547 89
imp 7540 7548
imp 7549 89
imp 7550 89
imp 7529 7551
imp 7552 89
imp 7553 89
all 7554
imp 7555 89
spec 7520 5 1611
spec 7554 1 1611
= 738 3033
imp 7559 89
all 7560
imp 7561 89
+ 7108 51
= 132 7563
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
imp 7562 7568
imp 7569 89
= 236 866
imp 7571 89
all 7572
imp 7573 89
= 236 1286
imp 7575 89
all 7576
imp 7577 89
* 51 132
s 7579
= 7 7580
imp 7581 89
all 7582
imp 7583 89
* 1 7580
+ 7585 5
= 384 7586
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
imp 7584 7591
imp 7592 89
imp 7593 7100
imp 7578 7594
spec 7417 0 1611
spec 7595 51 7596
spec 240 384 1611
mp 7574 7597 7598
mp 7570 7599 1611
mp 753 1611 7600
= 5 539
imp 7602 89
* 761 384
s 7604
= 1092 7605
imp 7606 89
all 7607
imp 7608 89
* 1 7605
+ 7610 1090
= 532 7611
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
imp 7609 7616
imp 7617 89
+ 761 1
= 7619 2464
imp 7620 89
all 7621
imp 7622 89
+ 6757 1
= 7624 2516
imp 7625 89
all 7626
imp 7627 89
* 6757 532
s 7629
= 7 7630
imp 7631 89
all 7632
imp 7633 89
* 1 7630
+ 7635 5
= 539 7636
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
imp 7634 7641
imp 7642 89
* 6757 132
s 7644
= 7 7645
imp 7646 89
all 7647
imp 7648 89
* 1 7645
+ 7650 5
= 384 7651
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
imp 7649 7656
imp 7657 89
imp 7643 7658
imp 7628 7659
* 1 710
imp 719 7414
imp 4659 7662
all 7663
spec 7664 6 1611
spec 7660 7661 7665
= 7624 6
imp 7667 89
all 7668
imp 7669 89
imp 2811 7670
spec 180 6 1611
spec 7671 539 7672
mp 1170 7673 1611
mp 7623 7666 7674
= 685 800
imp 7676 89
all 7677
imp 7678 89
* 303 532
s 7680
= 7 7681
imp 7682 89
all 7683
imp 7684 89
* 1 7681
+ 7686 5
= 539 7687
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
imp 7685 7692
imp 7693 89
= 1242 7630
imp 7695 89
all 7696
imp 7697 89
+ 7635 1240
= 539 7699
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
imp 7698 7704
imp 7705 89
imp 7694 7706
imp 7679 7707
* 761 539
s 7709
= 1632 7710
imp 7711 89
all 7712
imp 7713 89
* 1 7710
+ 7715 1630
= 710 7716
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
imp 7714 7721
imp 7722 89
imp 719 7723
imp 2460 7724
all 7725
spec 7726 5 1611
spec 7708 1 7727
mp 1170 7728 1611
all 7664
imp 4699 810
all 7731
all 7732
= 685 2516
imp 7734 89
all 7735
imp 7736 89
imp 644 7694
imp 7737 7738
imp 7733 7739
s 1708
= 174 7741
imp 7742 89
all 7743
imp 7744 89
* 173 800
s 7746
= 7 7747
imp 7748 89
all 7749
imp 7750 89
* 1 7747
+ 7752 5
= 1239 7753
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
imp 7751 7758
imp 7759 89
imp 7760 719
imp 7745 7761
all 7762
all 7763
imp 7414 719
imp 4659 7765
imp 7764 7766
all 7767
* 173 1239
s 7769
= 7 7770
imp 7771 89
all 7772
imp 7773 89
* 1 7770
+ 7775 5
= 1629 7776
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
imp 7774 7781
imp 7782 89
imp 7783 809
imp 531 7784
all 7785
all 7786
imp 548 809
imp 817 7788
imp 7787 7789
all 7790
all 7791
* 173 1629
s 7793
= 7 7794
imp 7795 89
all 7796
imp 7797 89
* 1 7794
+ 7799 5
= 1708 7800
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
imp 7798 7805
imp 7806 89
= 1239 541
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
imp 538 7812
imp 7813 89
imp 7807 7814
imp 531 7815
all 7816
all 7817
= 710 663
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
imp 661 7823
imp 7824 89
imp 7825 7760
imp 817 7826
imp 7818 7827
all 7828
all 7829
all 7830
* 173 1708
s 7832
= 7 7833
imp 7834 89
all 7835
imp 7836 89
* 1 7833
+ 7838 5
= 2095 7839
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
imp 7837 7844
imp 7845 89
imp 7846 548
imp 531 7847
all 7848
all 7849
imp 824 7783
imp 817 7851
imp 7850 7852
all 7853
all 7854
all 7855
all 7856
= 2622 802
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
imp 799 7862
imp 7863 89
imp 7864 548
imp 531 7865
all 7866
all 7867
= 1708 541
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
imp 538 7873
imp 7874 89
imp 824 7875
imp 817 7876
imp 7868 7877
all 7878
all 7879
all 7880
all 7881
all 7882
spec 833 384 1611
spec 7883 132 7884
spec 7857 117 7885
spec 7831 17 7886
spec 7792 1286 7887
spec 7768 5 7888
spec 7740 1 7889
mp 7730 7890 1611
mp 3244 7891 1611
mp 345 7892 1611
mp 7414 7729 7893
mp 7618 7675 7894
intro 7895
= 25 710
imp 7897 89
all 7898
imp 7899 89
imp 2405 89
imp 7901 2811
imp 126 7902
spec 215 5 1611
spec 7903 539 7904
spec 3708 539 3709
mp 3244 7906 1611
mp 7900 7905 7907
mp 7603 7908 1611
mp 1170 7896 7909
mp 1104 1611 7910
intro 7911
* 17 1239
s 7913
+ 7914 1
s 6
* 7916 132
s 7917
= 7915 7918
imp 7919 89
all 7920
imp 7921 89
* 1 7918
+ 7923 7913
= 384 7924
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
imp 7922 7929
imp 7930 89
subst 4534 5 539 1611 4536
* 4703 132
s 7933
= 1242 7934
imp 7935 89
all 7936
imp 7937 89
* 1 7934
+ 7939 1240
= 384 7940
imp 7941 89
all 7942
imp 7943 89
imp 7944 89
imp 7938 7945
imp 7946 89
* 2464 117
s 7948
= 7 7949
imp 7950 89
all 7951
imp 7952 89
* 1 7949
+ 7954 5
= 132 7955
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
imp 7953 7960
imp 7961 89
= 4054 7949
imp 7963 89
all 7964
imp 7965 89
+ 7954 539
= 132 7967
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
imp 7966 7972
imp 7973 89
+ 2464 1
* 2516 132
s 7976
= 7975 7977
imp 7978 89
all 7979
imp 7980 89
* 1 7977
+ 7982 710
= 384 7983
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
imp 7981 7988
imp 7989 89
= 7 7977
imp 7991 89
all 7992
imp 7993 89
+ 7982 5
= 384 7995
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
imp 7994 8000
imp 8001 89
= 539 1
imp 8002 8003
imp 7990 8004
* 2573 384
s 8006
= 174 8007
imp 8008 89
all 8009
imp 8010 89
* 1 8007
+ 8012 17
= 532 8013
imp 8014 89
all 8015
imp 8016 89
imp 8017 89
imp 8011 8018
imp 8019 89
= 7 8007
imp 8021 89
all 8022
imp 8023 89
+ 8012 5
= 532 8025
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
imp 8024 8030
imp 8031 89
imp 8032 109
imp 8020 8033
all 8034
= 174 7681
imp 8036 89
all 8037
imp 8038 89
+ 7686 17
= 539 8040
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
imp 8039 8045
imp 8046 89
imp 7694 109
imp 8047 8048
all 8049
all 8050
= 710 482
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
imp 480 8056
imp 8057 89
= 710 637
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
imp 636 8063
imp 8064 89
imp 8065 109
imp 8058 8066
all 8067
all 8068
all 8069
spec 650 117 1611
spec 8070 17 8071
spec 8051 539 8072
spec 8035 532 8073
spec 8005 1 8074
* 2464 384
s 8076
= 4054 8077
imp 8078 89
all 8079
imp 8080 89
* 1 8077
+ 8082 539
= 532 8083
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
imp 8081 8088
imp 8089 89
= 7975 2464
imp 8091 89
all 8092
imp 8093 89
+ 2516 1
= 8095 2516
imp 8096 89
all 8097
imp 8098 89
* 2516 532
s 8100
= 7 8101
imp 8102 89
all 8103
imp 8104 89
* 1 8101
+ 8106 5
= 539 8107
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
imp 8105 8112
imp 8113 89
imp 8114 8002
imp 8099 8115
spec 7664 539 1611
spec 8116 532 8117
spec 97 1286 1611
mp 8094 8118 8119
mp 8090 8120 1611
mp 7974 8075 8121
= 174 445
imp 8123 89
all 8124
imp 8125 89
* 1 445
+ 8127 17
= 384 8128
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
imp 8126 8133
imp 8134 89
subst 8135 5 539 1611 1611
mp 7962 8122 8136
subst 7947 532 1 8137 1611
subst 7931 539 5 7932 8138
mp 1104 1611 8139
intro 8140
mp 7603 7912 8141
intro 8142
dne 8143
intro 8144
intro 8145
gen 8146
gen 8147
mp 6396 1611 8148
mp 7389 8149 1611
intro 8150
mp 7392 7601 8151
intro 8152
mp 7395 7558 8153
intro 8154
mp 7556 7557 8155
intro 8156
intro 8157
mp 7418 1611 1611
intro 8159
intro 8160
mp 7420 1611 8161
intro 8162
dne 8163
mp 7418 8158 8164
intro 8165
mp 7389 1611 1611
intro 8167
intro 8168
mp 7420 1611 8169
intro 8170
dne 8171
mp 7389 8166 8172
intro 8173
mp 7421 8174 1611
mp 7522 1611 8175
intro 8176
gen 8177
mp 7423 1611 8178
intro 8179
dne 8180
mp 7492 1611 8181
intro 8182
gen 8183
mp 7426 7465 8184
intro 8185
dne 8186
intro 8187
mp 699 1611 1611
intro 8189
intro 8190
mp 855 1611 8191
intro 8192
dne 8193
mp 699 8188 8194
intro 8195
mp 853 1611 1611
intro 8197
intro 8198
mp 855 1611 8199
intro 8200
dne 8201
mp 853 8196 8202
intro 8203
mp 856 1611 1611
intro 8205
intro 8206
mp 858 1611 8207
intro 8208
dne 8209
mp 856 8204 8210
intro 8211
mp 858 1611 7051
intro 8213
dne 8214
mp 753 8212 8215
intro 8216
mp 859 8217 1611
mp 7401 1611 8218
intro 8219
gen 8220
mp 861 1611 8221
intro 8222
dne 8223
mp 7374 1611 8224
intro 8225
gen 8226
mp 864 1611 8227
intro 8228
dne 8229
intro 8230
gen 8231
gen 8232
gen 8233
mp 908 7347 8234
intro 8235
* 303 539
s 8237
= 7 8238
imp 8239 89
all 8240
imp 8241 89
* 1 8238
+ 8243 5
= 710 8244
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
imp 8242 8249
imp 8250 89
imp 8251 89
all 8252
imp 809 89
all 8254
imp 8255 89
= 1239 338
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
imp 327 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
all 8266
spec 355 532 1611
spec 8267 384 8268
spec 8256 5 8269
= 174 8238
imp 8271 89
all 8272
imp 8273 89
+ 8243 17
= 710 8275
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
imp 8274 8280
imp 8281 89
* 581 710
s 8283
= 7 8284
imp 8285 89
all 8286
imp 8287 89
* 1 8284
+ 8289 5
= 800 8290
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
imp 8288 8295
imp 8296 89
* 581 532
s 8298
= 174 8299
imp 8300 89
all 8301
imp 8302 89
* 1 8299
+ 8304 17
= 539 8305
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
imp 8303 8310
imp 8311 89
= 7 8299
imp 8313 89
all 8314
imp 8315 89
+ 8304 5
= 539 8317
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
imp 8316 8322
imp 8323 89
imp 8324 109
imp 8312 8325
* 583 539
s 8327
= 174 8328
imp 8329 89
all 8330
imp 8331 89
* 1 8328
+ 8333 17
= 710 8334
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
imp 8332 8339
imp 8340 89
= 7 8328
imp 8342 89
all 8343
imp 8344 89
+ 8333 5
= 710 8346
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
imp 8345 8351
imp 8352 89
imp 8353 109
imp 8341 8354
all 8355
* 303 710
s 8357
= 174 8358
imp 8359 89
all 8360
imp 8361 89
* 1 8358
+ 8363 17
= 800 8364
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
imp 8362 8369
imp 8370 89
= 7 8358
imp 8372 89
all 8373
imp 8374 89
+ 8363 5
= 800 8376
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
imp 8375 8381
imp 8382 89
imp 8383 109
imp 8371 8384
all 8385
all 8386
= 1239 482
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
imp 480 8392
imp 8393 89
= 1239 637
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
imp 636 8399
imp 8400 89
imp 8401 109
imp 8394 8402
all 8403
all 8404
all 8405
spec 650 384 1611
spec 8406 132 8407
spec 8387 17 8408
spec 8356 1 8409
spec 8326 5 8410
= 685 132
imp 8412 89
all 8413
imp 8414 89
= 582 384
imp 8416 89
all 8417
imp 8418 89
imp 8297 8324
imp 8419 8420
imp 703 7761
all 8422
spec 8423 17 1611
spec 8421 1 8424
mp 8415 8425 1611
mp 8251 8426 1611
mp 6756 8411 8427
mp 6939 8428 1611
subst 8297 1 5 8429 1611
mp 8282 1611 8430
intro 8431
gen 8432
mp 8253 8270 8433
intro 8434
dne 8435
intro 8436
intro 8437
intro 8438
gen 8439
gen 8440
gen 8441
gen 8442
gen 8443
gen 8444
gen 8445
mp 834 8236 8446
intro 8447
= 51 746
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
imp 744 8453
imp 8454 89
= 51 338
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
imp 327 8460
imp 8461 89
s 5117
+ 8463 1
= 8464 763
imp 8465 89
all 8466
imp 8467 89
+ 768 5117
= 51 8469
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
imp 8468 8474
imp 8475 89
imp 8462 8476
imp 757 8477
all 8478
all 8479
imp 8455 89
imp 8480 8481
imp 8482 89
imp 8483 89
imp 8455 8484
imp 8485 89
imp 8486 89
all 8487
imp 8488 89
spec 790 51 1611
* 51 51
s 8491
= 738 8492
imp 8493 89
all 8494
imp 8495 89
* 1 8492
+ 8497 51
= 51 8498
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
imp 8496 8503
imp 8504 89
* 173 51
s 8506
= 7 8507
imp 8508 89
all 8509
imp 8510 89
* 1 8507
+ 8512 5
= 51 8513
imp 8514 89
all 8515
imp 8516 89
imp 8517 89
imp 8511 8518
imp 8519 89
+ 3821 1
* 761 51
s 8522
= 8521 8523
imp 8524 89
all 8525
imp 8526 89
* 1 8523
+ 8528 3800
= 51 8529
imp 8530 89
all 8531
imp 8532 89
imp 8533 89
imp 8527 8534
imp 8535 89
imp 8520 8536
imp 757 8537
all 8538
all 8539
imp 8505 89
imp 8540 8541
imp 8542 89
imp 8543 89
imp 8505 8544
imp 8545 89
spec 8487 51 1611
+ 737 0
= 8548 8492
spec 8494 0 1611
= 8548 1
+ 51 51
= 1 8492
= 8492 1
= 1 8552
= 8552 1
+ 51 0
s 8557
= 8558 198
add0 51
law 8560
refl 8558
law 8562
subst 8559 8557 51 8561 8563
addS 51 0
law 8565
subst 8556 8558 737 8564 8566
refl 8552
law 8568
subst 8555 8552 737 8567 8569
= 8492 198
spec 56 51 1611
refl 8492
law 8573
subst 8571 8491 51 8572 8574
subst 8554 737 8552 8570 8575
subst 8553 8492 8552 8576 8574
+ 8552 0
add0 8552
law 8579
= 8548 2983
refl 8548
law 8582
subst 8581 737 8552 8570 8583
subst 8551 8578 8552 8580 8584
subst 8551 8552 8492 8577 8585
mp 8549 8550 8586
intro 8587
mp 8496 1611 8588
* 0 8492
+ 8590 51
= 51 8591
spec 8500 0 1611
= 1 8591
= 8591 1
+ 0 51
spec 3 51 1611
= 8591 2977
= 8590 1
* 0 8552
spec 49 8552 1611
= 8590 48
refl 8590
law 8603
subst 8602 8492 8552 8576 8604
subst 8599 8600 0 8601 8605
refl 8591
law 8607
subst 8598 8590 0 8606 8608
subst 8595 8596 51 8597 8609
subst 8594 8591 51 8610 8608
mp 8592 8593 8611
intro 8612
mp 8502 8589 8613
intro 8614
mp 8505 1611 8615
= 174 17
imp 8617 89
all 8618
imp 8619 89
spec 186 5 1611
= 2 17
imp 8622 89
all 8623
imp 8624 89
= 685 0
imp 8626 89
all 8627
imp 8628 89
imp 102 2811
imp 8629 8630
spec 6819 0 6820
spec 8631 5 8632
mp 757 8633 1611
spec 102 5 1611
mp 8625 8634 8635
mp 8620 8621 8636
intro 8637
dne 8638
intro 8639
intro 8640
gen 8641
gen 8642
mp 8540 1611 8643
mp 8505 8644 8615
intro 8645
mp 8543 8616 8646
intro 8647
mp 8546 8547 8648
intro 8649
mp 8489 8490 8650
intro 8651
gen 8652
mp 793 8448 8653
intro 8654
imp 383 288
imp 249 8656
all 8657
+ 384 17
+ 8659 1
= 8660 5
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
imp 8658 8665
imp 8666 89
imp 8667 89
imp 249 8668
imp 8669 89
imp 8670 89
all 8671
+ 532 117
+ 8673 1
= 8674 5
imp 8675 89
all 8676
imp 8677 89
imp 8678 89
imp 291 8679
imp 8680 89
imp 8681 89
imp 249 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
spec 301 118 1611
spec 8687 5 8688
imp 809 345
imp 1001 8690
all 8691
all 8692
imp 8693 89
imp 1071 8694
imp 8695 89
imp 8696 89
all 8697
imp 8698 89
imp 8699 89
all 8700
imp 8701 89
imp 719 670
imp 703 8703
all 8704
all 8705
imp 8706 89
all 8707
= 8 384
imp 8709 89
all 8710
imp 8711 89
imp 8712 288
imp 249 8713
all 8714
= 1623 5
imp 8716 89
all 8717
imp 8718 89
imp 809 670
imp 1001 8720
all 8721
all 8722
imp 8723 89
all 8724
imp 8725 89
imp 8719 8726
imp 8715 8727
imp 249 8728
imp 7760 670
imp 531 8730
all 8731
all 8732
imp 8733 89
all 8734
imp 8735 89
imp 4800 8736
imp 291 8737
imp 249 8738
all 8739
= 1629 541
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
imp 538 8745
imp 8746 89
imp 8747 670
imp 531 8748
all 8749
all 8750
imp 8751 89
all 8752
imp 8753 89
imp 6806 8754
imp 291 8755
imp 249 8756
all 8757
all 8758
spec 683 132 1611
spec 8759 117 8760
spec 8740 17 8761
spec 8729 1 8762
mp 249 8763 1611
mp 8658 8764 1611
= 1334 8659
imp 8766 89
all 8767
imp 8768 89
= 1623 8673
imp 8770 89
all 8771
imp 8772 89
imp 8678 8719
imp 8773 8774
imp 113 4800
imp 2606 8776
all 8777
spec 130 132 1611
spec 8778 6063 8779
spec 8775 1 8780
= 6063 6063
spec 8767 5 1611
refl 6063
law 8784
mp 8782 8783 8785
intro 8786
mp 8769 8781 8787
mp 8664 8788 1611
mp 2033 8765 8789
= 4029 1175
imp 8791 89
all 8792
imp 8793 89
+ 1180 384
= 17 8795
imp 8796 89
all 8797
imp 8798 89
imp 8799 89
imp 8794 8800
imp 8801 89
imp 7760 345
imp 1170 8803
all 8804
all 8805
imp 8806 89
imp 8802 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
all 8813
imp 8814 89
s 3736
= 582 8816
imp 8817 89
all 8818
imp 8819 89
* 1 8816
+ 8821 132
= 5 8822
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
imp 8820 8827
imp 8828 89
= 132 7407
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
imp 7405 8834
imp 8835 89
= 117 7407
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
imp 7405 8841
imp 8842 89
imp 8836 8843
imp 1001 8844
all 8845
all 8846
imp 8847 89
imp 8829 8848
imp 8849 89
imp 8850 89
all 8851
imp 8712 436
imp 249 8853
all 8854
= 8 532
imp 8856 89
all 8857
imp 8858 89
imp 8859 517
imp 249 8860
all 8861
* 866 132
s 8863
= 174 8864
imp 8865 89
all 8866
imp 8867 89
* 1 8864
+ 8869 17
= 5 8870
imp 8871 89
all 8872
imp 8873 89
imp 8874 89
imp 8868 8875
imp 8876 89
= 384 541
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
imp 538 8882
imp 8883 89
imp 8884 555
imp 1170 8885
all 8886
all 8887
imp 8888 89
imp 8877 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 284 8894
imp 8862 8895
imp 513 8896
imp 284 388
imp 249 8898
all 8899
= 5 6932
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
imp 6931 8905
imp 8906 89
= 532 712
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
imp 709 8912
imp 8913 89
= 117 712
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
imp 709 8919
imp 8920 89
imp 8914 8921
imp 531 8922
all 8923
all 8924
imp 8925 89
imp 8907 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 383 8931
imp 8900 8932
imp 379 8933
all 8934
spec 571 1 1611
spec 570 5 8936
spec 8935 117 8937
spec 8897 17 8938
mp 245 8939 1611
mp 8855 8940 1611
= 8674 17
imp 8942 89
all 8943
imp 8944 89
= 118 8673
imp 8946 89
all 8947
imp 8948 89
+ 539 132
= 133 8950
imp 8951 89
all 8952
imp 8953 89
+ 8950 1
= 8955 5
imp 8956 89
all 8957
imp 8958 89
imp 8959 655
imp 8954 8960
= 1334 17
imp 8962 89
all 8963
imp 8964 89
imp 113 2033
imp 8965 8966
all 8967
spec 130 17 1611
spec 8968 8659 8969
spec 8961 5 8970
+ 17 384
= 8972 8659
spec 8947 384 1611
spec 6015 384 6016
mp 8973 8974 8975
intro 8976
mp 8949 8971 8977
mp 8945 8978 1611
mp 122 8941 8979
= 4040 1288
imp 8981 89
all 8982
imp 8983 89
+ 1293 532
= 17 8985
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
imp 8984 8990
imp 8991 89
imp 7783 345
imp 1282 8993
all 8994
all 8995
imp 8996 89
imp 8992 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
all 9003
imp 9004 89
spec 9003 1 1611
imp 809 8843
imp 1001 9007
all 9008
all 9009
imp 9010 89
imp 8829 9011
imp 9012 89
spec 8810 17 1611
mp 8829 1611 1611
= 384 7687
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
imp 7685 9020
imp 9021 89
= 132 7687
imp 9023 89
all 9024
imp 9025 89
imp 9026 89
imp 7685 9027
imp 9028 89
imp 9022 9029
imp 6802 9030
= 384 712
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
imp 709 9036
imp 9037 89
imp 8914 9038
imp 1282 9039
all 9040
spec 9041 5 1611
spec 9031 1 9042
mp 1001 9043 1611
* 303 800
s 9045
= 7 9046
imp 9047 89
all 9048
imp 9049 89
* 1 9046
+ 9051 5
= 1239 9052
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
imp 9050 9057
imp 9058 89
imp 9059 9022
imp 6802 9060
imp 7783 8914
imp 1282 9062
all 9063
spec 9064 5 1611
spec 9061 1 9065
mp 1001 9066 1611
mp 809 9067 1611
mp 8836 9044 9068
intro 9069
intro 9070
gen 9071
gen 9072
mp 9010 9015 9073
intro 9074
mp 9013 9014 9075
intro 9076
mp 8812 9006 9077
intro 9078
intro 9079
mp 8847 1611 1611
intro 9081
intro 9082
mp 8849 1611 9083
intro 9084
dne 9085
mp 8847 9080 9086
intro 9087
intro 9015
intro 9089
mp 8849 1611 9090
intro 9091
dne 9092
mp 8829 9088 9093
intro 9094
mp 8850 9095 1611
mp 9005 1611 9096
intro 9097
gen 9098
mp 8852 8980 9099
intro 9100
dne 9101
mp 8815 1611 9102
intro 9103
gen 9104
mp 8708 8790 9105
intro 9106
dne 9107
intro 9108
mp 8664 1611 1611
intro 9110
intro 9111
mp 8666 1611 9112
intro 9113
dne 9114
mp 8664 9109 9115
intro 9116
mp 8658 1611 1611
intro 9118
intro 9119
mp 8666 1611 9120
intro 9121
dne 9122
mp 8658 9117 9123
intro 9124
mp 8667 1611 1611
intro 9126
intro 9127
mp 8669 1611 9128
intro 9129
dne 9130
mp 8667 9125 9131
intro 9132
mp 249 1611 1611
intro 9134
intro 9135
mp 8669 1611 9136
intro 9137
dne 9138
mp 249 9133 9139
intro 9140
mp 8670 9141 1611
mp 8702 1611 9142
intro 9143
gen 9144
mp 8672 8689 9145
intro 9146
dne 9147
gen 9148
gen 9149
gen 9150
gen 9151
mp 736 8655 9152
intro 9153
= 174 132
imp 9155 89
all 9156
imp 9157 89
imp 719 8843
imp 9158 9159
all 9160
all 9161
imp 9162 89
all 9163
imp 9164 89
imp 284 9165
all 9166
= 25 17
imp 9168 89
all 9169
imp 9170 89
spec 9166 5 1611
spec 97 5 1611
mp 9171 9172 9173
intro 9174
= 174 581
imp 9176 89
all 9177
imp 9178 89
imp 9179 9159
all 9180
all 9181
imp 9182 89
all 9183
imp 9184 89
imp 443 9185
imp 9166 9186
all 9187
imp 757 671
all 9189
all 9190
imp 9191 89
all 9192
imp 9193 89
imp 8625 9194
ind 9166
= 0 338
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
imp 327 9201
imp 9202 89
imp 7414 9203
imp 757 9204
all 9205
all 9206
spec 9192 0 1611
mp 9207 9208 8643
intro 9209
intro 9210
mp 9195 9196 9211
mp 284 1611 1611
= 174 583
imp 9214 89
all 9215
imp 9216 89
imp 809 555
imp 9217 9218
all 9219
all 9220
imp 9221 89
all 9222
imp 9223 89
imp 7694 89
all 9225
imp 719 89
all 9227
imp 9228 89
= 800 338
imp 9230 89
all 9231
imp 9232 89
imp 9233 89
imp 327 9234
imp 9235 89
imp 9236 89
all 9237
imp 9238 89
all 9239
spec 355 384 1611
spec 9240 132 9241
spec 9229 5 9242
imp 7760 8921
imp 870 9244
all 9245
all 9246
imp 9247 89
all 9248
imp 9249 89
* 581 384
s 9251
= 174 9252
imp 9253 89
all 9254
imp 9255 89
* 1 9252
+ 9257 17
= 5 9258
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
imp 9256 9263
imp 9264 89
imp 9038 8921
imp 703 9266
all 9267
all 9268
imp 9269 89
imp 9265 9270
imp 9271 89
imp 9272 89
all 9273
= 236 384
imp 9275 89
all 9276
imp 9277 89
imp 8712 2547
imp 249 9279
all 9280
* 583 532
s 9282
= 174 9283
imp 9284 89
all 9285
imp 9286 89
* 1 9283
+ 9288 17
= 5 9289
imp 9290 89
all 9291
imp 9292 89
imp 9293 89
imp 9287 9294
imp 9295 89
= 532 802
imp 9297 89
all 9298
imp 9299 89
imp 9300 89
imp 799 9301
imp 9302 89
= 117 802
imp 9304 89
all 9305
imp 9306 89
imp 9307 89
imp 799 9308
imp 9309 89
imp 9303 9310
imp 1001 9311
all 9312
all 9313
imp 9314 89
imp 9296 9315
imp 9316 89
imp 9317 89
all 9318
imp 9319 89
imp 8712 9320
imp 9281 9321
imp 9278 9322
= 236 532
imp 9324 89
all 9325
imp 9326 89
= 59 539
imp 9328 89
all 9329
imp 9330 89
imp 284 9331
imp 249 9332
all 9333
= 5 8275
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
imp 8274 9339
imp 9340 89
= 539 7753
imp 9342 89
all 9343
imp 9344 89
imp 9345 89
imp 7751 9346
imp 9347 89
= 117 7753
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
imp 7751 9353
imp 9354 89
imp 9348 9355
imp 531 9356
all 9357
all 9358
imp 9359 89
imp 9341 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
imp 8859 9365
imp 9334 9366
imp 9327 9367
all 9368
= 710 541
imp 9370 89
all 9371
imp 9372 89
imp 9373 89
imp 538 9374
imp 9375 89
imp 9376 555
imp 531 9377
all 9378
all 9379
imp 9380 89
imp 527 9381
imp 9382 89
imp 9383 89
all 9384
imp 9385 89
imp 284 9386
imp 520 9387
imp 513 9388
all 9389
all 9390
spec 571 5 1611
spec 9391 117 9392
spec 9369 17 9393
spec 9323 1 9394
mp 379 9395 1611
= 8 539
imp 9397 89
all 9398
imp 9399 89
imp 9400 2547
imp 249 9401
spec 9402 1 1611
mp 249 9403 1611
= 133 532
imp 9405 89
all 9406
imp 9407 89
= 25 384
imp 9409 89
all 9410
imp 9411 89
imp 2033 113
imp 9412 9413
spec 130 1 1611
spec 129 117 9415
spec 9414 384 9416
mp 383 9417 1611
mp 9408 9418 1611
mp 8859 9404 9419
intro 9420
intro 9421
gen 9422
mp 391 9396 9423
= 1702 132
imp 9425 89
all 9426
imp 9427 89
imp 6806 113
imp 7900 9429
spec 129 532 9415
spec 9430 117 9431
* 581 539
s 9433
= 7 9434
imp 9435 89
all 9436
imp 9437 89
* 1 9434
+ 9439 5
= 710 9440
imp 9441 89
all 9442
imp 9443 89
imp 9444 89
imp 9438 9445
imp 9446 89
= 8 710
imp 9448 89
all 9449
imp 9450 89
imp 9447 9451
= 8 800
imp 9453 89
all 9454
imp 9455 89
imp 809 9456
all 9457
= 8 1239
imp 9459 89
all 9460
imp 9461 89
imp 8263 9462
all 9463
all 9464
spec 576 532 1611
spec 9465 384 9466
spec 9458 17 9467
spec 9452 1 9468
mp 7694 9469 1611
mp 9400 9432 9470
mp 9428 9471 1611
mp 383 9424 9472
imp 7783 9310
imp 1902 9474
all 9475
all 9476
imp 9477 89
all 9478
imp 9479 89
spec 9478 1 1611
= 5 384
imp 9482 89
= 685 539
imp 9484 89
all 9485
imp 9486 89
= 532 8376
imp 9488 89
all 9489
imp 9490 89
imp 9491 89
imp 8375 9492
imp 9493 89
= 132 8376
imp 9495 89
all 9496
imp 9497 89
imp 9498 89
imp 8375 9499
imp 9500 89
imp 9494 9501
imp 9487 9502
= 384 7753
imp 9504 89
all 9505
imp 9506 89
imp 9507 89
imp 7751 9508
imp 9509 89
imp 9348 9510
imp 1170 9511
all 9512
spec 9513 5 1611
spec 9503 1 9514
mp 703 9515 1611
* 303 1239
s 9517
= 7 9518
imp 9519 89
all 9520
imp 9521 89
* 1 9518
+ 9523 5
= 1629 9524
imp 9525 89
all 9526
imp 9527 89
imp 9528 89
imp 9522 9529
imp 9530 89
imp 9531 9494
imp 9487 9532
imp 7807 9348
imp 1170 9534
all 9535
spec 9536 5 1611
spec 9533 1 9537
mp 703 9538 1611
mp 7760 9539 1611
mp 9038 9516 9540
intro 9541
= 25 532
imp 9543 89
all 9544
imp 9545 89
spec 7903 384 7904
spec 3708 384 3709
mp 870 9548 1611
mp 9546 9547 9549
mp 9483 9550 1611
mp 703 9542 9551
mp 8921 1611 9552
intro 9553
* 6 710
s 9555
= 174 9556
imp 9557 89
all 9558
imp 9559 89
* 1 9556
+ 9561 17
= 132 9562
imp 9563 89
all 9564
imp 9565 89
imp 9566 89
imp 9560 9567
imp 9568 89
subst 4534 5 384 1611 4536
* 866 800
s 9571
= 7 9572
imp 9573 89
all 9574
imp 9575 89
* 1 9572
+ 9577 5
= 1239 9578
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
imp 9576 9583
imp 9584 89
* 1286 710
s 9586
= 7 9587
imp 9588 89
all 9589
imp 9590 89
* 1 9587
+ 9592 5
= 132 9593
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
imp 9591 9598
imp 9599 89
= 582 9572
imp 9601 89
all 9602
imp 9603 89
+ 9577 132
= 1239 9605
imp 9606 89
all 9607
imp 9608 89
imp 9609 89
imp 9604 9610
imp 9611 89
* 1286 1239
s 9613
= 4029 9614
imp 9615 89
all 9616
imp 9617 89
* 1 9614
+ 9619 384
= 1629 9620
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
imp 9618 9625
imp 9626 89
= 7 9614
imp 9628 89
all 9629
imp 9630 89
+ 9619 5
= 1629 9632
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
imp 9631 9637
imp 9638 89
imp 9639 6493
imp 9627 9640
* 2464 1629
s 9642
= 174 9643
imp 9644 89
all 9645
imp 9646 89
* 1 9643
+ 9648 17
= 1708 9649
imp 9650 89
all 9651
imp 9652 89
imp 9653 89
imp 9647 9654
imp 9655 89
= 7 9643
imp 9657 89
all 9658
imp 9659 89
+ 9648 5
= 1708 9661
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
imp 9660 9666
imp 9667 89
imp 9668 109
imp 9656 9669
all 9670
* 303 1708
s 9672
= 174 9673
imp 9674 89
all 9675
imp 9676 89
* 1 9673
+ 9678 17
= 2095 9679
imp 9680 89
all 9681
imp 9682 89
imp 9683 89
imp 9677 9684
imp 9685 89
= 7 9673
imp 9687 89
all 9688
imp 9689 89
+ 9678 5
= 2095 9691
imp 9692 89
all 9693
imp 9694 89
imp 9695 89
imp 9690 9696
imp 9697 89
imp 9698 109
imp 9686 9699
all 9700
all 9701
= 2622 482
imp 9703 89
all 9704
imp 9705 89
imp 9706 89
imp 480 9707
imp 9708 89
= 2622 637
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
imp 636 9714
imp 9715 89
imp 9716 109
imp 9709 9717
all 9718
all 9719
all 9720
spec 650 800 1611
spec 9721 710 9722
spec 9702 384 9723
spec 9671 117 9724
spec 9641 1 9725
mp 9612 9726 1611
mp 9585 9727 1611
subst 9600 117 1 9728 1611
intro 9729
* 6 1239
s 9731
= 174 9732
imp 9733 89
all 9734
imp 9735 89
* 1 9732
+ 9737 17
= 1629 9738
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
imp 9736 9743
imp 9744 89
= 1 532
refl 384
law 9747
subst 9746 384 5 9570 9748
subst 9745 5 384 9749 1611
mp 9585 9730 9750
subst 9569 384 5 9570 9751
mp 8921 1611 9752
intro 9753
mp 9483 9554 9754
intro 9755
dne 9756
intro 9757
intro 9758
gen 9759
gen 9760
mp 9247 9481 9761
intro 9762
intro 9763
mp 9269 1611 1611
intro 9765
intro 9766
mp 9271 1611 9767
intro 9768
dne 9769
mp 9269 9764 9770
intro 9771
mp 9265 1611 1611
intro 9773
intro 9774
mp 9271 1611 9775
intro 9776
dne 9777
mp 9265 9772 9778
intro 9779
mp 9272 9780 1611
mp 9480 1611 9781
intro 9782
gen 9783
mp 9274 9473 9784
intro 9785
dne 9786
mp 9250 1611 9787
intro 9788
gen 9789
mp 9226 9243 9790
intro 9791
dne 9792
mp 9224 1611 9793
intro 9794
gen 9795
mp 9164 9213 9796
intro 9797
dne 9798
intro 9799
= 25 173
imp 9801 89
all 9802
imp 9803 89
imp 191 113
imp 9804 9805
spec 129 198 9415
spec 9806 17 9807
spec 107 1 1611
mp 107 9808 9809
mp 443 9810 1611
mp 284 9800 9811
intro 9812
intro 9813
gen 9814
mp 9188 9212 9815
mp 9167 9175 9816
intro 9817
intro 9818
intro 9819
gen 9820
gen 9821
gen 9822
gen 9823
mp 684 9154 9824
intro 9825
+ 490 5
= 9827 384
imp 9828 89
all 9829
imp 9830 89
imp 9831 89
imp 636 9832
imp 9833 89
+ 490 17
= 9835 384
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
imp 480 9840
imp 9841 89
= 685 9252
imp 9843 89
all 9844
imp 9845 89
* 9252 1
+ 9847 117
= 9848 532
imp 9849 89
all 9850
imp 9851 89
imp 9852 89
imp 9846 9853
imp 9854 89
= 7 9252
imp 9856 89
all 9857
imp 9858 89
+ 9847 5
= 9860 532
imp 9861 89
all 9862
imp 9863 89
imp 9864 89
imp 9859 9865
imp 9866 89
imp 9867 2405
imp 9855 9868
* 9283 1
+ 9870 17
= 9871 539
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
imp 9287 9876
imp 9877 89
= 7 9283
imp 9879 89
all 9880
imp 9881 89
+ 9870 5
= 9883 539
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
imp 9882 9888
imp 9889 89
imp 9890 109
imp 9878 9891
all 9892
= 607 710
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
imp 606 9898
imp 9899 89
= 309 710
imp 9901 89
all 9902
imp 9903 89
imp 9904 89
imp 307 9905
imp 9906 89
imp 9907 109
imp 9900 9908
all 9909
all 9910
spec 626 132 1611
spec 9911 322 9912
spec 9893 5 9913
spec 9869 1 9914
+ 9257 5
= 532 9916
imp 9917 89
all 9918
imp 9919 89
imp 9920 89
imp 9859 9921
imp 9922 89
imp 9923 9867
* 534 1
+ 9925 5
= 9926 539
imp 9927 89
all 9928
imp 9929 89
imp 9930 89
imp 538 9931
imp 9932 89
imp 548 9933
all 9934
= 710 338
imp 9936 89
all 9937
imp 9938 89
imp 9939 89
imp 327 9940
imp 9941 89
= 329 710
imp 9943 89
all 9944
imp 9945 89
imp 9946 89
imp 327 9947
imp 9948 89
imp 9942 9949
all 9950
all 9951
spec 631 132 1611
spec 9952 117 9953
spec 9935 17 9954
spec 9924 5 9955
mp 489 9956 1611
mp 9842 9915 9957
spec 9924 1 9955
mp 644 9959 1611
mp 9834 9958 9960
intro 9961
intro 9962
gen 9963
gen 9964
gen 9965
gen 9966
gen 9967
mp 651 9826 9968
intro 9969
mp 327 1611 1611
intro 9971
intro 9972
mp 344 1611 9973
intro 9974
dne 9975
mp 327 1611 9976
mp 342 1611 1611
intro 9978
intro 9979
mp 344 1611 9980
intro 9981
dne 9982
spec 9837 1 1611
* 448 5
+ 9985 17
= 9986 1
subst 2164 132 338 1611 2166
= 9986 42
= 490 481
spec 66 323 1611
spec 9990 1 9991
refl 329
law 9993
subst 9989 328 337 9992 9994
subst 9987 338 132 9988 9995
mp 330 9984 9996
intro 9997
mp 9839 1611 9998
intro 9999
gen 10000
mp 341 9983 10001
intro 10002
dne 10003
mp 333 9977 10004
intro 10005
intro 10006
gen 10007
gen 10008
gen 10009
gen 10010
mp 632 9970 10011
intro 10012
imp 593 89
all 10014
+ 588 17
= 589 10016
= 3988 6014
= 132 117
imp 10018 10019
= 5993 13
= 384 5
imp 10021 10022
all 10023
spec 46 117 1611
spec 10024 17 10025
spec 10020 588 10026
+ 6615 132
= 10028 1
= 532 1
* 583 1
+ 10031 117
+ 6615 117
= 10032 10033
imp 284 2405
imp 126 10035
spec 219 5 1611
spec 10036 1 10037
= 685 583
imp 10039 89
all 10040
imp 10041 89
= 582 866
imp 10043 89
all 10044
imp 10045 89
+ 1021 117
= 10047 532
+ 10031 132
= 10049 532
imp 10050 209
imp 10048 10051
imp 10046 10052
= 4029 1286
imp 10054 89
all 10055
imp 10056 89
+ 1174 132
= 10058 539
* 866 1
+ 10060 384
= 10061 539
imp 10062 209
imp 10059 10063
imp 10057 10064
all 10065
= 4040 2464
imp 10067 89
all 10068
imp 10069 89
+ 1287 384
= 10071 710
* 1286 1
+ 10073 17
= 10074 710
imp 10075 209
imp 10072 10076
imp 10070 10077
all 10078
all 10079
= 582 2516
imp 10081 89
all 10082
imp 10083 89
+ 2465 117
= 10085 800
* 2464 1
+ 10087 17
= 10088 800
imp 10089 209
imp 10086 10090
imp 10084 10091
all 10092
all 10093
all 10094
= 589 1239
= 592 1239
imp 10097 209
imp 10096 10098
imp 587 10099
all 10100
all 10101
all 10102
all 10103
spec 601 384 1611
spec 10104 132 10105
spec 10095 17 10106
spec 10080 117 10107
spec 10066 1 10108
spec 10053 5 10109
mp 10042 10110 1611
mp 593 10111 1611
mp 590 10112 1611
mp 113 10038 10113
= 4029 866
imp 10115 89
all 10116
imp 10117 89
= 10028 532
= 10032 532
imp 10120 284
imp 10119 10121
imp 10118 10122
= 4040 1286
imp 10124 89
all 10125
imp 10126 89
+ 1174 384
= 10128 539
+ 10060 132
= 10130 539
imp 10131 209
imp 10129 10132
imp 10127 10133
all 10134
= 4054 2464
imp 10136 89
all 10137
imp 10138 89
+ 1287 532
= 10140 710
imp 10141 10076
imp 10139 10142
all 10143
all 10144
spec 10095 117 10106
spec 10145 17 10146
spec 10135 5 10147
spec 10123 1 10148
mp 587 10149 1611
mp 590 10150 1611
mp 593 10151 1611
mp 209 10114 10152
subst 4534 5 1 10153 4536
subst 2215 1 5 10154 2264
refl 10016
law 10156
subst 10034 5 1 10155 10157
= 1 10047
refl 592
law 10160
subst 10159 592 384 1611 10161
subst 10030 592 10016 10158 10162
subst 10029 384 10016 10163 1611
mp 10017 10027 10164
mp 6492 1611 10165
intro 10166
gen 10167
mp 10015 1611 10168
intro 10169
dne 10170
mp 37 1611 10171
intro 10172
gen 10173
mp 610 1611 10174
intro 10175
dne 10176
intro 10177
mp 618 1611 1611
intro 10179
intro 10180
mp 620 1611 10181
intro 10182
dne 10183
mp 618 10178 10184
intro 10185
mp 307 1611 1611
intro 10187
intro 10188
mp 620 1611 10189
intro 10190
dne 10191
mp 307 10186 10192
intro 10193
mp 621 10194 1611
intro 10195
mp 611 1611 1611
intro 10197
intro 10198
mp 613 1611 10199
intro 10200
dne 10201
mp 611 10196 10202
intro 10203
mp 606 1611 1611
intro 10205
intro 10206
mp 613 1611 10207
intro 10208
dne 10209
mp 606 10204 10210
intro 10211
mp 614 10212 1611
intro 10213
intro 10214
gen 10215
gen 10216
gen 10217
gen 10218
mp 627 10013 10219
intro 10220
s 10028
+ 10222 1
= 10223 10028
imp 10224 89
all 10225
imp 10226 89
spec 186 589 1611
+ 10047 1
= 10229 10028
imp 10230 89
all 10231
imp 10232 89
= 10223 10047
imp 10234 89
all 10235
imp 10236 89
+ 6977 384
s 10238
+ 10239 1
+ 4045 132
= 10240 10241
imp 10242 89
all 10243
imp 10244 89
+ 10241 1
= 10246 5
imp 10247 89
all 10248
imp 10249 89
= 10240 5
imp 10251 89
all 10252
imp 10253 89
imp 10250 10254
imp 10245 10255
* 1286 132
+ 10257 532
s 10258
+ 10259 1
= 10260 17
imp 10261 89
all 10262
imp 10263 89
= 10260 5
imp 10265 89
all 10266
imp 10267 89
imp 113 10268
imp 10264 10269
all 10270
s 589
spec 130 10272 1611
spec 10271 592 10273
spec 10256 589 10274
+ 6615 583
+ 10276 1
= 10277 10047
imp 10278 89
all 10279
imp 10280 89
= 10223 10276
imp 10282 89
all 10283
imp 10284 89
+ 6977 866
= 10240 10286
imp 10287 89
all 10288
imp 10289 89
+ 10286 1
= 10291 5
imp 10292 89
all 10293
imp 10294 89
imp 10295 10254
imp 10290 10296
+ 588 581
spec 10271 10298 10273
spec 10297 592 10299
+ 6615 581
+ 10301 1
= 10302 10276
imp 10303 89
all 10304
imp 10305 89
= 10223 10301
imp 10307 89
all 10308
imp 10309 89
+ 6977 583
= 10240 10311
imp 10312 89
all 10313
imp 10314 89
+ 10311 1
= 10316 5
imp 10317 89
all 10318
imp 10319 89
imp 10320 10254
imp 10315 10321
+ 588 303
spec 10271 10323 10273
spec 10322 10298 10324
= 10272 10323
= 10222 1
imp 10327 10254
spec 115 10272 1611
spec 10328 10323 10329
= 1 10301
addS 588 117
law 10332
refl 10323
law 10334
subst 10331 10323 10272 10333 10335
mp 10326 10330 10336
mp 10310 10325 10337
+ 6615 1
= 10339 6615
imp 10340 89
all 10341
imp 10342 89
+ 6977 1
= 10344 6977
imp 10345 89
all 10346
imp 10347 89
= 4029 5
imp 10349 89
all 10350
imp 10351 89
+ 6977 5
= 10316 10353
imp 10354 89
all 10355
imp 10356 89
imp 10352 10357
imp 10348 10358
+ 10257 1
= 10360 10257
imp 10361 89
all 10362
imp 10363 89
+ 10257 17
+ 10365 1
+ 10257 5
= 10366 10367
imp 10368 89
all 10369
imp 10370 89
imp 113 10371
imp 10364 10372
all 10373
+ 8076 1
= 10375 117
imp 10376 89
all 10377
imp 10378 89
+ 8076 17
+ 10380 1
= 10381 140
imp 10382 89
all 10383
imp 10384 89
imp 113 10385
imp 10379 10386
all 10387
all 10388
spec 149 588 1611
spec 10389 588 10390
spec 10374 303 10391
spec 10359 581 10392
spec 97 588 1611
mp 10343 10393 10394
mp 587 10395 1611
mp 10306 10338 10396
mp 10285 10300 10397
+ 1021 1
= 10399 10047
imp 10400 89
all 10401
imp 10402 89
= 10277 1021
imp 10404 89
all 10405
imp 10406 89
= 10291 4045
imp 10408 89
all 10409
imp 10410 89
= 4046 5
imp 10412 89
all 10413
imp 10414 89
imp 10415 10295
imp 10411 10416
+ 10257 1286
+ 10418 1
= 10419 17
imp 10420 89
all 10421
imp 10422 89
= 10419 5
imp 10424 89
all 10425
imp 10426 89
imp 113 10427
imp 10423 10428
all 10429
spec 130 10298 1611
spec 10430 591 10431
spec 10417 592 10432
* 583 173
+ 10434 1
= 10435 1021
imp 10436 89
all 10437
imp 10438 89
= 10277 10434
imp 10440 89
all 10441
imp 10442 89
* 866 303
= 10291 10444
imp 10445 89
all 10446
imp 10447 89
+ 10444 1
= 10449 5
imp 10450 89
all 10451
imp 10452 89
imp 10453 10295
imp 10448 10454
* 581 6
spec 10430 10456 10431
spec 10455 591 10457
= 10298 10456
= 10276 1
imp 10460 10295
spec 115 10298 1611
spec 10461 10456 10462
= 1 10434
mulS 581 5
law 10465
refl 10456
law 10467
subst 10464 10456 10298 10466 10468
mp 10459 10463 10469
mp 10443 10458 10470
= 10449 1174
imp 10472 89
all 10473
imp 10474 89
imp 2811 10475
imp 6976 10476
= 4054 1286
imp 10478 89
all 10479
imp 10480 89
= 4060 1287
imp 10482 89
all 10483
imp 10484 89
imp 113 10485
imp 10481 10486
all 10487
= 7975 117
imp 10489 89
all 10490
imp 10491 89
* 2464 17
+ 10493 1
= 10494 153
imp 10495 89
all 10496
imp 10497 89
imp 113 10498
imp 10492 10499
all 10500
all 10501
spec 162 581 1611
spec 10502 581 10503
spec 10488 6 10504
spec 10477 1 10505
mp 6972 10506 7010
mp 191 10507 1611
mp 10439 10471 10508
mp 10407 10433 10509
= 592 592
spec 10401 17 1611
mp 10511 10512 10161
intro 10513
mp 10403 10510 10514
mp 10281 10398 10515
mp 10237 10275 10516
= 592 589
= 10047 1
imp 10519 10250
spec 115 592 1611
spec 10520 589 10521
= 1 10028
refl 589
law 10524
subst 10523 589 384 1611 10525
subst 10519 384 589 10526 1611
mp 10518 10522 10527
mp 10233 10517 10528
mp 10227 10228 10529
intro 10530
imp 209 89
spec 579 1 1611
spec 578 5 10533
mp 10532 10534 1611
mp 191 10531 10535
intro 10536
dne 10537
intro 10538
intro 10539
intro 10540
gen 10541
gen 10542
gen 10543
gen 10544
gen 10545
gen 10546
mp 602 10221 10547
intro 10548
imp 2215 89
spec 215 1 1611
spec 214 5 10551
imp 292 284
spec 211 5 1611
spec 10553 1 10554
mp 205 10555 1611
mp 209 10552 10556
imp 2405 126
spec 115 5 1611
spec 10558 1 10559
subst 2215 1 5 1611 2264
mp 109 10560 10561
mp 113 1611 10562
intro 10563
mp 10550 10557 10564
intro 10565
gen 10566
gen 10567
mp 580 10549 10568
intro 10569
+ 5 337
= 10571 132
spec 9410 337 1611
* 5 448
+ 17 10574
= 10575 1
= 25 42
spec 15 5 1611
spec 10577 337 10578
subst 10576 338 132 9988 10579
mp 10572 10573 10580
intro 10581
mp 9412 1611 10582
intro 10583
gen 10584
mp 341 9983 10585
intro 10586
dne 10587
intro 10588
gen 10589
gen 10590
gen 10591
gen 10592
mp 577 10570 10593
intro 10594
* 6 384
s 10596
* 10597 1
* 9252 17
s 10599
= 10598 10600
imp 10601 89
all 10602
imp 10603 89
imp 3696 10604
all 10605
imp 10606 89
all 10607
imp 209 388
imp 249 10609
all 10610
* 6 532
s 10612
* 10613 1
* 7681 17
s 10615
= 10614 10616
imp 10617 89
all 10618
imp 10619 89
imp 443 10620
all 10621
imp 10622 89
all 10623
imp 10624 89
imp 10611 10625
imp 379 10626
spec 462 17 1611
spec 10627 5 10628
mp 513 10629 1611
mp 520 10630 1611
+ 9257 117
= 5 10632
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
imp 9846 10637
imp 10638 89
imp 719 8921
imp 703 10640
all 10641
all 10642
imp 10643 89
imp 10639 10644
imp 10645 89
imp 10646 89
all 10647
imp 10648 89
s 9985
* 447 384
+ 10651 17
* 10650 10652
+ 384 10653
= 10654 482
imp 10655 89
all 10656
imp 10657 89
imp 10658 89
imp 480 10659
imp 10660 89
* 9283 117
s 10662
* 9282 539
+ 10664 132
* 10663 10665
+ 539 10666
= 10667 541
imp 10668 89
all 10669
imp 10670 89
imp 10671 89
imp 538 10672
imp 10673 89
imp 548 10674
imp 531 10675
all 10676
all 10677
imp 10678 89
imp 10661 10679
imp 10680 89
s 328
* 322 132
+ 10683 5
* 10682 10684
+ 132 10685
spec 10647 10686 1611
= 25 447
imp 10688 89
all 10689
imp 10690 89
imp 126 3707
spec 180 5 1611
spec 10692 322 10693
= 133 447
imp 10695 89
all 10696
imp 10697 89
= 25 132
imp 10699 89
all 10700
imp 10701 89
= 118 384
imp 10703 89
all 10704
imp 10705 89
imp 2033 126
imp 10706 10707
imp 113 655
imp 1319 10709
all 10710
spec 130 5 1611
spec 10711 117 10712
spec 10708 322 10713
mp 10702 10714 1611
+ 7579 1
= 10716 447
imp 10717 89
all 10718
imp 10719 89
= 133 7579
imp 10721 89
all 10722
imp 10723 89
* 51 384
= 1334 10725
imp 10726 89
all 10727
imp 10728 89
+ 10725 1
= 10730 5
imp 10731 89
all 10732
imp 10733 89
imp 10734 2033
imp 10729 10735
imp 113 8719
imp 2553 10737
all 10738
spec 130 117 1611
spec 10739 3032 10740
spec 10736 322 10741
= 117 3032
imp 6493 2033
spec 115 117 1611
spec 10744 3032 10745
= 1 7579
spec 56 117 1611
refl 3032
law 10749
subst 10747 3032 117 10748 10750
mp 10743 10746 10751
mp 10724 10742 10752
= 133 132
imp 10754 89
all 10755
imp 10756 89
= 236 303
imp 10758 89
all 10759
imp 10760 89
= 236 581
imp 10762 89
all 10763
imp 10764 89
= 10730 588
imp 10766 89
all 10767
imp 10768 89
imp 2033 10769
imp 10765 10770
= 236 583
imp 10772 89
all 10773
imp 10774 89
+ 2954 1
= 10776 1021
imp 10777 89
all 10778
imp 10779 89
imp 113 10780
imp 10775 10781
all 10782
= 10776 153
imp 10784 89
all 10785
imp 10786 89
imp 113 10787
imp 513 10788
all 10789
all 10790
spec 162 51 1611
spec 10791 173 10792
spec 10783 117 10793
spec 10771 117 10794
spec 240 17 1611
mp 10761 10795 10796
spec 97 117 1611
mp 10757 10797 10798
mp 10720 10753 10799
mp 10698 10715 10800
mp 10691 10694 10801
mp 480 1611 10802
* 1 10684
+ 10804 132
* 10805 323
+ 10806 5
= 10686 10807
spec 10656 10805 1611
s 490
* 10810 10652
+ 384 10811
* 1 10652
+ 10813 384
* 10814 448
+ 10815 17
= 10812 10816
s 9847
* 9251 532
+ 10819 5
* 10818 10820
+ 532 10821
* 1 10820
+ 10823 532
* 10824 9252
+ 10825 5
= 10822 10826
all 10827
s 9870
* 9282 17
+ 10830 5
* 10829 10831
+ 17 10832
* 1 10831
+ 10834 17
* 10835 9283
+ 10836 5
= 10833 10837
all 10838
all 10839
spec 475 322 1611
spec 10840 132 10841
spec 10828 5 10842
spec 10817 1 10843
mp 10808 10809 10844
intro 10845
mp 10658 10803 10846
intro 10847
mp 10661 1611 10848
= 9925 10666
imp 10850 89
all 10851
imp 10852 89
* 8238 1
= 10854 5
imp 10855 89
all 10856
imp 10857 89
+ 710 5
= 10859 8275
imp 10860 89
all 10861
imp 10862 89
imp 10863 89
imp 8274 10864
imp 10865 89
imp 10858 10866
imp 8282 10867
+ 10819 117
* 10600 10869
= 174 8284
imp 10871 89
all 10872
imp 10873 89
+ 8289 17
= 800 10875
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
imp 10874 10880
imp 10881 89
* 8284 1
= 10883 5
imp 10884 89
all 10885
imp 10886 89
+ 800 5
= 10888 10875
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
imp 10874 10893
imp 10894 89
imp 10887 10895
imp 10882 10896
all 10897
= 174 9046
imp 10899 89
all 10900
imp 10901 89
+ 9051 17
= 1239 10903
imp 10904 89
all 10905
imp 10906 89
imp 10907 89
imp 10902 10908
imp 10909 89
* 9046 1
= 10911 5
imp 10912 89
all 10913
imp 10914 89
+ 1239 5
= 10916 10903
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
imp 10902 10921
imp 10922 89
imp 10915 10923
imp 10910 10924
all 10925
all 10926
= 1629 482
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
imp 480 10932
imp 10933 89
+ 1629 5
= 10935 482
imp 10936 89
all 10937
imp 10938 89
imp 10939 89
imp 480 10940
imp 10941 89
imp 494 10942
imp 10934 10943
all 10944
all 10945
all 10946
spec 508 532 1611
spec 10947 384 10948
spec 10927 5 10949
spec 10898 1 10950
spec 10868 10870 10951
mp 548 10952 1611
= 9925 10663
imp 10954 89
all 10955
imp 10956 89
* 866 539
s 10958
* 10959 132
s 10960
= 10854 10961
imp 10962 89
all 10963
imp 10964 89
* 10961 5
= 10854 10966
imp 10967 89
all 10968
imp 10969 89
imp 10965 10970
= 10883 17
imp 10972 89
all 10973
imp 10974 89
= 10883 69
imp 10976 89
all 10977
imp 10978 89
imp 10975 10979
all 10980
spec 269 10597 1611
spec 10981 10600 10982
spec 10971 10869 10983
= 7 532
imp 10985 89
all 10986
imp 10987 89
* 6 539
s 10989
* 10990 1
= 10991 10961
imp 10992 89
all 10993
imp 10994 89
imp 10988 10995
spec 10996 5 1611
mp 531 10997 1611
mp 10957 10984 10998
mp 10853 10953 10999
intro 11000
intro 11001
gen 11002
gen 11003
mp 10678 10849 11004
intro 11005
mp 10681 10687 11006
intro 11007
mp 10649 1611 11008
intro 11009
gen 11010
mp 10608 10631 11011
intro 11012
dne 11013
intro 11014
intro 11015
intro 11016
gen 11017
gen 11018
gen 11019
gen 11020
mp 572 10595 11021
intro 11022
mp 480 1611 1611
intro 11024
intro 11025
mp 488 1611 11026
intro 11027
dne 11028
mp 480 1611 11029
mp 486 1611 1611
intro 11031
intro 11032
mp 488 1611 11033
intro 11034
dne 11035
+ 532 17
= 11037 10632
imp 11038 89
all 11039
imp 11040 89
= 9847 17
imp 11042 89
all 11043
+ 539 117
+ 9288 132
= 11045 11046
imp 11047 89
all 11048
imp 11049 89
* 8 9252
+ 11051 117
= 11037 11052
spec 11048 8 1611
* 18 9283
+ 11055 132
= 6014 11056
* 5 9252
+ 11058 117
= 1 539
refl 532
law 11061
subst 11060 532 11059 1611 11062
* 17 9283
+ 11064 132
+ 11065 1
= 11066 11056
* 9283 5
= 1 11068
refl 9847
law 11070
subst 11069 9847 17 1611 11071
subst 2205 17 9847 11072 2207
+ 11065 11068
= 11074 1
* 1 5114
* 5 5114
+ 758 117
+ 11077 11078
+ 5 11079
+ 5105 11080
+ 11076 11081
+ 1 11082
= 1 11056
= 11056 1
+ 11077 758
+ 5 11086
+ 5105 11087
+ 11076 11088
+ 1 11089
+ 11090 117
* 384 532
* 5 11092
* 17 11092
+ 11094 6494
+ 17 11095
+ 927 11096
+ 11093 11097
+ 5 11098
+ 11099 132
= 11100 1
+ 11089 117
+ 1 11102
+ 11098 132
+ 5 11104
= 11105 8
= 11104 1
+ 11088 117
+ 11076 11108
+ 11097 132
+ 11093 11110
+ 11093 1
= 11111 11112
= 11110 1
+ 11087 117
+ 5105 11115
+ 11096 132
+ 927 11117
+ 927 1
= 11118 11119
= 11117 1
+ 11086 117
+ 5 11122
+ 11095 132
+ 17 11124
= 11125 25
+ 11095 1
+ 6494 1
+ 11094 11128
= 11127 11129
* 532 539
* 117 11131
+ 11132 5
+ 11133 1
+ 11132 8
= 11134 11135
all 11136
spec 23 11077 1611
spec 11137 758 11138
spec 11130 117 11139
refl 11123
law 11141
subst 11126 11122 11079 11140 11142
+ 11096 1
+ 17 11127
= 11144 11145
+ 117 8
= 164 11147
all 11148
spec 23 5 1611
spec 11149 11086 11150
spec 11146 117 11151
subst 11121 11123 11080 11143 11152
refl 11116
law 11154
subst 11120 11115 11080 11153 11155
+ 11097 1
+ 927 11144
= 11157 11158
+ 4499 5
+ 11160 1
+ 4499 8
= 11161 11162
all 11163
spec 23 5105 1611
spec 11164 11087 11165
spec 11159 117 11166
subst 11114 11116 11081 11156 11167
refl 11109
law 11169
subst 11113 11108 11081 11168 11170
+ 11098 1
+ 11093 11157
= 11172 11173
* 17 11131
+ 11175 5
+ 11176 1
+ 11175 8
= 11177 11178
all 11179
spec 23 11076 1611
spec 11180 11088 11181
spec 11174 117 11182
subst 11107 11109 11082 11171 11183
refl 11103
law 11185
subst 11106 11102 11082 11184 11186
+ 11099 1
+ 5 11172
= 11188 11189
spec 23 1 1611
spec 22 11089 11191
spec 11190 117 11192
subst 11101 11103 11083 11187 11193
= 11056 3988
= 11055 1
+ 5114 384
+ 51 11197
* 13 11198
+ 5 17
+ 11092 532
+ 51 11201
* 11200 11202
= 11203 1
+ 11076 5105
+ 1 11205
+ 11206 11087
+ 11093 927
+ 5 11208
+ 11209 11096
= 11210 1
+ 11205 11087
+ 1 11212
+ 11208 11096
+ 5 11214
= 11215 8
+ 11208 1
+ 11093 11119
= 11217 11218
spec 11180 5105 11181
spec 11219 11087 11220
refl 11213
law 11222
subst 11216 11212 11089 11221 11223
+ 11209 1
+ 5 11217
= 11225 11226
spec 22 11205 11191
spec 11227 11087 11228
subst 11211 11213 11090 11224 11229
* 1 11198
* 5 11198
+ 11231 11232
* 5 11202
* 17 11202
+ 11234 11235
= 11236 1
+ 11206 11232
+ 11209 11235
= 11239 11225
= 11235 1
* 5 51
* 5 11197
+ 11242 11243
* 17 51
* 17 11201
+ 11245 11246
= 11247 1
+ 5 11243
+ 17 11246
= 11250 25
+ 11092 1
* 17 11252
+ 11094 70
= 11253 11254
* 117 8
+ 153 258
= 11256 11257
all 11258
spec 74 5 1611
spec 11259 5114 11260
spec 11255 384 11261
refl 11249
law 11263
subst 11251 11243 11086 11262 11264
+ 1 11246
= 11247 11266
refl 11244
law 11268
subst 11267 11242 5 5740 11269
subst 11248 11249 11087 11265 11270
* 17 236
+ 11245 70
= 11272 11273
spec 11259 51 11260
spec 11274 11197 11275
subst 11241 11244 11087 11271 11276
refl 11238
law 11278
subst 11240 11232 11087 11277 11279
+ 1 11235
= 11236 11281
= 11234 1
* 1 11197
+ 52 11284
* 5 11201
+ 11242 11286
= 11287 1
+ 1 11284
+ 5 11286
= 11290 8
* 5 11252
+ 11093 59
= 11292 11293
spec 74 1 1611
spec 73 5114 11295
spec 11294 384 11296
refl 11289
law 11298
subst 11291 11284 11205 11297 11299
+ 1 11286
= 11287 11301
spec 53 1 1611
refl 11285
law 11304
subst 11302 52 1 11303 11305
subst 11288 11289 11206 11300 11306
* 5 236
+ 11242 59
= 11308 11309
spec 73 51 11295
spec 11310 11197 11311
subst 11283 11285 11206 11307 11312
refl 11233
law 11314
subst 11282 11231 11206 11313 11315
subst 11237 11238 11207 11280 11316
* 11200 1
+ 59 70
= 11318 11319
spec 80 1 1611
spec 79 5 11321
spec 11320 11198 11322
subst 11204 11233 11207 11317 11323
subst 11204 11207 11090 11230 11324
* 13 9252
* 11200 9283
= 11327 11318
= 9283 1
+ 11197 51
+ 11201 51
= 11331 1
+ 51 384
+ 5114 11333
+ 11092 236
+ 51 11252
= 11335 11336
+ 11131 8
+ 11131 1
+ 5 11339
= 11338 11340
all 11341
spec 34 5114 1611
spec 11342 51 11343
spec 11337 384 11344
+ 5114 6053
+ 532 51
+ 11092 11347
= 11348 11252
+ 1 532
= 1623 11350
spec 15 384 1611
spec 11351 51 11352
refl 11346
law 11354
subst 11349 6053 11333 11353 11355
+ 11201 1
+ 11092 1623
= 11357 11358
+ 11131 5
+ 11360 1
= 11361 11338
all 11362
spec 23 5114 1611
spec 11363 384 11364
spec 11359 51 11365
subst 11332 11346 11334 11356 11366
subst 11332 11334 11198 11345 11367
s 11197
= 1 11331
+ 11197 0
s 11371
+ 11201 0
s 11373
= 11374 198
add0 11197
law 11376
refl 11372
law 11378
subst 11375 11371 11197 11377 11379
addS 11197 0
law 11381
subst 11332 11372 11369 11380 11382
refl 11330
law 11384
subst 11370 11330 11369 11383 11385
= 9283 198
= 9282 1
* 3954 384
* 11333 532
= 11390 1
+ 384 5114
spec 11351 5114 11352
+ 10725 5114
* 51 532
+ 11395 11092
+ 1 11092
= 11396 11397
spec 56 384 1611
refl 11394
law 11400
subst 11398 10725 384 11399 11401
* 11333 1
+ 55 1273
= 11403 11404
spec 3980 132 3981
spec 11405 384 11406
subst 11391 11394 11392 11402 11407
subst 11391 11392 11197 11393 11408
= 9282 3340
= 583 1
= 1 6053
= 6053 1
= 5668 198
add0 132
law 11415
refl 3998
law 11417
subst 11414 3997 132 11416 11418
addS 132 0
law 11420
subst 11413 3998 581 11419 11421
refl 3992
law 11423
subst 11412 3992 581 11422 11424
subst 11411 3992 3954 6056 11425
refl 9251
law 11427
subst 11410 581 3954 11426 11428
subst 11388 11389 11197 11409 11429
refl 9252
law 11431
subst 11387 9251 11197 11430 11432
subst 11329 11369 11330 11386 11433
subst 11329 11330 11198 11368 11434
refl 11326
law 11436
subst 11328 9252 11198 11435 11437
= 11055 9288
spec 10577 1 10578
refl 11051
law 11441
subst 11439 8 13 11440 11442
subst 11196 11326 11199 11438 11443
subst 11196 11199 11090 11325 11444
refl 11052
law 11446
subst 11195 11051 11090 11445 11447
subst 11085 11091 11083 11194 11448
subst 11084 11052 11083 11449 11447
+ 11080 11206
+ 6494 132
+ 11094 11452
+ 17 11453
+ 11454 11209
= 11455 1
+ 5105 11079
+ 11076 11457
+ 1 11458
+ 5 11459
+ 927 11453
+ 11093 11461
+ 5 11462
+ 17 11463
= 11464 1
+ 5 11458
+ 1 11466
+ 17 11462
+ 5 11468
= 11469 8
= 11468 1
+ 5 11457
+ 11076 11472
+ 17 11461
+ 11093 11474
= 11475 11112
+ 17 11119
+ 927 25
= 11477 11478
+ 5 118
= 11147 11480
all 11481
spec 34 5 1611
spec 11482 5105 11483
spec 11479 11079 11484
refl 11473
law 11486
subst 11476 11472 11081 11485 11487
+ 17 11112
+ 11093 25
= 11489 11490
spec 11482 11076 11483
spec 11491 11457 11492
subst 11471 11473 11082 11488 11493
refl 11467
law 11495
subst 11470 11466 11082 11494 11496
spec 11482 1 11483
spec 32 11458 11498
subst 11465 11467 11083 11497 11499
+ 11079 11206
+ 5 11501
+ 11453 11209
+ 17 11503
= 11504 25
= 11503 1
+ 5105 11078
+ 11076 11507
+ 1 11508
+ 11077 11509
+ 927 11452
+ 11093 11511
+ 5 11512
+ 11094 11513
= 11514 1
+ 11077 11508
+ 1 11516
+ 11094 11512
+ 5 11518
= 11519 8
= 11518 1
+ 11077 11507
+ 11076 11522
+ 11094 11511
+ 11093 11524
= 11525 11112
+ 11094 11119
+ 11094 1
+ 927 11528
= 11527 11529
+ 11132 1
+ 5 11531
= 11135 11532
all 11533
spec 34 11077 1611
spec 11534 5105 11535
spec 11530 11078 11536
refl 11523
law 11538
subst 11526 11522 11457 11537 11539
+ 11094 11112
+ 11093 11528
= 11541 11542
spec 11534 11076 11535
spec 11543 11507 11544
subst 11521 11523 11458 11540 11545
refl 11517
law 11547
subst 11520 11516 11458 11546 11548
+ 11094 8
+ 5 11528
= 11550 11551
spec 11534 1 11535
spec 11552 11508 11553
subst 11515 11517 11459 11549 11554
+ 11078 11206
+ 11077 11556
+ 11452 11209
+ 11094 11558
= 11559 11528
= 11558 1
+ 5105 117
+ 11076 11562
+ 1 11563
+ 758 11564
+ 927 132
+ 11093 11566
+ 5 11567
+ 6494 11568
= 11569 1
+ 758 11563
+ 1 11571
+ 6494 11567
+ 5 11573
= 11574 8
= 11573 1
+ 758 11562
+ 11076 11577
+ 6494 11566
+ 11093 11579
= 11580 11112
+ 6494 11119
+ 927 11128
= 11582 11583
+ 7301 8
+ 7301 1
+ 5 11586
= 11585 11587
all 11588
spec 34 758 1611
spec 11589 5105 11590
spec 11584 117 11591
refl 11578
law 11593
subst 11581 11577 11507 11592 11594
+ 6494 11112
+ 11093 11128
= 11596 11597
spec 11589 11076 11590
spec 11598 11562 11599
subst 11576 11578 11508 11595 11600
refl 11572
law 11602
subst 11575 11571 11508 11601 11603
+ 6494 8
+ 5 11128
= 11605 11606
spec 11589 1 11590
spec 11607 11563 11608
subst 11570 11572 11509 11604 11609
+ 117 11206
+ 758 11611
+ 132 11209
+ 6494 11613
= 11614 11128
= 11613 1
+ 117 11205
+ 1 11617
+ 132 11208
+ 5 11619
= 11620 8
= 11619 1
+ 117 5105
+ 11076 11623
+ 132 927
+ 11093 11625
= 11626 11112
spec 3989 5105 3990
refl 11624
law 11629
subst 11627 11623 11562 11628 11630
+ 132 11112
+ 11093 133
= 11632 11633
+ 384 8
+ 5 1334
= 11635 11636
all 11637
spec 34 117 1611
spec 11638 11076 11639
spec 11634 5105 11640
subst 11622 11624 11563 11631 11641
refl 11618
law 11643
subst 11621 11617 11563 11642 11644
spec 11638 1 11639
spec 6047 11205 11646
subst 11616 11618 11564 11645 11647
refl 11612
law 11649
subst 11615 11611 11564 11648 11650
+ 11452 1
+ 6494 133
= 11652 11653
+ 7301 5
+ 11655 1
= 11656 11585
all 11657
spec 23 758 1611
spec 11658 117 11659
spec 11654 11206 11660
subst 11561 11612 11565 11651 11661
subst 11561 11565 11509 11610 11662
refl 11557
law 11664
subst 11560 11556 11509 11663 11665
+ 11453 1
+ 11094 11652
= 11667 11668
spec 11137 11078 11138
spec 11669 11206 11670
subst 11506 11557 11510 11666 11671
subst 11506 11510 11459 11555 11672
refl 11502
law 11674
subst 11505 11501 11459 11673 11675
+ 11454 1
+ 17 11667
= 11677 11678
spec 11149 11079 11150
spec 11679 11206 11680
subst 11456 11502 11460 11676 11681
subst 11456 11460 11083 11500 11682
+ 11080 9847
+ 11454 11068
= 11685 11677
= 11068 1
* 11198 1
* 11202 5
= 11689 1
* 11197 1
+ 55 11691
* 11201 5
+ 739 11693
= 11694 1
+ 1 11691
+ 5 11693
= 11697 8
= 11693 1
+ 5158 1273
* 11092 5
+ 11701 3057
= 11702 1
+ 11076 1273
+ 11093 3057
= 11705 11112
= 1669 3340
spec 66 384 1611
spec 11707 1 11708
refl 11704
law 11710
subst 11706 1273 5105 11709 11711
+ 1 3057
= 11702 11713
= 11701 1
* 132 5105
* 384 927
= 11717 1
* 3812 384
* 758 1
* 5 1273
= 11720 11721
spec 85 132 3468
spec 11722 384 11723
* 1418 384
* 3049 532
= 11726 3340
spec 5106 1 5107
refl 11725
law 11729
subst 11727 1418 3812 11728 11730
= 1 11726
spec 7228 1 7229
spec 5143 384 11733
subst 11732 11725 11716 11734 11730
subst 11718 11725 11719 11731 11735
subst 11718 11719 11076 11724 11736
* 384 3057
= 11738 1273
refl 5159
law 11740
subst 11739 1273 5105 11709 11741
* 11092 1
* 384 1669
= 11743 11744
spec 7228 384 7229
spec 11745 1 11746
subst 11715 5159 11716 11742 11747
subst 11715 11716 11076 11737 11748
refl 11700
law 11750
subst 11714 5158 11076 11749 11751
subst 11703 11704 11205 11712 11752
* 11201 1
+ 11743 1669
= 11754 11755
* 11360 1
* 11131 1
+ 11758 59
= 11757 11759
all 11760
spec 80 5114 1611
spec 11761 384 11762
spec 11756 1 11763
subst 11699 11700 11205 11753 11764
refl 11696
law 11766
subst 11698 11691 11205 11765 11767
+ 1 11693
= 11694 11769
refl 11692
law 11771
subst 11770 55 1 2901 11772
subst 11695 11696 11206 11768 11773
* 11202 1
+ 55 11754
= 11775 11776
spec 3980 11197 3981
spec 11777 1 11778
subst 11690 11692 11206 11774 11779
= 11068 64
subst 11781 9252 11198 11435 11071
subst 11687 11688 11206 11780 11782
refl 11684
law 11784
subst 11686 9847 11206 11783 11785
+ 1 11068
= 11074 11787
= 11065 1
= 11065 3988
= 11064 1
= 11064 70
refl 11058
law 11793
subst 11792 9252 11198 11435 11794
subst 11791 11232 11087 11277 11795
refl 11059
law 11797
subst 11790 11058 11087 11796 11798
subst 11789 11115 11080 11153 11799
+ 11059 9847
refl 11801
law 11802
subst 11788 11059 11080 11800 11803
subst 11075 11684 11451 11786 11804
subst 11075 11451 11083 11683 11805
subst 11075 11083 11052 11450 11806
subst 11067 9847 17 11073 11807
subst 11057 11059 532 11063 11808
mp 11053 11054 11809
intro 11810
mp 11050 1611 11811
intro 11812
gen 11813
mp 11044 1611 11814
intro 11815
dne 11816
mp 11041 1611 11817
intro 11818
gen 11819
mp 485 11036 11820
intro 11821
dne 11822
mp 499 11030 11823
intro 11824
intro 11825
intro 11826
gen 11827
gen 11828
gen 11829
gen 11830
gen 11831
mp 509 11023 11832
intro 11833
+ 5100 17
* 686 11835
+ 117 11836
= 11837 1
* 1 3800
* 1 4509
* 117 117
* 17 11841
* 1 11842
+ 17 4509
+ 5 11844
+ 11843 11845
+ 11840 11846
+ 11839 11847
+ 64 11848
* 5 11835
+ 11850 117
* 11851 581
+ 11852 17
= 1 11853
= 11853 1
+ 11843 11844
+ 11840 11856
+ 11839 11857
+ 64 11858
+ 11859 5
* 5 3805
* 132 132
* 117 11862
* 5 11863
+ 117 5110
+ 11864 11865
+ 5111 11866
+ 11861 11867
+ 3443 11868
+ 11869 17
= 11870 1
+ 11858 5
+ 64 11872
+ 11868 17
+ 3443 11874
+ 3443 1
= 11875 11876
= 11874 1
+ 11857 5
+ 11839 11879
+ 11867 17
+ 11861 11881
+ 11861 1
= 11882 11883
= 11881 1
+ 11856 5
+ 11840 11886
+ 11866 17
+ 5111 11888
+ 5111 1
= 11889 11890
= 11888 1
+ 11844 5
+ 11843 11893
+ 11865 17
+ 11864 11895
+ 11864 1
= 11896 11897
= 11895 1
+ 5 4509
+ 17 11900
+ 117 25
+ 17 118
= 11902 11903
spec 6048 5 6049
spec 11904 4509 11905
+ 4509 5
+ 17 11907
+ 5110 17
+ 117 11909
= 11910 118
+ 5110 1
+ 1 5110
= 11912 11913
spec 15 4509 1611
spec 11914 5 11915
refl 11908
law 11917
subst 11911 11907 11900 11916 11918
+ 11865 1
+ 117 11912
= 11920 11921
spec 6066 4509 6067
spec 11922 5 11923
subst 11899 11908 11901 11919 11924
subst 11899 11901 11845 11906 11925
refl 11894
law 11927
subst 11898 11893 11845 11926 11928
+ 11866 1
+ 11864 11920
= 11930 11931
* 384 384
* 132 11933
* 17 11934
+ 11935 5
+ 11936 1
+ 11935 8
= 11937 11938
all 11939
spec 23 11843 1611
spec 11940 11844 11941
spec 11932 5 11942
subst 11892 11894 11846 11929 11943
refl 11887
law 11945
subst 11891 11886 11846 11944 11946
+ 11867 1
+ 5111 11930
= 11948 11949
* 17 5114
+ 11951 5
+ 11952 1
+ 11951 8
= 11953 11954
all 11955
spec 23 11840 1611
spec 11956 11856 11957
spec 11950 5 11958
subst 11885 11887 11847 11947 11959
refl 11880
law 11961
subst 11884 11879 11847 11960 11962
+ 11868 1
+ 11861 11948
= 11964 11965
* 17 874
+ 11967 5
+ 11968 1
+ 11967 8
= 11969 11970
all 11971
spec 23 11839 1611
spec 11972 11857 11973
spec 11966 5 11974
subst 11878 11880 11848 11963 11975
refl 11873
law 11977
subst 11877 11872 11848 11976 11978
+ 11869 1
+ 3443 11964
= 11980 11981
+ 11907 1
+ 4509 8
= 11983 11984
all 11985
spec 23 64 1611
spec 11986 11858 11987
spec 11982 5 11988
subst 11871 11873 11849 11979 11989
= 11853 42
= 11852 1
+ 11840 17
+ 64 11993
* 11994 3952
+ 5111 117
+ 3443 11996
* 11997 3954
= 11998 1
+ 64 11839
+ 12000 11857
+ 3443 11861
+ 12002 1
+ 3443 11883
= 12003 12004
spec 11986 11839 11987
spec 12005 11857 12006
* 64 3952
* 11993 3952
+ 12008 12009
* 3443 3954
* 11996 3954
+ 12011 12012
= 12013 1
+ 12000 12009
+ 12002 12012
= 12016 12003
= 12012 1
+ 11840 11843
+ 12019 11844
+ 5111 11864
+ 12021 1
+ 5111 11897
= 12022 12023
spec 11956 11843 11957
spec 12024 11844 12025
* 11840 3952
* 17 3952
+ 12027 12028
* 5111 3954
* 117 3954
+ 12030 12031
= 12032 1
+ 12019 12028
+ 12021 12031
= 12035 12022
= 12031 1
+ 11245 4509
* 117 51
+ 12039 5110
= 12040 11913
spec 53 17 1611
refl 12038
law 12043
subst 12041 11245 17 12042 12044
* 117 236
+ 12039 258
= 12046 12047
* 132 8
+ 3010 1418
= 12049 12050
all 12051
spec 74 17 1611
spec 12052 51 12053
spec 12048 117 12054
subst 12037 12038 11844 12045 12055
refl 12034
law 12057
subst 12036 12028 11844 12056 12058
+ 1 12031
= 12032 12060
= 12030 1
* 11840 51
* 11840 117
+ 12063 12064
* 5111 51
* 5111 132
+ 12066 12067
= 12068 1
+ 11840 12064
+ 5111 12067
= 12071 11890
= 12067 1
* 4509 117
* 1 12074
* 5110 132
* 5 12076
= 12077 59
* 5110 1
* 117 1418
= 12079 12080
all 5936
spec 86 17 1611
spec 12082 117 12083
spec 12081 117 12084
refl 12075
law 12086
subst 12078 12074 11842 12085 12087
* 5111 1
* 5 12079
= 12089 12090
spec 85 4509 3468
spec 12091 117 12092
subst 12073 12075 11843 12088 12093
refl 12070
law 12095
subst 12072 12064 11843 12094 12096
+ 1 12067
= 12068 12098
spec 53 11840 1611
refl 12065
law 12101
subst 12099 12063 11840 12100 12102
subst 12069 12070 12019 12097 12103
* 5111 236
+ 12066 12089
= 12105 12106
* 11951 8
* 11951 5
* 11951 1
+ 12109 12110
= 12108 12111
all 12112
spec 74 11840 1611
spec 12113 51 12114
spec 12107 117 12115
subst 12062 12065 12019 12104 12116
refl 12029
law 12118
subst 12061 12027 12019 12117 12119
subst 12033 12034 12020 12059 12120
* 11996 1
+ 12089 258
= 12122 12123
* 11952 1
+ 12110 59
= 12125 12126
all 12127
spec 80 11840 1611
spec 12128 17 12129
spec 12124 3952 12130
subst 12018 12029 12020 12121 12131
subst 12018 12020 11857 12026 12132
refl 12015
law 12134
subst 12017 12009 11857 12133 12135
+ 1 12012
= 12013 12137
= 12011 1
* 64 51
* 64 117
+ 12140 12141
* 3443 51
* 3443 132
+ 12143 12144
= 12145 1
+ 64 12141
+ 3443 12144
= 12148 11876
* 3443 1
* 5 70
= 12150 12151
spec 85 5 3468
spec 12152 117 12153
refl 12147
law 12155
subst 12149 12141 11839 12154 12156
+ 1 12144
= 12145 12158
spec 53 64 1611
refl 12142
law 12161
subst 12159 12140 64 12160 12162
subst 12146 12147 12000 12157 12163
* 3443 236
+ 12143 12150
= 12165 12166
* 4509 8
* 4509 5
* 4509 1
+ 12169 12170
= 12168 12171
all 12172
spec 74 64 1611
spec 12173 51 12174
spec 12167 117 12175
subst 12139 12142 12000 12164 12176
refl 12010
law 12178
subst 12138 12008 12000 12177 12179
subst 12014 12015 12001 12136 12180
* 11997 1
+ 12150 12122
= 12182 12183
* 11907 1
+ 12170 59
= 12185 12186
all 12187
spec 80 64 1611
spec 12188 11993 12189
spec 12184 3952 12190
subst 11999 12010 12001 12181 12191
subst 11999 12001 11859 12007 12192
* 11994 303
* 11997 581
= 12195 12182
refl 12194
law 12197
subst 12196 303 3952 4011 12198
* 1 581
= 11852 12200
= 11851 1
+ 64 11840
+ 12203 17
+ 3443 5111
+ 12205 1
+ 3443 11890
= 12206 12207
spec 11986 11840 11987
spec 12208 17 12209
= 11851 6014
= 11850 1
* 1 11900
* 5 25
+ 3443 59
= 12214 12215
spec 73 5 11295
spec 12216 4509 12217
= 11850 59
= 11835 1
= 11835 42
spec 3813 17 3814
refl 465
law 12223
subst 12221 368 4509 12222 12224
subst 12220 11907 11900 11916 12225
refl 468
law 12227
subst 12219 465 11900 12226 12228
subst 12212 12213 12203 12218 12229
refl 469
law 12231
subst 12211 468 12203 12230 12232
subst 12202 12204 11994 12210 12233
refl 470
law 12235
subst 12201 469 11994 12234 12236
subst 11992 12194 11995 12199 12237
subst 11992 11995 11859 12193 12238
refl 471
law 12240
subst 11991 470 11859 12239 12241
subst 11855 11860 11849 11990 12242
subst 11854 471 11849 12243 12241
+ 11843 11900
+ 11840 12245
+ 11839 12246
+ 64 12247
+ 17 12248
+ 17 5110
+ 11864 12250
+ 5111 12251
+ 11861 12252
+ 3443 12253
+ 117 12254
= 12255 1
+ 17 12247
+ 64 12257
+ 117 12253
+ 3443 12259
= 12260 11876
= 12259 1
+ 17 12246
+ 11839 12263
+ 117 12252
+ 11861 12265
= 12266 11883
= 12265 1
+ 17 12245
+ 11840 12269
+ 117 12251
+ 5111 12271
= 12272 11890
= 12271 1
+ 11843 11901
+ 117 12250
+ 11864 12276
= 12277 11897
refl 12275
law 12279
subst 12278 11901 11845 11906 12280
+ 117 11897
+ 11864 118
= 12282 12283
spec 6048 11843 6049
spec 12284 11900 12285
subst 12274 12275 11846 12281 12286
refl 12270
law 12288
subst 12273 12269 11846 12287 12289
+ 117 11890
+ 5111 118
= 12291 12292
spec 6048 11840 6049
spec 12293 12245 12294
subst 12268 12270 11847 12290 12295
refl 12264
law 12297
subst 12267 12263 11847 12296 12298
+ 117 11883
+ 11861 118
= 12300 12301
spec 6048 11839 6049
spec 12302 12246 12303
subst 12262 12264 11848 12299 12304
refl 12258
law 12306
subst 12261 12257 11848 12305 12307
+ 117 11876
+ 3443 118
= 12309 12310
spec 6048 64 6049
spec 12311 12247 12312
subst 12256 12258 11849 12308 12313
= 11837 118
= 11836 1
+ 1 1048
+ 51 12317
* 12318 11900
+ 5 5117
+ 51 12320
* 12321 12250
= 12322 1
+ 11839 12019
+ 64 12324
+ 11900 12325
+ 11861 12021
+ 3443 12327
+ 12250 12328
= 12329 1
+ 11843 4509
+ 11840 12331
+ 11839 12332
+ 64 12333
+ 5 12334
+ 11864 5110
+ 5111 12336
+ 11861 12337
+ 3443 12338
+ 17 12339
= 12340 1
+ 5 12333
+ 64 12342
+ 17 12338
+ 3443 12344
= 12345 11876
= 12344 1
+ 5 12332
+ 11839 12348
+ 17 12337
+ 11861 12350
= 12351 11883
= 12350 1
+ 5 12331
+ 11840 12354
+ 17 12336
+ 5111 12356
= 12357 11890
+ 17 11897
+ 11864 25
= 12359 12360
spec 11482 11843 11483
spec 12361 4509 12362
refl 12355
law 12364
subst 12358 12354 12245 12363 12365
+ 17 11890
+ 5111 25
= 12367 12368
spec 11482 11840 11483
spec 12369 12331 12370
subst 12353 12355 12246 12366 12371
refl 12349
law 12373
subst 12352 12348 12246 12372 12374
+ 17 11883
+ 11861 25
= 12376 12377
spec 11482 11839 11483
spec 12378 12332 12379
subst 12347 12349 12247 12375 12380
refl 12343
law 12382
subst 12346 12342 12247 12381 12383
+ 17 11876
+ 3443 25
= 12385 12386
spec 11482 64 11483
spec 12387 12333 12388
subst 12341 12343 12248 12384 12389
+ 4509 12325
+ 5 12391
+ 5110 12328
+ 17 12393
= 12394 25
= 12393 1
+ 4509 12324
+ 64 12397
+ 5110 12327
+ 3443 12399
= 12400 11876
= 12399 1
+ 4509 12019
+ 11839 12403
+ 5110 12021
+ 11861 12405
= 12406 11883
= 12405 1
+ 4509 11843
+ 11840 12409
+ 5110 11864
+ 5111 12411
= 12412 11890
spec 11914 11843 11915
refl 12410
law 12415
subst 12413 12409 12331 12414 12416
+ 5110 11890
+ 5111 11912
= 12418 12419
+ 5114 8
+ 5114 1
+ 5 12422
= 12421 12423
all 12424
spec 34 4509 1611
spec 12425 11840 12426
spec 12420 11843 12427
subst 12408 12410 12332 12417 12428
refl 12404
law 12430
subst 12407 12403 12332 12429 12431
+ 5110 11883
+ 11861 11912
= 12433 12434
spec 12425 11839 12426
spec 12435 12019 12436
subst 12402 12404 12333 12432 12437
refl 12398
law 12439
subst 12401 12397 12333 12438 12440
+ 5110 11876
+ 3443 11912
= 12442 12443
spec 12425 64 12426
spec 12444 12324 12445
subst 12396 12398 12334 12441 12446
refl 12392
law 12448
subst 12395 12391 12334 12447 12449
+ 12250 1
+ 17 11912
= 12451 12452
spec 11149 4509 11150
spec 12453 12325 12454
subst 12330 12392 12335 12450 12455
subst 12330 12335 12248 12390 12456
* 51 11900
* 12317 11900
+ 12458 12459
* 51 12250
* 12320 12250
+ 12461 12462
= 12463 1
+ 11900 12459
+ 12250 12462
= 12466 12451
= 12462 1
+ 11839 11843
+ 12203 12469
+ 11861 11864
+ 12205 12471
= 12472 1
+ 11840 12469
+ 64 12474
+ 5111 12471
+ 3443 12476
= 12477 11876
+ 5111 11883
+ 11861 11890
= 12479 12480
+ 11951 1
+ 5 12482
= 11954 12483
all 12484
spec 34 11840 1611
spec 12485 11839 12486
spec 12481 11843 12487
refl 12475
law 12489
subst 12478 12474 12324 12488 12490
spec 12208 12469 12209
subst 12473 12475 12325 12491 12492
* 1048 11900
+ 12213 12494
* 5 12250
* 5117 12250
+ 12496 12497
= 12498 1
+ 12203 12494
+ 12205 12497
= 12501 12206
= 12497 1
* 1048 5
* 1048 4509
+ 12504 12505
* 5117 17
* 5117 5110
+ 12507 12508
= 12509 1
+ 11839 12505
+ 11861 12508
= 12512 11883
= 12508 1
* 117 4509
* 1 12515
* 132 5110
* 5 12517
= 12518 59
= 12517 1
* 368 117
* 5100 132
= 12522 3812
refl 12521
law 12524
subst 12523 368 4509 12222 12525
= 1 12522
* 5100 1
* 132 258
= 12528 12529
spec 5144 17 5145
spec 12530 117 12531
subst 12527 12521 12515 12532 12525
subst 12520 12521 12074 12526 12533
subst 12520 12074 11842 12085 12534
refl 12516
law 12536
subst 12519 12515 11842 12535 12537
spec 5925 4509 5926
subst 12514 12516 11843 12538 12539
refl 12511
law 12541
subst 12513 12505 11843 12540 12542
+ 1 12508
= 12509 12544
= 12507 1
* 1 153
* 5 151
= 12548 59
refl 12547
law 12550
subst 12549 153 3800 3815 12551
spec 5925 5 5926
subst 12546 12547 11839 12552 12553
refl 12506
law 12555
subst 12545 12504 11839 12554 12556
subst 12510 12511 12469 12543 12557
* 5117 25
+ 12507 5923
= 12559 12560
* 5119 8
* 5119 5
* 5119 1
+ 12563 12564
= 12562 12565
all 12566
spec 74 1048 1611
spec 12567 5 12568
spec 12561 4509 12569
subst 12503 12506 12469 12558 12570
refl 12500
law 12572
subst 12502 12494 12469 12571 12573
+ 1 12497
= 12498 12575
refl 12495
law 12577
subst 12576 12213 12203 12218 12578
subst 12499 12500 12470 12574 12579
* 12320 1
+ 59 5923
= 12581 12582
spec 79 1048 11321
spec 12583 11900 12584
subst 12468 12495 12470 12580 12585
subst 12468 12470 12325 12493 12586
refl 12465
law 12588
subst 12467 12459 12325 12587 12589
+ 1 12462
= 12463 12591
= 12461 1
* 51 4509
+ 739 12594
* 51 5110
+ 2954 12596
= 12597 1
+ 5 12594
+ 17 12596
= 12600 25
spec 56 4509 1611
refl 12599
law 12603
subst 12601 12594 4509 12602 12604
+ 1 12596
= 12597 12606
refl 12595
law 12608
subst 12607 739 5 3968 12609
subst 12598 12599 11900 12605 12610
* 51 25
+ 2954 55
= 12612 12613
* 51 8
+ 739 55
= 12615 12616
all 12617
spec 74 51 1611
spec 12618 5 12619
spec 12614 4509 12620
subst 12593 12595 11900 12611 12621
refl 12460
law 12623
subst 12592 12458 11900 12622 12624
subst 12464 12465 12326 12590 12625
* 12321 1
+ 55 12581
= 12627 12628
spec 3980 12317 3981
spec 12629 11900 12630
subst 12323 12460 12326 12626 12631
subst 12323 12326 12248 12457 12632
* 12318 465
* 12321 11835
= 12635 12627
refl 12634
law 12637
subst 12636 465 11900 12226 12638
* 1 11835
= 11836 12640
= 686 1
+ 12317 51
+ 12320 51
= 12644 1
+ 51 1048
+ 1 12646
+ 5 236
+ 51 8
= 12648 12649
spec 34 1 1611
spec 33 51 12651
spec 12650 1048 12652
+ 1048 51
+ 1 12654
+ 5117 51
+ 5 12656
= 12657 8
+ 5117 1
+ 1 5117
= 12659 12660
spec 15 1048 1611
spec 12661 51 12662
refl 12655
law 12664
subst 12658 12654 12646 12663 12665
+ 12320 1
+ 5 12659
= 12667 12668
spec 22 1048 11191
spec 12669 51 12670
subst 12645 12655 12647 12666 12671
subst 12645 12647 12318 12653 12672
s 12317
= 1 12644
+ 12317 0
s 12676
+ 12320 0
s 12678
= 12679 198
add0 12317
law 12681
refl 12677
law 12683
subst 12680 12676 12317 12682 12684
addS 12317 0
law 12686
subst 12645 12677 12674 12685 12687
refl 12643
law 12689
subst 12675 12643 12674 12688 12690
= 686 198
= 588 1
* 3952 1
* 3954 5
= 12695 1
+ 55 258
+ 739 3010
= 12698 1
+ 1 258
+ 5 3010
= 12701 8
refl 12700
law 12703
subst 12702 258 1048 5929 12704
+ 1 3010
= 12698 12706
refl 12697
law 12708
subst 12707 55 1 2901 12709
subst 12699 12700 12317 12705 12710
spec 3975 1 3982
subst 12696 12697 12317 12711 12712
= 588 64
refl 308
law 12715
subst 12714 303 3952 4011 12716
subst 12693 12694 12317 12713 12717
refl 464
law 12719
subst 12692 308 12317 12718 12720
subst 12642 12674 12643 12691 12721
subst 12642 12643 12318 12673 12722
refl 466
law 12724
subst 12641 464 12318 12723 12725
subst 12316 12634 12319 12639 12726
subst 12316 12319 12248 12633 12727
refl 467
law 12729
subst 12315 466 12248 12728 12730
subst 11838 12249 11849 12314 12731
subst 11838 11849 471 12244 12732
gen 12733
gen 12734
gen 12735
gen 12736
mp 476 11834 12737
intro 12738
imp 443 10604
all 12740
imp 12741 89
all 12742
imp 12743 89
imp 209 12744
all 12745
spec 12745 1 1611
mp 97 12747 3109
intro 12748
imp 307 10604
all 12750
imp 12751 89
all 12752
imp 12753 89
imp 399 12754
imp 12745 12755
all 12756
imp 2797 454
all 12758
imp 12759 89
all 12760
imp 12761 89
imp 102 12762
ind 12745
* 6 117
s 12765
* 12766 1
* 323 0
s 12768
= 12767 12769
imp 12770 89
all 12771
imp 12772 89
imp 2797 12773
all 12774
spec 12760 0 1611
mp 12775 12776 2824
intro 12777
intro 12778
mp 12763 12764 12779
spec 9806 5 9807
mp 107 12781 9809
mp 399 12782 1611
mp 209 1611 12783
= 7 581
imp 12785 89
all 12786
imp 12787 89
* 9283 17
s 12789
= 10614 12790
imp 12791 89
all 12792
imp 12793 89
imp 12788 12794
all 12795
imp 12796 89
all 12797
imp 12798 89
* 404 5
= 12800 10818
imp 12801 89
all 12802
imp 12803 89
imp 12804 89
all 12805
= 118 117
imp 12807 89
all 12808
imp 12809 89
* 534 5
= 12811 10829
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
all 12816
imp 12817 89
imp 3696 12818
imp 10757 12819
imp 9281 12820
imp 9278 12821
imp 8859 9331
imp 249 12823
all 12824
* 705 5
s 10854
= 12826 12827
imp 12828 89
all 12829
imp 12830 89
imp 12831 89
all 12832
imp 12833 89
imp 399 12834
imp 9412 12835
imp 12825 12836
imp 9327 12837
all 12838
= 236 539
imp 12840 89
all 12841
imp 12842 89
= 59 710
imp 12844 89
all 12845
imp 12846 89
imp 383 12847
imp 249 12848
all 12849
* 795 5
* 8358 1
s 12852
= 12851 12853
imp 12854 89
all 12855
imp 12856 89
imp 12857 89
all 12858
imp 12859 89
imp 399 12860
imp 395 12861
imp 12850 12862
imp 12843 12863
all 12864
all 12865
spec 420 117 1611
spec 12866 17 12867
spec 12839 17 12868
spec 12822 5 12869
mp 379 12870 1611
mp 391 12871 1611
spec 97 17 1611
mp 12810 12872 12873
mp 817 12874 1611
= 7 583
imp 12876 89
all 12877
imp 12878 89
* 10959 17
s 12880
= 10991 12881
imp 12882 89
all 12883
imp 12884 89
imp 12879 12885
all 12886
imp 12887 89
all 12888
imp 12889 89
= 7 866
imp 12891 89
all 12892
imp 12893 89
* 9556 1
* 9587 17
s 12896
= 12895 12897
imp 12898 89
all 12899
imp 12900 89
imp 12894 12901
all 12902
imp 12903 89
all 12904
imp 12905 89
* 132 12881
+ 12907 17
* 10959 12908
s 12909
= 10991 12910
imp 12911 89
all 12912
imp 12913 89
imp 12879 12914
all 12915
* 17 10818
+ 12917 1
spec 12904 12918 1611
* 795 1
= 12920 5
imp 12921 89
all 12922
imp 12923 89
s 11068
* 10663 12925
* 117 12925
+ 12927 5
* 9283 12928
s 12929
= 1 12910
* 10959 1
s 12932
* 132 12933
+ 12934 1
* 10959 12935
s 12936
* 10961 12933
= 12937 12938
* 9587 1
s 12940
* 5 12941
+ 12942 1
* 9587 12943
s 12944
* 9587 5
s 12946
* 12947 12941
= 12945 12948
all 12949
spec 431 9283 1611
spec 12950 117 12951
spec 12939 5 12952
refl 12930
law 12954
subst 12931 12930 12926 12953 12955
imp 3507 89
* 10961 12881
= 10991 12958
imp 12959 89
all 12960
imp 12961 89
* 9587 384
s 12963
= 12920 12964
imp 12965 89
all 12966
imp 12967 89
* 12964 5
= 12920 12969
imp 12970 89
all 12971
imp 12972 89
imp 12968 12973
= 10911 17
imp 12975 89
all 12976
imp 12977 89
= 10911 69
imp 12979 89
all 12980
imp 12981 89
imp 12978 12982
all 12983
* 198 532
s 12985
spec 269 12986 1611
spec 12984 10663 12987
spec 12974 12925 12988
= 12895 12964
imp 12990 89
all 12991
imp 12992 89
imp 10988 12993
spec 12994 1 1611
spec 214 132 10551
spec 272 1 1611
spec 271 132 12997
mp 12879 12998 1611
mp 8712 12996 12999
mp 12957 13000 1611
mp 3084 12995 13001
mp 10995 12989 13002
mp 12962 1611 13003
intro 13004
* 9587 117
s 13006
* 12964 13007
= 12895 13008
imp 13009 89
all 13010
imp 13011 89
subst 2215 1 132 1611 2264
* 866 710
s 13014
* 13015 1
= 13016 5
imp 13017 89
all 13018
imp 13019 89
* 12925 10663
= 1 12958
* 10961 1
* 1 10961
= 13023 13024
spec 66 10663 1611
spec 13025 12925 13026
refl 12926
law 13028
subst 13022 12926 13021 13027 13029
* 8328 1
= 13031 12881
imp 13032 89
all 13033
imp 13034 89
= 13016 13007
imp 13036 89
all 13037
imp 13038 89
* 13007 5
= 13016 13040
imp 13041 89
all 13042
imp 13043 89
imp 13039 13044
* 1286 800
s 13046
* 13047 1
= 13048 17
imp 13049 89
all 13050
imp 13051 89
= 13048 69
imp 13053 89
all 13054
imp 13055 89
imp 13052 13056
all 13057
spec 269 8299 1611
spec 13058 12925 13059
spec 13045 10663 13060
* 8299 17
= 13062 12925
spec 13033 17 1611
mp 13063 13064 1611
intro 13065
mp 13035 13061 13066
subst 13020 13021 12926 13030 13067
subst 13012 132 1 13013 13068
mp 12962 1611 13069
intro 13070
mp 12957 13005 13071
intro 13072
dne 13073
subst 12924 12926 12930 12956 13074
intro 13075
gen 13076
mp 12916 12919 13077
intro 13078
mp 12906 1611 13079
intro 13080
gen 13081
mp 12803 1611 13082
intro 13083
dne 13084
mp 12890 1611 13085
intro 13086
gen 13087
mp 12806 12875 13088
intro 13089
dne 13090
mp 12799 1611 13091
intro 13092
gen 13093
mp 12743 12784 13094
intro 13095
dne 13096
intro 13097
intro 13098
gen 13099
mp 12757 12780 13100
mp 12746 12749 13101
intro 13102
intro 13103
gen 13104
gen 13105
mp 463 12739 13106
intro 13107
* 17 3766
+ 13109 5
* 117 13110
s 13111
= 13112 1
* 17 17
* 5 13114
* 1 13115
+ 1369 3443
+ 13116 13117
+ 51 13118
s 368
* 13120 3766
= 1 13121
= 13121 1
+ 51 3443
+ 51 1369
* 13124 13125
+ 51 4509
* 13127 3801
= 13128 1
+ 13116 3443
+ 13125 13130
* 5 11842
+ 13132 4509
+ 3801 13133
= 13134 1
+ 1369 13130
+ 51 13136
+ 3800 13133
+ 51 13138
= 13139 236
+ 13132 1
+ 3800 13141
+ 3800 1
+ 13132 13143
= 13142 13144
+ 3805 8
+ 5 3806
= 13146 13147
all 13148
spec 34 1369 1611
spec 13149 13116 13150
spec 13145 3443 13151
refl 13137
law 13153
subst 13140 13136 13118 13152 13154
+ 3801 1
+ 51 13143
= 13156 13157
+ 3976 1
= 13159 12649
all 13160
spec 23 51 1611
spec 13161 1369 13162
spec 13158 13130 13163
subst 13135 13137 13119 13155 13164
* 51 13125
* 3443 13125
+ 13166 13167
* 51 3801
* 4509 3801
+ 13169 13170
= 13171 1
+ 13125 13167
+ 3801 13170
= 13174 13156
= 13170 1
+ 3443 13116
+ 4509 1
+ 1 4509
= 13178 13179
spec 15 3443 1611
spec 13180 13116 13181
* 3443 1369
+ 12143 13183
* 4509 51
* 4509 3800
+ 13185 13186
= 13187 1
+ 3443 13183
+ 4509 13186
= 13190 13178
= 13186 1
* 1 13114
* 5 13193
* 5 11841
* 17 13195
= 13196 1
* 64 13114
spec 12152 13114 12153
* 59 13114
* 69 11841
* 1 11841
= 13201 13202
= 70 1369
spec 66 5 1611
spec 13204 1 13205
refl 13200
law 13207
subst 13203 59 64 13206 13208
= 1 13201
spec 5129 1 5130
spec 84 13114 13211
subst 13210 13200 13194 13212 13208
subst 13197 13200 13198 13209 13213
subst 13197 13198 13116 13199 13214
* 17 1369
* 5 13216
* 117 3800
* 17 13218
= 13219 70
= 13218 1
* 1369 17
* 3800 1
* 5 258
= 13223 13224
spec 85 17 3468
spec 13225 17 13226
* 70 17
* 153 117
= 13229 1048
= 258 1048
spec 66 17 1611
spec 13231 1 13232
refl 13228
law 13234
subst 13230 70 1369 13233 13235
= 1 13229
spec 12082 1 12083
spec 5128 17 13238
subst 13237 13228 13216 13239 13235
subst 13221 13228 13222 13236 13240
subst 13221 13222 13193 13227 13241
refl 13217
law 13243
subst 13220 13216 13193 13242 13244
* 17 258
= 12170 13246
spec 5129 17 5130
spec 13247 1369 13248
subst 13192 13217 13194 13245 13249
subst 13192 13194 13116 13215 13250
refl 13189
law 13252
subst 13191 13183 13116 13251 13253
+ 1 13186
= 13187 13255
spec 53 3443 1611
refl 13184
law 13258
subst 13256 12143 3443 13257 13259
subst 13188 13189 13177 13254 13260
* 4509 236
+ 13185 12170
= 13262 13263
* 5110 8
+ 5113 12079
= 13265 13266
all 13267
spec 74 3443 1611
spec 13268 51 13269
spec 13264 1369 13270
subst 13176 13184 13177 13261 13271
subst 13176 13177 13130 13182 13272
refl 13173
law 13274
subst 13175 13167 13130 13273 13275
+ 1 13170
= 13171 13277
= 13169 1
* 51 1369
+ 8491 13280
* 51 3800
+ 8491 13282
= 13283 1
+ 51 13280
+ 51 13282
= 13286 236
spec 56 1369 1611
refl 13285
law 13289
subst 13287 13280 1369 13288 13290
+ 1 13282
= 13283 13292
refl 13281
law 13294
subst 13293 8491 51 8572 13295
subst 13284 13285 13125 13291 13296
* 51 236
+ 8491 55
= 13298 13299
spec 12618 51 12619
spec 13300 1369 13301
subst 13279 13281 13125 13297 13302
refl 13168
law 13304
subst 13278 13166 13125 13303 13305
subst 13172 13173 13131 13276 13306
* 13127 1
+ 55 12170
= 13308 13309
spec 3980 3443 3981
spec 13310 13125 13311
subst 13129 13168 13131 13307 13312
subst 13129 13131 13119 13165 13313
* 13124 422
* 13127 3766
= 13316 13308
= 3766 1
+ 1369 51
+ 1 3800
= 13143 13320
spec 15 1369 1611
spec 13321 51 13322
s 1369
= 1 3804
= 3804 1
+ 1369 0
s 13327
= 3826 198
add0 1369
law 13330
refl 13328
law 13332
subst 13329 13327 1369 13331 13333
addS 1369 0
law 13335
subst 13326 13328 13324 13334 13336
refl 13319
law 13338
subst 13325 13319 13324 13337 13339
= 3766 198
refl 422
law 13342
subst 13341 70 1369 13233 13343
subst 13318 13324 13319 13340 13344
subst 13318 13319 13125 13323 13345
refl 13315
law 13347
subst 13317 422 13125 13346 13348
* 1 3766
= 13121 13350
= 13120 1
+ 3443 51
spec 13180 51 13181
s 3443
+ 4509 51
= 1 13356
= 13356 1
+ 3443 0
s 13359
+ 4509 0
s 13361
= 13362 198
add0 3443
law 13364
refl 13360
law 13366
subst 13363 13359 3443 13365 13367
addS 3443 0
law 13369
subst 13358 13360 13355 13368 13370
refl 13353
law 13372
subst 13357 13353 13355 13371 13373
= 13120 198
spec 13231 5 13232
refl 427
law 13377
subst 13375 69 3443 13376 13378
subst 13352 13355 13353 13374 13379
subst 13352 13353 13124 13354 13380
refl 428
law 13382
subst 13351 427 13124 13381 13383
subst 13123 13315 13126 13349 13384
subst 13123 13126 13119 13314 13385
subst 13122 428 13119 13386 13383
+ 13118 51
+ 3800 4509
+ 13132 13389
+ 13390 51
= 13391 1
+ 51 13117
+ 13116 13393
+ 13132 236
+ 51 13141
= 13395 13396
* 17 11863
+ 13398 8
+ 13398 1
+ 5 13400
= 13399 13401
all 13402
spec 34 13116 1611
spec 13403 51 13404
spec 13397 13117 13405
+ 13117 51
+ 13116 13407
+ 13389 51
+ 13132 13409
= 13410 13141
= 13409 1
+ 1369 13124
+ 3800 236
= 13414 13157
spec 13149 51 13150
spec 13415 3443 13416
+ 1369 13353
+ 3800 13356
= 13419 13143
refl 13418
law 13421
subst 13420 13353 13124 13354 13422
+ 13389 1
+ 3800 13178
= 13424 13425
+ 3805 5
+ 13427 1
= 13428 13146
all 13429
spec 23 1369 1611
spec 13430 3443 13431
spec 13426 51 13432
subst 13412 13418 13413 13423 13433
subst 13412 13413 13393 13417 13434
refl 13408
law 13436
subst 13411 13407 13393 13435 13437
+ 13390 1
+ 13132 13424
= 13439 13440
+ 13398 5
+ 13442 1
= 13443 13399
all 13444
spec 23 13116 1611
spec 13445 13117 13446
spec 13441 51 13447
subst 13392 13408 13394 13438 13448
subst 13392 13394 13119 13406 13449
s 13118
= 1 13391
+ 13118 0
s 13453
+ 13390 0
s 13455
= 13456 198
add0 13118
law 13458
refl 13454
law 13460
subst 13457 13453 13118 13459 13461
addS 13118 0
law 13463
subst 13392 13454 13451 13462 13464
refl 13388
law 13466
subst 13452 13388 13451 13465 13467
= 13112 198
= 13111 1
* 1 3443
+ 13471 5
+ 1 13472
* 17 13473
* 5 4509
+ 13475 17
+ 5 13476
* 117 13477
= 13478 1
* 17 13472
+ 70 13480
* 117 13476
+ 153 13482
= 13483 1
+ 1369 13480
+ 3800 13482
= 13486 13143
= 13482 1
* 17 13471
+ 13489 69
* 117 13475
+ 13491 368
= 13492 1
+ 13116 69
+ 13132 368
= 13495 13141
refl 13494
law 13497
subst 13496 69 3443 13376 13498
+ 1 368
= 13492 13500
= 13491 1
* 17 3443
* 1 13503
* 5 12515
= 13505 59
= 12515 1
* 3443 17
spec 13247 17 13248
* 69 17
= 12521 1048
refl 13510
law 13512
subst 13511 69 3443 13376 13513
= 1 12521
* 117 70
= 1225 13516
spec 12082 5 12083
spec 13517 17 13518
subst 13515 13510 13503 13519 13513
subst 13507 13510 13508 13514 13520
subst 13507 13508 13115 13509 13521
refl 13504
law 13523
subst 13506 13503 13115 13522 13524
* 1369 3443
spec 13225 3443 13226
* 70 3443
* 153 4509
= 13529 11840
refl 13528
law 13531
subst 13530 70 1369 13233 13532
= 1 13529
spec 5128 3443 13238
subst 13534 13528 13489 13535 13532
subst 13502 13528 13526 13533 13536
subst 13502 13526 13504 13527 13537
subst 13502 13504 13116 13525 13538
refl 13490
law 13540
subst 13501 13489 13116 13539 13541
subst 13493 13494 13130 13499 13542
+ 13475 1
* 117 13544
+ 13491 258
= 13545 13546
spec 12052 13471 12053
spec 13547 5 13548
subst 13488 13490 13130 13543 13549
refl 13485
law 13551
subst 13487 13480 13130 13550 13552
+ 1 13482
= 13483 13554
refl 13481
law 13556
subst 13555 70 1369 13233 13557
subst 13484 13485 13136 13553 13558
spec 12052 1 12053
spec 11258 13472 13560
subst 13479 13481 13136 13559 13561
subst 13479 13136 13118 13152 13562
= 13111 258
= 13110 1
+ 13472 1
+ 13476 5
= 13567 1
+ 13471 13
+ 13475 8
+ 5 13544
= 13570 13571
* 17 5110
+ 13573 8
+ 13573 1
+ 5 13575
= 13574 13576
all 13577
spec 34 13471 1611
spec 13578 1 13579
spec 13572 5 13580
+ 13471 8
+ 13475 18
= 13583 13544
refl 13582
law 13585
subst 13584 8 13 11440 13586
+ 13476 1
+ 13475 25
= 13588 13589
+ 13573 5
+ 13591 1
= 13592 13574
all 13593
spec 23 13471 1611
spec 13594 5 13595
spec 13590 1 13596
subst 13568 13582 13569 13587 13597
subst 13568 13569 13473 13581 13598
= 13110 13
= 13109 1
* 5 13125
* 17 3801
= 13603 1
+ 5 13471
spec 10577 13471 10578
* 5 1369
+ 11242 13607
* 17 3800
+ 11245 13609
= 13610 1
+ 5 13607
+ 17 13609
= 13613 25
= 13609 1
* 64 17
spec 12152 17 12153
* 59 17
* 69 117
= 13619 1048
refl 13618
law 13621
subst 13620 59 64 13206 13622
= 1 13619
spec 84 17 13211
subst 13624 13618 13607 13625 13622
subst 13615 13618 13616 13623 13626
subst 13615 13616 13471 13617 13627
refl 13612
law 13629
subst 13614 13607 13471 13628 13630
+ 1 13609
= 13610 13632
refl 13608
law 13634
subst 13633 11242 5 5740 13635
subst 13611 13612 13605 13631 13636
spec 11274 1369 11275
subst 13604 13608 13605 13637 13638
subst 13604 13605 13472 13606 13639
= 13109 70
refl 423
law 13642
subst 13641 422 13125 13346 13643
subst 13601 13602 13472 13640 13644
refl 424
law 13646
subst 13600 423 13472 13645 13647
subst 13565 13566 13473 13599 13648
refl 425
law 13650
subst 13564 424 13473 13649 13651
subst 13470 13474 13118 13563 13652
refl 426
law 13654
subst 13469 425 13118 13653 13655
subst 13113 13451 13388 13468 13656
subst 13113 13388 13119 13450 13657
subst 13113 13119 428 13387 13658
gen 13659
gen 13660
gen 13661
mp 432 13108 13662
intro 13663
* 7681 5
* 8299 1
s 13666
= 13665 13667
imp 13668 89
all 13669
imp 13670 89
imp 13671 89
all 13672
imp 13673 89
= 58 384
imp 13675 89
all 13676
spec 9280 198 1611
spec 240 1 1611
mp 240 13678 13679
= 118 132
imp 13681 89
all 13682
imp 13683 89
imp 655 191
imp 9158 13685
spec 2814 17 2815
spec 13686 117 13687
+ 198 5
= 13689 17
spec 441 5 1611
+ 6 17
= 13692 1
+ 51 13
+ 173 5
= 1 13695
= 13695 1
+ 5986 5
= 13698 1
+ 51 18
= 13700 236
refl 12649
law 13702
subst 13701 8 13 11440 13703
+ 5986 1
+ 51 25
= 13705 13706
spec 13161 5 13162
spec 13707 1 13708
subst 13699 12649 13694 13704 13709
= 13695 13
= 173 1
spec 10577 51 10578
= 1 6013
= 6013 1
= 6020 198
add0 5
law 13717
refl 2986
law 13719
subst 13716 2985 5 13718 13720
addS 5 0
law 13722
subst 13715 2986 6 13721 13723
refl 2980
law 13725
subst 13714 2980 6 13724 13726
subst 13712 2980 3976 13713 13727
refl 7
law 13729
subst 13711 6 3976 13728 13730
subst 13697 13159 13694 13710 13731
subst 13696 7 13694 13732 13730
+ 236 5
spec 13161 1 13162
spec 13160 5 13735
= 13692 42
refl 13689
law 13738
subst 13737 198 236 3006 13739
subst 13693 13734 13694 13736 13740
subst 13693 13694 7 13733 13741
subst 13693 7 17 1611 13742
mp 13690 13691 13743
intro 13744
mp 443 13688 13745
mp 13684 13746 1611
mp 3696 13680 13747
* 9434 5
s 13031
= 13749 13750
imp 13751 89
all 13752
imp 13753 89
imp 13754 89
all 13755
imp 13756 89
* 7681 1
* 7680 7680
* 7680 13759
s 13760
= 13758 13761
imp 13762 89
all 13763
= 236 7680
imp 13765 89
all 13766
imp 13767 89
spec 366 400 1611
= 236 588
imp 13770 89
all 13771
imp 13772 89
imp 249 13773
imp 10765 13774
spec 256 173 1611
spec 13775 384 13776
mp 10761 13777 10796
mp 9327 13778 1611
mp 13768 13769 13779
* 583 710
s 13781
* 13782 5
s 13016
= 13783 13784
imp 13785 89
all 13786
imp 13787 89
imp 13788 89
all 13789
imp 13790 89
* 581 9433
* 3726 13792
+ 13793 5
* 9434 13794
= 13795 13750
imp 13796 89
all 13797
imp 13798 89
* 303 7680
* 1967 13800
+ 13801 1
spec 13789 13802 1611
* 7681 13802
* 8299 13801
s 13805
= 13804 13806
spec 13797 13801 1611
= 13795 1
* 7681 13801
+ 13810 13758
* 9434 13793
+ 13812 13749
= 13813 1
+ 13810 13761
* 9433 9433
* 9433 13816
s 13817
+ 13812 13818
= 13819 1
* 533 13801
s 13821
+ 13810 13822
* 8237 13793
s 13824
+ 13812 13825
= 13826 1
+ 7681 533
* 13828 13801
s 13829
+ 9434 8237
* 13831 13793
s 13832
* 1 13793
s 13834
= 13833 13835
= 1 8328
= 8328 1
+ 303 173
* 13839 532
s 13840
+ 581 303
* 13842 539
s 13843
= 13844 1
+ 7680 533
s 13846
= 1 13831
+ 9434 1
+ 9433 1
s 13850
= 13849 13851
spec 11 7680 1611
spec 13852 533 13853
refl 13828
law 13855
subst 13848 13828 13847 13854 13856
= 13844 198
* 13842 1
+ 591 308
= 13859 13860
+ 583 5
* 13862 1
+ 10031 59
= 13863 13864
all 13865
spec 80 303 1611
spec 13866 173 13867
spec 13861 532 13868
refl 13841
law 13870
subst 13858 13840 13846 13869 13871
subst 13845 13847 13828 13857 13872
s 3458
= 8328 13874
+ 303 17
s 13876
= 1 13842
addS 303 17
law 13879
refl 13839
law 13881
subst 13878 13839 13877 13880 13882
= 583 198
+ 581 117
= 1 13885
refl 13876
law 13887
subst 13886 13876 132 1611 13888
refl 581
law 13890
subst 13884 132 13876 13889 13891
subst 11411 13877 13839 13883 13892
refl 8299
law 13894
subst 13875 581 13839 13893 13895
subst 13838 13841 13828 13873 13896
subst 13837 8299 13828 13897 13895
refl 13830
law 13899
subst 13836 13828 8299 13898 13900
+ 13810 13821
s 13902
+ 13812 13824
s 13904
= 13905 198
= 1 13832
* 13831 1
* 9434 1
* 8237 1
+ 13909 13910
= 13908 13911
+ 13782 5
* 13913 1
* 13782 1
+ 13915 59
= 13914 13916
all 13917
spec 80 7681 1611
spec 13918 533 13919
spec 13912 13801 13920
refl 13829
law 13922
subst 13907 13829 13902 13921 13923
refl 13903
law 13925
subst 13906 13902 13829 13924 13926
addS 13810 13821
law 13928
subst 13827 13903 13830 13927 13929
subst 13827 13830 13806 13901 13930
+ 13812 198
= 13819 13932
= 1 13824
= 13824 1
* 173 1967
* 532 13800
* 13936 13937
* 539 13792
* 1 13939
= 13940 13817
* 303 3726
= 1 13942
= 13942 1
* 173 5
* 303 13945
* 303 17
* 581 13947
= 13948 591
refl 13946
law 13950
subst 13949 13945 532 1611 13951
+ 13475 3800
+ 3443 13953
+ 5 13954
= 1 13948
= 13948 1
+ 5 3443
* 3952 13958
* 3954 11844
= 13960 1
+ 13958 13953
+ 11844 1
+ 17 13178
= 13963 13964
spec 11149 3443 11150
spec 13965 13953 13966
* 51 13958
* 117 13958
+ 13968 13969
* 51 11844
* 132 11844
+ 13971 13972
= 13973 1
+ 13958 13969
+ 11844 13972
= 13976 13963
= 13972 1
+ 3800 13475
spec 3808 13475 3809
* 117 3443
+ 153 13981
* 132 4509
+ 151 13983
= 13984 1
+ 3800 13981
+ 3805 13983
= 13987 3806
= 13983 1
* 5 368
* 17 5100
= 13991 70
refl 13990
law 13993
subst 13992 368 4509 12222 13994
* 3800 17
spec 5125 17 5131
* 153 17
* 151 117
= 13999 1048
refl 13998
law 14001
subst 14000 153 3800 3815 14002
= 1 13999
spec 5140 17 5146
subst 14004 13998 13981 14005 14002
subst 13989 13998 13996 14003 14006
subst 13989 13996 13990 13997 14007
subst 13989 13990 13475 13995 14008
refl 13986
law 14010
subst 13988 13981 13475 14009 14011
+ 1 13983
= 13984 14013
refl 13982
law 14015
subst 14014 153 3800 3815 14016
subst 13985 13986 13979 14012 14017
* 132 25
+ 151 1418
= 14019 14020
* 384 8
+ 3049 1273
= 14022 14023
all 14024
spec 74 117 1611
spec 14025 5 14026
spec 14021 3443 14027
subst 13978 13982 13979 14018 14028
subst 13978 13979 13953 13980 14029
refl 13975
law 14031
subst 13977 13969 13953 14030 14032
+ 1 13972
= 13973 14034
= 13971 1
* 51 3443
+ 739 14037
+ 2954 12594
= 14039 1
+ 5 14037
+ 17 12594
= 14042 25
spec 56 3443 1611
refl 14041
law 14045
subst 14043 14037 3443 14044 14046
+ 1 12594
= 14039 14048
refl 14038
law 14050
subst 14049 739 5 3968 14051
subst 14040 14041 13958 14047 14052
spec 12614 3443 12620
subst 14036 14038 13958 14053 14054
refl 13970
law 14056
subst 14035 13968 13958 14055 14057
subst 13974 13975 13962 14033 14058
spec 3975 13958 3982
subst 13961 13970 13962 14059 14060
subst 13961 13962 13955 13967 14061
* 3952 13945
* 3954 13947
= 14064 3973
= 13947 1
* 5986 5
* 3952 17
= 14068 1
+ 739 69
+ 2954 368
= 14071 1
+ 5 69
+ 17 368
= 14074 25
refl 14073
law 14076
subst 14075 69 3443 13376 14077
= 14071 13500
refl 14070
law 14080
subst 14079 739 5 3968 14081
subst 14072 14073 13958 14078 14082
= 12694 12697
spec 3980 17 3981
spec 14084 5 14085
subst 14069 14070 13958 14083 14086
= 13947 1369
refl 13945
law 14089
subst 14088 173 5986 6031 14090
subst 14066 14067 13958 14087 14091
refl 14063
law 14093
subst 14065 13945 13958 14092 14094
* 1 13947
= 13948 14096
subst 14097 303 3952 4011 13951
subst 13957 14063 13959 14095 14098
subst 13957 13959 13955 14062 14099
subst 13956 13946 13955 14100 13951
* 5986 3949
+ 17 3805
* 3952 14103
= 14104 1
+ 3443 13475
+ 3949 14106
+ 4509 13573
+ 14103 14108
= 14109 1
+ 3800 14106
+ 5 14111
+ 3805 14108
+ 17 14113
= 14114 25
= 14113 1
+ 3443 13979
+ 3805 13573
+ 4509 14118
= 14119 13178
refl 14117
law 14121
subst 14120 13979 13953 13980 14122
+ 3805 13178
+ 4509 3806
= 14124 14125
+ 874 8
+ 874 1
+ 5 14128
= 14127 14129
all 14130
spec 34 3800 1611
spec 14131 3443 14132
spec 14126 13475 14133
subst 14116 14117 13954 14123 14134
refl 14112
law 14136
subst 14115 14111 13954 14135 14137
+ 14103 1
+ 17 3806
= 14139 14140
spec 11149 3800 11150
spec 14141 14106 14142
subst 14110 14112 13955 14138 14143
* 51 3949
* 17 3949
+ 14145 14146
* 51 14103
* 117 14103
+ 14148 14149
= 14150 1
+ 3949 14146
+ 14103 14149
= 14153 14139
= 14149 1
+ 69 13609
* 117 3805
+ 368 14157
= 14158 1
+ 3443 13609
+ 4509 14157
= 14161 13178
= 14157 1
* 3443 117
spec 13247 117 13248
* 368 132
= 14166 3812
refl 13619
law 14168
subst 14167 69 3443 13376 14169
= 1 14166
spec 13517 117 13518
subst 14171 13619 13609 14172 14169
subst 14163 13619 14164 14170 14173
subst 14163 14164 13475 14165 14174
refl 14160
law 14176
subst 14162 13609 13475 14175 14177
+ 1 14157
= 14158 14179
refl 14156
law 14181
subst 14180 69 3443 13376 14182
subst 14159 14160 14106 14178 14183
* 117 25
+ 368 258
= 14185 14186
spec 12052 5 12053
spec 14187 3800 14188
subst 14155 14156 14106 14184 14189
refl 14152
law 14191
subst 14154 14146 14106 14190 14192
+ 1 14149
= 14150 14194
= 14148 1
+ 739 13282
* 51 3805
+ 2954 14198
= 14199 1
+ 5 13282
+ 17 14198
= 14202 25
spec 56 3800 1611
refl 14201
law 14205
subst 14203 13282 3800 14204 14206
+ 1 14198
= 14199 14208
refl 14197
law 14210
subst 14209 739 5 3968 14211
subst 14200 14201 3949 14207 14212
spec 12614 3800 12620
subst 14196 14197 3949 14213 14214
refl 14147
law 14216
subst 14195 14145 3949 14215 14217
subst 14151 14152 14107 14193 14218
spec 14084 3949 14085
subst 14105 14147 14107 14219 14220
subst 14105 14107 13955 14144 14221
* 5986 1967
* 3952 3726
= 14224 12694
refl 14223
law 14226
subst 14225 1967 3949 4015 14227
* 1 3726
= 13942 14229
refl 13936
law 14231
subst 14230 173 5986 6031 14232
subst 13944 14223 14102 14228 14233
subst 13944 14102 13955 14222 14234
subst 13944 13955 13946 14101 14235
subst 13944 13946 7680 13952 14236
subst 13943 13936 7680 14237 14232
* 9433 1
= 14239 13817
= 1 13939
= 13939 1
* 532 303
* 14243 7680
* 539 581
* 14245 9433
* 1 9433
= 14246 14247
spec 3459 303 3460
refl 14244
law 14250
subst 14248 14243 7680 14249 14251
= 1 14246
* 14245 1
* 539 591
= 14254 14255
spec 3487 303 3488
spec 14256 7680 14257
subst 14253 14244 13937 14258 14251
subst 14242 14244 13759 14252 14259
refl 13937
law 14261
subst 14241 13937 13759 14260 14262
refl 13760
law 14264
subst 14240 13759 13937 14263 14265
subst 13941 7680 13936 14238 14266
* 3726 1
* 8237 14268
* 13942 1748
= 14269 14270
* 8283 59
* 588 2135
= 14272 14273
all 14274
* 6615 59
* 1021 70
= 14276 14277
all 14278
all 14279
spec 374 173 1611
spec 14280 532 14281
spec 14275 1967 14282
spec 14271 13800 14283
subst 13935 13938 13760 14267 14284
refl 13821
law 14286
subst 13934 13821 13760 14285 14287
refl 13815
law 14289
subst 13933 13760 13821 14288 14290
subst 13820 13823 13806 13931 14291
+ 13812 1
= 13813 14293
refl 13811
law 14295
subst 14294 13758 13761 1611 14296
subst 13814 13815 13806 14292 14297
+ 13793 1
* 9434 14299
+ 13812 13909
= 14300 14301
* 13782 8
+ 13783 13915
= 14303 14304
all 14305
spec 74 7681 1611
spec 14306 13801 14307
spec 14302 1 14308
subst 13809 13811 13806 14298 14309
mp 13807 13808 14310
intro 14311
mp 13799 13803 14312
intro 14313
mp 13791 1611 14314
intro 14315
gen 14316
mp 13764 13780 14317
intro 14318
dne 14319
mp 13757 1611 14320
intro 14321
gen 14322
mp 13677 13748 14323
intro 14324
dne 14325
mp 13674 1611 14326
intro 14327
gen 14328
mp 398 1611 14329
intro 14330
dne 14331
intro 14332
intro 14333
intro 14334
intro 14335
gen 14336
gen 14337
gen 14338
gen 14339
mp 421 13664 14340
intro 14341
* 5100 69
= 14343 1
* 117 83
* 117 69
* 132 14346
= 14347 1
* 117 12151
* 151 153
= 1 14350
spec 5140 70 5146
refl 370
law 14353
subst 14351 370 14349 14352 14354
= 14347 1418
= 14346 1
* 17 153
= 1 14358
= 14358 1
= 14358 70
refl 12151
law 14362
subst 14361 70 1369 13233 14363
subst 14360 13607 13471 13628 14364
subst 14359 12151 13471 14365 14363
* 17 64
= 13981 1
* 1 69
= 13990 59
refl 14369
law 14371
subst 14370 69 3443 13376 14372
* 1369 5
spec 13225 5 13226
* 70 5
= 13998 1369
refl 14376
law 14378
subst 14377 70 1369 13233 14379
= 1 13998
spec 5128 5 13238
subst 14381 14376 14367 14382 14379
subst 14368 14376 14374 14380 14383
subst 14368 14374 14369 14375 14384
subst 14368 14369 13471 14373 14385
= 14346 258
refl 83
law 14388
subst 14387 59 64 13206 14389
subst 14357 14367 13471 14386 14390
subst 14357 13471 12151 14366 14391
refl 14345
law 14393
subst 14356 83 12151 14392 14394
subst 14348 14349 370 14355 14395
spec 12530 59 12531
subst 14344 14345 370 14396 14397
gen 14398
gen 14399
gen 14400
gen 14401
mp 375 14342 14402
intro 14403
spec 357 1 1611
mp 249 14405 1611
* 173 1
* 17 13114
s 14408
= 14407 14409
imp 14410 89
all 14411
imp 14412 89
s 59
* 6 14414
= 14415 361
spec 14411 14414 1611
s 64
* 198 14418
* 1 1
* 1 14420
s 14421
= 14419 14422
subst 4534 5 198 1611 4536
* 6 5
s 14425
* 7916 14426
= 14427 1
+ 14420 14421
+ 14420 14429
+ 14420 14430
+ 1 14431
+ 1 14432
+ 1 14433
+ 51 14434
+ 51 14435
* 198 198
* 198 14437
s 14438
* 6 6
* 6 14440
s 14441
= 1 14442
= 14442 1
+ 14435 51
+ 359 360
+ 359 14446
+ 359 14447
+ 5 14448
+ 5 14449
+ 5 14450
+ 51 14451
+ 14452 51
= 14453 1
+ 14434 51
+ 51 14455
+ 14451 51
+ 51 14457
= 14458 236
= 14457 1
+ 51 14433
+ 1 14461
spec 12650 14433 12652
+ 14433 51
+ 1 14464
+ 14450 51
+ 5 14466
= 14467 8
= 14466 1
+ 51 14432
+ 1 14470
spec 12650 14432 12652
+ 14432 51
+ 1 14473
+ 14449 51
+ 5 14475
= 14476 8
= 14475 1
+ 51 14431
+ 1 14479
spec 12650 14431 12652
+ 14431 51
+ 1 14482
+ 14448 51
+ 5 14484
= 14485 8
= 14484 1
+ 51 14430
+ 14420 14488
+ 359 236
+ 359 1
+ 51 14491
= 14490 14492
+ 13114 8
+ 13114 1
+ 5 14495
= 14494 14496
all 14497
spec 34 14420 1611
spec 14498 51 14499
spec 14493 14430 14500
+ 14430 51
+ 14420 14502
+ 14447 51
+ 359 14504
= 14505 14491
= 14504 1
+ 51 14429
+ 14420 14508
spec 14493 14429 14500
+ 14429 51
+ 14420 14511
+ 14446 51
+ 359 14513
= 14514 14491
= 14513 1
+ 51 14421
+ 14420 14517
spec 14493 14421 14500
+ 14421 51
+ 14420 14520
+ 360 51
+ 359 14522
= 14523 14491
+ 360 1
+ 1 360
= 14525 14526
spec 15 14421 1611
spec 14527 51 14528
refl 14521
law 14530
subst 14524 14520 14517 14529 14531
+ 14446 1
+ 359 14525
= 14533 14534
+ 13114 5
+ 14536 1
= 14537 14494
all 14538
spec 23 14420 1611
spec 14539 14421 14540
spec 14535 51 14541
subst 14516 14521 14518 14532 14542
subst 14516 14518 14508 14519 14543
refl 14512
law 14545
subst 14515 14511 14508 14544 14546
+ 14447 1
+ 359 14533
= 14548 14549
spec 14539 14429 14540
spec 14550 51 14551
subst 14507 14512 14509 14547 14552
subst 14507 14509 14488 14510 14553
refl 14503
law 14555
subst 14506 14502 14488 14554 14556
+ 14448 1
+ 359 14548
= 14558 14559
spec 14539 14430 14540
spec 14560 51 14561
subst 14487 14503 14489 14557 14562
subst 14487 14489 14479 14501 14563
refl 14483
law 14565
subst 14486 14482 14479 14564 14566
+ 14449 1
+ 5 14558
= 14568 14569
spec 22 14431 11191
spec 14570 51 14571
subst 14478 14483 14480 14567 14572
subst 14478 14480 14470 14481 14573
refl 14474
law 14575
subst 14477 14473 14470 14574 14576
+ 14450 1
+ 5 14568
= 14578 14579
spec 22 14432 11191
spec 14580 51 14581
subst 14469 14474 14471 14577 14582
subst 14469 14471 14461 14472 14583
refl 14465
law 14585
subst 14468 14464 14461 14584 14586
+ 14451 1
+ 5 14578
= 14588 14589
spec 22 14433 11191
spec 14590 51 14591
subst 14460 14465 14462 14587 14592
subst 14460 14462 14435 14463 14593
refl 14456
law 14595
subst 14459 14455 14435 14594 14596
+ 14452 1
+ 51 14588
= 14598 14599
spec 13161 14434 13162
spec 14600 51 14601
subst 14454 14456 14436 14597 14602
s 14435
= 1 14453
+ 14435 0
s 14606
+ 14452 0
s 14608
= 14609 198
add0 14435
law 14611
refl 14607
law 14613
subst 14610 14606 14435 14612 14614
addS 14435 0
law 14616
subst 14454 14607 14604 14615 14617
refl 14445
law 14619
subst 14605 14445 14604 14618 14620
= 14442 198
= 14441 1
+ 1 14420
+ 1 14624
+ 51 14625
* 236 14626
+ 5 359
+ 5 14628
+ 51 14629
* 3976 14630
= 14631 1
+ 1 14430
+ 14626 14633
+ 5 14447
+ 14630 14635
= 14636 1
+ 14625 14633
+ 51 14638
+ 14629 14635
+ 51 14640
= 14641 236
= 14640 1
+ 14624 14633
+ 1 14644
+ 14628 14635
+ 5 14646
= 14647 8
= 14646 1
+ 14420 14633
+ 1 14650
+ 359 14635
+ 5 14652
= 14653 8
+ 359 8
+ 5 14491
= 14655 14656
spec 14498 1 14499
spec 14657 14430 14658
refl 14651
law 14660
subst 14654 14650 14432 14659 14661
+ 14628 1
= 14663 14656
spec 22 14420 11191
spec 14664 14633 14665
subst 14649 14651 14433 14662 14666
refl 14645
law 14668
subst 14648 14644 14433 14667 14669
+ 14629 1
+ 5 14663
= 14671 14672
spec 22 14624 11191
spec 14673 14633 14674
subst 14643 14645 14434 14670 14675
refl 14639
law 14677
subst 14642 14638 14434 14676 14678
+ 14630 1
+ 51 14671
= 14680 14681
spec 13161 14625 13162
spec 14682 14633 14683
subst 14637 14639 14435 14679 14684
* 51 14626
* 1 14626
+ 14686 14687
* 51 14630
* 5 14630
+ 14689 14690
= 14691 1
+ 14626 14687
+ 14630 14690
= 14694 14680
= 14690 1
* 1 14625
+ 52 14697
* 5 14629
+ 11242 14699
= 14700 1
+ 1 14697
+ 5 14699
= 14703 8
= 14699 1
* 1 14624
+ 14420 14706
* 5 14628
+ 359 14708
= 14709 14491
* 5 8
+ 359 59
= 14711 14712
spec 73 1 11295
spec 14713 14420 14714
refl 14707
law 14716
subst 14710 14706 14429 14715 14717
spec 14713 14624 14714
subst 14705 14707 14430 14718 14719
refl 14702
law 14721
subst 14704 14697 14430 14720 14722
+ 1 14699
= 14700 14724
refl 14698
law 14726
subst 14725 52 1 11303 14727
subst 14701 14702 14633 14723 14728
spec 11310 14625 11311
subst 14696 14698 14633 14729 14730
refl 14693
law 14732
subst 14695 14687 14633 14731 14733
+ 1 14690
= 14691 14735
= 14689 1
* 51 14625
+ 8491 14738
* 51 14629
+ 8491 14740
= 14741 1
+ 51 14738
+ 51 14740
= 14744 236
= 14740 1
* 51 14624
+ 55 14747
* 51 14628
+ 739 14749
= 14750 1
+ 1 14747
+ 5 14749
= 14753 8
= 14749 1
* 51 14420
+ 55 14756
* 51 359
+ 739 14758
= 14759 1
+ 1 14756
+ 5 14758
= 14762 8
spec 56 14420 1611
refl 14761
law 14765
subst 14763 14756 14420 14764 14766
+ 1 14758
= 14759 14768
refl 14757
law 14770
subst 14769 55 1 2901 14771
subst 14760 14761 14624 14767 14772
spec 12618 1 12619
spec 12617 14420 14774
subst 14755 14757 14624 14773 14775
refl 14752
law 14777
subst 14754 14747 14624 14776 14778
+ 1 14749
= 14750 14780
refl 14748
law 14782
subst 14781 55 1 2901 14783
subst 14751 14752 14625 14779 14784
spec 12617 14624 14774
subst 14746 14748 14625 14785 14786
refl 14743
law 14788
subst 14745 14738 14625 14787 14789
+ 1 14740
= 14741 14791
refl 14739
law 14793
subst 14792 8491 51 8572 14794
subst 14742 14743 14626 14790 14795
spec 13300 14625 13301
subst 14737 14739 14626 14796 14797
refl 14688
law 14799
subst 14736 14686 14626 14798 14800
subst 14692 14693 14634 14734 14801
spec 3980 1 3981
spec 3979 14626 14803
subst 14632 14688 14634 14802 14804
subst 14632 14634 14435 14685 14805
* 236 14437
* 3976 14440
= 14808 3977
= 14440 1
* 236 236
* 3976 3976
= 14812 1
+ 236 14624
spec 13160 14624 13735
* 1 236
+ 13298 14816
* 51 3976
* 5 3976
+ 14818 14819
= 14820 1
+ 236 14816
+ 3976 14819
= 14823 13159
= 14819 1
+ 52 14420
+ 11242 359
+ 1 359
= 14827 14828
refl 14826
law 14830
subst 14829 52 1 11303 14831
spec 11310 1 11311
subst 14825 14826 14624 14832 14833
refl 14822
law 14835
subst 14824 14816 14624 14834 14836
+ 1 14819
= 14820 14838
= 14818 1
+ 8491 739
= 14841 1
+ 51 55
+ 51 739
= 14844 236
refl 14843
law 14846
subst 14845 55 1 2901 14847
+ 1 739
= 14841 14849
refl 13299
law 14851
subst 14850 8491 51 8572 14852
subst 14842 14843 236 14848 14853
spec 13300 1 13301
subst 14840 13299 236 14854 14855
refl 14817
law 14857
subst 14839 13298 236 14856 14858
subst 14821 14822 14814 14837 14859
spec 3979 236 14803
subst 14813 14817 14814 14860 14861
subst 14813 14814 14626 14815 14862
* 236 198
* 3976 6
= 14865 3977
refl 14864
law 14867
subst 14866 198 236 3006 14868
* 1 6
= 14440 14870
refl 14437
law 14872
subst 14871 198 236 3006 14873
subst 14810 14864 14811 14869 14874
subst 14810 14811 14626 14863 14875
refl 14807
law 14877
subst 14809 14437 14626 14876 14878
* 1 14440
= 14441 14880
refl 14438
law 14882
subst 14881 198 236 3006 14883
subst 14623 14807 14627 14879 14884
subst 14623 14627 14435 14806 14885
refl 14439
law 14887
subst 14622 14438 14435 14886 14888
subst 14444 14604 14445 14621 14889
subst 14444 14445 14436 14603 14890
subst 14443 14439 14436 14891 14888
+ 51 236
+ 51 14624
* 14893 14894
+ 51 3976
+ 51 14628
* 14896 14897
= 14898 1
+ 1 14633
+ 51 14900
+ 14894 14901
+ 5 14635
+ 51 14903
+ 14897 14904
= 14905 1
+ 14624 14901
+ 51 14907
+ 14628 14904
+ 51 14909
= 14910 236
= 14909 1
+ 14420 14901
+ 1 14913
+ 359 14904
+ 5 14915
= 14916 8
= 14915 1
+ 14420 14900
+ 51 14919
+ 359 14903
+ 51 14921
= 14922 236
= 14921 1
spec 14657 14633 14658
subst 14924 14651 14433 14662 14925
refl 14920
law 14927
subst 14923 14919 14433 14926 14928
spec 14493 14900 14500
subst 14918 14920 14461 14929 14930
refl 14914
law 14932
subst 14917 14913 14461 14931 14933
spec 14664 14901 14665
subst 14912 14914 14462 14934 14935
subst 14912 14462 14435 14463 14936
refl 14908
law 14938
subst 14911 14907 14435 14937 14939
+ 14897 1
+ 51 14663
= 14941 14942
spec 13161 14624 13162
spec 14943 14901 14944
subst 14906 14908 14436 14940 14945
* 51 14894
* 236 14894
+ 14947 14948
* 51 14897
* 3976 14897
+ 14950 14951
= 14952 1
+ 14894 14948
+ 14897 14951
= 14955 14941
= 14951 1
+ 1 14429
+ 14894 14958
+ 5 14446
+ 14897 14960
= 14961 1
+ 14624 14958
+ 51 14963
+ 14628 14960
+ 51 14965
= 14966 236
= 14965 1
+ 14420 14958
+ 1 14969
+ 359 14960
+ 5 14971
= 14972 8
spec 14657 14429 14658
refl 14970
law 14975
subst 14973 14969 14633 14974 14976
spec 14664 14958 14665
subst 14968 14970 14900 14977 14978
refl 14964
law 14980
subst 14967 14963 14900 14979 14981
spec 14943 14958 14944
subst 14962 14964 14901 14982 14983
* 1 14894
+ 14947 14985
* 5 14897
+ 14950 14987
= 14988 1
+ 14894 14985
+ 14897 14987
= 14991 14941
= 14987 1
+ 52 14706
+ 11242 14708
= 14995 1
+ 1 14706
+ 5 14708
= 14998 8
refl 14997
law 15000
subst 14999 14706 14429 14715 15001
+ 1 14708
= 14995 15003
refl 14994
law 15005
subst 15004 52 1 11303 15006
subst 14996 14997 14958 15002 15007
spec 11310 14624 11311
subst 14993 14994 14958 15008 15009
refl 14990
law 15011
subst 14992 14985 14958 15010 15012
+ 1 14987
= 14988 15014
= 14950 1
+ 8491 14747
+ 8491 14749
= 15018 1
+ 51 14747
+ 51 14749
= 15021 236
refl 15020
law 15023
subst 15022 14747 14624 14776 15024
= 15018 14780
refl 15017
law 15027
subst 15026 8491 51 8572 15028
subst 15019 15020 14894 15025 15029
spec 13300 14624 13301
subst 15016 15017 14894 15030 15031
refl 14986
law 15033
subst 15015 14947 14894 15032 15034
subst 14989 14990 14959 15013 15035
spec 3979 14894 14803
subst 14957 14986 14959 15036 15037
subst 14957 14959 14901 14984 15038
refl 14954
law 15040
subst 14956 14948 14901 15039 15041
+ 1 14951
= 14952 15043
refl 14949
law 15045
subst 15044 14947 14894 15032 15046
subst 14953 14954 14902 15042 15047
* 14896 1
+ 55 3977
= 15049 15050
spec 3980 236 3981
spec 15051 14894 15052
subst 14899 14949 14902 15048 15053
subst 14899 14902 14436 14946 15054
* 198 1
s 15056
* 14893 15057
* 14896 14426
= 15059 15049
= 14426 1
+ 14624 51
+ 14628 51
= 15063 1
+ 51 14420
+ 1 15065
spec 12650 14420 12652
+ 14420 51
+ 1 15068
+ 359 51
+ 5 15070
= 15071 8
= 14491 14828
spec 15 14420 1611
spec 15073 51 15074
refl 15069
law 15076
subst 15072 15068 15065 15075 15077
spec 14664 51 14665
subst 15064 15069 15066 15078 15079
subst 15064 15066 14894 15067 15080
s 14624
= 1 15063
+ 14624 0
s 15084
+ 14628 0
s 15086
= 15087 198
add0 14624
law 15089
refl 15085
law 15091
subst 15088 15084 14624 15090 15092
addS 14624 0
law 15094
subst 15064 15085 15082 15093 15095
refl 15062
law 15097
subst 15083 15062 15082 15096 15098
= 14426 198
= 14425 1
* 236 1
* 3976 5
= 15103 1
+ 55 14420
+ 739 359
= 15106 14828
refl 15105
law 15108
subst 15107 55 1 2901 15109
spec 3979 1 14803
subst 15104 15105 14624 15110 15111
= 14425 64
refl 15056
law 15114
subst 15113 198 236 3006 15115
subst 15101 15102 14624 15112 15116
refl 15057
law 15118
subst 15100 15056 14624 15117 15119
subst 15061 15082 15062 15099 15120
subst 15061 15062 14894 15081 15121
refl 15058
law 15123
subst 15060 15057 14894 15122 15124
* 1 14426
= 14427 15126
s 198
= 7916 1
+ 236 51
+ 3976 51
= 15131 1
+ 51 2977
+ 51 2980
= 15134 236
refl 15133
law 15136
subst 15135 2977 236 2979 15137
spec 13160 51 13735
subst 15132 15133 14893 15138 15139
s 236
= 1 15131
+ 236 0
s 15143
+ 3976 0
s 15145
= 15146 198
add0 236
law 15148
refl 15144
law 15150
subst 15147 15143 236 15149 15151
addS 236 0
law 15153
subst 15132 15144 15141 15152 15154
refl 15130
law 15156
subst 15142 15130 15141 15155 15157
= 7916 198
refl 15128
law 15160
subst 15159 198 236 3006 15161
subst 15129 15141 15130 15158 15162
subst 15129 15130 14893 15140 15163
* 15128 15057
refl 15165
law 15166
subst 15127 15128 14893 15164 15167
subst 14428 15058 14895 15125 15168
subst 14428 14895 14436 15055 15169
subst 14428 14436 14439 14892 15170
subst 14423 198 5 14424 15171
mp 14416 14417 15172
intro 15173
mp 14413 1611 15174
intro 15175
gen 15176
mp 201 14406 15177
intro 15178
dne 15179
intro 15180
gen 15181
mp 367 14404 15182
intro 15183
spec 203 1 1611
imp 249 1844
spec 194 0 1611
spec 15186 1 15187
mp 249 15188 1611
mp 1843 15189 3093
intro 15190
mp 197 15185 15191
intro 15192
gen 15193
mp 358 15184 15194
intro 15195
imp 336 89
all 15197
= 9827 17
imp 15199 89
all 15200
imp 15201 89
imp 15202 89
imp 636 15203
imp 15204 89
imp 15205 89
all 15206
imp 15207 89
* 198 5
spec 320 15209 1611
spec 15208 17 15210
imp 644 89
all 15212
imp 15213 89
spec 15212 1 1611
imp 9834 644
* 401 1
+ 15217 5
= 15218 532
imp 15219 89
all 15220
imp 15221 89
imp 15222 89
imp 7405 15223
imp 15224 89
imp 15225 7414
all 15226
= 329 539
imp 15228 89
all 15229
imp 15230 89
imp 15231 89
imp 327 15232
imp 15233 89
= 539 338
imp 15235 89
all 15236
imp 15237 89
imp 15238 89
imp 327 15239
imp 15240 89
imp 15234 15241
all 15242
all 15243
spec 349 117 1611
spec 15244 17 15245
spec 15227 5 15246
spec 15216 1 15247
mp 336 15248 1611
mp 345 15215 15249
intro 15250
mp 15214 1611 15251
intro 15252
gen 15253
mp 15198 15211 15254
intro 15255
dne 15256
gen 15257
gen 15258
gen 15259
mp 356 15196 15260
intro 15261
mp 335 1611 9973
intro 15263
dne 15264
mp 327 1611 15265
mp 333 1611 1611
intro 15267
intro 15268
mp 335 1611 15269
intro 15270
dne 15271
spec 484 1 1611
= 1 9986
subst 15274 329 132 1611 9994
subst 3505 329 338 9995 15275
mp 339 15273 15276
intro 15277
mp 486 1611 15278
intro 15279
gen 15280
mp 332 15272 15281
intro 15282
dne 15283
mp 342 15266 15284
intro 15285
intro 15286
gen 15287
gen 15288
gen 15289
gen 15290
mp 350 15262 15291
intro 15292
= 309 173
imp 15294 89
all 15295
imp 15296 89
imp 15297 89
imp 307 15298
imp 15299 89
imp 15300 89
all 15301
imp 15302 89
imp 319 15303
all 15304
+ 14407 5
= 15306 0
imp 15307 89
all 15308
imp 15309 89
imp 15310 89
imp 2781 15311
imp 15312 89
imp 15313 89
all 15314
imp 15315 89
ind 319
+ 58 0
= 15318 0
imp 15319 89
all 15320
imp 15321 89
imp 15322 89
imp 240 15323
imp 15324 89
spec 15314 0 1611
mp 240 1611 13679
* 198 0
+ 15328 0
= 15329 0
spec 15320 0 1611
* 6 0
+ 15332 0
= 15333 1
mul0 198
law 15335
add0 15328
law 15337
subst 15334 15328 0 15336 15338
mp 15330 15331 15339
intro 15340
mp 15322 15327 15341
intro 15342
mp 15325 15326 15343
intro 15344
mp 15316 15317 15345
+ 591 5
= 15347 303
imp 15348 89
all 15349
imp 15350 89
imp 15351 89
imp 12788 15352
imp 15353 89
imp 15354 89
all 15355
imp 15356 89
mp 313 1611 1611
intro 15358
intro 15359
mp 315 1611 15360
intro 15361
dne 15362
+ 10031 5
= 15364 581
imp 15365 89
all 15366
imp 15367 89
imp 15368 89
imp 12879 15369
imp 15370 89
imp 15371 89
all 15372
imp 15373 89
= 6 303
imp 15375 89
= 7619 581
imp 15377 89
all 15378
imp 15379 89
+ 591 173
= 15381 303
imp 15382 89
all 15383
imp 15384 89
imp 15385 89
imp 15380 15386
imp 15387 89
spec 15372 6 1611
imp 13712 89
= 7624 5
imp 15391 89
all 15392
imp 15393 89
imp 15390 15394
imp 2811 15395
spec 215 6 1611
spec 15396 303 15397
mp 9179 15398 1611
mp 15376 15399 1611
mp 15380 1611 15400
+ 308 6
= 15402 173
spec 15383 1 1611
+ 588 173
= 15405 1
s 309
s 10016
= 15408 198
refl 15407
law 15410
subst 15409 309 17 1611 15411
addS 308 5
law 15413
subst 15406 15407 173 15412 15414
mp 15403 15404 15415
intro 15416
mp 15385 15401 15417
intro 15418
mp 15388 15389 15419
intro 15420
mp 15374 1611 15421
intro 15422
+ 591 0
= 15424 303
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
imp 10765 15429
imp 15430 89
spec 15372 0 1611
spec 240 117 1611
mp 10765 1611 15433
* 303 198
+ 15435 0
= 15436 173
spec 15426 198 1611
+ 10456 0
= 15439 1
+ 308 303
= 10298 1
+ 64 1
+ 64 173
= 15443 15444
= 1 581
= 1 173
refl 6
law 15448
subst 15447 6 303 1611 15449
refl 303
law 15451
subst 15446 303 6 15450 15452
+ 58 6
refl 15454
law 15455
subst 15445 6 303 15453 15456
subst 15442 15402 173 15415 15457
mulS 303 1
law 15459
add0 15435
law 15461
subst 15440 15435 15441 15460 15462
subst 15440 15441 173 15458 15463
mp 15437 15438 15464
intro 15465
mp 15428 15434 15466
intro 15467
mp 15431 15432 15468
intro 15469
mp 15374 1611 15470
intro 15471
mp 15376 15423 15472
intro 15473
dne 15474
mp 15374 1611 15475
intro 15476
gen 15477
mp 312 15363 15478
intro 15479
dne 15480
intro 15481
mp 315 1611 10189
intro 15483
dne 15484
mp 307 15482 15485
mp 15357 1611 15486
intro 15487
gen 15488
mp 318 1611 15489
intro 15490
dne 15491
intro 15492
gen 15493
mp 15305 15346 15494
gen 15495
mp 321 15293 15496
intro 15497
= 8 303
imp 15499 89
all 15500
imp 15501 89
imp 15502 288
imp 249 15503
all 15504
imp 15505 292
imp 15506 89
imp 15507 89
imp 249 15508
imp 15509 89
imp 15510 89
all 15511
imp 15512 89
imp 300 15513
all 15514
imp 1550 288
imp 249 15516
all 15517
imp 15518 205
imp 15519 89
imp 15520 89
imp 249 15521
imp 15522 89
imp 15523 89
all 15524
imp 15525 89
ind 300
= 59 173
imp 15528 89
all 15529
imp 15530 89
imp 1550 15531
imp 249 15532
all 15533
imp 107 89
imp 15534 15535
imp 15536 89
imp 15537 89
imp 240 15538
imp 15539 89
spec 15524 198 1611
= 236 0
imp 15542 89
all 15543
imp 15544 89
spec 186 0 1611
imp 113 249
imp 245 15547
all 15548
spec 130 51 1611
spec 15549 1 15550
spec 15548 0 15551
mp 249 15552 1611
mp 1550 15553 1611
mp 15545 15546 15554
intro 15555
dne 15556
intro 15557
intro 15558
gen 15559
mp 15534 1611 15560
mp 107 15561 9809
intro 15562
mp 15537 15327 15563
intro 15564
mp 15540 15541 15565
intro 15566
mp 15526 15527 15567
= 8 581
imp 15569 89
all 15570
imp 15571 89
imp 15572 288
imp 249 15573
all 15574
imp 655 89
imp 15575 15576
imp 15577 89
imp 15578 89
imp 249 15579
imp 15580 89
imp 15581 89
all 15582
imp 15583 89
* 5 173
= 236 15585
imp 15586 89
all 15587
imp 15588 89
* 17 303
= 59 15590
imp 15591 89
all 15592
imp 15593 89
imp 15502 15594
imp 249 15595
all 15596
= 118 15585
imp 15598 89
all 15599
imp 15600 89
imp 15601 89
imp 15597 15602
imp 15603 89
imp 15604 89
imp 15589 15605
imp 15606 89
spec 15582 14870 1611
= 236 173
imp 15609 89
all 15610
imp 15611 89
spec 256 1 1611
spec 255 6 15613
mp 249 15614 1611
spec 240 5 1611
mp 15612 15615 15616
mp 15589 1611 15617
imp 15447 89
= 70 117
imp 15620 89
all 15621
imp 15622 89
= 70 153
imp 15624 89
all 15625
imp 15626 89
imp 15623 15627
spec 269 1 1611
spec 268 5 15629
spec 15628 173 15630
imp 383 436
imp 249 15632
spec 15633 1 1611
mp 249 15634 1611
spec 271 17 12997
spec 214 173 10551
mp 15502 15637 1611
mp 15619 15638 1611
mp 307 15636 15639
mp 284 15635 15640
mp 288 15631 15641
mp 15594 1611 15642
intro 15643
= 64 15585
spec 15592 5 1611
= 1369 15590
subst 2215 1 173 1611 2264
* 1 303
= 308 15649
spec 66 173 1611
spec 15650 5 15651
subst 15647 173 1 15648 15652
mp 15645 15646 15653
intro 15654
mp 15594 1611 15655
intro 15656
mp 15619 15644 15657
intro 15658
dne 15659
intro 15660
intro 15661
gen 15662
mp 15597 1611 15663
= 8 15585
imp 15665 89
all 15666
imp 15667 89
spec 8968 1 8969
spec 10710 14870 15669
mp 126 15670 1611
spec 279 1 1611
spec 278 6 15672
mp 15612 15673 15616
mp 15668 15671 15674
mp 15601 15664 15675
intro 15676
mp 15604 15618 15677
intro 15678
mp 15607 15608 15679
intro 15680
intro 15681
mp 126 1611 1611
intro 15683
intro 15684
mp 293 1611 15685
intro 15686
dne 15687
mp 126 15682 15688
intro 15689
mp 291 1611 1611
intro 15691
intro 15692
mp 293 1611 15693
intro 15694
dne 15695
mp 291 15690 15696
intro 15697
mp 294 1611 1611
intro 15699
intro 15700
mp 296 1611 15701
intro 15702
dne 15703
mp 294 15698 15704
intro 15705
mp 296 1611 9136
intro 15707
dne 15708
mp 249 15706 15709
intro 15710
mp 297 15711 1611
mp 15584 1611 15712
intro 15713
gen 15714
mp 299 1611 15715
intro 15716
dne 15717
intro 15718
gen 15719
mp 15515 15568 15720
gen 15721
mp 302 15498 15722
intro 15723
+ 11245 1
= 15725 69
imp 15726 89
all 15727
imp 15728 89
= 25 11245
imp 15730 89
all 15731
imp 15732 89
= 118 12039
imp 15734 89
all 15735
imp 15736 89
+ 12039 1
= 15738 5
imp 15739 89
all 15740
imp 15741 89
imp 15742 126
imp 15737 15743
spec 10711 11242 10712
spec 15744 59 15745
= 5 11242
spec 10558 11242 10559
= 1 11245
refl 11242
law 15750
subst 15749 11242 5 5740 15751
mp 15747 15748 15752
mp 15733 15746 15753
= 15738 153
imp 15755 89
all 15756
imp 15757 89
imp 249 15758
imp 12810 15759
= 152 3010
imp 15761 89
all 15762
imp 15763 89
imp 113 15764
imp 10757 15765
all 15766
= 3025 153
imp 15768 89
all 15769
imp 15770 89
imp 113 15771
imp 2497 15772
all 15773
all 15774
spec 162 5 1611
spec 15775 5 15776
spec 15767 51 15777
spec 15760 1 15778
mp 9171 15779 9173
mp 249 15780 1611
mp 15729 15754 15781
intro 15782
gen 15783
gen 15784
mp 280 15724 15785
intro 15786
+ 6013 1
= 15788 2980
imp 15789 89
all 15790
imp 15791 89
= 6064 18
imp 15793 89
all 15794
imp 15795 89
imp 15796 1319
all 15797
spec 171 5 1611
spec 15798 1 15799
spec 169 51 15800
= 174 2980
imp 15802 89
all 15803
imp 15804 89
= 15788 173
imp 15806 89
all 15807
imp 15808 89
+ 3987 1
= 15810 303
imp 15811 89
all 15812
imp 15813 89
= 15810 5
imp 15815 89
all 15816
imp 15817 89
imp 2811 15818
imp 15814 15819
+ 3992 1
= 15821 17
imp 15822 89
all 15823
imp 15824 89
= 15821 5
imp 15826 89
all 15827
imp 15828 89
imp 113 15829
imp 15825 15830
all 15831
spec 130 2980 1611
spec 15832 6 15833
spec 15820 2977 15834
= 2980 6
imp 13715 15818
spec 115 2980 1611
spec 15837 6 15838
subst 15447 6 3976 13728 15449
subst 13715 3976 6 15840 13713
mp 15836 15839 15841
mp 15809 15835 15842
= 7 2980
imp 15844 89
all 15845
imp 15846 89
= 685 173
imp 15848 89
all 15849
imp 15850 89
imp 191 2811
imp 15851 15852
spec 6819 198 6820
spec 15853 2977 15854
mp 178 15855 1611
= 198 2977
spec 2972 2977 2973
subst 2981 2977 236 2979 2997
subst 2971 236 2977 15859 3006
mp 15857 15858 15860
mp 15847 15856 15861
mp 15805 15843 15862
mp 15792 15801 15863
intro 15864
gen 15865
gen 15866
mp 273 15787 15867
intro 15868
= 1418 368
imp 15870 89
all 15871
imp 15872 89
* 117 64
= 15874 69
spec 15871 64 1611
* 132 3443
= 15877 1
* 258 5
* 3010 17
= 15880 1369
refl 15879
law 15882
subst 15881 258 17 1611 15883
= 1 15880
spec 5936 5 5937
subst 15885 15879 15874 15886 15883
subst 15878 15879 69 15884 15887
mp 15875 15876 15888
intro 15889
mp 15873 1611 15890
intro 15891
gen 15892
mp 261 1611 15893
intro 15894
dne 15895
intro 15896
gen 15897
gen 15898
gen 15899
mp 270 15869 15900
intro 15901
+ 8491 1
= 15903 69
imp 15904 89
all 15905
imp 15906 89
= 236 8491
imp 15908 89
all 15909
imp 15910 89
= 15903 5
imp 15912 89
all 15913
imp 15914 89
imp 15915 249
imp 15911 15916
spec 15549 8491 15550
spec 15917 59 15918
= 51 8491
imp 1827 249
spec 115 51 1611
spec 15921 8491 15922
= 1 8491
refl 8491
law 15925
subst 15924 8491 51 8572 15926
mp 15920 15923 15927
mp 15911 15919 15928
= 15903 153
imp 15930 89
all 15931
imp 15932 89
imp 249 15933
imp 513 15934
= 10776 3010
imp 15936 89
all 15937
imp 15938 89
imp 113 15939
imp 379 15940
all 15941
spec 10791 5 10792
spec 15942 51 15943
spec 15935 1 15944
mp 245 15945 1611
mp 249 15946 1611
mp 15907 15929 15947
intro 15948
intro 15949
gen 15950
gen 15951
mp 257 15902 15952
intro 15953
imp 102 240
spec 180 0 1611
spec 15955 1 15956
mp 102 15957 2209
gen 15958
mp 241 15954 15959
intro 15960
imp 122 89
= 226 225
= 225 5085
= 17 117
imp 15964 15965
imp 13684 15966
= 5085 226
= 117 5
imp 15968 15969
imp 1319 15970
all 15971
spec 231 5 1611
spec 15972 17 15973
spec 15967 1 15974
imp 15576 383
spec 211 17 1611
spec 15976 5 15977
mp 15962 15978 1611
mp 395 15975 15979
* 117 6
= 1 15981
refl 225
law 15983
subst 15982 225 226 1611 15984
mp 15963 15980 15985
subst 4534 5 17 15986 4536
mp 37 1611 15987
intro 15988
= 5085 225
imp 15990 6492
imp 137 15991
* 132 198
= 15993 226
= 132 5
imp 15994 15995
imp 8965 15996
all 15997
spec 231 17 1611
spec 15998 5 15999
spec 15992 1 16000
mp 122 16001 1611
mp 227 16002 1611
mp 37 1611 16003
intro 16004
mp 15962 15989 16005
intro 16006
dne 16007
intro 16008
gen 16009
gen 16010
gen 16011
mp 235 15961 16012
intro 16013
= 14870 0
= 132 133
= 1 3997
refl 3995
law 16018
subst 16017 3995 117 4001 16019
subst 16016 0 1 3093 16020
subst 6493 118 17 1611 16021
intro 16022
= 15443 0
= 11876 0
imp 16025 196
spec 223 64 1611
spec 16026 1 16027
+ 3443 5
= 16029 1
= 1 15585
mulS 1 5
law 16032
refl 14870
law 16034
subst 16031 14870 15443 16033 16035
subst 16030 14870 0 1611 16036
mp 16024 16028 16037
mp 196 16023 16038
intro 16039
+ 15981 14870
+ 15981 0
= 16041 16042
+ 1 15585
= 16044 2983
= 15585 0
imp 16045 16046
+ 1 15590
= 16048 13
= 15590 5
imp 16049 16050
all 16051
spec 46 14870 1611
spec 16052 0 16053
spec 16047 15981 16054
* 132 173
+ 16056 15585
= 16057 1
* 118 6
* 6063 173
= 16060 1
* 17 6
* 117 173
= 16063 1
+ 16056 0
= 1 16065
add0 15981
law 16067
refl 16042
law 16069
subst 16066 16042 15981 16068 16070
= 1 16056
refl 15981
law 16073
subst 16072 15981 16062 1611 16074
subst 16064 15981 16042 16071 16075
* 1 173
= 16060 16077
refl 16059
law 16079
subst 16078 118 17 1611 16080
subst 16061 16062 16042 16076 16081
+ 3800 117
+ 64 16083
+ 1 16084
= 1 16060
* 6014 3976
+ 5 132
* 16088 5986
= 16089 1
+ 1 64
+ 16091 16083
+ 13958 1
+ 5 11876
= 16093 16094
spec 22 64 11191
spec 16095 16083 16096
* 1 3976
* 117 3976
+ 16098 16099
* 5 5986
* 132 5986
+ 16101 16102
= 16103 1
+ 16091 16099
+ 13958 16102
= 16106 16093
= 16102 1
+ 117 3800
spec 3989 3800 3990
+ 12039 153
* 132 51
+ 16112 151
= 16113 1
+ 117 153
+ 132 151
= 16116 133
refl 16115
law 16118
subst 16117 153 3800 3815 16119
= 16113 3966
spec 53 117 1611
refl 16111
law 16123
subst 16121 12039 117 16122 16124
subst 16114 16115 16109 16120 16125
* 132 236
+ 16112 1418
= 16127 16128
spec 14025 51 14026
spec 16129 5 16130
subst 16108 16111 16109 16126 16131
subst 16108 16109 16083 16110 16132
refl 16105
law 16134
subst 16107 16099 16083 16133 16135
+ 1 16102
= 16103 16137
= 16101 1
+ 52 64
+ 11242 3443
+ 1 3443
= 16141 16142
refl 16140
law 16144
subst 16143 52 1 11303 16145
spec 11310 5 11311
subst 16139 16140 16091 16146 16147
refl 16100
law 16149
subst 16138 16098 16091 16148 16150
subst 16104 16105 16092 16136 16151
* 16088 1
+ 59 1418
= 16153 16154
spec 79 117 11321
spec 16155 3976 16156
subst 16090 16100 16092 16152 16157
subst 16090 16092 16085 16097 16158
* 6014 6
* 16088 173
= 16161 16153
refl 16160
law 16163
subst 16162 6 3976 13728 16164
spec 3989 1 3990
subst 16078 118 6014 16166 16080
subst 16061 16160 16087 16165 16167
subst 16061 16087 16085 16159 16168
subst 16086 16059 16085 16169 16080
+ 16083 16091
+ 3805 132
+ 16172 13958
= 16173 1
+ 64 117
+ 1 16175
+ 3800 16176
+ 3443 132
+ 5 16178
+ 3805 16179
= 16180 1
+ 3800 16175
+ 1 16182
+ 3805 16178
+ 5 16184
= 16185 8
+ 3805 11876
+ 3443 3806
= 16187 16188
spec 14131 64 14132
spec 16189 117 16190
refl 16183
law 16192
subst 16186 16182 16084 16191 16193
spec 14131 1 14132
spec 13148 16175 16195
subst 16181 16183 16085 16194 16196
+ 117 16091
+ 3800 16198
+ 132 13958
+ 3805 16200
= 16201 3806
= 16200 1
+ 117 64
+ 1 16204
+ 132 3443
+ 5 16206
= 16207 8
spec 3989 64 3990
refl 16205
law 16210
subst 16208 16204 16175 16209 16211
spec 6047 64 11646
subst 16203 16205 16176 16212 16213
refl 16199
law 16215
subst 16202 16198 16176 16214 16216
+ 16172 1
+ 3805 133
= 16218 16219
+ 874 5
+ 16221 1
= 16222 14127
all 16223
spec 23 3800 1611
spec 16224 117 16225
spec 16220 16091 16226
subst 16174 16199 16177 16217 16227
subst 16174 16177 16085 16197 16228
+ 16083 14870
+ 16172 15585
= 16231 16218
= 15585 1
= 15585 59
subst 16234 6 3976 13728 16035
subst 16233 16098 16091 16148 16235
refl 16230
law 16237
subst 16232 14870 16091 16236 16238
= 16057 16044
= 16056 1
= 16056 1418
subst 16242 6 3976 13728 16074
subst 16241 16099 16083 16133 16243
refl 16041
law 16245
subst 16240 15981 16083 16244 16246
subst 16058 16230 16171 16239 16247
subst 16058 16171 16085 16229 16248
subst 16058 16085 16059 16170 16249
subst 16058 16059 16042 16082 16250
mp 16043 16055 16251
mp 16015 16040 16252
mp 6492 1611 16253
intro 16254
gen 16255
mp 121 1611 16256
intro 16257
dne 16258
intro 16259
intro 16260
gen 16261
gen 16262
gen 16263
mp 232 16014 16264
intro 16265
+ 5 198
= 16267 0
= 198 0
imp 16268 16269
imp 222 16270
all 16271
= 2983 0
imp 16273 2832
ind 222
mp 16274 16275 2878
= 9 0
nz 8
law 16278
s 18
= 16280 1
+ 17 6
= 1 16282
addS 5 1
law 16284
refl 16267
law 16286
subst 16283 16267 9 16285 16287
subst 16281 16267 0 1611 16288
mp 16277 16279 16289
intro 16290
dne 16291
intro 16292
intro 16293
gen 16294
mp 16272 16276 16295
gen 16296
mp 224 16266 16297
intro 16298
spec 6819 1 6820
spec 2813 5 16300
spec 7903 1 7904
mp 113 16302 1611
mp 192 16303 1611
mp 191 16301 16304
mp 209 16305 1611
mp 8620 8621 16306
intro 16307
dne 16308
intro 16309
intro 16310
gen 16311
gen 16312
mp 220 16299 16313
intro 16314
mp 197 15185 1611
spec 1447 1 1611
+ 581 5
= 16318 1
= 1 138
refl 140
law 16321
subst 16320 140 17 1611 16322
subst 2205 17 140 16323 2207
= 16318 133
+ 51 6014
+ 117 198
+ 132 6
= 1 16328
= 16328 1
+ 132 3976
= 16331 1
+ 51 6063
= 16333 236
refl 6043
law 16335
subst 16334 118 6014 16166 16336
+ 132 236
+ 51 133
= 16338 16339
spec 11638 51 11639
spec 16340 1 16341
subst 16332 6043 16326 16337 16342
= 16328 133
refl 16327
law 16345
subst 16344 198 236 3006 16346
subst 16330 6042 16326 16343 16347
subst 16329 16327 16326 16348 16346
+ 3952 1
+ 3954 5
= 16351 1
+ 3954 1
= 16353 16339
spec 13161 117 13162
spec 16354 1 16355
subst 16352 6043 16326 16337 16356
= 16318 13
refl 685
law 16359
subst 16358 303 3952 4011 16360
subst 16319 16350 16326 16357 16361
subst 16319 16326 16327 16349 16362
subst 16325 198 5 14424 16363
subst 16319 140 17 16324 16364
mp 2804 16317 16365
intro 16366
mp 1449 1611 16367
intro 16368
gen 16369
mp 201 16316 16370
intro 16371
dne 16372
mp 2807 1611 16373
intro 16374
= 117 118
subst 16376 0 1 3093 5775
subst 7101 25 5 1611 16377
mp 37 1611 16378
intro 16379
dne 16380
mp 2807 1611 16381
intro 16382
mp 197 16375 16383
intro 16384
dne 16385
mp 2807 1611 16386
intro 16387
gen 16388
mp 112 1611 16389
intro 16390
dne 16391
intro 16392
intro 16393
gen 16394
gen 16395
mp 216 16315 16396
intro 16397
imp 191 89
= 8 173
imp 16400 89
all 16401
imp 16402 89
imp 16399 16403
all 16404
imp 211 16405
all 16406
imp 102 89
imp 16408 1550
all 16409
ind 211
mp 102 1611 2209
intro 16412
dne 16413
intro 16414
gen 16415
mp 16410 16411 16416
= 25 303
imp 16418 89
all 16419
imp 16420 89
spec 180 1 1611
spec 179 17 16422
spec 15976 1 1611
= 582 6
imp 16425 89
all 16426
imp 16427 89
imp 655 16428
spec 180 17 1611
spec 16429 1 16430
mp 126 16431 1611
subst 6816 198 5 14424 16432
mp 2807 1611 16433
intro 16434
mp 292 16424 16435
mp 284 16423 16436
subst 15572 198 5 14424 16437
mp 16421 1611 16438
intro 16439
gen 16440
mp 201 16316 16441
intro 16442
dne 16443
mp 16403 1611 16444
intro 16445
spec 102 6 1611
subst 15502 0 1 3093 16447
mp 16403 1611 16448
intro 16449
mp 197 16446 16450
intro 16451
dne 16452
intro 16453
gen 16454
intro 16455
gen 16456
mp 16407 16417 16457
mp 212 16398 16458
intro 16459
imp 16269 89
= 6 198
imp 16462 89
all 16463
imp 16464 89
imp 16461 16465
imp 203 16466
all 16467
imp 2832 89
= 0 198
imp 16470 89
all 16471
imp 16472 89
imp 16469 16473
ind 203
mp 2832 1611 1852
intro 16476
dne 16477
intro 16478
mp 16474 16475 16479
= 198 198
spec 16463 1 1611
refl 198
law 16483
mp 16481 16482 16484
intro 16485
intro 16486
intro 16487
gen 16488
mp 16468 16480 16489
mp 204 16460 16490
intro 16491
mp 191 16301 1611
spec 115 1 1611
spec 114 5 16494
subst 4534 5 1 1611 4536
mp 2215 16495 16496
mp 209 16493 16497
mp 8620 8621 16498
intro 16499
intro 16500
gen 16501
gen 16502
mp 195 16492 16503
intro 16504
nz 1
law 16506
= 16267 2985
+ 1 6
= 16509 2983
= 6 0
imp 16510 16511
+ 1 173
= 16513 13
= 173 5
imp 16514 16515
all 16516
spec 46 198 1611
spec 16517 0 16518
spec 16512 5 16519
= 16282 1
= 1 5769
refl 2985
law 16523
subst 16522 2985 5 13718 16524
subst 13697 5 2985 16525 1611
+ 17 3976
= 16527 1
+ 17 236
= 16529 13706
spec 11482 51 11483
spec 16530 1 16531
subst 16528 12649 13694 13704 16532
= 16282 25
subst 16534 198 236 3006 16287
subst 16521 12648 13694 16533 16535
subst 16521 13694 7 13733 16536
subst 16521 7 2985 16526 16537
mp 16508 16520 16538
mp 16269 16507 16539
mp 89 1611 16540
intro 16541
gen 16542
mp 184 1611 16543
intro 16544
dne 16545
intro 16546
gen 16547
mp 187 16505 16548
intro 16549
spec 15849 1 1611
+ 303 5
= 16552 198
= 1 140
refl 25
law 16555
subst 16554 25 5 1611 16556
subst 4534 5 25 16557 4536
= 16552 1
+ 51 42
s 25
s 140
= 1 16562
= 16562 1
+ 42 51
+ 5 117
+ 16566 51
= 16567 1
+ 1 5986
spec 12650 17 12652
+ 1 6013
+ 5 3987
= 16572 8
refl 16571
law 16574
subst 16573 6013 5986 6017 16575
+ 16566 1
= 16577 11480
spec 22 17 11191
spec 16578 51 16579
subst 16568 16571 16569 16576 16580
subst 16568 16569 16560 16570 16581
s 42
= 1 16567
+ 42 0
s 16585
+ 16566 0
s 16587
= 16588 198
add0 42
law 16590
refl 16586
law 16592
subst 16589 16585 42 16591 16593
addS 42 0
law 16595
subst 16568 16586 16583 16594 16596
refl 16565
law 16598
subst 16584 16565 16583 16597 16599
= 16562 198
spec 6015 1 6016
refl 16561
law 16603
subst 16601 25 42 16602 16604
subst 16564 16583 16565 16600 16605
subst 16564 16565 16560 16582 16606
subst 16563 16561 16560 16607 16604
+ 3952 5
= 16609 1
+ 51 140
= 16611 236
refl 13706
law 16613
subst 16612 25 42 16602 16614
= 16350 6043
spec 13161 17 13162
spec 16616 1 16617
subst 16610 13706 16560 16615 16618
= 16552 13
refl 174
law 16621
subst 16620 173 5986 6031 16622
subst 16559 13705 16560 16619 16623
subst 16559 16560 16561 16608 16624
subst 16553 25 5 16558 16625
mp 175 16551 16626
intro 16627
mp 15851 1611 16628
intro 16629
gen 16630
mp 112 1611 16631
intro 16632
dne 16633
intro 16634
gen 16635
gen 16636
mp 181 16550 16637
intro 16638
spec 135 1 1611
+ 118 5
= 16641 18
= 6064 118
= 6063 117
imp 16643 16644
= 8660 8
= 8659 5
imp 16646 16647
all 16648
spec 40 118 1611
spec 16649 17 16650
spec 16645 5 16651
+ 6063 17
= 16653 1
+ 1 16566
+ 138 5
= 1 16656
= 16656 1
+ 5981 5
= 16659 1
+ 5 6014
spec 32 117 11498
+ 17 6063
= 16663 25
refl 11480
law 16665
subst 16664 118 6014 16166 16666
+ 5981 1
+ 17 133
= 16668 16669
spec 11149 117 11150
spec 16670 1 16671
subst 16660 11480 16661 16667 16672
subst 16660 16661 16655 16662 16673
= 16656 13
spec 3989 5 3990
refl 164
law 16677
subst 16675 140 16566 16676 16678
subst 16658 16577 16655 16674 16679
subst 16657 164 16655 16680 16678
+ 6014 5
+ 16088 17
= 16683 1
+ 1 140
+ 5 138
= 16686 8
refl 16685
law 16688
subst 16687 140 16566 16676 16689
+ 16088 1
= 16691 6046
spec 22 117 11191
spec 16692 5 16693
subst 16684 16685 16655 16690 16694
= 16653 42
refl 16641
law 16697
subst 16696 118 6014 16166 16698
subst 16654 16682 16655 16695 16699
subst 16654 16655 164 16681 16700
subst 16654 164 18 1611 16701
mp 16642 16652 16702
mp 119 16640 16703
intro 16704
mp 137 1611 16705
intro 16706
gen 16707
mp 167 1611 16708
intro 16709
dne 16710
intro 16711
gen 16712
gen 16713
gen 16714
mp 172 16639 16715
intro 16716
= 3893 151
imp 16718 89
all 16719
imp 16720 89
= 3905 1128
imp 16722 89
all 16723
imp 16724 89
+ 3800 1418
+ 1128 16726
= 16727 151
spec 16723 16726 1611
+ 3805 64
+ 3752 16730
= 16731 1048
= 1 11037
refl 495
law 16734
subst 16733 495 132 1611 16735
subst 2164 132 495 16736 2166
* 11037 5
+ 3805 16738
+ 3752 16739
* 11037 1
= 16740 16741
= 1 6063
refl 118
law 16744
subst 16743 118 17 1611 16745
subst 2205 17 118 16746 2207
= 16740 1
+ 3800 874
+ 5105 16749
+ 64 16750
* 495 118
* 11037 6063
= 1 16753
= 16753 1
+ 5 384
* 16756 6014
+ 17 532
* 16758 16088
= 16759 1
+ 64 3800
+ 5105 874
+ 16761 16762
+ 3443 3805
+ 927 7348
+ 16764 16765
= 16766 1
+ 3800 16762
+ 64 16768
+ 3805 16765
+ 3443 16770
= 16771 11876
+ 3805 11119
+ 927 3806
= 16773 16774
spec 14131 5105 14132
spec 16775 874 16776
refl 16769
law 16778
subst 16772 16768 16750 16777 16779
+ 16764 1
= 16781 16188
spec 11986 3800 11987
spec 16782 16762 16783
subst 16767 16769 16751 16780 16784
* 5 6014
* 384 6014
+ 16786 16787
* 17 16088
* 532 16088
+ 16789 16790
= 16791 1
+ 16761 16787
+ 16764 16790
= 16794 16781
= 16790 1
+ 1273 1128
+ 3057 3752
= 16798 1
+ 5105 1128
+ 927 3752
= 16801 11119
spec 11707 117 11708
refl 16800
law 16804
subst 16802 1128 874 16803 16805
+ 1 3752
= 16798 16807
refl 16797
law 16809
subst 16808 1273 5105 11709 16810
subst 16799 16800 16762 16806 16811
* 532 8
+ 3057 1669
= 16813 16814
* 539 8
+ 3472 1748
= 16816 16817
all 16818
spec 74 384 1611
spec 16819 1 16820
spec 16815 117 16821
subst 16796 16797 16762 16812 16822
refl 16793
law 16824
subst 16795 16787 16762 16823 16825
+ 1 16790
= 16791 16827
= 16789 1
+ 59 3800
+ 69 3805
= 16831 3807
refl 16830
law 16833
subst 16832 59 64 13206 16834
spec 11259 1 11260
spec 72 117 16836
subst 16829 16830 16761 16835 16837
refl 16788
law 16839
subst 16828 16786 16761 16838 16840
subst 16792 16793 16763 16826 16841
* 16758 1
+ 70 1669
= 16843 16844
* 140 1
+ 258 59
= 16846 16847
all 16848
spec 80 5 1611
spec 16849 384 16850
spec 16845 6014 16851
subst 16760 16788 16763 16842 16852
subst 16760 16763 16751 16785 16853
* 16756 118
* 16758 6063
= 16856 16843
refl 16855
law 16858
subst 16857 118 6014 16166 16859
* 1 6063
= 16753 16861
spec 11351 5 11352
refl 16752
law 16864
subst 16862 495 16756 16863 16865
subst 16755 16855 16757 16860 16866
subst 16755 16757 16751 16854 16867
subst 16754 16752 16751 16868 16865
+ 5105 3800
+ 64 16870
+ 874 16871
+ 927 3805
+ 3443 16873
+ 7348 16874
= 16875 1
+ 874 16870
+ 64 16877
+ 7348 16873
+ 3443 16879
= 16880 11876
= 16879 1
+ 874 3800
+ 5105 16883
+ 7348 3805
+ 927 16885
= 16886 11119
+ 7348 1
+ 1 7348
= 16888 16889
spec 15 874 1611
spec 16890 3800 16891
refl 16884
law 16893
subst 16887 16883 16749 16892 16894
+ 7348 11119
+ 927 16888
= 16896 16897
+ 7375 8
+ 7375 1
+ 5 16900
= 16899 16901
all 16902
spec 34 874 1611
spec 16903 5105 16904
spec 16898 3800 16905
subst 16882 16884 16750 16895 16906
refl 16878
law 16908
subst 16881 16877 16750 16907 16909
+ 7348 11876
+ 3443 16888
= 16911 16912
spec 16903 64 16904
spec 16913 16870 16914
subst 16876 16878 16751 16910 16915
* 495 1
+ 3800 16917
+ 874 16918
+ 7348 16739
= 16920 16888
= 16739 1
+ 64 5105
+ 3800 16923
+ 3443 927
+ 3805 16925
= 16926 1
+ 3800 5105
+ 64 16928
+ 3805 927
+ 3443 16930
= 16931 11876
spec 3808 5105 3809
refl 16929
law 16934
subst 16932 16928 16870 16933 16935
spec 16189 5105 16190
subst 16927 16929 16871 16936 16937
= 16739 3806
= 16738 1
* 16756 1
* 16758 5
= 16942 1
+ 59 1273
+ 69 3057
= 16945 1
+ 64 1273
+ 3443 3057
= 16948 11876
refl 16947
law 16950
subst 16949 1273 5105 11709 16951
= 16945 11713
refl 16944
law 16954
subst 16953 59 64 13206 16955
subst 16946 16947 16923 16952 16956
spec 16845 1 16851
subst 16943 16944 16923 16957 16958
= 16738 64
refl 16917
law 16961
subst 16960 495 16756 16863 16962
subst 16940 16941 16923 16959 16963
refl 16918
law 16965
subst 16939 16917 16923 16964 16966
subst 16922 16924 16871 16938 16967
refl 16919
law 16969
subst 16921 16918 16871 16968 16970
+ 1 16739
= 16740 16972
+ 1128 16918
refl 16974
law 16975
subst 16973 1128 874 16803 16976
subst 16748 16919 16872 16971 16977
subst 16748 16872 16751 16916 16978
subst 16748 16751 16752 16869 16979
subst 16742 118 17 16747 16980
subst 16732 495 132 16737 16981
mp 16728 16729 16982
intro 16983
mp 16725 1611 16984
intro 16985
gen 16986
mp 121 1611 16987
intro 16988
dne 16989
mp 16721 1611 16990
intro 16991
gen 16992
mp 136 1611 16993
intro 16994
dne 16995
intro 16996
intro 16997
gen 16998
gen 16999
gen 17000
gen 17001
mp 163 16717 17002
intro 17003
+ 5978 1
= 17005 138
imp 17006 89
all 17007
imp 17008 89
+ 1131 1
= 17010 5978
imp 17011 89
all 17012
imp 17013 89
+ 5978 8
= 17015 138
spec 17012 8 1611
+ 1131 18
= 17018 6014
+ 11037 1
= 17018 17020
= 17018 1
+ 5 6038
+ 1 17023
+ 495 118
+ 11037 6063
= 1 17026
= 17026 1
+ 16756 6014
+ 16758 16088
= 17030 1
+ 1 6038
+ 5 17032
spec 32 6038 11498
+ 384 6014
+ 5 17035
+ 532 16088
+ 17 17037
= 17038 25
= 17037 1
+ 1 5978
+ 5 1131
= 17042 8
spec 11351 117 11352
refl 17041
law 17045
subst 17043 5978 6038 17044 17046
+ 539 8
+ 5 1702
= 17048 17049
all 17050
spec 34 384 1611
spec 17051 1 17052
spec 6005 117 17053
subst 17040 17041 17032 17047 17054
refl 17036
law 17056
subst 17039 17035 17032 17055 17057
+ 16758 1
+ 17 1623
= 17059 17060
spec 11149 384 11150
spec 17061 6014 17062
subst 17031 17036 17033 17058 17063
subst 17031 17033 17024 17034 17064
+ 16756 118
+ 16758 6063
= 17067 17059
refl 17066
law 17069
subst 17068 118 6014 16166 17070
+ 1 6063
= 17026 17072
refl 17025
law 17074
subst 17073 495 16756 16863 17075
subst 17028 17066 17029 17071 17076
subst 17028 17029 17024 17065 17077
subst 17027 17025 17024 17078 17075
+ 6038 13
+ 132 532
+ 17081 11200
= 17082 1
+ 1 16756
+ 117 17084
+ 5 16758
+ 132 17086
= 17087 1
+ 117 16756
+ 1 17089
+ 132 16758
+ 5 17091
= 17092 8
+ 132 25
= 17094 16669
spec 11638 5 11639
spec 17095 384 17096
refl 17090
law 17098
subst 17093 17089 17023 17097 17099
spec 6047 16756 11646
subst 17088 17090 17024 17100 17101
+ 384 13
+ 117 17103
+ 532 11200
+ 132 17105
= 17106 133
= 17105 1
+ 1 495
+ 5 11037
= 17110 8
refl 17109
law 17112
subst 17111 495 16756 16863 17113
spec 6005 5 17053
subst 17108 17109 17084 17114 17115
refl 17104
law 17117
subst 17107 17103 17084 17116 17118
+ 17081 1
+ 132 1623
= 17120 17121
+ 495 1
= 17123 11635
all 17124
spec 23 117 1611
spec 17125 384 17126
spec 17122 13 17127
subst 17083 17104 17085 17119 17128
subst 17083 17085 17024 17102 17129
+ 6038 8
+ 17081 18
= 17132 17120
refl 17131
law 17134
subst 17133 8 13 11440 17135
+ 1 18
= 17018 17137
refl 17015
law 17139
subst 17138 5978 6038 17044 17140
subst 17022 17131 17080 17136 17141
subst 17022 17080 17024 17130 17142
subst 17022 17024 17025 17079 17143
subst 17021 118 17 16747 17144
subst 17019 495 132 16737 17145
mp 17016 17017 17146
intro 17147
mp 17014 1611 17148
intro 17149
gen 17150
mp 121 1611 17151
intro 17152
dne 17153
mp 17009 1611 17154
intro 17155
gen 17156
mp 136 1611 17157
intro 17158
dne 17159
intro 17160
intro 17161
gen 17162
gen 17163
gen 17164
gen 17165
mp 150 17004 17166
intro 17167
= 6045 17
spec 2495 8 1611
+ 384 18
= 17171 1
= 17171 13
= 1 8659
subst 17174 6063 117 1611 8785
subst 3507 117 6063 17175 3509
+ 1 16088
+ 8659 5
= 1 17178
= 17178 1
+ 8972 5
= 17181 1
+ 5 3988
spec 32 132 11498
+ 17 495
= 17185 25
spec 5994 1 5995
refl 6046
law 17188
subst 17186 133 3988 17187 17189
+ 8972 1
+ 17 1334
= 17191 17192
spec 11149 132 11150
spec 17193 1 17194
subst 17182 6046 17183 17190 17195
subst 17182 17183 17177 17184 17196
= 17178 13
spec 5994 5 5995
refl 6064
law 17200
subst 17198 6063 16088 17199 17201
subst 17180 16691 17177 17197 17202
subst 17179 6064 17177 17203 17201
+ 132 13
+ 384 11200
= 17206 1
+ 5 8659
= 17208 8
refl 17072
law 17210
subst 17209 6063 16088 17199 17211
spec 6006 1 6007
spec 11637 5 17213
subst 17207 17072 17177 17212 17214
= 17171 1334
refl 6045
law 17217
subst 17216 8 13 11440 17218
subst 17172 17205 17177 17215 17219
subst 17172 17177 6064 17204 17220
subst 17173 6063 117 17176 17221
subst 17172 118 17 16747 17222
mp 17169 17170 17223
intro 17224
mp 2497 1611 17225
intro 17226
gen 17227
mp 121 1611 17228
intro 17229
dne 17230
mp 1319 1611 17231
intro 17232
gen 17233
mp 121 1611 17234
intro 17235
dne 17236
intro 17237
intro 17238
gen 17239
gen 17240
gen 17241
mp 131 17168 17242
intro 17243
= 2985 1
spec 111 0 1611
= 5769 1
subst 17247 5 1 1611 13718
mp 17245 17246 17248
intro 17249
intro 17250
gen 17251
gen 17252
mp 116 17244 17253
intro 17254
= 2977 198
spec 105 51 1611
= 1 6
subst 17258 198 236 3006 16484
subst 2982 236 198 17259 2979
mp 17256 17257 17260
intro 17261
gen 17262
mp 108 17255 17263
intro 17264
spec 100 1 1611
spec 3 1 1611
mp 3 17266 17267
intro 17268
gen 17269
mp 103 17265 17270
intro 17271
= 2983 1
spec 95 0 1611
mp 17273 17274 2989
intro 17275
gen 17276
mp 98 17272 17277
intro 17278
spec 90 1 1611
mp 56 17280 2901
intro 17281
gen 17282
mp 93 17279 17283
intro 17284
* 69 198
* 17 226
= 17286 17287
imp 84 17288
all 17289
* 59 0
* 5 2371
= 17291 17292
ind 84
* 69 0
= 17295 1
* 17 0
= 17297 70
= 1 1515
refl 2371
law 17300
subst 17299 2371 0 2407 17301
refl 1515
law 17303
subst 17298 0 2371 17302 17304
= 1 17297
mul0 5
law 17307
subst 17306 1515 0 17308 17304
subst 1843 1515 17292 17305 17309
mul0 59
law 17311
subst 17296 0 17292 17310 17312
mp 17293 17294 17313
* 368 6
= 17315 1
+ 82 69
* 368 5
+ 17318 368
= 17319 1
+ 83 69
+ 14346 368
= 17322 1
+ 59 5
* 17 17324
+ 69 17
* 117 17326
= 17327 258
= 1 16062
mulS 5 1
law 17330
refl 226
law 17332
subst 17329 226 17324 17331 17333
refl 17325
law 17335
subst 17328 17324 226 17334 17336
= 1 17327
+ 69 1
* 117 17339
+ 14346 258
= 17340 17341
spec 12052 59 12053
spec 17342 5 17343
subst 17338 17325 17321 17344 17336
subst 17323 17325 17287 17337 17345
= 17319 13500
refl 17317
law 17348
subst 17347 82 83 1611 17349
subst 17320 17321 17287 17346 17350
mulS 69 1
law 17352
subst 17316 17317 17287 17351 17353
intro 17354
gen 17355
mp 17290 17314 17356
gen 17357
gen 17358
mp 87 17285 17359
intro 17360
+ 117 17
* 17362 5
= 17363 1
* 1 18
* 5 17362
= 17366 1
+ 1369 64
+ 3800 3443
= 17369 1
+ 70 64
+ 153 3443
+ 153 1
= 17372 17373
spec 66 1 1611
spec 65 5 17375
refl 17371
law 17377
subst 17374 64 59 17376 17378
= 17369 16142
spec 65 17 17375
refl 17368
law 17382
subst 17380 1369 70 17381 17383
subst 17370 17371 77 17379 17384
* 5 118
+ 3800 59
= 17386 17387
spec 73 17 11295
spec 17388 5 17389
subst 17367 17368 77 17385 17390
* 17362 1
* 1 17362
= 17392 17393
spec 66 18 1611
spec 17394 1 17395
subst 17364 17365 77 17391 17396
gen 17397
gen 17398
gen 17399
mp 81 17361 17400
intro 17401
* 17 16267
+ 69 225
= 17403 17404
imp 72 17405
all 17406
* 5 2983
+ 59 1515
= 17408 17409
ind 72
* 17 2985
= 17412 1
= 69 1
+ 59 0
+ 69 0
= 17416 17339
refl 17415
law 17418
subst 17417 0 1515 17309 17419
= 1 17416
add0 59
law 17422
subst 17421 17415 59 17423 17419
subst 17414 17415 17409 17420 17424
= 17412 70
refl 17408
law 17427
subst 17426 2983 1 2989 17428
subst 17413 59 17409 17425 17429
mp 17410 17411 17430
* 117 16282
= 17432 1
* 17 9
* 117 16280
= 17435 1
+ 68 17
* 117 18
+ 17438 117
= 17439 1
+ 71 17
+ 368 153
+ 17442 117
= 17443 1
+ 70 17
+ 69 17445
+ 153 117
+ 368 17447
+ 368 1
= 17448 17449
mulS 17 1
law 17451
subst 15982 225 17445 17452 15984
refl 17446
law 17454
subst 17450 17445 225 17453 17455
+ 17442 1
+ 368 17373
= 17457 17458
+ 5100 5
+ 17460 1
+ 5100 8
= 17461 17462
all 17463
spec 23 69 1611
spec 17464 70 17465
spec 17459 17 17466
subst 17444 17446 17404 17456 17467
= 17439 6014
refl 17437
law 17470
subst 17469 68 71 1611 17471
subst 17440 17441 17404 17468 17472
mulS 17 8
law 17474
subst 17436 17437 17404 17473 17475
= 17432 258
refl 17403
law 17478
subst 17477 16267 9 16285 17479
subst 17433 17434 17404 17476 17480
intro 17481
gen 17482
mp 17407 17431 17483
gen 17484
gen 17485
mp 75 17402 17486
intro 17487
= 226 15209
imp 65 17489
all 17490
= 2371 48
ind 65
= 1515 1
subst 2440 48 0 2438 2442
subst 17494 0 48 17495 2407
mp 17492 17493 17496
= 16062 1
= 17326 1
+ 64 5
* 6 17
= 1 17501
spec 62 1 1611
spec 61 5 17503
refl 15209
law 17505
subst 17502 15209 17500 17504 17506
= 17326 42
refl 17324
law 17509
subst 17508 59 64 1611 17510
subst 17499 17500 15209 17507 17511
subst 17498 17324 15209 17512 17331
intro 17513
gen 17514
mp 17491 17497 17515
gen 17516
mp 67 17488 17517
intro 17518
* 6 198
+ 226 198
= 17520 17521
imp 61 17522
all 17523
+ 2371 0
= 15328 17525
ind 61
= 15332 1
+ 1515 0
= 1 17529
add0 2371
law 17531
refl 17525
law 17533
subst 17530 17525 2371 17532 17534
subst 1843 2371 17525 17535 17302
subst 17528 0 17525 17536 15336
mp 17526 17527 17537
* 173 6
= 17539 1
+ 13945 173
= 17541 1
+ 60 6
+ 69 5
+ 17544 173
= 17545 1
+ 60 5
s 17547
+ 17544 17
s 17549
= 17550 1
+ 17324 1
s 17552
+ 17326 5
s 17554
= 17555 1
+ 17324 198
+ 17326 6
= 17558 16509
refl 17557
law 17560
subst 17559 17324 226 17334 17561
= 1 17558
addS 17324 1
law 17564
subst 17563 17557 17553 17565 17561
subst 17556 17557 17521 17562 17566
= 17550 198
+ 17544 1
+ 17339 5
= 17569 17570
+ 465 1
+ 17449 5
= 17572 17573
all 17574
spec 29 59 1611
spec 17575 1 17576
spec 17571 5 17577
refl 17548
law 17579
subst 17568 17547 17552 17578 17580
subst 17551 17553 17521 17567 17581
addS 60 5
law 17583
subst 17546 17548 17521 17582 17584
= 17541 16513
subst 17586 58 60 1611 15456
subst 17542 17543 17521 17585 17587
mulS 6 1
law 17589
subst 17540 15454 17521 17588 17590
intro 17591
gen 17592
mp 17524 17538 17593
gen 17594
mp 63 17519 17595
intro 17596
* 51 198
= 17598 198
imp 56 17599
all 17600
* 51 0
= 17602 0
ind 56
mul0 51
law 17605
mp 17603 17604 17606
* 51 6
= 17608 1
+ 55 51
+ 739 51
= 17611 1
+ 55 0
s 17613
+ 739 0
s 17615
= 17616 1
subst 2999 55 1 1611 3001
= 17616 198
add0 55
law 17620
refl 17614
law 17622
subst 17619 17613 55 17621 17623
subst 17617 2967 198 17618 17624
addS 55 0
law 17626
subst 17612 17614 198 17625 17627
mulS 51 1
law 17629
subst 17609 17610 198 17628 17630
intro 17631
gen 17632
mp 17601 17607 17633
mp 57 17597 17634
intro 17635
= 11242 1
+ 2371 1
+ 1515 5
= 17639 1
= 17639 13
refl 17638
law 17642
subst 17641 2371 0 2407 17643
subst 17640 2 1 17267 17644
mulS 1 0
law 17646
subst 17637 17638 1 17645 17647
gen 17648
mp 54 17636 17649
intro 17650
* 0 198
= 17652 0
imp 49 17653
all 17654
* 0 0
= 17656 0
ind 49
mul0 0
law 17659
mp 17657 17658 17660
* 0 6
= 17662 1
+ 48 0
+ 2439 0
= 17665 1
add0 48
law 17667
subst 17666 48 0 1611 17668
mulS 0 1
law 17670
subst 17663 17664 0 17669 17671
intro 17672
gen 17673
mp 17655 17661 17674
mp 50 17651 17675
intro 17676
= 118 25
imp 17678 6492
= 133 8
imp 17680 15995
all 17681
spec 40 17 1611
spec 17682 5 17683
spec 17679 1 17684
= 140 1
= 16566 1
spec 14 5 2978
subst 17687 13 8 17688 1611
subst 17686 42 8 17689 16602
mp 36 17685 17690
intro 17691
gen 17692
gen 17693
gen 17694
mp 47 17677 17695
intro 17696
+ 17 198
= 17698 16267
imp 17699 37
imp 38 17700
all 17701
= 2985 2983
imp 17703 109
ind 38
subst 17247 2983 1 2989 1611
subst 2405 2985 1 17706 16525
intro 17707
mp 17704 17705 17708
= 16561 9
inj 25 8
law 17711
+ 117 6
= 17713 1
subst 17714 16267 9 16285 1611
= 1 17713
addS 17 1
law 17717
refl 17698
law 17719
subst 17716 17698 16561 17718 17720
subst 16564 17698 9 17715 17721
mp 17710 17712 17722
mp 36 1611 17723
intro 17724
intro 17725
gen 17726
mp 17702 17709 17727
gen 17728
gen 17729
mp 41 17697 17730
intro 17731
+ 117 18
= 17733 1
+ 17362 5
= 17735 1
+ 11200 1
+ 17 117
+ 17738 1
= 17739 11903
spec 11149 17 11150
spec 17740 1 17741
= 17735 13
spec 6015 5 6016
refl 19
law 17745
subst 17743 18 11200 17744 17746
subst 17736 17737 31 17742 17747
= 1 17735
+ 17362 1
= 17750 11902
spec 6066 5 6067
spec 17751 1 17752
subst 17749 19 20 17753 17746
subst 17734 19 31 17748 17754
gen 17755
gen 17756
gen 17757
mp 35 17732 17758
intro 17759
+ 17 13
+ 140 17
= 1 17762
spec 6066 1 6067
spec 11148 5 17764
refl 26
law 17766
subst 17763 26 17761 17765 17767
= 17733 118
refl 20
law 17770
subst 17769 8 13 11440 17771
subst 17734 17761 26 17768 17772
subst 17736 20 26 17773 17753
gen 17774
gen 17775
gen 17776
mp 30 17760 17777
intro 17778
+ 18 198
+ 17 16267
= 17780 17781
imp 21 17782
all 17783
+ 8 0
+ 5 2983
= 17785 17786
ind 21
+ 18 0
= 17789 1
= 18 25
= 1 2985
refl 2983
law 17793
subst 17792 2983 1 2989 17794
refl 8
law 17796
subst 17791 1 2983 17795 17797
add0 8
law 17799
subst 17790 8 17786 17798 17800
mp 17787 17788 17801
+ 17362 6
= 17803 1
s 19
s 17735
= 17806 1
s 20
s 17733
= 17809 1
+ 17 9
+ 117 16280
= 17812 118
refl 17811
law 17814
subst 17813 9 16267 16288 17815
= 1 17812
addS 17 8
law 17818
subst 17817 17811 17808 17819 17815
subst 17810 17811 17781 17816 17820
= 17806 198
refl 17805
law 17823
subst 17822 19 20 1611 17824
subst 17807 17808 17781 17821 17825
addS 18 1
law 17827
subst 17804 17805 17781 17826 17828
intro 17829
gen 17830
mp 17784 17802 17831
gen 17832
gen 17833
mp 24 17779 17834
intro 17835
= 16267 13689
imp 14 17837
all 17838
= 2983 2
ind 14
+ 0 5
= 1 17842
refl 2
law 17844
subst 17843 2 1 17267 17845
subst 17245 1 2 17846 2989
mp 17840 17841 17847
s 13
= 1 13692
spec 11 1 1611
spec 10 5 17851
subst 17850 13689 17849 17852 13739
= 16280 198
refl 9
law 17855
subst 17854 8 13 1611 17856
subst 16281 17849 13689 17853 17857
subst 16521 9 13689 17858 16285
intro 17859
gen 17860
mp 17839 17848 17861
gen 17862
mp 16 17836 17863
intro 17864
+ 6 198
s 16267
= 17866 17867
imp 10 17868
all 17869
+ 198 0
= 17871 2984
ind 10
+ 6 0
= 17874 1
subst 16462 1 2983 17795 16484
add0 198
law 17877
subst 17875 198 2984 17876 17878
mp 17872 17873 17879
+ 173 6
= 17881 1
s 7
s 13695
= 17884 1
s 9
s 16280
= 17887 198
refl 17886
law 17889
subst 17888 9 16267 16288 17890
= 17884 198
refl 17883
law 17893
subst 17892 7 9 1611 17894
subst 17885 17886 17867 17891 17895
addS 6 1
law 17897
subst 17882 17883 17867 17896 17898
intro 17899
gen 17900
mp 17870 17880 17901
gen 17902
mp 12 17865 17903
intro 17904
+ 0 198
= 17906 198
imp 3 17907
all 17908
+ 0 0
= 17910 0
ind 3
add0 0
law 17913
mp 17911 17912 17914
+ 0 6
= 17916 1
s 2
s 17842
= 17919 198
refl 17918
law 17921
subst 17920 2 1 1611 17922
addS 0 1
law 17924
subst 17917 17918 198 17923 17925
intro 17926
gen 17927
mp 17909 17915 17928
mp 4 17905 17929"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → (((n1 = 0) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n1) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → (((n1 = 0) → False) → ((∀ n3 : Nat, ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n1))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n1 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → (∃ n4 : Nat, ((n2 + n4) = n3)))) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 * n4) = n1))))))))))) :=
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
