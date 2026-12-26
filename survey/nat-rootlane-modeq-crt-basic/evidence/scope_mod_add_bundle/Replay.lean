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
  peanis_table% "v n6
v n5
* 0 1
v n2
+ 2 3
v n8
= 4 5
v n4
* 0 7
v n1
+ 8 9
v n7
= 10 11
v n3
* 0 13
v n0
+ 14 15
+ 5 11
= 16 17
s 13
+ 19 15
= 20 11
bot
imp 21 22
all 23
imp 24 22
s 3
+ 26 15
= 27 11
imp 28 22
all 29
imp 30 22
s 9
+ 32 15
= 33 11
imp 34 22
all 35
imp 36 22
+ 13 3
s 38
+ 39 15
= 40 11
imp 41 22
all 42
imp 43 22
+ 3 9
= 15 45
imp 44 46
imp 37 47
imp 31 48
imp 25 49
imp 18 50
imp 12 51
imp 6 52
all 53
all 54
all 55
all 56
all 57
all 58
all 59
all 60
all 61
+ 11 15
= 63 38
imp 64 22
all 65
imp 66 22
+ 0 15
= 68 45
imp 67 69
imp 37 70
imp 31 71
imp 25 72
imp 18 73
imp 12 74
imp 6 75
all 76
all 77
all 78
all 79
all 80
all 81
all 82
all 83
all 84
imp 85 22
imp 62 86
imp 87 22"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 8 6
imp 90 80
all 91
imp 92 80
all 93
= 5 1
= 25 5
imp 96 80
all 97
imp 98 80
imp 95 99
all 100
all 101
v n3
+ 103 1
= 104 17
imp 105 80
all 106
imp 107 80
= 104 5
imp 109 80
all 110
imp 111 80
imp 99 112
imp 108 113
all 114
all 115
all 116
v n4
+ 118 1
= 119 103
imp 120 80
all 121
imp 122 80
+ 118 17
+ 124 1
+ 103 5
= 125 126
imp 127 80
all 128
imp 129 80
imp 99 130
imp 123 131
all 132
all 133
all 134
all 135
* 118 17
+ 137 1
* 103 5
= 138 139
imp 140 80
all 141
imp 142 80
imp 99 143
imp 123 144
all 145
all 146
all 147
all 148
+ 126 1
= 150 18
imp 151 80
all 152
imp 153 80
imp 154 108
all 155
all 156
all 157
s 17
+ 159 1
= 160 6
imp 161 80
all 162
imp 163 80
imp 99 164
all 165
all 166
= 7 5
imp 168 80
all 169
imp 170 80
imp 171 80
all 172
= 160 5
imp 174 80
all 175
imp 176 80
imp 95 80
imp 177 178
all 179
all 180
= 1 0
imp 182 80
s 1
= 5 184
imp 185 80
all 186
imp 187 80
imp 183 188
all 189
imp 99 80
= 8 17
imp 192 80
all 193
imp 194 80
imp 191 195
all 196
all 197
imp 178 177
imp 99 199
all 200
all 201
imp 195 95
imp 99 203
all 204
all 205
+ 51 1
= 207 5
imp 208 80
all 209
imp 210 80
imp 211 188
all 212
= 7 17
imp 214 80
all 215
imp 216 80
imp 191 217
all 218
all 219
s 118
+ 221 1
v n5
s 223
= 222 224
imp 225 80
all 226
imp 227 80
* 221 5
+ 229 103
= 230 223
* 221 1
+ 232 17
= 233 223
imp 234 195
imp 231 235
imp 228 236
all 237
all 238
all 239
all 240
all 241
all 242
s 103
+ 244 1
= 245 223
imp 246 80
all 247
imp 248 80
* 118 103
+ 250 17
= 251 223
imp 252 80
imp 249 253
imp 254 80
= 7 223
imp 256 80
all 257
imp 258 80
* 118 5
+ 260 1
= 261 223
imp 262 80
imp 259 263
imp 264 80
= 103 5
= 17 1
imp 267 80
imp 266 268
imp 269 80
imp 265 270
imp 255 271
all 272
all 273
all 274
all 275
all 276
all 277
v n6
* 279 223
+ 280 17
v n8
= 281 282
* 279 118
+ 284 5
v n7
= 285 286
* 279 103
+ 288 1
+ 282 286
= 289 290
= 245 286
imp 292 80
all 293
imp 294 80
= 160 286
imp 296 80
all 297
imp 298 80
= 7 286
imp 300 80
all 301
imp 302 80
+ 103 17
s 304
+ 305 1
= 306 286
imp 307 80
all 308
imp 309 80
= 1 18
imp 310 311
imp 303 312
imp 299 313
imp 295 314
imp 291 315
imp 287 316
imp 283 317
all 318
all 319
all 320
all 321
all 322
all 323
all 324
all 325
all 326
= 222 103
imp 328 80
all 329
imp 330 80
s 124
+ 332 1
= 333 126
imp 334 80
all 335
imp 336 80
imp 99 337
imp 331 338
all 339
all 340
all 341
all 342
= 245 118
imp 344 80
all 345
imp 346 80
= 160 118
imp 348 80
all 349
imp 350 80
= 104 18
= 7 118
imp 353 80
all 354
imp 355 80
imp 352 356
imp 351 357
imp 347 358
all 359
all 360
all 361
all 362
+ 286 1
= 364 304
imp 365 80
all 366
imp 367 80
+ 279 1
= 369 18
imp 368 370
imp 303 371
imp 299 372
imp 295 373
imp 291 374
imp 287 375
imp 283 376
all 377
all 378
all 379
all 380
all 381
all 382
all 383
all 384
all 385
hyp
mp 327 387 387
mp 386 388 387
intro 389
intro 390
+ 286 5
= 392 304
+ 282 17
= 394 1
+ 282 1
= 394 396
+ 279 223
s 398
= 118 399
imp 400 178
= 7 282
imp 402 80
all 403
imp 404 80
* 286 399
+ 406 1
v n9
+ 408 282
= 407 409
imp 410 80
imp 405 411
imp 412 80
= 160 282
imp 414 80
all 415
imp 416 80
* 286 118
+ 418 5
= 419 409
imp 420 80
imp 417 421
imp 422 80
= 245 408
imp 424 80
all 425
imp 426 80
* 282 223
+ 428 17
v n10
+ 430 408
= 429 431
imp 432 80
imp 427 433
imp 434 80
= 7 408
imp 436 80
all 437
imp 438 80
+ 286 279
s 440
* 282 441
+ 442 1
= 443 431
imp 444 80
imp 439 445
imp 446 80
= 223 441
imp 448 268
imp 449 80
imp 447 450
imp 435 451
= 222 430
imp 453 80
all 454
imp 455 80
* 408 279
+ 457 103
v n11
+ 459 430
= 458 460
imp 461 80
imp 456 462
imp 463 80
= 7 430
imp 465 80
all 466
imp 467 80
* 408 5
+ 469 1
= 470 460
imp 471 80
imp 468 472
imp 473 80
= 279 5
= 103 1
imp 476 80
imp 475 477
imp 478 80
imp 474 479
imp 464 480
all 481
= 245 459
imp 483 80
all 484
imp 485 80
* 430 286
+ 487 17
v n12
+ 489 459
= 488 490
imp 491 80
imp 486 492
imp 493 80
= 7 459
imp 495 80
all 496
imp 497 80
* 430 5
+ 499 1
= 500 490
imp 501 80
imp 498 502
imp 503 80
= 286 5
imp 505 268
imp 506 80
imp 504 507
imp 494 508
all 509
all 510
= 245 489
imp 512 80
all 513
imp 514 80
* 459 103
+ 516 17
v n13
+ 518 489
= 517 519
imp 520 80
imp 515 521
imp 522 80
= 7 489
imp 524 80
all 525
imp 526 80
* 459 5
+ 528 1
= 529 519
imp 530 80
imp 527 531
imp 532 80
imp 533 270
imp 523 534
all 535
all 536
all 537
v n14
+ 539 518
= 251 540
imp 541 80
imp 249 542
imp 543 80
= 261 540
imp 545 80
imp 259 546
imp 547 80
imp 548 270
imp 544 549
all 550
all 551
all 552
all 553
spec 277 409 387
spec 554 286 555
spec 538 118 556
spec 511 5 557
spec 482 399 558
spec 452 1 559
mp 417 387 387
mp 420 561 387
intro 562
mp 423 560 563
= 245 282
imp 565 80
all 566
imp 567 80
= 222 282
imp 569 80
all 570
imp 571 80
+ 224 1
= 573 408
imp 574 80
all 575
imp 576 80
= 222 408
imp 578 80
all 579
imp 580 80
+ 118 103
= 396 582
imp 583 439
imp 581 584
imp 577 585
s 279
+ 587 1
= 588 430
imp 589 80
all 590
imp 591 80
= 160 430
imp 593 80
all 594
imp 595 80
+ 408 1
+ 223 5
= 597 598
imp 599 468
imp 596 600
imp 592 601
all 602
= 160 459
imp 604 80
all 605
imp 606 80
+ 430 1
= 608 18
imp 609 498
imp 607 610
imp 486 611
all 612
all 613
spec 362 286 387
spec 614 103 615
spec 603 17 616
spec 586 1 617
mp 572 618 387
mp 568 619 387
mp 365 620 387
mp 405 387 621
+ 442 5
= 623 1
* 286 398
+ 625 364
* 282 440
+ 282 5
+ 627 628
= 629 1
+ 625 304
+ 627 582
= 632 1
* 286 279
+ 634 103
* 286 223
+ 636 17
+ 635 637
* 282 286
+ 639 118
* 282 279
+ 641 103
+ 640 642
= 643 1
+ 408 637
+ 430 642
= 646 608
refl 645
law 648
subst 647 637 282 387 649
+ 1 642
= 643 651
refl 638
law 653
subst 652 635 408 387 654
subst 644 645 409 650 655
* 223 286
* 279 286
+ 657 658
+ 103 659
+ 17 660
= 1 643
+ 103 658
+ 17 657
+ 663 664
* 286 282
+ 118 666
* 279 282
+ 103 668
+ 667 669
= 670 1
+ 17 659
+ 103 672
+ 118 104
+ 103 119
= 674 675
+ 223 8
+ 223 1
+ 5 678
= 677 679
all 680
spec 34 103 387
spec 681 17 682
spec 676 659 683
+ 658 664
+ 103 685
+ 666 669
+ 118 687
= 688 119
= 687 1
+ 658 657
+ 17 691
+ 666 668
+ 103 693
= 694 104
+ 666 1
+ 1 666
= 696 697
spec 15 658 387
spec 698 657 699
refl 692
law 701
subst 695 691 659 700 702
+ 666 104
+ 103 696
= 704 705
* 282 408
+ 707 8
+ 707 1
+ 5 709
= 708 710
all 711
spec 34 658 387
spec 712 17 713
spec 706 657 714
subst 690 692 672 703 715
refl 686
law 717
subst 689 685 672 716 718
+ 667 1
+ 118 696
= 720 721
+ 598 1
= 723 677
all 724
spec 23 103 387
spec 725 658 726
spec 722 664 727
subst 671 686 673 719 728
subst 671 673 661 684 729
+ 663 637
+ 667 642
= 732 720
= 642 1
+ 657 17
+ 668 1
+ 1 668
= 736 737
spec 15 657 387
spec 738 17 739
+ 1 103
= 642 741
* 282 1
* 1 282
= 743 744
spec 63 286 387
spec 745 223 746
refl 637
law 748
subst 742 636 657 747 749
subst 734 735 664 740 750
refl 731
law 752
subst 733 637 664 751 753
= 640 1
+ 658 103
spec 698 103 699
+ 1 118
= 640 758
spec 745 279 746
refl 635
law 761
subst 759 634 658 760 762
subst 755 756 663 757 763
subst 652 635 663 764 654
subst 644 731 665 754 765
subst 644 665 661 730 766
subst 662 638 661 767 654
+ 17 103
+ 659 769
+ 668 666
+ 103 118
+ 771 772
= 773 1
+ 17 663
+ 657 775
+ 103 667
+ 668 777
= 778 1
+ 657 663
+ 17 780
+ 668 667
+ 103 782
= 783 104
+ 668 119
+ 118 736
= 785 786
* 286 408
+ 788 8
+ 788 1
+ 5 790
= 789 791
all 792
spec 34 657 387
spec 793 103 794
spec 787 658 795
refl 781
law 797
subst 784 780 660 796 798
+ 668 104
+ 103 736
= 800 801
spec 793 17 794
spec 802 663 803
subst 779 781 661 799 804
+ 658 769
+ 657 806
+ 666 772
+ 668 808
= 809 736
= 808 1
+ 17 756
+ 666 118
+ 103 813
= 814 104
refl 812
law 816
subst 815 756 663 757 817
spec 706 103 714
subst 811 812 775 818 819
refl 807
law 821
subst 810 806 775 820 822
+ 771 1
+ 668 696
= 824 825
+ 788 5
+ 827 1
= 828 789
all 829
spec 23 657 387
spec 830 658 831
spec 826 769 832
subst 774 807 776 823 833
subst 774 776 661 805 834
+ 659 304
+ 771 582
= 837 824
= 119 758
spec 15 103 387
spec 839 17 840
refl 836
law 842
subst 838 304 769 841 843
+ 1 582
= 632 845
= 627 1
+ 223 279
* 286 848
+ 279 286
* 282 850
= 851 1
+ 636 634
+ 641 639
= 854 1
+ 657 634
+ 668 639
= 857 736
refl 856
law 859
subst 858 634 658 760 860
+ 1 639
= 854 862
refl 853
law 864
subst 863 636 657 747 865
subst 855 856 659 861 866
* 282 369
+ 641 743
= 868 869
* 408 8
* 408 1
+ 469 872
= 871 873
all 874
spec 71 286 387
spec 875 223 876
spec 870 279 877
subst 852 853 659 867 878
= 627 743
+ 1 286
= 364 881
spec 15 279 387
spec 882 223 883
refl 625
law 885
subst 880 398 848 884 886
subst 847 849 659 879 887
refl 631
law 889
subst 846 625 659 888 890
subst 633 836 770 844 891
subst 633 770 661 835 892
subst 633 661 638 768 893
subst 633 638 409 656 894
+ 627 1
= 629 896
refl 626
law 898
subst 897 364 304 387 899
subst 630 631 409 895 900
+ 658 286
+ 657 902
+ 1 903
= 1 629
+ 659 881
+ 5 282
+ 771 907
= 908 1
+ 1 902
+ 657 910
+ 668 8
+ 5 736
= 912 913
spec 793 1 794
spec 914 902 915
+ 658 881
+ 657 917
+ 666 907
+ 668 919
= 920 736
+ 666 8
+ 5 696
= 922 923
spec 712 1 713
spec 924 286 925
refl 918
law 927
subst 921 917 910 926 928
spec 826 881 832
subst 909 918 911 929 930
subst 909 911 904 916 931
+ 659 364
+ 771 628
= 934 824
+ 1 282
= 396 936
spec 15 286 387
spec 937 1 938
refl 933
law 940
subst 935 364 881 939 941
+ 1 628
= 629 943
subst 944 625 659 888 899
subst 630 933 906 942 945
subst 630 906 904 932 946
subst 905 626 904 947 899
+ 903 1
+ 666 282
+ 668 950
+ 951 5
= 952 1
+ 902 1
+ 657 954
+ 950 5
+ 668 956
= 957 736
= 956 1
+ 658 364
+ 666 628
= 961 696
refl 960
law 963
subst 962 364 881 939 964
+ 950 1
+ 666 396
= 966 967
+ 707 5
+ 969 1
= 970 708
all 971
spec 23 658 387
spec 972 286 973
spec 968 1 974
subst 959 960 917 965 975
subst 959 917 910 926 976
refl 955
law 978
subst 958 954 910 977 979
+ 951 1
+ 668 966
= 981 982
spec 830 902 831
spec 983 1 984
subst 953 955 911 980 985
subst 953 911 904 916 986
= 623 13
= 442 1
+ 51 848
* 286 990
+ 51 850
* 282 992
= 993 1
+ 286 659
+ 282 771
= 996 1
+ 286 658
+ 657 998
+ 282 666
+ 668 1000
= 1001 736
spec 937 658 938
refl 999
law 1004
subst 1002 998 902 1003 1005
+ 282 736
+ 668 396
= 1007 1008
+ 408 8
+ 5 597
= 1010 1011
all 1012
spec 34 286 387
spec 1013 657 1014
spec 1009 658 1015
subst 997 999 903 1006 1016
* 286 51
+ 1018 849
* 282 51
+ 1020 851
= 1021 1
+ 286 849
+ 282 851
= 1024 396
refl 1023
law 1026
subst 1025 849 659 879 1027
+ 1 851
= 1021 1029
spec 53 286 387
refl 1019
law 1032
subst 1030 1018 286 1031 1033
subst 1022 1023 995 1028 1034
* 282 207
+ 1020 743
= 1036 1037
spec 875 51 876
spec 1038 848 1039
subst 994 1019 995 1035 1040
subst 994 995 903 1017 1041
= 442 743
= 441 1
+ 848 51
+ 850 51
= 1046 1
+ 51 279
+ 223 1048
+ 279 207
+ 51 369
= 1050 1051
+ 286 8
+ 5 364
= 1053 1054
all 1055
spec 34 223 387
spec 1056 51 1057
spec 1052 279 1058
+ 279 51
+ 223 1060
+ 286 51
+ 279 1062
= 1063 369
spec 882 51 883
refl 1061
law 1066
subst 1064 1060 1048 1065 1067
+ 850 1
+ 279 364
= 1069 1070
+ 392 1
= 1072 1053
all 1073
spec 23 223 387
spec 1074 279 1075
spec 1071 51 1076
subst 1047 1061 1049 1068 1077
subst 1047 1049 990 1059 1078
s 848
= 1 1046
+ 848 0
s 1082
+ 850 0
s 1084
= 1085 184
add0 848
law 1087
refl 1083
law 1089
subst 1086 1082 848 1088 1090
addS 848 0
law 1092
subst 1047 1083 1080 1091 1093
refl 1045
law 1095
subst 1081 1045 1080 1094 1096
= 441 184
refl 399
law 1099
subst 1098 398 848 884 1100
subst 1044 1080 1045 1097 1101
subst 1044 1045 990 1079 1102
refl 406
law 1104
subst 1043 399 990 1103 1105
subst 989 991 903 1042 1106
refl 407
law 1108
subst 988 406 903 1107 1109
subst 624 949 904 987 1110
subst 624 904 626 948 1111
subst 624 626 409 901 1112
mp 410 622 1113
intro 1114
mp 413 564 1115
mp 95 387 387
intro 1117
intro 1118
mp 401 1116 1119
intro 1120
dne 1121
refl 392
law 1123
subst 397 5 1 1122 1124
subst 395 364 304 387 1125
mp 393 387 1126
intro 1127
gen 1128
mp 367 387 1129
intro 1130
dne 1131
intro 1132
intro 1133
intro 1134
intro 1135
intro 1136
intro 1137
intro 1138
gen 1139
gen 1140
gen 1141
gen 1142
gen 1143
gen 1144
gen 1145
gen 1146
gen 1147
mp 386 391 1148
intro 1149
+ 6 118
+ 1151 1
+ 118 118
= 1152 1153
imp 1154 80
all 1155
imp 1156 80
+ 159 5
+ 1158 1
= 1159 598
imp 1160 80
all 1161
imp 1162 80
= 160 223
imp 1164 80
all 1165
imp 1166 80
imp 1163 1167
+ 244 5
+ 1169 1
= 1170 18
imp 1171 80
all 1172
imp 1173 80
= 245 17
imp 1175 80
all 1176
imp 1177 80
imp 1174 1178
all 1179
spec 157 184 387
spec 1180 103 1181
spec 1168 103 1182
+ 118 5
s 1184
+ 1185 1
= 1186 1153
imp 1187 80
all 1188
imp 1189 80
= 1152 1185
imp 1191 80
all 1192
imp 1193 80
+ 159 223
+ 1195 1
+ 223 17
s 1197
= 1196 1198
imp 1199 80
all 1200
imp 1201 80
+ 1198 1
= 1203 5
imp 1204 80
all 1205
imp 1206 80
= 1196 5
imp 1208 80
all 1209
imp 1210 80
imp 1207 1211
imp 1202 1212
+ 103 103
+ 244 279
+ 1215 1
= 1216 17
imp 1217 80
all 1218
imp 1219 80
= 1216 5
imp 1221 80
all 1222
imp 1223 80
imp 99 1224
imp 1220 1225
all 1226
s 104
+ 184 103
spec 116 1229 387
spec 1227 1228 1230
spec 1213 1214 1231
= 1229 1228
= 1151 1
imp 1234 1211
spec 101 1229 387
spec 1235 1228 1236
+ 51 741
= 1 1185
= 1185 1
+ 741 51
+ 5 118
+ 1242 51
= 1243 1
+ 51 103
+ 1 1245
+ 5 207
+ 51 8
= 1247 1248
spec 34 1 387
spec 33 51 1250
spec 1249 103 1251
+ 103 51
+ 1 1253
+ 118 51
+ 5 1255
= 1256 8
spec 839 51 840
refl 1254
law 1259
subst 1257 1253 1245 1258 1260
+ 1242 1
+ 5 119
= 1262 1263
spec 23 1 387
spec 22 103 1265
spec 1264 51 1266
subst 1244 1254 1246 1261 1267
subst 1244 1246 1238 1252 1268
s 741
= 1 1243
+ 741 0
s 1272
+ 1242 0
s 1274
= 1275 184
add0 741
law 1277
refl 1273
law 1279
subst 1276 1272 741 1278 1280
addS 741 0
law 1282
subst 1244 1273 1270 1281 1283
refl 1241
law 1285
subst 1271 1241 1270 1284 1286
= 1185 184
spec 839 1 840
refl 1228
law 1290
subst 1288 104 741 1289 1291
subst 1240 1270 1241 1287 1292
subst 1240 1241 1238 1269 1293
subst 1239 1228 1238 1294 1291
+ 207 103
+ 51 5
+ 1297 1
= 1298 1248
all 1299
spec 23 51 387
spec 1300 1 1301
spec 1299 103 1302
= 1151 758
= 6 1
+ 1 51
spec 15 1 387
spec 14 51 1307
+ 5 51
= 1 1309
= 1309 1
+ 1 0
s 1312
+ 5 0
s 1314
= 1315 184
add0 1
law 1317
refl 1313
law 1319
subst 1316 1312 1 1318 1320
addS 1 0
law 1322
subst 1311 1313 184 1321 1323
refl 1306
law 1325
subst 1310 1306 184 1324 1326
subst 1305 1306 207 1308 1327
refl 1229
law 1329
subst 1304 184 207 1328 1330
subst 1234 1296 1238 1303 1331
subst 1234 1238 1228 1295 1332
mp 1233 1237 1333
mp 1194 1232 1334
+ 1153 1
= 1336 1153
imp 1337 80
all 1338
imp 1339 80
+ 223 223
= 1203 1341
imp 1342 80
all 1343
imp 1344 80
+ 1341 1
= 1346 5
imp 1347 80
all 1348
imp 1349 80
imp 1350 1207
imp 1345 1351
+ 279 103
s 1353
+ 1354 1
= 1355 17
imp 1356 80
all 1357
imp 1358 80
= 1355 5
imp 1360 80
all 1361
imp 1362 80
imp 99 1363
imp 1359 1364
all 1365
spec 116 1228 387
spec 1366 1214 1367
spec 1352 1214 1368
= 7 1341
imp 1370 80
all 1371
imp 1372 80
= 1 1184
refl 104
law 1375
subst 1374 104 18 387 1376
= 25 118
imp 1378 80
all 1379
imp 1380 80
= 222 223
imp 1382 80
all 1383
imp 1384 80
s 582
+ 1386 1
= 1387 598
imp 1388 80
all 1389
imp 1390 80
imp 112 1391
imp 1385 1392
= 573 279
imp 1394 80
all 1395
imp 1396 80
+ 279 5
= 1203 1398
imp 1399 80
all 1400
imp 1401 80
imp 99 1402
imp 1397 1403
all 1404
= 588 103
imp 1406 80
all 1407
imp 1408 80
+ 279 17
s 1410
+ 1411 1
= 1412 126
imp 1413 80
all 1414
imp 1415 80
imp 99 1416
imp 1409 1417
all 1418
all 1419
spec 342 17 387
spec 1420 103 1421
spec 1405 5 1422
spec 1393 103 1423
mp 347 1424 387
= 25 159
imp 1426 80
all 1427
imp 1428 80
= 104 244
imp 1430 80
all 1431
imp 1432 80
= 245 5
imp 1434 80
all 1435
imp 1436 80
imp 1437 112
imp 1433 1438
= 119 17
imp 1440 80
all 1441
imp 1442 80
= 119 5
imp 1444 80
all 1445
imp 1446 80
imp 99 1447
imp 1443 1448
all 1449
spec 116 5 387
spec 1450 6 1451
spec 1439 103 1452
spec 93 5 387
mp 1429 1453 1454
mp 351 1455 387
mp 1381 1425 1456
subst 1373 18 104 1377 1457
mp 1190 1369 1458
= 1214 1214
= 1153 1
imp 1461 1350
spec 101 1214 387
spec 1462 1214 1463
refl 1214
law 1465
mp 1460 1464 1466
mp 1340 1459 1467
mp 1190 1335 1468
mp 1157 1183 1469
intro 1470
intro 1471
intro 1472
gen 1473
gen 1474
gen 1475
gen 1476
mp 363 1150 1477
intro 1478
+ 221 17
+ 1480 1
= 1481 126
imp 1482 80
all 1483
imp 1484 80
= 333 1480
imp 1486 80
all 1487
imp 1488 80
+ 223 103
s 1490
+ 1491 1
+ 224 103
= 1492 1493
imp 1494 80
all 1495
imp 1496 80
+ 1493 1
= 1498 5
imp 1499 80
all 1500
imp 1501 80
= 1492 5
imp 1503 80
all 1504
imp 1505 80
imp 1502 1506
imp 1497 1507
+ 279 118
s 1509
+ 1510 1
= 1511 17
imp 1512 80
all 1513
imp 1514 80
= 1511 5
imp 1516 80
all 1517
imp 1518 80
imp 99 1519
imp 1515 1520
all 1521
s 126
spec 116 1523 387
spec 1522 1169 1524
spec 1508 25 1525
= 1523 1169
= 332 1
imp 1528 1506
spec 101 1523 387
spec 1529 1169 1530
= 1 1480
s 119
= 222 1533
spec 11 103 387
spec 1534 5 1535
refl 1169
law 1537
subst 1532 1169 1523 1536 1538
mp 1527 1531 1539
mp 1489 1526 1540
= 573 118
imp 1542 80
all 1543
imp 1544 80
= 1498 1184
imp 1546 80
all 1547
imp 1548 80
imp 112 1549
imp 1545 1550
= 588 223
imp 1552 80
all 1553
imp 1554 80
+ 587 17
+ 1556 1
= 1557 598
imp 1558 80
all 1559
imp 1560 80
imp 99 1561
imp 1555 1562
all 1563
s 286
+ 1565 1
= 1566 103
imp 1567 80
all 1568
imp 1569 80
+ 1565 17
+ 1571 1
= 1572 126
imp 1573 80
all 1574
imp 1575 80
imp 99 1576
imp 1570 1577
all 1578
all 1579
spec 135 244 387
spec 1580 17 1581
spec 1564 5 1582
spec 1551 1 1583
mp 331 1584 387
mp 99 1585 387
mp 1485 1541 1586
intro 1587
intro 1588
gen 1589
gen 1590
gen 1591
gen 1592
mp 343 1479 1593
intro 1594
+ 223 118
= 103 1596
imp 311 80
imp 1597 1598
* 279 1596
+ 1600 18
= 1601 290
imp 1602 80
imp 310 1603
imp 1604 80
imp 291 80
imp 303 1606
imp 1607 80
+ 625 1
= 1609 409
imp 1610 80
imp 405 1611
imp 1612 80
= 118 398
imp 1614 178
imp 1615 80
imp 1613 1616
imp 423 1617
* 282 5
+ 1619 1
= 1620 431
imp 1621 80
imp 439 1622
imp 1623 80
= 223 5
imp 1625 268
imp 1626 80
imp 1624 1627
imp 435 1628
all 1629
= 245 430
imp 1631 80
all 1632
imp 1633 80
+ 457 17
= 1635 460
imp 1636 80
imp 1634 1637
imp 1638 80
imp 475 268
imp 1640 80
imp 474 1641
imp 1639 1642
all 1643
all 1644
* 430 103
+ 1646 17
= 1647 490
imp 1648 80
imp 486 1649
imp 1650 80
imp 504 270
imp 1651 1652
all 1653
all 1654
all 1655
= 251 519
imp 1657 80
imp 249 1658
imp 1659 80
= 261 519
imp 1661 80
imp 259 1662
imp 1663 80
imp 1664 270
imp 1660 1665
all 1666
all 1667
all 1668
all 1669
spec 277 290 387
spec 1670 279 1671
spec 1656 103 1672
spec 1645 1 1673
spec 1630 1596 1674
spec 1618 18 1675
mp 303 387 387
mp 291 1677 387
intro 1678
mp 1608 1676 1679
mp 310 387 387
= 631 1
+ 281 285
= 638 1
+ 282 285
= 645 597
refl 1685
law 1687
subst 1686 285 286 387 1688
+ 1 637
= 638 1690
refl 1683
law 1692
subst 1691 281 282 387 1693
subst 1684 1685 290 1689 1694
* 118 279
* 223 279
+ 1696 1697
+ 17 1698
+ 5 1699
= 1 638
+ 17 1697
+ 5 1696
+ 1702 1703
= 665 1
+ 5 1698
+ 17 1706
+ 103 25
+ 17 104
= 1708 1709
+ 118 8
= 1711 1263
all 1712
spec 34 17 387
spec 1713 5 1714
spec 1710 1698 1715
+ 1697 1703
+ 17 1717
= 686 104
= 685 1
+ 1697 1696
+ 5 1721
= 692 25
+ 658 1
+ 1 658
= 1724 1725
spec 15 1697 387
spec 1726 1696 1727
refl 1722
law 1729
subst 1723 1721 1698 1728 1730
+ 658 25
+ 17 1724
= 1732 1733
all 924
spec 34 1697 387
spec 1735 5 1736
spec 1734 1696 1737
subst 1720 1722 1706 1731 1738
refl 1718
law 1740
subst 1719 1717 1706 1739 1741
+ 663 1
+ 103 1724
= 1743 1744
+ 1184 1
= 1746 1711
all 1747
spec 23 17 387
spec 1748 1697 1749
spec 1745 1703 1750
subst 1705 1718 1707 1742 1751
subst 1705 1707 1700 1716 1752
+ 1702 285
= 731 1743
= 637 1
+ 1696 5
+ 657 1
+ 1 657
= 1758 1759
spec 15 1696 387
spec 1760 5 1761
= 637 42
* 286 1
* 1 286
= 1764 1765
spec 63 279 387
spec 1766 118 1767
refl 285
law 1769
subst 1763 284 1696 1768 1770
subst 1756 1757 1703 1762 1771
refl 1754
law 1773
subst 1755 285 1703 1772 1774
= 635 1
+ 1697 17
spec 1726 17 1727
= 635 741
spec 1766 223 1767
refl 281
law 1781
subst 1779 280 1697 1780 1782
subst 1776 1777 1702 1778 1783
subst 1691 281 1702 1784 1693
subst 1684 1754 1704 1775 1785
subst 1684 1704 1700 1753 1786
subst 1701 1683 1700 1787 1693
+ 5 17
+ 1698 1789
= 770 1
+ 5 1702
+ 1696 1792
= 776 1
+ 1696 1702
+ 5 1795
= 781 25
+ 657 104
+ 103 1758
= 1798 1799
all 914
spec 34 1696 387
spec 1801 17 1802
spec 1800 1697 1803
refl 1796
law 1805
subst 1797 1795 1699 1804 1806
+ 657 25
+ 17 1758
= 1808 1809
spec 1801 5 1802
spec 1810 1702 1811
subst 1794 1796 1700 1807 1812
+ 1697 1789
+ 1696 1814
= 807 1758
= 806 1
+ 5 1777
= 812 25
refl 1818
law 1820
subst 1819 1777 1702 1778 1821
spec 1734 17 1737
subst 1817 1818 1792 1822 1823
refl 1815
law 1825
subst 1816 1814 1792 1824 1826
+ 659 1
+ 657 1724
= 1828 1829
+ 668 5
+ 1831 1
= 1832 912
all 1833
spec 23 1696 387
spec 1834 1697 1835
spec 1830 1789 1836
subst 1791 1815 1793 1827 1837
subst 1791 1793 1700 1813 1838
+ 1698 18
= 836 1828
= 104 741
spec 15 17 387
spec 1842 5 1843
refl 1840
law 1845
subst 1841 18 1789 1844 1846
+ 1 304
= 631 1848
= 625 1
+ 118 223
* 279 1851
= 849 1
+ 284 280
= 853 1
+ 1696 280
= 856 1758
refl 1856
law 1858
subst 1857 280 1697 1780 1859
+ 1 634
= 853 1861
refl 1854
law 1863
subst 1862 284 1696 1768 1864
subst 1855 1856 1698 1860 1865
* 286 678
+ 636 1764
= 1867 1868
* 282 8
+ 1619 743
= 1870 1871
all 1872
spec 71 279 387
spec 1873 118 1874
spec 1869 223 1875
subst 1853 1854 1698 1866 1876
= 625 1764
+ 1 279
= 369 1879
spec 15 223 387
spec 1880 118 1881
refl 1600
law 1883
subst 1878 1596 1851 1882 1884
subst 1850 1852 1698 1877 1885
refl 1601
law 1887
subst 1849 1600 1698 1886 1888
subst 1682 1840 1790 1847 1889
subst 1682 1790 1700 1839 1890
subst 1682 1700 1683 1788 1891
subst 1682 1683 290 1695 1892
mp 1602 1681 1893
intro 1894
mp 1605 1680 1895
mp 311 387 387
intro 1897
intro 1898
mp 1599 1896 1899
intro 1900
dne 1901
intro 1902
intro 1903
intro 1904
intro 1905
intro 1906
intro 1907
intro 1908
gen 1909
gen 1910
gen 1911
gen 1912
gen 1913
gen 1914
gen 1915
gen 1916
gen 1917
mp 327 1595 1918
intro 1919
= 223 184
imp 1921 80
all 1922
= 207 223
imp 1924 80
all 1925
imp 1926 80
spec 212 118 387
= 207 244
imp 1929 80
all 1930
imp 1931 80
= 207 221
imp 1933 80
all 1934
imp 1935 80
= 222 5
imp 1937 80
all 1938
imp 1939 80
imp 1940 211
imp 1936 1941
= 207 17
imp 1943 80
all 1944
imp 1945 80
imp 99 211
imp 1946 1947
all 1948
spec 116 51 387
spec 1949 159 1950
spec 1942 118 1951
= 2 103
imp 1953 80
all 1954
imp 1955 80
= 207 6
imp 1957 80
all 1958
imp 1959 80
imp 88 1960
spec 166 0 387
spec 1961 17 1962
spec 88 17 387
mp 1956 1963 1964
mp 1932 1952 1965
mp 249 387 387
intro 1967
intro 1968
mp 254 387 1969
intro 1970
dne 1971
mp 249 1966 1972
mp 1927 1928 1973
= 118 17
imp 266 80
imp 1975 1976
imp 1977 80
= 222 6
imp 1979 80
all 1980
imp 1981 80
* 184 118
+ 1983 103
= 1984 279
imp 1985 80
imp 1982 1986
imp 1987 80
* 184 17
+ 1989 5
= 1990 279
imp 1991 80
imp 164 1992
imp 1993 80
= 104 223
imp 1995 80
all 1996
imp 1997 80
= 678 103
imp 1999 80
all 2000
imp 2001 80
= 369 5
imp 2003 80
all 2004
imp 2005 80
= 8 279
imp 2007 80
all 2008
imp 2009 80
= 223 1
imp 2010 2011
imp 2006 2012
spec 205 118 387
spec 2013 17 2014
= 245 159
imp 2016 80
all 2017
imp 2018 80
* 6 103
+ 2020 17
= 2021 286
+ 55 118
= 2023 286
= 8 118
imp 2025 80
all 2026
imp 2027 80
imp 2024 2028
imp 2022 2029
imp 2019 2030
= 222 244
imp 2032 80
all 2033
imp 2034 80
* 159 5
+ 2036 103
= 2037 282
* 159 1
+ 2039 223
= 2040 282
imp 2041 195
imp 2038 2042
imp 2035 2043
all 2044
= 573 221
imp 2046 80
all 2047
imp 2048 80
* 244 5
+ 2050 118
= 2051 408
* 244 1
+ 2053 17
= 2054 408
imp 2055 195
imp 2052 2056
imp 2049 2057
all 2058
all 2059
= 230 430
= 233 430
imp 2062 195
imp 2061 2063
imp 228 2064
all 2065
all 2066
all 2067
= 230 459
= 233 459
imp 2070 195
imp 2069 2071
imp 228 2072
all 2073
all 2074
all 2075
all 2076
spec 242 279 387
spec 2077 1 2078
spec 2068 5 2079
spec 2060 103 2080
spec 2045 17 2081
spec 2031 118 2082
mp 164 2083 387
mp 1991 2084 387
mp 1985 2085 387
mp 2002 2015 2086
= 573 159
imp 2088 80
all 2089
imp 2090 80
* 6 223
+ 2092 118
= 2093 286
+ 55 17
= 2095 286
imp 2096 2010
imp 2094 2097
imp 2091 2098
= 588 244
imp 2100 80
all 2101
imp 2102 80
+ 2036 223
= 2104 282
+ 2039 103
= 2106 282
imp 2107 195
imp 2105 2108
imp 2103 2109
all 2110
= 1566 221
imp 2112 80
all 2113
imp 2114 80
+ 2050 279
= 2116 408
imp 2117 2056
imp 2115 2118
all 2119
all 2120
spec 2068 103 2079
spec 2121 5 2122
spec 2111 118 2123
spec 2099 17 2124
mp 1982 2125 387
mp 1985 2126 387
mp 1991 2127 387
mp 1998 2087 2128
mp 1975 387 2129
+ 1983 5
= 1984 2131
= 758 42
imp 2133 1975
+ 1 223
= 2135 13
imp 2136 1625
all 2137
spec 46 103 387
spec 2138 5 2139
spec 2134 1983 2140
= 2093 1
= 286 1
= 2021 2095
= 1 223
refl 118
law 2146
subst 2145 118 17 2129 2147
refl 1990
law 2149
subst 2144 17 118 2148 2150
= 1 2021
subst 2152 1990 279 387 2150
subst 2143 1990 2131 2151 2153
subst 2142 279 2131 2154 387
mp 2132 2141 2155
mp 266 2130 2156
intro 2157
intro 2158
mp 1991 387 387
intro 2160
intro 2161
mp 1993 387 2162
intro 2163
dne 2164
mp 1991 2159 2165
intro 2166
mp 164 387 387
intro 2168
intro 2169
mp 1993 387 2170
intro 2171
dne 2172
mp 164 2167 2173
intro 2174
* 1 103
+ 2176 17
= 2177 286
imp 2178 80
imp 1437 2179
imp 2180 80
subst 2181 223 184 387 387
mp 1994 2175 2182
intro 2183
mp 1985 387 387
intro 2185
intro 2186
mp 1987 387 2187
intro 2188
dne 2189
mp 1985 2184 2190
intro 2191
mp 1982 387 387
intro 2193
intro 2194
mp 1987 387 2195
intro 2196
dne 2197
mp 1982 2192 2198
intro 2199
= 573 5
imp 2201 80
all 2202
imp 2203 80
* 1 223
+ 2205 118
= 2206 286
imp 2207 80
imp 2204 2208
imp 2209 80
subst 2210 223 184 387 387
mp 1988 2200 2211
mp 1978 387 2212
intro 2213
gen 2214
mp 1923 1974 2215
intro 2216
dne 2217
intro 2218
intro 2219
gen 2220
gen 2221
gen 2222
gen 2223
gen 2224
gen 2225
mp 278 1920 2226
intro 2227
* 224 17
+ 2229 118
s 2230
+ 2231 1
= 2232 2230
imp 2233 80
all 2234
imp 2235 80
spec 172 230 387
* 224 5
+ 2238 103
+ 2239 1
= 2240 2230
imp 2241 80
all 2242
imp 2243 80
= 2232 2239
imp 2245 80
all 2246
imp 2247 80
* 587 103
+ 2249 223
s 2250
+ 2251 1
* 587 17
+ 2253 118
= 2252 2254
imp 2255 80
all 2256
imp 2257 80
+ 2254 1
= 2259 5
imp 2260 80
all 2261
imp 2262 80
= 2252 5
imp 2264 80
all 2265
imp 2266 80
imp 2263 2267
imp 2258 2268
* 1565 118
+ 2270 279
s 2271
+ 2272 1
= 2273 17
imp 2274 80
all 2275
imp 2276 80
= 2273 5
imp 2278 80
all 2279
imp 2280 80
imp 99 2281
imp 2277 2282
all 2283
s 230
spec 116 2285 387
spec 2284 233 2286
spec 2269 230 2287
+ 2229 224
+ 2289 1
= 2290 2239
imp 2291 80
all 2292
imp 2293 80
= 2232 2289
imp 2295 80
all 2296
imp 2297 80
+ 2249 587
= 2252 2299
imp 2300 80
all 2301
imp 2302 80
+ 2299 1
= 2304 5
imp 2305 80
all 2306
imp 2307 80
imp 2308 2267
imp 2303 2309
+ 229 221
spec 2284 2311 2286
spec 2310 233 2312
+ 2229 221
+ 2314 1
= 2315 2289
imp 2316 80
all 2317
imp 2318 80
= 2232 2314
imp 2320 80
all 2321
imp 2322 80
+ 2249 224
= 2252 2324
imp 2325 80
all 2326
imp 2327 80
+ 2324 1
= 2329 5
imp 2330 80
all 2331
imp 2332 80
imp 2333 2267
imp 2328 2334
+ 229 244
spec 2284 2336 2286
spec 2335 2311 2337
= 2285 2336
= 2231 1
imp 2340 2267
spec 101 2285 387
spec 2341 2336 2342
= 1 2314
addS 229 103
law 2345
refl 2336
law 2347
subst 2344 2336 2285 2346 2348
mp 2339 2343 2349
mp 2323 2338 2350
+ 2229 1
= 2352 2229
imp 2353 80
all 2354
imp 2355 80
+ 2249 1
= 2357 2249
imp 2358 80
all 2359
imp 2360 80
+ 2249 5
= 2329 2362
imp 2363 80
all 2364
imp 2365 80
imp 2204 2366
imp 2361 2367
+ 2270 1
= 2369 2270
imp 2370 80
all 2371
imp 2372 80
+ 2270 17
+ 2374 1
+ 2270 5
= 2375 2376
imp 2377 80
all 2378
imp 2379 80
imp 99 2380
imp 2373 2381
all 2382
s 282
* 2384 223
+ 2385 1
= 2386 103
imp 2387 80
all 2388
imp 2389 80
+ 2385 17
+ 2391 1
= 2392 126
imp 2393 80
all 2394
imp 2395 80
imp 99 2396
imp 2390 2397
all 2398
all 2399
spec 135 229 387
spec 2400 229 2401
spec 2383 244 2402
spec 2368 221 2403
spec 83 229 387
mp 2356 2404 2405
mp 228 2406 387
mp 2319 2351 2407
mp 2298 2313 2408
+ 2238 1
= 2410 2239
imp 2411 80
all 2412
imp 2413 80
= 2290 2238
imp 2415 80
all 2416
imp 2417 80
= 2304 2253
imp 2419 80
all 2420
imp 2421 80
+ 2253 1
= 2423 5
imp 2424 80
all 2425
imp 2426 80
imp 2427 2308
imp 2422 2428
+ 2270 1565
+ 2430 1
= 2431 17
imp 2432 80
all 2433
imp 2434 80
= 2431 5
imp 2436 80
all 2437
imp 2438 80
imp 99 2439
imp 2435 2440
all 2441
spec 116 2311 387
spec 2442 232 2443
spec 2429 233 2444
* 224 159
+ 2446 1
= 2447 2238
imp 2448 80
all 2449
imp 2450 80
= 2290 2446
imp 2452 80
all 2453
imp 2454 80
* 587 244
= 2304 2456
imp 2457 80
all 2458
imp 2459 80
+ 2456 1
= 2461 5
imp 2462 80
all 2463
imp 2464 80
imp 2465 2308
imp 2460 2466
* 221 6
spec 2442 2468 2443
spec 2467 232 2469
= 2311 2468
= 2289 1
imp 2472 2308
spec 101 2311 387
spec 2473 2468 2474
= 1 2446
mulS 221 5
law 2477
refl 2468
law 2479
subst 2476 2468 2311 2478 2480
mp 2471 2475 2481
mp 2455 2470 2482
= 573 224
imp 2484 80
all 2485
imp 2486 80
= 588 587
imp 2488 80
all 2489
imp 2490 80
* 587 5
= 2461 2492
imp 2493 80
all 2494
imp 2495 80
imp 1437 2496
imp 2491 2497
= 1566 1565
imp 2499 80
all 2500
imp 2501 80
* 1565 17
+ 2503 1
* 1565 5
= 2504 2505
imp 2506 80
all 2507
imp 2508 80
imp 99 2509
imp 2502 2510
all 2511
+ 2384 1
= 2513 103
imp 2514 80
all 2515
imp 2516 80
* 2384 17
+ 2518 1
= 2519 139
imp 2520 80
all 2521
imp 2522 80
imp 99 2523
imp 2517 2524
all 2525
all 2526
spec 148 221 387
spec 2527 221 2528
spec 2512 6 2529
spec 2498 1 2530
spec 83 221 387
mp 2487 2531 2532
mp 177 2533 387
mp 2451 2483 2534
mp 2418 2445 2535
= 233 233
spec 2412 17 387
refl 233
law 2539
mp 2537 2538 2540
intro 2541
mp 2414 2536 2542
mp 2294 2409 2543
mp 2248 2288 2544
= 233 230
= 2239 1
imp 2547 2263
spec 101 233 387
spec 2548 230 2549
= 1 2230
refl 230
law 2552
subst 2551 230 223 387 2553
subst 2547 223 230 2554 387
mp 2546 2550 2555
mp 2244 2545 2556
mp 2236 2237 2557
intro 2558
imp 195 80
spec 219 1 387
spec 218 5 2561
mp 2560 2562 387
mp 177 2559 2563
intro 2564
dne 2565
intro 2566
intro 2567
intro 2568
gen 2569
gen 2570
gen 2571
gen 2572
gen 2573
gen 2574
mp 243 2228 2575
intro 2576
= 1 5
imp 2578 80
spec 201 1 387
spec 200 5 2580
imp 112 80
= 8 103
imp 2583 80
all 2584
imp 2585 80
imp 2582 2586
spec 197 5 387
spec 2587 1 2588
mp 191 2589 387
mp 195 2581 2590
imp 267 112
spec 101 5 387
spec 2592 1 2593
refl 1
law 2595
subst 2578 1 5 387 2596
mp 95 2594 2597
mp 99 387 2598
intro 2599
mp 2579 2591 2600
intro 2601
gen 2602
gen 2603
mp 220 2577 2604
intro 2605
spec 189 1 387
= 0 1
imp 2608 80
imp 211 2609
spec 180 0 387
spec 2610 1 2611
mp 211 2612 387
subst 2578 1 0 387 2596
mp 2608 2613 2614
intro 2615
mp 183 2607 2616
intro 2617
gen 2618
mp 213 2606 2619
intro 2620
= 160 17
imp 2622 80
all 2623
imp 2624 80
spec 172 5 387
imp 99 1437
imp 1178 2627
= 222 17
imp 2629 80
all 2630
imp 2631 80
imp 99 1940
imp 2632 2633
all 2634
spec 116 6 387
spec 2635 1 2636
spec 2628 5 2637
imp 268 1437
imp 112 2639
spec 201 5 387
spec 2640 1 2641
mp 99 2642 387
mp 178 2643 387
mp 177 2638 2644
mp 195 2645 387
mp 2625 2626 2646
intro 2647
dne 2648
intro 2649
intro 2650
gen 2651
gen 2652
mp 206 2621 2653
intro 2654
mp 183 2607 387
spec 329 1 387
+ 221 5
= 2658 1
= 1 103
= 1 124
refl 126
law 2662
subst 2661 126 17 387 2663
refl 17
law 2665
subst 2660 17 126 2664 2666
= 2658 119
= 1 17
refl 5
law 2670
subst 2669 5 184 387 2671
+ 103 184
+ 118 6
= 1 2674
= 2674 1
+ 103 207
+ 118 1297
= 2678 1
+ 51 104
+ 51 1184
= 2681 207
refl 2680
law 2683
subst 2682 104 741 1289 2684
+ 118 207
+ 51 119
= 2686 2687
spec 681 51 682
spec 2688 1 2689
subst 2679 2680 1238 2685 2690
= 2674 119
refl 2673
law 2693
subst 2692 184 207 1328 2694
subst 2676 2677 1238 2691 2695
subst 2675 2673 1238 2696 2694
+ 1245 1
+ 51 118
+ 2699 5
= 2700 1
+ 2699 1
= 2702 2687
spec 1300 103 1301
spec 2703 1 2704
subst 2701 2680 1238 2685 2705
= 2658 13
= 221 1
= 1 1255
= 1255 1
+ 103 0
s 2711
+ 118 0
s 2713
= 2714 184
add0 103
law 2716
refl 2712
law 2718
subst 2715 2711 103 2717 2719
addS 103 0
law 2721
subst 2710 2712 244 2720 2722
refl 1253
law 2724
subst 2709 1253 244 2723 2725
subst 2708 1253 1245 1258 2726
refl 245
law 2728
subst 2707 244 1245 2727 2729
subst 2659 2698 1238 2706 2730
subst 2659 1238 2673 2697 2731
subst 2668 184 5 2672 2732
subst 2659 126 17 2667 2733
mp 1175 2657 2734
intro 2735
mp 331 387 2736
intro 2737
gen 2738
mp 187 2656 2739
intro 2740
dne 2741
mp 1178 387 2742
intro 2743
= 103 104
= 1 2711
+ 17 0
add0 17
law 2748
refl 2747
law 2750
subst 2746 2747 17 2749 2751
subst 2745 0 1 2614 2752
subst 476 25 5 387 2753
mp 37 387 2754
intro 2755
dne 2756
mp 1178 387 2757
intro 2758
mp 183 2744 2759
intro 2760
dne 2761
mp 1178 387 2762
intro 2763
gen 2764
mp 98 387 2765
intro 2766
dne 2767
intro 2768
intro 2769
gen 2770
gen 2771
mp 202 2655 2772
intro 2773
imp 177 80
= 8 159
imp 2776 80
all 2777
imp 2778 80
imp 2775 2779
all 2780
imp 197 2781
all 2782
imp 88 80
= 8 0
imp 2785 80
all 2786
imp 2787 80
imp 2784 2788
all 2789
ind 197
spec 88 1 387
mp 88 387 2792
intro 2793
dne 2794
intro 2795
gen 2796
mp 2790 2791 2797
= 25 244
imp 2799 80
all 2800
imp 2801 80
= 8 221
imp 2803 80
all 2804
imp 2805 80
spec 166 1 387
spec 165 17 2807
imp 1447 80
imp 2809 2028
spec 2810 1 387
imp 1447 1982
spec 166 17 387
spec 2812 1 2813
mp 112 2814 387
subst 1940 184 5 2672 2815
mp 1178 387 2816
intro 2817
mp 2582 2811 2818
mp 2586 2808 2819
subst 2806 184 5 2672 2820
mp 2802 387 2821
intro 2822
gen 2823
mp 187 2656 2824
intro 2825
dne 2826
mp 2779 387 2827
intro 2828
= 8 244
imp 2830 80
all 2831
imp 2832 80
spec 88 6 387
subst 2833 0 1 2614 2834
mp 2779 387 2835
intro 2836
mp 183 2829 2837
intro 2838
dne 2839
intro 2840
gen 2841
intro 2842
gen 2843
mp 2783 2798 2844
mp 198 2774 2845
intro 2846
= 184 0
imp 2848 80
= 6 184
imp 2850 80
all 2851
imp 2852 80
imp 2849 2853
imp 189 2854
all 2855
= 0 0
imp 2857 80
= 0 184
imp 2859 80
all 2860
imp 2861 80
imp 2858 2862
ind 189
refl 0
law 2865
mp 2857 387 2866
intro 2867
dne 2868
intro 2869
mp 2863 2864 2870
= 184 184
spec 2851 1 387
refl 184
law 2874
mp 2872 2873 2875
intro 2876
intro 2877
intro 2878
gen 2879
mp 2856 2871 2880
mp 190 2847 2881
intro 2882
mp 177 2638 387
spec 101 1 387
spec 100 5 2885
subst 2669 5 1 387 2671
mp 2578 2886 2887
mp 195 2884 2888
mp 2625 2626 2889
intro 2890
intro 2891
gen 2892
gen 2893
mp 181 2883 2894
intro 2895
nz 1
law 2897
+ 5 184
= 2899 1314
+ 1 6
= 2901 1312
= 6 0
imp 2902 2903
+ 1 159
= 2905 13
= 159 5
imp 2906 2907
all 2908
spec 46 184 387
spec 2909 0 2910
spec 2904 5 2911
+ 17 6
= 2913 1
= 1158 1
= 1 2747
add0 5
law 2917
refl 1314
law 2919
subst 2916 1314 5 2918 2920
subst 2915 5 1314 2921 387
+ 51 13
= 1 1158
+ 51 17
+ 2925 5
= 2926 1
+ 51 18
= 2928 207
= 25 42
spec 15 5 387
spec 2930 1 2931
refl 1248
law 2933
subst 2929 8 13 2932 2934
+ 2925 1
+ 51 25
= 2936 2937
spec 1300 5 1301
spec 2938 1 2939
subst 2927 1248 2923 2935 2940
= 1158 13
= 159 1
spec 2930 51 2931
+ 17 51
= 1 2945
= 2945 1
s 2747
= 2948 184
refl 1315
law 2950
subst 2949 1314 5 2918 2951
addS 5 0
law 2953
subst 2947 1315 6 2952 2954
refl 1309
law 2956
subst 2946 1309 6 2955 2957
subst 2943 1309 1297 2944 2958
refl 7
law 2960
subst 2942 6 1297 2959 2961
subst 2915 1298 2923 2941 2962
subst 2924 7 2923 2963 2961
+ 17 1297
= 2965 1
+ 17 207
= 2967 2937
+ 103 8
+ 5 104
= 2969 2970
all 2971
spec 34 5 387
spec 2972 51 2973
spec 2968 1 2974
subst 2966 1248 2923 2935 2975
= 2913 25
refl 2899
law 2978
subst 2977 184 207 1328 2979
subst 2914 1247 2923 2976 2980
subst 2914 2923 7 2964 2981
subst 2914 7 1314 2922 2982
mp 2900 2912 2983
mp 2848 2898 2984
mp 80 387 2985
intro 2986
gen 2987
mp 170 387 2988
intro 2989
dne 2990
intro 2991
gen 2992
mp 173 2896 2993
intro 2994
spec 2017 1 387
= 1169 184
= 1 126
refl 25
law 2999
subst 2998 25 5 387 3000
subst 2669 5 25 3001 2671
= 1169 1
+ 51 42
s 25
= 1 1523
= 1523 1
+ 42 51
+ 5 103
+ 3009 51
= 3010 1
+ 1 2925
spec 1249 17 1251
+ 1 2945
+ 5 1253
= 3015 8
spec 1842 51 1843
refl 3014
law 3018
subst 3016 2945 2925 3017 3019
+ 3009 1
= 3021 2970
spec 22 17 1265
spec 3022 51 3023
subst 3011 3014 3012 3020 3024
subst 3011 3012 3004 3013 3025
s 42
= 1 3010
+ 42 0
s 3029
+ 3009 0
s 3031
= 3032 184
add0 42
law 3034
refl 3030
law 3036
subst 3033 3029 42 3035 3037
addS 42 0
law 3039
subst 3011 3030 3027 3038 3040
refl 3008
law 3042
subst 3028 3008 3027 3041 3043
= 1523 184
spec 1842 1 1843
refl 3005
law 3047
subst 3045 25 42 3046 3048
subst 3007 3027 3008 3044 3049
subst 3007 3008 3004 3026 3050
subst 3006 3005 3004 3051 3048
+ 1245 5
= 3053 1
+ 51 126
= 3055 207
refl 2937
law 3057
subst 3056 25 42 3046 3058
= 2698 2680
spec 1300 17 1301
spec 3060 1 3061
subst 3054 2937 3004 3059 3062
= 1169 13
= 244 1
= 1 1253
= 1253 1
= 2712 184
refl 2948
law 3069
subst 3068 2747 17 2749 3070
addS 17 0
law 3072
subst 3067 2948 159 3071 3073
refl 2945
law 3075
subst 3066 2945 159 3074 3076
subst 3065 2945 2925 3017 3077
refl 160
law 3079
subst 3064 159 2925 3078 3080
subst 3003 2936 3004 3063 3081
subst 3003 3004 3005 3052 3082
subst 2997 25 5 3002 3083
mp 161 2996 3084
intro 3085
mp 2019 387 3086
intro 3087
gen 3088
mp 98 387 3089
intro 3090
dne 3091
intro 3092
gen 3093
gen 3094
mp 167 2995 3095
intro 3096
spec 121 1 387
+ 104 5
= 3099 18
= 1746 104
= 1184 103
imp 3101 3102
+ 1197 1
= 3104 8
= 1197 5
imp 3105 3106
all 3107
spec 40 104 387
spec 3108 17 3109
spec 3103 5 3110
+ 1184 17
= 3112 1
+ 1 3009
+ 124 5
= 1 3115
= 3115 1
+ 17 118
+ 3118 5
= 3119 1
+ 5 741
spec 2972 1 2973
spec 32 103 3122
+ 17 1184
= 3124 25
refl 2970
law 3126
subst 3125 104 741 1289 3127
+ 3118 1
+ 17 119
= 3129 3130
= 150 2969
all 3132
spec 23 5 387
spec 3133 103 3134
spec 3131 1 3135
subst 3120 2970 3121 3128 3136
subst 3120 3121 3114 3123 3137
= 3115 13
spec 839 5 840
refl 150
law 3141
subst 3139 126 3009 3140 3142
subst 3117 3021 3114 3138 3143
subst 3116 150 3114 3144 3142
+ 741 5
+ 1242 17
= 3147 1
+ 1 126
+ 5 124
= 3150 8
refl 3149
law 3152
subst 3151 126 3009 3140 3153
spec 1264 5 1266
subst 3148 3149 3114 3154 3155
= 3112 42
refl 3099
law 3158
subst 3157 104 741 1289 3159
subst 3113 3146 3114 3156 3160
subst 3113 3114 150 3145 3161
subst 3113 150 18 387 3162
mp 3100 3111 3163
mp 105 3098 3164
intro 3165
mp 123 387 3166
intro 3167
gen 3168
mp 153 387 3169
intro 3170
dne 3171
intro 3172
gen 3173
gen 3174
gen 3175
mp 158 3097 3176
intro 3177
* 223 103
+ 3179 1
= 3180 137
imp 3181 80
all 3182
imp 3183 80
+ 284 1
= 3185 3179
imp 3186 80
all 3187
imp 3188 80
* 5 103
* 118 1
+ 3190 3191
+ 3179 3192
= 3193 137
spec 3187 3192 387
* 17 118
+ 3196 61
+ 284 3197
= 3198 2176
= 1 1410
refl 598
law 3201
subst 3200 598 118 387 3202
subst 2145 118 598 3203 2147
* 1410 5
+ 3196 3205
+ 284 3206
* 1410 1
= 3207 3208
subst 1374 104 17 387 1376
subst 2660 17 104 3210 2666
= 3207 1
* 103 223
+ 3190 3213
+ 2205 3214
+ 61 3215
* 598 104
* 1410 1184
= 1 3218
= 3218 1
+ 5 223
* 3221 741
+ 17 279
* 3223 1242
= 3224 1
+ 61 3190
+ 2205 3213
+ 3226 3227
* 5 17
+ 3229 3196
* 5 279
+ 3231 1696
+ 3230 3232
= 3233 1
+ 3190 3227
+ 61 3235
+ 3196 3232
+ 3229 3237
+ 3229 1
= 3238 3239
+ 3231 1
+ 3196 3241
+ 3196 1
+ 3231 3243
= 3242 3244
+ 3213 8
+ 3213 1
+ 5 3247
= 3246 3248
all 3249
spec 34 3190 387
spec 3250 2205 3251
spec 3245 3213 3252
refl 3236
law 3254
subst 3240 3235 3215 3253 3255
+ 3230 1
+ 3229 3243
= 3257 3258
* 17 103
+ 3260 5
+ 3261 1
+ 3260 8
= 3262 3263
all 3264
spec 23 61 387
spec 3265 3190 3266
spec 3259 3227 3267
subst 3234 3236 3216 3256 3268
* 5 741
* 223 741
+ 3270 3271
* 17 1242
* 279 1242
+ 3273 3274
= 3275 1
+ 3226 3271
+ 3230 3274
= 3278 3257
= 3274 1
* 223 1
+ 3281 3179
* 279 5
+ 3283 284
= 3284 1
+ 2205 3179
+ 3231 284
= 3287 3241
* 279 1
* 1 279
= 3289 3290
spec 63 223 387
spec 3291 103 3292
refl 3286
law 3294
subst 3288 3179 3213 3293 3295
+ 1 284
= 3284 3297
spec 3291 1 3292
refl 3282
law 3300
subst 3298 3281 2205 3299 3301
subst 3285 3286 3227 3296 3302
* 279 8
+ 3283 3289
= 3304 3305
* 286 8
* 286 5
+ 3308 1764
= 3307 3309
all 3310
spec 71 223 387
spec 3311 1 3312
spec 3306 103 3313
subst 3280 3282 3227 3303 3314
refl 3277
law 3316
subst 3279 3271 3227 3315 3317
+ 1 3274
= 3275 3319
= 3273 1
+ 56 3190
+ 66 3196
+ 1 3196
= 3323 3324
* 1 17
= 67 3326
spec 63 5 387
spec 3327 1 3328
refl 3322
law 3330
subst 3325 56 61 3329 3331
* 103 8
* 103 1
+ 139 3334
= 3333 3335
all 3336
spec 71 5 387
spec 3337 1 3338
spec 69 103 3339
subst 3321 3322 3226 3332 3340
refl 3272
law 3342
subst 3320 3270 3226 3341 3343
subst 3276 3277 3228 3318 3344
* 3223 1
+ 67 3289
= 3346 3347
* 126 1
+ 3334 56
= 3349 3350
all 3351
spec 77 5 387
spec 3352 223 3353
spec 3348 741 3354
subst 3225 3272 3228 3345 3355
subst 3225 3228 3216 3269 3356
* 3221 104
* 3223 1184
= 3359 3346
refl 3358
law 3361
subst 3360 104 741 1289 3362
* 1 1184
= 3218 3364
spec 1880 5 1881
refl 3217
law 3367
subst 3365 598 3221 3366 3368
subst 3220 3358 3222 3363 3369
subst 3220 3222 3216 3357 3370
subst 3219 3217 3216 3371 3368
+ 2205 3190
+ 61 3373
+ 3213 3374
+ 3231 3196
+ 3229 3376
+ 1696 3377
= 3378 1
+ 3213 3373
+ 61 3380
+ 1696 3376
+ 3229 3382
= 3383 3239
= 3382 1
+ 3213 3190
+ 2205 3386
+ 1696 3196
+ 3231 3388
= 3389 3241
+ 1696 1
+ 1 1696
= 3391 3392
spec 15 3213 387
spec 3393 3190 3394
refl 3387
law 3396
subst 3390 3386 3214 3395 3397
+ 1696 3241
+ 3231 3391
= 3399 3400
+ 657 8
+ 5 1758
= 3402 3403
all 3404
spec 34 3213 387
spec 3405 2205 3406
spec 3401 3190 3407
subst 3385 3387 3215 3398 3408
refl 3381
law 3410
subst 3384 3380 3215 3409 3411
+ 1696 3239
+ 3229 3391
= 3413 3414
spec 3405 61 3406
spec 3415 3373 3416
subst 3379 3381 3216 3412 3417
* 598 1
+ 3190 3419
+ 3213 3420
+ 1696 3206
= 3422 3391
= 3206 1
+ 61 2205
+ 3190 3425
+ 3229 3231
+ 3196 3427
= 3428 1
+ 3190 2205
+ 61 3430
+ 3196 3231
+ 3229 3432
= 3433 3239
= 3243 3324
spec 15 3190 387
spec 3435 2205 3436
refl 3431
law 3438
subst 3434 3430 3373 3437 3439
+ 3196 3239
= 3441 3258
spec 3250 61 3251
spec 3442 2205 3443
subst 3429 3431 3374 3440 3444
= 3206 3243
= 3205 1
* 3221 1
* 3223 5
= 3449 1
+ 56 3281
+ 66 3283
= 3452 1
+ 61 3281
+ 3229 3283
= 3455 3239
refl 3454
law 3457
subst 3456 3281 2205 3299 3458
+ 1 3283
= 3452 3460
refl 3451
law 3462
subst 3461 56 61 3329 3463
subst 3453 3454 3425 3459 3464
spec 3348 1 3354
subst 3450 3451 3425 3465 3466
= 3205 61
refl 3419
law 3469
subst 3468 598 3221 3366 3470
subst 3447 3448 3425 3467 3471
refl 3420
law 3473
subst 3446 3419 3425 3472 3474
subst 3424 3426 3374 3445 3475
refl 3421
law 3477
subst 3423 3420 3374 3476 3478
+ 1 3206
= 3207 3480
+ 3179 3420
refl 3482
law 3483
subst 3481 3179 3213 3293 3484
subst 3212 3421 3375 3479 3485
subst 3212 3375 3216 3418 3486
subst 3212 3216 3217 3372 3487
subst 3209 104 17 3211 3488
subst 3199 598 118 3204 3489
mp 3194 3195 3490
intro 3491
mp 3189 387 3492
intro 3493
gen 3494
mp 107 387 3495
intro 3496
dne 3497
mp 3184 387 3498
intro 3499
gen 3500
mp 122 387 3501
intro 3502
dne 3503
intro 3504
intro 3505
gen 3506
gen 3507
gen 3508
gen 3509
mp 149 3178 3510
intro 3511
+ 1490 1
= 3513 124
imp 3514 80
all 3515
imp 3516 80
+ 1509 1
= 3518 1490
imp 3519 80
all 3520
imp 3521 80
+ 1490 8
= 3523 124
spec 3520 8 387
+ 1509 18
= 3526 741
+ 1410 1
= 3526 3528
= 3526 1
+ 103 223
+ 5 3531
+ 1 3532
+ 598 104
+ 1410 1184
= 1 3535
= 3535 1
+ 3221 741
+ 3223 1242
= 3539 1
+ 1 3531
+ 5 3541
spec 32 3531 3122
+ 223 741
+ 5 3544
+ 279 1242
+ 17 3546
= 3547 25
= 3546 1
+ 1 1490
+ 5 1509
= 3551 8
spec 1880 103 1881
refl 3550
law 3554
subst 3552 1490 3531 3553 3555
+ 279 8
+ 5 369
= 3557 3558
spec 1056 1 1057
spec 3559 103 3560
subst 3549 3550 3541 3556 3561
refl 3545
law 3563
subst 3548 3544 3541 3562 3564
+ 3223 1
+ 17 369
= 3566 3567
spec 3133 223 3134
spec 3568 741 3569
subst 3540 3545 3542 3565 3570
subst 3540 3542 3533 3543 3571
+ 3221 104
+ 3223 1184
= 3574 3566
refl 3573
law 3576
subst 3575 104 741 1289 3577
+ 1 1184
= 3535 3579
refl 3534
law 3581
subst 3580 598 3221 3366 3582
subst 3537 3573 3538 3578 3583
subst 3537 3538 3533 3572 3584
subst 3536 3534 3533 3585 3582
+ 3531 13
+ 118 279
+ 3588 1789
= 3589 1
+ 1 3221
+ 103 3591
+ 5 3223
+ 118 3593
= 3594 1
+ 103 3221
+ 1 3596
+ 118 3223
+ 5 3598
= 3599 8
+ 118 25
= 3601 3130
spec 681 5 682
spec 3602 223 3603
refl 3597
law 3605
subst 3600 3596 3532 3604 3606
spec 681 1 682
spec 1712 3221 3608
subst 3595 3597 3533 3607 3609
+ 223 13
+ 103 3611
+ 279 1789
+ 118 3613
= 3614 119
= 3613 1
+ 1 598
+ 5 1410
= 3618 8
refl 3617
law 3620
subst 3619 598 3221 3366 3621
spec 3559 5 3560
subst 3616 3617 3591 3622 3623
refl 3612
law 3625
subst 3615 3611 3591 3624 3626
+ 3588 1
+ 118 369
= 3628 3629
spec 725 223 726
spec 3630 13 3631
subst 3590 3612 3592 3627 3632
subst 3590 3592 3533 3610 3633
+ 3531 8
+ 3588 18
= 3636 3628
refl 3635
law 3638
subst 3637 8 13 2932 3639
+ 1 18
= 3526 3641
refl 3523
law 3643
subst 3642 1490 3531 3553 3644
subst 3530 3635 3587 3640 3645
subst 3530 3587 3533 3634 3646
subst 3530 3533 3534 3586 3647
subst 3529 104 17 3211 3648
subst 3527 598 118 3204 3649
mp 3524 3525 3650
intro 3651
mp 3522 387 3652
intro 3653
gen 3654
mp 107 387 3655
intro 3656
dne 3657
mp 3517 387 3658
intro 3659
gen 3660
mp 122 387 3661
intro 3662
dne 3663
intro 3664
intro 3665
gen 3666
gen 3667
gen 3668
gen 3669
mp 136 3512 3670
intro 3671
= 1711 17
spec 2000 8 387
+ 223 18
= 3675 1
= 3675 13
= 1 118
= 1 1197
refl 1184
law 3680
subst 3679 1184 103 387 3681
refl 103
law 3683
subst 3678 103 1184 3682 3684
+ 1 1242
+ 1197 5
= 1 3687
= 3687 1
+ 17 223
+ 3690 5
= 3691 1
+ 5 758
spec 32 118 3122
+ 17 598
= 3695 25
= 678 2135
spec 15 118 387
spec 3697 1 3698
refl 1263
law 3700
subst 3696 119 758 3699 3701
+ 3690 1
+ 17 678
= 3703 3704
spec 3133 118 3134
spec 3705 1 3706
subst 3692 1263 3693 3702 3707
subst 3692 3693 3686 3694 3708
= 3687 13
spec 3697 5 3698
refl 1746
law 3712
subst 3710 1184 1242 3711 3713
subst 3689 1262 3686 3709 3714
subst 3688 1746 3686 3715 3713
+ 118 13
+ 223 1789
= 3718 1
+ 5 1197
= 3720 8
refl 3579
law 3722
subst 3721 1184 1242 3711 3723
all 3559
spec 34 118 387
spec 3725 1 3726
spec 680 5 3727
subst 3719 3579 3686 3724 3728
= 3675 678
refl 1711
law 3731
subst 3730 8 13 2932 3732
subst 3676 3717 3686 3729 3733
subst 3676 3686 1746 3716 3734
subst 3677 1184 103 3685 3735
subst 3676 104 17 3211 3736
mp 3673 3674 3737
intro 3738
mp 2002 387 3739
intro 3740
gen 3741
mp 107 387 3742
intro 3743
dne 3744
mp 1443 387 3745
intro 3746
gen 3747
mp 107 387 3748
intro 3749
dne 3750
intro 3751
intro 3752
gen 3753
gen 3754
gen 3755
mp 117 3672 3756
intro 3757
= 1314 1
spec 97 0 387
= 2747 1
subst 3761 5 1 387 2918
mp 3759 3760 3762
intro 3763
intro 3764
gen 3765
gen 3766
mp 102 3758 3767
intro 3768
= 1306 184
spec 91 51 387
= 1 6
subst 3772 184 207 1328 2875
subst 1311 207 184 3773 1308
mp 3770 3771 3774
intro 3775
gen 3776
mp 94 3769 3777
intro 3778
spec 86 1 387
spec 3 1 387
mp 3 3780 3781
intro 3782
gen 3783
mp 89 3779 3784
intro 3785
= 1312 1
spec 81 0 387
mp 3787 3788 1318
intro 3789
gen 3790
mp 84 3786 3791
intro 3792
* 304 5
= 3794 1
* 1 18
* 5 304
= 3797 1
+ 3326 61
+ 3190 3229
= 3800 1
+ 67 61
+ 139 3229
+ 139 1
= 3803 3804
spec 63 1 387
spec 62 5 3806
refl 3802
law 3808
subst 3805 61 56 3807 3809
+ 1 3229
= 3800 3811
spec 62 17 3806
refl 3799
law 3814
subst 3812 3326 67 3813 3815
subst 3801 3802 74 3810 3816
* 5 104
+ 3190 56
= 3818 3819
spec 71 1 387
spec 70 17 3821
spec 3820 5 3822
subst 3798 3799 74 3817 3823
* 304 1
* 1 304
= 3825 3826
spec 63 18 387
spec 3827 1 3828
subst 3795 3796 74 3824 3829
gen 3830
gen 3831
gen 3832
mp 78 3793 3833
intro 3834
* 17 2899
* 17 184
+ 66 3837
= 3836 3838
imp 69 3839
all 3840
* 5 1312
* 5 0
+ 56 3843
= 3842 3844
ind 69
* 17 1314
= 3847 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 3851 3852
* 17 0
= 1 3854
mul0 5
law 3856
refl 3843
law 3858
subst 3855 3843 0 3857 3859
refl 3850
law 3861
subst 3853 0 3843 3860 3862
= 1 3851
add0 56
law 3865
subst 3864 3850 56 3866 3862
subst 3849 3850 3844 3863 3867
= 3847 67
refl 3842
law 3870
subst 3869 1312 1 1318 3871
subst 3848 56 3844 3868 3872
mp 3845 3846 3873
* 103 2913
= 3875 1
* 17 9
s 18
* 103 3878
= 3879 1
+ 65 17
* 103 18
+ 3882 103
= 3883 1
+ 68 17
* 103 17
+ 3886 139
+ 3887 103
= 3888 1
+ 67 17
+ 66 3890
+ 139 103
+ 3886 3892
+ 3886 1
= 3893 3894
* 103 6
= 1 3896
mulS 17 1
law 3898
refl 3837
law 3900
subst 3897 3837 3890 3899 3901
refl 3891
law 3903
subst 3895 3890 3837 3902 3904
+ 3887 1
+ 3886 3804
= 3906 3907
+ 250 5
+ 3909 1
+ 250 8
= 3910 3911
all 3912
spec 23 66 387
spec 3913 67 3914
spec 3908 17 3915
subst 3889 3891 3838 3905 3916
= 3883 741
refl 3881
law 3919
subst 3918 65 68 387 3920
subst 3884 3885 3838 3917 3921
mulS 17 8
law 3923
subst 3880 3881 3838 3922 3924
= 3875 3334
addS 5 1
law 3927
refl 3836
law 3929
subst 3926 2899 9 3928 3930
subst 3876 3877 3838 3925 3931
intro 3932
gen 3933
mp 3841 3874 3934
gen 3935
gen 3936
mp 72 3835 3937
intro 3938
* 5 184
* 184 5
= 3940 3941
imp 62 3942
all 3943
* 1 0
= 3945 48
ind 62
= 3843 1
* 0 5
= 1 3949
spec 49 1 387
refl 48
law 3952
subst 3950 48 0 3951 3953
mul0 1
law 3955
subst 3948 0 48 3954 3956
mp 3946 3947 3957
* 17 6
= 3959 1
+ 56 5
+ 66 17
= 3962 1
+ 61 5
* 6 17
= 1 3965
spec 59 1 387
spec 58 5 3967
refl 3941
law 3969
subst 3966 3941 3964 3968 3970
= 3962 42
refl 3961
law 3973
subst 3972 56 61 387 3974
subst 3963 3964 3941 3971 3975
mulS 5 1
law 3977
subst 3960 3961 3941 3976 3978
intro 3979
gen 3980
mp 3944 3958 3981
gen 3982
mp 64 3939 3983
intro 3984
* 6 184
+ 3940 184
= 3986 3987
imp 58 3988
all 3989
* 184 0
+ 3945 0
= 3991 3992
ind 58
* 6 0
= 3995 1
+ 3843 0
= 1 3997
add0 3945
law 3999
refl 3992
law 4001
subst 3998 3992 3945 4000 4002
= 1 3843
refl 3945
law 4005
subst 4004 3945 0 3956 4006
subst 2608 3945 3992 4003 4007
mul0 184
law 4009
subst 3996 0 3992 4008 4010
mp 3993 3994 4011
* 159 6
= 4013 1
+ 55 6
+ 2036 159
= 4016 1
+ 57 6
+ 66 5
+ 4019 159
= 4020 1
+ 57 5
s 4022
+ 4019 17
s 4024
= 4025 1
+ 3961 1
s 4027
+ 3962 5
s 4029
= 4030 1
+ 3961 184
+ 3962 6
= 4033 2901
= 1 3959
refl 3940
law 4036
subst 4035 3940 3961 3978 4037
refl 4032
law 4039
subst 4034 3961 3940 4038 4040
= 1 4033
addS 3961 1
law 4043
subst 4042 4032 4028 4044 4040
subst 4031 4032 3987 4041 4045
= 4025 184
+ 4019 1
+ 3852 5
= 4048 4049
+ 3886 5
+ 4051 1
+ 3894 5
= 4052 4053
all 4054
spec 29 56 387
spec 4055 1 4056
spec 4050 5 4057
refl 4023
law 4059
subst 4047 4022 4027 4058 4060
subst 4026 4028 3987 4046 4061
addS 57 5
law 4063
subst 4021 4023 3987 4062 4064
= 4016 2905
refl 4015
law 4067
subst 4066 55 57 387 4068
subst 4017 4018 3987 4065 4069
mulS 6 1
law 4071
subst 4014 4015 3987 4070 4072
intro 4073
gen 4074
mp 3990 4012 4075
gen 4076
mp 60 3985 4077
intro 4078
* 5 51
= 4080 1
+ 3945 1
+ 3843 5
= 4083 1
= 4083 13
refl 4082
law 4086
subst 4085 3945 0 3956 4087
subst 4084 2 1 3781 4088
mulS 1 0
law 4090
subst 4081 4082 1 4089 4091
gen 4092
mp 54 4079 4093
intro 4094
* 0 184
= 4096 0
imp 49 4097
all 4098
* 0 0
= 4100 0
ind 49
mul0 0
law 4103
mp 4101 4102 4104
* 0 6
= 4106 1
+ 48 0
+ 3949 0
= 4109 1
add0 48
law 4111
subst 4110 48 0 387 4112
mulS 0 1
law 4114
subst 4107 4108 0 4113 4115
intro 4116
gen 4117
mp 4099 4105 4118
mp 50 4095 4119
intro 4120
= 104 25
= 103 17
imp 4122 4123
= 119 8
= 118 5
imp 4125 4126
all 4127
spec 40 17 387
spec 4128 5 4129
spec 4124 1 4130
= 126 1
= 3009 1
spec 14 5 1307
subst 4133 13 8 4134 387
subst 4132 42 8 4135 3046
mp 36 4131 4136
intro 4137
gen 4138
gen 4139
gen 4140
mp 47 4121 4141
intro 4142
+ 17 184
= 4144 2899
imp 4145 37
imp 38 4146
all 4147
= 1314 1312
imp 4149 95
ind 38
subst 3761 1312 1 1318 387
subst 267 1314 1 4152 2921
intro 4153
mp 4150 4151 4154
= 3005 9
inj 25 8
law 4157
+ 103 6
= 4159 1
subst 4160 2899 9 3928 387
= 1 4159
addS 17 1
law 4163
refl 4144
law 4165
subst 4162 4144 3005 4164 4166
subst 3007 4144 9 4161 4167
mp 4156 4158 4168
mp 36 387 4169
intro 4170
intro 4171
gen 4172
mp 4148 4155 4173
gen 4174
gen 4175
mp 41 4143 4176
intro 4177
+ 103 18
= 4179 1
+ 304 5
= 4181 1
+ 1789 1
+ 769 1
= 4184 1709
spec 3133 17 3134
spec 4185 1 4186
= 4181 13
refl 19
law 4189
subst 4188 18 1789 1844 4190
subst 4182 4183 31 4187 4191
= 1 4181
+ 304 1
= 4194 1708
spec 1748 5 1749
spec 4195 1 4196
subst 4193 19 20 4197 4190
subst 4180 19 31 4192 4198
gen 4199
gen 4200
gen 4201
mp 35 4178 4202
intro 4203
+ 17 13
+ 126 17
= 1 4206
spec 1748 1 1749
spec 3132 5 4208
refl 26
law 4210
subst 4207 26 4205 4209 4211
= 4179 104
refl 20
law 4214
subst 4213 8 13 2932 4215
subst 4180 4205 26 4212 4216
subst 4182 20 26 4217 4197
gen 4218
gen 4219
gen 4220
mp 30 4204 4221
intro 4222
+ 18 184
+ 17 2899
= 4224 4225
imp 21 4226
all 4227
+ 8 0
+ 5 1312
= 4229 4230
ind 21
+ 18 0
= 4233 1
= 18 25
= 1 1314
refl 1312
law 4237
subst 4236 1312 1 1318 4238
refl 8
law 4240
subst 4235 1 1312 4239 4241
add0 8
law 4243
subst 4234 8 4230 4242 4244
mp 4231 4232 4245
+ 304 6
= 4247 1
s 19
s 4181
= 4250 1
s 20
s 4179
= 4253 1
+ 17 9
+ 103 3878
= 4256 104
= 1 2913
subst 4258 2899 9 3928 2979
refl 4255
law 4260
subst 4257 9 2899 4259 4261
= 1 4256
addS 17 8
law 4264
subst 4263 4255 4252 4265 4261
subst 4254 4255 4225 4262 4266
= 4250 184
refl 4249
law 4269
subst 4268 19 20 387 4270
subst 4251 4252 4225 4267 4271
addS 18 1
law 4273
subst 4248 4249 4225 4272 4274
intro 4275
gen 4276
mp 4228 4246 4277
gen 4278
gen 4279
mp 24 4223 4280
intro 4281
+ 184 5
= 2899 4283
imp 14 4284
all 4285
= 1312 2
ind 14
+ 0 5
= 1 4289
refl 2
law 4291
subst 4290 2 1 3781 4292
subst 3759 1 2 4293 1318
mp 4287 4288 4294
= 3878 1
s 13
+ 6 17
= 1 4298
spec 11 1 387
spec 10 5 4300
refl 4283
law 4302
subst 4299 4283 4297 4301 4303
= 3878 184
refl 9
law 4306
subst 4305 8 13 387 4307
subst 4296 4297 4283 4304 4308
subst 2914 9 4283 4309 3928
intro 4310
gen 4311
mp 4286 4295 4312
gen 4313
mp 16 4282 4314
intro 4315
+ 6 184
s 2899
= 4317 4318
imp 10 4319
all 4320
+ 184 0
= 4322 1313
ind 10
+ 6 0
= 4325 1
subst 2850 1 1312 4239 2875
add0 184
law 4328
subst 4326 184 1313 4327 4329
mp 4323 4324 4330
+ 159 6
= 4332 1
s 7
s 1158
= 4335 1
s 9
s 3878
= 4338 184
refl 4337
law 4340
subst 4339 9 2899 4259 4341
= 4335 184
refl 4334
law 4344
subst 4343 7 9 387 4345
subst 4336 4337 4318 4342 4346
addS 6 1
law 4348
subst 4333 4334 4318 4347 4349
intro 4350
gen 4351
mp 4321 4331 4352
gen 4353
mp 12 4316 4354
intro 4355
+ 0 184
= 4357 184
imp 3 4358
all 4359
+ 0 0
= 4361 0
ind 3
add0 0
law 4364
mp 4362 4363 4365
+ 0 6
= 4367 1
s 2
s 4289
= 4370 184
refl 4369
law 4372
subst 4371 2 1 387 4373
addS 0 1
law 4375
subst 4368 4369 184 4374 4376
intro 4377
gen 4378
mp 4360 4366 4379
mp 4 4356 4380"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((n2 * n3) + n6) = n0) → ((((n2 * n4) + n7) = n1) → ((((n2 * n5) + n8) = (n0 + n1)) → (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n2) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n2) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ (n6 + n7)) + n9) = n2) → False)) → False) → (n8 = (n6 + n7)))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((n2 * n3) + n6) = n0) → ((((n2 * n4) + n7) = n1) → ((((n2 * n5) + n8) = (n0 + n1)) → (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n2) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n2) → False)) → False) → (((∀ n9 : Nat, (((n2 + n9) = (n6 + n7)) → False)) → False) → ((n2 + n8) = (n6 + n7)))))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((n2 * n3) + n6) = n0) → ((((n2 * n4) + n7) = n1) → ((((n2 * n5) + n8) = (n0 + n1)) → ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n2)) → ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n2)) → ((∃ n9 : Nat, (((Nat.succ (n6 + n7)) + n9) = n2)) → (n8 = (n6 + n7)))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((n2 * n3) + n6) = n0) → ((((n2 * n4) + n7) = n1) → ((((n2 * n5) + n8) = (n0 + n1)) → ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n2)) → ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n2)) → ((∃ n9 : Nat, ((n2 + n9) = (n6 + n7))) → ((n2 + n8) = (n6 + n7))))))))))))))))))) :=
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
