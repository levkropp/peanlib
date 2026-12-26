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
* 83 0
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 4 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
v n5
= 3 101
imp 102 10
all 103
imp 104 10
* 1 26
s 106
= 25 107
imp 108 10
all 109
imp 110 10
* 2 107
+ 112 14
= 33 113
imp 114 10
all 115
imp 116 10
imp 117 10
imp 111 118
imp 119 10
s 1
* 121 26
s 122
= 32 123
imp 124 10
all 125
imp 126 10
* 2 123
+ 128 6
= 33 129
imp 130 10
all 131
imp 132 10
imp 133 10
imp 127 134
imp 135 10
= 85 1
imp 137 10
all 138
imp 139 10
* 6 2
= 141 5
imp 142 10
all 143
imp 144 10
= 2 83
imp 146 10
= 2 1
imp 147 148
imp 145 149
all 150
imp 151 10
imp 140 152
imp 153 10
* 6 24
= 2 155
imp 154 156
imp 154 10
= 2 6
imp 158 159
imp 160 10
imp 157 161
imp 162 10
imp 136 163
imp 120 164
imp 105 165
all 166
all 167
all 168
+ 83 2
= 170 6
imp 171 10
all 172
imp 173 10
imp 169 174
imp 64 175
imp 100 176
all 177
all 178
all 179
all 180
* 24 101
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
* 5 101
s 197
= 3 198
imp 199 10
all 200
imp 201 10
* 2 198
+ 203 0
= 26 204
imp 205 10
all 206
imp 207 10
imp 208 10
imp 202 209
imp 210 10
+ 14 2
= 212 4
imp 213 10
all 214
imp 215 10
= 3 33
imp 217 10
all 218
imp 219 10
* 1 40
s 221
= 25 222
imp 223 10
all 224
imp 225 10
v n9
* 2 222
+ 228 14
= 227 229
imp 230 10
all 231
imp 232 10
imp 233 10
imp 226 234
imp 235 10
* 121 40
s 237
= 32 238
imp 239 10
all 240
imp 241 10
* 2 238
+ 243 6
= 227 244
imp 245 10
all 246
imp 247 10
imp 248 10
imp 242 249
imp 250 10
imp 251 163
imp 236 252
imp 220 253
all 254
all 255
all 256
= 141 0
imp 258 10
all 259
imp 260 10
imp 257 261
imp 216 262
imp 211 263
imp 196 264
all 265
all 266
all 267
all 268
all 269
all 270
= 85 6
imp 272 10
all 273
imp 274 10
= 141 14
imp 276 10
all 277
imp 278 10
imp 147 159
imp 279 280
all 281
imp 282 10
imp 275 283
imp 284 10
* 83 4
s 286
= 85 287
imp 288 10
all 289
imp 290 10
* 2 287
+ 292 83
= 101 293
imp 294 10
all 295
imp 296 10
imp 297 10
imp 291 298
imp 299 10
* 1 4
s 301
= 25 302
imp 303 10
all 304
imp 305 10
* 2 302
+ 307 14
= 101 308
imp 309 10
all 310
imp 311 10
imp 312 10
imp 306 313
imp 314 10
= 3 26
imp 316 10
all 317
imp 318 10
* 1 33
s 320
= 25 321
imp 322 10
all 323
imp 324 10
* 2 321
+ 326 14
= 40 327
imp 328 10
all 329
imp 330 10
imp 331 10
imp 325 332
imp 333 10
* 121 33
s 335
= 32 336
imp 337 10
all 338
imp 339 10
* 2 336
+ 341 6
= 40 342
imp 343 10
all 344
imp 345 10
imp 346 10
imp 340 347
imp 348 10
imp 349 163
imp 334 350
imp 319 351
all 352
all 353
all 354
+ 6 2
= 356 0
imp 357 10
all 358
imp 359 10
imp 279 360
imp 360 279
imp 362 10
imp 361 363
imp 364 10
imp 355 365
imp 315 366
imp 300 367
imp 285 368
all 369
all 370
all 371
all 372
all 373
= 14 83
imp 375 10
* 84 2
+ 377 83
= 0 378
imp 379 10
all 380
imp 381 10
imp 163 159
imp 382 383
imp 376 384
all 385
all 386
all 387
s 84
+ 389 2
= 390 14
imp 391 10
all 392
imp 393 10
imp 285 365
all 395
= 25 6
imp 397 10
all 398
imp 399 10
imp 396 400
imp 174 401
imp 394 402
all 403
all 404
imp 405 10
imp 388 406
imp 407 10
imp 408 10
imp 374 409
imp 410 10
imp 411 10
imp 271 412
imp 413 10
imp 414 10
imp 181 415
imp 416 10
imp 417 10
imp 81 418
imp 419 10
* 6 6
* 421 2
= 422 14
imp 423 10
all 424
imp 425 10
imp 426 10
imp 285 427
all 428
imp 169 429
imp 64 430
imp 100 431
all 432
all 433
all 434
all 435
imp 426 146
all 437
imp 429 438
imp 438 429
imp 440 10
imp 439 441
imp 442 10
all 443
imp 285 362
all 445
imp 429 279
imp 360 447
imp 174 448
all 449
imp 446 450
all 451
all 452
imp 453 10
imp 444 454
imp 455 10
imp 456 10
imp 436 457
imp 458 10
imp 459 10
imp 420 460
imp 461 10
* 83 40
s 463
= 32 464
imp 465 10
all 466
imp 467 10
* 2 464
+ 469 6
= 227 470
imp 471 10
all 472
imp 473 10
imp 474 10
imp 468 475
imp 476 10
* 83 26
s 478
= 85 479
imp 480 10
all 481
imp 482 10
* 2 479
+ 484 83
= 33 485
imp 486 10
all 487
imp 488 10
imp 489 10
imp 483 490
imp 491 10
+ 5 2
s 101
* 494 40
s 495
= 493 496
imp 497 10
all 498
imp 499 10
* 2 496
+ 501 4
= 227 502
imp 503 10
all 504
imp 505 10
imp 506 10
imp 500 507
imp 508 10
* 494 26
s 510
= 3 511
imp 512 10
all 513
imp 514 10
* 2 511
+ 516 0
= 33 517
imp 518 10
all 519
imp 520 10
imp 521 10
imp 515 522
imp 523 10
= 3 40
imp 525 10
all 526
imp 527 10
v n11
* 1 529
s 530
= 25 531
imp 532 10
all 533
imp 534 10
v n12
* 2 531
+ 537 14
= 536 538
imp 539 10
all 540
imp 541 10
imp 542 10
imp 535 543
imp 544 10
* 121 529
s 546
= 32 547
imp 548 10
all 549
imp 550 10
* 2 547
+ 552 6
= 536 553
imp 554 10
all 555
imp 556 10
imp 557 10
imp 551 558
imp 559 10
+ 101 0
s 561
= 85 562
imp 563 10
all 564
imp 565 10
+ 26 4
s 567
= 141 568
imp 569 10
all 570
imp 571 10
= 2 562
imp 147 573
imp 572 574
all 575
imp 576 10
imp 566 577
imp 578 10
+ 4 14
s 580
* 6 581
= 2 582
imp 579 583
imp 579 10
imp 585 159
imp 586 10
imp 584 587
imp 588 10
imp 560 589
imp 545 590
imp 528 591
all 592
all 593
all 594
* 1 227
s 596
= 25 597
imp 598 10
all 599
imp 600 10
v n10
* 2 597
+ 603 14
= 602 604
imp 605 10
all 606
imp 607 10
imp 608 10
imp 601 609
imp 610 10
* 121 227
s 612
= 32 613
imp 614 10
all 615
imp 616 10
* 2 613
+ 618 6
= 602 619
imp 620 10
all 621
imp 622 10
imp 623 10
imp 617 624
imp 625 10
imp 626 589
imp 611 627
imp 528 628
all 629
all 630
all 631
* 2 14
= 0 633
imp 632 634
imp 595 635
imp 524 636
imp 509 637
imp 492 638
imp 477 639
all 640
all 641
all 642
all 643
all 644
all 645
all 646
all 647
all 648
imp 649 10
imp 81 650
imp 651 10
+ 101 2
= 653 26
imp 654 10
all 655
imp 656 10
= 170 4
imp 658 10
all 659
imp 660 10
= 422 101
imp 662 10
all 663
imp 664 10
imp 665 10
imp 285 666
all 667
* 14 6
= 669 0
= 141 101
imp 671 10
all 672
imp 673 10
+ 33 26
= 356 675
imp 676 10
all 677
imp 678 10
imp 674 679
imp 679 674
imp 681 10
imp 680 682
imp 683 10
imp 285 684
all 685
= 141 4
imp 687 10
all 688
imp 689 10
= 356 33
imp 691 10
all 692
imp 693 10
imp 690 694
imp 694 690
imp 696 10
imp 695 697
imp 698 10
imp 285 699
all 700
+ 26 101
s 702
+ 703 2
= 704 26
imp 705 10
all 706
imp 707 10
= 2 82
imp 708 709
+ 26 2
= 711 702
imp 712 10
all 713
imp 714 10
+ 227 0
+ 227 40
= 716 717
* 83 6
s 719
= 85 720
imp 721 10
all 722
imp 723 10
* 2 720
+ 725 83
= 14 726
imp 727 10
all 728
imp 729 10
imp 730 10
imp 724 731
imp 732 10
v n14
v n13
+ 734 735
= 25 736
imp 737 10
all 738
imp 739 10
* 24 6
s 741
+ 742 2
s 24
* 744 0
s 745
= 743 746
imp 747 10
all 748
imp 749 10
* 2 746
+ 751 741
= 4 752
imp 753 10
all 754
imp 755 10
imp 756 10
imp 750 757
imp 758 10
imp 64 759
imp 740 760
all 761
all 762
+ 494 2
+ 536 529
s 765
* 766 6
s 767
= 764 768
imp 769 10
all 770
imp 771 10
* 2 768
+ 773 101
= 14 774
imp 775 10
all 776
imp 777 10
imp 778 10
imp 772 779
imp 780 10
imp 781 10
imp 763 782
imp 783 10
imp 784 10
imp 733 785
imp 786 10
imp 787 10
all 788
imp 789 10
imp 790 10
all 791
imp 792 10
= 25 734
imp 794 10
all 795
imp 796 10
imp 797 760
all 798
all 799
s 536
* 801 6
s 802
= 493 803
imp 804 10
all 805
imp 806 10
* 2 803
+ 808 4
= 14 809
imp 810 10
all 811
imp 812 10
imp 813 10
imp 807 814
imp 815 10
imp 816 10
imp 800 817
imp 818 10
imp 819 10
imp 733 820
imp 821 10
imp 822 10
all 823
imp 824 10
imp 825 10
all 826
imp 827 10
= 25 40
imp 829 10
all 830
imp 831 10
imp 832 760
all 833
all 834
s 26
* 836 6
s 837
= 3 838
imp 839 10
all 840
imp 841 10
* 2 838
+ 843 0
= 14 844
imp 845 10
all 846
imp 847 10
imp 848 10
imp 842 849
imp 850 10
imp 851 10
imp 835 852
imp 853 10
imp 854 10
imp 733 855
imp 856 10
imp 857 10
all 858
imp 859 10
imp 860 10
all 861
imp 862 10
* 141 4
= 864 14
imp 865 10
imp 863 866
imp 867 10
imp 868 10
imp 828 869
imp 870 10
imp 871 10
imp 793 872
imp 873 10
imp 874 10
imp 718 875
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
imp 715 889
imp 890 10
imp 710 891
imp 892 10
* 4 2
* 0 6
= 894 895
imp 896 10
all 897
imp 898 10
imp 893 899
imp 701 900
imp 686 901
imp 670 902
imp 668 903
imp 661 904
imp 657 905
all 906
all 907
all 908
all 909
all 910
all 911
= 170 0
imp 913 10
all 914
imp 915 10
+ 4 2
= 917 895
imp 918 10
all 919
imp 920 10
imp 916 921
imp 893 922
imp 701 923
imp 686 924
imp 670 925
imp 668 926
imp 661 927
imp 657 928
all 929
all 930
all 931
all 932
all 933
all 934
imp 935 10
imp 912 936
imp 937 10
imp 938 10
imp 652 939
imp 940 10
imp 941 10
imp 462 942
imp 943 10"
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
= 25 18
imp 114 89
all 115
imp 116 89
all 117
all 118
= 8 6
imp 120 89
all 121
imp 122 89
all 123
= 5 1
= 25 5
imp 126 89
all 127
imp 128 89
imp 125 129
all 130
all 131
v n3
+ 133 1
= 134 17
imp 135 89
all 136
imp 137 89
= 134 5
imp 139 89
all 140
imp 141 89
imp 129 142
imp 138 143
all 144
all 145
all 146
v n4
+ 148 1
= 149 133
imp 150 89
all 151
imp 152 89
+ 148 17
+ 154 1
+ 133 5
= 155 156
imp 157 89
all 158
imp 159 89
imp 129 160
imp 153 161
all 162
all 163
all 164
all 165
* 148 17
+ 167 1
* 133 5
= 168 169
imp 170 89
all 171
imp 172 89
imp 129 173
imp 153 174
all 175
all 176
all 177
all 178
+ 156 1
= 180 18
imp 181 89
all 182
imp 183 89
imp 184 138
all 185
all 186
all 187
s 17
+ 189 1
= 190 6
imp 191 89
all 192
imp 193 89
imp 129 194
all 195
all 196
= 7 5
imp 198 89
all 199
imp 200 89
imp 201 89
all 202
= 190 5
imp 204 89
all 205
imp 206 89
imp 125 89
imp 207 208
all 209
all 210
= 1 0
imp 212 89
s 1
= 5 214
imp 215 89
all 216
imp 217 89
imp 213 218
all 219
imp 129 89
= 8 17
imp 222 89
all 223
imp 224 89
imp 221 225
all 226
all 227
imp 208 207
imp 129 229
all 230
all 231
imp 225 125
imp 129 233
all 234
all 235
= 8 0
imp 237 212
all 238
all 239
* 17 214
* 5 214
= 241 242
imp 243 37
imp 138 244
all 245
all 246
all 247
all 244
all 249
all 250
+ 51 1
= 252 6
imp 253 89
all 254
imp 255 89
all 256
= 252 17
imp 258 89
all 259
imp 260 89
= 252 5
imp 262 89
all 263
imp 264 89
= 252 69
imp 266 89
all 267
imp 268 89
imp 265 269
imp 261 270
all 271
all 272
* 133 1
= 274 17
imp 275 89
all 276
imp 277 89
= 274 69
imp 279 89
all 280
imp 281 89
imp 278 282
all 283
all 284
all 285
imp 194 129
all 287
all 288
= 25 69
imp 290 89
all 291
imp 292 89
imp 265 293
all 294
all 295
= 8 133
imp 297 89
all 298
imp 299 89
= 59 17
imp 301 89
all 302
imp 303 89
imp 300 304
imp 265 305
all 306
imp 142 89
imp 307 308
imp 309 89
imp 310 89
imp 265 311
imp 312 89
imp 313 89
all 314
imp 315 89
all 316
all 317
s 133
= 7 319
imp 320 89
all 321
imp 322 89
* 319 1
+ 324 5
= 325 17
imp 326 89
all 327
imp 328 89
imp 329 89
imp 323 330
imp 331 89
imp 332 89
all 333
imp 334 89
all 335
all 336
* 189 133
s 338
= 7 339
imp 340 89
all 341
imp 342 89
* 339 1
+ 344 5
= 345 148
imp 346 89
all 347
imp 348 89
imp 349 89
imp 343 350
imp 351 89
* 1 339
+ 353 5
= 148 354
imp 355 89
all 356
imp 357 89
imp 358 89
imp 343 359
imp 360 89
imp 352 361
all 362
all 363
all 364
all 365
imp 361 89
all 367
imp 368 89
all 369
all 370
all 371
imp 265 218
all 373
* 5 5
* 5 375
s 376
= 58 377
imp 378 89
all 379
imp 380 89
imp 265 381
all 382
* 133 17
* 384 59
* 169 70
= 385 386
all 387
all 388
all 389
all 390
= 252 148
imp 392 89
all 393
imp 394 89
= 8 148
imp 396 89
all 397
imp 398 89
v n5
= 59 400
imp 401 89
all 402
imp 403 89
imp 399 404
imp 265 405
all 406
= 25 133
imp 408 89
all 409
imp 410 89
= 7 17
imp 412 89
all 413
imp 414 89
* 189 400
s 416
* 417 5
* 319 400
s 419
* 420 1
s 421
= 418 422
imp 423 89
all 424
imp 425 89
imp 426 89
all 427
imp 428 89
imp 415 429
imp 411 430
imp 407 431
imp 395 432
all 433
all 434
all 435
all 436
s 70
* 5 438
+ 439 1
* 17 440
s 441
s 69
* 443 438
= 442 444
all 445
all 446
all 447
= 59 133
imp 449 89
all 450
imp 451 89
imp 225 452
imp 265 453
all 454
= 7 133
imp 456 89
all 457
imp 458 89
* 6 148
s 460
* 461 1
* 319 148
s 463
* 464 17
s 465
= 462 466
imp 467 89
all 468
imp 469 89
imp 459 470
all 471
imp 472 89
all 473
imp 474 89
imp 455 475
imp 261 476
all 477
all 478
s 324
+ 384 5
* 480 481
+ 17 482
* 1 481
+ 484 17
* 485 319
+ 486 5
= 483 487
all 488
all 489
all 490
all 491
= 190 464
imp 493 89
all 494
imp 495 89
* 1 464
+ 497 17
= 400 498
imp 499 89
all 500
imp 501 89
imp 502 89
imp 496 503
imp 504 89
* 464 1
= 506 5
imp 507 89
all 508
imp 509 89
+ 400 5
= 511 498
imp 512 89
all 513
imp 514 89
imp 515 89
imp 496 516
imp 517 89
imp 510 518
imp 505 519
all 520
all 521
all 522
all 523
all 524
= 252 133
imp 526 89
all 527
imp 528 89
= 59 148
imp 530 89
all 531
imp 532 89
imp 300 533
imp 265 534
all 535
= 5 498
imp 537 89
all 538
imp 539 89
imp 540 89
imp 496 541
imp 542 89
= 190 400
imp 544 89
all 545
imp 546 89
v n6
* 189 548
s 549
= 7 550
imp 551 89
all 552
imp 553 89
v n7
* 1 550
+ 556 5
= 555 557
imp 558 89
all 559
imp 560 89
imp 561 89
imp 554 562
imp 563 89
= 133 557
imp 565 89
all 566
imp 567 89
imp 568 89
imp 554 569
imp 570 89
imp 564 571
imp 547 572
all 573
all 574
imp 575 89
imp 543 576
imp 577 89
imp 578 89
all 579
imp 580 89
imp 300 581
imp 536 582
imp 529 583
all 584
all 585
all 586
all 587
imp 361 399
all 589
all 590
all 591
all 592
imp 221 415
all 594
all 595
s 148
+ 597 1
s 400
= 598 599
imp 600 89
all 601
imp 602 89
* 597 5
+ 604 133
= 605 400
* 597 1
+ 607 17
= 608 400
imp 609 225
imp 606 610
imp 603 611
all 612
all 613
all 614
all 615
all 616
all 617
= 190 319
imp 619 89
all 620
imp 621 89
+ 324 17
= 623 148
imp 624 89
all 625
imp 626 89
imp 627 89
imp 622 628
imp 629 89
= 325 148
imp 631 89
all 632
imp 633 89
imp 634 89
imp 323 635
imp 636 89
imp 637 125
imp 630 638
all 639
all 640
all 641
all 642
imp 361 352
all 644
all 645
all 646
all 647
= 7 464
imp 649 89
all 650
imp 651 89
+ 497 5
= 400 653
imp 654 89
all 655
imp 656 89
imp 657 89
imp 652 658
imp 659 89
imp 660 125
imp 505 661
all 662
all 663
all 664
all 665
all 666
= 149 5
imp 668 89
all 669
imp 670 89
* 189 148
s 672
= 7 673
imp 674 89
all 675
imp 676 89
* 1 673
+ 678 5
= 133 679
imp 680 89
all 681
imp 682 89
imp 683 89
imp 677 684
imp 685 89
imp 564 686
imp 547 687
all 688
all 689
imp 690 89
all 691
imp 692 89
imp 671 693
imp 307 694
imp 265 695
all 696
all 697
all 698
all 699
+ 319 1
s 604
= 701 702
imp 703 89
all 704
imp 705 89
* 1 702
+ 707 133
= 17 708
imp 709 89
all 710
imp 711 89
imp 712 89
imp 706 713
imp 714 89
= 190 548
imp 716 89
all 717
imp 718 89
* 189 555
s 720
= 7 721
imp 722 89
all 723
imp 724 89
v n8
* 1 721
+ 727 5
= 726 728
imp 729 89
all 730
imp 731 89
imp 732 89
imp 725 733
imp 734 89
imp 735 361
imp 719 736
all 737
all 738
imp 739 89
imp 715 740
imp 741 89
imp 742 89
all 743
imp 744 89
imp 745 89
all 746
imp 747 89
all 748
all 749
all 750
all 751
s 51
+ 753 1
= 754 319
imp 755 89
all 756
imp 757 89
= 59 597
imp 759 89
all 760
imp 761 89
= 1 51
imp 763 89
= 1 319
imp 764 765
imp 762 766
all 767
imp 768 89
imp 758 769
imp 770 89
* 5 189
= 1 772
imp 771 773
imp 771 89
= 1 5
imp 775 776
imp 777 89
imp 774 778
imp 779 89
imp 780 265
imp 261 781
all 782
all 783
all 784
* 51 133
s 786
= 754 787
imp 788 89
all 789
imp 790 89
* 1 787
+ 792 51
= 148 793
imp 794 89
all 795
imp 796 89
imp 797 89
imp 791 798
imp 799 89
= 701 400
imp 801 89
all 802
imp 803 89
* 319 548
s 805
= 190 806
imp 807 89
all 808
imp 809 89
* 1 806
+ 811 17
= 555 812
imp 813 89
all 814
imp 815 89
imp 816 89
imp 810 817
imp 818 89
s 319
* 820 548
s 821
= 7 822
imp 823 89
all 824
imp 825 89
* 1 822
+ 827 5
= 555 828
imp 829 89
all 830
imp 831 89
imp 832 89
imp 826 833
imp 834 89
imp 835 780
imp 819 836
imp 804 837
all 838
all 839
all 840
imp 841 265
imp 361 842
imp 800 843
all 844
all 845
all 846
all 847
= 70 5
imp 849 89
all 850
imp 851 89
= 274 5
imp 853 89
all 854
imp 855 89
imp 852 856
imp 278 857
all 858
all 859
all 860
imp 780 852
all 862
all 863
all 864
= 7 417
imp 866 89
all 867
imp 868 89
* 1 417
+ 870 5
= 548 871
imp 872 89
all 873
imp 874 89
imp 875 89
imp 869 876
imp 877 89
* 597 400
s 879
= 701 880
imp 881 89
all 882
imp 883 89
* 1 880
+ 885 133
= 548 886
imp 887 89
all 888
imp 889 89
imp 890 89
imp 884 891
imp 892 89
= 25 148
imp 894 89
all 895
imp 896 89
= 701 555
imp 898 89
all 899
imp 900 89
* 319 726
s 902
= 190 903
imp 904 89
all 905
imp 906 89
v n9
* 1 903
+ 909 17
= 908 910
imp 911 89
all 912
imp 913 89
imp 914 89
imp 907 915
imp 916 89
* 820 726
s 918
= 7 919
imp 920 89
all 921
imp 922 89
* 1 919
+ 924 5
= 908 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 923 930
imp 931 89
imp 932 780
imp 917 933
imp 901 934
all 935
all 936
all 937
imp 938 452
imp 897 939
imp 893 940
imp 878 941
all 942
all 943
all 944
all 945
all 946
all 947
imp 213 129
imp 852 949
all 950
all 951
= 48 5
imp 953 89
all 954
imp 955 89
imp 956 212
all 957
imp 304 125
imp 852 959
all 960
all 961
= 59 51
imp 963 89
all 964
imp 965 89
imp 966 763
all 967
= 754 5
imp 969 89
all 970
imp 971 89
imp 764 776
imp 304 973
all 974
imp 975 89
imp 972 976
imp 977 89
imp 966 89
imp 978 979
all 980
= 754 17
imp 982 89
all 983
imp 984 89
= 1 17
imp 764 986
imp 452 987
all 988
imp 989 89
imp 985 990
imp 991 89
imp 852 125
imp 125 852
imp 994 89
imp 993 995
imp 996 89
imp 978 997
imp 992 998
all 999
all 1000
imp 237 89
all 1002
imp 1003 89
imp 1004 212
all 1005
imp 304 304
imp 102 1007
all 1008
imp 1009 89
imp 92 1010
imp 1011 89
imp 1012 89
imp 102 1013
imp 1014 89
all 1015
+ 69 1
= 1017 133
imp 1018 89
imp 459 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 265 1027
all 1028
all 1029
= 17 0
= 1 133
imp 1031 1032
+ 274 5
= 1034 148
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 459 1039
imp 1040 89
imp 529 1041
imp 1042 89
imp 1033 1043
imp 1044 89
imp 1021 1045
all 1046
all 1047
all 1048
all 1049
= 5 0
imp 1051 986
+ 70 5
= 1053 133
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
imp 415 1058
imp 1059 89
imp 261 1060
imp 1061 89
imp 1052 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
all 1067
all 1068
imp 452 304
imp 533 1070
all 1071
imp 1072 89
imp 304 1073
imp 1074 89
imp 1075 89
imp 452 1076
imp 1077 89
imp 533 304
imp 452 1079
all 1080
imp 1081 89
imp 452 1082
imp 1083 89
imp 1084 89
imp 304 1085
imp 1086 89
imp 1078 1087
all 1088
all 1089
all 1090
= 274 18
imp 1092 89
all 1093
imp 1094 89
imp 1095 856
imp 278 1096
all 1097
all 1098
all 1099
imp 1095 278
imp 856 1101
all 1102
all 1103
all 1104
+ 17 169
+ 0 274
= 1106 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
imp 1114 852
all 1115
all 1116
* 400 5
+ 148 1118
* 400 1
+ 133 1120
= 1119 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
+ 133 1118
+ 17 1120
= 1129 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
all 1135
imp 1136 89
= 1119 1130
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1137 1144
imp 1128 1145
all 1146
all 1147
all 1148
all 1149
* 148 5
+ 133 1151
* 148 1
+ 17 1153
= 1152 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
+ 17 1151
+ 133 1153
= 1162 1163
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1161 1170
all 1171
all 1172
all 1173
= 1153 133
imp 1175 89
all 1176
imp 1177 89
imp 1161 1137
imp 1178 1179
all 1180
all 1181
all 1182
all 1183
imp 852 1114
all 1185
all 1186
imp 404 304
imp 533 1188
all 1189
imp 1190 89
imp 533 1191
imp 1192 89
imp 1193 89
imp 452 1194
imp 1195 89
imp 452 1188
all 1197
imp 1198 89
imp 533 1199
imp 1200 89
imp 1201 89
imp 304 1202
imp 1203 89
imp 1196 1204
imp 1128 1205
all 1206
all 1207
all 1208
all 1209
imp 1031 1051
= 7 148
imp 1212 89
all 1213
imp 1214 89
+ 384 1
= 1216 148
imp 1217 89
imp 1215 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 529 1223
imp 1224 89
imp 1211 1225
imp 1226 89
imp 1021 1227
all 1228
all 1229
all 1230
all 1231
imp 1051 212
imp 261 1024
imp 1234 89
imp 1233 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
all 1240
all 1241
* 148 133
+ 1243 17
= 1244 400
imp 1245 89
imp 804 1246
imp 1247 89
= 7 400
imp 1249 89
all 1250
imp 1251 89
+ 1151 1
= 1253 400
imp 1254 89
imp 1252 1255
imp 1256 89
= 133 5
= 17 1
imp 1259 89
imp 1258 1260
imp 1261 89
imp 1257 1262
imp 1248 1263
all 1264
all 1265
all 1266
all 1267
all 1268
all 1269
imp 1045 1021
imp 1227 1271
imp 529 1272
all 1273
all 1274
all 1275
all 1276
imp 1045 1018
imp 1227 1278
all 1279
all 1280
all 1281
all 1282
+ 148 274
= 1106 1284
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1064 1291
all 1292
all 1293
all 1294
= 133 0
= 5 17
imp 1296 1297
= 190 148
imp 1299 89
all 1300
imp 1301 89
+ 1153 17
= 1303 133
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
imp 1302 1308
imp 1309 89
imp 395 1310
imp 1311 89
imp 1298 1312
imp 1313 89
imp 404 1079
all 1315
imp 1316 89
imp 452 1317
imp 1318 89
imp 1319 89
imp 533 1320
imp 1321 89
imp 1204 1322
imp 1314 1323
all 1324
all 1325
all 1326
all 1327
imp 1078 89
all 1329
imp 1330 89
imp 411 1331
all 1332
all 1333
all 1334
all 1331
all 1336
* 384 1
= 1338 169
imp 1339 89
all 1340
imp 1341 89
imp 852 1342
all 1343
all 1344
all 1345
imp 1031 89
imp 1342 852
imp 1347 1348
all 1349
all 1350
all 1351
= 274 400
imp 1353 89
all 1354
imp 1355 89
= 274 148
imp 1357 89
all 1358
imp 1359 89
= 59 548
imp 1361 89
all 1362
imp 1363 89
imp 404 533
imp 1364 1365
all 1366
imp 1367 89
imp 1360 1368
imp 1369 89
imp 1370 89
imp 1356 1371
imp 1372 89
* 17 400
= 59 1374
imp 1375 89
all 1376
imp 1377 89
* 17 148
= 59 1379
imp 1380 89
all 1381
imp 1382 89
* 17 133
= 59 1384
imp 1385 89
all 1386
imp 1387 89
imp 1383 1388
imp 1378 1389
imp 1373 1390
all 1391
all 1392
all 1393
all 1394
all 1395
all 994
all 1397
imp 304 763
imp 452 1399
all 1400
= 55 17
imp 1402 89
all 1403
imp 1404 89
imp 304 966
imp 452 1406
all 1407
imp 1408 89
imp 97 1409
imp 1410 89
imp 1411 89
imp 1405 1412
imp 1413 89
imp 1401 1414
all 1415
all 1416
imp 452 763
imp 304 1418
all 1419
= 59 384
imp 1421 89
all 1422
imp 1423 89
imp 1424 452
imp 452 1424
imp 1426 89
imp 1425 1427
imp 1428 89
imp 1420 1429
all 1430
all 1431
all 1432
imp 533 763
imp 304 1434
all 1435
imp 1424 304
imp 304 1424
imp 1438 89
imp 1437 1439
imp 1440 89
imp 1436 1441
all 1442
all 1443
all 1444
= 754 133
imp 1446 89
all 1447
imp 1448 89
imp 764 1032
imp 533 1450
all 1451
imp 1452 89
imp 1449 1453
imp 1454 89
imp 278 89
imp 1456 856
imp 282 1457
imp 1457 282
imp 1459 89
imp 1458 1460
imp 1461 89
imp 1455 1462
all 1463
all 1464
all 1465
imp 452 399
imp 399 452
imp 1468 89
imp 1467 1469
imp 1470 89
= 754 597
imp 1472 89
all 1473
imp 1474 89
= 59 599
imp 1476 89
all 1477
imp 1478 89
= 1 597
imp 764 1480
imp 1479 1481
all 1482
imp 1483 89
imp 1475 1484
imp 1485 89
* 17 319
= 5 1487
imp 1486 1488
imp 1486 89
imp 1490 1297
imp 1491 89
imp 1489 1492
imp 1493 89
= 8 597
imp 1495 89
all 1496
imp 1497 89
imp 304 1498
imp 1498 304
imp 1500 89
imp 1499 1501
imp 1502 89
imp 1494 1503
imp 1471 1504
imp 978 1505
all 1506
all 1507
all 1508
all 1509
* 51 148
s 1511
= 754 1512
imp 1513 89
all 1514
imp 1515 89
* 1 1512
+ 1517 51
= 400 1518
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 1516 1523
imp 1524 89
= 701 548
imp 1526 89
all 1527
imp 1528 89
* 319 555
s 1530
= 190 1531
imp 1532 89
all 1533
imp 1534 89
* 1 1531
+ 1536 17
= 726 1537
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
imp 1535 1542
imp 1543 89
* 820 555
s 1545
= 7 1546
imp 1547 89
all 1548
imp 1549 89
* 1 1546
+ 1551 5
= 726 1552
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
imp 1550 1557
imp 1558 89
imp 1559 780
imp 1544 1560
imp 1529 1561
all 1562
all 1563
all 1564
imp 304 300
imp 305 89
imp 1566 1567
imp 1568 89
imp 1565 1569
imp 505 1570
imp 1525 1571
imp 978 1572
all 1573
all 1574
all 1575
all 1576
all 1577
+ 1 1
= 5 1579
imp 1580 89
all 1581
imp 1582 89
* 753 1
= 1584 5
imp 1585 89
all 1586
imp 1587 89
imp 1583 1588
imp 1588 1583
imp 1590 89
imp 1589 1591
imp 1592 89
all 1593
* 0 0
+ 1595 1
= 1596 0
imp 1597 89
all 1598
imp 1599 89
* 51 51
= 252 1601
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
imp 1600 1606
imp 1607 89
imp 207 89
imp 1609 225
all 1610
all 1611
s 375
+ 1613 1
* 6 6
= 1614 1615
imp 1616 89
all 1617
imp 1618 89
all 1619
+ 375 1
= 1621 375
imp 1622 89
all 1623
imp 1624 89
imp 1619 89
imp 1625 1626
imp 1627 89
all 1628
= 1621 17
imp 1630 89
all 1631
imp 1632 89
= 190 1615
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
imp 1633 1638
imp 1639 89
= 1621 319
imp 1641 89
all 1642
imp 1643 89
+ 820 1
= 1645 1615
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 1644 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1640 1655
all 1656
all 1657
imp 1640 89
all 1659
imp 1660 89
all 1661
= 5 51
imp 1663 89
imp 978 89
imp 208 1665
imp 1664 1666
imp 852 1667
all 1668
all 1669
imp 207 1665
imp 985 1671
imp 852 1672
all 1673
all 1674
= 598 133
imp 1676 89
all 1677
imp 1678 89
s 167
+ 1680 1
= 1681 169
imp 1682 89
all 1683
imp 1684 89
imp 129 1685
imp 261 1686
imp 1679 1687
all 1688
all 1689
all 1690
all 1691
= 7 375
imp 1693 89
all 1694
imp 1695 89
imp 972 1696
all 1697
imp 1640 415
imp 985 1699
all 1700
all 1701
all 1699
imp 972 1703
all 1704
imp 776 89
imp 1706 89
imp 764 1707
imp 1708 89
imp 1709 89
imp 304 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1665 1715
imp 972 1716
all 1717
imp 1051 89
imp 213 1719
imp 852 1720
all 1721
all 1722
imp 415 89
imp 972 1724
imp 1725 89
imp 1726 89
imp 304 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1665 1732
imp 972 1733
all 1734
* 17 17
+ 1736 1
= 1737 133
imp 1738 89
all 1739
imp 1740 89
= 1621 133
imp 1742 89
all 1743
imp 1744 89
= 701 1615
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 1745 1750
imp 1751 89
imp 1752 129
imp 1741 1753
all 1754
all 1755
all 1756
all 1753
imp 304 89
imp 1758 1759
imp 972 1760
all 1761
imp 1762 89
imp 972 1763
imp 1764 89
imp 978 1765
imp 1765 978
imp 1767 89
imp 1766 1768
imp 1769 89
all 1770
imp 452 89
imp 225 1772
imp 972 1773
all 1774
imp 1775 992
imp 1637 1776
imp 985 1777
all 1778
all 1779
= 754 753
imp 1781 89
all 1782
imp 1783 89
= 59 753
imp 1785 89
all 1786
imp 1787 89
= 1 753
imp 764 1789
imp 1788 1790
all 1791
imp 1792 89
imp 1784 1793
imp 1794 89
imp 1583 1789
imp 1789 1583
imp 1797 89
imp 1796 1798
imp 1799 89
imp 978 1800
all 1801
= 17 51
imp 1803 89
+ 1584 51
= 133 1805
imp 1806 89
all 1807
imp 1808 89
imp 780 776
imp 1809 1810
imp 1804 1811
all 1812
all 1813
all 1814
imp 978 1759
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 764 1820
all 1821
= 753 0
imp 1823 776
= 252 753
imp 1825 89
all 1826
imp 1827 89
= 7 753
imp 1829 89
all 1830
imp 1831 89
+ 1584 5
= 1833 17
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
imp 1832 1838
imp 1839 89
imp 1828 1840
imp 1841 89
imp 1824 1842
imp 1843 89
imp 213 763
imp 1844 1845
all 1846
all 1847
+ 17 148
+ 1849 1118
+ 17 133
+ 1851 1120
= 1850 1852
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 1128
all 1860
all 1861
all 1862
all 1863
imp 1128 1859
all 1865
all 1866
all 1867
all 1868
+ 133 17
+ 1870 1153
= 1152 1871
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 856
imp 856 1878
imp 1880 89
imp 1879 1881
imp 1882 89
all 1883
all 1884
all 1885
+ 1851 1
= 1887 5
imp 1888 89
all 1889
imp 1890 89
imp 207 1891
imp 1161 1892
all 1893
all 1894
all 1895
+ 5 133
= 190 1897
imp 1898 89
all 1899
imp 1900 89
imp 1901 129
imp 1161 1902
all 1903
all 1904
all 1905
= 190 133
imp 1907 89
all 1908
imp 1909 89
imp 459 125
imp 1910 1911
imp 1161 1912
all 1913
all 1914
all 1915
+ 17 274
= 1106 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
all 1924
all 1925
* 0 5
+ 133 1927
+ 17 48
= 1928 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 125
imp 125 1936
imp 1938 89
imp 1937 1939
imp 1940 89
all 1941
all 1942
= 148 0
= 5 133
imp 1944 1945
= 252 400
imp 1947 89
all 1948
imp 1949 89
+ 1120 17
= 1951 148
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 547 1956
imp 1957 89
imp 1950 1958
imp 1959 89
imp 1946 1960
imp 1961 89
imp 1944 986
+ 1120 5
= 1964 133
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
imp 1252 1969
imp 1970 89
imp 1950 1971
imp 1972 89
imp 1963 1973
imp 1974 89
* 548 5
+ 400 1976
* 548 1
+ 148 1978
= 1977 1979
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1986 125
imp 125 1986
imp 1988 89
imp 1987 1989
imp 1990 89
imp 1975 1991
imp 1962 1992
all 1993
all 1994
all 1995
all 1996
all 1997
imp 1031 1945
+ 274 17
= 2000 148
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
imp 1910 2005
imp 2006 89
imp 529 2007
imp 2008 89
imp 1999 2009
imp 2010 89
imp 1045 125
imp 2011 2012
all 2013
all 2014
all 2015
all 2016
= 1053 0
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
imp 415 2022
imp 2023 89
imp 261 2024
imp 2025 89
imp 1233 2026
imp 2027 89
imp 2028 212
all 2029
all 2030
= 70 133
imp 2032 89
all 2033
imp 2034 89
imp 212 2035
imp 2035 212
imp 2037 89
imp 2036 2038
imp 2039 89
imp 1064 2040
all 2041
all 2042
all 2043
+ 148 69
+ 133 70
= 2045 2046
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 1051 1032
= 1053 148
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 415 2059
imp 2060 89
imp 261 2061
imp 2062 89
imp 2054 2063
imp 2064 89
imp 2065 986
all 2066
imp 207 2067
imp 2053 2068
all 2069
all 2070
all 2071
imp 1844 212
all 2073
imp 1583 2074
imp 2074 1583
imp 2076 89
imp 2075 2077
imp 2078 89
all 2079
imp 1583 89
imp 1844 763
all 2082
imp 2081 2083
imp 2083 2081
imp 2085 89
imp 2084 2086
imp 2087 89
all 2088
* 753 5
+ 2090 51
= 1584 2091
imp 2092 89
all 2093
all 2094
imp 2094 89
imp 2096 89
all 2097
= 2091 1579
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
= 5 1805
imp 2105 89
all 2106
imp 2107 89
imp 2081 2108
imp 2108 2081
imp 2110 89
imp 2109 2111
imp 2112 89
all 2113
imp 1588 89
imp 2108 2115
all 2116
s 753
= 754 2118
imp 2119 89
all 2120
imp 2121 89
= 59 2118
imp 2123 89
all 2124
imp 2125 89
= 1 2118
imp 764 2127
imp 2126 2128
all 2129
imp 2130 89
imp 2122 2131
imp 2132 89
+ 2118 1
= 2134 17
imp 2135 89
all 2136
imp 2137 89
imp 978 1569
all 2139
imp 2140 207
imp 265 2141
imp 2138 2142
all 2143
all 2144
imp 2145 89
imp 1815 2146
imp 2147 89
imp 2148 89
imp 1578 2149
imp 2150 89
imp 2151 89
imp 948 2152
imp 2153 89
imp 2154 89
imp 848 2155
imp 2156 89
imp 2157 89
imp 752 2158
imp 2159 89
* 375 1
= 2161 133
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 978 2166
all 2167
= 2161 384
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
imp 978 2173
all 2174
imp 1759 2175
imp 978 2176
imp 2168 2177
all 2178
all 2179
= 2161 17
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
imp 978 2185
all 2186
imp 841 2187
imp 361 2188
imp 800 2189
all 2190
all 2191
all 2192
all 2193
imp 2184 763
all 2195
imp 2187 2196
imp 2196 2187
imp 2198 89
imp 2197 2199
imp 2200 89
all 2201
imp 978 305
all 2203
imp 2187 304
imp 300 2205
imp 265 2206
all 2207
imp 2204 2208
all 2209
all 2210
imp 2211 89
imp 2202 2212
imp 2213 89
imp 2214 89
imp 2194 2215
imp 2216 89
imp 2217 89
imp 2160 2218
imp 2219 89
* 51 726
s 2221
= 7 2222
imp 2223 89
all 2224
imp 2225 89
* 1 2222
+ 2227 5
= 908 2228
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
imp 2226 2233
imp 2234 89
* 51 548
s 2236
= 754 2237
imp 2238 89
all 2239
imp 2240 89
* 1 2237
+ 2242 51
= 555 2243
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
imp 2241 2248
imp 2249 89
* 599 726
s 2251
= 598 2252
imp 2253 89
all 2254
imp 2255 89
* 1 2252
+ 2257 148
= 908 2258
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 2256 2263
imp 2264 89
* 599 548
s 2266
= 701 2267
imp 2268 89
all 2269
imp 2270 89
* 1 2267
+ 2272 133
= 555 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 2271 2278
imp 2279 89
= 701 726
imp 2281 89
all 2282
imp 2283 89
v n11
* 319 2285
s 2286
= 190 2287
imp 2288 89
all 2289
imp 2290 89
v n12
* 1 2287
+ 2293 17
= 2292 2294
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
imp 2291 2299
imp 2300 89
* 820 2285
s 2302
= 7 2303
imp 2304 89
all 2305
imp 2306 89
* 1 2303
+ 2308 5
= 2292 2309
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
imp 2307 2314
imp 2315 89
+ 400 133
s 2317
= 754 2318
imp 2319 89
all 2320
imp 2321 89
+ 548 148
s 2323
= 59 2324
imp 2325 89
all 2326
imp 2327 89
= 1 2318
imp 764 2329
imp 2328 2330
all 2331
imp 2332 89
imp 2322 2333
imp 2334 89
s 154
* 5 2336
= 1 2337
imp 2335 2338
imp 2335 89
imp 2340 776
imp 2341 89
imp 2339 2342
imp 2343 89
imp 2316 2344
imp 2301 2345
imp 2284 2346
all 2347
all 2348
all 2349
* 319 908
s 2351
= 190 2352
imp 2353 89
all 2354
imp 2355 89
v n10
* 1 2352
+ 2358 17
= 2357 2359
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 2356 2364
imp 2365 89
* 820 908
s 2367
= 7 2368
imp 2369 89
all 2370
imp 2371 89
* 1 2368
+ 2373 5
= 2357 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
imp 2372 2379
imp 2380 89
imp 2381 2344
imp 2366 2382
imp 2284 2383
all 2384
all 2385
all 2386
* 1 17
= 133 2388
imp 2387 2389
imp 2350 2390
imp 2280 2391
imp 2265 2392
imp 2250 2393
imp 2235 2394
all 2395
all 2396
all 2397
all 2398
all 2399
all 2400
all 2401
all 2402
all 2403
imp 2404 89
imp 752 2405
imp 2406 89
imp 304 452
imp 978 2408
all 2409
imp 2410 304
imp 2187 2411
imp 265 2412
all 2413
all 2414
* 51 5
s 2416
= 754 2417
imp 2418 89
all 2419
imp 2420 89
* 1 2417
+ 2422 51
= 17 2423
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 2421 2428
imp 2429 89
= 190 0
imp 2431 89
all 2432
imp 2433 89
* 189 5
s 2435
+ 2436 1
s 189
* 2438 133
s 2439
= 2437 2440
imp 2441 89
all 2442
imp 2443 89
* 1 2440
+ 2445 2435
= 148 2446
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
imp 2444 2451
imp 2452 89
imp 361 2453
imp 2434 2454
all 2455
all 2456
imp 2430 89
imp 2457 2458
imp 2459 89
imp 2460 89
imp 2430 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
* 189 726
s 2470
= 7 2471
imp 2472 89
all 2473
imp 2474 89
* 1 2471
+ 2476 5
= 908 2477
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 2475 2482
imp 2483 89
imp 2484 564
imp 547 2485
all 2486
all 2487
= 400 679
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
imp 677 2493
imp 2494 89
imp 2495 564
imp 1910 2496
imp 2488 2497
all 2498
all 2499
all 2500
all 2501
all 2502
all 2503
all 2504
imp 719 2454
all 2506
all 2507
imp 715 89
imp 2508 2509
imp 2510 89
imp 2511 89
imp 2430 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
s 548
= 190 2521
imp 2522 89
all 2523
imp 2524 89
imp 2525 2454
all 2526
all 2527
* 597 133
s 2529
+ 2530 1
s 597
* 2532 5
s 2533
= 2531 2534
imp 2535 89
all 2536
imp 2537 89
* 1 2534
+ 2539 2529
= 17 2540
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
imp 2538 2545
imp 2546 89
imp 2547 89
imp 2528 2548
imp 2549 89
imp 2550 89
imp 2430 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2520 2559
all 2560
all 2561
imp 2520 89
all 2563
imp 2564 89
all 2565
= 701 2417
imp 2567 89
all 2568
imp 2569 89
+ 2422 133
= 17 2571
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
imp 2570 2576
imp 2577 89
imp 2578 89
imp 2457 2579
imp 2580 89
imp 2581 89
imp 2430 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 763
all 2591
= 701 2534
imp 2593 89
all 2594
imp 2595 89
+ 2539 133
= 17 2597
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 2596 2602
imp 2603 89
imp 2604 89
imp 2528 2605
imp 2606 89
imp 2607 89
imp 2430 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
= 190 555
imp 2617 89
all 2618
imp 2619 89
imp 2620 2454
all 2621
all 2622
* 599 5
s 2624
= 701 2625
imp 2626 89
all 2627
imp 2628 89
* 1 2625
+ 2630 133
= 17 2631
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
imp 2629 2636
imp 2637 89
imp 2638 89
imp 2623 2639
imp 2640 89
imp 2641 89
imp 2430 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
* 189 1
= 5 2651
imp 2652 89
imp 2650 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2616 2658
all 2659
all 2660
imp 856 138
imp 2520 2662
all 2663
all 2664
imp 978 2665
all 2666
= 598 2625
imp 2668 89
all 2669
imp 2670 89
+ 2630 148
= 17 2672
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
imp 2671 2677
imp 2678 89
imp 2679 89
imp 2623 2680
imp 2681 89
imp 2682 89
imp 2430 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2650 125
imp 2691 2692
all 2693
all 2694
all 2695
s 555
+ 2697 1
= 2698 548
imp 2699 89
all 2700
imp 2701 89
imp 2702 1944
+ 548 1
= 2704 555
imp 2705 89
all 2706
imp 2707 89
+ 908 133
= 2709 2357
v n15
= 190 2711
imp 2712 89
all 2713
imp 2714 89
imp 2715 2454
all 2716
all 2717
+ 599 1
v n13
s 2720
* 2721 5
s 2722
= 2719 2723
imp 2724 89
all 2725
imp 2726 89
* 1 2723
+ 2728 400
= 17 2729
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
imp 2727 2734
imp 2735 89
imp 2736 89
imp 2718 2737
imp 2738 89
imp 2739 89
imp 2430 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
v n14
= 190 2749
imp 2750 89
all 2751
imp 2752 89
imp 2753 2454
all 2754
all 2755
s 2292
* 2757 5
s 2758
= 598 2759
imp 2760 89
all 2761
imp 2762 89
* 1 2759
+ 2764 148
= 17 2765
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
imp 2763 2770
imp 2771 89
imp 2772 89
imp 2756 2773
imp 2774 89
imp 2775 89
imp 2430 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
= 190 726
imp 2785 89
all 2786
imp 2787 89
imp 2788 2454
all 2789
all 2790
* 2521 5
s 2792
= 701 2793
imp 2794 89
all 2795
imp 2796 89
* 1 2793
+ 2798 133
= 17 2799
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
imp 2797 2804
imp 2805 89
imp 2806 89
imp 2791 2807
imp 2808 89
imp 2809 89
imp 2430 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
* 59 726
= 2819 17
imp 2820 89
imp 2818 2821
imp 2822 89
imp 2823 89
imp 2784 2824
imp 2825 89
imp 2826 89
imp 2748 2827
imp 2828 89
imp 2829 89
imp 2710 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2708 2844
imp 2845 89
imp 2703 2846
imp 2847 89
= 2317 548
= 190 2285
imp 2850 89
all 2851
imp 2852 89
imp 2853 2454
all 2854
all 2855
s 908
* 2857 5
s 2858
= 2719 2859
imp 2860 89
all 2861
imp 2862 89
* 1 2859
+ 2864 400
= 17 2865
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
imp 2863 2870
imp 2871 89
imp 2872 89
imp 2856 2873
imp 2874 89
imp 2875 89
imp 2430 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
= 190 2357
imp 2885 89
all 2886
imp 2887 89
imp 2888 2454
all 2889
all 2890
s 726
* 2892 5
s 2893
= 598 2894
imp 2895 89
all 2896
imp 2897 89
* 1 2894
+ 2899 148
= 17 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
imp 2898 2905
imp 2906 89
imp 2907 89
imp 2891 2908
imp 2909 89
imp 2910 89
imp 2430 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
* 59 148
= 2920 17
imp 2818 2921
imp 2919 2922
imp 2884 2923
imp 2849 2924
imp 2848 2925
all 2926
all 2927
all 2928
all 2929
all 2930
all 2931
all 2932
imp 2520 852
imp 261 2934
all 2935
all 2936
+ 726 548
= 190 2938
imp 2939 89
all 2940
imp 2941 89
imp 2942 2454
all 2943
all 2944
* 2324 5
s 2946
= 701 2947
imp 2948 89
all 2949
imp 2950 89
* 1 2947
+ 2952 133
= 17 2953
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
imp 2951 2958
imp 2959 89
imp 2960 89
imp 2945 2961
imp 2962 89
imp 2963 89
imp 2430 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2972 856
all 2973
all 2974
imp 2520 2975
all 2976
all 2977
= 598 2793
imp 2979 89
all 2980
imp 2981 89
+ 2798 148
= 17 2983
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
imp 2982 2988
imp 2989 89
imp 2990 89
imp 2791 2991
imp 2992 89
imp 2993 89
imp 2430 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 2650 852
imp 3002 3003
all 3004
all 3005
imp 129 3006
all 3007
all 3008
imp 2520 856
all 3010
imp 129 3011
imp 261 3012
all 3013
all 3014
= 754 400
imp 3016 89
all 3017
imp 3018 89
= 1 400
imp 764 3020
imp 1364 3021
all 3022
imp 3023 89
imp 3019 3024
imp 3025 89
= 598 400
imp 3027 89
all 3028
imp 3029 89
+ 400 1
= 3031 17
imp 3032 89
all 3033
imp 3034 89
= 1870 5
imp 1302 212
= 149 17
imp 3038 89
all 3039
imp 3040 89
+ 555 133
= 3042 400
= 2719 2894
imp 3044 89
all 3045
imp 3046 89
+ 2899 400
= 17 3048
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
imp 3047 3053
imp 3054 89
imp 3055 89
imp 2891 3056
imp 3057 89
imp 3058 89
imp 2430 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
= 190 2292
imp 3068 89
all 3069
imp 3070 89
imp 3071 2454
all 3072
all 3073
s 2357
* 3075 5
s 3076
= 598 3077
imp 3078 89
all 3079
imp 3080 89
* 1 3077
+ 3082 148
= 17 3083
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
imp 3081 3088
imp 3089 89
imp 3090 89
imp 3074 3091
imp 3092 89
imp 3093 89
imp 2430 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 2921 89
imp 2818 3103
imp 3104 89
imp 3105 89
imp 3102 3106
imp 3107 89
imp 3108 89
imp 3067 3109
imp 3110 89
imp 3111 89
imp 3043 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3041 3126
imp 3127 89
imp 3037 3128
imp 3129 89
= 1120 5
imp 3131 89
all 3132
imp 3133 89
imp 3130 3134
imp 3036 3135
imp 3035 3136
imp 804 3137
imp 3030 3138
imp 3026 3139
all 3140
all 3141
all 3142
all 3143
all 3144
= 134 18
imp 3146 89
all 3147
imp 3148 89
s 1870
+ 3150 1
= 3151 133
imp 3152 89
all 3153
imp 3154 89
imp 3155 212
= 134 1870
imp 3157 89
all 3158
imp 3159 89
+ 548 133
+ 548 400
= 3161 3162
+ 2285 2357
= 190 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 2454
all 3169
all 3170
+ 908 726
s 3172
* 3173 5
s 3174
= 2719 3175
imp 3176 89
all 3177
imp 3178 89
* 1 3175
+ 3180 400
= 17 3181
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
imp 3179 3186
imp 3187 89
imp 3188 89
imp 3171 3189
imp 3190 89
imp 3191 89
imp 2430 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
= 598 2859
imp 3201 89
all 3202
imp 3203 89
+ 2864 148
= 17 3205
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3204 3210
imp 3211 89
imp 3212 89
imp 2856 3213
imp 3214 89
imp 3215 89
imp 2430 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 3106
imp 3225 89
imp 3226 89
imp 3200 3227
imp 3228 89
imp 3229 89
imp 3163 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3160 3244
imp 3245 89
imp 3156 3246
imp 3247 89
= 1153 5
imp 3249 89
all 3250
imp 3251 89
imp 3248 3252
all 3253
imp 3149 3254
imp 459 3255
imp 1910 3256
imp 1455 3257
all 3258
all 3259
all 3260
= 3031 548
imp 3262 89
all 3263
imp 3264 89
= 2161 400
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
imp 978 3270
all 3271
= 69 133
+ 555 548
= 8 3274
imp 3275 89
all 3276
imp 3277 89
imp 404 3278
imp 3278 404
imp 3280 89
imp 3279 3281
imp 3282 89
imp 978 3283
all 3284
= 8 555
imp 3286 89
all 3287
imp 3288 89
imp 533 3289
imp 3289 533
imp 3291 89
imp 3290 3292
imp 3293 89
imp 978 3294
all 3295
s 3162
+ 3297 1
= 3298 548
imp 3299 89
all 3300
imp 3301 89
imp 3302 212
= 2704 3162
imp 3304 89
all 3305
imp 3306 89
= 2709 3172
+ 2749 2720
= 190 3309
imp 3310 89
all 3311
imp 3312 89
imp 3313 2454
all 3314
all 3315
+ 2292 2285
s 3317
* 3318 5
s 3319
= 2719 3320
imp 3321 89
all 3322
imp 3323 89
* 1 3320
+ 3325 400
= 17 3326
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
imp 3324 3331
imp 3332 89
imp 3333 89
imp 3316 3334
imp 3335 89
imp 3336 89
imp 2430 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 2784 3106
imp 3346 89
imp 3347 89
imp 3345 3348
imp 3349 89
imp 3350 89
imp 3308 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3307 3365
imp 3366 89
imp 3303 3367
imp 3368 89
= 1153 169
imp 3370 89
all 3371
imp 3372 89
imp 3369 3373
imp 3296 3374
imp 3285 3375
imp 3273 3376
imp 3272 3377
imp 395 3378
imp 3265 3379
all 3380
all 3381
all 3382
all 3383
all 3384
all 3385
imp 2520 265
all 3387
all 3388
= 701 17
imp 3390 89
all 3391
imp 3392 89
imp 3393 212
imp 2919 3106
imp 3395 89
imp 3396 89
imp 2884 3397
imp 3398 89
imp 3399 89
imp 2849 3400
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
imp 411 3414
imp 3415 89
imp 3394 3416
imp 3417 89
imp 3418 265
imp 411 3419
all 3420
all 3421
all 3422
= 149 169
imp 3424 89
all 3425
imp 3426 89
imp 529 3427
imp 3369 3428
imp 3296 3429
imp 3285 3430
imp 3273 3431
imp 3272 3432
imp 395 3433
imp 3265 3434
all 3435
all 3436
all 3437
all 3438
all 3439
all 3440
imp 3441 89
imp 3386 3442
imp 3443 89
imp 3444 89
imp 2407 3445
imp 3446 89
hyp
mp 2220 3448 3448
mp 2407 3448 3448
mp 3386 3448 3448
mp 3441 3451 3448
intro 3452
mp 3444 3450 3453
intro 3454
mp 3447 3449 3455
intro 3456
intro 3457
= 70 0
imp 3459 89
= 3031 5
imp 3461 89
all 3462
imp 3463 89
imp 213 3464
imp 3134 3465
spec 951 133 3448
spec 3466 70 3467
= 2161 548
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
imp 978 3473
all 3474
= 384 148
+ 726 555
= 8 3477
imp 3478 89
all 3479
imp 3480 89
imp 1364 3481
imp 3481 1364
imp 3483 89
imp 3482 3484
imp 3485 89
imp 978 3486
all 3487
= 8 726
imp 3489 89
all 3490
imp 3491 89
imp 404 3492
imp 3492 404
imp 3494 89
imp 3493 3495
imp 3496 89
imp 978 3497
all 3498
s 3274
+ 3500 1
= 3501 555
imp 3502 89
all 3503
imp 3504 89
imp 3505 212
+ 555 1
= 3507 3274
imp 3508 89
all 3509
imp 3510 89
+ 2357 133
+ 2357 908
= 3512 3513
+ 2711 2749
= 190 3515
imp 3516 89
all 3517
imp 3518 89
imp 3519 2454
all 3520
all 3521
+ 2720 2292
s 3523
* 3524 5
s 3525
= 2719 3526
imp 3527 89
all 3528
imp 3529 89
* 1 3526
+ 3531 400
= 17 3532
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
imp 3530 3537
imp 3538 89
imp 3539 89
imp 3522 3540
imp 3541 89
imp 3542 89
imp 2430 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
= 598 2723
imp 3552 89
all 3553
imp 3554 89
+ 2728 148
= 17 3556
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
imp 3555 3561
imp 3562 89
imp 3563 89
imp 2718 3564
imp 3565 89
imp 3566 89
imp 2430 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3575 3106
imp 3576 89
imp 3577 89
imp 3551 3578
imp 3579 89
imp 3580 89
imp 3514 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3511 3595
imp 3596 89
imp 3506 3597
imp 3598 89
= 1120 1151
imp 3600 89
all 3601
imp 3602 89
imp 3599 3603
imp 3499 3604
imp 3488 3605
imp 3476 3606
imp 3475 3607
imp 1950 3608
imp 2708 3609
= 3507 726
imp 3611 89
all 3612
imp 3613 89
= 252 548
imp 3615 89
all 3616
imp 3617 89
= 2161 555
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
imp 978 3623
all 3624
= 1151 400
= 59 555
imp 3627 89
all 3628
imp 3629 89
= 8 3172
imp 3631 89
all 3632
imp 3633 89
imp 3630 3634
imp 3634 3630
imp 3636 89
imp 3635 3637
imp 3638 89
imp 978 3639
all 3640
= 8 908
imp 3642 89
all 3643
imp 3644 89
imp 1364 3645
imp 3645 1364
imp 3647 89
imp 3646 3648
imp 3649 89
imp 978 3650
all 3651
s 3477
+ 3653 1
= 3654 726
imp 3655 89
all 3656
imp 3657 89
imp 3658 212
+ 726 1
= 3660 3477
imp 3661 89
all 3662
imp 3663 89
+ 2285 133
= 3665 3164
v n16
+ 3667 2711
= 190 3668
imp 3669 89
all 3670
imp 3671 89
imp 3672 2454
all 3673
all 3674
s 3309
* 3676 5
s 3677
= 2719 3678
imp 3679 89
all 3680
imp 3681 89
* 1 3678
+ 3683 400
= 17 3684
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
imp 3682 3689
imp 3690 89
imp 3691 89
imp 3675 3692
imp 3693 89
imp 3694 89
imp 2430 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
= 190 3667
imp 3704 89
all 3705
imp 3706 89
imp 3707 2454
all 3708
all 3709
s 2749
* 3711 5
s 3712
= 598 3713
imp 3714 89
all 3715
imp 3716 89
* 1 3713
+ 3718 148
= 17 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3717 3724
imp 3725 89
imp 3726 89
imp 3710 3727
imp 3728 89
imp 3729 89
imp 2430 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 3106
imp 3739 89
imp 3740 89
imp 3703 3741
imp 3742 89
imp 3743 89
imp 3666 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3664 3758
imp 3759 89
imp 3659 3760
imp 3761 89
= 1978 1118
imp 3763 89
all 3764
imp 3765 89
imp 3762 3766
imp 3652 3767
imp 3641 3768
imp 3626 3769
imp 3625 3770
imp 3618 3771
imp 3614 3772
all 3773
= 3660 908
imp 3775 89
all 3776
imp 3777 89
= 252 555
imp 3779 89
all 3780
imp 3781 89
= 2161 726
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
imp 978 3787
all 3788
= 69 548
= 59 726
imp 3791 89
all 3792
imp 3793 89
= 8 3513
imp 3795 89
all 3796
imp 3797 89
imp 3794 3798
imp 3798 3794
imp 3800 89
imp 3799 3801
imp 3802 89
imp 978 3803
all 3804
= 8 2357
imp 3806 89
all 3807
imp 3808 89
imp 533 3809
imp 3809 533
imp 3811 89
imp 3810 3812
imp 3813 89
imp 978 3814
all 3815
+ 3173 1
= 3817 908
imp 3818 89
all 3819
imp 3820 89
imp 3821 212
+ 908 1
= 3823 3172
imp 3824 89
all 3825
imp 3826 89
+ 2292 133
= 3828 3317
v n17
+ 3830 3667
= 190 3831
imp 3832 89
all 3833
imp 3834 89
imp 3835 2454
all 3836
all 3837
s 3515
* 3839 5
s 3840
= 2719 3841
imp 3842 89
all 3843
imp 3844 89
* 1 3841
+ 3846 400
= 17 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 3845 3852
imp 3853 89
imp 3854 89
imp 3838 3855
imp 3856 89
imp 3857 89
imp 2430 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
= 190 3830
imp 3867 89
all 3868
imp 3869 89
imp 3870 2454
all 3871
all 3872
s 2711
* 3874 5
s 3875
= 598 3876
imp 3877 89
all 3878
imp 3879 89
* 1 3876
+ 3881 148
= 17 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 3880 3887
imp 3888 89
imp 3889 89
imp 3873 3890
imp 3891 89
imp 3892 89
imp 2430 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 3106
imp 3902 89
imp 3903 89
imp 3866 3904
imp 3905 89
imp 3906 89
imp 3829 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3827 3921
imp 3922 89
imp 3822 3923
imp 3924 89
* 555 1
= 3926 169
imp 3927 89
all 3928
imp 3929 89
imp 3925 3930
imp 3816 3931
imp 3805 3932
imp 3790 3933
imp 3789 3934
imp 3782 3935
imp 3778 3936
all 3937
all 3938
= 3823 2357
imp 3940 89
all 3941
imp 3942 89
= 8 3164
imp 3944 89
all 3945
imp 3946 89
imp 404 3947
imp 3947 404
imp 3949 89
imp 3948 3950
imp 3951 89
imp 978 3952
all 3953
= 8 2285
imp 3955 89
all 3956
imp 3957 89
imp 533 3958
imp 3958 533
imp 3960 89
imp 3959 3961
imp 3962 89
imp 978 3963
all 3964
s 3513
+ 3966 1
= 3967 2357
imp 3968 89
all 3969
imp 3970 89
imp 3971 212
+ 2357 1
= 3973 3513
imp 3974 89
all 3975
imp 3976 89
+ 2720 133
= 3978 3523
v n18
+ 3980 3830
= 190 3981
imp 3982 89
all 3983
imp 3984 89
imp 3985 2454
all 3986
all 3987
s 3668
* 3989 5
s 3990
= 2719 3991
imp 3992 89
all 3993
imp 3994 89
* 1 3991
+ 3996 400
= 17 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
imp 3995 4002
imp 4003 89
imp 4004 89
imp 3988 4005
imp 4006 89
imp 4007 89
imp 2430 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
= 190 3980
imp 4017 89
all 4018
imp 4019 89
imp 4020 2454
all 4021
all 4022
s 3667
* 4024 5
s 4025
= 598 4026
imp 4027 89
all 4028
imp 4029 89
* 1 4026
+ 4031 148
= 17 4032
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
imp 4030 4037
imp 4038 89
imp 4039 89
imp 4023 4040
imp 4041 89
imp 4042 89
imp 2430 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
imp 4051 3106
imp 4052 89
imp 4053 89
imp 4016 4054
imp 4055 89
imp 4056 89
imp 3979 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 3977 4071
imp 4072 89
imp 3972 4073
imp 4074 89
imp 4075 3373
imp 3965 4076
imp 3954 4077
imp 3273 4078
imp 3272 4079
imp 395 4080
imp 3943 4081
all 4082
all 4083
all 4084
= 3031 2285
imp 4086 89
all 4087
imp 4088 89
+ 2292 548
= 8 4090
imp 4091 89
all 4092
imp 4093 89
imp 404 4094
imp 4094 404
imp 4096 89
imp 4095 4097
imp 4098 89
imp 978 4099
all 4100
= 8 2292
imp 4102 89
all 4103
imp 4104 89
imp 533 4105
imp 4105 533
imp 4107 89
imp 4106 4108
imp 4109 89
imp 978 4110
all 4111
+ 2285 400
s 4113
+ 4114 1
= 4115 2285
imp 4116 89
all 4117
imp 4118 89
imp 4119 212
+ 2285 1
= 4121 4113
imp 4122 89
all 4123
imp 4124 89
+ 2749 133
+ 2749 726
= 4126 4127
v n19
+ 4129 2720
= 190 4130
imp 4131 89
all 4132
imp 4133 89
imp 4134 2454
all 4135
all 4136
+ 3830 2285
s 4138
* 4139 5
s 4140
= 2719 4141
imp 4142 89
all 4143
imp 4144 89
* 1 4141
+ 4146 400
= 17 4147
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
imp 4145 4152
imp 4153 89
imp 4154 89
imp 4137 4155
imp 4156 89
imp 4157 89
imp 2430 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
= 190 4129
imp 4167 89
all 4168
imp 4169 89
imp 4170 2454
all 4171
all 4172
s 3830
* 4174 5
s 4175
= 598 4176
imp 4177 89
all 4178
imp 4179 89
* 1 4176
+ 4181 148
= 17 4182
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
imp 4180 4187
imp 4188 89
imp 4189 89
imp 4173 4190
imp 4191 89
imp 4192 89
imp 2430 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 3106
imp 4202 89
imp 4203 89
imp 4166 4204
imp 4205 89
imp 4206 89
imp 4128 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4125 4221
imp 4222 89
imp 4120 4223
imp 4224 89
imp 4225 3373
imp 4112 4226
imp 4101 4227
imp 3273 4228
imp 3272 4229
imp 395 4230
imp 4089 4231
all 4232
all 4233
all 4234
all 4235
spec 3385 400 3448
spec 4236 148 4237
spec 4085 133 4238
spec 3939 17 4239
spec 3774 5 4240
spec 3610 1 4241
mp 3265 4242 3448
mp 395 4243 3448
mp 3272 4244 3448
mp 3273 4245 3448
mp 3285 4246 3448
mp 3296 4247 3448
mp 3369 4248 3448
mp 3373 3468 4249
= 0 70
= 252 169
imp 4252 89
all 4253
imp 4254 89
= 0 1
imp 4256 89
imp 265 4257
spec 210 0 3448
spec 4258 70 4259
= 252 1151
imp 4261 89
all 4262
imp 4263 89
imp 265 4264
imp 395 4265
spec 272 17 3448
spec 4266 1 4267
mp 529 4268 3448
imp 3599 265
imp 3511 4270
= 25 3477
imp 4272 89
all 4273
imp 4274 89
= 3654 17
imp 4276 89
all 4277
imp 4278 89
imp 4279 212
= 2317 3164
imp 3703 3397
imp 4282 89
imp 4283 89
imp 4281 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4275 4298
imp 4299 89
imp 4280 4300
imp 4301 89
imp 4302 265
imp 4275 4303
all 4304
+ 400 148
spec 3422 4306 3448
spec 4305 400 4307
spec 4271 1 4308
= 2704 548
imp 4310 89
all 4311
imp 4312 89
= 3507 555
imp 4314 89
all 4315
imp 4316 89
= 3507 5
imp 4318 89
all 4319
imp 4320 89
imp 4321 4321
imp 4317 4322
= 3660 17
imp 4324 89
all 4325
imp 4326 89
= 3660 5
imp 4328 89
all 4329
imp 4330 89
imp 129 4331
imp 4327 4332
all 4333
spec 146 400 3448
spec 4334 400 4335
spec 4323 4306 4336
spec 107 400 3448
mp 4313 4337 4338
+ 555 5
= 3507 4340
imp 4341 89
all 4342
imp 4343 89
spec 118 400 3448
spec 4344 148 4345
mp 3307 4339 4346
mp 3307 4309 4347
mp 3369 4348 3448
mp 265 4269 4349
mp 4255 4260 4350
= 1 169
refl 70
law 4353
subst 4352 70 0 3448 4354
mp 4251 4351 4355
intro 4356
mp 3460 4250 4357
intro 4358
intro 4359
intro 4360
intro 4361
intro 4362
intro 4363
intro 4364
intro 4365
gen 4366
gen 4367
gen 4368
gen 4369
gen 4370
gen 4371
mp 3441 3458 4372
intro 4373
= 190 908
imp 4375 89
all 4376
imp 4377 89
imp 4378 2454
all 4379
all 4380
* 2697 5
s 4382
= 701 4383
imp 4384 89
all 4385
imp 4386 89
* 1 4383
+ 4388 133
= 17 4389
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
imp 4387 4394
imp 4395 89
imp 4396 89
imp 4381 4397
imp 4398 89
imp 4399 89
imp 2430 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
all 4409
spec 2565 133 3448
imp 2818 89
all 4412
spec 2565 17 3448
= 0 148
imp 4415 89
= 2 400
imp 4417 89
all 4418
imp 4419 89
imp 4257 265
imp 112 4421
spec 231 0 3448
spec 4422 148 4423
spec 112 148 3448
mp 4420 4424 4425
= 0 17
spec 4258 17 4259
= 701 3077
imp 4429 89
all 4430
imp 4431 89
+ 3082 133
= 17 4433
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
imp 4432 4438
imp 4439 89
imp 4440 89
imp 3074 4441
imp 4442 89
imp 4443 89
imp 2430 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4452 265
spec 3388 548 3448
spec 4453 17 4454
mp 2884 4455 3448
mp 529 4428 4456
refl 17
law 4458
subst 1032 17 0 3448 4459
mp 4427 4457 4460
intro 4461
= 133 1
= 82 0
refl 148
law 4465
subst 3020 148 0 3448 4466
* 69 0
= 4468 1
* 64 0
mul0 64
law 4471
* 1 0
= 4468 4473
= 70 2388
spec 66 5 3448
spec 4475 1 4476
* 59 0
refl 4478
law 4479
subst 4474 59 64 4477 4480
subst 4469 4470 0 4472 4481
subst 4464 0 148 4467 4482
* 69 400
= 1 4484
+ 2892 1
= 4486 555
imp 4487 89
all 4488
imp 4489 89
= 400 0
imp 4490 4491
= 3512 2285
= 2719 3713
imp 4494 89
all 4495
imp 4496 89
+ 3718 400
= 17 4498
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 4497 4503
imp 4504 89
imp 4505 89
imp 3710 4506
imp 4507 89
imp 4508 89
imp 2430 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
* 59 908
= 4518 17
imp 4519 89
imp 2818 4520
imp 4521 89
imp 4522 89
imp 3575 4523
imp 4524 89
imp 4525 89
imp 4517 4526
imp 4527 89
imp 4528 89
imp 4493 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 3614 4543
imp 4544 89
imp 4492 4545
imp 4546 89
= 2323 555
+ 2521 1
= 4549 3077
imp 4550 89
all 4551
imp 4552 89
+ 3082 548
= 17 4554
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
imp 4553 4559
imp 4560 89
imp 4561 89
imp 3074 4562
imp 4563 89
imp 4564 89
imp 2430 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
* 70 400
= 4574 133
imp 4408 4575
imp 2884 4576
imp 4573 4577
imp 4548 4578
imp 4547 4579
+ 2857 1
= 4581 726
imp 4582 89
all 4583
imp 4584 89
= 548 0
imp 4585 4586
= 3665 2292
= 2719 3876
imp 4589 89
all 4590
imp 4591 89
+ 3881 400
= 17 4593
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
imp 4592 4598
imp 4599 89
imp 4600 89
imp 3873 4601
imp 4602 89
imp 4603 89
imp 2430 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
* 59 2357
= 4613 17
imp 4614 89
imp 2818 4615
imp 4616 89
imp 4617 89
imp 3738 4618
imp 4619 89
imp 4620 89
imp 4612 4621
imp 4622 89
imp 4623 89
imp 4588 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 3778 4638
imp 4639 89
imp 4587 4640
imp 4641 89
+ 555 400
= 4643 726
= 190 2720
imp 4645 89
all 4646
imp 4647 89
imp 4648 2454
all 4649
all 4650
s 2285
* 4652 5
s 4653
= 2698 4654
imp 4655 89
all 4656
imp 4657 89
* 1 4654
+ 4659 555
= 17 4660
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
imp 4658 4665
imp 4666 89
imp 4667 89
imp 4651 4668
imp 4669 89
imp 4670 89
imp 2430 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
= 701 2894
imp 4680 89
all 4681
imp 4682 89
+ 2899 133
= 17 4684
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
imp 4683 4689
imp 4690 89
imp 4691 89
imp 2891 4692
imp 4693 89
imp 4694 89
imp 2430 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
* 59 548
= 4704 148
imp 4703 4705
imp 3102 4706
imp 4679 4707
imp 4644 4708
imp 4642 4709
all 4710
+ 3075 1
= 4712 908
imp 4713 89
all 4714
imp 4715 89
= 555 0
imp 4716 4717
= 3828 2720
= 2719 4026
imp 4720 89
all 4721
imp 4722 89
+ 4031 400
= 17 4724
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
imp 4723 4729
imp 4730 89
imp 4731 89
imp 4023 4732
imp 4733 89
imp 4734 89
imp 2430 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
* 59 2285
= 4744 17
imp 4745 89
imp 2818 4746
imp 4747 89
imp 4748 89
imp 3901 4749
imp 4750 89
imp 4751 89
imp 4743 4752
imp 4753 89
imp 4754 89
imp 4719 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 3943 4769
imp 4770 89
imp 4718 4771
imp 4772 89
= 2938 908
= 2719 2759
imp 4775 89
all 4776
imp 4777 89
+ 2764 400
= 17 4779
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
imp 4778 4784
imp 4785 89
imp 4786 89
imp 2756 4787
imp 4788 89
imp 4789 89
imp 2430 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
= 598 4654
imp 4799 89
all 4800
imp 4801 89
+ 4659 148
= 17 4803
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
imp 4802 4808
imp 4809 89
imp 4810 89
imp 4651 4811
imp 4812 89
imp 4813 89
imp 2430 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
= 701 2859
imp 4823 89
all 4824
imp 4825 89
+ 2864 133
= 17 4827
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
imp 4826 4832
imp 4833 89
imp 4834 89
imp 2856 4835
imp 4836 89
imp 4837 89
imp 2430 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
* 59 555
= 4847 17
imp 4846 4848
imp 4822 4849
imp 4798 4850
imp 4774 4851
imp 4773 4852
all 4853
all 4854
+ 4652 1
= 4856 2357
imp 4857 89
all 4858
imp 4859 89
= 726 0
imp 4860 4861
= 3973 2285
imp 4863 89
all 4864
imp 4865 89
= 3978 2749
= 2719 4176
imp 4868 89
all 4869
imp 4870 89
+ 4181 400
= 17 4872
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 4871 4877
imp 4878 89
imp 4879 89
imp 4173 4880
imp 4881 89
imp 4882 89
imp 2430 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
* 59 2292
= 4892 17
imp 4893 89
imp 2818 4894
imp 4895 89
imp 4896 89
imp 4051 4897
imp 4898 89
imp 4899 89
imp 4891 4900
imp 4901 89
imp 4902 89
imp 4867 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4866 4917
imp 4918 89
imp 4862 4919
imp 4920 89
imp 2818 2820
imp 2784 4922
imp 2748 4923
imp 2710 4924
imp 4921 4925
all 4926
all 4927
all 4928
+ 2757 1
= 4930 2285
imp 4931 89
all 4932
imp 4933 89
imp 4934 1944
= 4121 2292
imp 4936 89
all 4937
imp 4938 89
= 4126 2711
v n20
= 190 4941
imp 4942 89
all 4943
imp 4944 89
imp 4945 2454
all 4946
all 4947
s 3980
* 4949 5
s 4950
= 2719 4951
imp 4952 89
all 4953
imp 4954 89
* 1 4951
+ 4956 400
= 17 4957
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
imp 4955 4962
imp 4963 89
imp 4964 89
imp 4948 4965
imp 4966 89
imp 4967 89
imp 2430 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4201 2824
imp 4977 89
imp 4978 89
imp 4976 4979
imp 4980 89
imp 4981 89
imp 4940 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4939 4996
imp 4997 89
imp 4935 4998
imp 4999 89
imp 3575 2922
imp 4517 5001
imp 4493 5002
imp 5000 5003
all 5004
all 5005
all 5006
all 5007
+ 2721 1
= 5009 548
imp 5010 89
all 5011
imp 5012 89
imp 5013 1944
= 2704 2720
imp 5015 89
all 5016
imp 5017 89
= 2709 3667
v n21
= 190 5020
imp 5021 89
all 5022
imp 5023 89
imp 5024 2454
all 5025
all 5026
s 4129
* 5028 5
s 5029
= 2719 5030
imp 5031 89
all 5032
imp 5033 89
* 1 5030
+ 5035 400
= 17 5036
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
imp 5034 5041
imp 5042 89
imp 5043 89
imp 5027 5044
imp 5045 89
imp 5046 89
imp 2430 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 5055 2827
imp 5056 89
imp 5057 89
imp 5019 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5018 5072
imp 5073 89
imp 5014 5074
imp 5075 89
= 2317 2292
imp 4612 2923
imp 5077 5078
imp 5076 5079
all 5080
all 5081
all 5082
all 5083
all 5084
spec 2932 548 3448
spec 5085 400 5086
spec 5008 148 5087
spec 4929 133 5088
spec 4855 17 5089
spec 4711 5 5090
spec 4580 1 5091
mp 2848 5092 3448
mp 2849 5093 3448
mp 2884 5094 3448
mp 2919 5095 3448
mp 2818 5096 3448
refl 2920
law 5098
subst 4485 2920 17 5097 5099
subst 4463 2920 0 4483 5100
mp 1031 4462 5101
intro 5102
refl 0
law 5104
subst 212 0 148 3448 5105
mp 1944 5103 5106
intro 5107
mp 4416 4426 5108
mp 1950 3448 5109
intro 5110
gen 5111
mp 4413 4414 5112
intro 5113
dne 5114
mp 395 3448 5115
intro 5116
gen 5117
mp 4410 4411 5118
intro 5119
dne 5120
mp 529 3448 5121
intro 5122
gen 5123
mp 4410 4411 5124
intro 5125
dne 5126
mp 261 3448 5127
intro 5128
gen 5129
mp 410 3448 5130
intro 5131
dne 5132
intro 5133
intro 5134
gen 5135
gen 5136
gen 5137
mp 3423 4374 5138
intro 5139
imp 2616 265
all 5141
imp 3388 5142
all 5143
imp 2590 265
all 5145
ind 3388
spec 2591 1 3448
mp 2590 5148 3448
refl 1
law 5150
subst 776 1 51 5149 5151
spec 256 0 3448
subst 265 51 1 5152 5153
intro 5154
gen 5155
mp 5146 5147 5156
= 190 2697
imp 5158 89
all 5159
imp 5160 89
imp 5161 2454
all 5162
all 5163
s 599
* 5165 5
s 5166
= 701 5167
imp 5168 89
all 5169
imp 5170 89
* 1 5167
+ 5172 133
= 17 5173
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 5171 5178
imp 5179 89
imp 5180 89
imp 5164 5181
imp 5182 89
imp 5183 89
imp 2430 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
= 5 324
imp 5193 89
imp 2818 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 5192 5199
spec 2660 5 3448
spec 5200 1 5201
mp 2616 5202 3448
refl 5
law 5204
subst 986 5 2651 3448 5205
= 252 319
imp 5207 89
all 5208
imp 5209 89
= 252 597
imp 5211 89
all 5212
imp 5213 89
= 252 604
imp 5215 89
all 5216
imp 5217 89
imp 265 5218
imp 5214 5219
spec 272 189 3448
spec 5220 1 5221
spec 256 17 3448
mp 5210 5222 5223
imp 2818 265
spec 5225 1 3448
mp 2650 5226 3448
mp 265 5224 5227
subst 265 2651 5 5206 5228
intro 5229
mp 2652 3448 3448
intro 5231
intro 5232
mp 2654 3448 5233
intro 5234
dne 5235
mp 2652 5230 5236
intro 5237
mp 2650 3448 3448
intro 5239
intro 5240
mp 2654 3448 5241
intro 5242
dne 5243
mp 2650 5238 5244
intro 5245
mp 2655 5246 3448
mp 261 3448 5247
intro 5248
gen 5249
mp 2657 5203 5250
intro 5251
dne 5252
intro 5253
gen 5254
intro 5255
gen 5256
mp 5144 5157 5257
mp 3389 5140 5258
intro 5259
imp 978 1070
all 5261
spec 2414 1 3448
spec 2413 5 5263
= 0 5
imp 5265 89
= 2 17
imp 5267 89
all 5268
imp 5269 89
spec 4422 5 4423
spec 112 5 3448
mp 5270 5271 5272
= 0 133
spec 4258 133 4259
mp 395 5275 3448
= 1 148
refl 133
law 5278
subst 5277 133 0 3448 5279
mp 5274 5276 5280
intro 5281
= 148 1
= 384 1
* 17 0
mul0 17
law 5286
= 384 274
refl 69
law 5289
subst 5288 5 0 3448 5290
subst 5284 5285 0 5287 5291
= 1 384
subst 5293 69 133 3448 5290
subst 5283 69 0 5292 5294
mp 1296 5282 5295
intro 5296
subst 212 0 5 3448 5105
mp 1051 5297 5298
intro 5299
mp 5266 5273 5300
mp 261 5264 5301
spec 3474 1 3448
mp 978 5303 3448
* 1736 1
= 5305 148
imp 5306 89
all 5307
imp 5308 89
= 5305 5
imp 5310 89
all 5311
imp 5312 89
imp 3252 5313
imp 5309 5314
* 133 133
* 5316 1
= 5317 17
imp 5318 89
all 5319
imp 5320 89
= 5317 5
imp 5322 89
all 5323
imp 5324 89
imp 852 5325
imp 5321 5326
all 5327
* 1 1
spec 860 5329 3448
spec 5328 17 5330
spec 5315 148 5331
mp 2165 5332 3448
= 1384 384
= 274 1243
imp 5335 89
spec 5336 133 3448
= 1 1243
* 1 148
= 1153 5339
spec 66 133 3448
spec 5340 17 5341
refl 384
law 5343
subst 5338 384 1384 5342 5344
mp 5334 5337 5345
intro 5346
subst 3252 384 148 3448 5347
mp 1356 5333 5348
mp 3269 5304 5349
intro 5350
intro 5351
gen 5352
mp 2168 5302 5353
imp 3505 1051
* 59 400
= 5356 17
imp 5357 89
imp 2818 5358
imp 5359 89
imp 5360 89
imp 3575 5361
imp 5362 89
imp 5363 89
imp 3551 5364
imp 5365 89
imp 5366 89
imp 3514 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 3511 5381
imp 5382 89
imp 5355 5383
imp 5384 89
imp 3762 852
= 4549 5
imp 5387 89
all 5388
imp 5389 89
= 2698 5
imp 5391 89
all 5392
imp 5393 89
= 4486 17
imp 5395 89
all 5396
imp 5397 89
+ 726 5
= 25 5399
imp 5400 89
all 5401
imp 5402 89
+ 908 17
s 5404
+ 5405 1
= 5406 908
imp 5407 89
all 5408
imp 5409 89
imp 5410 212
= 3823 5404
imp 5412 89
all 5413
imp 5414 89
+ 2292 400
= 3828 5416
+ 3830 2357
= 190 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 2454
all 5423
all 5424
+ 2711 726
s 5426
* 5427 5
s 5428
= 2719 5429
imp 5430 89
all 5431
imp 5432 89
* 1 5429
+ 5434 400
= 17 5435
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
imp 5433 5440
imp 5441 89
imp 5442 89
imp 5425 5443
imp 5444 89
imp 5445 89
imp 2430 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5454 3904
imp 5455 89
imp 5456 89
imp 5417 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5415 5471
imp 5472 89
imp 5411 5473
imp 5474 89
imp 5475 856
all 5476
imp 5403 5477
imp 415 5478
imp 5398 5479
imp 992 5480
spec 3260 1 3448
spec 3259 548 5482
spec 5481 400 5483
mp 978 5484 3448
imp 3289 89
spec 595 1 3448
spec 594 548 5487
spec 3498 1 3448
mp 978 5489 3448
mp 3291 3448 3448
intro 5491
intro 5492
mp 3293 5490 5493
intro 5494
dne 5495
mp 3289 5496 3448
= 5305 548
imp 5498 89
all 5499
imp 5500 89
= 70 148
imp 5502 89
all 5503
= 5317 555
imp 5505 89
all 5506
imp 5507 89
* 1736 59
= 5509 548
spec 5506 59 3448
* 5316 69
= 5512 1
* 69 70
* 384 169
= 5515 1
* 400 70
* 548 169
= 5518 1
* 400 148
= 5518 1978
refl 5517
law 5522
subst 5521 70 148 3448 5523
subst 5519 5520 548 3448 5524
* 1 169
= 5515 5526
refl 5514
law 5528
subst 5527 69 400 3448 5529
subst 5516 5517 548 5525 5530
* 5 1736
* 1 5532
= 1 5515
* 5 17
* 5535 2388
* 5 133
* 1384 5537
= 5538 1
* 1 1736
* 5 5540
* 5 5316
* 17 5542
= 5543 1
* 64 1736
* 5535 1
* 5 70
= 5546 5547
spec 86 1 3448
spec 85 5 5549
spec 5548 1736 5550
* 59 1736
* 69 5316
* 1 5316
= 5553 5554
refl 5552
law 5556
subst 5555 59 64 4477 5557
= 1 5553
* 169 1
* 133 59
= 5560 5561
all 5562
spec 86 5 3448
spec 5563 1 5564
spec 84 1736 5565
subst 5559 5552 5541 5566 5557
subst 5544 5552 5545 5558 5567
subst 5544 5545 5533 5551 5568
* 17 2388
* 5 5570
* 133 5537
* 17 5572
= 5573 70
= 5572 1
* 2388 17
* 5537 1
* 5 274
= 5577 5578
spec 85 17 5549
spec 5579 17 5580
* 70 17
* 169 133
* 1 133
= 5583 5584
= 274 5584
spec 66 17 3448
spec 5586 1 5587
refl 5582
law 5589
subst 5585 70 2388 5588 5590
= 1 5583
* 1151 1
* 148 59
= 5593 5594
all 5595
spec 86 17 3448
spec 5596 1 5597
spec 5562 17 5598
subst 5592 5582 5570 5599 5590
subst 5575 5582 5576 5591 5600
subst 5575 5576 5540 5581 5601
refl 5571
law 5603
subst 5574 5570 5540 5602 5604
* 1384 1
* 17 274
= 5606 5607
spec 5563 17 5564
spec 5608 2388 5609
subst 5539 5571 5541 5605 5610
subst 5539 5541 5533 5569 5611
* 5535 70
* 1384 169
= 5614 5606
refl 5613
law 5616
subst 5615 70 2388 5588 5617
spec 5586 5 5587
subst 5527 69 5535 5619 5529
subst 5516 5613 5536 5618 5620
subst 5516 5536 5533 5612 5621
subst 5534 5514 5533 5622 5529
* 1736 64
* 5316 5535
= 5625 1
* 1 5535
* 17 5627
* 5 1384
* 133 5629
= 5630 1
* 17 5535
* 1 5632
* 133 1384
* 5 5634
= 5635 59
= 5634 1
* 5535 17
spec 5608 17 5609
* 69 17
* 384 133
= 5641 5584
refl 5640
law 5643
subst 5642 69 5535 5619 5644
= 1 5641
* 133 70
= 1338 5647
spec 5596 5 5597
spec 5648 17 5649
subst 5646 5640 5632 5650 5644
subst 5637 5640 5638 5645 5651
subst 5637 5638 5532 5639 5652
refl 5633
law 5654
subst 5636 5632 5532 5653 5655
* 2388 5535
spec 5579 5535 5580
* 70 5535
* 169 1384
* 1 1384
= 5660 5661
refl 5659
law 5663
subst 5662 70 2388 5588 5664
= 1 5660
spec 5562 5535 5598
subst 5666 5659 5628 5667 5664
subst 5631 5659 5657 5665 5668
subst 5631 5657 5633 5658 5669
subst 5631 5633 5533 5656 5670
* 17 64
* 17 5672
* 133 5535
* 133 5674
= 5675 274
= 5674 1
* 1 69
* 5 384
= 5679 59
refl 5678
law 5681
subst 5680 69 5535 5619 5682
* 2388 5
spec 5579 5 5580
* 70 5
* 169 17
= 5687 2388
refl 5686
law 5689
subst 5688 70 2388 5588 5690
= 1 5687
spec 5562 5 5598
subst 5692 5686 5672 5693 5690
subst 5677 5686 5684 5691 5694
subst 5677 5684 5678 5685 5695
subst 5677 5678 5627 5683 5696
refl 5673
law 5698
subst 5676 5672 5627 5697 5699
* 133 274
= 5317 5701
spec 5596 17 5597
spec 5702 64 5703
subst 5626 5673 5628 5700 5704
subst 5626 5628 5533 5671 5705
= 5512 5317
refl 5509
law 5708
subst 5707 59 64 4477 5709
subst 5513 5624 5533 5706 5710
subst 5513 5533 5514 5623 5711
subst 5513 5514 548 5531 5712
mp 5510 5511 5713
intro 5714
mp 5508 3448 5715
intro 5716
gen 5717
mp 5504 3448 5718
intro 5719
dne 5720
mp 5501 3448 5721
intro 5722
gen 5723
mp 532 5497 5724
intro 5725
dne 5726
mp 3269 5304 5727
intro 5728
mp 5486 5488 5729
mp 5394 5485 5730
= 4549 2697
imp 5732 89
all 5733
imp 5734 89
= 2698 2892
imp 5736 89
all 5737
imp 5738 89
= 4486 5
imp 5740 89
all 5741
imp 5742 89
imp 5743 5394
imp 5739 5744
imp 129 5743
imp 5398 5746
all 5747
spec 146 599 3448
spec 5748 2521 5749
spec 5745 1 5750
= 2698 6
imp 5752 89
all 5753
imp 5754 89
imp 4321 5755
spec 196 400 3448
spec 5756 548 5757
mp 2708 5758 3448
mp 5735 5751 5759
mp 5394 5760 5730
mp 5390 5731 5761
spec 3487 1 3448
mp 978 5763 3448
mp 3279 3448 3448
intro 5765
intro 5766
mp 3282 5764 5767
intro 5768
dne 5769
imp 5504 89
imp 3252 852
imp 5771 5772
spec 860 1 3448
spec 859 17 5774
spec 5773 148 5775
mp 452 5776 3448
mp 1356 5777 5348
mp 404 5770 5778
mp 3278 5762 5779
spec 5386 5 5780
mp 5385 5781 3448
intro 5782
intro 5783
gen 5784
mp 5262 5354 5785
= 1120 167
imp 5787 89
all 5788
imp 5789 89
spec 5788 1 3448
= 1118 1
* 1243 5
= 5793 1
* 148 169
= 5795 1153
refl 5647
law 5797
subst 5796 70 5 3448 5798
= 1 5795
= 5795 1
* 133 2388
* 148 5537
= 5803 1
* 1 384
* 5 1243
= 5806 59
refl 5805
law 5808
subst 5807 384 1384 5342 5809
* 5584 17
* 5 148
* 5812 1
* 5 1153
= 5813 5814
spec 85 133 5549
spec 5815 17 5816
* 274 17
* 1151 133
= 5819 5584
spec 5340 1 5341
refl 5818
law 5822
subst 5820 274 5584 5821 5823
= 1 5819
* 1118 1
* 400 59
= 5826 5827
all 5828
spec 86 133 3448
spec 5829 1 5830
spec 5595 17 5831
subst 5825 5818 5802 5832 5823
subst 5804 5818 5811 5824 5833
subst 5804 5811 5805 5817 5834
subst 5804 5805 5661 5810 5835
subst 5796 70 2388 5588 5798
subst 5801 5802 5661 5836 5837
subst 5800 5647 5661 5838 5798
* 133 148
* 5840 5
= 5841 1
* 17 5584
* 133 5812
= 5844 1
* 2388 133
spec 5579 133 5580
* 70 133
* 169 148
= 5849 5339
refl 5848
law 5851
subst 5850 70 2388 5588 5852
= 1 5849
spec 5562 133 5598
subst 5854 5848 5843 5855 5852
subst 5845 5848 5846 5853 5856
subst 5845 5846 5661 5847 5857
* 133 1151
= 5859 274
refl 5607
law 5861
subst 5860 274 5584 5821 5862
* 5840 1
* 133 1153
= 5864 5865
spec 5596 133 5597
spec 5866 1 5867
subst 5842 5607 5843 5863 5868
subst 5842 5843 5661 5858 5869
= 5793 64
refl 1338
law 5872
subst 5871 384 1384 5342 5873
subst 5794 5606 5661 5870 5874
subst 5794 5661 5647 5839 5875
subst 5794 5647 169 5799 5876
= 1118 64
subst 5338 384 148 3448 5344
refl 1153
law 5880
subst 5878 148 384 5879 5881
subst 5792 1338 169 5877 5882
mp 3370 5791 5883
intro 5884
mp 5790 3448 5885
intro 5886
gen 5887
mp 851 5786 5888
intro 5889
dne 5890
intro 5891
intro 5892
intro 5893
intro 5894
intro 5895
intro 5896
intro 5897
gen 5898
gen 5899
gen 5900
gen 5901
gen 5902
gen 5903
mp 3386 5260 5904
intro 5905
= 18 18
= 149 1870
imp 5908 89
all 5909
imp 5910 89
= 701 148
imp 5912 89
all 5913
imp 5914 89
= 754 148
imp 5916 89
all 5917
imp 5918 89
imp 764 5277
imp 404 5920
all 5921
imp 5922 89
imp 5919 5923
imp 5924 89
+ 148 133
= 3031 5926
imp 5927 89
all 5928
imp 5929 89
= 1870 1870
s 5926
+ 5932 1
= 5933 148
imp 5934 89
all 5935
imp 5936 89
imp 5937 212
= 149 5926
imp 5939 89
all 5940
imp 5941 89
= 3042 3274
= 190 3317
imp 5944 89
all 5945
imp 5946 89
imp 5947 2454
all 5948
all 5949
* 3966 5
s 5951
= 2719 5952
imp 5953 89
all 5954
imp 5955 89
* 1 5952
+ 5957 400
= 17 5958
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 5956 5963
imp 5964 89
imp 5965 89
imp 5950 5966
imp 5967 89
imp 5968 89
imp 2430 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5977 3109
imp 5978 89
imp 5979 89
imp 5943 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5942 5994
imp 5995 89
imp 5938 5996
imp 5997 89
imp 5998 3134
imp 5931 5999
imp 5930 6000
imp 804 6001
imp 3030 6002
imp 3026 6003
= 754 548
imp 6005 89
all 6006
imp 6007 89
= 1 548
imp 764 6009
imp 3630 6010
all 6011
imp 6012 89
imp 6008 6013
imp 6014 89
= 2719 548
imp 6016 89
all 6017
imp 6018 89
= 598 548
imp 6020 89
all 6021
imp 6022 89
= 2704 17
imp 6024 89
all 6025
imp 6026 89
= 5926 5
imp 547 212
+ 726 133
= 6030 400
imp 4822 3106
imp 6032 89
imp 6033 89
imp 3067 6034
imp 6035 89
imp 6036 89
imp 6031 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 3035 6051
imp 6052 89
imp 6029 6053
imp 6054 89
= 1978 5
imp 6056 89
all 6057
imp 6058 89
imp 6055 6059
imp 6028 6060
imp 6027 6061
imp 6023 6062
imp 6019 6063
imp 6015 6064
all 6065
= 754 555
imp 6067 89
all 6068
imp 6069 89
= 1 555
imp 764 6071
imp 3794 6072
all 6073
imp 6074 89
imp 6070 6075
imp 6076 89
= 4549 555
imp 6078 89
all 6079
imp 6080 89
= 3507 17
imp 6082 89
all 6083
imp 6084 89
+ 400 17
= 6086 5
imp 719 212
= 2709 400
imp 3067 3348
imp 6090 89
imp 6091 89
imp 6089 6092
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
imp 6027 6106
imp 6107 89
imp 6088 6108
imp 6109 89
= 3926 5
imp 6111 89
all 6112
imp 6113 89
imp 6110 6114
imp 6087 6115
imp 6085 6116
imp 901 6117
imp 6081 6118
imp 6077 6119
all 6120
all 6121
= 754 726
imp 6123 89
all 6124
imp 6125 89
= 59 908
imp 6127 89
all 6128
imp 6129 89
= 1 726
imp 764 6131
imp 6130 6132
all 6133
imp 6134 89
imp 6126 6135
imp 6136 89
= 598 726
imp 6138 89
all 6139
imp 6140 89
* 726 1
= 6142 5
imp 6143 89
all 6144
imp 6145 89
imp 3130 6146
imp 3036 6147
imp 4327 6148
imp 2284 6149
imp 6141 6150
imp 6137 6151
all 6152
all 6153
all 6154
spec 3144 133 3448
spec 6155 17 6156
spec 6122 5 6157
spec 6066 18 6158
spec 6004 1 6159
mp 5925 6160 3448
mp 5915 6161 3448
mp 1302 6162 3448
mp 5911 6163 3448
refl 18
law 6165
mp 5907 6164 6166
mp 3248 6167 3448
intro 6168
gen 6169
intro 6170
intro 6171
intro 6172
intro 6173
gen 6174
gen 6175
gen 6176
mp 3261 5906 6177
intro 6178
imp 2650 89
all 6180
spec 2565 5 3448
= 1978 17
imp 6183 89
all 6184
imp 6185 89
imp 4703 89
all 6187
spec 2565 148 3448
= 3926 133
imp 6190 89
all 6191
imp 6192 89
= 6142 148
imp 6194 89
all 6195
imp 6196 89
= 6142 1151
imp 6198 89
all 6199
imp 6200 89
imp 6201 6197
imp 6197 6201
imp 6203 89
imp 6202 6204
imp 6130 1399
all 6206
* 400 17
= 59 6208
imp 6209 89
all 6210
imp 6211 89
imp 6212 404
imp 404 6212
imp 6214 89
imp 6213 6215
imp 6216 89
imp 1420 6217
* 548 17
= 59 6219
imp 6220 89
all 6221
imp 6222 89
imp 6223 1364
imp 1364 6223
imp 6225 89
imp 6224 6226
imp 6227 89
imp 1420 6228
all 6229
spec 1432 133 3448
spec 6230 1 6231
spec 6218 555 6232
* 908 1
= 6234 17
imp 6235 89
all 6236
imp 6237 89
= 2698 555
imp 6239 89
all 6240
imp 6241 89
spec 202 548 3448
= 3823 555
imp 6244 89
all 6245
imp 6246 89
= 2698 908
imp 6248 89
all 6249
imp 6250 89
= 4486 2357
imp 6252 89
all 6253
imp 6254 89
= 3973 5
imp 6256 89
all 6257
imp 6258 89
imp 6259 5743
imp 6255 6260
= 4581 17
imp 6262 89
all 6263
imp 6264 89
= 4581 5
imp 6266 89
all 6267
imp 6268 89
imp 129 6269
imp 6265 6270
all 6271
spec 146 2521 3448
spec 6272 726 6273
spec 6261 548 6274
mp 6251 6275 3448
* 2357 1
= 6277 5
imp 6278 89
all 6279
imp 6280 89
= 3973 726
imp 6282 89
all 6283
imp 6284 89
imp 6281 6285
imp 4452 6286
* 2285 1
= 6288 5
imp 6289 89
all 6290
imp 6291 89
= 4121 17
imp 6293 89
all 6294
imp 6295 89
imp 6292 6296
imp 2520 6297
all 6298
= 754 908
imp 6300 89
all 6301
imp 6302 89
= 59 2357
imp 6304 89
all 6305
imp 6306 89
= 1 908
imp 764 6308
imp 6307 6309
all 6310
imp 6311 89
imp 6303 6312
imp 6313 89
spec 2666 726 3448
mp 6314 6315 3448
spec 6299 548 6316
spec 6287 5 6317
mp 3224 6318 3448
mp 6238 6319 3448
mp 6247 6276 6320
mp 6242 6243 6321
intro 6322
mp 6311 3448 3448
intro 6324
intro 6325
mp 6313 3448 6326
intro 6327
dne 6328
spec 6310 1 6329
mp 6130 6330 3448
mp 764 6331 3448
subst 452 1 726 6332 3448
mp 6238 6323 6333
intro 6334
dne 6335
intro 6336
intro 6337
gen 6338
mp 6207 6233 6339
mp 6202 3448 3448
intro 6341
intro 6342
mp 6205 6340 6343
intro 6344
dne 6345
* 1151 17
= 6142 6347
imp 6348 89
all 6349
imp 6350 89
imp 6351 6201
imp 6201 6351
imp 6353 89
imp 6352 6354
imp 6130 1418
all 6356
* 6208 133
= 59 6358
imp 6359 89
all 6360
imp 6361 89
imp 6362 6212
imp 6212 6362
imp 6364 89
imp 6363 6365
imp 6366 89
imp 1436 6367
* 548 133
* 6369 17
= 59 6370
imp 6371 89
all 6372
imp 6373 89
= 59 6369
imp 6375 89
all 6376
imp 6377 89
imp 6374 6378
imp 6378 6374
imp 6380 89
imp 6379 6381
imp 6382 89
imp 1420 6383
all 6384
spec 1432 274 3448
spec 6385 5 6386
spec 6368 555 6387
= 6234 133
imp 6389 89
all 6390
imp 6391 89
= 4486 726
imp 6393 89
all 6394
imp 6395 89
spec 202 555 3448
= 3823 726
imp 6398 89
all 6399
imp 6400 89
= 4486 908
imp 6402 89
all 6403
imp 6404 89
= 4581 2357
imp 6406 89
all 6407
imp 6408 89
imp 6259 6269
imp 6409 6410
= 4712 17
imp 6412 89
all 6413
imp 6414 89
= 4712 5
imp 6416 89
all 6417
imp 6418 89
imp 129 6419
imp 6415 6420
all 6421
spec 146 2697 3448
spec 6422 726 6423
spec 6411 555 6424
mp 6405 6425 3448
= 2719 3077
imp 6427 89
all 6428
imp 6429 89
+ 3082 400
= 17 6431
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
imp 6430 6436
imp 6437 89
imp 6438 89
imp 3074 6439
imp 6440 89
imp 6441 89
imp 2430 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
= 701 4654
imp 6451 89
all 6452
imp 6453 89
+ 4659 133
= 17 6455
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 6454 6460
imp 6461 89
imp 6462 89
imp 4651 6463
imp 6464 89
imp 6465 89
imp 2430 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
= 3973 908
imp 6475 89
all 6476
imp 6477 89
imp 6281 6478
imp 6474 6479
spec 6299 555 6316
spec 6480 17 6481
mp 6450 6482 3448
mp 6392 6483 3448
mp 6401 6426 6484
mp 6396 6397 6485
intro 6486
subst 533 1 726 6332 3448
mp 6392 6487 6488
intro 6489
dne 6490
intro 6491
intro 6492
gen 6493
mp 6357 6388 6494
mp 6352 3448 3448
intro 6496
intro 6497
mp 6355 6495 6498
intro 6499
dne 6500
= 6234 5
imp 6502 89
all 6503
imp 6504 89
* 59 133
* 274 5
* 69 148
= 6508 1
* 1 5537
= 1 6347
= 6347 1
* 5584 5
* 5812 17
= 6514 1
* 5 167
= 6516 59
spec 5340 5 5341
refl 5526
law 6519
subst 6517 169 5537 6518 6520
spec 5815 5 5816
subst 6515 5526 6510 6521 6522
= 6347 2388
refl 6507
law 6525
subst 6524 274 5584 5821 6526
subst 6512 6513 6510 6523 6527
subst 6511 6507 6510 6528 6526
* 64 133
spec 5548 133 5550
= 6508 5339
refl 6506
law 6533
subst 6532 59 64 4477 6534
subst 6509 6530 6510 6531 6535
subst 6509 6510 6507 6529 6536
= 1 6508
= 2719 4383
imp 6539 89
all 6540
imp 6541 89
+ 4388 400
= 17 6543
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
imp 6542 6548
imp 6549 89
imp 6550 89
imp 4381 6551
imp 6552 89
imp 6553 89
imp 2430 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
= 3162 148
= 2719 555
imp 6564 89
all 6565
imp 6566 89
imp 6567 1296
= 3507 400
imp 6569 89
all 6570
imp 6571 89
= 3512 726
= 2719 4654
imp 6574 89
all 6575
imp 6576 89
+ 4659 400
= 17 6578
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
imp 6577 6583
imp 6584 89
imp 6585 89
imp 4651 6586
imp 6587 89
imp 6588 89
imp 2430 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 4848 89
imp 2818 6598
imp 6599 89
imp 6600 89
imp 3575 6601
imp 6602 89
imp 6603 89
imp 6597 6604
imp 6605 89
imp 6606 89
imp 6573 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 6572 6621
imp 6622 89
imp 6568 6623
imp 6624 89
= 4549 726
imp 6626 89
all 6627
imp 6628 89
imp 6629 1944
= 3660 548
imp 6631 89
all 6632
imp 6633 89
= 3665 908
imp 3738 2824
imp 6636 89
imp 6637 89
imp 4798 6638
imp 6639 89
imp 6640 89
imp 6635 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 6634 6655
imp 6656 89
imp 6630 6657
imp 6658 89
= 3274 400
= 4549 2894
imp 6661 89
all 6662
imp 6663 89
+ 2899 548
= 17 6665
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
imp 6664 6670
imp 6671 89
imp 6672 89
imp 2891 6673
imp 6674 89
imp 6675 89
imp 2430 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
* 70 148
= 6685 133
imp 4846 6686
imp 6450 6687
imp 6684 6688
imp 6660 6689
imp 6659 6690
imp 6251 4491
= 3828 2357
imp 3901 4523
imp 6694 89
imp 6695 89
imp 2748 6696
imp 6697 89
imp 6698 89
imp 6693 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6247 6713
imp 6714 89
imp 6692 6715
imp 6716 89
= 3477 548
= 2698 2859
imp 6719 89
all 6720
imp 6721 89
+ 2864 555
= 17 6723
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
imp 6722 6728
imp 6729 89
imp 6730 89
imp 2856 6731
imp 6732 89
imp 6733 89
imp 2430 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
= 5356 148
imp 4452 6743
imp 4822 6744
imp 6742 6745
imp 6718 6746
imp 6717 6747
all 6748
imp 6255 4586
= 3978 2285
imp 4051 4618
imp 6752 89
imp 6753 89
imp 4517 6754
imp 6755 89
imp 6756 89
imp 6751 6757
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6285 6771
imp 6772 89
imp 6750 6773
imp 6774 89
= 3172 555
= 4704 17
imp 6474 6777
imp 2784 6778
imp 6450 6779
imp 6776 6780
imp 6775 6781
all 6782
all 6783
= 4581 2285
imp 6785 89
all 6786
imp 6787 89
imp 6788 4717
= 4121 908
imp 6790 89
all 6791
imp 6792 89
= 4126 2292
imp 4201 4749
imp 6795 89
imp 6796 89
imp 4612 6797
imp 6798 89
imp 6799 89
imp 6794 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 6793 6814
imp 6815 89
imp 6789 6816
imp 6817 89
imp 2818 4848
imp 3575 6819
imp 6597 6820
imp 6573 6821
imp 6818 6822
all 6823
all 6824
all 6825
= 4712 2292
imp 6827 89
all 6828
imp 6829 89
imp 6830 1944
+ 2292 1
= 6832 2357
imp 6833 89
all 6834
imp 6835 89
+ 2711 133
= 6837 2720
= 598 4951
imp 6839 89
all 6840
imp 6841 89
+ 4956 148
= 17 6843
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
imp 6842 6848
imp 6849 89
imp 6850 89
imp 4948 6851
imp 6852 89
imp 6853 89
imp 2430 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
imp 6862 2824
imp 6863 89
imp 6864 89
imp 4743 6865
imp 6866 89
imp 6867 89
imp 6838 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
imp 6836 6882
imp 6883 89
imp 6831 6884
imp 6885 89
imp 3738 2922
imp 4798 6887
imp 6635 6888
imp 6886 6889
all 6890
all 6891
all 6892
all 6893
= 4856 548
imp 6895 89
all 6896
imp 6897 89
imp 6898 1944
= 2704 2285
imp 6900 89
all 6901
imp 6902 89
= 2709 2749
imp 4891 2827
imp 6905 89
imp 6906 89
imp 6904 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
imp 6903 6921
imp 6922 89
imp 6899 6923
imp 6924 89
= 2317 2357
imp 2748 2923
imp 6926 6927
imp 6925 6928
all 6929
all 6930
all 6931
all 6932
all 6933
spec 2932 148 3448
spec 6934 548 6935
spec 6894 133 6936
spec 6826 400 6937
spec 6784 17 6938
spec 6749 5 6939
spec 6691 1 6940
mp 6625 6941 3448
mp 6563 6942 3448
mp 6562 6943 3448
mp 3224 6944 3448
mp 4703 6945 3448
subst 6538 6506 17 6946 6534
imp 4703 6505
= 3660 400
imp 6949 89
all 6950
imp 6951 89
= 252 726
imp 6953 89
all 6954
imp 6955 89
= 252 908
imp 6957 89
all 6958
imp 6959 89
= 3823 5
imp 6961 89
all 6962
imp 6963 89
imp 2520 6281
all 6965
imp 6964 6966
imp 6960 6967
spec 3014 555 3448
spec 6968 148 6969
imp 972 265
imp 1828 6971
imp 129 265
imp 261 6973
all 6974
spec 146 51 3448
spec 6975 753 6976
spec 6972 555 6977
spec 123 51 3448
mp 1828 6978 6979
mp 6126 3448 3448
intro 6981
intro 6982
mp 6136 3448 6983
intro 6984
dne 6985
mp 6126 6980 6986
mp 6956 6970 6987
mp 6952 6988 3448
spec 6948 17 6989
mp 6562 6990 3448
subst 6505 17 6506 6947 6991
subst 6505 6506 6507 6537 6992
mp 6351 6501 6993
mp 6201 6346 6994
mp 6197 3448 6995
intro 6996
gen 6997
mp 6188 6189 6998
intro 6999
dne 7000
mp 6193 3448 7001
intro 7002
gen 7003
mp 6188 6189 7004
intro 7005
dne 7006
mp 6186 3448 7007
intro 7008
gen 7009
mp 6181 6182 7010
intro 7011
dne 7012
intro 7013
intro 7014
intro 7015
intro 7016
intro 7017
intro 7018
gen 7019
gen 7020
gen 7021
gen 7022
gen 7023
mp 3145 6179 7024
intro 7025
= 1153 17
imp 7027 89
all 7028
imp 7029 89
= 1120 17
imp 7031 89
all 7032
imp 7033 89
imp 852 3134
imp 7034 7035
imp 852 6059
imp 6186 7037
all 7038
spec 860 133 3448
spec 7039 1 7040
spec 7036 5 7041
imp 4408 3134
imp 1950 7043
spec 2936 133 3448
spec 7044 1 7045
mp 395 7046 3448
mp 2818 7047 3448
mp 3252 7042 7048
= 598 4383
imp 7050 89
all 7051
imp 7052 89
+ 4388 148
= 17 7054
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
imp 7053 7059
imp 7060 89
imp 7061 89
imp 4381 7062
imp 7063 89
imp 7064 89
imp 2430 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
imp 2818 852
imp 7073 7074
imp 4408 852
imp 2919 7076
all 7077
imp 3224 3003
all 7079
all 7080
imp 3464 7081
spec 3008 133 3448
spec 7082 17 7083
mp 153 7084 3448
spec 7078 1 7085
spec 7075 5 7086
mp 2818 7087 3448
mp 2691 7088 3448
mp 304 7049 7089
mp 7030 3448 7090
intro 7091
gen 7092
mp 4413 4414 7093
intro 7094
dne 7095
intro 7096
gen 7097
intro 7098
intro 7099
gen 7100
gen 7101
mp 3015 7026 7102
intro 7103
+ 908 400
= 190 7105
imp 7106 89
all 7107
imp 7108 89
imp 7109 2454
all 7110
all 7111
s 3042
* 7113 5
s 7114
= 598 7115
imp 7116 89
all 7117
imp 7118 89
* 1 7115
+ 7120 148
= 17 7121
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
imp 7119 7126
imp 7127 89
imp 7128 89
imp 7112 7129
imp 7130 89
imp 7131 89
imp 2430 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
all 7138
imp 7139 89
+ 2357 548
= 190 7141
imp 7142 89
all 7143
imp 7144 89
imp 7145 2454
all 7146
all 7147
+ 726 148
s 7149
* 7150 5
s 7151
= 701 7152
imp 7153 89
all 7154
imp 7155 89
* 1 7152
+ 7157 133
= 17 7158
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
imp 7156 7163
imp 7164 89
imp 7165 89
imp 7148 7166
imp 7167 89
imp 7168 89
imp 2430 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 7177 3252
+ 2285 548
= 190 7179
imp 7180 89
all 7181
imp 7182 89
imp 7183 2454
all 7184
all 7185
+ 908 148
s 7187
* 7188 5
s 7189
= 701 7190
imp 7191 89
all 7192
imp 7193 89
* 1 7190
+ 7195 133
= 17 7196
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
imp 7194 7201
imp 7202 89
imp 7203 89
imp 7186 7204
imp 7205 89
imp 7206 89
imp 2430 7207
imp 7208 89
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 7215 3134
all 7216
= 190 4090
imp 7218 89
all 7219
imp 7220 89
imp 7221 2454
all 7222
all 7223
+ 2357 148
s 7225
* 7226 5
s 7227
= 701 7228
imp 7229 89
all 7230
imp 7231 89
* 1 7228
+ 7233 133
= 17 7234
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
imp 7232 7239
imp 7240 89
imp 7241 89
imp 7224 7242
imp 7243 89
imp 7244 89
imp 2430 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
all 7251
imp 7252 89
imp 7253 856
all 7254
all 7255
imp 4703 7256
spec 2977 148 3448
spec 7257 17 7258
mp 6562 7259 3448
spec 7217 1 7260
spec 7178 5 7261
imp 547 2454
all 7263
all 7264
* 319 5
s 7266
= 2719 7267
imp 7268 89
all 7269
imp 7270 89
* 1 7267
+ 7272 400
= 17 7273
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
imp 7271 7278
imp 7279 89
imp 7280 89
imp 7265 7281
imp 7282 89
imp 7283 89
imp 2430 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
= 1 511
refl 149
law 7294
subst 7293 149 133 3448 7295
subst 7292 133 149 7296 3448
mp 7140 7262 7297
mp 278 3448 7298
intro 7299
gen 7300
mp 152 3448 7301
intro 7302
dne 7303
intro 7304
intro 7305
gen 7306
gen 7307
intro 7308
gen 7309
gen 7310
mp 3009 7104 7311
intro 7312
+ 726 2521
= 190 7314
imp 7315 89
all 7316
imp 7317 89
imp 7318 2454
all 7319
all 7320
+ 548 597
s 7322
* 7323 5
s 7324
= 701 7325
imp 7326 89
all 7327
imp 7328 89
* 1 7325
+ 7330 133
= 17 7331
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
imp 7329 7336
imp 7337 89
imp 7338 89
imp 7321 7339
imp 7340 89
imp 7341 89
imp 2430 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 7350 856
all 7351
imp 2974 7352
all 7353
+ 555 0
= 190 7355
imp 7356 89
all 7357
imp 7358 89
imp 7359 2454
all 7360
all 7361
+ 400 0
s 7363
* 7364 5
s 7365
= 701 7366
imp 7367 89
all 7368
imp 7369 89
* 1 7366
+ 7371 133
= 17 7372
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
imp 7370 7377
imp 7378 89
imp 7379 89
imp 7362 7380
imp 7381 89
imp 7382 89
imp 2430 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 7391 852
all 7392
ind 2974
imp 1259 856
spec 1397 5 3448
spec 7395 1 7396
= 2719 2793
imp 7398 89
all 7399
imp 7400 89
+ 2798 400
= 17 7402
imp 7403 89
all 7404
imp 7405 89
imp 7406 89
imp 7401 7407
imp 7408 89
imp 7409 89
imp 2791 7410
imp 7411 89
imp 7412 89
imp 2430 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
imp 2818 1259
imp 7421 7422
imp 4408 125
imp 7073 7424
all 7425
spec 2695 17 3448
spec 7426 5 7427
spec 7423 1 7428
mp 2691 7429 3448
= 598 7267
imp 7431 89
all 7432
imp 7433 89
+ 7272 148
= 17 7435
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
imp 7434 7440
imp 7441 89
imp 7442 89
imp 7265 7443
imp 7444 89
imp 7445 89
imp 2430 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
+ 17 0
add0 17
law 7456
subst 7454 7455 17 7457 3448
mp 2650 7430 7458
mp 125 7397 7459
intro 7460
gen 7461
mp 7393 7394 7462
+ 908 555
= 190 7464
imp 7465 89
all 7466
imp 7467 89
imp 7468 2454
all 7469
all 7470
s 4643
* 7472 5
s 7473
= 701 7474
imp 7475 89
all 7476
imp 7477 89
* 1 7474
+ 7479 133
= 17 7480
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
imp 7478 7485
imp 7486 89
imp 7487 89
imp 7471 7488
imp 7489 89
imp 7490 89
imp 2430 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
* 2336 1
= 5 7500
imp 7501 89
imp 7499 7502
imp 7503 89
imp 7504 89
all 7505
s 2938
= 190 7507
imp 7508 89
all 7509
imp 7510 89
imp 7511 2454
all 7512
all 7513
s 2324
* 7515 5
s 7516
= 701 7517
imp 7518 89
all 7519
imp 7520 89
* 1 7517
+ 7522 133
= 17 7523
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
imp 7521 7528
imp 7529 89
imp 7530 89
imp 7514 7531
imp 7532 89
imp 7533 89
imp 2430 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
s 7464
= 190 7543
imp 7544 89
all 7545
imp 7546 89
imp 7547 2454
all 7548
all 7549
s 7472
* 7551 5
s 7552
= 701 7553
imp 7554 89
all 7555
imp 7556 89
* 1 7553
+ 7558 133
= 17 7559
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
imp 7557 7564
imp 7565 89
imp 7566 89
imp 7550 7567
imp 7568 89
imp 7569 89
imp 2430 7570
imp 7571 89
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
all 7576
imp 7577 89
+ 2357 726
= 190 7579
imp 7580 89
all 7581
imp 7582 89
imp 7583 2454
all 7584
all 7585
* 7507 5
s 7587
= 701 7588
imp 7589 89
all 7590
imp 7591 89
* 1 7588
+ 7593 133
= 17 7594
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
imp 7592 7599
imp 7600 89
imp 7601 89
imp 7586 7602
imp 7603 89
imp 7604 89
imp 2430 7605
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
* 2318 1
= 5 7614
imp 7615 89
imp 7613 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
imp 7578 7621
spec 2660 156 3448
spec 7622 1 7623
+ 133 6
s 156
+ 148 189
= 7627 1
+ 51 1897
= 1 2336
= 2336 1
+ 1897 51
+ 1849 51
= 7633 1
+ 51 133
+ 5 7635
+ 17 252
+ 51 25
= 7637 7638
+ 133 8
+ 5 134
= 7640 7641
all 7642
spec 34 5 3448
spec 7643 51 7644
spec 7639 133 7645
+ 133 51
+ 5 7647
+ 148 51
+ 17 7649
= 7650 25
+ 1 148
= 149 7652
spec 15 133 3448
spec 7653 51 7654
refl 7648
law 7656
subst 7651 7647 7635 7655 7657
+ 1849 1
+ 17 149
= 7659 7660
= 180 7640
all 7662
spec 23 5 3448
spec 7663 133 7664
spec 7661 51 7665
subst 7634 7648 7636 7658 7666
subst 7634 7636 7629 7646 7667
s 1897
= 1 7633
+ 1897 0
s 7671
+ 1849 0
s 7673
= 7674 214
add0 1897
law 7676
refl 7672
law 7678
subst 7675 7671 1897 7677 7679
addS 1897 0
law 7681
subst 7634 7672 7669 7680 7682
refl 7632
law 7684
subst 7670 7632 7669 7683 7685
= 2336 214
spec 7653 5 7654
refl 7626
law 7689
subst 7687 156 1897 7688 7690
subst 7631 7669 7632 7686 7691
subst 7631 7632 7629 7668 7692
subst 7630 7626 7629 7693 7690
+ 51 5
+ 133 7695
+ 51 17
+ 148 7697
= 7698 1
+ 51 156
+ 51 154
= 7701 252
refl 7700
law 7703
subst 7702 156 1897 7688 7704
+ 148 252
+ 51 149
= 7706 7707
+ 400 8
+ 5 3031
= 7709 7710
all 7711
spec 34 133 3448
spec 7712 51 7713
spec 7708 5 7714
subst 7699 7700 7629 7705 7715
= 7627 149
= 189 1
+ 5 51
= 25 42
spec 15 5 3448
spec 7720 51 7721
+ 17 51
= 1 7723
= 7723 1
+ 5 0
s 7726
s 7455
= 7728 214
add0 5
law 7730
refl 7727
law 7732
subst 7729 7726 5 7731 7733
addS 5 0
law 7735
subst 7725 7727 6 7734 7736
refl 7719
law 7738
subst 7724 7719 6 7737 7739
subst 7718 7719 7695 7722 7740
refl 7625
law 7742
subst 7717 6 7695 7741 7743
subst 7628 7696 7629 7716 7744
subst 7628 7629 7626 7694 7745
subst 7454 7625 7626 7746 3448
mp 7542 7624 7747
subst 986 5 7500 3448 5205
* 1 2336
* 5 2318
= 7751 1
+ 2388 5339
+ 1 7753
* 2318 5
= 1 7755
= 7755 1
+ 51 1849
* 7758 1
+ 133 400
+ 51 7760
* 7761 5
= 7762 1
* 1849 1
+ 55 7764
* 7760 5
+ 2416 7766
= 7767 1
+ 1 7764
+ 5 7766
= 7770 8
= 7766 1
+ 70 1153
+ 169 1118
= 7774 1
+ 2388 1153
+ 5537 1118
+ 5537 1
= 7777 7778
* 1 400
= 1120 7780
spec 66 148 3448
spec 7781 1 7782
refl 7776
law 7784
subst 7779 1153 5339 7783 7785
+ 1 1118
= 7774 7787
refl 7773
law 7789
subst 7788 70 2388 5588 7790
subst 7775 7776 7753 7786 7791
* 7760 1
+ 274 1120
= 7793 7794
+ 148 5
* 7796 1
+ 1153 59
= 7797 7798
all 7799
spec 80 17 3448
spec 7800 148 7801
spec 7795 1 7802
subst 7772 7773 7753 7792 7803
refl 7769
law 7805
subst 7771 7764 7753 7804 7806
+ 1 7766
= 7767 7808
spec 56 1 3448
refl 7765
law 7811
subst 7809 55 1 7810 7812
subst 7768 7769 7754 7807 7813
* 7761 1
+ 55 7793
= 7815 7816
* 7695 1
+ 55 59
= 7818 7819
all 7820
spec 80 51 3448
spec 7821 1849 7822
spec 7817 1 7823
subst 7763 7765 7754 7814 7824
= 7755 64
= 2318 1
+ 7760 51
= 7828 1
+ 51 148
+ 17 7830
+ 133 252
+ 51 134
= 7832 7833
+ 148 8
+ 5 149
= 7835 7836
all 7837
spec 34 17 3448
spec 7838 51 7839
spec 7834 148 7840
+ 400 51
+ 133 7842
= 7843 134
+ 1 400
= 3031 7845
spec 15 148 3448
spec 7846 51 7847
refl 7650
law 7849
subst 7844 7649 7830 7848 7850
+ 7760 1
+ 133 3031
= 7852 7853
+ 7796 1
= 7855 7835
all 7856
spec 23 17 3448
spec 7857 148 7858
spec 7854 51 7859
subst 7829 7650 7831 7851 7860
subst 7829 7831 7758 7841 7861
s 1849
= 1 7828
+ 7760 0
s 7865
= 7866 214
add0 1849
law 7868
refl 7674
law 7870
subst 7867 7673 1849 7869 7871
addS 1849 0
law 7873
subst 7829 7674 7863 7872 7874
refl 7633
law 7876
subst 7864 7633 7863 7875 7877
= 2318 214
spec 7846 17 7847
refl 2336
law 7881
subst 7879 154 1849 7880 7882
subst 7827 7863 7633 7878 7883
subst 7827 7633 7758 7862 7884
refl 7500
law 7886
subst 7826 2336 7758 7885 7887
subst 7757 7759 7754 7825 7888
subst 7756 7500 7754 7889 7887
* 1 7758
* 5 7761
= 7892 1
* 1 1849
+ 52 7894
* 5 51
* 5 7760
+ 7896 7897
= 7898 1
+ 1 7894
+ 5 7897
= 7901 8
* 5 134
+ 5537 59
= 7903 7904
spec 74 1 3448
spec 73 17 7906
spec 7905 148 7907
refl 7900
law 7909
subst 7902 7894 7753 7908 7910
+ 1 7897
= 7898 7912
spec 53 1 3448
refl 7895
law 7915
subst 7913 52 1 7914 7916
subst 7899 7900 7754 7911 7917
* 5 252
+ 7896 59
= 7919 7920
spec 73 51 7906
spec 7921 1849 7922
subst 7893 7895 7754 7918 7923
= 7751 59
refl 7750
law 7926
subst 7925 2336 7758 7885 7927
subst 7752 7891 7754 7924 7928
subst 7752 7754 7500 7890 7929
= 1120 69
imp 7931 89
all 7932
imp 7933 89
imp 7034 7934
= 1978 69
imp 7936 89
all 7937
imp 7938 89
imp 6186 7939
all 7940
spec 285 133 3448
spec 7941 1 7942
spec 7935 2336 7943
imp 7613 3134
spec 7945 1 3448
mp 7499 7946 3448
mp 3252 7944 7947
subst 3134 7750 7500 7930 7948
subst 3134 7500 5 7749 7949
intro 7950
mp 7501 3448 3448
intro 7952
intro 7953
mp 7503 3448 7954
intro 7955
dne 7956
mp 7501 7951 7957
intro 7958
mp 7499 3448 3448
intro 7960
intro 7961
mp 7503 3448 7962
intro 7963
dne 7964
mp 7499 7959 7965
intro 7966
mp 7504 7967 3448
mp 7030 3448 7968
intro 7969
gen 7970
mp 7506 7748 7971
intro 7972
dne 7973
intro 7974
gen 7975
intro 7976
gen 7977
mp 7354 7463 7978
intro 7979
gen 7980
gen 7981
mp 2978 7313 7982
intro 7983
= 17 214
imp 7985 89
all 7986
spec 373 5 3448
mp 261 7988 3448
= 17 58
imp 7990 89
imp 2520 7991
imp 7992 89
imp 7993 89
all 7994
= 190 599
imp 7996 89
all 7997
imp 7998 89
imp 7999 2454
all 8000
all 8001
* 820 5
s 8003
= 598 8004
imp 8005 89
all 8006
imp 8007 89
* 1 8004
+ 8009 148
= 17 8010
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
imp 8008 8015
imp 8016 89
imp 8017 89
imp 8002 8018
imp 8019 89
imp 8020 89
imp 2430 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
all 8027
imp 8028 89
spec 2660 1 3448
spec 2659 5 8030
subst 7292 17 214 3448 3448
mp 8029 8031 8032
spec 1176 1 3448
= 1151 1
subst 1032 17 58 3448 4459
= 1151 64
refl 274
law 8038
subst 8037 133 6 3448 8039
subst 8035 58 17 8036 8040
mp 275 8034 8041
intro 8042
intro 8043
mp 7990 3448 3448
intro 8045
intro 8046
mp 7992 3448 8047
intro 8048
dne 8049
mp 7990 8044 8050
intro 8051
mp 2520 3448 3448
intro 8053
intro 8054
mp 7992 3448 8055
intro 8056
dne 8057
mp 2520 8052 8058
intro 8059
mp 7993 8060 3448
mp 1178 3448 8061
intro 8062
gen 8063
mp 7995 8033 8064
intro 8065
dne 8066
mp 278 3448 8067
intro 8068
gen 8069
mp 7987 7989 8070
intro 8071
dne 8072
intro 8073
intro 8074
gen 8075
gen 8076
mp 2937 7984 8077
intro 8078
mp 2845 3448 3448
intro 8080
intro 8081
mp 2847 3448 8082
intro 8083
dne 8084
spec 2706 133 3448
mp 2849 8086 3448
intro 8087
mp 2708 8085 8088
= 4484 133
* 384 548
= 8091 148
* 1243 555
= 8093 400
* 5520 726
= 8095 548
* 548 400
* 8097 908
= 8098 1
= 4581 2723
imp 8100 89
all 8101
imp 8102 89
+ 2728 908
= 17 8104
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
imp 8103 8109
imp 8110 89
imp 8111 89
imp 2718 8112
imp 8113 89
imp 8114 89
imp 2430 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
= 4712 3713
imp 8124 89
all 8125
imp 8126 89
+ 3718 2357
= 17 8128
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
imp 8127 8133
imp 8134 89
imp 8135 89
imp 3710 8136
imp 8137 89
imp 8138 89
imp 2430 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
all 8145
imp 8146 89
= 701 3713
imp 8148 89
all 8149
imp 8150 89
+ 3718 133
= 17 8152
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
imp 8151 8157
imp 8158 89
imp 8159 89
imp 3710 8160
imp 8161 89
imp 8162 89
imp 2430 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
= 555 1
imp 8171 8172
imp 8147 8173
= 701 3876
imp 8175 89
all 8176
imp 8177 89
+ 3881 133
= 17 8179
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
imp 8178 8184
imp 8185 89
imp 8186 89
imp 3873 8187
imp 8188 89
imp 8189 89
imp 2430 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
all 8196
imp 8197 89
imp 8198 125
imp 3901 8199
all 8200
spec 2695 2357 3448
spec 8201 548 8202
spec 8174 17 8203
mp 8123 8204 3448
mp 2748 8205 3448
refl 548
law 8207
subst 6071 548 17 8206 8208
* 7780 908
= 8210 133
= 4486 2759
imp 8212 89
all 8213
imp 8214 89
+ 2764 726
= 17 8216
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
imp 8215 8221
imp 8222 89
imp 8223 89
imp 2756 8224
imp 8225 89
imp 8226 89
imp 2430 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
= 701 2723
imp 8236 89
all 8237
imp 8238 89
+ 2728 133
= 17 8240
imp 8241 89
all 8242
imp 8243 89
imp 8244 89
imp 8239 8245
imp 8246 89
imp 8247 89
imp 2718 8248
imp 8249 89
imp 8250 89
imp 2430 8251
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
= 548 1
imp 8259 8260
imp 8123 8261
imp 8171 125
imp 3738 8263
all 8264
spec 2695 908 3448
spec 8265 400 8266
spec 8262 5 8267
mp 8235 8268 3448
mp 2784 8269 3448
refl 400
law 8271
subst 6009 400 5 8270 8272
* 70 908
= 8274 133
= 2698 3077
imp 8276 89
all 8277
imp 8278 89
+ 3082 555
= 17 8280
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
imp 8279 8285
imp 8286 89
imp 8287 89
imp 3074 8288
imp 8289 89
imp 8290 89
imp 2430 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
= 4486 4654
imp 8300 89
all 8301
imp 8302 89
+ 4659 726
= 17 8304
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
imp 8303 8309
imp 8310 89
imp 8311 89
imp 4651 8312
imp 8313 89
imp 8314 89
imp 2430 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
= 400 1
imp 6474 8324
imp 8323 8325
= 701 2759
imp 8327 89
all 8328
imp 8329 89
+ 2764 133
= 17 8331
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 8330 8336
imp 8337 89
imp 8338 89
imp 2756 8339
imp 8340 89
imp 8341 89
imp 2430 8342
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
imp 8350 125
imp 2784 8351
all 8352
spec 2695 555 3448
spec 8353 148 8354
spec 8326 1 8355
mp 8299 8356 3448
= 2709 7464
+ 1 726
= 7652 8359
= 148 726
imp 8360 8361
= 7845 13
= 400 5
imp 8363 8364
all 8365
spec 46 133 3448
spec 8366 555 8367
spec 8362 908 8368
= 7225 1
= 1 7579
refl 7464
law 8372
subst 8371 7464 2357 3448 8373
subst 8370 2357 7464 8374 3448
mp 8358 8369 8375
subst 7454 133 555 8376 3448
mp 4452 8357 8377
subst 3020 148 1 8378 4466
subst 8275 1 148 8379 3448
subst 8211 5 400 8273 8380
subst 8099 17 548 8209 8381
intro 8382
mp 2820 3448 3448
intro 8384
intro 8385
mp 2822 3448 8386
intro 8387
dne 8388
mp 2820 8383 8389
intro 8390
mp 2818 3448 3448
intro 8392
intro 8393
mp 2822 3448 8394
intro 8395
dne 8396
mp 2818 8391 8397
intro 8398
mp 2823 3448 3448
intro 8400
intro 8401
mp 2825 3448 8402
intro 8403
dne 8404
mp 2823 8399 8405
intro 8406
mp 2784 3448 3448
intro 8408
intro 8409
mp 2825 3448 8410
intro 8411
dne 8412
mp 2784 8407 8413
intro 8414
mp 2826 3448 3448
intro 8416
intro 8417
mp 2828 3448 8418
intro 8419
dne 8420
mp 2826 8415 8421
intro 8422
mp 2748 3448 3448
intro 8424
intro 8425
mp 2828 3448 8426
intro 8427
dne 8428
mp 2748 8423 8429
intro 8430
mp 2829 3448 3448
intro 8432
intro 8433
mp 2831 3448 8434
intro 8435
dne 8436
mp 2829 8431 8437
intro 8438
mp 2710 3448 3448
intro 8440
intro 8441
mp 2831 3448 8442
intro 8443
dne 8444
mp 2710 8439 8445
intro 8446
mp 2832 8447 3448
mp 8096 3448 8448
intro 8449
gen 8450
mp 2834 3448 8451
intro 8452
dne 8453
mp 8094 3448 8454
intro 8455
gen 8456
mp 2837 3448 8457
intro 8458
dne 8459
mp 8092 3448 8460
intro 8461
gen 8462
mp 2840 3448 8463
intro 8464
dne 8465
mp 8090 3448 8466
intro 8467
gen 8468
mp 2843 8089 8469
intro 8470
dne 8471
intro 8472
intro 8473
intro 8474
intro 8475
intro 8476
gen 8477
gen 8478
gen 8479
gen 8480
gen 8481
gen 8482
gen 8483
mp 2933 8079 8484
intro 8485
= 598 5167
imp 8487 89
all 8488
imp 8489 89
+ 5172 148
= 17 8491
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
imp 8490 8496
imp 8497 89
imp 8498 89
imp 5164 8499
imp 8500 89
imp 8501 89
imp 2430 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
all 8508
imp 8509 89
imp 5192 125
imp 8510 8511
all 8512
all 8513
imp 2695 8514
all 8515
= 598 2417
imp 8517 89
all 8518
imp 8519 89
+ 2422 148
= 17 8521
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
imp 8520 8526
imp 8527 89
imp 8528 89
imp 2457 8529
imp 8530 89
imp 8531 89
imp 2430 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
all 8538
imp 8539 89
imp 2590 125
imp 8540 8541
all 8542
all 8543
ind 2695
spec 2591 5 3448
mp 8540 8546 3448
subst 1259 51 1 5152 8547
intro 8548
intro 8549
gen 8550
gen 8551
mp 8544 8545 8552
= 17 324
imp 8554 89
imp 2818 8555
imp 8556 89
imp 8557 89
all 8558
= 190 2892
imp 8560 89
all 8561
imp 8562 89
imp 8563 2454
all 8564
all 8565
s 2521
* 8567 5
s 8568
= 701 8569
imp 8570 89
all 8571
imp 8572 89
* 1 8569
+ 8574 133
= 17 8575
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
imp 8573 8580
imp 8581 89
imp 8582 89
imp 8566 8583
imp 8584 89
imp 8585 89
imp 2430 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
= 5 607
imp 8595 89
imp 4408 8596
imp 8597 89
imp 8598 89
all 8599
imp 8600 89
imp 8594 8601
spec 2660 17 3448
spec 8602 5 8603
mp 8510 8604 3448
= 17 607
imp 8606 89
imp 4408 8607
imp 8608 89
imp 8609 89
all 8610
= 598 8569
imp 8612 89
all 8613
imp 8614 89
+ 8574 148
= 17 8616
imp 8617 89
all 8618
imp 8619 89
imp 8620 89
imp 8615 8621
imp 8622 89
imp 8623 89
imp 8566 8624
imp 8625 89
imp 8626 89
imp 2430 8627
imp 8628 89
imp 8629 89
all 8630
imp 8631 89
imp 8632 89
all 8633
imp 8634 89
= 190 2857
imp 8636 89
all 8637
imp 8638 89
imp 8639 2454
all 8640
all 8641
s 2697
* 8643 5
s 8644
= 701 8645
imp 8646 89
all 8647
imp 8648 89
* 1 8645
+ 8650 133
= 17 8651
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
imp 8649 8656
imp 8657 89
imp 8658 89
imp 8642 8659
imp 8660 89
imp 8661 89
imp 2430 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
all 8668
imp 8669 89
* 599 1
= 5 8671
imp 8672 89
imp 4703 8673
imp 8674 89
imp 8675 89
all 8676
imp 8677 89
imp 8670 8678
spec 2660 133 3448
spec 8679 5 8680
mp 8635 8681 3448
= 133 17
* 599 17
= 8684 1
mp 8606 3448 3448
intro 8686
intro 8687
mp 8608 3448 8688
intro 8689
dne 8690
subst 1032 17 607 8691 4459
= 8684 8671
imp 4703 1259
imp 3067 8694
imp 4846 125
imp 3224 8696
all 8697
spec 8698 5 3448
spec 8695 1 8699
= 133 604
imp 8701 89
imp 7073 8702
mp 7073 3448 3448
intro 8704
intro 8705
mp 8703 3448 8706
intro 8707
dne 8708
mp 7073 8700 8709
mp 4408 3448 3448
intro 8711
intro 8712
mp 8608 3448 8713
intro 8714
dne 8715
mp 4408 8710 8716
refl 604
law 8718
subst 8693 5 1 8717 8719
subst 8685 607 17 8692 8720
mp 8701 3448 3448
intro 8722
intro 8723
mp 8703 3448 8724
intro 8725
dne 8726
subst 5283 604 17 8721 8727
mp 8683 3448 8728
intro 8729
gen 8730
mp 8611 8682 8731
intro 8732
dne 8733
mp 37 3448 8734
intro 8735
gen 8736
mp 8559 8605 8737
intro 8738
dne 8739
intro 8740
intro 8741
gen 8742
gen 8743
intro 8744
gen 8745
mp 8516 8553 8746
mp 2696 8486 8747
intro 8748
= 134 189
imp 8750 89
all 8751
imp 8752 89
imp 856 8753
imp 2616 8754
all 8755
imp 2664 8756
all 8757
= 25 0
imp 8759 89
all 8760
imp 8761 89
imp 852 8762
imp 2590 8763
all 8764
ind 2664
= 70 51
imp 8767 89
all 8768
imp 8769 89
spec 980 5 3448
mp 992 8771 3448
subst 856 1 51 5149 3448
mp 8770 8772 8773
intro 8774
dne 8775
intro 8776
intro 8777
gen 8778
mp 8765 8766 8779
= 149 319
imp 8781 89
all 8782
imp 8783 89
= 1153 319
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
= 134 319
imp 8790 89
all 8791
imp 8792 89
= 3031 148
imp 8794 89
all 8795
imp 8796 89
imp 671 3464
imp 8797 8798
= 2704 5
imp 8800 89
all 8801
imp 8802 89
imp 129 8803
imp 6027 8804
all 8805
spec 146 133 3448
spec 8806 17 8807
spec 8799 189 8808
imp 3134 8797
imp 2818 8810
spec 8811 1 3448
mp 2650 8812 3448
= 1153 7266
imp 8814 89
all 8815
imp 8816 89
imp 8817 3252
imp 3252 8817
imp 8819 89
imp 8818 8820
imp 762 763
imp 404 8822
all 8823
imp 1479 763
imp 304 8825
all 8826
* 597 17
= 59 8828
imp 8829 89
all 8830
imp 8831 89
imp 8832 304
imp 304 8832
imp 8834 89
imp 8833 8835
imp 8836 89
imp 8827 8837
= 59 2521
imp 8839 89
all 8840
imp 8841 89
imp 8842 763
imp 304 8843
all 8844
= 59 8684
imp 8846 89
all 8847
imp 8848 89
imp 8849 304
imp 304 8849
imp 8851 89
imp 8850 8852
imp 8853 89
imp 8845 8854
all 8855
spec 1444 189 3448
spec 8856 1 8857
spec 8838 133 8858
= 1120 597
imp 8860 89
all 8861
imp 8862 89
mp 3023 3448 3448
intro 8864
intro 8865
mp 3025 3448 8866
intro 8867
dne 8868
spec 3022 1 8869
mp 404 8870 3448
mp 764 8871 3448
subst 1479 1 148 8872 3448
mp 8863 3448 8873
intro 8874
dne 8875
intro 8876
intro 8877
gen 8878
mp 8824 8859 8879
mp 8818 3448 3448
intro 8881
intro 8882
mp 8821 8880 8883
intro 8884
dne 8885
subst 3134 5 2651 3448 3448
mp 8817 8886 8887
mp 3252 8813 8888
mp 153 8809 8889
spec 123 17 3448
mp 8793 8890 8891
mp 8784 3448 8892
intro 8893
= 189 0
imp 8895 89
spec 3466 189 3467
mp 8788 8897 3448
nz 17
law 8899
mp 8896 8898 8900
mp 8784 3448 8901
intro 8902
mp 8789 8894 8903
intro 8904
dne 8905
intro 8906
mp 2652 8907 5236
intro 8908
mp 2650 8909 5244
intro 8910
mp 2655 8911 3448
mp 8784 3448 8912
intro 8913
gen 8914
mp 2657 5203 8915
intro 8916
dne 8917
intro 8918
intro 8919
gen 8920
intro 8921
gen 8922
mp 8758 8780 8923
intro 8924
gen 8925
mp 2667 8749 8926
intro 8927
imp 8559 89
= 133 607
imp 8930 89
imp 4408 8931
imp 8932 89
imp 8933 89
all 8934
imp 8935 89
s 8684
= 7 8937
imp 8938 89
all 8939
imp 8940 89
* 1 8937
+ 8942 5
= 133 8943
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
imp 8941 8948
imp 8949 89
imp 8950 89
all 8951
= 400 354
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
imp 343 8957
imp 8958 89
imp 8959 89
all 8960
imp 8961 89
all 8962
spec 371 5 3448
spec 8963 1 8964
spec 369 133 8965
= 148 8671
imp 8967 89
imp 4703 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
spec 8971 1 3448
= 148 2423
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
imp 2421 8979
imp 8980 89
= 548 354
imp 8982 89
all 8983
imp 8984 89
imp 8985 89
imp 343 8986
imp 8987 89
= 548 2446
imp 8989 89
all 8990
imp 8991 89
imp 8992 89
imp 2444 8993
imp 8994 89
imp 8988 8995
imp 2788 8996
all 8997
all 8998
= 190 2793
imp 9000 89
all 9001
imp 9002 89
+ 2798 17
= 148 9004
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
imp 9003 9009
imp 9010 89
imp 9011 89
imp 8999 9012
imp 9013 89
imp 9014 89
imp 8981 9015
imp 9016 89
imp 9017 89
all 9018
imp 9019 89
spec 4406 17 3448
* 51 17
s 9022
= 754 9023
imp 9024 89
all 9025
imp 9026 89
* 1 9023
+ 9028 51
= 133 9029
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
imp 9027 9034
imp 9035 89
* 2438 148
s 9037
= 2437 9038
imp 9039 89
all 9040
imp 9041 89
* 1 9038
+ 9043 2435
= 400 9044
imp 9045 89
all 9046
imp 9047 89
imp 9048 89
imp 9042 9049
imp 9050 89
imp 2495 9051
imp 2620 9052
all 9053
all 9054
imp 9055 8951
imp 9056 89
imp 9057 89
imp 9036 9058
imp 9059 89
spec 9018 5 3448
mp 9036 3448 3448
= 701 2892
imp 9063 89
all 9064
imp 9065 89
= 7 420
imp 9067 89
all 9068
imp 9069 89
* 1 420
+ 9071 5
= 548 9072
imp 9073 89
all 9074
imp 9075 89
imp 9076 89
imp 9070 9077
imp 9078 89
+ 7267 1
* 820 400
s 9081
= 9080 9082
imp 9083 89
all 9084
imp 9085 89
* 1 9082
+ 9087 7266
= 548 9088
imp 9089 89
all 9090
imp 9091 89
imp 9092 89
imp 9086 9093
imp 9094 89
imp 9079 9095
imp 9066 9096
* 2438 548
s 9098
= 2437 9099
imp 9100 89
all 9101
imp 9102 89
* 1 9099
+ 9104 2435
= 555 9105
imp 9106 89
all 9107
imp 9108 89
imp 9109 89
imp 9103 9110
imp 9111 89
imp 564 9112
imp 8639 9113
all 9114
spec 9115 5 3448
spec 9097 1 9116
= 3507 2697
imp 9118 89
all 9119
imp 9120 89
= 701 5
imp 9122 89
all 9123
imp 9124 89
imp 4331 9125
imp 2284 9126
= 598 17
imp 9128 89
all 9129
imp 9130 89
= 598 5
imp 9132 89
all 9133
imp 9134 89
imp 129 9135
imp 9131 9136
all 9137
spec 146 6 3448
spec 9138 548 9139
spec 9127 2521 9140
mp 2620 9141 3448
spec 123 548 3448
mp 9121 9142 9143
mp 5161 9117 9144
mp 2495 9145 3448
intro 9146
intro 9147
gen 9148
gen 9149
mp 9055 3448 9150
mp 8950 9151 3448
intro 9152
mp 9057 9062 9153
intro 9154
mp 9060 9061 9155
intro 9156
mp 9020 9021 9157
intro 9158
mp 4408 3448 9159
+ 2625 1
* 5165 17
s 9162
= 9161 9163
imp 9164 89
all 9165
imp 9166 89
* 1 9163
+ 9168 2624
= 133 9169
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
imp 9167 9174
imp 9175 89
= 598 9163
imp 9177 89
all 9178
imp 9179 89
+ 9168 148
= 133 9181
imp 9182 89
all 9183
imp 9184 89
imp 9185 89
imp 9180 9186
imp 9187 89
* 8567 133
s 9189
= 2719 9190
imp 9191 89
all 9192
imp 9193 89
* 1 9190
+ 9195 400
= 148 9196
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
imp 9194 9201
imp 9202 89
= 7 9190
imp 9204 89
all 9205
imp 9206 89
+ 9195 5
= 148 9208
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
imp 9207 9213
imp 9214 89
imp 9215 5283
imp 9203 9216
* 8643 148
s 9218
= 190 9219
imp 9220 89
all 9221
imp 9222 89
* 1 9219
+ 9224 17
= 400 9225
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
imp 9223 9230
imp 9231 89
= 7 9219
imp 9233 89
all 9234
imp 9235 89
+ 9224 5
= 400 9237
imp 9238 89
all 9239
imp 9240 89
imp 9241 89
imp 9236 9242
imp 9243 89
imp 9244 125
imp 9232 9245
all 9246
= 190 420
imp 9248 89
all 9249
imp 9250 89
+ 9071 17
= 548 9252
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
imp 9251 9257
imp 9258 89
imp 9079 125
imp 9259 9260
all 9261
all 9262
= 555 498
imp 9264 89
all 9265
imp 9266 89
imp 9267 89
imp 496 9268
imp 9269 89
= 555 653
imp 9271 89
all 9272
imp 9273 89
imp 9274 89
imp 652 9275
imp 9276 89
imp 9277 125
imp 9270 9278
all 9279
all 9280
all 9281
spec 666 17 3448
spec 9282 5 9283
spec 9263 597 9284
spec 9247 133 9285
spec 9217 607 9286
mp 9188 9287 3448
= 2719 599
imp 9289 89
all 9290
imp 9291 89
= 4549 2521
imp 9293 89
all 9294
imp 9295 89
* 2521 133
s 9297
= 7 9298
imp 9299 89
all 9300
imp 9301 89
* 1 9298
+ 9303 5
= 148 9304
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
imp 9302 9309
imp 9310 89
+ 2793 1
= 9312 9190
imp 9313 89
all 9314
imp 9315 89
+ 9195 2792
= 148 9317
imp 9318 89
all 9319
imp 9320 89
imp 9321 89
imp 9316 9322
imp 9323 89
imp 9311 9324
imp 9296 9325
imp 5161 9052
all 9327
spec 9328 148 3448
spec 9326 1 9329
spec 107 597 3448
mp 9292 9330 9331
mp 8950 9332 3448
mp 9176 9288 9333
mp 8930 9160 9334
intro 9335
mp 8933 8974 9336
intro 9337
mp 8973 3448 9338
intro 9339
gen 9340
mp 8952 8966 9341
intro 9342
dne 9343
intro 9344
mp 2604 3448 3448
intro 9346
intro 9347
mp 2606 3448 9348
intro 9349
dne 9350
mp 2604 9345 9351
intro 9352
mp 2528 3448 3448
intro 9354
intro 9355
mp 2606 3448 9356
intro 9357
dne 9358
mp 2528 9353 9359
intro 9360
mp 2607 3448 3448
intro 9362
intro 9363
mp 2609 3448 9364
intro 9365
dne 9366
mp 2607 9361 9367
intro 9368
mp 2430 3448 3448
intro 9370
intro 9371
mp 2609 3448 9372
intro 9373
dne 9374
mp 2430 9369 9375
intro 9376
mp 2610 9377 3448
mp 8936 3448 9378
intro 9379
gen 9380
mp 2612 3448 9381
intro 9382
dne 9383
mp 8929 3448 9384
intro 9385
gen 9386
mp 2615 3448 9387
intro 9388
dne 9389
intro 9390
gen 9391
gen 9392
mp 2661 8928 9393
intro 9394
= 598 9023
imp 9396 89
all 9397
imp 9398 89
+ 9028 148
= 133 9400
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
imp 9399 9405
imp 9406 89
= 7 9023
imp 9408 89
all 9409
imp 9410 89
+ 9028 5
= 133 9412
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
imp 9411 9417
imp 9418 89
imp 9419 4463
imp 9407 9420
= 190 787
imp 9422 89
all 9423
imp 9424 89
+ 792 17
= 148 9426
imp 9427 89
all 9428
imp 9429 89
imp 9430 89
imp 9425 9431
imp 9432 89
= 7 787
imp 9434 89
all 9435
imp 9436 89
+ 792 5
= 148 9438
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
imp 9437 9443
imp 9444 89
imp 9445 125
imp 9433 9446
all 9447
= 548 498
imp 9449 89
all 9450
imp 9451 89
imp 9452 89
imp 496 9453
imp 9454 89
= 548 653
imp 9456 89
all 9457
imp 9458 89
imp 9459 89
imp 652 9460
imp 9461 89
imp 9462 125
imp 9455 9463
all 9464
all 9465
all 9466
spec 666 5 3448
spec 9467 1 9468
spec 664 0 9469
spec 9448 17 9470
spec 9421 51 9471
mp 2578 9472 3448
mp 2430 9473 3448
intro 9474
mp 2578 3448 3448
intro 9476
intro 9477
mp 2580 3448 9478
intro 9479
dne 9480
mp 2578 9475 9481
intro 9482
mp 2457 3448 3448
intro 9484
intro 9485
mp 2580 3448 9486
intro 9487
dne 9488
mp 2457 9483 9489
intro 9490
mp 2581 3448 3448
intro 9492
intro 9493
mp 2583 3448 9494
intro 9495
dne 9496
mp 2581 9491 9497
intro 9498
mp 2583 3448 9372
intro 9500
dne 9501
mp 2430 9499 9502
intro 9503
mp 2584 9504 3448
mp 1803 3448 9505
intro 9506
gen 9507
mp 2586 3448 9508
intro 9509
dne 9510
mp 1663 3448 9511
intro 9512
gen 9513
mp 2589 3448 9514
intro 9515
dne 9516
intro 9517
gen 9518
mp 2592 9395 9519
intro 9520
imp 2616 89
all 9522
imp 9523 89
imp 2565 9524
all 9525
imp 2590 89
all 9527
imp 9528 89
ind 2565
spec 9527 51 3448
mp 2469 9531 3448
intro 9532
mp 9529 9530 9533
imp 5192 89
all 9535
imp 9536 89
spec 9535 58 3448
* 599 133
s 9539
+ 9540 1
= 9541 5167
imp 9542 89
all 9543
imp 9544 89
+ 5172 9539
= 17 9546
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
imp 9545 9551
imp 9552 89
imp 9553 89
imp 5164 9554
imp 9555 89
imp 9556 89
imp 2430 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
all 9563
imp 9564 89
imp 2650 9565
spec 2561 5 3448
spec 9566 1 9567
mp 2520 9568 3448
mp 2559 9538 9569
intro 9570
mp 9537 3448 9571
intro 9572
gen 9573
mp 2564 3448 9574
intro 9575
dne 9576
intro 9577
gen 9578
mp 9526 9534 9579
mp 2566 9521 9580
intro 9581
* 599 148
s 9583
+ 9584 1
= 9585 5167
imp 9586 89
all 9587
imp 9588 89
+ 5172 9583
= 17 9590
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
imp 9589 9595
imp 9596 89
imp 9597 89
imp 5164 9598
imp 9599 89
imp 9600 89
imp 2430 9601
imp 9602 89
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
* 2521 400
s 9610
+ 9611 1
= 9612 8569
imp 9613 89
all 9614
imp 9615 89
+ 8574 9610
= 17 9617
imp 9618 89
all 9619
imp 9620 89
imp 9621 89
imp 9616 9622
imp 9623 89
imp 9624 89
imp 8566 9625
imp 9626 89
imp 9627 89
imp 2430 9628
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
imp 9633 89
all 9634
imp 9635 89
imp 878 361
imp 8563 9637
all 9638
all 9639
imp 9640 89
imp 9624 9641
imp 9642 89
imp 9643 89
all 9644
imp 9645 89
imp 9646 89
all 9647
imp 564 361
imp 8639 9649
all 9650
all 9651
imp 9652 89
imp 8658 9653
imp 9654 89
imp 9655 89
all 9656
imp 9657 89
imp 9658 89
all 9659
imp 9660 89
* 319 17
= 908 728
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
imp 725 9667
imp 9668 89
imp 9669 361
imp 719 9670
all 9671
all 9672
imp 9673 89
imp 715 9674
imp 9675 89
imp 9676 89
all 9677
imp 9678 89
imp 9679 89
all 9680
imp 9681 89
all 9682
all 9683
spec 751 5 3448
spec 9684 1 9685
spec 749 319 9686
spec 9661 9662 9687
* 2697 548
s 9689
+ 9690 1
= 9691 8645
imp 9692 89
all 9693
imp 9694 89
+ 8650 9689
= 17 9696
imp 9697 89
all 9698
imp 9699 89
imp 9700 89
imp 9695 9701
imp 9702 89
imp 9703 89
imp 8642 9704
imp 9705 89
imp 9706 89
imp 2430 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
= 190 3075
imp 9716 89
all 9717
imp 9718 89
imp 9719 2454
all 9720
all 9721
* 2892 555
s 9723
+ 9724 1
s 2892
* 9726 5
s 9727
= 9725 9728
imp 9729 89
all 9730
imp 9731 89
* 1 9728
+ 9733 9723
= 17 9734
imp 9735 89
all 9736
imp 9737 89
imp 9738 89
imp 9732 9739
imp 9740 89
imp 9741 89
imp 9722 9742
imp 9743 89
imp 9744 89
imp 2430 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
= 133 2423
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
imp 2421 9758
imp 9759 89
= 400 2446
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
imp 2444 9765
imp 9766 89
imp 8959 9767
imp 8639 9768
all 9769
all 9770
= 133 9696
imp 9772 89
all 9773
imp 9774 89
imp 9775 89
imp 9695 9776
imp 9777 89
imp 9778 89
imp 9771 9779
imp 9780 89
imp 9781 89
imp 9760 9782
imp 9783 89
imp 9784 89
all 9785
imp 9786 89
spec 9751 5 3448
spec 9785 1 3448
= 252 2521
imp 9790 89
all 9791
imp 9792 89
= 252 2697
imp 9794 89
all 9795
imp 9796 89
= 7 1512
imp 9798 89
all 9799
imp 9800 89
+ 1517 5
= 400 9802
imp 9803 89
all 9804
imp 9805 89
imp 9806 89
imp 9801 9807
imp 9808 89
imp 9809 9419
imp 9797 9810
spec 9639 0 3448
spec 9811 51 9812
spec 256 400 3448
mp 9793 9813 9814
mp 800 9815 3448
mp 2430 3448 9816
= 5 555
imp 9818 89
* 2438 400
s 9820
= 2437 9821
imp 9822 89
all 9823
imp 9824 89
* 1 9821
+ 9826 2435
= 548 9827
imp 9828 89
all 9829
imp 9830 89
imp 9831 89
imp 9825 9832
imp 9833 89
+ 2438 1
= 9835 2892
imp 9836 89
all 9837
imp 9838 89
= 1645 2857
imp 9840 89
all 9841
imp 9842 89
* 820 148
s 9844
= 7 9845
imp 9846 89
all 9847
imp 9848 89
* 1 9845
+ 9850 5
= 400 9851
imp 9852 89
all 9853
imp 9854 89
imp 9855 89
imp 9849 9856
imp 9857 89
imp 835 9858
imp 9843 9859
imp 735 878
imp 9719 9861
all 9862
spec 9863 6 3448
spec 9860 58 9864
= 1645 6
imp 9866 89
all 9867
imp 9868 89
imp 9125 9869
spec 196 6 3448
spec 9870 555 9871
mp 2788 9872 3448
mp 9839 9865 9873
= 701 908
imp 9875 89
all 9876
imp 9877 89
= 7 806
imp 9879 89
all 9880
imp 9881 89
+ 811 5
= 555 9883
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
imp 9882 9888
imp 9889 89
= 9080 822
imp 9891 89
all 9892
imp 9893 89
+ 827 7266
= 555 9895
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
imp 9894 9900
imp 9901 89
imp 9890 9902
imp 9878 9903
* 2438 555
s 9905
= 2437 9906
imp 9907 89
all 9908
imp 9909 89
* 1 9906
+ 9911 2435
= 726 9912
imp 9913 89
all 9914
imp 9915 89
imp 9916 89
imp 9910 9917
imp 9918 89
imp 735 9919
imp 2888 9920
all 9921
spec 9922 5 3448
spec 9904 1 9923
mp 2788 9924 3448
all 9863
= 190 4652
imp 9927 89
all 9928
imp 9929 89
imp 9930 2485
all 9931
all 9932
= 701 2857
imp 9934 89
all 9935
imp 9936 89
imp 660 9890
imp 9937 9938
imp 9933 9939
= 190 2757
imp 9941 89
all 9942
imp 9943 89
* 189 908
s 9945
= 7 9946
imp 9947 89
all 9948
imp 9949 89
* 1 9946
+ 9951 5
= 2357 9952
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
imp 9950 9957
imp 9958 89
imp 9959 735
imp 9944 9960
all 9961
all 9962
imp 878 735
imp 9719 9964
imp 9963 9965
all 9966
* 189 2357
s 9968
= 7 9969
imp 9970 89
all 9971
imp 9972 89
* 1 9969
+ 9974 5
= 2285 9975
imp 9976 89
all 9977
imp 9978 89
imp 9979 89
imp 9973 9980
imp 9981 89
imp 9982 2484
imp 547 9983
all 9984
all 9985
imp 564 2484
imp 1910 9987
imp 9986 9988
all 9989
all 9990
* 189 2285
s 9992
= 7 9993
imp 9994 89
all 9995
imp 9996 89
* 1 9993
+ 9998 5
= 2292 9999
imp 10000 89
all 10001
imp 10002 89
imp 10003 89
imp 9997 10004
imp 10005 89
= 2357 557
imp 10007 89
all 10008
imp 10009 89
imp 10010 89
imp 554 10011
imp 10012 89
imp 10006 10013
imp 547 10014
all 10015
all 10016
= 726 679
imp 10018 89
all 10019
imp 10020 89
imp 10021 89
imp 677 10022
imp 10023 89
imp 10024 9959
imp 1910 10025
imp 10017 10026
all 10027
all 10028
all 10029
* 189 2292
s 10031
= 7 10032
imp 10033 89
all 10034
imp 10035 89
* 1 10032
+ 10037 5
= 2720 10038
imp 10039 89
all 10040
imp 10041 89
imp 10042 89
imp 10036 10043
imp 10044 89
imp 10045 564
imp 547 10046
all 10047
all 10048
imp 2495 9982
imp 1910 10050
imp 10049 10051
all 10052
all 10053
all 10054
all 10055
= 2749 2477
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
imp 2475 10061
imp 10062 89
imp 10063 564
imp 547 10064
all 10065
all 10066
= 2292 557
imp 10068 89
all 10069
imp 10070 89
imp 10071 89
imp 554 10072
imp 10073 89
imp 2495 10074
imp 1910 10075
imp 10067 10076
all 10077
all 10078
all 10079
all 10080
all 10081
spec 2504 400 3448
spec 10082 148 10083
spec 10056 133 10084
spec 10030 17 10085
spec 9991 2697 10086
spec 9967 5 10087
spec 9940 1 10088
mp 9926 10089 3448
mp 8563 10090 3448
mp 361 10091 3448
mp 878 9925 10092
mp 9834 9874 10093
intro 10094
= 25 726
imp 10096 89
all 10097
imp 10098 89
imp 1260 9125
imp 142 10100
spec 231 5 3448
spec 10101 555 10102
= 701 6
imp 10104 89
all 10105
imp 10106 89
imp 10107 142
spec 288 5 3448
spec 10108 555 10109
mp 8563 10110 3448
mp 10099 10103 10111
mp 9819 10112 3448
mp 2788 10095 10113
mp 2453 3448 10114
intro 10115
* 6 17
s 10117
+ 10118 1
s 6
* 10120 148
s 10121
= 10119 10122
imp 10123 89
all 10124
imp 10125 89
* 1 10122
+ 10127 10117
= 400 10128
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
imp 10126 10133
imp 10134 89
subst 986 5 555 3448 5205
+ 2859 1
s 2857
* 10138 148
s 10139
= 10137 10140
imp 10141 89
all 10142
imp 10143 89
* 1 10140
+ 10145 2858
= 400 10146
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
imp 10144 10151
imp 10152 89
* 2892 133
s 10154
= 7 10155
imp 10156 89
all 10157
imp 10158 89
* 1 10155
+ 10160 5
= 148 10161
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
imp 10159 10166
imp 10167 89
= 2698 10155
imp 10169 89
all 10170
imp 10171 89
+ 10160 555
= 148 10173
imp 10174 89
all 10175
imp 10176 89
imp 10177 89
imp 10172 10178
imp 10179 89
* 2857 148
s 10181
= 4486 10182
imp 10183 89
all 10184
imp 10185 89
* 1 10182
+ 10187 726
= 400 10188
imp 10189 89
all 10190
imp 10191 89
imp 10192 89
imp 10186 10193
imp 10194 89
= 7 10182
imp 10196 89
all 10197
imp 10198 89
+ 10187 5
= 400 10200
imp 10201 89
all 10202
imp 10203 89
imp 10204 89
imp 10199 10205
imp 10206 89
imp 10207 8172
imp 10195 10208
* 3075 400
s 10210
= 190 10211
imp 10212 89
all 10213
imp 10214 89
* 1 10211
+ 10216 17
= 548 10217
imp 10218 89
all 10219
imp 10220 89
imp 10221 89
imp 10215 10222
imp 10223 89
= 7 10211
imp 10225 89
all 10226
imp 10227 89
+ 10216 5
= 548 10229
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
imp 10228 10234
imp 10235 89
imp 10236 125
imp 10224 10237
all 10238
imp 9890 125
imp 819 10240
all 10241
all 10242
= 726 498
imp 10244 89
all 10245
imp 10246 89
imp 10247 89
imp 496 10248
imp 10249 89
= 726 653
imp 10251 89
all 10252
imp 10253 89
imp 10254 89
imp 652 10255
imp 10256 89
imp 10257 125
imp 10250 10258
all 10259
all 10260
all 10261
spec 666 133 3448
spec 10262 17 10263
spec 10243 555 10264
spec 10239 548 10265
spec 10209 1 10266
* 2892 400
s 10268
= 2698 10269
imp 10270 89
all 10271
imp 10272 89
* 1 10269
+ 10274 555
= 548 10275
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
imp 10273 10280
imp 10281 89
= 4486 2892
imp 10283 89
all 10284
imp 10285 89
= 4581 2857
imp 10287 89
all 10288
imp 10289 89
* 2857 548
s 10291
= 7 10292
imp 10293 89
all 10294
imp 10295 89
* 1 10292
+ 10297 5
= 555 10298
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
imp 10296 10303
imp 10304 89
imp 10305 10207
imp 10290 10306
spec 9863 555 3448
spec 10307 548 10308
spec 107 2697 3448
mp 10286 10309 10310
mp 10282 10311 3448
mp 10180 10267 10312
= 190 461
imp 10314 89
all 10315
imp 10316 89
* 1 461
+ 10318 17
= 400 10319
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
imp 10317 10324
imp 10325 89
subst 10326 5 555 3448 3448
mp 10168 10313 10327
subst 10153 548 1 10328 3448
subst 10135 555 5 10136 10329
mp 2453 3448 10330
intro 10331
mp 9819 10116 10332
intro 10333
dne 10334
intro 10335
intro 10336
gen 10337
gen 10338
mp 8566 3448 10339
mp 9624 10340 3448
intro 10341
mp 9627 9817 10342
intro 10343
mp 9630 9789 10344
intro 10345
mp 9787 9788 10346
intro 10347
intro 10348
mp 9640 3448 3448
intro 10350
intro 10351
mp 9642 3448 10352
intro 10353
dne 10354
mp 9640 10349 10355
intro 10356
mp 9624 3448 3448
intro 10358
intro 10359
mp 9642 3448 10360
intro 10361
dne 10362
mp 9624 10357 10363
intro 10364
mp 9643 10365 3448
mp 9753 3448 10366
intro 10367
gen 10368
mp 9645 3448 10369
intro 10370
dne 10371
mp 9715 3448 10372
intro 10373
gen 10374
mp 9648 9688 10375
intro 10376
dne 10377
intro 10378
mp 715 3448 3448
intro 10380
intro 10381
mp 2510 3448 10382
intro 10383
dne 10384
mp 715 10379 10385
intro 10386
mp 2508 3448 3448
intro 10388
intro 10389
mp 2510 3448 10390
intro 10391
dne 10392
mp 2508 10387 10393
intro 10394
mp 2511 3448 3448
intro 10396
intro 10397
mp 2513 3448 10398
intro 10399
dne 10400
mp 2511 10395 10401
intro 10402
mp 2513 3448 9372
intro 10404
dne 10405
mp 2430 10403 10406
intro 10407
mp 2514 10408 3448
mp 9636 3448 10409
intro 10410
gen 10411
mp 2516 3448 10412
intro 10413
dne 10414
mp 9609 3448 10415
intro 10416
gen 10417
mp 2519 3448 10418
intro 10419
dne 10420
intro 10421
gen 10422
gen 10423
mp 2562 9582 10424
intro 10425
= 7 1531
imp 10427 89
all 10428
imp 10429 89
+ 1536 5
= 726 10431
imp 10432 89
all 10433
imp 10434 89
imp 10435 89
imp 10430 10436
imp 10437 89
imp 10438 89
all 10439
imp 2484 89
all 10441
imp 10442 89
= 2357 354
imp 10444 89
all 10445
imp 10446 89
imp 10447 89
imp 343 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
all 10453
spec 371 548 3448
spec 10454 400 10455
spec 10443 5 10456
* 597 726
s 10458
= 7 10459
imp 10460 89
all 10461
imp 10462 89
* 1 10459
+ 10464 5
= 908 10465
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
imp 10463 10470
imp 10471 89
* 597 548
s 10473
= 190 10474
imp 10475 89
all 10476
imp 10477 89
* 1 10474
+ 10479 17
= 555 10480
imp 10481 89
all 10482
imp 10483 89
imp 10484 89
imp 10478 10485
imp 10486 89
= 7 10474
imp 10488 89
all 10489
imp 10490 89
+ 10479 5
= 555 10492
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
imp 10491 10497
imp 10498 89
imp 10499 125
imp 10487 10500
* 599 555
s 10502
= 190 10503
imp 10504 89
all 10505
imp 10506 89
* 1 10503
+ 10508 17
= 726 10509
imp 10510 89
all 10511
imp 10512 89
imp 10513 89
imp 10507 10514
imp 10515 89
= 7 10503
imp 10517 89
all 10518
imp 10519 89
+ 10508 5
= 726 10521
imp 10522 89
all 10523
imp 10524 89
imp 10525 89
imp 10520 10526
imp 10527 89
imp 10528 125
imp 10516 10529
all 10530
= 7 903
imp 10532 89
all 10533
imp 10534 89
+ 909 5
= 908 10536
imp 10537 89
all 10538
imp 10539 89
imp 10540 89
imp 10535 10541
imp 10542 89
imp 10543 125
imp 917 10544
all 10545
all 10546
= 2357 498
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
imp 496 10552
imp 10553 89
= 2357 653
imp 10555 89
all 10556
imp 10557 89
imp 10558 89
imp 652 10559
imp 10560 89
imp 10561 125
imp 10554 10562
all 10563
all 10564
all 10565
spec 666 400 3448
spec 10566 148 10567
spec 10547 17 10568
spec 10531 1 10569
spec 10501 5 10570
imp 10472 10499
imp 3030 10572
imp 719 9960
all 10574
spec 10575 17 3448
spec 10573 1 10576
mp 5915 10577 3448
mp 10438 10578 3448
mp 9079 10571 10579
mp 9259 10580 3448
subst 10472 1 5 10581 3448
mp 1544 3448 10582
intro 10583
gen 10584
mp 10440 10457 10585
intro 10586
dne 10587
intro 10588
intro 10589
intro 10590
gen 10591
gen 10592
gen 10593
gen 10594
gen 10595
gen 10596
gen 10597
mp 2505 10426 10598
intro 10599
= 51 2423
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
imp 2421 10605
imp 10606 89
= 51 354
imp 10608 89
all 10609
imp 10610 89
imp 10611 89
imp 343 10612
imp 10613 89
= 51 2446
imp 10615 89
all 10616
imp 10617 89
imp 10618 89
imp 2444 10619
imp 10620 89
imp 10614 10621
imp 2434 10622
all 10623
all 10624
imp 10607 89
imp 10625 10626
imp 10627 89
imp 10628 89
imp 10607 10629
imp 10630 89
imp 10631 89
all 10632
imp 10633 89
spec 2467 51 3448
s 1601
= 754 10636
imp 10637 89
all 10638
imp 10639 89
* 1 10636
+ 10641 51
= 51 10642
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
imp 10640 10647
imp 10648 89
* 189 51
s 10650
= 7 10651
imp 10652 89
all 10653
imp 10654 89
* 1 10651
+ 10656 5
= 51 10657
imp 10658 89
all 10659
imp 10660 89
imp 10661 89
imp 10655 10662
imp 10663 89
* 2438 51
s 10665
= 2437 10666
imp 10667 89
all 10668
imp 10669 89
* 1 10666
+ 10671 2435
= 51 10672
imp 10673 89
all 10674
imp 10675 89
imp 10676 89
imp 10670 10677
imp 10678 89
imp 10664 10679
imp 2434 10680
all 10681
all 10682
imp 10649 89
imp 10683 10684
imp 10685 89
imp 10686 89
imp 10649 10687
imp 10688 89
spec 10632 51 3448
+ 753 0
= 10691 10636
spec 10638 0 3448
= 10691 1
+ 51 51
= 1 10636
= 10636 1
= 1 10695
= 10695 1
+ 51 0
s 10700
= 10701 214
add0 51
law 10703
refl 10701
law 10705
subst 10702 10700 51 10704 10706
addS 51 0
law 10708
subst 10699 10701 753 10707 10709
refl 10695
law 10711
subst 10698 10695 753 10710 10712
= 10636 214
spec 56 51 3448
refl 10636
law 10716
subst 10714 1601 51 10715 10717
subst 10697 753 10695 10713 10718
subst 10696 10636 10695 10719 10717
+ 10695 0
add0 10695
law 10722
+ 1 0
= 10691 10724
refl 10691
law 10726
subst 10725 753 10695 10713 10727
subst 10694 10721 10695 10723 10728
subst 10694 10695 10636 10720 10729
mp 10692 10693 10730
intro 10731
mp 10640 3448 10732
* 0 10636
+ 10734 51
= 51 10735
spec 10644 0 3448
= 1 10735
= 10735 1
+ 0 51
spec 3 51 3448
+ 1 51
= 10735 10742
= 10734 1
* 0 10695
spec 49 10695 3448
= 10734 48
refl 10734
law 10748
subst 10747 10636 10695 10719 10749
subst 10744 10745 0 10746 10750
refl 10735
law 10752
subst 10743 10734 0 10751 10753
subst 10739 10740 51 10741 10754
subst 10738 10735 51 10755 10753
mp 10736 10737 10756
intro 10757
mp 10646 10733 10758
intro 10759
mp 10649 3448 10760
= 190 17
imp 10762 89
all 10763
imp 10764 89
spec 202 5 3448
= 701 0
imp 10767 89
all 10768
imp 10769 89
imp 112 9125
imp 10770 10771
spec 9138 0 9139
spec 10772 5 10773
mp 2434 10774 3448
mp 5270 10775 5272
mp 10765 10766 10776
intro 10777
dne 10778
intro 10779
intro 10780
gen 10781
gen 10782
mp 10683 3448 10783
mp 10649 10784 10760
intro 10785
mp 10686 10761 10786
intro 10787
mp 10689 10690 10788
intro 10789
mp 10634 10635 10790
intro 10791
mp 2469 10600 10792
intro 10793
imp 304 533
imp 978 10795
all 10796
imp 10797 452
imp 2187 10798
imp 265 10799
imp 415 10800
all 10801
all 10802
= 7 6
imp 10804 89
all 10805
imp 10806 89
= 7 189
imp 10808 89
all 10809
imp 10810 89
imp 10811 10800
imp 304 404
imp 978 10813
all 10814
imp 10815 533
imp 2187 10816
imp 265 10817
imp 415 10818
all 10819
spec 10820 214 3448
spec 10812 1 10821
spec 107 214 3448
mp 10807 10822 10823
gen 10824
intro 10825
all 10812
imp 10802 10827
all 10828
= 7 0
imp 10830 89
all 10831
imp 10832 89
imp 10833 2413
all 10834
ind 10802
spec 202 1 3448
imp 112 207
imp 2434 10838
imp 129 9125
imp 3393 10840
all 10841
spec 146 214 3448
spec 10842 0 10843
spec 10839 1 10844
mp 10833 10845 3448
spec 112 1 3448
mp 112 10846 10847
mp 201 10837 10848
intro 10849
dne 10850
intro 10851
gen 10852
mp 10835 10836 10853
spec 1821 1 3448
mp 764 10855 3448
imp 304 1364
imp 978 10857
all 10858
imp 304 3630
imp 978 10860
all 10861
imp 10862 1364
imp 2187 10863
imp 265 10864
imp 1215 10865
spec 10866 1 3448
= 7 384
imp 10868 89
all 10869
imp 10870 89
+ 9023 1
= 10872 169
imp 10873 89
all 10874
imp 10875 89
imp 129 10876
imp 261 10877
imp 1449 10878
= 10872 1151
imp 10880 89
all 10881
imp 10882 89
imp 129 10883
imp 261 10884
imp 5919 10885
all 10886
all 10879
all 10888
spec 1691 51 3448
spec 10889 5 10890
spec 10887 1 10891
spec 10879 1 10892
mp 985 3448 3448
intro 10894
intro 10895
mp 991 3448 10896
intro 10897
dne 10898
mp 985 10893 10899
spec 4422 1 4423
mp 112 10901 10847
mp 529 4428 3448
mp 4427 10903 4460
intro 10904
= 69 1
* 5 0
mul0 5
law 10908
= 69 70
refl 59
law 10911
subst 10910 1 0 3448 10912
subst 10906 10907 0 10909 10913
= 1 69
subst 10915 59 17 3448 10912
subst 4463 59 0 10914 10916
mp 1031 10905 10917
intro 10918
subst 212 0 1 3448 5105
mp 212 10919 10920
intro 10921
mp 4257 10902 10922
mp 265 10900 10923
spec 107 1 3448
mp 107 10924 10925
subst 10871 55 1 7810 10926
subst 207 59 17 3448 10927
mp 459 10867 10928
mp 265 10929 10923
= 2161 148
imp 10931 89
all 10932
imp 10933 89
spec 3271 1 3448
mp 978 10935 3448
= 5305 133
imp 10937 89
all 10938
imp 10939 89
imp 856 5313
imp 10940 10941
spec 5328 5 5330
spec 10942 133 10943
mp 2184 10944 3448
= 5535 69
= 70 384
imp 10947 89
spec 10948 17 3448
subst 5293 69 5535 5619 5290
mp 10946 10949 10950
intro 10951
subst 856 69 133 3448 10952
mp 5771 10945 10953
mp 10934 10936 10954
intro 10955
intro 10956
gen 10957
mp 2187 10930 10958
imp 404 3630
imp 978 10960
spec 10961 1 3448
mp 978 10962 3448
imp 856 852
imp 2035 10964
spec 859 5 5774
spec 10965 133 10966
mp 304 10967 3448
mp 5771 10968 10953
mp 533 10963 10969
intro 10970
intro 10971
gen 10972
mp 10859 10959 10973
= 1153 548
imp 10975 89
all 10976
imp 10977 89
imp 856 89
= 5317 148
imp 10980 89
all 10981
imp 10982 89
spec 3271 17 3448
mp 1455 10984 3448
* 148 148
* 10986 1
= 10987 400
imp 10988 89
all 10989
imp 10990 89
spec 10989 1 3448
* 10986 5
= 10993 1
* 148 1151
= 10995 1
= 10995 1153
refl 5701
law 10998
subst 10997 274 17 3448 10999
subst 10996 384 148 3448 11000
= 1 10995
* 133 5584
* 148 5812
= 11004 1
* 5584 133
spec 5815 133 5816
* 274 133
* 1151 148
= 11009 5339
refl 11008
law 11011
subst 11010 274 5584 5821 11012
= 1 11009
spec 5595 133 5831
subst 11014 11008 11003 11015 11012
subst 11005 11008 11006 11013 11016
subst 11005 11006 5554 11007 11017
subst 10997 274 5584 5821 10999
subst 10996 11003 5554 11018 11019
subst 11002 5701 5554 11020 10999
* 148 1153
= 10987 11022
spec 5829 133 5830
spec 11023 1 11024
subst 10994 5701 11003 11019 11025
subst 10994 11003 5554 11018 11026
subst 10994 5554 5701 11021 11027
subst 10994 5701 148 11001 11028
mp 10980 10992 11029
intro 11030
mp 10991 3448 11031
intro 11032
gen 11033
mp 277 3448 11034
intro 11035
dne 11036
mp 10983 10985 11037
intro 11038
= 274 5535
imp 11040 89
all 11041
imp 11042 89
imp 10979 278
imp 11043 11044
imp 11044 11043
imp 11046 89
imp 11045 11047
= 1153 69
imp 11049 89
all 11050
imp 11051 89
imp 7030 89
imp 11053 3252
imp 11052 11054
imp 11054 11052
imp 11056 89
imp 11055 11057
imp 11058 89
imp 5925 11059
imp 7034 89
imp 11061 3134
imp 7934 11062
imp 11062 7934
imp 11064 89
imp 11063 11065
imp 11066 89
imp 3026 11067
all 11068
spec 1465 17 3448
spec 11069 1 11070
spec 11060 5 11071
mp 1455 11072 3448
mp 11045 3448 3448
intro 11074
intro 11075
mp 11048 11073 11076
intro 11077
dne 11078
subst 10915 59 400 3448 10912
subst 8260 59 64 4477 11080
spec 10961 17 3448
mp 1455 11082 3448
mp 1360 11083 3448
subst 3252 400 64 11081 11084
mp 11043 11079 11085
mp 10979 11086 3448
mp 278 11039 11087
intro 11088
dne 11089
mp 856 3448 11090
intro 11091
mp 856 3448 3448
intro 11093
mp 10979 11092 11094
intro 11095
dne 11096
= 1120 555
imp 11098 89
all 11099
imp 11100 89
spec 11099 1 3448
= 5859 1
subst 5860 274 5 3448 5862
subst 11103 69 548 3448 11104
= 1 5859
subst 11103 5843 5661 5858 5863
subst 11106 5607 5661 11107 5862
subst 5794 5661 5607 11108 5875
subst 5794 5607 548 11105 11109
subst 5792 1338 548 11110 5882
mp 10975 11102 11111
intro 11112
mp 11101 3448 11113
intro 11114
gen 11115
mp 855 11097 11116
intro 11117
dne 11118
mp 10978 3448 11119
intro 11120
gen 11121
mp 403 10974 11122
intro 11123
dne 11124
mp 1356 3448 11125
intro 11126
gen 11127
mp 303 3448 11128
intro 11129
dne 11130
intro 11131
mp 304 3448 3448
intro 11133
intro 11134
mp 1816 3448 11135
intro 11136
dne 11137
mp 304 11132 11138
intro 11139
mp 978 3448 3448
intro 11141
intro 11142
mp 1816 3448 11143
intro 11144
dne 11145
mp 978 11140 11146
intro 11147
mp 1817 11148 3448
mp 5771 3448 11149
intro 11150
gen 11151
mp 1819 10856 11152
intro 11153
dne 11154
mp 452 3448 11155
intro 11156
subst 776 1 51 3448 5151
spec 97 17 3448
subst 533 51 1 11158 11159
mp 452 3448 11160
intro 11161
mp 764 11157 11162
intro 11163
dne 11164
intro 11165
intro 11166
intro 11167
intro 11168
imp 10859 404
imp 2187 11170
imp 265 11171
imp 1215 11172
spec 11173 1 3448
imp 142 207
imp 1910 11175
spec 10842 5 10843
spec 11176 17 11177
mp 415 11178 3448
spec 10108 17 10109
mp 622 11180 3448
mp 411 11179 11181
mp 459 11174 11182
intro 11183
gen 11184
mp 10820 11169 11185
intro 11186
gen 11187
intro 11188
gen 11189
mp 10829 10854 11190
mp 10803 10826 11191
gen 11192
mp 2415 10794 11193
intro 11194
mp 752 3448 3448
mp 2404 11196 3448
intro 11197
mp 2407 11195 11198
intro 11199
= 3031 400
imp 11201 89
all 11202
imp 11203 89
* 2521 908
s 11205
= 2719 11206
imp 11207 89
all 11208
imp 11209 89
* 1 11206
+ 11211 400
= 2357 11212
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
imp 11210 11217
imp 11218 89
* 2521 555
s 11220
= 7 11221
imp 11222 89
all 11223
imp 11224 89
* 1 11221
+ 11226 5
= 726 11227
imp 11228 89
all 11229
imp 11230 89
imp 11231 89
imp 11225 11232
imp 11233 89
= 148 59
imp 11234 11235
imp 11219 11236
imp 4313 11237
* 2697 2357
s 11239
= 190 11240
imp 11241 89
all 11242
imp 11243 89
* 1 11240
+ 11245 17
= 2285 11246
imp 11247 89
all 11248
imp 11249 89
imp 11250 89
imp 11244 11251
imp 11252 89
* 2697 726
s 11254
= 7 11255
imp 11256 89
all 11257
imp 11258 89
* 1 11255
+ 11260 5
= 908 11261
imp 11262 89
all 11263
imp 11264 89
imp 11265 89
imp 11259 11266
imp 11267 89
= 5 70
imp 11268 11269
imp 11253 11270
imp 4317 11271
all 11272
= 134 726
imp 11274 89
all 11275
imp 11276 89
= 7 2352
imp 11278 89
all 11279
imp 11280 89
+ 2358 5
= 2357 11282
imp 11283 89
all 11284
imp 11285 89
imp 11286 89
imp 11281 11287
imp 11288 89
= 5 274
imp 11289 11290
imp 2301 11291
imp 11277 11292
all 11293
all 11294
= 190 2303
imp 11296 89
all 11297
imp 11298 89
+ 2308 17
= 2292 11300
imp 11301 89
all 11302
imp 11303 89
imp 11304 89
imp 11299 11305
imp 11306 89
imp 2381 11290
imp 11307 11308
imp 2284 11309
all 11310
all 11311
imp 11295 11312
all 11313
= 2 555
imp 11315 89
all 11316
imp 11317 89
* 51 2357
s 11319
= 190 11320
imp 11321 89
all 11322
imp 11323 89
* 1 11320
+ 11325 17
= 2285 11326
imp 11327 89
all 11328
imp 11329 89
imp 11330 89
imp 11324 11331
imp 11332 89
imp 2235 11269
imp 11333 11334
imp 11318 11335
all 11336
all 11337
ind 11295
* 17 51
* 133 51
= 11341 274
= 754 2222
imp 11343 89
all 11344
imp 11345 89
+ 2227 51
= 908 11347
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
imp 11346 11352
imp 11353 89
* 51 908
s 11355
= 190 11356
imp 11357 89
all 11358
imp 11359 89
* 1 11356
+ 11361 17
= 2357 11362
imp 11363 89
all 11364
imp 11365 89
imp 11366 89
imp 11360 11367
imp 11368 89
= 7 11356
imp 11370 89
all 11371
imp 11372 89
+ 11361 5
= 2357 11374
imp 11375 89
all 11376
imp 11377 89
imp 11378 89
imp 11373 11379
imp 11380 89
imp 11381 125
imp 11369 11382
= 7 11320
imp 11384 89
all 11385
imp 11386 89
+ 11325 5
= 2285 11388
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
imp 11387 11393
imp 11394 89
imp 11395 125
imp 11333 11396
all 11397
= 7 2287
imp 11399 89
all 11400
imp 11401 89
+ 2293 5
= 2292 11403
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
imp 11402 11408
imp 11409 89
imp 11410 125
imp 2301 11411
all 11412
all 11413
= 2720 498
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
imp 496 11419
imp 11420 89
= 2720 653
imp 11422 89
all 11423
imp 11424 89
imp 11425 89
imp 652 11426
imp 11427 89
imp 11428 125
imp 11421 11429
all 11430
all 11431
all 11432
spec 666 726 3448
spec 11433 555 11434
spec 11414 0 11435
spec 11398 1 11436
spec 11383 51 11437
mp 2235 11438 3448
mp 11354 11439 3448
subst 776 1 51 11440 5151
refl 11340
law 11442
subst 11342 51 1 11441 11443
= 1 11341
spec 53 17 3448
subst 11445 11340 17 11446 11443
subst 4463 11340 70 11444 11447
= 701 11320
imp 11449 89
all 11450
imp 11451 89
+ 11325 133
= 2285 11453
imp 11454 89
all 11455
imp 11456 89
imp 11457 89
imp 11452 11458
imp 11459 89
* 51 2285
s 11461
= 701 11462
imp 11463 89
all 11464
imp 11465 89
* 1 11462
+ 11467 133
= 2292 11468
imp 11469 89
all 11470
imp 11471 89
imp 11472 89
imp 11466 11473
imp 11474 89
= 7 11462
imp 11476 89
all 11477
imp 11478 89
+ 11467 5
= 2292 11480
imp 11481 89
all 11482
imp 11483 89
imp 11484 89
imp 11479 11485
imp 11486 89
imp 11487 1259
imp 11475 11488
* 51 2292
s 11490
= 190 11491
imp 11492 89
all 11493
imp 11494 89
* 1 11491
+ 11496 17
= 2720 11497
imp 11498 89
all 11499
imp 11500 89
imp 11501 89
imp 11495 11502
imp 11503 89
= 7 11491
imp 11505 89
all 11506
imp 11507 89
+ 11496 5
= 2720 11509
imp 11510 89
all 11511
imp 11512 89
imp 11513 89
imp 11508 11514
imp 11515 89
imp 11516 125
imp 11504 11517
all 11518
* 319 2720
s 11520
= 190 11521
imp 11522 89
all 11523
imp 11524 89
* 1 11521
+ 11526 17
= 2749 11527
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
imp 11525 11532
imp 11533 89
= 7 11521
imp 11535 89
all 11536
imp 11537 89
+ 11526 5
= 2749 11539
imp 11540 89
all 11541
imp 11542 89
imp 11543 89
imp 11538 11544
imp 11545 89
imp 11546 125
imp 11534 11547
all 11548
all 11549
= 2711 498
imp 11551 89
all 11552
imp 11553 89
imp 11554 89
imp 496 11555
imp 11556 89
= 2711 653
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
imp 652 11562
imp 11563 89
imp 11564 125
imp 11557 11565
all 11566
all 11567
all 11568
spec 666 2357 3448
spec 11569 908 11570
spec 11550 0 11571
spec 11519 5 11572
spec 11489 17 11573
mp 11333 11574 3448
mp 11460 11575 3448
subst 1259 17 70 11448 11576
intro 11577
intro 11578
intro 11579
gen 11580
gen 11581
mp 11338 11339 11582
* 597 2292
s 11584
= 7 11585
imp 11586 89
all 11587
imp 11588 89
* 1 11585
+ 11590 5
= 2720 11591
imp 11592 89
all 11593
imp 11594 89
imp 11595 89
imp 11589 11596
imp 11597 89
imp 11598 89
all 11599
* 189 2720
s 11601
= 7 11602
imp 11603 89
all 11604
imp 11605 89
* 1 11602
+ 11607 5
= 2749 11608
imp 11609 89
all 11610
imp 11611 89
imp 11612 89
imp 11606 11613
imp 11614 89
imp 11615 89
all 11616
imp 11617 89
= 2711 354
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
imp 343 11623
imp 11624 89
imp 11625 89
all 11626
imp 11627 89
all 11628
spec 371 2285 3448
spec 11629 2357 11630
spec 11618 17 11631
= 17 1151
* 599 2285
s 11634
= 7 11635
imp 11636 89
all 11637
imp 11638 89
* 1 11635
+ 11640 5
= 2292 11641
imp 11642 89
all 11643
imp 11644 89
imp 11645 89
imp 11639 11646
imp 11647 89
imp 11648 89
all 11649
imp 10045 89
all 11651
imp 11652 89
= 2749 354
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
imp 343 11658
imp 11659 89
imp 11660 89
all 11661
imp 11662 89
all 11663
spec 371 2357 3448
spec 11664 908 11665
spec 11653 133 11666
= 133 6208
= 754 7472
imp 11669 89
all 11670
imp 11671 89
= 59 7507
imp 11673 89
all 11674
imp 11675 89
= 1 7472
imp 764 11677
imp 11676 11678
all 11679
imp 11680 89
imp 11672 11681
imp 11682 89
imp 11683 89
= 1976 1978
* 1 2324
= 17 11686
imp 11683 11687
imp 11684 1259
imp 11689 89
imp 11688 11690
* 5165 2285
s 11692
= 701 11693
imp 11694 89
all 11695
imp 11696 89
* 1 11693
+ 11698 133
= 2292 11699
imp 11700 89
all 11701
imp 11702 89
imp 11703 89
imp 11697 11704
imp 11705 89
= 2719 2357
imp 11707 89
all 11708
imp 11709 89
= 4549 2285
imp 11711 89
all 11712
imp 11713 89
* 2521 2292
s 11715
= 190 11716
imp 11717 89
all 11718
imp 11719 89
* 1 11716
+ 11721 17
= 2720 11722
imp 11723 89
all 11724
imp 11725 89
imp 11726 89
imp 11720 11727
imp 11728 89
* 8567 2292
s 11730
= 7 11731
imp 11732 89
all 11733
imp 11734 89
* 1 11731
+ 11736 5
= 2720 11737
imp 11738 89
all 11739
imp 11740 89
imp 11741 89
imp 11735 11742
imp 11743 89
= 754 7507
imp 11745 89
all 11746
imp 11747 89
= 59 7543
imp 11749 89
all 11750
imp 11751 89
= 1 7507
imp 764 11753
imp 11752 11754
all 11755
imp 11756 89
imp 11748 11757
imp 11758 89
* 5 7472
= 1 11760
imp 11759 11761
imp 11759 89
imp 11763 776
imp 11764 89
imp 11762 11765
imp 11766 89
imp 11744 11767
imp 11729 11768
imp 11714 11769
= 2698 2292
imp 11771 89
all 11772
imp 11773 89
* 2697 2720
s 11775
= 190 11776
imp 11777 89
all 11778
imp 11779 89
* 1 11776
+ 11781 17
= 2749 11782
imp 11783 89
all 11784
imp 11785 89
imp 11786 89
imp 11780 11787
imp 11788 89
* 8643 2720
s 11790
= 7 11791
imp 11792 89
all 11793
imp 11794 89
* 1 11791
+ 11796 5
= 2749 11797
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
imp 11795 11802
imp 11803 89
= 754 7543
imp 11805 89
all 11806
imp 11807 89
s 7579
= 59 11809
imp 11810 89
all 11811
imp 11812 89
= 1 7543
imp 764 11814
imp 11813 11815
all 11816
imp 11817 89
imp 11808 11818
imp 11819 89
* 5 7507
= 1 11821
imp 11820 11822
imp 11820 89
imp 11824 776
imp 11825 89
imp 11823 11826
imp 11827 89
imp 11804 11828
imp 11789 11829
imp 11774 11830
all 11831
= 701 2720
imp 11833 89
all 11834
imp 11835 89
* 319 2749
s 11837
= 190 11838
imp 11839 89
all 11840
imp 11841 89
* 1 11838
+ 11843 17
= 2711 11844
imp 11845 89
all 11846
imp 11847 89
imp 11848 89
imp 11842 11849
imp 11850 89
* 820 2749
s 11852
= 7 11853
imp 11854 89
all 11855
imp 11856 89
* 1 11853
+ 11858 5
= 2711 11859
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
imp 11857 11864
imp 11865 89
s 3512
= 754 11867
imp 11868 89
all 11869
imp 11870 89
+ 2285 148
s 11872
= 59 11873
imp 11874 89
all 11875
imp 11876 89
= 1 11867
imp 764 11878
imp 11877 11879
all 11880
imp 11881 89
imp 11871 11882
imp 11883 89
* 5 5405
= 1 11885
imp 11884 11886
imp 11884 89
imp 11888 776
imp 11889 89
imp 11887 11890
imp 11891 89
imp 11866 11892
imp 11851 11893
imp 11836 11894
all 11895
all 11896
spec 11897 148 3448
spec 11832 1 11898
spec 11770 17 11899
mp 11710 11900 3448
mp 11648 11901 3448
mp 11706 11902 3448
mp 11689 3448 3448
intro 11904
intro 11905
mp 11691 11903 11906
intro 11907
dne 11908
mp 11684 11909 3448
subst 1032 17 1 11910 4459
refl 1120
law 11912
subst 11685 1 17 11911 11913
* 599 2720
s 11915
= 190 11916
imp 11917 89
all 11918
imp 11919 89
* 1 11916
+ 11921 17
= 2749 11922
imp 11923 89
all 11924
imp 11925 89
imp 11926 89
imp 11920 11927
imp 11928 89
= 3031 2357
imp 11930 89
all 11931
imp 11932 89
* 2521 2749
s 11934
= 701 11935
imp 11936 89
all 11937
imp 11938 89
* 1 11935
+ 11940 133
= 2711 11941
imp 11942 89
all 11943
imp 11944 89
imp 11945 89
imp 11939 11946
imp 11947 89
= 7 11716
imp 11949 89
all 11950
imp 11951 89
+ 11721 5
= 2720 11953
imp 11954 89
all 11955
imp 11956 89
imp 11957 89
imp 11952 11958
imp 11959 89
= 17 1978
imp 11960 11961
imp 11948 11962
imp 6903 11963
= 3507 2292
imp 11965 89
all 11966
imp 11967 89
* 2697 2711
s 11969
= 190 11970
imp 11971 89
all 11972
imp 11973 89
* 1 11970
+ 11975 17
= 3667 11976
imp 11977 89
all 11978
imp 11979 89
imp 11980 89
imp 11974 11981
imp 11982 89
= 7 11776
imp 11984 89
all 11985
imp 11986 89
+ 11781 5
= 2749 11988
imp 11989 89
all 11990
imp 11991 89
imp 11992 89
imp 11987 11993
imp 11994 89
= 5 3926
imp 11995 11996
imp 11983 11997
imp 11968 11998
all 11999
spec 12000 5 3448
spec 11964 1 12001
= 3031 599
imp 12003 89
all 12004
imp 12005 89
= 2704 2521
imp 12007 89
all 12008
imp 12009 89
imp 5390 8803
imp 12010 12011
imp 129 4321
imp 6085 12013
all 12014
spec 146 148 3448
spec 12015 597 12016
spec 12012 908 12017
spec 123 148 3448
mp 12006 12018 12019
mp 11710 12020 3448
mp 11933 12002 12021
mp 11929 12022 3448
mp 11648 12023 3448
subst 1259 1120 6208 11914 12024
* 5 2324
= 133 12026
imp 11683 12027
imp 11684 1258
imp 12029 89
imp 12028 12030
* 5165 2720
s 12032
= 598 12033
imp 12034 89
all 12035
imp 12036 89
* 1 12033
+ 12038 148
= 2749 12039
imp 12040 89
all 12041
imp 12042 89
imp 12043 89
imp 12037 12044
imp 12045 89
* 8567 2749
s 12047
= 7 12048
imp 12049 89
all 12050
imp 12051 89
* 1 12048
+ 12053 5
= 2711 12054
imp 12055 89
all 12056
imp 12057 89
imp 12058 89
imp 12052 12059
imp 12060 89
* 17 7472
= 1 12062
imp 11759 12063
imp 11763 986
imp 12065 89
imp 12064 12066
imp 12067 89
imp 12061 12068
imp 11948 12069
imp 11714 12070
* 8643 2711
s 12072
= 7 12073
imp 12074 89
all 12075
imp 12076 89
* 1 12073
+ 12078 5
= 3667 12079
imp 12080 89
all 12081
imp 12082 89
imp 12083 89
imp 12077 12084
imp 12085 89
imp 12086 11828
imp 11983 12087
imp 11774 12088
all 12089
* 319 3667
s 12091
= 190 12092
imp 12093 89
all 12094
imp 12095 89
* 1 12092
+ 12097 17
= 3830 12098
imp 12099 89
all 12100
imp 12101 89
imp 12102 89
imp 12096 12103
imp 12104 89
* 820 3667
s 12106
= 7 12107
imp 12108 89
all 12109
imp 12110 89
* 1 12107
+ 12112 5
= 3830 12113
imp 12114 89
all 12115
imp 12116 89
imp 12117 89
imp 12111 12118
imp 12119 89
imp 12120 11892
imp 12105 12121
imp 11836 12122
all 12123
all 12124
spec 12125 148 3448
spec 12090 5 12126
spec 12071 133 12127
mp 11710 12128 3448
mp 11929 12129 3448
mp 12046 12130 3448
mp 12029 3448 3448
intro 12132
intro 12133
mp 12031 12131 12134
intro 12135
dne 12136
mp 11684 12137 3448
subst 5283 5 6208 12025 12138
mp 11668 3448 12139
intro 12140
= 12062 1
* 1120 2324
* 1976 7472
= 12144 1
* 400 11686
* 548 11760
= 12147 1978
mp 11688 3448 3448
intro 12149
intro 12150
mp 11691 11903 12151
intro 12152
dne 12153
mp 11683 12154 3448
subst 1032 17 11686 12155 4459
refl 12146
law 12157
subst 12148 11686 17 12156 12158
* 148 400
* 1 12160
* 400 548
* 1 12162
+ 7780 12163
+ 12161 12164
= 1 12147
= 12147 1
* 1 548
+ 5339 12168
+ 1 12169
* 400 12170
* 5 400
* 5 555
+ 12172 12173
+ 5 12174
* 548 12175
= 12176 1
+ 12161 12163
+ 7780 12178
* 5 548
* 5 12162
+ 12181 1
+ 12180 12182
+ 12180 1
+ 12181 12184
= 12183 12185
* 17 555
+ 12187 8
+ 12187 1
+ 5 12189
= 12188 12190
all 12191
spec 34 7780 3448
spec 12192 12161 12193
spec 12186 12163 12194
* 400 12169
+ 1120 12196
* 548 12174
+ 1976 12198
= 12199 1
+ 7780 12196
+ 12180 12198
= 12202 12184
= 12198 1
* 400 5339
* 400 12168
+ 12205 12206
* 548 12172
* 548 12173
+ 12208 12209
= 12210 1
+ 12161 12206
+ 12181 12209
= 12213 12182
= 12209 1
* 7780 548
* 12180 1
* 5 1978
= 12217 12218
spec 85 400 5549
spec 12219 548 12220
* 1120 548
* 1976 555
* 1 555
= 12223 12224
= 1978 12168
spec 66 400 3448
spec 12226 1 12227
refl 12222
law 12229
subst 12225 1120 7780 12228 12230
= 1 12223
* 1976 1
* 548 59
= 12233 12234
* 555 5
* 12236 1
* 555 59
= 12237 12238
all 12239
spec 86 400 3448
spec 12240 1 12241
spec 12235 548 12242
subst 12232 12222 12206 12243 12230
subst 12215 12222 12216 12231 12244
subst 12215 12216 12163 12221 12245
refl 12212
law 12247
subst 12214 12206 12163 12246 12248
+ 1 12209
= 12210 12250
= 12208 1
* 1 5520
* 5 8097
= 12254 59
spec 12226 148 12227
refl 12253
law 12257
subst 12255 5520 12160 12256 12258
* 7780 148
spec 12219 148 12220
* 1120 148
* 1976 400
= 12263 7780
refl 12262
law 12265
subst 12264 1120 7780 12228 12266
= 1 12263
spec 12235 148 12242
subst 12268 12262 12205 12269 12266
subst 12252 12262 12260 12267 12270
subst 12252 12260 12253 12261 12271
subst 12252 12253 12161 12259 12272
refl 12207
law 12274
subst 12251 12205 12161 12273 12275
subst 12211 12212 12178 12249 12276
+ 12172 1
* 548 12278
+ 12208 1978
= 12279 12280
* 555 8
+ 12236 3926
= 12282 12283
all 12284
spec 74 400 3448
spec 12285 5339 12286
spec 12281 12168 12287
subst 12204 12207 12178 12277 12288
refl 12201
law 12290
subst 12203 12196 12178 12289 12291
+ 1 12198
= 12199 12293
refl 12197
law 12295
subst 12294 1120 7780 12228 12296
subst 12200 12201 12179 12292 12297
* 548 8
+ 1976 1978
= 12299 12300
spec 12285 1 12286
spec 12301 12169 12302
subst 12177 12197 12179 12298 12303
subst 12177 12179 12165 12195 12304
= 11760 1
+ 148 548
+ 51 12307
* 1 12308
+ 400 555
+ 51 12310
* 5 12311
= 12312 1
* 1 12307
+ 52 12314
* 5 12310
+ 7896 12316
= 12317 1
+ 1 12314
+ 5 12316
= 12320 8
* 5 3031
+ 12172 59
= 12322 12323
spec 73 148 7906
spec 12324 548 12325
refl 12319
law 12327
subst 12321 12314 12169 12326 12328
+ 1 12316
= 12317 12330
refl 12315
law 12332
subst 12331 52 1 7914 12333
subst 12318 12319 12170 12329 12334
spec 7921 12307 7922
subst 12313 12315 12170 12335 12336
= 11760 59
= 7472 1
+ 12307 51
+ 12310 51
= 12341 1
+ 51 548
+ 148 12343
+ 400 252
+ 51 3031
= 12345 12346
+ 548 8
+ 5 2704
= 12348 12349
all 12350
spec 34 148 3448
spec 12351 51 12352
spec 12347 548 12353
+ 548 51
+ 148 12355
+ 555 51
+ 400 12357
= 12358 3031
+ 1 555
= 3507 12360
spec 15 548 3448
spec 12361 51 12362
refl 12356
law 12364
subst 12359 12355 12343 12363 12365
+ 12310 1
+ 400 3507
= 12367 12368
+ 548 5
+ 12370 1
= 12371 12348
all 12372
spec 23 148 3448
spec 12373 548 12374
spec 12369 51 12375
subst 12342 12356 12344 12366 12376
subst 12342 12344 12308 12354 12377
s 12307
= 1 12341
+ 12307 0
s 12381
+ 12310 0
s 12383
= 12384 214
add0 12307
law 12386
refl 12382
law 12388
subst 12385 12381 12307 12387 12389
addS 12307 0
law 12391
subst 12342 12382 12379 12390 12392
refl 12340
law 12394
subst 12380 12340 12379 12393 12395
= 7472 214
spec 12361 148 12362
refl 2324
law 12399
subst 12397 2323 12307 12398 12400
subst 12339 12379 12340 12396 12401
subst 12339 12340 12308 12378 12402
refl 11686
law 12404
subst 12338 2324 12308 12403 12405
subst 12306 12309 12170 12337 12406
subst 12148 11686 12170 12407 12158
subst 12167 12171 12165 12305 12408
subst 12166 12146 12165 12409 12158
* 7780 12308
* 12180 12311
= 12412 1
* 7780 51
* 7780 12307
+ 12414 12415
* 12180 51
* 12180 12310
+ 12417 12418
= 12419 1
+ 7780 12415
+ 12180 12418
= 12422 12184
= 12418 1
+ 12260 12216
* 12180 400
* 12180 555
+ 12426 12427
= 12428 1
+ 12161 12216
+ 12181 12427
= 12431 12182
refl 12430
law 12433
subst 12432 12216 12163 12221 12434
+ 1 12427
= 12428 12436
= 12426 1
subst 12438 12253 12161 12259 12261
refl 12425
law 12440
subst 12437 12260 12161 12439 12441
subst 12429 12430 12178 12435 12442
* 12180 3031
+ 12426 12217
= 12444 12445
* 12187 8
* 12187 5
* 12187 1
+ 12448 12449
= 12447 12450
all 12451
spec 74 7780 3448
spec 12452 148 12453
spec 12446 548 12454
subst 12424 12425 12178 12443 12455
refl 12421
law 12457
subst 12423 12415 12178 12456 12458
+ 1 12418
= 12419 12460
spec 53 7780 3448
refl 12416
law 12463
subst 12461 12414 7780 12462 12464
subst 12420 12421 12179 12459 12465
* 12180 252
+ 12417 12217
= 12467 12468
spec 12452 51 12453
spec 12469 12307 12470
subst 12413 12416 12179 12466 12471
subst 12413 12179 12165 12195 12472
* 7780 2324
* 12180 7472
= 12475 12217
refl 12474
law 12477
subst 12476 2324 12308 12403 12478
* 1 7472
= 12144 12480
refl 12143
law 12482
subst 12481 1120 7780 12228 12483
subst 12145 12474 12411 12479 12484
subst 12145 12411 12165 12473 12485
subst 12145 12165 12146 12410 12486
subst 12145 12146 6208 12159 12487
= 12062 12480
refl 12026
law 12490
subst 12489 5 1120 12024 12491
subst 12142 12143 6208 12488 12492
mp 12028 3448 3448
intro 12494
intro 12495
mp 12031 12131 12496
intro 12497
dne 12498
mp 11683 12499 3448
subst 5283 12026 6208 12493 12500
mp 11668 3448 12501
intro 12502
mp 11684 12141 12503
intro 12504
dne 12505
mp 11668 3448 12506
intro 12507
gen 12508
mp 11650 11667 12509
intro 12510
dne 12511
mp 11633 3448 12512
intro 12513
gen 12514
mp 11600 11632 12515
intro 12516
dne 12517
intro 12518
intro 12519
intro 12520
gen 12521
gen 12522
intro 12523
gen 12524
mp 11314 11583 12525
spec 11295 148 12526
spec 11273 133 12527
spec 11238 17 12528
spec 107 148 3448
mp 11204 12529 12530
mp 2265 12531 3448
mp 2280 12532 3448
intro 12533
intro 12534
intro 12535
intro 12536
intro 12537
intro 12538
gen 12539
gen 12540
gen 12541
gen 12542
gen 12543
gen 12544
gen 12545
gen 12546
gen 12547
mp 2404 11200 12548
intro 12549
mp 2160 3448 3448
mp 2194 3448 3448
mp 2202 3448 3448
mp 2211 12553 3448
intro 12554
mp 2214 12552 12555
intro 12556
mp 2217 12551 12557
intro 12558
mp 2220 12550 12559
intro 12560
imp 2187 452
imp 399 12562
imp 265 12563
imp 415 12564
all 12565
all 12566
imp 10811 12564
= 8 400
imp 12569 89
all 12570
imp 12571 89
imp 2187 533
imp 12572 12573
imp 265 12574
imp 415 12575
all 12576
spec 12577 214 3448
spec 12568 1 12578
mp 10807 12579 10823
gen 12580
intro 12581
all 12568
imp 12566 12583
all 12584
imp 10833 2207
all 12586
ind 12566
mp 12587 12588 10853
= 8 548
imp 12590 89
all 12591
imp 12592 89
imp 2187 1364
imp 3289 12594
imp 265 12595
imp 1215 12596
spec 12597 1 3448
mp 459 12598 10928
mp 265 12599 10923
= 134 548
imp 12601 89
all 12602
imp 12603 89
imp 671 129
imp 897 12605
spec 146 1 3448
spec 145 17 12607
spec 12606 400 12608
= 25 189
imp 12610 89
all 12611
imp 12612 89
imp 207 129
imp 12613 12614
spec 145 214 12607
spec 12615 17 12616
spec 123 1 3448
mp 123 12617 12618
mp 459 12619 10928
mp 300 12609 12620
mp 12604 12621 3448
mp 12593 12600 12622
mp 2187 12623 10958
= 134 555
imp 12625 89
all 12626
imp 12627 89
imp 3492 3630
imp 978 12629
spec 12630 17 3448
mp 1455 12631 3448
= 149 555
imp 12633 89
all 12634
imp 12635 89
= 134 148
imp 12637 89
all 12638
imp 12639 89
= 149 400
imp 12641 89
all 12642
imp 12643 89
imp 3464 671
imp 12644 12645
imp 129 3464
imp 3035 12647
all 12648
spec 146 17 3448
spec 12649 133 12650
spec 12646 548 12651
imp 1296 89
imp 213 671
imp 3252 12654
spec 951 17 3448
spec 12655 133 12656
mp 1360 12657 3448
mp 12653 12658 5282
mp 12640 12652 12659
mp 12636 12660 3448
mp 12628 12632 12661
subst 3252 400 64 11081 12662
mp 11043 11079 12663
mp 10979 12664 3448
mp 278 11039 12665
intro 12666
dne 12667
mp 856 3448 12668
intro 12669
mp 10979 12670 11094
intro 12671
dne 12672
mp 855 12673 11116
intro 12674
dne 12675
mp 10978 3448 12676
intro 12677
gen 12678
mp 403 12624 12679
intro 12680
dne 12681
mp 1356 3448 12682
intro 12683
gen 12684
mp 303 3448 12685
intro 12686
dne 12687
intro 12688
mp 304 12689 11138
intro 12690
mp 978 12691 11146
intro 12692
mp 1817 12693 3448
mp 5771 3448 12694
intro 12695
gen 12696
mp 1819 10856 12697
intro 12698
dne 12699
mp 452 3448 12700
intro 12701
mp 764 12702 11162
intro 12703
dne 12704
intro 12705
intro 12706
intro 12707
intro 12708
imp 2187 404
imp 12593 12710
imp 265 12711
imp 1215 12712
spec 12713 1 3448
mp 459 12714 11182
intro 12715
gen 12716
mp 12577 12709 12717
intro 12718
gen 12719
intro 12720
gen 12721
mp 12585 12589 12722
mp 12567 12582 12723
intro 12724
gen 12725
gen 12726
mp 2211 12561 12727
intro 12728
imp 10934 89
imp 978 12730
spec 12731 1 3448
mp 978 12732 3448
= 2161 1736
imp 12734 89
all 12735
imp 12736 89
= 5305 5316
imp 12738 89
all 12739
imp 12740 89
imp 5325 5313
imp 12741 12742
spec 5328 375 5330
spec 12743 17 12744
* 375 5329
= 12746 1736
spec 12739 5329 3448
* 1736 375
= 12749 1
* 59 59
* 69 69
= 12752 1
* 133 69
= 12754 274
refl 83
law 12756
subst 12755 59 17 3448 12757
= 12752 5678
refl 12751
law 12760
subst 12759 59 17 3448 12761
subst 12753 83 1736 12758 12762
* 1 375
* 1 12764
= 1 12752
* 64 64
* 5535 5535
= 12768 1
* 5 64
* 1 12770
* 5 5632
= 12772 59
= 5632 1
* 64 5
spec 5548 5 5550
* 59 5
= 5640 2388
refl 12777
law 12779
subst 12778 59 64 4477 12780
= 1 5640
spec 84 5 5565
subst 12782 12777 12770 12783 12780
subst 12774 12777 12775 12781 12784
subst 12774 12775 12764 12776 12785
refl 12771
law 12787
subst 12773 12770 12764 12786 12788
spec 5548 64 5550
subst 12769 12771 12765 12789 12790
* 64 59
* 5535 69
= 12793 5546
refl 12792
law 12795
subst 12794 59 64 4477 12796
subst 12759 59 64 4477 12761
subst 12753 12792 12767 12797 12798
subst 12753 12767 12765 12791 12799
subst 12766 12751 12765 12800 12761
* 1 64
* 5 12802
* 5 5535
* 17 12804
= 12805 1
* 59 64
* 69 5535
= 12808 5627
refl 12807
law 12810
subst 12809 59 64 4477 12811
= 1 12808
spec 84 64 5565
subst 12813 12807 12803 12814 12811
subst 12806 12807 12767 12812 12815
subst 12806 12767 12771 12790 12816
subst 12806 12771 12765 12789 12817
* 5 5329
* 5 12819
* 17 375
* 17 12821
= 12822 70
= 12821 1
* 1 59
* 5 69
= 12826 59
refl 12825
law 12828
subst 12827 59 64 4477 12829
* 64 1
spec 5548 1 5550
* 59 1
* 69 5
= 12834 64
refl 12833
law 12836
subst 12835 59 64 4477 12837
= 1 12834
spec 84 1 5565
subst 12839 12833 12819 12840 12837
subst 12824 12833 12831 12838 12841
subst 12824 12831 12825 12832 12842
subst 12824 12825 12802 12830 12843
refl 12820
law 12845
subst 12823 12819 12802 12844 12846
* 17 70
= 5305 12848
spec 5563 5 5564
spec 12849 5329 12850
subst 12750 12820 12803 12847 12851
subst 12750 12803 12765 12818 12852
subst 12750 12765 12751 12801 12853
subst 12750 12751 1736 12763 12854
mp 12747 12748 12855
intro 12856
mp 12741 3448 12857
intro 12858
gen 12859
mp 303 3448 12860
intro 12861
dne 12862
mp 12737 12745 12863
mp 10940 12864 3448
mp 2165 12733 12865
intro 12866
dne 12867
intro 12868
mp 304 12869 11138
intro 12870
mp 978 12871 11146
intro 12872
mp 1817 12873 3448
mp 1663 3448 12874
intro 12875
gen 12876
mp 1819 10856 12877
intro 12878
dne 12879
mp 763 3448 12880
intro 12881
mp 763 3448 3448
intro 12883
mp 764 12882 12884
intro 12885
dne 12886
intro 12887
gen 12888
intro 12889
mp 2197 3448 12890
= 51 1
imp 12892 89
imp 972 12893
spec 210 51 3448
spec 12894 1 12895
mp 972 3448 3448
intro 12897
intro 12898
mp 977 3448 12899
intro 12900
dne 12901
mp 972 12896 12902
mp 12892 12903 11158
intro 12904
imp 2165 763
spec 12906 1 3448
mp 2184 12907 3448
mp 763 12905 12908
intro 12909
intro 12910
gen 12911
intro 12912
mp 2198 12891 12913
intro 12914
gen 12915
mp 2202 12729 12916
intro 12917
imp 2140 89
imp 2187 12919
= 25 17
imp 12921 89
all 12922
imp 12923 89
= 134 133
imp 12925 89
all 12926
imp 12927 89
imp 304 399
imp 399 304
imp 12930 89
imp 12929 12931
imp 12932 89
imp 978 12933
all 12934
imp 12935 89
imp 2187 12936
imp 12937 89
imp 660 12938
imp 12928 12939
imp 12920 89
imp 878 12941
imp 897 12942
all 12943
= 7 9821
imp 12945 89
all 12946
imp 12947 89
+ 9826 5
= 548 12949
imp 12950 89
all 12951
imp 12952 89
imp 12953 89
imp 12948 12954
imp 12955 89
= 8 319
imp 12957 89
all 12958
imp 12959 89
imp 304 12960
imp 12960 304
imp 12962 89
imp 12961 12963
imp 12964 89
imp 978 12965
all 12966
imp 12967 89
imp 2187 12968
imp 12969 89
imp 12956 12970
imp 1302 12971
all 12972
imp 12944 12973
all 12974
= 2 133
imp 12976 89
all 12977
imp 12978 89
imp 304 1004
imp 1004 304
imp 12981 89
imp 12980 12982
imp 12983 89
imp 978 12984
all 12985
imp 12986 89
imp 2187 12987
imp 12988 89
imp 9809 12989
imp 12979 12990
all 12991
ind 12944
spec 980 1 3448
mp 978 12994 3448
= 2161 51
imp 12996 89
all 12997
imp 12998 89
= 59 375
imp 13000 89
all 13001
imp 13002 89
= 70 1736
imp 13004 89
all 13005
imp 13006 89
imp 5313 852
imp 13007 13008
spec 859 5329 5774
spec 13009 51 13010
= 5329 5329
spec 13001 1 3448
refl 5329
law 13014
mp 13012 13013 13015
intro 13016
mp 13003 13011 13017
* 51 400
s 13019
= 754 13020
imp 13021 89
all 13022
imp 13023 89
* 1 13020
+ 13025 51
= 548 13026
imp 13027 89
all 13028
imp 13029 89
imp 13030 89
imp 13024 13031
imp 13032 89
= 190 13020
imp 13034 89
all 13035
imp 13036 89
+ 13025 17
= 548 13038
imp 13039 89
all 13040
imp 13041 89
imp 13042 89
imp 13037 13043
imp 13044 89
= 701 2237
imp 13046 89
all 13047
imp 13048 89
+ 2242 133
= 555 13050
imp 13051 89
all 13052
imp 13053 89
imp 13054 89
imp 13049 13055
imp 13056 89
= 7 2237
imp 13058 89
all 13059
imp 13060 89
+ 2242 5
= 555 13062
imp 13063 89
all 13064
imp 13065 89
imp 13066 89
imp 13061 13067
imp 13068 89
imp 13069 1259
imp 13057 13070
* 51 555
s 13072
= 190 13073
imp 13074 89
all 13075
imp 13076 89
* 1 13073
+ 13078 17
= 726 13079
imp 13080 89
all 13081
imp 13082 89
imp 13083 89
imp 13077 13084
imp 13085 89
= 7 13073
imp 13087 89
all 13088
imp 13089 89
+ 13078 5
= 726 13091
imp 13092 89
all 13093
imp 13094 89
imp 13095 89
imp 13090 13096
imp 13097 89
imp 13098 125
imp 13086 13099
all 13100
spec 10547 0 10568
spec 13101 5 13102
spec 13071 51 13103
mp 13045 13104 3448
mp 13033 13105 3448
subst 5313 5 51 13106 3448
mp 12999 13018 13107
mp 966 12995 13108
intro 13109
intro 13110
gen 13111
mp 2187 3448 13112
subst 852 5 51 13106 3448
mp 966 12995 13114
intro 13115
dne 13116
intro 13117
mp 12980 3448 13118
= 754 51
imp 13120 89
all 13121
imp 13122 89
spec 202 51 3448
= 8 51
imp 13125 89
all 13126
imp 13127 89
imp 129 972
imp 985 13129
all 13130
spec 146 753 3448
spec 13131 1 13132
spec 13130 51 13133
mp 972 13134 12902
= 2 51
imp 13136 89
all 13137
imp 13138 89
imp 112 129
imp 8762 13140
spec 145 0 12607
spec 13141 51 13142
mp 1004 13143 3448
spec 112 51 3448
mp 13139 13144 13145
mp 13128 13135 13146
mp 13123 13124 13147
intro 13148
dne 13149
intro 13150
mp 12981 13119 13151
intro 13152
intro 13153
gen 13154
mp 12986 13113 13155
intro 13156
intro 13157
intro 13158
gen 13159
mp 12992 12993 13160
imp 9890 89
all 13162
imp 735 89
all 13164
imp 13165 89
= 908 354
imp 13167 89
all 13168
imp 13169 89
imp 13170 89
imp 343 13171
imp 13172 89
imp 13173 89
all 13174
imp 13175 89
all 13176
spec 371 400 3448
spec 13177 148 13178
spec 13166 5 13179
imp 452 1498
imp 1498 452
imp 13182 89
imp 13181 13183
imp 13184 89
imp 978 13185
all 13186
imp 13187 89
imp 2168 13188
imp 13189 89
* 1 189
= 5 13191
imp 771 13192
imp 775 125
imp 13194 89
imp 13193 13195
= 190 822
imp 13197 89
all 13198
imp 13199 89
+ 827 17
= 555 13201
imp 13202 89
all 13203
imp 13204 89
imp 13205 89
imp 13200 13206
imp 13207 89
* 597 555
s 13209
= 190 13210
imp 13211 89
all 13212
imp 13213 89
* 1 13210
+ 13215 17
= 726 13216
imp 13217 89
all 13218
imp 13219 89
imp 13220 89
imp 13214 13221
imp 13222 89
* 2532 555
s 13224
= 7 13225
imp 13226 89
all 13227
imp 13228 89
* 1 13225
+ 13230 5
= 726 13231
imp 13232 89
all 13233
imp 13234 89
imp 13235 89
imp 13229 13236
imp 13237 89
* 5 319
= 1 13239
imp 1486 13240
imp 1490 776
imp 13242 89
imp 13241 13243
imp 13244 89
imp 13238 13245
imp 13223 13246
imp 6023 13247
= 190 2252
imp 13249 89
all 13250
imp 13251 89
+ 2257 17
= 908 13253
imp 13254 89
all 13255
imp 13256 89
imp 13257 89
imp 13252 13258
imp 13259 89
* 5165 726
s 13261
= 7 13262
imp 13263 89
all 13264
imp 13265 89
* 1 13262
+ 13267 5
= 908 13268
imp 13269 89
all 13270
imp 13271 89
imp 13272 89
imp 13266 13273
imp 13274 89
= 754 599
imp 13276 89
all 13277
imp 13278 89
= 1 599
imp 764 13280
imp 8842 13281
all 13282
imp 13283 89
imp 13279 13284
imp 13285 89
* 5 597
= 1 13287
imp 13286 13288
imp 13286 89
imp 13290 776
imp 13291 89
imp 13289 13292
imp 13293 89
imp 13275 13294
imp 13260 13295
imp 6567 13296
all 13297
imp 2381 780
imp 2366 13299
imp 2284 13300
all 13301
all 13302
spec 13303 17 3448
spec 13298 1 13304
spec 13248 5 13305
mp 804 13306 3448
mp 9890 13307 3448
mp 13208 13308 3448
mp 13194 3448 3448
intro 13310
intro 13311
mp 13196 13309 13312
intro 13313
dne 13314
mp 775 13315 3448
subst 986 5 1 13316 5205
= 134 400
imp 13318 89
all 13319
imp 13320 89
= 149 548
imp 13322 89
all 13323
imp 13324 89
= 7 13210
imp 13326 89
all 13327
imp 13328 89
+ 13215 5
= 726 13330
imp 13331 89
all 13332
imp 13333 89
imp 13334 89
imp 13329 13335
imp 13336 89
imp 304 12572
imp 12572 304
imp 13339 89
imp 13338 13340
imp 13341 89
imp 978 13342
all 13343
imp 13344 89
imp 2187 13345
imp 13346 89
imp 13337 13347
imp 13325 13348
spec 13349 1 3448
= 149 597
imp 13351 89
all 13352
imp 13353 89
imp 9135 671
imp 13354 13355
spec 12649 189 12650
spec 13356 148 13357
mp 8793 13358 8891
mp 804 13359 3448
mp 13321 13350 13360
mp 9890 13361 3448
mp 2187 3448 3448
intro 13363
intro 13364
mp 12937 13362 13365
intro 13366
dne 13367
subst 2187 1 5 13317 13368
mp 2168 3448 13369
intro 13370
mp 13193 3448 3448
intro 13372
intro 13373
mp 13196 13309 13374
intro 13375
dne 13376
mp 771 13377 3448
subst 986 5 13191 13378 5205
= 324 5
imp 13380 89
all 13381
imp 13382 89
imp 13383 89
spec 2179 1 3448
spec 2178 189 13385
mp 2187 13386 13368
mp 771 13387 3448
= 701 133
imp 13389 89
all 13390
imp 13391 89
spec 202 17 3448
imp 13383 13392
imp 13392 13383
imp 13395 89
imp 13394 13396
mp 12935 3448 3448
intro 13398
intro 13399
mp 12937 13362 13400
intro 13401
dne 13402
spec 12934 189 13403
mp 771 13404 3448
mp 13394 3448 3448
intro 13406
intro 13407
mp 13397 13405 13408
intro 13409
dne 13410
mp 13383 13411 3448
mp 13392 13393 13412
intro 13413
mp 13384 13388 13414
subst 2187 13191 5 13379 13415
mp 2168 3448 13416
intro 13417
mp 775 13371 13418
intro 13419
dne 13420
mp 2168 3448 13421
= 17 13239
imp 1486 13423
imp 1490 37
imp 13425 89
imp 13424 13426
imp 13427 89
imp 452 12572
imp 12572 452
imp 13430 89
imp 13429 13431
imp 13432 89
* 17 597
= 133 13434
imp 13286 13435
imp 13290 8683
imp 13437 89
imp 13436 13438
imp 13439 89
= 8 599
imp 13441 89
all 13442
imp 13443 89
imp 533 13444
imp 13444 533
imp 13446 89
imp 13445 13447
imp 13448 89
imp 13440 13449
imp 13433 13450
imp 978 13451
imp 533 12593
imp 12593 533
imp 13454 89
imp 13453 13455
imp 13456 89
= 754 2521
imp 13458 89
all 13459
imp 13460 89
= 59 2697
imp 13462 89
all 13463
imp 13464 89
= 1 2521
imp 764 13466
imp 13465 13467
all 13468
imp 13469 89
imp 13461 13470
imp 13471 89
* 133 599
= 5 13473
imp 13472 13474
imp 13472 89
imp 13476 1945
imp 13477 89
imp 13475 13478
imp 13479 89
= 8 2521
imp 13481 89
all 13482
imp 13483 89
imp 304 13484
imp 13484 304
imp 13486 89
imp 13485 13487
imp 13488 89
imp 13480 13489
imp 13457 13490
imp 978 13491
all 13492
imp 452 3289
imp 3289 452
imp 13495 89
imp 13494 13496
imp 13497 89
= 754 2697
imp 13499 89
all 13500
imp 13501 89
= 59 2892
imp 13503 89
all 13504
imp 13505 89
= 1 2697
imp 764 13507
imp 13506 13508
all 13509
imp 13510 89
imp 13502 13511
imp 13512 89
* 17 2521
= 5 13514
imp 13513 13515
imp 13513 89
imp 13517 1297
imp 13518 89
imp 13516 13519
imp 13520 89
= 8 2697
imp 13522 89
all 13523
imp 13524 89
imp 304 13525
imp 13525 304
imp 13527 89
imp 13526 13528
imp 13529 89
imp 13521 13530
imp 13498 13531
imp 978 13532
all 13533
all 13534
spec 1509 133 3448
spec 13535 5 13536
spec 13493 17 13537
spec 13452 1 13538
mp 978 13539 3448
imp 978 13433
all 13541
imp 13542 89
imp 2168 13543
= 3031 555
imp 13545 89
all 13546
imp 13547 89
= 7 2252
imp 13549 89
all 13550
imp 13551 89
+ 2257 5
= 908 13553
imp 13554 89
all 13555
imp 13556 89
imp 13557 89
imp 13552 13558
imp 13559 89
imp 304 12593
imp 12593 304
imp 13562 89
imp 13561 13563
imp 13564 89
imp 978 13565
all 13566
imp 13567 89
imp 2187 13568
imp 13569 89
imp 13560 13570
imp 13548 13571
spec 13572 5 3448
= 2719 5
imp 13574 89
all 13575
imp 13576 89
imp 13577 3464
imp 12006 13578
spec 8806 319 8807
spec 13579 400 13580
spec 123 133 3448
mp 13354 13581 13582
mp 6023 13583 3448
mp 13325 13573 13584
mp 13223 13585 3448
mp 13542 3448 3448
intro 13587
intro 13588
mp 13544 13586 13589
intro 13590
dne 13591
spec 13541 1 13592
mp 978 13593 3448
mp 12933 13540 13594
= 701 13225
imp 13596 89
all 13597
imp 13598 89
+ 13230 133
= 726 13600
imp 13601 89
all 13602
imp 13603 89
imp 13604 89
imp 13599 13605
imp 13606 89
= 701 2252
imp 13608 89
all 13609
imp 13610 89
+ 2257 133
= 908 13612
imp 13613 89
all 13614
imp 13615 89
imp 13616 89
imp 13611 13617
imp 13618 89
= 1 13434
imp 13286 13620
imp 13290 986
imp 13622 89
imp 13621 13623
imp 13624 89
imp 13275 13625
imp 13619 13626
imp 6567 13627
= 190 11206
imp 13629 89
all 13630
imp 13631 89
+ 11211 17
= 2357 13633
imp 13634 89
all 13635
imp 13636 89
imp 13637 89
imp 13632 13638
imp 13639 89
* 8567 908
s 13641
= 7 13642
imp 13643 89
all 13644
imp 13645 89
* 1 13642
+ 13647 5
= 2357 13648
imp 13649 89
all 13650
imp 13651 89
imp 13652 89
imp 13646 13653
imp 13654 89
* 5 599
= 1 13656
imp 13472 13657
imp 13476 776
imp 13659 89
imp 13658 13660
imp 13661 89
imp 13655 13662
imp 13640 13663
imp 6629 13664
all 13665
* 319 2357
s 13667
= 190 13668
imp 13669 89
all 13670
imp 13671 89
* 1 13668
+ 13673 17
= 2285 13674
imp 13675 89
all 13676
imp 13677 89
imp 13678 89
imp 13672 13679
imp 13680 89
* 820 2357
s 13682
= 7 13683
imp 13684 89
all 13685
imp 13686 89
* 1 13683
+ 13688 5
= 2285 13689
imp 13690 89
all 13691
imp 13692 89
imp 13693 89
imp 13687 13694
imp 13695 89
imp 13696 780
imp 13681 13697
imp 9878 13698
all 13699
all 13700
spec 13701 133 3448
spec 13666 5 13702
spec 13628 17 13703
mp 6023 13704 3448
mp 13223 13705 3448
mp 13607 13706 3448
mp 13428 13595 13707
intro 13708
gen 13709
mp 13187 13422 13710
intro 13711
mp 13190 3448 13712
intro 13713
gen 13714
mp 13163 13180 13715
intro 13716
dne 13717
intro 13718
intro 13719
gen 13720
intro 13721
gen 13722
mp 12975 13161 13723
spec 12944 5 13724
spec 12940 1 13725
spec 107 5 3448
mp 12924 13726 13727
mp 361 13728 3448
mp 12920 13729 13365
intro 13730
dne 13731
intro 13732
intro 13733
intro 13734
gen 13735
gen 13736
gen 13737
gen 13738
mp 2194 12918 13739
intro 13740
imp 304 776
imp 776 304
imp 13743 89
imp 13742 13744
spec 1000 1 3448
spec 999 5 13746
mp 978 13747 3448
mp 992 13748 3448
mp 13742 3448 3448
intro 13750
intro 13751
mp 13745 13749 13752
intro 13753
dne 13754
mp 304 13755 3448
mp 776 3448 13756
intro 13757
imp 1772 304
imp 1424 13759
imp 13759 1424
imp 13761 89
imp 13760 13762
= 70 1151
imp 13764 89
all 13765
imp 13766 89
imp 5771 89
imp 13768 852
imp 13767 13769
imp 13769 13767
imp 13771 89
imp 13770 13772
imp 13773 89
imp 992 13774
spec 1465 1 3448
spec 1464 17 13776
spec 13775 5 13777
mp 978 13778 3448
mp 13760 3448 3448
intro 13780
intro 13781
mp 13763 13779 13782
intro 13783
dne 13784
spec 13009 69 13010
mp 13003 13786 13017
mp 2172 13787 3448
mp 1424 13785 13788
mp 1772 13789 3448
mp 304 13758 13790
intro 13791
dne 13792
mp 452 3448 13793
intro 13794
mp 452 3448 3448
intro 13796
mp 1772 13795 13797
intro 13798
dne 13799
= 5305 1243
imp 13801 89
all 13802
= 5317 400
imp 13804 89
all 13805
imp 13806 89
= 70 5537
= 17 133
imp 1360 13809
imp 13809 1360
imp 13811 89
imp 13810 13812
imp 3252 4463
imp 4463 3252
imp 13815 89
imp 13814 13816
imp 13817 89
imp 978 13818
imp 5925 13819
spec 1000 17 3448
spec 13820 133 13821
mp 1455 13822 3448
mp 5925 13823 3448
mp 13810 3448 3448
intro 13825
intro 13826
mp 13813 13824 13827
intro 13828
dne 13829
mp 1360 13830 3448
mp 13809 3448 13831
intro 13832
= 274 1379
imp 13834 89
all 13835
imp 13836 89
imp 1456 1360
imp 13837 13838
imp 13838 13837
imp 13840 89
imp 13839 13841
imp 1178 89
imp 13843 3252
imp 3373 13844
imp 13844 3373
imp 13846 89
imp 13845 13847
imp 13848 89
imp 5925 13849
spec 11069 5 11070
spec 13850 133 13851
mp 1455 13852 3448
mp 13839 3448 3448
intro 13854
intro 13855
mp 13842 13853 13856
intro 13857
dne 13858
spec 13835 1 3448
mp 13808 13860 3448
intro 13861
mp 13837 13859 13862
mp 1456 13863 3448
mp 1360 13833 13864
intro 13865
dne 13866
mp 278 3448 13867
intro 13868
mp 278 3448 3448
intro 13870
mp 1456 13869 13871
intro 13872
dne 13873
= 10987 548
imp 13875 89
all 13876
imp 13877 89
spec 13876 1 3448
subst 10996 384 400 3448 11000
subst 10994 5701 400 13880 11028
mp 13804 13879 13881
intro 13882
mp 13878 3448 13883
intro 13884
gen 13885
mp 277 13874 13886
intro 13887
dne 13888
intro 13889
= 133 214
imp 13891 89
all 13892
spec 219 17 3448
spec 6972 17 6977
mp 1828 13895 6979
mp 1449 3448 3448
intro 13897
intro 13898
mp 1454 3448 13899
intro 13900
dne 13901
mp 1449 13896 13902
mp 529 4428 13903
mp 4427 13904 4460
intro 13905
mp 1347 13894 13906
= 169 1379
* 169 214
* 1379 214
= 13909 13910
* 167 214
* 133 400
* 13913 214
= 13912 13914
= 167 13913
imp 13915 13916
* 400 133
* 13918 214
= 13919 242
= 13918 5
imp 13920 13921
all 13922
spec 250 169 3448
spec 13923 1379 13924
spec 13917 1 13925
* 167 1
* 13913 1
= 13927 13928
* 167 148
= 13930 1
* 5316 5
* 1379 133
* 10986 17
= 13934 1
= 8097 1
* 384 148
* 1243 400
= 13938 1
* 17 5840
* 13913 148
= 1 13941
= 13941 1
* 17 1243
* 133 5520
= 13945 274
spec 7781 133 7782
refl 13944
law 13948
subst 13946 1243 5840 13947 13949
* 133 1120
= 13928 13951
spec 5596 148 5597
spec 13952 133 13953
subst 13943 13944 13940 13950 13954
refl 13933
law 13956
subst 13942 13933 13940 13955 13957
* 1384 148
spec 5866 148 5867
= 13938 7780
refl 13937
law 13962
subst 13961 384 1384 5342 13963
subst 13939 13959 13940 13960 13964
subst 13939 13940 13933 13958 13965
= 8097 7780
subst 5338 384 400 3448 5344
refl 5520
law 13969
subst 13967 400 384 13968 13970
subst 13936 13937 13933 13966 13971
subst 13935 5520 13933 13972 3448
= 1 13934
* 148 1379
= 13975 1
* 5537 133
* 1379 1
* 17 1153
= 13978 13979
spec 5563 133 5564
spec 13980 133 13981
= 13930 5339
refl 5583
law 13984
subst 13983 169 5537 6518 13985
= 1 13930
* 148 70
= 13927 13988
spec 5829 5 5830
spec 13989 133 13990
subst 13987 5583 5572 13991 13985
subst 13976 5583 13977 13986 13992
subst 13976 13977 5542 13982 13993
* 133 169
* 148 167
= 13996 1153
refl 13995
law 13998
subst 13997 169 5537 6518 13999
spec 11023 5 11024
subst 13935 13995 5572 14000 14001
subst 13935 5572 5542 13994 14002
refl 13932
law 14004
subst 13974 13932 5542 14003 14005
subst 13931 13977 5542 13982 13986
subst 13931 5542 13932 14006 14007
subst 13931 13932 13933 13973 14008
subst 13929 133 214 3448 14009
mp 13911 13926 14010
mp 13908 3448 14011
intro 14012
gen 14013
mp 13893 13907 14014
intro 14015
dne 14016
mp 13808 13890 14017
mp 13807 3448 14018
intro 14019
gen 14020
mp 13803 3448 14021
intro 14022
dne 14023
mp 5309 3448 14024
intro 14025
gen 14026
mp 451 13800 14027
intro 14028
dne 14029
mp 2165 12733 14030
mp 89 3448 14031
intro 14032
spec 5503 1 3448
spec 219 5 3448
spec 4258 5 4259
spec 6972 5 6977
mp 1828 14037 6979
mp 985 14038 10899
mp 261 14036 14039
subst 986 5 0 3448 5205
mp 5265 14040 14041
intro 14042
mp 1719 14035 14043
= 69 148
* 69 214
* 148 214
= 14046 14047
* 384 214
* 400 214
= 14049 14050
= 384 400
imp 14051 14052
* 1243 214
= 14054 242
= 1243 5
imp 14055 14056
all 14057
spec 250 69 3448
spec 14058 148 14059
spec 14053 1 14060
= 1338 1120
= 5641 1
* 1736 5
* 5316 17
= 14065 1
= 5520 1120
subst 1032 17 133 3448 4459
refl 1243
law 14069
subst 14067 133 17 14068 14070
subst 14066 1243 167 14071 3448
= 1 14065
* 17 69
* 133 384
= 14075 274
refl 14074
law 14077
subst 14076 69 5535 5619 14078
spec 5702 5 5703
subst 14066 14074 5632 14079 14080
subst 14066 5632 5532 5653 14081
refl 14064
law 14083
subst 14073 14064 5532 14082 14084
subst 14063 5638 5532 5639 5645
subst 14063 5532 14064 14085 14086
subst 14063 14064 167 14072 14087
subst 14062 17 214 3448 14088
mp 14048 14061 14089
mp 14045 3448 14090
intro 14091
gen 14092
mp 7987 14044 14093
intro 14094
dne 14095
mp 449 14034 14096
intro 14097
subst 404 5 17 3448 14098
mp 1360 3448 14099
mp 89 3448 14100
intro 14101
gen 14102
mp 2171 3448 14103
intro 14104
dne 14105
mp 89 3448 14106
intro 14107
mp 1706 14033 14108
intro 14109
dne 14110
intro 14111
intro 14112
gen 14113
intro 14114
intro 14115
intro 14116
gen 14117
gen 14118
mp 2180 13741 14119
intro 14120
mp 848 3448 3448
mp 948 3448 3448
mp 1578 3448 3448
mp 1815 3448 3448
mp 2145 14125 3448
intro 14126
mp 2148 14124 14127
intro 14128
mp 2151 14123 14129
intro 14130
mp 2154 14122 14131
intro 14132
mp 2157 11196 14133
intro 14134
mp 2160 14121 14135
intro 14136
spec 373 1 3448
mp 265 14138 3448
= 2134 6
imp 14140 89
all 14141
imp 14142 89
imp 14143 972
spec 288 753 3448
spec 14144 1 14145
= 2134 5
imp 14147 89
all 14148
imp 14149 89
* 2118 1
= 14151 17
imp 14152 89
all 14153
imp 14154 89
= 14151 5
imp 14156 89
all 14157
imp 14158 89
imp 213 14150
imp 14159 14160
spec 951 2118 3448
spec 14161 5 14162
= 2134 133
imp 14164 89
all 14165
imp 14166 89
imp 14155 14167
imp 14167 14155
imp 14169 89
imp 14168 14170
imp 978 1471
spec 14172 2118 3448
mp 2133 14173 3448
mp 14169 3448 3448
intro 14175
intro 14176
mp 14171 14174 14177
intro 14178
dne 14179
mp 14167 14180 3448
mp 14155 14163 14181
mp 261 14036 3448
mp 5265 14183 14041
intro 14184
mp 1719 14182 14185
subst 14150 5 214 3448 14186
mp 14143 14146 14187
mp 972 12896 14188
mp 12892 14189 11158
intro 14190
mp 764 10855 14191
= 2719 133
imp 14193 89
all 14194
imp 14195 89
imp 142 13577
imp 14196 14197
= 4549 17
imp 14199 89
all 14200
imp 14201 89
imp 129 5390
imp 14202 14203
all 14204
spec 146 319 3448
spec 14205 5 14206
spec 14198 17 14207
= 2719 17
imp 14209 89
all 14210
imp 14211 89
imp 129 13577
imp 14212 14213
spec 14205 1 14206
spec 14214 5 14215
imp 399 89
spec 594 133 5487
= 59 7723
imp 14219 89
all 14220
imp 14221 89
= 70 156
imp 14223 89
all 14224
imp 14225 89
imp 14226 852
imp 2035 14227
spec 1099 1 3448
spec 1098 5 14229
spec 14228 51 14230
mp 304 14231 3448
subst 7724 7719 7695 7722 7739
subst 7718 7695 7719 14233 7741
subst 4463 6 7719 14234 3448
imp 533 12572
imp 12572 533
imp 14237 89
imp 14236 14238
imp 14239 89
imp 978 14240
spec 14241 1 3448
mp 978 14242 3448
mp 1468 3448 3448
intro 14244
intro 14245
mp 1470 14243 14246
intro 14247
dne 14248
mp 399 14249 3448
subst 852 17 7719 14235 14250
mp 14222 14232 14251
mp 966 12995 14252
intro 14253
mp 14217 14218 14254
mp 9135 14216 14255
spec 951 1 3448
spec 950 5 14257
mp 304 14258 3448
= 2134 189
imp 14260 89
all 14261
imp 14262 89
spec 14144 5 14145
= 14151 133
imp 14265 89
all 14266
imp 14267 89
spec 14161 17 14162
= 2134 148
imp 14270 89
all 14271
imp 14272 89
imp 14268 14273
imp 14273 14268
imp 14275 89
imp 14274 14276
spec 14241 2118 3448
mp 2133 14278 3448
mp 14275 3448 3448
intro 14280
intro 14281
mp 14277 14279 14282
intro 14283
dne 14284
mp 14273 14285 3448
mp 14268 14269 14286
mp 1347 14287 10905
subst 14150 17 6 3448 14288
mp 14263 14264 14289
mp 985 14038 14290
mp 261 14036 14291
mp 5265 14292 14041
intro 14293
mp 1719 14259 14294
mp 225 14256 14295
mp 9131 14208 14296
subst 1032 17 6 3448 4459
spec 123 5 3448
subst 142 6 17 14298 14299
mp 411 14297 14300
intro 14301
mp 304 14302 11138
intro 14303
mp 978 14304 11146
intro 14305
mp 1817 14306 3448
mp 1679 3448 14307
intro 14308
gen 14309
mp 1819 14192 14310
intro 14311
dne 14312
mp 3393 3448 14313
intro 14314
gen 14315
mp 217 14139 14316
intro 14317
dne 14318
intro 14319
intro 14320
intro 14321
gen 14322
gen 14323
mp 2145 14137 14324
intro 14325
imp 2126 89
imp 978 14327
imp 14328 89
imp 14329 89
all 14330
= 2118 51
imp 14332 89
spec 1821 2118 3448
= 51 2118
spec 12894 2118 12895
spec 123 753 3448
mp 2122 14336 14337
refl 2118
law 14339
subst 2127 2118 51 3448 14340
mp 14335 14338 14341
intro 14342
mp 14333 14334 14343
imp 2127 89
= 1584 2118
imp 14346 89
all 14347
imp 14348 89
= 2118 1805
imp 14350 89
all 14351
imp 14352 89
spec 2116 2118 3448
* 753 51
+ 14355 51
= 2118 14356
spec 14351 51 3448
= 2118 1
+ 51 10695
= 1 14356
= 14356 1
+ 10695 51
+ 10695 1
+ 51 252
= 14364 14365
+ 7695 1
+ 51 8
= 14367 14368
all 14369
spec 23 51 3448
spec 14370 51 14371
spec 14366 51 14372
= 14356 10742
= 14355 1
* 10695 51
= 14376 1
+ 1601 1601
= 14378 1
+ 51 1601
= 14380 252
refl 14380
law 14382
subst 14381 1601 51 10715 14383
+ 1 1601
= 14378 14385
refl 14378
law 14387
subst 14386 1601 51 10715 14388
subst 14379 14380 10695 14384 14389
* 10695 1
+ 55 55
= 14391 14392
spec 7821 51 7822
spec 14393 51 14394
subst 14377 14378 10695 14390 14395
= 14355 52
refl 14355
law 14398
subst 14397 753 10695 10713 14399
subst 14375 14376 10695 14396 14400
refl 14356
law 14402
subst 14374 14355 10695 14401 14403
subst 14362 14363 14360 14373 14404
subst 14361 14356 14360 14405 14403
s 10695
= 1 14363
= 14363 1
s 10721
= 14410 214
refl 14410
law 14412
subst 14411 10721 10695 10723 14413
addS 10695 0
law 14415
subst 14409 14410 14407 14414 14416
refl 14363
law 14418
subst 14408 14363 14407 14417 14419
= 2118 214
subst 14421 753 10695 10713 14340
subst 14359 14407 14363 14420 14422
subst 14359 14363 14360 14373 14423
subst 14359 14360 14356 14406 14424
mp 14357 14358 14425
intro 14426
mp 14353 14354 14427
subst 2126 1 753 3448 3448
mp 14349 14428 14429
intro 14430
dne 14431
intro 14432
= 8 753
imp 14434 89
all 14435
imp 14436 89
spec 235 1 3448
spec 234 753 14438
= 7 2118
imp 14440 89
all 14441
imp 14442 89
spec 288 1 3448
spec 287 753 14444
= 8 2118
imp 14446 89
all 14447
imp 14448 89
spec 231 1 3448
spec 230 2118 14450
= 2118 0
imp 14452 89
spec 950 2118 14257
mp 2126 14454 3448
= 0 2118
= 252 2118
imp 14457 89
all 14458
imp 14459 89
spec 4258 2118 4259
spec 256 753 3448
mp 14460 14461 14462
subst 2127 2118 0 3448 14340
mp 14456 14463 14464
intro 14465
mp 14453 14455 14466
mp 14449 14451 14467
mp 14345 14468 3448
mp 14443 14445 14469
mp 14437 14439 14470
mp 972 14471 12902
mp 1789 14433 14472
mp 2133 3448 14473
intro 14474
subst 978 1 2118 3448 3448
mp 2133 3448 14476
intro 14477
mp 14345 14475 14478
intro 14479
dne 14480
intro 14481
mp 2126 3448 3448
intro 14483
intro 14484
mp 14328 3448 14485
intro 14486
dne 14487
mp 2126 14482 14488
intro 14489
mp 14328 3448 11143
intro 14491
dne 14492
mp 978 14490 14493
intro 14494
mp 14329 14495 3448
mp 2133 3448 14496
intro 14497
gen 14498
mp 14331 14344 14499
intro 14500
dne 14501
mp 2133 14326 14502
intro 14503
spec 2113 1 3448
mp 2110 3448 3448
intro 14506
intro 14507
mp 2112 14505 14508
intro 14509
dne 14510
mp 2108 14511 3448
spec 1593 1 3448
mp 1590 3448 3448
intro 14514
intro 14515
mp 1592 14513 14516
intro 14517
dne 14518
mp 1588 14519 3448
mp 1583 14512 14520
intro 14521
intro 14522
gen 14523
mp 2117 14504 14524
intro 14525
imp 1823 212
+ 2090 1
= 14528 17
imp 14529 89
imp 1832 14530
imp 14531 89
imp 14532 89
all 14533
imp 14534 89
imp 1828 14535
imp 14536 89
imp 14527 14537
imp 14538 89
imp 14539 89
all 14540
spec 1241 1 3448
spec 1240 753 14542
= 17 1805
imp 14544 89
all 14545
imp 14546 89
imp 1823 986
= 1833 133
imp 14549 89
all 14550
imp 14551 89
imp 14552 89
imp 1832 14553
imp 14554 89
imp 1828 14555
imp 14556 89
imp 14548 14557
imp 14558 89
imp 14559 89
all 14560
imp 2065 89
all 14562
imp 14563 89
spec 1068 5 3448
spec 14564 753 14565
= 17 2091
spec 1807 5 3448
* 753 17
+ 14569 51
= 1 14570
= 14570 1
imp 1823 1051
+ 14569 1
= 14574 133
imp 14575 89
imp 1832 14576
imp 14577 89
imp 14578 89
all 14579
imp 14580 89
imp 1828 14581
imp 14582 89
imp 14573 14583
imp 14584 89
imp 1823 1031
* 753 133
+ 14587 1
= 14588 148
imp 14589 89
imp 1832 14590
imp 14591 89
imp 14592 89
all 14593
imp 14594 89
imp 1828 14595
imp 14596 89
imp 14586 14597
imp 14598 89
imp 1823 1032
= 1833 148
imp 14601 89
all 14602
imp 14603 89
imp 14604 89
imp 1832 14605
imp 14606 89
imp 1828 14607
imp 14608 89
imp 14600 14609
imp 14610 89
imp 14611 14575
imp 14599 14612
= 14574 400
imp 14614 89
imp 1832 14615
imp 14616 89
imp 14617 89
all 14618
imp 14619 89
imp 1828 14620
imp 14621 89
imp 14573 14622
imp 14623 89
imp 1823 5277
= 1833 400
imp 14626 89
all 14627
imp 14628 89
imp 14629 89
imp 1832 14630
imp 14631 89
imp 1828 14632
imp 14633 89
imp 14625 14634
imp 14635 89
= 14528 148
imp 14636 14637
imp 14624 14638
all 14639
= 1216 548
imp 14641 89
imp 1215 14642
imp 14643 89
imp 14644 89
all 14645
imp 14646 89
imp 529 14647
imp 14648 89
imp 1211 14649
imp 14650 89
imp 1031 3020
= 1034 548
imp 14653 89
all 14654
imp 14655 89
imp 14656 89
imp 459 14657
imp 14658 89
imp 529 14659
imp 14660 89
imp 14652 14661
imp 14662 89
= 1017 400
imp 14663 14664
imp 14651 14665
all 14666
all 14667
spec 1282 17 3448
spec 14668 753 14669
spec 14640 5 14670
spec 14613 1 14671
mp 14585 14672 3448
mp 14559 14673 3448
= 14570 14574
imp 14611 763
= 133 1579
imp 14677 89
all 14678
imp 14679 89
imp 14680 89
all 14676
imp 14681 14682
imp 14682 14681
imp 14684 89
imp 14683 14685
spec 2088 17 3448
mp 14683 3448 3448
intro 14688
intro 14689
mp 14686 14687 14690
intro 14691
dne 14692
mp 14681 14693 3448
spec 14676 1 14694
mp 14559 14695 3448
subst 776 1 51 14696 5151
refl 2091
law 14698
subst 14675 51 1 14697 14699
subst 14572 14528 17 14674 14700
subst 14571 2091 17 14701 14699
mp 14567 14568 14702
intro 14703
mp 1809 3448 14704
intro 14705
gen 14706
mp 14561 14566 14707
intro 14708
dne 14709
mp 14547 3448 14710
intro 14711
gen 14712
mp 14541 14543 14713
intro 14714
dne 14715
intro 14716
mp 2109 3448 14717
= 17 1579
imp 14719 89
all 14720
imp 14721 89
imp 14722 89
subst 986 5 1805 3448 5205
spec 2103 1 3448
subst 2081 1805 5 14724 14725
mp 14723 3448 14726
intro 14727
gen 14728
mp 2107 3448 14729
intro 14730
dne 14731
intro 14732
mp 2110 14718 14733
intro 14734
gen 14735
mp 2114 14526 14736
intro 14737
spec 2097 1 3448
imp 2102 2096
imp 2096 2102
imp 14741 89
imp 14740 14742
spec 1593 1805 3448
mp 14740 3448 3448
intro 14745
intro 14746
mp 14743 14744 14747
intro 14748
dne 14749
mp 2102 14750 3448
mp 2096 14739 14751
intro 14752
gen 14753
mp 2104 14738 14754
intro 14755
= 1584 14570
imp 14757 89
spec 2094 5 3448
spec 14758 1 14759
mp 2092 14760 3448
mp 89 3448 14761
intro 14762
gen 14763
mp 2094 3448 14764
intro 14765
dne 14766
intro 14767
gen 14768
mp 2098 14756 14769
intro 14770
imp 225 89
s 14570
+ 14773 1
= 14774 14570
imp 14775 89
all 14776
imp 14777 89
spec 202 2091 3448
+ 14570 1
= 14780 14570
imp 14781 89
all 14782
imp 14783 89
+ 14587 51
s 14785
+ 14786 1
= 14787 14785
imp 14788 89
all 14789
imp 14790 89
+ 14785 1
= 14792 5
imp 14793 89
all 14794
imp 14795 89
= 14787 5
imp 14797 89
all 14798
imp 14799 89
imp 14796 14800
imp 14791 14801
* 753 148
+ 14803 51
s 14804
+ 14805 1
= 14806 17
imp 14807 89
all 14808
imp 14809 89
= 14806 5
imp 14811 89
all 14812
imp 14813 89
imp 129 14814
imp 14810 14815
all 14816
s 2091
spec 146 14818 3448
spec 14817 2091 14819
spec 14802 2091 14820
* 753 189
+ 14822 1
= 14823 14570
imp 14824 89
all 14825
imp 14826 89
= 14774 14822
imp 14828 89
all 14829
imp 14830 89
* 753 319
= 14787 14832
imp 14833 89
all 14834
imp 14835 89
+ 14832 1
= 14837 5
imp 14838 89
all 14839
imp 14840 89
imp 14841 14800
imp 14836 14842
* 753 6
spec 14817 14844 14819
spec 14843 2091 14845
= 14818 14844
= 14773 1
imp 14848 14800
spec 131 14818 3448
spec 14849 14844 14850
+ 5 5
+ 51 14852
+ 51 14853
= 1 14822
= 14822 1
* 10695 7695
* 10695 7697
= 14858 1
+ 7695 7695
+ 7697 7697
= 14861 1
+ 5 7695
+ 51 14863
+ 17 7697
+ 51 14865
= 14866 252
spec 7639 5 7645
refl 14864
law 14869
subst 14867 14863 14853 14868 14870
+ 7697 1
= 14872 7638
spec 14370 5 14371
spec 14873 7695 14874
subst 14862 14864 14854 14871 14875
* 51 7695
+ 14877 14877
* 51 7697
+ 14879 14879
= 14880 1
+ 7695 14877
+ 7697 14879
= 14883 14872
= 14879 1
+ 1601 2416
+ 1601 9022
= 14887 1
+ 51 2416
+ 51 9022
= 14890 252
spec 56 5 3448
refl 14889
law 14893
subst 14891 2416 5 14892 14894
+ 1 9022
= 14887 14896
refl 14886
law 14898
subst 14897 1601 51 10715 14899
subst 14888 14889 7695 14895 14900
* 51 252
+ 1601 55
= 14902 14903
* 51 8
+ 2416 55
= 14905 14906
all 14907
spec 74 51 3448
spec 14908 51 14909
spec 14904 5 14910
subst 14885 14886 7695 14901 14911
refl 14882
law 14913
subst 14884 14877 7695 14912 14914
+ 1 14879
= 14880 14916
refl 14878
law 14918
subst 14917 14877 7695 14912 14919
subst 14881 14882 14860 14915 14920
spec 14393 7695 14394
subst 14859 14878 14860 14921 14922
subst 14859 14860 14854 14876 14923
* 10695 6
* 10695 189
= 14926 14391
refl 14925
law 14928
subst 14927 6 7695 7741 14929
= 14822 13191
refl 14844
law 14932
subst 14931 753 10695 10713 14933
subst 14856 14925 14857 14930 14934
subst 14856 14857 14854 14924 14935
subst 14855 14844 14854 14936 14933
+ 14853 51
+ 17 17
+ 51 14939
+ 14940 51
= 14941 1
+ 14852 51
+ 51 14943
+ 14939 51
+ 51 14945
= 14946 252
= 14945 1
+ 5 7719
+ 17 7723
= 14950 25
refl 14949
law 14952
subst 14951 7719 7695 7722 14953
+ 14939 1
+ 17 25
= 14955 14956
spec 7663 5 7664
spec 14957 51 14958
subst 14948 14949 14863 14954 14959
subst 14948 14863 14853 14868 14960
refl 14944
law 14962
subst 14947 14943 14853 14961 14963
+ 14940 1
+ 51 14955
= 14965 14966
spec 14370 14852 14371
spec 14967 51 14968
subst 14942 14944 14854 14964 14969
s 14853
= 1 14941
+ 14853 0
s 14973
+ 14940 0
s 14975
= 14976 214
add0 14853
law 14978
refl 14974
law 14980
subst 14977 14973 14853 14979 14981
addS 14853 0
law 14983
subst 14942 14974 14971 14982 14984
refl 14938
law 14986
subst 14972 14938 14971 14985 14987
= 14773 214
= 14570 10742
= 14569 1
* 10695 5
* 10695 17
= 14993 1
+ 2416 2416
+ 9022 9022
= 14996 1
+ 5 2416
+ 17 9022
= 14999 25
refl 14998
law 15001
subst 15000 2416 5 14892 15002
= 14996 14896
refl 14995
law 15005
subst 15004 2416 5 14892 15006
subst 14997 14998 14852 15003 15007
spec 14393 5 14394
subst 14994 14995 14852 15008 15009
= 14569 2388
refl 2090
law 15012
subst 15011 753 10695 10713 15013
subst 14991 14992 14852 15010 15014
subst 14990 2090 14852 15015 14699
subst 14572 14943 14853 14961 15016
refl 14818
law 15018
subst 14989 2091 14853 15017 15019
subst 14848 14971 14938 14988 15020
subst 14848 14938 14854 14970 15021
subst 14848 14854 14844 14937 15022
mp 14847 14851 15023
mp 14831 14846 15024
= 14528 14570
imp 15026 89
all 15027
imp 15028 89
= 14823 2090
imp 15030 89
all 15031
imp 15032 89
= 14837 14569
imp 15034 89
all 15035
imp 15036 89
= 14574 5
imp 15038 89
all 15039
imp 15040 89
imp 15041 14841
imp 15037 15042
* 753 597
+ 15044 1
= 15045 17
imp 15046 89
all 15047
imp 15048 89
= 15045 5
imp 15050 89
all 15051
imp 15052 89
imp 129 15053
imp 15049 15054
all 15055
spec 146 14844 3448
spec 15056 1584 15057
spec 15043 2091 15058
= 14837 2090
imp 15060 89
all 15061
imp 15062 89
imp 9125 15063
imp 1784 15064
= 14574 2090
imp 15066 89
all 15067
imp 15068 89
imp 129 15069
imp 1784 15070
all 15071
= 14574 169
imp 15073 89
all 15074
imp 15075 89
imp 129 15076
imp 1449 15077
all 15078
all 15079
spec 178 753 3448
spec 15080 753 15081
spec 15072 6 15082
spec 15065 1 15083
spec 107 753 3448
mp 1784 15084 15085
spec 594 5 5487
mp 14772 15087 3448
mp 207 15086 15088
mp 15033 15059 15089
= 2090 1
imp 15091 15041
spec 131 1584 3448
spec 15092 2091 15093
mp 2092 15094 3448
mp 15029 15090 15095
mp 14827 15025 15096
mp 14778 14821 15097
spec 107 2091 3448
mp 14784 15098 15099
mp 14778 14779 15100
mp 89 3448 15101
intro 15102
s 14569
+ 15104 1
= 15105 14569
imp 15106 89
all 15107
imp 15108 89
spec 202 2090 3448
= 14574 14569
imp 15111 89
all 15112
imp 15113 89
s 14587
+ 15115 1
= 15116 14587
imp 15117 89
all 15118
imp 15119 89
= 14588 5
imp 15121 89
all 15122
imp 15123 89
= 15116 5
imp 15125 89
all 15126
imp 15127 89
imp 15124 15128
imp 15120 15129
s 14803
+ 15131 1
= 15132 17
imp 15133 89
all 15134
imp 15135 89
= 15132 5
imp 15137 89
all 15138
imp 15139 89
imp 129 15140
imp 15136 15141
all 15142
s 2090
spec 146 15144 3448
spec 15143 2090 15145
spec 15130 2090 15146
= 14528 14569
imp 15148 89
all 15149
imp 15150 89
= 15105 2090
imp 15152 89
all 15153
imp 15154 89
= 15116 14569
imp 15156 89
all 15157
imp 15158 89
imp 15041 15128
imp 15159 15160
spec 15143 1584 15145
spec 15161 2090 15162
= 15144 1584
= 15104 1
imp 15165 15128
spec 131 15144 3448
spec 15166 1584 15167
= 1 2090
refl 1584
law 15170
subst 15169 1584 2091 3448 15171
subst 14571 2091 14853 15017 14699
s 14852
= 1 14945
+ 14852 0
s 15176
+ 14939 0
s 15178
= 15179 214
add0 14852
law 15181
refl 15177
law 15183
subst 15180 15176 14852 15182 15184
addS 14852 0
law 15186
subst 14948 15177 15174 15185 15187
refl 14943
law 15189
subst 15175 14943 15174 15188 15190
= 15104 214
refl 15144
law 15193
subst 15192 2090 14852 15015 15194
subst 15165 15174 14943 15191 15195
subst 15165 14943 14853 14961 15196
subst 15165 14853 2091 15173 15197
subst 15165 2091 1584 15172 15198
mp 15164 15168 15199
mp 15155 15163 15200
spec 15072 1 15082
spec 15071 5 15202
mp 1784 15203 15085
mp 225 15204 3448
mp 15151 15201 15205
mp 15109 15147 15206
spec 107 2090 3448
mp 15114 15207 15208
mp 15109 15110 15209
mp 89 3448 15210
intro 15211
mp 14772 15103 15212
intro 15213
dne 15214
intro 15215
gen 15216
gen 15217
mp 2095 14771 15218
intro 15219
imp 14559 1845
spec 1847 5 3448
spec 15221 1 15222
mp 1844 15223 3448
= 1584 17
imp 15225 89
all 15226
imp 15227 89
imp 14722 15228
imp 15228 14722
imp 15230 89
imp 15229 15231
spec 1593 5 3448
mp 15230 3448 3448
intro 15234
intro 15235
mp 15232 15233 15236
intro 15237
dne 15238
imp 212 15228
imp 15228 212
imp 15241 89
imp 15240 15242
= 1584 133
imp 15244 89
all 15245
imp 15246 89
imp 212 15247
imp 15247 212
imp 15249 89
imp 15248 15250
imp 15251 89
imp 14559 15252
imp 212 5771
imp 5771 212
imp 15255 89
imp 15254 15256
imp 15257 89
imp 2065 15258
all 15259
spec 2043 5 3448
spec 15260 753 15261
spec 15253 1 15262
mp 1844 15263 3448
mp 15240 3448 3448
intro 15265
intro 15266
mp 15243 15264 15267
intro 15268
dne 15269
mp 212 15270 3448
mp 15228 15239 15271
mp 14722 3448 15272
intro 15273
mp 213 15224 15274
intro 15275
gen 15276
intro 15277
mp 2084 3448 15278
imp 1844 89
all 15280
spec 1068 1 3448
spec 1067 753 15282
= 0 51
= 252 51
imp 15285 89
all 15286
imp 15287 89
spec 4258 51 4259
mp 15288 15289 5153
imp 14559 763
spec 15291 1 3448
mp 1844 15292 3448
imp 14559 212
all 15294
imp 14722 15295
imp 15295 14722
imp 15297 89
imp 15296 15298
spec 2079 5 3448
mp 15296 3448 3448
intro 15301
intro 15302
mp 15299 15300 15303
intro 15304
dne 15305
mp 14722 15306 3448
spec 15294 1 15307
mp 1844 15308 3448
subst 776 1 0 15309 5151
subst 4256 1 51 15293 15310
mp 15284 15290 15311
mp 89 3448 15312
intro 15313
gen 15314
mp 15281 15283 15315
intro 15316
dne 15317
intro 15318
intro 15319
mp 2085 15279 15320
intro 15321
gen 15322
mp 2089 15220 15323
intro 15324
+ 17 2090
+ 0 1584
= 15326 15327
imp 15328 89
all 15329
imp 15330 89
imp 15331 89
all 15332
imp 15333 89
+ 133 69
+ 0 70
= 15335 15336
imp 15337 89
all 15338
imp 15339 89
imp 15340 89
all 15341
imp 15342 89
imp 1064 212
all 15344
imp 265 15345
imp 15343 15346
spec 2071 1 3448
spec 2070 0 15348
spec 15347 753 15349
imp 1588 15334
spec 1186 753 3448
spec 15351 1 15352
mp 1589 3448 3448
intro 15354
intro 15355
mp 1592 14513 15356
intro 15357
dne 15358
mp 1583 15359 3448
mp 1588 15353 15360
mp 15334 15350 15361
= 10695 753
spec 1826 51 3448
refl 753
law 15365
subst 1789 753 10695 10713 15366
mp 15363 15364 15367
intro 15368
mp 1828 15362 15369
intro 15370
mp 2075 3448 15371
imp 15334 1588
spec 1116 753 3448
spec 15373 1 15374
+ 133 2090
= 15376 15327
imp 15377 89
all 15378
imp 15379 89
imp 15380 89
all 15381
imp 15382 89
+ 148 2090
+ 17 1584
= 15384 15385
imp 15386 89
all 15387
imp 15388 89
imp 15389 89
all 15390
imp 15391 89
spec 15294 1 3448
mp 1844 15393 3448
+ 133 1584
= 15326 15395
imp 15396 89
all 15397
imp 15398 89
imp 15399 89
all 15400
imp 15401 89
= 15376 15385
imp 15403 89
all 15404
imp 15405 89
imp 15406 89
all 15407
imp 15408 89
imp 15409 15402
all 15410
spec 1173 753 3448
spec 15411 1 15412
spec 15410 5 15413
+ 148 1584
= 15326 15415
imp 15416 89
all 15417
imp 15418 89
imp 15419 89
all 15420
imp 15421 89
imp 14559 15422
+ 400 274
= 1106 15424
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
all 15429
imp 15430 89
imp 2065 15431
all 15432
spec 1294 5 3448
spec 15433 753 15434
spec 15423 1 15435
mp 1844 15436 3448
mp 15402 15414 15437
subst 15392 1 0 15394 15438
mp 15383 3448 15439
intro 15440
gen 15441
mp 15281 15283 15442
intro 15443
dne 15444
mp 15334 15375 15445
mp 1588 14519 15446
intro 15447
mp 2076 15372 15448
intro 15449
gen 15450
mp 2080 15325 15451
intro 15452
imp 1215 125
imp 1302 15454
imp 1137 15455
all 15456
spec 1915 5 3448
spec 15457 1 15458
spec 1913 17 15459
+ 400 169
= 15461 1284
imp 15462 89
all 15463
imp 15464 89
imp 15465 89
all 15466
imp 15467 89
+ 548 1153
= 1152 15469
imp 15470 89
all 15471
imp 15472 89
imp 15473 89
all 15474
imp 15475 89
+ 548 1151
= 15477 1154
imp 15478 89
all 15479
imp 15480 89
imp 15481 89
all 15482
imp 15483 89
imp 15484 1161
imp 15476 15485
+ 148 1976
+ 133 1978
= 15487 15488
imp 15489 89
all 15490
imp 15491 89
imp 15492 89
all 15493
imp 15494 89
+ 133 1976
+ 17 1978
= 15496 15497
imp 15498 89
all 15499
imp 15500 89
imp 15501 89
all 15502
imp 15503 89
= 15487 15497
imp 15505 89
all 15506
imp 15507 89
imp 15508 89
all 15509
imp 15510 89
imp 15504 15511
imp 15495 15512
all 15513
all 15514
spec 1149 5 3448
spec 15515 1 15516
spec 1147 133 15517
spec 15486 17 15518
imp 1031 5277
= 1034 400
imp 15521 89
all 15522
imp 15523 89
imp 15524 89
imp 459 15525
imp 15526 89
imp 529 15527
imp 15528 89
imp 15520 15529
imp 15530 89
= 1162 15469
imp 15532 89
all 15533
imp 15534 89
imp 15535 89
all 15536
imp 15537 89
imp 15531 15538
imp 1051 3020
= 1053 548
imp 15541 89
all 15542
imp 15543 89
imp 15544 89
imp 415 15545
imp 15546 89
imp 261 15547
imp 15548 89
imp 15540 15549
imp 15550 89
+ 555 274
= 1106 15552
imp 15553 89
all 15554
imp 15555 89
imp 15556 89
all 15557
imp 15558 89
imp 15551 15559
all 15560
spec 1294 133 3448
spec 15561 5 15562
spec 15539 1 15563
mp 2065 15564 3448
mp 15431 15519 15565
mp 15468 15566 3448
mp 1291 15460 15567
mp 2062 3448 3448
intro 15569
intro 15570
mp 2064 3448 15571
intro 15572
dne 15573
imp 9135 265
imp 5214 15575
spec 6975 189 6976
spec 15576 5 15577
imp 112 256
spec 196 0 3448
spec 15579 17 15580
spec 112 17 3448
mp 12979 15581 15582
mp 5210 15578 15583
mp 3393 15584 3448
mp 261 15574 15585
mp 415 3448 3448
intro 15587
intro 15588
mp 2060 15586 15589
intro 15590
dne 15591
mp 415 15568 15592
mp 3393 15593 3448
intro 15594
gen 15595
intro 15596
intro 15597
gen 15598
gen 15599
gen 15600
mp 2072 15453 15601
intro 15602
+ 148 169
= 15604 1107
imp 15605 89
all 15606
imp 15607 89
imp 15608 89
all 15609
imp 15610 89
+ 0 1153
= 1162 15612
imp 15613 89
all 15614
imp 15615 89
imp 15616 89
all 15617
imp 15618 89
imp 15619 856
spec 1116 5 3448
spec 15620 17 15621
+ 400 1151
= 15623 1154
imp 15624 89
all 15625
imp 15626 89
imp 15627 89
all 15628
imp 15629 89
+ 17 1118
= 15631 1121
imp 15632 89
all 15633
imp 15634 89
imp 15635 89
all 15636
imp 15637 89
imp 1137 15638
all 15639
spec 1173 5 3448
spec 15640 1 15641
spec 1171 17 15642
+ 400 1153
= 1162 15644
imp 15645 89
all 15646
imp 15647 89
imp 15648 89
all 15649
imp 15650 89
imp 1045 15651
imp 1051 5277
= 1053 400
imp 15654 89
all 15655
imp 15656 89
imp 15657 89
imp 415 15658
imp 15659 89
imp 261 15660
imp 15661 89
imp 15653 15662
imp 15663 89
+ 548 274
= 1106 15665
imp 15666 89
all 15667
imp 15668 89
imp 15669 89
all 15670
imp 15671 89
imp 15664 15672
all 15673
spec 1294 17 3448
spec 15674 5 15675
spec 15652 1 15676
mp 1064 15677 3448
mp 1291 15643 15678
subst 15630 1 0 3448 15679
mp 15611 15622 15680
intro 15681
mp 2036 3448 15682
imp 1031 212
= 1034 0
imp 15685 89
all 15686
imp 15687 89
imp 15688 89
imp 459 15689
imp 15690 89
imp 529 15691
imp 15692 89
imp 15684 15693
imp 15694 89
imp 15695 89
all 15696
imp 2028 89
all 15698
imp 15699 89
spec 1068 0 3448
spec 15700 5 15701
imp 1296 212
+ 1153 5
= 15704 0
imp 15705 89
all 15706
imp 15707 89
imp 15708 89
imp 1215 15709
imp 15710 89
imp 395 15711
imp 15712 89
imp 15703 15713
imp 15714 89
imp 15715 212
spec 2030 17 3448
spec 15716 1 15717
mp 15695 15718 3448
= 15623 15612
imp 15720 89
all 15721
imp 15722 89
imp 15723 89
all 15724
imp 15725 89
imp 15726 125
imp 125 15726
imp 15728 89
imp 15727 15729
= 17 148
imp 1296 15731
+ 1153 133
= 15733 400
imp 15734 89
all 15735
imp 15736 89
imp 15737 89
imp 5915 15738
imp 15739 89
imp 395 15740
imp 15741 89
imp 15732 15742
imp 15743 89
+ 548 1118
+ 0 1120
= 15745 15746
imp 15747 89
all 15748
imp 15749 89
imp 15750 89
all 15751
imp 15752 89
imp 15753 1259
imp 1259 15753
imp 15755 89
imp 15754 15756
imp 15757 89
imp 15715 15758
imp 15744 15759
= 5 400
imp 1944 15761
= 1951 548
imp 15763 89
all 15764
imp 15765 89
imp 15766 89
imp 547 15767
imp 15768 89
imp 1950 15769
imp 15770 89
imp 15762 15771
imp 15772 89
imp 1944 212
= 1964 0
imp 15775 89
all 15776
imp 15777 89
imp 15778 89
imp 1252 15779
imp 15780 89
imp 1950 15781
imp 15782 89
imp 15774 15783
imp 15784 89
+ 555 1976
+ 0 1978
= 15786 15787
imp 15788 89
all 15789
imp 15790 89
imp 15791 89
all 15792
imp 15793 89
imp 15794 125
imp 125 15794
imp 15796 89
imp 15795 15797
imp 15798 89
imp 15785 15799
imp 15773 15800
all 15801
= 5 548
imp 4491 15803
+ 1978 17
= 15805 555
imp 15806 89
all 15807
imp 15808 89
imp 15809 89
imp 719 15810
imp 15811 89
imp 3618 15812
imp 15813 89
imp 15804 15814
imp 15815 89
imp 4491 986
= 7 548
imp 15818 89
all 15819
imp 15820 89
+ 1978 5
= 15822 133
imp 15823 89
all 15824
imp 15825 89
imp 15826 89
imp 15821 15827
imp 15828 89
imp 3618 15829
imp 15830 89
imp 15817 15831
imp 15832 89
+ 726 12236
+ 148 3926
= 15834 15835
imp 15836 89
all 15837
imp 15838 89
imp 15839 89
all 15840
imp 15841 89
imp 15842 125
imp 125 15842
imp 15844 89
imp 15843 15845
imp 15846 89
imp 15833 15847
imp 15816 15848
all 15849
all 15850
imp 4586 1945
+ 3926 17
= 15853 148
imp 15854 89
all 15855
imp 15856 89
imp 15857 89
imp 2620 15858
imp 15859 89
imp 3782 15860
imp 15861 89
imp 15852 15862
imp 15863 89
imp 4586 986
= 7 555
imp 15866 89
all 15867
imp 15868 89
+ 3926 5
= 15870 133
imp 15871 89
all 15872
imp 15873 89
imp 15874 89
imp 15869 15875
imp 15876 89
imp 3782 15877
imp 15878 89
imp 15865 15879
imp 15880 89
* 726 5
+ 400 15882
+ 148 6142
= 15883 15884
imp 15885 89
all 15886
imp 15887 89
imp 15888 89
all 15889
imp 15890 89
imp 15891 125
imp 125 15891
imp 15893 89
imp 15892 15894
imp 15895 89
imp 15881 15896
imp 15864 15897
all 15898
all 15899
all 15900
spec 1997 17 3448
spec 15901 133 15902
spec 15851 0 15903
spec 15802 5 15904
spec 15760 1 15905
mp 2011 15906 3448
mp 15695 15907 3448
mp 15727 3448 3448
intro 15909
intro 15910
mp 15730 15908 15911
intro 15912
dne 15913
= 15631 15746
imp 15915 89
all 15916
imp 15917 89
imp 15918 89
all 15919
imp 15920 89
imp 3252 15921
spec 1186 17 3448
spec 15922 133 15923
mp 1360 15924 3448
mp 15726 15914 15925
subst 1259 1 0 15719 15926
mp 1051 3448 15927
intro 15928
gen 15929
mp 15697 15702 15930
intro 15931
dne 15932
intro 15933
mp 2037 15683 15934
intro 15935
intro 15936
gen 15937
gen 15938
gen 15939
mp 2044 15603 15940
intro 15941
= 0 0
imp 1051 15943
+ 70 0
= 15945 0
imp 15946 89
all 15947
imp 15948 89
imp 15949 89
imp 261 15950
imp 15951 89
imp 261 15952
imp 15953 89
imp 15944 15954
imp 15955 89
= 2000 0
imp 15957 89
all 15958
imp 15959 89
imp 15960 89
imp 1910 15961
imp 15962 89
imp 529 15963
imp 15964 89
imp 1211 15965
imp 15966 89
imp 15695 125
imp 15967 15968
imp 1296 1051
= 1303 0
imp 15971 89
all 15972
imp 15973 89
imp 15974 89
imp 1302 15975
imp 15976 89
imp 395 15977
imp 15978 89
imp 15970 15979
imp 15980 89
imp 15715 125
imp 15981 15982
all 15983
all 15969
all 15985
spec 2016 0 3448
spec 15986 5 15987
spec 15984 1 15988
spec 15969 0 15989
mp 2028 15990 3448
intro 5105
mp 15944 3448 15992
mp 261 3448 3448
+ 10907 0
= 15995 0
spec 15947 0 3448
+ 5285 0
= 15998 1
+ 0 0
add0 0
law 16001
= 15998 10724
refl 15995
law 16004
subst 16003 10907 0 10909 16005
subst 15999 16000 0 16002 16006
mp 15996 15997 16007
intro 16008
mp 15949 15994 16009
intro 16010
intro 16011
mp 15953 15993 16012
intro 16013
mp 15956 15991 16014
intro 16015
gen 16016
gen 16017
mp 2031 15942 16018
intro 16019
imp 5915 2002
imp 16021 89
= 1303 400
imp 16023 89
all 16024
imp 16025 89
imp 16026 89
imp 1302 16027
imp 16028 89
imp 804 16024
imp 16030 89
imp 8683 89
imp 125 16032
+ 1151 133
= 16034 400
imp 16035 89
imp 3030 16036
imp 16037 89
+ 6208 148
= 16039 548
imp 16040 89
imp 6019 16041
imp 16042 89
+ 1118 1
= 16044 548
imp 16045 89
imp 15821 16046
imp 16047 89
imp 5283 89
imp 37 16049
imp 16050 89
imp 16048 16051
imp 16043 16052
+ 6369 400
= 16054 555
imp 16055 89
imp 6081 16056
imp 16057 89
+ 1976 1
= 16059 555
imp 16060 89
imp 15869 16061
imp 16062 89
imp 8324 89
imp 1258 16064
imp 16065 89
imp 16063 16066
imp 16058 16067
all 16068
* 555 148
+ 16070 17
= 16071 726
imp 16072 89
imp 2284 16073
imp 16074 89
= 7 726
imp 16076 89
all 16077
imp 16078 89
+ 12236 1
= 16080 726
imp 16081 89
imp 16079 16082
imp 16083 89
= 148 5
imp 16085 1260
imp 16086 89
imp 16084 16087
imp 16075 16088
all 16089
all 16090
* 726 133
+ 16092 17
= 16093 908
imp 16094 89
imp 9878 16095
imp 16096 89
= 7 908
imp 16098 89
all 16099
imp 16100 89
+ 15882 1
= 16102 908
imp 16103 89
imp 16101 16104
imp 16105 89
imp 16106 1262
imp 16097 16107
all 16108
all 16109
all 16110
= 1244 2357
imp 16112 89
imp 804 16113
imp 16114 89
= 1253 2357
imp 16116 89
imp 1252 16117
imp 16118 89
imp 16119 1262
imp 16115 16120
all 16121
all 16122
all 16123
all 16124
spec 1269 400 3448
spec 16125 148 16126
spec 16111 5 16127
spec 16091 133 16128
spec 16069 1 16129
spec 16053 17 16130
mp 16038 16131 3448
mp 16031 16132 3448
mp 8683 3448 3448
intro 16134
intro 16135
mp 16033 16133 16136
intro 16137
dne 16138
intro 16139
mp 804 3448 3448
mp 16023 16141 3448
intro 16142
mp 16031 16140 16143
mp 8683 3448 16144
intro 16145
gen 16146
mp 16025 3448 16147
intro 16148
dne 16149
intro 16150
mp 16026 3448 3448
intro 16152
intro 16153
mp 16028 3448 16154
intro 16155
dne 16156
mp 16026 16151 16157
intro 16158
mp 1302 3448 3448
intro 16160
intro 16161
mp 16028 3448 16162
intro 16163
dne 16164
mp 1302 16159 16165
intro 16166
= 5 148
imp 1296 16168
imp 395 16029
imp 16170 89
imp 16169 16171
mp 16170 3448 3448
intro 16173
intro 16174
mp 16172 3448 16175
intro 16176
dne 16177
imp 5274 89
= 2 148
imp 16180 89
all 16181
imp 16182 89
spec 4422 133 4423
spec 112 133 3448
mp 16183 16184 16185
subst 212 0 133 3448 5105
mp 1296 3448 16187
intro 16188
mp 16179 16186 16189
mp 395 16178 16190
mp 16029 16167 16191
intro 16192
mp 5915 3448 3448
mp 2001 16194 3448
intro 16195
mp 16022 16193 16196
mp 37 3448 16197
intro 16198
gen 16199
mp 2003 3448 16200
intro 16201
dne 16202
intro 16203
mp 2004 3448 3448
intro 16205
intro 16206
mp 2006 3448 16207
intro 16208
dne 16209
mp 2004 16204 16210
intro 16211
mp 1910 3448 3448
intro 16213
intro 16214
mp 2006 3448 16215
intro 16216
dne 16217
mp 1910 16212 16218
intro 16219
mp 2008 3448 3448
intro 16221
intro 16222
mp 2010 3448 16223
intro 16224
dne 16225
imp 4427 89
spec 4422 17 4423
mp 12979 16228 15582
subst 212 0 17 3448 5105
mp 1031 3448 16230
intro 16231
mp 16227 16229 16232
mp 529 16226 16233
mp 2007 16220 16234
mp 125 3448 16235
intro 16236
mp 1033 3448 3448
intro 16238
intro 16239
mp 1044 3448 16240
intro 16241
dne 16242
mp 1031 16243 3448
subst 776 1 133 16244 5151
mp 1999 3448 3448
intro 16246
intro 16247
mp 2010 3448 16248
intro 16249
dne 16250
mp 1031 16251 3448
subst 1259 133 1 16245 16252
mp 125 3448 16253
intro 16254
mp 1347 16237 16255
intro 16256
dne 16257
intro 16258
intro 16259
gen 16260
gen 16261
gen 16262
gen 16263
mp 2017 16020 16264
intro 16265
imp 1944 89
+ 148 12236
+ 17 3926
= 16268 16269
imp 16270 89
all 16271
imp 16272 89
imp 16273 89
all 16274
imp 16275 89
imp 15821 1259
imp 1529 16277
imp 16276 16278
+ 133 15882
+ 17 6142
= 16280 16281
imp 16282 89
all 16283
imp 16284 89
imp 16285 89
all 16286
imp 16287 89
imp 15869 125
imp 2620 16289
imp 16288 16290
all 16291
spec 1915 148 3448
spec 16292 5 16293
spec 16279 1 16294
= 1977 15497
imp 16296 89
all 16297
imp 16298 89
imp 16299 89
all 16300
imp 16301 89
+ 400 1978
= 15496 16303
imp 16304 89
all 16305
imp 16306 89
imp 16307 89
all 16308
imp 16309 89
+ 548 3926
= 16268 16311
imp 16312 89
all 16313
imp 16314 89
imp 16315 89
all 16316
imp 16317 89
+ 548 12236
= 16319 16269
imp 16320 89
all 16321
imp 16322 89
imp 16323 89
all 16324
imp 16325 89
imp 16326 16276
imp 16318 16327
+ 133 6142
= 15883 16329
imp 16330 89
all 16331
imp 16332 89
imp 16333 89
all 16334
imp 16335 89
= 15883 16281
imp 16337 89
all 16338
imp 16339 89
imp 16340 89
all 16341
imp 16342 89
imp 16288 16343
imp 16336 16344
all 16345
* 908 5
+ 148 16347
+ 133 6234
= 16348 16349
imp 16350 89
all 16351
imp 16352 89
imp 16353 89
all 16354
imp 16355 89
+ 133 16347
+ 17 6234
= 16357 16358
imp 16359 89
all 16360
imp 16361 89
imp 16362 89
all 16363
imp 16364 89
= 16348 16358
imp 16366 89
all 16367
imp 16368 89
imp 16369 89
all 16370
imp 16371 89
imp 16365 16372
imp 16356 16373
all 16374
all 16375
spec 1149 148 3448
spec 16376 5 16377
spec 16346 133 16378
spec 16328 1 16379
imp 4491 5277
= 15822 400
imp 16382 89
all 16383
imp 16384 89
imp 16385 89
imp 15821 16386
imp 16387 89
imp 3618 16388
imp 16389 89
imp 16381 16390
imp 16391 89
+ 17 12236
= 16393 16311
imp 16394 89
all 16395
imp 16396 89
imp 16397 89
all 16398
imp 16399 89
imp 16392 16400
spec 15561 148 15562
spec 16401 5 16402
mp 1962 16403 3448
mp 16310 16380 16404
+ 400 3926
= 16319 16406
imp 16407 89
all 16408
imp 16409 89
imp 16410 89
all 16411
imp 16412 89
+ 400 12236
= 16414 16269
imp 16415 89
all 16416
imp 16417 89
imp 16418 89
all 16419
imp 16420 89
imp 16421 16326
imp 16413 16422
+ 555 15882
= 16424 16329
imp 16425 89
all 16426
imp 16427 89
imp 16428 89
all 16429
imp 16430 89
= 16424 16281
imp 16432 89
all 16433
imp 16434 89
imp 16435 89
all 16436
imp 16437 89
imp 16288 16438
imp 16431 16439
all 16440
spec 16376 133 16377
spec 16441 17 16442
spec 16423 1 16443
mp 1986 16444 3448
+ 17 1976
= 16446 1979
imp 16447 89
all 16448
imp 16449 89
imp 16450 89
all 16451
imp 16452 89
+ 133 12236
= 16454 16269
imp 16455 89
all 16456
imp 16457 89
imp 16458 89
all 16459
imp 16460 89
+ 133 3926
= 16393 16462
imp 16463 89
all 16464
imp 16465 89
imp 16466 89
all 16467
imp 16468 89
imp 16461 16469
+ 17 15882
= 16471 16329
imp 16472 89
all 16473
imp 16474 89
imp 16475 89
all 16476
imp 16477 89
imp 16288 16478
all 16479
spec 1173 148 3448
spec 16480 1 16481
spec 16470 17 16482
imp 4491 1032
= 15822 148
imp 16485 89
all 16486
imp 16487 89
imp 16488 89
imp 15821 16489
imp 16490 89
imp 3618 16491
imp 16492 89
imp 16484 16493
imp 16494 89
= 16393 16406
imp 16496 89
all 16497
imp 16498 89
imp 16499 89
all 16500
imp 16501 89
imp 16495 16502
spec 15674 148 15675
spec 16503 1 16504
mp 1975 16505 3448
mp 16453 16483 16506
mp 15511 16445 16507
mp 16302 16405 16508
mp 15504 16295 16509
mp 1959 3448 3448
intro 16511
intro 16512
mp 1961 3448 16513
intro 16514
dne 16515
mp 1944 3448 5106
intro 16517
mp 4416 4426 16518
mp 1950 16516 16519
mp 547 3448 3448
intro 16521
intro 16522
mp 1957 16520 16523
intro 16524
dne 16525
mp 547 16510 16526
mp 1972 3448 3448
intro 16528
intro 16529
mp 1974 3448 16530
intro 16531
dne 16532
mp 1950 16533 16519
mp 1252 3448 3448
intro 16535
intro 16536
mp 1970 16534 16537
intro 16538
dne 16539
mp 1252 16527 16540
mp 125 3448 16541
intro 16542
mp 1963 3448 3448
intro 16544
intro 16545
mp 1974 3448 16546
intro 16547
dne 16548
mp 1944 16549 3448
subst 776 1 17 16550 5151
+ 400 1927
+ 148 48
= 16552 16553
imp 16554 89
all 16555
imp 16556 89
imp 16557 89
all 16558
imp 16559 89
imp 16560 8683
imp 8683 16560
imp 16562 89
imp 16561 16563
+ 548 1927
= 16565 1929
imp 16566 89
all 16567
imp 16568 89
imp 16569 89
all 16570
imp 16571 89
imp 16572 5283
imp 5283 16572
imp 16574 89
imp 16573 16575
imp 16576 89
spec 1942 133 3448
spec 16577 17 16578
mp 16561 3448 3448
intro 16580
intro 16581
mp 16564 16579 16582
intro 16583
dne 16584
+ 548 69
+ 400 70
= 16586 16587
imp 16588 89
all 16589
imp 16590 89
imp 16591 89
all 16592
imp 16593 89
subst 16594 148 0 3448 3448
mp 16560 16585 16595
subst 5283 17 1 16551 16596
mp 1946 3448 3448
intro 16598
intro 16599
mp 1961 3448 16600
intro 16601
dne 16602
mp 1944 16603 3448
subst 1259 133 1 16597 16604
mp 125 3448 16605
intro 16606
mp 16267 16543 16607
intro 16608
dne 16609
intro 16610
mp 1987 3448 16611
= 15496 1979
imp 16613 89
all 16614
imp 16615 89
imp 16616 89
all 16617
imp 16618 89
= 1977 15488
imp 16620 89
all 16621
imp 16622 89
imp 16623 89
all 16624
imp 16625 89
= 16319 15835
imp 16627 89
all 16628
imp 16629 89
imp 16630 89
all 16631
imp 16632 89
imp 16276 16326
imp 16633 16634
spec 16441 5 16442
spec 16635 17 16636
= 16393 15835
imp 16638 89
all 16639
imp 16640 89
imp 16641 89
all 16642
imp 16643 89
imp 16276 16644
spec 16480 5 16481
spec 16645 133 16646
mp 16310 16647 16404
mp 16626 16637 16648
subst 986 5 1 3448 5205
subst 16502 1 5 16650 16506
mp 16619 16649 16651
intro 16652
mp 1988 16612 16653
intro 16654
intro 16655
intro 16656
gen 16657
gen 16658
gen 16659
gen 16660
gen 16661
mp 1998 16266 16662
intro 16663
* 0 17
+ 148 16665
= 16666 1
= 1928 1
= 1928 134
spec 49 1 3448
refl 1929
law 16671
subst 16669 48 0 16670 16672
subst 16668 7455 17 7457 16673
subst 16667 1929 17 16674 3448
= 1 16666
+ 133 0
add0 133
law 16678
= 16666 149
spec 49 5 3448
refl 1928
law 16682
subst 16680 1927 0 16681 16683
subst 16667 16677 133 16679 16684
subst 16676 1928 133 16685 16683
subst 5283 1928 17 16675 16686
mp 8683 3448 16687
intro 16688
gen 16689
mp 1932 3448 16690
intro 16691
dne 16692
mp 37 3448 16693
intro 16694
gen 16695
mp 1935 3448 16696
intro 16697
dne 16698
intro 16699
mp 1937 3448 16700
+ 148 1927
= 16702 1929
imp 16703 89
all 16704
imp 16705 89
imp 16706 89
all 16707
imp 16708 89
+ 17 1927
= 16710 1929
imp 16711 89
all 16712
imp 16713 89
imp 16714 89
all 16715
imp 16716 89
spec 1925 0 3448
spec 16717 5 16718
subst 16709 5 1 3448 16719
intro 16720
mp 1938 16701 16721
intro 16722
gen 16723
gen 16724
mp 1943 16664 16725
intro 16726
+ 5 5285
+ 5 70
= 16728 16729
imp 16730 89
all 16731
imp 16732 89
spec 1922 0 3448
+ 1 10907
= 16735 16735
spec 16731 0 3448
refl 16735
law 16738
mp 16736 16737 16739
intro 16740
mp 16733 16734 16741
intro 16742
gen 16743
gen 16744
mp 1926 16727 16745
intro 16746
imp 300 1259
imp 142 16748
spec 235 5 3448
spec 16749 1 16750
+ 5 148
= 701 16752
imp 16753 89
all 16754
imp 16755 89
imp 16756 142
imp 1144 16757
+ 5 400
= 190 16759
imp 16760 89
all 16761
imp 16762 89
imp 16763 129
imp 15504 16764
all 16765
spec 1905 17 3448
spec 16766 5 16767
spec 16758 1 16768
mp 1161 16769 3448
= 134 1897
imp 16771 89
all 16772
imp 16773 89
imp 671 9125
imp 5915 16775
spec 9138 17 9139
spec 16776 42 16777
mp 1910 16778 3448
spec 16772 1 3448
+ 1 133
= 134 16781
spec 15 17 3448
spec 16782 1 16783
mp 7720 16780 16784
intro 16785
mp 16774 16779 16786
mp 1901 16770 16787
mp 129 16751 16788
= 7 1851
imp 16790 89
all 16791
imp 16792 89
= 190 16752
imp 16794 89
all 16795
imp 16796 89
imp 16797 129
imp 1137 16798
spec 16766 1 16767
spec 16799 5 16800
+ 148 1120
= 15631 16802
imp 16803 89
all 16804
imp 16805 89
imp 16806 89
all 16807
imp 16808 89
imp 1144 16809
= 16446 15488
imp 16811 89
all 16812
imp 16813 89
imp 16814 89
all 16815
imp 16816 89
imp 15504 16817
all 16818
spec 1173 17 3448
spec 16819 5 16820
spec 16810 1 16821
mp 1161 16822 3448
mp 1170 16801 16823
= 134 1851
imp 16825 89
all 16826
imp 16827 89
imp 671 207
imp 1302 16829
+ 5 17
spec 10842 17 10843
spec 16830 16831 16832
mp 459 16833 3448
= 18 16831
spec 16826 5 3448
spec 16782 5 16783
mp 16835 16836 16837
intro 16838
mp 16828 16834 16839
mp 16793 16824 16840
mp 225 16789 16841
intro 16842
intro 16843
intro 16844
gen 16845
gen 16846
gen 16847
mp 1916 16747 16848
intro 16849
+ 1897 1
= 16851 17
imp 16852 89
all 16853
imp 16854 89
= 701 1849
imp 16856 89
all 16857
imp 16858 89
= 7659 5
imp 16860 89
all 16861
imp 16862 89
imp 16863 9125
imp 16859 16864
spec 9138 42 9139
spec 16865 5 16866
mp 1901 16867 3448
imp 207 16863
imp 1137 16869
+ 17 400
+ 16871 1
= 16872 5
imp 16873 89
all 16874
imp 16875 89
imp 207 16876
imp 15504 16877
all 16878
spec 1895 17 3448
spec 16879 1 16880
spec 16870 5 16881
mp 1170 16882 16823
imp 308 459
spec 595 5 3448
spec 16884 1 16885
mp 221 16886 3448
mp 415 16883 16887
mp 16855 16868 16888
mp 10765 10766 16889
intro 16890
dne 16891
intro 16892
intro 16893
gen 16894
gen 16895
gen 16896
mp 1906 16850 16897
intro 16898
imp 9125 142
imp 8793 16900
imp 129 671
imp 3041 16902
all 16903
spec 146 5 3448
spec 16904 6 16905
spec 16901 1 16906
mp 12613 16907 14299
mp 207 16908 3448
+ 133 148
+ 16910 1
= 16911 17
imp 16912 89
all 16913
imp 16914 89
= 180 17
imp 16916 89
all 16917
imp 16918 89
= 16911 156
imp 16920 89
all 16921
imp 16922 89
+ 148 400
+ 16924 1
= 16925 154
imp 16926 89
all 16927
imp 16928 89
= 155 5
imp 16930 89
all 16931
imp 16932 89
= 16925 5
imp 16934 89
all 16935
imp 16936 89
imp 16933 16937
imp 16929 16938
+ 400 548
+ 16940 1
= 16941 17
imp 16942 89
all 16943
imp 16944 89
= 16941 5
imp 16946 89
all 16947
imp 16948 89
imp 129 16949
imp 16945 16950
all 16951
spec 146 1851 3448
spec 16952 25 16953
spec 16939 5 16954
= 149 148
imp 16956 89
all 16957
imp 16958 89
= 16925 7796
imp 16960 89
all 16961
imp 16962 89
imp 3464 16963
imp 16959 16964
+ 6086 1
= 16966 511
imp 16967 89
all 16968
imp 16969 89
imp 129 16970
imp 11204 16971
all 16972
= 2704 133
imp 16974 89
all 16975
imp 16976 89
+ 548 17
+ 16978 1
= 16979 156
imp 16980 89
all 16981
imp 16982 89
imp 129 16983
imp 16977 16984
all 16985
all 16986
spec 165 17 3448
spec 16987 17 16988
spec 16973 133 16989
spec 16965 1 16990
spec 107 17 3448
mp 12928 16991 16992
spec 3466 1 3467
+ 154 1120
= 1119 16995
imp 16996 89
all 16997
imp 16998 89
imp 16999 89
all 17000
imp 17001 89
imp 17002 3252
imp 3252 17002
imp 17004 89
imp 17003 17005
+ 6086 1978
= 1977 17007
imp 17008 89
all 17009
imp 17010 89
imp 17011 89
all 17012
imp 17013 89
imp 17014 3134
imp 3134 17014
imp 17016 89
imp 17015 17017
imp 17018 89
+ 1870 3926
= 16454 17020
imp 17021 89
all 17022
imp 17023 89
imp 17024 89
all 17025
imp 17026 89
imp 17027 6059
imp 6059 17027
imp 17029 89
imp 17028 17030
imp 17031 89
all 17032
spec 1885 133 3448
spec 17033 17 17034
spec 17019 1 17035
mp 17003 3448 3448
intro 17037
intro 17038
mp 17006 17036 17039
intro 17040
dne 17041
= 1 156
refl 25
law 17044
subst 17043 25 5 3448 17045
subst 16302 5 25 17046 3448
mp 17002 17042 17047
mp 3252 16994 17048
mp 213 17049 3448
mp 671 16993 17050
mp 16923 16955 17051
= 156 1
imp 17053 16933
spec 131 25 3448
spec 17054 5 17055
mp 126 17056 3448
mp 16919 17052 17057
intro 17058
imp 4463 89
imp 9135 17060
spec 210 17 3448
spec 17061 5 17062
mp 3393 17063 3448
= 16677 1
= 16677 134
subst 776 1 0 3448 5151
refl 7455
law 17068
subst 17066 0 1 17067 17069
subst 17065 25 5 3448 17070
= 1 16677
subst 17072 7455 17 7457 17069
subst 4463 7455 5 17071 17073
mp 37 17064 17074
intro 17075
mp 213 17059 17076
mp 16915 3448 17077
intro 17078
gen 17079
mp 128 16909 17080
intro 17081
dne 17082
intro 17083
intro 17084
gen 17085
gen 17086
gen 17087
mp 1896 16899 17088
intro 17089
imp 15921 3252
spec 1116 17 3448
spec 17091 1 17092
+ 1870 1151
+ 16677 1153
= 17094 17095
imp 17096 89
all 17097
imp 17098 89
imp 17099 89
all 17100
imp 17101 89
+ 1851 1118
+ 7455 1120
= 17103 17104
imp 17105 89
all 17106
imp 17107 89
imp 17108 89
all 17109
imp 17110 89
= 1129 15746
imp 17112 89
all 17113
imp 17114 89
imp 17115 89
all 17116
imp 17117 89
imp 17111 17118
+ 1849 1976
+ 1851 1978
= 17120 17121
imp 17122 89
all 17123
imp 17124 89
imp 17125 89
all 17126
imp 17127 89
imp 17128 15495
all 17129
+ 1849 12236
+ 1851 3926
= 17131 17132
imp 17133 89
all 17134
imp 17135 89
imp 17136 89
all 17137
imp 17138 89
= 16268 16462
imp 17140 89
all 17141
imp 17142 89
imp 17143 89
all 17144
imp 17145 89
imp 17139 17146
all 17147
all 17148
spec 1863 17 3448
spec 17149 1 17150
spec 17130 0 17151
spec 17119 5 17152
+ 5926 1118
= 17154 1130
imp 17155 89
all 17156
imp 17157 89
imp 17158 89
all 17159
imp 17160 89
= 1 7455
refl 7726
law 17163
subst 17162 7726 5 7731 17164
refl 8
law 17166
spec 16810 8 16821
mp 1878 17168 3448
subst 16809 8 8 17167 17169
subst 17161 5 7726 17165 17170
mp 17102 17153 17171
mp 15619 17093 17172
intro 17173
mp 1879 3448 17174
= 17094 1163
imp 17176 89
all 17177
imp 17178 89
imp 17179 89
all 17180
imp 17181 89
+ 5926 1120
= 15631 17183
imp 17184 89
all 17185
imp 17186 89
imp 17187 89
all 17188
imp 17189 89
imp 17161 17190
spec 16819 8 16820
spec 17191 5 17192
+ 148 0
+ 17194 1120
= 15631 17195
imp 17196 89
all 17197
imp 17198 89
imp 17199 89
all 17200
imp 17201 89
imp 17118 17111
imp 15495 17128
all 17204
imp 17146 17139
all 17206
all 17207
spec 1868 17 3448
spec 17208 1 17209
spec 17205 0 17210
spec 17203 5 17211
spec 15922 1 15923
mp 856 17213 3448
mp 15619 17212 17214
subst 17202 8 8 17167 17215
subst 17161 7726 5 7731 17216
mp 17182 17193 17217
intro 17218
mp 1880 17175 17219
intro 17220
gen 17221
gen 17222
gen 17223
mp 1886 17090 17224
intro 17225
+ 7760 1976
+ 16910 1978
= 17227 17228
imp 17229 89
all 17230
imp 17231 89
imp 17232 89
all 17233
imp 17234 89
+ 12307 12236
+ 16924 3926
= 17236 17237
imp 17238 89
all 17239
imp 17240 89
imp 17241 89
all 17242
imp 17243 89
+ 7760 6219
= 17245 17228
imp 17246 89
all 17247
imp 17248 89
spec 17242 5 3448
spec 17247 1 3448
= 17245 1
+ 17 1119
+ 400 6219
+ 133 17254
= 17255 1
+ 17 1121
+ 133 15487
= 17258 1
+ 7780 1851
+ 16910 1976
= 1 17261
= 17261 1
+ 1851 7780
+ 16910 12180
= 17265 1
+ 7780 133
+ 17 17267
+ 133 12184
+ 12180 134
= 17269 17270
spec 7838 7780 7839
spec 17271 133 17272
+ 133 7780
+ 17 17274
+ 148 12180
+ 133 17276
= 17277 134
spec 7653 7780 7654
refl 17275
law 17280
subst 17278 17274 17267 17279 17281
+ 133 149
= 16911 17283
spec 7857 133 7858
spec 17284 7780 17285
subst 17266 17275 17268 17282 17286
subst 17266 17268 17260 17273 17287
= 17261 16911
refl 1852
law 17290
subst 17289 1120 7780 12228 17291
subst 17263 17264 17260 17288 17292
subst 17262 1852 17260 17293 17291
= 17258 134
= 15487 1
= 15487 149
refl 1121
law 17298
subst 17297 1120 7780 12228 17299
subst 17296 17274 17267 17279 17300
refl 17257
law 17302
subst 17295 1121 17267 17301 17303
subst 17259 17268 17260 17273 17304
subst 17259 17260 1852 17294 17305
= 17255 134
refl 17253
law 17308
subst 17307 1119 1121 3448 17309
subst 17256 17257 1852 17306 17310
+ 12172 1849
= 1 17255
+ 12172 148
+ 17 17314
* 17 548
+ 17316 1
+ 133 17317
+ 17316 134
= 17318 17319
spec 7838 12172 7839
spec 17320 148 17321
= 17254 1
+ 148 12172
spec 7846 12172 7847
= 17254 3031
spec 12226 5 12227
refl 1119
law 17328
subst 17326 1118 12172 17327 17329
subst 17323 17324 17314 17325 17330
subst 17307 1119 17314 17331 17309
subst 17256 17315 17312 17322 17332
subst 17313 17253 17312 17333 17309
+ 1849 12172
+ 7760 17316
= 17336 1
+ 17 17324
+ 400 17316
+ 133 17339
= 17340 134
refl 17338
law 17342
subst 17341 17324 17314 17325 17343
spec 7854 12172 7859
subst 17337 17338 17315 17344 17345
subst 17337 17315 17312 17322 17346
= 17245 7852
refl 1850
law 17349
subst 17348 1118 12172 17327 17350
subst 17252 17335 17312 17347 17351
subst 17252 17312 17253 17334 17352
subst 17252 17253 1852 17311 17353
mp 1853 17251 17354
intro 17355
mp 17249 17250 17356
intro 17357
mp 17244 3448 17358
intro 17359
gen 17360
mp 1124 3448 17361
intro 17362
dne 17363
mp 17235 3448 17364
intro 17365
gen 17366
mp 1127 3448 17367
intro 17368
dne 17369
intro 17370
gen 17371
gen 17372
gen 17373
gen 17374
mp 1869 17226 17375
intro 17376
= 17254 1979
imp 17378 89
all 17379
imp 17380 89
spec 16411 5 3448
spec 17379 1 3448
= 17253 17257
+ 1 17254
+ 1 15487
= 17385 17386
= 17254 15487
imp 17387 17388
* 555 133
+ 548 17390
+ 1 17391
= 17392 13
= 17391 5
imp 17393 17394
all 17395
spec 46 1119 3448
spec 17396 1121 17397
spec 17389 17 17398
= 1 17258
subst 17400 17257 17260 17305 17303
subst 17263 17260 17257 17401 17293
subst 17252 1852 17257 17402 3448
= 1 17245
subst 17404 1850 17312 17352 17350
subst 17256 17312 1850 17405 17333
subst 17256 1850 17257 17403 17406
mp 17384 17399 17407
mp 1122 17383 17408
intro 17409
mp 17381 17382 17410
intro 17411
mp 16413 3448 17412
intro 17413
gen 17414
mp 1855 3448 17415
intro 17416
dne 17417
mp 1986 3448 17418
intro 17419
gen 17420
mp 1858 3448 17421
intro 17422
dne 17423
intro 17424
gen 17425
gen 17426
gen 17427
gen 17428
mp 1864 17377 17429
intro 17430
spec 234 51 14438
spec 287 51 14444
mp 1841 3448 3448
intro 17434
intro 17435
mp 1843 3448 17436
intro 17437
dne 17438
spec 256 51 3448
mp 1828 17439 17440
mp 1832 3448 3448
intro 17442
intro 17443
mp 1839 17441 17444
intro 17445
dne 17446
mp 1832 17433 17447
mp 13128 17432 17448
mp 212 3448 10920
intro 17450
mp 4257 10902 17451
mp 265 17449 17452
intro 17453
intro 17454
gen 17455
gen 17456
mp 1848 17431 17457
intro 17458
imp 415 1821
all 17460
all 17461
imp 10811 1821
spec 17461 214 3448
spec 17463 1 17464
mp 10807 17465 10823
gen 17466
intro 17467
all 17463
imp 17461 17469
all 17470
imp 10833 1821
all 17472
ind 17461
mp 17473 17474 10853
spec 1734 1 3448
imp 12893 972
imp 265 17477
spec 231 51 3448
spec 17478 1 17479
mp 265 17480 17452
refl 51
law 17482
subst 763 51 1 3448 17483
mp 763 3448 17484
intro 17485
mp 12893 17481 17486
mp 972 17476 17487
mp 1665 17488 3448
imp 978 1772
imp 17490 89
imp 17491 89
all 17492
imp 17493 89
imp 459 1821
spec 17495 1 3448
mp 415 17496 3448
mp 972 12896 3448
mp 12892 17498 11158
intro 17499
mp 764 17497 17500
imp 533 89
imp 978 17502
imp 17503 89
imp 17504 89
all 17505
imp 17506 89
spec 17505 1 3448
spec 10965 17 10966
mp 304 17509 3448
mp 2035 17510 3448
mp 452 11141 17511
intro 17512
mp 17491 17508 17513
intro 17514
intro 17515
mp 304 17516 11138
intro 17517
mp 978 17518 11146
intro 17519
mp 1817 17520 3448
mp 17507 3448 17521
intro 17522
gen 17523
mp 1819 17501 17524
intro 17525
dne 17526
intro 17527
mp 1725 3448 15589
intro 17529
dne 17530
mp 415 17528 17531
intro 17532
mp 1725 3448 12899
intro 17534
dne 17535
mp 972 17533 17536
intro 17537
mp 1726 3448 3448
intro 17539
intro 17540
mp 1728 3448 17541
intro 17542
dne 17543
mp 1726 17538 17544
intro 17545
mp 1728 3448 11135
intro 17547
dne 17548
mp 304 17546 17549
intro 17550
mp 1729 17551 3448
mp 17494 3448 17552
intro 17553
gen 17554
mp 1731 17489 17555
intro 17556
dne 17557
mp 1820 3448 17558
intro 17559
imp 92 89
imp 978 17561
imp 17562 89
spec 1818 1 3448
spec 92 1 3448
mp 92 11141 17565
intro 17566
mp 17563 17564 17567
intro 17568
mp 1820 3448 17569
intro 17570
mp 1665 17560 17571
intro 17572
dne 17573
mp 1820 3448 17574
intro 17575
imp 1795 2115
imp 17577 89
spec 1818 753 3448
mp 1795 3448 3448
spec 102 753 3448
subst 1588 0 1 17067 17581
mp 1588 17580 17582
intro 17583
mp 17578 17579 17584
intro 17585
mp 1820 3448 17586
intro 17587
mp 213 17576 17588
intro 17589
dne 17590
intro 17591
intro 17592
imp 1215 1821
spec 17594 1 3448
mp 459 17595 11182
intro 17596
gen 17597
mp 17461 17593 17598
intro 17599
gen 17600
intro 17601
gen 17602
mp 17471 17475 17603
mp 17462 17468 17604
mp 1822 17459 17605
intro 17606
mp 777 3448 3448
intro 17608
intro 17609
mp 779 3448 17610
intro 17611
dne 17612
= 134 51
imp 17614 89
all 17615
imp 17616 89
imp 399 4463
imp 671 17618
spec 235 17 3448
spec 17619 51 17620
= 701 753
imp 17622 89
all 17623
imp 17624 89
= 598 6
imp 17626 89
all 17627
imp 17628 89
imp 17629 671
spec 288 17 3448
spec 17630 51 17631
= 189 753
= 319 1
imp 17634 9135
spec 131 189 3448
spec 17635 753 17636
= 319 1579
imp 17638 89
all 17639
imp 17640 89
imp 17641 17633
imp 17633 17641
imp 17643 89
imp 17642 17644
spec 1801 189 3448
mp 771 17646 3448
mp 17642 3448 3448
intro 17648
intro 17649
mp 17645 17647 17650
intro 17651
dne 17652
= 597 1579
imp 17654 89
all 17655
imp 17656 89
+ 214 214
= 319 17658
spec 17655 214 3448
= 597 1
s 1805
= 14818 1
+ 51 1579
+ 51 17664
+ 6 6
= 1 17666
= 17666 1
+ 252 252
= 14860 1
+ 1 252
+ 51 17671
= 14864 252
+ 5 252
= 17674 14368
spec 34 1 3448
spec 33 51 17676
spec 17675 1 17677
refl 17672
law 17679
subst 17673 17671 17664 17678 17680
spec 14370 1 14371
spec 14369 252 17682
subst 17670 17672 17665 17681 17683
+ 252 214
+ 7695 6
= 17686 14367
= 6 1
spec 15 1 3448
spec 14 51 17689
= 1 7719
= 7719 1
s 10724
= 7727 214
add0 1
law 17695
refl 17693
law 17697
subst 17694 10724 1 17696 17698
addS 1 0
law 17700
subst 17692 17693 214 17699 17701
refl 10742
law 17703
subst 17691 10742 214 17702 17704
subst 17688 10742 252 17690 17705
refl 17685
law 17707
subst 17687 214 252 17706 17708
+ 1 6
= 17666 17710
refl 17658
law 17712
subst 17711 214 252 17706 17713
subst 17668 17685 17669 17709 17714
subst 17668 17669 17665 17684 17715
subst 17667 17658 17665 17716 17713
+ 17664 51
= 14938 1
+ 1579 51
+ 51 17720
= 14944 252
= 14943 1
+ 1 10742
= 14949 8
refl 17724
law 17726
subst 17725 10742 252 17690 17727
+ 14852 1
+ 5 8
= 17729 17730
spec 23 1 3448
spec 22 1 17732
spec 17731 51 17733
subst 17723 17724 17671 17728 17734
subst 17723 17671 17664 17678 17735
refl 17721
law 17737
subst 17722 17720 17664 17736 17738
+ 14853 1
+ 51 17729
= 17740 17741
spec 14370 1579 14371
spec 17742 51 17743
subst 17719 17721 17665 17739 17744
s 17664
= 1 14938
+ 17664 0
s 17748
= 14974 214
add0 17664
law 17751
refl 17749
law 17753
subst 17750 17748 17664 17752 17754
addS 17664 0
law 17756
subst 17719 17749 17746 17755 17757
refl 17718
law 17759
subst 17747 17718 17746 17758 17760
= 14818 214
= 2091 1
= 2091 10742
= 14992 1
= 14995 1
+ 1 55
= 14998 8
refl 17767
law 17769
subst 17768 55 1 7810 17770
+ 1 2416
= 14995 17772
refl 14392
law 17774
subst 17773 55 1 7810 17775
subst 17766 17767 1579 17771 17776
spec 14393 1 14394
subst 17765 14392 1579 17777 17778
= 2090 64
subst 17780 753 10695 10713 15171
subst 15091 14391 1579 17779 17781
refl 1805
law 17783
subst 17764 1584 1579 17782 17784
subst 17763 17720 17664 17736 17785
refl 17662
law 17787
subst 17762 1805 17664 17786 17788
subst 17663 17746 17718 17761 17789
subst 17663 17718 17665 17745 17790
subst 17663 17665 17658 17717 17791
= 597 214
refl 319
law 17794
subst 17793 133 1805 3448 17795
subst 17661 17662 17658 17792 17796
mp 17659 17660 17797
intro 17798
mp 17657 3448 17799
intro 17800
gen 17801
mp 1808 3448 17802
intro 17803
dne 17804
mp 17641 17653 17805
mp 17633 17637 17806
mp 17625 17632 17807
mp 17617 17621 17808
= 754 6
imp 17810 89
all 17811
imp 17812 89
imp 17813 265
spec 288 51 3448
spec 17814 17 17815
= 753 189
= 753 1
imp 17818 972
spec 131 753 3448
spec 17819 189 17820
refl 189
law 17822
subst 765 189 753 17806 17823
mp 17817 17821 17824
mp 758 17816 17825
mp 529 17809 17826
mp 1803 3448 17827
intro 17828
mp 775 17613 17829
intro 17830
intro 17831
intro 17832
gen 17833
gen 17834
gen 17835
mp 1815 17607 17836
intro 17837
= 753 51
imp 17839 89
mp 975 3448 3448
intro 17841
intro 17842
mp 977 3448 17843
intro 17844
dne 17845
spec 974 753 17846
mp 1588 17847 15360
= 51 753
spec 12894 753 12895
mp 1784 3448 3448
intro 17851
intro 17852
mp 1794 3448 17853
intro 17854
dne 17855
mp 1784 17850 17856
subst 1789 753 51 3448 15366
mp 17849 17857 17858
intro 17859
mp 17840 17848 17860
subst 1789 753 1 17861 15366
intro 17862
mp 1796 3448 17863
subst 776 1 753 3448 5151
= 753 10695
= 753 1579
imp 17867 89
spec 17868 51 3448
mp 17866 17869 10713
intro 17870
subst 1583 753 1 17865 17871
intro 17872
mp 1797 17864 17873
intro 17874
intro 17875
gen 17876
mp 1802 17838 17877
intro 17878
imp 1788 89
imp 13128 17880
imp 972 17881
all 17882
* 753 753
= 2134 17884
imp 17885 89
all 17886
imp 17887 89
= 2134 1615
imp 17889 89
all 17890
imp 17891 89
imp 225 17880
imp 972 17893
all 17894
imp 17895 1795
imp 17892 17896
imp 1784 17897
spec 1779 753 3448
spec 17898 51 17899
= 10691 753
spec 1782 0 3448
subst 10694 10695 753 15367 10729
mp 17901 17902 17903
intro 17904
mp 1784 17900 17905
+ 2118 51
= 17907 17884
spec 17886 51 3448
= 17907 1
+ 51 14360
= 1 17884
= 17884 1
* 10695 10695
= 17914 1
+ 10695 10695
spec 14366 10695 14372
* 51 10695
+ 17918 17918
= 17919 1
+ 10695 17918
= 17921 14364
= 17918 1
spec 14904 51 14910
subst 17923 14378 10695 14390 17924
refl 17921
law 17926
subst 17922 17918 10695 17925 17927
+ 1 17918
= 17919 17929
refl 17919
law 17931
subst 17930 17918 10695 17925 17932
subst 17920 17921 17916 17928 17933
spec 14393 10695 14394
subst 17915 17919 17916 17934 17935
subst 17915 17916 17911 17917 17936
* 10695 753
= 17938 14391
refl 17938
law 17940
subst 17939 753 10695 10713 17941
* 1 753
= 17884 17943
refl 17884
law 17945
subst 17944 753 10695 10713 17946
subst 17913 17938 17914 17942 17947
subst 17913 17914 17911 17937 17948
subst 17912 17884 17911 17949 17946
+ 14360 51
= 17951 1
+ 51 14363
= 17953 252
refl 17953
law 17955
subst 17954 14363 14360 14373 17956
+ 14360 1
+ 51 14364
= 17958 17959
spec 14370 10695 14371
spec 17960 51 17961
subst 17952 17953 17911 17957 17962
= 17907 10742
refl 17907
law 17965
subst 17964 2118 14360 14424 17966
subst 17910 17951 17911 17963 17967
subst 17910 17911 17884 17950 17968
mp 17908 17909 17969
intro 17970
mp 17888 17906 17971
mp 972 13134 3448
mp 13128 17973 3448
mp 13123 13124 17974
intro 17975
intro 17976
intro 17977
gen 17978
mp 17883 17972 17979
mp 1795 17879 17980
intro 17981
= 1621 148
imp 17983 89
all 17984
imp 17985 89
= 598 1615
imp 17987 89
all 17988
imp 17989 89
imp 17990 89
imp 17986 17991
imp 17992 89
imp 17993 129
all 17994
imp 17995 1772
imp 972 17996
all 17997
imp 17998 89
imp 985 17999
imp 18000 89
imp 992 18001
imp 18001 992
imp 18003 89
imp 18002 18004
spec 1770 5 3448
mp 18003 3448 3448
intro 18007
intro 18008
mp 18005 18006 18009
intro 18010
dne 18011
imp 300 17502
imp 972 18013
spec 18014 1 3448
mp 972 18015 3448
imp 9125 89
imp 18017 300
spec 1611 5 3448
spec 18018 1 18019
imp 17993 89
all 18021
spec 1661 17 3448
= 598 148
imp 18024 89
all 18025
imp 18026 89
spec 202 133 3448
* 319 319
+ 18029 1
= 18030 148
imp 18031 89
all 18032
imp 18033 89
= 598 18029
imp 18035 89
all 18036
imp 18037 89
* 597 597
= 2719 18039
imp 18040 89
all 18041
imp 18042 89
+ 18039 1
= 18044 5
imp 18045 89
all 18046
imp 18047 89
imp 18048 13577
imp 18043 18049
* 189 189
spec 14205 18051 14206
spec 18050 133 18052
mp 18038 18053 3448
= 18030 375
imp 18055 89
all 18056
imp 18057 89
= 18044 1736
imp 18059 89
all 18060
imp 18061 89
= 1737 5
imp 18063 89
all 18064
imp 18065 89
imp 18066 18048
imp 18062 18067
* 599 599
+ 18069 1
= 18070 17
imp 18071 89
all 18072
imp 18073 89
= 18070 5
imp 18075 89
all 18076
imp 18077 89
imp 129 18078
imp 18074 18079
all 18080
spec 146 18051 3448
spec 18081 5329 18082
spec 18068 133 18083
= 18044 69
imp 18085 89
all 18086
imp 18087 89
imp 9135 18088
imp 9131 18089
+ 8684 1
= 18091 169
imp 18092 89
all 18093
imp 18094 89
imp 129 18095
imp 14196 18096
all 18097
= 4549 133
imp 18099 89
all 18100
imp 18101 89
* 2521 17
+ 18103 1
= 18104 169
imp 18105 89
all 18106
imp 18107 89
imp 129 18108
imp 18102 18109
all 18110
all 18111
spec 178 189 3448
spec 18112 1 18113
spec 18098 189 18114
spec 18090 1 18115
imp 142 9135
imp 1679 18117
all 14214
spec 146 189 3448
spec 18119 5 18120
spec 18118 1 18121
mp 3393 18122 3448
= 1621 400
imp 18124 89
all 18125
imp 18126 89
= 2719 1615
imp 18128 89
all 18129
imp 18130 89
imp 18131 89
imp 18127 18132
imp 18133 89
imp 18134 142
spec 18135 1 3448
mp 17993 18136 3448
mp 129 18123 18137
mp 9125 18116 18138
mp 9125 18139 18138
mp 18058 18084 18140
mp 17986 3448 3448
intro 18142
intro 18143
mp 17992 3448 18144
intro 18145
dne 18146
mp 17986 18141 18147
mp 18034 18054 18148
mp 18027 18028 18149
mp 89 3448 18150
intro 18151
gen 18152
mp 18022 18023 18153
intro 18154
dne 18155
intro 18156
mp 1609 18020 18157
mp 225 18016 18158
mp 452 18159 3448
intro 18160
intro 18161
intro 18162
gen 18163
mp 17998 10894 18164
intro 18165
mp 18001 18012 18166
intro 18167
intro 18168
intro 18169
gen 18170
gen 18171
mp 1780 17982 18172
intro 18173
mp 972 3448 12902
imp 1752 89
all 18176
spec 1661 5 3448
imp 9125 1665
imp 1449 18179
imp 856 18180
spec 1674 5 3448
spec 18181 17 18182
mp 2035 18183 3448
mp 985 18184 3448
= 701 189
imp 18186 89
all 18187
imp 18188 89
imp 207 9125
imp 18189 18190
spec 9138 214 9139
spec 18191 17 18192
imp 142 10107
spec 196 5 3448
spec 18194 1 18195
imp 17993 142
spec 18197 1 3448
mp 1752 18198 3448
mp 129 18196 18199
mp 194 18193 18200
imp 17993 1215
spec 1704 17 3448
mp 1449 18203 13902
spec 18202 1 18204
mp 1752 18205 3448
mp 459 18201 18206
mp 1910 18185 18207
mp 1455 18208 3448
mp 89 3448 18209
intro 18210
gen 18211
mp 18177 18178 18212
intro 18213
dne 18214
intro 18215
intro 18216
intro 18217
gen 18218
mp 1762 18175 18219
intro 18220
intro 18221
mp 1766 3448 18222
mp 972 17476 3448
mp 1665 18224 3448
imp 18134 129
all 18226
imp 18227 17502
imp 972 18228
spec 18229 1 3448
spec 1722 1 3448
spec 1721 17 18231
= 64 17
spec 450 5 3448
= 5535 1
subst 10915 59 64 4477 10912
subst 18235 59 17 3448 18236
mp 18233 18234 18237
intro 18238
mp 452 18232 18239
mp 1449 13896 3448
mp 529 4428 18241
mp 4427 18242 4460
intro 18243
mp 1347 18240 18244
mp 212 18245 10920
intro 18246
mp 4257 10902 18247
mp 265 17480 18248
imp 9125 1260
spec 210 5 3448
spec 18250 17 18251
mp 1910 18252 3448
= 70 17
spec 53 5 3448
subst 18254 51 1 11158 18255
subst 10915 59 5 18256 10912
subst 1259 59 17 3448 18257
mp 1297 18253 18258
intro 18259
mp 763 18260 17484
intro 18261
mp 12893 18249 18262
mp 972 18230 18263
= 1737 148
imp 18265 89
all 18266
imp 18267 89
+ 5316 1
= 18269 400
imp 18270 89
all 18271
imp 18272 89
imp 18273 18135
= 1737 548
imp 18275 89
all 18276
imp 18277 89
= 1621 548
imp 18279 89
all 18280
imp 18281 89
= 4549 1615
imp 18283 89
all 18284
imp 18285 89
imp 18286 89
imp 18282 18287
imp 18288 89
imp 18289 129
imp 18278 18290
all 18291
spec 1756 133 3448
spec 18292 5 18293
spec 18274 1 18294
all 1218
imp 18296 89
= 1737 384
imp 18298 89
all 18299
imp 18300 89
= 18269 1243
imp 18302 89
all 18303
imp 18304 89
+ 1243 1
= 18306 5
imp 18307 89
all 18308
imp 18309 89
= 18269 5
imp 18311 89
all 18312
imp 18313 89
imp 18310 18314
imp 18305 18315
+ 10986 1
= 18317 17
imp 18318 89
all 18319
imp 18320 89
= 18317 5
imp 18322 89
all 18323
imp 18324 89
imp 129 18325
imp 18321 18326
all 18327
spec 146 375 3448
spec 18328 69 18329
spec 18316 133 18330
= 18269 1151
imp 18332 89
all 18333
imp 18334 89
imp 142 18335
imp 12640 18336
= 168 1118
imp 18338 89
all 18339
imp 18340 89
imp 129 18341
imp 12644 18342
all 18343
= 3031 133
imp 18345 89
all 18346
imp 18347 89
+ 6208 1
= 18349 169
imp 18350 89
all 18351
imp 18352 89
imp 129 18353
imp 18348 18354
all 18355
all 18356
spec 178 5 3448
spec 18357 17 18358
spec 18344 5 18359
spec 18337 5 18360
imp 138 89
imp 671 89
imp 18363 399
spec 227 17 3448
spec 18364 5 18365
mp 18362 18366 3448
mp 411 18361 18367
mp 12924 18368 13727
mp 18301 18331 18369
imp 5284 18310
spec 131 69 3448
spec 18371 133 18372
mp 3273 18373 3448
mp 18297 18370 18374
mp 18268 18295 18375
mp 17993 18376 3448
intro 18377
gen 18378
mp 17995 18264 18379
mp 452 18380 18239
mp 89 3448 18381
intro 18382
all 18197
spec 18229 5 3448
mp 985 18385 3448
= 18269 148
imp 18387 89
all 18388
imp 18389 89
= 18317 400
imp 18391 89
all 18392
imp 18393 89
imp 18134 671
imp 18394 18395
spec 18292 17 18293
spec 18396 1 18397
= 18269 384
imp 18399 89
all 18400
imp 18401 89
= 18317 1243
imp 18403 89
all 18404
imp 18405 89
imp 18310 18325
imp 18406 18407
* 400 400
+ 18409 1
= 18410 17
imp 18411 89
all 18412
imp 18413 89
= 18410 5
imp 18415 89
all 18416
imp 18417 89
imp 129 18418
imp 18414 18419
all 18420
spec 146 1736 3448
spec 18421 69 18422
spec 18408 133 18423
= 18317 1151
imp 18425 89
all 18426
imp 18427 89
imp 671 18428
imp 16959 18429
= 18349 1118
imp 18431 89
all 18432
imp 18433 89
imp 129 18434
imp 11204 18435
all 18436
+ 6219 1
= 18438 169
imp 18439 89
all 18440
imp 18441 89
imp 129 18442
imp 16977 18443
all 18444
all 18445
spec 178 17 3448
spec 18446 17 18447
spec 18437 17 18448
spec 18430 5 18449
mp 12928 18450 16992
mp 138 18451 3448
mp 18402 18424 18452
mp 18297 18453 18374
mp 18390 18398 18454
mp 17993 18455 3448
intro 18456
gen 18457
mp 18384 18386 18458
mp 2035 18459 3448
mp 89 3448 18460
intro 18461
mp 221 18383 18462
intro 18463
dne 18464
mp 89 3448 18465
intro 18466
gen 18467
mp 303 3448 18468
intro 18469
dne 18470
intro 18471
mp 415 18472 17531
intro 18473
mp 972 18474 17536
intro 18475
mp 1726 18476 17544
intro 18477
mp 304 18478 17549
intro 18479
mp 1729 18480 3448
mp 89 3448 18481
intro 18482
gen 18483
mp 1731 18225 18484
intro 18485
dne 18486
intro 18487
dne 18488
intro 18489
mp 1762 3448 3448
intro 18491
intro 18492
mp 1764 3448 18493
intro 18494
dne 18495
mp 1762 18490 18496
intro 18497
mp 1764 3448 12899
intro 18499
dne 18500
mp 972 18498 18501
intro 18502
mp 1765 18503 3448
intro 18504
mp 1767 18223 18505
intro 18506
gen 18507
mp 1771 18174 18508
intro 18509
spec 1611 1 3448
spec 1610 5 18511
+ 1615 1
= 18513 133
imp 18514 89
all 18515
imp 18516 89
= 598 18051
imp 18518 89
all 18519
imp 18520 89
+ 18051 1
= 18522 5
imp 18523 89
all 18524
imp 18525 89
imp 18526 9135
imp 18521 18527
* 214 214
spec 18119 18529 18120
spec 18528 17 18530
mp 1749 3448 3448
intro 18532
intro 18533
mp 1751 3448 18534
intro 18535
dne 18536
mp 1749 18531 18537
= 18513 1736
imp 18539 89
all 18540
imp 18541 89
= 18522 5316
imp 18543 89
all 18544
imp 18545 89
imp 18314 18526
imp 18546 18547
= 18030 17
imp 18549 89
all 18550
imp 18551 89
= 18030 5
imp 18553 89
all 18554
imp 18555 89
imp 129 18556
imp 18552 18557
all 18558
spec 146 18529 3448
spec 18559 375 18560
spec 18548 17 18561
= 18522 169
imp 18563 89
all 18564
imp 18565 89
imp 207 18566
imp 1910 18567
+ 9662 1
= 18569 1151
imp 18570 89
all 18571
imp 18572 89
imp 129 18573
imp 5915 18574
all 18575
+ 8828 1
= 18577 169
imp 18578 89
all 18579
imp 18580 89
imp 129 18581
imp 1679 18582
all 18583
all 18584
spec 178 214 3448
spec 18585 5 18586
spec 18576 214 18587
spec 18568 5 18588
mp 415 18589 3448
mp 415 18590 3448
mp 18542 18562 18591
mp 1741 18592 3448
mp 18517 18538 18593
mp 13392 13393 18594
intro 18595
mp 1724 18512 18596
intro 18597
intro 18598
gen 18599
gen 18600
gen 18601
mp 1757 18510 18602
intro 18603
spec 1717 1 3448
mp 972 18605 3448
mp 1665 18606 3448
imp 459 89
imp 972 18608
imp 18609 89
imp 18610 89
imp 452 18611
imp 18612 89
imp 18613 89
all 18614
imp 18615 89
spec 18614 1 3448
spec 1721 5 18231
mp 304 18618 3448
mp 985 14038 3448
mp 261 14036 18620
mp 5265 18621 14041
intro 18622
mp 1719 18619 18623
mp 212 18624 10920
intro 18625
mp 4257 10902 18626
mp 265 17480 18627
mp 12893 18628 17486
mp 972 3448 18629
spec 230 5 14450
mp 1719 14259 18623
mp 225 18631 18632
mp 1706 18633 3448
mp 415 18630 18634
intro 18635
mp 1726 11133 18636
intro 18637
mp 1729 18617 18638
intro 18639
intro 18640
mp 1706 3448 3448
intro 18642
intro 18643
mp 1708 3448 18644
intro 18645
dne 18646
mp 1706 18641 18647
intro 18648
mp 764 3448 3448
intro 18650
intro 18651
mp 1708 3448 18652
intro 18653
dne 18654
mp 764 18649 18655
intro 18656
mp 1709 3448 3448
intro 18658
intro 18659
mp 1711 3448 18660
intro 18661
dne 18662
mp 1709 18657 18663
intro 18664
mp 1711 3448 11135
intro 18666
dne 18667
mp 304 18665 18668
intro 18669
mp 1712 18670 3448
mp 18616 3448 18671
intro 18672
gen 18673
mp 1714 18607 18674
intro 18675
dne 18676
intro 18677
intro 18678
gen 18679
mp 1735 18604 18680
intro 18681
spec 957 1 3448
subst 304 5 0 3448 3448
mp 956 18683 18684
mp 212 3448 18685
intro 18686
intro 18687
intro 18688
gen 18689
gen 18690
mp 1723 18682 18691
intro 18692
imp 986 89
imp 18694 89
imp 764 18695
imp 18696 89
imp 18697 89
imp 452 18698
imp 18699 89
imp 18700 89
all 18701
imp 18702 89
spec 18701 1 3448
mp 1706 18650 3448
intro 18705
mp 1709 11133 18706
intro 18707
mp 1712 18704 18708
intro 18709
mp 18703 3448 18710
intro 18711
dne 18712
intro 18713
intro 18714
gen 18715
mp 975 12897 18716
intro 18717
mp 978 3448 18718
intro 18719
dne 18720
intro 18721
intro 18722
gen 18723
mp 1718 18693 18724
intro 18725
imp 1752 459
imp 1449 18727
spec 1701 5 3448
spec 18728 1 18729
mp 985 18730 3448
mp 1640 18731 3448
intro 18732
gen 18733
intro 18734
gen 18735
mp 1705 18726 18736
intro 18737
= 1737 17
imp 18739 89
all 18740
imp 18741 89
= 190 1736
imp 18743 89
all 18744
imp 18745 89
= 701 5316
imp 18747 89
all 18748
imp 18749 89
imp 18314 9125
imp 18750 18751
spec 9138 375 9139
spec 18752 5 18753
spec 1697 5 3448
mp 985 18755 3448
mp 18746 18754 18756
= 1737 375
imp 18758 89
all 18759
imp 18760 89
= 18269 1736
imp 18762 89
all 18763
imp 18764 89
imp 18066 18314
imp 18765 18766
spec 18328 5329 18329
spec 18767 5 18768
= 18269 69
imp 18770 89
all 18771
imp 18772 89
imp 142 18773
imp 138 18774
spec 18357 1 18358
spec 176 5 18776
spec 18775 1 18777
mp 129 18778 3448
mp 129 18779 3448
mp 18761 18769 18780
mp 1633 3448 3448
intro 18782
intro 18783
mp 1639 3448 18784
intro 18785
dne 18786
mp 1633 18781 18787
mp 18742 18757 18788
mp 10765 10766 18789
intro 18790
mp 221 16886 18791
intro 18792
intro 18793
gen 18794
gen 18795
mp 1702 18738 18796
intro 18797
+ 2417 1
= 18799 375
imp 18800 89
all 18801
imp 18802 89
= 7 2417
imp 18804 89
all 18805
imp 18806 89
= 190 9023
imp 18808 89
all 18809
imp 18810 89
= 10872 5
imp 18812 89
all 18813
imp 18814 89
imp 18815 207
imp 18811 18816
s 55
spec 10842 18818 10843
spec 18817 5329 18819
= 214 18818
imp 17688 207
spec 131 214 3448
spec 18822 18818 18823
= 1 2417
= 2417 1
= 2417 214
refl 18818
law 18828
subst 18827 55 1 7810 18829
subst 18826 214 10742 17705 18830
subst 18826 10742 252 17690 18831
subst 18825 18818 252 18832 18829
subst 17688 252 18818 18833 17706
mp 18821 18824 18834
mp 18807 18820 18835
= 10872 1736
imp 18837 89
all 18838
imp 18839 89
imp 18066 18815
imp 18840 18841
+ 787 1
= 18843 17
imp 18844 89
all 18845
imp 18846 89
= 18843 5
imp 18848 89
all 18849
imp 18850 89
imp 129 18851
imp 18847 18852
all 18853
spec 146 18818 3448
spec 18854 5329 18855
spec 18842 5329 18856
= 10872 69
imp 18858 89
all 18859
imp 18860 89
imp 129 18861
imp 261 18862
imp 985 18863
spec 10889 1 10890
spec 10888 1 18865
spec 18864 1 18866
mp 972 18867 3448
spec 6972 1 6977
mp 1828 18869 6979
mp 972 18870 3448
mp 265 18868 18871
mp 107 18872 10925
mp 18803 18857 18873
= 375 1
imp 18875 18066
spec 131 5329 3448
spec 18876 5329 18877
mp 13012 18878 13015
mp 1625 18874 18879
mp 18803 18836 18880
intro 18881
gen 18882
mp 1698 18798 18883
intro 18884
= 1681 8828
imp 18886 89
all 18887
imp 18888 89
s 13918
+ 18890 1
= 18891 9539
imp 18892 89
all 18893
imp 18894 89
+ 9539 1
= 18896 5
imp 18897 89
all 18898
imp 18899 89
= 18891 5
imp 18901 89
all 18902
imp 18903 89
imp 18900 18904
imp 18895 18905
* 548 148
s 18907
+ 18908 1
= 18909 17
imp 18910 89
all 18911
imp 18912 89
= 18909 5
imp 18914 89
all 18915
imp 18916 89
imp 129 18917
imp 18913 18918
all 18919
s 169
spec 146 18921 3448
spec 18920 7266 18922
spec 18906 70 18923
+ 167 51
+ 18925 1
= 18926 8828
imp 18927 89
all 18928
imp 18929 89
= 1681 18925
imp 18931 89
all 18932
imp 18933 89
+ 13918 51
= 18891 18935
imp 18936 89
all 18937
imp 18938 89
+ 18935 1
= 18940 5
imp 18941 89
all 18942
imp 18943 89
imp 18944 18904
imp 18939 18945
+ 169 51
spec 18920 18947 18922
spec 18946 7266 18948
= 18921 18947
= 1680 1
imp 18951 18904
spec 131 18921 3448
spec 18952 18947 18953
+ 51 5537
= 1 18925
= 18925 1
+ 5537 51
+ 1379 1
+ 1 1379
= 18959 18960
spec 15 5537 3448
spec 18961 51 18962
= 18925 10742
refl 18947
law 18965
subst 18964 169 5537 6518 18966
subst 18957 18958 18955 18963 18967
subst 18956 18947 18955 18968 18966
s 5537
+ 1379 51
= 1 18971
= 18971 1
+ 5537 0
s 18974
+ 1379 0
s 18976
= 18977 214
add0 5537
law 18979
refl 18975
law 18981
subst 18978 18974 5537 18980 18982
addS 5537 0
law 18984
subst 18973 18975 18970 18983 18985
refl 18958
law 18987
subst 18972 18958 18970 18986 18988
= 1680 214
refl 18921
law 18991
subst 18990 169 5537 6518 18992
subst 18951 18970 18958 18989 18993
subst 18951 18958 18955 18963 18994
subst 18951 18955 18947 18969 18995
mp 18950 18954 18996
mp 18934 18949 18997
+ 167 17
+ 18999 1
= 19000 8828
imp 19001 89
all 19002
imp 19003 89
= 18926 18999
imp 19005 89
all 19006
imp 19007 89
+ 13918 133
= 18940 19009
imp 19010 89
all 19011
imp 19012 89
+ 19009 1
= 19014 5
imp 19015 89
all 19016
imp 19017 89
imp 19018 18944
imp 19013 19019
+ 18907 51
+ 19021 1
= 19022 17
imp 19023 89
all 19024
imp 19025 89
= 19022 5
imp 19027 89
all 19028
imp 19029 89
imp 129 19030
imp 19026 19031
all 19032
+ 169 5
spec 146 18947 3448
spec 19033 19034 19035
spec 19020 7266 19036
= 168 167
imp 19038 89
all 19039
imp 19040 89
+ 13918 1
= 19042 13918
imp 19043 89
all 19044
imp 19045 89
+ 13918 5
= 18940 19047
imp 19048 89
all 19049
imp 19050 89
imp 265 19051
imp 19046 19052
+ 18907 1
= 19054 18907
imp 19055 89
all 19056
imp 19057 89
+ 18907 17
+ 19059 1
+ 18907 5
= 19060 19061
imp 19062 89
all 19063
imp 19064 89
imp 129 19065
imp 19058 19066
all 19067
* 555 400
+ 19069 1
= 19070 133
imp 19071 89
all 19072
imp 19073 89
+ 19069 17
+ 19075 1
= 19076 156
imp 19077 89
all 19078
imp 19079 89
imp 129 19080
imp 19074 19081
all 19082
all 19083
spec 165 169 3448
spec 19084 169 19085
spec 19068 51 19086
spec 19053 5 19087
spec 107 169 3448
mp 19041 19088 19089
mp 261 19090 3448
mp 19008 19037 19091
= 19034 7266
= 18999 1
imp 19094 19018
spec 131 19034 3448
spec 19095 7266 19096
+ 5 5537
= 1 8828
= 8828 1
* 7635 5
* 7830 17
= 19102 1
+ 2416 169
+ 9022 167
= 19105 1
+ 5 169
+ 17 167
= 19108 25
refl 19107
law 19110
subst 19109 169 5537 6518 19111
+ 1 167
= 19105 19113
refl 19104
law 19115
subst 19114 2416 5 14892 19116
subst 19106 19107 19098 19112 19117
* 7830 1
+ 55 1153
= 19119 19120
spec 7821 133 7822
spec 19121 5 19122
subst 19103 19104 19098 19118 19123
= 8828 2388
= 1 7649
= 7649 1
s 16677
s 17194
= 19129 214
refl 19128
law 19131
subst 19130 16677 133 16679 19132
addS 133 0
law 19134
subst 19127 19128 319 19133 19135
refl 7647
law 19137
subst 19126 7647 319 19136 19138
subst 17661 7647 7635 7655 19139
refl 7266
law 19141
subst 19125 319 7635 19140 19142
subst 19100 19101 19098 19124 19143
subst 19099 7266 19098 19144 19142
+ 5537 5
spec 18961 5 18962
= 18999 42
refl 19034
law 19149
subst 19148 169 5537 6518 19150
subst 19094 19146 19098 19147 19151
subst 19094 19098 7266 19145 19152
mp 19093 19097 19153
mp 19004 19092 19154
mp 18930 18998 19155
mp 18889 18924 19156
= 2719 148
imp 19158 89
all 19159
imp 19160 89
= 18896 1151
imp 19162 89
all 19163
imp 19164 89
imp 142 19165
imp 19161 19166
= 4549 400
imp 19168 89
all 19169
imp 19170 89
= 18104 1118
imp 19172 89
all 19173
imp 19174 89
imp 129 19175
imp 19171 19176
all 19177
= 2698 133
imp 19179 89
all 19180
imp 19181 89
* 2697 17
+ 19183 1
= 19184 169
imp 19185 89
all 19186
imp 19187 89
imp 129 19188
imp 19182 19189
all 19190
all 19191
spec 178 319 3448
spec 19192 17 19193
spec 19178 5 19194
spec 19167 1 19195
mp 1679 19196 3448
mp 129 19197 3448
mp 18581 19157 19198
intro 19199
intro 19200
intro 19201
gen 19202
gen 19203
gen 19204
gen 19205
mp 1692 18885 19206
intro 19207
imp 1260 1665
imp 1804 19209
imp 856 19210
spec 1669 5 3448
spec 19211 1 19212
mp 852 19213 3448
= 51 5
spec 12894 5 12895
mp 985 19216 3448
subst 986 5 51 3448 5205
mp 19215 19217 19218
intro 19219
mp 1664 19214 19220
spec 18250 1 18251
mp 207 19222 3448
mp 208 19221 19223
intro 19224
intro 19225
intro 19226
gen 19227
gen 19228
mp 1675 19208 19229
intro 19230
spec 974 5 17846
mp 852 19232 3448
mp 1664 19233 3448
mp 125 3448 19234
intro 19235
intro 19236
intro 19237
intro 19238
gen 19239
gen 19240
mp 1670 19231 19241
intro 19242
= 1621 189
imp 19244 89
all 19245
imp 19246 89
= 9835 1615
imp 19248 89
all 19249
imp 19250 89
imp 19251 89
imp 19247 19252
imp 19253 89
imp 19254 89
all 19255
imp 19256 89
imp 1661 19257
all 19258
= 1621 0
imp 19260 89
all 19261
imp 19262 89
= 252 1615
imp 19264 89
all 19265
imp 19266 89
imp 19267 89
imp 19263 19268
imp 19269 89
imp 19270 89
all 19271
imp 19272 89
ind 1661
spec 19271 0 3448
mp 1608 19275 3448
intro 19276
mp 19273 19274 19277
= 1621 597
imp 19279 89
all 19280
imp 19281 89
+ 2532 1
= 19283 1615
imp 19284 89
all 19285
imp 19286 89
imp 19287 89
imp 19282 19288
imp 19289 89
imp 19290 89
all 19291
imp 19292 89
imp 1752 19293
spec 1657 5 3448
spec 19294 1 19295
mp 1640 19296 3448
mp 1655 3448 19297
intro 19298
gen 19299
mp 1660 3448 19300
intro 19301
dne 19302
intro 19303
gen 19304
mp 19259 19278 19305
mp 1662 19243 19306
intro 19307
= 18513 189
imp 19309 89
all 19310
imp 19311 89
* 10120 10120
= 9835 19313
imp 19314 89
all 19315
imp 19316 89
imp 19317 89
imp 19312 19318
imp 19319 89
spec 1653 214 3448
* 2438 2438
= 7 19322
imp 19323 89
all 19324
imp 19325 89
imp 19326 89
imp 18526 19327
imp 19328 89
= 8 18051
imp 19330 89
all 19331
imp 19332 89
= 1615 1
imp 19333 19334
imp 18526 19335
spec 235 18529 3448
spec 19336 6 19337
= 1645 5
imp 19339 89
all 19340
imp 19341 89
imp 19342 89
imp 19343 12960
spec 1611 6 3448
spec 19344 18529 19345
mp 19252 19346 3448
mp 19312 19338 19347
mp 1637 3448 3448
intro 19349
intro 19350
mp 1639 3448 19351
intro 19352
dne 19353
mp 1637 19348 19354
spec 1628 214 3448
subst 19329 18529 6 19355 19356
mp 19320 19321 19357
intro 19358
mp 1655 3448 19359
intro 19360
spec 1653 1 3448
imp 142 18066
imp 1741 19363
= 18269 17
imp 19365 89
all 19366
imp 19367 89
imp 129 18314
imp 19368 19369
all 19370
spec 146 5329 3448
spec 19371 5 19372
spec 19364 6 19373
mp 1633 19374 18787
mp 12613 19375 14299
mp 19247 3448 19376
mp 19251 19377 3448
intro 19378
mp 19254 19362 19379
intro 19380
mp 1655 3448 19381
intro 19382
mp 19252 19361 19383
intro 19384
dne 19385
intro 19386
gen 19387
gen 19388
mp 1658 19308 19389
intro 19390
spec 107 5329 3448
mp 1625 3448 19392
spec 1619 1 3448
mp 1619 19393 19394
intro 19395
gen 19396
mp 1629 19391 19397
intro 19398
s 5329
+ 19400 1579
= 19401 18529
spec 1617 1579 3448
+ 1613 14852
= 19404 1
+ 1 5329
+ 1 19406
+ 51 19407
= 1 1615
* 252 252
* 7695 7695
= 19411 1
+ 252 19406
spec 14369 19406 17682
* 1 252
+ 14902 19415
* 5 7695
+ 14877 19417
= 19418 1
+ 252 19415
+ 7695 19417
= 19421 14367
= 19417 1
+ 52 5329
+ 7896 375
+ 1 375
= 19425 19426
refl 19424
law 19428
subst 19427 52 1 7914 19429
spec 7921 1 7922
subst 19423 19424 19406 19430 19431
refl 19420
law 19433
subst 19422 19415 19406 19432 19434
+ 1 19417
= 19418 19436
= 14877 1
= 14886 1
+ 51 55
= 14889 252
refl 19440
law 19442
subst 19441 55 1 7810 19443
= 14886 17772
refl 14903
law 19446
subst 19445 1601 51 10715 19447
subst 19439 19440 252 19444 19448
spec 14904 1 14910
subst 19438 14903 252 19449 19450
refl 19416
law 19452
subst 19437 14902 252 19451 19453
subst 19419 19420 19413 19435 19454
spec 7821 1 7822
spec 7820 252 19456
subst 19412 19416 19413 19455 19457
subst 19412 19413 19408 19414 19458
* 252 214
* 7695 6
= 19461 7818
refl 19460
law 19463
subst 19462 214 252 17706 19464
* 1 6
= 1615 19466
refl 18529
law 19468
subst 19467 214 252 17706 19469
subst 19334 19460 19410 19465 19470
subst 19334 19410 19408 19459 19471
subst 19409 18529 19408 19472 19469
+ 51 5329
+ 19474 1579
+ 51 375
+ 19476 14852
= 19477 1
+ 5329 1579
+ 51 19479
+ 375 14852
+ 51 19481
= 19482 252
= 19481 1
+ 5329 1
+ 1 19485
+ 375 5
+ 5 19487
= 19488 8
= 1621 19426
spec 15 5329 3448
spec 19490 1 19491
refl 19486
law 19493
subst 19489 19485 19406 19492 19494
+ 375 8
+ 5 1621
= 19496 19497
+ 1736 8
+ 5 1737
= 19499 19500
all 19501
spec 34 5329 3448
spec 19502 1 19503
spec 19498 1 19504
subst 19484 19486 19407 19495 19505
refl 19480
law 19507
subst 19483 19479 19407 19506 19508
+ 19476 1
+ 51 1621
= 19510 19511
spec 14370 5329 14371
spec 19512 1579 19513
subst 19478 19480 19408 19509 19514
+ 1 14852
= 19404 19516
= 1613 1
+ 5329 51
spec 19490 51 19491
+ 375 51
= 1 19521
= 19521 1
+ 5329 0
s 19524
+ 375 0
s 19526
= 19527 214
add0 5329
law 19529
refl 19525
law 19531
subst 19528 19524 5329 19530 19532
addS 5329 0
law 19534
subst 19523 19525 19400 19533 19535
refl 19519
law 19537
subst 19522 19519 19400 19536 19538
subst 19518 19519 19474 19520 19539
refl 19401
law 19541
subst 19517 19400 19474 19540 19542
subst 19405 19475 19408 19515 19543
subst 19405 19408 18529 19473 19544
mp 19402 19403 19545
intro 19546
gen 19547
mp 1620 19399 19548
intro 19549
mp 207 3448 15088
intro 19551
dne 19552
intro 19553
gen 19554
gen 19555
mp 1612 19550 19556
intro 19557
+ 1595 0
= 19559 0
spec 1598 0 3448
= 19559 1
= 19559 10724
mul0 0
law 19564
refl 19559
law 19566
subst 19563 1595 0 19565 19567
subst 19562 16000 0 16002 19568
mp 19560 19561 19569
intro 19570
mp 1600 3448 19571
= 10700 1601
spec 1603 0 3448
= 10700 1
= 1 1601
refl 1601
law 19577
subst 19576 1601 51 10715 19578
subst 19575 51 1601 19579 10704
mp 19573 19574 19580
intro 19581
mp 1605 19572 19582
intro 19583
mp 1608 19558 19584
intro 19585
spec 15226 1 3448
subst 986 5 1579 3448 5205
subst 15091 1579 5 19588 17782
mp 1585 19587 19589
intro 19590
mp 15228 3448 19591
intro 19592
gen 19593
mp 1582 3448 19594
intro 19595
dne 19596
intro 19597
mp 1589 3448 19598
spec 14720 1 3448
subst 15169 1584 5 3448 15171
subst 1259 1584 1579 17782 19601
mp 1580 19600 19602
intro 19603
mp 14722 3448 19604
intro 19605
gen 19606
mp 1587 3448 19607
intro 19608
dne 19609
intro 19610
mp 1590 19599 19611
intro 19612
gen 19613
mp 1594 19586 19614
intro 19615
= 7 880
imp 19617 89
all 19618
imp 19619 89
+ 885 5
= 548 19621
imp 19622 89
all 19623
imp 19624 89
imp 19625 89
imp 19620 19626
imp 19627 89
imp 852 897
imp 897 852
imp 19630 89
imp 19629 19631
imp 19632 89
imp 19628 19633
imp 16959 19634
= 25 400
imp 19636 89
all 19637
imp 19638 89
imp 138 856
imp 19640 89
imp 2662 19641
imp 19642 89
imp 564 19643
imp 19639 19644
all 19645
= 7 9099
imp 19647 89
all 19648
imp 19649 89
+ 9104 5
= 555 19651
imp 19652 89
all 19653
imp 19654 89
imp 19655 89
imp 19650 19656
imp 19657 89
imp 8753 856
imp 19659 89
imp 8754 19660
imp 19661 89
imp 19658 19662
imp 547 19663
all 19664
imp 19646 19665
all 19666
= 7 13020
imp 19668 89
all 19669
imp 19670 89
+ 13025 5
= 548 19672
imp 19673 89
all 19674
imp 19675 89
imp 19676 89
imp 19671 19677
imp 19678 89
imp 8762 852
imp 19680 89
imp 8763 19681
imp 19682 89
imp 19679 19683
imp 16183 19684
all 19685
ind 19646
= 190 2237
imp 19688 89
all 19689
imp 19690 89
+ 2242 17
= 555 19692
imp 19693 89
all 19694
imp 19695 89
imp 19696 89
imp 19691 19697
imp 19698 89
imp 13069 125
imp 19699 19700
spec 13101 1 13102
spec 19701 51 19702
mp 19679 19703 3448
mp 13033 19704 3448
subst 856 1 51 19705 3448
mp 8770 8772 19706
intro 19707
dne 19708
intro 19709
mp 8763 3448 19710
= 25 51
imp 19712 89
all 19713
imp 19714 89
imp 142 972
imp 1449 19716
spec 13131 5 13132
spec 19717 51 19718
mp 985 19719 10899
= 134 0
imp 19721 89
all 19722
imp 19723 89
imp 112 142
imp 19724 19725
spec 16904 0 16905
spec 19726 51 19727
mp 8762 19728 3448
mp 13139 19729 13145
mp 19715 19720 19730
mp 13123 13124 19731
intro 19732
dne 19733
intro 19734
mp 19680 19711 19735
intro 19736
intro 19737
intro 19738
gen 19739
mp 19686 19687 19740
imp 7030 8784
imp 8784 7030
imp 19743 89
imp 19742 19744
imp 19745 89
imp 13196 89
imp 3252 153
imp 153 3252
imp 19749 89
imp 19748 19750
imp 19751 89
imp 13428 13185
imp 12933 19753
imp 978 19754
= 5 13434
imp 13286 19756
imp 13290 1297
imp 19758 89
imp 19757 19759
imp 19760 89
imp 304 13444
imp 13444 304
imp 19763 89
imp 19762 19764
imp 19765 89
imp 19761 19766
imp 13433 19767
imp 978 19768
all 19769
imp 452 12593
imp 12593 452
imp 19772 89
imp 19771 19773
imp 19774 89
* 17 599
= 5 19776
imp 13472 19777
imp 13476 1297
imp 19779 89
imp 19778 19780
imp 19781 89
imp 19782 13489
imp 19775 19783
imp 978 19784
all 19785
all 19786
spec 1509 17 3448
spec 19787 1 19788
spec 19770 5 19789
spec 19755 133 19790
mp 5925 19791 3448
imp 8797 3134
imp 19793 89
imp 8810 19794
imp 19795 89
imp 10472 19796
imp 12636 19797
spec 19798 1 3448
spec 13356 400 13357
mp 8793 19800 8891
mp 1529 19801 3448
mp 12604 19799 19802
mp 10438 19803 3448
mp 19752 19792 19804
= 190 1546
imp 19806 89
all 19807
imp 19808 89
+ 1551 17
= 726 19810
imp 19811 89
all 19812
imp 19813 89
imp 19814 89
imp 19809 19815
imp 19816 89
= 598 555
imp 19818 89
all 19819
imp 19820 89
= 190 10459
imp 19822 89
all 19823
imp 19824 89
+ 10464 17
= 908 19826
imp 19827 89
all 19828
imp 19829 89
imp 19830 89
imp 19825 19831
imp 19832 89
* 2532 726
s 19834
= 7 19835
imp 19836 89
all 19837
imp 19838 89
* 1 19835
+ 19840 5
= 908 19841
imp 19842 89
all 19843
imp 19844 89
imp 19845 89
imp 19839 19846
imp 19847 89
imp 19848 13245
imp 19833 19849
imp 19821 19850
= 2719 726
imp 19852 89
all 19853
imp 19854 89
* 599 908
s 19856
= 190 19857
imp 19858 89
all 19859
imp 19860 89
* 1 19857
+ 19862 17
= 2357 19863
imp 19864 89
all 19865
imp 19866 89
imp 19867 89
imp 19861 19868
imp 19869 89
* 5165 908
s 19871
= 7 19872
imp 19873 89
all 19874
imp 19875 89
* 1 19872
+ 19877 5
= 2357 19878
imp 19879 89
all 19880
imp 19881 89
imp 19882 89
imp 19876 19883
imp 19884 89
imp 19885 13294
imp 19870 19886
imp 19855 19887
all 19888
spec 13701 17 3448
spec 19889 1 19890
spec 19851 5 19891
mp 1529 19892 3448
mp 10438 19893 3448
mp 19817 19894 3448
mp 19747 19805 19895
mp 19746 3448 19896
intro 19897
gen 19898
mp 10440 10457 19899
intro 19900
dne 19901
intro 19902
intro 19903
gen 19904
intro 19905
gen 19906
mp 19667 19741 19907
spec 19646 17 19908
spec 19635 5 19909
mp 12928 19910 16992
mp 505 19911 3448
intro 19912
intro 19913
intro 19914
intro 19915
gen 19916
gen 19917
gen 19918
gen 19919
gen 19920
mp 1578 19616 19921
intro 19922
imp 3464 129
imp 19639 19924
spec 145 133 12607
spec 19925 319 19926
mp 1467 3448 3448
intro 19928
intro 19929
mp 1470 3448 19930
intro 19931
dne 19932
mp 1491 3448 3448
intro 19934
intro 19935
mp 1493 3448 19936
intro 19937
dne 19938
mp 1490 19939 3448
subst 852 5 17 19940 3448
mp 452 19933 19941
mp 399 19927 19942
mp 13354 19943 13582
intro 19944
mp 1499 3448 19945
imp 765 89
subst 986 5 17 19940 5205
mp 1470 3448 14246
intro 19949
dne 19950
= 7 597
imp 19952 89
all 19953
imp 19954 89
spec 287 133 14444
spec 230 319 14450
mp 1498 19957 3448
mp 19947 19958 3448
mp 19955 19956 19959
mp 399 19951 19960
subst 852 17 5 19948 19961
mp 304 3448 19962
intro 19963
subst 978 1 319 3448 3448
mp 1486 3448 19965
intro 19966
dne 19967
mp 304 3448 19968
intro 19969
mp 19947 19964 19970
intro 19971
dne 19972
intro 19973
mp 1500 19946 19974
intro 19975
mp 1503 3448 19976
intro 19977
spec 131 1 3448
spec 130 319 19979
imp 762 765
imp 765 762
imp 19982 89
imp 19981 19983
spec 999 319 13746
mp 978 19985 3448
mp 1486 19986 3448
mp 19981 3448 3448
intro 19988
intro 19989
mp 19984 19987 19990
intro 19991
dne 19992
* 133 597
= 59 19994
imp 19995 89
all 19996
imp 19997 89
imp 1772 762
imp 19998 19999
imp 19999 19998
imp 20001 89
imp 20000 20002
spec 13775 319 13777
mp 978 20004 3448
mp 20000 3448 3448
intro 20006
intro 20007
mp 20003 20005 20008
intro 20009
dne 20010
mp 1489 3448 3448
intro 20012
intro 20013
mp 1493 3448 20014
intro 20015
dne 20016
mp 1486 20017 3448
subst 852 5 1487 20018 3448
mp 19998 20011 20019
mp 1772 20020 3448
mp 762 19993 20021
mp 765 19980 20022
mp 1498 3448 20023
intro 20024
mp 452 19933 3448
mp 399 19927 20026
mp 13354 20027 13582
mp 1498 3448 20028
intro 20029
mp 1772 20025 20030
intro 20031
dne 20032
intro 20033
mp 1499 3448 20034
subst 986 5 1487 20018 5205
imp 5771 13767
spec 285 1 3448
spec 284 17 20038
spec 20037 319 20039
mp 452 20040 19961
subst 852 1487 5 20036 20041
mp 304 3448 20042
intro 20043
* 148 599
= 59 20045
imp 20046 89
all 20047
imp 20048 89
subst 776 1 319 3448 5151
= 8671 5
imp 20051 89
all 20052
imp 20053 89
= 2529 1
+ 17 1384
= 1 19994
= 19994 1
* 17 7635
* 133 7830
= 20060 1
+ 11340 1384
+ 11341 5840
+ 1 5840
= 20063 20064
refl 20062
law 20066
subst 20065 11340 17 11446 20067
* 133 252
+ 11341 274
= 20069 20070
* 148 8
+ 1151 1153
= 20072 20073
all 20074
spec 74 17 3448
spec 20075 51 20076
spec 20071 133 20077
subst 20061 20062 20056 20068 20078
= 19994 274
refl 1487
law 20081
subst 20080 319 7635 19140 20082
subst 20058 20059 20056 20079 20083
subst 20057 1487 20056 20084 20082
* 7635 17
* 7830 133
= 20087 1
+ 9022 384
+ 786 1243
= 20090 1
+ 17 384
+ 133 1243
= 20093 134
refl 20092
law 20095
subst 20094 384 1384 5342 20096
+ 1 1243
= 20090 20098
spec 56 17 3448
refl 20089
law 20101
subst 20099 9022 17 20100 20102
subst 20091 20092 20056 20097 20103
spec 19121 17 19122
subst 20088 20089 20056 20104 20105
= 2529 5584
refl 9662
law 20108
subst 20107 319 7635 19140 20109
subst 20055 20086 20056 20106 20110
subst 20055 20056 1487 20085 20111
= 9662 9662
= 607 2529
imp 20114 89
spec 20115 17 3448
mp 20113 20116 20109
intro 20117
subst 20054 9662 1487 20112 20118
subst 20049 319 1 20050 20119
subst 852 1487 5 20036 20120
mp 304 3448 20121
intro 20122
mp 19947 20044 20123
intro 20124
dne 20125
intro 20126
mp 1500 20035 20127
intro 20128
mp 1503 3448 20129
intro 20130
mp 1490 19978 20131
intro 20132
dne 20133
intro 20134
intro 20135
intro 20136
gen 20137
gen 20138
gen 20139
gen 20140
mp 1510 19923 20141
intro 20142
imp 282 856
imp 856 282
imp 20145 89
imp 20144 20146
imp 533 1418
all 20148
imp 404 763
imp 304 20150
all 20151
= 59 167
imp 20153 89
all 20154
imp 20155 89
imp 20156 304
imp 304 20156
imp 20158 89
imp 20157 20159
imp 20160 89
imp 20152 20161
all 20162
spec 1444 5 3448
spec 20163 1 20164
spec 1442 17 20165
mp 5922 3448 3448
intro 20167
intro 20168
mp 5924 3448 20169
intro 20170
dne 20171
spec 5921 1 20172
mp 533 20173 3448
mp 764 20174 3448
subst 533 1 133 20175 3448
mp 1178 3448 20176
intro 20177
dne 20178
intro 20179
intro 20180
gen 20181
mp 20149 20166 20182
mp 20144 3448 3448
intro 20184
intro 20185
mp 20147 20183 20186
intro 20187
dne 20188
mp 282 20189 3448
intro 20190
intro 20191
mp 1458 3448 20192
imp 7030 11052
all 7935
spec 285 17 3448
spec 20195 1 20196
spec 20194 5 20197
mp 1456 3448 3448
mp 856 20198 20199
subst 3252 64 59 18236 20200
mp 282 3448 20201
intro 20202
imp 1178 3373
spec 20195 5 20196
spec 20204 1 20205
mp 278 20206 3448
mp 282 3448 20207
intro 20208
mp 1456 20203 20209
intro 20210
dne 20211
intro 20212
mp 1459 20193 20213
intro 20214
intro 20215
gen 20216
gen 20217
gen 20218
mp 1466 20143 20219
intro 20220
imp 1388 304
imp 304 1388
imp 20223 89
imp 20222 20224
= 59 5840
imp 20226 89
all 20227
imp 20228 89
imp 20229 452
imp 452 20229
imp 20231 89
imp 20230 20232
imp 20233 89
imp 20152 20234
imp 20156 533
imp 533 20156
imp 20237 89
imp 20236 20238
imp 20239 89
imp 1420 20240
all 20241
spec 1432 5 3448
spec 20242 17 20243
spec 20235 1 20244
mp 1436 20245 3448
mp 20222 3448 3448
intro 20247
intro 20248
mp 20225 20246 20249
intro 20250
dne 20251
subst 852 69 5535 5619 3448
mp 1388 20252 20253
intro 20254
mp 1437 3448 20255
= 70 169
imp 20257 89
all 20258
imp 20259 89
imp 2035 20260
spec 284 5 20038
spec 20261 17 20262
mp 304 20263 3448
subst 852 5535 69 10950 20264
intro 20265
mp 1438 20256 20266
intro 20267
intro 20268
gen 20269
gen 20270
gen 20271
mp 1445 20221 20272
intro 20273
= 59 169
imp 20275 89
all 20276
imp 20277 89
imp 452 966
imp 304 20279
all 20280
imp 20281 89
imp 1405 20282
imp 20283 89
imp 20284 89
imp 97 20285
imp 20286 89
= 55 133
imp 20288 89
all 20289
imp 20290 89
imp 533 966
imp 452 20292
all 20293
imp 20294 89
imp 20291 20295
imp 20296 89
imp 20297 89
imp 1405 20298
imp 20299 89
= 59 1243
imp 20301 89
all 20302
imp 20303 89
* 148 51
= 59 20305
imp 20306 89
all 20307
imp 20308 89
imp 20304 20309
imp 20156 20310
imp 20300 20311
= 55 148
imp 20313 89
all 20314
imp 20315 89
imp 404 966
imp 533 20317
all 20318
imp 20319 89
imp 20316 20320
imp 20321 89
imp 20322 89
imp 20291 20323
imp 20324 89
= 59 11340
imp 20326 89
all 20327
imp 20328 89
imp 1383 20329
imp 1388 20330
imp 20325 20331
all 20332
imp 1364 533
imp 404 20334
all 20335
imp 20336 89
imp 1356 20337
imp 20338 89
imp 20339 89
imp 1360 20340
imp 20341 89
imp 1378 1388
imp 1383 20343
imp 20342 20344
all 20345
all 20346
spec 1395 1 3448
spec 1394 5 20348
spec 20347 51 20349
spec 20333 17 20350
spec 20312 1 20351
spec 1416 1 3448
spec 1415 5 20353
mp 1420 20354 3448
mp 20287 20352 20355
= 2388 70
spec 20276 17 3448
subst 4352 70 2388 5588 4354
mp 20357 20358 20359
intro 20360
mp 20278 20356 20361
mp 1424 20362 3448
subst 852 11340 17 11446 20363
intro 20364
mp 1425 3448 20365
spec 20037 5 20039
mp 452 20367 3448
intro 20368
mp 1426 20366 20369
intro 20370
intro 20371
gen 20372
gen 20373
gen 20374
mp 1433 20274 20375
intro 20376
spec 97 5 3448
mp 1405 3448 20378
spec 97 1 3448
mp 97 3448 20380
spec 1397 1 3448
spec 994 51 20382
spec 20148 1 3448
mp 452 20384 3448
mp 304 20385 3448
mp 763 20383 20386
intro 20387
intro 20388
gen 20389
mp 1408 20381 20390
intro 20391
mp 1411 20379 20392
intro 20393
intro 20394
gen 20395
gen 20396
mp 1417 20377 20397
intro 20398
spec 92 5 3448
subst 856 5 1 3448 20400
intro 20401
gen 20402
gen 20403
mp 1398 20399 20404
intro 20405
* 133 548
= 59 20407
imp 20408 89
all 20409
imp 20410 89
= 59 13913
imp 20412 89
all 20413
imp 20414 89
* 148 555
= 59 20416
imp 20417 89
all 20418
imp 20419 89
* 148 548
= 59 20421
imp 20422 89
all 20423
imp 20424 89
imp 20425 304
imp 20420 20426
all 20427
imp 20428 89
imp 20415 20429
imp 20430 89
imp 20431 89
imp 20411 20432
imp 20433 89
imp 20434 89
all 20435
* 400 726
= 59 20437
imp 20438 89
all 20439
imp 20440 89
imp 20441 1070
all 20442
imp 20443 89
imp 304 20444
imp 20445 89
imp 20446 89
imp 20420 20447
imp 20448 89
imp 20449 89
all 20450
imp 20451 89
spec 1336 5812 3448
spec 20452 5537 20453
= 70 5840
imp 20455 89
all 20456
imp 20457 89
= 274 13913
imp 20459 89
all 20460
imp 20461 89
= 274 20407
imp 20463 89
all 20464
imp 20465 89
mp 20431 3448 3448
intro 20467
intro 20468
mp 20433 3448 20469
intro 20470
dne 20471
mp 20428 3448 3448
intro 20473
intro 20474
mp 20430 20472 20475
intro 20476
dne 20477
spec 20427 17 20478
= 1374 1374
spec 20464 400 3448
refl 1374
law 20482
mp 20480 20481 20483
intro 20484
mp 20466 20479 20485
= 1379 1379
spec 20460 148 3448
refl 1379
law 20489
mp 20487 20488 20490
intro 20491
mp 20462 20486 20492
= 274 12160
imp 20494 89
all 20495
imp 20496 89
= 70 12160
imp 20498 89
all 20499
imp 20500 89
imp 856 3252
imp 1178 20502
all 7036
spec 860 17 3448
spec 20504 5 20505
spec 20503 5840 20506
= 274 20421
imp 20508 89
all 20509
imp 20510 89
= 274 20416
imp 20512 89
all 20513
imp 20514 89
* 400 555
= 59 20516
imp 20517 89
all 20518
imp 20519 89
imp 20520 452
imp 20441 20521
= 70 20421
imp 20523 89
all 20524
imp 20525 89
all 20522
imp 20527 89
imp 20526 20528
= 70 20416
imp 20530 89
all 20531
imp 20532 89
imp 20529 89
imp 20534 89
imp 20533 20535
mp 20534 3448 3448
intro 20537
intro 20538
mp 20536 3448 20539
intro 20540
dne 20541
mp 20527 3448 3448
intro 20543
intro 20544
mp 20529 20542 20545
intro 20546
dne 20547
spec 20522 17 20548
mp 20515 20549 3448
mp 20511 20550 3448
mp 278 20507 20551
= 59 12162
imp 20553 89
all 20554
imp 20555 89
* 6208 1
= 20557 1118
imp 20558 89
all 20559
imp 20560 89
imp 852 20561
* 6219 1
= 20563 1976
imp 20564 89
all 20565
imp 20566 89
imp 852 20567
all 20568
spec 1345 133 3448
spec 20569 1 20570
spec 20562 148 20571
imp 3630 1364
imp 3794 20573
= 1120 548
imp 20575 89
all 20576
imp 20577 89
all 20574
imp 20579 89
imp 20578 20580
imp 20581 89
imp 20582 89
imp 11101 20583
mp 20582 3448 3448
intro 20585
intro 20586
mp 20584 3448 20587
intro 20588
dne 20589
mp 20579 3448 3448
intro 20591
intro 20592
mp 20581 20590 20593
intro 20594
dne 20595
spec 20574 1 20596
= 5593 20416
imp 20598 89
all 20599
imp 20600 89
imp 20561 852
imp 16267 20602
imp 4491 89
imp 20567 852
imp 20604 20605
all 20606
spec 1351 133 3448
spec 20607 1 20608
spec 20603 548 20609
mp 12653 20610 3448
= 1 1151
subst 20612 274 5 3448 8039
mp 20533 3448 3448
intro 20614
intro 20615
mp 20536 3448 20616
intro 20617
dne 20618
subst 20441 5 274 20613 20619
mp 20601 20611 20620
mp 3630 20597 20621
= 5593 20421
imp 20623 89
all 20624
imp 20625 89
spec 20603 400 20609
mp 12653 20627 3448
mp 20526 3448 3448
intro 20629
intro 20630
mp 20529 20542 20631
intro 20632
dne 20633
subst 20520 5 274 20613 20634
mp 20626 20628 20635
mp 1364 20622 20636
mp 404 20572 20637
subst 20556 274 5 3448 20638
mp 20501 20552 20639
mp 20497 3448 20640
intro 20641
gen 20642
mp 855 20493 20643
intro 20644
dne 20645
mp 20458 3448 20646
intro 20647
gen 20648
mp 20436 20454 20649
intro 20650
dne 20651
mp 1388 3448 20652
intro 20653
= 1 1384
= 5584 0
spec 49 17 3448
subst 20656 0 5 14041 20657
refl 5535
law 20659
subst 20655 5535 0 20658 20660
spec 102 1 3448
subst 852 0 5535 20661 20662
mp 1388 3448 20663
intro 20664
mp 1719 20654 20665
intro 20666
dne 20667
intro 20668
intro 20669
intro 20670
gen 20671
gen 20672
gen 20673
gen 20674
gen 20675
mp 1396 20406 20676
intro 20677
spec 276 1 3448
= 148 214
imp 20680 89
all 20681
spec 219 133 3448
mp 12653 20683 3448
= 169 17
= 13909 241
* 133 214
= 13912 20687
= 167 133
imp 20688 20689
spec 13923 17 13924
spec 20690 1 20691
= 13927 274
* 167 400
= 20694 1
* 5520 17
= 20696 1
spec 7781 17 7782
subst 20697 167 1379 20698 3448
* 5 5840
= 1 20696
* 12160 17
= 20702 1
* 148 1374
= 20704 1
* 5537 148
spec 13980 148 13981
= 20694 7780
refl 5849
law 20709
subst 20708 169 5537 6518 20710
= 1 20694
spec 13989 148 13990
subst 20712 5849 5844 20713 20710
subst 20705 5849 20706 20711 20714
subst 20705 20706 20700 20707 20715
* 148 6208
= 20717 1153
spec 7781 5 7782
refl 5859
law 20720
subst 20718 1151 5812 20719 20721
* 12160 1
* 148 1120
= 20723 20724
spec 5829 148 5830
spec 20725 5 20726
subst 20703 5859 5844 20722 20727
subst 20703 5844 20700 20716 20728
= 20696 2388
refl 5793
law 20731
subst 20730 1243 5840 13947 20732
subst 20697 5841 20700 20729 20733
subst 20701 5793 20700 20734 20732
subst 20695 20706 20700 20707 20711
subst 20695 20700 5793 20735 20736
subst 20695 5793 1379 20699 20737
subst 20693 148 214 3448 20738
mp 20686 20692 20739
mp 20685 3448 20740
intro 20741
gen 20742
mp 20682 20684 20743
intro 20744
dne 20745
mp 849 20679 20746
intro 20747
mp 278 3448 20748
intro 20749
gen 20750
mp 1341 3448 20751
intro 20752
dne 20753
intro 20754
intro 20755
gen 20756
gen 20757
gen 20758
mp 1352 20678 20759
intro 20760
* 1243 1
= 20762 167
imp 20763 89
all 20764
imp 20765 89
spec 20764 1 3448
mp 1339 20767 5877
intro 20768
mp 20766 3448 20769
intro 20770
gen 20771
mp 851 3448 20772
intro 20773
dne 20774
intro 20775
gen 20776
gen 20777
gen 20778
mp 1346 20761 20779
intro 20780
imp 404 1070
all 20782
imp 20783 89
imp 304 20784
imp 20785 89
imp 20786 89
imp 533 20787
imp 20788 89
imp 20789 89
all 20790
imp 20791 89
imp 12928 20792
imp 897 1331
all 20794
spec 1334 5 3448
spec 20795 5 20796
spec 20793 1 20797
mp 12924 20798 13727
gen 20799
gen 20800
mp 1337 20781 20801
intro 20802
= 25 319
imp 20804 89
all 20805
imp 20806 89
imp 20807 1331
all 20808
all 20809
imp 1334 20810
all 20811
imp 8762 1331
all 20813
all 20814
ind 1334
imp 452 1007
all 20817
imp 20818 89
imp 92 20819
imp 20820 89
imp 20821 89
imp 304 20822
imp 20823 89
spec 1329 1 3448
imp 18254 89
all 20826
imp 20827 89
imp 452 452
imp 304 20829
all 20830
imp 20831 89
imp 20828 20832
imp 20833 89
imp 20834 89
imp 852 20835
imp 20836 89
spec 1005 5 3448
mp 8762 20838 3448
subst 986 5 0 20839 5205
spec 1015 1 3448
subst 20837 0 5 20840 20841
mp 20824 20825 20842
intro 20843
intro 20844
gen 20845
gen 20846
mp 20815 20816 20847
imp 1031 776
= 1034 17
imp 20850 89
all 20851
imp 20852 89
imp 20853 89
imp 459 20854
imp 20855 89
imp 529 20856
imp 20857 89
imp 20849 20858
imp 20859 89
imp 20860 89
all 20861
spec 1067 5 15282
imp 1322 89
all 20864
imp 20865 89
imp 1204 89
all 20867
imp 19639 1331
= 25 548
imp 20870 89
all 20871
imp 20872 89
imp 20873 1331
all 20874
spec 20875 1 3448
spec 20869 17 20876
= 134 597
imp 20878 89
all 20879
imp 20880 89
spec 16830 319 16832
mp 20857 3448 3448
intro 20883
intro 20884
mp 20859 3448 20885
intro 20886
dne 20887
mp 529 20888 16233
mp 459 3448 3448
intro 20890
intro 20891
mp 20855 20889 20892
intro 20893
dne 20894
mp 459 20882 20895
mp 20881 20896 3448
mp 19955 19956 20897
mp 399 20877 20898
imp 1364 1188
all 20900
imp 20901 89
imp 533 20902
imp 20903 89
imp 20904 89
imp 404 20905
imp 20906 89
imp 20907 89
all 20908
imp 20909 89
spec 20908 1 3448
imp 1944 13809
+ 1120 133
= 20913 148
imp 20914 89
all 20915
imp 20916 89
imp 20917 89
imp 804 20918
imp 20919 89
imp 1950 20920
imp 20921 89
imp 20912 20922
imp 20923 89
imp 1364 304
imp 533 20925
all 20926
imp 20927 89
imp 404 20928
imp 20929 89
imp 20930 89
imp 452 20931
imp 20932 89
imp 20933 20907
imp 20924 20934
imp 4491 16168
= 15805 400
imp 20937 89
all 20938
imp 20939 89
imp 20940 89
imp 719 20941
imp 20942 89
imp 3618 20943
imp 20944 89
imp 20936 20945
imp 20946 89
imp 3630 304
imp 452 20948
all 20949
imp 20950 89
imp 1364 20951
imp 20952 89
imp 20953 89
imp 304 20954
imp 20955 89
imp 3630 20925
all 20957
imp 20958 89
imp 404 20959
imp 20960 89
imp 20961 89
imp 1364 20962
imp 20963 89
imp 20956 20964
imp 20947 20965
all 20966
imp 4586 1297
= 15853 133
imp 20969 89
all 20970
imp 20971 89
imp 20972 89
imp 2620 20973
imp 20974 89
imp 3782 20975
imp 20976 89
imp 20968 20977
imp 20978 89
imp 3794 304
imp 452 20980
all 20981
imp 20982 89
imp 3630 20983
imp 20984 89
imp 20985 89
imp 304 20986
imp 20987 89
imp 3794 1079
all 20989
imp 20990 89
imp 452 20991
imp 20992 89
imp 20993 89
imp 3630 20994
imp 20995 89
imp 20988 20996
imp 20979 20997
all 20998
all 20999
spec 1327 133 3448
spec 21000 17 21001
spec 20967 5 21002
spec 20935 1 21003
mp 1314 21004 3448
mp 1204 21005 3448
mp 1322 20911 21006
intro 21007
mp 20910 3448 21008
intro 21009
gen 21010
mp 20868 20899 21011
intro 21012
dne 21013
mp 20866 3448 21014
intro 21015
gen 21016
mp 20862 20863 21017
intro 21018
dne 21019
mp 1331 3448 21020
intro 21021
subst 20837 0 5 14041 20841
mp 20824 20825 21023
intro 21024
mp 1331 3448 21025
intro 21026
mp 1719 21022 21027
intro 21028
dne 21029
intro 21030
gen 21031
gen 21032
intro 21033
gen 21034
mp 20812 20848 21035
mp 1335 20803 21036
intro 21037
imp 404 20925
all 21039
imp 21040 89
imp 404 21041
imp 21042 89
imp 21043 89
imp 533 21044
imp 21045 89
imp 21046 20907
imp 1364 1070
all 21048
imp 21049 89
imp 304 21050
imp 21051 89
imp 21052 89
imp 404 21053
imp 21054 89
imp 452 20925
all 21056
imp 21057 89
imp 404 21058
imp 21059 89
imp 21060 89
imp 304 21061
imp 21062 89
imp 21055 21063
all 21064
spec 1090 17 3448
spec 21065 133 21066
spec 21047 1 21067
= 1129 16802
imp 21069 89
all 21070
imp 21071 89
imp 21072 89
all 21073
imp 21074 89
= 15487 16303
imp 21076 89
all 21077
imp 21078 89
imp 21079 89
all 21080
imp 21081 89
imp 20933 21046
imp 21082 21083
= 16414 16462
imp 21085 89
all 21086
imp 21087 89
imp 21088 89
all 21089
imp 21090 89
imp 404 20948
all 21092
imp 21093 89
imp 1364 21094
imp 21095 89
imp 21096 89
imp 533 21097
imp 21098 89
imp 21099 20956
imp 21091 21100
all 21101
+ 148 15882
= 21103 16329
imp 21104 89
all 21105
imp 21106 89
imp 21107 89
all 21108
imp 21109 89
imp 533 20980
all 21111
imp 21112 89
imp 3630 21113
imp 21114 89
imp 21115 89
imp 452 21116
imp 21117 89
imp 21118 20988
imp 21110 21119
all 21120
all 21121
spec 1209 133 3448
spec 21122 5 21123
spec 21102 17 21124
spec 21084 1 21125
imp 1944 1032
= 1964 148
imp 21128 89
all 21129
imp 21130 89
imp 21131 89
imp 1252 21132
imp 21133 89
imp 1950 21134
imp 21135 89
imp 21127 21136
imp 21137 89
= 16446 16303
imp 21139 89
all 21140
imp 21141 89
imp 21142 89
all 21143
imp 21144 89
imp 21138 21145
spec 15674 133 15675
spec 21146 5 21147
mp 1314 21148 3448
mp 21075 21126 21149
mp 1204 21150 3448
mp 1196 21068 21151
intro 21152
intro 21153
gen 21154
gen 21155
gen 21156
gen 21157
mp 1328 21038 21158
intro 21159
+ 169 1
= 21161 148
imp 21162 89
imp 1215 21163
imp 21164 89
imp 21165 89
all 21166
imp 21167 89
imp 529 21168
imp 21169 89
imp 15684 21170
imp 21171 89
imp 21172 89
all 21173
imp 14664 89
imp 459 21175
imp 21176 89
imp 21177 89
all 21178
imp 21179 89
imp 261 21180
imp 21181 89
imp 1233 21182
imp 21183 89
imp 21184 89
all 21185
imp 21186 89
spec 1241 17 3448
spec 21187 5 21188
= 1152 15644
imp 21190 89
all 21191
imp 21192 89
imp 21193 89
all 21194
imp 21195 89
spec 21194 1 3448
+ 133 5285
= 16729 21198
spec 1286 0 3448
= 1106 1
+ 169 17
= 21202 1
* 133 0
+ 148 21204
= 1 21205
= 21205 1
= 21205 149
refl 21198
law 21209
subst 21208 5285 0 5287 21210
subst 21207 16677 133 16679 21211
subst 21206 21198 133 21212 21210
= 168 400
imp 21214 89
imp 1252 21215
imp 21216 89
imp 21217 89
all 21218
imp 21219 89
imp 395 21220
imp 21221 89
imp 15970 21222
imp 21223 89
imp 1296 5277
= 15704 400
imp 21226 89
all 21227
imp 21228 89
imp 21229 89
imp 1215 21230
imp 21231 89
imp 395 21232
imp 21233 89
imp 21225 21234
imp 21235 89
imp 21236 21162
imp 21224 21237
imp 1944 1051
= 18349 548
imp 21240 89
imp 15821 21241
imp 21242 89
imp 21243 89
all 21244
imp 21245 89
imp 1950 21246
imp 21247 89
imp 21239 21248
imp 21249 89
imp 1944 3020
= 1964 548
imp 21252 89
all 21253
imp 21254 89
imp 21255 89
imp 1252 21256
imp 21257 89
imp 1950 21258
imp 21259 89
imp 21251 21260
imp 21261 89
imp 21262 1254
imp 21250 21263
all 21264
= 1216 555
imp 21266 89
imp 1215 21267
imp 21268 89
imp 21269 89
all 21270
imp 21271 89
imp 529 21272
imp 21273 89
imp 1211 21274
imp 21275 89
imp 1031 6009
= 1034 555
imp 21278 89
all 21279
imp 21280 89
imp 21281 89
imp 459 21282
imp 21283 89
imp 529 21284
imp 21285 89
imp 21277 21286
imp 21287 89
= 1017 548
imp 21288 21289
imp 21276 21290
all 21291
all 21292
spec 1282 133 3448
spec 21293 17 21294
spec 21265 1 21295
spec 21238 5 21296
mp 21172 21297 3448
mp 2011 21298 3448
subst 21203 133 21198 21213 21299
+ 2388 5
= 1 21202
= 21202 42
refl 1053
law 21304
subst 21303 70 2388 5588 21305
subst 21302 1053 21301 21306 21305
+ 5 2388
spec 7720 2388 7721
= 1106 25
refl 16729
law 21311
subst 21310 70 2388 5588 21312
subst 21201 21308 21301 21309 21313
subst 21201 21301 1053 21307 21314
subst 21201 1053 21198 21300 21315
mp 21199 21200 21316
intro 21317
mp 1288 21197 21318
intro 21319
mp 21196 3448 21320
intro 21321
gen 21322
mp 21174 21189 21323
intro 21324
dne 21325
intro 21326
gen 21327
gen 21328
gen 21329
mp 1295 21160 21330
intro 21331
imp 1296 1031
= 18306 400
imp 21334 89
imp 1252 21335
imp 21336 89
imp 21337 89
all 21338
imp 21339 89
imp 395 21340
imp 21341 89
imp 21333 21342
imp 21343 89
imp 21236 1220
imp 21344 21345
imp 395 21346
imp 21262 1257
imp 21250 21348
imp 1950 21349
all 21350
imp 21289 89
imp 459 21352
imp 21353 89
imp 21288 21354
imp 21276 21355
imp 529 21356
all 21357
all 21358
spec 1276 133 3448
spec 21359 17 21360
spec 21351 5 21361
spec 21347 1 21362
mp 529 21363 16233
mp 1227 21364 3448
mp 1045 21365 3448
mp 1018 3448 3448
intro 21367
intro 21368
mp 1020 21366 21369
intro 21370
dne 21371
mp 1018 3448 21372
intro 21373
= 481 1
spec 3 1 3448
= 481 13
= 384 2388
subst 21378 17 0 3448 5290
subst 5284 1927 0 16681 21379
refl 1017
law 21381
subst 21377 69 0 21380 21382
subst 21375 2 1 21376 21383
subst 21375 1 133 16244 21384
mp 1018 3448 21385
intro 21386
mp 1347 21374 21387
intro 21388
dne 21389
intro 21390
intro 21391
gen 21392
gen 21393
gen 21394
gen 21395
mp 1283 21332 21396
intro 21397
mp 1224 3448 3448
intro 21399
intro 21400
mp 1226 3448 21401
intro 21402
dne 21403
mp 529 21404 3448
= 481 148
imp 21406 89
imp 1302 21407
imp 21408 89
+ 5520 1
= 21410 548
imp 21411 89
imp 15821 21412
imp 21413 89
imp 1297 89
imp 4463 21415
+ 1243 5
= 21417 400
imp 21418 89
imp 547 21419
imp 21420 89
+ 5520 17
= 21422 548
imp 21423 89
imp 1529 21424
imp 21425 89
imp 16048 16087
imp 21426 21427
+ 8097 133
= 21429 555
imp 21430 89
imp 19821 21431
imp 21432 89
imp 8364 17060
imp 21434 89
imp 16063 21435
imp 21433 21436
all 21437
* 555 548
+ 21439 17
= 21440 726
imp 21441 89
imp 2284 21442
imp 21443 89
= 548 5
imp 21445 1260
imp 21446 89
imp 16084 21447
imp 21444 21448
all 21449
all 21450
spec 16111 133 16127
spec 21451 5 21452
spec 21438 1 21453
spec 21428 17 21454
mp 21421 21455 3448
mp 16031 21456 3448
mp 1297 3448 3448
intro 21458
intro 21459
mp 21416 21457 21460
intro 21461
dne 21462
subst 21414 5 17 21463 3448
intro 21464
mp 16031 21465 16143
mp 1248 3448 21466
intro 21467
gen 21468
mp 16025 3448 21469
intro 21470
dne 21471
intro 21472
mp 16026 21473 16157
intro 21474
mp 1302 21475 16165
intro 21476
mp 395 16178 3448
mp 16029 21477 21478
intro 21479
mp 1217 3448 3448
intro 21481
intro 21482
mp 1219 3448 21483
intro 21484
dne 21485
mp 1217 21480 21486
intro 21487
mp 1215 3448 3448
intro 21489
intro 21490
mp 1219 3448 21491
intro 21492
dne 21493
mp 1215 21488 21494
intro 21495
mp 1220 21496 3448
mp 21409 3448 21497
intro 21498
gen 21499
mp 1222 21405 21500
intro 21501
dne 21502
intro 21503
intro 21504
intro 21505
gen 21506
gen 21507
gen 21508
gen 21509
mp 1277 21398 21510
intro 21511
= 400 214
imp 21513 89
all 21514
spec 373 148 3448
spec 15576 148 15577
mp 5210 21517 15583
intro 16141
intro 21519
mp 1247 3448 21520
intro 21521
dne 21522
mp 804 21518 21523
mp 1950 21516 21524
= 148 17
imp 1258 89
imp 21526 21527
imp 21528 89
* 214 148
+ 21530 133
= 21531 548
imp 21532 89
imp 17629 21533
imp 21534 89
* 214 17
+ 21536 5
= 21537 548
imp 21538 89
imp 194 21539
imp 21540 89
imp 12593 8324
imp 8803 21542
spec 235 148 3448
spec 21543 17 21544
* 6 133
+ 21546 17
= 21547 555
+ 58 148
= 21549 555
imp 21550 399
imp 21548 21551
imp 18189 21552
= 598 319
imp 21554 89
all 21555
imp 21556 89
+ 2435 133
= 21558 726
+ 2651 400
= 21560 726
imp 21561 225
imp 21559 21562
imp 21557 21563
all 21564
= 2719 597
imp 21566 89
all 21567
imp 21568 89
+ 7266 148
= 21570 908
= 623 908
imp 21572 225
imp 21571 21573
imp 21569 21574
all 21575
all 21576
= 605 2357
= 608 2357
imp 21579 225
imp 21578 21580
imp 603 21581
all 21582
all 21583
all 21584
= 605 2285
= 608 2285
imp 21587 225
imp 21586 21588
imp 603 21589
all 21590
all 21591
all 21592
all 21593
spec 617 548 3448
spec 21594 1 21595
spec 21585 5 21596
spec 21577 133 21597
spec 21565 17 21598
spec 21553 148 21599
mp 194 21600 3448
mp 21538 21601 3448
mp 21532 21602 3448
mp 18348 21545 21603
= 2719 189
imp 21605 89
all 21606
imp 21607 89
* 6 400
+ 21609 148
= 21610 555
+ 58 17
= 21612 555
imp 21613 12593
imp 21611 21614
imp 21608 21615
= 4549 319
imp 21617 89
all 21618
imp 21619 89
+ 2435 400
= 21621 726
+ 2651 133
= 21623 726
imp 21624 225
imp 21622 21625
imp 21620 21626
all 21627
= 2698 597
imp 21629 89
all 21630
imp 21631 89
+ 7266 548
= 21633 908
imp 21634 21573
imp 21632 21635
all 21636
all 21637
spec 21585 133 21596
spec 21638 5 21639
spec 21628 148 21640
spec 21616 17 21641
mp 17629 21642 3448
mp 21532 21643 3448
mp 21538 21644 3448
mp 13321 21604 21645
mp 21526 3448 21646
+ 21530 5
= 21531 21648
= 7652 42
imp 21650 21526
spec 8366 5 8367
spec 21651 21530 21652
= 21610 1
= 21547 21612
subst 3020 148 17 21646 4466
refl 21537
law 21657
subst 21655 17 148 21656 21658
= 1 21547
subst 21660 21537 548 3448 21658
subst 8172 21537 21648 21659 21661
subst 21654 548 21648 21662 3448
mp 21649 21653 21663
mp 1258 21647 21664
intro 21665
intro 21666
mp 21538 3448 3448
intro 21668
intro 21669
mp 21540 3448 21670
intro 21671
dne 21672
mp 21538 21667 21673
intro 21674
mp 194 3448 3448
intro 21676
intro 21677
mp 21540 3448 21678
intro 21679
dne 21680
mp 194 21675 21681
intro 21682
+ 5584 17
= 21684 555
imp 21685 89
imp 9125 21686
imp 21687 89
subst 21688 400 214 3448 3448
mp 21541 21683 21689
intro 21690
mp 21532 3448 3448
intro 21692
intro 21693
mp 21534 3448 21694
intro 21695
dne 21696
mp 21532 21691 21697
intro 21698
mp 17629 3448 3448
intro 21700
intro 21701
mp 21534 3448 21702
intro 21703
dne 21704
mp 17629 21699 21705
intro 21706
+ 7780 148
= 21708 555
imp 21709 89
imp 13577 21710
imp 21711 89
subst 21712 400 214 3448 3448
mp 21535 21707 21713
mp 21529 3448 21714
intro 21715
gen 21716
mp 21515 21525 21717
intro 21718
dne 21719
intro 21720
intro 21721
gen 21722
gen 21723
gen 21724
gen 21725
gen 21726
gen 21727
mp 1270 21512 21728
intro 21729
= 1017 148
imp 21731 89
imp 459 21732
imp 21733 89
imp 21734 89
all 21735
imp 21736 89
imp 21737 89
all 21738
imp 21739 89
imp 265 21740
spec 1029 5 3448
spec 21741 1 21742
mp 265 21743 17452
imp 21174 89
imp 1257 89
all 21746
imp 21747 89
imp 395 21748
imp 21749 89
imp 15703 21750
imp 21751 89
imp 21752 89
all 21753
imp 21754 89
spec 21753 5 3448
imp 1220 21344
imp 1257 21250
all 21758
imp 21354 21276
all 21760
all 21761
spec 1231 133 3448
spec 21762 17 21763
spec 21759 5 21764
spec 21757 1 21765
mp 1021 21766 3448
mp 1227 21756 21767
intro 21768
mp 21755 3448 21769
intro 21770
gen 21771
mp 1023 3448 21772
intro 21773
dne 21774
mp 21745 3448 21775
intro 21776
gen 21777
mp 1026 21744 21778
intro 21779
dne 21780
mp 1240 3448 21781
intro 21782
imp 212 15943
+ 10907 1
= 21785 17
imp 21786 89
imp 415 21787
imp 21788 89
imp 21789 89
all 21790
imp 21791 89
imp 265 21792
imp 21793 89
imp 21784 21794
imp 21795 89
spec 1238 0 3448
mp 21784 3448 15992
spec 4258 1 4259
mp 265 21799 3448
mp 4256 21800 17067
intro 21801
dne 21802
intro 21803
mp 21793 21798 21804
intro 21805
mp 21796 21797 21806
intro 21807
mp 1240 3448 21808
intro 21809
mp 213 21783 21810
intro 21811
dne 21812
gen 21813
gen 21814
mp 1242 21730 21815
intro 21816
= 252 189
imp 21818 89
all 21819
imp 21820 89
imp 207 265
imp 21821 21822
spec 6975 214 6976
spec 21823 17 21824
spec 15579 1 15580
mp 112 21826 10847
mp 256 21825 21827
mp 1020 3448 20892
intro 21829
dne 21830
mp 459 21828 21831
mp 529 4428 21832
mp 4427 21833 4460
intro 21834
dne 21835
intro 21836
mp 1211 3448 21837
spec 1221 1 3448
mp 1021 21839 3448
intro 21840
intro 21841
mp 1224 21838 21842
intro 21843
intro 21844
gen 21845
gen 21846
gen 21847
gen 21848
mp 1232 21817 21849
intro 21850
spec 1116 1 3448
spec 1115 5 21852
= 2045 15336
imp 21854 89
all 21855
imp 21856 89
imp 21857 89
all 21858
imp 21859 89
+ 148 70
= 15335 21861
imp 21862 89
all 21863
imp 21864 89
imp 21865 89
all 21866
imp 21867 89
= 15604 15424
imp 21869 89
all 21870
imp 21871 89
imp 21872 89
all 21873
imp 21874 89
= 15461 1917
imp 21876 89
all 21877
imp 21878 89
imp 21879 89
all 21880
imp 21881 89
= 15604 1917
imp 21883 89
all 21884
imp 21885 89
imp 21886 89
all 21887
imp 21888 89
imp 21882 21889
imp 21875 21890
= 15623 1163
imp 21892 89
all 21893
imp 21894 89
imp 21895 89
all 21896
imp 21897 89
imp 1161 15630
imp 21898 21899
all 21900
spec 1149 1 3448
spec 1148 5 21902
spec 21901 17 21903
spec 21891 0 21904
imp 21882 15431
spec 1173 1 3448
spec 1172 17 21907
spec 21906 5 21908
= 70 400
imp 21910 89
all 21911
imp 21912 89
imp 16302 21882
imp 21913 21914
= 274 548
imp 21916 89
all 21917
imp 21918 89
imp 16461 1161
imp 21919 21920
all 21921
spec 1183 1 3448
spec 1182 133 21923
spec 21922 17 21924
spec 21915 5 21925
mp 1193 3448 3448
intro 21927
intro 21928
mp 1195 3448 21929
intro 21930
dne 21931
mp 533 3448 3448
intro 21933
intro 21934
mp 1192 21932 21935
intro 21936
dne 21937
mp 533 21926 21938
mp 1128 21939 3448
mp 2053 21909 21940
mp 21868 21905 21941
spec 1186 1 3448
spec 1185 17 21943
intro 13797
mp 1195 3448 21945
intro 21946
dne 21947
mp 452 21944 21948
mp 21860 21942 21949
mp 15343 21853 21950
mp 304 3448 21951
mp 533 3448 21938
imp 1364 452
imp 404 21954
all 21955
imp 21956 89
imp 21913 21957
imp 21958 89
imp 21959 89
imp 5771 21960
mp 21959 3448 3448
intro 21962
intro 21963
mp 21961 3448 21964
intro 21965
dne 21966
mp 21956 3448 3448
intro 21968
intro 21969
mp 21958 21967 21970
intro 21971
dne 21972
spec 21955 1 21973
+ 400 69
= 21975 15336
imp 21976 89
all 21977
imp 21978 89
imp 21979 89
all 21980
imp 21981 89
spec 1115 133 21852
= 21975 21861
imp 21984 89
all 21985
imp 21986 89
imp 21987 89
all 21988
imp 21989 89
+ 548 169
= 21991 15424
imp 21992 89
all 21993
imp 21994 89
imp 21995 89
all 21996
imp 21997 89
= 21991 1917
imp 21999 89
all 22000
imp 22001 89
imp 22002 89
all 22003
imp 22004 89
imp 21882 22005
imp 21998 22006
+ 555 1151
= 22008 1163
imp 22009 89
all 22010
imp 22011 89
imp 22012 89
all 22013
imp 22014 89
= 22008 1154
imp 22016 89
all 22017
imp 22018 89
imp 22019 89
all 22020
imp 22021 89
imp 1161 22022
imp 22015 22023
all 22024
spec 1148 133 21902
spec 22025 17 22026
spec 22007 0 22027
= 2045 16587
imp 22029 89
all 22030
imp 22031 89
imp 22032 89
all 22033
imp 22034 89
spec 21906 133 21908
= 70 548
imp 22037 89
all 22038
imp 22039 89
imp 16421 21882
imp 22040 22041
= 274 555
imp 22043 89
all 22044
imp 22045 89
imp 16288 1161
imp 22046 22047
all 22048
spec 1182 148 21923
spec 22049 17 22050
spec 22042 133 22051
mp 404 22052 3448
imp 16326 16400
spec 16480 133 16481
spec 22054 17 22055
mp 1986 22056 3448
mp 21082 22053 22057
mp 22035 22036 22058
mp 21990 22028 22059
mp 452 21944 3448
mp 21860 22060 22061
mp 21982 21983 22062
mp 533 21974 22063
mp 404 22064 3448
intro 22065
intro 22066
gen 22067
mp 1198 21953 22068
intro 22069
mp 1201 21952 22070
intro 22071
intro 22072
intro 22073
gen 22074
gen 22075
gen 22076
gen 22077
mp 1210 21851 22078
intro 22079
= 1152 15612
imp 22081 89
all 22082
imp 22083 89
imp 22084 89
all 22085
imp 22086 89
+ 17 21204
= 22088 1107
imp 22089 89
all 22090
imp 22091 89
spec 22085 0 3448
= 16728 15336
spec 22090 1 3448
= 22088 1
= 169 1
+ 0 169
= 1 22098
= 22098 1
+ 0 2388
spec 3 2388 3448
= 22098 2
refl 15336
law 22104
subst 22103 70 2388 5588 22105
subst 22100 22101 2388 22102 22106
subst 22099 15336 2388 22107 22105
subst 22097 2388 15336 22108 5588
subst 4352 70 5 3448 4354
subst 1259 70 15336 22109 22110
= 22088 25
refl 16728
law 22113
subst 22112 5285 0 5287 22114
subst 22096 7726 5 7731 22115
subst 22096 5 15336 22111 22116
mp 22094 22095 22117
intro 22118
mp 22092 22093 22119
intro 22120
mp 22087 3448 22121
intro 22122
gen 22123
mp 851 3448 22124
intro 22125
dne 22126
intro 22127
gen 22128
gen 22129
mp 1187 22080 22130
intro 22131
= 16414 15835
imp 22133 89
all 22134
imp 22135 89
imp 22136 89
all 22137
imp 22138 89
+ 548 15882
+ 400 6142
= 22140 22141
imp 22142 89
all 22143
imp 22144 89
imp 22145 89
all 22146
imp 22147 89
* 555 384
+ 400 22149
= 22150 15835
imp 22151 89
all 22152
imp 22153 89
spec 22146 69 3448
* 548 69
+ 148 22156
* 548 70
+ 133 22158
= 22157 22159
spec 22152 70 3448
= 22150 1
* 6219 5
+ 148 22163
* 17390 17
+ 400 22165
= 22166 1
+ 133 20563
* 17390 5
+ 148 22169
= 22170 1
* 1 17316
+ 22172 133
* 555 169
+ 148 22174
= 1 22175
= 22175 1
+ 133 22172
spec 7653 22172 7654
= 22175 149
= 22174 1
* 548 2388
* 555 5537
= 22183 1
* 1 6219
* 5 17390
= 22186 59
= 3926 12224
spec 66 548 3448
spec 22188 17 22189
refl 22185
law 22191
subst 22187 6219 17316 22190 22192
* 12168 17
* 12173 1
* 5 3926
= 22195 22196
spec 85 548 5549
spec 22197 17 22198
* 1978 17
* 12236 133
= 22201 5584
spec 22188 1 22189
refl 22200
law 22204
subst 22202 1978 12168 22203 22205
= 1 22201
* 15882 1
* 726 59
= 22208 22209
all 22210
spec 86 548 3448
spec 22211 1 22212
spec 12239 17 22213
subst 22207 22200 22182 22214 22205
subst 22184 22200 22194 22206 22215
subst 22184 22194 22185 22199 22216
subst 22184 22185 22172 22193 22217
= 22174 3926
refl 22158
law 22220
subst 22219 70 2388 5588 22221
subst 22181 22182 22172 22218 22222
refl 22159
law 22224
subst 22180 22158 22172 22223 22225
subst 22177 22178 22173 22179 22226
subst 22176 22159 22173 22227 22225
= 22170 149
= 22169 1
* 17316 1
* 133 555
* 22232 5
= 22233 1
* 17 12168
* 133 12173
= 22236 1
* 2388 548
spec 5579 548 5580
* 70 548
* 169 555
= 22241 12224
refl 22240
law 22243
subst 22242 70 2388 5588 22244
= 1 22241
spec 5562 548 5598
subst 22246 22240 22235 22247 22244
subst 22237 22240 22238 22245 22248
subst 22237 22238 22172 22239 22249
* 17 1978
* 133 12236
= 22252 274
refl 22251
law 22254
subst 22253 1978 12168 22203 22255
* 22232 1
* 133 3926
= 22257 22258
spec 5596 548 5597
spec 22259 1 22260
subst 22234 22251 22235 22256 22261
subst 22234 22235 22172 22250 22262
= 22169 64
refl 20563
law 22265
subst 22264 6219 17316 22190 22266
subst 22230 22231 22172 22263 22267
refl 22168
law 22269
subst 22229 20563 22172 22268 22270
subst 22171 22178 22173 22179 22271
subst 22171 22173 22159 22228 22272
+ 148 64
= 15487 22274
= 1 17390
refl 6219
law 22277
subst 22276 6219 400 3448 22278
subst 22275 400 6219 22279 17299
subst 17296 22168 22159 22273 22280
subst 17323 1121 22159 22281 3448
+ 400 2388
= 22166 22283
refl 22164
law 22285
subst 22284 6219 400 3448 22286
subst 22167 1119 22159 22282 22287
* 5 17316
+ 22289 148
= 1 22166
+ 148 22289
spec 7846 22289 7847
= 22166 3031
= 22165 1
* 17316 5
* 22232 17
= 22297 1
* 17 12180
* 133 12187
= 22300 1
* 5535 548
spec 5608 548 5609
* 69 548
* 384 555
= 22305 12224
refl 22304
law 22307
subst 22306 69 5535 5619 22308
= 1 22305
spec 5648 548 5649
subst 22310 22304 22299 22311 22308
subst 22301 22304 22302 22309 22312
subst 22301 22302 22289 22303 22313
* 17 1976
* 555 17
* 133 22316
= 22317 274
spec 22188 5 22189
refl 22315
law 22320
subst 22318 1976 12180 22319 22321
spec 22259 5 22260
subst 22298 22315 22299 22322 22323
subst 22298 22299 22289 22314 22324
= 22165 2388
refl 22163
law 22327
subst 22326 6219 17316 22190 22328
subst 22295 22296 22289 22325 22329
subst 22294 22163 22289 22330 22286
subst 22167 22292 22290 22293 22331
subst 22291 22164 22290 22332 22286
= 22150 3031
= 22149 1
* 548 5535
* 555 1384
= 22337 1
* 5 6219
* 17 17390
= 22340 70
refl 22339
law 22342
subst 22341 6219 17316 22190 22343
* 12180 17
* 17 3926
= 12449 22346
spec 5563 548 5564
spec 22347 17 22348
* 1976 17
* 22316 133
= 22351 5584
refl 22350
law 22353
subst 22352 1976 12180 22319 22354
= 1 22351
* 22316 1
* 555 70
= 22357 22358
spec 22211 5 22212
spec 22359 17 22360
subst 22356 22350 22336 22361 22354
subst 22338 22350 22345 22355 22362
subst 22338 22345 22339 22349 22363
subst 22338 22339 22289 22344 22364
= 22149 3926
refl 22156
law 22367
subst 22366 69 5535 5619 22368
subst 22335 22336 22289 22365 22369
refl 22157
law 22371
subst 22334 22156 22289 22370 22372
subst 22162 22292 22290 22293 22373
subst 22162 22290 22164 22333 22374
subst 22162 22164 22159 22288 22375
mp 22160 22161 22376
intro 22377
mp 22154 22155 22378
intro 22379
mp 22148 3448 22380
intro 22381
gen 22382
mp 1124 3448 22383
intro 22384
dne 22385
mp 22139 3448 22386
intro 22387
gen 22388
mp 1127 3448 22389
intro 22390
dne 22391
mp 15495 3448 22392
intro 22393
gen 22394
mp 1177 3448 22395
intro 22396
dne 22397
intro 22398
intro 22399
gen 22400
gen 22401
gen 22402
gen 22403
mp 1184 22132 22404
intro 22405
spec 21080 1 3448
= 1154 1152
spec 21070 5 3448
+ 148 6208
= 1 22410
refl 1152
law 22412
subst 22411 1152 1154 3448 22413
mp 22408 22409 22414
intro 22415
mp 21072 22407 22416
intro 22417
mp 21082 3448 22418
intro 22419
gen 22420
mp 1157 3448 22421
intro 22422
dne 22423
mp 21075 3448 22424
intro 22425
gen 22426
mp 1160 3448 22427
intro 22428
dne 22429
intro 22430
gen 22431
gen 22432
gen 22433
mp 1174 22406 22434
intro 22435
= 16424 22141
imp 22437 89
all 22438
imp 22439 89
imp 22440 89
all 22441
imp 22442 89
+ 726 16347
+ 548 6234
= 22444 22445
imp 22446 89
all 22447
imp 22448 89
imp 22449 89
all 22450
imp 22451 89
* 726 154
+ 555 22453
= 22454 22141
imp 22455 89
all 22456
imp 22457 89
spec 22450 156 3448
* 555 156
+ 548 22460
* 555 25
+ 148 22462
= 22461 22463
spec 22456 25 3448
= 22454 1
+ 17391 12236
* 726 148
+ 555 22468
* 726 17
+ 22469 22470
= 22471 1
+ 400 22316
+ 22473 12236
+ 548 16092
+ 22475 22470
= 22476 1
+ 16414 22316
+ 548 22470
+ 22479 16092
= 22480 1
+ 15835 22316
+ 15883 16092
= 22483 1
+ 12187 148
+ 12224 22485
* 726 156
+ 400 22487
= 1 22488
= 22488 1
+ 12224 12187
+ 148 22491
* 5 726
* 133 726
+ 22493 22494
+ 400 22495
= 22496 1
+ 148 12187
+ 12224 22498
+ 400 22494
+ 22493 22500
+ 22493 1
= 22501 22502
spec 7846 12187 7847
refl 22499
law 22505
subst 22503 22498 22485 22504 22506
+ 400 22502
+ 22493 3031
= 22508 22509
spec 12351 12224 12352
spec 22510 12187 22511
subst 22497 22499 22486 22507 22512
= 22488 3031
= 22487 1
* 555 42
* 726 1897
= 22517 1
+ 3926 22316
+ 15882 16092
= 22520 1
+ 12224 22316
+ 22493 16092
= 22523 22502
* 1 726
= 6142 22525
spec 66 555 3448
spec 22526 17 22527
refl 22522
law 22529
subst 22524 22316 12187 22528 22530
+ 1 16092
= 22520 22532
spec 22526 1 22527
refl 22519
law 22535
subst 22533 3926 12224 22534 22536
subst 22521 22522 22491 22531 22537
* 726 8
+ 15882 6142
= 22539 22540
* 908 8
+ 16347 6234
= 22542 22543
all 22544
spec 74 555 3448
spec 22545 1 22546
spec 22541 17 22547
subst 22518 22519 22491 22538 22548
= 22487 6142
refl 22462
law 22551
subst 22550 25 42 16784 22552
subst 22515 22516 22491 22549 22553
refl 22463
law 22555
subst 22514 22462 22491 22554 22556
subst 22490 22492 22486 22513 22557
subst 22489 22463 22486 22558 22556
+ 12224 148
+ 22560 12187
+ 22493 400
+ 22562 22494
= 22563 1
+ 22562 1
= 22565 22509
* 17 908
+ 22567 5
+ 22568 1
+ 22567 8
= 22569 22570
all 22571
spec 23 12224 3448
spec 22572 148 22573
spec 22566 12187 22574
subst 22564 22499 22486 22507 22575
+ 22560 22316
+ 22562 16092
= 22578 22565
refl 22577
law 22580
subst 22579 22316 12187 22528 22581
= 22483 22532
= 15883 1
+ 148 12224
spec 7846 12224 7847
= 15883 3031
refl 15835
law 22588
subst 22587 3926 12224 22534 22589
subst 22584 22585 22560 22586 22590
refl 22482
law 22592
subst 22583 15835 22560 22591 22593
subst 22484 22577 22561 22582 22594
subst 22484 22561 22486 22576 22595
subst 22484 22486 22463 22559 22596
= 22480 22532
refl 22478
law 22599
subst 22598 16414 15835 3448 22600
subst 22481 22482 22463 22597 22601
+ 12187 400
+ 12173 22603
= 1 22480
+ 12173 400
+ 22606 12187
* 17 726
+ 22608 548
+ 22609 22494
= 22610 1
+ 400 12187
+ 12173 22612
+ 548 22494
+ 22608 22614
+ 22608 1
= 22615 22616
+ 1 548
= 2704 22618
spec 15 400 3448
spec 22619 12187 22620
refl 22613
law 22622
subst 22617 22612 22603 22621 22623
+ 22609 1
+ 22608 2704
= 22625 22626
* 133 908
+ 22628 5
+ 22629 1
+ 22628 8
= 22630 22631
all 22632
spec 23 12173 3448
spec 22633 400 22634
spec 22627 12187 22635
subst 22611 22613 22604 22624 22636
+ 22606 22316
+ 22609 16092
= 22639 22625
refl 22638
law 22641
subst 22640 22316 12187 22528 22642
= 22479 1
+ 400 12173
spec 22619 12173 22620
= 22479 2704
spec 22526 5 22527
refl 16414
law 22649
subst 22647 12236 12173 22648 22650
subst 22644 22645 22606 22646 22651
subst 22598 16414 22606 22652 22600
subst 22481 22638 22607 22643 22653
subst 22481 22607 22604 22637 22654
subst 22605 22478 22604 22655 22600
+ 22603 12173
+ 22494 548
+ 22658 22608
= 22659 1
+ 12187 22606
+ 22494 22616
+ 22494 1
+ 22608 22663
= 22662 22664
* 148 908
+ 22666 8
+ 22666 1
+ 5 22668
= 22667 22669
all 22670
spec 34 12187 3448
spec 22671 12173 22672
spec 22665 400 22673
+ 12187 22645
+ 548 22608
+ 22494 22676
= 22677 22663
refl 22675
law 22679
subst 22678 22645 22606 22646 22680
+ 22658 1
+ 22494 2704
= 22682 22683
+ 22666 5
+ 22685 1
= 22686 22667
all 22687
spec 23 12187 3448
spec 22688 400 22689
spec 22684 12173 22690
subst 22660 22675 22661 22681 22691
subst 22660 22661 22604 22674 22692
+ 22603 12236
+ 22658 22470
= 22695 22682
refl 22694
law 22697
subst 22696 12236 12173 22648 22698
+ 1 22470
= 22476 22700
= 22475 1
= 22475 2704
refl 22473
law 22704
subst 22703 22316 12187 22528 22705
subst 22702 22612 22603 22621 22706
refl 22474
law 22708
subst 22701 22473 22603 22707 22709
subst 22477 22694 22657 22699 22710
subst 22477 22657 22604 22693 22711
subst 22477 22604 22478 22656 22712
subst 22477 22478 22463 22602 22713
= 22471 22700
refl 22467
law 22716
subst 22715 17391 22473 3448 22717
subst 22472 22474 22463 22714 22718
+ 22232 548
+ 12173 22720
= 1 22471
+ 22720 12173
* 148 726
+ 22724 555
+ 22725 22608
= 22726 1
+ 12173 548
+ 22232 22728
+ 22724 22616
+ 22724 1
+ 22608 22731
= 22730 22732
* 400 908
+ 22734 8
+ 22734 1
+ 5 22736
= 22735 22737
all 22738
spec 34 22232 3448
spec 22739 12173 22740
spec 22733 548 22741
+ 548 12173
+ 22232 22743
+ 555 22608
+ 22724 22745
= 22746 22731
spec 12361 12173 12362
refl 22744
law 22749
subst 22747 22743 22728 22748 22750
+ 22725 1
+ 22724 3507
= 22752 22753
+ 22734 5
+ 22755 1
= 22756 22735
all 22757
spec 23 22232 3448
spec 22758 548 22759
spec 22754 12173 22760
subst 22727 22744 22729 22751 22761
subst 22727 22729 22721 22742 22762
+ 22720 12236
+ 22725 22470
= 22765 22752
refl 22764
law 22767
subst 22766 12236 12173 22648 22768
= 22469 1
+ 548 22232
spec 12361 22232 12362
= 22469 3507
spec 22526 133 22527
refl 17391
law 22775
subst 22773 17390 22232 22774 22776
subst 22770 22771 22720 22772 22777
subst 22715 17391 22720 22778 22717
subst 22472 22764 22723 22769 22779
subst 22472 22723 22721 22763 22780
subst 22722 22467 22721 22781 22717
+ 12173 22232
+ 548 22783
+ 22608 22724
+ 555 22785
= 22786 1
+ 12173 22771
+ 555 22724
+ 22608 22789
= 22790 22616
refl 22788
law 22792
subst 22791 22771 22720 22772 22793
+ 555 22616
+ 22608 3507
= 22795 22796
+ 726 8
+ 5 3660
= 22798 22799
all 22800
spec 34 548 3448
spec 22801 12173 22802
spec 22797 22232 22803
subst 22787 22788 22721 22794 22804
= 22454 3507
= 22453 1
* 555 1897
* 726 1849
= 22809 1
+ 12236 17390
+ 22470 22468
= 22812 1
+ 12173 17390
+ 22608 22468
= 22815 22616
refl 22814
law 22817
subst 22816 17390 22232 22774 22818
+ 1 22468
= 22812 22820
refl 22811
law 22822
subst 22821 12236 12173 22648 22823
subst 22813 22814 22783 22819 22824
* 726 25
+ 22470 6142
= 22826 22827
spec 22545 5 22546
spec 22828 133 22829
subst 22810 22811 22783 22825 22830
= 22453 6142
refl 22460
law 22833
subst 22832 156 1897 7688 22834
subst 22807 22808 22783 22831 22835
refl 22461
law 22837
subst 22806 22460 22783 22836 22838
subst 22466 22784 22721 22805 22839
subst 22466 22721 22467 22782 22840
subst 22466 22467 22463 22719 22841
mp 22464 22465 22842
intro 22843
mp 22458 22459 22844
intro 22845
mp 22452 3448 22846
intro 22847
gen 22848
mp 22135 3448 22849
intro 22850
dne 22851
mp 22443 3448 22852
intro 22853
gen 22854
mp 22138 3448 22855
intro 22856
dne 22857
mp 16633 3448 22858
intro 22859
gen 22860
mp 1124 3448 22861
intro 22862
dne 22863
mp 16626 3448 22864
intro 22865
gen 22866
mp 1127 3448 22867
intro 22868
dne 22869
intro 22870
intro 22871
gen 22872
gen 22873
gen 22874
gen 22875
mp 1150 22436 22876
intro 22877
+ 133 167
= 1153 22879
imp 22880 89
all 22881
imp 22882 89
= 1153 167
imp 22884 89
all 22885
imp 22886 89
= 1120 7796
imp 22888 89
all 22889
imp 22890 89
= 1120 148
imp 22892 89
all 22893
imp 22894 89
imp 22891 22895
imp 3134 22896
= 1978 18
imp 22898 89
all 22899
imp 22900 89
imp 22901 6186
imp 6059 22902
all 22903
spec 1104 133 3448
spec 22904 17 22905
spec 22897 169 22906
= 169 169
spec 22885 5 3448
refl 169
law 22910
mp 22908 22909 22911
intro 22912
mp 22887 22907 22913
= 274 1106
spec 22881 1 3448
= 1 22879
refl 1106
law 22918
subst 22917 1106 1107 3448 22919
+ 0 1151
= 1 22921
= 22921 1
+ 0 5584
spec 3 5584 3448
= 22921 2
refl 1107
law 22927
subst 22926 274 5584 5821 22928
subst 22923 22924 5584 22925 22929
subst 22922 1107 5584 22930 22928
subst 8035 5584 1107 22931 5821
subst 8035 1107 1106 22920 22932
mp 22915 22916 22933
intro 22934
mp 22883 22914 22935
mp 1178 3448 22936
intro 22937
gen 22938
mp 1110 3448 22939
intro 22940
dne 22941
mp 278 3448 22942
intro 22943
gen 22944
mp 1113 3448 22945
intro 22946
dne 22947
intro 22948
gen 22949
gen 22950
mp 1117 22878 22951
intro 22952
= 274 16831
imp 22954 89
all 22955
imp 22956 89
= 1153 18
imp 22958 89
all 22959
imp 22960 89
imp 22961 3252
imp 7030 22962
= 1120 18
imp 22964 89
all 22965
imp 22966 89
imp 22967 3134
imp 7034 22968
all 22969
spec 1099 17 3448
spec 22970 1 22971
spec 22963 5 22972
mp 856 22973 3448
spec 7720 1 7721
subst 3252 8 13 22975 3448
mp 22957 22974 22976
intro 22977
intro 22978
gen 22979
gen 22980
gen 22981
mp 1105 22953 22982
intro 22983
= 1153 1870
imp 22985 89
all 22986
= 1120 133
imp 22988 89
all 22989
imp 22990 89
+ 5926 1
= 22992 148
imp 22993 89
all 22994
imp 22995 89
spec 102 148 3448
subst 6059 0 17 4460 22997
intro 22998
spec 1005 17 3448
+ 0 148
= 16911 23001
imp 23002 89
all 23003
imp 23004 89
+ 0 5
= 7855 23006
imp 23007 89
all 23008
imp 23009 89
= 149 0
imp 23011 89
all 23012
imp 23013 89
imp 23010 23014
+ 511 1
= 23016 18
imp 23017 89
all 23018
imp 23019 89
imp 23020 3035
all 23021
spec 187 17 3448
spec 23022 0 23023
spec 23015 133 23024
= 22992 23001
imp 23026 89
all 23027
imp 23028 89
= 16911 5926
imp 23030 89
all 23031
imp 23032 89
= 16925 4306
imp 23034 89
all 23035
imp 23036 89
+ 4306 1
= 23038 5
imp 23039 89
all 23040
imp 23041 89
imp 23042 16937
imp 23037 23043
+ 0 133
spec 16952 1870 16953
spec 23044 23045 23046
= 1851 1870
= 16910 1
imp 23049 16937
spec 131 1851 3448
spec 23050 1870 23051
= 1 5926
spec 7653 17 7654
refl 1870
law 23055
subst 23053 1870 1851 23054 23056
mp 23048 23052 23057
mp 23033 23047 23058
= 149 23001
imp 23060 89
all 23061
imp 23062 89
= 23038 400
imp 23064 89
all 23065
imp 23066 89
imp 3464 23042
imp 23067 23068
+ 3162 1
= 23070 17
imp 23071 89
all 23072
imp 23073 89
= 23070 5
imp 23075 89
all 23076
imp 23077 89
imp 129 23078
imp 23074 23079
all 23080
spec 146 1870 3448
spec 23081 133 23082
spec 23069 23045 23083
mp 22996 23084 3448
= 133 23045
imp 5283 3464
spec 131 133 3448
spec 23087 23045 23088
= 1 23001
spec 3 133 3448
refl 23045
law 23092
subst 23090 23045 133 23091 23093
mp 23086 23089 23094
mp 23063 23085 23095
mp 23029 23059 23096
mp 23005 23025 23097
mp 19724 23000 23098
mp 1031 22999 23099
intro 23100
= 16044 148
imp 23102 89
all 23103
imp 23104 89
= 22992 1118
imp 23106 89
all 23107
imp 23108 89
= 23038 6219
imp 23110 89
all 23111
imp 23112 89
= 18438 5
imp 23114 89
all 23115
imp 23116 89
imp 23117 23042
imp 23113 23118
spec 23081 1153 23082
spec 23119 133 23120
= 1870 1153
= 5926 1
imp 23123 23042
spec 131 1870 3448
spec 23124 1153 23125
= 1 1118
subst 23127 1153 1870 3448 5881
mp 23122 23126 23128
mp 23109 23121 23129
= 18349 148
imp 23131 89
all 23132
imp 23133 89
= 16044 6208
imp 23135 89
all 23136
imp 23137 89
= 18438 6369
imp 23139 89
all 23140
imp 23141 89
+ 6369 1
= 23143 5
imp 23144 89
all 23145
imp 23146 89
imp 23147 23117
imp 23142 23148
+ 17390 1
= 23150 17
imp 23151 89
all 23152
imp 23153 89
= 23150 5
imp 23155 89
all 23156
imp 23157 89
imp 129 23158
imp 23154 23159
all 23160
spec 146 1153 3448
spec 23161 1151 23162
spec 23149 133 23163
= 18438 1976
imp 23165 89
all 23166
imp 23167 89
imp 129 23168
imp 4313 23169
+ 22316 1
= 23171 12236
imp 23172 89
all 23173
imp 23174 89
imp 129 23175
imp 4317 23176
all 23177
= 3660 133
imp 23179 89
all 23180
imp 23181 89
+ 22470 1
= 23183 169
imp 23184 89
all 23185
imp 23186 89
imp 129 23187
imp 23182 23188
all 23189
all 23190
spec 178 148 3448
spec 23191 148 23192
spec 23178 1 23193
spec 23170 5 23194
mp 11204 23195 12530
imp 308 300
spec 227 5 3448
spec 23197 1 23198
mp 221 23199 3448
mp 225 23196 23200
mp 23138 23164 23201
= 1151 133
= 6208 1
imp 23204 23147
spec 131 1151 3448
spec 23205 133 23206
mp 23203 23207 3448
mp 23134 23202 23208
mp 23105 23130 23209
mp 22996 23101 23210
mp 22991 3448 23211
intro 23212
= 1978 148
imp 23214 89
all 23215
imp 23216 89
spec 23215 1 3448
= 16802 5926
+ 1 1976
= 23220 7652
= 1976 148
imp 23221 23222
+ 1 22316
= 23224 13
= 22316 5
imp 23225 23226
all 23227
spec 46 1120 3448
spec 23228 133 23229
spec 23223 148 23230
= 1977 1
+ 6208 1120
+ 6369 1976
= 23234 1
* 400 25
* 548 156
= 23237 1
= 23237 1978
refl 23236
law 23240
subst 23239 25 5 3448 23241
subst 23238 1118 5926 3448 23242
= 1 23237
* 548 134
+ 6369 1978
= 23245 23246
spec 12285 17 12286
spec 23247 1 23248
subst 23244 23236 23233 23249 23241
subst 23235 23236 5926 23243 23250
= 1977 23220
= 1 6369
refl 6208
law 23254
subst 23253 6208 148 3448 23255
refl 16802
law 23257
subst 23252 148 6208 23256 23258
subst 23232 23233 5926 23251 23259
mp 23219 23231 23260
mp 22988 23218 23261
intro 23262
mp 23217 3448 23263
intro 23264
gen 23265
mp 128 3448 23266
intro 23267
dne 23268
mp 22991 3448 23269
intro 23270
mp 221 23213 23271
intro 23272
dne 23273
mp 22991 3448 23274
intro 23275
gen 23276
mp 22987 3448 23277
intro 23278
dne 23279
mp 7030 3448 23280
intro 23281
gen 23282
mp 277 3448 23283
intro 23284
dne 23285
intro 23286
intro 23287
gen 23288
gen 23289
gen 23290
mp 1100 22984 23291
intro 23292
mp 1075 3448 3448
intro 23294
intro 23295
mp 1077 3448 23296
intro 23297
dne 23298
mp 1074 23299 11135
intro 23300
dne 23301
mp 304 3448 23302
mp 1077 3448 21945
intro 23304
dne 23305
mp 452 3448 23306
imp 533 452
imp 404 23308
all 23309
imp 23310 89
imp 2035 23311
imp 23312 89
imp 23313 89
imp 5771 23314
mp 23313 3448 3448
intro 23316
intro 23317
mp 23315 3448 23318
intro 23319
dne 23320
mp 23310 3448 3448
intro 23322
intro 23323
mp 23312 23321 23324
intro 23325
dne 23326
spec 23309 1 23327
mp 533 23328 3448
mp 452 23329 3448
intro 23330
intro 23331
gen 23332
mp 1081 23307 23333
intro 23334
mp 1084 23303 23335
intro 23336
intro 23337
gen 23338
gen 23339
gen 23340
mp 1091 23293 23341
intro 23342
imp 1045 89
all 23344
imp 23345 89
imp 21236 89
all 23347
imp 23348 89
spec 23347 1 3448
imp 1220 21236
imp 1257 21262
all 23352
imp 21354 21288
all 23354
all 23355
spec 1049 133 3448
spec 23356 17 23357
spec 23353 5 23358
spec 23351 1 23359
mp 1021 23360 3448
mp 1045 23350 23361
intro 23362
mp 23349 3448 23363
intro 23364
gen 23365
mp 1023 3448 23366
intro 23367
dne 23368
mp 23346 3448 23369
intro 23370
gen 23371
mp 1026 21744 23372
intro 23373
dne 23374
mp 1067 3448 23375
intro 23376
= 5 5
imp 212 23378
+ 59 17
= 23380 17
imp 23381 89
all 23382
imp 23383 89
imp 23384 89
imp 207 23385
imp 23386 89
imp 265 23387
imp 23388 89
imp 23379 23389
imp 23390 89
spec 1065 5 3448
intro 5205
mp 23379 3448 23393
mp 23388 23394 21804
intro 23395
mp 23391 23392 23396
intro 23397
mp 1067 3448 23398
intro 23399
mp 213 23377 23400
intro 23401
dne 23402
gen 23403
gen 23404
mp 1069 23343 23405
intro 23406
mp 1033 3448 21837
mp 459 3448 21831
spec 1036 5 3448
mp 1020 3448 21369
intro 23411
dne 23412
mp 1018 23410 23413
intro 23414
mp 1038 23409 23415
intro 23416
intro 23417
mp 1042 23408 23418
intro 23419
intro 23420
gen 23421
gen 23422
gen 23423
gen 23424
mp 1050 23407 23425
intro 23426
imp 21168 89
all 23428
imp 23429 89
imp 21180 89
all 23431
imp 23432 89
subst 986 5 214 3448 5205
+ 2651 5
= 23435 148
imp 23436 89
all 23437
imp 23438 89
imp 23439 89
imp 10811 23440
imp 23441 89
imp 23442 89
all 23443
spec 336 1 3448
spec 335 17 23445
+ 7266 1
= 23447 400
imp 23448 89
imp 19955 23449
imp 23450 89
imp 23451 89
all 23452
imp 23453 89
imp 23454 89
all 23455
imp 23456 89
= 7 599
imp 23458 89
all 23459
imp 23460 89
+ 604 1
= 23462 548
imp 23463 89
imp 23461 23464
imp 23465 89
imp 23466 89
all 23467
imp 23468 89
imp 23469 89
all 23470
imp 23471 89
spec 23470 1 3448
imp 622 23437
imp 23474 89
spec 23452 5 3448
mp 622 3448 3448
mp 23436 23477 3448
intro 23478
mp 23475 23476 23479
intro 23480
mp 23454 23473 23481
intro 23482
mp 23472 3448 23483
intro 23484
gen 23485
mp 23438 3448 23486
intro 23487
dne 23488
intro 23489
mp 23439 3448 3448
intro 23491
intro 23492
mp 23441 3448 23493
intro 23494
dne 23495
mp 23439 23490 23496
intro 23497
mp 10811 3448 3448
intro 23499
intro 23500
mp 23441 3448 23501
intro 23502
dne 23503
mp 10811 23498 23504
intro 23505
mp 23442 23506 3448
mp 23457 3448 23507
intro 23508
gen 23509
mp 23444 23446 23510
intro 23511
dne 23512
subst 23433 214 5 23434 23513
mp 23430 3448 23514
intro 23515
gen 23516
mp 217 14139 23517
intro 23518
dne 23519
intro 23520
gen 23521
gen 23522
mp 1030 23427 23523
intro 23524
mp 102 3448 20662
mp 92 3448 17565
intro 3448
intro 23528
gen 23529
mp 1009 23527 23530
intro 23531
mp 1012 23526 23532
intro 23533
gen 23534
mp 1016 23525 23535
intro 23536
spec 234 0 14438
mp 1004 23538 3448
mp 112 23539 10847
intro 23540
gen 23541
mp 1006 23537 23542
intro 23543
mp 985 19216 10899
mp 19215 23545 19218
intro 23546
mp 1664 19233 23547
intro 23548
mp 993 3448 23549
mp 994 23550 20402
intro 23551
intro 23552
intro 23553
gen 23554
gen 23555
mp 1001 23544 23556
intro 23557
spec 967 1 3448
mp 966 23559 3448
mp 763 12905 23560
intro 23561
intro 23562
gen 23563
mp 981 23558 23564
intro 23565
spec 961 1 3448
spec 960 51 23567
mp 966 23568 3448
mp 97 23569 20380
intro 23570
gen 23571
mp 968 23566 23572
intro 23573
imp 213 142
imp 856 23575
spec 951 5 3448
spec 23576 1 23577
mp 852 23578 3448
mp 213 23579 3448
mp 129 16751 23580
mp 1719 14259 3448
mp 225 23581 23582
mp 125 3448 23583
intro 23584
subst 125 0 5 14041 3448
intro 23586
= 48 17
imp 23588 89
all 23589
imp 23590 89
spec 957 5 3448
subst 452 1 0 3448 3448
mp 23591 23592 23593
mp 1051 23587 23594
subst 776 1 5 23595 5151
mp 125 3448 23596
intro 23597
mp 213 23585 23598
intro 23599
dne 23600
mp 125 3448 23601
intro 23602
subst 1259 0 1 17067 3448
intro 23604
mp 212 23605 18685
mp 125 3448 23606
intro 23607
mp 1719 23603 23608
intro 23609
dne 23610
intro 23611
intro 23612
gen 23613
gen 23614
mp 962 23574 23615
intro 23616
= 1 1927
refl 48
law 23619
subst 23618 48 5 3448 23620
subst 1259 48 0 16670 23621
mp 1051 3448 23622
intro 23623
gen 23624
mp 955 3448 23625
intro 23626
dne 23627
intro 23628
gen 23629
mp 958 23617 23630
intro 23631
= 21161 17
imp 23633 89
all 23634
imp 23635 89
= 134 169
imp 23637 89
all 23638
imp 23639 89
= 149 167
imp 23641 89
all 23642
imp 23643 89
= 168 5
imp 23645 89
all 23646
imp 23647 89
imp 23648 671
imp 23644 23649
spec 12649 70 12650
spec 23650 5 23651
= 149 1151
imp 23653 89
all 23654
imp 23655 89
imp 265 23656
spec 295 17 3448
spec 23657 1 23658
mp 265 23659 17452
mp 23640 23652 23660
imp 22097 23648
spec 131 70 3448
spec 23662 5 23663
mp 849 23664 3448
mp 23636 23661 23665
intro 23666
= 169 274
subst 23668 1 0 3448 4354
subst 22097 5285 0 5287 23669
subst 1259 70 0 23670 22110
mp 1051 3448 23671
intro 23672
mp 213 23667 23673
mp 138 3448 23674
intro 23675
gen 23676
mp 851 3448 23677
intro 23678
dne 23679
intro 23680
intro 23681
gen 23682
gen 23683
mp 952 23632 23684
intro 23685
= 7 2267
imp 23687 89
all 23688
imp 23689 89
+ 2272 5
= 555 23691
imp 23692 89
all 23693
imp 23694 89
imp 23695 89
imp 23690 23696
imp 23697 89
imp 13321 852
imp 23698 23699
imp 11204 23700
imp 3041 856
imp 735 23702
imp 20873 23703
all 23704
= 7 9906
imp 23706 89
all 23707
imp 23708 89
+ 9911 5
= 726 23710
imp 23711 89
all 23712
imp 23713 89
imp 23714 89
imp 23709 23715
imp 23716 89
= 149 189
imp 23718 89
all 23719
imp 23720 89
imp 23721 856
imp 23717 23722
imp 719 23723
all 23724
imp 23705 23725
all 23726
imp 19724 852
imp 13069 23728
imp 4420 23729
all 23730
ind 23705
= 190 2222
imp 23733 89
all 23734
imp 23735 89
+ 2227 17
= 908 23737
imp 23738 89
all 23739
imp 23740 89
imp 23741 89
imp 23736 23742
imp 23743 89
imp 2235 125
imp 23744 23745
all 23746
imp 11289 125
imp 2366 23748
all 23749
all 23750
= 2285 498
imp 23752 89
all 23753
imp 23754 89
imp 23755 89
imp 496 23756
imp 23757 89
= 2285 653
imp 23759 89
all 23760
imp 23761 89
imp 23762 89
imp 652 23763
imp 23764 89
imp 23765 125
imp 23758 23766
all 23767
all 23768
all 23769
spec 666 548 3448
spec 23770 400 23771
spec 23751 0 23772
spec 23747 1 23773
spec 13100 5 23774
mp 13069 23775 3448
mp 19699 23776 3448
subst 776 1 5 23777 5151
subst 856 5 1 23778 20400
intro 23779
* 6 555
s 23781
= 701 23782
imp 23783 89
all 23784
imp 23785 89
* 1 23782
+ 23787 133
= 726 23788
imp 23789 89
all 23790
imp 23791 89
imp 23792 89
imp 23786 23793
imp 23794 89
subst 23795 17 0 3448 3448
mp 19699 23780 23796
intro 23797
spec 17619 0 17620
mp 19724 23799 3448
mp 12979 23800 15582
mp 1031 23798 23801
intro 23802
intro 23803
intro 23804
gen 23805
mp 23731 23732 23806
= 133 6
imp 23808 89
imp 10543 89
all 23810
imp 9959 89
all 23812
imp 23813 89
= 2285 354
imp 23815 89
all 23816
imp 23817 89
imp 23818 89
imp 343 23819
imp 23820 89
imp 23821 89
all 23822
imp 23823 89
all 23824
spec 371 555 3448
spec 23825 548 23826
spec 23814 5 23827
= 149 726
imp 23829 89
all 23830
imp 23831 89
* 597 908
s 23833
= 7 23834
imp 23835 89
all 23836
imp 23837 89
* 1 23834
+ 23839 5
= 2357 23840
imp 23841 89
all 23842
imp 23843 89
imp 23844 89
imp 23838 23845
imp 23846 89
= 2704 148
imp 23848 89
all 23849
imp 23850 89
imp 23851 3134
imp 23847 23852
imp 23832 23853
spec 23854 1 3448
spec 13356 548 13357
mp 8793 23856 8891
mp 901 23857 3448
mp 12628 23855 23858
mp 10543 23859 3448
= 2719 319
imp 23861 89
all 23862
imp 23863 89
= 4549 6
imp 23865 89
all 23866
imp 23867 89
imp 23868 8803
spec 288 148 3448
spec 23869 17 23870
= 148 189
imp 23872 89
= 3031 319
imp 23874 89
all 23875
imp 23876 89
imp 16064 5390
imp 8803 23878
spec 231 148 3448
spec 23879 189 23880
mp 23877 23881 3448
mp 23873 23882 3448
mp 23864 23871 23883
mp 18348 23860 23884
mp 3252 7042 23885
imp 13245 852
imp 13294 852
all 23888
spec 864 17 3448
spec 23889 1 23890
spec 23887 5 23891
= 190 919
imp 23893 89
all 23894
imp 23895 89
+ 924 17
= 908 23897
imp 23898 89
all 23899
imp 23900 89
imp 23901 89
imp 23896 23902
imp 23903 89
= 190 23834
imp 23905 89
all 23906
imp 23907 89
+ 23839 17
= 2357 23909
imp 23910 89
all 23911
imp 23912 89
imp 23913 89
imp 23908 23914
imp 23915 89
* 2532 908
s 23917
= 7 23918
imp 23919 89
all 23920
imp 23921 89
* 1 23918
+ 23923 5
= 2357 23924
imp 23925 89
all 23926
imp 23927 89
imp 23928 89
imp 23922 23929
imp 23930 89
imp 23931 13245
imp 23916 23932
imp 6141 23933
= 2719 908
imp 23935 89
all 23936
imp 23937 89
* 599 2357
s 23939
= 190 23940
imp 23941 89
all 23942
imp 23943 89
* 1 23940
+ 23945 17
= 2285 23946
imp 23947 89
all 23948
imp 23949 89
imp 23950 89
imp 23944 23951
imp 23952 89
* 5165 2357
s 23954
= 7 23955
imp 23956 89
all 23957
imp 23958 89
* 1 23955
+ 23960 5
= 2285 23961
imp 23962 89
all 23963
imp 23964 89
imp 23965 89
imp 23959 23966
imp 23967 89
imp 23968 13294
imp 23953 23969
imp 23938 23970
all 23971
= 701 2357
imp 23973 89
all 23974
imp 23975 89
imp 2316 780
imp 2301 23977
imp 23976 23978
all 23979
all 23980
spec 23981 17 3448
spec 23972 1 23982
spec 23934 5 23983
mp 901 23984 3448
mp 10543 23985 3448
mp 23904 23986 3448
mp 19747 23892 23987
mp 304 23886 23988
mp 7030 3448 23989
intro 23990
gen 23991
mp 23811 23828 23992
intro 23993
dne 23994
mp 856 3448 23995
intro 23996
= 701 9906
imp 23998 89
all 23999
imp 24000 89
+ 9911 133
= 726 24002
imp 24003 89
all 24004
imp 24005 89
imp 24006 89
imp 24001 24007
imp 24008 89
imp 932 125
imp 23904 24010
= 190 23918
imp 24012 89
all 24013
imp 24014 89
+ 23923 17
= 2357 24016
imp 24017 89
all 24018
imp 24019 89
imp 24020 89
imp 24015 24021
imp 24022 89
imp 23931 125
imp 24023 24024
all 24025
= 7 13668
imp 24027 89
all 24028
imp 24029 89
+ 13673 5
= 2285 24031
imp 24032 89
all 24033
imp 24034 89
imp 24035 89
imp 24030 24036
imp 24037 89
imp 24038 125
imp 13681 24039
all 24040
all 24041
= 2292 498
imp 24043 89
all 24044
imp 24045 89
imp 24046 89
imp 496 24047
imp 24048 89
= 2292 653
imp 24050 89
all 24051
imp 24052 89
imp 24053 89
imp 652 24054
imp 24055 89
imp 24056 125
imp 24049 24057
all 24058
all 24059
all 24060
spec 666 555 3448
spec 24061 548 24062
spec 24042 6 24063
spec 24026 1 24064
spec 24011 17 24065
mp 23717 24066 3448
mp 24009 24067 3448
subst 776 1 17 24068 5151
spec 92 17 3448
subst 3252 17 1 24069 24070
intro 24071
* 6 726
s 24073
= 598 24074
imp 24075 89
all 24076
imp 24077 89
* 1 24074
+ 24079 148
= 908 24080
imp 24081 89
all 24082
imp 24083 89
imp 24084 89
imp 24078 24085
imp 24086 89
subst 24087 133 6 3448 3448
mp 24009 24072 24088
mp 856 3448 24089
intro 24090
mp 23809 23997 24091
intro 24092
dne 24093
intro 24094
intro 24095
intro 24096
gen 24097
intro 24098
gen 24099
mp 23727 23807 24100
spec 23705 133 24101
spec 23701 17 24102
spec 107 133 3448
mp 16959 24103 24104
mp 893 24105 3448
mp 897 24106 3448
intro 24107
intro 24108
intro 24109
intro 24110
gen 24111
gen 24112
gen 24113
gen 24114
gen 24115
gen 24116
mp 948 23686 24117
intro 24118
mp 775 17613 3448
subst 776 1 5 24120 5151
subst 856 5 1 24121 20400
mp 852 3448 24122
intro 24123
mp 774 3448 3448
intro 24125
intro 24126
mp 779 3448 24127
intro 24128
dne 24129
mp 771 24130 3448
subst 776 1 772 24131 5151
= 772 772
= 70 1487
imp 24134 89
spec 24135 189 3448
refl 772
law 24137
mp 24133 24136 24138
intro 24139
subst 856 772 1 24132 24140
mp 852 3448 24141
intro 24142
mp 775 24124 24143
intro 24144
dne 24145
intro 24146
gen 24147
gen 24148
gen 24149
mp 865 24119 24150
intro 24151
= 5594 17
spec 22989 59 3448
* 400 69
= 24155 1
* 6208 5
= 24157 1
= 24157 64
refl 5593
law 24160
subst 24159 1151 133 3448 24161
subst 24158 274 17 3448 24162
= 1 24157
= 20557 5517
all 12235
spec 86 148 3448
spec 24166 5 24167
spec 24165 1 24168
subst 24164 5593 5594 24169 24161
subst 24156 5593 17 24163 24170
mp 24153 24154 24171
intro 24172
mp 22991 3448 24173
intro 24174
gen 24175
mp 277 3448 24176
intro 24177
dne 24178
mp 7030 3448 24179
intro 24180
gen 24181
mp 277 3448 24182
intro 24183
dne 24184
intro 24185
intro 24186
gen 24187
gen 24188
gen 24189
mp 861 24152 24190
intro 24191
imp 660 265
imp 12928 24193
imp 878 265
imp 897 24195
all 24196
imp 12956 265
imp 1302 24198
all 24199
imp 24197 24200
all 24201
imp 9809 265
imp 12979 24203
all 24204
ind 24197
imp 19679 125
imp 13045 24207
all 19701
imp 10438 125
imp 1544 24210
all 24211
all 24212
= 908 498
imp 24214 89
all 24215
imp 24216 89
imp 24217 89
imp 496 24218
imp 24219 89
= 908 653
imp 24221 89
all 24222
imp 24223 89
imp 24224 89
imp 652 24225
imp 24226 89
imp 24227 125
imp 24220 24228
all 24229
all 24230
all 24231
spec 666 148 3448
spec 24232 133 24233
spec 24213 0 24234
spec 24209 1 24235
spec 24208 51 24236
mp 9809 24237 3448
mp 1525 24238 3448
subst 776 1 51 24239 5151
subst 265 51 1 24240 5153
intro 24241
intro 24242
gen 24243
mp 24205 24206 24244
imp 13245 265
imp 261 24246
imp 13294 265
imp 261 24248
all 24249
spec 784 17 3448
spec 24250 1 24251
spec 24247 5 24252
imp 13337 265
imp 13325 24254
spec 24255 1 3448
mp 13321 24256 13360
mp 9890 24257 3448
mp 265 24253 24258
mp 19747 24259 13309
mp 261 3448 24260
intro 24261
gen 24262
mp 13163 13180 24263
intro 24264
dne 24265
intro 24266
intro 24267
gen 24268
intro 24269
gen 24270
mp 24202 24245 24271
spec 24197 5 24272
spec 24194 1 24273
mp 12924 24274 13727
mp 361 24275 3448
intro 24276
intro 24277
intro 24278
gen 24279
gen 24280
gen 24281
gen 24282
mp 848 24192 24283
intro 24284
subst 265 5 1 24121 3448
mp 265 3448 24286
intro 24287
imp 265 4255
imp 529 24289
spec 272 5 3448
spec 24290 189 24291
mp 261 24292 3448
mp 5210 24293 5223
subst 265 772 1 24132 24294
mp 265 3448 24295
intro 24296
mp 775 24288 24297
intro 24298
dne 24299
intro 24300
intro 24301
gen 24302
gen 24303
gen 24304
mp 785 24285 24305
intro 24306
imp 265 12930
all 24308
= 16966 5
imp 24310 89
all 24311
imp 24312 89
imp 24313 89
imp 24309 24314
imp 24315 89
imp 24316 89
imp 265 24317
imp 24318 89
imp 24319 89
all 24320
+ 3161 1
= 24322 5
imp 24323 89
all 24324
imp 24325 89
imp 24326 89
imp 307 24327
imp 24328 89
imp 24329 89
imp 265 24330
imp 24331 89
imp 24332 89
all 24333
imp 24334 89
spec 317 134 3448
spec 24335 5 24336
imp 2484 361
imp 2620 24338
all 24339
all 24340
imp 24341 89
imp 2679 24342
imp 24343 89
imp 24344 89
all 24345
imp 24346 89
imp 24347 89
all 24348
imp 24349 89
imp 735 686
imp 719 24351
all 24352
all 24353
imp 24354 89
all 24355
imp 265 13339
all 24357
imp 2484 686
imp 2620 24359
all 24360
all 24361
imp 24362 89
all 24363
imp 24364 89
imp 8803 24365
imp 24358 24366
imp 265 24367
imp 9959 686
imp 547 24369
all 24370
all 24371
imp 24372 89
all 24373
imp 24374 89
imp 4321 24375
imp 307 24376
imp 265 24377
all 24378
= 2285 557
imp 24380 89
all 24381
imp 24382 89
imp 24383 89
imp 554 24384
imp 24385 89
imp 24386 686
imp 547 24387
all 24388
all 24389
imp 24390 89
all 24391
imp 24392 89
imp 4331 24393
imp 307 24394
imp 265 24395
all 24396
all 24397
spec 699 148 3448
spec 24398 133 24399
spec 24379 17 24400
spec 24368 1 24401
mp 265 24402 3448
mp 24309 24403 3448
= 3031 6086
imp 24405 89
all 24406
imp 24407 89
= 2704 3161
imp 24409 89
all 24410
imp 24411 89
imp 24326 8803
imp 24412 24413
spec 12015 7796 12016
spec 24414 1 24415
= 7796 7796
spec 24406 5 3448
refl 7796
law 24419
mp 24417 24418 24420
intro 24421
mp 24408 24416 24422
mp 24313 24423 3448
mp 3464 24404 24424
imp 9959 361
imp 2788 24426
all 24427
all 24428
imp 24429 89
imp 7409 24430
imp 24431 89
imp 24432 89
all 24433
imp 24434 89
imp 24435 89
all 24436
imp 24437 89
= 598 9540
imp 24439 89
all 24440
imp 24441 89
* 1 9540
+ 24443 148
= 5 24444
imp 24445 89
all 24446
imp 24447 89
imp 24448 89
imp 24442 24449
imp 24450 89
= 148 871
imp 24452 89
all 24453
imp 24454 89
imp 24455 89
imp 869 24456
imp 24457 89
= 133 871
imp 24459 89
all 24460
imp 24461 89
imp 24462 89
imp 869 24463
imp 24464 89
imp 24458 24465
imp 2620 24466
all 24467
all 24468
imp 24469 89
imp 24451 24470
imp 24471 89
imp 24472 89
all 24473
imp 265 13430
all 24475
imp 265 13454
all 24477
* 2521 148
s 24479
= 190 24480
imp 24481 89
all 24482
imp 24483 89
* 1 24480
+ 24485 17
= 5 24486
imp 24487 89
all 24488
imp 24489 89
imp 24490 89
imp 24484 24491
imp 24492 89
= 400 557
imp 24494 89
all 24495
imp 24496 89
imp 24497 89
imp 554 24498
imp 24499 89
imp 24500 571
imp 2788 24501
all 24502
all 24503
imp 24504 89
imp 24493 24505
imp 24506 89
imp 24507 89
all 24508
imp 24509 89
imp 300 24510
imp 24478 24511
imp 529 24512
imp 300 404
imp 265 24514
all 24515
= 5 9252
imp 24517 89
all 24518
imp 24519 89
imp 24520 89
imp 9251 24521
imp 24522 89
= 548 728
imp 24524 89
all 24525
imp 24526 89
imp 24527 89
imp 725 24528
imp 24529 89
= 133 728
imp 24531 89
all 24532
imp 24533 89
imp 24534 89
imp 725 24535
imp 24536 89
imp 24530 24537
imp 547 24538
all 24539
all 24540
imp 24541 89
imp 24523 24542
imp 24543 89
imp 24544 89
all 24545
imp 24546 89
imp 399 24547
imp 24516 24548
imp 395 24549
all 24550
spec 587 1 3448
spec 586 5 24552
spec 24551 133 24553
spec 24513 17 24554
mp 261 24555 3448
mp 24476 24556 3448
= 24322 17
imp 24558 89
all 24559
imp 24560 89
= 134 3161
imp 24562 89
all 24563
imp 24564 89
+ 555 148
= 149 24566
imp 24567 89
all 24568
imp 24569 89
+ 24566 1
= 24571 5
imp 24572 89
all 24573
imp 24574 89
imp 24575 671
imp 24570 24576
spec 12649 6086 12650
spec 24577 5 24578
= 16871 6086
spec 24563 400 3448
spec 16782 400 16783
mp 24580 24581 24582
intro 24583
mp 24565 24579 24584
mp 24561 24585 3448
mp 138 24557 24586
= 4549 4383
imp 24588 89
all 24589
imp 24590 89
+ 4388 548
= 17 24592
imp 24593 89
all 24594
imp 24595 89
imp 24596 89
imp 24591 24597
imp 24598 89
imp 9982 361
imp 4378 24600
all 24601
all 24602
imp 24603 89
imp 24599 24604
imp 24605 89
imp 24606 89
all 24607
imp 24608 89
imp 24609 89
all 24610
imp 24611 89
spec 24610 1 3448
imp 2484 24465
imp 2620 24614
all 24615
all 24616
imp 24617 89
imp 24451 24618
imp 24619 89
spec 24433 17 3448
mp 24451 3448 3448
= 400 9883
imp 24623 89
all 24624
imp 24625 89
imp 24626 89
imp 9882 24627
imp 24628 89
= 148 9883
imp 24630 89
all 24631
imp 24632 89
imp 24633 89
imp 9882 24634
imp 24635 89
imp 24629 24636
imp 2284 24637
= 400 728
imp 24639 89
all 24640
imp 24641 89
imp 24642 89
imp 725 24643
imp 24644 89
imp 24530 24645
imp 4378 24646
all 24647
spec 24648 5 3448
spec 24638 1 24649
mp 2620 24650 3448
imp 11289 24629
imp 2284 24652
imp 9982 24530
imp 4378 24654
all 24655
spec 24656 5 3448
spec 24653 1 24657
mp 2620 24658 3448
mp 2484 24659 3448
mp 24458 24651 24660
intro 24661
intro 24662
gen 24663
gen 24664
mp 24617 24622 24665
intro 24666
mp 24620 24621 24667
intro 24668
mp 24435 24613 24669
intro 24670
intro 24671
mp 24469 3448 3448
intro 24673
intro 24674
mp 24471 3448 24675
intro 24676
dne 24677
mp 24469 24672 24678
intro 24679
intro 24622
intro 24681
mp 24471 3448 24682
intro 24683
dne 24684
mp 24451 24680 24685
intro 24686
mp 24472 24687 3448
mp 24612 3448 24688
intro 24689
gen 24690
mp 24474 24587 24691
intro 24692
dne 24693
mp 24438 3448 24694
intro 24695
gen 24696
mp 24356 24425 24697
intro 24698
dne 24699
intro 24700
mp 24313 3448 3448
intro 24702
intro 24703
mp 24315 3448 24704
intro 24705
dne 24706
mp 24313 24701 24707
intro 24708
mp 24309 3448 3448
intro 24710
intro 24711
mp 24315 3448 24712
intro 24713
dne 24714
mp 24309 24709 24715
intro 24716
mp 24316 3448 3448
intro 24718
intro 24719
mp 24318 3448 24720
intro 24721
dne 24722
mp 24316 24717 24723
intro 24724
mp 265 3448 3448
intro 24726
intro 24727
mp 24318 3448 24728
intro 24729
dne 24730
mp 265 24725 24731
intro 24732
mp 24319 24733 3448
mp 24350 3448 24734
intro 24735
gen 24736
mp 24321 24337 24737
intro 24738
dne 24739
gen 24740
gen 24741
gen 24742
gen 24743
mp 752 24307 24744
intro 24745
imp 735 24465
imp 1302 24747
all 24748
all 24749
imp 24750 89
all 24751
imp 24752 89
imp 300 24753
all 24754
spec 24754 5 3448
mp 12924 24756 13727
intro 24757
= 190 597
imp 24759 89
all 24760
imp 24761 89
imp 24762 24747
all 24763
all 24764
imp 24765 89
all 24766
imp 24767 89
imp 459 24768
imp 24754 24769
all 24770
imp 2434 687
all 24772
all 24773
imp 24774 89
all 24775
imp 24776 89
imp 5270 24777
ind 24754
= 0 354
imp 24780 89
all 24781
imp 24782 89
imp 24783 89
imp 343 24784
imp 24785 89
imp 878 24786
imp 2434 24787
all 24788
all 24789
spec 24775 0 3448
mp 24790 24791 10783
intro 24792
intro 24793
mp 24778 24779 24794
mp 300 3448 3448
imp 2484 571
imp 7999 24797
all 24798
all 24799
imp 24800 89
all 24801
imp 24802 89
imp 9959 24537
imp 2525 24804
all 24805
all 24806
imp 24807 89
all 24808
imp 24809 89
= 190 880
imp 24811 89
all 24812
imp 24813 89
+ 885 17
= 5 24815
imp 24816 89
all 24817
imp 24818 89
imp 24819 89
imp 24814 24820
imp 24821 89
imp 24645 24537
imp 719 24823
all 24824
all 24825
imp 24826 89
imp 24822 24827
imp 24828 89
imp 24829 89
all 24830
imp 12572 1364
imp 265 24832
all 24833
= 190 2267
imp 24835 89
all 24836
imp 24837 89
+ 2272 17
= 5 24839
imp 24840 89
all 24841
imp 24842 89
imp 24843 89
imp 24838 24844
imp 24845 89
= 548 2477
imp 24847 89
all 24848
imp 24849 89
imp 24850 89
imp 2475 24851
imp 24852 89
= 133 2477
imp 24854 89
all 24855
imp 24856 89
imp 24857 89
imp 2475 24858
imp 24859 89
imp 24853 24860
imp 2620 24861
all 24862
all 24863
imp 24864 89
imp 24846 24865
imp 24866 89
imp 24867 89
all 24868
imp 24869 89
imp 12572 24870
imp 24834 24871
imp 1950 24872
imp 300 3630
imp 265 24874
all 24875
= 5 1537
imp 24877 89
all 24878
imp 24879 89
imp 24880 89
imp 1535 24881
imp 24882 89
= 555 9952
imp 24884 89
all 24885
imp 24886 89
imp 24887 89
imp 9950 24888
imp 24889 89
= 133 9952
imp 24891 89
all 24892
imp 24893 89
imp 24894 89
imp 9950 24895
imp 24896 89
imp 24890 24897
imp 547 24898
all 24899
all 24900
imp 24901 89
imp 24883 24902
imp 24903 89
imp 24904 89
all 24905
imp 24906 89
imp 12593 24907
imp 24876 24908
imp 3618 24909
all 24910
= 726 557
imp 24912 89
all 24913
imp 24914 89
imp 24915 89
imp 554 24916
imp 24917 89
imp 24918 571
imp 547 24919
all 24920
all 24921
imp 24922 89
imp 543 24923
imp 24924 89
imp 24925 89
all 24926
imp 24927 89
imp 300 24928
imp 536 24929
imp 529 24930
all 24931
all 24932
spec 587 5 3448
spec 24933 133 24934
spec 24911 17 24935
spec 24873 1 24936
mp 395 24937 3448
imp 3289 1364
imp 265 24939
spec 24940 1 3448
mp 265 24941 3448
spec 19925 400 19926
mp 399 24943 3448
mp 13325 24944 3448
mp 12593 24942 24945
intro 24946
intro 24947
gen 24948
mp 407 24938 24949
= 3507 148
imp 24951 89
all 24952
imp 24953 89
imp 4331 129
imp 10099 24955
spec 145 548 12607
spec 24956 133 24957
imp 13337 3492
imp 2484 3645
all 24960
imp 10450 3809
all 24962
all 24963
spec 592 548 3448
spec 24964 400 24965
spec 24961 17 24966
spec 24959 1 24967
mp 9890 24968 3448
mp 3289 24958 24969
mp 24954 24970 3448
mp 399 24950 24971
imp 9982 24860
imp 5161 24973
all 24974
all 24975
imp 24976 89
all 24977
imp 24978 89
spec 24977 1 3448
imp 15761 89
= 548 10536
imp 24982 89
all 24983
imp 24984 89
imp 24985 89
imp 10535 24986
imp 24987 89
= 148 10536
imp 24989 89
all 24990
imp 24991 89
imp 24992 89
imp 10535 24993
imp 24994 89
imp 24988 24995
imp 901 24996
= 400 9952
imp 24998 89
all 24999
imp 25000 89
imp 25001 89
imp 9950 25002
imp 25003 89
imp 24890 25004
imp 2788 25005
all 25006
spec 25007 5 3448
spec 24997 1 25008
mp 719 25009 3448
imp 24038 24988
imp 901 25011
imp 10006 24890
imp 2788 25013
all 25014
spec 25015 5 3448
spec 25012 1 25016
mp 719 25017 3448
mp 9959 25018 3448
mp 24645 25010 25019
intro 25020
spec 10101 400 10102
spec 10108 400 10109
mp 2525 25023 3448
mp 20873 25022 25024
mp 24981 25025 3448
mp 719 25021 25026
mp 24537 3448 25027
intro 25028
= 190 24074
imp 25030 89
all 25031
imp 25032 89
+ 24079 17
= 148 25034
imp 25035 89
all 25036
imp 25037 89
imp 25038 89
imp 25033 25039
imp 25040 89
subst 986 5 400 3448 5205
= 7 11206
imp 25043 89
all 25044
imp 25045 89
+ 11211 5
= 2357 25047
imp 25048 89
all 25049
imp 25050 89
imp 25051 89
imp 25046 25052
imp 25053 89
= 148 11261
imp 25055 89
all 25056
imp 25057 89
imp 25058 89
imp 11259 25059
imp 25060 89
= 598 11206
imp 25062 89
all 25063
imp 25064 89
+ 11211 148
= 2357 25066
imp 25067 89
all 25068
imp 25069 89
imp 25070 89
imp 25065 25071
imp 25072 89
= 2719 11240
imp 25074 89
all 25075
imp 25076 89
+ 11245 400
= 2285 25078
imp 25079 89
all 25080
imp 25081 89
imp 25082 89
imp 25077 25083
imp 25084 89
= 7 11240
imp 25086 89
all 25087
imp 25088 89
+ 11245 5
= 2285 25090
imp 25091 89
all 25092
imp 25093 89
imp 25094 89
imp 25089 25095
imp 25096 89
imp 25097 5283
imp 25085 25098
* 2892 2285
s 25100
= 190 25101
imp 25102 89
all 25103
imp 25104 89
* 1 25101
+ 25106 17
= 2292 25107
imp 25108 89
all 25109
imp 25110 89
imp 25111 89
imp 25105 25112
imp 25113 89
= 7 25101
imp 25115 89
all 25116
imp 25117 89
+ 25106 5
= 2292 25119
imp 25120 89
all 25121
imp 25122 89
imp 25123 89
imp 25118 25124
imp 25125 89
imp 25126 125
imp 25114 25127
all 25128
* 319 2292
s 25130
= 190 25131
imp 25132 89
all 25133
imp 25134 89
* 1 25131
+ 25136 17
= 2720 25137
imp 25138 89
all 25139
imp 25140 89
imp 25141 89
imp 25135 25142
imp 25143 89
= 7 25131
imp 25145 89
all 25146
imp 25147 89
+ 25136 5
= 2720 25149
imp 25150 89
all 25151
imp 25152 89
imp 25153 89
imp 25148 25154
imp 25155 89
imp 25156 125
imp 25144 25157
all 25158
all 25159
= 2749 498
imp 25161 89
all 25162
imp 25163 89
imp 25164 89
imp 496 25165
imp 25166 89
= 2749 653
imp 25168 89
all 25169
imp 25170 89
imp 25171 89
imp 652 25172
imp 25173 89
imp 25174 125
imp 25167 25175
all 25176
all 25177
all 25178
spec 666 908 3448
spec 25179 726 25180
spec 25160 400 25181
spec 25129 133 25182
spec 25099 1 25183
mp 25073 25184 3448
mp 25054 25185 3448
subst 25061 133 1 25186 3448
intro 25187
* 6 2357
s 25189
= 190 25190
imp 25191 89
all 25192
imp 25193 89
* 1 25190
+ 25195 17
= 2285 25196
imp 25197 89
all 25198
imp 25199 89
imp 25200 89
imp 25194 25201
imp 25202 89
subst 6009 400 5 25042 8272
subst 25203 5 400 25204 3448
mp 25054 25188 25205
subst 25041 400 5 25042 25206
mp 24537 3448 25207
intro 25208
mp 24981 25029 25209
intro 25210
dne 25211
intro 25212
intro 25213
gen 25214
gen 25215
mp 24807 24980 25216
intro 25217
intro 25218
mp 24826 3448 3448
intro 25220
intro 25221
mp 24828 3448 25222
intro 25223
dne 25224
mp 24826 25219 25225
intro 25226
mp 24822 3448 3448
intro 25228
intro 25229
mp 24828 3448 25230
intro 25231
dne 25232
mp 24822 25227 25233
intro 25234
mp 24829 25235 3448
mp 24979 3448 25236
intro 25237
gen 25238
mp 24831 24972 25239
intro 25240
dne 25241
mp 24810 3448 25242
intro 25243
gen 25244
mp 13163 13180 25245
intro 25246
dne 25247
mp 24803 3448 25248
intro 25249
gen 25250
mp 24752 24796 25251
intro 25252
dne 25253
intro 25254
mp 459 12619 3448
mp 300 25255 25256
intro 25257
intro 25258
gen 25259
mp 24771 24795 25260
mp 24755 24758 25261
intro 25262
intro 25263
intro 25264
gen 25265
gen 25266
gen 25267
gen 25268
mp 700 24746 25269
intro 25270
+ 506 5
= 25272 400
imp 25273 89
all 25274
imp 25275 89
imp 25276 89
imp 652 25277
imp 25278 89
+ 506 17
= 25280 400
imp 25281 89
all 25282
imp 25283 89
imp 25284 89
imp 496 25285
imp 25286 89
* 880 1
+ 25288 133
= 25289 548
imp 25290 89
all 25291
imp 25292 89
imp 25293 89
imp 884 25294
imp 25295 89
+ 25288 5
= 25297 548
imp 25298 89
all 25299
imp 25300 89
imp 25301 89
imp 19620 25302
imp 25303 89
imp 25304 1259
imp 25296 25305
* 2267 1
+ 25307 17
= 25308 555
imp 25309 89
all 25310
imp 25311 89
imp 25312 89
imp 24838 25313
imp 25314 89
+ 25307 5
= 25316 555
imp 25317 89
all 25318
imp 25319 89
imp 25320 89
imp 23690 25321
imp 25322 89
imp 25323 125
imp 25315 25324
all 25325
= 623 726
imp 25327 89
all 25328
imp 25329 89
imp 25330 89
imp 622 25331
imp 25332 89
= 325 726
imp 25334 89
all 25335
imp 25336 89
imp 25337 89
imp 323 25338
imp 25339 89
imp 25340 125
imp 25333 25341
all 25342
all 25343
spec 642 148 3448
spec 25344 338 25345
spec 25326 5 25346
spec 25306 1 25347
imp 19628 25304
* 550 1
+ 25350 5
= 25351 555
imp 25352 89
all 25353
imp 25354 89
imp 25355 89
imp 554 25356
imp 25357 89
imp 564 25358
all 25359
= 726 354
imp 25361 89
all 25362
imp 25363 89
imp 25364 89
imp 343 25365
imp 25366 89
= 345 726
imp 25368 89
all 25369
imp 25370 89
imp 25371 89
imp 343 25372
imp 25373 89
imp 25367 25374
all 25375
all 25376
spec 647 148 3448
spec 25377 133 25378
spec 25360 17 25379
spec 25349 5 25380
mp 505 25381 3448
mp 25287 25348 25382
spec 25349 1 25380
mp 660 25384 3448
mp 25279 25383 25385
intro 25386
intro 25387
gen 25388
gen 25389
gen 25390
gen 25391
gen 25392
mp 667 25271 25393
intro 25394
mp 343 3448 3448
intro 25396
intro 25397
mp 360 3448 25398
intro 25399
dne 25400
mp 343 3448 25401
mp 358 3448 3448
intro 25403
intro 25404
mp 360 3448 25405
intro 25406
dne 25407
spec 25282 1 3448
* 464 5
+ 25410 17
= 25411 1
subst 3020 148 354 3448 4466
= 25411 42
= 506 497
spec 66 339 3448
spec 25415 1 25416
refl 345
law 25418
subst 25414 344 353 25417 25419
subst 25412 354 148 25413 25420
mp 346 25409 25421
intro 25422
mp 25284 3448 25423
intro 25424
gen 25425
mp 357 25408 25426
intro 25427
dne 25428
mp 349 25402 25429
intro 25430
intro 25431
gen 25432
gen 25433
gen 25434
gen 25435
mp 648 25395 25436
intro 25437
imp 609 89
all 25439
+ 604 17
= 605 25441
= 7652 16781
= 148 133
imp 25443 25444
spec 8366 17 8367
spec 25445 604 25446
+ 8684 148
= 25448 1
+ 8671 133
+ 8684 133
= 25450 25451
= 701 599
imp 25453 89
all 25454
imp 25455 89
= 598 2521
imp 25457 89
all 25458
imp 25459 89
+ 2624 133
= 25461 548
+ 8671 148
= 25463 548
imp 25464 225
imp 25462 25465
imp 25460 25466
= 2719 2697
imp 25468 89
all 25469
imp 25470 89
+ 2792 148
= 25472 555
* 2521 1
+ 25474 400
= 25475 555
imp 25476 225
imp 25473 25477
imp 25471 25478
all 25479
= 4549 2892
imp 25481 89
all 25482
imp 25483 89
+ 4382 400
= 25485 726
* 2697 1
+ 25487 17
= 25488 726
imp 25489 225
imp 25486 25490
imp 25484 25491
all 25492
all 25493
= 598 2857
imp 25495 89
all 25496
imp 25497 89
+ 2893 133
= 25499 908
* 2892 1
+ 25501 17
= 25502 908
imp 25503 225
imp 25500 25504
imp 25498 25505
all 25506
all 25507
all 25508
all 21585
spec 617 400 3448
spec 25510 148 25511
spec 25509 17 25512
spec 25494 133 25513
spec 25480 1 25514
spec 25467 5 25515
mp 25456 25516 3448
mp 609 25517 3448
mp 606 25518 3448
mp 129 16751 25519
= 2719 2521
imp 25521 89
all 25522
imp 25523 89
= 25448 548
= 25450 548
imp 25526 300
imp 25525 25527
imp 25524 25528
+ 2792 400
= 25530 555
+ 25474 148
= 25532 555
imp 25533 225
imp 25531 25534
imp 5735 25535
all 25536
+ 4382 548
= 25538 726
imp 25539 25490
imp 5739 25540
all 25541
all 25542
spec 25509 133 25512
spec 25543 17 25544
spec 25537 5 25545
spec 25529 1 25546
mp 603 25547 3448
mp 606 25548 3448
mp 609 25549 3448
mp 225 25520 25550
subst 986 5 1 25551 5205
subst 776 1 5 25552 5151
refl 25441
law 25554
subst 25452 5 1 25553 25555
= 1 25461
refl 608
law 25558
subst 25557 608 400 3448 25559
subst 8260 608 25441 25556 25560
subst 25449 400 25441 25561 3448
mp 25442 25447 25562
mp 8683 3448 25563
intro 25564
gen 25565
mp 25440 3448 25566
intro 25567
dne 25568
mp 37 3448 25569
intro 25570
gen 25571
mp 626 3448 25572
intro 25573
dne 25574
intro 25575
mp 634 3448 3448
intro 25577
intro 25578
mp 636 3448 25579
intro 25580
dne 25581
mp 634 25576 25582
intro 25583
mp 323 3448 3448
intro 25585
intro 25586
mp 636 3448 25587
intro 25588
dne 25589
mp 323 25584 25590
intro 25591
mp 637 25592 3448
intro 25593
mp 627 3448 3448
intro 25595
intro 25596
mp 629 3448 25597
intro 25598
dne 25599
mp 627 25594 25600
intro 25601
intro 23477
intro 25603
mp 629 3448 25604
intro 25605
dne 25606
mp 622 25602 25607
intro 25608
mp 630 25609 3448
intro 25610
intro 25611
gen 25612
gen 25613
gen 25614
gen 25615
mp 643 25438 25616
intro 25617
s 25448
+ 25619 1
= 25620 25448
imp 25621 89
all 25622
imp 25623 89
spec 202 605 3448
+ 25461 1
= 25626 25448
imp 25627 89
all 25628
imp 25629 89
= 25620 25461
imp 25631 89
all 25632
imp 25633 89
+ 9297 400
s 25635
+ 25636 1
+ 18103 148
= 25637 25638
imp 25639 89
all 25640
imp 25641 89
+ 25638 1
= 25643 5
imp 25644 89
all 25645
imp 25646 89
= 25637 5
imp 25648 89
all 25649
imp 25650 89
imp 25647 25651
imp 25642 25652
* 2697 148
+ 25654 548
s 25655
+ 25656 1
= 25657 17
imp 25658 89
all 25659
imp 25660 89
= 25657 5
imp 25662 89
all 25663
imp 25664 89
imp 129 25665
imp 25661 25666
all 25667
s 605
spec 146 25669 3448
spec 25668 608 25670
spec 25653 605 25671
+ 8684 599
+ 25673 1
= 25674 25461
imp 25675 89
all 25676
imp 25677 89
= 25620 25673
imp 25679 89
all 25680
imp 25681 89
+ 9297 2521
= 25637 25683
imp 25684 89
all 25685
imp 25686 89
+ 25683 1
= 25688 5
imp 25689 89
all 25690
imp 25691 89
imp 25692 25651
imp 25687 25693
+ 604 597
spec 25668 25695 25670
spec 25694 608 25696
+ 8684 597
+ 25698 1
= 25699 25673
imp 25700 89
all 25701
imp 25702 89
= 25620 25698
imp 25704 89
all 25705
imp 25706 89
+ 9297 599
= 25637 25708
imp 25709 89
all 25710
imp 25711 89
+ 25708 1
= 25713 5
imp 25714 89
all 25715
imp 25716 89
imp 25717 25651
imp 25712 25718
+ 604 319
spec 25668 25720 25670
spec 25719 25695 25721
= 25669 25720
= 25619 1
imp 25724 25651
spec 131 25669 3448
spec 25725 25720 25726
= 1 25698
addS 604 133
law 25729
refl 25720
law 25731
subst 25728 25720 25669 25730 25732
mp 25723 25727 25733
mp 25707 25722 25734
= 18091 8684
imp 25736 89
all 25737
imp 25738 89
+ 9297 1
= 25740 9297
imp 25741 89
all 25742
imp 25743 89
+ 9297 5
= 25713 25745
imp 25746 89
all 25747
imp 25748 89
imp 13577 25749
imp 25744 25750
+ 25654 1
= 25752 25654
imp 25753 89
all 25754
imp 25755 89
+ 25654 17
+ 25757 1
+ 25654 5
= 25758 25759
imp 25760 89
all 25761
imp 25762 89
imp 129 25763
imp 25756 25764
all 25765
+ 10268 1
= 25767 133
imp 25768 89
all 25769
imp 25770 89
+ 10268 17
+ 25772 1
= 25773 156
imp 25774 89
all 25775
imp 25776 89
imp 129 25777
imp 25771 25778
all 25779
all 25780
spec 165 604 3448
spec 25781 604 25782
spec 25766 319 25783
spec 25751 597 25784
spec 107 604 3448
mp 25739 25785 25786
mp 603 25787 3448
mp 25703 25735 25788
mp 25682 25697 25789
+ 2624 1
= 25791 25461
imp 25792 89
all 25793
imp 25794 89
= 25674 2624
imp 25796 89
all 25797
imp 25798 89
= 25688 18103
imp 25800 89
all 25801
imp 25802 89
= 18104 5
imp 25804 89
all 25805
imp 25806 89
imp 25807 25692
imp 25803 25808
+ 25654 2697
+ 25810 1
= 25811 17
imp 25812 89
all 25813
imp 25814 89
= 25811 5
imp 25816 89
all 25817
imp 25818 89
imp 129 25819
imp 25815 25820
all 25821
spec 146 25695 3448
spec 25822 607 25823
spec 25809 608 25824
* 599 189
+ 25826 1
= 25827 2624
imp 25828 89
all 25829
imp 25830 89
= 25674 25826
imp 25832 89
all 25833
imp 25834 89
* 2521 319
= 25688 25836
imp 25837 89
all 25838
imp 25839 89
+ 25836 1
= 25841 5
imp 25842 89
all 25843
imp 25844 89
imp 25845 25692
imp 25840 25846
* 597 6
spec 25822 25848 25823
spec 25847 607 25849
= 25695 25848
= 25673 1
imp 25852 25692
spec 131 25695 3448
spec 25853 25848 25854
= 1 25826
mulS 597 5
law 25857
refl 25848
law 25859
subst 25856 25848 25695 25858 25860
mp 25851 25855 25861
mp 25835 25850 25862
= 25841 2792
imp 25864 89
all 25865
imp 25866 89
imp 9125 25867
imp 9296 25868
= 2698 2697
imp 25870 89
all 25871
imp 25872 89
= 19184 4382
imp 25874 89
all 25875
imp 25876 89
imp 129 25877
imp 25873 25878
all 25879
= 4486 133
imp 25881 89
all 25882
imp 25883 89
* 2892 17
+ 25885 1
= 25886 169
imp 25887 89
all 25888
imp 25889 89
imp 129 25890
imp 25884 25891
all 25892
all 25893
spec 178 597 3448
spec 25894 597 25895
spec 25880 6 25896
spec 25869 1 25897
mp 9292 25898 9331
mp 207 25899 3448
mp 25831 25863 25900
mp 25799 25825 25901
= 608 608
spec 25793 17 3448
mp 25903 25904 25559
intro 25905
mp 25795 25902 25906
mp 25678 25790 25907
mp 25634 25672 25908
= 608 605
= 25461 1
imp 25911 25647
spec 131 608 3448
spec 25912 605 25913
= 1 25448
refl 605
law 25916
subst 25915 605 400 3448 25917
subst 25911 400 605 25918 3448
mp 25910 25914 25919
mp 25630 25909 25920
mp 25624 25625 25921
intro 25922
mp 207 25923 15088
intro 25924
dne 25925
intro 25926
intro 25927
intro 25928
gen 25929
gen 25930
gen 25931
gen 25932
gen 25933
gen 25934
mp 618 25618 25935
intro 25936
mp 225 18631 23200
imp 1259 142
spec 131 5 3448
spec 25939 1 25940
subst 776 1 5 3448 5151
mp 125 25941 25942
mp 129 3448 25943
intro 25944
mp 1706 25938 25945
intro 25946
gen 25947
gen 25948
mp 596 25937 25949
intro 25950
+ 5 353
= 25952 148
spec 19637 353 3448
* 5 464
+ 17 25955
= 25956 1
spec 7720 353 7721
subst 25957 354 148 25413 25958
mp 25953 25954 25959
intro 25960
mp 19639 3448 25961
intro 25962
gen 25963
mp 357 25408 25964
intro 25965
dne 25966
intro 25967
gen 25968
gen 25969
gen 25970
gen 25971
mp 593 25951 25972
intro 25973
s 21609
* 25975 1
* 880 17
s 25977
= 25976 25978
imp 25979 89
all 25980
imp 25981 89
imp 1215 25982
all 25983
imp 25984 89
all 25985
imp 225 404
imp 265 25987
all 25988
* 6 548
s 25990
* 25991 1
* 806 17
s 25993
= 25992 25994
imp 25995 89
all 25996
imp 25997 89
imp 459 25998
all 25999
imp 26000 89
all 26001
imp 26002 89
imp 25989 26003
imp 395 26004
spec 478 17 3448
spec 26005 5 26006
mp 529 26007 3448
mp 536 26008 3448
= 5 886
imp 26010 89
all 26011
imp 26012 89
imp 26013 89
imp 884 26014
imp 26015 89
imp 735 24537
imp 719 26017
all 26018
all 26019
imp 26020 89
imp 26016 26021
imp 26022 89
imp 26023 89
all 26024
imp 26025 89
s 25410
* 463 400
+ 26028 17
* 26027 26029
+ 400 26030
= 26031 498
imp 26032 89
all 26033
imp 26034 89
imp 26035 89
imp 496 26036
imp 26037 89
* 2267 133
s 26039
* 2266 555
+ 26041 148
* 26040 26042
+ 555 26043
= 26044 557
imp 26045 89
all 26046
imp 26047 89
imp 26048 89
imp 554 26049
imp 26050 89
imp 564 26051
imp 547 26052
all 26053
all 26054
imp 26055 89
imp 26038 26056
imp 26057 89
s 344
* 338 148
+ 26060 5
* 26059 26061
+ 148 26062
spec 26024 26063 3448
= 25 463
imp 26065 89
all 26066
imp 26067 89
spec 18194 338 18195
= 149 463
imp 26070 89
all 26071
imp 26072 89
imp 3464 142
imp 13321 26074
spec 16904 133 16905
spec 26075 338 26076
mp 897 26077 3448
+ 1511 1
= 26079 463
imp 26080 89
all 26081
imp 26082 89
= 149 1511
imp 26084 89
all 26085
imp 26086 89
= 3031 13019
imp 26088 89
all 26089
imp 26090 89
+ 13019 1
= 26092 5
imp 26093 89
all 26094
imp 26095 89
imp 26096 3464
imp 26091 26097
spec 8806 786 8807
spec 26098 338 26099
= 133 786
spec 23087 786 23088
= 1 1511
spec 56 133 3448
refl 786
law 26105
subst 26103 786 133 26104 26106
mp 26101 26102 26107
mp 26087 26100 26108
= 26092 604
imp 26110 89
all 26111
imp 26112 89
imp 3464 26113
imp 5214 26114
= 252 599
imp 26116 89
all 26117
imp 26118 89
+ 9022 1
= 26120 2624
imp 26121 89
all 26122
imp 26123 89
imp 129 26124
imp 26119 26125
all 26126
= 26120 169
imp 26128 89
all 26129
imp 26130 89
imp 129 26131
imp 529 26132
all 26133
all 26134
spec 178 51 3448
spec 26135 189 26136
spec 26127 133 26137
spec 26115 133 26138
mp 5210 26139 5223
mp 16959 26140 24104
mp 26083 26109 26141
mp 26073 26078 26142
mp 26068 26069 26143
mp 496 3448 26144
* 1 26061
+ 26146 148
* 26147 339
+ 26148 5
= 26063 26149
spec 26033 26147 3448
s 506
* 26152 26029
+ 400 26153
* 1 26029
+ 26155 400
* 26156 464
+ 26157 17
= 26154 26158
s 25288
* 879 548
+ 26161 5
* 26160 26162
+ 548 26163
* 1 26162
+ 26165 548
* 26166 880
+ 26167 5
= 26164 26168
all 26169
s 25307
* 2266 17
+ 26172 5
* 26171 26173
+ 17 26174
* 1 26173
+ 26176 17
* 26177 2267
+ 26178 5
= 26175 26179
all 26180
all 26181
spec 491 338 3448
spec 26182 148 26183
spec 26170 5 26184
spec 26159 1 26185
mp 26150 26151 26186
intro 26187
mp 26035 26145 26188
intro 26189
mp 26038 3448 26190
= 25350 26043
imp 26192 89
all 26193
imp 26194 89
* 1531 1
= 26196 5
imp 26197 89
all 26198
imp 26199 89
= 5399 1537
imp 26201 89
all 26202
imp 26203 89
imp 26204 89
imp 1535 26205
imp 26206 89
imp 26200 26207
imp 1544 26208
+ 26161 133
* 25978 26210
* 10459 1
= 26212 5
imp 26213 89
all 26214
imp 26215 89
+ 908 5
= 26217 19826
imp 26218 89
all 26219
imp 26220 89
imp 26221 89
imp 19825 26222
imp 26223 89
imp 26216 26224
imp 19833 26225
all 26226
* 2352 1
= 26228 5
imp 26229 89
all 26230
imp 26231 89
+ 2357 5
= 26233 2359
imp 26234 89
all 26235
imp 26236 89
imp 26237 89
imp 2356 26238
imp 26239 89
imp 26232 26240
imp 2366 26241
all 26242
all 26243
+ 2285 5
= 26245 498
imp 26246 89
all 26247
imp 26248 89
imp 26249 89
imp 496 26250
imp 26251 89
imp 510 26252
imp 23758 26253
all 26254
all 26255
all 26256
spec 524 548 3448
spec 26257 400 26258
spec 26244 5 26259
spec 26227 1 26260
spec 26209 26211 26261
mp 564 26262 3448
= 25350 26040
imp 26264 89
all 26265
imp 26266 89
* 11221 148
s 26268
= 26196 26269
imp 26270 89
all 26271
imp 26272 89
* 26269 5
= 26196 26274
imp 26275 89
all 26276
imp 26277 89
imp 26273 26278
= 26212 17
imp 26280 89
all 26281
imp 26282 89
= 26212 69
imp 26284 89
all 26285
imp 26286 89
imp 26283 26287
all 26288
spec 285 25975 3448
spec 26289 25978 26290
spec 26279 26210 26291
* 23782 1
= 26293 26269
imp 26294 89
all 26295
imp 26296 89
imp 15821 26297
spec 26298 5 3448
mp 547 26299 3448
mp 26267 26292 26300
mp 26195 26263 26301
intro 26302
intro 26303
gen 26304
gen 26305
mp 26055 26191 26306
intro 26307
mp 26058 26064 26308
intro 26309
mp 26026 3448 26310
intro 26311
gen 26312
mp 25986 26009 26313
intro 26314
dne 26315
intro 26316
intro 26317
intro 26318
gen 26319
gen 26320
gen 26321
gen 26322
mp 588 25974 26323
intro 26324
mp 496 3448 3448
intro 26326
intro 26327
mp 504 3448 26328
intro 26329
dne 26330
mp 496 3448 26331
mp 502 3448 3448
intro 26333
intro 26334
mp 504 3448 26335
intro 26336
dne 26337
= 16978 886
imp 26339 89
all 26340
imp 26341 89
= 25288 17
imp 26343 89
all 26344
+ 2272 148
= 3042 26346
imp 26347 89
all 26348
imp 26349 89
* 8 880
+ 26351 133
= 16978 26352
spec 26348 8 3448
* 18 2267
+ 26355 148
= 16781 26356
* 5 880
+ 26358 133
subst 6071 548 26359 3448 8208
* 17 2267
+ 26361 148
+ 26362 1
= 26363 26356
* 2267 5
= 1 26365
refl 25288
law 26367
subst 26366 25288 17 3448 26368
subst 1032 17 25288 26369 4459
+ 26362 26365
= 26371 1
* 5 12160
+ 12172 133
+ 26373 26374
+ 5 26375
+ 7780 26376
+ 12161 26377
+ 1 26378
= 1 26356
= 26356 1
+ 26373 12172
+ 5 26382
+ 7780 26383
+ 12161 26384
+ 1 26385
+ 26386 133
* 17 12162
+ 26388 17316
+ 17 26389
+ 12180 26390
+ 12181 26391
+ 5 26392
+ 26393 148
= 26394 1
+ 26385 133
+ 1 26396
+ 26392 148
+ 5 26398
= 26399 8
= 26398 1
+ 26384 133
+ 12161 26402
+ 26391 148
+ 12181 26404
= 26405 12182
= 26404 1
+ 26383 133
+ 7780 26408
+ 26390 148
+ 12180 26410
= 26411 12184
= 26410 1
+ 26382 133
+ 5 26414
+ 26389 148
+ 17 26416
= 26417 25
+ 26389 1
+ 26388 17317
= 26419 26420
* 548 555
* 133 26422
+ 26423 5
+ 26424 1
+ 26423 8
= 26425 26426
all 26427
spec 23 26373 3448
spec 26428 12172 26429
spec 26421 133 26430
refl 26415
law 26432
subst 26418 26414 26375 26431 26433
+ 26390 1
+ 17 26419
= 26435 26436
spec 7663 26382 7664
spec 26437 133 26438
subst 26413 26415 26376 26434 26439
refl 26409
law 26441
subst 26412 26408 26376 26440 26442
+ 26391 1
+ 12180 26435
= 26444 26445
+ 12187 5
+ 26447 1
= 26448 12188
all 26449
spec 23 7780 3448
spec 26450 26383 26451
spec 26446 133 26452
subst 26407 26409 26377 26443 26453
refl 26403
law 26455
subst 26406 26402 26377 26454 26456
+ 26392 1
+ 12181 26444
= 26458 26459
* 17 26422
+ 26461 5
+ 26462 1
+ 26461 8
= 26463 26464
all 26465
spec 23 12161 3448
spec 26466 26384 26467
spec 26460 133 26468
subst 26401 26403 26378 26457 26469
refl 26397
law 26471
subst 26400 26396 26378 26470 26472
+ 26393 1
+ 5 26458
= 26474 26475
spec 22 26385 17732
spec 26476 133 26477
subst 26395 26397 26379 26473 26478
= 26356 7652
= 26355 1
+ 12160 400
+ 51 26482
* 13 26483
+ 12162 548
+ 51 26485
* 16831 26486
= 26487 1
+ 12161 7780
+ 1 26489
+ 26490 26383
+ 12181 12180
+ 5 26492
+ 26493 26390
= 26494 1
+ 26489 26383
+ 1 26496
+ 26492 26390
+ 5 26498
= 26499 8
+ 26492 1
= 26501 12185
spec 26466 7780 26467
spec 26502 26383 26503
refl 26497
law 26505
subst 26500 26496 26385 26504 26506
+ 26493 1
+ 5 26501
= 26508 26509
spec 22 26489 17732
spec 26510 26383 26511
subst 26495 26497 26386 26507 26512
* 1 26483
* 5 26483
+ 26514 26515
* 5 26486
* 17 26486
+ 26517 26518
= 26519 1
+ 26490 26515
+ 26493 26518
= 26522 26508
= 26518 1
* 5 26482
+ 7896 26525
* 17 26485
+ 11340 26527
= 26528 1
+ 5 26525
+ 17 26527
= 26531 25
+ 12162 1
* 17 26533
+ 26388 70
= 26534 26535
* 133 8
+ 169 274
= 26537 26538
all 26539
spec 74 5 3448
spec 26540 12160 26541
spec 26536 400 26542
refl 26530
law 26544
subst 26532 26525 26382 26543 26545
+ 1 26527
= 26528 26547
refl 26526
law 26549
subst 26548 7896 5 18255 26550
subst 26529 26530 26383 26546 26551
* 17 252
+ 11340 70
= 26553 26554
spec 26540 51 26541
spec 26555 26482 26556
subst 26524 26526 26383 26552 26557
refl 26521
law 26559
subst 26523 26515 26383 26558 26560
+ 1 26518
= 26519 26562
= 26517 1
* 1 26482
+ 52 26565
* 5 26485
+ 7896 26567
= 26568 1
+ 1 26565
+ 5 26567
= 26571 8
* 5 26533
+ 12181 59
= 26573 26574
spec 73 12160 7906
spec 26575 400 26576
refl 26570
law 26578
subst 26572 26565 26489 26577 26579
+ 1 26567
= 26568 26581
refl 26566
law 26583
subst 26582 52 1 7914 26584
subst 26569 26570 26490 26580 26585
spec 7921 26482 7922
subst 26564 26566 26490 26586 26587
refl 26516
law 26589
subst 26563 26514 26490 26588 26590
subst 26520 26521 26491 26561 26591
* 16831 1
+ 59 70
= 26593 26594
spec 80 1 3448
spec 79 5 26596
spec 26595 26483 26597
subst 26488 26516 26491 26592 26598
subst 26488 26491 26386 26513 26599
* 13 880
* 16831 2267
= 26602 26593
= 2267 1
+ 26482 51
+ 26485 51
= 26606 1
+ 51 400
+ 12160 26608
+ 12162 252
+ 51 26533
= 26610 26611
+ 26422 8
+ 26422 1
+ 5 26614
= 26613 26615
all 26616
spec 34 12160 3448
spec 26617 51 26618
spec 26612 400 26619
+ 12160 7842
+ 12162 12355
= 26622 26533
spec 22619 51 22620
refl 26621
law 26625
subst 26623 7842 26608 26624 26626
+ 26485 1
+ 12162 2704
= 26628 26629
+ 26422 5
+ 26631 1
= 26632 26613
all 26633
spec 23 12160 3448
spec 26634 400 26635
spec 26630 51 26636
subst 26607 26621 26609 26627 26637
subst 26607 26609 26483 26620 26638
s 26482
= 1 26606
+ 26482 0
s 26642
+ 26485 0
s 26644
= 26645 214
add0 26482
law 26647
refl 26643
law 26649
subst 26646 26642 26482 26648 26650
addS 26482 0
law 26652
subst 26607 26643 26640 26651 26653
refl 26605
law 26655
subst 26641 26605 26640 26654 26656
= 2267 214
= 2266 1
* 7830 400
* 26608 548
= 26661 1
+ 400 12160
spec 22619 12160 22620
+ 13019 12160
+ 2236 12162
+ 1 12162
= 26666 26667
spec 56 400 3448
refl 26665
law 26670
subst 26668 13019 400 26669 26671
* 26608 1
+ 55 1120
= 26673 26674
spec 7821 148 7822
spec 26675 400 26676
subst 26662 26665 26663 26672 26677
subst 26662 26663 26482 26664 26678
= 2266 12168
= 599 1
= 1 7842
= 7842 1
= 7364 214
add0 148
law 26685
refl 19129
law 26687
subst 26684 17194 148 26686 26688
addS 148 0
law 26690
subst 26683 19129 597 26689 26691
refl 7649
law 26693
subst 26682 7649 597 26692 26694
subst 26681 7649 7830 7848 26695
refl 879
law 26697
subst 26680 597 7830 26696 26698
subst 26659 26660 26482 26679 26699
refl 880
law 26701
subst 26658 879 26482 26700 26702
subst 26604 26640 26605 26657 26703
subst 26604 26605 26483 26639 26704
refl 26601
law 26706
subst 26603 880 26483 26705 26707
= 26355 2272
refl 26351
law 26710
subst 26709 8 13 22975 26711
subst 26481 26601 26484 26708 26712
subst 26481 26484 26386 26600 26713
refl 26352
law 26715
subst 26480 26351 26386 26714 26716
subst 26381 26387 26379 26479 26717
subst 26380 26352 26379 26718 26716
+ 26376 26490
+ 17316 148
+ 26388 26721
+ 17 26722
+ 26723 26493
= 26724 1
+ 7780 26375
+ 12161 26726
+ 1 26727
+ 5 26728
+ 12180 26722
+ 12181 26730
+ 5 26731
+ 17 26732
= 26733 1
+ 5 26727
+ 1 26735
+ 17 26731
+ 5 26737
= 26738 8
= 26737 1
+ 5 26726
+ 12161 26741
+ 17 26730
+ 12181 26743
= 26744 12182
+ 17 12184
+ 12180 25
= 26746 26747
spec 7643 7780 7644
spec 26748 26375 26749
refl 26742
law 26751
subst 26745 26741 26377 26750 26752
+ 17 12182
+ 12181 25
= 26754 26755
spec 7643 12161 7644
spec 26756 26726 26757
subst 26740 26742 26378 26753 26758
refl 26736
law 26760
subst 26739 26735 26378 26759 26761
spec 7643 1 7644
spec 32 26727 26763
subst 26734 26736 26379 26762 26764
+ 26375 26490
+ 5 26766
+ 26722 26493
+ 17 26768
= 26769 25
= 26768 1
+ 7780 26374
+ 12161 26772
+ 1 26773
+ 26373 26774
+ 12180 26721
+ 12181 26776
+ 5 26777
+ 26388 26778
= 26779 1
+ 26373 26773
+ 1 26781
+ 26388 26777
+ 5 26783
= 26784 8
= 26783 1
+ 26373 26772
+ 12161 26787
+ 26388 26776
+ 12181 26789
= 26790 12182
+ 26388 12184
+ 26388 1
+ 12180 26793
= 26792 26794
+ 26423 1
+ 5 26796
= 26426 26797
all 26798
spec 34 26373 3448
spec 26799 7780 26800
spec 26795 26374 26801
refl 26788
law 26803
subst 26791 26787 26726 26802 26804
+ 26388 12182
+ 12181 26793
= 26806 26807
spec 26799 12161 26800
spec 26808 26772 26809
subst 26786 26788 26727 26805 26810
refl 26782
law 26812
subst 26785 26781 26727 26811 26813
+ 26388 8
+ 5 26793
= 26815 26816
spec 26799 1 26800
spec 26817 26773 26818
subst 26780 26782 26728 26814 26819
+ 26374 26490
+ 26373 26821
+ 26721 26493
+ 26388 26823
= 26824 26793
= 26823 1
+ 12161 17267
+ 1 26827
+ 12172 26828
+ 12180 148
+ 12181 26830
+ 5 26831
+ 17316 26832
= 26833 1
+ 12172 26827
+ 1 26835
+ 17316 26831
+ 5 26837
= 26838 8
= 26837 1
+ 12172 17267
+ 12161 26841
+ 17316 26830
+ 12181 26843
= 26844 12182
+ 17316 12184
+ 12180 17317
= 26846 26847
+ 22232 8
+ 22232 1
+ 5 26850
= 26849 26851
all 26852
spec 34 12172 3448
spec 26853 7780 26854
spec 26848 133 26855
refl 26842
law 26857
subst 26845 26841 26772 26856 26858
+ 17316 12182
+ 12181 17317
= 26860 26861
spec 26853 12161 26854
spec 26862 17267 26863
subst 26840 26842 26773 26859 26864
refl 26836
law 26866
subst 26839 26835 26773 26865 26867
+ 17316 8
+ 5 17317
= 26869 26870
spec 26853 1 26854
spec 26871 26827 26872
subst 26834 26836 26774 26868 26873
+ 133 26490
+ 12172 26875
+ 148 26493
+ 17316 26877
= 26878 17317
= 26877 1
+ 133 26489
+ 1 26881
+ 148 26492
+ 5 26883
= 26884 8
= 26883 1
+ 12161 17274
+ 12181 17276
= 26888 12182
refl 26887
law 26890
subst 26889 17274 17267 17279 26891
+ 148 12182
+ 12181 149
= 26893 26894
spec 7712 12161 7713
spec 26895 7780 26896
subst 26886 26887 26827 26892 26897
refl 26882
law 26899
subst 26885 26881 26827 26898 26900
spec 7712 1 7713
spec 7837 26489 26902
subst 26880 26882 26828 26901 26903
refl 26876
law 26905
subst 26879 26875 26828 26904 26906
+ 26721 1
+ 17316 149
= 26908 26909
+ 22232 5
+ 26911 1
= 26912 26849
all 26913
spec 23 12172 3448
spec 26914 133 26915
spec 26910 26490 26916
subst 26826 26876 26829 26907 26917
subst 26826 26829 26774 26874 26918
refl 26822
law 26920
subst 26825 26821 26774 26919 26921
+ 26722 1
+ 26388 26908
= 26923 26924
spec 26428 26374 26429
spec 26925 26490 26926
subst 26771 26822 26775 26922 26927
subst 26771 26775 26728 26820 26928
refl 26767
law 26930
subst 26770 26766 26728 26929 26931
+ 26723 1
+ 17 26923
= 26933 26934
spec 7663 26375 7664
spec 26935 26490 26936
subst 26725 26767 26729 26932 26937
subst 26725 26729 26379 26765 26938
+ 26376 25288
+ 26723 26365
= 26941 26933
= 26365 1
* 26483 1
* 26486 5
= 26945 1
* 26482 1
+ 55 26947
* 26485 5
+ 2416 26949
= 26950 1
+ 1 26947
+ 5 26949
= 26953 8
= 26949 1
+ 20723 1120
* 12162 5
+ 26957 1976
= 26958 1
+ 12161 1120
+ 12181 1976
= 26961 12182
refl 26960
law 26963
subst 26962 1120 7780 12228 26964
= 26958 23220
= 26957 1
* 148 7780
* 400 12180
= 26969 1
* 5339 400
* 12172 1
* 5 1120
= 26972 26973
spec 85 148 5549
spec 26974 400 26975
* 1153 400
* 1118 548
= 26978 12168
refl 26977
law 26980
subst 26979 1153 5339 7783 26981
= 1 26978
spec 24166 1 24167
spec 5828 400 26984
subst 26983 26977 26968 26985 26981
subst 26970 26977 26971 26982 26986
subst 26970 26971 12161 26976 26987
* 400 1976
= 26989 1120
refl 20724
law 26991
subst 26990 1120 7780 12228 26992
* 12162 1
* 400 1978
= 26994 26995
spec 24166 400 24167
spec 26996 1 26997
subst 26967 20724 26968 26993 26998
subst 26967 26968 12161 26988 26999
refl 26956
law 27001
subst 26966 20723 12161 27000 27002
subst 26959 26960 26489 26965 27003
* 26485 1
+ 26994 1978
= 27005 27006
* 26631 1
* 26422 1
+ 27009 59
= 27008 27010
all 27011
spec 80 12160 3448
spec 27012 400 27013
spec 27007 1 27014
subst 26955 26956 26489 27004 27015
refl 26952
law 27017
subst 26954 26947 26489 27016 27018
+ 1 26949
= 26950 27020
refl 26948
law 27022
subst 27021 55 1 7810 27023
subst 26951 26952 26490 27019 27024
* 26486 1
+ 55 27005
= 27026 27027
spec 7821 26482 7822
spec 27028 1 27029
subst 26946 26948 26490 27025 27030
= 26365 64
subst 27032 880 26483 26705 26368
subst 26943 26944 26490 27031 27033
refl 26940
law 27035
subst 26942 25288 26490 27034 27036
+ 1 26365
= 26371 27038
= 26362 1
= 26362 7652
= 26361 1
= 26361 70
refl 26358
law 27044
subst 27043 880 26483 26705 27045
subst 27042 26515 26383 26558 27046
refl 26359
law 27048
subst 27041 26358 26383 27047 27049
subst 27040 26408 26376 26440 27050
+ 26359 25288
refl 27052
law 27053
subst 27039 26359 26376 27051 27054
subst 26372 26940 26720 27037 27055
subst 26372 26720 26379 26939 27056
subst 26372 26379 26352 26719 27057
subst 26364 25288 17 26370 27058
subst 26357 26359 548 26360 27059
mp 26353 26354 27060
intro 27061
mp 26350 3448 27062
intro 27063
gen 27064
mp 26345 3448 27065
intro 27066
dne 27067
mp 26342 3448 27068
intro 27069
gen 27070
mp 501 26338 27071
intro 27072
dne 27073
mp 515 26332 27074
intro 27075
intro 27076
intro 27077
gen 27078
gen 27079
gen 27080
gen 27081
gen 27082
mp 525 26325 27083
intro 27084
* 702 1244
+ 133 27086
= 27087 1
* 17 5316
* 1 27089
+ 5 20056
+ 27090 27091
+ 5661 27092
+ 6510 27093
+ 64 27094
* 5 1244
+ 27096 133
* 27097 597
+ 27098 17
= 1 27099
= 27099 1
+ 27090 20056
+ 5661 27102
+ 6510 27103
+ 64 27104
+ 27105 5
* 5 1379
* 133 10986
* 5 27108
+ 133 5840
+ 27109 27110
+ 20700 27111
+ 27107 27112
+ 5535 27113
+ 27114 17
= 27115 1
+ 27104 5
+ 64 27117
+ 27113 17
+ 5535 27119
+ 5535 1
= 27120 27121
= 27119 1
+ 27103 5
+ 6510 27124
+ 27112 17
+ 27107 27126
+ 27107 1
= 27127 27128
= 27126 1
+ 27102 5
+ 5661 27131
+ 27111 17
+ 20700 27133
+ 20700 1
= 27134 27135
= 27133 1
+ 20056 5
+ 27090 27138
+ 27110 17
+ 27109 27140
+ 27109 1
= 27141 27142
= 27140 1
+ 5 1384
+ 17 27145
+ 133 25
+ 17 134
= 27147 27148
spec 7838 5 7839
spec 27149 1384 27150
+ 1384 5
+ 17 27152
+ 5840 17
+ 133 27154
= 27155 134
+ 5840 1
= 27157 20064
spec 15 1384 3448
spec 27158 5 27159
refl 27153
law 27161
subst 27156 27152 27145 27160 27162
+ 27110 1
+ 133 27157
= 27164 27165
spec 7857 1384 7858
spec 27166 5 27167
subst 27144 27153 27146 27163 27168
subst 27144 27146 27091 27151 27169
refl 27139
law 27171
subst 27143 27138 27091 27170 27172
+ 27111 1
+ 27109 27164
= 27174 27175
* 148 18409
* 17 27177
+ 27178 5
+ 27179 1
+ 27178 8
= 27180 27181
all 27182
spec 23 27090 3448
spec 27183 20056 27184
spec 27176 5 27185
subst 27137 27139 27092 27173 27186
refl 27132
law 27188
subst 27136 27131 27092 27187 27189
+ 27112 1
+ 20700 27174
= 27191 27192
* 17 12160
+ 27194 5
+ 27195 1
+ 27194 8
= 27196 27197
all 27198
spec 23 5661 3448
spec 27199 27102 27200
spec 27193 5 27201
subst 27130 27132 27093 27190 27202
refl 27125
law 27204
subst 27129 27124 27093 27203 27205
+ 27113 1
+ 27107 27191
= 27207 27208
* 17 13913
+ 27210 5
+ 27211 1
+ 27210 8
= 27212 27213
all 27214
spec 23 6510 3448
spec 27215 27103 27216
spec 27209 5 27217
subst 27123 27125 27094 27206 27218
refl 27118
law 27220
subst 27122 27117 27094 27219 27221
+ 27114 1
+ 5535 27207
= 27223 27224
+ 27152 1
+ 1384 8
= 27226 27227
all 27228
spec 23 64 3448
spec 27229 27104 27230
spec 27225 5 27231
subst 27116 27118 27095 27222 27232
= 27099 42
= 27098 1
+ 5661 17
+ 64 27236
* 27237 7635
+ 20700 133
+ 5535 27239
* 27240 7830
= 27241 1
+ 64 6510
+ 27243 27103
+ 5535 27107
+ 27245 1
+ 5535 27128
= 27246 27247
spec 27229 6510 27230
spec 27248 27103 27249
* 64 7635
* 27236 7635
+ 27251 27252
* 5535 7830
* 27239 7830
+ 27254 27255
= 27256 1
+ 27243 27252
+ 27245 27255
= 27259 27246
= 27255 1
+ 5661 27090
+ 27262 20056
+ 20700 27109
+ 27264 1
+ 20700 27142
= 27265 27266
spec 27199 27090 27200
spec 27267 20056 27268
* 5661 7635
+ 27270 20059
* 20700 7830
+ 27272 20060
= 27273 1
+ 27262 20059
+ 27264 20060
= 27276 27265
refl 27275
law 27278
subst 27277 20059 20056 20079 27279
+ 1 20060
= 27273 27281
= 27272 1
* 5661 51
* 5661 133
+ 27284 27285
* 20700 51
* 20700 148
+ 27287 27288
= 27289 1
+ 5661 27285
+ 20700 27288
= 27292 27135
= 27288 1
* 1384 133
* 1 27295
* 5840 148
* 5 27297
= 27298 59
spec 5866 133 5867
refl 27296
law 27301
subst 27299 27295 27089 27300 27302
* 20700 1
* 5 5864
= 27304 27305
spec 85 1384 5549
spec 27306 133 27307
subst 27294 27296 27090 27303 27308
refl 27291
law 27310
subst 27293 27285 27090 27309 27311
+ 1 27288
= 27289 27313
spec 53 5661 3448
refl 27286
law 27316
subst 27314 27284 5661 27315 27317
subst 27290 27291 27262 27312 27318
* 20700 252
+ 27287 27304
= 27320 27321
* 27194 8
* 27194 5
* 27194 1
+ 27324 27325
= 27323 27326
all 27327
spec 74 5661 3448
spec 27328 51 27329
spec 27322 133 27330
subst 27283 27286 27262 27319 27331
refl 27271
law 27333
subst 27282 27270 27262 27332 27334
subst 27274 27275 27263 27280 27335
* 27239 1
+ 27304 274
= 27337 27338
* 27195 1
+ 27325 59
= 27340 27341
all 27342
spec 80 5661 3448
spec 27343 17 27344
spec 27339 7635 27345
subst 27261 27271 27263 27336 27346
subst 27261 27263 27103 27269 27347
refl 27258
law 27349
subst 27260 27252 27103 27348 27350
+ 1 27255
= 27256 27352
= 27254 1
* 64 51
+ 27355 6530
* 5535 51
* 5535 148
+ 27357 27358
= 27359 1
+ 64 6530
+ 5535 27358
= 27362 27121
refl 27361
law 27364
subst 27363 6530 6510 6531 27365
+ 1 27358
= 27359 27367
spec 53 64 3448
refl 27356
law 27370
subst 27368 27355 64 27369 27371
subst 27360 27361 27243 27366 27372
* 5535 252
+ 27357 5546
= 27374 27375
* 1384 8
* 1384 5
+ 27378 5606
= 27377 27379
all 27380
spec 74 64 3448
spec 27381 51 27382
spec 27376 133 27383
subst 27354 27356 27243 27373 27384
refl 27253
law 27386
subst 27353 27251 27243 27385 27387
subst 27257 27258 27244 27351 27388
* 27240 1
+ 5546 27337
= 27390 27391
* 27152 1
+ 5606 59
= 27393 27394
all 27395
spec 80 64 3448
spec 27396 27236 27397
spec 27392 7635 27398
subst 27242 27253 27244 27389 27399
subst 27242 27244 27105 27250 27400
* 27237 319
* 27240 597
= 27403 27390
refl 27402
law 27405
subst 27404 319 7635 19140 27406
* 1 597
= 27098 27408
= 27097 1
+ 64 5661
+ 27411 17
+ 5535 20700
+ 27413 1
+ 5535 27135
= 27414 27415
spec 27229 5661 27230
spec 27416 17 27417
= 27097 16781
= 27096 1
* 1 27145
* 5 25
+ 5535 59
= 27422 27423
spec 73 5 7906
spec 27424 1384 27425
= 27096 59
= 1244 1
= 1244 42
refl 481
law 27430
subst 27429 384 1384 5342 27431
subst 27428 27152 27145 27160 27432
refl 484
law 27434
subst 27427 481 27145 27433 27435
subst 27420 27421 27411 27426 27436
refl 485
law 27438
subst 27419 484 27411 27437 27439
subst 27410 27412 27237 27418 27440
refl 486
law 27442
subst 27409 485 27237 27441 27443
subst 27235 27402 27238 27407 27444
subst 27235 27238 27105 27401 27445
refl 487
law 27447
subst 27234 486 27105 27446 27448
subst 27101 27106 27095 27233 27449
subst 27100 487 27095 27450 27448
+ 27090 27145
+ 5661 27452
+ 6510 27453
+ 64 27454
+ 17 27455
+ 17 5840
+ 27109 27457
+ 20700 27458
+ 27107 27459
+ 5535 27460
+ 133 27461
= 27462 1
+ 17 27454
+ 64 27464
+ 133 27460
+ 5535 27466
= 27467 27121
= 27466 1
+ 17 27453
+ 6510 27470
+ 133 27459
+ 27107 27472
= 27473 27128
= 27472 1
+ 17 27452
+ 5661 27476
+ 133 27458
+ 20700 27478
= 27479 27135
= 27478 1
+ 27090 27146
+ 133 27457
+ 27109 27483
= 27484 27142
refl 27482
law 27486
subst 27485 27146 27091 27151 27487
+ 133 27142
+ 27109 134
= 27489 27490
spec 7838 27090 7839
spec 27491 27145 27492
subst 27481 27482 27092 27488 27493
refl 27477
law 27495
subst 27480 27476 27092 27494 27496
+ 133 27135
+ 20700 134
= 27498 27499
spec 7838 5661 7839
spec 27500 27452 27501
subst 27475 27477 27093 27497 27502
refl 27471
law 27504
subst 27474 27470 27093 27503 27505
+ 133 27128
+ 27107 134
= 27507 27508
spec 7838 6510 7839
spec 27509 27453 27510
subst 27469 27471 27094 27506 27511
refl 27465
law 27513
subst 27468 27464 27094 27512 27514
+ 133 27121
+ 5535 134
= 27516 27517
spec 7838 64 7839
spec 27518 27454 27519
subst 27463 27465 27095 27515 27520
= 27087 134
= 27086 1
+ 1 5584
+ 51 27524
* 27525 27145
+ 5 5812
+ 51 27527
* 27528 27457
= 27529 1
+ 6510 27262
+ 64 27531
+ 27145 27532
+ 27107 27264
+ 5535 27534
+ 27457 27535
= 27536 1
+ 27090 1384
+ 5661 27538
+ 6510 27539
+ 64 27540
+ 5 27541
+ 27109 5840
+ 20700 27543
+ 27107 27544
+ 5535 27545
+ 17 27546
= 27547 1
+ 5 27540
+ 64 27549
+ 17 27545
+ 5535 27551
= 27552 27121
= 27551 1
+ 5 27539
+ 6510 27555
+ 17 27544
+ 27107 27557
= 27558 27128
= 27557 1
+ 5 27538
+ 5661 27561
+ 17 27543
+ 20700 27563
= 27564 27135
+ 17 27142
+ 27109 25
= 27566 27567
spec 7643 27090 7644
spec 27568 1384 27569
refl 27562
law 27571
subst 27565 27561 27452 27570 27572
+ 17 27135
+ 20700 25
= 27574 27575
spec 7643 5661 7644
spec 27576 27538 27577
subst 27560 27562 27453 27573 27578
refl 27556
law 27580
subst 27559 27555 27453 27579 27581
+ 17 27128
+ 27107 25
= 27583 27584
spec 7643 6510 7644
spec 27585 27539 27586
subst 27554 27556 27454 27582 27587
refl 27550
law 27589
subst 27553 27549 27454 27588 27590
+ 17 27121
+ 5535 25
= 27592 27593
spec 7643 64 7644
spec 27594 27540 27595
subst 27548 27550 27455 27591 27596
+ 1384 27532
+ 5 27598
+ 5840 27535
+ 17 27600
= 27601 25
= 27600 1
+ 1384 27531
+ 64 27604
+ 5840 27534
+ 5535 27606
= 27607 27121
= 27606 1
+ 1384 27262
+ 6510 27610
+ 5840 27264
+ 27107 27612
= 27613 27128
= 27612 1
+ 1384 27090
+ 5661 27616
+ 5840 27109
+ 20700 27618
= 27619 27135
spec 27158 27090 27159
refl 27617
law 27622
subst 27620 27616 27538 27621 27623
+ 5840 27135
+ 20700 27157
= 27625 27626
+ 12160 8
+ 12160 1
+ 5 27629
= 27628 27630
all 27631
spec 34 1384 3448
spec 27632 5661 27633
spec 27627 27090 27634
subst 27615 27617 27539 27624 27635
refl 27611
law 27637
subst 27614 27610 27539 27636 27638
+ 5840 27128
+ 27107 27157
= 27640 27641
spec 27632 6510 27633
spec 27642 27262 27643
subst 27609 27611 27540 27639 27644
refl 27605
law 27646
subst 27608 27604 27540 27645 27647
+ 5840 27121
+ 5535 27157
= 27649 27650
spec 27632 64 27633
spec 27651 27531 27652
subst 27603 27605 27541 27648 27653
refl 27599
law 27655
subst 27602 27598 27541 27654 27656
+ 27457 1
+ 17 27157
= 27658 27659
spec 7663 1384 7664
spec 27660 27532 27661
subst 27537 27599 27542 27657 27662
subst 27537 27542 27455 27597 27663
* 51 27145
* 27524 27145
+ 27665 27666
* 51 27457
* 27527 27457
+ 27668 27669
= 27670 1
+ 27145 27666
+ 27457 27669
= 27673 27658
= 27669 1
+ 6510 27090
+ 27411 27676
+ 27107 27109
+ 27413 27678
= 27679 1
+ 5661 27676
+ 64 27681
+ 20700 27678
+ 5535 27683
= 27684 27121
+ 20700 27128
+ 27107 27135
= 27686 27687
+ 27194 1
+ 5 27689
= 27197 27690
all 27691
spec 34 5661 3448
spec 27692 6510 27693
spec 27688 27090 27694
refl 27682
law 27696
subst 27685 27681 27531 27695 27697
spec 27416 27676 27417
subst 27680 27682 27532 27698 27699
* 5584 27145
+ 27421 27701
* 5 27457
* 5812 27457
+ 27703 27704
= 27705 1
+ 27411 27701
+ 27413 27704
= 27708 27414
= 27704 1
* 5584 1384
+ 6513 27711
* 5812 5840
+ 6514 27713
= 27714 1
+ 6510 27711
+ 27107 27713
= 27717 27128
= 27713 1
* 1 5634
* 148 5840
* 5 27721
= 27722 59
= 27721 1
* 1243 148
= 27725 5339
refl 5641
law 27727
subst 27726 384 1384 5342 27728
= 1 27725
* 148 274
= 20762 27731
spec 5829 17 5830
spec 27732 133 27733
subst 27730 5641 5634 27734 27728
subst 27724 5641 27295 27729 27735
subst 27724 27295 27089 27300 27736
refl 27720
law 27738
subst 27723 5634 27089 27737 27739
spec 5815 1384 5816
subst 27719 27720 27090 27740 27741
refl 27716
law 27743
subst 27718 27711 27090 27742 27744
+ 1 27713
= 27714 27746
refl 27712
law 27748
subst 27747 6513 6510 6523 27749
subst 27715 27716 27676 27745 27750
* 5812 25
+ 6514 5813
= 27752 27753
* 1374 8
* 1374 5
* 1374 1
+ 27756 27757
= 27755 27758
all 27759
spec 74 5584 3448
spec 27760 5 27761
spec 27754 1384 27762
subst 27710 27712 27676 27751 27763
refl 27707
law 27765
subst 27709 27701 27676 27764 27766
+ 1 27704
= 27705 27768
refl 27702
law 27770
subst 27769 27421 27411 27426 27771
subst 27706 27707 27677 27767 27772
* 27527 1
+ 59 5813
= 27774 27775
spec 79 5584 26596
spec 27776 27145 27777
subst 27675 27702 27677 27773 27778
subst 27675 27677 27532 27700 27779
refl 27672
law 27781
subst 27674 27666 27532 27780 27782
+ 1 27669
= 27670 27784
= 27668 1
* 51 1384
+ 2416 27787
* 51 5840
+ 9022 27789
= 27790 1
+ 5 27787
+ 17 27789
= 27793 25
spec 56 1384 3448
refl 27792
law 27796
subst 27794 27787 1384 27795 27797
+ 1 27789
= 27790 27799
refl 27788
law 27801
subst 27800 2416 5 14892 27802
subst 27791 27792 27145 27798 27803
* 51 25
+ 9022 55
= 27805 27806
spec 14908 5 14909
spec 27807 1384 27808
subst 27786 27788 27145 27804 27809
refl 27667
law 27811
subst 27785 27665 27145 27810 27812
subst 27671 27672 27533 27783 27813
* 27528 1
+ 55 27774
= 27815 27816
spec 7821 27524 7822
spec 27817 27145 27818
subst 27530 27667 27533 27814 27819
subst 27530 27533 27455 27664 27820
* 27525 481
* 27528 1244
= 27823 27815
refl 27822
law 27825
subst 27824 481 27145 27433 27826
* 1 1244
= 27086 27828
= 702 1
+ 27524 51
+ 27527 51
= 27832 1
+ 51 5584
+ 1 27834
spec 17675 5584 17677
+ 5584 51
+ 1 27837
+ 5812 51
+ 5 27839
= 27840 8
+ 5812 1
+ 1 5812
= 27842 27843
spec 15 5584 3448
spec 27844 51 27845
refl 27838
law 27847
subst 27841 27837 27834 27846 27848
+ 27527 1
+ 5 27842
= 27850 27851
spec 22 5584 17732
spec 27852 51 27853
subst 27833 27838 27835 27849 27854
subst 27833 27835 27525 27836 27855
s 27524
= 1 27832
+ 27524 0
s 27859
+ 27527 0
s 27861
= 27862 214
add0 27524
law 27864
refl 27860
law 27866
subst 27863 27859 27524 27865 27867
addS 27524 0
law 27869
subst 27833 27860 27857 27868 27870
refl 27831
law 27872
subst 27858 27831 27857 27871 27873
= 702 214
= 604 1
* 7635 1
* 7830 5
= 27878 1
+ 55 274
+ 2416 1151
= 27881 1
+ 1 274
+ 5 1151
= 27884 8
refl 27883
law 27886
subst 27885 274 5584 5821 27887
+ 1 1151
= 27881 27889
refl 27880
law 27891
subst 27890 55 1 7810 27892
subst 27882 27883 27524 27888 27893
spec 19121 1 19122
subst 27879 27880 27524 27894 27895
= 604 64
refl 324
law 27898
subst 27897 319 7635 19140 27899
subst 27876 27877 27524 27896 27900
refl 480
law 27902
subst 27875 324 27524 27901 27903
subst 27830 27857 27831 27874 27904
subst 27830 27831 27525 27856 27905
refl 482
law 27907
subst 27829 480 27525 27906 27908
subst 27523 27822 27526 27827 27909
subst 27523 27526 27455 27821 27910
refl 483
law 27912
subst 27522 482 27455 27911 27913
subst 27088 27456 27095 27521 27914
subst 27088 27095 487 27451 27915
gen 27916
gen 27917
gen 27918
gen 27919
mp 492 27085 27920
intro 27921
imp 459 25982
all 27923
imp 27924 89
all 27925
imp 27926 89
imp 225 27927
all 27928
spec 27928 1 3448
mp 107 27930 10925
intro 27931
imp 323 25982
all 27933
imp 27934 89
all 27935
imp 27936 89
imp 415 27937
imp 27928 27938
all 27939
imp 10833 470
all 27941
imp 27942 89
all 27943
imp 27944 89
imp 112 27945
ind 27928
s 21546
* 27948 1
* 339 0
s 27950
= 27949 27951
imp 27952 89
all 27953
imp 27954 89
imp 10833 27955
all 27956
spec 27943 0 3448
mp 27957 27958 10853
intro 27959
intro 27960
mp 27946 27947 27961
spec 12615 5 12616
mp 123 27963 12618
mp 415 27964 3448
mp 225 3448 27965
* 2267 17
s 27967
= 25992 27968
imp 27969 89
all 27970
imp 27971 89
imp 19955 27972
all 27973
imp 27974 89
all 27975
imp 27976 89
* 420 5
= 27978 26160
imp 27979 89
all 27980
imp 27981 89
imp 27982 89
all 27983
* 550 5
= 27985 26171
imp 27986 89
all 27987
imp 27988 89
imp 27989 89
all 27990
imp 27991 89
imp 1215 27992
imp 16959 27993
imp 24834 27994
imp 1950 27995
imp 12593 3630
imp 265 27997
all 27998
* 721 5
s 26196
= 28000 28001
imp 28002 89
all 28003
imp 28004 89
imp 28005 89
all 28006
imp 28007 89
imp 415 28008
imp 19639 28009
imp 27999 28010
imp 3618 28011
all 28012
imp 399 3794
imp 265 28014
all 28015
* 2471 5
* 903 1
s 28018
= 28017 28019
imp 28020 89
all 28021
imp 28022 89
imp 28023 89
all 28024
imp 28025 89
imp 415 28026
imp 411 28027
imp 28016 28028
imp 3782 28029
all 28030
all 28031
spec 436 133 3448
spec 28032 17 28033
spec 28013 17 28034
spec 27996 5 28035
mp 395 28036 3448
mp 407 28037 3448
mp 12928 28038 16992
mp 1910 28039 3448
* 11221 17
s 28041
= 26293 28042
imp 28043 89
all 28044
imp 28045 89
imp 23461 28046
all 28047
imp 28048 89
all 28049
imp 28050 89
= 7 2521
imp 28052 89
all 28053
imp 28054 89
* 24074 1
* 11255 17
s 28057
= 28056 28058
imp 28059 89
all 28060
imp 28061 89
imp 28055 28062
all 28063
imp 28064 89
all 28065
imp 28066 89
* 148 28042
+ 28068 17
* 11221 28069
s 28070
= 26293 28071
imp 28072 89
all 28073
imp 28074 89
imp 23461 28075
all 28076
* 17 26160
+ 28078 1
spec 28065 28079 3448
* 2471 1
= 28081 5
imp 28082 89
all 28083
imp 28084 89
s 26365
* 26040 28086
* 133 28086
+ 28088 5
* 2267 28089
s 28090
= 1 28071
* 11221 1
s 28093
* 148 28094
+ 28095 1
* 11221 28096
s 28097
* 26269 28094
= 28098 28099
* 11255 1
s 28101
* 5 28102
+ 28103 1
* 11255 28104
s 28105
* 11255 5
s 28107
* 28108 28102
= 28106 28109
all 28110
spec 447 2267 3448
spec 28111 133 28112
spec 28100 5 28113
refl 28091
law 28115
subst 28092 28091 28087 28114 28116
imp 5277 89
* 26269 28042
= 26293 28119
imp 28120 89
all 28121
imp 28122 89
* 11255 400
s 28124
= 28081 28125
imp 28126 89
all 28127
imp 28128 89
* 28125 5
= 28081 28130
imp 28131 89
all 28132
imp 28133 89
imp 28129 28134
= 26228 17
imp 28136 89
all 28137
imp 28138 89
= 26228 69
imp 28140 89
all 28141
imp 28142 89
imp 28139 28143
all 28144
* 214 548
s 28146
spec 285 28147 3448
spec 28145 26040 28148
spec 28135 28086 28149
= 28056 28125
imp 28151 89
all 28152
imp 28153 89
imp 15821 28154
spec 28155 1 3448
spec 230 148 14450
spec 287 148 14444
mp 23461 28158 3448
mp 12572 28157 28159
mp 28118 28160 3448
mp 1252 28156 28161
mp 26297 28150 28162
mp 28123 3448 28163
intro 28164
* 11255 133
s 28166
* 28125 28167
= 28056 28168
imp 28169 89
all 28170
imp 28171 89
subst 776 1 148 3448 5151
* 2521 726
s 28174
* 28175 1
= 28176 5
imp 28177 89
all 28178
imp 28179 89
* 28086 26040
= 1 28119
* 26269 1
* 1 26269
= 28183 28184
spec 66 26040 3448
spec 28185 28086 28186
refl 28087
law 28188
subst 28182 28087 28181 28187 28189
* 10503 1
= 28191 28042
imp 28192 89
all 28193
imp 28194 89
= 28176 28167
imp 28196 89
all 28197
imp 28198 89
* 28167 5
= 28176 28200
imp 28201 89
all 28202
imp 28203 89
imp 28199 28204
* 2697 908
s 28206
* 28207 1
= 28208 17
imp 28209 89
all 28210
imp 28211 89
= 28208 69
imp 28213 89
all 28214
imp 28215 89
imp 28212 28216
all 28217
spec 285 10474 3448
spec 28218 28086 28219
spec 28205 26040 28220
* 10474 17
= 28222 28086
spec 28193 17 3448
mp 28223 28224 3448
intro 28225
mp 28195 28221 28226
subst 28180 28181 28087 28190 28227
subst 28172 148 1 28173 28228
mp 28123 3448 28229
intro 28230
mp 28118 28165 28231
intro 28232
dne 28233
subst 28085 28087 28091 28117 28234
intro 28235
gen 28236
mp 28077 28080 28237
intro 28238
mp 28067 3448 28239
intro 28240
gen 28241
mp 27981 3448 28242
intro 28243
dne 28244
mp 28051 3448 28245
intro 28246
gen 28247
mp 27984 28040 28248
intro 28249
dne 28250
mp 27977 3448 28251
intro 28252
gen 28253
mp 27926 27966 28254
intro 28255
dne 28256
intro 28257
intro 28258
gen 28259
mp 27940 27962 28260
mp 27929 27932 28261
intro 28262
intro 28263
gen 28264
gen 28265
mp 479 27922 28266
intro 28267
* 17 18921
+ 28269 5
* 133 28270
s 28271
= 28272 1
+ 2388 5535
+ 5533 28274
+ 51 28275
s 384
* 28277 18921
= 1 28278
= 28278 1
+ 51 5535
+ 51 2388
* 28281 28282
+ 51 1384
* 28284 18955
= 28285 1
+ 5533 5535
+ 28282 28287
* 5 27089
+ 28289 1384
+ 18955 28290
= 28291 1
+ 2388 28287
+ 51 28293
+ 5537 28290
+ 51 28295
= 28296 252
+ 28289 1
+ 5537 28298
+ 28289 7778
= 28299 28300
+ 1379 8
+ 5 18959
= 28302 28303
all 28304
spec 34 2388 3448
spec 28305 5533 28306
spec 28301 5535 28307
refl 28294
law 28309
subst 28297 28293 28275 28308 28310
+ 18955 1
+ 51 7778
= 28312 28313
spec 14370 2388 14371
spec 28314 28287 28315
subst 28292 28294 28276 28311 28316
* 51 28282
* 5535 28282
+ 28318 28319
* 51 18955
* 1384 18955
+ 28321 28322
= 28323 1
+ 28282 28319
+ 18955 28322
= 28326 28312
= 28322 1
+ 5535 5533
+ 1384 1
+ 1 1384
= 28330 28331
spec 15 5535 3448
spec 28332 5533 28333
+ 27357 5536
* 1384 51
+ 28336 5538
= 28337 1
+ 5535 5536
+ 1384 5538
= 28340 28330
refl 28339
law 28342
subst 28341 5536 5533 5612 28343
+ 1 5538
= 28337 28345
spec 53 5535 3448
refl 28335
law 28348
subst 28346 27357 5535 28347 28349
subst 28338 28339 28329 28344 28350
* 1384 252
+ 28336 5606
= 28352 28353
* 5840 8
+ 5841 5864
= 28355 28356
all 28357
spec 74 5535 3448
spec 28358 51 28359
spec 28354 2388 28360
subst 28328 28335 28329 28351 28361
subst 28328 28329 28287 28334 28362
refl 28325
law 28364
subst 28327 28319 28287 28363 28365
+ 1 28322
= 28323 28367
= 28321 1
* 51 2388
+ 1601 28370
* 51 5537
+ 1601 28372
= 28373 1
+ 51 28370
+ 51 28372
= 28376 252
spec 56 2388 3448
refl 28375
law 28379
subst 28377 28370 2388 28378 28380
+ 1 28372
= 28373 28382
refl 28371
law 28384
subst 28383 1601 51 10715 28385
subst 28374 28375 28282 28381 28386
spec 14904 2388 14910
subst 28369 28371 28282 28387 28388
refl 28320
law 28390
subst 28368 28318 28282 28389 28391
subst 28324 28325 28288 28366 28392
* 28284 1
+ 55 5606
= 28394 28395
spec 7821 5535 7822
spec 28396 28282 28397
subst 28286 28320 28288 28393 28398
subst 28286 28288 28276 28317 28399
* 28281 438
* 28284 18921
= 28402 28394
= 18921 1
+ 2388 51
+ 1 5537
= 7778 28406
spec 15 2388 3448
spec 28407 51 28408
s 2388
= 1 18958
= 18958 1
+ 2388 0
s 28413
= 18975 214
add0 2388
law 28416
refl 28414
law 28418
subst 28415 28413 2388 28417 28419
addS 2388 0
law 28421
subst 28412 28414 28410 28420 28422
refl 28405
law 28424
subst 28411 28405 28410 28423 28425
= 18921 214
refl 438
law 28428
subst 28427 70 2388 5588 28429
subst 28404 28410 28405 28426 28430
subst 28404 28405 28282 28409 28431
refl 28401
law 28433
subst 28403 438 28282 28432 28434
* 1 18921
= 28278 28436
= 28277 1
+ 5535 51
spec 28332 51 28333
s 5535
+ 1384 51
= 1 28442
= 28442 1
+ 5535 0
s 28445
+ 1384 0
s 28447
= 28448 214
add0 5535
law 28450
refl 28446
law 28452
subst 28449 28445 5535 28451 28453
addS 5535 0
law 28455
subst 28444 28446 28441 28454 28456
refl 28439
law 28458
subst 28443 28439 28441 28457 28459
= 28277 214
refl 443
law 28462
subst 28461 69 5535 5619 28463
subst 28438 28441 28439 28460 28464
subst 28438 28439 28281 28440 28465
refl 444
law 28467
subst 28437 443 28281 28466 28468
subst 28280 28401 28283 28435 28469
subst 28280 28283 28276 28400 28470
subst 28279 444 28276 28471 28468
+ 28275 51
+ 5537 1384
+ 28289 28474
+ 28475 51
= 28476 1
+ 51 28274
+ 5533 28478
+ 28289 252
+ 51 28298
= 28480 28481
* 17 27108
+ 28483 8
+ 28483 1
+ 5 28485
= 28484 28486
all 28487
spec 34 5533 3448
spec 28488 51 28489
spec 28482 28274 28490
+ 28274 51
+ 5533 28492
+ 28474 51
+ 28289 28494
= 28495 28298
= 28494 1
+ 2388 28281
+ 5537 252
= 28499 28313
spec 28305 51 28306
spec 28500 5535 28501
+ 2388 28439
+ 5537 28442
= 28504 7778
refl 28503
law 28506
subst 28505 28439 28281 28440 28507
+ 28474 1
+ 5537 28330
= 28509 28510
+ 1379 5
+ 28512 1
= 28513 28302
all 28514
spec 23 2388 3448
spec 28515 5535 28516
spec 28511 51 28517
subst 28497 28503 28498 28508 28518
subst 28497 28498 28478 28502 28519
refl 28493
law 28521
subst 28496 28492 28478 28520 28522
+ 28475 1
+ 28289 28509
= 28524 28525
+ 28483 5
+ 28527 1
= 28528 28484
all 28529
spec 23 5533 3448
spec 28530 28274 28531
spec 28526 51 28532
subst 28477 28493 28479 28523 28533
subst 28477 28479 28276 28491 28534
s 28275
= 1 28476
+ 28275 0
s 28538
+ 28475 0
s 28540
= 28541 214
add0 28275
law 28543
refl 28539
law 28545
subst 28542 28538 28275 28544 28546
addS 28275 0
law 28548
subst 28477 28539 28536 28547 28549
refl 28473
law 28551
subst 28537 28473 28536 28550 28552
= 28272 214
= 28271 1
+ 5627 5
+ 1 28556
* 17 28557
+ 5629 17
+ 5 28559
* 133 28560
= 28561 1
* 17 28556
+ 70 28563
* 133 28559
+ 169 28565
= 28566 1
+ 2388 28563
+ 5537 28565
= 28569 7778
= 28565 1
+ 5628 69
+ 5630 384
= 28573 1
+ 5533 69
+ 28289 384
= 28576 28298
refl 28575
law 28578
subst 28577 69 5535 5619 28579
+ 1 384
= 28573 28581
refl 28572
law 28583
subst 28582 5628 5533 5671 28584
subst 28574 28575 28287 28580 28585
+ 5629 1
* 133 28587
+ 5630 274
= 28588 28589
spec 20075 5627 20076
spec 28590 5 28591
subst 28571 28572 28287 28586 28592
refl 28568
law 28594
subst 28570 28563 28287 28593 28595
+ 1 28565
= 28566 28597
refl 28564
law 28599
subst 28598 70 2388 5588 28600
subst 28567 28568 28293 28596 28601
spec 20075 1 20076
spec 26539 28556 28603
subst 28562 28564 28293 28602 28604
subst 28562 28293 28275 28308 28605
= 28271 274
= 28270 1
+ 28556 1
+ 28559 5
= 28610 1
+ 5627 13
+ 5629 8
+ 5 28587
= 28613 28614
+ 13940 8
+ 13940 1
+ 5 28617
= 28616 28618
all 28619
spec 34 5627 3448
spec 28620 1 28621
spec 28615 5 28622
+ 5627 8
+ 5629 18
= 28625 28587
refl 28624
law 28627
subst 28626 8 13 22975 28628
+ 28559 1
+ 5629 25
= 28630 28631
+ 13940 5
+ 28633 1
= 28634 28616
all 28635
spec 23 5627 3448
spec 28636 5 28637
spec 28632 1 28638
subst 28611 28624 28612 28629 28639
subst 28611 28612 28557 28623 28640
= 28270 13
= 28269 1
* 5 28282
* 17 18955
= 28645 1
+ 5 5627
spec 7720 5627 7721
* 5 2388
+ 7896 28649
* 17 5537
+ 11340 28651
= 28652 1
+ 5 28649
+ 17 28651
= 28655 25
= 28651 1
* 64 17
spec 5548 17 5550
* 59 17
* 69 133
= 28661 5584
refl 28660
law 28663
subst 28662 59 64 4477 28664
= 1 28661
spec 84 17 5565
subst 28666 28660 28649 28667 28664
subst 28657 28660 28658 28665 28668
subst 28657 28658 5627 28659 28669
refl 28654
law 28671
subst 28656 28649 5627 28670 28672
+ 1 28651
= 28652 28674
refl 28650
law 28676
subst 28675 7896 5 18255 28677
subst 28653 28654 28647 28673 28678
spec 26555 2388 26556
subst 28646 28650 28647 28679 28680
subst 28646 28647 28556 28648 28681
= 28269 70
refl 439
law 28684
subst 28683 438 28282 28432 28685
subst 28643 28644 28556 28682 28686
refl 440
law 28688
subst 28642 439 28556 28687 28689
subst 28608 28609 28557 28641 28690
refl 441
law 28692
subst 28607 440 28557 28691 28693
subst 28555 28558 28275 28606 28694
refl 442
law 28696
subst 28554 441 28275 28695 28697
subst 28273 28536 28473 28553 28698
subst 28273 28473 28276 28535 28699
subst 28273 28276 444 28472 28700
gen 28701
gen 28702
gen 28703
mp 448 28268 28704
intro 28705
* 806 5
* 10474 1
s 28708
= 28707 28709
imp 28710 89
all 28711
imp 28712 89
imp 28713 89
all 28714
imp 28715 89
= 58 400
imp 28717 89
all 28718
spec 24833 214 3448
spec 256 1 3448
mp 256 28720 28721
spec 16830 133 16832
+ 214 5
= 28724 17
spec 457 5 3448
+ 6 17
= 28727 1
+ 51 13
+ 189 5
= 1 28730
= 28730 1
+ 7697 5
= 28733 1
+ 51 18
= 28735 252
refl 14368
law 28737
subst 28736 8 13 22975 28738
spec 14873 1 14874
subst 28734 14368 28729 28739 28740
= 28730 13
refl 7
law 28743
subst 28742 6 7695 7741 28744
subst 28732 14367 28729 28741 28745
subst 28731 7 28729 28746 28744
+ 252 5
spec 14369 5 17682
= 28727 42
refl 28724
law 28751
subst 28750 214 252 17706 28752
subst 28728 28748 28729 28749 28753
subst 28728 28729 7 28747 28754
subst 28728 7 17 3448 28755
mp 28725 28726 28756
intro 28757
mp 459 28723 28758
mp 12640 28759 3448
mp 1215 28722 28760
* 13210 5
s 28191
= 28762 28763
imp 28764 89
all 28765
imp 28766 89
imp 28767 89
all 28768
imp 28769 89
* 806 1
* 805 805
* 805 28772
s 28773
= 28771 28774
imp 28775 89
all 28776
= 252 805
imp 28778 89
all 28779
imp 28780 89
spec 382 416 3448
spec 5220 400 5221
mp 5210 28783 5223
mp 3618 28784 3448
mp 28781 28782 28785
* 2252 5
s 28176
= 28787 28788
imp 28789 89
all 28790
imp 28791 89
imp 28792 89
all 28793
imp 28794 89
* 597 13209
* 8828 28796
+ 28797 5
* 13210 28798
= 28799 28763
imp 28800 89
all 28801
imp 28802 89
* 319 805
* 7266 28804
+ 28805 1
spec 28793 28806 3448
* 806 28806
* 10474 28805
s 28809
= 28808 28810
spec 28801 28805 3448
= 28799 1
* 806 28805
+ 28814 28771
* 13210 28797
+ 28816 28762
= 28817 1
+ 28814 28774
* 13209 13209
* 13209 28820
s 28821
+ 28816 28822
= 28823 1
* 549 28805
s 28825
+ 28814 28826
* 1530 28797
s 28828
+ 28816 28829
= 28830 1
+ 806 549
* 28832 28805
s 28833
+ 13210 1530
* 28835 28797
s 28836
* 1 28797
s 28838
= 28837 28839
= 1 10503
= 10503 1
+ 319 189
* 28843 548
s 28844
+ 597 319
* 28846 555
s 28847
= 28848 1
+ 805 549
s 28850
= 1 28835
+ 13210 1
+ 13209 1
s 28854
= 28853 28855
spec 11 805 3448
spec 28856 549 28857
refl 28832
law 28859
subst 28852 28832 28851 28858 28860
= 28848 214
* 28846 1
+ 607 324
= 28863 28864
+ 599 5
* 28866 1
+ 8671 59
= 28867 28868
all 28869
spec 80 319 3448
spec 28870 189 28871
spec 28865 548 28872
refl 28845
law 28874
subst 28862 28844 28850 28873 28875
subst 28849 28851 28832 28861 28876
s 12224
= 10503 28878
+ 319 17
s 28880
= 1 28846
addS 319 17
law 28883
refl 28843
law 28885
subst 28882 28843 28881 28884 28886
= 599 214
+ 597 133
= 1 28889
refl 28880
law 28891
subst 28890 28880 148 3448 28892
refl 597
law 28894
subst 28888 148 28880 28893 28895
subst 26681 28881 28843 28887 28896
refl 10474
law 28898
subst 28879 597 28843 28897 28899
subst 28842 28845 28832 28877 28900
subst 28841 10474 28832 28901 28899
refl 28834
law 28903
subst 28840 28832 10474 28902 28904
+ 28814 28825
s 28906
+ 28816 28828
s 28908
= 28909 214
= 1 28836
* 28835 1
* 13210 1
* 1530 1
+ 28913 28914
= 28912 28915
+ 2252 5
* 28917 1
* 2252 1
+ 28919 59
= 28918 28920
all 28921
spec 80 806 3448
spec 28922 549 28923
spec 28916 28805 28924
refl 28833
law 28926
subst 28911 28833 28906 28925 28927
refl 28907
law 28929
subst 28910 28906 28833 28928 28930
addS 28814 28825
law 28932
subst 28831 28907 28834 28931 28933
subst 28831 28834 28810 28905 28934
+ 28816 214
= 28823 28936
= 1 28828
= 28828 1
* 189 7266
* 548 28804
* 28940 28941
* 555 28796
* 1 28943
= 28944 28821
* 319 8828
= 1 28946
= 28946 1
* 319 2435
* 597 9662
= 28950 607
refl 28949
law 28952
subst 28951 2435 548 3448 28953
+ 5629 5537
+ 5535 28955
+ 5 28956
= 1 28950
= 28950 1
+ 5 5535
* 7635 28960
* 7830 20056
= 28962 1
+ 28960 28955
+ 20056 1
+ 17 28330
= 28965 28966
spec 7663 5535 7664
spec 28967 28955 28968
* 51 28960
* 133 28960
+ 28970 28971
* 51 20056
* 148 20056
+ 28973 28974
= 28975 1
+ 28960 28971
+ 20056 28974
= 28978 28965
= 28974 1
+ 5537 5629
spec 18961 5629 18962
+ 169 5674
* 148 1384
+ 167 28984
= 28985 1
+ 5537 5674
+ 1379 28984
= 28988 18959
= 28984 1
= 13944 70
refl 5679
law 28992
subst 28991 384 1384 5342 28993
* 5537 17
spec 13980 17 13981
* 167 133
= 28997 5584
refl 5687
law 28999
subst 28998 169 5537 6518 29000
= 1 28997
spec 13989 17 13990
subst 29002 5687 5674 29003 29000
subst 28990 5687 28995 29001 29004
subst 28990 28995 5679 28996 29005
subst 28990 5679 5629 28994 29006
refl 28987
law 29008
subst 28989 5674 5629 29007 29009
+ 1 28984
= 28985 29011
refl 28983
law 29013
subst 29012 169 5537 6518 29014
subst 28986 28987 28981 29010 29015
* 148 25
+ 167 1153
= 29017 29018
* 400 8
+ 1118 1120
= 29020 29021
all 29022
spec 74 133 3448
spec 29023 5 29024
spec 29019 5535 29025
subst 28980 28983 28981 29016 29026
subst 28980 28981 28955 28982 29027
refl 28977
law 29029
subst 28979 28971 28955 29028 29030
+ 1 28974
= 28975 29032
= 28973 1
* 51 5535
+ 2416 29035
+ 9022 27787
= 29037 1
+ 5 29035
+ 17 27787
= 29040 25
spec 56 5535 3448
refl 29039
law 29043
subst 29041 29035 5535 29042 29044
+ 1 27787
= 29037 29046
refl 29036
law 29048
subst 29047 2416 5 14892 29049
subst 29038 29039 28960 29045 29050
spec 27807 5535 27808
subst 29034 29036 28960 29051 29052
refl 28972
law 29054
subst 29033 28970 28960 29053 29055
subst 28976 28977 28964 29031 29056
spec 19121 28960 19122
subst 28963 28972 28964 29057 29058
subst 28963 28964 28957 28969 29059
* 7635 2435
* 7830 9662
= 29062 19119
= 9662 1
* 7697 5
= 20086 1
+ 2416 69
= 20089 1
+ 5 69
= 20092 25
refl 29069
law 29071
subst 29070 69 5535 5619 29072
= 20089 28581
refl 29067
law 29075
subst 29074 2416 5 14892 29076
subst 29068 29069 28960 29073 29077
= 27877 27880
spec 7821 17 7822
spec 29079 5 29080
subst 29066 29067 28960 29078 29081
= 9662 2388
spec 16782 51 16783
= 1 7647
= 7647 1
= 19128 214
refl 7728
law 29088
subst 29087 7455 17 7457 29089
addS 17 0
law 29091
subst 29086 7728 189 29090 29092
refl 7723
law 29094
subst 29085 7723 189 29093 29095
subst 17634 7723 7697 29084 29096
refl 2435
law 29098
subst 29083 189 7697 29097 29099
subst 29064 29065 28960 29082 29100
refl 29061
law 29102
subst 29063 2435 28960 29101 29103
* 1 9662
= 28950 29105
subst 29106 319 7635 19140 28953
subst 28959 29061 28961 29104 29107
subst 28959 28961 28957 29060 29108
subst 28958 28949 28957 29109 28953
* 7697 19098
+ 17 1379
* 7635 29112
= 29113 1
+ 5535 5629
+ 19098 29115
+ 1384 13940
+ 29112 29117
= 29118 1
+ 5537 29115
+ 5 29120
+ 1379 29117
+ 17 29122
= 29123 25
= 29122 1
+ 5535 28981
+ 1379 13940
+ 1384 29127
= 29128 28330
refl 29126
law 29130
subst 29129 28981 28955 28982 29131
+ 1379 28330
+ 1384 18959
= 29133 29134
+ 13913 8
+ 13913 1
+ 5 29137
= 29136 29138
all 29139
spec 34 5537 3448
spec 29140 5535 29141
spec 29135 5629 29142
subst 29125 29126 28956 29132 29143
refl 29121
law 29145
subst 29124 29120 28956 29144 29146
+ 29112 1
+ 17 18959
= 29148 29149
spec 7663 5537 7664
spec 29150 29115 29151
subst 29119 29121 28957 29147 29152
* 51 19098
* 17 19098
+ 29154 29155
* 51 29112
* 133 29112
+ 29157 29158
= 29159 1
+ 19098 29155
+ 29112 29158
= 29162 29148
= 29158 1
+ 69 28651
* 133 1379
+ 384 29166
= 29167 1
+ 5535 28651
+ 1384 29166
= 29170 28330
= 29166 1
* 5535 133
spec 5608 133 5609
= 13937 5339
refl 28661
law 29176
subst 29175 69 5535 5619 29177
= 1 13937
spec 5648 133 5649
subst 29179 28661 28651 29180 29177
subst 29172 28661 29173 29178 29181
subst 29172 29173 5629 29174 29182
refl 29169
law 29184
subst 29171 28651 5629 29183 29185
+ 1 29166
= 29167 29187
refl 29165
law 29189
subst 29188 69 5535 5619 29190
subst 29168 29169 29115 29186 29191
* 133 25
+ 384 274
= 29193 29194
spec 20075 5 20076
spec 29195 5537 29196
subst 29164 29165 29115 29192 29197
refl 29161
law 29199
subst 29163 29155 29115 29198 29200
+ 1 29158
= 29159 29202
= 29157 1
+ 2416 28372
* 51 1379
+ 9022 29206
= 29207 1
+ 5 28372
+ 17 29206
= 29210 25
spec 56 5537 3448
refl 29209
law 29213
subst 29211 28372 5537 29212 29214
+ 1 29206
= 29207 29216
refl 29205
law 29218
subst 29217 2416 5 14892 29219
subst 29208 29209 19098 29215 29220
spec 27807 5537 27808
subst 29204 29205 19098 29221 29222
refl 29156
law 29224
subst 29203 29154 19098 29223 29225
subst 29160 29161 29116 29201 29226
spec 29079 19098 29080
subst 29114 29156 29116 29227 29228
subst 29114 29116 28957 29153 29229
* 7697 7266
* 7635 8828
= 29232 27877
refl 29231
law 29234
subst 29233 7266 19098 19144 29235
* 1 8828
= 28946 29237
refl 28940
law 29239
subst 29238 189 7697 29097 29240
subst 28948 29231 29111 29236 29241
subst 28948 29111 28957 29230 29242
subst 28948 28957 28949 29110 29243
subst 28948 28949 805 28954 29244
subst 28947 28940 805 29245 29240
* 13209 1
= 29247 28821
= 1 28943
= 28943 1
* 548 319
* 29251 805
* 555 597
* 29253 13209
* 1 13209
= 29254 29255
spec 22188 319 22189
refl 29252
law 29258
subst 29256 29251 805 29257 29259
= 1 29254
* 29253 1
* 555 607
= 29262 29263
spec 22211 319 22212
spec 29264 805 29265
subst 29261 29252 28941 29266 29259
subst 29250 29252 28772 29260 29267
refl 28941
law 29269
subst 29249 28941 28772 29268 29270
refl 28773
law 29272
subst 29248 28772 28941 29271 29273
subst 28945 805 28940 29246 29274
* 8828 1
* 1530 29276
* 28946 3926
= 29277 29278
* 10458 59
* 604 6142
= 29280 29281
all 29282
* 8684 59
* 2624 70
= 29284 29285
all 29286
all 29287
spec 390 189 3448
spec 29288 548 29289
spec 29283 7266 29290
spec 29279 28804 29291
subst 28939 28942 28773 29275 29292
refl 28825
law 29294
subst 28938 28825 28773 29293 29295
refl 28819
law 29297
subst 28937 28773 28825 29296 29298
subst 28824 28827 28810 28935 29299
+ 28816 1
= 28817 29301
refl 28815
law 29303
subst 29302 28771 28774 3448 29304
subst 28818 28819 28810 29300 29305
+ 28797 1
* 13210 29307
+ 28816 28913
= 29308 29309
* 2252 8
+ 28787 28919
= 29311 29312
all 29313
spec 74 806 3448
spec 29314 28805 29315
spec 29310 1 29316
subst 28813 28815 28810 29306 29317
mp 28811 28812 29318
intro 29319
mp 28803 28807 29320
intro 29321
mp 28795 3448 29322
intro 29323
gen 29324
mp 28777 28786 29325
intro 29326
dne 29327
mp 28770 3448 29328
intro 29329
gen 29330
mp 28719 28761 29331
intro 29332
dne 29333
mp 28716 3448 29334
intro 29335
gen 29336
mp 414 3448 29337
intro 29338
dne 29339
intro 29340
intro 29341
intro 29342
intro 29343
gen 29344
gen 29345
gen 29346
gen 29347
mp 437 28706 29348
intro 29349
* 1243 69
= 29351 1
* 133 83
* 148 12754
= 29354 1
* 133 5547
* 167 169
= 1 29357
spec 13989 70 13990
refl 386
law 29360
subst 29358 386 29356 29359 29361
= 29354 1153
= 12754 1
* 17 169
= 1 29365
= 29365 1
= 29365 70
refl 5547
law 29369
subst 29368 70 2388 5588 29370
subst 29367 28649 5627 28670 29371
subst 29366 5547 5627 29372 29370
subst 12755 59 64 4477 12757
subst 29364 5672 5627 5697 29374
subst 29364 5627 5547 29373 29375
refl 29353
law 29377
subst 29363 83 5547 29376 29378
subst 29355 29356 386 29362 29379
spec 27732 59 27733
subst 29352 29353 386 29380 29381
gen 29382
gen 29383
gen 29384
gen 29385
mp 391 29350 29386
intro 29387
* 17 1736
s 29389
= 2651 29390
imp 29391 89
all 29392
imp 29393 89
s 59
* 6 29395
= 29396 377
spec 29392 29395 3448
s 64
* 214 29399
* 1 5329
s 29401
= 29400 29402
* 6 5
s 29404
* 10120 29405
= 29406 1
+ 5329 29401
+ 5329 29408
+ 5329 29409
+ 1 29410
+ 1 29411
+ 1 29412
+ 51 29413
+ 51 29414
* 214 18529
s 29416
* 6 1615
s 29418
= 1 29419
= 29419 1
+ 29414 51
+ 375 376
+ 375 29423
+ 375 29424
+ 5 29425
+ 5 29426
+ 5 29427
+ 51 29428
+ 29429 51
= 29430 1
+ 29413 51
+ 51 29432
+ 29428 51
+ 51 29434
= 29435 252
= 29434 1
+ 51 29412
+ 1 29438
spec 17675 29412 17677
+ 29412 51
+ 1 29441
+ 29427 51
+ 5 29443
= 29444 8
= 29443 1
+ 51 29411
+ 1 29447
spec 17675 29411 17677
+ 29411 51
+ 1 29450
+ 29426 51
+ 5 29452
= 29453 8
= 29452 1
+ 51 29410
+ 1 29456
spec 17675 29410 17677
+ 29410 51
+ 1 29459
+ 29425 51
+ 5 29461
= 29462 8
= 29461 1
+ 51 29409
+ 5329 29465
+ 375 252
= 29467 19511
spec 19502 51 19503
spec 29468 29409 29469
+ 29409 51
+ 5329 29471
+ 29424 51
+ 375 29473
= 29474 1621
= 29473 1
+ 51 29408
+ 5329 29477
spec 29468 29408 29469
+ 29408 51
+ 5329 29480
+ 29423 51
+ 375 29482
= 29483 1621
= 29482 1
+ 51 29401
+ 5329 29486
spec 29468 29401 29469
+ 29401 51
+ 5329 29489
+ 376 51
+ 375 29491
= 29492 1621
+ 376 1
+ 1 376
= 29494 29495
spec 15 29401 3448
spec 29496 51 29497
refl 29490
law 29499
subst 29493 29489 29486 29498 29500
+ 29423 1
+ 375 29494
= 29502 29503
+ 1736 5
+ 29505 1
= 29506 19499
all 29507
spec 23 5329 3448
spec 29508 29401 29509
spec 29504 51 29510
subst 29485 29490 29487 29501 29511
subst 29485 29487 29477 29488 29512
refl 29481
law 29514
subst 29484 29480 29477 29513 29515
+ 29424 1
+ 375 29502
= 29517 29518
spec 29508 29408 29509
spec 29519 51 29520
subst 29476 29481 29478 29516 29521
subst 29476 29478 29465 29479 29522
refl 29472
law 29524
subst 29475 29471 29465 29523 29525
+ 29425 1
+ 375 29517
= 29527 29528
spec 29508 29409 29509
spec 29529 51 29530
subst 29464 29472 29466 29526 29531
subst 29464 29466 29456 29470 29532
refl 29460
law 29534
subst 29463 29459 29456 29533 29535
+ 29426 1
+ 5 29527
= 29537 29538
spec 22 29410 17732
spec 29539 51 29540
subst 29455 29460 29457 29536 29541
subst 29455 29457 29447 29458 29542
refl 29451
law 29544
subst 29454 29450 29447 29543 29545
+ 29427 1
+ 5 29537
= 29547 29548
spec 22 29411 17732
spec 29549 51 29550
subst 29446 29451 29448 29546 29551
subst 29446 29448 29438 29449 29552
refl 29442
law 29554
subst 29445 29441 29438 29553 29555
+ 29428 1
+ 5 29547
= 29557 29558
spec 22 29412 17732
spec 29559 51 29560
subst 29437 29442 29439 29556 29561
subst 29437 29439 29414 29440 29562
refl 29433
law 29564
subst 29436 29432 29414 29563 29565
+ 29429 1
+ 51 29557
= 29567 29568
spec 14370 29413 14371
spec 29569 51 29570
subst 29431 29433 29415 29566 29571
s 29414
= 1 29430
+ 29414 0
s 29575
+ 29429 0
s 29577
= 29578 214
add0 29414
law 29580
refl 29576
law 29582
subst 29579 29575 29414 29581 29583
addS 29414 0
law 29585
subst 29431 29576 29573 29584 29586
refl 29422
law 29588
subst 29574 29422 29573 29587 29589
= 29419 214
= 29418 1
* 252 19408
+ 5 375
+ 5 29594
+ 51 29595
* 7695 29596
= 29597 1
+ 1 29409
+ 19408 29599
+ 5 29424
+ 29596 29601
= 29602 1
+ 19407 29599
+ 51 29604
+ 29595 29601
+ 51 29606
= 29607 252
= 29606 1
+ 19406 29599
+ 1 29610
+ 29594 29601
+ 5 29612
= 29613 8
= 29612 1
+ 5329 29599
+ 1 29616
+ 375 29601
+ 5 29618
= 29619 8
spec 19498 29409 19504
refl 29617
law 29622
subst 29620 29616 29411 29621 29623
+ 29594 1
= 29625 19497
spec 22 5329 17732
spec 29626 29599 29627
subst 29615 29617 29412 29624 29628
refl 29611
law 29630
subst 29614 29610 29412 29629 29631
+ 29595 1
+ 5 29625
= 29633 29634
spec 22 19406 17732
spec 29635 29599 29636
subst 29609 29611 29413 29632 29637
refl 29605
law 29639
subst 29608 29604 29413 29638 29640
+ 29596 1
+ 51 29633
= 29642 29643
spec 14370 19407 14371
spec 29644 29599 29645
subst 29603 29605 29414 29641 29646
* 51 19408
* 1 19408
+ 29648 29649
* 51 29596
* 5 29596
+ 29651 29652
= 29653 1
+ 19408 29649
+ 29596 29652
= 29656 29642
= 29652 1
* 1 19407
+ 52 29659
* 5 29595
+ 7896 29661
= 29662 1
+ 1 29659
+ 5 29661
= 29665 8
= 29661 1
* 1 19406
+ 5329 29668
* 5 29594
+ 375 29670
= 29671 1621
* 5 8
+ 375 59
= 29673 29674
spec 73 1 7906
spec 29675 5329 29676
refl 29669
law 29678
subst 29672 29668 29408 29677 29679
spec 29675 19406 29676
subst 29667 29669 29409 29680 29681
refl 29664
law 29683
subst 29666 29659 29409 29682 29684
+ 1 29661
= 29662 29686
refl 29660
law 29688
subst 29687 52 1 7914 29689
subst 29663 29664 29599 29685 29690
spec 7921 19407 7922
subst 29658 29660 29599 29691 29692
refl 29655
law 29694
subst 29657 29649 29599 29693 29695
+ 1 29652
= 29653 29697
= 29651 1
* 51 19407
+ 1601 29700
* 51 29595
+ 1601 29702
= 29703 1
+ 51 29700
+ 51 29702
= 29706 252
= 29702 1
* 51 19406
+ 55 29709
* 51 29594
+ 2416 29711
= 29712 1
+ 1 29709
+ 5 29711
= 29715 8
= 29711 1
* 51 5329
+ 55 29718
* 51 375
+ 2416 29720
= 29721 1
+ 1 29718
+ 5 29720
= 29724 8
spec 56 5329 3448
refl 29723
law 29727
subst 29725 29718 5329 29726 29728
+ 1 29720
= 29721 29730
refl 29719
law 29732
subst 29731 55 1 7810 29733
subst 29722 29723 19406 29729 29734
spec 14908 1 14909
spec 14907 5329 29736
subst 29717 29719 19406 29735 29737
refl 29714
law 29739
subst 29716 29709 19406 29738 29740
+ 1 29711
= 29712 29742
refl 29710
law 29744
subst 29743 55 1 7810 29745
subst 29713 29714 19407 29741 29746
spec 14907 19406 29736
subst 29708 29710 19407 29747 29748
refl 29705
law 29750
subst 29707 29700 19407 29749 29751
+ 1 29702
= 29703 29753
refl 29701
law 29755
subst 29754 1601 51 10715 29756
subst 29704 29705 19408 29752 29757
spec 14904 19407 14910
subst 29699 29701 19408 29758 29759
refl 29650
law 29761
subst 29698 29648 19408 29760 29762
subst 29654 29655 29600 29696 29763
spec 7820 19408 19456
subst 29598 29650 29600 29764 29765
subst 29598 29600 29414 29647 29766
* 252 18529
* 7695 1615
= 29769 7818
refl 29768
law 29771
subst 29770 18529 19408 19472 29772
* 1 1615
= 29418 29774
refl 29416
law 29776
subst 29775 214 252 17706 29777
subst 29592 29768 29593 29773 29778
subst 29592 29593 29414 29767 29779
refl 29417
law 29781
subst 29591 29416 29414 29780 29782
subst 29421 29573 29422 29590 29783
subst 29421 29422 29415 29572 29784
subst 29420 29417 29415 29785 29782
+ 51 19406
* 14365 29787
+ 51 7695
+ 51 29594
* 29789 29790
= 29791 1
+ 1 29599
+ 51 29793
+ 29787 29794
+ 5 29601
+ 51 29796
+ 29790 29797
= 29798 1
+ 19406 29794
+ 51 29800
+ 29594 29797
+ 51 29802
= 29803 252
= 29802 1
+ 5329 29794
+ 1 29806
+ 375 29797
+ 5 29808
= 29809 8
= 29808 1
+ 5329 29793
+ 51 29812
+ 375 29796
+ 51 29814
= 29815 252
= 29814 1
spec 19498 29599 19504
subst 29817 29617 29412 29624 29818
refl 29813
law 29820
subst 29816 29812 29412 29819 29821
spec 29468 29793 29469
subst 29811 29813 29438 29822 29823
refl 29807
law 29825
subst 29810 29806 29438 29824 29826
spec 29626 29794 29627
subst 29805 29807 29439 29827 29828
subst 29805 29439 29414 29440 29829
refl 29801
law 29831
subst 29804 29800 29414 29830 29832
+ 29790 1
+ 51 29625
= 29834 29835
spec 14370 19406 14371
spec 29836 29794 29837
subst 29799 29801 29415 29833 29838
* 51 29787
* 252 29787
+ 29840 29841
* 51 29790
* 7695 29790
+ 29843 29844
= 29845 1
+ 29787 29841
+ 29790 29844
= 29848 29834
= 29844 1
+ 1 29408
+ 29787 29851
+ 5 29423
+ 29790 29853
= 29854 1
+ 19406 29851
+ 51 29856
+ 29594 29853
+ 51 29858
= 29859 252
= 29858 1
+ 5329 29851
+ 1 29862
+ 375 29853
+ 5 29864
= 29865 8
spec 19498 29408 19504
refl 29863
law 29868
subst 29866 29862 29599 29867 29869
spec 29626 29851 29627
subst 29861 29863 29793 29870 29871
refl 29857
law 29873
subst 29860 29856 29793 29872 29874
spec 29836 29851 29837
subst 29855 29857 29794 29875 29876
* 1 29787
+ 29840 29878
* 5 29790
+ 29843 29880
= 29881 1
+ 29787 29878
+ 29790 29880
= 29884 29834
= 29880 1
+ 52 29668
+ 7896 29670
= 29888 1
+ 1 29668
+ 5 29670
= 29891 8
refl 29890
law 29893
subst 29892 29668 29408 29677 29894
+ 1 29670
= 29888 29896
refl 29887
law 29898
subst 29897 52 1 7914 29899
subst 29889 29890 29851 29895 29900
spec 7921 19406 7922
subst 29886 29887 29851 29901 29902
refl 29883
law 29904
subst 29885 29878 29851 29903 29905
+ 1 29880
= 29881 29907
= 29843 1
+ 1601 29709
+ 1601 29711
= 29911 1
+ 51 29709
+ 51 29711
= 29914 252
refl 29913
law 29916
subst 29915 29709 19406 29738 29917
= 29911 29742
refl 29910
law 29920
subst 29919 1601 51 10715 29921
subst 29912 29913 29787 29918 29922
spec 14904 19406 14910
subst 29909 29910 29787 29923 29924
refl 29879
law 29926
subst 29908 29840 29787 29925 29927
subst 29882 29883 29852 29906 29928
spec 7820 29787 19456
subst 29850 29879 29852 29929 29930
subst 29850 29852 29794 29877 29931
refl 29847
law 29933
subst 29849 29841 29794 29932 29934
+ 1 29844
= 29845 29936
refl 29842
law 29938
subst 29937 29840 29787 29925 29939
subst 29846 29847 29795 29935 29940
* 29789 1
+ 55 7818
= 29942 29943
spec 7821 252 7822
spec 29944 29787 29945
subst 29792 29842 29795 29941 29946
subst 29792 29795 29415 29839 29947
* 214 1
s 29949
* 14365 29950
* 29789 29405
= 29952 29942
= 29405 1
+ 19406 51
+ 29594 51
= 29956 1
+ 1 19474
spec 17675 5329 17677
+ 1 19519
+ 5 19521
= 29961 8
refl 29960
law 29963
subst 29962 19519 19474 19520 29964
spec 29626 51 29627
subst 29957 29960 29958 29965 29966
subst 29957 29958 29787 29959 29967
s 19406
= 1 29956
+ 19406 0
s 29971
+ 29594 0
s 29973
= 29974 214
add0 19406
law 29976
refl 29972
law 29978
subst 29975 29971 19406 29977 29979
addS 19406 0
law 29981
subst 29957 29972 29969 29980 29982
refl 29955
law 29984
subst 29970 29955 29969 29983 29985
= 29405 214
= 29404 1
* 252 1
* 7695 5
= 29990 1
+ 55 5329
+ 2416 375
= 29993 19426
refl 29992
law 29995
subst 29994 55 1 7810 29996
spec 7820 1 19456
subst 29991 29992 19406 29997 29998
= 29404 64
refl 29949
law 30001
subst 30000 214 252 17706 30002
subst 29988 29989 19406 29999 30003
refl 29950
law 30005
subst 29987 29949 19406 30004 30006
subst 29954 29969 29955 29986 30007
subst 29954 29955 29787 29968 30008
refl 29951
law 30010
subst 29953 29950 29787 30009 30011
* 1 29405
= 29406 30013
s 214
= 10120 1
+ 252 51
+ 7695 51
= 30018 1
+ 51 10742
+ 51 7719
= 30021 252
refl 30020
law 30023
subst 30022 10742 252 17690 30024
spec 14369 51 17682
subst 30019 30020 14365 30025 30026
s 252
= 1 30018
+ 252 0
s 30030
+ 7695 0
s 30032
= 30033 214
add0 252
law 30035
refl 30031
law 30037
subst 30034 30030 252 30036 30038
addS 252 0
law 30040
subst 30019 30031 30028 30039 30041
refl 30017
law 30043
subst 30029 30017 30028 30042 30044
= 10120 214
refl 30015
law 30047
subst 30046 214 252 17706 30048
subst 30016 30028 30017 30045 30049
subst 30016 30017 14365 30027 30050
* 30015 29950
refl 30052
law 30053
subst 30014 30015 14365 30051 30054
subst 29407 29951 29788 30012 30055
subst 29407 29788 29415 29948 30056
subst 29407 29415 29417 29786 30057
subst 29403 214 5 23434 30058
mp 29397 29398 30059
intro 30060
mp 29394 3448 30061
intro 30062
gen 30063
mp 217 14139 30064
intro 30065
dne 30066
intro 30067
gen 30068
mp 383 29388 30069
intro 30070
spec 219 1 3448
mp 213 30072 21802
intro 30073
gen 30074
mp 374 30071 30075
intro 30076
imp 352 89
all 30078
= 25272 17
imp 30080 89
all 30081
imp 30082 89
imp 30083 89
imp 652 30084
imp 30085 89
imp 30086 89
all 30087
imp 30088 89
* 214 5
spec 336 30090 3448
spec 30089 17 30091
imp 660 89
all 30093
imp 30094 89
spec 30093 1 3448
imp 25279 660
* 417 1
+ 30098 5
= 30099 548
imp 30100 89
all 30101
imp 30102 89
imp 30103 89
imp 869 30104
imp 30105 89
imp 30106 878
all 30107
= 345 555
imp 30109 89
all 30110
imp 30111 89
imp 30112 89
imp 343 30113
imp 30114 89
= 555 354
imp 30116 89
all 30117
imp 30118 89
imp 30119 89
imp 343 30120
imp 30121 89
imp 30115 30122
all 30123
all 30124
spec 365 133 3448
spec 30125 17 30126
spec 30108 5 30127
spec 30097 1 30128
mp 352 30129 3448
mp 361 30096 30130
intro 30131
mp 30095 3448 30132
intro 30133
gen 30134
mp 30079 30092 30135
intro 30136
dne 30137
gen 30138
gen 30139
gen 30140
mp 372 30077 30141
intro 30142
mp 351 3448 25398
intro 30144
dne 30145
mp 343 3448 30146
mp 349 3448 3448
intro 30148
intro 30149
mp 351 3448 30150
intro 30151
dne 30152
spec 500 1 3448
= 1 25411
subst 30155 345 148 3448 25419
subst 8324 345 354 25420 30156
mp 355 30154 30157
intro 30158
mp 502 3448 30159
intro 30160
gen 30161
mp 348 30153 30162
intro 30163
dne 30164
mp 358 30147 30165
intro 30166
intro 30167
gen 30168
gen 30169
gen 30170
gen 30171
mp 366 30143 30172
intro 30173
= 325 189
imp 30175 89
all 30176
imp 30177 89
imp 30178 89
imp 323 30179
imp 30180 89
imp 30181 89
all 30182
imp 30183 89
imp 335 30184
all 30185
= 23435 0
imp 30187 89
all 30188
imp 30189 89
imp 30190 89
imp 10811 30191
imp 30192 89
imp 30193 89
all 30194
imp 30195 89
ind 335
+ 58 0
= 30198 0
imp 30199 89
all 30200
imp 30201 89
imp 30202 89
imp 256 30203
imp 30204 89
spec 30194 0 3448
mp 256 3448 28721
* 214 0
+ 30208 0
= 30209 0
spec 30200 0 3448
* 6 0
+ 30212 0
= 30213 1
mul0 214
law 30215
add0 30208
law 30217
subst 30214 30208 0 30216 30218
mp 30210 30211 30219
intro 30220
mp 30202 30207 30221
intro 30222
mp 30205 30206 30223
intro 30224
mp 30196 30197 30225
+ 607 5
= 30227 319
imp 30228 89
all 30229
imp 30230 89
imp 30231 89
imp 19955 30232
imp 30233 89
imp 30234 89
all 30235
imp 30236 89
mp 329 3448 3448
intro 30238
intro 30239
mp 331 3448 30240
intro 30241
dne 30242
+ 8671 5
= 30244 597
imp 30245 89
all 30246
imp 30247 89
imp 30248 89
imp 23461 30249
imp 30250 89
imp 30251 89
all 30252
imp 30253 89
= 6 319
imp 30255 89
= 9835 597
imp 30257 89
all 30258
imp 30259 89
+ 607 189
= 30261 319
imp 30262 89
all 30263
imp 30264 89
imp 30265 89
imp 30260 30266
imp 30267 89
spec 30252 6 3448
imp 7718 89
imp 30270 19342
imp 9125 30271
spec 231 6 3448
spec 30272 319 30273
mp 24762 30274 3448
mp 30256 30275 3448
mp 30260 3448 30276
+ 324 6
= 30278 189
spec 30263 1 3448
+ 604 189
= 30281 1
s 325
s 25441
= 30284 214
refl 30283
law 30286
subst 30285 325 17 3448 30287
addS 324 5
law 30289
subst 30282 30283 189 30288 30290
mp 30279 30280 30291
intro 30292
mp 30265 30277 30293
intro 30294
mp 30268 30269 30295
intro 30296
mp 30254 3448 30297
intro 30298
+ 607 0
= 30300 319
imp 30301 89
all 30302
imp 30303 89
imp 30304 89
imp 5214 30305
imp 30306 89
spec 30252 0 3448
spec 256 133 3448
mp 5214 3448 30309
* 319 214
+ 30311 0
= 30312 189
spec 30302 214 3448
+ 25848 0
= 30315 1
+ 324 319
= 25695 1
+ 64 1
+ 64 189
= 30319 30320
= 1 189
refl 6
law 30323
subst 30322 6 319 3448 30324
subst 1480 319 6 30325 17795
+ 58 6
refl 30327
law 30328
subst 30321 6 319 30326 30329
subst 30318 30278 189 30291 30330
mulS 319 1
law 30332
add0 30311
law 30334
subst 30316 30311 30317 30333 30335
subst 30316 30317 189 30331 30336
mp 30313 30314 30337
intro 30338
mp 30304 30310 30339
intro 30340
mp 30307 30308 30341
intro 30342
mp 30254 3448 30343
intro 30344
mp 30256 30299 30345
intro 30346
dne 30347
mp 30254 3448 30348
intro 30349
gen 30350
mp 328 30243 30351
intro 30352
dne 30353
intro 30354
mp 331 3448 25587
intro 30356
dne 30357
mp 323 30355 30358
mp 30237 3448 30359
intro 30360
gen 30361
mp 334 3448 30362
intro 30363
dne 30364
intro 30365
gen 30366
mp 30186 30226 30367
gen 30368
mp 337 30174 30369
intro 30370
imp 265 12962
all 30372
imp 30373 308
imp 30374 89
imp 30375 89
imp 265 30376
imp 30377 89
imp 30378 89
all 30379
imp 30380 89
imp 316 30381
all 30382
imp 265 12981
all 30384
imp 30385 221
imp 30386 89
imp 30387 89
imp 265 30388
imp 30389 89
imp 30390 89
all 30391
imp 30392 89
ind 316
= 59 189
imp 30395 89
all 30396
imp 30397 89
imp 1004 30398
imp 265 30399
all 30400
imp 123 89
imp 30401 30402
imp 30403 89
imp 30404 89
imp 256 30405
imp 30406 89
spec 30391 214 3448
= 252 0
imp 30409 89
all 30410
imp 30411 89
spec 202 0 3448
spec 6975 1 6976
spec 6974 0 30414
mp 265 30415 3448
mp 1004 30416 3448
mp 30412 30413 30417
intro 30418
dne 30419
intro 30420
intro 30421
gen 30422
mp 30401 3448 30423
mp 123 30424 12618
intro 30425
mp 30404 30207 30426
intro 30427
mp 30407 30408 30428
intro 30429
mp 30393 30394 30430
imp 265 1500
all 30432
imp 30433 18363
imp 30434 89
imp 30435 89
imp 265 30436
imp 30437 89
imp 30438 89
all 30439
imp 30440 89
= 252 772
imp 30442 89
all 30443
imp 30444 89
= 59 1487
imp 30446 89
all 30447
imp 30448 89
imp 12960 30449
imp 265 30450
all 30451
= 134 772
imp 30453 89
all 30454
imp 30455 89
imp 30456 89
imp 30452 30457
imp 30458 89
imp 30459 89
imp 30445 30460
imp 30461 89
spec 30439 19466 3448
spec 272 1 3448
spec 271 6 30464
mp 265 30465 3448
spec 256 5 3448
mp 21821 30466 30467
mp 30445 3448 30468
imp 30322 89
spec 20261 189 20262
imp 265 1468
spec 30472 1 3448
mp 265 30473 3448
spec 287 17 14444
spec 230 189 14450
mp 12960 30476 3448
mp 30470 30477 3448
mp 323 30475 30478
mp 300 30474 30479
mp 304 30471 30480
mp 30449 3448 30481
intro 30482
= 64 772
spec 30447 5 3448
= 2388 1487
subst 776 1 189 3448 5151
* 1 319
= 324 30488
spec 66 189 3448
spec 30489 5 30490
subst 30486 189 1 30487 30491
mp 30484 30485 30492
intro 30493
mp 30449 3448 30494
intro 30495
mp 30470 30483 30496
intro 30497
dne 30498
intro 30499
intro 30500
gen 30501
mp 30452 3448 30502
= 8 772
imp 30504 89
all 30505
imp 30506 89
spec 12649 1 12650
spec 16903 19466 30508
mp 142 30509 3448
spec 295 1 3448
spec 294 6 30511
mp 21821 30512 30467
mp 30507 30510 30513
mp 30456 30503 30514
intro 30515
mp 30459 30469 30516
intro 30517
mp 30462 30463 30518
intro 30519
intro 30520
mp 142 3448 3448
intro 30522
intro 30523
mp 309 3448 30524
intro 30525
dne 30526
mp 142 30521 30527
intro 30528
mp 307 3448 3448
intro 30530
intro 30531
mp 309 3448 30532
intro 30533
dne 30534
mp 307 30529 30535
intro 30536
mp 310 3448 3448
intro 30538
intro 30539
mp 312 3448 30540
intro 30541
dne 30542
mp 310 30537 30543
intro 30544
mp 312 3448 24728
intro 30546
dne 30547
mp 265 30545 30548
intro 30549
mp 313 30550 3448
mp 30441 3448 30551
intro 30552
gen 30553
mp 315 3448 30554
intro 30555
dne 30556
intro 30557
gen 30558
mp 30383 30431 30559
gen 30560
mp 318 30371 30561
intro 30562
+ 11340 1
= 30564 69
imp 30565 89
all 30566
imp 30567 89
= 25 11340
imp 30569 89
all 30570
imp 30571 89
= 134 11341
imp 30573 89
all 30574
imp 30575 89
+ 11341 1
= 30577 5
imp 30578 89
all 30579
imp 30580 89
imp 30581 142
imp 30576 30582
spec 16904 7896 16905
spec 30583 59 30584
= 5 7896
spec 25939 7896 25940
= 1 11340
refl 7896
law 30589
subst 30588 7896 5 18255 30590
mp 30586 30587 30591
mp 30572 30585 30592
= 30577 169
imp 30594 89
all 30595
imp 30596 89
imp 265 30597
imp 12928 30598
= 168 1151
imp 30600 89
all 30601
imp 30602 89
imp 129 30603
imp 16959 30604
all 30605
spec 18357 5 18358
spec 30606 51 30607
spec 30599 1 30608
mp 12924 30609 13727
mp 265 30610 3448
mp 30568 30593 30611
intro 30612
gen 30613
gen 30614
mp 296 30563 30615
intro 30616
+ 7723 1
= 30618 7719
imp 30619 89
all 30620
imp 30621 89
= 7855 18
imp 30623 89
all 30624
imp 30625 89
imp 30626 3041
all 30627
spec 187 5 3448
spec 30628 1 30629
spec 185 51 30630
= 190 7719
imp 30632 89
all 30633
imp 30634 89
= 30618 189
imp 30636 89
all 30637
imp 30638 89
+ 7647 1
= 30640 319
imp 30641 89
all 30642
imp 30643 89
= 30640 5
imp 30645 89
all 30646
imp 30647 89
imp 9125 30648
imp 30644 30649
+ 7649 1
= 30651 17
imp 30652 89
all 30653
imp 30654 89
= 30651 5
imp 30656 89
all 30657
imp 30658 89
imp 129 30659
imp 30655 30660
all 30661
spec 146 7719 3448
spec 30662 6 30663
spec 30650 10742 30664
= 7719 6
imp 7725 30648
spec 131 7719 3448
spec 30667 6 30668
subst 30322 6 7695 7741 30324
subst 7725 7695 6 30670 7722
mp 30666 30669 30671
mp 30639 30665 30672
= 7 7719
imp 30674 89
all 30675
imp 30676 89
spec 18191 10742 18192
mp 194 30678 3448
= 214 10742
spec 18822 10742 18823
subst 17691 10742 252 17690 17704
subst 17688 252 10742 30682 17706
mp 30680 30681 30683
mp 30677 30679 30684
mp 30635 30673 30685
mp 30622 30631 30686
intro 30687
gen 30688
gen 30689
mp 289 30617 30690
intro 30691
= 1153 384
imp 30693 89
all 30694
imp 30695 89
* 133 64
= 30697 69
spec 30694 64 3448
* 148 5535
= 30700 1
subst 6524 274 17 3448 6526
spec 5595 5 5831
subst 6511 6507 30697 30703 6526
subst 30701 6507 69 30702 30704
mp 30698 30699 30705
intro 30706
mp 30696 3448 30707
intro 30708
gen 30709
mp 277 3448 30710
intro 30711
dne 30712
intro 30713
gen 30714
gen 30715
gen 30716
mp 286 30692 30717
intro 30718
+ 1601 1
= 30720 69
imp 30721 89
all 30722
imp 30723 89
= 30720 5
imp 30725 89
all 30726
imp 30727 89
imp 30728 265
imp 1605 30729
spec 6975 1601 6976
spec 30730 59 30731
= 51 1601
imp 12892 265
spec 131 51 3448
spec 30734 1601 30735
mp 30733 30736 19579
mp 1605 30732 30737
= 30720 169
imp 30739 89
all 30740
imp 30741 89
imp 265 30742
imp 529 30743
= 26120 1151
imp 30745 89
all 30746
imp 30747 89
imp 129 30748
imp 395 30749
all 30750
spec 26135 5 26136
spec 30751 51 30752
spec 30744 1 30753
mp 261 30754 3448
mp 265 30755 3448
mp 30724 30738 30756
intro 30757
intro 30758
gen 30759
gen 30760
mp 273 30719 30761
intro 30762
gen 21827
mp 257 30763 30764
intro 30765
= 242 241
= 241 20687
imp 30768 13809
imp 12640 30769
= 20687 242
imp 30771 1258
imp 3041 30772
all 30773
spec 247 5 3448
spec 30774 17 30775
spec 30770 1 30776
mp 411 30777 18367
* 133 6
= 1 30779
refl 241
law 30781
subst 30780 241 242 3448 30782
mp 30767 30778 30783
subst 986 5 17 30784 5205
mp 37 3448 30785
intro 30786
= 20687 241
imp 30788 8683
imp 153 30789
= 14047 242
imp 30791 16085
imp 3035 30792
all 30793
spec 247 17 3448
spec 30794 5 30795
spec 30790 1 30796
mp 138 30797 3448
mp 243 30798 3448
mp 37 3448 30799
intro 30800
mp 18362 30787 30801
intro 30802
dne 30803
intro 30804
gen 30805
gen 30806
gen 30807
mp 251 30766 30808
intro 30809
= 19466 0
= 148 149
= 1 17194
refl 16677
law 30814
subst 30813 16677 133 16679 30815
subst 30812 0 1 17067 30816
subst 5283 134 17 3448 30817
intro 30818
= 30319 0
= 27121 0
imp 30821 212
spec 239 64 3448
spec 30822 1 30823
+ 5535 5
= 30825 1
mulS 1 5
law 30827
refl 19466
law 30829
subst 773 19466 30319 30828 30830
subst 30826 19466 0 3448 30831
mp 30820 30824 30832
mp 212 30819 30833
intro 30834
+ 30779 19466
+ 30779 0
= 30836 30837
+ 1 772
= 30839 10724
= 772 0
imp 30840 30841
+ 1 1487
= 30843 13
= 1487 5
imp 30844 30845
all 30846
spec 46 19466 3448
spec 30847 0 30848
spec 30842 30779 30849
* 148 189
+ 30851 772
= 30852 1
* 134 6
* 7796 189
= 30855 1
* 17 6
* 133 189
= 30858 1
+ 30851 0
= 1 30860
add0 30779
law 30862
refl 30837
law 30864
subst 30861 30837 30779 30863 30865
= 1 30851
refl 30779
law 30868
subst 30867 30779 30857 3448 30869
subst 30859 30779 30837 30866 30870
= 30855 13191
refl 30854
law 30873
subst 30872 134 17 3448 30874
subst 30856 30857 30837 30871 30875
+ 5537 133
+ 64 30877
+ 1 30878
= 1 30855
* 16781 7695
* 16752 7697
= 30882 1
+ 1 64
+ 30884 30877
+ 28960 1
+ 5 27121
= 30886 30887
spec 22 64 17732
spec 30888 30877 30889
* 1 7695
* 133 7695
+ 30891 30892
* 5 7697
* 148 7697
+ 30894 30895
= 30896 1
+ 30884 30892
+ 28960 30895
= 30899 30886
= 30895 1
+ 133 5537
spec 7653 5537 7654
+ 11341 169
+ 20305 167
= 30905 1
+ 133 169
+ 148 167
= 30908 149
refl 30907
law 30910
subst 30909 169 5537 6518 30911
= 30905 19113
spec 53 133 3448
refl 30904
law 30915
subst 30913 11341 133 30914 30916
subst 30906 30907 30902 30912 30917
* 148 252
+ 20305 1153
= 30919 30920
spec 29023 51 29024
spec 30921 5 30922
subst 30901 30904 30902 30918 30923
subst 30901 30902 30877 30903 30924
refl 30898
law 30926
subst 30900 30892 30877 30925 30927
+ 1 30895
= 30896 30929
= 30894 1
+ 52 64
+ 7896 5535
+ 1 5535
= 30933 30934
refl 30932
law 30936
subst 30935 52 1 7914 30937
spec 7921 5 7922
subst 30931 30932 30884 30938 30939
refl 30893
law 30941
subst 30930 30891 30884 30940 30942
subst 30897 30898 30885 30928 30943
* 16752 1
+ 59 1153
= 30945 30946
spec 79 133 26596
spec 30947 7695 30948
subst 30883 30893 30885 30944 30949
subst 30883 30885 30879 30890 30950
* 16781 6
* 16752 189
= 30953 30945
refl 30952
law 30955
subst 30954 6 7695 7741 30956
spec 7653 1 7654
subst 30872 134 16781 30958 30874
subst 30856 30952 30881 30957 30959
subst 30856 30881 30879 30951 30960
subst 30880 30854 30879 30961 30874
+ 30877 30884
+ 1379 148
+ 30964 28960
= 30965 1
+ 64 133
+ 1 30967
+ 5537 30968
+ 5535 148
+ 5 30970
+ 1379 30971
= 30972 1
+ 5537 30967
+ 1 30974
+ 1379 30970
+ 5 30976
= 30977 8
+ 1379 27121
+ 5535 18959
= 30979 30980
spec 29140 64 29141
spec 30981 133 30982
refl 30975
law 30984
subst 30978 30974 30878 30983 30985
spec 29140 1 29141
spec 28304 30967 30987
subst 30973 30975 30879 30986 30988
+ 133 30884
+ 5537 30990
+ 148 28960
+ 1379 30992
= 30993 18959
= 30992 1
+ 133 64
+ 1 30996
+ 148 5535
+ 5 30998
= 30999 8
spec 7653 64 7654
refl 30997
law 31002
subst 31000 30996 30967 31001 31003
spec 7837 64 26902
subst 30995 30997 30968 31004 31005
refl 30991
law 31007
subst 30994 30990 30968 31006 31008
+ 30964 1
+ 1379 149
= 31010 31011
+ 13913 5
+ 31013 1
= 31014 29136
all 31015
spec 23 5537 3448
spec 31016 133 31017
spec 31012 30884 31018
subst 30966 30991 30969 31009 31019
subst 30966 30969 30879 30989 31020
+ 30877 19466
+ 30964 772
= 31023 31010
= 772 1
= 772 59
subst 31026 6 7695 7741 30830
subst 31025 30891 30884 30940 31027
refl 31022
law 31029
subst 31024 19466 30884 31028 31030
= 30852 30839
= 30851 1
= 30851 1153
subst 31034 6 7695 7741 30869
subst 31033 30892 30877 30925 31035
refl 30836
law 31037
subst 31032 30779 30877 31036 31038
subst 30853 31022 30963 31031 31039
subst 30853 30963 30879 31021 31040
subst 30853 30879 30854 30962 31041
subst 30853 30854 30837 30876 31042
mp 30838 30850 31043
mp 30811 30835 31044
mp 8683 3448 31045
intro 31046
gen 31047
mp 137 3448 31048
intro 31049
dne 31050
intro 31051
intro 31052
gen 31053
gen 31054
gen 31055
mp 248 30810 31056
intro 31057
+ 5 214
= 31059 0
= 214 0
imp 31060 31061
imp 238 31062
all 31063
= 10724 0
imp 31065 15943
ind 238
mp 31066 31067 15992
= 9 0
nz 8
law 31070
s 18
= 31072 1
+ 17 6
= 1 31074
addS 5 1
law 31076
refl 31059
law 31078
subst 31075 31059 9 31077 31079
subst 31073 31059 0 3448 31080
mp 31069 31071 31081
intro 31082
dne 31083
intro 31084
intro 31085
gen 31086
mp 31064 31068 31087
gen 31088
mp 240 31058 31089
intro 31090
spec 9138 1 9139
spec 10841 5 31092
spec 10101 1 10102
mp 129 31094 3448
mp 208 31095 3448
mp 207 31093 31096
mp 225 31097 3448
mp 10765 10766 31098
intro 31099
dne 31100
intro 31101
intro 31102
gen 31103
gen 31104
mp 236 31091 31105
intro 31106
mp 213 30072 3448
spec 1677 1 3448
+ 597 5
= 31110 1
= 1 154
refl 156
law 31113
subst 31112 156 17 3448 31114
subst 1032 17 156 31115 4459
= 31110 149
+ 51 16781
+ 133 214
+ 148 6
= 1 31120
= 31120 1
+ 148 7695
= 31123 1
+ 51 7796
= 31125 252
refl 7833
law 31127
subst 31126 134 16781 30958 31128
spec 7708 1 7714
subst 31124 7833 31118 31129 31130
= 31120 149
refl 31119
law 31133
subst 31132 214 252 17706 31134
subst 31122 7832 31118 31131 31135
subst 31121 31119 31118 31136 31134
+ 7635 1
+ 7830 5
= 31139 1
+ 7830 1
= 31141 7707
spec 14370 133 14371
spec 31142 1 31143
subst 31140 7833 31118 31129 31144
= 31110 13
refl 701
law 31147
subst 31146 319 7635 19140 31148
subst 31111 31138 31118 31145 31149
subst 31111 31118 31119 31137 31150
subst 31117 214 5 23434 31151
subst 31111 156 17 31116 31152
mp 3390 31109 31153
intro 31154
mp 1679 3448 31155
intro 31156
gen 31157
mp 217 31108 31158
intro 31159
dne 31160
mp 3393 3448 31161
intro 31162
= 133 134
subst 31164 0 1 17067 17073
subst 4463 25 5 3448 31165
mp 37 3448 31166
intro 31167
dne 31168
mp 3393 3448 31169
intro 31170
mp 213 31163 31171
intro 31172
dne 31173
mp 3393 3448 31174
intro 31175
gen 31176
mp 128 3448 31177
intro 31178
dne 31179
intro 31180
intro 31181
gen 31182
gen 31183
mp 232 31107 31184
intro 31185
= 8 189
imp 31187 89
all 31188
imp 31189 89
imp 1609 31190
all 31191
imp 227 31192
all 31193
imp 112 89
imp 31195 1004
all 31196
ind 227
mp 112 3448 10847
intro 31199
dne 31200
intro 31201
gen 31202
mp 31197 31198 31203
spec 196 1 3448
spec 195 17 31205
spec 18364 1 3448
imp 671 17629
spec 196 17 3448
spec 31208 1 31209
mp 142 31210 3448
subst 9135 214 5 23434 31211
mp 3393 3448 31212
intro 31213
mp 308 31207 31214
mp 300 31206 31215
subst 1498 214 5 23434 31216
mp 20807 3448 31217
intro 31218
gen 31219
mp 217 31108 31220
intro 31221
dne 31222
mp 31190 3448 31223
intro 31224
spec 112 6 3448
subst 12960 0 1 17067 31226
mp 31190 3448 31227
intro 31228
mp 213 31225 31229
intro 31230
dne 31231
intro 31232
gen 31233
intro 31234
gen 31235
mp 31194 31204 31236
mp 228 31186 31237
intro 31238
imp 31061 89
= 6 214
imp 31241 89
all 31242
imp 31243 89
imp 31240 31244
imp 219 31245
all 31246
imp 15943 89
= 0 214
imp 31249 89
all 31250
imp 31251 89
imp 31248 31252
ind 219
mp 15943 3448 5105
intro 31255
dne 31256
intro 31257
mp 31253 31254 31258
= 214 214
spec 31242 1 3448
refl 214
law 31262
mp 31260 31261 31263
intro 31264
intro 31265
intro 31266
gen 31267
mp 31247 31259 31268
mp 220 31239 31269
intro 31270
mp 207 31093 3448
spec 130 5 19979
mp 776 31273 16650
mp 225 31272 31274
mp 10765 10766 31275
intro 31276
intro 31277
gen 31278
gen 31279
mp 211 31271 31280
intro 31281
nz 1
law 31283
= 31059 7726
= 17710 10724
= 6 0
imp 31286 31287
+ 1 189
= 31289 13
= 189 5
imp 31290 31291
all 31292
spec 46 214 3448
spec 31293 0 31294
spec 31288 5 31295
= 31074 1
subst 28732 5 7726 17165 3448
+ 17 7695
= 31299 1
spec 7639 1 7645
subst 31300 14368 28729 28739 31301
= 31074 25
subst 31303 214 252 17706 31079
subst 31297 17674 28729 31302 31304
subst 31297 28729 7 28747 31305
subst 31297 7 7726 31298 31306
mp 31285 31296 31307
mp 31061 31284 31308
mp 89 3448 31309
intro 31310
gen 31311
mp 200 3448 31312
intro 31313
dne 31314
intro 31315
gen 31316
mp 203 31282 31317
intro 31318
spec 18187 1 3448
+ 319 5
= 31321 214
subst 986 5 25 17046 5205
= 31321 1
+ 51 42
s 25
= 1 7626
= 7626 1
+ 42 51
= 7632 1
+ 1 7697
spec 17675 17 17677
+ 1 7723
= 7648 8
refl 31333
law 31335
subst 31334 7723 7697 29084 31336
= 16851 7641
spec 22 17 17732
spec 31338 51 31339
subst 31330 31333 31331 31337 31340
subst 31330 31331 31325 31332 31341
s 42
= 1 7632
+ 42 0
s 31345
= 7672 214
add0 42
law 31348
refl 31346
law 31350
subst 31347 31345 42 31349 31351
addS 42 0
law 31353
subst 31330 31346 31343 31352 31354
refl 31329
law 31356
subst 31344 31329 31343 31355 31357
= 7626 214
refl 31326
law 31360
subst 31359 25 42 16784 31361
subst 31328 31343 31329 31358 31362
subst 31328 31329 31325 31342 31363
subst 31327 31326 31325 31364 31361
+ 7635 5
= 31366 1
= 7700 252
refl 7638
law 31369
subst 31368 25 42 16784 31370
= 31138 7833
spec 14370 17 14371
spec 31372 1 31373
subst 31367 7638 31325 31371 31374
= 31321 13
refl 190
law 31377
subst 31376 189 7697 29097 31378
subst 31324 14872 31325 31375 31379
subst 31324 31325 31326 31365 31380
subst 31322 25 5 31323 31381
mp 191 31320 31382
intro 31383
mp 18189 3448 31384
intro 31385
gen 31386
mp 128 3448 31387
intro 31388
dne 31389
intro 31390
gen 31391
gen 31392
mp 197 31319 31393
intro 31394
spec 151 1 3448
+ 134 5
= 31397 18
= 7855 134
= 7796 133
imp 31399 31400
= 16966 8
imp 31402 6087
all 31403
spec 40 134 3448
spec 31404 17 31405
spec 31401 5 31406
+ 7796 17
= 31408 1
+ 1 1897
+ 154 5
= 1 31411
= 31411 1
+ 1849 5
= 31414 1
+ 5 16781
spec 32 133 26763
+ 17 7796
= 31418 25
refl 7641
law 31420
subst 31419 134 16781 30958 31421
spec 7661 1 7665
subst 31415 7641 31416 31422 31423
subst 31415 31416 31410 31417 31424
= 31411 13
refl 180
law 31427
subst 31426 156 1897 7688 31428
subst 31413 16851 31410 31425 31429
subst 31412 180 31410 31430 31428
+ 16781 5
+ 16752 17
= 31433 1
+ 1 156
+ 5 154
= 31436 8
refl 31435
law 31438
subst 31437 156 1897 7688 31439
+ 16752 1
= 31441 7836
spec 22 133 17732
spec 31442 5 31443
subst 31434 31435 31410 31440 31444
= 31408 42
refl 31397
law 31447
subst 31446 134 16781 30958 31448
subst 31409 31432 31410 31445 31449
subst 31409 31410 180 31431 31450
subst 31409 180 18 3448 31451
mp 31398 31407 31452
mp 135 31396 31453
intro 31454
mp 153 3448 31455
intro 31456
gen 31457
mp 183 3448 31458
intro 31459
dne 31460
intro 31461
gen 31462
gen 31463
gen 31464
mp 188 31395 31465
intro 31466
= 19042 167
imp 31468 89
all 31469
imp 31470 89
= 19054 13918
imp 31472 89
all 31473
imp 31474 89
+ 5537 1153
+ 13918 31476
= 31477 167
spec 31473 31476 3448
+ 1379 64
+ 18907 31480
= 31481 5584
= 1 16978
refl 511
law 31484
subst 31483 511 148 3448 31485
subst 3020 148 511 31486 4466
* 16978 5
+ 1379 31488
+ 18907 31489
* 16978 1
= 31490 31491
= 1 7796
refl 134
law 31494
subst 31493 134 17 3448 31495
subst 1032 17 134 31496 4459
= 31490 1
+ 5537 13913
+ 7780 31499
+ 64 31500
* 511 134
* 16978 7796
= 1 31503
= 31503 1
* 16759 16781
+ 17 548
* 31507 16752
= 31508 1
+ 64 5537
+ 7780 13913
+ 31510 31511
+ 5535 1379
+ 12180 20421
+ 31513 31514
= 31515 1
+ 5537 31511
+ 64 31517
+ 1379 31514
+ 5535 31519
= 31520 27121
+ 1379 12184
+ 12180 18959
= 31522 31523
spec 29140 7780 29141
spec 31524 13913 31525
refl 31518
law 31527
subst 31521 31517 31500 31526 31528
+ 31513 1
= 31530 30980
spec 27229 5537 27230
spec 31531 31511 31532
subst 31516 31518 31501 31529 31533
* 5 16781
* 400 16781
+ 31535 31536
* 17 16752
* 548 16752
+ 31538 31539
= 31540 1
+ 31510 31536
+ 31513 31539
= 31543 31530
= 31539 1
+ 1120 13918
+ 1976 18907
= 31547 1
+ 7780 13918
+ 12180 18907
= 31550 12184
spec 12226 133 12227
refl 31549
law 31553
subst 31551 13918 13913 31552 31554
+ 1 18907
= 31547 31556
refl 31546
law 31558
subst 31557 1120 7780 12228 31559
subst 31548 31549 31511 31555 31560
spec 12301 133 12302
subst 31545 31546 31511 31561 31562
refl 31542
law 31564
subst 31544 31536 31511 31563 31565
+ 1 31539
= 31540 31567
= 31538 1
+ 59 5537
+ 69 1379
= 31571 18960
refl 31570
law 31573
subst 31572 59 64 4477 31574
spec 26540 1 26541
spec 72 133 31576
subst 31569 31570 31510 31575 31577
refl 31537
law 31579
subst 31568 31535 31510 31578 31580
subst 31541 31542 31512 31566 31581
* 31507 1
+ 70 1978
= 31583 31584
* 156 1
+ 274 59
= 31586 31587
all 31588
spec 80 5 3448
spec 31589 400 31590
spec 31585 16781 31591
subst 31509 31537 31512 31582 31592
subst 31509 31512 31501 31534 31593
* 16759 134
* 31507 7796
= 31596 31583
refl 31595
law 31598
subst 31597 134 16781 30958 31599
* 1 7796
= 31503 31601
spec 22619 5 22620
refl 31502
law 31604
subst 31602 511 16759 31603 31605
subst 31505 31595 31506 31600 31606
subst 31505 31506 31501 31594 31607
subst 31504 31502 31501 31608 31605
+ 7780 5537
+ 64 31610
+ 13913 31611
+ 12180 1379
+ 5535 31613
+ 20421 31614
= 31615 1
+ 13913 31610
+ 64 31617
+ 20421 31613
+ 5535 31619
= 31620 27121
= 31619 1
+ 13913 5537
+ 7780 31623
+ 20421 1379
+ 12180 31625
= 31626 12184
+ 20421 1
+ 1 20421
= 31628 31629
spec 15 13913 3448
spec 31630 5537 31631
refl 31624
law 31633
subst 31627 31623 31499 31632 31634
+ 20421 12184
+ 12180 31628
= 31636 31637
+ 20516 8
+ 20516 1
+ 5 31640
= 31639 31641
all 31642
spec 34 13913 3448
spec 31643 7780 31644
spec 31638 5537 31645
subst 31622 31624 31500 31635 31646
refl 31618
law 31648
subst 31621 31617 31500 31647 31649
+ 20421 27121
+ 5535 31628
= 31651 31652
spec 31643 64 31644
spec 31653 31610 31654
subst 31616 31618 31501 31650 31655
* 511 1
+ 5537 31657
+ 13913 31658
+ 20421 31489
= 31660 31628
= 31489 1
+ 64 7780
+ 5537 31663
+ 5535 12180
+ 1379 31665
= 31666 1
+ 5537 7780
+ 64 31668
+ 1379 12180
+ 5535 31670
= 31671 27121
spec 18961 7780 18962
refl 31669
law 31674
subst 31672 31668 31610 31673 31675
spec 30981 7780 30982
subst 31667 31669 31611 31676 31677
= 31489 18959
= 31488 1
* 16759 1
* 31507 5
= 31682 1
+ 59 1120
+ 69 1976
= 31685 1
+ 64 1120
+ 5535 1976
= 31688 27121
refl 31687
law 31690
subst 31689 1120 7780 12228 31691
= 31685 23220
refl 31684
law 31694
subst 31693 59 64 4477 31695
subst 31686 31687 31663 31692 31696
spec 31585 1 31591
subst 31683 31684 31663 31697 31698
= 31488 64
refl 31657
law 31701
subst 31700 511 16759 31603 31702
subst 31680 31681 31663 31699 31703
refl 31658
law 31705
subst 31679 31657 31663 31704 31706
subst 31662 31664 31611 31678 31707
refl 31659
law 31709
subst 31661 31658 31611 31708 31710
+ 1 31489
= 31490 31712
+ 13918 31658
refl 31714
law 31715
subst 31713 13918 13913 31552 31716
subst 31498 31659 31612 31711 31717
subst 31498 31612 31501 31656 31718
subst 31498 31501 31502 31609 31719
subst 31492 134 17 31497 31720
subst 31482 511 148 31487 31721
mp 31478 31479 31722
intro 31723
mp 31475 3448 31724
intro 31725
gen 31726
mp 137 3448 31727
intro 31728
dne 31729
mp 31471 3448 31730
intro 31731
gen 31732
mp 152 3448 31733
intro 31734
dne 31735
intro 31736
intro 31737
gen 31738
gen 31739
gen 31740
gen 31741
mp 179 31467 31742
intro 31743
+ 2317 1
= 31745 154
imp 31746 89
all 31747
imp 31748 89
+ 2323 1
= 31750 2317
imp 31751 89
all 31752
imp 31753 89
+ 2317 8
= 31755 154
spec 31752 8 3448
+ 2323 18
= 31758 16781
= 31758 16979
= 31758 1
+ 5 7760
+ 1 31762
+ 511 134
+ 16978 7796
= 1 31765
= 31765 1
+ 16759 16781
+ 31507 16752
= 31769 1
+ 1 7760
+ 5 31771
spec 32 7760 26763
+ 400 16781
+ 5 31774
+ 548 16752
+ 17 31776
= 31777 25
= 31776 1
+ 1 2317
+ 5 2323
= 31781 8
spec 22619 133 22620
refl 31780
law 31784
subst 31782 2317 7760 31783 31785
+ 555 8
+ 5 3507
= 31787 31788
all 31789
spec 34 400 3448
spec 31790 1 31791
spec 12350 133 31792
subst 31779 31780 31771 31786 31793
refl 31775
law 31795
subst 31778 31774 31771 31794 31796
+ 31507 1
+ 17 2704
= 31798 31799
spec 7663 400 7664
spec 31800 16781 31801
subst 31770 31775 31772 31797 31802
subst 31770 31772 31763 31773 31803
+ 16759 134
+ 31507 7796
= 31806 31798
refl 31805
law 31808
subst 31807 134 16781 30958 31809
+ 1 7796
= 31765 31811
refl 31764
law 31813
subst 31812 511 16759 31603 31814
subst 31767 31805 31768 31810 31815
subst 31767 31768 31763 31804 31816
subst 31766 31764 31763 31817 31814
+ 7760 13
+ 12307 16831
= 31820 1
+ 1 16759
+ 133 31822
+ 5 31507
+ 148 31824
= 31825 1
+ 133 16759
+ 1 31827
+ 148 31507
+ 5 31829
= 31830 8
+ 148 25
= 31832 7660
spec 7712 5 7713
spec 31833 400 31834
refl 31828
law 31836
subst 31831 31827 31762 31835 31837
spec 7837 16759 26902
subst 31826 31828 31763 31838 31839
+ 400 13
+ 133 31841
+ 548 16831
+ 148 31843
= 31844 149
= 31843 1
+ 1 511
+ 5 16978
= 31848 8
refl 31847
law 31850
subst 31849 511 16759 31603 31851
spec 12350 5 31792
subst 31846 31847 31822 31852 31853
refl 31842
law 31855
subst 31845 31841 31822 31854 31856
+ 12307 1
+ 148 2704
= 31858 31859
= 23016 7709
all 31861
spec 23 133 3448
spec 31862 400 31863
spec 31860 13 31864
subst 31821 31842 31823 31857 31865
subst 31821 31823 31763 31840 31866
+ 7760 8
+ 12307 18
= 31869 31858
refl 31868
law 31871
subst 31870 8 13 22975 31872
+ 1 18
= 31758 31874
refl 31755
law 31876
subst 31875 2317 7760 31783 31877
subst 31761 31868 31819 31873 31878
subst 31761 31819 31763 31867 31879
subst 31761 31763 31764 31818 31880
subst 31760 134 17 31497 31881
subst 31759 511 148 31487 31882
mp 31756 31757 31883
intro 31884
mp 31754 3448 31885
intro 31886
gen 31887
mp 137 3448 31888
intro 31889
dne 31890
mp 31749 3448 31891
intro 31892
gen 31893
mp 152 3448 31894
intro 31895
dne 31896
intro 31897
intro 31898
gen 31899
gen 31900
gen 31901
gen 31902
mp 166 31744 31903
intro 31904
= 7835 17
spec 18346 8 3448
+ 400 18
= 31908 1
= 31908 13
= 1 6086
subst 31911 7796 133 3448 24420
subst 5277 133 7796 31912 5279
+ 1 16752
+ 6086 5
= 1 31915
= 31915 1
+ 16871 5
= 31918 1
+ 5 7652
spec 32 148 26763
+ 17 511
= 31922 25
spec 7846 1 7847
refl 7836
law 31925
subst 31923 149 7652 31924 31926
+ 17 3031
= 16872 31928
spec 7663 148 7664
spec 31929 1 31930
subst 31919 7836 31920 31927 31931
subst 31919 31920 31914 31921 31932
= 31915 13
spec 7846 5 7847
refl 7855
law 31936
subst 31934 7796 16752 31935 31937
subst 31917 31441 31914 31933 31938
subst 31916 7855 31914 31939 31937
+ 148 13
+ 400 16831
= 31942 1
+ 5 6086
= 31944 8
refl 31811
law 31946
subst 31945 7796 16752 31935 31947
spec 12351 1 12352
spec 7711 5 31949
subst 31943 31811 31914 31948 31950
= 31908 3031
refl 7835
law 31953
subst 31952 8 13 22975 31954
subst 31909 31941 31914 31951 31955
subst 31909 31914 7855 31940 31956
subst 31910 7796 133 31913 31957
subst 31909 134 17 31497 31958
mp 31906 31907 31959
intro 31960
mp 18348 3448 31961
intro 31962
gen 31963
mp 137 3448 31964
intro 31965
dne 31966
mp 3041 3448 31967
intro 31968
gen 31969
mp 137 3448 31970
intro 31971
dne 31972
intro 31973
intro 31974
gen 31975
gen 31976
gen 31977
mp 147 31905 31978
intro 31979
= 7726 1
spec 127 0 3448
= 7455 1
subst 31983 5 1 3448 7731
mp 31981 31982 31984
intro 31985
intro 31986
gen 31987
gen 31988
mp 132 31980 31989
intro 31990
= 10742 214
spec 121 51 3448
= 1 6
subst 31994 214 252 17706 31263
subst 17692 252 214 31995 17690
mp 31992 31993 31996
intro 31997
gen 31998
mp 124 31991 31999
intro 32000
= 8 8
spec 115 1 3448
mp 32002 32003 17167
intro 32004
gen 32005
gen 32006
mp 119 32001 32007
intro 32008
spec 110 1 3448
mp 3 32010 21376
intro 32011
gen 32012
mp 113 32009 32013
intro 32014
= 10724 1
spec 105 0 3448
mp 32016 32017 17696
intro 32018
gen 32019
mp 108 32015 32020
intro 32021
= 4473 0
spec 100 0 3448
mul0 1
law 32025
mp 32023 32024 32026
intro 32027
gen 32028
mp 103 32022 32029
intro 32030
spec 95 1 3448
mp 56 32032 7810
intro 32033
gen 32034
mp 98 32031 32035
intro 32036
spec 90 51 3448
mp 53 32038 7914
intro 32039
gen 32040
mp 93 32037 32041
intro 32042
* 17 242
= 14046 32044
imp 84 32045
all 32046
* 5 4473
= 4478 32048
ind 84
= 5285 70
= 1 10907
refl 4473
law 32053
subst 32052 4473 0 32026 32054
refl 10907
law 32056
subst 32051 0 4473 32055 32057
= 1 5285
subst 32059 10907 0 10909 32057
subst 4256 10907 32048 32058 32060
mul0 59
law 32062
subst 4469 0 32048 32061 32063
mp 32049 32050 32064
* 384 6
= 32066 1
+ 82 69
* 384 5
+ 32069 384
= 32070 1
+ 83 69
+ 12754 384
= 32073 1
+ 59 5
* 17 32075
+ 69 17
* 133 32077
= 32078 274
= 1 30857
mulS 5 1
law 32081
refl 242
law 32083
subst 32080 242 32075 32082 32084
refl 32076
law 32086
subst 32079 32075 242 32085 32087
= 1 32078
* 133 1017
+ 12754 274
= 32090 32091
spec 20075 59 20076
spec 32092 5 32093
subst 32089 32076 32072 32094 32087
subst 32074 32076 32044 32088 32095
= 32070 28581
refl 32068
law 32098
subst 32097 82 83 3448 32099
subst 32071 32072 32044 32096 32100
mulS 69 1
law 32102
subst 32067 32068 32044 32101 32103
intro 32104
gen 32105
mp 32047 32065 32106
gen 32107
gen 32108
mp 87 32043 32109
intro 32110
* 1870 5
= 32112 1
* 1 18
* 5 1870
= 32115 1
+ 2388 64
+ 5537 5535
= 32118 1
+ 70 64
+ 169 5535
= 32121 21161
spec 66 1 3448
spec 65 5 32123
refl 32120
law 32125
subst 32122 64 59 32124 32126
= 32118 30934
spec 65 17 32123
refl 32117
law 32130
subst 32128 2388 70 32129 32131
subst 32119 32120 77 32127 32132
spec 7905 5 7907
subst 32116 32117 77 32133 32134
* 1870 1
* 1 1870
= 32136 32137
spec 66 18 3448
spec 32138 1 32139
subst 32113 32114 77 32135 32140
gen 32141
gen 32142
gen 32143
mp 81 32111 32144
intro 32145
* 17 31059
+ 69 241
= 32147 32148
imp 72 32149
all 32150
* 5 10724
+ 59 10907
= 32152 32153
ind 72
* 17 7726
= 32156 1
+ 59 0
+ 69 0
= 32159 1017
refl 32158
law 32161
subst 32160 0 10907 32060 32162
= 1 32159
add0 59
law 32165
subst 32164 32158 59 32166 32162
subst 10906 32158 32153 32163 32167
= 32156 70
refl 32152
law 32170
subst 32169 10724 1 17696 32171
subst 32157 59 32153 32168 32172
mp 32154 32155 32173
* 133 31074
= 32175 1
* 17 9
* 133 31072
= 32178 1
+ 68 17
* 133 18
+ 32181 133
= 32182 1
+ 71 17
+ 384 169
+ 32185 133
= 32186 1
+ 70 17
+ 69 32188
+ 169 133
+ 384 32190
= 32191 1216
mulS 17 1
law 32193
subst 30780 241 32188 32194 30782
refl 32189
law 32196
subst 32192 32188 241 32195 32197
+ 32185 1
+ 384 21161
= 32199 32200
+ 21417 1
+ 1243 8
= 32202 32203
all 32204
spec 23 69 3448
spec 32205 70 32206
spec 32201 17 32207
subst 32187 32189 32148 32198 32208
= 32182 16781
refl 32180
law 32211
subst 32210 68 71 3448 32212
subst 32183 32184 32148 32209 32213
mulS 17 8
law 32215
subst 32179 32180 32148 32214 32216
= 32175 274
refl 32147
law 32219
subst 32218 31059 9 31077 32220
subst 32176 32177 32148 32217 32221
intro 32222
gen 32223
mp 32151 32174 32224
gen 32225
gen 32226
mp 75 32146 32227
intro 32228
= 242 30090
imp 65 32230
all 32231
= 4473 48
ind 65
= 10907 1
subst 23618 48 0 16670 23620
subst 32235 0 48 32236 32026
mp 32233 32234 32237
= 30857 1
= 32077 1
+ 64 5
= 1 10117
spec 62 1 3448
spec 61 5 32243
refl 30090
law 32245
subst 32242 30090 32241 32244 32246
= 32077 42
refl 32075
law 32249
subst 32248 59 64 3448 32250
subst 32240 32241 30090 32247 32251
subst 32239 32075 30090 32252 32082
intro 32253
gen 32254
mp 32232 32238 32255
gen 32256
mp 67 32229 32257
intro 32258
* 6 214
+ 242 214
= 32260 32261
imp 61 32262
all 32263
+ 4473 0
= 30208 32265
ind 61
= 30212 1
= 1 15995
add0 4473
law 32270
refl 32265
law 32272
subst 32269 32265 4473 32271 32273
subst 4256 4473 32265 32274 32055
subst 32268 0 32265 32275 30216
mp 32266 32267 32276
* 189 6
= 32278 1
+ 2435 189
= 32280 1
+ 60 6
+ 69 5
+ 32283 189
= 32284 1
+ 60 5
s 32286
+ 32283 17
s 32288
= 32289 1
+ 32075 1
s 32291
+ 32077 5
s 32293
= 32294 1
+ 32075 214
+ 32077 6
= 32297 17710
refl 32296
law 32299
subst 32298 32075 242 32085 32300
= 1 32297
addS 32075 1
law 32303
subst 32302 32296 32292 32304 32300
subst 32295 32296 32261 32301 32305
= 32289 214
+ 32283 1
+ 1017 5
= 32308 32309
+ 481 1
+ 1216 5
= 32311 32312
all 32313
spec 29 59 3448
spec 32314 1 32315
spec 32310 5 32316
refl 32287
law 32318
subst 32307 32286 32291 32317 32319
subst 32290 32292 32261 32306 32320
addS 60 5
law 32322
subst 32285 32287 32261 32321 32323
= 32280 31289
subst 32325 58 60 3448 30329
subst 32281 32282 32261 32324 32326
mulS 6 1
law 32328
subst 32279 30327 32261 32327 32329
intro 32330
gen 32331
mp 32264 32277 32332
gen 32333
mp 63 32259 32334
intro 32335
* 51 214
= 32337 214
imp 56 32338
all 32339
* 51 0
= 32341 0
ind 56
mul0 51
law 32344
mp 32342 32343 32345
* 51 6
= 32347 1
+ 55 51
+ 2416 51
= 32350 1
+ 55 0
s 32352
+ 2416 0
s 32354
= 32355 1
subst 18827 55 1 3448 18829
= 32355 214
add0 55
law 32359
refl 32353
law 32361
subst 32358 32352 55 32360 32362
subst 32356 18818 214 32357 32363
addS 55 0
law 32365
subst 32351 32353 214 32364 32366
mulS 51 1
law 32368
subst 32348 32349 214 32367 32369
intro 32370
gen 32371
mp 32340 32346 32372
mp 57 32336 32373
intro 32374
= 7896 1
+ 4473 1
+ 10907 5
= 32378 1
= 32378 13
refl 32377
law 32381
subst 32380 4473 0 32026 32382
subst 32379 2 1 21376 32383
mulS 1 0
law 32385
subst 32376 32377 1 32384 32386
gen 32387
mp 54 32375 32388
intro 32389
* 0 214
= 32391 0
imp 49 32392
all 32393
= 1595 0
ind 49
mp 32395 32396 19565
* 0 6
= 32398 1
+ 48 0
+ 1927 0
= 32401 1
add0 48
law 32403
subst 32402 48 0 3448 32404
mulS 0 1
law 32406
subst 32399 32400 0 32405 32407
intro 32408
gen 32409
mp 32394 32397 32410
mp 50 32390 32411
intro 32412
= 134 25
imp 32414 8683
= 149 8
imp 32416 16085
all 32417
spec 40 17 3448
spec 32418 5 32419
spec 32415 1 32420
= 1897 1
spec 14 5 17689
subst 32422 13 8 32423 3448
subst 17053 42 8 32424 16784
mp 36 32421 32425
intro 32426
gen 32427
gen 32428
gen 32429
mp 47 32413 32430
intro 32431
+ 17 214
= 32433 31059
imp 32434 37
imp 38 32435
all 32436
= 7726 10724
imp 32438 125
ind 38
subst 31983 10724 1 17696 3448
subst 1259 7726 1 32441 17165
intro 32442
mp 32439 32440 32443
= 31326 9
inj 25 8
law 32446
= 7625 1
subst 32448 31059 9 31077 3448
= 1 7625
addS 17 1
law 32451
refl 32433
law 32453
subst 32450 32433 31326 32452 32454
subst 31328 32433 9 32449 32455
mp 32445 32447 32456
mp 36 3448 32457
intro 32458
intro 32459
gen 32460
mp 32437 32444 32461
gen 32462
gen 32463
mp 41 32432 32464
intro 32465
+ 133 18
= 32467 1
+ 1870 5
= 32469 1
+ 16831 1
= 1887 27148
spec 7663 17 7664
spec 32472 1 32473
= 32469 13
refl 19
law 32476
subst 32475 18 16831 16837 32477
subst 32470 32471 31 32474 32478
= 1 32469
+ 1870 1
= 32481 27147
spec 7857 5 7858
spec 32482 1 32483
subst 32480 19 20 32484 32477
subst 32468 19 31 32479 32485
gen 32486
gen 32487
gen 32488
mp 35 32466 32489
intro 32490
+ 17 13
+ 156 17
= 1 32493
spec 7857 1 7858
spec 7662 5 32495
refl 26
law 32497
subst 32494 26 32492 32496 32498
= 32467 134
refl 20
law 32501
subst 32500 8 13 22975 32502
subst 32468 32492 26 32499 32503
subst 32470 20 26 32504 32484
gen 32505
gen 32506
gen 32507
mp 30 32491 32508
intro 32509
+ 18 214
+ 17 31059
= 32511 32512
imp 21 32513
all 32514
+ 8 0
+ 5 10724
= 32516 32517
ind 21
+ 18 0
= 32520 1
= 18 25
= 1 7726
refl 10724
law 32524
subst 32523 10724 1 17696 32525
subst 32522 1 10724 32526 17167
add0 8
law 32528
subst 32521 8 32517 32527 32529
mp 32518 32519 32530
+ 1870 6
= 32532 1
s 19
s 32469
= 32535 1
s 20
s 32467
= 32538 1
+ 17 9
+ 133 31072
= 32541 134
refl 32540
law 32543
subst 32542 9 31059 31080 32544
= 1 32541
addS 17 8
law 32547
subst 32546 32540 32537 32548 32544
subst 32539 32540 32512 32545 32549
= 32535 214
refl 32534
law 32552
subst 32551 19 20 3448 32553
subst 32536 32537 32512 32550 32554
addS 18 1
law 32556
subst 32533 32534 32512 32555 32557
intro 32558
gen 32559
mp 32515 32531 32560
gen 32561
gen 32562
mp 24 32510 32563
intro 32564
= 31059 28724
imp 14 32566
all 32567
= 10724 2
ind 14
= 1 23006
refl 2
law 32572
subst 32571 2 1 21376 32573
subst 31981 1 2 32574 17696
mp 32569 32570 32575
s 13
= 1 28727
spec 11 1 3448
spec 10 5 32579
subst 32578 28724 32577 32580 28752
= 31072 214
refl 9
law 32583
subst 32582 8 13 3448 32584
subst 31073 32577 28724 32581 32585
subst 31297 9 28724 32586 31077
intro 32587
gen 32588
mp 32568 32576 32589
gen 32590
mp 16 32565 32591
intro 32592
+ 6 214
s 31059
= 32594 32595
imp 10 32596
all 32597
+ 214 0
= 32599 17693
ind 10
+ 6 0
= 32602 1
subst 31241 1 10724 32526 31263
add0 214
law 32605
subst 32603 214 17693 32604 32606
mp 32600 32601 32607
+ 189 6
= 32609 1
s 7
s 28730
= 32612 1
s 9
s 31072
= 32615 214
refl 32614
law 32617
subst 32616 9 31059 31080 32618
= 32612 214
refl 32611
law 32621
subst 32620 7 9 3448 32622
subst 32613 32614 32595 32619 32623
addS 6 1
law 32625
subst 32610 32611 32595 32624 32626
intro 32627
gen 32628
mp 32598 32608 32629
gen 32630
mp 12 32593 32631
intro 32632
+ 0 214
= 32634 214
imp 3 32635
all 32636
= 16000 0
ind 3
mp 32638 32639 16002
+ 0 6
= 32641 1
s 2
s 23006
= 32644 214
refl 32643
law 32646
subst 32645 2 1 3448 32647
addS 0 1
law 32649
subst 32642 32643 214 32648 32650
intro 32651
gen 32652
mp 32637 32640 32653
mp 4 32633 32654"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = (Nat.succ n4)) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4))))) → False)) → False) → (n6 = (n5 * (Nat.succ n4)))) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = (Nat.succ n4)) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4))))) → False)) → False) → False) → (n6 = n5)) → False)) → False))))))) → ((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((n4 + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n8)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ n6)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = (Nat.succ n6)) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = (Nat.succ n6))))) → False)) → False) → (n8 = (n7 * (Nat.succ n6)))) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ n6)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = (Nat.succ n6)) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = (Nat.succ n6))))) → False)) → False) → False) → (n8 = n7)) → False)) → False))))))) → ((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4)))) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ n5)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (Nat.succ n5)) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ n5))))) → False)) → False) → (n7 = (n6 * (Nat.succ n5)))) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ n5)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (Nat.succ n5)) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ n5))))) → False)) → False) → False) → (n7 = n6)) → False)) → False))))))) → (((((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False)) → ((((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False)) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → (((∀ n3 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False) → ((((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ n0)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (Nat.succ n0)) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = (Nat.succ n0))))) → False)) → False) → (n2 = (n1 * (Nat.succ n0)))) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ n0)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (Nat.succ n0)) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = (Nat.succ n0))))) → False)) → False) → False) → (n2 = n1)) → False)) → False) → (n2 = n1))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False)) → ((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False)) → False)) → False))) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = (Nat.succ n4)) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4))))) → False)) → False) → (n6 = (n5 * (Nat.succ n4)))) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = (Nat.succ n4)) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4))))) → False)) → False) → False) → (n6 = n5)) → False)) → False))))))) → (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4)))) → False)) → False) → (((∀ n5 : Nat, ((((n4 * n4) * n5) = n3) → False)) → False) → False)))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → False))) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → (n1 = (Nat.succ 0))))) → (((∀ n1 : Nat, (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → (n1 = (Nat.succ 0)))) → (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → False)))) → False)) → False)) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False)))) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, ((((n3 * n3) * n4) = n2) → False)) → False) → False))) → ((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False)))))))) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ 0) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + n11)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ (n7 + n9))) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (Nat.succ (n7 + n9))) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = (Nat.succ (n7 + n9)))))) → False)) → False) → (n11 = (n10 * (Nat.succ (n7 + n9))))) → (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ (n7 + n9))) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (Nat.succ (n7 + n9))) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = (Nat.succ (n7 + n9)))))) → False)) → False) → False) → (n11 = n10)) → False)) → False))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n11)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ (n7 + n9))) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (Nat.succ (n7 + n9))) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = (Nat.succ (n7 + n9)))))) → False)) → False) → (n11 = (n10 * (Nat.succ (n7 + n9))))) → (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ (n7 + n9))) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (Nat.succ (n7 + n9))) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = (Nat.succ (n7 + n9)))))) → False)) → False) → False) → (n11 = n10)) → False)) → False))))))) → (n5 = (n8 * n6))))))))))))))))) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6)))) → False)) → False) → (((∀ n7 : Nat, ((((n6 * n6) * n7) = n2) → False)) → False) → False))) → (((n3 * n4) = n2) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6)))) → False)) → False) → (((((∀ n7 : Nat, (((n6 * n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = (n0 + n1)) → False)) → False)) → ((((∀ n7 : Nat, (((n6 + n7) = (n0 + n1)) → False)) → False) → ((∀ n7 : Nat, (((n6 * n7) = n2) → False)) → False)) → False)) → False))) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6)))) → False)) → False) → (((((∀ n7 : Nat, (((n6 * n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = n0) → False)) → False)) → ((((∀ n7 : Nat, (((n6 + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((n6 * n7) = n3) → False)) → False)) → False)) → False))) → ((((((∀ n6 : Nat, ((((Nat.succ (n0 + n1)) + n6) = n0) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n0 + n6) = (n0 + n1)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n0 + n6) = (n0 + n1)) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (n0 + n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (n0 + n1)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (n0 + n1)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n6 : Nat, (((n2 * n6) = (n3 * n5)) → False)) → False)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6)))) → False)) → False) → (((∀ n7 : Nat, ((((n6 * n6) * n7) = n2) → False)) → False) → False))) → (((n3 * n4) = n2) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6)))) → False)) → False) → (((((∀ n7 : Nat, (((n6 * n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = (n0 + n1)) → False)) → False)) → ((((∀ n7 : Nat, (((n6 + n7) = (n0 + n1)) → False)) → False) → ((∀ n7 : Nat, (((n6 * n7) = n2) → False)) → False)) → False)) → False))) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6)))) → False)) → False) → (((((∀ n7 : Nat, (((n6 * n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = n0) → False)) → False)) → ((((∀ n7 : Nat, (((n6 + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((n6 * n7) = n3) → False)) → False)) → False)) → False))) → ((((((∀ n6 : Nat, ((((Nat.succ (n0 + n1)) + n6) = n0) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n0 + n6) = (n0 + n1)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n0 + n6) = (n0 + n1)) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (n0 + n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (n0 + n1)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (n0 + n1)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((n2 + n6) = (n3 * n5)) → False)) → False))))))))))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + n6)))) → ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = (Nat.succ n4))) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4)))))) → (n6 = (n5 * (Nat.succ n4)))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = (Nat.succ n4))) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4)))))) → False) → (n6 = n5))))))))) → (∃ n4 : Nat, (((Nat.succ 0) + n4) = n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∃ n6 : Nat, ((n4 + n6) = n2)) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n8)))) → ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ n6))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = (Nat.succ n6))) → (((n9 = (Nat.succ 0)) → False) → (n9 = (Nat.succ n6)))))) → (n8 = (n7 * (Nat.succ n6)))) ∧ ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ n6))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = (Nat.succ n6))) → (((n9 = (Nat.succ 0)) → False) → (n9 = (Nat.succ n6)))))) → False) → (n8 = n7))))))))) → (∃ n6 : Nat, ((n5 * n6) = n3)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n4)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4))))) → (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ n5))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (Nat.succ n5))) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ n5)))))) → (n7 = (n6 * (Nat.succ n5)))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ n5))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (Nat.succ n5))) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ n5)))))) → False) → (n7 = n6))))))))) → (((∃ n5 : Nat, ((n4 * n5) = n3)) → (∃ n5 : Nat, ((n4 + n5) = n2))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n2)) → (∃ n5 : Nat, ((n4 * n5) = n3))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)))) → (((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ n0))) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (Nat.succ n0))) → (((n3 = (Nat.succ 0)) → False) → (n3 = (Nat.succ n0)))))) → (n2 = (n1 * (Nat.succ n0)))) ∧ ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ n0))) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (Nat.succ n0))) → (((n3 = (Nat.succ 0)) → False) → (n3 = (Nat.succ n0)))))) → False) → (n2 = n1))) → (n2 = n1))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → ((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → (((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, ((n2 + n3) = n0))) ∧ ((∃ n3 : Nat, ((n2 + n3) = n0)) → (∃ n3 : Nat, ((n2 * n3) = n1)))))) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + n6)))) → ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = (Nat.succ n4))) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4)))))) → (n6 = (n5 * (Nat.succ n4)))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = (Nat.succ n4))) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4)))))) → False) → (n6 = n5))))))))) → (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n4)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4))))) → ((∃ n5 : Nat, (((n4 * n4) * n5) = n3)) → False)))))))))) ∧ ((∀ n0 : Nat, (((∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → False))) → (∀ n1 : Nat, ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → (n1 = (Nat.succ 0))))) ∧ ((∀ n1 : Nat, ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → (n1 = (Nat.succ 0)))) → (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → False)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 + n3) = n0)) → (∃ n3 : Nat, ((n2 * n3) = n1))))) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → ((∃ n3 : Nat, ((n2 + n3) = n0)) → ((∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, (((n3 * n3) * n4) = n2)) → False))) → (∃ n3 : Nat, ((n2 * n3) = n1)))))))))))) ∧ (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ 0) * n1))) + n8)))) → (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + n11)))) → ((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ (n7 + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (Nat.succ (n7 + n9)))) → (((n12 = (Nat.succ 0)) → False) → (n12 = (Nat.succ (n7 + n9))))))) → (n11 = (n10 * (Nat.succ (n7 + n9))))) ∧ ((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ (n7 + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (Nat.succ (n7 + n9)))) → (((n12 = (Nat.succ 0)) → False) → (n12 = (Nat.succ (n7 + n9))))))) → False) → (n11 = n10))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n11)))) → ((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ (n7 + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (Nat.succ (n7 + n9)))) → (((n12 = (Nat.succ 0)) → False) → (n12 = (Nat.succ (n7 + n9))))))) → (n11 = (n10 * (Nat.succ (n7 + n9))))) ∧ ((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ (n7 + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (Nat.succ (n7 + n9)))) → (((n12 = (Nat.succ 0)) → False) → (n12 = (Nat.succ (n7 + n9))))))) → False) → (n11 = n10))))))))) → (n5 = (n8 * n6)))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, ((n1 + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n6)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n6)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6))))) → ((∃ n7 : Nat, (((n6 * n6) * n7) = n2)) → False))) → (((n3 * n4) = n2) → ((∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n6)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n6)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6))))) → (((∃ n7 : Nat, ((n6 * n7) = n2)) → (∃ n7 : Nat, ((n6 + n7) = (n0 + n1)))) ∧ ((∃ n7 : Nat, ((n6 + n7) = (n0 + n1))) → (∃ n7 : Nat, ((n6 * n7) = n2)))))) → ((∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n6)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n6)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6))))) → (((∃ n7 : Nat, ((n6 * n7) = n3)) → (∃ n7 : Nat, ((n6 + n7) = n0))) ∧ ((∃ n7 : Nat, ((n6 + n7) = n0)) → (∃ n7 : Nat, ((n6 * n7) = n3)))))) → ((((∃ n6 : Nat, (((Nat.succ (n0 + n1)) + n6) = n0)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n0 + n6) = (n0 + n1))) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n0 + n6) = (n0 + n1)) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (n0 + n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (n0 + n1)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (n0 + n1)) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) → (∃ n6 : Nat, ((n2 * n6) = (n3 * n5)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, ((n1 + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n6)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n6)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6))))) → ((∃ n7 : Nat, (((n6 * n6) * n7) = n2)) → False))) → (((n3 * n4) = n2) → ((∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n6)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n6)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6))))) → (((∃ n7 : Nat, ((n6 * n7) = n2)) → (∃ n7 : Nat, ((n6 + n7) = (n0 + n1)))) ∧ ((∃ n7 : Nat, ((n6 + n7) = (n0 + n1))) → (∃ n7 : Nat, ((n6 * n7) = n2)))))) → ((∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n6)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n6)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6))))) → (((∃ n7 : Nat, ((n6 * n7) = n3)) → (∃ n7 : Nat, ((n6 + n7) = n0))) ∧ ((∃ n7 : Nat, ((n6 + n7) = n0)) → (∃ n7 : Nat, ((n6 * n7) = n3)))))) → ((((∃ n6 : Nat, (((Nat.succ (n0 + n1)) + n6) = n0)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n0 + n6) = (n0 + n1))) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n0 + n6) = (n0 + n1)) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (n0 + n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (n0 + n1)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (n0 + n1)) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) → (∃ n6 : Nat, ((n2 + n6) = (n3 * n5)))))))))))))))))))) :=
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
