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
= 3 87
imp 102 10
all 103
imp 104 10
+ 93 0
= 92 106
imp 107 10
all 108
imp 109 10
imp 110 10
imp 105 111
imp 112 10
= 85 83
imp 114 10
all 115
imp 116 10
* 6 2
= 118 83
imp 119 10
all 120
imp 121 10
= 2 83
imp 123 10
imp 124 123
imp 122 125
all 126
imp 127 10
imp 117 128
imp 129 10
* 14 83
= 6 131
imp 130 132
imp 130 10
= 6 14
imp 134 135
imp 136 10
imp 133 137
imp 138 10
= 85 84
imp 140 10
all 141
imp 142 10
= 118 84
imp 144 10
all 145
imp 146 10
= 2 84
imp 124 148
imp 147 149
all 150
imp 151 10
imp 143 152
imp 153 10
* 6 84
= 2 155
imp 154 156
imp 154 10
= 2 6
imp 158 159
imp 160 10
imp 157 161
imp 162 10
= 14 83
= 6 83
imp 148 10
imp 165 166
imp 167 10
imp 168 10
imp 164 169
imp 170 10
imp 163 171
imp 139 172
imp 113 173
imp 101 174
all 175
all 176
all 177
all 178
all 179
imp 180 10
imp 81 181
imp 182 10"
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
* 0 0
+ 717 1
= 718 0
imp 719 89
all 720
imp 721 89
* 51 51
= 216 723
imp 724 89
all 725
imp 726 89
imp 727 89
imp 722 728
imp 729 89
imp 186 89
imp 731 204
all 732
all 733
s 339
+ 735 1
* 6 6
= 736 737
imp 738 89
all 739
imp 740 89
all 741
+ 339 1
= 743 339
imp 744 89
all 745
imp 746 89
imp 741 89
imp 747 748
imp 749 89
all 750
= 743 17
imp 752 89
all 753
imp 754 89
= 169 737
imp 756 89
all 757
imp 758 89
imp 759 89
imp 755 760
imp 761 89
= 743 283
imp 763 89
all 764
imp 765 89
s 283
+ 767 1
= 768 737
imp 769 89
all 770
imp 771 89
imp 772 89
imp 766 773
imp 774 89
imp 775 89
all 776
imp 777 89
imp 762 778
all 779
all 780
imp 762 89
all 782
imp 783 89
all 784
= 70 5
imp 786 89
all 787
imp 788 89
= 5 51
imp 790 89
s 51
+ 792 1
= 793 5
imp 794 89
all 795
imp 796 89
= 1 51
imp 798 89
= 1 5
imp 799 800
imp 268 801
all 802
imp 803 89
imp 797 804
imp 805 89
imp 806 89
imp 187 807
imp 791 808
imp 789 809
all 810
all 811
= 793 17
imp 813 89
all 814
imp 815 89
imp 186 807
imp 816 817
imp 789 818
all 819
all 820
= 562 112
imp 822 89
all 823
imp 824 89
s 146
+ 826 1
= 827 148
imp 828 89
all 829
imp 830 89
imp 108 831
imp 225 832
imp 825 833
all 834
all 835
all 836
all 837
= 7 339
imp 839 89
all 840
imp 841 89
imp 797 842
all 843
imp 762 379
imp 816 845
all 846
all 847
all 845
imp 797 849
all 850
imp 800 89
imp 852 89
imp 799 853
imp 854 89
imp 855 89
imp 268 856
imp 857 89
imp 858 89
all 859
imp 860 89
imp 807 861
imp 797 862
all 863
= 48 5
imp 865 89
all 866
imp 867 89
imp 868 191
all 869
= 5 0
imp 871 89
imp 192 872
imp 789 873
all 874
all 875
imp 192 108
imp 789 877
all 878
all 879
imp 379 89
imp 797 881
imp 882 89
imp 883 89
imp 268 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 807 889
imp 797 890
all 891
* 17 17
+ 893 1
= 894 112
imp 895 89
all 896
imp 897 89
= 743 112
imp 899 89
all 900
imp 901 89
= 665 737
imp 903 89
all 904
imp 905 89
imp 906 89
imp 902 907
imp 908 89
imp 909 108
imp 898 910
all 911
all 912
all 913
all 910
imp 268 89
imp 915 916
imp 797 917
all 918
imp 919 89
imp 797 920
imp 921 89
imp 806 922
imp 922 806
imp 924 89
imp 923 925
imp 926 89
all 927
imp 416 89
imp 204 929
imp 797 930
all 931
= 1 17
imp 799 933
imp 416 934
all 935
imp 936 89
imp 816 937
imp 938 89
imp 932 939
imp 759 940
imp 816 941
all 942
all 943
= 793 792
imp 945 89
all 946
imp 947 89
= 59 792
imp 949 89
all 950
imp 951 89
= 1 792
imp 799 953
imp 952 954
all 955
imp 956 89
imp 948 957
imp 958 89
* 51 127
s 960
= 793 961
imp 962 89
all 963
imp 964 89
* 1 961
+ 966 51
= 364 967
imp 968 89
all 969
imp 970 89
imp 971 89
imp 965 972
imp 973 89
= 665 961
imp 975 89
all 976
imp 977 89
+ 966 112
= 364 979
imp 980 89
all 981
imp 982 89
imp 983 89
imp 978 984
imp 985 89
= 793 51
imp 987 89
all 988
imp 989 89
= 59 51
imp 991 89
all 992
imp 993 89
imp 799 798
imp 994 995
all 996
imp 997 89
imp 990 998
imp 999 89
* 17 51
= 5 1001
imp 1000 1002
imp 1000 89
= 5 17
imp 1004 1005
imp 1006 89
imp 1003 1007
imp 1008 89
* 5 792
= 1 1010
imp 959 1011
imp 959 89
imp 1013 800
imp 1014 89
imp 1012 1015
imp 1016 89
= 17 51
imp 953 89
imp 790 1019
imp 1020 89
imp 1021 89
imp 1018 1022
imp 1023 89
imp 1017 1024
imp 1009 1025
imp 986 1026
imp 974 1027
all 1028
all 1029
all 1030
all 1031
all 1032
hyp
mp 716 1034 1034
mp 1033 1035 1034
intro 1036
intro 1037
* 51 364
s 1039
= 562 1040
imp 1041 89
all 1042
imp 1043 89
* 1 1040
+ 1045 127
= 512 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1044 1051
imp 1052 89
= 7 1040
imp 1054 89
all 1055
imp 1056 89
+ 1045 5
= 512 1058
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 1057 1063
imp 1064 89
= 112 1
imp 1065 1066
imp 1053 1067
* 51 512
s 1069
= 169 1070
imp 1071 89
all 1072
imp 1073 89
* 1 1070
+ 1075 17
= 519 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
imp 1074 1081
imp 1082 89
= 7 1070
imp 1084 89
all 1085
imp 1086 89
+ 1075 5
= 519 1088
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
imp 1087 1093
imp 1094 89
imp 1095 104
imp 1083 1096
all 1097
* 283 519
s 1099
= 169 1100
imp 1101 89
all 1102
imp 1103 89
* 1 1100
+ 1105 17
= 690 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
imp 1104 1111
imp 1112 89
= 7 1100
imp 1114 89
all 1115
imp 1116 89
+ 1105 5
= 690 1118
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
imp 1117 1123
imp 1124 89
imp 1125 104
imp 1113 1126
all 1127
all 1128
v n9
= 1130 462
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
imp 460 1135
imp 1136 89
= 1130 617
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 616 1142
imp 1143 89
imp 1144 104
imp 1137 1145
all 1146
all 1147
all 1148
spec 630 127 1034
spec 1149 112 1150
spec 1129 0 1151
spec 1098 17 1152
spec 1068 51 1153
mp 986 1154 1034
mp 974 1155 1034
mp 1018 1034 1156
= 17 1
mp 1006 1034 1034
intro 1159
intro 1160
mp 1008 1034 1161
intro 1162
dne 1163
spec 181 51 1034
mp 990 1034 1034
intro 1166
intro 1167
mp 999 1034 1168
intro 1169
dne 1170
mp 990 1165 1171
intro 1172
mp 1004 1164 1173
subst 1158 17 51 1156 1174
mp 790 1034 1175
* 17 792
= 1177 1
* 51 792
= 1179 1
+ 51 51
= 1 1181
= 1181 1
+ 51 0
s 1184
= 1185 193
add0 51
law 1187
refl 1185
law 1189
subst 1186 1184 51 1188 1190
addS 51 0
law 1192
subst 1183 1185 792 1191 1193
refl 1181
law 1195
subst 1182 1181 792 1194 1196
refl 792
law 1198
subst 953 792 1181 1197 1199
* 51 1181
= 1201 1
+ 723 723
= 1203 1
+ 51 723
= 1205 216
spec 56 51 1034
refl 1205
law 1208
subst 1206 723 51 1207 1209
+ 1 723
= 1203 1211
refl 1203
law 1213
subst 1212 723 51 1207 1214
subst 1204 1205 1181 1210 1215
* 51 216
+ 723 55
= 1217 1218
* 51 8
* 51 5
+ 1221 55
= 1220 1222
all 1223
spec 74 51 1034
spec 1224 51 1225
spec 1219 51 1226
subst 1202 1203 1181 1216 1227
= 1179 55
refl 1179
law 1230
subst 1229 792 1181 1197 1231
subst 1180 1201 1181 1228 1232
subst 1180 1181 792 1200 1233
* 1 792
= 1177 1235
refl 1010
law 1237
subst 1236 5 51 1175 1238
subst 1178 1179 792 1234 1239
mp 1012 1034 1034
intro 1241
intro 1242
mp 1016 1034 1243
intro 1244
dne 1245
mp 959 1246 1034
subst 104 1010 792 1240 1247
mp 953 1176 1248
intro 1249
mp 1021 1157 1250
intro 1251
intro 1252
intro 1253
intro 1254
intro 1255
gen 1256
gen 1257
gen 1258
gen 1259
gen 1260
mp 1033 1038 1261
intro 1262
= 8 51
imp 1264 89
all 1265
imp 1266 89
imp 952 89
imp 1267 1268
imp 797 1269
all 1270
s 792
+ 1272 1
* 792 792
= 1273 1274
imp 1275 89
all 1276
imp 1277 89
= 1273 737
imp 1279 89
all 1280
imp 1281 89
imp 204 1268
imp 797 1283
all 1284
imp 1285 959
imp 1282 1286
imp 948 1287
spec 943 792 1034
spec 1288 51 1289
+ 792 0
= 1291 792
spec 946 0 1034
= 1291 1
+ 1181 0
add0 1181
law 1296
+ 1 0
= 1291 1298
refl 1291
law 1300
subst 1299 792 1181 1197 1301
subst 1294 1295 1181 1297 1302
subst 1294 1181 792 1200 1303
mp 1292 1293 1304
intro 1305
mp 948 1290 1306
+ 1272 51
= 1308 1274
spec 1276 51 1034
= 1308 1
+ 51 1181
+ 51 1312
= 1 1274
= 1274 1
* 1181 1181
= 1316 1
+ 1181 1181
+ 1181 1
+ 51 216
= 1319 1320
+ 51 5
+ 1322 1
+ 51 8
= 1323 1324
all 1325
spec 23 51 1034
spec 1326 51 1327
spec 1321 1181 1328
+ 1201 1201
= 1330 1
+ 1181 1201
= 1332 1319
refl 1332
law 1334
subst 1333 1201 1181 1228 1335
+ 1 1201
= 1330 1337
refl 1330
law 1339
subst 1338 1201 1181 1228 1340
subst 1331 1332 1318 1336 1341
* 1181 1
+ 55 55
= 1343 1344
* 1322 1
+ 55 59
= 1346 1347
all 1348
spec 80 51 1034
spec 1349 51 1350
spec 1345 1181 1351
subst 1317 1330 1318 1342 1352
subst 1317 1318 1313 1329 1353
* 1181 792
= 1355 1343
refl 1355
law 1357
subst 1356 792 1181 1197 1358
= 1274 1235
refl 1274
law 1361
subst 1360 792 1181 1197 1362
subst 1315 1355 1316 1359 1363
subst 1315 1316 1313 1354 1364
subst 1314 1274 1313 1365 1362
+ 1312 51
= 1367 1
+ 1181 51
+ 51 1369
= 1370 216
spec 1321 51 1328
refl 1370
law 1373
subst 1371 1369 1312 1372 1374
+ 1312 1
+ 51 1319
= 1376 1377
spec 1326 1181 1327
spec 1378 51 1379
subst 1368 1370 1313 1375 1380
+ 1 51
= 1308 1382
= 1272 1
s 1181
= 1 1369
= 1369 1
s 1295
= 1388 193
refl 1388
law 1390
subst 1389 1295 1181 1297 1391
addS 1181 0
law 1393
subst 1387 1388 1385 1392 1394
refl 1369
law 1396
subst 1386 1369 1385 1395 1397
= 1272 193
refl 1272
law 1400
subst 1399 792 1181 1197 1401
subst 1384 1385 1369 1398 1402
subst 1384 1369 1312 1372 1403
refl 1308
law 1405
subst 1383 1272 1312 1404 1406
subst 1311 1367 1313 1381 1407
subst 1311 1313 1274 1366 1408
mp 1309 1310 1409
intro 1410
mp 1278 1307 1411
imp 108 797
imp 816 1413
all 1414
spec 125 792 1034
spec 1415 1 1416
spec 1414 51 1417
mp 797 1418 1034
mp 1267 1419 1034
mp 990 1165 1420
intro 1421
intro 1422
intro 1423
gen 1424
mp 1271 1412 1425
mp 959 1263 1426
intro 1427
= 743 127
imp 1429 89
all 1430
imp 1431 89
= 562 737
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 1432 1437
imp 1438 89
imp 1439 108
all 1440
imp 1441 929
imp 797 1442
all 1443
imp 1444 89
imp 816 1445
imp 1446 89
imp 939 1447
imp 1447 939
imp 1449 89
imp 1448 1450
spec 927 5 1034
mp 1449 1034 1034
intro 1453
intro 1454
mp 1451 1452 1455
intro 1456
dne 1457
mp 816 1034 1034
imp 497 89
imp 264 1460
imp 797 1461
spec 1462 1 1034
mp 797 1463 1034
= 665 5
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
imp 1469 264
spec 733 5 1034
spec 1470 1 1471
imp 1439 89
all 1473
spec 784 17 1034
= 562 127
imp 1476 89
all 1477
imp 1478 89
spec 181 112 1034
* 283 283
+ 1481 1
= 1482 127
imp 1483 89
all 1484
imp 1485 89
= 562 1481
imp 1487 89
all 1488
imp 1489 89
+ 563 1
* 561 561
= 1491 1492
imp 1493 89
all 1494
imp 1495 89
+ 1492 1
= 1497 5
imp 1498 89
all 1499
imp 1500 89
= 1491 5
imp 1502 89
all 1503
imp 1504 89
imp 1501 1505
imp 1496 1506
s 512
+ 1508 1
= 1509 17
imp 1510 89
all 1511
imp 1512 89
= 1509 5
imp 1514 89
all 1515
imp 1516 89
imp 108 1517
imp 1513 1518
all 1519
* 168 168
spec 125 283 1034
spec 1520 1521 1522
spec 1507 112 1523
mp 1490 1524 1034
= 1482 339
imp 1526 89
all 1527
imp 1528 89
= 1497 893
imp 1530 89
all 1531
imp 1532 89
= 894 5
imp 1534 89
all 1535
imp 1536 89
imp 1537 1501
imp 1533 1538
* 563 563
+ 1540 1
= 1541 17
imp 1542 89
all 1543
imp 1544 89
= 1541 5
imp 1546 89
all 1547
imp 1548 89
imp 108 1549
imp 1545 1550
all 1551
* 1 1
spec 125 1521 1034
spec 1552 1553 1554
spec 1539 112 1555
= 562 17
imp 1557 89
all 1558
imp 1559 89
= 562 5
imp 1561 89
all 1562
imp 1563 89
= 1497 69
imp 1565 89
all 1566
imp 1567 89
imp 1564 1568
imp 1560 1569
= 1491 112
imp 1571 89
all 1572
imp 1573 89
* 563 17
+ 1575 1
= 1576 148
imp 1577 89
all 1578
imp 1579 89
imp 108 1580
imp 1574 1581
all 1582
= 1509 112
imp 1584 89
all 1585
imp 1586 89
* 1508 17
+ 1588 1
= 1589 148
imp 1590 89
all 1591
imp 1592 89
imp 108 1593
imp 1587 1594
all 1595
all 1596
spec 157 168 1034
spec 1597 1 1598
spec 1583 168 1599
spec 1570 1 1600
= 665 17
imp 1602 89
all 1603
imp 1604 89
imp 121 1564
imp 825 1606
= 1491 17
imp 1608 89
all 1609
imp 1610 89
imp 108 1505
imp 1611 1612
all 1613
spec 125 168 1034
spec 1614 5 1615
spec 1607 1 1616
mp 1605 1617 1034
= 743 364
imp 1619 89
all 1620
imp 1621 89
= 1491 737
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 1622 1627
imp 1628 89
imp 1629 121
spec 1630 1 1034
mp 1439 1631 1034
mp 108 1618 1632
mp 1468 1601 1633
mp 1468 1634 1633
mp 1529 1556 1635
mp 1432 1034 1034
intro 1637
intro 1638
mp 1438 1034 1639
intro 1640
dne 1641
mp 1432 1636 1642
mp 1486 1525 1643
mp 1479 1480 1644
mp 89 1034 1645
intro 1646
gen 1647
mp 1474 1475 1648
intro 1649
dne 1650
intro 1651
mp 731 1472 1652
mp 204 1464 1653
mp 416 1654 1034
intro 1655
intro 1656
intro 1657
gen 1658
mp 1444 1459 1659
intro 1660
mp 1447 1458 1661
intro 1662
intro 1663
intro 1664
gen 1665
gen 1666
mp 944 1428 1667
intro 1668
mp 797 1034 1034
intro 1670
intro 1671
mp 805 1034 1672
intro 1673
dne 1674
mp 797 1034 1675
imp 909 89
all 1677
spec 784 5 1034
= 793 112
imp 1680 89
all 1681
imp 1682 89
= 1 112
imp 799 1684
imp 497 1685
all 1686
imp 1687 89
imp 1683 1688
imp 1689 89
= 169 112
imp 1691 89
all 1692
imp 1693 89
= 70 112
imp 1695 89
all 1696
imp 1697 89
= 238 5
imp 1699 89
all 1700
imp 1701 89
imp 1468 807
imp 1683 1703
imp 1702 1704
spec 820 5 1034
spec 1705 17 1706
mp 1698 1707 1034
mp 816 1708 1034
= 665 168
imp 1710 89
all 1711
imp 1712 89
imp 186 1468
imp 1713 1714
imp 108 1564
imp 1560 1716
all 1717
spec 125 6 1034
spec 1718 193 1719
spec 1715 17 1720
= 665 6
imp 1722 89
all 1723
imp 1724 89
imp 121 1725
spec 175 5 1034
spec 1726 1 1727
imp 1439 121
spec 1729 1 1034
mp 909 1730 1034
mp 108 1728 1731
mp 173 1721 1732
= 7 127
imp 1734 89
all 1735
imp 1736 89
imp 1439 1737
spec 850 17 1034
mp 1683 1034 1034
intro 1740
intro 1741
mp 1689 1034 1742
intro 1743
dne 1744
mp 1683 1739 1745
spec 1738 1 1746
mp 909 1747 1034
mp 423 1733 1748
mp 1694 1709 1749
mp 1690 1750 1034
mp 89 1034 1751
intro 1752
gen 1753
mp 1678 1679 1754
intro 1755
dne 1756
intro 1757
intro 1758
intro 1759
gen 1760
mp 919 1676 1761
intro 1762
intro 1763
mp 923 1034 1764
spec 891 1 1034
mp 797 1766 1034
mp 807 1767 1034
imp 1629 108
all 1769
imp 1770 1460
imp 797 1771
spec 1772 1 1034
= 51 1
imp 1774 89
imp 1775 797
imp 229 1776
spec 210 51 1034
spec 1777 1 1778
= 0 1
imp 1780 89
imp 1781 229
imp 97 1782
spec 210 0 1034
spec 1783 1 1784
spec 97 1 1034
mp 97 1785 1786
= 17 0
imp 1788 89
spec 875 1 1034
spec 874 17 1790
= 64 17
spec 414 5 1034
* 5 17
= 1794 1
= 1 69
* 1 17
= 70 1797
spec 66 5 1034
spec 1798 1 1799
refl 59
law 1801
subst 1796 59 64 1800 1802
subst 1795 59 17 1034 1803
mp 1792 1793 1804
intro 1805
mp 416 1791 1806
= 0 17
imp 229 1781
spec 189 0 1034
spec 1809 17 1810
= 216 792
imp 1812 89
all 1813
imp 1814 89
imp 797 229
imp 1815 1816
imp 108 229
imp 225 1818
all 1819
spec 125 51 1034
spec 1820 792 1821
spec 1817 17 1822
spec 102 51 1034
mp 1815 1823 1824
mp 1683 1825 1034
mp 493 1811 1826
refl 17
law 1828
subst 1684 17 0 1034 1829
mp 1808 1827 1830
intro 1831
mp 1789 1807 1832
refl 0
law 1834
subst 191 0 1 1034 1835
mp 191 1833 1836
intro 1837
mp 1781 1787 1838
mp 229 1779 1839
imp 1158 89
imp 1468 1841
spec 189 5 1034
spec 1842 17 1843
mp 1694 1844 1034
= 70 17
refl 1
law 1847
subst 800 1 51 1034 1848
spec 53 5 1034
subst 1846 51 1 1849 1850
subst 1796 59 5 1851 1802
subst 1158 59 17 1034 1852
mp 1005 1845 1853
intro 1854
refl 51
law 1856
subst 798 51 1 1034 1857
mp 798 1855 1858
intro 1859
mp 1775 1840 1860
mp 797 1773 1861
= 894 127
imp 1863 89
all 1864
imp 1865 89
* 112 112
+ 1867 1
= 1868 364
imp 1869 89
all 1870
imp 1871 89
imp 1872 1630
= 894 512
imp 1874 89
all 1875
imp 1876 89
= 743 512
imp 1878 89
all 1879
imp 1880 89
= 1509 737
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
imp 1881 1886
imp 1887 89
imp 1888 108
imp 1877 1889
all 1890
spec 913 112 1034
spec 1891 5 1892
spec 1873 1 1893
+ 348 1
= 1895 127
imp 1896 89
all 1897
imp 1898 89
= 894 348
imp 1900 89
all 1901
imp 1902 89
* 127 112
= 1868 1904
imp 1905 89
all 1906
imp 1907 89
+ 1904 1
= 1909 5
imp 1910 89
all 1911
imp 1912 89
= 1868 5
imp 1914 89
all 1915
imp 1916 89
imp 1913 1917
imp 1908 1918
* 127 127
+ 1920 1
= 1921 17
imp 1922 89
all 1923
imp 1924 89
= 1921 5
imp 1926 89
all 1927
imp 1928 89
imp 108 1929
imp 1925 1930
all 1931
spec 125 339 1034
spec 1932 69 1933
spec 1919 112 1934
= 25 17
imp 1936 89
all 1937
imp 1938 89
= 113 127
imp 1940 89
all 1941
imp 1942 89
* 127 5
= 1868 1944
imp 1945 89
all 1946
imp 1947 89
imp 121 1948
imp 1943 1949
= 128 364
imp 1951 89
all 1952
imp 1953 89
* 364 5
= 147 1955
imp 1956 89
all 1957
imp 1958 89
imp 108 1959
imp 1954 1960
all 1961
+ 364 1
= 1963 112
imp 1964 89
all 1965
imp 1966 89
* 364 17
+ 1968 1
= 1969 148
imp 1970 89
all 1971
imp 1972 89
imp 108 1973
imp 1967 1974
all 1975
all 1976
spec 157 5 1034
spec 1977 17 1978
spec 1962 5 1979
spec 1950 5 1980
imp 117 89
imp 635 89
imp 1983 363
spec 206 17 1034
spec 1984 5 1985
mp 1982 1986 1034
mp 375 1981 1987
spec 92 5 1034
mp 1939 1988 1989
mp 1903 1935 1990
= 69 112
= 348 1
imp 1993 1913
spec 110 69 1034
spec 1994 112 1995
mp 1992 1996 1034
mp 1899 1991 1997
mp 1866 1894 1998
mp 1439 1999 1034
intro 2000
gen 2001
mp 1441 1862 2002
mp 416 2003 1806
mp 89 1034 2004
intro 2005
all 1729
spec 1772 5 1034
mp 816 2008 1034
= 1868 127
imp 2010 89
all 2011
imp 2012 89
= 1921 364
imp 2014 89
all 2015
imp 2016 89
imp 1629 635
imp 2017 2018
spec 1891 17 1892
spec 2019 1 2020
= 1868 348
imp 2022 89
all 2023
imp 2024 89
= 1921 1904
imp 2026 89
all 2027
imp 2028 89
imp 1913 1929
imp 2029 2030
* 364 364
+ 2032 1
= 2033 17
imp 2034 89
all 2035
imp 2036 89
= 2033 5
imp 2038 89
all 2039
imp 2040 89
imp 108 2041
imp 2037 2042
all 2043
spec 125 893 1034
spec 2044 69 2045
spec 2031 112 2046
= 113 112
imp 2048 89
all 2049
imp 2050 89
= 128 127
imp 2052 89
all 2053
imp 2054 89
= 1921 1944
imp 2056 89
all 2057
imp 2058 89
imp 635 2059
imp 2055 2060
= 1963 364
imp 2062 89
all 2063
imp 2064 89
= 1969 1955
imp 2066 89
all 2067
imp 2068 89
imp 108 2069
imp 2065 2070
all 2071
+ 512 1
= 2073 112
imp 2074 89
all 2075
imp 2076 89
* 512 17
+ 2078 1
= 2079 148
imp 2080 89
all 2081
imp 2082 89
imp 108 2083
imp 2077 2084
all 2085
all 2086
spec 157 17 1034
spec 2087 17 2088
spec 2072 17 2089
spec 2061 5 2090
spec 92 17 1034
mp 2051 2091 2092
mp 117 2093 1034
mp 2025 2047 2094
mp 1899 2095 1997
mp 2013 2021 2096
mp 1439 2097 1034
intro 2098
gen 2099
mp 2007 2009 2100
mp 1698 2101 1034
mp 89 1034 2102
intro 2103
mp 200 2006 2104
intro 2105
dne 2106
mp 89 1034 2107
intro 2108
gen 2109
mp 267 1034 2110
intro 2111
dne 2112
intro 2113
mp 379 1034 1034
intro 2115
intro 2116
mp 882 1034 2117
intro 2118
dne 2119
mp 379 2114 2120
intro 2121
mp 882 1034 1672
intro 2123
dne 2124
mp 797 2122 2125
intro 2126
mp 883 1034 1034
intro 2128
intro 2129
mp 885 1034 2130
intro 2131
dne 2132
mp 883 2127 2133
intro 2134
mp 268 1034 1034
intro 2136
intro 2137
mp 885 1034 2138
intro 2139
dne 2140
mp 268 2135 2141
intro 2142
mp 886 2143 1034
mp 89 1034 2144
intro 2145
gen 2146
mp 888 1768 2147
intro 2148
dne 2149
intro 2150
dne 2151
intro 2152
mp 919 1034 1034
intro 2154
intro 2155
mp 921 1034 2156
intro 2157
dne 2158
mp 919 2153 2159
intro 2160
mp 921 1034 1672
intro 2162
dne 2163
mp 797 2161 2164
intro 2165
mp 922 2166 1034
intro 2167
mp 924 1765 2168
intro 2169
gen 2170
mp 928 1669 2171
intro 2172
spec 733 1 1034
spec 732 5 2174
= 665 112
imp 2176 89
all 2177
imp 2178 89
spec 181 17 1034
+ 737 1
= 2181 112
imp 2182 89
all 2183
imp 2184 89
= 562 1521
imp 2186 89
all 2187
imp 2188 89
+ 1521 1
= 2190 5
imp 2191 89
all 2192
imp 2193 89
imp 2194 1564
imp 2189 2195
* 193 193
spec 1614 2197 1615
spec 2196 17 2198
mp 906 1034 1034
intro 2200
intro 2201
mp 908 1034 2202
intro 2203
dne 2204
mp 906 2199 2205
= 2181 893
imp 2207 89
all 2208
imp 2209 89
= 2190 1867
imp 2211 89
all 2212
imp 2213 89
imp 1917 2194
imp 2214 2215
= 1482 17
imp 2217 89
all 2218
imp 2219 89
= 1482 5
imp 2221 89
all 2222
imp 2223 89
imp 108 2224
imp 2220 2225
all 2226
spec 125 2197 1034
spec 2227 339 2228
spec 2216 17 2229
= 2190 148
imp 2231 89
all 2232
imp 2233 89
imp 186 2234
imp 1694 2235
= 665 127
imp 2237 89
all 2238
imp 2239 89
* 283 17
+ 2241 1
= 2242 1944
imp 2243 89
all 2244
imp 2245 89
imp 108 2246
imp 2240 2247
all 2248
* 561 17
+ 2250 1
= 2251 148
imp 2252 89
all 2253
imp 2254 89
imp 108 2255
imp 825 2256
all 2257
all 2258
spec 157 193 1034
spec 2259 5 2260
spec 2249 193 2261
spec 2236 5 2262
mp 379 2263 1034
mp 379 2264 1034
mp 2210 2230 2265
mp 898 2266 1034
mp 2185 2206 2267
mp 2179 2180 2268
intro 2269
mp 881 2175 2270
intro 2271
intro 2272
gen 2273
gen 2274
gen 2275
mp 914 2173 2276
intro 2277
spec 863 1 1034
mp 797 2279 1034
mp 807 2280 1034
imp 423 89
imp 797 2282
imp 2283 89
imp 2284 89
imp 416 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
spec 2288 1 1034
spec 874 5 1790
mp 268 2292 1034
= 0 5
spec 1809 5 1810
spec 1817 5 1822
mp 1815 2296 1824
mp 816 2297 1034
mp 225 2295 2298
refl 5
law 2300
subst 933 5 0 1034 2301
mp 2294 2299 2302
intro 2303
mp 872 2293 2304
mp 191 2305 1836
intro 2306
mp 1781 1787 2307
mp 229 1779 2308
mp 798 1034 1858
intro 2310
mp 1775 2309 2311
mp 797 1034 2312
spec 210 1 1034
spec 209 5 2314
spec 879 1 1034
spec 878 5 2316
mp 268 2317 1034
mp 872 2318 2304
mp 204 2315 2319
mp 852 2320 1034
mp 379 2313 2321
intro 2322
mp 883 2136 2323
intro 2324
mp 886 2291 2325
intro 2326
intro 2327
mp 852 1034 1034
intro 2329
intro 2330
mp 854 1034 2331
intro 2332
dne 2333
mp 852 2328 2334
intro 2335
mp 799 1034 1034
intro 2337
intro 2338
mp 854 1034 2339
intro 2340
dne 2341
mp 799 2336 2342
intro 2343
mp 855 1034 1034
intro 2345
intro 2346
mp 857 1034 2347
intro 2348
dne 2349
mp 855 2344 2350
intro 2351
mp 857 1034 2138
intro 2353
dne 2354
mp 268 2352 2355
intro 2356
mp 858 2357 1034
mp 2290 1034 2358
intro 2359
gen 2360
mp 860 2281 2361
intro 2362
dne 2363
intro 2364
intro 2365
gen 2366
mp 892 2278 2367
intro 2368
+ 148 1
= 2370 17
imp 2371 89
all 2372
imp 2373 89
= 113 148
imp 2375 89
all 2376
imp 2377 89
= 128 146
imp 2379 89
all 2380
imp 2381 89
= 147 5
imp 2383 89
all 2384
imp 2385 89
imp 2386 635
imp 2382 2387
= 1963 17
imp 2389 89
all 2390
imp 2391 89
= 1963 5
imp 2393 89
all 2394
imp 2395 89
imp 108 2396
imp 2392 2397
all 2398
spec 125 17 1034
spec 2399 70 2400
spec 2388 5 2401
= 128 1944
imp 2403 89
all 2404
imp 2405 89
imp 229 2406
spec 259 17 1034
spec 2407 1 2408
mp 191 1034 1836
intro 2410
mp 1781 1787 2411
mp 229 2409 2412
mp 2378 2402 2413
= 148 1
imp 2415 2386
spec 110 70 1034
spec 2416 5 2417
mp 786 2418 1034
mp 2374 2414 2419
intro 2420
* 17 0
mul0 17
law 2423
= 148 238
refl 70
law 2426
subst 2425 1 0 1034 2427
subst 2415 2422 0 2424 2428
= 1 148
subst 2430 70 5 1034 2427
subst 1158 70 0 2429 2431
mp 871 1034 2432
intro 2433
mp 192 2421 2434
mp 117 1034 2435
intro 2436
gen 2437
mp 788 1034 2438
intro 2439
dne 2440
intro 2441
intro 2442
gen 2443
gen 2444
mp 880 2369 2445
intro 2446
spec 869 1 1034
subst 268 5 0 1034 1034
mp 868 2448 2449
mp 191 1034 2450
intro 2451
intro 2452
intro 2453
gen 2454
gen 2455
mp 876 2447 2456
intro 2457
spec 49 1 1034
* 0 5
= 1 2460
refl 48
law 2462
subst 2461 48 5 1034 2463
subst 1158 48 0 2459 2464
mp 871 1034 2465
intro 2466
gen 2467
mp 867 1034 2468
intro 2469
dne 2470
intro 2471
gen 2472
mp 870 2458 2473
intro 2474
imp 933 89
imp 2476 89
imp 799 2477
imp 2478 89
imp 2479 89
imp 416 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
spec 2483 1 1034
mp 852 2337 1034
intro 2487
mp 855 2136 2488
intro 2489
mp 858 2486 2490
intro 2491
mp 2485 1034 2492
intro 2493
dne 2494
intro 2495
intro 2496
gen 2497
mp 803 1670 2498
intro 2499
mp 806 1034 2500
intro 2501
dne 2502
intro 2503
intro 2504
gen 2505
mp 864 2475 2506
intro 2507
imp 909 423
imp 1683 2509
spec 847 5 1034
spec 2510 1 2511
mp 816 2512 1034
mp 762 2513 1034
intro 2514
gen 2515
intro 2516
gen 2517
mp 851 2508 2518
intro 2519
imp 272 423
spec 559 5 1034
spec 2521 1 2522
= 169 17
imp 2524 89
all 2525
imp 2526 89
spec 181 5 1034
= 894 17
imp 2529 89
all 2530
imp 2531 89
= 169 893
imp 2533 89
all 2534
imp 2535 89
= 665 1867
imp 2537 89
all 2538
imp 2539 89
imp 1917 1468
imp 2540 2541
spec 1718 339 1719
spec 2542 5 2543
spec 843 5 1034
mp 816 2545 1034
mp 2536 2544 2546
= 894 339
imp 2548 89
all 2549
imp 2550 89
= 1868 893
imp 2552 89
all 2553
imp 2554 89
imp 1537 1917
imp 2555 2556
spec 1932 1553 1933
spec 2557 5 2558
= 1868 69
imp 2560 89
all 2561
imp 2562 89
imp 121 2563
imp 117 2564
spec 1977 1 1978
spec 155 5 2566
spec 2565 1 2567
mp 108 2568 1034
mp 108 2569 1034
mp 2551 2559 2570
mp 755 1034 1034
intro 2572
intro 2573
mp 761 1034 2574
intro 2575
dne 2576
mp 755 2571 2577
mp 2532 2547 2578
mp 2527 2528 2579
intro 2580
mp 200 2523 2581
intro 2582
intro 2583
gen 2584
gen 2585
mp 848 2520 2586
intro 2587
s 1221
+ 2589 1
= 2590 339
imp 2591 89
all 2592
imp 2593 89
= 7 2589
imp 2595 89
all 2596
imp 2597 89
* 51 17
s 2599
= 169 2600
imp 2601 89
all 2602
imp 2603 89
+ 2600 1
= 2605 5
imp 2606 89
all 2607
imp 2608 89
imp 2609 186
imp 2604 2610
imp 108 1468
imp 1605 2612
all 2613
s 55
spec 125 193 1034
spec 2614 2615 2616
spec 2611 1553 2617
= 193 2615
= 6 1
imp 2620 186
spec 110 193 1034
spec 2621 2615 2622
= 1 2589
= 2589 1
spec 15 1 1034
spec 14 51 2626
+ 5 51
= 1 2628
= 2628 1
s 1298
+ 5 0
s 2632
= 2633 193
add0 1
law 2635
refl 2631
law 2637
subst 2634 1298 1 2636 2638
addS 1 0
law 2640
subst 2630 2631 193 2639 2641
refl 1382
law 2643
subst 2629 1382 193 2642 2644
= 2589 193
spec 56 1 1034
refl 2615
law 2648
subst 2646 55 1 2647 2649
subst 2625 193 1382 2645 2650
subst 2625 1382 216 2627 2651
subst 2624 2615 216 2652 2649
subst 2620 1382 216 2627 2645
subst 2620 216 2615 2653 2654
mp 2619 2623 2655
mp 2598 2618 2656
= 2605 893
imp 2658 89
all 2659
imp 2660 89
imp 1537 2609
imp 2661 2662
* 51 112
s 2664
+ 2665 1
= 2666 17
imp 2667 89
all 2668
imp 2669 89
= 2666 5
imp 2671 89
all 2672
imp 2673 89
imp 108 2674
imp 2670 2675
all 2676
spec 125 2615 1034
spec 2677 1553 2678
spec 2663 1553 2679
= 2605 69
imp 2681 89
all 2682
imp 2683 89
imp 108 2684
imp 225 2685
imp 816 2686
= 2605 148
imp 2688 89
all 2689
imp 2690 89
imp 108 2691
imp 225 2692
imp 1683 2693
all 2694
all 2695
spec 837 51 1034
spec 2696 1 2697
spec 2695 1 2698
spec 2687 1 2699
mp 797 2700 1034
spec 1817 1 1822
mp 1815 2702 1824
mp 797 2703 1034
mp 229 2701 2704
spec 92 1 1034
mp 92 2705 2706
mp 2594 2680 2707
= 1553 1553
= 339 1
imp 2710 1537
spec 110 1553 1034
spec 2711 1553 2712
refl 1553
law 2714
mp 2709 2713 2715
mp 747 2708 2716
mp 2594 2657 2717
intro 2718
gen 2719
mp 844 2588 2720
intro 2721
= 827 2250
imp 2723 89
all 2724
imp 2725 89
* 364 112
s 2727
+ 2728 1
* 563 112
= 2729 2730
imp 2731 89
all 2732
imp 2733 89
+ 2730 1
= 2735 5
imp 2736 89
all 2737
imp 2738 89
= 2729 5
imp 2740 89
all 2741
imp 2742 89
imp 2739 2743
imp 2734 2744
* 512 127
s 2746
+ 2747 1
= 2748 17
imp 2749 89
all 2750
imp 2751 89
= 2748 5
imp 2753 89
all 2754
imp 2755 89
imp 108 2756
imp 2752 2757
all 2758
* 283 5
s 148
spec 125 2761 1034
spec 2759 2760 2762
spec 2745 70 2763
+ 146 51
+ 2765 1
= 2766 2250
imp 2767 89
all 2768
imp 2769 89
= 827 2765
imp 2771 89
all 2772
imp 2773 89
+ 2727 51
= 2729 2775
imp 2776 89
all 2777
imp 2778 89
+ 2775 1
= 2780 5
imp 2781 89
all 2782
imp 2783 89
imp 2784 2743
imp 2779 2785
+ 148 51
spec 2759 2787 2762
spec 2786 2760 2788
= 2761 2787
= 826 1
imp 2791 2743
spec 110 2761 1034
spec 2792 2787 2793
* 5 112
+ 51 2795
= 1 2765
= 2765 1
+ 2795 51
* 17 127
+ 2800 1
+ 1 2800
= 2801 2802
spec 15 2795 1034
spec 2803 51 2804
= 2765 1382
* 127 1
* 1 127
= 2807 2808
spec 66 112 1034
spec 2809 5 2810
refl 2787
law 2812
subst 2806 148 2795 2811 2813
subst 2798 2799 2796 2805 2814
subst 2797 2787 2796 2815 2813
s 2795
+ 2800 51
= 1 2818
= 2818 1
+ 2795 0
s 2821
+ 2800 0
s 2823
= 2824 193
add0 2795
law 2826
refl 2822
law 2828
subst 2825 2821 2795 2827 2829
addS 2795 0
law 2831
subst 2820 2822 2817 2830 2832
refl 2799
law 2834
subst 2819 2799 2817 2833 2835
= 826 193
refl 2761
law 2838
subst 2837 148 2795 2811 2839
subst 2791 2817 2799 2836 2840
subst 2791 2799 2796 2805 2841
subst 2791 2796 2787 2816 2842
mp 2790 2794 2843
mp 2774 2789 2844
+ 146 17
+ 2846 1
= 2847 2250
imp 2848 89
all 2849
imp 2850 89
= 2766 2846
imp 2852 89
all 2853
imp 2854 89
+ 2727 112
= 2780 2856
imp 2857 89
all 2858
imp 2859 89
+ 2856 1
= 2861 5
imp 2862 89
all 2863
imp 2864 89
imp 2865 2784
imp 2860 2866
+ 2746 51
+ 2868 1
= 2869 17
imp 2870 89
all 2871
imp 2872 89
= 2869 5
imp 2874 89
all 2875
imp 2876 89
imp 108 2877
imp 2873 2878
all 2879
+ 148 5
spec 125 2787 1034
spec 2880 2881 2882
spec 2867 2760 2883
= 147 146
imp 2885 89
all 2886
imp 2887 89
+ 2727 1
= 2889 2727
imp 2890 89
all 2891
imp 2892 89
+ 2727 5
= 2780 2894
imp 2895 89
all 2896
imp 2897 89
imp 229 2898
imp 2893 2899
+ 2746 1
= 2901 2746
imp 2902 89
all 2903
imp 2904 89
+ 2746 17
+ 2906 1
+ 2746 5
= 2907 2908
imp 2909 89
all 2910
imp 2911 89
imp 108 2912
imp 2905 2913
all 2914
* 519 364
+ 2916 1
= 2917 112
imp 2918 89
all 2919
imp 2920 89
+ 2916 17
+ 2922 1
= 2923 135
imp 2924 89
all 2925
imp 2926 89
imp 108 2927
imp 2921 2928
all 2929
all 2930
spec 144 148 1034
spec 2931 148 2932
spec 2915 51 2933
spec 2900 5 2934
spec 92 148 1034
mp 2888 2935 2936
mp 225 2937 1034
mp 2855 2884 2938
= 2881 2760
= 2846 1
imp 2941 2865
spec 110 2881 1034
spec 2942 2760 2943
+ 5 2795
= 1 2250
= 2250 1
+ 51 112
* 2948 5
+ 51 127
* 2950 17
= 2951 1
+ 1221 148
+ 2599 146
= 2954 1
+ 5 148
+ 17 146
= 2957 25
refl 2956
law 2959
subst 2958 148 2795 2811 2960
+ 1 146
= 2954 2962
spec 56 5 1034
refl 2953
law 2965
subst 2963 1221 5 2964 2966
subst 2955 2956 2945 2961 2967
* 2950 1
+ 55 2807
= 2969 2970
spec 1349 112 1350
spec 2971 5 2972
subst 2952 2953 2945 2968 2973
= 2250 1797
= 561 1
+ 112 51
+ 1 127
= 128 2978
spec 15 112 1034
spec 2979 51 2980
+ 127 51
= 1 2982
= 2982 1
+ 112 0
s 2985
+ 127 0
s 2987
= 2988 193
add0 112
law 2990
refl 2986
law 2992
subst 2989 2985 112 2991 2993
addS 112 0
law 2995
subst 2984 2986 283 2994 2996
refl 2977
law 2998
subst 2983 2977 283 2997 2999
subst 2976 2977 2948 2981 3000
refl 2760
law 3002
subst 2975 283 2948 3001 3003
subst 2947 2949 2945 2974 3004
subst 2946 2760 2945 3005 3003
+ 2795 5
spec 2803 5 2804
= 2846 42
refl 2881
law 3010
subst 3009 148 2795 2811 3011
subst 2941 3007 2945 3008 3012
subst 2941 2945 2760 3006 3013
mp 2940 2944 3014
mp 2851 2939 3015
mp 2770 2845 3016
mp 2726 2764 3017
= 1491 127
imp 3019 89
all 3020
imp 3021 89
= 2735 1944
imp 3023 89
all 3024
imp 3025 89
imp 121 3026
imp 3022 3027
= 1509 364
imp 3029 89
all 3030
imp 3031 89
= 1589 1955
imp 3033 89
all 3034
imp 3035 89
imp 108 3036
imp 3032 3037
all 3038
s 519
+ 3040 1
= 3041 112
imp 3042 89
all 3043
imp 3044 89
* 3040 17
+ 3046 1
= 3047 148
imp 3048 89
all 3049
imp 3050 89
imp 108 3051
imp 3045 3052
all 3053
all 3054
spec 157 283 1034
spec 3055 17 3056
spec 3039 5 3057
spec 3028 1 3058
mp 825 3059 1034
mp 108 3060 1034
mp 2255 3018 3061
intro 3062
intro 3063
intro 3064
gen 3065
gen 3066
gen 3067
gen 3068
mp 838 2722 3069
intro 3070
imp 1018 89
imp 1841 807
imp 3072 3073
imp 1702 3074
spec 811 5 1034
spec 3075 1 3076
mp 789 3077 1034
= 51 5
imp 797 1775
spec 189 51 1034
spec 3080 5 3081
mp 816 3082 1034
subst 933 5 51 1034 2301
mp 3079 3083 3084
intro 3085
mp 791 3078 3086
spec 1842 1 1843
mp 186 3088 1034
mp 187 3087 3089
intro 3090
intro 3091
intro 3092
gen 3093
gen 3094
mp 821 3071 3095
intro 3096
mp 803 1034 1034
intro 3098
intro 3099
mp 805 1034 3100
intro 3101
dne 3102
spec 802 5 3103
mp 789 3104 1034
mp 791 3105 1034
mp 104 1034 3106
intro 3107
intro 3108
intro 3109
intro 3110
gen 3111
gen 3112
mp 812 3097 3113
intro 3114
= 743 168
imp 3116 89
all 3117
imp 3118 89
s 168
+ 3120 1
= 3121 737
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
imp 3119 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 784 3131
all 3132
= 743 0
imp 3134 89
all 3135
imp 3136 89
= 216 737
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
imp 3137 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
ind 784
spec 3145 0 1034
mp 730 3149 1034
intro 3150
mp 3147 3148 3151
= 743 561
imp 3153 89
all 3154
imp 3155 89
s 561
+ 3157 1
= 3158 737
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
imp 3156 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 909 3168
spec 780 5 1034
spec 3169 1 3170
mp 762 3171 1034
mp 778 1034 3172
intro 3173
gen 3174
mp 783 1034 3175
intro 3176
dne 3177
intro 3178
gen 3179
mp 3133 3152 3180
mp 785 3115 3181
intro 3182
= 2181 168
imp 3184 89
all 3185
imp 3186 89
s 6
* 3188 3188
= 3121 3189
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
imp 3187 3194
imp 3195 89
spec 776 193 1034
* 3120 3120
= 7 3198
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
imp 2194 3203
imp 3204 89
= 8 1521
imp 3206 89
all 3207
imp 3208 89
= 737 1
imp 3209 3210
imp 2194 3211
spec 214 2197 1034
spec 3212 6 3213
= 768 5
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
= 8 283
imp 3220 89
all 3221
imp 3222 89
imp 3219 3223
spec 733 6 1034
spec 3224 2197 3225
mp 3126 3226 1034
mp 3187 3214 3227
mp 759 1034 1034
intro 3229
intro 3230
mp 761 1034 3231
intro 3232
dne 3233
mp 759 3228 3234
spec 750 193 1034
subst 3205 2197 6 3235 3236
mp 3196 3197 3237
intro 3238
mp 778 1034 3239
intro 3240
spec 776 1 1034
= 25 168
imp 3243 89
all 3244
imp 3245 89
imp 121 1537
imp 898 3247
= 1868 17
imp 3249 89
all 3250
imp 3251 89
imp 108 1917
imp 3252 3253
all 3254
spec 125 1553 1034
spec 3255 5 3256
spec 3248 6 3257
mp 755 3258 2577
spec 102 5 1034
mp 3246 3259 3260
mp 3119 1034 3261
mp 3125 3262 1034
intro 3263
mp 3128 3242 3264
intro 3265
mp 778 1034 3266
intro 3267
mp 3126 3241 3268
intro 3269
dne 3270
intro 3271
gen 3272
gen 3273
mp 781 3183 3274
intro 3275
spec 92 1553 1034
mp 747 1034 3277
spec 741 1 1034
mp 741 3278 3279
intro 3280
gen 3281
mp 751 3276 3282
intro 3283
s 1553
+ 1 1
+ 3285 3286
= 3287 2197
spec 739 3286 1034
+ 5 5
+ 735 3290
= 3291 1
+ 1 1553
+ 1 3293
+ 51 3294
= 1 737
* 216 216
* 1322 1322
= 3298 1
+ 216 3293
spec 1326 1 1327
spec 1325 3293 3301
* 1 216
+ 1217 3303
* 51 1322
* 5 1322
+ 3305 3306
= 3307 1
+ 216 3303
+ 1322 3306
= 3310 1323
= 3306 1
+ 52 1553
* 5 51
+ 3314 339
+ 1 339
= 3315 3316
spec 53 1 1034
refl 3313
law 3319
subst 3317 52 1 3318 3320
* 5 216
+ 3314 59
= 3322 3323
spec 74 1 1034
spec 73 51 3325
spec 3324 1 3326
subst 3312 3313 3293 3321 3327
refl 3309
law 3329
subst 3311 3303 3293 3328 3330
+ 1 3306
= 3307 3332
= 3305 1
+ 723 1221
= 3335 1
+ 51 55
+ 51 1221
= 3338 216
refl 3337
law 3340
subst 3339 55 1 2647 3341
+ 1 1221
= 3335 3343
refl 1218
law 3345
subst 3344 723 51 1207 3346
subst 3336 3337 216 3342 3347
spec 1219 1 1226
subst 3334 1218 216 3348 3349
refl 3304
law 3351
subst 3333 1217 216 3350 3352
subst 3308 3309 3300 3331 3353
spec 1349 1 1350
spec 1348 216 3355
subst 3299 3304 3300 3354 3356
subst 3299 3300 3295 3302 3357
* 216 193
* 1322 6
= 3360 1346
refl 3359
law 3362
subst 3361 193 216 2654 3363
* 1 6
= 737 3365
refl 2197
law 3367
subst 3366 193 216 2654 3368
subst 3210 3359 3297 3364 3369
subst 3210 3297 3295 3358 3370
subst 3296 2197 3295 3371 3368
+ 51 1553
+ 3373 3286
+ 51 339
+ 3375 3290
= 3376 1
+ 1553 3286
+ 51 3378
+ 339 3290
+ 51 3380
= 3381 216
= 3380 1
+ 1553 1
+ 1 3384
+ 339 5
+ 5 3386
= 3387 8
= 743 3316
spec 15 1553 1034
spec 3389 1 3390
refl 3385
law 3392
subst 3388 3384 3293 3391 3393
+ 339 8
+ 5 743
= 3395 3396
+ 893 8
+ 5 894
= 3398 3399
all 3400
spec 34 1553 1034
spec 3401 1 3402
spec 3397 1 3403
subst 3383 3385 3294 3394 3404
refl 3379
law 3406
subst 3382 3378 3294 3405 3407
+ 3375 1
+ 51 743
= 3409 3410
spec 1326 1553 1327
spec 3411 3286 3412
subst 3377 3379 3295 3408 3413
+ 1 3290
= 3291 3415
= 735 1
+ 1553 51
spec 3389 51 3390
+ 339 51
= 1 3420
= 3420 1
+ 1553 0
s 3423
+ 339 0
s 3425
= 3426 193
add0 1553
law 3428
refl 3424
law 3430
subst 3427 3423 1553 3429 3431
addS 1553 0
law 3433
subst 3422 3424 3285 3432 3434
refl 3418
law 3436
subst 3421 3418 3285 3435 3437
subst 3417 3418 3373 3419 3438
refl 3287
law 3440
subst 3416 3285 3373 3439 3441
subst 3292 3374 3295 3414 3442
subst 3292 3295 2197 3372 3443
mp 3288 3289 3444
intro 3445
gen 3446
mp 742 3284 3447
intro 3448
imp 204 89
spec 559 1 1034
spec 558 5 3451
mp 3450 3452 1034
mp 186 1034 3453
intro 3454
dne 3455
intro 3456
gen 3457
gen 3458
mp 734 3449 3459
intro 3460
+ 717 0
= 3462 0
spec 720 0 1034
= 3462 1
+ 0 0
add0 0
law 3467
= 3462 1298
mul0 0
law 3470
refl 3462
law 3472
subst 3469 717 0 3471 3473
subst 3465 3466 0 3468 3474
mp 3463 3464 3475
intro 3476
mp 722 1034 3477
= 1184 723
spec 725 0 1034
= 1184 1
= 1 723
refl 723
law 3483
subst 3482 723 51 1207 3484
subst 3481 51 723 3485 1188
mp 3479 3480 3486
intro 3487
mp 727 3478 3488
intro 3489
mp 730 3461 3490
intro 3491
imp 363 268
imp 229 3493
all 3494
+ 364 17
+ 3496 1
= 3497 5
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
imp 3495 3502
imp 3503 89
imp 3504 89
imp 229 3505
imp 3506 89
imp 3507 89
all 3508
+ 512 112
+ 3510 1
= 3511 5
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
imp 271 3516
imp 3517 89
imp 3518 89
imp 229 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
spec 281 113 1034
spec 3524 5 3525
* 563 5
s 3527
= 562 3528
imp 3529 89
all 3530
imp 3531 89
* 1 3528
+ 3533 127
= 17 3534
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 3532 3539
imp 3540 89
= 169 519
imp 3542 89
all 3543
imp 3544 89
* 168 690
s 3546
= 7 3547
imp 3548 89
all 3549
imp 3550 89
* 1 3547
+ 3552 5
= 1130 3553
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 3551 3558
imp 3559 89
imp 3560 325
imp 3545 3561
all 3562
all 3563
imp 3564 89
imp 3541 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 699 650
imp 683 3574
all 3575
all 3576
imp 3577 89
all 3578
= 8 364
imp 3580 89
all 3581
imp 3582 89
imp 3583 268
imp 229 3584
all 3585
= 2073 5
imp 3587 89
all 3588
imp 3589 89
imp 3560 650
imp 3545 3591
all 3592
all 3593
imp 3594 89
all 3595
imp 3596 89
imp 3590 3597
imp 3586 3598
imp 229 3599
+ 519 1
= 3601 5
imp 3602 89
all 3603
imp 3604 89
* 168 1130
s 3606
= 7 3607
imp 3608 89
all 3609
imp 3610 89
v n10
* 1 3607
+ 3613 5
= 3612 3614
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
imp 3611 3619
imp 3620 89
imp 3621 650
imp 511 3622
all 3623
all 3624
imp 3625 89
all 3626
imp 3627 89
imp 3605 3628
imp 271 3629
imp 229 3630
all 3631
+ 690 1
= 3633 5
imp 3634 89
all 3635
imp 3636 89
v n11
= 3638 521
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 518 3643
imp 3644 89
imp 3645 650
imp 511 3646
all 3647
all 3648
imp 3649 89
all 3650
imp 3651 89
imp 3637 3652
imp 271 3653
imp 229 3654
all 3655
all 3656
spec 663 127 1034
spec 3657 112 3658
spec 3632 17 3659
spec 3600 1 3660
mp 229 3661 1034
mp 3495 3662 1034
= 1963 3496
imp 3664 89
all 3665
imp 3666 89
= 2073 3510
imp 3668 89
all 3669
imp 3670 89
imp 3515 3590
imp 3671 3672
= 3601 17
imp 3674 89
all 3675
imp 3676 89
imp 108 3605
imp 3677 3678
all 3679
+ 127 5
spec 125 127 1034
spec 3680 3681 3682
spec 3673 1 3683
= 3681 3681
spec 3665 5 1034
refl 3681
law 3687
mp 3685 3686 3688
intro 3689
mp 3667 3684 3690
mp 3501 3691 1034
mp 2396 3663 3692
* 1508 5
s 3694
= 1491 3695
imp 3696 89
all 3697
imp 3698 89
* 1 3695
+ 3700 364
= 17 3701
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 3699 3706
imp 3707 89
= 169 690
imp 3709 89
all 3710
imp 3711 89
imp 3621 325
imp 3712 3713
all 3714
all 3715
imp 3716 89
imp 3708 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
s 2730
= 562 3726
imp 3727 89
all 3728
imp 3729 89
* 1 3726
+ 3731 127
= 5 3732
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 3730 3737
imp 3738 89
= 7 381
imp 3740 89
all 3741
imp 3742 89
* 1 381
+ 3744 5
= 127 3745
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
imp 3743 3750
imp 3751 89
= 112 3745
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
imp 3743 3757
imp 3758 89
imp 3752 3759
imp 3545 3760
all 3761
all 3762
imp 3763 89
imp 3739 3764
imp 3765 89
imp 3766 89
all 3767
imp 3583 416
imp 229 3769
all 3770
= 8 512
imp 3772 89
all 3773
imp 3774 89
imp 3775 497
imp 229 3776
all 3777
* 1508 127
s 3779
= 169 3780
imp 3781 89
all 3782
imp 3783 89
* 1 3780
+ 3785 17
= 5 3786
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
imp 3784 3791
imp 3792 89
= 364 521
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
imp 518 3798
imp 3799 89
imp 3800 535
imp 3712 3801
all 3802
all 3803
imp 3804 89
imp 3793 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
imp 264 3810
imp 3778 3811
imp 493 3812
imp 264 368
imp 229 3814
all 3815
= 169 384
imp 3817 89
all 3818
imp 3819 89
* 1 384
+ 3821 17
= 5 3822
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
imp 3820 3827
imp 3828 89
= 512 692
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
imp 689 3834
imp 3835 89
= 112 692
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
imp 689 3841
imp 3842 89
imp 3836 3843
imp 511 3844
all 3845
all 3846
imp 3847 89
imp 3829 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 363 3853
imp 3816 3854
imp 359 3855
all 3856
spec 551 1 1034
spec 550 5 3858
spec 3857 112 3859
spec 3813 17 3860
mp 225 3861 1034
mp 3771 3862 1034
= 3511 17
imp 3864 89
all 3865
imp 3866 89
= 113 3510
imp 3868 89
all 3869
imp 3870 89
+ 519 127
= 128 3872
imp 3873 89
all 3874
imp 3875 89
+ 3872 1
= 3877 5
imp 3878 89
all 3879
imp 3880 89
imp 3881 635
imp 3876 3882
spec 2399 3496 2400
spec 3883 5 3884
+ 17 364
= 3886 3496
spec 3869 364 1034
+ 1 112
= 113 3889
spec 15 17 1034
spec 3890 364 3891
mp 3887 3888 3892
intro 3893
mp 3871 3885 3894
mp 3867 3895 1034
mp 117 3863 3896
* 3040 5
s 3898
= 1509 3899
imp 3900 89
all 3901
imp 3902 89
* 1 3899
+ 3904 512
= 17 3905
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
imp 3903 3910
imp 3911 89
= 169 1130
imp 3913 89
all 3914
imp 3915 89
* 168 3612
s 3917
= 7 3918
imp 3919 89
all 3920
imp 3921 89
* 1 3918
+ 3923 5
= 3638 3924
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 3922 3929
imp 3930 89
imp 3931 325
imp 3916 3932
all 3933
all 3934
imp 3935 89
imp 3912 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
spec 3942 1 1034
imp 3560 3759
imp 3545 3946
all 3947
all 3948
imp 3949 89
imp 3739 3950
imp 3951 89
spec 3720 17 1034
mp 3739 1034 1034
= 665 690
imp 3955 89
all 3956
imp 3957 89
* 283 512
s 3959
= 7 3960
imp 3961 89
all 3962
imp 3963 89
* 1 3960
+ 3965 5
= 364 3966
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
imp 3964 3971
imp 3972 89
= 127 3966
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 3964 3978
imp 3979 89
imp 3973 3980
imp 3958 3981
= 364 692
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
imp 689 3987
imp 3988 89
imp 3836 3989
imp 3916 3990
all 3991
spec 3992 5 1034
spec 3982 1 3993
mp 3545 3994 1034
* 283 1130
s 3996
= 7 3997
imp 3998 89
all 3999
imp 4000 89
* 1 3997
+ 4002 5
= 3612 4003
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
imp 4001 4008
imp 4009 89
imp 4010 3973
imp 3958 4011
imp 3931 3836
imp 3916 4013
all 4014
spec 4015 5 1034
spec 4012 1 4016
mp 3545 4017 1034
mp 3560 4018 1034
mp 3752 3995 4019
intro 4020
intro 4021
gen 4022
gen 4023
mp 3949 3954 4024
intro 4025
mp 3952 3953 4026
intro 4027
mp 3722 3945 4028
intro 4029
intro 4030
mp 3763 1034 1034
intro 4032
intro 4033
mp 3765 1034 4034
intro 4035
dne 4036
mp 3763 4031 4037
intro 4038
intro 3954
intro 4040
mp 3765 1034 4041
intro 4042
dne 4043
mp 3739 4039 4044
intro 4045
mp 3766 4046 1034
mp 3944 1034 4047
intro 4048
gen 4049
mp 3768 3897 4050
intro 4051
dne 4052
mp 3725 1034 4053
intro 4054
gen 4055
mp 3579 3693 4056
intro 4057
dne 4058
intro 4059
mp 3501 1034 1034
intro 4061
intro 4062
mp 3503 1034 4063
intro 4064
dne 4065
mp 3501 4060 4066
intro 4067
mp 3495 1034 1034
intro 4069
intro 4070
mp 3503 1034 4071
intro 4072
dne 4073
mp 3495 4068 4074
intro 4075
mp 3504 1034 1034
intro 4077
intro 4078
mp 3506 1034 4079
intro 4080
dne 4081
mp 3504 4076 4082
intro 4083
mp 229 1034 1034
intro 4085
intro 4086
mp 3506 1034 4087
intro 4088
dne 4089
mp 229 4084 4090
intro 4091
mp 3507 4092 1034
mp 3573 1034 4093
intro 4094
gen 4095
mp 3509 3526 4096
intro 4097
dne 4098
gen 4099
gen 4100
gen 4101
gen 4102
mp 716 3492 4103
intro 4104
= 169 127
imp 4106 89
all 4107
imp 4108 89
imp 699 3759
imp 4109 4110
all 4111
all 4112
imp 4113 89
all 4114
imp 4115 89
imp 264 4116
all 4117
spec 4117 5 1034
mp 1939 4119 1989
intro 4120
= 169 561
imp 4122 89
all 4123
imp 4124 89
imp 4125 4110
all 4126
all 4127
imp 4128 89
all 4129
imp 4130 89
imp 423 4131
imp 4117 4132
all 4133
= 2 17
imp 4135 89
all 4136
imp 4137 89
= 169 0
imp 4139 89
all 4140
imp 4141 89
imp 4142 651
all 4143
all 4144
imp 4145 89
all 4146
imp 4147 89
imp 4138 4148
ind 4117
= 512 3745
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
imp 3743 4155
imp 4156 89
= 0 318
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
imp 307 4162
imp 4163 89
imp 4157 4164
imp 4142 4165
all 4166
all 4167
spec 4146 0 1034
= 665 0
imp 4170 89
all 4171
imp 4172 89
imp 97 1468
imp 4173 4174
spec 1718 0 1719
spec 4175 5 4176
mp 4142 4177 1034
spec 97 5 1034
mp 4138 4178 4179
mp 2527 2528 4180
intro 4181
dne 4182
intro 4183
intro 4184
gen 4185
gen 4186
mp 4168 4169 4187
intro 4188
intro 4189
mp 4149 4150 4190
mp 264 1034 1034
= 169 563
imp 4193 89
all 4194
imp 4195 89
imp 3560 535
imp 4196 4197
all 4198
all 4199
imp 4200 89
all 4201
imp 4202 89
= 519 3966
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
imp 3964 4208
imp 4209 89
imp 4210 89
all 4211
imp 699 89
all 4213
imp 4214 89
= 1130 318
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
imp 307 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
all 4225
spec 335 364 1034
spec 4226 127 4227
spec 4215 5 4228
= 169 1508
imp 4230 89
all 4231
imp 4232 89
imp 3621 3843
imp 4233 4234
all 4235
all 4236
imp 4237 89
all 4238
imp 4239 89
* 561 364
s 4241
= 169 4242
imp 4243 89
all 4244
imp 4245 89
* 1 4242
+ 4247 17
= 5 4248
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
imp 4246 4253
imp 4254 89
imp 3989 3843
imp 683 4256
all 4257
all 4258
imp 4259 89
imp 4255 4260
imp 4261 89
imp 4262 89
all 4263
= 216 364
imp 4265 89
all 4266
imp 4267 89
= 59 512
imp 4269 89
all 4270
imp 4271 89
imp 3583 4272
imp 229 4273
all 4274
* 563 512
s 4276
= 169 4277
imp 4278 89
all 4279
imp 4280 89
* 1 4277
+ 4282 17
= 5 4283
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
imp 4281 4288
imp 4289 89
= 512 3553
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
imp 3551 4295
imp 4296 89
= 112 3553
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
imp 3551 4302
imp 4303 89
imp 4297 4304
imp 3545 4305
all 4306
all 4307
imp 4308 89
imp 4290 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 3583 4314
imp 4275 4315
imp 4268 4316
= 216 512
imp 4318 89
all 4319
imp 4320 89
= 59 519
imp 4322 89
all 4323
imp 4324 89
imp 264 4325
imp 229 4326
all 4327
= 5 1106
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
imp 1104 4333
imp 4334 89
= 519 3614
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
imp 3611 4340
imp 4341 89
= 112 3614
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
imp 3611 4347
imp 4348 89
imp 4342 4349
imp 511 4350
all 4351
all 4352
imp 4353 89
imp 4335 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 3775 4359
imp 4328 4360
imp 4321 4361
all 4362
= 690 521
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
imp 518 4368
imp 4369 89
imp 4370 535
imp 511 4371
all 4372
all 4373
imp 4374 89
imp 507 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 264 4380
imp 500 4381
imp 493 4382
all 4383
all 4384
spec 551 5 1034
spec 4385 112 4386
spec 4363 17 4387
spec 4317 1 4388
mp 359 4389 1034
= 8 519
imp 4391 89
all 4392
imp 4393 89
imp 4394 4272
imp 229 4395
spec 4396 1 1034
mp 229 4397 1034
= 128 512
imp 4399 89
all 4400
imp 4401 89
= 25 364
imp 4403 89
all 4404
imp 4405 89
imp 2396 108
imp 4406 4407
spec 125 1 1034
spec 124 112 4409
spec 4408 364 4410
mp 363 4411 1034
mp 4402 4412 1034
mp 3775 4398 4413
intro 4414
intro 4415
gen 4416
mp 371 4390 4417
= 3601 127
imp 4419 89
all 4420
imp 4421 89
= 25 690
imp 4423 89
all 4424
imp 4425 89
imp 3637 108
imp 4426 4427
spec 124 512 4409
spec 4428 112 4429
* 561 519
s 4431
= 7 4432
imp 4433 89
all 4434
imp 4435 89
* 1 4432
+ 4437 5
= 690 4438
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
imp 4436 4443
imp 4444 89
= 8 690
imp 4446 89
all 4447
imp 4448 89
imp 4445 4449
= 8 1130
imp 4451 89
all 4452
imp 4453 89
imp 3560 4454
all 4455
= 3612 318
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
imp 307 4461
imp 4462 89
= 8 3612
imp 4464 89
all 4465
imp 4466 89
imp 4463 4467
all 4468
all 4469
spec 556 512 1034
spec 4470 364 4471
spec 4456 17 4472
spec 4450 1 4473
mp 4210 4474 1034
mp 4394 4430 4475
mp 4422 4476 1034
mp 363 4418 4477
= 169 3040
imp 4479 89
all 4480
imp 4481 89
imp 3931 4304
imp 4482 4483
all 4484
all 4485
imp 4486 89
all 4487
imp 4488 89
spec 4487 1 1034
= 5 364
imp 4491 89
= 665 519
imp 4493 89
all 4494
imp 4495 89
* 283 690
s 4497
= 7 4498
imp 4499 89
all 4500
imp 4501 89
* 1 4498
+ 4503 5
= 512 4504
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
imp 4502 4509
imp 4510 89
= 127 4504
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
imp 4502 4516
imp 4517 89
imp 4511 4518
imp 4496 4519
= 364 3614
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
imp 3611 4525
imp 4526 89
imp 4342 4527
imp 3712 4528
all 4529
spec 4530 5 1034
spec 4520 1 4531
mp 683 4532 1034
* 283 3612
s 4534
= 7 4535
imp 4536 89
all 4537
imp 4538 89
* 1 4535
+ 4540 5
= 3638 4541
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
imp 4539 4546
imp 4547 89
imp 4548 4511
imp 4496 4549
* 168 3638
s 4551
= 7 4552
imp 4553 89
all 4554
imp 4555 89
v n12
* 1 4552
+ 4558 5
= 4557 4559
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
imp 4556 4564
imp 4565 89
imp 4566 4342
imp 3712 4567
all 4568
spec 4569 5 1034
spec 4550 1 4570
mp 683 4571 1034
mp 3621 4572 1034
mp 3989 4533 4573
intro 4574
= 25 512
imp 4576 89
all 4577
imp 4578 89
imp 1841 1468
imp 121 4580
spec 210 5 1034
spec 4581 364 4582
imp 1725 121
spec 252 5 1034
spec 4584 364 4585
mp 4233 4586 1034
mp 4579 4583 4587
mp 4492 4588 1034
mp 683 4575 4589
mp 3843 1034 4590
intro 4591
* 6 690
s 4593
= 169 4594
imp 4595 89
all 4596
imp 4597 89
* 1 4594
+ 4599 17
= 127 4600
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
imp 4598 4605
imp 4606 89
subst 933 5 364 1034 2301
* 1508 1130
s 4609
= 7 4610
imp 4611 89
all 4612
imp 4613 89
* 1 4610
+ 4615 5
= 3612 4616
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
imp 4614 4621
imp 4622 89
* 3040 690
s 4624
= 7 4625
imp 4626 89
all 4627
imp 4628 89
* 1 4625
+ 4630 5
= 127 4631
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
imp 4629 4636
imp 4637 89
= 562 4610
imp 4639 89
all 4640
imp 4641 89
+ 4615 127
= 3612 4643
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
imp 4642 4648
imp 4649 89
* 3040 3612
s 4651
= 1491 4652
imp 4653 89
all 4654
imp 4655 89
* 1 4652
+ 4657 364
= 3638 4658
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
imp 4656 4663
imp 4664 89
= 7 4652
imp 4666 89
all 4667
imp 4668 89
+ 4657 5
= 3638 4670
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 4669 4675
imp 4676 89
= 127 1
imp 4677 4678
imp 4665 4679
s 690
* 4681 3638
s 4682
= 169 4683
imp 4684 89
all 4685
imp 4686 89
* 1 4683
+ 4688 17
= 4557 4689
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
imp 4687 4694
imp 4695 89
= 7 4683
imp 4697 89
all 4698
imp 4699 89
+ 4688 5
= 4557 4701
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
imp 4700 4706
imp 4707 89
imp 4708 104
imp 4696 4709
all 4710
* 283 4557
s 4712
= 169 4713
imp 4714 89
all 4715
imp 4716 89
v n13
* 1 4713
+ 4719 17
= 4718 4720
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
imp 4717 4725
imp 4726 89
= 7 4713
imp 4728 89
all 4729
imp 4730 89
+ 4719 5
= 4718 4732
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 4731 4737
imp 4738 89
imp 4739 104
imp 4727 4740
all 4741
all 4742
v n14
= 4744 462
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 460 4749
imp 4750 89
= 4744 617
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
imp 616 4756
imp 4757 89
imp 4758 104
imp 4751 4759
all 4760
all 4761
all 4762
spec 630 1130 1034
spec 4763 690 4764
spec 4743 364 4765
spec 4711 112 4766
spec 4680 1 4767
mp 4650 4768 1034
mp 4623 4769 1034
subst 4638 112 1 4770 1034
intro 4771
* 6 3612
s 4773
= 169 4774
imp 4775 89
all 4776
imp 4777 89
* 1 4774
+ 4779 17
= 3638 4780
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
imp 4778 4785
imp 4786 89
= 1 512
refl 364
law 4789
subst 4788 364 5 4608 4790
subst 4787 5 364 4791 1034
mp 4623 4772 4792
subst 4607 364 5 4608 4793
mp 3843 1034 4794
intro 4795
mp 4492 4592 4796
intro 4797
dne 4798
intro 4799
intro 4800
gen 4801
gen 4802
mp 4237 4490 4803
intro 4804
intro 4805
mp 4259 1034 1034
intro 4807
intro 4808
mp 4261 1034 4809
intro 4810
dne 4811
mp 4259 4806 4812
intro 4813
mp 4255 1034 1034
intro 4815
intro 4816
mp 4261 1034 4817
intro 4818
dne 4819
mp 4255 4814 4820
intro 4821
mp 4262 4822 1034
mp 4489 1034 4823
intro 4824
gen 4825
mp 4264 4478 4826
intro 4827
dne 4828
mp 4240 1034 4829
intro 4830
gen 4831
mp 4212 4229 4832
intro 4833
dne 4834
mp 4203 1034 4835
intro 4836
gen 4837
mp 4115 4192 4838
intro 4839
dne 4840
intro 4841
imp 186 108
imp 3246 4843
spec 124 193 4409
spec 4844 17 4845
spec 102 1 1034
mp 102 4846 4847
mp 423 4848 1034
mp 264 4842 4849
intro 4850
intro 4851
gen 4852
mp 4134 4191 4853
mp 4118 4121 4854
intro 4855
intro 4856
intro 4857
gen 4858
gen 4859
gen 4860
gen 4861
mp 664 4105 4862
intro 4863
+ 470 5
= 4865 364
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
imp 616 4870
imp 4871 89
+ 470 17
= 4873 364
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 460 4878
imp 4879 89
= 665 4242
imp 4881 89
all 4882
imp 4883 89
* 4242 1
+ 4885 112
= 4886 512
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
imp 4884 4891
imp 4892 89
= 7 4242
imp 4894 89
all 4895
imp 4896 89
+ 4885 5
= 4898 512
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
imp 4897 4903
imp 4904 89
imp 4905 1158
imp 4893 4906
* 4277 1
+ 4908 17
= 4909 519
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
imp 4281 4914
imp 4915 89
= 7 4277
imp 4917 89
all 4918
imp 4919 89
+ 4908 5
= 4921 519
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
imp 4920 4926
imp 4927 89
imp 4928 104
imp 4916 4929
all 4930
= 587 690
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
imp 586 4936
imp 4937 89
= 289 690
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
imp 287 4943
imp 4944 89
imp 4945 104
imp 4938 4946
all 4947
all 4948
spec 606 127 1034
spec 4949 302 4950
spec 4931 5 4951
spec 4907 1 4952
+ 4247 5
= 512 4954
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
imp 4897 4959
imp 4960 89
imp 4961 4905
* 514 1
+ 4963 5
= 4964 519
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
imp 518 4969
imp 4970 89
imp 528 4971
all 4972
= 690 318
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
imp 307 4978
imp 4979 89
= 309 690
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
imp 307 4985
imp 4986 89
imp 4980 4987
all 4988
all 4989
spec 611 127 1034
spec 4990 112 4991
spec 4973 17 4992
spec 4962 5 4993
mp 469 4994 1034
mp 4880 4953 4995
spec 4962 1 4993
mp 624 4997 1034
mp 4872 4996 4998
intro 4999
intro 5000
gen 5001
gen 5002
gen 5003
gen 5004
gen 5005
mp 631 4864 5006
intro 5007
mp 307 1034 1034
intro 5009
intro 5010
mp 324 1034 5011
intro 5012
dne 5013
mp 307 1034 5014
mp 322 1034 1034
intro 5016
intro 5017
mp 324 1034 5018
intro 5019
dne 5020
spec 4875 1 1034
* 428 5
+ 5023 17
= 5024 1
= 1 364
refl 127
law 5027
subst 5026 127 318 1034 5028
= 5024 42
= 470 461
spec 66 303 1034
spec 5031 1 5032
refl 309
law 5034
subst 5030 308 317 5033 5035
subst 5025 318 127 5029 5036
mp 310 5022 5037
intro 5038
mp 4877 1034 5039
intro 5040
gen 5041
mp 321 5021 5042
intro 5043
dne 5044
mp 313 5015 5045
intro 5046
intro 5047
gen 5048
gen 5049
gen 5050
gen 5051
mp 612 5008 5052
intro 5053
imp 573 89
all 5055
= 112 17
+ 568 17
= 569 5058
= 2978 3889
= 127 112
imp 5060 5061
+ 1 364
= 5063 13
= 364 5
imp 5064 5065
all 5066
spec 46 112 1034
spec 5067 17 5068
spec 5062 568 5069
+ 1575 127
= 5071 1
= 512 1
* 563 1
+ 5074 112
+ 1575 112
= 5075 5076
imp 264 1158
imp 121 5078
spec 214 5 1034
spec 5079 1 5080
= 665 563
imp 5082 89
all 5083
imp 5084 89
= 562 1508
imp 5086 89
all 5087
imp 5088 89
+ 3527 112
= 5090 512
+ 5074 127
= 5092 512
imp 5093 204
imp 5091 5094
imp 5089 5095
= 1491 3040
imp 5097 89
all 5098
imp 5099 89
+ 3694 127
= 5101 519
* 1508 1
+ 5103 364
= 5104 519
imp 5105 204
imp 5102 5106
imp 5100 5107
all 5108
= 1509 4681
imp 5110 89
all 5111
imp 5112 89
+ 3898 364
= 5114 690
* 3040 1
+ 5116 17
= 5117 690
imp 5118 204
imp 5115 5119
imp 5113 5120
all 5121
all 5122
s 1130
= 562 5124
imp 5125 89
all 5126
imp 5127 89
* 4681 5
+ 5129 112
= 5130 1130
* 4681 1
+ 5132 17
= 5133 1130
imp 5134 204
imp 5131 5135
imp 5128 5136
all 5137
all 5138
all 5139
= 569 3612
= 572 3612
imp 5142 204
imp 5141 5143
imp 567 5144
all 5145
all 5146
all 5147
all 5148
spec 581 364 1034
spec 5149 127 5150
spec 5140 17 5151
spec 5123 112 5152
spec 5109 1 5153
spec 5096 5 5154
mp 5085 5155 1034
mp 573 5156 1034
mp 570 5157 1034
mp 108 5081 5158
= 1491 1508
imp 5160 89
all 5161
imp 5162 89
= 5071 512
= 5075 512
imp 5165 264
imp 5164 5166
imp 5163 5167
= 1509 3040
imp 5169 89
all 5170
imp 5171 89
+ 3694 364
= 5173 519
+ 5103 127
= 5175 519
imp 5176 204
imp 5174 5177
imp 5172 5178
all 5179
= 3041 4681
imp 5181 89
all 5182
imp 5183 89
+ 3898 512
= 5185 690
imp 5186 5119
imp 5184 5187
all 5188
all 5189
spec 5140 112 5151
spec 5190 17 5191
spec 5180 5 5192
spec 5168 1 5193
mp 567 5194 1034
mp 570 5195 1034
mp 573 5196 1034
mp 204 5159 5197
subst 933 5 1 5198 2301
subst 800 1 5 5199 1848
refl 5058
law 5201
subst 5077 5 1 5200 5202
= 1 5090
refl 572
law 5205
subst 5204 572 364 1034 5206
subst 5073 572 5058 5203 5207
subst 5072 364 5058 5208 1034
mp 5059 5070 5209
mp 5057 1034 5210
intro 5211
gen 5212
mp 5056 1034 5213
intro 5214
dne 5215
mp 37 1034 5216
intro 5217
gen 5218
mp 590 1034 5219
intro 5220
dne 5221
intro 5222
mp 598 1034 1034
intro 5224
intro 5225
mp 600 1034 5226
intro 5227
dne 5228
mp 598 5223 5229
intro 5230
mp 287 1034 1034
intro 5232
intro 5233
mp 600 1034 5234
intro 5235
dne 5236
mp 287 5231 5237
intro 5238
mp 601 5239 1034
intro 5240
mp 591 1034 1034
intro 5242
intro 5243
mp 593 1034 5244
intro 5245
dne 5246
mp 591 5241 5247
intro 5248
mp 586 1034 1034
intro 5250
intro 5251
mp 593 1034 5252
intro 5253
dne 5254
mp 586 5249 5255
intro 5256
mp 594 5257 1034
intro 5258
intro 5259
gen 5260
gen 5261
gen 5262
gen 5263
mp 607 5054 5264
intro 5265
s 5071
+ 5267 1
= 5268 5071
imp 5269 89
all 5270
imp 5271 89
spec 181 569 1034
+ 5090 1
= 5274 5071
imp 5275 89
all 5276
imp 5277 89
= 5268 5090
imp 5279 89
all 5280
imp 5281 89
* 1508 112
+ 5283 364
s 5284
+ 5285 1
+ 1588 127
= 5286 5287
imp 5288 89
all 5289
imp 5290 89
+ 5287 1
= 5292 5
imp 5293 89
all 5294
imp 5295 89
= 5286 5
imp 5297 89
all 5298
imp 5299 89
imp 5296 5300
imp 5291 5301
* 3040 127
+ 5303 512
s 5304
+ 5305 1
= 5306 17
imp 5307 89
all 5308
imp 5309 89
= 5306 5
imp 5311 89
all 5312
imp 5313 89
imp 108 5314
imp 5310 5315
all 5316
s 569
spec 125 5318 1034
spec 5317 572 5319
spec 5302 569 5320
+ 1575 563
+ 5322 1
= 5323 5090
imp 5324 89
all 5325
imp 5326 89
= 5268 5322
imp 5328 89
all 5329
imp 5330 89
+ 5283 1508
= 5286 5332
imp 5333 89
all 5334
imp 5335 89
+ 5332 1
= 5337 5
imp 5338 89
all 5339
imp 5340 89
imp 5341 5300
imp 5336 5342
+ 568 561
spec 5317 5344 5319
spec 5343 572 5345
+ 1575 561
+ 5347 1
= 5348 5322
imp 5349 89
all 5350
imp 5351 89
= 5268 5347
imp 5353 89
all 5354
imp 5355 89
+ 5283 563
= 5286 5357
imp 5358 89
all 5359
imp 5360 89
+ 5357 1
= 5362 5
imp 5363 89
all 5364
imp 5365 89
imp 5366 5300
imp 5361 5367
+ 568 283
spec 5317 5369 5319
spec 5368 5344 5370
= 5318 5369
= 5267 1
imp 5373 5300
spec 110 5318 1034
spec 5374 5369 5375
= 1 5347
addS 568 112
law 5378
refl 5369
law 5380
subst 5377 5369 5318 5379 5381
mp 5372 5376 5382
mp 5356 5371 5383
= 1576 1575
imp 5385 89
all 5386
imp 5387 89
+ 5283 1
= 5389 5283
imp 5390 89
all 5391
imp 5392 89
+ 5283 5
= 5362 5394
imp 5395 89
all 5396
imp 5397 89
imp 1505 5398
imp 5393 5399
+ 5303 1
= 5401 5303
imp 5402 89
all 5403
imp 5404 89
+ 5303 17
+ 5406 1
+ 5303 5
= 5407 5408
imp 5409 89
all 5410
imp 5411 89
imp 108 5412
imp 5405 5413
all 5414
* 4681 364
+ 5416 1
= 5417 112
imp 5418 89
all 5419
imp 5420 89
+ 5416 17
+ 5422 1
= 5423 135
imp 5424 89
all 5425
imp 5426 89
imp 108 5427
imp 5421 5428
all 5429
all 5430
spec 144 568 1034
spec 5431 568 5432
spec 5415 283 5433
spec 5400 561 5434
spec 92 568 1034
mp 5388 5435 5436
mp 567 5437 1034
mp 5352 5384 5438
mp 5331 5346 5439
+ 3527 1
= 5441 5090
imp 5442 89
all 5443
imp 5444 89
= 5323 3527
imp 5446 89
all 5447
imp 5448 89
= 5337 1588
imp 5450 89
all 5451
imp 5452 89
= 1589 5
imp 5454 89
all 5455
imp 5456 89
imp 5457 5341
imp 5453 5458
+ 5303 3040
+ 5460 1
= 5461 17
imp 5462 89
all 5463
imp 5464 89
= 5461 5
imp 5466 89
all 5467
imp 5468 89
imp 108 5469
imp 5465 5470
all 5471
spec 125 5344 1034
spec 5472 571 5473
spec 5459 572 5474
* 563 168
+ 5476 1
= 5477 3527
imp 5478 89
all 5479
imp 5480 89
= 5323 5476
imp 5482 89
all 5483
imp 5484 89
* 1508 283
= 5337 5486
imp 5487 89
all 5488
imp 5489 89
+ 5486 1
= 5491 5
imp 5492 89
all 5493
imp 5494 89
imp 5495 5341
imp 5490 5496
* 561 6
spec 5472 5498 5473
spec 5497 571 5499
= 5344 5498
= 5322 1
imp 5502 5341
spec 110 5344 1034
spec 5503 5498 5504
= 1 5476
mulS 561 5
law 5507
refl 5498
law 5509
subst 5506 5498 5344 5508 5510
mp 5501 5505 5511
mp 5485 5500 5512
= 1491 563
imp 5514 89
all 5515
imp 5516 89
= 1509 1508
imp 5518 89
all 5519
imp 5520 89
= 5491 3694
imp 5522 89
all 5523
imp 5524 89
imp 1468 5525
imp 5521 5526
= 3041 3040
imp 5528 89
all 5529
imp 5530 89
= 3047 3898
imp 5532 89
all 5533
imp 5534 89
imp 108 5535
imp 5531 5536
all 5537
+ 4681 1
= 5539 112
imp 5540 89
all 5541
imp 5542 89
* 4681 17
+ 5544 1
= 5545 148
imp 5546 89
all 5547
imp 5548 89
imp 108 5549
imp 5543 5550
all 5551
all 5552
spec 157 561 1034
spec 5553 561 5554
spec 5538 6 5555
spec 5527 1 5556
spec 92 561 1034
mp 5517 5557 5558
mp 186 5559 1034
mp 5481 5513 5560
mp 5449 5475 5561
= 572 572
spec 5443 17 1034
mp 5563 5564 5206
intro 5565
mp 5445 5562 5566
mp 5327 5440 5567
mp 5282 5321 5568
= 572 569
= 5090 1
imp 5571 5296
spec 110 572 1034
spec 5572 569 5573
= 1 5071
refl 569
law 5576
subst 5575 569 364 1034 5577
subst 5571 364 569 5578 1034
mp 5570 5574 5579
mp 5278 5569 5580
mp 5272 5273 5581
intro 5582
mp 186 5583 3453
intro 5584
dne 5585
intro 5586
intro 5587
intro 5588
gen 5589
gen 5590
gen 5591
gen 5592
gen 5593
gen 5594
mp 582 5266 5595
intro 5596
imp 272 264
spec 206 5 1034
spec 5598 1 5599
mp 200 5600 1034
mp 204 2315 5601
imp 1158 121
spec 110 5 1034
spec 5603 1 5604
subst 800 1 5 1034 1848
mp 104 5605 5606
mp 108 1034 5607
intro 5608
mp 852 5602 5609
intro 5610
gen 5611
gen 5612
mp 560 5597 5613
intro 5614
+ 5 317
= 5616 127
spec 4404 317 1034
* 5 428
+ 17 5619
= 5620 1
= 25 42
spec 15 5 1034
spec 5622 317 5623
subst 5621 318 127 5029 5624
mp 5617 5618 5625
intro 5626
mp 4406 1034 5627
intro 5628
gen 5629
mp 321 5021 5630
intro 5631
dne 5632
intro 5633
gen 5634
gen 5635
gen 5636
gen 5637
mp 557 5615 5638
intro 5639
* 6 364
s 5641
* 5642 1
* 4242 17
s 5644
= 5643 5645
imp 5646 89
all 5647
imp 5648 89
imp 1737 5649
all 5650
imp 5651 89
all 5652
imp 204 368
imp 229 5654
all 5655
* 6 512
s 5657
* 5658 1
* 3960 17
s 5660
= 5659 5661
imp 5662 89
all 5663
imp 5664 89
imp 423 5665
all 5666
imp 5667 89
all 5668
imp 5669 89
imp 5656 5670
imp 359 5671
spec 442 17 1034
spec 5672 5 5673
mp 493 5674 1034
mp 500 5675 1034
+ 4247 112
= 5 5677
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
imp 4884 5682
imp 5683 89
imp 699 3843
imp 683 5685
all 5686
all 5687
imp 5688 89
imp 5684 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
s 5023
* 427 364
+ 5696 17
* 5695 5697
+ 364 5698
= 5699 462
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
imp 460 5704
imp 5705 89
* 4277 112
s 5707
* 4276 519
+ 5709 127
* 5708 5710
+ 519 5711
= 5712 521
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
imp 518 5717
imp 5718 89
imp 528 5719
imp 511 5720
all 5721
all 5722
imp 5723 89
imp 5706 5724
imp 5725 89
s 308
* 302 127
+ 5728 5
* 5727 5729
+ 127 5730
spec 5692 5731 1034
= 25 427
imp 5733 89
all 5734
imp 5735 89
spec 1726 302 1727
= 128 427
imp 5738 89
all 5739
imp 5740 89
= 25 127
imp 5742 89
all 5743
imp 5744 89
= 113 364
imp 5746 89
all 5747
imp 5748 89
imp 2396 121
imp 5749 5750
= 128 17
imp 5752 89
all 5753
imp 5754 89
imp 108 635
imp 5755 5756
all 5757
spec 125 5 1034
spec 5758 112 5759
spec 5751 302 5760
mp 5745 5761 1034
+ 960 1
= 5763 427
imp 5764 89
all 5765
imp 5766 89
= 128 960
imp 5768 89
all 5769
imp 5770 89
= 1963 1039
imp 5772 89
all 5773
imp 5774 89
+ 1039 1
= 5776 5
imp 5777 89
all 5778
imp 5779 89
imp 5780 2396
imp 5775 5781
= 2073 17
imp 5783 89
all 5784
imp 5785 89
imp 108 3590
imp 5786 5787
all 5788
spec 125 112 1034
spec 5789 2664 5790
spec 5782 302 5791
= 112 2664
imp 4678 2396
spec 110 112 1034
spec 5794 2664 5795
= 1 960
spec 56 112 1034
refl 2664
law 5799
subst 5797 2664 112 5798 5800
mp 5793 5796 5801
mp 5771 5792 5802
= 216 283
imp 5804 89
all 5805
imp 5806 89
= 216 561
imp 5808 89
all 5809
imp 5810 89
= 5776 568
imp 5812 89
all 5813
imp 5814 89
imp 2396 5815
imp 5811 5816
= 216 563
imp 5818 89
all 5819
imp 5820 89
+ 2599 1
= 5822 3527
imp 5823 89
all 5824
imp 5825 89
imp 108 5826
imp 5821 5827
all 5828
= 5822 148
imp 5830 89
all 5831
imp 5832 89
imp 108 5833
imp 493 5834
all 5835
all 5836
spec 157 51 1034
spec 5837 168 5838
spec 5829 112 5839
spec 5817 112 5840
spec 220 17 1034
mp 5807 5841 5842
spec 92 112 1034
mp 2055 5843 5844
mp 5767 5803 5845
mp 5741 5762 5846
mp 5736 5737 5847
mp 460 1034 5848
* 1 5729
+ 5850 127
* 5851 303
+ 5852 5
= 5731 5853
spec 5701 5851 1034
s 470
* 5856 5697
+ 364 5857
* 1 5697
+ 5859 364
* 5860 428
+ 5861 17
= 5858 5862
s 4885
* 4241 512
+ 5865 5
* 5864 5866
+ 512 5867
* 1 5866
+ 5869 512
* 5870 4242
+ 5871 5
= 5868 5872
all 5873
s 4908
* 4276 17
+ 5876 5
* 5875 5877
+ 17 5878
* 1 5877
+ 5880 17
* 5881 4277
+ 5882 5
= 5879 5883
all 5884
all 5885
spec 455 302 1034
spec 5886 127 5887
spec 5874 5 5888
spec 5863 1 5889
mp 5854 5855 5890
intro 5891
mp 5703 5849 5892
intro 5893
mp 5706 1034 5894
= 4963 5711
imp 5896 89
all 5897
imp 5898 89
* 1100 1
= 5900 5
imp 5901 89
all 5902
imp 5903 89
+ 690 5
= 5905 1106
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
imp 1104 5910
imp 5911 89
imp 5904 5912
imp 1113 5913
+ 5865 112
* 5645 5915
* 561 690
s 5917
= 169 5918
imp 5919 89
all 5920
imp 5921 89
* 1 5918
+ 5923 17
= 1130 5924
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
imp 5922 5929
imp 5930 89
* 5918 1
= 5932 5
imp 5933 89
all 5934
imp 5935 89
+ 1130 5
= 5937 5924
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
imp 5922 5942
imp 5943 89
imp 5936 5944
imp 5931 5945
all 5946
= 169 3997
imp 5948 89
all 5949
imp 5950 89
+ 4002 17
= 3612 5952
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
imp 5951 5957
imp 5958 89
* 3997 1
= 5960 5
imp 5961 89
all 5962
imp 5963 89
+ 3612 5
= 5965 5952
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
imp 5951 5970
imp 5971 89
imp 5964 5972
imp 5959 5973
all 5974
all 5975
= 3638 462
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
imp 460 5981
imp 5982 89
+ 3638 5
= 5984 462
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
imp 460 5989
imp 5990 89
imp 474 5991
imp 5983 5992
all 5993
all 5994
all 5995
spec 488 512 1034
spec 5996 364 5997
spec 5976 5 5998
spec 5947 1 5999
spec 5914 5916 6000
mp 528 6001 1034
= 4963 5708
imp 6003 89
all 6004
imp 6005 89
* 1508 519
s 6007
* 6008 127
s 6009
= 5900 6010
imp 6011 89
all 6012
imp 6013 89
* 6010 5
= 5900 6015
imp 6016 89
all 6017
imp 6018 89
imp 6014 6019
= 5932 17
imp 6021 89
all 6022
imp 6023 89
= 5932 69
imp 6025 89
all 6026
imp 6027 89
imp 6024 6028
all 6029
spec 249 5642 1034
spec 6030 5645 6031
spec 6020 5915 6032
= 7 512
imp 6034 89
all 6035
imp 6036 89
* 6 519
s 6038
* 6039 1
= 6040 6010
imp 6041 89
all 6042
imp 6043 89
imp 6037 6044
spec 6045 5 1034
mp 511 6046 1034
mp 6006 6033 6047
mp 5899 6002 6048
intro 6049
intro 6050
gen 6051
gen 6052
mp 5723 5895 6053
intro 6054
mp 5726 5732 6055
intro 6056
mp 5694 1034 6057
intro 6058
gen 6059
mp 5653 5676 6060
intro 6061
dne 6062
intro 6063
intro 6064
intro 6065
gen 6066
gen 6067
gen 6068
gen 6069
mp 552 5640 6070
intro 6071
mp 460 1034 1034
intro 6073
intro 6074
mp 468 1034 6075
intro 6076
dne 6077
mp 460 1034 6078
mp 466 1034 1034
intro 6080
intro 6081
mp 468 1034 6082
intro 6083
dne 6084
+ 512 17
= 6086 5677
imp 6087 89
all 6088
imp 6089 89
= 4885 17
imp 6091 89
all 6092
+ 519 112
+ 4282 127
= 6094 6095
imp 6096 89
all 6097
imp 6098 89
* 8 4242
+ 6100 112
= 6086 6101
spec 6097 8 1034
* 18 4277
+ 6104 127
= 3889 6105
* 5 4242
+ 6107 112
= 1 519
refl 512
law 6110
subst 6109 512 6108 1034 6111
* 17 4277
+ 6113 127
+ 6114 1
= 6115 6105
* 4277 5
= 1 6117
refl 4885
law 6119
subst 6118 4885 17 1034 6120
subst 1684 17 4885 6121 1829
+ 6114 6117
= 6123 1
* 127 364
* 1 6125
* 1 364
* 5 6125
* 5 364
+ 6129 112
+ 6128 6130
+ 5 6131
+ 6127 6132
+ 6126 6133
+ 1 6134
= 1 6105
= 6105 1
+ 6128 6129
+ 5 6138
+ 6127 6139
+ 6126 6140
+ 1 6141
+ 6142 112
* 364 512
* 5 6144
* 5 512
* 17 6144
* 17 512
+ 6147 6148
+ 17 6149
+ 6146 6150
+ 6145 6151
+ 5 6152
+ 6153 127
= 6154 1
+ 6141 112
+ 1 6156
+ 6152 127
+ 5 6158
= 6159 8
= 6158 1
+ 6140 112
+ 6126 6162
+ 6151 127
+ 6145 6164
+ 6145 1
= 6165 6166
= 6164 1
+ 6139 112
+ 6127 6169
+ 6150 127
+ 6146 6171
+ 6146 1
= 6172 6173
= 6171 1
+ 6138 112
+ 5 6176
+ 6149 127
+ 17 6178
= 6179 25
+ 6149 1
+ 6148 1
+ 6147 6182
= 6181 6183
* 512 519
* 112 6185
+ 6186 5
+ 6187 1
+ 6186 8
= 6188 6189
all 6190
spec 23 6128 1034
spec 6191 6129 6192
spec 6184 112 6193
refl 6177
law 6195
subst 6180 6176 6131 6194 6196
+ 6150 1
+ 17 6181
= 6198 6199
+ 112 8
= 159 6201
all 6202
spec 23 5 1034
spec 6203 6138 6204
spec 6200 112 6205
subst 6175 6177 6132 6197 6206
refl 6170
law 6208
subst 6174 6169 6132 6207 6209
+ 6151 1
+ 6146 6198
= 6211 6212
* 17 519
+ 6214 5
+ 6215 1
+ 6214 8
= 6216 6217
all 6218
spec 23 6127 1034
spec 6219 6139 6220
spec 6213 112 6221
subst 6168 6170 6133 6210 6222
refl 6163
law 6224
subst 6167 6162 6133 6223 6225
+ 6152 1
+ 6145 6211
= 6227 6228
* 17 6185
+ 6230 5
+ 6231 1
+ 6230 8
= 6232 6233
all 6234
spec 23 6126 1034
spec 6235 6140 6236
spec 6229 112 6237
subst 6161 6163 6134 6226 6238
refl 6157
law 6240
subst 6160 6156 6134 6239 6241
+ 6153 1
+ 5 6227
= 6243 6244
spec 23 1 1034
spec 22 6141 6246
spec 6245 112 6247
subst 6155 6157 6135 6242 6248
= 6105 2978
= 6104 1
+ 6125 364
+ 51 6252
* 13 6253
+ 5 17
+ 6144 512
+ 51 6256
* 6255 6257
= 6258 1
+ 6126 6127
+ 1 6260
+ 6261 6139
+ 6145 6146
+ 5 6263
+ 6264 6150
= 6265 1
+ 6260 6139
+ 1 6267
+ 6263 6150
+ 5 6269
= 6270 8
+ 6263 1
+ 6145 6173
= 6272 6273
spec 6235 6127 6236
spec 6274 6139 6275
refl 6268
law 6277
subst 6271 6267 6141 6276 6278
+ 6264 1
+ 5 6272
= 6280 6281
spec 22 6260 6246
spec 6282 6139 6283
subst 6266 6268 6142 6279 6284
* 1 6253
* 5 6253
+ 6286 6287
* 5 6257
* 17 6257
+ 6289 6290
= 6291 1
+ 6261 6287
+ 6264 6290
= 6294 6280
= 6290 1
* 5 6252
+ 3314 6297
* 17 6256
+ 1001 6299
= 6300 1
+ 5 6297
+ 17 6299
= 6303 25
+ 6144 1
* 17 6305
+ 6147 70
= 6306 6307
* 112 8
+ 148 238
= 6309 6310
all 6311
spec 74 5 1034
spec 6312 6125 6313
spec 6308 364 6314
refl 6302
law 6316
subst 6304 6297 6138 6315 6317
+ 1 6299
= 6300 6319
refl 6298
law 6321
subst 6320 3314 5 1850 6322
subst 6301 6302 6139 6318 6323
* 17 216
+ 1001 70
= 6325 6326
spec 6312 51 6313
spec 6327 6252 6328
subst 6296 6298 6139 6324 6329
refl 6293
law 6331
subst 6295 6287 6139 6330 6332
+ 1 6290
= 6291 6334
= 6289 1
* 1 6252
+ 52 6337
* 5 6256
+ 3314 6339
= 6340 1
+ 1 6337
+ 5 6339
= 6343 8
* 5 6305
+ 6145 59
= 6345 6346
spec 73 6125 3325
spec 6347 364 6348
refl 6342
law 6350
subst 6344 6337 6260 6349 6351
+ 1 6339
= 6340 6353
refl 6338
law 6355
subst 6354 52 1 3318 6356
subst 6341 6342 6261 6352 6357
spec 3324 6252 3326
subst 6336 6338 6261 6358 6359
refl 6288
law 6361
subst 6335 6286 6261 6360 6362
subst 6292 6293 6262 6333 6363
* 6255 1
+ 59 70
= 6365 6366
spec 80 1 1034
spec 79 5 6368
spec 6367 6253 6369
subst 6259 6288 6262 6364 6370
subst 6259 6262 6142 6285 6371
* 13 4242
* 6255 4277
= 6374 6365
= 4277 1
+ 6252 51
+ 6256 51
= 6378 1
+ 51 364
+ 6125 6380
+ 6144 216
+ 51 6305
= 6382 6383
+ 6185 8
+ 6185 1
+ 5 6386
= 6385 6387
all 6388
spec 34 6125 1034
spec 6389 51 6390
spec 6384 364 6391
+ 364 51
+ 6125 6393
+ 512 51
+ 6144 6395
= 6396 6305
+ 1 512
= 2073 6398
spec 15 364 1034
spec 6399 51 6400
refl 6394
law 6402
subst 6397 6393 6380 6401 6403
+ 6256 1
+ 6144 2073
= 6405 6406
+ 6185 5
+ 6408 1
= 6409 6385
all 6410
spec 23 6125 1034
spec 6411 364 6412
spec 6407 51 6413
subst 6379 6394 6381 6404 6414
subst 6379 6381 6253 6392 6415
s 6252
= 1 6378
+ 6252 0
s 6419
+ 6256 0
s 6421
= 6422 193
add0 6252
law 6424
refl 6420
law 6426
subst 6423 6419 6252 6425 6427
addS 6252 0
law 6429
subst 6379 6420 6417 6428 6430
refl 6377
law 6432
subst 6418 6377 6417 6431 6433
= 4277 193
= 4276 1
* 2950 364
* 6380 512
= 6438 1
+ 364 6125
spec 6399 6125 6400
+ 1039 6125
+ 1069 6144
+ 1 6144
= 6443 6444
spec 56 364 1034
refl 6442
law 6447
subst 6445 1039 364 6446 6448
* 6380 1
* 364 1
+ 55 6451
= 6450 6452
spec 1349 127 1350
spec 6453 364 6454
subst 6439 6442 6440 6449 6455
subst 6439 6440 6252 6441 6456
* 1 512
= 4276 6458
= 563 1
= 1963 5063
spec 15 127 1034
spec 6461 51 6462
= 1 6393
= 6393 1
+ 364 0
s 6466
= 6467 193
add0 127
law 6469
refl 2988
law 6471
subst 6468 2987 127 6470 6472
addS 127 0
law 6474
subst 6465 2988 561 6473 6475
refl 2982
law 6477
subst 6464 2982 561 6476 6478
subst 6460 2982 2950 6463 6479
refl 4241
law 6481
subst 6459 561 2950 6480 6482
subst 6436 6437 6252 6457 6483
refl 4242
law 6485
subst 6435 4241 6252 6484 6486
subst 6376 6417 6377 6434 6487
subst 6376 6377 6253 6416 6488
refl 6373
law 6490
subst 6375 4242 6253 6489 6491
= 6104 4282
spec 5622 1 5623
refl 6100
law 6495
subst 6493 8 13 6494 6496
subst 6251 6373 6254 6492 6497
subst 6251 6254 6142 6372 6498
refl 6101
law 6500
subst 6250 6100 6142 6499 6501
subst 6137 6143 6135 6249 6502
subst 6136 6101 6135 6503 6501
+ 6132 6261
+ 6148 127
+ 6147 6506
+ 17 6507
+ 6508 6264
= 6509 1
+ 6127 6131
+ 6126 6511
+ 1 6512
+ 5 6513
+ 6146 6507
+ 6145 6515
+ 5 6516
+ 17 6517
= 6518 1
+ 5 6512
+ 1 6520
+ 17 6516
+ 5 6522
= 6523 8
= 6522 1
+ 5 6511
+ 6126 6526
+ 17 6515
+ 6145 6528
= 6529 6166
+ 17 6173
+ 6146 25
= 6531 6532
+ 5 113
= 6201 6534
all 6535
spec 34 5 1034
spec 6536 6127 6537
spec 6533 6131 6538
refl 6527
law 6540
subst 6530 6526 6133 6539 6541
+ 17 6166
+ 6145 25
= 6543 6544
spec 6536 6126 6537
spec 6545 6511 6546
subst 6525 6527 6134 6542 6547
refl 6521
law 6549
subst 6524 6520 6134 6548 6550
spec 6536 1 6537
spec 32 6512 6552
subst 6519 6521 6135 6551 6553
+ 6131 6261
+ 5 6555
+ 6507 6264
+ 17 6557
= 6558 25
= 6557 1
+ 6127 6130
+ 6126 6561
+ 1 6562
+ 6128 6563
+ 6146 6506
+ 6145 6565
+ 5 6566
+ 6147 6567
= 6568 1
+ 6128 6562
+ 1 6570
+ 6147 6566
+ 5 6572
= 6573 8
= 6572 1
+ 6128 6561
+ 6126 6576
+ 6147 6565
+ 6145 6578
= 6579 6166
+ 6147 6173
+ 6147 1
+ 6146 6582
= 6581 6583
+ 6186 1
+ 5 6585
= 6189 6586
all 6587
spec 34 6128 1034
spec 6588 6127 6589
spec 6584 6130 6590
refl 6577
law 6592
subst 6580 6576 6511 6591 6593
+ 6147 6166
+ 6145 6582
= 6595 6596
spec 6588 6126 6589
spec 6597 6561 6598
subst 6575 6577 6512 6594 6599
refl 6571
law 6601
subst 6574 6570 6512 6600 6602
+ 6147 8
+ 5 6582
= 6604 6605
spec 6588 1 6589
spec 6606 6562 6607
subst 6569 6571 6513 6603 6608
+ 6130 6261
+ 6128 6610
+ 6506 6264
+ 6147 6612
= 6613 6582
= 6612 1
+ 6127 112
+ 6126 6616
+ 1 6617
+ 6129 6618
+ 6146 127
+ 6145 6620
+ 5 6621
+ 6148 6622
= 6623 1
+ 6129 6617
+ 1 6625
+ 6148 6621
+ 5 6627
= 6628 8
= 6627 1
+ 6129 6616
+ 6126 6631
+ 6148 6620
+ 6145 6633
= 6634 6166
+ 6148 6173
+ 6146 6182
= 6636 6637
* 112 519
+ 6639 8
+ 6639 1
+ 5 6641
= 6640 6642
all 6643
spec 34 6129 1034
spec 6644 6127 6645
spec 6638 112 6646
refl 6632
law 6648
subst 6635 6631 6561 6647 6649
+ 6148 6166
+ 6145 6182
= 6651 6652
spec 6644 6126 6645
spec 6653 6616 6654
subst 6630 6632 6562 6650 6655
refl 6626
law 6657
subst 6629 6625 6562 6656 6658
+ 6148 8
+ 5 6182
= 6660 6661
spec 6644 1 6645
spec 6662 6617 6663
subst 6624 6626 6563 6659 6664
+ 112 6261
+ 6129 6666
+ 127 6264
+ 6148 6668
= 6669 6182
= 6668 1
+ 112 6260
+ 1 6672
+ 127 6263
+ 5 6674
= 6675 8
= 6674 1
+ 112 6127
+ 6126 6678
+ 127 6146
+ 6145 6680
= 6681 6166
spec 2979 6127 2980
refl 6679
law 6684
subst 6682 6678 6616 6683 6685
+ 127 6166
+ 6145 128
= 6687 6688
+ 364 8
+ 5 1963
= 6690 6691
all 6692
spec 34 112 1034
spec 6693 6126 6694
spec 6689 6127 6695
subst 6677 6679 6617 6686 6696
refl 6673
law 6698
subst 6676 6672 6617 6697 6699
+ 127 8
+ 5 128
= 6701 6702
spec 6693 1 6694
spec 6703 6260 6704
subst 6671 6673 6618 6700 6705
refl 6667
law 6707
subst 6670 6666 6618 6706 6708
+ 6506 1
+ 6148 128
= 6710 6711
+ 6639 5
+ 6713 1
= 6714 6640
all 6715
spec 23 6129 1034
spec 6716 112 6717
spec 6712 6261 6718
subst 6615 6667 6619 6709 6719
subst 6615 6619 6563 6665 6720
refl 6611
law 6722
subst 6614 6610 6563 6721 6723
+ 6507 1
+ 6147 6710
= 6725 6726
spec 6191 6130 6192
spec 6727 6261 6728
subst 6560 6611 6564 6724 6729
subst 6560 6564 6513 6609 6730
refl 6556
law 6732
subst 6559 6555 6513 6731 6733
+ 6508 1
+ 17 6725
= 6735 6736
spec 6203 6131 6204
spec 6737 6261 6738
subst 6510 6556 6514 6734 6739
subst 6510 6514 6135 6554 6740
+ 6132 4885
+ 6508 6117
= 6743 6735
= 6117 1
* 6253 1
* 6257 5
= 6747 1
* 6252 1
+ 55 6749
* 6256 5
+ 1221 6751
= 6752 1
+ 1 6749
+ 5 6751
= 6755 8
= 6751 1
* 6125 1
+ 6758 6451
* 6144 5
* 512 5
+ 6760 6761
= 6762 1
+ 6126 6451
+ 6145 6761
= 6765 6166
* 512 1
= 6767 6458
spec 66 364 1034
spec 6768 1 6769
refl 6764
law 6771
subst 6766 6451 6127 6770 6772
+ 1 6761
= 6762 6774
= 6760 1
* 127 6127
* 364 6146
= 6778 1
* 2808 364
* 6129 1
* 5 6451
= 6781 6782
spec 86 1 1034
spec 85 127 6784
spec 6783 364 6785
* 2807 364
* 1955 512
= 6788 6458
= 6451 6127
spec 66 127 1034
spec 6790 1 6791
refl 6787
law 6793
subst 6789 2807 2808 6792 6794
= 1 6788
* 1955 1
* 364 59
= 6797 6798
* 6761 1
* 512 59
= 6800 6801
all 6802
spec 86 127 1034
spec 6803 1 6804
spec 6799 364 6805
subst 6796 6787 6777 6806 6794
subst 6779 6787 6780 6795 6807
subst 6779 6780 6126 6786 6808
* 127 6451
* 364 6761
= 6811 6451
refl 6810
law 6813
subst 6812 6451 6127 6770 6814
* 6144 1
* 364 6767
= 6816 6817
spec 6803 364 6804
spec 6818 1 6819
subst 6776 6810 6777 6815 6820
subst 6776 6777 6126 6809 6821
refl 6759
law 6823
subst 6775 6758 6126 6822 6824
subst 6763 6764 6260 6773 6825
* 6256 1
+ 6816 6767
= 6827 6828
* 6408 1
* 6185 1
+ 6831 59
= 6830 6832
all 6833
spec 80 6125 1034
spec 6834 364 6835
spec 6829 1 6836
subst 6757 6759 6260 6826 6837
refl 6754
law 6839
subst 6756 6749 6260 6838 6840
+ 1 6751
= 6752 6842
refl 6750
law 6844
subst 6843 55 1 2647 6845
subst 6753 6754 6261 6841 6846
* 6257 1
+ 55 6827
= 6848 6849
spec 1349 6252 1350
spec 6850 1 6851
subst 6748 6750 6261 6847 6852
= 6117 64
subst 6854 4242 6253 6489 6120
subst 6745 6746 6261 6853 6855
refl 6742
law 6857
subst 6744 4885 6261 6856 6858
+ 1 6117
= 6123 6860
= 6114 1
= 6114 2978
= 6113 1
= 6113 70
refl 6107
law 6866
subst 6865 4242 6253 6489 6867
subst 6864 6287 6139 6330 6868
refl 6108
law 6870
subst 6863 6107 6139 6869 6871
subst 6862 6169 6132 6207 6872
+ 6108 4885
refl 6874
law 6875
subst 6861 6108 6132 6873 6876
subst 6124 6742 6505 6859 6877
subst 6124 6505 6135 6741 6878
subst 6124 6135 6101 6504 6879
subst 6116 4885 17 6122 6880
subst 6106 6108 512 6112 6881
mp 6102 6103 6882
intro 6883
mp 6099 1034 6884
intro 6885
gen 6886
mp 6093 1034 6887
intro 6888
dne 6889
mp 6090 1034 6890
intro 6891
gen 6892
mp 465 6085 6893
intro 6894
dne 6895
mp 479 6079 6896
intro 6897
intro 6898
intro 6899
gen 6900
gen 6901
gen 6902
gen 6903
gen 6904
mp 489 6072 6905
intro 6906
+ 1904 17
* 666 6908
+ 112 6909
= 6910 1
* 1 2795
* 17 112
* 1 6913
* 17 1867
* 1 6915
+ 17 6913
+ 5 6917
+ 6916 6918
+ 6914 6919
+ 6912 6920
+ 64 6921
* 5 6908
+ 6923 112
* 6924 561
+ 6925 17
= 1 6926
= 6926 1
+ 6916 6917
+ 6914 6929
+ 6912 6930
+ 64 6931
+ 6932 5
* 5 2800
* 112 127
* 5 6935
* 112 1920
* 5 6937
+ 112 6935
+ 6938 6939
+ 6936 6940
+ 6934 6941
+ 1794 6942
+ 6943 17
= 6944 1
+ 6931 5
+ 64 6946
+ 6942 17
+ 1794 6948
+ 1794 1
= 6949 6950
= 6948 1
+ 6930 5
+ 6912 6953
+ 6941 17
+ 6934 6955
+ 6934 1
= 6956 6957
= 6955 1
+ 6929 5
+ 6914 6960
+ 6940 17
+ 6936 6962
+ 6936 1
= 6963 6964
= 6962 1
+ 6917 5
+ 6916 6967
+ 6939 17
+ 6938 6969
+ 6938 1
= 6970 6971
= 6969 1
+ 5 6913
+ 17 6974
+ 112 25
+ 17 113
= 6976 6977
all 6703
spec 34 17 1034
spec 6979 5 6980
spec 6978 6913 6981
+ 6913 5
+ 17 6983
+ 6935 17
+ 112 6985
= 6986 113
+ 6935 1
+ 1 6935
= 6988 6989
spec 15 6913 1034
spec 6990 5 6991
refl 6984
law 6993
subst 6987 6983 6974 6992 6994
+ 6939 1
+ 112 6988
= 6996 6997
+ 3681 1
= 6999 6701
all 7000
spec 23 17 1034
spec 7001 6913 7002
spec 6998 5 7003
subst 6973 6984 6975 6995 7004
subst 6973 6975 6918 6982 7005
refl 6968
law 7007
subst 6972 6967 6918 7006 7008
+ 6940 1
+ 6938 6996
= 7010 7011
* 127 2032
* 17 7013
+ 7014 5
+ 7015 1
+ 7014 8
= 7016 7017
all 7018
spec 23 6916 1034
spec 7019 6917 7020
spec 7012 5 7021
subst 6966 6968 6919 7009 7022
refl 6961
law 7024
subst 6965 6960 6919 7023 7025
+ 6941 1
+ 6936 7010
= 7027 7028
* 17 6125
+ 7030 5
+ 7031 1
+ 7030 8
= 7032 7033
all 7034
spec 23 6914 1034
spec 7035 6929 7036
spec 7029 5 7037
subst 6959 6961 6920 7026 7038
refl 6954
law 7040
subst 6958 6953 6920 7039 7041
+ 6942 1
+ 6934 7027
= 7043 7044
* 112 364
* 17 7046
+ 7047 5
+ 7048 1
+ 7047 8
= 7049 7050
all 7051
spec 23 6912 1034
spec 7052 6930 7053
spec 7045 5 7054
subst 6952 6954 6921 7042 7055
refl 6947
law 7057
subst 6951 6946 6921 7056 7058
+ 6943 1
+ 1794 7043
= 7060 7061
+ 6983 1
+ 6913 8
= 7063 7064
all 7065
spec 23 64 1034
spec 7066 6931 7067
spec 7062 5 7068
subst 6945 6947 6922 7059 7069
= 6926 42
= 6925 1
+ 6914 17
+ 64 7073
* 7074 2948
+ 6936 112
+ 1794 7076
* 7077 2950
= 7078 1
+ 64 6912
+ 7080 6930
+ 1794 6934
+ 7082 1
+ 1794 6957
= 7083 7084
spec 7066 6912 7067
spec 7085 6930 7086
* 64 2948
* 7073 2948
+ 7088 7089
* 1794 2950
* 7076 2950
+ 7091 7092
= 7093 1
+ 7080 7089
+ 7082 7092
= 7096 7083
= 7092 1
+ 6914 6916
+ 7099 6917
+ 6936 6938
+ 7101 1
+ 6936 6971
= 7102 7103
spec 7035 6916 7036
spec 7104 6917 7105
* 6914 2948
* 17 2948
+ 7107 7108
* 6936 2950
* 112 2950
+ 7110 7111
= 7112 1
+ 7099 7108
+ 7101 7111
= 7115 7102
= 7111 1
+ 1001 6913
* 112 51
+ 7119 6935
= 7120 6989
spec 53 17 1034
refl 7118
law 7123
subst 7121 1001 17 7122 7124
* 112 216
+ 7119 238
= 7126 7127
* 127 8
+ 1944 2807
= 7129 7130
all 7131
spec 74 17 1034
spec 7132 51 7133
spec 7128 112 7134
subst 7117 7118 6917 7125 7135
refl 7114
law 7137
subst 7116 7108 6917 7136 7138
+ 1 7111
= 7112 7140
= 7110 1
* 6914 51
* 6914 112
+ 7143 7144
* 6936 51
* 6936 127
+ 7146 7147
= 7148 1
+ 6914 7144
+ 6936 7147
= 7151 6964
= 7147 1
* 6913 112
* 1 7154
* 6935 127
* 5 7156
= 7157 59
* 6935 1
* 112 2807
= 7159 7160
* 1944 1
* 127 59
= 7162 7163
all 7164
spec 86 17 1034
spec 7165 112 7166
spec 7161 112 7167
refl 7155
law 7169
subst 7158 7154 6915 7168 7170
* 6936 1
* 5 7159
= 7172 7173
spec 85 6913 6784
spec 7174 112 7175
subst 7153 7155 6916 7171 7176
refl 7150
law 7178
subst 7152 7144 6916 7177 7179
+ 1 7147
= 7148 7181
spec 53 6914 1034
refl 7145
law 7184
subst 7182 7143 6914 7183 7185
subst 7149 7150 7099 7180 7186
* 6936 216
+ 7146 7172
= 7188 7189
* 7030 8
* 7030 5
* 7030 1
+ 7192 7193
= 7191 7194
all 7195
spec 74 6914 1034
spec 7196 51 7197
spec 7190 112 7198
subst 7142 7145 7099 7187 7199
refl 7109
law 7201
subst 7141 7107 7099 7200 7202
subst 7113 7114 7100 7139 7203
* 7076 1
+ 7172 238
= 7205 7206
* 7031 1
+ 7193 59
= 7208 7209
all 7210
spec 80 6914 1034
spec 7211 17 7212
spec 7207 2948 7213
subst 7098 7109 7100 7204 7214
subst 7098 7100 6930 7106 7215
refl 7095
law 7217
subst 7097 7089 6930 7216 7218
+ 1 7092
= 7093 7220
= 7091 1
* 64 51
* 64 112
+ 7223 7224
* 1794 51
* 1794 127
+ 7226 7227
= 7228 1
+ 64 7224
+ 1794 7227
= 7231 6950
* 1794 1
* 5 70
= 7233 7234
spec 85 5 6784
spec 7235 112 7236
refl 7230
law 7238
subst 7232 7224 6912 7237 7239
+ 1 7227
= 7228 7241
spec 53 64 1034
refl 7225
law 7244
subst 7242 7223 64 7243 7245
subst 7229 7230 7080 7240 7246
* 1794 216
+ 7226 7233
= 7248 7249
* 6913 8
* 6913 5
* 6913 1
+ 7252 7253
= 7251 7254
all 7255
spec 74 64 1034
spec 7256 51 7257
spec 7250 112 7258
subst 7222 7225 7080 7247 7259
refl 7090
law 7261
subst 7221 7088 7080 7260 7262
subst 7094 7095 7081 7219 7263
* 7077 1
+ 7233 7205
= 7265 7266
* 6983 1
+ 7253 59
= 7268 7269
all 7270
spec 80 64 1034
spec 7271 7073 7272
spec 7267 2948 7273
subst 7079 7090 7081 7264 7274
subst 7079 7081 6932 7087 7275
* 7074 283
* 7077 561
= 7278 7265
refl 7277
law 7280
subst 7279 283 2948 3001 7281
* 1 561
= 6925 7283
= 6924 1
+ 64 6914
+ 7286 17
+ 1794 6936
+ 7288 1
+ 1794 6964
= 7289 7290
spec 7066 6914 7067
spec 7291 17 7292
= 6924 3889
= 6923 1
* 1 6974
* 5 25
+ 1794 59
= 7297 7298
spec 73 5 3325
spec 7299 6913 7300
= 6923 59
= 6908 1
= 6908 42
spec 2809 17 2810
refl 445
law 7306
subst 7304 348 6913 7305 7307
subst 7303 6983 6974 6992 7308
refl 448
law 7310
subst 7302 445 6974 7309 7311
subst 7295 7296 7286 7301 7312
refl 449
law 7314
subst 7294 448 7286 7313 7315
subst 7285 7287 7074 7293 7316
refl 450
law 7318
subst 7284 449 7074 7317 7319
subst 7072 7277 7075 7282 7320
subst 7072 7075 6932 7276 7321
refl 451
law 7323
subst 7071 450 6932 7322 7324
subst 6928 6933 6922 7070 7325
subst 6927 451 6922 7326 7324
+ 6916 6974
+ 6914 7328
+ 6912 7329
+ 64 7330
+ 17 7331
+ 17 6935
+ 6938 7333
+ 6936 7334
+ 6934 7335
+ 1794 7336
+ 112 7337
= 7338 1
+ 17 7330
+ 64 7340
+ 112 7336
+ 1794 7342
= 7343 6950
= 7342 1
+ 17 7329
+ 6912 7346
+ 112 7335
+ 6934 7348
= 7349 6957
= 7348 1
+ 17 7328
+ 6914 7352
+ 112 7334
+ 6936 7354
= 7355 6964
= 7354 1
+ 6916 6975
+ 112 7333
+ 6938 7359
= 7360 6971
refl 7358
law 7362
subst 7361 6975 6918 6982 7363
+ 112 6971
+ 6938 113
= 7365 7366
spec 6979 6916 6980
spec 7367 6974 7368
subst 7357 7358 6919 7364 7369
refl 7353
law 7371
subst 7356 7352 6919 7370 7372
+ 112 6964
+ 6936 113
= 7374 7375
spec 6979 6914 6980
spec 7376 7328 7377
subst 7351 7353 6920 7373 7378
refl 7347
law 7380
subst 7350 7346 6920 7379 7381
+ 112 6957
+ 6934 113
= 7383 7384
spec 6979 6912 6980
spec 7385 7329 7386
subst 7345 7347 6921 7382 7387
refl 7341
law 7389
subst 7344 7340 6921 7388 7390
+ 112 6950
+ 1794 113
= 7392 7393
spec 6979 64 6980
spec 7394 7330 7395
subst 7339 7341 6922 7391 7396
= 6910 113
= 6909 1
* 1 112
+ 1 7400
+ 51 7401
* 7402 6974
* 5 127
+ 5 7404
+ 51 7405
* 7406 7333
= 7407 1
+ 6912 7099
+ 64 7409
+ 6974 7410
+ 6934 7101
+ 1794 7412
+ 7333 7413
= 7414 1
+ 6916 6913
+ 6914 7416
+ 6912 7417
+ 64 7418
+ 5 7419
+ 6938 6935
+ 6936 7421
+ 6934 7422
+ 1794 7423
+ 17 7424
= 7425 1
+ 5 7418
+ 64 7427
+ 17 7423
+ 1794 7429
= 7430 6950
= 7429 1
+ 5 7417
+ 6912 7433
+ 17 7422
+ 6934 7435
= 7436 6957
= 7435 1
+ 5 7416
+ 6914 7439
+ 17 7421
+ 6936 7441
= 7442 6964
+ 17 6971
+ 6938 25
= 7444 7445
spec 6536 6916 6537
spec 7446 6913 7447
refl 7440
law 7449
subst 7443 7439 7328 7448 7450
+ 17 6964
+ 6936 25
= 7452 7453
spec 6536 6914 6537
spec 7454 7416 7455
subst 7438 7440 7329 7451 7456
refl 7434
law 7458
subst 7437 7433 7329 7457 7459
+ 17 6957
+ 6934 25
= 7461 7462
spec 6536 6912 6537
spec 7463 7417 7464
subst 7432 7434 7330 7460 7465
refl 7428
law 7467
subst 7431 7427 7330 7466 7468
+ 17 6950
+ 1794 25
= 7470 7471
spec 6536 64 6537
spec 7472 7418 7473
subst 7426 7428 7331 7469 7474
+ 6913 7410
+ 5 7476
+ 6935 7413
+ 17 7478
= 7479 25
= 7478 1
+ 6913 7409
+ 64 7482
+ 6935 7412
+ 1794 7484
= 7485 6950
= 7484 1
+ 6913 7099
+ 6912 7488
+ 6935 7101
+ 6934 7490
= 7491 6957
= 7490 1
+ 6913 6916
+ 6914 7494
+ 6935 6938
+ 6936 7496
= 7497 6964
spec 6990 6916 6991
refl 7495
law 7500
subst 7498 7494 7416 7499 7501
+ 6935 6964
+ 6936 6988
= 7503 7504
+ 6125 8
+ 6125 1
+ 5 7507
= 7506 7508
all 7509
spec 34 6913 1034
spec 7510 6914 7511
spec 7505 6916 7512
subst 7493 7495 7417 7502 7513
refl 7489
law 7515
subst 7492 7488 7417 7514 7516
+ 6935 6957
+ 6934 6988
= 7518 7519
spec 7510 6912 7511
spec 7520 7099 7521
subst 7487 7489 7418 7517 7522
refl 7483
law 7524
subst 7486 7482 7418 7523 7525
+ 6935 6950
+ 1794 6988
= 7527 7528
spec 7510 64 7511
spec 7529 7409 7530
subst 7481 7483 7419 7526 7531
refl 7477
law 7533
subst 7480 7476 7419 7532 7534
+ 7333 1
+ 17 6988
= 7536 7537
spec 6203 6913 6204
spec 7538 7410 7539
subst 7415 7477 7420 7535 7540
subst 7415 7420 7331 7475 7541
* 51 6974
* 7401 6974
+ 7543 7544
* 51 7333
* 7405 7333
+ 7546 7547
= 7548 1
+ 6974 7544
+ 7333 7547
= 7551 7536
= 7547 1
+ 6912 6916
+ 7286 7554
+ 6934 6938
+ 7288 7556
= 7557 1
+ 6914 7554
+ 64 7559
+ 6936 7556
+ 1794 7561
= 7562 6950
+ 6936 6957
+ 6934 6964
= 7564 7565
+ 7030 1
+ 5 7567
= 7033 7568
all 7569
spec 34 6914 1034
spec 7570 6912 7571
spec 7566 6916 7572
refl 7560
law 7574
subst 7563 7559 7409 7573 7575
spec 7291 7554 7292
subst 7558 7560 7410 7576 7577
* 7400 6974
+ 7296 7579
* 5 7333
* 7404 7333
+ 7581 7582
= 7583 1
+ 7286 7579
+ 7288 7582
= 7586 7289
= 7582 1
* 7400 5
* 7400 6913
+ 7589 7590
* 7404 17
* 7404 6935
+ 7592 7593
= 7594 1
+ 6912 7590
+ 6934 7593
= 7597 6957
= 7593 1
* 112 6913
* 1 7600
* 127 6935
* 5 7602
= 7603 59
= 7602 1
* 348 112
* 1904 127
= 7607 2808
refl 7606
law 7609
subst 7608 348 6913 7305 7610
= 1 7607
* 1904 1
* 127 238
= 7613 7614
all 6799
spec 86 112 1034
spec 7616 17 7617
spec 7615 112 7618
subst 7612 7606 7600 7619 7610
subst 7605 7606 7154 7611 7620
subst 7605 7154 6915 7168 7621
refl 7601
law 7623
subst 7604 7600 6915 7622 7624
* 7404 1
* 5 2807
= 7626 7627
spec 85 112 6784
spec 7628 6913 7629
subst 7599 7601 6916 7625 7630
refl 7596
law 7632
subst 7598 7590 6916 7631 7633
+ 1 7593
= 7594 7635
= 7592 1
* 1 148
* 5 146
= 7639 59
refl 7638
law 7641
subst 7640 148 2795 2811 7642
spec 7628 5 7629
subst 7637 7638 6912 7643 7644
refl 7591
law 7646
subst 7636 7589 6912 7645 7647
subst 7595 7596 7554 7634 7648
* 7404 25
+ 7592 7626
= 7650 7651
* 17 364
* 7653 8
* 7653 5
* 7653 1
+ 7655 7656
= 7654 7657
all 7658
spec 74 7400 1034
spec 7659 5 7660
spec 7652 6913 7661
subst 7588 7591 7554 7649 7662
refl 7585
law 7664
subst 7587 7579 7554 7663 7665
+ 1 7582
= 7583 7667
refl 7580
law 7669
subst 7668 7296 7286 7301 7670
subst 7584 7585 7555 7666 7671
* 7405 1
+ 59 7626
= 7673 7674
spec 79 7400 6368
spec 7675 6974 7676
subst 7553 7580 7555 7672 7677
subst 7553 7555 7410 7578 7678
refl 7550
law 7680
subst 7552 7544 7410 7679 7681
+ 1 7547
= 7548 7683
= 7546 1
* 51 6913
+ 1221 7686
* 51 6935
+ 2599 7688
= 7689 1
+ 5 7686
+ 17 7688
= 7692 25
spec 56 6913 1034
refl 7691
law 7695
subst 7693 7686 6913 7694 7696
+ 1 7688
= 7689 7698
refl 7687
law 7700
subst 7699 1221 5 2964 7701
subst 7690 7691 6974 7697 7702
* 51 25
+ 2599 55
= 7704 7705
spec 1224 5 1225
spec 7706 6913 7707
subst 7685 7687 6974 7703 7708
refl 7545
law 7710
subst 7684 7543 6974 7709 7711
subst 7549 7550 7411 7682 7712
* 7406 1
+ 55 7673
= 7714 7715
spec 1349 7401 1350
spec 7716 6974 7717
subst 7408 7545 7411 7713 7718
subst 7408 7411 7331 7542 7719
* 7402 445
* 7406 6908
= 7722 7714
refl 7721
law 7724
subst 7723 445 6974 7309 7725
* 1 6908
= 6909 7727
= 666 1
+ 7401 51
+ 7405 51
= 7731 1
+ 51 7400
+ 1 7733
+ 5 216
= 7735 1324
spec 34 1 1034
spec 33 51 7737
spec 7736 7400 7738
+ 7400 51
+ 1 7740
+ 7404 51
+ 5 7742
= 7743 8
+ 7404 1
+ 1 7404
= 7745 7746
spec 15 7400 1034
spec 7747 51 7748
refl 7741
law 7750
subst 7744 7740 7733 7749 7751
+ 7405 1
+ 5 7745
= 7753 7754
spec 22 7400 6246
spec 7755 51 7756
subst 7732 7741 7734 7752 7757
subst 7732 7734 7402 7739 7758
s 7401
= 1 7731
+ 7401 0
s 7762
+ 7405 0
s 7764
= 7765 193
add0 7401
law 7767
refl 7763
law 7769
subst 7766 7762 7401 7768 7770
addS 7401 0
law 7772
subst 7732 7763 7760 7771 7773
refl 7730
law 7775
subst 7761 7730 7760 7774 7776
= 666 193
= 568 1
* 2948 1
* 2950 5
= 7781 1
+ 55 238
+ 1221 1944
= 7784 1
+ 1 238
+ 5 1944
= 7787 8
spec 2809 1 2810
refl 7786
law 7790
subst 7788 238 7400 7789 7791
+ 1 1944
= 7784 7793
refl 7783
law 7795
subst 7794 55 1 2647 7796
subst 7785 7786 7401 7792 7797
spec 2971 1 2972
subst 7782 7783 7401 7798 7799
= 568 64
refl 288
law 7802
subst 7801 283 2948 3001 7803
subst 7779 7780 7401 7800 7804
refl 444
law 7806
subst 7778 288 7401 7805 7807
subst 7729 7760 7730 7777 7808
subst 7729 7730 7402 7759 7809
refl 446
law 7811
subst 7728 444 7402 7810 7812
subst 7399 7721 7403 7726 7813
subst 7399 7403 7331 7720 7814
refl 447
law 7816
subst 7398 446 7331 7815 7817
subst 6911 7332 6922 7397 7818
subst 6911 6922 451 7327 7819
gen 7820
gen 7821
gen 7822
gen 7823
mp 456 6907 7824
intro 7825
imp 423 5649
all 7827
imp 7828 89
all 7829
imp 7830 89
imp 204 7831
all 7832
spec 7832 1 1034
mp 92 7834 2706
intro 7835
imp 287 5649
all 7837
imp 7838 89
all 7839
imp 7840 89
imp 379 7841
imp 7832 7842
all 7843
= 7 0
imp 7845 89
all 7846
imp 7847 89
imp 7848 434
all 7849
imp 7850 89
all 7851
imp 7852 89
imp 97 7853
ind 7832
* 6 112
s 7856
* 7857 1
* 303 0
s 7859
= 7858 7860
imp 7861 89
all 7862
imp 7863 89
imp 7848 7864
all 7865
spec 7851 0 1034
spec 181 1 1034
imp 97 186
imp 4142 7869
spec 2614 0 2616
spec 7870 1 7871
mp 7848 7872 1034
mp 97 7873 1786
mp 180 7868 7874
intro 7875
dne 7876
intro 7877
gen 7878
mp 7866 7867 7879
intro 7880
intro 7881
mp 7854 7855 7882
spec 4844 5 4845
mp 102 7884 4847
mp 379 7885 1034
mp 204 1034 7886
= 7 561
imp 7888 89
all 7889
imp 7890 89
* 4277 17
s 7892
= 5659 7893
imp 7894 89
all 7895
imp 7896 89
imp 7891 7897
all 7898
imp 7899 89
all 7900
imp 7901 89
* 384 5
= 7903 5864
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
all 7908
* 514 5
= 7910 5875
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
all 7915
imp 7916 89
imp 1737 7917
imp 2055 7918
imp 4275 7919
imp 4268 7920
imp 3775 4325
imp 229 7922
all 7923
* 685 5
s 5900
= 7925 7926
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
imp 379 7933
imp 4406 7934
imp 7924 7935
imp 4321 7936
all 7937
= 216 519
imp 7939 89
all 7940
imp 7941 89
= 59 690
imp 7943 89
all 7944
imp 7945 89
imp 363 7946
imp 229 7947
all 7948
* 3547 5
* 4498 1
s 7951
= 7950 7952
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
imp 379 7959
imp 375 7960
imp 7949 7961
imp 7942 7962
all 7963
all 7964
spec 400 112 1034
spec 7965 17 7966
spec 7938 17 7967
spec 7921 5 7968
mp 359 7969 1034
mp 371 7970 1034
mp 2051 7971 2092
mp 1694 7972 1034
= 7 563
imp 7974 89
all 7975
imp 7976 89
* 6008 17
s 7978
= 6040 7979
imp 7980 89
all 7981
imp 7982 89
imp 7977 7983
all 7984
imp 7985 89
all 7986
imp 7987 89
= 7 1508
imp 7989 89
all 7990
imp 7991 89
* 4594 1
* 4625 17
s 7994
= 7993 7995
imp 7996 89
all 7997
imp 7998 89
imp 7992 7999
all 8000
imp 8001 89
all 8002
imp 8003 89
* 127 7979
+ 8005 17
* 6008 8006
s 8007
= 6040 8008
imp 8009 89
all 8010
imp 8011 89
imp 7977 8012
all 8013
* 17 5864
+ 8015 1
spec 8002 8016 1034
* 3547 1
= 8018 5
imp 8019 89
all 8020
imp 8021 89
s 6117
* 5708 8023
* 112 8023
+ 8025 5
* 4277 8026
s 8027
= 1 8008
* 6008 1
s 8030
* 127 8031
+ 8032 1
* 6008 8033
s 8034
* 6010 8031
= 8035 8036
* 4625 1
s 8038
* 5 8039
+ 8040 1
* 4625 8041
s 8042
* 4625 5
s 8044
* 8045 8039
= 8043 8046
all 8047
spec 411 4277 1034
spec 8048 112 8049
spec 8037 5 8050
refl 8028
law 8052
subst 8029 8028 8024 8051 8053
= 1 127
imp 8055 89
* 6010 7979
= 6040 8057
imp 8058 89
all 8059
imp 8060 89
* 4625 364
s 8062
= 8018 8063
imp 8064 89
all 8065
imp 8066 89
* 8063 5
= 8018 8068
imp 8069 89
all 8070
imp 8071 89
imp 8067 8072
= 5960 17
imp 8074 89
all 8075
imp 8076 89
= 5960 69
imp 8078 89
all 8079
imp 8080 89
imp 8077 8081
all 8082
* 193 512
s 8084
spec 249 8085 1034
spec 8083 5708 8086
spec 8073 8023 8087
= 7 364
imp 8089 89
all 8090
imp 8091 89
= 7993 8063
imp 8093 89
all 8094
imp 8095 89
imp 6037 8096
spec 8097 1 1034
spec 209 127 2314
spec 252 1 1034
spec 251 127 8100
mp 7977 8101 1034
mp 3583 8099 8102
mp 8056 8103 1034
mp 8092 8098 8104
mp 6044 8088 8105
mp 8061 1034 8106
intro 8107
* 4625 112
s 8109
* 8063 8110
= 7993 8111
imp 8112 89
all 8113
imp 8114 89
subst 800 1 127 1034 1848
* 1508 690
s 8117
* 8118 1
= 8119 5
imp 8120 89
all 8121
imp 8122 89
* 8023 5708
= 1 8057
* 6010 1
* 1 6010
= 8126 8127
spec 66 5708 1034
spec 8128 8023 8129
refl 8024
law 8131
subst 8125 8024 8124 8130 8132
* 563 519
s 8134
* 8135 1
= 8136 7979
imp 8137 89
all 8138
imp 8139 89
= 8119 8110
imp 8141 89
all 8142
imp 8143 89
* 8110 5
= 8119 8145
imp 8146 89
all 8147
imp 8148 89
imp 8144 8149
* 3040 1130
s 8151
* 8152 1
= 8153 17
imp 8154 89
all 8155
imp 8156 89
= 8153 69
imp 8158 89
all 8159
imp 8160 89
imp 8157 8161
all 8162
* 561 512
s 8164
spec 249 8165 1034
spec 8163 8023 8166
spec 8150 5708 8167
* 8165 17
= 8169 8023
spec 8138 17 1034
mp 8170 8171 1034
intro 8172
mp 8140 8168 8173
subst 8123 8124 8024 8133 8174
subst 8115 127 1 8116 8175
mp 8061 1034 8176
intro 8177
mp 8056 8108 8178
intro 8179
dne 8180
subst 8022 8024 8028 8054 8181
intro 8182
gen 8183
mp 8014 8017 8184
intro 8185
mp 8004 1034 8186
intro 8187
gen 8188
mp 7906 1034 8189
intro 8190
dne 8191
mp 7988 1034 8192
intro 8193
gen 8194
mp 7909 7973 8195
intro 8196
dne 8197
mp 7902 1034 8198
intro 8199
gen 8200
mp 7830 7887 8201
intro 8202
dne 8203
intro 8204
intro 8205
gen 8206
mp 7844 7883 8207
mp 7833 7836 8208
intro 8209
intro 8210
gen 8211
gen 8212
mp 443 7826 8213
intro 8214
* 17 2761
+ 8216 5
* 112 8217
s 8218
= 8219 1
* 5 893
* 1 8221
+ 1797 1794
+ 8222 8223
+ 51 8224
s 348
* 8226 2761
= 1 8227
= 8227 1
+ 51 1794
+ 51 1797
* 8230 8231
+ 51 6913
* 8233 2796
= 8234 1
+ 8222 1794
+ 8231 8236
* 5 6915
+ 8238 6913
+ 2796 8239
= 8240 1
+ 1797 8236
+ 51 8242
+ 2795 8239
+ 51 8244
= 8245 216
+ 8238 1
+ 2795 8247
+ 2795 1
+ 8238 8249
= 8248 8250
+ 2800 8
+ 5 2801
= 8252 8253
all 8254
spec 34 1797 1034
spec 8255 8222 8256
spec 8251 1794 8257
refl 8243
law 8259
subst 8246 8242 8224 8258 8260
+ 2796 1
+ 51 8249
= 8262 8263
spec 1326 1797 1327
spec 8264 8236 8265
subst 8241 8243 8225 8261 8266
* 51 8231
* 1794 8231
+ 8268 8269
* 51 2796
* 6913 2796
+ 8271 8272
= 8273 1
+ 8231 8269
+ 2796 8272
= 8276 8262
= 8272 1
+ 1794 8222
+ 6913 1
+ 1 6913
= 8280 8281
spec 15 1794 1034
spec 8282 8222 8283
* 1794 1797
+ 7226 8285
* 6913 51
* 6913 2795
+ 8287 8288
= 8289 1
+ 1794 8285
+ 6913 8288
= 8292 8280
= 8288 1
* 1 893
* 5 8295
* 5 1867
* 17 8297
= 8298 1
* 64 893
spec 7235 893 7236
* 59 893
* 69 1867
* 1 1867
= 8303 8304
refl 8302
law 8306
subst 8305 59 64 1800 8307
= 1 8303
* 148 1
* 112 59
= 8310 8311
all 8312
spec 86 5 1034
spec 8313 1 8314
spec 84 893 8315
subst 8309 8302 8296 8316 8307
subst 8299 8302 8300 8308 8317
subst 8299 8300 8222 8301 8318
* 17 1797
* 5 8320
* 112 2795
* 17 8322
= 8323 70
= 8322 1
* 1797 17
* 2795 1
* 5 238
= 8327 8328
spec 85 17 6784
spec 8329 17 8330
* 70 17
* 148 112
= 8333 7400
= 238 7400
spec 66 17 1034
spec 8335 1 8336
refl 8332
law 8338
subst 8334 70 1797 8337 8339
= 1 8333
spec 7165 1 7166
spec 8312 17 8342
subst 8341 8332 8320 8343 8339
subst 8325 8332 8326 8340 8344
subst 8325 8326 8295 8331 8345
refl 8321
law 8347
subst 8324 8320 8295 8346 8348
* 17 238
= 7253 8350
spec 8313 17 8314
spec 8351 1797 8352
subst 8294 8321 8296 8349 8353
subst 8294 8296 8222 8319 8354
refl 8291
law 8356
subst 8293 8285 8222 8355 8357
+ 1 8288
= 8289 8359
spec 53 1794 1034
refl 8286
law 8362
subst 8360 7226 1794 8361 8363
subst 8290 8291 8279 8358 8364
* 6913 216
+ 8287 7253
= 8366 8367
* 6935 8
* 6935 5
+ 8370 7159
= 8369 8371
all 8372
spec 74 1794 1034
spec 8373 51 8374
spec 8368 1797 8375
subst 8278 8286 8279 8365 8376
subst 8278 8279 8236 8284 8377
refl 8275
law 8379
subst 8277 8269 8236 8378 8380
+ 1 8272
= 8273 8382
= 8271 1
* 51 1797
+ 723 8385
* 51 2795
+ 723 8387
= 8388 1
+ 51 8385
+ 51 8387
= 8391 216
spec 56 1797 1034
refl 8390
law 8394
subst 8392 8385 1797 8393 8395
+ 1 8387
= 8388 8397
refl 8386
law 8399
subst 8398 723 51 1207 8400
subst 8389 8390 8231 8396 8401
spec 1219 1797 1226
subst 8384 8386 8231 8402 8403
refl 8270
law 8405
subst 8383 8268 8231 8404 8406
subst 8274 8275 8237 8381 8407
* 8233 1
+ 55 7253
= 8409 8410
spec 1349 1794 1350
spec 8411 8231 8412
subst 8235 8270 8237 8408 8413
subst 8235 8237 8225 8267 8414
* 8230 402
* 8233 2761
= 8417 8409
= 2761 1
+ 1797 51
+ 1 2795
= 8249 8421
spec 15 1797 1034
spec 8422 51 8423
s 1797
= 1 2799
= 2799 1
+ 1797 0
s 8428
= 2822 193
add0 1797
law 8431
refl 8429
law 8433
subst 8430 8428 1797 8432 8434
addS 1797 0
law 8436
subst 8427 8429 8425 8435 8437
refl 8420
law 8439
subst 8426 8420 8425 8438 8440
= 2761 193
refl 402
law 8443
subst 8442 70 1797 8337 8444
subst 8419 8425 8420 8441 8445
subst 8419 8420 8231 8424 8446
refl 8416
law 8448
subst 8418 402 8231 8447 8449
* 1 2761
= 8227 8451
= 8226 1
+ 1794 51
spec 8282 51 8283
s 1794
+ 6913 51
= 1 8457
= 8457 1
+ 1794 0
s 8460
+ 6913 0
s 8462
= 8463 193
add0 1794
law 8465
refl 8461
law 8467
subst 8464 8460 1794 8466 8468
addS 1794 0
law 8470
subst 8459 8461 8456 8469 8471
refl 8454
law 8473
subst 8458 8454 8456 8472 8474
= 8226 193
spec 8335 5 8336
refl 407
law 8478
subst 8476 69 1794 8477 8479
subst 8453 8456 8454 8475 8480
subst 8453 8454 8230 8455 8481
refl 408
law 8483
subst 8452 407 8230 8482 8484
subst 8229 8416 8232 8450 8485
subst 8229 8232 8225 8415 8486
subst 8228 408 8225 8487 8484
+ 8224 51
+ 2795 6913
+ 8238 8490
+ 8491 51
= 8492 1
+ 51 8223
+ 8222 8494
+ 8238 216
+ 51 8247
= 8496 8497
* 17 6937
+ 8499 8
+ 8499 1
+ 5 8501
= 8500 8502
all 8503
spec 34 8222 1034
spec 8504 51 8505
spec 8498 8223 8506
+ 8223 51
+ 8222 8508
+ 8490 51
+ 8238 8510
= 8511 8247
= 8510 1
+ 1797 8230
+ 2795 216
= 8515 8263
spec 8255 51 8256
spec 8516 1794 8517
+ 1797 8454
+ 2795 8457
= 8520 8249
refl 8519
law 8522
subst 8521 8454 8230 8455 8523
+ 8490 1
+ 2795 8280
= 8525 8526
+ 2800 5
+ 8528 1
= 8529 8252
all 8530
spec 23 1797 1034
spec 8531 1794 8532
spec 8527 51 8533
subst 8513 8519 8514 8524 8534
subst 8513 8514 8494 8518 8535
refl 8509
law 8537
subst 8512 8508 8494 8536 8538
+ 8491 1
+ 8238 8525
= 8540 8541
+ 8499 5
+ 8543 1
= 8544 8500
all 8545
spec 23 8222 1034
spec 8546 8223 8547
spec 8542 51 8548
subst 8493 8509 8495 8539 8549
subst 8493 8495 8225 8507 8550
s 8224
= 1 8492
+ 8224 0
s 8554
+ 8491 0
s 8556
= 8557 193
add0 8224
law 8559
refl 8555
law 8561
subst 8558 8554 8224 8560 8562
addS 8224 0
law 8564
subst 8493 8555 8552 8563 8565
refl 8489
law 8567
subst 8553 8489 8552 8566 8568
= 8219 193
= 8218 1
* 1 1794
+ 8572 5
+ 1 8573
* 17 8574
* 5 6913
+ 8576 17
+ 5 8577
* 112 8578
= 8579 1
* 17 8573
+ 70 8581
* 112 8577
+ 148 8583
= 8584 1
+ 1797 8581
+ 2795 8583
= 8587 8249
= 8583 1
* 17 8572
+ 8590 69
* 112 8576
+ 8592 348
= 8593 1
+ 8222 69
+ 8238 348
= 8596 8247
refl 8595
law 8598
subst 8597 69 1794 8477 8599
+ 1 348
= 8593 8601
= 8592 1
* 17 1794
* 1 8604
* 5 7600
= 8606 59
= 7600 1
* 1794 17
spec 8351 17 8352
* 69 17
= 7606 7400
refl 8611
law 8613
subst 8612 69 1794 8477 8614
= 1 7606
* 348 1
* 112 70
= 8617 8618
spec 7165 5 7166
spec 8619 17 8620
subst 8616 8611 8604 8621 8614
subst 8608 8611 8609 8615 8622
subst 8608 8609 8221 8610 8623
refl 8605
law 8625
subst 8607 8604 8221 8624 8626
* 1797 1794
spec 8329 1794 8330
* 70 1794
* 148 6913
= 8631 6914
refl 8630
law 8633
subst 8632 70 1797 8337 8634
= 1 8631
spec 8312 1794 8342
subst 8636 8630 8590 8637 8634
subst 8603 8630 8628 8635 8638
subst 8603 8628 8605 8629 8639
subst 8603 8605 8222 8627 8640
refl 8591
law 8642
subst 8602 8590 8222 8641 8643
subst 8594 8595 8236 8600 8644
+ 8576 1
* 112 8646
+ 8592 238
= 8647 8648
spec 7132 8572 7133
spec 8649 5 8650
subst 8589 8591 8236 8645 8651
refl 8586
law 8653
subst 8588 8581 8236 8652 8654
+ 1 8583
= 8584 8656
refl 8582
law 8658
subst 8657 70 1797 8337 8659
subst 8585 8586 8242 8655 8660
spec 7132 1 7133
spec 6311 8573 8662
subst 8580 8582 8242 8661 8663
subst 8580 8242 8224 8258 8664
= 8218 238
= 8217 1
+ 8573 1
+ 8577 5
= 8669 1
+ 8572 13
+ 8576 8
+ 5 8646
= 8672 8673
* 17 6935
+ 8675 8
+ 8675 1
+ 5 8677
= 8676 8678
all 8679
spec 34 8572 1034
spec 8680 1 8681
spec 8674 5 8682
+ 8572 8
+ 8576 18
= 8685 8646
refl 8684
law 8687
subst 8686 8 13 6494 8688
+ 8577 1
+ 8576 25
= 8690 8691
+ 8675 5
+ 8693 1
= 8694 8676
all 8695
spec 23 8572 1034
spec 8696 5 8697
spec 8692 1 8698
subst 8670 8684 8671 8689 8699
subst 8670 8671 8574 8683 8700
= 8217 13
= 8216 1
* 5 8231
* 17 2796
= 8705 1
+ 5 8572
spec 5622 8572 5623
* 5 1797
+ 3314 8709
* 17 2795
+ 1001 8711
= 8712 1
+ 5 8709
+ 17 8711
= 8715 25
= 8711 1
* 64 17
spec 7235 17 7236
* 59 17
* 69 112
= 8721 7400
refl 8720
law 8723
subst 8722 59 64 1800 8724
= 1 8721
spec 84 17 8315
subst 8726 8720 8709 8727 8724
subst 8717 8720 8718 8725 8728
subst 8717 8718 8572 8719 8729
refl 8714
law 8731
subst 8716 8709 8572 8730 8732
+ 1 8711
= 8712 8734
refl 8710
law 8736
subst 8735 3314 5 1850 8737
subst 8713 8714 8707 8733 8738
spec 6327 1797 6328
subst 8706 8710 8707 8739 8740
subst 8706 8707 8573 8708 8741
= 8216 70
refl 403
law 8744
subst 8743 402 8231 8447 8745
subst 8703 8704 8573 8742 8746
refl 404
law 8748
subst 8702 403 8573 8747 8749
subst 8667 8668 8574 8701 8750
refl 405
law 8752
subst 8666 404 8574 8751 8753
subst 8571 8575 8224 8665 8754
refl 406
law 8756
subst 8570 405 8224 8755 8757
subst 8220 8552 8489 8569 8758
subst 8220 8489 8225 8551 8759
subst 8220 8225 408 8488 8760
gen 8761
gen 8762
gen 8763
mp 412 8215 8764
intro 8765
* 3960 5
* 8165 1
s 8768
= 8767 8769
imp 8770 89
all 8771
imp 8772 89
imp 8773 89
all 8774
imp 8775 89
= 58 364
imp 8777 89
all 8778
spec 4274 193 1034
spec 220 1 1034
mp 220 8780 8781
imp 635 186
imp 4109 8783
spec 2614 17 2616
spec 8784 112 8785
+ 193 5
= 8787 17
spec 421 5 1034
+ 6 17
= 8790 1
+ 51 13
+ 168 5
= 1 8793
= 8793 1
+ 51 17
+ 8796 5
= 8797 1
+ 51 18
= 8799 216
refl 1324
law 8801
subst 8800 8 13 6494 8802
+ 8796 1
+ 51 25
= 8804 8805
spec 1326 5 1327
spec 8806 1 8807
subst 8798 1324 8792 8803 8808
= 8793 13
= 168 1
spec 5622 51 5623
+ 17 51
= 1 8813
= 8813 1
+ 17 0
s 8816
= 8817 193
add0 5
law 8819
refl 2633
law 8821
subst 8818 2632 5 8820 8822
addS 5 0
law 8824
subst 8815 2633 6 8823 8825
refl 2628
law 8827
subst 8814 2628 6 8826 8828
subst 8811 2628 1322 8812 8829
refl 7
law 8831
subst 8810 6 1322 8830 8832
subst 8795 1323 8792 8809 8833
subst 8794 7 8792 8834 8832
+ 216 5
spec 1325 5 3301
= 8790 42
refl 8787
law 8839
subst 8838 193 216 2654 8840
subst 8791 8836 8792 8837 8841
subst 8791 8792 7 8835 8842
subst 8791 7 17 1034 8843
mp 8788 8789 8844
intro 8845
mp 423 8786 8846
mp 1943 8847 1034
mp 1737 8782 8848
* 4432 5
s 8136
= 8850 8851
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
* 3960 1
* 3959 3959
* 3959 8860
s 8861
= 8859 8862
imp 8863 89
all 8864
= 216 3959
imp 8866 89
all 8867
imp 8868 89
spec 346 380 1034
= 216 568
imp 8871 89
all 8872
imp 8873 89
imp 229 8874
imp 5811 8875
spec 236 168 1034
spec 8876 364 8877
mp 5807 8878 5842
mp 4321 8879 1034
mp 8869 8870 8880
* 563 690
s 8882
* 8883 5
s 8119
= 8884 8885
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
all 8890
imp 8891 89
* 561 4431
* 2250 8893
+ 8894 5
* 4432 8895
= 8896 8851
imp 8897 89
all 8898
imp 8899 89
* 283 3959
* 2760 8901
+ 8902 1
spec 8890 8903 1034
* 3960 8903
* 8165 8902
s 8906
= 8905 8907
spec 8898 8902 1034
= 8896 1
* 3960 8902
+ 8911 8859
* 4432 8894
+ 8913 8850
= 8914 1
+ 8911 8862
* 4431 4431
* 4431 8917
s 8918
+ 8913 8919
= 8920 1
* 513 8902
s 8922
+ 8911 8923
* 1099 8894
s 8925
+ 8913 8926
= 8927 1
+ 3960 513
* 8929 8902
s 8930
+ 4432 1099
* 8932 8894
s 8933
* 1 8894
s 8935
= 8934 8936
= 1 8135
= 8135 1
+ 283 168
* 8940 512
s 8941
+ 561 283
* 8943 519
s 8944
= 8945 1
+ 3959 513
s 8947
= 1 8932
+ 4432 1
+ 4431 1
s 8951
= 8950 8952
spec 11 3959 1034
spec 8953 513 8954
refl 8929
law 8956
subst 8949 8929 8948 8955 8957
= 8945 193
* 8943 1
+ 571 288
= 8960 8961
+ 563 5
* 8963 1
+ 5074 59
= 8964 8965
all 8966
spec 80 283 1034
spec 8967 168 8968
spec 8962 512 8969
refl 8942
law 8971
subst 8959 8941 8947 8970 8972
subst 8946 8948 8929 8958 8973
* 1 519
s 8975
= 8135 8976
+ 283 17
s 8978
= 1 8943
addS 283 17
law 8981
refl 8940
law 8983
subst 8980 8940 8979 8982 8984
= 563 193
+ 561 112
= 1 8987
refl 8978
law 8989
subst 8988 8978 127 1034 8990
refl 561
law 8992
subst 8986 127 8978 8991 8993
subst 6460 8979 8940 8985 8994
refl 8165
law 8996
subst 8977 561 8940 8995 8997
subst 8939 8942 8929 8974 8998
subst 8938 8165 8929 8999 8997
refl 8931
law 9001
subst 8937 8929 8165 9000 9002
+ 8911 8922
s 9004
+ 8913 8925
s 9006
= 9007 193
= 1 8933
* 8932 1
* 4432 1
* 1099 1
+ 9011 9012
= 9010 9013
+ 8883 5
* 9015 1
* 8883 1
+ 9017 59
= 9016 9018
all 9019
spec 80 3960 1034
spec 9020 513 9021
spec 9014 8902 9022
refl 8930
law 9024
subst 9009 8930 9004 9023 9025
refl 9005
law 9027
subst 9008 9004 8930 9026 9028
addS 8911 8922
law 9030
subst 8928 9005 8931 9029 9031
subst 8928 8931 8907 9003 9032
+ 8913 193
= 8920 9034
= 1 8925
= 8925 1
* 168 2760
* 512 8901
* 9038 9039
* 519 8893
* 1 9041
= 9042 8918
* 283 2250
= 1 9044
= 9044 1
* 168 5
* 283 9047
* 561 2241
= 9049 571
refl 9048
law 9051
subst 9050 9047 512 1034 9052
+ 8576 2795
+ 1794 9054
+ 5 9055
= 1 9049
= 9049 1
+ 5 1794
* 2948 9059
* 2950 6917
= 9061 1
+ 9059 9054
+ 6917 1
+ 17 8280
= 9064 9065
spec 6203 1794 6204
spec 9066 9054 9067
* 51 9059
* 112 9059
+ 9069 9070
* 51 6917
* 127 6917
+ 9072 9073
= 9074 1
+ 9059 9070
+ 6917 9073
= 9077 9064
= 9073 1
+ 2795 8576
spec 2803 8576 2804
* 112 1794
+ 148 9082
* 127 6913
+ 146 9084
= 9085 1
+ 2795 9082
+ 2800 9084
= 9088 2801
= 9084 1
* 5 348
* 17 1904
= 9092 70
refl 9091
law 9094
subst 9093 348 6913 7305 9095
* 2795 17
* 2800 1
* 17 2807
= 9098 9099
spec 8313 112 8314
spec 9100 17 9101
* 148 17
* 146 112
= 9104 7400
refl 9103
law 9106
subst 9105 148 2795 2811 9107
= 1 9104
* 146 1
* 127 70
= 9110 9111
spec 7616 5 7617
spec 9112 17 9113
subst 9109 9103 9082 9114 9107
subst 9090 9103 9097 9108 9115
subst 9090 9097 9091 9102 9116
subst 9090 9091 8576 9096 9117
refl 9087
law 9119
subst 9089 9082 8576 9118 9120
+ 1 9084
= 9085 9122
refl 9083
law 9124
subst 9123 148 2795 2811 9125
subst 9086 9087 9080 9121 9126
* 127 25
+ 146 2807
= 9128 9129
* 364 8
+ 1955 6451
= 9131 9132
all 9133
spec 74 112 1034
spec 9134 5 9135
spec 9130 1794 9136
subst 9079 9083 9080 9127 9137
subst 9079 9080 9054 9081 9138
refl 9076
law 9140
subst 9078 9070 9054 9139 9141
+ 1 9073
= 9074 9143
= 9072 1
* 51 1794
+ 1221 9146
+ 2599 7686
= 9148 1
+ 5 9146
+ 17 7686
= 9151 25
spec 56 1794 1034
refl 9150
law 9154
subst 9152 9146 1794 9153 9155
+ 1 7686
= 9148 9157
refl 9147
law 9159
subst 9158 1221 5 2964 9160
subst 9149 9150 9059 9156 9161
spec 7706 1794 7707
subst 9145 9147 9059 9162 9163
refl 9071
law 9165
subst 9144 9069 9059 9164 9166
subst 9075 9076 9063 9142 9167
spec 2971 9059 2972
subst 9062 9071 9063 9168 9169
subst 9062 9063 9056 9068 9170
* 2948 9047
* 2950 2241
= 9173 2969
= 2241 1
* 8796 5
* 2948 17
= 9177 1
+ 1221 69
+ 2599 348
= 9180 1
+ 5 69
+ 17 348
= 9183 25
refl 9182
law 9185
subst 9184 69 1794 8477 9186
= 9180 8601
refl 9179
law 9189
subst 9188 1221 5 2964 9190
subst 9181 9182 9059 9187 9191
= 7780 7783
spec 1349 17 1350
spec 9193 5 9194
subst 9178 9179 9059 9192 9195
= 2241 1797
= 283 1
spec 3890 51 3891
= 1 2977
= 2977 1
= 2986 193
add0 17
law 9203
refl 8817
law 9205
subst 9202 8816 17 9204 9206
addS 17 0
law 9208
subst 9201 8817 168 9207 9209
refl 8813
law 9211
subst 9200 8813 168 9210 9212
subst 9198 8813 8796 9199 9213
refl 9047
law 9215
subst 9197 168 8796 9214 9216
subst 9175 9176 9059 9196 9217
refl 9172
law 9219
subst 9174 9047 9059 9218 9220
* 1 2241
= 9049 9222
subst 9223 283 2948 3001 9052
subst 9058 9172 9060 9221 9224
subst 9058 9060 9056 9171 9225
subst 9057 9048 9056 9226 9052
* 8796 2945
+ 17 2800
* 2948 9229
= 9230 1
+ 1794 8576
+ 2945 9232
+ 6913 8675
+ 9229 9234
= 9235 1
+ 2795 9232
+ 5 9237
+ 2800 9234
+ 17 9239
= 9240 25
= 9239 1
+ 1794 9080
+ 2800 8675
+ 6913 9244
= 9245 8280
refl 9243
law 9247
subst 9246 9080 9054 9081 9248
+ 2800 8280
+ 6913 2801
= 9250 9251
+ 7046 8
+ 7046 1
+ 5 9254
= 9253 9255
all 9256
spec 34 2795 1034
spec 9257 1794 9258
spec 9252 8576 9259
subst 9242 9243 9055 9249 9260
refl 9238
law 9262
subst 9241 9237 9055 9261 9263
+ 9229 1
+ 17 2801
= 9265 9266
spec 6203 2795 6204
spec 9267 9232 9268
subst 9236 9238 9056 9264 9269
* 51 2945
* 17 2945
+ 9271 9272
* 51 9229
* 112 9229
+ 9274 9275
= 9276 1
+ 2945 9272
+ 9229 9275
= 9279 9265
= 9275 1
+ 69 8711
* 112 2800
+ 348 9283
= 9284 1
+ 1794 8711
+ 6913 9283
= 9287 8280
= 9283 1
* 1794 112
spec 8351 112 8352
* 348 127
= 9292 2808
refl 8721
law 9294
subst 9293 69 1794 8477 9295
= 1 9292
spec 8619 112 8620
subst 9297 8721 8711 9298 9295
subst 9289 8721 9290 9296 9299
subst 9289 9290 8576 9291 9300
refl 9286
law 9302
subst 9288 8711 8576 9301 9303
+ 1 9283
= 9284 9305
refl 9282
law 9307
subst 9306 69 1794 8477 9308
subst 9285 9286 9232 9304 9309
* 112 25
+ 348 238
= 9311 9312
spec 7132 5 7133
spec 9313 2795 9314
subst 9281 9282 9232 9310 9315
refl 9278
law 9317
subst 9280 9272 9232 9316 9318
+ 1 9275
= 9276 9320
= 9274 1
+ 1221 8387
* 51 2800
+ 2599 9324
= 9325 1
+ 5 8387
+ 17 9324
= 9328 25
spec 56 2795 1034
refl 9327
law 9331
subst 9329 8387 2795 9330 9332
+ 1 9324
= 9325 9334
refl 9323
law 9336
subst 9335 1221 5 2964 9337
subst 9326 9327 2945 9333 9338
spec 7706 2795 7707
subst 9322 9323 2945 9339 9340
refl 9273
law 9342
subst 9321 9271 2945 9341 9343
subst 9277 9278 9233 9319 9344
spec 9193 2945 9194
subst 9231 9273 9233 9345 9346
subst 9231 9233 9056 9270 9347
* 8796 2760
* 2948 2250
= 9350 7780
refl 9349
law 9352
subst 9351 2760 2945 3005 9353
* 1 2250
= 9044 9355
refl 9038
law 9357
subst 9356 168 8796 9214 9358
subst 9046 9349 9228 9354 9359
subst 9046 9228 9056 9348 9360
subst 9046 9056 9048 9227 9361
subst 9046 9048 3959 9053 9362
subst 9045 9038 3959 9363 9358
* 4431 1
= 9365 8918
= 1 9041
= 9041 1
* 512 283
* 9369 3959
* 519 561
* 9371 4431
* 1 4431
= 9372 9373
* 519 1
= 9375 8975
spec 66 512 1034
spec 9376 283 9377
refl 9370
law 9379
subst 9374 9369 3959 9378 9380
= 1 9372
* 9371 1
* 519 571
= 9383 9384
* 690 5
* 9386 1
* 690 59
= 9387 9388
all 9389
spec 86 512 1034
spec 9390 283 9391
spec 9385 3959 9392
subst 9382 9370 9039 9393 9380
subst 9368 9370 8860 9381 9394
refl 9039
law 9396
subst 9367 9039 8860 9395 9397
refl 8861
law 9399
subst 9366 8860 9039 9398 9400
subst 9043 3959 9038 9364 9401
* 2250 1
* 1099 9403
* 9044 9375
= 9404 9405
* 5917 59
* 690 1
* 568 9408
= 9407 9409
all 9410
* 1575 59
* 3527 70
= 9412 9413
all 9414
all 9415
spec 354 168 1034
spec 9416 512 9417
spec 9411 2760 9418
spec 9406 8901 9419
subst 9037 9040 8861 9402 9420
refl 8922
law 9422
subst 9036 8922 8861 9421 9423
refl 8916
law 9425
subst 9035 8861 8922 9424 9426
subst 8921 8924 8907 9033 9427
+ 8913 1
= 8914 9429
refl 8912
law 9431
subst 9430 8859 8862 1034 9432
subst 8915 8916 8907 9428 9433
+ 8894 1
* 4432 9435
+ 8913 9011
= 9436 9437
* 8883 8
+ 8884 9017
= 9439 9440
all 9441
spec 74 3960 1034
spec 9442 8902 9443
spec 9438 1 9444
subst 8910 8912 8907 9434 9445
mp 8908 8909 9446
intro 9447
mp 8900 8904 9448
intro 9449
mp 8892 1034 9450
intro 9451
gen 9452
mp 8865 8881 9453
intro 9454
dne 9455
mp 8858 1034 9456
intro 9457
gen 9458
mp 8779 8849 9459
intro 9460
dne 9461
mp 8776 1034 9462
intro 9463
gen 9464
mp 378 1034 9465
intro 9466
dne 9467
intro 9468
intro 9469
intro 9470
intro 9471
gen 9472
gen 9473
gen 9474
gen 9475
mp 401 8766 9476
intro 9477
* 1904 69
= 9479 1
* 112 83
* 112 69
* 127 9482
= 9483 1
* 112 7234
* 146 148
= 1 9486
spec 9112 70 9113
refl 350
law 9489
subst 9487 350 9485 9488 9490
= 9483 2807
= 9482 1
* 17 148
= 1 9494
= 9494 1
= 9494 70
refl 7234
law 9498
subst 9497 70 1797 8337 9499
subst 9496 8709 8572 8730 9500
subst 9495 7234 8572 9501 9499
* 17 64
= 9082 1
* 1 69
= 9091 59
refl 9505
law 9507
subst 9506 69 1794 8477 9508
* 1797 5
spec 8329 5 8330
* 70 5
= 9103 1797
refl 9512
law 9514
subst 9513 70 1797 8337 9515
= 1 9103
spec 8312 5 8342
subst 9517 9512 9503 9518 9515
subst 9504 9512 9510 9516 9519
subst 9504 9510 9505 9511 9520
subst 9504 9505 8572 9509 9521
= 9482 238
refl 83
law 9524
subst 9523 59 64 1800 9525
subst 9493 9503 8572 9522 9526
subst 9493 8572 7234 9502 9527
refl 9481
law 9529
subst 9492 83 7234 9528 9530
subst 9484 9485 350 9491 9531
spec 7615 59 7618
subst 9480 9481 350 9532 9533
gen 9534
gen 9535
gen 9536
gen 9537
mp 355 9478 9538
intro 9539
spec 337 1 1034
mp 229 9541 1034
* 168 1
* 17 893
s 9544
= 9543 9545
imp 9546 89
all 9547
imp 9548 89
s 59
* 6 9550
= 9551 341
spec 9547 9550 1034
s 64
* 193 9554
* 1 1553
s 9556
= 9555 9557
subst 933 5 193 1034 2301
* 6 5
s 9560
* 3188 9561
= 9562 1
+ 1553 9556
+ 1553 9564
+ 1553 9565
+ 1 9566
+ 1 9567
+ 1 9568
+ 51 9569
+ 51 9570
* 193 2197
s 9572
* 6 737
s 9574
= 1 9575
= 9575 1
+ 9570 51
+ 339 340
+ 339 9579
+ 339 9580
+ 5 9581
+ 5 9582
+ 5 9583
+ 51 9584
+ 9585 51
= 9586 1
+ 9569 51
+ 51 9588
+ 9584 51
+ 51 9590
= 9591 216
= 9590 1
+ 51 9568
+ 1 9594
spec 7736 9568 7738
+ 9568 51
+ 1 9597
+ 9583 51
+ 5 9599
= 9600 8
= 9599 1
+ 51 9567
+ 1 9603
spec 7736 9567 7738
+ 9567 51
+ 1 9606
+ 9582 51
+ 5 9608
= 9609 8
= 9608 1
+ 51 9566
+ 1 9612
spec 7736 9566 7738
+ 9566 51
+ 1 9615
+ 9581 51
+ 5 9617
= 9618 8
= 9617 1
+ 51 9565
+ 1553 9621
+ 339 216
= 9623 3410
spec 3401 51 3402
spec 9624 9565 9625
+ 9565 51
+ 1553 9627
+ 9580 51
+ 339 9629
= 9630 743
= 9629 1
+ 51 9564
+ 1553 9633
spec 9624 9564 9625
+ 9564 51
+ 1553 9636
+ 9579 51
+ 339 9638
= 9639 743
= 9638 1
+ 51 9556
+ 1553 9642
spec 9624 9556 9625
+ 9556 51
+ 1553 9645
+ 340 51
+ 339 9647
= 9648 743
+ 340 1
+ 1 340
= 9650 9651
spec 15 9556 1034
spec 9652 51 9653
refl 9646
law 9655
subst 9649 9645 9642 9654 9656
+ 9579 1
+ 339 9650
= 9658 9659
+ 893 5
+ 9661 1
= 9662 3398
all 9663
spec 23 1553 1034
spec 9664 9556 9665
spec 9660 51 9666
subst 9641 9646 9643 9657 9667
subst 9641 9643 9633 9644 9668
refl 9637
law 9670
subst 9640 9636 9633 9669 9671
+ 9580 1
+ 339 9658
= 9673 9674
spec 9664 9564 9665
spec 9675 51 9676
subst 9632 9637 9634 9672 9677
subst 9632 9634 9621 9635 9678
refl 9628
law 9680
subst 9631 9627 9621 9679 9681
+ 9581 1
+ 339 9673
= 9683 9684
spec 9664 9565 9665
spec 9685 51 9686
subst 9620 9628 9622 9682 9687
subst 9620 9622 9612 9626 9688
refl 9616
law 9690
subst 9619 9615 9612 9689 9691
+ 9582 1
+ 5 9683
= 9693 9694
spec 22 9566 6246
spec 9695 51 9696
subst 9611 9616 9613 9692 9697
subst 9611 9613 9603 9614 9698
refl 9607
law 9700
subst 9610 9606 9603 9699 9701
+ 9583 1
+ 5 9693
= 9703 9704
spec 22 9567 6246
spec 9705 51 9706
subst 9602 9607 9604 9702 9707
subst 9602 9604 9594 9605 9708
refl 9598
law 9710
subst 9601 9597 9594 9709 9711
+ 9584 1
+ 5 9703
= 9713 9714
spec 22 9568 6246
spec 9715 51 9716
subst 9593 9598 9595 9712 9717
subst 9593 9595 9570 9596 9718
refl 9589
law 9720
subst 9592 9588 9570 9719 9721
+ 9585 1
+ 51 9713
= 9723 9724
spec 1326 9569 1327
spec 9725 51 9726
subst 9587 9589 9571 9722 9727
s 9570
= 1 9586
+ 9570 0
s 9731
+ 9585 0
s 9733
= 9734 193
add0 9570
law 9736
refl 9732
law 9738
subst 9735 9731 9570 9737 9739
addS 9570 0
law 9741
subst 9587 9732 9729 9740 9742
refl 9578
law 9744
subst 9730 9578 9729 9743 9745
= 9575 193
= 9574 1
* 216 3295
+ 5 339
+ 5 9750
+ 51 9751
* 1322 9752
= 9753 1
+ 1 9565
+ 3295 9755
+ 5 9580
+ 9752 9757
= 9758 1
+ 3294 9755
+ 51 9760
+ 9751 9757
+ 51 9762
= 9763 216
= 9762 1
+ 3293 9755
+ 1 9766
+ 9750 9757
+ 5 9768
= 9769 8
= 9768 1
+ 1553 9755
+ 1 9772
+ 339 9757
+ 5 9774
= 9775 8
spec 3397 9565 3403
refl 9773
law 9778
subst 9776 9772 9567 9777 9779
+ 9750 1
= 9781 3396
spec 22 1553 6246
spec 9782 9755 9783
subst 9771 9773 9568 9780 9784
refl 9767
law 9786
subst 9770 9766 9568 9785 9787
+ 9751 1
+ 5 9781
= 9789 9790
spec 22 3293 6246
spec 9791 9755 9792
subst 9765 9767 9569 9788 9793
refl 9761
law 9795
subst 9764 9760 9569 9794 9796
+ 9752 1
+ 51 9789
= 9798 9799
spec 1326 3294 1327
spec 9800 9755 9801
subst 9759 9761 9570 9797 9802
* 51 3295
* 1 3295
+ 9804 9805
* 51 9752
* 5 9752
+ 9807 9808
= 9809 1
+ 3295 9805
+ 9752 9808
= 9812 9798
= 9808 1
* 1 3294
+ 52 9815
* 5 9751
+ 3314 9817
= 9818 1
+ 1 9815
+ 5 9817
= 9821 8
= 9817 1
* 1 3293
+ 1553 9824
* 5 9750
+ 339 9826
= 9827 743
* 5 8
+ 339 59
= 9829 9830
spec 73 1 3325
spec 9831 1553 9832
refl 9825
law 9834
subst 9828 9824 9564 9833 9835
spec 9831 3293 9832
subst 9823 9825 9565 9836 9837
refl 9820
law 9839
subst 9822 9815 9565 9838 9840
+ 1 9817
= 9818 9842
refl 9816
law 9844
subst 9843 52 1 3318 9845
subst 9819 9820 9755 9841 9846
spec 3324 3294 3326
subst 9814 9816 9755 9847 9848
refl 9811
law 9850
subst 9813 9805 9755 9849 9851
+ 1 9808
= 9809 9853
= 9807 1
* 51 3294
+ 723 9856
* 51 9751
+ 723 9858
= 9859 1
+ 51 9856
+ 51 9858
= 9862 216
= 9858 1
* 51 3293
+ 55 9865
* 51 9750
+ 1221 9867
= 9868 1
+ 1 9865
+ 5 9867
= 9871 8
= 9867 1
* 51 1553
+ 55 9874
* 51 339
+ 1221 9876
= 9877 1
+ 1 9874
+ 5 9876
= 9880 8
spec 56 1553 1034
refl 9879
law 9883
subst 9881 9874 1553 9882 9884
+ 1 9876
= 9877 9886
refl 9875
law 9888
subst 9887 55 1 2647 9889
subst 9878 9879 3293 9885 9890
spec 1224 1 1225
spec 1223 1553 9892
subst 9873 9875 3293 9891 9893
refl 9870
law 9895
subst 9872 9865 3293 9894 9896
+ 1 9867
= 9868 9898
refl 9866
law 9900
subst 9899 55 1 2647 9901
subst 9869 9870 3294 9897 9902
spec 1223 3293 9892
subst 9864 9866 3294 9903 9904
refl 9861
law 9906
subst 9863 9856 3294 9905 9907
+ 1 9858
= 9859 9909
refl 9857
law 9911
subst 9910 723 51 1207 9912
subst 9860 9861 3295 9908 9913
spec 1219 3294 1226
subst 9855 9857 3295 9914 9915
refl 9806
law 9917
subst 9854 9804 3295 9916 9918
subst 9810 9811 9756 9852 9919
spec 1348 3295 3355
subst 9754 9806 9756 9920 9921
subst 9754 9756 9570 9803 9922
* 216 2197
* 1322 737
= 9925 1346
refl 9924
law 9927
subst 9926 2197 3295 3371 9928
* 1 737
= 9574 9930
refl 9572
law 9932
subst 9931 193 216 2654 9933
subst 9748 9924 9749 9929 9934
subst 9748 9749 9570 9923 9935
refl 9573
law 9937
subst 9747 9572 9570 9936 9938
subst 9577 9729 9578 9746 9939
subst 9577 9578 9571 9728 9940
subst 9576 9573 9571 9941 9938
+ 51 3293
* 1320 9943
+ 51 1322
+ 51 9750
* 9945 9946
= 9947 1
+ 1 9755
+ 51 9949
+ 9943 9950
+ 5 9757
+ 51 9952
+ 9946 9953
= 9954 1
+ 3293 9950
+ 51 9956
+ 9750 9953
+ 51 9958
= 9959 216
= 9958 1
+ 1553 9950
+ 1 9962
+ 339 9953
+ 5 9964
= 9965 8
= 9964 1
+ 1553 9949
+ 51 9968
+ 339 9952
+ 51 9970
= 9971 216
= 9970 1
spec 3397 9755 3403
subst 9973 9773 9568 9780 9974
refl 9969
law 9976
subst 9972 9968 9568 9975 9977
spec 9624 9949 9625
subst 9967 9969 9594 9978 9979
refl 9963
law 9981
subst 9966 9962 9594 9980 9982
spec 9782 9950 9783
subst 9961 9963 9595 9983 9984
subst 9961 9595 9570 9596 9985
refl 9957
law 9987
subst 9960 9956 9570 9986 9988
+ 9946 1
+ 51 9781
= 9990 9991
spec 1326 3293 1327
spec 9992 9950 9993
subst 9955 9957 9571 9989 9994
* 51 9943
* 216 9943
+ 9996 9997
* 51 9946
* 1322 9946
+ 9999 10000
= 10001 1
+ 9943 9997
+ 9946 10000
= 10004 9990
= 10000 1
+ 1 9564
+ 9943 10007
+ 5 9579
+ 9946 10009
= 10010 1
+ 3293 10007
+ 51 10012
+ 9750 10009
+ 51 10014
= 10015 216
= 10014 1
+ 1553 10007
+ 1 10018
+ 339 10009
+ 5 10020
= 10021 8
spec 3397 9564 3403
refl 10019
law 10024
subst 10022 10018 9755 10023 10025
spec 9782 10007 9783
subst 10017 10019 9949 10026 10027
refl 10013
law 10029
subst 10016 10012 9949 10028 10030
spec 9992 10007 9993
subst 10011 10013 9950 10031 10032
* 1 9943
+ 9996 10034
* 5 9946
+ 9999 10036
= 10037 1
+ 9943 10034
+ 9946 10036
= 10040 9990
= 10036 1
+ 52 9824
+ 3314 9826
= 10044 1
+ 1 9824
+ 5 9826
= 10047 8
refl 10046
law 10049
subst 10048 9824 9564 9833 10050
+ 1 9826
= 10044 10052
refl 10043
law 10054
subst 10053 52 1 3318 10055
subst 10045 10046 10007 10051 10056
spec 3324 3293 3326
subst 10042 10043 10007 10057 10058
refl 10039
law 10060
subst 10041 10034 10007 10059 10061
+ 1 10036
= 10037 10063
= 9999 1
+ 723 9865
+ 723 9867
= 10067 1
+ 51 9865
+ 51 9867
= 10070 216
refl 10069
law 10072
subst 10071 9865 3293 9894 10073
= 10067 9898
refl 10066
law 10076
subst 10075 723 51 1207 10077
subst 10068 10069 9943 10074 10078
spec 1219 3293 1226
subst 10065 10066 9943 10079 10080
refl 10035
law 10082
subst 10064 9996 9943 10081 10083
subst 10038 10039 10008 10062 10084
spec 1348 9943 3355
subst 10006 10035 10008 10085 10086
subst 10006 10008 9950 10033 10087
refl 10003
law 10089
subst 10005 9997 9950 10088 10090
+ 1 10000
= 10001 10092
refl 9998
law 10094
subst 10093 9996 9943 10081 10095
subst 10002 10003 9951 10091 10096
* 9945 1
+ 55 1346
= 10098 10099
spec 1349 216 1350
spec 10100 9943 10101
subst 9948 9998 9951 10097 10102
subst 9948 9951 9571 9995 10103
* 193 1
s 10105
* 1320 10106
* 9945 9561
= 10108 10098
= 9561 1
+ 3293 51
+ 9750 51
= 10112 1
+ 1 3373
spec 7736 1553 7738
+ 1 3418
+ 5 3420
= 10117 8
refl 10116
law 10119
subst 10118 3418 3373 3419 10120
spec 9782 51 9783
subst 10113 10116 10114 10121 10122
subst 10113 10114 9943 10115 10123
s 3293
= 1 10112
+ 3293 0
s 10127
+ 9750 0
s 10129
= 10130 193
add0 3293
law 10132
refl 10128
law 10134
subst 10131 10127 3293 10133 10135
addS 3293 0
law 10137
subst 10113 10128 10125 10136 10138
refl 10111
law 10140
subst 10126 10111 10125 10139 10141
= 9561 193
= 9560 1
* 216 1
* 1322 5
= 10146 1
+ 55 1553
+ 1221 339
= 10149 3316
refl 10148
law 10151
subst 10150 55 1 2647 10152
spec 1348 1 3355
subst 10147 10148 3293 10153 10154
= 9560 64
refl 10105
law 10157
subst 10156 193 216 2654 10158
subst 10144 10145 3293 10155 10159
refl 10106
law 10161
subst 10143 10105 3293 10160 10162
subst 10110 10125 10111 10142 10163
subst 10110 10111 9943 10124 10164
refl 10107
law 10166
subst 10109 10106 9943 10165 10167
* 1 9561
= 9562 10169
s 193
= 3188 1
+ 216 51
+ 1322 51
= 10174 1
+ 51 1382
+ 51 2628
= 10177 216
refl 10176
law 10179
subst 10178 1382 216 2627 10180
spec 1325 51 3301
subst 10175 10176 1320 10181 10182
s 216
= 1 10174
+ 216 0
s 10186
+ 1322 0
s 10188
= 10189 193
add0 216
law 10191
refl 10187
law 10193
subst 10190 10186 216 10192 10194
addS 216 0
law 10196
subst 10175 10187 10184 10195 10197
refl 10173
law 10199
subst 10185 10173 10184 10198 10200
= 3188 193
refl 10171
law 10203
subst 10202 193 216 2654 10204
subst 10172 10184 10173 10201 10205
subst 10172 10173 1320 10183 10206
* 10171 10106
refl 10208
law 10209
subst 10170 10171 1320 10207 10210
subst 9563 10107 9944 10168 10211
subst 9563 9944 9571 10104 10212
subst 9563 9571 9573 9942 10213
subst 9558 193 5 9559 10214
mp 9552 9553 10215
intro 10216
mp 9549 1034 10217
intro 10218
gen 10219
mp 196 9542 10220
intro 10221
dne 10222
intro 10223
gen 10224
mp 347 9540 10225
intro 10226
spec 198 1 1034
spec 1809 1 1810
mp 229 10229 1034
subst 800 1 0 1034 1848
mp 1780 10230 10231
intro 10232
mp 192 10228 10233
intro 10234
gen 10235
mp 338 10227 10236
intro 10237
imp 316 89
all 10239
= 4865 17
imp 10241 89
all 10242
imp 10243 89
imp 10244 89
imp 616 10245
imp 10246 89
imp 10247 89
all 10248
imp 10249 89
* 193 5
spec 300 10251 1034
spec 10250 17 10252
imp 624 89
all 10254
imp 10255 89
spec 10254 1 1034
imp 4872 624
* 381 1
+ 10259 5
= 10260 512
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
imp 3743 10265
imp 10266 89
imp 10267 4157
all 10268
= 309 519
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
imp 307 10274
imp 10275 89
= 519 318
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
imp 307 10281
imp 10282 89
imp 10276 10283
all 10284
all 10285
spec 329 112 1034
spec 10286 17 10287
spec 10269 5 10288
spec 10258 1 10289
mp 316 10290 1034
mp 325 10257 10291
intro 10292
mp 10256 1034 10293
intro 10294
gen 10295
mp 10240 10253 10296
intro 10297
dne 10298
gen 10299
gen 10300
gen 10301
mp 336 10238 10302
intro 10303
mp 315 1034 5011
intro 10305
dne 10306
mp 307 1034 10307
mp 313 1034 1034
intro 10309
intro 10310
mp 315 1034 10311
intro 10312
dne 10313
spec 464 1 1034
= 364 1
= 1 5024
subst 10317 309 127 1034 5035
subst 10316 309 318 5036 10318
mp 319 10315 10319
intro 10320
mp 466 1034 10321
intro 10322
gen 10323
mp 312 10314 10324
intro 10325
dne 10326
mp 322 10308 10327
intro 10328
intro 10329
gen 10330
gen 10331
gen 10332
gen 10333
mp 330 10304 10334
intro 10335
= 289 168
imp 10337 89
all 10338
imp 10339 89
imp 10340 89
imp 287 10341
imp 10342 89
imp 10343 89
all 10344
imp 10345 89
imp 299 10346
all 10347
= 7 168
imp 10349 89
all 10350
imp 10351 89
+ 9543 5
= 10353 0
imp 10354 89
all 10355
imp 10356 89
imp 10357 89
imp 10352 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
ind 299
+ 58 0
= 10365 0
imp 10366 89
all 10367
imp 10368 89
imp 10369 89
imp 220 10370
imp 10371 89
spec 10361 0 1034
mp 220 1034 8781
* 193 0
+ 10375 0
= 10376 0
spec 10367 0 1034
* 6 0
+ 10379 0
= 10380 1
mul0 193
law 10382
add0 10375
law 10384
subst 10381 10375 0 10383 10385
mp 10377 10378 10386
intro 10387
mp 10369 10374 10388
intro 10389
mp 10372 10373 10390
intro 10391
mp 10363 10364 10392
+ 571 5
= 10394 283
imp 10395 89
all 10396
imp 10397 89
imp 10398 89
imp 7891 10399
imp 10400 89
imp 10401 89
all 10402
imp 10403 89
mp 293 1034 1034
intro 10405
intro 10406
mp 295 1034 10407
intro 10408
dne 10409
+ 5074 5
= 10411 561
imp 10412 89
all 10413
imp 10414 89
imp 10415 89
imp 7977 10416
imp 10417 89
imp 10418 89
all 10419
imp 10420 89
= 6 283
imp 10422 89
= 3121 561
imp 10424 89
all 10425
imp 10426 89
+ 571 168
= 10428 283
imp 10429 89
all 10430
imp 10431 89
imp 10432 89
imp 10427 10433
imp 10434 89
spec 10419 6 1034
imp 8811 89
imp 10437 3218
imp 1468 10438
spec 210 6 1034
spec 10439 283 10440
mp 4125 10441 1034
mp 10423 10442 1034
mp 10427 1034 10443
+ 288 6
= 10445 168
spec 10430 1 1034
+ 568 168
= 10448 1
s 289
s 5058
= 10451 193
refl 10450
law 10453
subst 10452 289 17 1034 10454
addS 288 5
law 10456
subst 10449 10450 168 10455 10457
mp 10446 10447 10458
intro 10459
mp 10432 10444 10460
intro 10461
mp 10435 10436 10462
intro 10463
mp 10421 1034 10464
intro 10465
+ 571 0
= 10467 283
imp 10468 89
all 10469
imp 10470 89
imp 10471 89
imp 5811 10472
imp 10473 89
spec 10419 0 1034
spec 220 112 1034
mp 5811 1034 10476
* 283 193
+ 10478 0
= 10479 168
spec 10469 193 1034
+ 5498 0
= 10482 1
+ 288 283
= 5344 1
+ 64 1
+ 64 168
= 10486 10487
= 1 561
= 1 168
refl 6
law 10491
subst 10490 6 283 1034 10492
refl 283
law 10494
subst 10489 283 6 10493 10495
+ 58 6
refl 10497
law 10498
subst 10488 6 283 10496 10499
subst 10485 10445 168 10458 10500
mulS 283 1
law 10502
add0 10478
law 10504
subst 10483 10478 10484 10503 10505
subst 10483 10484 168 10501 10506
mp 10480 10481 10507
intro 10508
mp 10471 10477 10509
intro 10510
mp 10474 10475 10511
intro 10512
mp 10421 1034 10513
intro 10514
mp 10423 10466 10515
intro 10516
dne 10517
mp 10421 1034 10518
intro 10519
gen 10520
mp 292 10410 10521
intro 10522
dne 10523
intro 10524
mp 295 1034 5234
intro 10526
dne 10527
mp 287 10525 10528
mp 10404 1034 10529
intro 10530
gen 10531
mp 298 1034 10532
intro 10533
dne 10534
intro 10535
gen 10536
mp 10348 10393 10537
gen 10538
mp 301 10336 10539
intro 10540
imp 3223 268
imp 229 10542
all 10543
imp 10544 272
imp 10545 89
imp 10546 89
imp 229 10547
imp 10548 89
imp 10549 89
all 10550
imp 10551 89
imp 280 10552
all 10553
= 8 0
imp 10555 89
all 10556
imp 10557 89
imp 10558 268
imp 229 10559
all 10560
imp 10561 200
imp 10562 89
imp 10563 89
imp 229 10564
imp 10565 89
imp 10566 89
all 10567
imp 10568 89
ind 280
= 59 168
imp 10571 89
all 10572
imp 10573 89
imp 10558 10574
imp 229 10575
all 10576
imp 102 89
imp 10577 10578
imp 10579 89
imp 10580 89
imp 220 10581
imp 10582 89
spec 10567 193 1034
= 216 0
imp 10585 89
all 10586
imp 10587 89
spec 181 0 1034
spec 1820 1 1821
spec 1819 0 10590
mp 229 10591 1034
mp 10558 10592 1034
mp 10588 10589 10593
intro 10594
dne 10595
intro 10596
intro 10597
gen 10598
mp 10577 1034 10599
mp 102 10600 4847
intro 10601
mp 10580 10374 10602
intro 10603
mp 10583 10584 10604
intro 10605
mp 10569 10570 10606
= 8 561
imp 10608 89
all 10609
imp 10610 89
imp 10611 268
imp 229 10612
all 10613
imp 10614 1983
imp 10615 89
imp 10616 89
imp 229 10617
imp 10618 89
imp 10619 89
all 10620
imp 10621 89
* 5 168
= 216 10623
imp 10624 89
all 10625
imp 10626 89
* 17 283
= 59 10628
imp 10629 89
all 10630
imp 10631 89
imp 3223 10632
imp 229 10633
all 10634
= 113 10623
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
imp 10635 10640
imp 10641 89
imp 10642 89
imp 10627 10643
imp 10644 89
spec 10620 3365 1034
= 216 168
imp 10647 89
all 10648
imp 10649 89
spec 236 1 1034
spec 235 6 10651
mp 229 10652 1034
spec 220 5 1034
mp 10650 10653 10654
mp 10627 1034 10655
imp 10490 89
= 70 148
imp 10658 89
all 10659
imp 10660 89
imp 1698 10661
spec 249 1 1034
spec 248 5 10663
spec 10662 168 10664
imp 363 416
imp 229 10666
spec 10667 1 1034
mp 229 10668 1034
spec 251 17 8100
spec 209 168 2314
mp 3223 10671 1034
mp 10657 10672 1034
mp 287 10670 10673
mp 264 10669 10674
mp 268 10665 10675
mp 10632 1034 10676
intro 10677
= 64 10623
spec 10630 5 1034
= 1797 10628
subst 800 1 168 1034 1848
* 1 283
= 288 10683
spec 66 168 1034
spec 10684 5 10685
subst 10681 168 1 10682 10686
mp 10679 10680 10687
intro 10688
mp 10632 1034 10689
intro 10690
mp 10657 10678 10691
intro 10692
dne 10693
intro 10694
intro 10695
gen 10696
mp 10635 1034 10697
= 8 10623
imp 10699 89
all 10700
imp 10701 89
spec 2399 1 2400
spec 5757 3365 10703
mp 121 10704 1034
spec 259 1 1034
spec 258 6 10706
mp 10650 10707 10654
mp 10702 10705 10708
mp 10639 10698 10709
intro 10710
mp 10642 10656 10711
intro 10712
mp 10645 10646 10713
intro 10714
intro 10715
mp 121 1034 1034
intro 10717
intro 10718
mp 273 1034 10719
intro 10720
dne 10721
mp 121 10716 10722
intro 10723
mp 271 1034 1034
intro 10725
intro 10726
mp 273 1034 10727
intro 10728
dne 10729
mp 271 10724 10730
intro 10731
mp 274 1034 1034
intro 10733
intro 10734
mp 276 1034 10735
intro 10736
dne 10737
mp 274 10732 10738
intro 10739
mp 276 1034 4087
intro 10741
dne 10742
mp 229 10740 10743
intro 10744
mp 277 10745 1034
mp 10622 1034 10746
intro 10747
gen 10748
mp 279 1034 10749
intro 10750
dne 10751
intro 10752
gen 10753
mp 10554 10607 10754
gen 10755
mp 282 10541 10756
intro 10757
+ 1001 1
= 10759 69
imp 10760 89
all 10761
imp 10762 89
= 25 1001
imp 10764 89
all 10765
imp 10766 89
= 113 7119
imp 10768 89
all 10769
imp 10770 89
+ 7119 1
= 10772 5
imp 10773 89
all 10774
imp 10775 89
imp 10776 121
imp 10771 10777
spec 5758 3314 5759
spec 10778 59 10779
= 5 3314
spec 5603 3314 5604
= 1 1001
refl 3314
law 10784
subst 10783 3314 5 1850 10785
mp 10781 10782 10786
mp 10767 10780 10787
= 10772 148
imp 10789 89
all 10790
imp 10791 89
imp 229 10792
imp 2051 10793
= 147 1944
imp 10795 89
all 10796
imp 10797 89
imp 108 10798
imp 2055 10799
all 10800
spec 1977 5 1978
spec 10801 51 10802
spec 10794 1 10803
mp 1939 10804 1989
mp 229 10805 1034
mp 10763 10788 10806
intro 10807
gen 10808
gen 10809
mp 260 10758 10810
intro 10811
+ 8813 1
= 10813 2628
imp 10814 89
all 10815
imp 10816 89
= 6999 18
imp 10818 89
all 10819
imp 10820 89
imp 10821 5755
all 10822
spec 166 5 1034
spec 10823 1 10824
spec 164 51 10825
= 169 2628
imp 10827 89
all 10828
imp 10829 89
= 10813 168
imp 10831 89
all 10832
imp 10833 89
+ 2977 1
= 10835 283
imp 10836 89
all 10837
imp 10838 89
= 10835 5
imp 10840 89
all 10841
imp 10842 89
imp 1468 10843
imp 10839 10844
+ 2982 1
= 10846 17
imp 10847 89
all 10848
imp 10849 89
= 10846 5
imp 10851 89
all 10852
imp 10853 89
imp 108 10854
imp 10850 10855
all 10856
spec 125 2628 1034
spec 10857 6 10858
spec 10845 1382 10859
= 2628 6
imp 8815 10843
spec 110 2628 1034
spec 10862 6 10863
subst 10490 6 1322 8830 10492
subst 8815 1322 6 10865 8812
mp 10861 10864 10866
mp 10834 10860 10867
= 7 2628
imp 10869 89
all 10870
imp 10871 89
spec 1715 1382 1720
mp 173 10873 1034
= 193 1382
spec 2621 1382 2622
subst 2629 1382 216 2627 2644
subst 2620 216 1382 10877 2654
mp 10875 10876 10878
mp 10872 10874 10879
mp 10830 10868 10880
mp 10817 10826 10881
intro 10882
gen 10883
gen 10884
mp 253 10812 10885
intro 10886
= 2807 348
imp 10888 89
all 10889
imp 10890 89
* 112 64
= 10892 69
spec 10889 64 1034
* 127 1794
= 10895 1
* 238 5
* 1944 17
= 10898 1797
refl 10897
law 10900
subst 10899 238 17 1034 10901
= 1 10898
spec 7616 1 7617
spec 7164 5 10904
subst 10903 10897 10892 10905 10901
subst 10896 10897 69 10902 10906
mp 10893 10894 10907
intro 10908
mp 10891 1034 10909
intro 10910
gen 10911
mp 241 1034 10912
intro 10913
dne 10914
intro 10915
gen 10916
gen 10917
gen 10918
mp 250 10887 10919
intro 10920
+ 723 1
= 10922 69
imp 10923 89
all 10924
imp 10925 89
= 10922 5
imp 10927 89
all 10928
imp 10929 89
imp 10930 229
imp 727 10931
spec 1820 723 1821
spec 10932 59 10933
= 51 723
imp 1774 229
spec 110 51 1034
spec 10936 723 10937
mp 10935 10938 3485
mp 727 10934 10939
= 10922 148
imp 10941 89
all 10942
imp 10943 89
imp 229 10944
imp 493 10945
= 5822 1944
imp 10947 89
all 10948
imp 10949 89
imp 108 10950
imp 359 10951
all 10952
spec 5837 5 5838
spec 10953 51 10954
spec 10946 1 10955
mp 225 10956 1034
mp 229 10957 1034
mp 10926 10940 10958
intro 10959
intro 10960
gen 10961
gen 10962
mp 237 10921 10963
intro 10964
imp 97 220
spec 175 0 1034
spec 10966 1 10967
mp 97 10968 1786
gen 10969
mp 221 10965 10970
intro 10971
spec 1718 1 1719
spec 2613 5 10973
spec 4581 1 4582
mp 108 10975 1034
mp 187 10976 1034
mp 186 10974 10977
mp 204 10978 1034
mp 2527 2528 10979
intro 10980
dne 10981
intro 10982
intro 10983
gen 10984
gen 10985
mp 215 10972 10986
intro 10987
mp 192 10228 1034
spec 823 1 1034
+ 561 5
= 10991 1
= 1 133
refl 135
law 10994
subst 10993 135 17 1034 10995
subst 1684 17 135 10996 1829
= 10991 128
+ 51 3889
+ 112 193
+ 127 6
= 1 11001
= 11001 1
+ 112 216
+ 127 1322
= 11005 1
+ 51 113
+ 51 3681
= 11008 216
spec 2979 1 2980
refl 11007
law 11011
subst 11009 113 3889 11010 11012
+ 127 216
+ 51 128
= 11014 11015
spec 6693 51 6694
spec 11016 1 11017
subst 11006 11007 10999 11013 11018
= 11001 128
refl 11000
law 11021
subst 11020 193 216 2654 11022
subst 11003 11004 10999 11019 11023
subst 11002 11000 10999 11024 11022
+ 2948 1
+ 2950 5
= 11027 1
+ 2950 1
= 11029 11015
spec 1326 112 1327
spec 11030 1 11031
subst 11028 11007 10999 11013 11032
= 10991 13
refl 665
law 11035
subst 11034 283 2948 3001 11036
subst 10992 11026 10999 11033 11037
subst 10992 10999 11000 11025 11038
subst 10998 193 5 9559 11039
subst 10992 135 17 10997 11040
mp 1602 10990 11041
intro 11042
mp 825 1034 11043
intro 11044
gen 11045
mp 196 10989 11046
intro 11047
dne 11048
mp 1605 1034 11049
intro 11050
= 112 113
= 1 2985
refl 8816
law 11054
subst 11053 8816 17 9204 11055
subst 11052 0 1 10231 11056
subst 1066 25 5 1034 11057
mp 37 1034 11058
intro 11059
dne 11060
mp 1605 1034 11061
intro 11062
mp 192 11051 11063
intro 11064
dne 11065
mp 1605 1034 11066
intro 11067
gen 11068
mp 107 1034 11069
intro 11070
dne 11071
intro 11072
intro 11073
gen 11074
gen 11075
mp 211 10988 11076
intro 11077
= 8 168
imp 11079 89
all 11080
imp 11081 89
imp 731 11082
all 11083
imp 206 11084
all 11085
imp 97 89
imp 11087 10558
all 11088
ind 206
mp 97 1034 1786
intro 11091
dne 11092
intro 11093
gen 11094
mp 11089 11090 11095
= 25 283
imp 11097 89
all 11098
imp 11099 89
spec 175 1 1034
spec 174 17 11101
spec 1984 1 1034
= 562 6
imp 11104 89
all 11105
imp 11106 89
imp 635 11107
spec 175 17 1034
spec 11108 1 11109
mp 121 11110 1034
subst 1564 193 5 9559 11111
mp 1605 1034 11112
intro 11113
mp 272 11103 11114
mp 264 11102 11115
subst 10611 193 5 9559 11116
mp 11100 1034 11117
intro 11118
gen 11119
mp 196 10989 11120
intro 11121
dne 11122
mp 11082 1034 11123
intro 11124
spec 97 6 1034
subst 3223 0 1 10231 11126
mp 11082 1034 11127
intro 11128
mp 192 11125 11129
intro 11130
dne 11131
intro 11132
gen 11133
intro 11134
gen 11135
mp 11086 11096 11136
mp 207 11078 11137
intro 11138
= 193 0
imp 11140 89
= 6 193
imp 11142 89
all 11143
imp 11144 89
imp 11141 11145
imp 198 11146
all 11147
= 0 0
imp 11149 89
= 0 193
imp 11151 89
all 11152
imp 11153 89
imp 11150 11154
ind 198
mp 11149 1034 1835
intro 11157
dne 11158
intro 11159
mp 11155 11156 11160
= 193 193
spec 11143 1 1034
refl 193
law 11164
mp 11162 11163 11165
intro 11166
intro 11167
intro 11168
gen 11169
mp 11148 11161 11170
mp 199 11139 11171
intro 11172
mp 186 10974 1034
spec 110 1 1034
spec 109 5 11175
subst 933 5 1 1034 2301
mp 800 11176 11177
mp 204 11174 11178
mp 2527 2528 11179
intro 11180
intro 11181
gen 11182
gen 11183
mp 190 11173 11184
intro 11185
nz 1
law 11187
+ 5 193
= 11189 2632
+ 1 6
= 11191 1298
= 6 0
imp 11192 11193
+ 1 168
= 11195 13
= 168 5
imp 11196 11197
all 11198
spec 46 193 1034
spec 11199 0 11200
spec 11194 5 11201
+ 17 6
= 11203 1
= 1 8816
refl 2632
law 11206
subst 11205 2632 5 8820 11207
subst 8795 5 2632 11208 1034
+ 17 1322
= 11210 1
+ 17 216
= 11212 8805
spec 6536 51 6537
spec 11213 1 11214
subst 11211 1324 8792 8803 11215
= 11203 25
refl 11189
law 11218
subst 11217 193 216 2654 11219
subst 11204 7735 8792 11216 11220
subst 11204 8792 7 8835 11221
subst 11204 7 2632 11209 11222
mp 11190 11202 11223
mp 11140 11188 11224
mp 89 1034 11225
intro 11226
gen 11227
mp 179 1034 11228
intro 11229
dne 11230
intro 11231
gen 11232
mp 182 11186 11233
intro 11234
spec 1711 1 1034
+ 283 5
= 11237 193
= 1 135
refl 25
law 11240
subst 11239 25 5 1034 11241
subst 933 5 25 11242 2301
= 11237 1
+ 51 42
s 25
s 135
= 1 11247
= 11247 1
+ 42 51
+ 5 112
+ 11251 51
= 11252 1
+ 1 8796
spec 7736 17 7738
+ 1 8813
+ 5 2977
= 11257 8
refl 11256
law 11259
subst 11258 8813 8796 9199 11260
+ 11251 1
= 11262 6534
spec 22 17 6246
spec 11263 51 11264
subst 11253 11256 11254 11261 11265
subst 11253 11254 11245 11255 11266
s 42
= 1 11252
+ 42 0
s 11270
+ 11251 0
s 11272
= 11273 193
add0 42
law 11275
refl 11271
law 11277
subst 11274 11270 42 11276 11278
addS 42 0
law 11280
subst 11253 11271 11268 11279 11281
refl 11250
law 11283
subst 11269 11250 11268 11282 11284
= 11247 193
spec 3890 1 3891
refl 11246
law 11288
subst 11286 25 42 11287 11289
subst 11249 11268 11250 11285 11290
subst 11249 11250 11245 11267 11291
subst 11248 11246 11245 11292 11289
+ 2948 5
= 11294 1
+ 51 135
= 11296 216
refl 8805
law 11298
subst 11297 25 42 11287 11299
= 11026 11007
spec 1326 17 1327
spec 11301 1 11302
subst 11295 8805 11245 11300 11303
= 11237 13
refl 169
law 11306
subst 11305 168 8796 9214 11307
subst 11244 8804 11245 11304 11308
subst 11244 11245 11246 11293 11309
subst 11238 25 5 11243 11310
mp 170 11236 11311
intro 11312
mp 1713 1034 11313
intro 11314
gen 11315
mp 107 1034 11316
intro 11317
dne 11318
intro 11319
gen 11320
gen 11321
mp 176 11235 11322
intro 11323
spec 130 1 1034
+ 113 5
= 11326 18
= 6999 113
= 3681 112
imp 11328 11329
= 3497 8
= 3496 5
imp 11331 11332
all 11333
spec 40 113 1034
spec 11334 17 11335
spec 11330 5 11336
+ 3681 17
= 11338 1
+ 1 11251
+ 133 5
= 1 11341
= 11341 1
+ 17 127
+ 11344 5
= 11345 1
+ 5 3889
spec 32 112 6552
+ 17 3681
= 11349 25
refl 6534
law 11351
subst 11350 113 3889 11010 11352
+ 11344 1
+ 17 128
= 11354 11355
spec 6203 112 6204
spec 11356 1 11357
subst 11346 6534 11347 11353 11358
subst 11346 11347 11340 11348 11359
= 11341 13
spec 2979 5 2980
refl 159
law 11363
subst 11361 135 11251 11362 11364
subst 11343 11262 11340 11360 11365
subst 11342 159 11340 11366 11364
+ 3889 5
+ 5 127
+ 11369 17
= 11370 1
+ 1 135
+ 5 133
= 11373 8
refl 11372
law 11375
subst 11374 135 11251 11362 11376
+ 11369 1
= 11378 6702
spec 22 112 6246
spec 11379 5 11380
subst 11371 11372 11340 11377 11381
= 11338 42
refl 11326
law 11384
subst 11383 113 3889 11010 11385
subst 11339 11368 11340 11382 11386
subst 11339 11340 159 11367 11387
subst 11339 159 18 1034 11388
mp 11327 11337 11389
mp 114 11325 11390
intro 11391
mp 132 1034 11392
intro 11393
gen 11394
mp 162 1034 11395
intro 11396
dne 11397
intro 11398
gen 11399
gen 11400
gen 11401
mp 167 11324 11402
intro 11403
= 2889 146
imp 11405 89
all 11406
imp 11407 89
= 2901 2727
imp 11409 89
all 11410
imp 11411 89
+ 2795 2807
+ 2727 11413
= 11414 146
spec 11410 11413 1034
+ 2800 64
+ 2746 11417
= 11418 7400
= 1 6086
refl 475
law 11421
subst 11420 475 127 1034 11422
subst 5026 127 475 11423 5028
* 6086 5
+ 2800 11425
+ 2746 11426
* 6086 1
= 11427 11428
= 1 3681
refl 113
law 11431
subst 11430 113 17 1034 11432
subst 1684 17 113 11433 1829
= 11427 1
+ 2795 7046
+ 6127 11436
+ 64 11437
* 475 113
* 6086 3681
= 1 11440
= 11440 1
+ 5 364
* 11443 3889
+ 17 512
* 11445 11369
= 11446 1
+ 64 2795
+ 6127 7046
+ 11448 11449
+ 1794 2800
* 127 512
+ 6146 11452
+ 11451 11453
= 11454 1
+ 2795 11449
+ 64 11456
+ 2800 11453
+ 1794 11458
= 11459 6950
+ 2800 6173
+ 6146 2801
= 11461 11462
spec 9257 6127 9258
spec 11463 7046 11464
refl 11457
law 11466
subst 11460 11456 11437 11465 11467
+ 11451 1
+ 1794 2801
= 11469 11470
spec 7066 2795 7067
spec 11471 11449 11472
subst 11455 11457 11438 11468 11473
* 5 3889
* 364 3889
+ 11475 11476
* 17 11369
* 512 11369
+ 11478 11479
= 11480 1
+ 11448 11476
+ 11451 11479
= 11483 11469
= 11479 1
+ 6451 2727
+ 6761 2746
= 11487 1
+ 6127 2727
+ 6146 2746
= 11490 6173
spec 6768 112 6769
refl 11489
law 11493
subst 11491 2727 7046 11492 11494
+ 1 2746
= 11487 11496
refl 11486
law 11498
subst 11497 6451 6127 6770 11499
subst 11488 11489 11449 11495 11500
* 512 8
+ 6761 6767
= 11502 11503
* 519 8
* 519 5
+ 11506 9375
= 11505 11507
all 11508
spec 74 364 1034
spec 11509 1 11510
spec 11504 112 11511
subst 11485 11486 11449 11501 11512
refl 11482
law 11514
subst 11484 11476 11449 11513 11515
+ 1 11479
= 11480 11517
= 11478 1
+ 59 2795
+ 69 2800
= 11521 2802
refl 11520
law 11523
subst 11522 59 64 1800 11524
spec 6312 1 6313
spec 72 112 11526
subst 11519 11520 11448 11525 11527
refl 11477
law 11529
subst 11518 11475 11448 11528 11530
subst 11481 11482 11450 11516 11531
* 11445 1
+ 70 6767
= 11533 11534
* 135 1
+ 238 59
= 11536 11537
all 11538
spec 80 5 1034
spec 11539 364 11540
spec 11535 3889 11541
subst 11447 11477 11450 11532 11542
subst 11447 11450 11438 11474 11543
* 11443 113
* 11445 3681
= 11546 11533
refl 11545
law 11548
subst 11547 113 3889 11010 11549
* 1 3681
= 11440 11551
spec 6399 5 6400
refl 11439
law 11554
subst 11552 475 11443 11553 11555
subst 11442 11545 11444 11550 11556
subst 11442 11444 11438 11544 11557
subst 11441 11439 11438 11558 11555
+ 6127 2795
+ 64 11560
+ 7046 11561
+ 6146 2800
+ 1794 11563
+ 11452 11564
= 11565 1
+ 7046 11560
+ 64 11567
+ 11452 11563
+ 1794 11569
= 11570 6950
= 11569 1
+ 7046 2795
+ 6127 11573
+ 11452 2800
+ 6146 11575
= 11576 6173
+ 11452 1
+ 1 11452
= 11578 11579
spec 15 7046 1034
spec 11580 2795 11581
refl 11574
law 11583
subst 11577 11573 11436 11582 11584
+ 11452 6173
+ 6146 11578
= 11586 11587
* 364 519
+ 11589 8
+ 11589 1
+ 5 11591
= 11590 11592
all 11593
spec 34 7046 1034
spec 11594 6127 11595
spec 11588 2795 11596
subst 11572 11574 11437 11585 11597
refl 11568
law 11599
subst 11571 11567 11437 11598 11600
+ 11452 6950
+ 1794 11578
= 11602 11603
spec 11594 64 11595
spec 11604 11560 11605
subst 11566 11568 11438 11601 11606
* 475 1
+ 2795 11608
+ 7046 11609
+ 11452 11426
= 11611 11578
= 11426 1
+ 64 6127
+ 2795 11614
+ 1794 6146
+ 2800 11616
= 11617 1
+ 2795 6127
+ 64 11619
+ 2800 6146
+ 1794 11621
= 11622 6950
spec 2803 6127 2804
refl 11620
law 11625
subst 11623 11619 11560 11624 11626
+ 2800 6950
= 11628 11470
spec 9257 64 9258
spec 11629 6127 11630
subst 11618 11620 11561 11627 11631
= 11426 2801
= 11425 1
* 11443 1
* 11445 5
= 11636 1
+ 59 6451
+ 69 6761
= 11639 1
+ 64 6451
+ 1794 6761
= 11642 6950
refl 11641
law 11644
subst 11643 6451 6127 6770 11645
= 11639 6774
refl 11638
law 11648
subst 11647 59 64 1800 11649
subst 11640 11641 11614 11646 11650
spec 11535 1 11541
subst 11637 11638 11614 11651 11652
= 11425 64
refl 11608
law 11655
subst 11654 475 11443 11553 11656
subst 11634 11635 11614 11653 11657
refl 11609
law 11659
subst 11633 11608 11614 11658 11660
subst 11613 11615 11561 11632 11661
refl 11610
law 11663
subst 11612 11609 11561 11662 11664
+ 1 11426
= 11427 11666
+ 2727 11609
refl 11668
law 11669
subst 11667 2727 7046 11492 11670
subst 11435 11610 11562 11665 11671
subst 11435 11562 11438 11607 11672
subst 11435 11438 11439 11559 11673
subst 11429 113 17 11434 11674
subst 11419 475 127 11424 11675
mp 11415 11416 11676
intro 11677
mp 11412 1034 11678
intro 11679
gen 11680
mp 116 1034 11681
intro 11682
dne 11683
mp 11408 1034 11684
intro 11685
gen 11686
mp 131 1034 11687
intro 11688
dne 11689
intro 11690
intro 11691
gen 11692
gen 11693
gen 11694
gen 11695
mp 158 11404 11696
intro 11697
+ 364 112
+ 11699 1
= 11700 133
imp 11701 89
all 11702
imp 11703 89
+ 512 127
+ 11705 1
= 11706 11699
imp 11707 89
all 11708
imp 11709 89
+ 11699 8
= 11711 133
spec 11708 8 1034
+ 11705 18
= 11714 3889
+ 6086 1
= 11714 11716
= 11714 1
+ 112 364
+ 5 11719
+ 1 11720
+ 475 113
+ 6086 3681
= 1 11723
= 11723 1
+ 11443 3889
+ 11445 11369
= 11727 1
+ 1 11719
+ 5 11729
spec 32 11719 6552
+ 364 3889
+ 5 11732
+ 512 11369
+ 17 11734
= 11735 25
= 11734 1
+ 1 11699
+ 5 11705
= 11739 8
spec 6399 112 6400
refl 11738
law 11742
subst 11740 11699 11719 11741 11743
+ 512 8
+ 5 2073
= 11745 11746
+ 519 8
+ 5 3601
= 11748 11749
all 11750
spec 34 364 1034
spec 11751 1 11752
spec 11747 112 11753
subst 11737 11738 11729 11744 11754
refl 11733
law 11756
subst 11736 11732 11729 11755 11757
+ 11445 1
+ 17 2073
= 11759 11760
spec 6203 364 6204
spec 11761 3889 11762
subst 11728 11733 11730 11758 11763
subst 11728 11730 11721 11731 11764
+ 11443 113
+ 11445 3681
= 11767 11759
refl 11766
law 11769
subst 11768 113 3889 11010 11770
+ 1 3681
= 11723 11772
refl 11722
law 11774
subst 11773 475 11443 11553 11775
subst 11725 11766 11726 11771 11776
subst 11725 11726 11721 11765 11777
subst 11724 11722 11721 11778 11775
+ 11719 13
+ 127 512
+ 11781 6255
= 11782 1
+ 1 11443
+ 112 11784
+ 5 11445
+ 127 11786
= 11787 1
+ 112 11443
+ 1 11789
+ 127 11445
+ 5 11791
= 11792 8
+ 127 25
= 11794 11355
spec 6693 5 6694
spec 11795 364 11796
refl 11790
law 11798
subst 11793 11789 11720 11797 11799
spec 6703 11443 6704
subst 11788 11790 11721 11800 11801
+ 364 13
+ 112 11803
+ 512 6255
+ 127 11805
= 11806 128
= 11805 1
+ 1 475
+ 5 6086
= 11810 8
refl 11809
law 11812
subst 11811 475 11443 11553 11813
spec 11747 5 11753
subst 11808 11809 11784 11814 11815
refl 11804
law 11817
subst 11807 11803 11784 11816 11818
+ 11781 1
+ 127 2073
= 11820 11821
+ 475 1
= 11823 6690
all 11824
spec 23 112 1034
spec 11825 364 11826
spec 11822 13 11827
subst 11783 11804 11785 11819 11828
subst 11783 11785 11721 11802 11829
+ 11719 8
+ 11781 18
= 11832 11820
refl 11831
law 11834
subst 11833 8 13 6494 11835
+ 1 18
= 11714 11837
refl 11711
law 11839
subst 11838 11699 11719 11741 11840
subst 11718 11831 11780 11836 11841
subst 11718 11780 11721 11830 11842
subst 11718 11721 11722 11779 11843
subst 11717 113 17 11434 11844
subst 11715 475 127 11424 11845
mp 11712 11713 11846
intro 11847
mp 11710 1034 11848
intro 11849
gen 11850
mp 116 1034 11851
intro 11852
dne 11853
mp 11704 1034 11854
intro 11855
gen 11856
mp 131 1034 11857
intro 11858
dne 11859
intro 11860
intro 11861
gen 11862
gen 11863
gen 11864
gen 11865
mp 145 11698 11866
intro 11867
= 6701 17
spec 1965 8 1034
+ 364 18
= 11871 1
= 11871 13
= 1 3496
subst 11874 3681 112 1034 3688
refl 112
law 11876
subst 8055 112 3681 11875 11877
+ 1 11369
+ 3496 5
= 1 11880
= 11880 1
+ 3886 5
= 11883 1
+ 5 2978
spec 32 127 6552
+ 17 475
= 11887 25
spec 6461 1 6462
refl 6702
law 11890
subst 11888 128 2978 11889 11891
+ 3886 1
+ 17 1963
= 11893 11894
spec 6203 127 6204
spec 11895 1 11896
subst 11884 6702 11885 11892 11897
subst 11884 11885 11879 11886 11898
= 11880 13
spec 6461 5 6462
refl 6999
law 11902
subst 11900 3681 11369 11901 11903
subst 11882 11378 11879 11899 11904
subst 11881 6999 11879 11905 11903
+ 127 13
+ 364 6255
= 11908 1
+ 5 3496
= 11910 8
refl 11772
law 11912
subst 11911 3681 11369 11901 11913
all 11747
spec 34 127 1034
spec 11915 1 11916
spec 6692 5 11917
subst 11909 11772 11879 11914 11918
= 11871 1963
refl 6701
law 11921
subst 11920 8 13 6494 11922
subst 11872 11907 11879 11919 11923
subst 11872 11879 6999 11906 11924
subst 11873 3681 112 11878 11925
subst 11872 113 17 11434 11926
mp 11869 11870 11927
intro 11928
mp 1967 1034 11929
intro 11930
gen 11931
mp 116 1034 11932
intro 11933
dne 11934
mp 5755 1034 11935
intro 11936
gen 11937
mp 116 1034 11938
intro 11939
dne 11940
intro 11941
intro 11942
gen 11943
gen 11944
gen 11945
mp 126 11868 11946
intro 11947
= 2632 1
spec 106 0 1034
= 8816 1
subst 11951 5 1 1034 8820
mp 11949 11950 11952
intro 11953
intro 11954
gen 11955
gen 11956
mp 111 11948 11957
intro 11958
= 1382 193
spec 100 51 1034
= 1 6
subst 11962 193 216 2654 11165
subst 2630 216 193 11963 2627
mp 11960 11961 11964
intro 11965
gen 11966
mp 103 11959 11967
intro 11968
spec 95 1 1034
spec 3 1 1034
mp 3 11970 11971
intro 11972
gen 11973
mp 98 11969 11974
intro 11975
= 1298 1
spec 90 0 1034
mp 11977 11978 2636
intro 11979
gen 11980
mp 93 11976 11981
intro 11982
* 69 193
* 5 193
* 17 11985
= 11984 11986
imp 84 11987
all 11988
* 59 0
* 1 0
* 5 11991
= 11990 11992
ind 84
* 69 0
= 11995 1
* 5 0
= 2422 70
= 1 11997
mul0 1
law 12000
refl 11991
law 12002
subst 11999 11991 0 12001 12003
refl 11997
law 12005
subst 11998 0 11991 12004 12006
= 1 2422
mul0 5
law 12009
subst 12008 11997 0 12010 12006
subst 1780 11997 11992 12007 12011
mul0 59
law 12013
subst 11996 0 11992 12012 12014
mp 11993 11994 12015
* 348 6
= 12017 1
+ 82 69
* 348 5
+ 12020 348
= 12021 1
+ 83 69
+ 9482 348
= 12024 1
+ 59 5
* 17 12026
+ 69 17
* 112 12028
= 12029 238
* 17 6
= 1 12031
mulS 5 1
law 12033
refl 11985
law 12035
subst 12032 11985 12026 12034 12036
refl 12027
law 12038
subst 12030 12026 11985 12037 12039
= 1 12029
+ 69 1
* 112 12042
+ 9482 238
= 12043 12044
spec 7132 59 7133
spec 12045 5 12046
subst 12041 12027 12023 12047 12039
subst 12025 12027 11986 12040 12048
= 12021 8601
refl 12019
law 12051
subst 12050 82 83 1034 12052
subst 12022 12023 11986 12049 12053
mulS 69 1
law 12055
subst 12018 12019 11986 12054 12056
intro 12057
gen 12058
mp 11989 12016 12059
gen 12060
gen 12061
mp 87 11983 12062
intro 12063
+ 112 17
* 12065 5
= 12066 1
* 1 18
* 5 12065
= 12069 1
+ 1797 64
+ 2795 1794
= 12072 1
+ 70 64
+ 148 1794
= 12075 2370
spec 66 1 1034
spec 65 5 12077
refl 12074
law 12079
subst 12076 64 59 12078 12080
+ 1 1794
= 12072 12082
spec 65 17 12077
refl 12071
law 12085
subst 12083 1797 70 12084 12086
subst 12073 12074 77 12081 12087
* 5 113
+ 2795 59
= 12089 12090
spec 73 17 3325
spec 12091 5 12092
subst 12070 12071 77 12088 12093
* 12065 1
* 1 12065
= 12095 12096
spec 66 18 1034
spec 12097 1 12098
subst 12067 12068 77 12094 12099
gen 12100
gen 12101
gen 12102
mp 81 12064 12103
intro 12104
* 17 11189
* 17 193
+ 69 12107
= 12106 12108
imp 72 12109
all 12110
* 5 1298
+ 59 11997
= 12112 12113
ind 72
* 17 2632
= 12116 1
= 69 1
+ 59 0
+ 69 0
= 12120 12042
refl 12119
law 12122
subst 12121 0 11997 12011 12123
= 1 12120
add0 59
law 12126
subst 12125 12119 59 12127 12123
subst 12118 12119 12113 12124 12128
= 12116 70
refl 12112
law 12131
subst 12130 1298 1 2636 12132
subst 12117 59 12113 12129 12133
mp 12114 12115 12134
* 112 11203
= 12136 1
* 17 9
s 18
* 112 12139
= 12140 1
+ 68 17
* 112 18
+ 12143 112
= 12144 1
+ 71 17
+ 348 148
+ 12147 112
= 12148 1
+ 70 17
+ 69 12150
+ 148 112
+ 348 12152
= 12153 1895
* 112 6
= 1 12155
mulS 17 1
law 12157
refl 12107
law 12159
subst 12156 12107 12150 12158 12160
refl 12151
law 12162
subst 12154 12150 12107 12161 12163
+ 12147 1
+ 348 2370
= 12165 12166
+ 1904 5
+ 12168 1
+ 1904 8
= 12169 12170
all 12171
spec 23 69 1034
spec 12172 70 12173
spec 12167 17 12174
subst 12149 12151 12108 12164 12175
= 12144 3889
refl 12142
law 12178
subst 12177 68 71 1034 12179
subst 12145 12146 12108 12176 12180
mulS 17 8
law 12182
subst 12141 12142 12108 12181 12183
= 12136 238
addS 5 1
law 12186
refl 12106
law 12188
subst 12185 11189 9 12187 12189
subst 12137 12138 12108 12184 12190
intro 12191
gen 12192
mp 12111 12135 12193
gen 12194
gen 12195
mp 75 12105 12196
intro 12197
= 11985 10251
imp 65 12199
all 12200
= 11991 48
ind 65
= 11997 1
subst 2461 48 0 2459 2463
subst 12204 0 48 12205 12001
mp 12202 12203 12206
= 12031 1
= 12028 1
+ 64 5
* 6 17
= 1 12211
spec 62 1 1034
spec 61 5 12213
refl 10251
law 12215
subst 12212 10251 12210 12214 12216
= 12028 42
refl 12026
law 12219
subst 12218 59 64 1034 12220
subst 12209 12210 10251 12217 12221
subst 12208 12026 10251 12222 12034
intro 12223
gen 12224
mp 12201 12207 12225
gen 12226
mp 67 12198 12227
intro 12228
* 6 193
+ 11985 193
= 12230 12231
imp 61 12232
all 12233
+ 11991 0
= 10375 12235
ind 61
= 10379 1
+ 11997 0
= 1 12239
add0 11991
law 12241
refl 12235
law 12243
subst 12240 12235 11991 12242 12244
subst 1780 11991 12235 12245 12004
subst 12238 0 12235 12246 10383
mp 12236 12237 12247
* 168 6
= 12249 1
+ 9047 168
= 12251 1
+ 60 6
+ 69 5
+ 12254 168
= 12255 1
+ 60 5
s 12257
+ 12254 17
s 12259
= 12260 1
+ 12026 1
s 12262
+ 12028 5
s 12264
= 12265 1
+ 12026 193
+ 12028 6
= 12268 11191
refl 12267
law 12270
subst 12269 12026 11985 12037 12271
= 1 12268
addS 12026 1
law 12274
subst 12273 12267 12263 12275 12271
subst 12266 12267 12231 12272 12276
= 12260 193
+ 12254 1
+ 12042 5
= 12279 12280
+ 445 1
+ 1895 5
= 12282 12283
all 12284
spec 29 59 1034
spec 12285 1 12286
spec 12281 5 12287
refl 12258
law 12289
subst 12278 12257 12262 12288 12290
subst 12261 12263 12231 12277 12291
addS 60 5
law 12293
subst 12256 12258 12231 12292 12294
= 12251 11195
subst 12296 58 60 1034 10499
subst 12252 12253 12231 12295 12297
mulS 6 1
law 12299
subst 12250 10497 12231 12298 12300
intro 12301
gen 12302
mp 12234 12248 12303
gen 12304
mp 63 12229 12305
intro 12306
* 51 193
= 12308 193
imp 56 12309
all 12310
* 51 0
= 12312 0
ind 56
mul0 51
law 12315
mp 12313 12314 12316
* 51 6
= 12318 1
+ 55 51
+ 1221 51
= 12321 1
+ 55 0
s 12323
+ 1221 0
s 12325
= 12326 1
subst 2646 55 1 1034 2649
= 12326 193
add0 55
law 12330
refl 12324
law 12332
subst 12329 12323 55 12331 12333
subst 12327 2615 193 12328 12334
addS 55 0
law 12336
subst 12322 12324 193 12335 12337
mulS 51 1
law 12339
subst 12319 12320 193 12338 12340
intro 12341
gen 12342
mp 12311 12317 12343
mp 57 12307 12344
intro 12345
= 3314 1
+ 11991 1
+ 11997 5
= 12349 1
= 12349 13
refl 12348
law 12352
subst 12351 11991 0 12001 12353
subst 12350 2 1 11971 12354
mulS 1 0
law 12356
subst 12347 12348 1 12355 12357
gen 12358
mp 54 12346 12359
intro 12360
* 0 193
= 12362 0
imp 49 12363
all 12364
= 717 0
ind 49
mp 12366 12367 3471
* 0 6
= 12369 1
+ 48 0
+ 2460 0
= 12372 1
add0 48
law 12374
subst 12373 48 0 1034 12375
mulS 0 1
law 12377
subst 12370 12371 0 12376 12378
intro 12379
gen 12380
mp 12365 12368 12381
mp 50 12361 12382
intro 12383
= 113 25
imp 12385 5057
= 128 8
= 127 5
imp 12387 12388
all 12389
spec 40 17 1034
spec 12390 5 12391
spec 12386 1 12392
= 135 1
= 11251 1
spec 14 5 2626
subst 12395 13 8 12396 1034
subst 12394 42 8 12397 11287
mp 36 12393 12398
intro 12399
gen 12400
gen 12401
gen 12402
mp 47 12384 12403
intro 12404
+ 17 193
= 12406 11189
imp 12407 37
imp 38 12408
all 12409
= 2632 1298
imp 12411 104
ind 38
subst 11951 1298 1 2636 1034
subst 1158 2632 1 12414 11208
intro 12415
mp 12412 12413 12416
= 11246 9
inj 25 8
law 12419
+ 112 6
= 12421 1
subst 12422 11189 9 12187 1034
= 1 12421
addS 17 1
law 12425
refl 12406
law 12427
subst 12424 12406 11246 12426 12428
subst 11249 12406 9 12423 12429
mp 12418 12420 12430
mp 36 1034 12431
intro 12432
intro 12433
gen 12434
mp 12410 12417 12435
gen 12436
gen 12437
mp 41 12405 12438
intro 12439
+ 112 18
= 12441 1
+ 12065 5
= 12443 1
+ 6255 1
+ 17 112
+ 12446 1
= 12447 6977
spec 6203 17 6204
spec 12448 1 12449
= 12443 13
spec 3890 5 3891
refl 19
law 12453
subst 12451 18 6255 12452 12454
subst 12444 12445 31 12450 12455
= 1 12443
+ 12065 1
= 12458 6976
spec 7001 5 7002
spec 12459 1 12460
subst 12457 19 20 12461 12454
subst 12442 19 31 12456 12462
gen 12463
gen 12464
gen 12465
mp 35 12440 12466
intro 12467
+ 17 13
+ 135 17
= 1 12470
spec 7001 1 7002
spec 6202 5 12472
refl 26
law 12474
subst 12471 26 12469 12473 12475
= 12441 113
refl 20
law 12478
subst 12477 8 13 6494 12479
subst 12442 12469 26 12476 12480
subst 12444 20 26 12481 12461
gen 12482
gen 12483
gen 12484
mp 30 12468 12485
intro 12486
+ 18 193
+ 17 11189
= 12488 12489
imp 21 12490
all 12491
+ 8 0
+ 5 1298
= 12493 12494
ind 21
+ 18 0
= 12497 1
= 18 25
= 1 2632
refl 1298
law 12501
subst 12500 1298 1 2636 12502
refl 8
law 12504
subst 12499 1 1298 12503 12505
add0 8
law 12507
subst 12498 8 12494 12506 12508
mp 12495 12496 12509
+ 12065 6
= 12511 1
s 19
s 12443
= 12514 1
s 20
s 12441
= 12517 1
+ 17 9
+ 112 12139
= 12520 113
= 1 11203
subst 12522 11189 9 12187 11219
refl 12519
law 12524
subst 12521 9 11189 12523 12525
= 1 12520
addS 17 8
law 12528
subst 12527 12519 12516 12529 12525
subst 12518 12519 12489 12526 12530
= 12514 193
refl 12513
law 12533
subst 12532 19 20 1034 12534
subst 12515 12516 12489 12531 12535
addS 18 1
law 12537
subst 12512 12513 12489 12536 12538
intro 12539
gen 12540
mp 12492 12510 12541
gen 12542
gen 12543
mp 24 12487 12544
intro 12545
= 11189 8787
imp 14 12547
all 12548
= 1298 2
ind 14
+ 0 5
= 1 12552
refl 2
law 12554
subst 12553 2 1 11971 12555
subst 11949 1 2 12556 2636
mp 12550 12551 12557
= 12139 1
s 13
= 1 8790
spec 11 1 1034
spec 10 5 12562
subst 12561 8787 12560 12563 8840
= 12139 193
refl 9
law 12566
subst 12565 8 13 1034 12567
subst 12559 12560 8787 12564 12568
subst 11204 9 8787 12569 12187
intro 12570
gen 12571
mp 12549 12558 12572
gen 12573
mp 16 12546 12574
intro 12575
+ 6 193
s 11189
= 12577 12578
imp 10 12579
all 12580
+ 193 0
= 12582 2631
ind 10
+ 6 0
= 12585 1
subst 11142 1 1298 12503 11165
add0 193
law 12588
subst 12586 193 2631 12587 12589
mp 12583 12584 12590
+ 168 6
= 12592 1
s 7
s 8793
= 12595 1
s 9
s 12139
= 12598 193
refl 12597
law 12600
subst 12599 9 11189 12523 12601
= 12595 193
refl 12594
law 12604
subst 12603 7 9 1034 12605
subst 12596 12597 12578 12602 12606
addS 6 1
law 12608
subst 12593 12594 12578 12607 12609
intro 12610
gen 12611
mp 12581 12591 12612
gen 12613
mp 12 12576 12614
intro 12615
+ 0 193
= 12617 193
imp 3 12618
all 12619
= 3466 0
ind 3
mp 12621 12622 3468
+ 0 6
= 12624 1
s 2
s 12552
= 12627 193
refl 12626
law 12629
subst 12628 2 1 1034 12630
addS 0 1
law 12632
subst 12625 12626 193 12631 12633
intro 12634
gen 12635
mp 12620 12623 12636
mp 4 12616 12637"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + n2)) → False)) → False) → False)) → False) → ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ 0)) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = (Nat.succ 0)) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = (Nat.succ 0))))) → False)) → False) → (n3 = (n2 * (Nat.succ 0)))) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ 0)) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = (Nat.succ 0)) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = (Nat.succ 0))))) → False)) → False) → False) → (n3 = n2)) → False)) → False) → ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = (Nat.succ (Nat.succ 0)))))) → False)) → False) → (n4 = (n3 * (Nat.succ (Nat.succ 0))))) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = (Nat.succ (Nat.succ 0)))))) → False)) → False) → False) → (n4 = n3)) → False)) → False) → (((n2 = (Nat.succ 0)) → ((((n3 = (Nat.succ 0)) → ((n4 = (Nat.succ (Nat.succ 0))) → False)) → False) → False)) → False)))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + n2)))) → (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ 0))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = (Nat.succ 0))) → (((n5 = (Nat.succ 0)) → False) → (n5 = (Nat.succ 0)))))) → (n3 = (n2 * (Nat.succ 0)))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ 0))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = (Nat.succ 0))) → (((n5 = (Nat.succ 0)) → False) → (n5 = (Nat.succ 0)))))) → False) → (n3 = n2))) → (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = (Nat.succ (Nat.succ 0)))) → (((n5 = (Nat.succ 0)) → False) → (n5 = (Nat.succ (Nat.succ 0))))))) → (n4 = (n3 * (Nat.succ (Nat.succ 0))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = (Nat.succ (Nat.succ 0)))) → (((n5 = (Nat.succ 0)) → False) → (n5 = (Nat.succ (Nat.succ 0))))))) → False) → (n4 = n3))) → ((n2 = (Nat.succ 0)) ∧ ((n3 = (Nat.succ 0)) ∧ (n4 = (Nat.succ (Nat.succ 0))))))))))))))) :=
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
