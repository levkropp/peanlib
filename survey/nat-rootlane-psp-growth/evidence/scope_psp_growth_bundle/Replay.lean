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
= 85 26
imp 86 10
all 87
imp 88 10
s 84
+ 90 2
= 91 4
imp 92 10
all 93
imp 94 10
+ 83 2
= 96 26
imp 97 10
all 98
imp 99 10
+ 83 4
v n5
= 101 102
imp 100 103
+ 26 2
= 105 83
imp 106 10
all 107
imp 108 10
= 4 82
imp 109 110
imp 111 10
imp 104 112
imp 113 10
* 83 6
s 115
= 85 116
imp 117 10
all 118
imp 119 10
* 2 116
+ 121 83
= 14 122
imp 123 10
all 124
imp 125 10
imp 126 10
imp 120 127
imp 128 10
= 25 40
imp 130 10
all 131
imp 132 10
v n10
* 6 134
s 135
+ 136 2
s 24
* 138 0
s 139
= 137 140
imp 141 10
all 142
imp 143 10
* 2 140
+ 145 135
= 4 146
imp 147 10
all 148
imp 149 10
imp 150 10
imp 144 151
imp 152 10
imp 64 153
imp 133 154
all 155
all 156
s 102
+ 158 2
s 26
* 160 6
s 161
= 159 162
imp 163 10
all 164
imp 165 10
* 2 162
+ 167 102
= 14 168
imp 169 10
all 170
imp 171 10
imp 172 10
imp 166 173
imp 174 10
imp 175 10
imp 157 176
imp 177 10
imp 178 10
imp 129 179
imp 180 10
imp 181 10
all 182
imp 183 10
imp 184 10
all 185
imp 186 10
= 96 0
imp 188 10
all 189
imp 190 10
+ 83 6
= 192 14
imp 191 193
+ 0 2
= 195 83
imp 196 10
all 197
imp 198 10
= 6 82
imp 199 200
imp 201 10
imp 194 202
imp 203 10
= 2 82
imp 110 205
= 96 102
imp 207 10
all 208
imp 209 10
= 32 26
imp 211 10
all 212
imp 213 10
* 102 6
+ 215 2
= 216 14
imp 217 10
imp 214 218
imp 219 10
imp 220 10
all 221
imp 222 10
imp 210 223
imp 224 10
imp 206 225
imp 226 10
+ 5 2
= 228 6
imp 229 10
all 230
imp 231 10
imp 227 232
imp 204 233
imp 187 234
imp 114 235
imp 95 236
imp 89 237
all 238
all 239
all 240
all 241
all 242
all 243
= 85 4
imp 245 10
all 246
imp 247 10
= 91 0
imp 249 10
all 250
imp 251 10
= 25 33
imp 253 10
all 254
imp 255 10
* 6 40
s 257
+ 258 2
= 259 140
imp 260 10
all 261
imp 262 10
+ 145 257
= 4 264
imp 265 10
all 266
imp 267 10
imp 268 10
imp 263 269
imp 270 10
imp 64 271
imp 256 272
all 273
all 274
* 158 6
s 276
= 228 277
imp 278 10
all 279
imp 280 10
* 2 277
+ 282 4
= 14 283
imp 284 10
all 285
imp 286 10
imp 287 10
imp 281 288
imp 289 10
imp 290 10
imp 275 291
imp 292 10
imp 293 10
imp 129 294
imp 295 10
imp 296 10
all 297
imp 298 10
imp 299 10
all 300
imp 301 10
= 1 82
imp 303 205
= 96 5
imp 305 10
all 306
imp 307 10
= 32 158
imp 309 10
all 310
imp 311 10
+ 7 2
+ 14 83
= 313 314
imp 315 10
imp 312 316
imp 317 10
imp 318 10
all 319
imp 320 10
imp 308 321
imp 322 10
imp 304 323
imp 324 10
= 85 6
imp 326 10
all 327
imp 328 10
imp 325 329
imp 302 330
imp 252 331
imp 248 332
all 333
all 334
all 335
all 336
= 85 33
imp 338 10
all 339
imp 340 10
= 91 102
imp 342 10
all 343
imp 344 10
= 96 33
imp 346 10
all 347
imp 348 10
+ 83 102
= 350 26
imp 349 351
+ 33 2
= 353 83
imp 354 10
all 355
imp 356 10
= 102 82
imp 357 358
imp 359 10
imp 352 360
imp 361 10
v n9
= 25 363
imp 364 10
all 365
imp 366 10
v n11
* 6 368
s 369
+ 370 2
= 371 140
imp 372 10
all 373
imp 374 10
+ 145 369
= 4 376
imp 377 10
all 378
imp 379 10
imp 380 10
imp 375 381
imp 382 10
imp 64 383
imp 367 384
all 385
all 386
+ 160 2
s 33
* 389 6
s 390
= 388 391
imp 392 10
all 393
imp 394 10
* 2 391
+ 396 26
= 14 397
imp 398 10
all 399
imp 400 10
imp 401 10
imp 395 402
imp 403 10
imp 404 10
imp 387 405
imp 406 10
imp 407 10
imp 129 408
imp 409 10
imp 410 10
all 411
imp 412 10
imp 413 10
all 414
imp 415 10
= 96 4
imp 417 10
all 418
imp 419 10
+ 83 14
= 421 0
imp 420 422
+ 4 2
= 424 83
imp 425 10
all 426
imp 427 10
= 14 82
imp 428 429
imp 430 10
imp 423 431
imp 432 10
imp 358 200
= 32 33
imp 435 10
all 436
imp 437 10
* 26 14
+ 439 2
= 440 0
imp 441 10
imp 438 442
imp 443 10
imp 444 10
all 445
imp 446 10
imp 100 447
imp 448 10
imp 434 449
imp 450 10
= 160 82
imp 452 205
= 96 389
imp 454 10
all 455
imp 456 10
s 40
= 32 458
imp 459 10
all 460
imp 461 10
+ 390 2
+ 4 83
= 463 464
imp 465 10
imp 462 466
imp 467 10
imp 468 10
all 469
imp 470 10
imp 457 471
imp 472 10
imp 453 473
imp 474 10
* 14 6
= 159 476
imp 477 10
all 478
imp 479 10
imp 475 480
imp 451 481
imp 433 482
imp 416 483
imp 362 484
imp 345 485
imp 341 486
all 487
all 488
all 489
all 490
all 491
all 492
all 493
v n12
= 85 495
imp 496 10
all 497
imp 498 10
* 84 2
+ 500 83
= 368 501
imp 502 10
all 503
imp 504 10
= 96 495
imp 506 10
all 507
imp 508 10
+ 83 363
= 510 368
imp 509 511
+ 495 2
= 513 83
imp 514 10
all 515
imp 516 10
= 363 82
imp 517 518
imp 519 10
imp 512 520
imp 521 10
v n15
= 25 523
imp 524 10
all 525
imp 526 10
v n16
* 6 528
s 529
+ 530 2
= 531 140
imp 532 10
all 533
imp 534 10
+ 145 529
= 4 536
imp 537 10
all 538
imp 539 10
imp 540 10
imp 535 541
imp 542 10
imp 64 543
imp 527 544
all 545
all 546
s 368
+ 548 2
v n13
s 550
* 551 6
s 552
= 549 553
imp 554 10
all 555
imp 556 10
* 2 553
+ 558 368
= 14 559
imp 560 10
all 561
imp 562 10
imp 563 10
imp 557 564
imp 565 10
imp 566 10
imp 547 567
imp 568 10
imp 569 10
imp 129 570
imp 571 10
imp 572 10
all 573
imp 574 10
imp 575 10
all 576
imp 577 10
= 96 363
imp 579 10
all 580
imp 581 10
+ 83 33
= 583 40
imp 582 584
+ 363 2
= 586 83
imp 587 10
all 588
imp 589 10
= 33 82
imp 590 591
imp 592 10
imp 585 593
imp 594 10
= 26 82
imp 518 596
= 96 134
imp 598 10
all 599
imp 600 10
= 32 368
imp 602 10
all 603
imp 604 10
* 134 33
+ 606 2
= 607 40
imp 608 10
imp 605 609
imp 610 10
imp 611 10
all 612
imp 613 10
imp 601 614
imp 615 10
imp 597 616
imp 617 10
= 548 82
imp 619 358
s 495
= 96 621
imp 622 10
all 623
imp 624 10
= 32 551
imp 626 10
all 627
imp 628 10
* 621 26
+ 630 2
+ 363 83
= 631 632
imp 633 10
imp 629 634
imp 635 10
imp 636 10
all 637
imp 638 10
imp 625 639
imp 640 10
imp 620 641
imp 642 10
* 84 523
= 25 644
imp 645 10
all 646
imp 647 10
imp 648 544
all 649
all 650
+ 389 2
* 84 550
s 653
* 654 6
s 655
= 652 656
imp 657 10
all 658
imp 659 10
* 2 656
+ 661 33
= 14 662
imp 663 10
all 664
imp 665 10
imp 666 10
imp 660 667
imp 668 10
imp 669 10
imp 651 670
imp 671 10
imp 672 10
imp 129 673
imp 674 10
imp 675 10
all 676
imp 677 10
imp 678 10
all 679
imp 680 10
= 25 84
imp 682 10
all 683
imp 684 10
imp 685 544
all 686
all 687
* 90 6
s 689
= 388 690
imp 691 10
all 692
imp 693 10
* 2 690
+ 695 26
= 14 696
imp 697 10
all 698
imp 699 10
imp 700 10
imp 694 701
imp 702 10
imp 703 10
imp 688 704
imp 705 10
imp 706 10
imp 129 707
imp 708 10
imp 709 10
all 710
imp 711 10
imp 712 10
all 713
imp 714 10
= 192 4
imp 210 716
+ 102 2
= 718 83
imp 719 10
all 720
imp 721 10
imp 722 200
imp 723 10
imp 717 724
imp 725 10
imp 429 205
= 32 4
imp 728 10
all 729
imp 730 10
* 0 6
+ 732 2
= 733 14
imp 734 10
imp 731 735
imp 736 10
imp 737 10
all 738
imp 739 10
imp 191 740
imp 741 10
imp 727 742
imp 743 10
* 26 102
= 745 2
imp 744 746
imp 726 747
imp 433 748
imp 715 749
imp 681 750
imp 643 751
imp 618 752
imp 595 753
imp 578 754
imp 522 755
imp 505 756
imp 499 757
all 758
all 759
all 760
all 761
all 762
all 763
all 764
all 765
all 766
all 767
all 768
all 769
= 96 368
imp 771 10
all 772
imp 773 10
+ 83 40
= 775 363
imp 601 776
+ 134 2
= 778 83
imp 779 10
all 780
imp 781 10
= 40 82
imp 782 783
imp 784 10
imp 777 785
imp 786 10
= 25 550
imp 788 10
all 789
imp 790 10
* 6 523
s 792
+ 793 2
= 794 140
imp 795 10
all 796
imp 797 10
+ 145 792
= 4 799
imp 800 10
all 801
imp 802 10
imp 803 10
imp 798 804
imp 805 10
imp 64 806
imp 791 807
all 808
all 809
s 134
+ 811 2
* 548 6
s 813
= 812 814
imp 815 10
all 816
imp 817 10
* 2 814
+ 819 134
= 14 820
imp 821 10
all 822
imp 823 10
imp 824 10
imp 818 825
imp 826 10
imp 827 10
imp 810 828
imp 829 10
imp 830 10
imp 129 831
imp 832 10
imp 833 10
all 834
imp 835 10
imp 836 10
all 837
imp 838 10
v n14
= 25 840
imp 841 10
all 842
imp 843 10
imp 844 807
all 845
all 846
s 363
+ 848 2
* 621 6
s 850
= 849 851
imp 852 10
all 853
imp 854 10
* 2 851
+ 856 363
= 14 857
imp 858 10
all 859
imp 860 10
imp 861 10
imp 855 862
imp 863 10
imp 864 10
imp 847 865
imp 866 10
imp 867 10
imp 129 868
imp 869 10
imp 870 10
all 871
imp 872 10
imp 873 10
all 874
imp 875 10
* 84 840
= 25 877
imp 878 10
all 879
imp 880 10
imp 881 807
all 882
all 883
+ 458 2
* 84 495
s 886
* 887 6
s 888
= 885 889
imp 890 10
all 891
imp 892 10
* 2 889
+ 894 40
= 14 895
imp 896 10
all 897
imp 898 10
imp 899 10
imp 893 900
imp 901 10
imp 902 10
imp 884 903
imp 904 10
imp 905 10
imp 129 906
imp 907 10
imp 908 10
all 909
imp 910 10
imp 911 10
all 912
imp 913 10
imp 685 807
all 915
all 916
= 652 690
imp 918 10
all 919
imp 920 10
+ 695 33
= 14 922
imp 923 10
all 924
imp 925 10
imp 926 10
imp 921 927
imp 928 10
imp 929 10
imp 917 930
imp 931 10
imp 932 10
imp 129 933
imp 934 10
imp 935 10
all 936
imp 937 10
imp 938 10
all 939
imp 940 10
= 96 40
imp 942 10
all 943
imp 944 10
+ 83 0
= 946 33
imp 945 947
+ 40 2
= 949 83
imp 950 10
all 951
imp 952 10
= 0 82
imp 953 954
imp 955 10
imp 948 956
imp 957 10
= 421 4
imp 210 959
imp 722 429
imp 961 10
imp 960 962
imp 963 10
= 192 102
imp 100 965
imp 109 200
imp 967 10
imp 966 968
imp 969 10
= 195 14
imp 971 10
all 972
imp 973 10
+ 14 2
= 975 6
imp 974 976
= 975 0
imp 978 10
all 979
imp 980 10
imp 981 205
imp 982 10
imp 977 983
imp 984 10
* 134 0
+ 26 134
* 986 987
= 2 988
imp 985 989
imp 970 990
imp 964 991
imp 958 992
imp 941 993
imp 914 994
imp 876 995
imp 839 996
imp 787 997
imp 601 998
imp 774 999
all 1000
all 1001
all 1002
all 1003
all 1004
all 1005
all 1006
all 1007
all 1008
all 1009
all 1010
imp 1011 10
imp 770 1012
imp 1013 10
imp 1014 10
imp 494 1015
imp 1016 10
imp 1017 10
imp 337 1018
imp 1019 10
imp 1020 10
imp 244 1021
imp 1022 10
imp 1023 10
imp 81 1024
imp 1025 10"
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
= 59 0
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
* 51 5
s 727
= 226 728
imp 729 89
all 730
imp 731 89
* 1 728
+ 733 0
= 17 734
imp 735 89
all 736
imp 737 89
imp 738 89
imp 732 739
imp 740 89
= 7 0
imp 742 89
all 743
imp 744 89
s 51
+ 746 1
= 747 728
imp 748 89
all 749
imp 750 89
+ 733 51
= 17 752
imp 753 89
all 754
imp 755 89
imp 756 89
imp 751 757
imp 758 89
= 179 529
imp 760 89
all 761
imp 762 89
v n10
* 5 764
s 765
+ 766 1
s 178
* 768 122
s 769
= 767 770
imp 771 89
all 772
imp 773 89
* 1 770
+ 775 765
= 137 776
imp 777 89
all 778
imp 779 89
imp 780 89
imp 774 781
imp 782 89
imp 335 783
imp 763 784
all 785
all 786
* 573 5
s 788
= 675 789
imp 790 89
all 791
imp 792 89
* 1 789
+ 794 122
= 17 795
imp 796 89
all 797
imp 798 89
imp 799 89
imp 793 800
imp 801 89
imp 802 89
imp 787 803
imp 804 89
imp 805 89
imp 759 806
imp 807 89
imp 808 89
all 809
imp 810 89
imp 811 89
all 812
imp 813 89
s 18
+ 815 1
s 293
* 817 137
s 818
= 816 819
imp 820 89
all 821
imp 822 89
* 1 819
+ 824 18
= 374 825
imp 826 89
all 827
imp 828 89
imp 829 89
imp 823 830
imp 831 89
imp 832 89
imp 814 833
imp 834 89
imp 835 89
imp 479 836
imp 837 89
imp 838 89
all 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 745 844
all 845
imp 846 89
imp 741 847
imp 848 89
imp 849 89
imp 741 850
imp 851 89
imp 852 89
all 853
imp 854 89
imp 855 89
all 856
imp 857 89
all 858
= 179 0
imp 860 89
all 861
imp 862 89
* 5 374
s 864
+ 865 1
= 866 770
imp 867 89
all 868
imp 869 89
+ 775 864
= 137 871
imp 872 89
all 873
imp 874 89
imp 875 89
imp 870 876
imp 877 89
imp 335 878
imp 863 879
all 880
all 881
imp 759 89
imp 882 883
imp 884 89
imp 885 89
imp 759 886
imp 887 89
imp 888 89
all 889
imp 890 89
imp 891 89
all 892
imp 893 89
all 894
* 178 700
s 896
= 7 897
imp 898 89
all 899
imp 900 89
v n9
* 1 897
+ 903 5
= 902 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 901 909
imp 910 89
imp 911 538
imp 521 912
all 913
all 914
= 179 122
imp 916 89
all 917
imp 918 89
= 374 653
imp 920 89
all 921
imp 922 89
imp 923 89
imp 651 924
imp 925 89
imp 926 538
imp 919 927
imp 915 928
all 929
all 930
all 931
all 932
all 933
all 934
all 935
* 5 529
s 937
+ 938 1
= 939 770
imp 940 89
all 941
imp 942 89
+ 775 937
= 137 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 943 949
imp 950 89
imp 335 951
imp 693 952
all 953
all 954
imp 689 89
imp 955 956
imp 957 89
imp 958 89
imp 759 959
imp 960 89
imp 961 89
all 962
imp 963 89
imp 964 89
all 965
imp 966 89
s 522
= 179 968
imp 969 89
all 970
imp 971 89
imp 972 952
all 973
all 974
* 122 374
s 976
+ 977 1
s 571
* 979 5
s 980
= 978 981
imp 982 89
all 983
imp 984 89
* 1 981
+ 986 976
= 17 987
imp 988 89
all 989
imp 990 89
imp 991 89
imp 985 992
imp 993 89
imp 994 89
imp 975 995
imp 996 89
imp 997 89
imp 759 998
imp 999 89
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
all 1004
imp 1005 89
imp 967 1006
all 1007
all 1008
all 1009
imp 967 89
all 1011
imp 1012 89
all 1013
all 1014
= 572 789
imp 1016 89
all 1017
imp 1018 89
+ 794 137
= 17 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 1019 1025
imp 1026 89
= 7 522
imp 1028 89
all 1029
imp 1030 89
v n13
* 5 1032
s 1033
+ 1034 1
= 1035 770
imp 1036 89
all 1037
imp 1038 89
+ 775 1033
= 137 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
imp 1039 1045
imp 1046 89
imp 335 1047
imp 763 1048
all 1049
all 1050
imp 1051 803
imp 1052 89
imp 1053 89
imp 759 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 833
imp 1063 89
imp 1064 89
imp 479 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
imp 1031 1073
all 1074
imp 1075 89
imp 1027 1076
imp 1077 89
imp 1078 89
imp 741 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
* 5 700
s 1088
+ 1089 1
= 1090 770
imp 1091 89
all 1092
imp 1093 89
+ 775 1088
= 137 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 1094 1100
imp 1101 89
imp 335 1102
imp 763 1103
all 1104
all 1105
imp 1106 803
imp 1107 89
imp 1108 89
imp 759 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
+ 137 122
s 1118
+ 1119 1
s 573
* 1121 5
s 1122
= 1120 1123
imp 1124 89
all 1125
imp 1126 89
* 1 1123
+ 1128 1118
= 17 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 1127 1134
imp 1135 89
= 7 968
imp 1137 89
all 1138
imp 1139 89
imp 1140 1073
all 1141
imp 1142 89
imp 1136 1143
imp 1144 89
imp 1145 89
imp 741 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1117 1154
imp 1087 1155
all 1156
all 1157
all 1158
all 1159
= 7 374
imp 1161 89
all 1162
imp 1163 89
v n12
* 5 1165
s 1166
+ 1167 1
= 1168 770
imp 1169 89
all 1170
imp 1171 89
+ 775 1166
= 137 1173
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
imp 1172 1178
imp 1179 89
imp 335 1180
imp 763 1181
all 1182
all 1183
imp 1184 803
imp 1185 89
imp 1186 89
imp 759 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 1195 833
imp 1196 89
imp 1197 89
imp 479 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1164 1206
all 1207
imp 1208 89
imp 689 1209
imp 1210 89
imp 1211 89
imp 741 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
all 1223
all 1224
= 675 374
imp 1226 89
all 1227
imp 1228 89
* 137 122
+ 1230 17
= 1231 374
imp 1232 89
imp 1229 1233
imp 1234 89
* 137 5
+ 1236 1
= 1237 374
imp 1238 89
imp 1164 1239
imp 1240 89
= 122 5
= 17 1
imp 1243 89
imp 1242 1244
imp 1245 89
imp 1241 1246
imp 1235 1247
all 1248
all 1249
all 1250
all 1251
all 1252
all 1253
= 17 0
= 5 0
imp 1255 1256
= 7 137
imp 1258 89
all 1259
imp 1260 89
+ 358 1
= 1262 137
imp 1263 89
imp 1261 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 503 1269
imp 1270 89
imp 1257 1271
imp 1272 89
imp 1255 201
+ 158 1
= 1275 137
imp 1276 89
imp 1261 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
imp 503 1282
imp 1283 89
imp 1274 1284
imp 1285 89
imp 1286 114
imp 1273 1287
all 1288
all 1289
all 1290
all 1291
+ 69 1
= 1293 122
imp 1294 89
imp 433 1295
imp 1296 89
imp 1297 1273
all 1298
all 1299
all 1300
all 1301
= 675 728
imp 1303 89
all 1304
imp 1305 89
+ 733 122
= 17 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1306 1312
imp 1313 89
v n11
* 5 1315
s 1316
+ 1317 1
= 1318 770
imp 1319 89
all 1320
imp 1321 89
+ 775 1316
= 137 1323
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
imp 1322 1328
imp 1329 89
imp 335 1330
imp 763 1331
all 1332
all 1333
imp 1334 803
imp 1335 89
imp 1336 89
imp 759 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 833
imp 1346 89
imp 1347 89
imp 479 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 745 1356
all 1357
imp 1358 89
imp 1314 1359
imp 1360 89
imp 1361 89
imp 741 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
imp 1370 201
all 1371
all 1372
* 5 522
s 1374
+ 1375 1
= 1376 770
imp 1377 89
all 1378
imp 1379 89
+ 775 1374
= 137 1381
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
imp 1380 1386
imp 1387 89
imp 335 1388
imp 863 1389
all 1390
all 1391
imp 1314 89
imp 1392 1393
imp 1394 89
imp 1395 89
imp 759 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
= 1 51
imp 1404 1405
all 1406
all 1407
= 675 981
imp 1409 89
all 1410
imp 1411 89
+ 986 122
= 17 1413
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 1412 1418
imp 1419 89
= 7 573
imp 1421 89
all 1422
imp 1423 89
imp 1424 1206
all 1425
imp 1426 89
imp 1420 1427
imp 1428 89
imp 1429 89
imp 741 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
* 968 5
s 1439
= 572 1440
imp 1441 89
all 1442
imp 1443 89
* 1 1440
+ 1445 137
= 17 1446
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
imp 1444 1451
imp 1452 89
= 7 529
imp 1454 89
all 1455
imp 1456 89
v n14
* 5 1458
s 1459
+ 1460 1
= 1461 770
imp 1462 89
all 1463
imp 1464 89
+ 775 1459
= 137 1466
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
imp 1465 1471
imp 1472 89
imp 335 1473
imp 763 1474
all 1475
all 1476
imp 1477 803
imp 1478 89
imp 1479 89
imp 759 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1488 833
imp 1489 89
imp 1490 89
imp 479 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1457 1499
all 1500
imp 1501 89
imp 1453 1502
imp 1503 89
imp 1504 89
imp 741 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
= 179 700
imp 1514 89
all 1515
imp 1516 89
* 5 902
s 1518
+ 1519 1
= 1520 770
imp 1521 89
all 1522
imp 1523 89
+ 775 1518
= 137 1525
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
imp 1524 1530
imp 1531 89
imp 335 1532
imp 1517 1533
all 1534
all 1535
= 675 1440
imp 1537 89
all 1538
imp 1539 89
+ 1445 122
= 17 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 1540 1546
imp 1547 89
imp 1548 89
imp 1536 1549
imp 1550 89
imp 1551 89
imp 759 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
= 17 8
imp 1561 89
imp 1560 1562
imp 1563 89
imp 1564 89
imp 1513 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1438 1573
all 1574
all 1575
all 1576
imp 1420 89
imp 975 1578
imp 1579 89
imp 1580 89
imp 759 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
* 1 122
= 5 1590
imp 1591 89
imp 1117 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1589 1597
all 1598
all 1599
all 1600
imp 1027 89
imp 1106 1602
imp 1603 89
imp 1604 89
imp 759 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1117 114
imp 1613 1614
all 1615
all 1616
all 1617
all 1618
s 529
= 179 1620
imp 1621 89
all 1622
imp 1623 89
imp 1624 1103
all 1625
all 1626
= 675 1123
imp 1628 89
all 1629
imp 1630 89
+ 1128 122
= 17 1632
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
imp 1631 1637
imp 1638 89
imp 1639 89
imp 1627 1640
imp 1641 89
imp 1642 89
imp 759 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
* 5 122
= 1 1652
imp 1651 1653
imp 1613 1654
all 1655
all 1656
all 1657
all 1658
imp 1031 1499
all 1660
imp 1661 89
imp 1027 1662
imp 1663 89
imp 1664 89
imp 741 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 763 1533
all 1674
all 1675
imp 1676 803
imp 1677 89
imp 1678 89
imp 759 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
+ 158 51
= 1688 1
imp 1687 1689
imp 1673 1690
all 1691
all 1692
all 1693
imp 204 1694
all 1695
all 1696
imp 967 239
all 1698
all 1699
imp 239 1700
all 1701
= 747 529
imp 1703 89
all 1704
imp 1705 89
= 226 529
imp 1707 89
all 1708
imp 1709 89
+ 51 374
= 1711 522
imp 1710 1712
+ 529 1
= 1714 51
imp 1715 89
all 1716
imp 1717 89
= 374 0
imp 1718 1719
imp 1720 89
imp 1713 1721
imp 1722 89
= 179 902
imp 1724 89
all 1725
imp 1726 89
imp 1727 1331
all 1728
all 1729
+ 968 1
* 1620 5
s 1732
= 1731 1733
imp 1734 89
all 1735
imp 1736 89
* 1 1733
+ 1738 522
= 17 1739
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
imp 1737 1744
imp 1745 89
imp 1746 89
imp 1730 1747
imp 1748 89
imp 1749 89
imp 759 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
+ 51 17
= 1759 122
imp 369 1760
= 138 51
imp 1762 89
all 1763
imp 1764 89
imp 1765 1255
imp 1766 89
imp 1761 1767
imp 1768 89
imp 1719 1256
= 226 522
imp 1771 89
all 1772
imp 1773 89
* 522 17
+ 1775 1
= 1776 122
imp 1777 89
imp 1457 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1774 1783
imp 1784 89
imp 1770 1785
imp 1786 89
= 675 1733
imp 1788 89
all 1789
imp 1790 89
+ 1738 122
= 17 1792
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
imp 1791 1797
imp 1798 89
= 7 700
imp 1800 89
all 1801
imp 1802 89
v n16
* 5 1804
s 1805
+ 1806 1
= 1807 770
imp 1808 89
all 1809
imp 1810 89
+ 775 1805
= 137 1812
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
imp 1811 1817
imp 1818 89
imp 335 1819
imp 763 1820
all 1821
all 1822
imp 1823 803
imp 1824 89
imp 1825 89
imp 759 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 833
imp 1835 89
imp 1836 89
imp 479 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 1803 1845
all 1846
imp 1847 89
imp 1799 1848
imp 1849 89
imp 1850 89
imp 741 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 114
imp 1787 1860
imp 1769 1861
imp 1758 1862
imp 1723 1863
imp 1706 1864
all 1865
all 1866
all 1867
all 1868
all 1869
all 1870
all 1871
imp 1220 118
all 1873
all 1874
imp 239 1875
all 1876
= 70 5
imp 1878 89
all 1879
imp 1880 89
imp 202 118
imp 1881 1882
all 1883
all 1884
imp 693 1533
all 1886
all 1887
imp 1888 956
imp 1889 89
imp 1890 89
imp 759 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
+ 700 522
= 179 1900
imp 1901 89
all 1902
imp 1903 89
imp 1904 1533
all 1905
all 1906
* 374 122
s 1908
+ 1909 1
+ 522 137
s 1911
* 1912 5
s 1913
= 1910 1914
imp 1915 89
all 1916
imp 1917 89
* 1 1914
+ 1919 1908
= 17 1920
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
imp 1918 1925
imp 1926 89
imp 1927 89
imp 1907 1928
imp 1929 89
imp 1930 89
imp 759 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1899 1939
all 1940
all 1941
imp 967 1942
all 1943
all 1944
all 1945
imp 1453 89
imp 1536 1947
imp 1948 89
imp 1949 89
imp 759 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1687 1881
imp 1958 1959
imp 142 1960
all 1961
all 1962
all 1963
all 1964
all 1965
= 226 374
imp 1967 89
all 1968
imp 1969 89
imp 1687 118
imp 1958 1971
imp 142 1972
imp 1970 1973
all 1974
all 1975
all 1976
all 1977
all 1978
= 179 51
imp 1980 89
all 1981
imp 1982 89
imp 1983 879
all 1984
all 1985
* 746 5
s 1987
= 675 1988
imp 1989 89
all 1990
imp 1991 89
* 1 1988
+ 1993 122
= 17 1994
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
imp 1992 1999
imp 2000 89
imp 2001 89
imp 1986 2002
imp 2003 89
imp 2004 89
imp 759 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
all 2013
= 747 122
imp 2015 89
all 2016
imp 2017 89
= 747 17
imp 2019 89
all 2020
imp 2021 89
imp 1220 196
imp 2022 2023
imp 2018 2024
all 2025
all 2026
all 2027
= 747 522
imp 2029 89
all 2030
imp 2031 89
s 746
+ 2033 1
= 2034 137
imp 2035 89
all 2036
imp 2037 89
+ 51 137
= 2039 374
imp 1774 2040
+ 522 1
= 2042 51
imp 2043 89
all 2044
imp 2045 89
= 137 0
imp 2046 2047
imp 2048 89
imp 2041 2049
imp 2050 89
imp 1517 784
all 2052
all 2053
+ 573 1
= 2055 1440
imp 2056 89
all 2057
imp 2058 89
+ 1445 374
= 17 2060
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
imp 2059 2065
imp 2066 89
imp 2067 89
imp 2054 2068
imp 2069 89
imp 2070 89
imp 759 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
+ 51 5
= 2080 17
imp 503 2081
= 123 51
imp 2083 89
all 2084
imp 2085 89
imp 2086 1256
imp 2087 89
imp 2082 2088
imp 2089 89
imp 2047 201
* 374 5
+ 2092 1
= 2093 17
imp 2094 89
imp 1031 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 1970 2100
imp 2101 89
imp 2091 2102
imp 2103 89
= 572 5
imp 2105 89
all 2106
imp 2107 89
imp 2104 2108
imp 2090 2109
imp 2079 2110
imp 2051 2111
imp 2038 2112
imp 2032 2113
all 2114
all 2115
all 2116
all 2117
all 2118
all 2119
imp 1297 89
all 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 239 2126
all 2127
all 2128
= 1 122
imp 1255 2130
+ 248 5
= 2132 137
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 433 2137
imp 2138 89
imp 503 2139
imp 2140 89
imp 2131 2141
imp 2142 89
imp 1297 2143
all 2144
all 2145
all 2146
all 2147
= 1 17
imp 1256 2149
+ 70 5
= 2151 122
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
imp 389 2156
imp 2157 89
imp 235 2158
imp 2159 89
imp 2150 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
all 2165
all 2166
imp 2143 1297
imp 1273 2168
imp 503 2169
all 2170
all 2171
all 2172
all 2173
imp 2143 1294
imp 1273 2175
all 2176
all 2177
all 2178
all 2179
imp 1256 201
imp 235 2123
imp 2182 89
imp 2181 2183
imp 2184 89
all 1295
imp 2186 89
imp 2185 2187
all 2188
all 2189
all 2190
= 572 122
imp 2192 89
all 2193
imp 2194 89
s 143
+ 2196 1
= 2197 145
imp 2198 89
all 2199
imp 2200 89
imp 118 2201
imp 2195 2202
all 2203
all 2204
all 2205
all 2206
* 17 6
= 675 2208
imp 2209 89
all 2210
imp 2211 89
imp 2185 2212
imp 235 2213
all 2214
all 2215
all 2216
all 1277
imp 2218 89
imp 214 2219
imp 2219 214
imp 2221 89
imp 2220 2222
imp 2223 89
imp 1273 2224
imp 503 2225
all 2226
all 2227
all 2228
all 2229
= 179 746
imp 2231 89
all 2232
imp 2233 89
imp 2234 879
all 2235
all 2236
* 122 122
s 2238
+ 2239 1
* 2033 5
s 2241
= 2240 2242
imp 2243 89
all 2244
imp 2245 89
* 1 2242
+ 2247 2238
= 17 2248
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 2246 2253
imp 2254 89
imp 2255 89
imp 2237 2256
imp 2257 89
imp 2258 89
imp 759 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
all 2267
= 747 137
imp 2269 89
all 2270
imp 2271 89
= 2034 122
imp 2273 89
all 2274
imp 2275 89
= 293 0
imp 2277 201
= 226 571
imp 2279 89
all 2280
imp 2281 89
+ 578 1
+ 17 51
= 2283 2284
imp 2285 89
imp 1424 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2282 2291
imp 2292 89
imp 2278 2293
imp 2294 89
= 747 5
imp 2296 89
all 2297
imp 2298 89
imp 2295 2299
imp 1613 2300
imp 2276 2301
imp 2272 2302
all 2303
all 2304
all 2305
all 2306
= 2034 374
imp 2308 89
all 2309
imp 2310 89
= 968 0
imp 2312 201
= 226 1620
imp 2314 89
all 2315
imp 2316 89
s 700
= 7 2318
imp 2319 89
all 2320
imp 2321 89
+ 1732 1
+ 137 51
= 2323 2324
imp 2325 89
imp 2322 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2317 2331
imp 2332 89
imp 2313 2333
imp 2334 89
= 2055 69
imp 2336 89
all 2337
imp 2338 89
imp 2335 2339
imp 1787 2340
imp 1769 2341
imp 1758 2342
imp 1723 2343
imp 2311 2344
imp 1706 2345
all 2346
all 2347
all 2348
all 2349
all 2350
all 2351
all 2352
= 1275 17
imp 2354 89
imp 1261 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 503 2360
imp 2361 89
imp 1274 2362
imp 2363 89
imp 2364 1878
imp 252 2365
all 2366
all 2367
all 2368
= 747 374
imp 2370 89
all 2371
imp 2372 89
+ 51 122
= 2374 137
imp 1970 2375
+ 374 1
= 2377 51
imp 2378 89
all 2379
imp 2380 89
= 122 0
imp 2381 2382
imp 2383 89
imp 2376 2384
imp 2385 89
imp 1676 1602
imp 2387 89
imp 2388 89
imp 759 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 235 236
= 25 51
imp 2399 89
all 2400
imp 2401 89
imp 2402 201
imp 2403 89
imp 2398 2404
imp 2405 89
* 137 1
= 2407 5
imp 2408 89
all 2409
imp 2410 89
imp 2406 2411
imp 2397 2412
imp 2386 2413
imp 2373 2414
all 2415
all 2416
all 2417
all 2418
all 2419
= 8 0
imp 2421 89
all 2422
imp 2423 89
imp 2424 201
all 2425
= 248 18
imp 2427 89
all 2428
imp 2429 89
= 248 5
imp 2431 89
all 2432
imp 2433 89
imp 2430 2434
imp 252 2435
all 2436
all 2437
all 2438
imp 2430 252
imp 2434 2440
all 2441
all 2442
all 2443
+ 17 158
+ 0 248
= 2445 2446
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2453 1881
all 2454
all 2455
+ 137 2092
* 374 1
+ 122 2458
= 2457 2459
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
+ 122 2092
+ 17 2458
= 2467 2468
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
= 2457 2468
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2475 2482
imp 2466 2483
all 2484
all 2485
all 2486
all 2487
+ 143 2092
+ 122 17
+ 2490 2458
= 2489 2491
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2466 2498
all 2499
all 2500
all 2501
all 2502
+ 17 137
+ 2504 2092
+ 17 122
+ 2506 2458
= 2505 2507
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2466 2514
all 2515
all 2516
all 2517
all 2518
* 522 5
+ 374 2520
* 522 1
+ 137 2522
= 2521 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
+ 122 2520
+ 17 2522
= 2531 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
+ 374 122
+ 2540 2520
+ 143 2522
= 2541 2542
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2539 2549
imp 2530 2550
all 2551
all 2552
all 2553
all 2554
all 2555
* 700 522
= 179 2557
imp 2558 89
all 2559
imp 2560 89
imp 2561 1533
all 2562
all 2563
* 522 137
s 2565
* 2566 5
s 2567
= 675 2568
imp 2569 89
all 2570
imp 2571 89
* 1 2568
+ 2573 122
= 17 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2572 2579
imp 2580 89
imp 2581 89
imp 2564 2582
imp 2583 89
imp 2584 89
imp 759 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 967 2593
all 2594
all 2595
imp 967 2596
all 2597
all 2598
all 2599
+ 156 2092
+ 358 2458
= 2601 2602
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2466 2609
all 2610
all 2611
all 2612
all 2613
* 17 137
+ 2615 2092
* 17 122
+ 2617 2458
= 2616 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2466 2625
all 2626
all 2627
all 2628
all 2629
+ 1908 2520
+ 156 2522
= 2631 2632
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2539 2639
imp 2530 2640
all 2641
all 2642
all 2643
all 2644
all 2645
+ 17 248
= 2445 2647
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
all 2654
all 2655
+ 122 1236
+ 17 2407
= 2657 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
* 529 5
+ 122 2666
* 529 1
+ 17 2668
= 2667 2669
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 1117 2676
imp 2397 2677
all 2678
all 2679
all 2680
imp 2665 2681
all 2682
all 2683
all 2684
* 5 51
s 2686
+ 2687 1
= 2688 770
imp 2689 89
all 2690
imp 2691 89
+ 775 2686
= 137 2693
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 2692 2698
imp 2699 89
imp 335 2700
imp 521 2701
all 2702
all 2703
* 293 5
s 2705
= 747 2706
imp 2707 89
all 2708
imp 2709 89
* 1 2706
+ 2711 51
= 17 2712
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
imp 2710 2717
imp 2718 89
imp 2719 89
imp 2704 2720
imp 2721 89
imp 2722 89
imp 759 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
all 2731
imp 1881 2453
all 2733
all 2734
* 746 1
+ 2736 51
= 17 2737
imp 2738 89
all 2739
imp 2740 89
+ 5 51
= 298 2742
imp 2743 89
all 2744
imp 2745 89
imp 967 2746
imp 2741 2747
imp 2018 2748
all 2749
all 2750
all 2751
= 747 1165
imp 2753 89
all 2754
imp 2755 89
= 1315 2737
imp 2757 89
all 2758
imp 2759 89
= 226 1165
imp 2761 89
all 2762
imp 2763 89
+ 51 902
= 2765 1315
imp 2764 2766
+ 1165 1
= 2768 51
imp 2769 89
all 2770
imp 2771 89
= 902 0
imp 2772 2773
imp 2774 89
imp 2767 2775
imp 2776 89
v n15
= 179 2778
imp 2779 89
all 2780
imp 2781 89
imp 2782 1820
all 2783
all 2784
s 1315
+ 2786 1
s 1032
* 2788 5
s 2789
= 2787 2790
imp 2791 89
all 2792
imp 2793 89
* 1 2790
+ 2795 1315
= 17 2796
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
imp 2794 2801
imp 2802 89
imp 2803 89
imp 2785 2804
imp 2805 89
imp 2806 89
imp 759 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
= 226 902
imp 2816 89
all 2817
imp 2818 89
+ 51 529
= 2820 700
imp 2819 2821
+ 902 1
= 2823 51
imp 2824 89
all 2825
imp 2826 89
= 529 0
imp 2827 2828
imp 2829 89
imp 2822 2830
imp 2831 89
= 522 0
imp 2773 2833
= 226 764
imp 2835 89
all 2836
imp 2837 89
= 7 1315
imp 2839 89
all 2840
imp 2841 89
* 764 529
+ 2843 1
= 2844 700
imp 2845 89
imp 2842 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2838 2851
imp 2852 89
imp 2834 2853
imp 2854 89
= 2786 0
imp 2856 1719
s 1165
= 226 2858
imp 2859 89
all 2860
imp 2861 89
= 7 2788
imp 2863 89
all 2864
imp 2865 89
* 2858 522
+ 2867 1
+ 902 51
= 2868 2869
imp 2870 89
imp 2866 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2862 2876
imp 2877 89
imp 2857 2878
imp 2879 89
* 746 2778
= 179 2881
imp 2882 89
all 2883
imp 2884 89
imp 2885 1820
all 2886
all 2887
+ 1620 1
* 746 1032
s 2890
* 2891 5
s 2892
= 2889 2893
imp 2894 89
all 2895
imp 2896 89
* 1 2893
+ 2898 529
= 17 2899
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
imp 2897 2904
imp 2905 89
imp 2906 89
imp 2888 2907
imp 2908 89
imp 2909 89
imp 759 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2234 1820
all 2919
all 2920
= 1731 2242
imp 2922 89
all 2923
imp 2924 89
+ 2247 522
= 17 2926
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
imp 2925 2931
imp 2932 89
imp 2933 89
imp 2921 2934
imp 2935 89
imp 2936 89
imp 759 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
= 2080 137
imp 1970 2946
imp 2381 1256
imp 2948 89
imp 2947 2949
imp 2950 89
* 522 374
= 2952 1
imp 2364 2953
imp 2951 2954
imp 1769 2955
imp 2945 2956
imp 2918 2957
imp 2880 2958
imp 2855 2959
imp 2832 2960
imp 2815 2961
imp 2777 2962
imp 2760 2963
imp 2756 2964
all 2965
all 2966
all 2967
all 2968
all 2969
all 2970
all 2971
all 2972
all 2973
all 2974
all 2975
all 2976
= 226 1315
imp 2978 89
all 2979
imp 2980 89
+ 51 700
= 2982 902
imp 2838 2983
+ 764 1
= 2985 51
imp 2986 89
all 2987
imp 2988 89
= 700 0
imp 2989 2990
imp 2991 89
imp 2984 2992
imp 2993 89
= 179 1032
imp 2995 89
all 2996
imp 2997 89
* 5 2778
s 2999
+ 3000 1
= 3001 770
imp 3002 89
all 3003
imp 3004 89
+ 775 2999
= 137 3006
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
imp 3005 3011
imp 3012 89
imp 335 3013
imp 2998 3014
all 3015
all 3016
s 764
+ 3018 1
* 2786 5
s 3020
= 3019 3021
imp 3022 89
all 3023
imp 3024 89
* 1 3021
+ 3026 764
= 17 3027
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
imp 3025 3032
imp 3033 89
imp 3034 89
imp 3017 3035
imp 3036 89
imp 3037 89
imp 759 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
= 179 1458
imp 3047 89
all 3048
imp 3049 89
imp 3050 3014
all 3051
all 3052
s 902
+ 3054 1
* 2858 5
s 3056
= 3055 3057
imp 3058 89
all 3059
imp 3060 89
* 1 3057
+ 3062 902
= 17 3063
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
imp 3061 3068
imp 3069 89
imp 3070 89
imp 3053 3071
imp 3072 89
imp 3073 89
imp 759 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
* 746 1458
= 179 3083
imp 3084 89
all 3085
imp 3086 89
imp 3087 3014
all 3088
all 3089
+ 2318 1
* 746 1165
s 3092
* 3093 5
s 3094
= 3091 3095
imp 3096 89
all 3097
imp 3098 89
* 1 3095
+ 3100 700
= 17 3101
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
imp 3099 3106
imp 3107 89
imp 3108 89
imp 3090 3109
imp 3110 89
imp 3111 89
imp 759 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 2234 3014
all 3121
all 3122
= 2889 2242
imp 3124 89
all 3125
imp 3126 89
+ 2247 529
= 17 3128
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
imp 3127 3133
imp 3134 89
imp 3135 89
imp 3123 3136
imp 3137 89
imp 3138 89
imp 759 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
= 226 700
imp 3148 89
all 3149
imp 3150 89
= 2374 529
imp 3151 3152
+ 700 1
= 3154 51
imp 3155 89
all 3156
imp 3157 89
imp 3158 2382
imp 3159 89
imp 3153 3160
imp 3161 89
= 1759 137
imp 1970 3163
imp 2381 1255
imp 3165 89
imp 3164 3166
imp 3167 89
= 2080 374
imp 1774 3169
imp 2046 1256
imp 3171 89
imp 3170 3172
imp 3173 89
imp 127 115
imp 385 201
imp 3176 89
imp 3175 3177
imp 3178 89
* 764 122
+ 522 764
* 3180 3181
= 1 3182
imp 3179 3183
imp 3174 3184
imp 3168 3185
imp 3162 3186
imp 3147 3187
imp 3120 3188
imp 3082 3189
imp 3046 3190
imp 2994 3191
imp 2838 3192
imp 2981 3193
all 3194
all 3195
all 3196
all 3197
all 3198
all 3199
all 3200
all 3201
all 3202
all 3203
all 3204
imp 3205 89
imp 2977 3206
imp 3207 89
imp 3208 89
imp 2353 3209
imp 3210 89
imp 3211 89
imp 2307 3212
imp 3213 89
imp 3214 89
imp 2120 3215
imp 3216 89
hyp
mp 726 3218 3218
mp 2120 3218 3218
mp 2307 3218 3218
mp 2353 3218 3218
mp 2977 3218 3218
mp 3205 3223 3218
intro 3224
mp 3208 3222 3225
intro 3226
mp 3211 3221 3227
intro 3228
mp 3214 3220 3229
intro 3230
mp 3217 3219 3231
intro 3232
intro 3233
+ 17 3182
= 25 3235
* 1315 137
+ 529 1315
* 3237 3238
+ 1 3239
= 13 3240
= 5 3239
imp 3241 3242
spec 46 1 3218
spec 45 3182 3244
spec 3243 17 3245
= 145 1
+ 122 3239
= 1 3248
+ 3235 51
= 3250 2742
+ 3248 1
= 3252 25
= 3248 17
imp 3253 3254
* 1165 374
+ 700 1165
* 3256 3257
+ 137 3258
+ 3259 1
= 3260 8
= 3259 5
imp 3261 3262
all 3263
spec 40 3235 3218
spec 3264 5 3265
spec 3255 51 3266
+ 3248 51
= 3268 1
= 1 2284
= 2284 1
mp 3170 3218 3218
intro 3272
intro 3273
mp 3173 3218 3274
intro 3275
dne 3276
= 675 2893
imp 3278 89
all 3279
imp 3280 89
+ 2898 122
= 17 3282
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
imp 3281 3287
imp 3288 89
imp 3289 89
imp 2888 3290
imp 3291 89
imp 3292 89
imp 759 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 239
v n17
* 5 3303
s 3304
+ 3305 1
= 3306 770
imp 3307 89
all 3308
imp 3309 89
+ 775 3304
= 137 3311
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
imp 3310 3316
imp 3317 89
imp 335 3318
imp 693 3319
all 3320
all 3321
imp 3322 956
imp 3323 89
imp 3324 89
imp 759 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 239
all 3334
* 746 902
spec 1701 764 3218
mp 2981 3337 3218
spec 3335 3336 3338
spec 3302 374 3339
mp 3120 3340 3218
mp 1774 3277 3341
= 25 42
spec 15 5 3218
spec 3343 51 3344
subst 3271 2080 374 3342 3345
refl 2742
law 3347
subst 3270 2742 374 3346 3348
+ 2284 3182
+ 122 51
+ 3351 3239
= 3352 1
+ 137 3182
+ 374 3239
= 3355 1
* 764 764
+ 3357 3182
* 1315 1315
+ 3359 3239
= 3360 1
+ 3180 764
+ 3362 764
* 3180 3363
+ 3357 3364
+ 3237 1315
+ 3366 1315
* 3237 3367
+ 3359 3368
= 3369 1
* 3362 3362
* 3366 3366
= 3372 1
* 522 522
= 1 522
* 902 902
s 3376
+ 3377 1
= 3378 3095
imp 3379 89
all 3380
imp 3381 89
+ 3100 3376
= 17 3383
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
imp 3382 3388
imp 3389 89
imp 3390 89
imp 3090 3391
imp 3392 89
imp 3393 89
imp 759 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
= 3055 2893
imp 3403 89
all 3404
imp 3405 89
+ 2898 902
= 17 3407
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 3406 3412
imp 3413 89
imp 3414 89
imp 2888 3415
imp 3416 89
imp 3417 89
imp 759 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
= 522 1
imp 3301 3427
imp 3426 3428
* 746 1804
= 179 3430
imp 3431 89
all 3432
imp 3433 89
imp 3434 3319
all 3435
all 3436
s 3083
* 3438 5
s 3439
= 572 3440
imp 3441 89
all 3442
imp 3443 89
* 1 3440
+ 3445 137
= 17 3446
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 3444 3451
imp 3452 89
imp 3453 89
imp 3437 3454
imp 3455 89
imp 3456 89
imp 759 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
= 675 3440
imp 3466 89
all 3467
imp 3468 89
+ 3445 122
= 17 3470
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
imp 3469 3475
imp 3476 89
imp 3477 89
imp 3437 3478
imp 3479 89
imp 3480 89
imp 759 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 114
imp 3465 3490
all 3491
v n18
* 5 3493
s 3494
+ 3495 1
= 3496 770
imp 3497 89
all 3498
imp 3499 89
+ 775 3494
= 137 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 3500 3506
imp 3507 89
imp 335 3508
imp 763 3509
all 3510
all 3511
imp 3512 1602
imp 3513 89
imp 3514 89
imp 759 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3512 803
imp 3524 89
imp 3525 89
imp 759 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 114
imp 3523 3535
all 3536
all 3537
spec 1618 764 3218
spec 3538 3336 3539
spec 3492 374 3540
spec 3429 3374 3541
mp 3120 3542 3218
imp 521 1820
all 3544
all 3545
s 3357
+ 3547 1
= 3548 2706
imp 3549 89
all 3550
imp 3551 89
+ 2711 3357
= 17 3553
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 3552 3558
imp 3559 89
imp 3560 89
imp 3546 3561
imp 3562 89
imp 3563 89
imp 759 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
+ 902 902
* 746 764
= 1 3574
= 3574 1
+ 51 51
* 3577 902
* 3577 764
= 3579 1
* 51 902
+ 3581 3581
* 51 764
+ 3583 3583
= 3584 1
+ 902 3581
+ 764 3583
= 3587 2985
spec 56 902 3218
refl 3586
law 3590
subst 3588 3581 902 3589 3591
+ 1 3583
= 3584 3593
refl 3582
law 3595
subst 3594 3581 902 3589 3596
subst 3585 3586 3573 3592 3597
* 3577 1
+ 55 55
= 3599 3600
* 2080 1
+ 55 59
= 3602 3603
all 3604
spec 80 51 3218
spec 3605 51 3606
spec 3601 902 3607
subst 3580 3582 3573 3598 3608
* 1 764
= 3574 3610
= 1 3577
= 3577 1
+ 51 0
s 3614
= 3615 203
add0 51
law 3617
refl 3615
law 3619
subst 3616 3614 51 3618 3620
addS 51 0
law 3622
subst 3613 3615 746 3621 3623
refl 3577
law 3625
subst 3612 3577 746 3624 3626
refl 3336
law 3628
subst 3611 746 3577 3627 3629
subst 3576 3578 3573 3609 3630
subst 3575 3336 3573 3631 3629
= 675 2790
imp 3633 89
all 3634
imp 3635 89
+ 2795 122
= 17 3637
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 3636 3642
imp 3643 89
imp 3644 89
imp 2785 3645
imp 3646 89
imp 3647 89
imp 759 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
+ 2778 2778
= 179 3657
imp 3658 89
all 3659
imp 3660 89
imp 3661 1820
all 3662
all 3663
s 3180
+ 3665 1
+ 1032 1032
s 3667
* 3668 5
s 3669
= 3666 3670
imp 3671 89
all 3672
imp 3673 89
* 1 3670
+ 3675 3180
= 17 3676
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
imp 3674 3681
imp 3682 89
imp 3683 89
imp 3664 3684
imp 3685 89
imp 3686 89
imp 759 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3656 3695
+ 1804 522
= 179 3697
imp 3698 89
all 3699
imp 3700 89
imp 3701 3319
all 3702
all 3703
* 1315 122
s 3705
+ 3706 1
+ 1458 137
s 3708
* 3709 5
s 3710
= 3707 3711
imp 3712 89
all 3713
imp 3714 89
* 1 3711
+ 3716 3705
= 17 3717
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
imp 3715 3722
imp 3723 89
imp 3724 89
imp 3704 3725
imp 3726 89
imp 3727 89
imp 759 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3333 3736
all 3737
imp 693 3509
all 3739
all 3740
imp 3741 956
imp 3742 89
imp 3743 89
imp 759 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
+ 3303 522
= 179 3753
imp 3754 89
all 3755
imp 3756 89
imp 3757 3509
all 3758
all 3759
+ 2778 137
s 3761
* 3762 5
s 3763
= 1910 3764
imp 3765 89
all 3766
imp 3767 89
* 1 3764
+ 3769 1908
= 17 3770
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
imp 3768 3775
imp 3776 89
imp 3777 89
imp 3760 3778
imp 3779 89
imp 3780 89
imp 759 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3752 3789
all 3790
all 3791
imp 3656 3792
v n19
* 5 3794
s 3795
+ 3796 1
= 3797 770
imp 3798 89
all 3799
imp 3800 89
+ 775 3795
= 137 3802
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
imp 3801 3807
imp 3808 89
imp 335 3809
imp 693 3810
all 3811
all 3812
imp 3813 956
imp 3814 89
imp 3815 89
imp 759 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 1904 3810
all 3825
all 3826
imp 3827 1928
imp 3828 89
imp 3829 89
imp 759 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3824 3838
all 3839
all 3840
imp 3333 3841
all 3842
spec 1945 764 3218
spec 3843 902 3844
spec 3793 522 3845
mp 3082 3846 3218
spec 3738 902 3847
spec 3696 522 3848
mp 3082 3849 3218
subst 3572 3573 3336 3632 3850
mp 3402 3543 3851
refl 374
law 3853
subst 3375 374 3374 3852 3854
* 1 1
= 3372 3856
= 1 529
= 529 1
* 529 764
* 700 1315
= 3861 1
* 293 764
* 571 1315
= 3864 1
* 122 764
+ 3866 764
= 1 3366
+ 1 1315
= 3366 3869
* 1315 1
* 1 1315
= 3871 3872
spec 66 764 3218
spec 3873 122 3874
refl 3362
law 3876
subst 3870 3180 3866 3875 3877
subst 3868 3362 3867 3878 3877
* 2374 764
* 2039 1315
= 3881 1
+ 764 3866
+ 1315 1
= 3884 3869
spec 15 764 3218
spec 3885 3866 3886
+ 3583 3866
* 51 1315
* 137 1315
+ 3889 3890
+ 1 3890
= 3891 3892
spec 56 764 3218
refl 3888
law 3895
subst 3893 3583 764 3894 3896
* 2039 1
+ 55 2407
= 3898 3899
spec 3605 122 3606
spec 3900 764 3901
subst 3882 3888 3883 3897 3902
subst 3882 3883 3867 3887 3903
= 3864 3872
= 571 1
+ 1 137
= 138 3907
spec 15 122 3218
spec 3908 51 3909
= 1 2324
= 2324 1
+ 122 0
s 3913
+ 137 0
s 3915
= 3916 203
add0 122
law 3918
refl 3914
law 3920
subst 3917 3913 122 3919 3921
addS 122 0
law 3923
subst 3912 3914 293 3922 3924
refl 3351
law 3926
subst 3911 3351 293 3925 3927
subst 3906 3351 2374 3910 3928
refl 3863
law 3930
subst 3905 293 2374 3929 3931
subst 3865 3880 3867 3904 3932
subst 3865 3867 3362 3879 3933
= 3861 3872
= 700 1
= 1 571
refl 293
law 3938
subst 3937 293 2374 3929 3939
= 1 2039
mp 3153 3218 3218
intro 3942
intro 3943
mp 3161 3218 3944
intro 3945
dne 3946
imp 3050 1820
all 3948
all 3949
= 675 3057
imp 3951 89
all 3952
imp 3953 89
+ 3062 122
= 17 3955
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
imp 3954 3960
imp 3961 89
imp 3962 89
imp 3950 3963
imp 3964 89
imp 3965 89
imp 759 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 239
spec 3335 700 3338
spec 3975 529 3976
mp 3046 3977 3218
mp 3151 3947 3978
refl 2374
law 3980
subst 3941 2374 529 3979 3981
subst 3936 2374 293 3940 3982
refl 3860
law 3984
subst 3935 529 293 3983 3985
subst 3862 3863 3362 3934 3986
* 764 1032
s 3988
+ 3989 1
= 3990 3057
imp 3991 89
all 3992
imp 3993 89
+ 3062 3988
= 17 3995
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
imp 3994 4000
imp 4001 89
imp 4002 89
imp 3053 4003
imp 4004 89
imp 4005 89
imp 759 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
= 3019 2790
imp 4015 89
all 4016
imp 4017 89
+ 2795 764
= 17 4019
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
imp 4018 4024
imp 4025 89
imp 4026 89
imp 2785 4027
imp 4028 89
imp 4029 89
imp 759 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 3656 3859
imp 4038 4039
= 179 1804
imp 4041 89
all 4042
imp 4043 89
imp 4044 3319
all 4045
all 4046
s 1458
* 4048 5
s 4049
= 572 4050
imp 4051 89
all 4052
imp 4053 89
* 1 4050
+ 4055 137
= 17 4056
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
imp 4054 4061
imp 4062 89
imp 4063 89
imp 4047 4064
imp 4065 89
imp 4066 89
imp 759 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
= 675 4050
imp 4076 89
all 4077
imp 4078 89
+ 4055 122
= 17 4080
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
imp 4079 4085
imp 4086 89
imp 4087 89
imp 4047 4088
imp 4089 89
imp 4090 89
imp 759 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 114
imp 4075 4100
all 4101
spec 3538 902 3539
spec 4102 522 4103
spec 4040 3860 4104
mp 3082 4105 3218
* 1315 1458
s 4107
+ 4108 1
= 4109 2706
imp 4110 89
all 4111
imp 4112 89
+ 2711 4107
= 17 4114
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
imp 4113 4119
imp 4120 89
imp 4121 89
imp 3546 4122
imp 4123 89
imp 4124 89
imp 759 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
= 3054 1
mp 2984 3218 3218
intro 4135
intro 4136
mp 2993 3218 4137
intro 4138
dne 4139
mp 2838 4140 3218
+ 700 51
+ 1 902
= 2823 4143
spec 15 700 3218
spec 4144 51 4145
= 1 2869
= 2869 1
+ 700 0
s 4149
+ 902 0
s 4151
= 4152 203
add0 700
law 4154
refl 4150
law 4156
subst 4153 4149 700 4155 4157
addS 700 0
law 4159
subst 4148 4150 2318 4158 4160
refl 4142
law 4162
subst 4147 4142 2318 4161 4163
subst 4134 4142 2982 4146 4164
subst 4134 2982 902 4141 4165
= 179 4048
imp 4167 89
all 4168
imp 4169 89
imp 4170 1820
all 4171
all 4172
* 122 1458
s 4174
+ 4175 1
s 2858
* 4177 5
s 4178
= 4176 4179
imp 4180 89
all 4181
imp 4182 89
* 1 4179
+ 4184 4174
= 17 4185
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
imp 4183 4190
imp 4191 89
imp 4192 89
imp 4173 4193
imp 4194 89
imp 4195 89
imp 759 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 3974 4204
imp 972 3319
all 4206
all 4207
* 122 2778
s 4209
+ 4210 1
= 4211 981
imp 4212 89
all 4213
imp 4214 89
+ 986 4209
= 17 4216
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
imp 4215 4221
imp 4222 89
imp 4223 89
imp 4208 4224
imp 4225 89
imp 4226 89
imp 759 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 3333 4235
all 4236
spec 1009 764 3218
spec 4237 700 4238
spec 4205 529 4239
mp 3046 4240 3218
subst 4133 2318 902 4166 4241
mp 4014 4106 4242
subst 3859 3860 3362 3987 4243
refl 522
law 4245
subst 3858 522 3362 4244 4246
refl 3371
law 4248
subst 3857 3362 522 4247 4249
subst 3373 3374 374 3855 4250
* 122 3357
* 122 4252
+ 4252 3357
+ 4252 4254
+ 4253 4255
= 1 3372
* 3867 3867
+ 3890 1315
* 4259 4259
= 4260 1
+ 4253 4252
+ 4262 4254
* 137 3359
* 137 4264
+ 4265 4264
+ 4266 1
+ 4264 1
+ 4265 4268
= 4267 4269
* 1165 1165
* 374 4271
* 374 4272
+ 4273 5
+ 4274 1
+ 4273 8
= 4275 4276
all 4277
spec 23 4253 3218
spec 4278 4252 4279
spec 4270 4254 4280
* 3866 3867
* 764 3867
+ 4282 4283
* 3890 4259
* 1315 4259
+ 4285 4286
= 4287 1
+ 4262 4283
+ 4266 4286
= 4290 4267
= 4286 1
* 764 3866
+ 4293 3357
* 1315 3890
+ 4295 3359
+ 1 3359
= 4296 4297
= 4295 1
* 3866 764
* 3890 1
* 137 3871
= 4301 4302
* 2092 1
* 374 59
= 4304 4305
all 4306
spec 86 122 3218
spec 4307 764 4308
spec 4303 764 4309
* 3180 764
* 3237 1315
= 4312 3872
refl 4311
law 4314
subst 4313 3180 3866 3875 4315
= 1 4312
* 3237 1
* 1315 2407
= 4318 4319
* 1165 5
* 4321 1
* 1165 59
= 4322 4323
all 4324
spec 86 764 3218
spec 4325 122 4326
spec 4320 764 4327
subst 4317 4311 4293 4328 4315
subst 4299 4311 4300 4316 4329
subst 4299 4300 4252 4310 4330
refl 4294
law 4332
subst 4298 4293 4252 4331 4333
+ 3890 1
* 1315 4335
+ 4295 3871
= 4336 4337
* 1165 8
* 1165 1
+ 4321 4340
= 4339 4341
all 4342
spec 74 764 3218
spec 4343 3866 4344
spec 4338 764 4345
subst 4292 4294 4254 4334 4346
refl 4289
law 4348
subst 4291 4283 4254 4347 4349
+ 1 4286
= 4287 4351
= 4285 1
* 3866 3866
+ 4354 4300
* 3890 3890
* 3890 1315
+ 4356 4357
= 4358 1
+ 4253 4300
+ 4265 4357
+ 4265 1
= 4361 4362
refl 4360
law 4364
subst 4363 4300 4252 4310 4365
+ 1 4357
= 4358 4367
= 4356 1
* 122 4293
* 137 4295
= 4371 2407
refl 4370
law 4373
subst 4372 4293 4252 4331 4374
spec 4303 3866 4309
subst 4369 4370 4253 4375 4376
refl 4355
law 4378
subst 4368 4354 4253 4377 4379
subst 4359 4360 4262 4366 4380
* 3890 4335
+ 4356 4301
= 4382 4383
* 374 1165
* 4385 8
* 4385 5
* 4385 1
+ 4387 4388
= 4386 4389
all 4390
spec 74 3866 3218
spec 4391 3866 4392
spec 4384 764 4393
subst 4353 4355 4262 4381 4394
refl 4284
law 4396
subst 4352 4282 4262 4395 4397
subst 4288 4289 4263 4350 4398
* 4259 1
+ 4301 3871
= 4400 4401
+ 4385 5
* 4403 1
+ 4388 59
= 4404 4405
all 4406
spec 80 3866 3218
spec 4407 764 4408
spec 4402 3867 4409
subst 4261 4284 4263 4399 4410
subst 4261 4263 4256 4281 4411
* 3867 3362
* 4259 3366
= 4414 4400
refl 4413
law 4416
subst 4415 3362 3867 3878 4417
* 1 3366
= 3372 4419
subst 4420 3362 3867 3878 4249
subst 3373 4413 4258 4418 4421
subst 3373 4258 4256 4412 4422
subst 4257 3371 4256 4423 4249
+ 4252 4252
+ 4253 4425
+ 3357 4426
+ 4264 4264
+ 4265 4428
+ 3359 4429
= 4430 1
+ 3357 4425
+ 4253 4432
+ 3359 4428
+ 4265 4434
= 4435 4362
= 4434 1
+ 3357 4252
+ 4252 4438
+ 3359 4264
+ 4264 4440
= 4441 4268
+ 3359 1
= 4443 4297
spec 15 3357 3218
spec 4444 4252 4445
refl 4439
law 4447
subst 4442 4438 4254 4446 4448
+ 3359 4268
+ 4264 4443
= 4450 4451
+ 4271 8
+ 4271 1
+ 5 4454
= 4453 4455
all 4456
spec 34 3357 3218
spec 4457 4252 4458
spec 4452 4252 4459
subst 4437 4439 4255 4449 4460
refl 4433
law 4462
subst 4436 4432 4255 4461 4463
+ 3359 4362
+ 4265 4443
= 4465 4466
spec 4457 4253 4458
spec 4467 4425 4468
subst 4431 4433 4256 4464 4469
= 3369 4443
= 3368 1
+ 764 764
+ 3866 4473
* 3866 4474
+ 1315 1315
+ 3890 4476
* 3890 4477
= 4478 1
* 3866 4473
+ 4354 4480
* 3890 4476
+ 4356 4482
= 4483 1
+ 4253 4480
+ 4265 4482
= 4486 4362
= 4482 1
+ 4300 4300
+ 4357 4357
= 4490 1
+ 4252 4300
+ 4264 4357
= 4493 4268
refl 4492
law 4495
subst 4494 4300 4252 4310 4496
= 4490 4367
refl 4489
law 4499
subst 4498 4300 4252 4310 4500
subst 4491 4492 4425 4497 4501
* 3890 3884
+ 4357 4301
= 4503 4504
spec 4391 764 4392
spec 4505 764 4506
subst 4488 4489 4425 4502 4507
refl 4485
law 4509
subst 4487 4480 4425 4508 4510
+ 1 4482
= 4483 4512
refl 4481
law 4514
subst 4513 4354 4253 4377 4515
subst 4484 4485 4426 4511 4516
spec 4384 4473 4393
subst 4479 4481 4426 4517 4518
* 3866 3363
* 3890 3367
= 4521 4301
= 3367 1
+ 3867 764
+ 4259 1
+ 3890 3884
= 4525 4526
+ 4403 1
+ 4385 8
= 4528 4529
all 4530
spec 23 3866 3218
spec 4531 764 4532
spec 4527 764 4533
= 3367 3869
refl 3363
law 4536
subst 4535 3362 3867 3878 4537
subst 4523 4524 4474 4534 4538
refl 4520
law 4540
subst 4522 3363 4474 4539 4541
* 1 3367
= 3368 4543
refl 3364
law 4545
subst 4544 3180 3866 3875 4546
subst 4472 4520 4475 4542 4547
subst 4472 4475 4426 4519 4548
refl 3365
law 4550
subst 4471 3364 4426 4549 4551
subst 3370 4427 4256 4470 4552
subst 3370 4256 3371 4424 4553
subst 3370 3371 374 4251 4554
* 3237 3869
+ 3359 4556
= 3360 4557
refl 3358
law 4559
subst 4558 522 3362 4244 4560
subst 3361 3365 374 4555 4561
= 3355 3240
* 1032 1032
s 4564
+ 4565 1
= 4566 2242
imp 4567 89
all 4568
imp 4569 89
+ 2247 4564
= 17 4571
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
imp 4570 4576
imp 4577 89
imp 4578 89
imp 3123 4579
imp 4580 89
imp 4581 89
imp 759 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
= 3091 2242
imp 4591 89
all 4592
imp 4593 89
+ 2247 700
= 17 4595
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
imp 4594 4600
imp 4601 89
imp 4602 89
imp 2921 4603
imp 4604 89
imp 4605 89
imp 759 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
= 675 2242
imp 4615 89
all 4616
imp 4617 89
+ 2247 122
= 17 4619
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
imp 4618 4624
imp 4625 89
imp 4626 89
imp 2921 4627
imp 4628 89
imp 4629 89
imp 759 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
= 374 1
imp 4638 4639
imp 4614 4640
imp 2234 3319
all 4642
all 4643
= 572 2242
imp 4645 89
all 4646
imp 4647 89
+ 2247 137
= 17 4649
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
imp 4648 4654
imp 4655 89
imp 4656 89
imp 4644 4657
imp 4658 89
imp 4659 89
imp 759 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4644 4627
imp 4669 89
imp 4670 89
imp 759 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4679 114
imp 4668 4680
all 4681
spec 3538 746 3539
spec 4682 137 4683
spec 4641 3357 4684
mp 3147 4685 3218
spec 2267 764 3218
mp 4590 4686 4687
refl 3354
law 4689
subst 4563 137 3357 4688 4690
subst 3356 3358 374 4562 4691
= 3352 3240
= 3351 1
mp 3164 3218 3218
intro 4695
intro 4696
mp 3167 3218 4697
intro 4698
dne 4699
imp 4638 239
spec 3335 746 3338
spec 4701 137 4702
mp 3147 4703 3218
mp 1970 4700 4704
+ 1 122
= 123 4706
spec 15 17 3218
spec 4707 51 4708
subst 4694 1759 137 4705 4709
refl 3350
law 4711
subst 4693 2284 137 4710 4712
subst 3353 3354 374 4692 4713
* 522 764
* 122 4715
+ 4716 4252
+ 17 4717
+ 51 4718
= 1 3352
+ 1759 4717
+ 2374 1
+ 51 123
= 4722 4723
+ 2080 1
+ 51 8
= 4725 4726
all 4727
spec 23 51 3218
spec 4728 17 4729
spec 4724 4717 4730
+ 1759 3182
+ 2374 3239
= 4733 4722
= 3239 1
* 3866 3181
* 3890 3238
= 4737 1
* 3866 522
+ 4739 4300
* 3890 529
+ 4741 4357
= 4742 1
+ 4716 4300
* 529 1315
* 137 4745
+ 4746 4357
+ 4746 1
= 4747 4748
refl 4744
law 4750
subst 4749 4300 4252 4310 4751
= 4742 4367
= 4741 1
* 764 522
* 122 4755
* 1315 529
* 137 4757
= 4758 2407
spec 3873 522 3874
refl 4756
law 4761
subst 4759 4755 4715 4760 4762
spec 4303 522 4309
subst 4754 4756 4716 4763 4764
refl 4740
law 4766
subst 4753 4739 4716 4765 4767
subst 4743 4744 4717 4752 4768
* 3890 1714
+ 4741 4301
= 4770 4771
spec 4391 522 4392
spec 4772 764 4773
subst 4738 4740 4717 4769 4774
* 1 3238
= 3239 4776
refl 3182
law 4778
subst 4777 3180 3866 3875 4779
subst 4735 4736 4717 4775 4780
refl 4732
law 4782
subst 4734 3182 4717 4781 4783
subst 4693 2284 1759 4709 4712
subst 3353 4732 4721 4784 4785
subst 3353 4721 4719 4731 4786
subst 4720 3350 4719 4787 4712
+ 4718 51
+ 4746 4264
+ 122 4790
+ 4791 51
= 4792 1
+ 51 4717
+ 17 4794
+ 122 226
= 4796 4723
+ 137 8
+ 5 138
= 4798 4799
all 4800
spec 34 17 3218
spec 4801 51 4802
spec 4797 4717 4803
+ 4717 51
+ 17 4805
+ 4790 51
+ 122 4807
= 4808 123
= 4807 1
+ 51 4252
+ 4716 4811
+ 4746 226
+ 51 4748
= 4813 4814
* 700 1165
* 374 4816
+ 4817 8
+ 4817 1
+ 5 4819
= 4818 4820
all 4821
spec 34 4716 3218
spec 4822 51 4823
spec 4815 4252 4824
+ 4252 51
+ 4716 4826
+ 4264 51
+ 4746 4828
= 4829 4748
+ 1 4264
= 4268 4831
spec 15 4252 3218
spec 4832 51 4833
refl 4827
law 4835
subst 4830 4826 4811 4834 4836
+ 4790 1
+ 4746 4268
= 4838 4839
+ 4817 5
+ 4841 1
= 4842 4818
all 4843
spec 23 4716 3218
spec 4844 4252 4845
spec 4840 51 4846
subst 4810 4827 4812 4837 4847
subst 4810 4812 4794 4825 4848
refl 4806
law 4850
subst 4809 4805 4794 4849 4851
+ 4791 1
+ 122 4838
= 4853 4854
+ 137 5
+ 4856 1
= 4857 4798
all 4858
spec 23 17 3218
spec 4859 4717 4860
spec 4855 51 4861
subst 4793 4806 4795 4852 4862
subst 4793 4795 4719 4804 4863
+ 1 51
= 3268 4865
= 3248 123
refl 3235
law 4868
subst 4867 3182 4717 4781 4869
refl 3250
law 4871
subst 4866 3235 4718 4870 4872
subst 3269 4789 4719 4864 4873
subst 3269 4719 3350 4788 4874
subst 3269 3350 374 4714 4875
subst 3269 374 2742 3349 4876
mp 3251 3267 4877
subst 3249 3235 5 4878 4869
mp 3175 3218 3218
intro 4880
intro 4881
mp 3178 3218 4882
intro 4883
dne 4884
= 3235 5
spec 125 3182 3218
mp 4886 4887 4878
intro 4888
mp 127 4885 4889
subst 3247 5 3235 4879 4890
mp 3236 3246 4891
intro 4892
intro 4893
intro 4894
intro 4895
intro 4896
intro 4897
intro 4898
intro 4899
intro 4900
intro 4901
intro 4902
gen 4903
gen 4904
gen 4905
gen 4906
gen 4907
gen 4908
gen 4909
gen 4910
gen 4911
gen 4912
gen 4913
mp 3205 3234 4914
intro 4915
= 2952 0
imp 1255 4917
* 529 522
* 122 4919
+ 4920 1
= 4921 17
imp 4922 89
imp 1261 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 503 4928
imp 4929 89
imp 4918 4930
imp 4931 89
= 4919 0
imp 2382 4933
* 700 529
* 137 4935
+ 4936 1
= 4937 122
imp 4938 89
imp 1164 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 369 4944
imp 4945 89
imp 4934 4946
imp 4947 89
imp 2382 201
= 1237 122
imp 4950 89
imp 1164 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 369 4956
imp 4957 89
imp 4949 4958
imp 4959 89
= 4919 1
imp 4960 4961
imp 4948 4962
imp 2047 1256
* 374 17
+ 4965 1
= 4966 137
imp 4967 89
imp 1031 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
imp 1970 4973
imp 4974 89
imp 4964 4975
imp 4976 89
= 2093 137
imp 4978 89
imp 1031 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 1970 4984
imp 4985 89
imp 2091 4986
imp 4987 89
imp 4988 114
imp 4977 4989
all 4990
= 1262 374
imp 4992 89
imp 1261 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 503 4998
imp 4999 89
imp 1257 5000
imp 5001 89
= 1275 374
imp 5003 89
imp 1261 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 503 5009
imp 5010 89
imp 1274 5011
imp 5012 89
imp 5013 114
imp 5002 5014
all 5015
all 5016
spec 1291 5 3218
spec 5017 17 5018
spec 4991 2952 5019
spec 4963 1 5020
* 17 2952
+ 5022 0
= 5023 5
imp 5024 89
imp 503 5025
imp 5026 89
imp 4925 4948
imp 4953 4977
all 5029
= 1293 137
imp 5031 89
imp 433 5032
imp 5033 89
imp 5034 5002
all 5035
all 5036
spec 1301 5 3218
spec 5037 17 5038
spec 5030 2952 5039
spec 5028 0 5040
* 902 2786
+ 5042 51
= 5043 2284
* 764 2858
+ 5045 1
= 5046 123
= 5045 122
imp 5047 5048
* 1315 2788
+ 5050 1
= 5051 8
= 5050 5
imp 5052 5053
all 5054
spec 40 5042 3218
spec 5055 17 5056
spec 5049 51 5057
+ 5045 51
= 5059 1
= 137 1
= 1 3351
refl 2284
law 5063
subst 5062 2284 1759 4709 5064
= 1 2374
mp 1761 3218 3218
intro 5067
intro 5068
mp 1768 3218 5069
intro 5070
dne 5071
imp 4679 239
imp 3752 239
all 5074
spec 1701 1315 3218
= 226 746
imp 5077 89
all 5078
imp 5079 89
imp 2299 239
imp 5080 5081
imp 118 239
imp 235 5083
all 5084
spec 135 51 3218
spec 5085 746 5086
spec 5082 1315 5087
spec 112 51 3218
mp 5080 5088 5089
mp 2756 5090 3218
mp 2764 5076 5091
spec 5075 746 5092
spec 5073 122 5093
mp 2945 5094 3218
mp 369 5072 5095
refl 1759
law 5097
subst 5066 1759 122 5096 5098
subst 5061 1759 2284 5065 5099
s 3054
* 902 5101
+ 5102 51
s 3018
* 764 5104
+ 5105 51
= 5106 1
* 3054 3054
* 3018 3018
= 5109 1
= 1 137
* 1458 1458
s 5112
+ 5113 1
= 5114 2242
imp 5115 89
all 5116
imp 5117 89
+ 2247 5112
= 17 5119
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
imp 5118 5124
imp 5125 89
imp 5126 89
imp 2921 5127
imp 5128 89
imp 5129 89
imp 759 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 4644 3136
imp 5139 89
imp 5140 89
imp 759 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 4679 5061
imp 5149 5150
imp 2234 3509
all 5152
all 5153
imp 5154 4657
imp 5155 89
imp 5156 89
imp 759 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 5154 4627
imp 5166 89
imp 5167 89
imp 759 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 114
imp 5165 5177
all 5178
imp 763 3810
all 5180
all 5181
imp 5182 1602
imp 5183 89
imp 5184 89
imp 759 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5182 803
imp 5194 89
imp 5195 89
imp 759 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
imp 5204 114
imp 5193 5205
all 5206
all 5207
spec 1618 1315 3218
spec 5208 746 5209
spec 5179 122 5210
spec 5151 3359 5211
mp 2945 5212 3218
spec 2267 1315 3218
mp 5138 5213 5214
refl 122
law 5216
subst 5111 122 3359 5215 5217
= 5109 3856
= 1 1165
= 1165 1
= 1 3018
= 3018 1
+ 1 764
= 2985 5224
spec 15 902 3218
spec 5225 51 5226
+ 764 51
= 1 5228
= 5228 1
+ 764 0
s 5231
= 5232 203
add0 902
law 5234
refl 4152
law 5236
subst 5233 4151 902 5235 5237
addS 902 0
law 5239
subst 5230 4152 3054 5238 5240
refl 2869
law 5242
subst 5229 2869 3054 5241 5243
subst 5223 2869 2765 5227 5244
refl 3054
law 5246
subst 5222 3054 2765 5245 5247
+ 51 764
= 1 5249
mp 2767 3218 3218
intro 5251
intro 5252
mp 2776 3218 5253
intro 5254
dne 5255
mp 2764 5256 5091
refl 2765
law 5258
subst 5250 2765 1315 5257 5259
subst 5221 2765 3054 5248 5260
refl 1315
law 5262
subst 5220 1315 3054 5261 5263
refl 5108
law 5265
subst 5219 3054 1315 5264 5266
subst 5110 3359 122 5218 5267
+ 902 3376
+ 902 5269
+ 51 5270
= 1 5109
* 2765 2765
* 5249 5249
= 5274 1
+ 2765 5269
+ 5249 1
+ 51 2985
= 5277 5278
spec 4728 902 4729
spec 5279 5269 5280
* 51 2765
* 902 2765
+ 5282 5283
* 51 5249
* 764 5249
+ 5285 5286
= 5287 1
+ 2765 5283
+ 5249 5286
= 5290 5277
= 5286 1
* 902 51
+ 5293 3376
* 764 51
+ 5295 3357
+ 1 3357
= 5296 5297
spec 53 902 3218
refl 5294
law 5300
subst 5298 5293 902 5299 5301
* 764 226
* 764 1
+ 5295 5304
= 5303 5305
* 1315 8
* 1315 5
+ 5308 3871
= 5307 5309
all 5310
spec 74 902 3218
spec 5311 51 5312
spec 5306 902 5313
subst 5292 5294 5269 5302 5314
refl 5289
law 5316
subst 5291 5283 5269 5315 5317
+ 1 5286
= 5287 5319
= 5285 1
* 51 51
+ 5322 3581
+ 5322 3583
= 5324 1
+ 51 3581
+ 51 3583
= 5327 226
refl 5326
law 5329
subst 5328 3581 902 3589 5330
= 5324 3593
spec 56 51 3218
refl 5323
law 5334
subst 5332 5322 51 5333 5335
subst 5325 5326 2765 5331 5336
* 51 226
+ 5322 55
= 5338 5339
* 51 8
+ 727 55
= 5341 5342
all 5343
spec 74 51 3218
spec 5344 51 5345
spec 5340 902 5346
subst 5321 5323 2765 5337 5347
refl 5284
law 5349
subst 5320 5282 2765 5348 5350
subst 5288 5289 5276 5318 5351
* 5249 1
+ 55 5304
= 5353 5354
spec 3605 902 3606
spec 5355 2765 5356
subst 5275 5284 5276 5352 5357
subst 5275 5276 5271 5281 5358
* 2765 3054
* 5249 3018
= 5361 5353
refl 5360
law 5363
subst 5362 3054 2765 5245 5364
* 1 3018
= 5109 5366
subst 5367 3054 2765 5245 5266
subst 5110 5360 5273 5365 5368
subst 5110 5273 5271 5359 5369
subst 5272 5108 5271 5370 5266
+ 5270 51
+ 764 3357
+ 764 5373
+ 5374 51
= 5375 1
+ 51 5269
+ 902 5377
+ 764 226
= 5379 5278
+ 1315 8
+ 5 3884
= 5381 5382
all 5383
spec 34 902 3218
spec 5384 51 5385
spec 5380 5269 5386
+ 5269 51
+ 902 5388
+ 5373 51
+ 764 5390
= 5391 2985
= 5390 1
+ 51 3376
+ 902 5394
spec 5380 3376 5386
+ 3376 51
+ 902 5397
+ 3357 51
+ 764 5399
= 5400 2985
+ 3357 1
= 5402 5297
spec 15 3376 3218
spec 5403 51 5404
refl 5398
law 5406
subst 5401 5397 5394 5405 5407
+ 5373 1
+ 764 5402
= 5409 5410
+ 1315 5
+ 5412 1
= 5413 5381
all 5414
spec 23 902 3218
spec 5415 3376 5416
spec 5411 51 5417
subst 5393 5398 5395 5408 5418
subst 5393 5395 5377 5396 5419
refl 5389
law 5421
subst 5392 5388 5377 5420 5422
+ 5374 1
+ 764 5409
= 5424 5425
spec 5415 5269 5416
spec 5426 51 5427
subst 5376 5389 5378 5423 5428
subst 5376 5378 5271 5387 5429
= 5106 4865
= 5105 1
+ 51 2765
* 902 5433
+ 51 5249
* 764 5435
= 5436 1
+ 5293 5283
+ 5295 5286
= 5439 1
+ 902 5283
+ 764 5286
= 5442 2985
refl 5441
law 5444
subst 5443 5283 5269 5315 5445
= 5439 5319
refl 5438
law 5448
subst 5447 5293 902 5299 5449
subst 5440 5441 5270 5446 5450
spec 5306 2765 5313
subst 5437 5438 5270 5451 5452
= 5105 5304
= 5104 1
+ 2765 51
+ 5249 51
= 5457 1
+ 51 2869
+ 51 5228
= 5460 226
refl 5459
law 5462
subst 5461 2869 2765 5227 5463
spec 5279 51 5280
subst 5458 5459 5433 5464 5465
s 2765
= 1 5457
+ 2765 0
s 5469
+ 5249 0
s 5471
= 5472 203
add0 2765
law 5474
refl 5470
law 5476
subst 5473 5469 2765 5475 5477
addS 2765 0
law 5479
subst 5458 5470 5467 5478 5480
refl 5456
law 5482
subst 5468 5456 5467 5481 5483
= 5104 203
refl 5101
law 5486
subst 5485 3054 2765 5245 5487
subst 5455 5467 5456 5484 5488
subst 5455 5456 5433 5466 5489
refl 5102
law 5491
subst 5454 5101 5433 5490 5492
subst 5432 5434 5270 5453 5493
refl 5103
law 5495
subst 5431 5102 5270 5494 5496
subst 5107 5372 5271 5430 5497
subst 5107 5271 5108 5371 5498
subst 5107 5108 122 5268 5499
* 764 203
+ 5501 51
= 5059 5502
refl 5043
law 5504
subst 5503 1315 3054 5261 5505
subst 5060 5103 122 5500 5506
subst 5060 122 2284 5100 5507
mp 5044 5058 5508
= 226 5308
imp 5510 89
all 5511
imp 5512 89
imp 239 5513
imp 2981 5514
spec 246 902 3218
spec 5515 2786 5516
= 747 3018
imp 5518 89
all 5519
imp 5520 89
= 747 6
imp 5522 89
all 5523
imp 5524 89
imp 5525 239
spec 262 51 3218
spec 5526 902 5527
subst 2299 1315 3054 5261 3218
mp 5521 5528 5529
mp 2838 5517 5530
spec 230 1315 3218
mp 2862 5531 5532
subst 239 5042 17 5509 5533
mp 503 3218 5534
+ 4920 0
= 5536 1
+ 5022 51
= 5538 2742
= 4921 25
= 4920 17
imp 5540 5541
= 4937 8
= 4936 5
imp 5543 5544
all 5545
spec 40 5022 3218
spec 5546 5 5547
spec 5542 51 5548
+ 4920 51
= 5550 1
subst 3270 2742 2080 3345 3348
= 1 1759
mp 2947 3218 3218
intro 5554
intro 5555
mp 2950 3218 5556
intro 5557
dne 5558
imp 3489 239
spec 5075 3574 5092
spec 5560 137 5561
mp 2918 5562 3218
mp 1970 5559 5563
refl 2080
law 5565
subst 5553 2080 137 5564 5566
subst 4639 2080 2742 5552 5567
* 5042 2952
+ 5569 51
* 5045 4919
+ 5571 51
= 5572 1
* 902 522
* 2786 374
* 5574 5575
+ 5576 51
* 2843 2867
+ 5578 51
= 5579 1
* 529 5575
+ 5581 51
* 700 2867
+ 5583 51
= 5584 1
* 529 4142
+ 5586 51
* 700 2869
+ 5588 51
= 5589 1
+ 1620 51
* 529 5591
+ 5592 51
+ 2318 51
* 700 5594
+ 5595 51
= 5596 1
* 1620 1620
* 2318 2318
= 5599 1
* 700 700
= 1 374
s 3359
+ 5603 1
= 5604 2893
imp 5605 89
all 5606
imp 5607 89
+ 2898 3359
= 17 5609
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
imp 5608 5614
imp 5615 89
imp 5616 89
imp 2888 5617
imp 5618 89
imp 5619 89
imp 759 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
= 3091 3440
imp 5629 89
all 5630
imp 5631 89
+ 3445 700
= 17 5633
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
imp 5632 5638
imp 5639 89
imp 5640 89
imp 3437 5641
imp 5642 89
imp 5643 89
imp 759 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 3489 4639
imp 5652 5653
* 746 3303
= 179 5655
imp 5656 89
all 5657
imp 5658 89
imp 5659 3509
all 5660
all 5661
s 2881
* 5663 5
s 5664
= 572 5665
imp 5666 89
all 5667
imp 5668 89
* 1 5665
+ 5670 137
= 17 5671
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 5669 5676
imp 5677 89
imp 5678 89
imp 5662 5679
imp 5680 89
imp 5681 89
imp 759 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
= 675 5665
imp 5691 89
all 5692
imp 5693 89
+ 5670 122
= 17 5695
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
imp 5694 5700
imp 5701 89
imp 5702 89
imp 5662 5703
imp 5704 89
imp 5705 89
imp 759 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5714 114
imp 5690 5715
all 5716
spec 5208 3574 5209
spec 5717 137 5718
spec 5654 5601 5719
mp 2918 5720 3218
imp 521 3319
all 5722
all 5723
s 4271
+ 5725 1
= 5726 2706
imp 5727 89
all 5728
imp 5729 89
+ 2711 4271
= 17 5731
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
imp 5730 5736
imp 5737 89
imp 5738 89
imp 5724 5739
imp 5740 89
imp 5741 89
imp 759 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
* 746 1315
= 1 5751
= 5751 1
* 3577 1315
= 5754 1
+ 3889 3889
= 5756 1
+ 1315 3889
= 5758 3884
refl 3587
law 5760
subst 5759 3583 764 3894 5761
+ 1 3889
= 5756 5763
refl 3584
law 5765
subst 5764 3583 764 3894 5766
subst 5757 3587 4473 5762 5767
spec 3601 764 3607
subst 5755 3584 4473 5768 5769
= 5751 3872
refl 3574
law 5772
subst 5771 746 3577 3627 5773
subst 5753 3579 4473 5770 5774
subst 5752 3574 4473 5775 5773
+ 1804 1804
= 179 5777
imp 5778 89
all 5779
imp 5780 89
imp 5781 3319
all 5782
all 5783
* 1165 122
s 5785
+ 5786 1
+ 1458 1458
s 5788
* 5789 5
s 5790
= 5787 5791
imp 5792 89
all 5793
imp 5794 89
* 1 5791
+ 5796 5785
= 17 5797
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
imp 5795 5802
imp 5803 89
imp 5804 89
imp 5784 5805
imp 5806 89
imp 5807 89
imp 759 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 4099 5816
* 1032 122
s 5818
+ 5819 1
= 5820 3764
imp 5821 89
all 5822
imp 5823 89
+ 3769 5818
= 17 5825
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
imp 5824 5830
imp 5831 89
imp 5832 89
imp 3760 5833
imp 5834 89
imp 5835 89
imp 759 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 3752 5844
all 5845
+ 3493 522
= 179 5847
imp 5848 89
all 5849
imp 5850 89
imp 5851 3810
all 5852
all 5853
+ 1804 137
s 5855
* 5856 5
s 5857
= 1910 5858
imp 5859 89
all 5860
imp 5861 89
* 1 5858
+ 5863 1908
= 17 5864
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
imp 5862 5869
imp 5870 89
imp 5871 89
imp 5854 5872
imp 5873 89
imp 5874 89
imp 759 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 3824 5883
all 5884
all 5885
imp 4099 5886
v n20
* 5 5888
s 5889
+ 5890 1
= 5891 770
imp 5892 89
all 5893
imp 5894 89
+ 775 5889
= 137 5896
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
imp 5895 5901
imp 5902 89
imp 335 5903
imp 693 5904
all 5905
all 5906
imp 5907 956
imp 5908 89
imp 5909 89
imp 759 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
imp 1904 5904
all 5919
all 5920
imp 5921 1928
imp 5922 89
imp 5923 89
imp 759 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 5918 5932
all 5933
all 5934
imp 3752 5935
all 5936
spec 1945 1315 3218
spec 5937 764 5938
spec 5887 700 5939
mp 2815 5940 3218
spec 5846 764 5941
spec 5817 700 5942
mp 2815 5943 3218
subst 5750 4473 3574 5776 5944
mp 5628 5721 5945
refl 137
law 5947
subst 5602 137 5601 5946 5948
= 5599 3856
= 1 902
= 902 1
= 1 2318
= 2318 1
+ 529 51
+ 1 700
= 3154 5956
spec 15 529 3218
spec 5957 51 5958
= 1 4142
= 4142 1
+ 529 0
s 5962
= 4150 203
add0 529
law 5965
refl 5963
law 5967
subst 5964 5962 529 5966 5968
addS 529 0
law 5970
subst 5961 5963 1620 5969 5971
refl 5955
law 5973
subst 5960 5955 1620 5972 5974
subst 5954 5955 2820 5959 5975
refl 1620
law 5977
subst 5953 1620 2820 5976 5978
= 1 2982
mp 2822 3218 3218
intro 5981
intro 5982
mp 2831 3218 5983
intro 5984
dne 5985
imp 4099 239
spec 5075 764 5092
spec 5987 700 5988
mp 2815 5989 3218
mp 2819 5986 5990
refl 2820
law 5992
subst 5980 2820 700 5991 5993
subst 5952 2820 1620 5979 5994
refl 700
law 5996
subst 5951 700 1620 5995 5997
refl 5598
law 5999
subst 5950 1620 700 5998 6000
subst 5600 5601 137 5949 6001
* 529 529
+ 529 6003
+ 529 6004
+ 51 6005
= 1 5599
* 2820 2820
* 2982 2982
= 6009 1
+ 2820 6004
+ 2982 1
+ 51 3154
= 6012 6013
spec 4728 529 4729
spec 6014 6004 6015
* 51 2820
* 529 2820
+ 6017 6018
* 51 2982
* 700 2982
+ 6020 6021
= 6022 1
+ 2820 6018
+ 2982 6021
= 6025 6012
= 6021 1
* 529 51
+ 6028 6003
* 700 51
+ 6030 5601
+ 1 5601
= 6031 6032
spec 53 529 3218
refl 6029
law 6035
subst 6033 6028 529 6034 6036
* 700 226
* 700 1
+ 6030 6039
= 6038 6040
* 902 8
* 902 5
* 902 1
+ 6043 6044
= 6042 6045
all 6046
spec 74 529 3218
spec 6047 51 6048
spec 6041 529 6049
subst 6027 6029 6004 6037 6050
refl 6024
law 6052
subst 6026 6018 6004 6051 6053
+ 1 6021
= 6022 6055
= 6020 1
* 51 529
+ 5322 6058
* 51 700
+ 5322 6060
= 6061 1
+ 51 6058
+ 51 6060
= 6064 226
spec 56 529 3218
refl 6063
law 6067
subst 6065 6058 529 6066 6068
+ 1 6060
= 6061 6070
refl 6059
law 6072
subst 6071 5322 51 5333 6073
subst 6062 6063 2820 6069 6074
spec 5340 529 5346
subst 6057 6059 2820 6075 6076
refl 6019
law 6078
subst 6056 6017 2820 6077 6079
subst 6023 6024 6011 6054 6080
* 2982 1
+ 55 6039
= 6082 6083
spec 3605 529 3606
spec 6084 2820 6085
subst 6010 6019 6011 6081 6086
subst 6010 6011 6006 6016 6087
* 2820 1620
* 2982 2318
= 6090 6082
refl 6089
law 6092
subst 6091 1620 2820 5976 6093
* 1 2318
= 5599 6095
subst 6096 1620 2820 5976 6000
subst 5600 6089 6008 6094 6097
subst 5600 6008 6006 6088 6098
subst 6007 5598 6006 6099 6000
+ 6005 51
+ 700 5601
+ 700 6102
+ 6103 51
= 6104 1
+ 51 6004
+ 529 6106
+ 700 226
= 6108 6013
+ 902 8
+ 5 2823
= 6110 6111
all 6112
spec 34 529 3218
spec 6113 51 6114
spec 6109 6004 6115
+ 6004 51
+ 529 6117
+ 6102 51
+ 700 6119
= 6120 3154
= 6119 1
+ 51 6003
+ 529 6123
spec 6109 6003 6115
+ 6003 51
+ 529 6126
+ 5601 51
+ 700 6128
= 6129 3154
+ 5601 1
= 6131 6032
spec 15 6003 3218
spec 6132 51 6133
refl 6127
law 6135
subst 6130 6126 6123 6134 6136
+ 6102 1
+ 700 6131
= 6138 6139
+ 902 5
+ 6141 1
= 6142 6110
all 6143
spec 23 529 3218
spec 6144 6003 6145
spec 6140 51 6146
subst 6122 6127 6124 6137 6147
subst 6122 6124 6106 6125 6148
refl 6118
law 6150
subst 6121 6117 6106 6149 6151
+ 6103 1
+ 700 6138
= 6153 6154
spec 6144 6004 6145
spec 6155 51 6156
subst 6105 6118 6107 6152 6157
subst 6105 6107 6006 6116 6158
= 5596 4865
= 5595 1
+ 51 2820
* 529 6162
+ 51 2982
* 700 6164
= 6165 1
+ 6028 6018
+ 6030 6021
= 6168 1
+ 529 6018
+ 700 6021
= 6171 3154
refl 6170
law 6173
subst 6172 6018 6004 6051 6174
= 6168 6055
refl 6167
law 6177
subst 6176 6028 529 6034 6178
subst 6169 6170 6005 6175 6179
spec 6041 2820 6049
subst 6166 6167 6005 6180 6181
= 5595 6039
= 5594 1
+ 2820 51
+ 2982 51
= 6186 1
+ 51 5955
+ 51 4142
= 6189 226
refl 6188
law 6191
subst 6190 5955 2820 5959 6192
spec 6014 51 6015
subst 6187 6188 6162 6193 6194
= 5594 4865
refl 5591
law 6197
subst 6196 1620 2820 5976 6198
subst 6184 6185 6162 6195 6199
refl 5592
law 6201
subst 6183 5591 6162 6200 6202
subst 6161 6163 6005 6182 6203
refl 5593
law 6205
subst 6160 5592 6005 6204 6206
subst 5597 6101 6006 6159 6207
subst 5597 6006 5598 6100 6208
subst 5597 5598 137 6002 6209
* 700 4865
+ 6211 51
= 5589 6212
refl 5587
law 6214
subst 6213 700 1620 5995 6215
subst 5590 5593 137 6210 6216
+ 6039 51
= 5584 6218
* 2858 1
= 6220 2869
imp 6221 89
all 6222
imp 6223 89
* 2788 1
= 6225 5228
imp 6226 89
all 6227
imp 6228 89
= 2858 0
imp 6230 201
= 226 2788
imp 6232 89
all 6233
imp 6234 89
= 7 4048
imp 6236 89
all 6237
imp 6238 89
+ 2789 1
= 6240 5228
imp 6241 89
imp 6239 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 6235 6247
imp 6248 89
imp 6231 6249
imp 6250 89
imp 6251 6221
imp 6229 6252
* 4048 1
= 6254 17
imp 6255 89
all 6256
imp 6257 89
= 2788 0
imp 6259 201
= 226 4048
imp 6261 89
all 6262
imp 6263 89
s 2778
= 7 6265
imp 6266 89
all 6267
imp 6268 89
+ 4049 1
= 6270 17
imp 6271 89
imp 6269 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
imp 6264 6277
imp 6278 89
imp 6260 6279
imp 6280 89
= 6225 5
imp 6281 6282
imp 6258 6283
all 6284
spec 2368 2786 3218
spec 6285 4142 6286
spec 6253 374 6287
= 747 1032
imp 6289 89
all 6290
imp 6291 89
= 1165 2737
imp 6293 89
all 6294
imp 6295 89
= 6225 2742
imp 6297 89
all 6298
imp 6299 89
imp 4099 6300
imp 6296 6301
imp 6292 6302
= 747 1458
imp 6304 89
all 6305
imp 6306 89
= 6254 2742
imp 6308 89
all 6309
imp 6310 89
imp 3752 6311
imp 2741 6312
imp 6307 6313
all 6314
spec 2751 1315 3218
spec 6315 764 6316
spec 6303 700 6317
mp 2756 6318 3218
mp 2760 6319 3218
mp 2815 6320 3218
mp 6224 6288 6321
mp 2880 6322 3218
refl 5582
law 6324
subst 6219 5575 4142 6323 6325
subst 5585 5587 137 6217 6326
* 1 2867
+ 6328 51
= 5579 6329
= 5304 700
imp 6331 89
all 6332
imp 6333 89
= 3871 902
imp 6335 89
all 6336
imp 6337 89
= 764 0
imp 6339 201
= 7 1165
imp 6341 89
all 6342
imp 6343 89
+ 5308 1
= 6345 902
imp 6346 89
imp 6344 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 2981 6352
imp 6353 89
imp 6340 6354
imp 6355 89
imp 6356 6331
imp 6338 6357
= 4340 17
imp 6359 89
all 6360
imp 6361 89
= 1315 0
imp 6363 201
= 7 1032
imp 6365 89
all 6366
imp 6367 89
+ 4321 1
= 6369 17
imp 6370 89
imp 6368 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 2764 6376
imp 6377 89
imp 6364 6378
imp 6379 89
= 3871 5
imp 6380 6381
imp 6362 6382
all 6383
spec 2368 902 3218
spec 6384 529 6385
spec 6358 522 6386
= 226 1032
imp 6388 89
all 6389
imp 6390 89
= 5249 1165
imp 6391 6392
+ 1032 1
= 6394 51
imp 6395 89
all 6396
imp 6397 89
imp 6398 6339
imp 6399 89
imp 6393 6400
imp 6401 89
+ 2858 1
= 6403 4050
imp 6404 89
all 6405
imp 6406 89
+ 4055 1165
= 17 6408
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
imp 6407 6413
imp 6414 89
imp 6415 89
imp 4047 6416
imp 6417 89
imp 6418 89
imp 759 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 2838 2816
imp 2989 201
imp 6429 89
imp 6428 6430
imp 6431 89
imp 6381 89
all 6433
imp 6434 89
imp 6432 6435
imp 6427 6436
imp 6402 6437
imp 6292 6438
= 226 1458
imp 6440 89
all 6441
imp 6442 89
+ 51 1315
= 6444 1032
imp 6443 6445
+ 1458 1
= 6447 51
imp 6448 89
all 6449
imp 6450 89
imp 6451 6363
imp 6452 89
imp 6446 6453
imp 6454 89
= 179 3303
imp 6456 89
all 6457
imp 6458 89
imp 6459 3509
all 6460
all 6461
* 6265 5
s 6463
= 572 6464
imp 6465 89
all 6466
imp 6467 89
* 1 6464
+ 6469 137
= 17 6470
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
imp 6468 6475
imp 6476 89
imp 6477 89
imp 6462 6478
imp 6479 89
imp 6480 89
imp 759 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
= 4340 5
imp 6490 89
all 6491
imp 6492 89
imp 2406 6493
imp 6489 6494
imp 6455 6495
imp 6307 6496
all 6497
= 747 2778
imp 6499 89
all 6500
imp 6501 89
= 226 2778
imp 6503 89
all 6504
imp 6505 89
+ 51 1165
= 6507 1458
imp 6506 6508
+ 2778 1
= 6510 51
imp 6511 89
all 6512
imp 6513 89
= 1165 0
imp 6514 6515
imp 6516 89
imp 6509 6517
imp 6518 89
* 1032 1
= 6520 5
imp 6521 89
all 6522
imp 6523 89
imp 2406 6524
imp 5193 6525
imp 6519 6526
imp 6502 6527
all 6528
all 6529
= 747 1804
imp 6531 89
all 6532
imp 6533 89
= 226 1804
imp 6535 89
all 6536
imp 6537 89
= 2374 2778
imp 6538 6539
+ 1804 1
= 6541 51
imp 6542 89
all 6543
imp 6544 89
imp 6545 2382
imp 6546 89
imp 6540 6547
imp 6548 89
imp 763 5904
all 6550
all 6551
imp 6552 1602
imp 6553 89
imp 6554 89
imp 759 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 6563 2412
imp 6549 6564
imp 6534 6565
all 6566
all 6567
all 6568
spec 2419 1315 3218
spec 6569 902 6570
spec 6530 764 6571
spec 6498 700 6572
spec 6439 529 6573
mp 2756 6574 3218
mp 2777 6575 3218
mp 2815 6576 3218
mp 2832 6577 3218
mp 6334 6387 6578
mp 2855 6579 3218
refl 5577
law 6581
subst 6330 5574 529 6580 6582
subst 5580 5582 137 6327 6583
* 522 902
* 374 6585
* 902 1315
* 522 6587
* 374 6588
+ 6586 6589
+ 51 6590
= 1 5579
+ 6590 51
* 522 3860
* 764 1165
* 529 6595
* 522 6596
+ 6594 6597
+ 6598 51
= 6599 1
+ 51 6589
+ 6586 6601
+ 6594 226
+ 6594 1
+ 51 6604
= 6603 6605
* 529 3861
+ 6607 8
+ 6607 1
+ 5 6609
= 6608 6610
all 6611
spec 34 6586 3218
spec 6612 51 6613
spec 6606 6589 6614
+ 6589 51
+ 6586 6616
+ 6597 51
+ 6594 6618
= 6619 6604
+ 6597 1
+ 1 6597
= 6621 6622
spec 15 6589 3218
spec 6623 51 6624
refl 6617
law 6626
subst 6620 6616 6601 6625 6627
+ 6598 1
+ 6594 6621
= 6629 6630
+ 6607 5
+ 6632 1
= 6633 6608
all 6634
spec 23 6586 3218
spec 6635 6589 6636
spec 6631 51 6637
subst 6600 6617 6602 6628 6638
subst 6600 6602 6591 6615 6639
= 5579 4865
= 5578 1
* 374 1315
+ 374 6643
* 6585 6644
* 522 1165
+ 522 6646
* 3860 6647
= 6648 1
* 6585 374
* 6585 6643
+ 6650 6651
* 3860 522
* 3860 6646
+ 6653 6654
= 6655 1
+ 6586 6651
+ 6594 6654
= 6658 6604
= 6654 1
* 374 6587
* 522 6661
* 522 6595
* 529 6663
= 6664 1
* 374 522
* 6666 6587
* 522 529
* 6668 1
* 522 2668
= 6669 6670
* 2666 1
* 529 59
= 6672 6673
all 6674
spec 86 374 3218
spec 6675 522 6676
spec 6671 6587 6677
* 2952 6587
* 4919 6595
* 1 6595
= 6680 6681
* 1 529
= 2668 6683
spec 66 522 3218
spec 6684 374 6685
refl 6679
law 6687
subst 6682 2952 6666 6686 6688
= 1 6680
* 4919 1
* 529 2522
= 6691 6692
* 700 5
* 6694 1
* 700 59
= 6695 6696
all 6697
spec 86 522 3218
spec 6698 374 6699
spec 6693 6587 6700
subst 6690 6679 6662 6701 6688
subst 6665 6679 6667 6689 6702
subst 6665 6667 6589 6678 6703
* 902 6643
* 522 6705
* 764 6646
* 529 6707
= 6708 2668
= 6707 1
* 374 902
* 6711 1315
* 4715 1
* 522 5304
= 6713 6714
spec 6675 902 6676
spec 6715 1315 6716
* 902 374
* 6718 1315
* 4755 1165
* 1 1165
= 6720 6721
= 5304 3610
spec 66 902 3218
spec 6723 374 6724
refl 6719
law 6726
subst 6722 6718 6711 6725 6727
= 1 6720
* 4755 1
* 764 2522
= 6730 6731
* 5308 1
* 1315 59
= 6733 6734
all 6735
spec 86 902 3218
spec 6736 374 6737
spec 6732 1315 6738
subst 6729 6719 6705 6739 6727
subst 6710 6719 6712 6728 6740
subst 6710 6712 6661 6717 6741
refl 6706
law 6743
subst 6709 6705 6661 6742 6744
* 3860 1
* 529 5304
= 6746 6747
spec 6698 902 6699
spec 6748 6643 6749
subst 6660 6706 6662 6745 6750
subst 6660 6662 6589 6704 6751
refl 6657
law 6753
subst 6659 6651 6589 6752 6754
+ 1 6654
= 6655 6756
= 6653 1
* 522 6711
* 529 4715
= 6760 1
* 6666 902
spec 6671 902 6677
* 2952 902
* 4919 764
= 6765 3610
refl 6764
law 6767
subst 6766 2952 6666 6686 6768
= 1 6765
spec 6693 902 6700
subst 6770 6764 6759 6771 6768
subst 6761 6764 6762 6769 6772
subst 6761 6762 6586 6763 6773
* 522 6718
* 529 4755
= 6776 2668
refl 6775
law 6778
subst 6777 6718 6711 6725 6779
spec 6748 374 6749
subst 6758 6775 6759 6780 6781
subst 6758 6759 6586 6774 6782
refl 6652
law 6784
subst 6757 6650 6586 6783 6785
subst 6656 6657 6590 6755 6786
* 3860 2042
+ 6653 6746
= 6788 6789
* 3861 8
* 3861 5
* 3861 1
+ 6792 6793
= 6791 6794
all 6795
spec 74 6585 3218
spec 6796 374 6797
spec 6790 6643 6798
subst 6649 6652 6590 6787 6799
* 6585 5575
* 3860 2867
= 6802 6746
= 2867 1
* 6444 374
* 6507 522
= 6806 1
* 51 374
* 1315 374
+ 6808 6809
* 51 522
* 1165 522
+ 6811 6812
= 6813 1
+ 374 6809
+ 522 6812
= 6816 2042
= 4340 6721
spec 66 1315 3218
spec 6818 374 6819
refl 6815
law 6821
subst 6817 6809 6643 6820 6822
+ 1 6812
= 6813 6824
spec 56 374 3218
refl 6810
law 6827
subst 6825 6808 374 6826 6828
subst 6814 6815 6644 6823 6829
* 6507 1
+ 55 4340
= 6831 6832
spec 3605 1315 3606
spec 6833 374 6834
subst 6807 6810 6644 6830 6835
* 1 522
= 2867 6837
= 2858 1
+ 1315 51
+ 1 1165
= 2768 6841
spec 15 1315 3218
spec 6842 51 6843
+ 1165 51
= 1 6845
= 6845 1
+ 1315 0
s 6848
+ 1165 0
s 6850
= 6851 203
add0 1315
law 6853
refl 6849
law 6855
subst 6852 6848 1315 6854 6856
addS 1315 0
law 6858
subst 6847 6849 2786 6857 6859
refl 6840
law 6861
subst 6846 6840 2786 6860 6862
subst 6839 6840 6444 6844 6863
refl 5575
law 6865
subst 6838 2786 6444 6864 6866
subst 6804 6805 6644 6836 6867
refl 6801
law 6869
subst 6803 5575 6644 6868 6870
= 5578 6328
spec 6723 522 6724
refl 5576
law 6874
subst 6872 5574 6585 6873 6875
subst 6642 6801 6645 6871 6876
subst 6642 6645 6590 6800 6877
subst 6641 5576 6590 6878 6582
subst 5580 6593 6591 6640 6879
subst 6592 5577 6591 6880 6582
= 5572 4865
= 5571 1
+ 902 6587
* 6884 6666
+ 764 6595
* 6886 6668
= 6887 1
* 902 6666
* 6587 6666
+ 6889 6890
* 764 6668
* 6595 6668
+ 6892 6893
= 6894 1
+ 6586 6890
+ 6594 6893
= 6897 6604
= 6893 1
* 522 1315
* 374 6900
* 902 6901
* 529 1165
* 522 6903
* 764 6904
= 6905 1
* 902 6900
* 374 6907
* 764 6903
* 522 6909
= 6910 2522
= 6909 1
* 6585 1315
spec 6748 1315 6749
* 5574 1315
* 2843 1165
= 6916 6721
refl 6915
law 6918
subst 6917 5574 6585 6873 6919
= 1 6916
* 2843 1
* 764 2668
= 6922 6923
spec 6736 522 6737
spec 6924 1315 6925
subst 6921 6915 6907 6926 6919
subst 6912 6915 6913 6920 6927
subst 6912 6913 6588 6914 6928
refl 6908
law 6930
subst 6911 6907 6588 6929 6931
* 6711 6900
spec 6715 6900 6716
* 6718 6900
* 4755 6903
* 1 6903
= 6936 6937
refl 6935
law 6939
subst 6938 6718 6711 6725 6940
= 1 6936
spec 6732 6900 6738
subst 6942 6935 6902 6943 6940
subst 6906 6935 6933 6941 6944
subst 6906 6933 6908 6934 6945
subst 6906 6908 6589 6932 6946
* 1315 6666
* 902 6948
* 1165 6668
* 764 6950
= 6951 5304
= 6950 1
* 1315 522
* 374 6954
* 1165 529
* 522 6956
= 6957 2522
spec 6818 522 6819
refl 6955
law 6960
subst 6958 6954 6900 6959 6961
* 6643 522
* 6646 1
* 522 4340
= 6964 6965
spec 6675 1315 6676
spec 6966 522 6967
* 6809 522
* 6812 529
= 6970 6683
refl 6969
law 6972
subst 6971 6809 6643 6820 6973
= 1 6970
* 6812 1
* 1165 2522
= 6976 6977
* 1032 5
* 6979 1
* 1032 59
= 6980 6981
all 6982
spec 86 1315 3218
spec 6983 374 6984
spec 6978 522 6985
subst 6975 6969 6948 6986 6973
subst 6953 6969 6963 6974 6987
subst 6953 6963 6955 6968 6988
subst 6953 6955 6901 6962 6989
refl 6949
law 6991
subst 6952 6948 6901 6990 6992
* 6595 1
* 764 4340
= 6994 6995
spec 6736 1315 6737
spec 6996 6666 6997
subst 6899 6949 6902 6993 6998
subst 6899 6902 6589 6947 6999
refl 6896
law 7001
subst 6898 6890 6589 7000 7002
+ 1 6893
= 6894 7004
= 6892 1
* 374 5574
* 522 2843
= 7008 2522
refl 7007
law 7010
subst 7009 5574 6585 6873 7011
* 6711 522
spec 6715 522 6716
* 6718 522
* 4755 529
= 7016 6683
refl 7015
law 7018
subst 7017 6718 6711 6725 7019
= 1 7016
spec 6732 522 6738
subst 7021 7015 6889 7022 7019
subst 7006 7015 7013 7020 7023
subst 7006 7013 7007 7014 7024
subst 7006 7007 6586 7012 7025
refl 6891
law 7027
subst 7005 6889 6586 7026 7028
subst 6895 6896 6590 7003 7029
* 6886 1
+ 5304 6994
= 7031 7032
* 5412 1
+ 3871 59
= 7034 7035
all 7036
spec 80 902 3218
spec 7037 6587 7038
spec 7033 6666 7039
subst 6888 6891 6590 7030 7040
* 6884 2952
* 6886 4919
= 7043 7031
refl 7042
law 7045
subst 7044 2952 6666 6686 7046
* 1 4919
= 5571 7048
= 5045 1
* 902 6444
* 764 6507
= 7052 1
+ 5293 6587
+ 5295 6595
+ 1 6595
= 7055 7056
refl 7054
law 7058
subst 7057 5293 902 5299 7059
spec 5306 1315 5313
subst 7053 7054 6884 7060 7061
= 5045 5304
refl 5042
law 7064
subst 7063 2786 6444 6864 7065
subst 7050 7051 6884 7062 7066
refl 5569
law 7068
subst 7049 5042 6884 7067 7069
subst 6883 7042 6885 7047 7070
subst 6883 6885 6590 7041 7071
refl 5570
law 7073
subst 6882 5569 6590 7072 7074
subst 5573 6593 6591 6640 7075
subst 5573 6591 5577 6881 7076
subst 5573 5577 137 6584 7077
+ 7048 51
= 5550 7079
= 1 5045
subst 7081 5042 17 5509 7065
refl 5538
law 7083
subst 7080 17 5042 7082 7084
subst 5551 5570 137 7078 7085
subst 5551 137 2742 5568 7086
mp 5539 5549 7087
* 17 6666
= 1 4920
= 4920 248
refl 5022
law 7092
subst 7091 2952 6666 6686 7093
subst 7090 5022 7089 7094 7093
+ 7089 0
add0 7089
law 7097
+ 1 0
= 5536 7099
refl 5023
law 7101
subst 7100 5022 7089 7094 7102
subst 5537 7096 7089 7098 7103
subst 5537 7089 5022 7095 7104
subst 5537 5022 5 7088 7105
mp 5024 5535 7106
intro 7107
mp 5027 5041 7108
mp 4932 5021 7109
mp 2364 7110 3218
intro 7111
intro 7112
intro 7113
intro 7114
intro 7115
intro 7116
intro 7117
intro 7118
intro 7119
intro 7120
intro 7121
intro 7122
gen 7123
gen 7124
gen 7125
gen 7126
gen 7127
gen 7128
gen 7129
gen 7130
gen 7131
gen 7132
gen 7133
gen 7134
mp 2977 4916 7135
intro 7136
= 122 203
imp 7138 89
all 7139
spec 347 17 3218
spec 5082 17 5087
mp 5080 7142 5089
mp 2018 7143 3218
mp 503 7141 7144
= 581 2284
imp 7146 89
all 7147
imp 7148 89
* 374 374
+ 7150 788
* 573 1
+ 51 7152
= 7151 7153
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
= 122 2737
imp 7161 89
all 7162
= 7152 3351
imp 7164 89
all 7165
imp 7166 89
* 5 3357
s 7168
+ 7169 1
= 7170 770
imp 7171 89
all 7172
imp 7173 89
+ 775 7168
= 137 7175
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
imp 7174 7180
imp 7181 89
imp 335 7182
imp 693 7183
all 7184
all 7185
imp 7186 956
imp 7187 89
imp 7188 89
imp 759 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
all 7198
* 5 3359
s 7200
+ 7201 1
= 7202 770
imp 7203 89
all 7204
imp 7205 89
+ 775 7200
= 137 7207
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
imp 7206 7212
imp 7213 89
imp 335 7214
imp 693 7215
all 7216
all 7217
imp 7218 956
imp 7219 89
imp 7220 89
imp 759 7221
imp 7222 89
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
* 137 137
spec 1014 7233 3218
spec 7232 1 7234
* 968 1
= 7236 2324
imp 7237 89
all 7238
imp 7239 89
+ 374 51
+ 7241 1732
* 1620 1
+ 0 7243
= 7242 7244
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
* 2318 5
+ 17 7252
* 2318 1
+ 0 7254
= 7253 7255
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
all 7260
imp 7261 89
= 7243 5
imp 7263 89
all 7264
imp 7265 89
imp 7262 7266
spec 2455 573 3218
spec 7267 3351 7268
+ 1620 1732
= 7270 7244
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
+ 1620 7243
= 7242 7278
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
+ 522 51
+ 7286 7252
+ 2318 7254
= 7287 7288
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
+ 2318 7252
+ 17 7254
= 7296 7297
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
= 7287 7297
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
imp 7304 7311
imp 7295 7312
* 3054 5
+ 5955 7314
* 3054 1
+ 122 7316
= 7315 7317
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
+ 122 7314
+ 17 7316
= 7325 7326
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
= 7315 7326
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 7333 7340
imp 7324 7341
all 7342
* 3018 5
+ 137 7344
* 3018 1
+ 122 7346
= 7345 7347
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
+ 122 7344
+ 17 7346
= 7355 7356
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
= 7345 7356
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
all 7368
imp 7369 89
imp 7363 7370
imp 7354 7371
all 7372
all 7373
spec 2487 573 3218
spec 7374 3351 7375
spec 7343 573 7376
spec 7313 0 7377
= 7286 1
= 1 968
= 968 1
+ 1 522
= 2042 7382
spec 15 374 3218
spec 7383 51 7384
= 1 7286
+ 374 0
s 7387
+ 522 0
s 7389
= 7390 203
add0 374
law 7392
refl 7388
law 7394
subst 7391 7387 374 7393 7395
addS 374 0
law 7397
subst 7379 7388 573 7396 7398
refl 7241
law 7400
subst 7386 7241 573 7399 7401
subst 7381 7241 1711 7385 7402
refl 573
law 7404
subst 7380 573 1711 7403 7405
subst 7379 1711 573 7406 7385
+ 51 1732
+ 51 7243
= 7408 7409
imp 7410 89
all 7411
imp 7412 89
imp 7413 89
all 7414
imp 7415 89
+ 374 1732
+ 529 7243
= 7417 7418
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
all 7423
imp 7424 89
+ 522 7252
+ 700 7254
= 7426 7427
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
+ 51 7252
= 7435 7297
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
all 7440
imp 7441 89
+ 700 17
+ 7443 7254
= 7287 7444
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7442 7451
imp 7434 7452
+ 529 7314
+ 902 7316
= 7454 7455
imp 7456 89
all 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
+ 529 122
+ 7463 7314
+ 902 17
+ 7465 7316
= 7464 7466
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
imp 7333 7473
imp 7462 7474
all 7475
+ 700 7344
+ 137 7346
= 7477 7478
imp 7479 89
all 7480
imp 7481 89
imp 7482 89
all 7483
imp 7484 89
+ 700 122
+ 7486 7344
+ 143 7346
= 7487 7488
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
all 7493
imp 7494 89
imp 7363 7495
imp 7485 7496
all 7497
all 7498
+ 374 3020
* 2786 1
+ 137 7501
= 7500 7502
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
+ 122 3020
+ 17 7501
= 7510 7511
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
all 7516
imp 7517 89
+ 2540 3020
+ 143 7501
= 7519 7520
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
all 7525
imp 7526 89
imp 7518 7527
imp 7509 7528
all 7529
all 7530
all 7531
spec 2555 573 3218
spec 7532 122 7533
spec 7499 374 7534
spec 7476 51 7535
spec 7453 51 7536
= 7253 7427
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
* 1 374
imp 1727 784
all 7546
all 7547
* 122 700
s 7549
+ 7550 1
= 7551 1733
imp 7552 89
all 7553
imp 7554 89
+ 1738 7549
= 17 7556
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
imp 7555 7561
imp 7562 89
imp 7563 89
imp 7548 7564
imp 7565 89
imp 7566 89
imp 759 7567
imp 7568 89
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
all 7573
imp 7574 89
imp 7548 1747
imp 7576 89
imp 7577 89
imp 759 7578
imp 7579 89
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
= 179 764
imp 7587 89
all 7588
imp 7589 89
imp 7590 1331
all 7591
all 7592
s 7252
= 2889 7594
imp 7595 89
all 7596
imp 7597 89
* 1 7594
+ 7599 529
= 17 7600
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 7598 7605
imp 7606 89
imp 7607 89
imp 7593 7608
imp 7609 89
imp 7610 89
imp 759 7611
imp 7612 89
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
= 675 7594
imp 7620 89
all 7621
imp 7622 89
+ 7599 122
= 17 7624
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
imp 7623 7629
imp 7630 89
imp 7631 89
imp 7593 7632
imp 7633 89
imp 7634 89
imp 759 7635
imp 7636 89
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
imp 7643 5061
imp 7619 7644
= 179 1315
imp 7646 89
all 7647
imp 7648 89
imp 7649 1181
all 7650
all 7651
s 7314
= 572 7653
imp 7654 89
all 7655
imp 7656 89
* 1 7653
+ 7658 137
= 17 7659
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
imp 7657 7664
imp 7665 89
imp 7666 89
imp 7652 7667
imp 7668 89
imp 7669 89
imp 759 7670
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
= 675 7653
imp 7679 89
all 7680
imp 7681 89
+ 7658 122
= 17 7683
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
imp 7682 7688
imp 7689 89
imp 7690 89
imp 7652 7691
imp 7692 89
imp 7693 89
imp 759 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
imp 7702 114
imp 7678 7703
all 7704
imp 1051 1602
imp 7706 89
imp 7707 89
imp 759 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 1062 114
imp 7716 7717
all 7718
all 7719
spec 1618 374 3218
spec 7720 137 7721
spec 7705 122 7722
spec 7645 7545 7723
mp 7586 7724 3218
imp 521 1331
all 7726
all 7727
* 137 902
s 7729
+ 7730 1
= 7731 2706
imp 7732 89
all 7733
imp 7734 89
+ 2711 7729
= 17 7736
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
imp 7735 7741
imp 7742 89
imp 7743 89
imp 7728 7744
imp 7745 89
imp 7746 89
imp 759 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
* 746 17
s 7756
= 7757 1
+ 1987 51
subst 5602 137 7759 3218 5948
+ 5 5
+ 51 7761
+ 7756 51
= 1 7763
= 7763 1
+ 7761 51
+ 17 17
+ 7767 51
= 7768 1
+ 5 2080
+ 17 226
+ 51 25
= 7771 7772
+ 122 8
+ 5 123
= 7774 7775
all 7776
spec 34 5 3218
spec 7777 51 7778
spec 7773 5 7779
+ 5 2742
+ 17 2284
= 7782 25
refl 7781
law 7784
subst 7783 2742 2080 3345 7785
+ 7767 1
+ 17 25
= 7787 7788
= 169 7774
all 7790
spec 23 5 3218
spec 7791 5 7792
spec 7789 51 7793
subst 7769 7781 7770 7786 7794
subst 7769 7770 7762 7780 7795
= 7763 4865
= 7756 1
* 3577 5
* 3577 17
= 7800 1
+ 727 727
* 51 17
+ 7803 7803
= 7804 1
+ 5 727
+ 17 7803
= 7807 25
spec 56 5 3218
refl 7806
law 7810
subst 7808 727 5 7809 7811
+ 1 7803
= 7804 7813
refl 7802
law 7815
subst 7814 727 5 7809 7816
subst 7805 7806 7761 7812 7817
spec 3601 5 3607
subst 7801 7802 7761 7818 7819
* 1 17
= 7756 7821
refl 1987
law 7823
subst 7822 746 3577 3627 7824
subst 7798 7799 7761 7820 7825
refl 7759
law 7827
subst 7797 1987 7761 7826 7828
subst 7765 7766 7762 7796 7829
subst 7764 7759 7762 7830 7828
s 7761
= 1 7768
+ 7761 0
s 7834
+ 7767 0
s 7836
= 7837 203
add0 7761
law 7839
refl 7835
law 7841
subst 7838 7834 7761 7840 7842
addS 7761 0
law 7844
subst 7769 7835 7832 7843 7845
refl 7766
law 7847
subst 7833 7766 7832 7846 7848
= 7757 203
refl 1988
law 7851
subst 7850 1987 7761 7826 7852
subst 7758 7832 7766 7849 7853
subst 7758 7766 7762 7796 7854
subst 7758 7762 7759 7831 7855
subst 7758 7759 137 7760 7856
* 746 522
= 179 7858
imp 7859 89
all 7860
imp 7861 89
imp 7862 784
all 7863
all 7864
* 746 137
s 7866
* 7867 5
s 7868
= 675 7869
imp 7870 89
all 7871
imp 7872 89
* 1 7869
+ 7874 122
= 17 7875
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
imp 7873 7880
imp 7881 89
imp 7882 89
imp 7865 7883
imp 7884 89
imp 7885 89
imp 759 7886
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
all 7892
imp 7893 89
* 746 529
= 179 7895
imp 7896 89
all 7897
imp 7898 89
imp 7899 1331
all 7900
all 7901
* 746 374
s 7903
* 7904 5
s 7905
= 675 7906
imp 7907 89
all 7908
imp 7909 89
* 1 7906
+ 7911 122
= 17 7912
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
imp 7910 7917
imp 7918 89
imp 7919 89
imp 7902 7920
imp 7921 89
imp 7922 89
imp 759 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
s 7895
= 179 7932
imp 7933 89
all 7934
imp 7935 89
imp 7936 1331
all 7937
all 7938
* 122 902
s 7940
+ 7941 1
s 7904
* 7943 5
s 7944
= 7942 7945
imp 7946 89
all 7947
imp 7948 89
* 1 7945
+ 7950 7940
= 17 7951
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
imp 7949 7956
imp 7957 89
imp 7958 89
imp 7939 7959
imp 7960 89
imp 7961 89
imp 759 7962
imp 7963 89
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 7931 7970
imp 693 1181
all 7972
all 7973
imp 7974 956
imp 7975 89
imp 7976 89
imp 759 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
imp 972 1181
all 7986
all 7987
s 3866
+ 7989 1
= 7990 981
imp 7991 89
all 7992
imp 7993 89
+ 986 3866
= 17 7995
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
imp 7994 8000
imp 8001 89
imp 8002 89
imp 7988 8003
imp 8004 89
imp 8005 89
imp 759 8006
imp 8007 89
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
all 8012
imp 8013 89
imp 7985 8014
all 8015
spec 1009 374 3218
spec 8016 1987 8017
spec 7971 1 8018
imp 763 7215
all 8020
all 8021
imp 8022 803
imp 8023 89
imp 8024 89
imp 759 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
all 8031
imp 8032 89
imp 8033 7931
* 5 4271
s 8035
+ 8036 1
= 8037 770
imp 8038 89
all 8039
imp 8040 89
+ 775 8035
= 137 8042
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
imp 8041 8047
imp 8048 89
imp 335 8049
imp 693 8050
all 8051
all 8052
imp 8053 956
imp 8054 89
imp 8055 89
imp 759 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 7862 1181
all 8065
all 8066
imp 8067 7883
imp 8068 89
imp 8069 89
imp 759 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
imp 8064 8078
all 8079
imp 2234 784
all 8081
all 8082
s 5601
+ 8084 1
= 8085 2242
imp 8086 89
all 8087
imp 8088 89
+ 2247 5601
= 17 8090
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
imp 8089 8095
imp 8096 89
imp 8097 89
imp 8083 8098
imp 8099 89
imp 8100 89
imp 759 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
all 8107
imp 8108 89
imp 2234 1331
all 8110
all 8111
imp 8112 4627
imp 8113 89
imp 8114 89
imp 759 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
imp 7862 1048
all 8124
all 8125
imp 8126 7883
imp 8127 89
imp 8128 89
imp 759 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
imp 967 8137
all 8138
all 8139
imp 8123 8140
imp 2561 1474
all 8142
all 8143
imp 8144 2582
imp 8145 89
imp 8146 89
imp 759 8147
imp 8148 89
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
imp 967 8155
all 8156
all 8157
imp 7985 8158
all 8159
spec 2599 374 3218
spec 8160 746 8161
spec 8141 7150 8162
spec 2267 374 3218
mp 8109 8163 8164
spec 8080 5 8165
spec 8034 1 8166
mp 7197 8167 3218
mp 7894 8019 8168
subst 7755 1988 137 7857 8169
mp 7575 7725 8170
subst 5111 122 7545 8171 5217
+ 7549 7252
= 8173 7297
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
+ 529 1732
= 8181 7418
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
+ 17 1732
= 8189 7409
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
+ 122 7252
+ 51 7254
= 8197 8198
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
all 8203
imp 8204 89
+ 700 7252
= 8206 7297
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
all 8211
imp 8212 89
+ 7803 7254
= 8173 8214
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 8213 8221
imp 8205 8222
+ 137 7314
+ 51 7316
= 8224 8225
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
+ 1230 7314
+ 7803 7316
= 8233 8234
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
imp 7333 8241
imp 8232 8242
all 8243
+ 374 7344
= 8245 7478
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
+ 1908 7344
+ 156 7346
= 8253 8254
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
imp 7363 8261
imp 8252 8262
all 8263
all 8264
+ 1908 3020
+ 156 7501
= 8266 8267
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
all 8272
imp 8273 89
imp 7518 8274
imp 7509 8275
all 8276
all 8277
all 8278
spec 2645 573 3218
spec 8279 1 8280
spec 8265 51 8281
spec 8244 374 8282
spec 8223 374 8283
imp 693 2701
all 8285
all 8286
= 747 676
imp 8288 89
all 8289
imp 8290 89
+ 681 51
= 17 8292
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
imp 8291 8297
imp 8298 89
imp 8299 89
imp 8287 8300
imp 8301 89
imp 8302 89
imp 759 8303
imp 8304 89
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
all 8309
imp 8310 89
imp 8022 1602
imp 8312 89
imp 8313 89
imp 759 8314
imp 8315 89
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
all 8320
imp 8321 89
imp 763 2701
all 8323
all 8324
imp 8325 803
imp 8326 89
imp 8327 89
imp 759 8328
imp 8329 89
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
all 8334
imp 8335 89
= 8197 7297
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
all 8341
imp 8342 89
imp 8336 8343
imp 8322 8344
imp 1517 8050
all 8346
all 8347
imp 8348 1947
imp 8349 89
imp 8350 89
imp 759 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
all 8357
imp 8358 89
imp 1517 2701
all 8360
all 8361
imp 8362 1549
imp 8363 89
imp 8364 89
imp 759 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
all 8371
imp 8372 89
imp 8373 7333
imp 8359 8374
all 8375
* 5 4564
s 8377
+ 8378 1
= 8379 770
imp 8380 89
all 8381
imp 8382 89
+ 775 8377
= 137 8384
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
imp 8383 8389
imp 8390 89
imp 335 8391
imp 763 8392
all 8393
all 8394
imp 8395 1602
imp 8396 89
imp 8397 89
imp 759 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
imp 8403 89
all 8404
imp 8405 89
imp 8336 7363
imp 8406 8407
all 8408
all 8409
+ 6003 1732
= 8411 7409
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
all 8416
imp 8417 89
+ 5601 7252
= 8419 7297
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
all 8424
imp 8425 89
* 5 5112
s 8427
+ 8428 1
= 8429 770
imp 8430 89
all 8431
imp 8432 89
+ 775 8427
= 137 8434
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
imp 8433 8439
imp 8440 89
imp 335 8441
imp 763 8442
all 8443
all 8444
imp 8445 1602
imp 8446 89
imp 8447 89
imp 759 8448
imp 8449 89
imp 8450 89
all 8451
imp 8452 89
imp 8453 89
all 8454
imp 8455 89
imp 1117 7518
imp 8456 8457
all 8458
all 8459
all 8460
imp 8426 8461
+ 122 3056
+ 17 6220
= 8463 8464
imp 8465 89
all 8466
imp 8467 89
imp 8468 89
all 8469
imp 8470 89
imp 1117 8471
imp 2397 8472
all 8473
all 8474
all 8475
imp 7333 8476
all 8477
spec 2684 573 3218
spec 8478 7150 8479
spec 8462 51 8480
mp 8418 8481 3218
spec 8410 5 8482
spec 8376 1 8483
spec 8345 51 8484
mp 7197 8485 3218
spec 2731 5 3218
mp 8311 8486 8487
mp 8196 8284 8488
= 7253 7297
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
all 8494
imp 8495 89
spec 2655 573 3218
spec 8496 374 8497
mp 8188 8489 8498
subst 8180 6808 374 6826 8499
subst 7544 7545 122 8172 8500
mp 7425 7537 8501
spec 8496 51 8497
mp 7416 8502 8503
subst 7311 7241 573 7407 8504
mp 7285 7378 8505
= 7236 968
imp 8507 89
all 8508
imp 8509 89
imp 7266 7262
spec 2734 573 3218
spec 8511 573 8512
spec 92 573 3218
mp 8510 8513 8514
mp 7277 8506 8515
mp 7251 7269 8516
mp 7240 3218 8517
intro 8518
gen 8519
mp 7199 7235 8520
intro 8521
dne 8522
mp 7167 3218 8523
intro 8524
gen 8525
mp 7163 3218 8526
intro 8527
dne 8528
intro 8529
* 571 0
+ 7233 8531
+ 51 581
= 8532 8533
imp 8534 89
all 8535
imp 8536 89
spec 7158 0 3218
* 293 0
+ 2238 8539
+ 51 298
= 8540 8541
spec 8535 1 3218
= 8532 1
* 203 203
s 203
* 8546 0
+ 8545 8547
* 6 6
s 6
* 8550 0
+ 8549 8551
= 8552 1
* 8546 1
+ 51 8554
* 8550 5
+ 51 8556
* 203 5
+ 51 8558
= 8557 8559
subst 5111 122 203 3218 5217
refl 8555
law 8562
subst 8560 203 122 8561 8563
+ 1 3856
+ 1 8565
+ 51 8566
= 1 8557
= 8557 226
= 8556 1
+ 51 226
* 8571 1
+ 51 2080
* 8573 5
= 8574 1
* 226 1
+ 55 8576
* 2080 5
+ 727 8578
= 8579 1
+ 1 8576
+ 5 8578
= 8582 8
= 8578 1
+ 55 3856
+ 727 349
+ 1 349
= 8586 8587
spec 56 1 3218
refl 8585
law 8590
subst 8588 55 1 8589 8591
spec 3605 1 3606
spec 3604 1 8593
subst 8584 8585 8565 8592 8594
refl 8581
law 8596
subst 8583 8576 8565 8595 8597
+ 1 8578
= 8579 8599
refl 8577
law 8601
subst 8600 55 1 8589 8602
subst 8580 8581 8566 8598 8603
* 8573 1
+ 55 3602
= 8605 8606
spec 3605 226 3606
spec 8607 1 8608
subst 8575 8577 8566 8604 8609
= 8556 64
= 8550 1
+ 226 51
+ 2080 51
= 8614 1
+ 51 4865
+ 51 2742
= 8617 226
spec 15 1 3218
spec 14 51 8619
refl 8616
law 8621
subst 8618 4865 226 8620 8622
spec 4728 1 4729
spec 4727 51 8624
subst 8615 8616 8571 8623 8625
s 226
= 1 8614
+ 226 0
s 8629
+ 2080 0
s 8631
= 8632 203
add0 226
law 8634
refl 8630
law 8636
subst 8633 8629 226 8635 8637
addS 226 0
law 8639
subst 8615 8630 8627 8638 8640
refl 8613
law 8642
subst 8628 8613 8627 8641 8643
= 8550 203
= 6 1
= 1 2742
= 2742 1
s 7099
+ 5 0
s 8650
= 8651 203
add0 1
law 8653
refl 8649
law 8655
subst 8652 7099 1 8654 8656
addS 1 0
law 8658
subst 8648 8649 203 8657 8659
refl 4865
law 8661
subst 8647 4865 203 8660 8662
subst 8646 4865 226 8620 8663
refl 8546
law 8665
subst 8645 203 226 8664 8666
subst 8612 8627 8613 8644 8667
subst 8612 8613 8571 8626 8668
refl 8554
law 8670
subst 8611 8546 8571 8669 8671
subst 8570 8572 8566 8610 8672
subst 8569 8554 8566 8673 8563
subst 8568 8555 8567 8674 8563
+ 8567 0
add0 8567
law 8677
+ 8567 8547
+ 5 349
+ 5 8680
+ 51 8681
+ 8682 8551
+ 8682 1
= 8683 8684
= 8551 1
* 8571 0
mul0 8571
law 8688
* 1 0
= 8551 8690
refl 8547
law 8692
subst 8691 8546 8571 8669 8693
subst 8686 8687 0 8689 8694
refl 8679
law 8696
subst 8685 8547 0 8695 8697
+ 1 8551
= 8552 8699
= 8549 1
* 226 226
* 2080 2080
= 8703 1
+ 226 8565
spec 4727 8565 8624
* 1 226
+ 5338 8707
* 51 2080
* 5 2080
+ 8709 8710
= 8711 1
+ 226 8707
+ 2080 8710
= 8714 4725
= 8710 1
+ 52 3856
+ 2686 349
= 8718 8587
spec 53 1 3218
refl 8717
law 8721
subst 8719 52 1 8720 8722
* 5 226
+ 2686 59
= 8724 8725
spec 74 1 3218
spec 73 51 8727
spec 8726 1 8728
subst 8716 8717 8565 8723 8729
refl 8713
law 8731
subst 8715 8707 8565 8730 8732
+ 1 8710
= 8711 8734
= 8709 1
+ 5322 727
= 8737 1
+ 51 55
+ 51 727
= 8740 226
refl 8739
law 8742
subst 8741 55 1 8589 8743
+ 1 727
= 8737 8745
refl 5339
law 8747
subst 8746 5322 51 5333 8748
subst 8738 8739 226 8744 8749
spec 5340 1 5346
subst 8736 5339 226 8750 8751
refl 8708
law 8753
subst 8735 5338 226 8752 8754
subst 8712 8713 8705 8733 8755
spec 3604 226 8593
subst 8704 8708 8705 8756 8757
subst 8704 8705 8567 8706 8758
* 226 203
* 2080 6
= 8761 3602
refl 8760
law 8763
subst 8762 203 226 8664 8764
* 1 6
= 8549 8766
refl 8545
law 8768
subst 8767 203 226 8664 8769
subst 8701 8760 8702 8765 8770
subst 8701 8702 8567 8759 8771
refl 8548
law 8773
subst 8700 8545 8567 8772 8774
subst 8553 8679 8676 8698 8775
subst 8553 8676 8567 8678 8776
subst 8553 8567 8555 8675 8777
subst 8553 8555 8541 8564 8778
* 203 0
+ 3856 8780
= 8532 8781
refl 8540
law 8783
subst 8782 122 203 3218 8784
subst 8544 8548 8541 8779 8785
mp 8542 8543 8786
intro 8787
mp 8537 8538 8788
intro 8789
mp 7160 8530 8790
mp 7149 3218 8791
intro 8792
gen 8793
mp 7140 7145 8794
intro 8795
dne 8796
intro 8797
intro 8798
intro 8799
gen 8800
gen 8801
gen 8802
mp 2752 7137 8803
intro 8804
+ 0 2407
= 2657 8806
imp 8807 89
all 8808
imp 8809 89
imp 8810 89
all 8811
imp 8812 89
* 122 0
+ 17 8814
= 8815 2446
imp 8816 89
all 8817
imp 8818 89
spec 8811 0 3218
* 17 0
+ 5 8821
+ 0 70
= 8822 8823
spec 8817 1 3218
= 8815 1
= 158 1
+ 0 158
= 1 8828
= 8828 1
+ 0 7821
spec 3 7821 3218
= 8828 2
= 248 1590
spec 66 17 3218
spec 8834 1 8835
refl 8823
law 8837
subst 8833 70 7821 8836 8838
subst 8830 8831 7821 8832 8839
subst 8829 8823 7821 8840 8838
subst 8827 7821 8823 8841 8836
= 1 158
refl 70
law 8844
subst 8843 70 5 3218 8845
subst 1243 70 8823 8842 8846
add0 5
law 8848
= 8815 25
mul0 17
law 8851
refl 8822
law 8853
subst 8850 8821 0 8852 8854
subst 8826 8650 5 8849 8855
subst 8826 5 8823 8847 8856
mp 8824 8825 8857
intro 8858
mp 8819 8820 8859
intro 8860
mp 8813 3218 8861
intro 8862
gen 8863
mp 1880 3218 8864
intro 8865
dne 8866
intro 8867
gen 8868
gen 8869
mp 2735 8805 8870
intro 8871
= 179 573
imp 8873 89
all 8874
imp 8875 89
imp 8876 2701
all 8877
all 8878
* 817 5
s 8880
= 747 8881
imp 8882 89
all 8883
imp 8884 89
* 1 8881
+ 8886 51
= 17 8887
imp 8888 89
all 8889
imp 8890 89
imp 8891 89
imp 8885 8892
imp 8893 89
imp 8894 89
imp 8879 8895
imp 8896 89
imp 8897 89
imp 759 8898
imp 8899 89
imp 8900 89
all 8901
imp 8902 89
imp 8903 89
all 8904
imp 8905 89
imp 2731 8906
all 8907
imp 863 2701
all 8909
all 8910
imp 8911 883
imp 8912 89
imp 8913 89
imp 759 8914
imp 8915 89
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
all 8920
imp 8921 89
ind 2731
spec 894 51 3218
mp 8922 8923 8924
imp 972 2701
all 8926
all 8927
imp 8928 1578
imp 8929 89
imp 8930 89
imp 759 8931
imp 8932 89
imp 8933 89
all 8934
imp 8935 89
imp 8936 89
all 8937
imp 8938 89
imp 8287 956
imp 8940 89
imp 8941 89
imp 759 8942
imp 8943 89
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
* 122 51
s 8951
+ 8952 1
= 8953 981
imp 8954 89
all 8955
imp 8956 89
+ 986 8951
= 17 8958
imp 8959 89
all 8960
imp 8961 89
imp 8962 89
imp 8957 8963
imp 8964 89
imp 8965 89
imp 8928 8966
imp 8967 89
imp 8968 89
imp 759 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
imp 8950 8977
all 8978
spec 1009 51 3218
spec 8979 1 8980
spec 8978 51 8981
mp 2731 8982 3218
subst 8939 5322 51 5333 8983
intro 8984
gen 8985
mp 8908 8925 8986
mp 2732 8872 8987
intro 8988
imp 1624 1533
all 8990
all 8991
= 572 1123
imp 8993 89
all 8994
imp 8995 89
+ 1128 137
= 17 8997
imp 8998 89
all 8999
imp 9000 89
imp 9001 89
imp 8996 9002
imp 9003 89
imp 9004 89
imp 8992 9005
imp 9006 89
imp 9007 89
imp 759 9008
imp 9009 89
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
all 9014
imp 9015 89
imp 1651 2676
imp 9016 9017
all 9018
all 9019
imp 2680 9020
all 9021
imp 863 1103
all 9023
all 9024
= 572 728
imp 9026 89
all 9027
imp 9028 89
+ 733 137
= 17 9030
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
imp 9029 9035
imp 9036 89
imp 9037 89
imp 9025 9038
imp 9039 89
imp 9040 89
imp 759 9041
imp 9042 89
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
all 9047
imp 9048 89
imp 863 952
all 9050
all 9051
imp 9052 1393
imp 9053 89
imp 9054 89
imp 759 9055
imp 9056 89
imp 9057 89
all 9058
imp 9059 89
imp 9060 89
all 9061
imp 9062 89
imp 9063 2539
imp 9049 9064
all 9065
all 9066
ind 2680
+ 17 2666
+ 122 2668
= 9069 9070
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
all 9075
imp 9076 89
imp 863 1533
all 9078
all 9079
imp 9080 1393
imp 9081 89
imp 9082 89
imp 759 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
all 9089
imp 9090 89
imp 9091 1405
spec 1407 122 3218
spec 9092 5 9093
mp 9049 9094 3218
refl 5
law 9096
subst 2149 5 51 9095 9097
+ 51 2666
= 9099 2669
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
all 9104
imp 9105 89
= 1 5
imp 9025 1393
imp 9108 89
imp 9109 89
imp 759 9110
imp 9111 89
imp 9112 89
all 9113
imp 9114 89
imp 9115 89
all 9116
imp 9117 89
imp 9118 1405
spec 1407 17 3218
spec 9119 1 9120
mp 9063 9121 3218
refl 1
law 9123
subst 9107 1 51 9122 9124
= 9069 2669
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
all 9130
imp 9131 89
spec 2655 137 3218
spec 9132 51 9133
subst 9106 51 1 9125 9134
subst 9077 51 5 9098 9135
intro 9136
intro 9137
gen 9138
gen 9139
mp 9067 9068 9140
imp 2054 1549
imp 9142 89
imp 9143 89
imp 759 9144
imp 9145 89
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
all 9150
imp 9151 89
= 17 7545
imp 9153 89
imp 9152 9154
imp 9155 89
imp 9156 89
all 9157
= 179 2318
imp 9159 89
all 9160
imp 9161 89
imp 9162 784
all 9163
all 9164
s 968
* 9166 5
s 9167
= 675 9168
imp 9169 89
all 9170
imp 9171 89
* 1 9168
+ 9173 122
= 17 9174
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
imp 9172 9179
imp 9180 89
imp 9181 89
imp 9165 9182
imp 9183 89
imp 9184 89
imp 759 9185
imp 9186 89
imp 9187 89
all 9188
imp 9189 89
imp 9190 89
all 9191
imp 9192 89
imp 1799 89
imp 1730 9194
imp 9195 89
imp 9196 89
imp 759 9197
imp 9198 89
imp 9199 89
all 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
= 5 6837
imp 9206 89
imp 9205 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
imp 9193 9212
imp 972 1331
all 9214
all 9215
imp 9216 1578
imp 9217 89
imp 9218 89
imp 759 9219
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
imp 9224 89
all 9225
imp 9226 89
= 5 6683
imp 9228 89
imp 1195 9229
imp 9230 89
imp 9231 89
all 9232
imp 9233 89
imp 9227 9234
all 9235
spec 1600 137 3218
spec 9236 17 9237
spec 9213 5 9238
mp 9016 9239 3218
+ 137 6694
+ 122 6039
= 9241 9242
imp 9243 89
all 9244
imp 9245 89
imp 9246 89
all 9247
imp 9248 89
imp 7548 9194
imp 9250 89
imp 9251 89
imp 759 9252
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
imp 9260 9154
imp 9261 89
imp 9262 89
all 9263
imp 9162 1533
all 9265
all 9266
= 572 9168
imp 9268 89
all 9269
imp 9270 89
+ 9173 137
= 17 9272
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
imp 9271 9277
imp 9278 89
imp 9279 89
imp 9267 9280
imp 9281 89
imp 9282 89
imp 759 9283
imp 9284 89
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
all 9289
imp 9290 89
= 179 3054
imp 9292 89
all 9293
imp 9294 89
imp 9295 784
all 9296
all 9297
s 1620
* 9299 5
s 9300
= 675 9301
imp 9302 89
all 9303
imp 9304 89
* 1 9301
+ 9306 122
= 17 9307
imp 9308 89
all 9309
imp 9310 89
imp 9311 89
imp 9305 9312
imp 9313 89
imp 9314 89
imp 9298 9315
imp 9316 89
imp 9317 89
imp 759 9318
imp 9319 89
imp 9320 89
all 9321
imp 9322 89
imp 9323 89
all 9324
imp 9325 89
imp 7643 9207
imp 9327 89
imp 9328 89
all 9329
imp 9330 89
imp 9326 9331
spec 9236 122 9237
spec 9332 5 9333
mp 9291 9334 3218
+ 374 6043
+ 137 6044
= 9336 9337
imp 9338 89
all 9339
imp 9340 89
imp 9341 89
all 9342
imp 9343 89
* 764 5
+ 17 9345
+ 374 5304
= 9346 9347
imp 9348 89
all 9349
imp 9350 89
imp 9351 89
all 9352
imp 9353 89
subst 5111 122 1374 3218 5217
+ 7729 9345
+ 17 5304
= 9356 9357
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
all 9362
imp 9363 89
refl 17
law 9365
subst 2130 17 7545 3218 9366
+ 700 6043
+ 529 6044
= 9368 9369
imp 9370 89
all 9371
imp 9372 89
imp 9373 89
all 9374
imp 9375 89
+ 122 6043
+ 17 6044
= 9377 9378
imp 9379 89
all 9380
imp 9381 89
imp 9382 89
all 9383
imp 9384 89
+ 137 9345
+ 122 5304
= 9386 9387
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
all 9392
imp 9393 89
+ 902 9345
= 9395 9357
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
all 9400
imp 9401 89
+ 358 5304
= 9356 9403
imp 9404 89
all 9405
imp 9406 89
imp 9407 89
all 9408
imp 9409 89
imp 9402 9410
imp 9394 9411
+ 374 5308
+ 137 3871
= 9413 9414
imp 9415 89
all 9416
imp 9417 89
imp 9418 89
all 9419
imp 9420 89
+ 122 5308
+ 17 3871
= 9422 9423
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
all 9428
imp 9429 89
+ 1908 5308
+ 156 3871
= 9431 9432
imp 9433 89
all 9434
imp 9435 89
imp 9436 89
all 9437
imp 9438 89
imp 9430 9439
imp 9421 9440
all 9441
+ 522 4321
+ 137 4340
= 9443 9444
imp 9445 89
all 9446
imp 9447 89
imp 9448 89
all 9449
imp 9450 89
+ 122 4321
+ 17 4340
= 9452 9453
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
* 522 122
+ 9461 4321
+ 156 4340
= 9462 9463
imp 9464 89
all 9465
imp 9466 89
imp 9467 89
all 9468
imp 9469 89
imp 9460 9470
imp 9451 9471
all 9472
all 9473
+ 374 6979
+ 137 6520
= 9475 9476
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
+ 122 6979
+ 17 6520
= 9484 9485
imp 9486 89
all 9487
imp 9488 89
imp 9489 89
all 9490
imp 9491 89
+ 1908 6979
+ 156 6520
= 9493 9494
imp 9495 89
all 9496
imp 9497 89
imp 9498 89
all 9499
imp 9500 89
imp 9492 9501
imp 9483 9502
all 9503
all 9504
all 9505
spec 2645 529 3218
spec 9506 5 9507
spec 9474 1 9508
spec 9442 522 9509
spec 9412 374 9510
= 572 1733
imp 9512 89
all 9513
imp 9514 89
+ 1738 137
= 17 9516
imp 9517 89
all 9518
imp 9519 89
imp 9520 89
imp 9515 9521
imp 9522 89
imp 9523 89
imp 1730 9524
imp 9525 89
imp 9526 89
imp 759 9527
imp 9528 89
imp 9529 89
all 9530
imp 9531 89
imp 9532 89
all 9533
imp 9534 89
imp 7590 1181
all 9536
all 9537
= 2055 7594
imp 9539 89
all 9540
imp 9541 89
+ 7599 374
= 17 9543
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
imp 9542 9548
imp 9549 89
imp 9550 89
imp 9538 9551
imp 9552 89
imp 9553 89
imp 759 9554
imp 9555 89
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
= 9386 9357
imp 9563 89
all 9564
imp 9565 89
imp 9566 89
all 9567
imp 9568 89
imp 7643 9569
imp 9562 9570
imp 7649 1048
all 9572
all 9573
imp 9574 7667
imp 9575 89
imp 9576 89
imp 759 9577
imp 9578 89
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
all 9583
imp 9584 89
imp 7702 9430
imp 9585 9586
all 9587
spec 9588 5 3218
spec 9571 1 9589
mp 9535 9590 3218
mp 9260 9591 3218
mp 9385 9511 9592
mp 9376 9593 3218
subst 9364 7545 17 9367 9594
subst 9354 1374 122 9355 9595
intro 9596
mp 9153 3218 3218
intro 9598
intro 9599
mp 9261 3218 9600
intro 9601
dne 9602
mp 9153 9597 9603
intro 9604
mp 9260 3218 3218
intro 9606
intro 9607
mp 9261 3218 9608
intro 9609
dne 9610
mp 9260 9605 9611
intro 9612
mp 9262 9613 3218
mp 9344 3218 9614
intro 9615
gen 9616
mp 9264 9335 9617
intro 9618
dne 9619
intro 9620
mp 9155 3218 9600
intro 9622
dne 9623
mp 9153 9621 9624
intro 9625
mp 9152 3218 3218
intro 9627
intro 9628
mp 9155 3218 9629
intro 9630
dne 9631
mp 9152 9626 9632
intro 9633
mp 9156 9634 3218
mp 9249 3218 9635
intro 9636
gen 9637
mp 9158 9240 9638
intro 9639
dne 9640
intro 9641
intro 9642
gen 9643
gen 9644
intro 9645
gen 9646
mp 9022 9141 9647
intro 9648
gen 9649
gen 9650
gen 9651
mp 2685 8989 9652
intro 9653
+ 5 70
= 8822 9655
imp 9656 89
all 9657
imp 9658 89
spec 2652 0 3218
* 5 0
+ 1 9661
= 9662 9662
spec 9657 0 3218
refl 9662
law 9665
mp 9663 9664 9666
intro 9667
mp 9659 9660 9668
intro 9669
gen 9670
gen 9671
mp 2656 9654 9672
intro 9673
+ 1230 2520
= 9675 2632
imp 9676 89
all 9677
imp 9678 89
imp 9679 89
all 9680
imp 9681 89
+ 1230 2522
= 2631 9683
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
all 9688
imp 9689 89
+ 2565 2666
* 374 137
+ 9692 2668
= 9691 9693
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
all 9698
imp 9699 89
+ 9692 2666
= 9701 2669
imp 9702 89
all 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
= 9691 2669
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
imp 9708 9715
imp 9700 9716
* 529 374
+ 9718 6694
= 9719 9242
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
+ 122 6694
+ 17 6039
= 9727 9728
imp 9729 89
all 9730
imp 9731 89
imp 9732 89
all 9733
imp 9734 89
= 9719 9728
imp 9736 89
all 9737
imp 9738 89
imp 9739 89
all 9740
imp 9741 89
imp 9735 9742
imp 9726 9743
all 9744
+ 137 6043
+ 122 6044
= 9746 9747
imp 9748 89
all 9749
imp 9750 89
imp 9751 89
all 9752
imp 9753 89
= 9746 9378
imp 9755 89
all 9756
imp 9757 89
imp 9758 89
all 9759
imp 9760 89
imp 9385 9761
imp 9754 9762
all 9763
all 9764
spec 2487 137 3218
spec 9765 158 9766
spec 9745 69 9767
spec 9717 70 9768
+ 522 2666
+ 374 2668
= 9770 9771
imp 9772 89
all 9773
imp 9774 89
imp 9775 89
all 9776
imp 9777 89
+ 1775 2666
+ 4965 2668
= 9779 9780
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
all 9785
imp 9786 89
imp 9778 9787
+ 529 6694
= 9789 9242
imp 9790 89
all 9791
imp 9792 89
imp 9793 89
all 9794
imp 9795 89
* 529 17
+ 9797 6694
+ 358 6039
= 9798 9799
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
imp 9796 9806
all 9807
+ 156 6043
+ 358 6044
= 9809 9810
imp 9811 89
all 9812
imp 9813 89
imp 9814 89
all 9815
imp 9816 89
imp 9754 9817
all 9818
all 9819
spec 2613 137 3218
spec 9820 122 9821
spec 9808 17 9822
spec 9788 5 9823
mp 2530 9824 3218
mp 9690 9769 9825
+ 137 2666
= 9827 9070
imp 9828 89
all 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
+ 2615 2666
+ 2617 2668
= 9835 9836
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
all 9841
imp 9842 89
imp 9834 9843
+ 374 6694
= 9845 9242
imp 9846 89
all 9847
imp 9848 89
imp 9849 89
all 9850
imp 9851 89
* 17 374
+ 9853 6694
+ 2617 6039
= 9854 9855
imp 9856 89
all 9857
imp 9858 89
imp 9859 89
all 9860
imp 9861 89
imp 9852 9862
all 9863
+ 2615 6043
+ 2617 6044
= 9865 9866
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
all 9871
imp 9872 89
imp 9754 9873
all 9874
all 9875
spec 2629 137 3218
spec 9876 5 9877
spec 9864 1 9878
spec 9844 17 9879
mp 2539 9880 3218
mp 9682 9826 9881
intro 9882
intro 9883
gen 9884
gen 9885
gen 9886
gen 9887
gen 9888
mp 2646 9674 9889
intro 9890
+ 976 2520
* 122 137
+ 9893 2522
= 9892 9894
imp 9895 89
all 9896
imp 9897 89
imp 9898 89
all 9899
imp 9900 89
* 137 522
+ 9902 2666
* 137 374
+ 9904 2668
= 9903 9905
imp 9906 89
all 9907
imp 9908 89
imp 9909 89
all 9910
imp 9911 89
* 522 358
+ 976 9913
= 9914 9894
imp 9915 89
all 9916
imp 9917 89
spec 9910 69 3218
* 374 69
+ 2615 9920
* 374 70
+ 2617 9922
= 9921 9923
spec 9916 70 3218
= 9914 1
* 17 2457
+ 374 1775
* 122 9928
= 9929 1
* 17 2459
+ 137 2520
* 122 9932
= 9933 1
* 1 9853
+ 9935 2617
* 522 158
+ 9893 9937
= 1 9938
= 9938 1
+ 2617 9935
+ 9893 1
+ 1 9893
= 9942 9943
spec 15 2617 3218
spec 9944 9935 9945
= 9938 9942
= 9937 1
* 374 7821
* 522 1652
= 9950 1
* 1 4965
* 5 9461
= 9953 59
= 2522 6837
spec 66 374 3218
spec 9955 17 9956
refl 9952
law 9958
subst 9954 4965 9853 9957 9959
* 7545 17
* 1374 1
* 5 2522
= 9962 9963
spec 86 1 3218
spec 85 374 9965
spec 9964 17 9966
* 2458 17
* 2520 122
= 9969 1590
spec 9955 1 9956
refl 9968
law 9972
subst 9970 2458 7545 9971 9973
= 1 9969
* 2520 1
* 522 59
= 9976 9977
spec 6675 1 6676
spec 9978 17 9979
subst 9975 9968 9949 9980 9973
subst 9951 9968 9961 9974 9981
subst 9951 9961 9952 9967 9982
subst 9951 9952 9935 9960 9983
= 9937 2522
refl 9922
law 9986
subst 9985 70 7821 8836 9987
subst 9948 9949 9935 9984 9988
refl 9923
law 9990
subst 9947 9922 9935 9989 9991
subst 9940 9941 9936 9946 9992
subst 9939 9923 9936 9993 9991
+ 7545 122
* 17 9995
+ 1374 137
* 122 9997
= 9998 1
* 17 7545
+ 10000 2617
* 122 1374
+ 10002 9893
= 10003 9943
= 10002 1
* 7821 374
* 1652 1
* 5 248
= 10007 10008
spec 85 17 9965
spec 10009 374 10010
* 70 374
* 158 522
= 10013 6837
refl 10012
law 10015
subst 10014 70 7821 8836 10016
= 1 10013
* 158 1
* 122 59
= 10019 10020
* 1236 1
* 137 59
= 10022 10023
all 10024
spec 86 17 3218
spec 10025 1 10026
spec 10021 374 10027
subst 10018 10012 10000 10028 10016
subst 10005 10012 10006 10017 10029
subst 10005 10006 9935 10011 10030
refl 10001
law 10032
subst 10004 10000 9935 10031 10033
+ 1374 1
* 122 10035
+ 10002 248
= 10036 10037
* 137 8
+ 1236 2407
= 10039 10040
all 10041
spec 74 17 3218
spec 10042 7545 10043
spec 10038 122 10044
subst 9999 10001 9936 10034 10045
= 9933 248
= 9932 1
+ 122 7545
spec 3908 7545 3909
= 9932 138
refl 2459
law 10052
subst 10051 2458 7545 9971 10053
subst 10048 10049 9995 10050 10054
refl 9931
law 10056
subst 10047 2459 9995 10055 10057
subst 9934 9996 9936 10046 10058
subst 9934 9936 9923 9994 10059
= 9929 248
refl 9927
law 10062
subst 10061 2457 2459 3218 10063
subst 9930 9931 9923 10060 10064
* 5 9853
+ 10066 2615
= 1 9929
+ 864 137
* 17 10069
* 17 522
+ 10071 374
* 122 10072
= 10073 1
* 17 864
+ 10075 2615
* 122 10071
+ 10077 976
+ 1 976
= 10078 10079
= 10077 1
* 5 17
* 10082 374
* 2617 1
* 17 248
= 10084 10085
all 10021
spec 86 5 3218
spec 10087 17 10088
spec 10086 374 10089
* 69 374
* 358 522
= 10092 6837
spec 8834 5 8835
refl 10091
law 10095
subst 10093 69 10082 10094 10096
= 1 10092
* 358 1
* 122 70
= 10099 10100
spec 10025 5 10026
spec 10101 374 10102
subst 10098 10091 10075 10103 10096
subst 10081 10091 10083 10097 10104
subst 10081 10083 10066 10090 10105
refl 10076
law 10107
subst 10080 10075 10066 10106 10108
+ 10071 1
* 122 10110
+ 10077 248
= 10111 10112
spec 10042 864 10043
spec 10113 137 10114
subst 10074 10076 10067 10109 10115
= 9928 1
+ 137 864
+ 1 374
= 2377 10119
spec 15 137 3218
spec 10120 864 10121
= 9928 2377
spec 9955 5 9956
refl 2457
law 10125
subst 10123 2092 864 10124 10126
subst 10117 10118 10069 10122 10127
subst 10061 2457 10069 10128 10063
subst 9930 10070 10067 10116 10129
subst 10068 9927 10067 10130 10063
+ 2615 10066
+ 976 1
= 10133 10079
spec 15 2615 3218
spec 10134 10066 10135
= 9914 10133
= 9913 1
* 374 10082
* 522 2617
= 10140 1
* 5 4965
* 17 9461
= 10143 70
refl 10142
law 10145
subst 10144 4965 9853 9957 10146
* 864 17
* 10071 1
* 17 2522
= 10149 10150
spec 10087 374 10088
spec 10151 17 10152
* 2092 17
* 1775 122
= 10155 1590
refl 10154
law 10157
subst 10156 2092 864 10124 10158
= 1 10155
* 1775 1
* 522 70
= 10161 10162
spec 6675 5 6676
spec 10163 17 10164
subst 10160 10154 10139 10165 10158
subst 10141 10154 10148 10159 10166
subst 10141 10148 10142 10153 10167
subst 10141 10142 10066 10147 10168
= 9913 2522
refl 9920
law 10171
subst 10170 69 10082 10094 10172
subst 10138 10139 10066 10169 10173
refl 9921
law 10175
subst 10137 9920 10066 10174 10176
subst 9926 10132 10067 10136 10177
subst 9926 10067 9927 10131 10178
subst 9926 9927 9923 10065 10179
mp 9924 9925 10180
intro 10181
mp 9918 9919 10182
intro 10183
mp 9912 3218 10184
intro 10185
gen 10186
mp 2462 3218 10187
intro 10188
dne 10189
mp 9901 3218 10190
intro 10191
gen 10192
mp 2465 3218 10193
intro 10194
dne 10195
intro 10196
gen 10197
gen 10198
gen 10199
gen 10200
mp 2630 9891 10201
intro 10202
+ 1908 9913
= 10204 9683
imp 10205 89
all 10206
imp 10207 89
spec 9698 69 3218
+ 156 9920
+ 358 9922
= 10210 10211
spec 10206 70 3218
= 10204 1
* 2457 17
* 9928 122
= 10216 1
* 2459 17
* 9932 122
= 10219 1
+ 1230 9937
= 1 10221
= 10221 1
+ 1 9937
= 10221 10224
* 1 137
= 2407 10226
spec 66 122 3218
spec 10227 17 10228
refl 10211
law 10230
subst 10225 358 2617 10229 10231
subst 10223 9923 9941 9992 10232
subst 10223 9941 9936 9946 10233
subst 10222 10211 9936 10234 10231
* 9995 17
* 9997 122
= 10237 1
+ 9961 358
* 1374 122
+ 10240 1230
= 10241 1
+ 9935 358
* 122 522
* 5 10244
+ 10245 1230
+ 10245 1
= 10246 10247
refl 10243
law 10249
subst 10248 358 2617 10229 10250
+ 1 1230
= 10241 10252
= 10240 1
subst 10254 9952 9935 9960 9967
refl 10239
law 10256
subst 10253 9961 9935 10255 10257
subst 10242 10243 9936 10251 10258
* 9997 1
+ 9962 2407
= 10260 10261
* 17 529
+ 10263 5
* 10264 1
* 10263 1
+ 10266 59
= 10265 10267
all 10268
spec 80 7545 3218
spec 10269 122 10270
spec 10262 17 10271
subst 10238 10239 9936 10259 10272
= 10219 1590
refl 10218
law 10275
subst 10274 2459 9995 10055 10276
subst 10220 10236 9936 10273 10277
subst 10220 9936 10211 10235 10278
= 10216 1590
refl 10215
law 10281
subst 10280 2457 2459 3218 10282
subst 10217 10218 10211 10279 10283
= 1 10216
* 10069 17
* 10072 122
= 10287 1
+ 10148 156
* 10071 122
+ 10290 1908
= 10291 1
+ 10066 156
* 17 10244
+ 10294 1908
+ 10294 1
= 10295 10296
= 2458 7545
spec 66 137 3218
spec 10298 17 10299
refl 10293
law 10301
subst 10297 156 2615 10300 10302
+ 1 1908
= 10291 10304
= 10290 1
subst 10306 10142 10066 10147 10153
refl 10289
law 10308
subst 10305 10148 10066 10307 10309
subst 10292 10293 10067 10303 10310
* 10072 1
+ 10149 2458
= 10312 10313
* 122 529
+ 10315 5
* 10316 1
* 10315 1
+ 10318 59
= 10317 10319
all 10320
spec 80 864 3218
spec 10321 137 10322
spec 10314 17 10323
subst 10288 10289 10067 10311 10324
subst 10280 2457 10069 10128 10282
subst 10217 10286 10067 10325 10326
subst 10285 10215 10067 10327 10282
+ 1 9913
= 10204 10329
refl 10210
law 10331
subst 10330 156 2615 10300 10332
subst 10214 9921 10132 10177 10333
subst 10214 10132 10067 10136 10334
subst 10214 10067 10215 10328 10335
subst 10214 10215 10211 10284 10336
mp 10212 10213 10337
intro 10338
mp 10208 10209 10339
intro 10340
mp 9700 3218 10341
intro 10342
gen 10343
mp 2462 3218 10344
intro 10345
dne 10346
mp 9690 3218 10347
intro 10348
gen 10349
mp 2465 3218 10350
intro 10351
dne 10352
intro 10353
gen 10354
gen 10355
gen 10356
gen 10357
mp 2614 10203 10358
intro 10359
* 700 968
= 179 10361
imp 10362 89
all 10363
imp 10364 89
imp 10365 1533
all 10366
all 10367
* 522 571
s 10369
* 10370 5
s 10371
= 675 10372
imp 10373 89
all 10374
imp 10375 89
* 1 10372
+ 10377 122
= 17 10378
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
imp 10376 10383
imp 10384 89
imp 10385 89
imp 10368 10386
imp 10387 89
imp 10388 89
imp 759 10389
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
all 10395
imp 10396 89
imp 1589 10397
all 10398
imp 2595 10399
all 10400
* 529 0
= 179 10402
imp 10403 89
all 10404
imp 10405 89
imp 10406 1103
all 10407
all 10408
* 374 0
s 10410
* 10411 5
s 10412
= 675 10413
imp 10414 89
all 10415
imp 10416 89
* 1 10413
+ 10418 122
= 17 10419
imp 10420 89
all 10421
imp 10422 89
imp 10423 89
imp 10417 10424
imp 10425 89
imp 10426 89
imp 10409 10427
imp 10428 89
imp 10429 89
imp 759 10430
imp 10431 89
imp 10432 89
all 10433
imp 10434 89
imp 10435 89
all 10436
imp 10437 89
imp 1404 10438
all 10439
ind 2595
* 700 0
= 179 10442
imp 10443 89
all 10444
imp 10445 89
imp 10446 1533
all 10447
all 10448
* 522 0
s 10450
* 10451 5
s 10452
= 675 10453
imp 10454 89
all 10455
imp 10456 89
* 1 10453
+ 10458 122
= 17 10459
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
imp 10457 10464
imp 10465 89
imp 10466 89
imp 10449 10467
imp 10468 89
imp 10469 89
imp 759 10470
imp 10471 89
imp 10472 89
all 10473
imp 10474 89
imp 10475 89
all 10476
imp 10477 89
imp 9063 1405
spec 1407 5 3218
spec 10479 1 10480
mp 1404 10481 3218
subst 9107 1 51 10482 9124
imp 521 1533
all 10484
all 10485
imp 10486 2720
imp 10487 89
imp 10488 89
imp 759 10489
imp 10490 89
imp 10491 89
all 10492
imp 10493 89
imp 10494 89
all 10495
imp 10496 89
= 1 8814
refl 8821
law 10499
subst 10498 8821 0 8852 10500
spec 894 122 3218
subst 10497 0 8821 10501 10502
subst 10478 51 1 10483 10503
intro 10504
gen 10505
mp 10440 10441 10506
= 5 10226
imp 10508 89
imp 1560 10509
imp 10510 89
imp 10511 89
all 10512
imp 10513 89
imp 1651 10514
imp 972 1533
all 10516
all 10517
imp 10518 1578
imp 10519 89
imp 10520 89
imp 759 10521
imp 10522 89
imp 10523 89
all 10524
imp 10525 89
imp 10526 89
all 10527
imp 10528 89
= 5 7545
imp 10530 89
imp 814 10531
imp 10532 89
imp 10533 89
all 10534
imp 10535 89
imp 10529 10536
all 10537
spec 1600 17 3218
spec 10538 5 10539
spec 10515 1 10540
mp 1589 10541 3218
* 902 1620
= 179 10543
imp 10544 89
all 10545
imp 10546 89
imp 10547 784
all 10548
all 10549
* 529 573
s 10551
* 10552 5
s 10553
= 572 10554
imp 10555 89
all 10556
imp 10557 89
* 1 10554
+ 10559 137
= 17 10560
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
imp 10558 10565
imp 10566 89
imp 10567 89
imp 10550 10568
imp 10569 89
imp 10570 89
imp 759 10571
imp 10572 89
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
* 764 2318
= 179 10580
imp 10581 89
all 10582
imp 10583 89
imp 10584 1331
all 10585
all 10586
s 10361
* 10588 5
s 10589
= 675 10590
imp 10591 89
all 10592
imp 10593 89
* 1 10590
+ 10595 122
= 17 10596
imp 10597 89
all 10598
imp 10599 89
imp 10600 89
imp 10594 10601
imp 10602 89
imp 10603 89
imp 10587 10604
imp 10605 89
imp 10606 89
imp 759 10607
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
subst 2149 5 1590 3218 9097
* 137 529
s 10617
+ 10618 1
= 10619 2706
imp 10620 89
all 10621
imp 10622 89
+ 2711 10617
= 17 10624
imp 10625 89
all 10626
imp 10627 89
imp 10628 89
imp 10623 10629
imp 10630 89
imp 10631 89
imp 7728 10632
imp 10633 89
imp 10634 89
imp 759 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
+ 156 137
* 137 178
+ 1908 374
= 10646 1
+ 2615 137
* 374 293
= 1 10649
= 10649 1
* 137 1759
* 374 2374
= 10653 1
+ 137 2615
spec 10120 2615 10121
* 137 51
+ 10657 156
* 374 51
+ 10659 1908
= 10660 1
+ 137 156
+ 374 1908
= 10663 2377
refl 10662
law 10665
subst 10664 156 2615 10300 10666
= 10660 10304
spec 53 137 3218
refl 10658
law 10670
subst 10668 10657 137 10669 10671
subst 10661 10662 10655 10667 10672
* 374 226
+ 10659 2458
= 10674 10675
* 522 8
+ 2520 2522
= 10677 10678
all 10679
spec 74 137 3218
spec 10680 51 10681
spec 10676 17 10682
subst 10654 10658 10655 10673 10683
subst 10654 10655 10648 10656 10684
= 10649 2458
= 293 1
+ 17 0
s 10688
= 3914 203
add0 17
law 10691
refl 10689
law 10693
subst 10690 10688 17 10692 10694
addS 17 0
law 10696
subst 4694 10689 178 10695 10697
subst 5062 2284 178 10698 5064
subst 10687 2284 1759 4709 10699
refl 10645
law 10701
subst 10686 178 1759 10700 10702
subst 10651 10652 10648 10685 10703
subst 10650 10645 10648 10704 10702
= 10646 10119
refl 10644
law 10707
subst 10706 156 2615 10300 10708
subst 10647 10648 10645 10705 10709
* 764 700
+ 10711 764
= 179 10712
imp 10713 89
all 10714
imp 10715 89
imp 10716 1331
all 10717
all 10718
s 1230
+ 10720 1
+ 2557 700
s 10722
* 10723 5
s 10724
= 10721 10725
imp 10726 89
all 10727
imp 10728 89
* 1 10725
+ 10730 1230
= 17 10731
imp 10732 89
all 10733
imp 10734 89
imp 10735 89
imp 10729 10736
imp 10737 89
imp 10738 89
imp 10719 10739
imp 10740 89
imp 10741 89
imp 759 10742
imp 10743 89
imp 10744 89
all 10745
imp 10746 89
imp 10747 89
all 10748
imp 10749 89
imp 7643 10750
* 1315 902
+ 10752 522
= 179 10753
imp 10754 89
all 10755
imp 10756 89
imp 10757 1181
all 10758
all 10759
* 902 529
+ 10761 137
s 10762
* 10763 5
s 10764
= 1910 10765
imp 10766 89
all 10767
imp 10768 89
* 1 10765
+ 10770 1908
= 17 10771
imp 10772 89
all 10773
imp 10774 89
imp 10775 89
imp 10769 10776
imp 10777 89
imp 10778 89
imp 10760 10779
imp 10780 89
imp 10781 89
imp 759 10782
imp 10783 89
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
imp 7985 10790
all 10791
= 179 10761
imp 10793 89
all 10794
imp 10795 89
imp 10796 784
all 10797
all 10798
s 9718
* 10800 5
s 10801
= 675 10802
imp 10803 89
all 10804
imp 10805 89
* 1 10802
+ 10807 122
= 17 10808
imp 10809 89
all 10810
imp 10811 89
imp 10812 89
imp 10806 10813
imp 10814 89
imp 10815 89
imp 10799 10816
imp 10817 89
imp 10818 89
imp 759 10819
imp 10820 89
imp 10821 89
all 10822
imp 10823 89
imp 10824 89
all 10825
imp 10826 89
= 179 10711
imp 10828 89
all 10829
imp 10830 89
imp 10831 1331
all 10832
all 10833
s 2557
* 10835 5
s 10836
= 675 10837
imp 10838 89
all 10839
imp 10840 89
* 1 10837
+ 10842 122
= 17 10843
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
imp 10841 10848
imp 10849 89
imp 10850 89
imp 10834 10851
imp 10852 89
imp 10853 89
imp 759 10854
imp 10855 89
imp 10856 89
all 10857
imp 10858 89
imp 10859 89
all 10860
imp 10861 89
imp 693 1048
all 10863
all 10864
imp 10865 956
imp 10866 89
imp 10867 89
imp 759 10868
imp 10869 89
imp 10870 89
all 10871
imp 10872 89
imp 10873 89
all 10874
imp 10875 89
* 1165 764
+ 10877 522
= 179 10878
imp 10879 89
all 10880
imp 10881 89
imp 10882 1048
all 10883
all 10884
+ 10711 137
s 10886
* 10887 5
s 10888
= 1910 10889
imp 10890 89
all 10891
imp 10892 89
* 1 10889
+ 10894 1908
= 17 10895
imp 10896 89
all 10897
imp 10898 89
imp 10899 89
imp 10893 10900
imp 10901 89
imp 10902 89
imp 10885 10903
imp 10904 89
imp 10905 89
imp 759 10906
imp 10907 89
imp 10908 89
all 10909
imp 10910 89
imp 10911 89
all 10912
imp 10913 89
imp 10876 10914
all 10915
all 10916
imp 10862 10917
imp 693 1474
all 10919
all 10920
imp 10921 956
imp 10922 89
imp 10923 89
imp 759 10924
imp 10925 89
imp 10926 89
all 10927
imp 10928 89
imp 10929 89
all 10930
imp 10931 89
imp 1904 1474
all 10933
all 10934
imp 10935 1928
imp 10936 89
imp 10937 89
imp 759 10938
imp 10939 89
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
all 10944
imp 10945 89
imp 10932 10946
all 10947
all 10948
imp 7985 10949
all 10950
spec 1945 374 3218
spec 10951 156 10952
spec 10918 1 10953
imp 1560 10862
spec 10955 1 3218
mp 1117 10956 3218
mp 10827 10954 10957
spec 10792 137 10958
spec 10751 122 10959
mp 7586 10960 3218
subst 10643 10644 10645 10710 10961
subst 10615 1590 5 10616 10962
intro 10963
mp 1591 3218 3218
intro 10965
intro 10966
mp 1593 3218 10967
intro 10968
dne 10969
mp 1591 10964 10970
intro 10971
mp 1117 3218 3218
intro 10973
intro 10974
mp 1593 3218 10975
intro 10976
dne 10977
mp 1117 10972 10978
intro 10979
mp 1594 10980 3218
mp 10579 3218 10981
intro 10982
gen 10983
mp 1596 10542 10984
intro 10985
dne 10986
intro 10987
gen 10988
intro 10989
gen 10990
mp 10401 10507 10991
intro 10992
gen 10993
gen 10994
gen 10995
mp 2600 10360 10996
intro 10997
+ 1118 2520
= 10999 2542
imp 11000 89
all 11001
imp 11002 89
imp 11003 89
all 11004
imp 11005 89
+ 1118 2522
= 2541 11007
imp 11008 89
all 11009
imp 11010 89
imp 11011 89
all 11012
imp 11013 89
+ 1911 2666
+ 374 137
+ 11016 2668
= 11015 11017
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
all 11022
imp 11023 89
+ 11016 2666
= 11025 2669
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
= 11015 2669
imp 11033 89
all 11034
imp 11035 89
imp 11036 89
all 11037
imp 11038 89
imp 11032 11039
imp 11024 11040
+ 529 374
+ 11042 6694
= 11043 9242
imp 11044 89
all 11045
imp 11046 89
imp 11047 89
all 11048
imp 11049 89
= 11043 9728
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
all 11055
imp 11056 89
imp 9735 11057
imp 11050 11058
all 11059
spec 9765 145 9766
spec 11060 18 11061
spec 11041 25 11062
+ 522 17
+ 11064 2666
+ 374 17
+ 11066 2668
= 11065 11067
imp 11068 89
all 11069
imp 11070 89
imp 11071 89
all 11072
imp 11073 89
imp 9778 11074
+ 529 17
+ 11076 6694
+ 2490 6039
= 11077 11078
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
all 11083
imp 11084 89
imp 9796 11085
all 11086
+ 143 6043
+ 2490 6044
= 11088 11089
imp 11090 89
all 11091
imp 11092 89
imp 11093 89
all 11094
imp 11095 89
imp 9754 11096
all 11097
all 11098
spec 2502 137 3218
spec 11099 122 11100
spec 11087 17 11101
spec 11075 5 11102
mp 2530 11103 3218
mp 11014 11063 11104
+ 2504 2666
+ 2506 2668
= 11106 11107
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
all 11112
imp 11113 89
imp 9834 11114
+ 17 374
+ 11116 6694
+ 2506 6039
= 11117 11118
imp 11119 89
all 11120
imp 11121 89
imp 11122 89
all 11123
imp 11124 89
imp 9852 11125
all 11126
+ 2504 6043
+ 2506 6044
= 11128 11129
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
imp 9754 11136
all 11137
all 11138
spec 2518 137 3218
spec 11139 5 11140
spec 11127 1 11141
spec 11115 17 11142
mp 2539 11143 3218
mp 11006 11105 11144
intro 11145
intro 11146
gen 11147
gen 11148
gen 11149
gen 11150
gen 11151
mp 2556 10998 11152
intro 11153
+ 122 374
+ 11155 2520
+ 122 137
+ 11157 2522
= 11156 11158
imp 11159 89
all 11160
imp 11161 89
imp 11162 89
all 11163
imp 11164 89
+ 137 522
+ 11166 2666
+ 137 374
+ 11168 2668
= 11167 11169
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
+ 11155 1775
= 11177 11158
imp 11178 89
all 11179
imp 11180 89
spec 11174 5 3218
spec 11179 1 3218
= 11177 1
+ 17 2457
+ 122 9928
= 11186 1
+ 17 2459
+ 122 9932
= 11189 1
+ 7545 2506
+ 11157 2520
= 1 11192
= 11192 1
+ 2506 7545
+ 11157 1374
= 11196 1
+ 17 9995
+ 122 10035
+ 1374 123
= 11199 11200
spec 4801 7545 4802
spec 11201 122 11202
+ 17 10049
+ 137 1374
+ 122 11205
= 11206 123
refl 11204
law 11208
subst 11207 10049 9995 10050 11209
+ 11157 1
+ 122 138
= 11211 11212
spec 4859 122 4860
spec 11213 7545 11214
subst 11197 11204 11198 11210 11215
subst 11197 11198 11191 11203 11216
= 11192 11211
refl 2507
law 11219
subst 11218 2458 7545 9971 11220
subst 11194 11195 11191 11217 11221
subst 11193 2507 11191 11222 11220
= 11189 123
refl 11188
law 11225
subst 11224 2459 9995 10055 11226
subst 11190 11198 11191 11203 11227
subst 11190 11191 2507 11223 11228
= 11186 123
refl 11185
law 11231
subst 11230 2457 2459 3218 11232
subst 11187 11188 2507 11229 11233
+ 864 2504
= 1 11186
+ 17 10069
+ 122 10110
+ 10071 123
= 11238 11239
spec 4801 864 4802
spec 11240 137 11241
subst 11230 2457 10069 10128 11232
subst 11187 11237 11235 11242 11243
subst 11236 11185 11235 11244 11232
+ 2504 864
+ 11155 10071
= 11247 1
+ 17 10118
+ 374 10071
+ 122 11250
= 11251 123
refl 11249
law 11253
subst 11252 10118 10069 10122 11254
+ 11155 1
+ 122 2377
= 11256 11257
spec 4859 137 4860
spec 11258 864 11259
subst 11248 11249 11237 11255 11260
subst 11248 11237 11235 11242 11261
= 11177 11256
refl 2505
law 11264
subst 11263 2092 864 10124 11265
subst 11184 11246 11235 11262 11266
subst 11184 11235 11185 11245 11267
subst 11184 11185 2507 11234 11268
mp 2508 11183 11269
intro 11270
mp 11181 11182 11271
intro 11272
mp 11176 3218 11273
intro 11274
gen 11275
mp 2462 3218 11276
intro 11277
dne 11278
mp 11165 3218 11279
intro 11280
gen 11281
mp 2465 3218 11282
intro 11283
dne 11284
intro 11285
gen 11286
gen 11287
gen 11288
gen 11289
mp 2519 11154 11290
intro 11291
+ 2540 1775
= 11293 11007
imp 11294 89
all 11295
imp 11296 89
spec 11022 5 3218
spec 11295 1 3218
= 11293 1
+ 2457 17
+ 9928 122
= 11302 1
+ 2459 17
+ 9932 122
= 11305 1
= 1 10999
= 10999 1
+ 1 2520
= 10999 11309
spec 3908 17 3909
refl 2491
law 11312
subst 11310 2490 2506 11311 11313
subst 11308 2507 11195 11221 11314
subst 11308 11195 11191 11217 11315
subst 11307 2491 11191 11316 11313
+ 9995 17
+ 9997 122
= 11319 1
+ 7545 2490
+ 1374 1118
= 11322 10035
refl 11321
law 11324
subst 11323 2490 2506 11311 11325
+ 9997 1
+ 1374 138
= 11327 11328
+ 10264 1
+ 10263 8
= 11330 11331
all 11332
spec 23 7545 3218
spec 11333 122 11334
spec 11329 17 11335
subst 11320 11321 11191 11326 11336
= 11305 4706
refl 11304
law 11339
subst 11338 2459 9995 10055 11340
subst 11306 11318 11191 11337 11341
subst 11306 11191 2491 11317 11342
= 11302 4706
refl 11301
law 11345
subst 11344 2457 2459 3218 11346
subst 11303 11304 2491 11343 11347
= 1 11302
+ 10069 17
+ 10072 122
= 11351 1
+ 864 143
+ 10071 2540
= 11354 10110
spec 10120 17 10121
refl 11353
law 11357
subst 11355 143 2504 11356 11358
+ 10072 1
+ 10071 2377
= 11360 11361
+ 10316 1
+ 10315 8
= 11363 11364
all 11365
spec 23 864 3218
spec 11366 137 11367
spec 11362 17 11368
subst 11352 11353 11235 11359 11369
subst 11344 2457 10069 10128 11346
subst 11303 11350 11235 11370 11371
subst 11349 11301 11235 11372 11346
+ 1 1775
= 11293 11374
refl 2489
law 11376
subst 11375 143 2504 11356 11377
subst 11300 2505 11246 11266 11378
subst 11300 11246 11235 11262 11379
subst 11300 11235 11301 11373 11380
subst 11300 11301 2491 11348 11381
mp 2492 11299 11382
intro 11383
mp 11297 11298 11384
intro 11385
mp 11024 3218 11386
intro 11387
gen 11388
mp 2462 3218 11389
intro 11390
dne 11391
mp 11014 3218 11392
intro 11393
gen 11394
mp 2465 3218 11395
intro 11396
dne 11397
intro 11398
gen 11399
gen 11400
gen 11401
gen 11402
mp 2503 11292 11403
intro 11404
+ 122 2522
= 2521 11406
imp 11407 89
all 11408
imp 11409 89
imp 11410 89
all 11411
imp 11412 89
+ 137 2668
= 9770 11414
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
all 11419
imp 11420 89
+ 374 2666
= 11422 11414
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
all 11427
+ 374 6039
= 9789 11429
imp 11430 89
all 11431
imp 11432 89
imp 11433 89
all 11434
imp 11435 89
+ 522 6044
= 9368 11437
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
all 11442
imp 11443 89
* 700 143
+ 529 11445
= 11446 11429
imp 11447 89
all 11448
imp 11449 89
spec 11442 145 3218
* 529 145
+ 522 11452
* 529 25
+ 137 11454
= 11453 11455
spec 11448 25 3218
= 11446 1
* 529 122
+ 522 11459
+ 11460 2666
* 700 137
+ 529 11462
* 700 17
+ 11463 11464
= 11465 1
+ 374 9797
+ 11467 2666
* 700 122
+ 522 11469
+ 11470 11464
= 11471 1
+ 11422 9797
+ 522 11464
+ 11474 11469
= 11475 1
+ 11414 9797
+ 9845 11469
= 11478 1
+ 10263 137
+ 6683 11480
* 700 145
+ 374 11482
= 1 11483
= 11483 1
+ 6683 10263
+ 137 11486
+ 1088 7549
+ 374 11488
= 11489 1
+ 137 10263
+ 6683 11491
+ 374 7549
+ 1088 11493
+ 1088 1
= 11494 11495
spec 10120 10263 10121
refl 11492
law 11498
subst 11496 11491 11480 11497 11499
+ 374 11495
+ 1088 2377
= 11501 11502
+ 522 8
+ 5 2042
= 11504 11505
all 11506
spec 34 137 3218
spec 11507 6683 11508
spec 11503 10263 11509
subst 11490 11492 11481 11500 11510
= 11483 2377
= 11482 1
* 529 42
+ 5 122
* 700 11515
= 11516 1
+ 2668 9797
+ 6694 11469
= 11519 1
+ 6683 9797
+ 1088 11469
= 11522 11495
* 1 700
= 6039 11524
spec 66 529 3218
spec 11525 17 11526
refl 11521
law 11528
subst 11523 9797 10263 11527 11529
+ 1 11469
= 11519 11531
spec 11525 1 11526
refl 11518
law 11534
subst 11532 2668 6683 11533 11535
subst 11520 11521 11486 11530 11536
* 700 8
+ 6694 6039
= 11538 11539
spec 6047 1 6048
spec 11540 17 11541
subst 11517 11518 11486 11537 11542
= 11482 6039
spec 4707 1 4708
refl 11454
law 11546
subst 11544 25 42 11545 11547
subst 11513 11514 11486 11543 11548
refl 11455
law 11550
subst 11512 11454 11486 11549 11551
subst 11485 11487 11481 11511 11552
subst 11484 11455 11481 11553 11551
+ 6683 137
+ 11555 10263
+ 1088 374
+ 11557 7549
= 11558 1
+ 11557 1
= 11560 11502
* 17 902
+ 11562 5
+ 11563 1
+ 11562 8
= 11564 11565
all 11566
spec 23 6683 3218
spec 11567 137 11568
spec 11561 10263 11569
subst 11559 11492 11481 11500 11570
+ 11555 9797
+ 11557 11469
= 11573 11560
refl 11572
law 11575
subst 11574 9797 10263 11527 11576
= 11478 11531
= 9845 1
+ 137 6683
spec 10120 6683 10121
= 9845 2377
refl 11414
law 11583
subst 11582 2668 6683 11533 11584
subst 11579 11580 11555 11581 11585
refl 11477
law 11587
subst 11578 11414 11555 11586 11588
subst 11479 11572 11556 11577 11589
subst 11479 11556 11481 11571 11590
subst 11479 11481 11455 11554 11591
= 11475 11531
refl 11473
law 11594
subst 11593 11422 11414 3218 11595
subst 11476 11477 11455 11592 11596
+ 10263 374
+ 937 11598
= 1 11475
+ 937 374
+ 11601 10263
* 17 700
+ 11603 522
+ 11604 7549
= 11605 1
+ 374 10263
+ 937 11607
+ 522 7549
+ 11603 11609
+ 11603 1
= 11610 11611
spec 7383 10263 7384
refl 11608
law 11614
subst 11612 11607 11598 11613 11615
+ 11604 1
+ 11603 2042
= 11617 11618
+ 7940 5
+ 11620 1
+ 7940 8
= 11621 11622
all 11623
spec 23 937 3218
spec 11624 374 11625
spec 11619 10263 11626
subst 11606 11608 11599 11616 11627
+ 11601 9797
+ 11604 11469
= 11630 11617
refl 11629
law 11632
subst 11631 9797 10263 11527 11633
= 11474 1
+ 374 937
spec 7383 937 7384
= 11474 2042
spec 11525 5 11526
refl 11422
law 11640
subst 11638 2666 937 11639 11641
subst 11635 11636 11601 11637 11642
subst 11593 11422 11601 11643 11595
subst 11476 11629 11602 11634 11644
subst 11476 11602 11599 11628 11645
subst 11600 11473 11599 11646 11595
+ 11598 937
+ 7549 522
+ 11649 11603
= 11650 1
+ 10263 11601
+ 7549 11611
+ 7549 1
+ 11603 11654
= 11653 11655
+ 7729 8
+ 7729 1
+ 5 11658
= 11657 11659
all 11660
spec 34 10263 3218
spec 11661 937 11662
spec 11656 374 11663
+ 10263 11636
+ 522 11603
+ 7549 11666
= 11667 11654
refl 11665
law 11669
subst 11668 11636 11601 11637 11670
+ 11649 1
+ 7549 2042
= 11672 11673
+ 7729 5
+ 11675 1
= 11676 11657
all 11677
spec 23 10263 3218
spec 11678 374 11679
spec 11674 937 11680
subst 11651 11665 11652 11671 11681
subst 11651 11652 11599 11664 11682
+ 11598 2666
+ 11649 11464
= 11685 11672
refl 11684
law 11687
subst 11686 2666 937 11639 11688
+ 1 11464
= 11471 11690
= 11470 1
= 11470 2042
refl 11467
law 11694
subst 11693 9797 10263 11527 11695
subst 11692 11607 11598 11613 11696
refl 11468
law 11698
subst 11691 11467 11598 11697 11699
subst 11472 11684 11648 11689 11700
subst 11472 11648 11599 11683 11701
subst 11472 11599 11473 11647 11702
subst 11472 11473 11455 11597 11703
= 11465 11690
refl 11461
law 11706
subst 11705 11460 11467 3218 11707
subst 11466 11468 11455 11704 11708
+ 10315 522
+ 937 11710
= 1 11465
+ 11710 937
* 137 700
+ 11714 529
+ 11715 11603
= 11716 1
+ 937 522
+ 10315 11718
+ 11714 11611
+ 11714 1
+ 11603 11721
= 11720 11722
+ 6711 8
+ 6711 1
+ 5 11725
= 11724 11726
all 11727
spec 34 10315 3218
spec 11728 937 11729
spec 11723 522 11730
+ 522 937
+ 10315 11732
+ 529 11603
+ 11714 11734
= 11735 11721
+ 1 529
= 1714 11737
spec 15 522 3218
spec 11738 937 11739
refl 11733
law 11741
subst 11736 11732 11718 11740 11742
+ 11715 1
+ 11714 1714
= 11744 11745
+ 6711 5
+ 11747 1
= 11748 11724
all 11749
spec 23 10315 3218
spec 11750 522 11751
spec 11746 937 11752
subst 11717 11733 11719 11743 11753
subst 11717 11719 11711 11731 11754
+ 11710 2666
+ 11715 11464
= 11757 11744
refl 11756
law 11759
subst 11758 2666 937 11639 11760
= 11463 1
+ 522 10315
spec 11738 10315 11739
= 11463 1714
spec 11525 122 11526
refl 11460
law 11767
subst 11765 11459 10315 11766 11768
subst 11762 11763 11710 11764 11769
subst 11705 11460 11710 11770 11707
subst 11466 11756 11713 11761 11771
subst 11466 11713 11711 11755 11772
subst 11712 11461 11711 11773 11707
+ 937 10315
+ 522 11775
+ 11603 11714
+ 529 11777
= 11778 1
+ 937 11763
+ 529 11714
+ 11603 11781
= 11782 11611
refl 11780
law 11784
subst 11783 11763 11710 11764 11785
+ 529 11611
+ 11603 1714
= 11787 11788
+ 700 8
+ 5 3154
= 11790 11791
all 11792
spec 34 522 3218
spec 11793 937 11794
spec 11789 10315 11795
subst 11779 11780 11711 11786 11796
= 11446 1714
= 11445 1
* 529 11515
* 700 2504
= 11801 1
+ 2666 11459
+ 11464 11462
= 11804 1
+ 937 11459
+ 11603 11462
= 11807 11611
refl 11806
law 11809
subst 11808 11459 10315 11766 11810
+ 1 11462
= 11804 11812
refl 11803
law 11814
subst 11813 2666 937 11639 11815
subst 11805 11806 11775 11811 11816
* 700 25
+ 11464 6039
= 11818 11819
spec 6047 5 6048
spec 11820 122 11821
subst 11802 11803 11775 11817 11822
= 11445 6039
spec 3908 5 3909
refl 11452
law 11826
subst 11824 145 11515 11825 11827
subst 11799 11800 11775 11823 11828
refl 11453
law 11830
subst 11798 11452 11775 11829 11831
subst 11458 11776 11711 11797 11832
subst 11458 11711 11461 11774 11833
subst 11458 11461 11455 11709 11834
mp 11456 11457 11835
intro 11836
mp 11450 11451 11837
intro 11838
mp 11444 3218 11839
intro 11840
gen 11841
mp 11425 3218 11842
intro 11843
dne 11844
mp 11436 3218 11845
intro 11846
gen 11847
mp 11428 3218 11848
intro 11849
dne 11850
mp 11421 3218 11851
intro 11852
gen 11853
mp 2462 3218 11854
intro 11855
dne 11856
mp 11413 3218 11857
intro 11858
gen 11859
mp 2465 3218 11860
intro 11861
dne 11862
intro 11863
intro 11864
gen 11865
gen 11866
gen 11867
gen 11868
mp 2488 11405 11869
intro 11870
= 2407 122
imp 11872 89
all 11873
imp 11874 89
+ 122 156
= 2407 11876
imp 11877 89
all 11878
imp 11879 89
= 2407 156
imp 11881 89
all 11882
imp 11883 89
= 2458 5
imp 11885 89
all 11886
imp 11887 89
= 2458 4856
imp 11889 89
all 11890
imp 11891 89
= 2458 137
imp 11893 89
all 11894
imp 11895 89
imp 11892 11896
imp 11888 11897
= 2522 5
imp 11899 89
all 11900
imp 11901 89
= 2522 18
imp 11903 89
all 11904
imp 11905 89
= 2522 17
imp 11907 89
all 11908
imp 11909 89
imp 11906 11910
imp 11902 11911
all 11912
spec 2443 122 3218
spec 11913 17 11914
spec 11898 158 11915
= 158 158
spec 11882 5 3218
refl 158
law 11919
mp 11917 11918 11920
intro 11921
mp 11884 11916 11922
= 248 2445
spec 11878 1 3218
= 1236 1
= 1 11876
refl 2445
law 11928
subst 11927 2445 2446 3218 11929
+ 0 1236
= 1 11931
= 11931 1
+ 0 1590
spec 3 1590 3218
= 11931 2
spec 10227 1 10228
refl 2446
law 11938
subst 11936 248 1590 11937 11939
subst 11933 11934 1590 11935 11940
subst 11932 2446 1590 11941 11939
subst 11926 1590 2446 11942 11937
subst 11926 2446 2445 11930 11943
mp 11924 11925 11944
intro 11945
mp 11880 11923 11946
mp 11875 3218 11947
intro 11948
gen 11949
mp 2449 3218 11950
intro 11951
dne 11952
mp 252 3218 11953
intro 11954
gen 11955
mp 2452 3218 11956
intro 11957
dne 11958
intro 11959
gen 11960
gen 11961
mp 2456 11871 11962
intro 11963
+ 5 17
= 248 11965
imp 11966 89
all 11967
imp 11968 89
= 2407 17
imp 11970 89
all 11971
imp 11972 89
= 2407 18
imp 11974 89
all 11975
imp 11976 89
imp 11977 2411
imp 11973 11978
= 2458 17
imp 11980 89
all 11981
imp 11982 89
= 2458 18
imp 11984 89
all 11985
imp 11986 89
imp 11987 11888
imp 11983 11988
all 11989
spec 2438 17 3218
spec 11990 1 11991
spec 11979 5 11992
mp 2434 11993 3218
spec 3343 1 3344
subst 2411 8 13 11995 3218
mp 11969 11994 11996
intro 11997
intro 11998
gen 11999
gen 12000
gen 12001
mp 2444 11964 12002
intro 12003
= 2407 2490
imp 12005 89
all 12006
= 2458 122
imp 12008 89
all 12009
imp 12010 89
+ 1118 1
= 12012 137
imp 12013 89
all 12014
imp 12015 89
subst 2130 17 0 3218 9366
spec 97 137 3218
subst 11902 0 17 12017 12018
intro 12019
= 123 0
imp 12021 89
all 12022
imp 12023 89
spec 2425 17 3218
+ 0 137
= 11211 12026
imp 12027 89
all 12028
imp 12029 89
+ 0 5
= 4857 12031
imp 12032 89
all 12033
imp 12034 89
= 138 0
imp 12036 89
all 12037
imp 12038 89
imp 12035 12039
+ 485 1
= 12041 18
imp 12042 89
all 12043
imp 12044 89
= 2377 17
imp 12046 89
all 12047
imp 12048 89
imp 12045 12049
all 12050
spec 176 17 3218
spec 12051 0 12052
spec 12040 122 12053
= 12012 12026
imp 12055 89
all 12056
imp 12057 89
= 11211 1118
imp 12059 89
all 12060
imp 12061 89
+ 11168 1
= 12063 11016
imp 12064 89
all 12065
imp 12066 89
+ 11016 1
= 12068 5
imp 12069 89
all 12070
imp 12071 89
= 12063 5
imp 12073 89
all 12074
imp 12075 89
imp 12072 12076
imp 12067 12077
+ 0 122
+ 374 522
+ 12080 1
= 12081 17
imp 12082 89
all 12083
imp 12084 89
= 12081 5
imp 12086 89
all 12087
imp 12088 89
imp 118 12089
imp 12085 12090
all 12091
spec 135 2506 3218
spec 12092 2490 12093
spec 12078 12079 12094
= 2506 2490
= 11157 1
imp 12097 12076
spec 120 2506 3218
spec 12098 2490 12099
= 1 1118
refl 2490
law 12102
subst 12101 2490 2506 11311 12103
mp 12096 12100 12104
mp 12062 12095 12105
= 138 12026
imp 12107 89
all 12108
imp 12109 89
= 12068 374
imp 12111 89
all 12112
imp 12113 89
= 2377 5
imp 12115 89
all 12116
imp 12117 89
imp 12118 12072
imp 12114 12119
+ 522 374
+ 12121 1
= 12122 17
imp 12123 89
all 12124
imp 12125 89
= 12122 5
imp 12127 89
all 12128
imp 12129 89
imp 118 12130
imp 12126 12131
all 12132
spec 135 2490 3218
spec 12133 122 12134
spec 12120 12079 12135
mp 12016 12136 3218
= 122 12079
imp 5061 12118
spec 120 122 3218
spec 12139 12079 12140
= 1 12026
spec 3 122 3218
refl 12079
law 12144
subst 12142 12079 122 12143 12145
mp 12138 12141 12146
mp 12110 12137 12147
mp 12058 12106 12148
mp 12030 12054 12149
mp 12024 12025 12150
mp 1255 12020 12151
intro 12152
all 4979
imp 12154 89
= 12012 2092
imp 12156 89
all 12157
imp 12158 89
= 12068 1775
imp 12160 89
all 12161
imp 12162 89
= 1776 5
imp 12164 89
all 12165
imp 12166 89
imp 12167 12072
imp 12163 12168
spec 12133 2407 12134
spec 12169 122 12170
= 2490 2407
= 1118 1
imp 12173 12072
spec 120 2490 3218
spec 12174 2407 12175
= 1 2092
refl 2407
law 12178
subst 12177 2407 2490 3218 12179
mp 12172 12176 12180
mp 12159 12171 12181
all 4968
imp 12183 89
= 2093 4965
imp 12185 89
all 12186
imp 12187 89
= 1776 9461
imp 12189 89
all 12190
imp 12191 89
+ 9461 1
= 12193 5
imp 12194 89
all 12195
imp 12196 89
imp 12197 12167
imp 12192 12198
+ 11459 1
= 12200 17
imp 12201 89
all 12202
imp 12203 89
= 12200 5
imp 12205 89
all 12206
imp 12207 89
imp 118 12208
imp 12204 12209
all 12210
spec 135 2407 3218
spec 12211 1236 12212
spec 12199 122 12213
= 2377 374
imp 12215 89
all 12216
imp 12217 89
= 2042 522
imp 12219 89
all 12220
imp 12221 89
= 1776 2520
imp 12223 89
all 12224
imp 12225 89
imp 118 12226
imp 12222 12227
= 1714 529
imp 12229 89
all 12230
imp 12231 89
+ 9797 1
= 12233 2666
imp 12234 89
all 12235
imp 12236 89
imp 118 12237
imp 12232 12238
all 12239
= 3154 122
imp 12241 89
all 12242
imp 12243 89
+ 11464 1
= 12245 158
imp 12246 89
all 12247
imp 12248 89
imp 118 12249
imp 12244 12250
all 12251
all 12252
spec 167 137 3218
spec 12253 137 12254
spec 12240 1 12255
spec 12228 5 12256
spec 102 137 3218
mp 12218 12257 12258
imp 282 274
spec 216 5 3218
spec 12260 1 12261
mp 210 12262 3218
mp 214 12259 12263
mp 12188 12214 12264
= 1236 122
= 4965 1
imp 12267 12197
spec 120 1236 3218
spec 12268 122 12269
mp 12266 12270 3218
mp 12184 12265 12271
mp 12155 12182 12272
mp 12016 12153 12273
mp 12011 3218 12274
intro 12275
= 2522 137
imp 12277 89
all 12278
imp 12279 89
spec 12278 1 3218
+ 137 2458
= 12282 1118
= 11309 3907
= 2520 137
imp 12284 12285
+ 1 9797
= 12287 13
= 9797 5
imp 12288 12289
all 12290
spec 46 2458 3218
spec 12291 122 12292
spec 12286 137 12293
= 2521 1
+ 4965 2458
+ 9461 2520
= 12297 1
* 374 25
* 522 145
= 12300 1
= 12300 2522
refl 12299
law 12303
subst 12302 25 5 3218 12304
subst 12301 2092 1118 3218 12305
= 1 12300
* 522 123
+ 9461 2522
= 12308 12309
* 529 8
+ 2666 2668
= 12311 12312
all 12313
spec 74 374 3218
spec 12314 17 12315
spec 12310 1 12316
subst 12307 12299 12296 12317 12304
subst 12298 12299 1118 12306 12318
= 2521 11309
= 1 9461
refl 4965
law 12322
subst 12321 4965 137 3218 12323
refl 12282
law 12325
subst 12320 137 4965 12324 12326
subst 12295 12296 1118 12319 12327
mp 12283 12294 12328
mp 12008 12281 12329
intro 12330
mp 12280 3218 12331
intro 12332
gen 12333
mp 117 3218 12334
intro 12335
dne 12336
mp 12011 3218 12337
intro 12338
mp 210 12276 12339
intro 12340
dne 12341
mp 12011 3218 12342
intro 12343
gen 12344
mp 12007 3218 12345
intro 12346
dne 12347
mp 11973 3218 12348
intro 12349
gen 12350
mp 251 3218 12351
intro 12352
dne 12353
intro 12354
intro 12355
gen 12356
gen 12357
gen 12358
mp 2439 12004 12359
intro 12360
spec 224 1 3218
spec 223 0 12362
mp 2424 12363 3218
spec 107 1 3218
mp 107 12364 12365
intro 12366
gen 12367
mp 2426 12361 12368
intro 12369
imp 763 3014
all 12371
all 12372
imp 12373 803
imp 12374 89
imp 12375 89
imp 759 12376
imp 12377 89
imp 12378 89
all 12379
imp 12380 89
imp 12381 89
all 12382
imp 12383 89
imp 12384 833
imp 12385 89
imp 12386 89
imp 479 12387
imp 12388 89
imp 12389 89
all 12390
imp 12391 89
imp 12392 89
all 12393
imp 12394 89
imp 1457 12395
all 12396
imp 12397 89
imp 1548 12398
imp 12399 89
imp 12400 89
imp 741 12401
imp 12402 89
imp 12403 89
all 12404
imp 12405 89
imp 12406 89
all 12407
imp 12408 89
imp 12409 89
all 12410
imp 1164 1845
all 12412
imp 12413 89
imp 689 12414
imp 12415 89
imp 12416 89
imp 741 12417
imp 12418 89
imp 12419 89
all 12420
imp 12421 89
imp 12422 89
all 12423
imp 12424 89
imp 12425 89
all 12426
imp 12427 89
spec 1224 137 3218
spec 12428 17 12429
spec 11981 1 3218
+ 2407 51
= 12432 2742
= 2093 25
= 2092 17
imp 12434 12435
= 1776 8
= 1775 5
imp 12437 12438
all 12439
spec 40 2407 3218
spec 12440 5 12441
spec 12436 51 12442
+ 2092 51
= 12444 1
= 122 1
mp 2082 3218 3218
intro 12447
intro 12448
mp 2089 3218 12449
intro 12450
dne 12451
imp 9205 239
imp 7985 239
all 12454
spec 1701 374 3218
spec 5082 374 5087
mp 5080 12457 5089
mp 2032 12458 3218
mp 1774 12456 12459
spec 12455 122 12460
spec 12453 17 12461
mp 2079 12462 3218
mp 503 12452 12463
subst 5553 2080 17 12464 5566
subst 12446 2080 2742 5552 12465
imp 9523 1848
imp 12467 89
imp 12468 89
imp 741 12469
imp 12470 89
imp 12471 89
all 12472
imp 12473 89
imp 12474 89
all 12475
imp 12476 89
imp 9205 12445
imp 12477 12478
= 572 7594
imp 12480 89
all 12481
imp 12482 89
+ 7599 137
= 17 12484
imp 12485 89
all 12486
imp 12487 89
imp 12488 89
imp 12483 12489
imp 12490 89
= 7 902
imp 12492 89
all 12493
imp 12494 89
imp 763 3319
all 12496
all 12497
imp 12498 803
imp 12499 89
imp 12500 89
imp 759 12501
imp 12502 89
imp 12503 89
all 12504
imp 12505 89
imp 12506 89
all 12507
imp 12508 89
imp 12509 833
imp 12510 89
imp 12511 89
imp 479 12512
imp 12513 89
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
all 12518
imp 12519 89
imp 12495 12520
all 12521
imp 12522 89
imp 12491 12523
imp 12524 89
imp 12525 89
imp 741 12526
imp 12527 89
imp 12528 89
all 12529
imp 12530 89
imp 12531 89
all 12532
imp 12533 89
imp 9538 7632
imp 12535 89
imp 12536 89
imp 759 12537
imp 12538 89
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
all 12543
imp 12544 89
+ 2520 51
= 12546 1
imp 12545 12547
imp 12534 12548
all 12549
imp 3534 833
imp 12551 89
imp 12552 89
imp 479 12553
imp 12554 89
imp 12555 89
all 12556
imp 12557 89
imp 12558 89
all 12559
imp 12560 89
imp 1031 12561
all 12562
imp 12563 89
imp 1027 12564
imp 12565 89
imp 12566 89
imp 741 12567
imp 12568 89
imp 12569 89
all 12570
imp 12571 89
imp 12572 89
all 12573
imp 12574 89
+ 2666 51
= 12576 1
imp 1062 12577
imp 12575 12578
all 12579
all 12580
= 374 571
= 522 203
imp 5204 833
imp 12584 89
imp 12585 89
imp 479 12586
imp 12587 89
imp 12588 89
all 12589
imp 12590 89
imp 12591 89
all 12592
imp 12593 89
imp 1031 12594
all 12595
imp 12596 89
imp 1027 12597
imp 12598 89
imp 12599 89
imp 741 12600
imp 12601 89
imp 12602 89
all 12603
imp 12604 89
imp 12605 89
all 12606
imp 12607 89
imp 1488 1689
imp 12608 12609
all 12610
all 12611
all 12612
imp 12583 12613
spec 1696 374 3218
spec 12614 137 12615
= 1 573
= 573 1
spec 10120 51 10121
= 1 7241
= 7241 1
= 7388 203
add0 137
law 12623
refl 3916
law 12625
subst 12622 3915 137 12624 12626
addS 137 0
law 12628
subst 12621 3916 571 12627 12629
refl 2324
law 12631
subst 12620 2324 571 12630 12632
subst 12618 2324 2039 12619 12633
refl 571
law 12635
subst 12617 571 2039 12634 12636
= 1 1711
mp 2041 3218 3218
intro 12639
intro 12640
mp 2050 3218 12641
intro 12642
dne 12643
mp 1774 12644 12459
refl 2039
law 12646
subst 12638 2039 374 12645 12647
subst 3427 2039 571 12637 12648
mp 12582 12616 12649
spec 12581 122 12650
spec 12550 1 12651
spec 12479 17 12652
mp 12409 12653 3218
mp 2079 12654 3218
subst 12445 17 2742 12466 12655
mp 12433 12443 12656
mp 2408 12431 12657
intro 12658
mp 11983 3218 12659
intro 12660
gen 12661
mp 12411 12430 12662
intro 12663
dne 12664
intro 12665
intro 12666
intro 12667
intro 12668
gen 12669
gen 12670
gen 12671
gen 12672
gen 12673
mp 2420 12370 12674
intro 12675
= 158 17
imp 2382 89
= 156 1
= 156 2407
imp 2382 1256
= 157 122
imp 12682 89
imp 1164 12683
imp 12684 89
imp 12685 89
all 12686
imp 12687 89
imp 369 12688
imp 12689 89
imp 12681 12690
imp 12691 89
imp 2047 1255
+ 1908 1
= 12694 137
imp 12695 89
imp 1031 12696
imp 12697 89
imp 12698 89
all 12699
imp 12700 89
imp 1970 12701
imp 12702 89
imp 12693 12703
imp 12704 89
imp 4988 1243
imp 12705 12706
= 1776 374
imp 12708 89
imp 1457 12709
imp 12710 89
imp 12711 89
all 12712
imp 12713 89
imp 1774 12714
imp 12715 89
imp 1770 12716
imp 12717 89
imp 1719 201
+ 2520 1
= 12720 374
imp 12721 89
imp 1457 12722
imp 12723 89
imp 12724 89
all 12725
imp 12726 89
imp 1774 12727
imp 12728 89
imp 12719 12729
imp 12730 89
imp 12731 114
imp 12718 12732
all 12733
= 1262 522
imp 12735 89
imp 1261 12736
imp 12737 89
imp 12738 89
all 12739
imp 12740 89
imp 503 12741
imp 12742 89
imp 1257 12743
imp 12744 89
= 1275 522
imp 12746 89
imp 1261 12747
imp 12748 89
imp 12749 89
all 12750
imp 12751 89
imp 503 12752
imp 12753 89
imp 1274 12754
imp 12755 89
imp 12756 114
imp 12745 12757
all 12758
all 12759
spec 1291 17 3218
spec 12760 122 12761
spec 12734 5 12762
spec 12707 1 12763
mp 12692 12764 3218
+ 248 0
= 12766 17
imp 12767 89
imp 369 12768
imp 12769 89
imp 4981 12718
all 12771
= 1293 374
imp 12773 89
imp 433 12774
imp 12775 89
imp 12776 12745
all 12777
all 12778
spec 1301 17 3218
spec 12779 122 12780
spec 12772 1 12781
spec 5029 0 12782
= 0 122
imp 12784 89
= 2 137
imp 12786 89
all 12787
imp 12788 89
= 0 1
imp 12790 89
imp 12791 239
imp 107 12792
spec 220 0 3218
spec 12793 122 12794
spec 107 122 3218
mp 12789 12795 12796
refl 0
law 12798
subst 201 0 122 3218 12799
mp 2382 3218 12800
intro 12801
mp 12785 12797 12802
mp 369 3218 12803
+ 1236 0
= 12805 1
= 1 1236
refl 248
law 12808
subst 12807 248 1590 11937 12809
+ 1590 0
add0 1590
law 12812
= 12805 7099
refl 12766
law 12815
subst 12814 248 1590 11937 12816
subst 12806 12811 1590 12813 12817
subst 12806 1590 248 12810 12818
subst 12806 248 17 3218 12819
mp 12767 12804 12820
intro 12821
mp 12770 12783 12822
mp 4960 12765 12823
subst 12680 5 1 12824 11920
subst 12679 248 17 3218 12825
mp 12677 3218 12826
intro 12827
* 0 5
* 0 17
= 12830 1
= 12829 1
= 12829 64
subst 5111 122 0 3218 5217
refl 48
law 12835
subst 12833 0 122 12834 12836
subst 12832 248 17 3218 12837
= 1 12829
spec 49 1 3218
subst 12839 48 0 12840 12836
spec 49 5 3218
subst 12831 0 48 12841 12842
subst 12831 48 17 12838 12843
= 156 7821
subst 12845 122 0 3218 11920
subst 12679 12829 17 12844 12846
mp 12677 3218 12847
intro 12848
mp 12678 12828 12849
intro 12850
dne 12851
mp 12677 3218 12852
intro 12853
gen 12854
mp 251 3218 12855
intro 12856
dne 12857
intro 12858
intro 12859
gen 12860
gen 12861
gen 12862
mp 2369 12676 12863
intro 12864
= 2055 17
imp 12866 89
all 12867
imp 12868 89
= 1731 122
imp 12870 89
all 12871
imp 12872 89
= 1731 5
imp 12874 89
all 12875
imp 12876 89
imp 131 12877
imp 12873 12878
= 2889 17
imp 12880 89
all 12881
imp 12882 89
= 2889 5
imp 12884 89
all 12885
imp 12886 89
imp 118 12887
imp 12883 12888
all 12889
spec 135 571 3218
spec 12890 5 12891
spec 12879 59 12892
= 747 700
imp 12894 89
all 12895
imp 12896 89
= 2034 522
imp 12898 89
all 12899
imp 12900 89
+ 51 522
= 12902 529
imp 3151 12903
imp 3158 2833
imp 12905 89
imp 12904 12906
imp 12907 89
imp 9538 7608
imp 12909 89
imp 12910 89
imp 759 12911
imp 12912 89
imp 12913 89
all 12914
imp 12915 89
imp 12916 89
all 12917
imp 12918 89
imp 2833 201
+ 2666 1
= 12921 137
imp 12922 89
imp 1803 12923
imp 12924 89
imp 12925 89
all 12926
imp 12927 89
imp 1710 12928
imp 12929 89
imp 12920 12930
imp 12931 89
imp 12932 12877
imp 2386 12933
imp 12919 12934
imp 12908 12935
imp 12901 12936
imp 12897 12937
= 747 902
imp 12939 89
all 12940
imp 12941 89
= 2034 529
imp 12943 89
all 12944
imp 12945 89
= 3091 7653
imp 12947 89
all 12948
imp 12949 89
+ 7658 700
= 17 12951
imp 12952 89
all 12953
imp 12954 89
imp 12955 89
imp 12950 12956
imp 12957 89
imp 12958 89
imp 9574 12959
imp 12960 89
imp 12961 89
imp 759 12962
imp 12963 89
imp 12964 89
all 12965
imp 12966 89
imp 12967 89
all 12968
imp 12969 89
imp 2828 201
+ 6694 1
= 12972 17
imp 12973 89
imp 12495 12974
imp 12975 89
imp 12976 89
all 12977
imp 12978 89
imp 3151 12979
imp 12980 89
imp 12971 12981
imp 12982 89
imp 12983 12887
imp 3174 12984
imp 12970 12985
imp 2832 12986
imp 12946 12987
imp 12942 12988
all 12989
= 747 764
imp 12991 89
all 12992
imp 12993 89
= 2034 700
imp 12995 89
all 12996
imp 12997 89
= 179 1165
imp 12999 89
all 13000
imp 13001 89
imp 13002 1474
all 13003
all 13004
s 7344
= 2055 13006
imp 13007 89
all 13008
imp 13009 89
* 1 13006
+ 13011 374
= 17 13012
imp 13013 89
all 13014
imp 13015 89
imp 13016 89
imp 13010 13017
imp 13018 89
imp 13019 89
imp 13005 13020
imp 13021 89
imp 13022 89
imp 759 13023
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
imp 13028 89
all 13029
imp 13030 89
imp 2990 201
= 7 764
imp 13033 89
all 13034
imp 13035 89
+ 6043 1
= 13037 17
imp 13038 89
imp 13036 13039
imp 13040 89
imp 13041 89
all 13042
imp 13043 89
imp 2819 13044
imp 13045 89
imp 13032 13046
imp 13047 89
= 3091 5
imp 13049 89
all 13050
imp 13051 89
imp 13048 13052
imp 2090 13053
imp 13031 13054
imp 2994 13055
imp 12998 13056
imp 12994 13057
all 13058
all 13059
= 747 1315
imp 13061 89
all 13062
imp 13063 89
= 2765 764
imp 2981 13065
= 3884 51
imp 13067 89
all 13068
imp 13069 89
imp 13070 2773
imp 13071 89
imp 13066 13072
imp 13073 89
imp 1517 3014
all 13075
all 13076
imp 13077 2068
imp 13078 89
imp 13079 89
imp 759 13080
imp 13081 89
imp 13082 89
all 13083
imp 13084 89
imp 13085 89
all 13086
imp 13087 89
imp 2773 201
+ 9345 1
= 13090 17
imp 13091 89
imp 2842 13092
imp 13093 89
imp 13094 89
all 13095
imp 13096 89
imp 2838 13097
imp 13098 89
imp 13089 13099
imp 13100 89
imp 13101 2108
imp 2090 13102
imp 13088 13103
imp 13074 13104
imp 2038 13105
imp 13064 13106
all 13107
all 13108
all 13109
= 2039 1315
imp 2764 13111
imp 2772 2047
imp 13113 89
imp 13112 13114
imp 13115 89
imp 1517 1820
all 13117
all 13118
imp 13119 2068
imp 13120 89
imp 13121 89
imp 759 13122
imp 13123 89
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
all 13128
imp 13129 89
imp 13130 2110
imp 13116 13131
imp 2038 13132
imp 2756 13133
all 13134
all 13135
all 13136
all 13137
spec 2119 522 3218
spec 13138 374 13139
spec 13110 137 13140
spec 13060 122 13141
spec 12990 17 13142
spec 12938 5 13143
mp 1706 13144 3218
mp 2311 13145 3218
mp 1723 13146 3218
mp 1758 13147 3218
mp 1769 13148 3218
mp 1787 13149 3218
mp 12869 12893 13150
* 17 51
+ 13152 1
= 13153 69
imp 13154 89
all 13155
imp 13156 89
= 25 13152
imp 13158 89
all 13159
imp 13160 89
= 123 8951
imp 13162 89
all 13163
imp 13164 89
+ 8951 1
= 13166 5
imp 13167 89
all 13168
imp 13169 89
imp 13170 131
imp 13165 13171
= 138 17
imp 13173 89
all 13174
imp 13175 89
imp 118 645
imp 13176 13177
all 13178
spec 135 5 3218
spec 13179 2686 13180
spec 13172 59 13181
= 5 2686
imp 1243 131
spec 120 5 3218
spec 13184 2686 13185
= 1 13152
spec 53 5 3218
refl 2686
law 13189
subst 13187 2686 5 13188 13190
mp 13183 13186 13191
mp 13161 13182 13192
= 1293 69
imp 13194 89
all 13195
imp 13196 89
= 13166 358
imp 13198 89
all 13199
imp 13200 89
= 1262 5
imp 13202 89
all 13203
imp 13204 89
imp 13205 13170
imp 13201 13206
+ 10657 1
= 13208 17
imp 13209 89
all 13210
imp 13211 89
= 13208 5
imp 13213 89
all 13214
imp 13215 89
imp 118 13216
imp 13212 13217
all 13218
spec 135 2686 3218
spec 13219 59 13220
spec 13207 59 13221
= 25 17
imp 13223 89
all 13224
imp 13225 89
= 123 122
imp 13227 89
all 13228
imp 13229 89
= 13166 158
imp 13231 89
all 13232
imp 13233 89
imp 239 13234
imp 13230 13235
= 138 137
imp 13237 89
all 13238
imp 13239 89
= 157 1236
imp 13241 89
all 13242
imp 13243 89
imp 118 13244
imp 13240 13245
all 13246
= 2377 122
imp 13248 89
all 13249
imp 13250 89
= 4966 158
imp 13252 89
all 13253
imp 13254 89
imp 118 13255
imp 13251 13256
all 13257
all 13258
spec 167 5 3218
spec 13259 5 13260
spec 13247 51 13261
spec 13236 1 13262
spec 102 5 3218
mp 13226 13263 13264
spec 5082 1 5087
mp 5080 13266 5089
= 1620 0
imp 13268 201
= 226 2318
imp 13270 89
all 13271
imp 13272 89
= 7 3054
imp 13274 89
all 13275
imp 13276 89
+ 7252 1
= 13278 7241
imp 13279 89
imp 13277 13280
imp 13281 89
imp 13282 89
all 13283
imp 13284 89
imp 13273 13285
imp 13286 89
imp 13269 13287
imp 13288 89
imp 13289 2299
imp 12919 13290
imp 12901 13291
imp 12897 13292
= 2318 0
imp 13294 201
= 226 3054
imp 13296 89
all 13297
imp 13298 89
= 7 3018
imp 13300 89
all 13301
imp 13302 89
+ 7314 1
= 13304 2284
imp 13305 89
imp 13303 13306
imp 13307 89
imp 13308 89
all 13309
imp 13310 89
imp 13299 13311
imp 13312 89
imp 13295 13313
imp 13314 89
imp 13315 2299
imp 9585 13316
imp 12946 13317
imp 12942 13318
all 13319
imp 1477 1602
imp 13321 89
imp 13322 89
imp 759 13323
imp 13324 89
imp 13325 89
all 13326
imp 13327 89
imp 13328 89
all 13329
imp 13330 89
= 3054 0
imp 13332 201
= 226 3018
imp 13334 89
all 13335
imp 13336 89
= 7 2786
imp 13338 89
all 13339
imp 13340 89
+ 7344 1
= 13342 2284
imp 13343 89
imp 13341 13344
imp 13345 89
imp 13346 89
all 13347
imp 13348 89
imp 13337 13349
imp 13350 89
imp 13333 13351
imp 13352 89
imp 13353 2299
imp 13331 13354
imp 2276 13355
imp 12994 13356
all 13357
all 13358
spec 2306 522 3218
spec 13359 137 13360
spec 13320 122 13361
spec 13293 1 13362
mp 1706 13363 3218
mp 2311 13364 3218
mp 1758 13365 3218
mp 2335 13366 3218
mp 2299 13267 13367
mp 239 13265 13368
mp 13157 13222 13369
= 59 59
= 69 1
imp 13372 13205
spec 120 59 3218
spec 13373 59 13374
refl 59
law 13376
mp 13371 13375 13377
mp 13197 13370 13378
mp 13157 13193 13379
mp 267 13151 13380
intro 13381
intro 13382
intro 13383
intro 13384
intro 13385
intro 13386
intro 13387
gen 13388
gen 13389
gen 13390
gen 13391
gen 13392
gen 13393
gen 13394
mp 2353 12865 13395
intro 13396
* 571 746
+ 13398 1
= 13399 2284
imp 13400 89
all 13401
imp 13402 89
imp 2299 13403
imp 13403 2299
imp 13405 89
imp 13404 13406
= 226 573
imp 13408 89
all 13409
imp 13410 89
= 571 0
imp 13412 1256
* 573 17
+ 13414 1
= 13415 3351
imp 13416 89
imp 1140 13417
imp 13418 89
imp 13419 89
all 13420
imp 13421 89
imp 13411 13422
imp 13423 89
imp 13413 13424
imp 13425 89
+ 788 1
= 13427 3351
imp 13428 89
all 13429
imp 13430 89
imp 214 13431
imp 13431 214
imp 13433 89
imp 13432 13434
imp 13435 89
imp 13426 13436
imp 13411 13437
= 226 968
imp 13439 89
all 13440
imp 13441 89
= 573 0
imp 13443 1256
= 7 1620
imp 13445 89
all 13446
imp 13447 89
* 968 17
+ 13449 1
= 13450 2324
imp 13451 89
imp 13448 13452
imp 13453 89
imp 13454 89
all 13455
imp 13456 89
imp 13442 13457
imp 13458 89
imp 13444 13459
imp 13460 89
+ 1439 1
= 13462 2324
imp 13463 89
all 13464
imp 13465 89
imp 214 13466
imp 13466 214
imp 13468 89
imp 13467 13469
imp 13470 89
imp 13461 13471
imp 13442 13472
all 13473
= 1262 7241
imp 13475 89
imp 1261 13476
imp 13477 89
imp 13478 89
all 13479
imp 13480 89
imp 503 13481
imp 13482 89
imp 1257 13483
imp 13484 89
= 1275 7241
imp 13486 89
all 13487
imp 13488 89
imp 214 13489
imp 13489 214
imp 13491 89
imp 13490 13492
imp 13493 89
imp 13485 13494
imp 503 13495
all 13496
all 13497
spec 2229 2742 3218
spec 13498 293 13499
spec 13474 1 13500
spec 13438 746 13501
spec 230 122 3218
mp 2282 13502 13503
mp 2295 13504 3218
mp 13405 3218 3218
intro 13506
intro 13507
mp 13407 13505 13508
intro 13509
dne 13510
* 746 571
+ 13512 1
= 13513 2284
imp 13514 89
all 13515
imp 13516 89
= 13399 13512
imp 13518 89
all 13519
imp 13520 89
* 573 746
+ 13522 1
* 746 573
= 13523 13524
imp 13525 89
all 13526
imp 13527 89
+ 13524 1
= 13529 5
imp 13530 89
all 13531
imp 13532 89
= 13523 5
imp 13534 89
all 13535
imp 13536 89
imp 13533 13537
imp 13528 13538
* 968 746
+ 13540 1
= 13541 17
imp 13542 89
all 13543
imp 13544 89
= 13541 5
imp 13546 89
all 13547
imp 13548 89
imp 118 13549
imp 13545 13550
all 13551
* 746 293
* 293 746
spec 135 13554 3218
spec 13552 13553 13555
spec 13539 2742 13556
= 13554 13553
= 13398 1
imp 13559 13537
spec 120 13554 3218
spec 13560 13553 13561
+ 122 122
+ 51 13563
+ 51 13564
= 1 13512
= 13512 1
* 3577 2374
* 3577 2039
= 13569 1
+ 2374 2374
+ 2039 2039
= 13572 1
+ 122 2374
+ 51 13574
+ 137 2039
+ 51 13576
= 13577 226
+ 137 226
+ 51 138
= 13579 13580
+ 374 8
+ 5 2377
= 13582 13583
all 13584
spec 34 122 3218
spec 13585 51 13586
spec 13581 122 13587
refl 13575
law 13589
subst 13578 13574 13564 13588 13590
+ 2039 1
= 13592 13580
spec 4728 122 4729
spec 13593 2374 13594
subst 13573 13575 13565 13591 13595
* 51 2374
+ 13597 13597
* 51 2039
+ 13599 13599
= 13600 1
+ 2374 13597
+ 2039 13599
= 13603 13592
= 13599 1
* 51 122
+ 5322 13606
* 51 137
+ 5322 13608
= 13609 1
+ 51 13606
+ 51 13608
= 13612 226
spec 56 122 3218
refl 13611
law 13615
subst 13613 13606 122 13614 13616
+ 1 13608
= 13609 13618
refl 13607
law 13620
subst 13619 5322 51 5333 13621
subst 13610 13611 2374 13617 13622
spec 5340 122 5346
subst 13605 13607 2374 13623 13624
refl 13602
law 13626
subst 13604 13597 2374 13625 13627
+ 1 13599
= 13600 13629
refl 13598
law 13631
subst 13630 13597 2374 13625 13632
subst 13601 13602 13571 13628 13633
spec 3601 2374 3607
subst 13570 13598 13571 13634 13635
subst 13570 13571 13565 13596 13636
* 3577 293
* 3577 571
= 13639 3599
refl 13638
law 13641
subst 13640 293 2374 3929 13642
* 1 571
= 13512 13644
refl 13553
law 13646
subst 13645 746 3577 3627 13647
subst 13567 13638 13568 13643 13648
subst 13567 13568 13565 13637 13649
subst 13566 13553 13565 13650 13647
* 2374 3577
* 2039 3577
= 13653 1
+ 3577 13563
+ 3577 1
= 13656 8571
spec 4728 51 4729
spec 13657 13563 13658
* 51 3577
* 122 3577
+ 13660 13661
* 137 3577
+ 13660 13663
= 13664 1
+ 3577 13661
+ 3577 13663
= 13667 13656
= 13663 1
+ 8951 8951
+ 10657 10657
= 13671 1
+ 122 8951
+ 137 10657
= 13674 138
spec 53 122 3218
refl 13673
law 13677
subst 13675 8951 122 13676 13678
+ 1 10657
= 13671 13680
refl 13670
law 13682
subst 13681 8951 122 13676 13683
subst 13672 13673 13563 13679 13684
* 137 226
+ 10657 2407
= 13686 13687
* 374 8
+ 2092 2458
= 13689 13690
all 13691
spec 74 122 3218
spec 13692 51 13693
spec 13688 51 13694
subst 13669 13670 13563 13685 13695
refl 13666
law 13697
subst 13668 13661 13563 13696 13698
+ 1 13663
= 13664 13700
= 13660 1
+ 5322 5322
= 13703 1
+ 51 5322
= 13705 226
refl 13705
law 13707
subst 13706 5322 51 5333 13708
+ 1 5322
= 13703 13710
refl 13703
law 13712
subst 13711 5322 51 5333 13713
subst 13704 13705 3577 13709 13714
spec 5340 51 5346
subst 13702 13703 3577 13715 13716
refl 13662
law 13718
subst 13701 13660 3577 13717 13719
subst 13665 13666 13655 13699 13720
spec 3900 3577 3901
subst 13654 13662 13655 13721 13722
subst 13654 13655 13565 13659 13723
* 2374 746
* 2039 746
= 13726 3898
refl 13725
law 13728
subst 13727 746 3577 3627 13729
* 1 746
= 13398 13731
refl 13554
law 13733
subst 13732 293 2374 3929 13734
subst 13559 13725 13652 13730 13735
subst 13559 13652 13565 13724 13736
subst 13559 13565 13553 13651 13737
mp 13558 13562 13738
mp 13521 13557 13739
+ 2284 1
= 13741 2284
imp 13742 89
all 13743
imp 13744 89
= 13529 3351
imp 13746 89
all 13747
imp 13748 89
+ 3351 1
= 13750 5
imp 13751 89
all 13752
imp 13753 89
imp 13754 13533
imp 13749 13755
* 746 968
+ 13757 1
= 13758 17
imp 13759 89
all 13760
imp 13761 89
= 13758 5
imp 13763 89
all 13764
imp 13765 89
imp 118 13766
imp 13762 13767
all 13768
spec 135 13553 3218
spec 13769 2742 13770
spec 13756 2742 13771
s 2033
* 13773 137
+ 13774 51
+ 13775 1
= 13776 2284
imp 13777 89
all 13778
imp 13779 89
= 13513 13775
imp 13781 89
all 13782
imp 13783 89
* 13773 374
+ 13785 51
= 13529 13786
imp 13787 89
all 13788
imp 13789 89
+ 13786 1
= 13791 5
imp 13792 89
all 13793
imp 13794 89
imp 13795 13533
imp 13790 13796
* 13773 122
+ 13798 51
spec 13769 13799 13770
spec 13797 2742 13800
+ 7866 746
+ 13802 1
= 13803 13775
imp 13804 89
all 13805
imp 13806 89
= 13513 13802
imp 13808 89
all 13809
imp 13810 89
+ 7903 746
= 13529 13812
imp 13813 89
all 13814
imp 13815 89
+ 13812 1
= 13817 5
imp 13818 89
all 13819
imp 13820 89
imp 13821 13533
imp 13816 13822
* 746 122
+ 13824 746
spec 13769 13825 13770
spec 13823 13799 13826
= 13553 13825
imp 13567 13533
spec 120 13553 3218
spec 13829 13825 13830
= 1 13802
= 13802 1
+ 13563 3577
+ 137 137
+ 13835 3577
= 13836 1
+ 51 2374
+ 122 13838
+ 51 2039
+ 137 13840
= 13841 1
spec 13581 2374 13587
subst 13842 13575 13565 13591 13843
+ 122 3577
+ 122 13845
+ 137 3577
+ 137 13847
= 13848 138
= 13847 1
+ 51 3351
+ 51 2324
= 13852 226
refl 13851
law 13854
subst 13853 3351 2374 3910 13855
spec 13581 51 13587
subst 13850 13851 13838 13856 13857
refl 13846
law 13859
subst 13849 13845 13838 13858 13860
+ 13835 1
+ 137 138
= 13862 13863
= 12041 13582
all 13865
spec 23 122 3218
spec 13866 122 13867
spec 13864 3577 13868
subst 13837 13846 13839 13861 13869
subst 13837 13839 13565 13844 13870
+ 13563 746
+ 13835 746
= 13873 13862
refl 13872
law 13875
subst 13874 746 3577 3627 13876
+ 1 746
= 13802 13878
= 7866 1
* 3577 122
* 3577 137
= 13882 1
+ 13606 13606
+ 13608 13608
= 13885 1
+ 122 13606
+ 137 13608
= 13888 138
refl 13887
law 13890
subst 13889 13606 122 13614 13891
= 13885 13618
refl 13884
law 13894
subst 13893 13606 122 13614 13895
subst 13886 13887 13563 13892 13896
spec 3601 122 3607
subst 13883 13884 13563 13897 13898
= 7866 10226
refl 13824
law 13901
subst 13900 746 3577 3627 13902
subst 13880 13881 13563 13899 13903
refl 13825
law 13905
subst 13879 13824 13563 13904 13906
subst 13833 13872 13834 13877 13907
subst 13833 13834 13565 13871 13908
subst 13832 13825 13565 13909 13906
subst 13567 13565 13825 13910 13650
mp 13828 13831 13911
mp 13811 13827 13912
+ 7866 51
+ 7866 13914
+ 13915 1
= 13916 13775
imp 13917 89
all 13918
imp 13919 89
= 13803 13915
imp 13921 89
all 13922
imp 13923 89
+ 7903 51
+ 7903 13925
= 13817 13926
imp 13927 89
all 13928
imp 13929 89
+ 13926 1
= 13931 5
imp 13932 89
all 13933
imp 13934 89
imp 13935 13821
imp 13930 13936
+ 7858 746
+ 13938 1
= 13939 17
imp 13940 89
all 13941
imp 13942 89
= 13939 5
imp 13944 89
all 13945
imp 13946 89
imp 118 13947
imp 13943 13948
all 13949
+ 13824 51
+ 13824 13951
spec 135 13825 3218
spec 13950 13952 13953
spec 13937 13799 13954
= 747 13914
imp 13956 89
all 13957
imp 13958 89
+ 7866 1
= 13960 7866
imp 13961 89
all 13962
imp 13963 89
+ 7903 1
= 13965 7903
imp 13966 89
all 13967
imp 13968 89
+ 7903 5
= 13817 13970
imp 13971 89
all 13972
imp 13973 89
imp 2299 13974
imp 13969 13975
+ 7858 1
= 13977 7858
imp 13978 89
all 13979
imp 13980 89
+ 7858 17
+ 13982 1
+ 7858 5
= 13983 13984
imp 13985 89
all 13986
imp 13987 89
imp 118 13988
imp 13981 13989
all 13990
+ 7895 1
= 13992 122
imp 13993 89
all 13994
imp 13995 89
+ 7895 17
+ 13997 1
= 13998 145
imp 13999 89
all 14000
imp 14001 89
imp 118 14002
imp 13996 14003
all 14004
all 14005
spec 154 13824 3218
spec 14006 13824 14007
spec 13991 746 14008
spec 13976 13951 14009
spec 102 13824 3218
mp 13964 14010 14011
= 13960 13914
imp 14013 89
all 14014
imp 14015 89
= 747 7866
imp 14017 89
all 14018
imp 14019 89
= 747 7903
imp 14021 89
all 14022
imp 14023 89
= 13965 5
imp 14025 89
all 14026
imp 14027 89
imp 14028 2299
imp 14024 14029
imp 118 2299
imp 2022 14031
all 14032
spec 135 746 3218
spec 14033 13824 14034
spec 14030 13951 14035
* 746 51
+ 14037 1
= 14038 7866
imp 14039 89
all 14040
imp 14041 89
= 747 14037
imp 14043 89
all 14044
imp 14045 89
= 14038 5
imp 14047 89
all 14048
imp 14049 89
imp 14050 2299
imp 14046 14051
spec 14033 14037 14034
spec 14052 13824 14053
= 746 14037
= 746 1
imp 14056 2299
spec 120 746 3218
spec 14057 14037 14058
= 1 14037
= 14037 1
* 3577 51
= 14062 1
spec 3601 51 3607
subst 14063 13703 3577 13715 14064
= 14037 52
refl 14037
law 14067
subst 14066 746 3577 3627 14068
subst 14061 14062 3577 14065 14069
subst 14060 14037 3577 14070 14068
subst 14056 3577 14037 14071 3627
mp 14055 14059 14072
mp 14046 14054 14073
= 14038 7903
imp 14075 89
all 14076
imp 14077 89
imp 14028 14050
imp 14078 14079
= 14038 17
imp 14081 89
all 14082
imp 14083 89
imp 118 14050
imp 14084 14085
all 14086
spec 135 14037 3218
spec 14087 13824 14088
spec 14080 13824 14089
= 747 746
imp 14091 89
all 14092
imp 14093 89
= 14038 1987
imp 14095 89
all 14096
imp 14097 89
imp 239 14098
imp 14094 14099
+ 7756 1
= 14101 1987
imp 14102 89
all 14103
imp 14104 89
imp 118 14105
imp 14094 14106
all 14107
= 14101 158
imp 14109 89
all 14110
imp 14111 89
imp 118 14112
imp 2018 14113
all 14114
all 14115
spec 167 746 3218
spec 14116 746 14117
spec 14108 51 14118
spec 14100 122 14119
spec 102 746 3218
mp 14094 14120 14121
spec 5082 122 5087
mp 5080 14123 5089
mp 2272 14124 3218
mp 369 14122 14125
mp 14042 14090 14126
= 13824 13824
imp 13880 14028
spec 120 13824 3218
spec 14129 13824 14130
mp 14128 14131 13902
mp 13964 14127 14132
mp 14042 14074 14133
mp 14020 14036 14134
= 13951 13951
spec 14014 51 3218
refl 13951
law 14138
mp 14136 14137 14139
intro 14140
mp 14016 14135 14141
mp 13959 14012 14142
mp 13924 13955 14143
= 13952 13799
= 13915 1
imp 14146 13935
spec 120 13952 3218
spec 14147 13799 14148
+ 122 13563
+ 122 14150
+ 51 14151
= 1 13775
= 13775 1
+ 14151 51
+ 137 13835
+ 137 14156
+ 14157 51
= 14158 1
+ 51 14150
+ 122 14160
spec 13581 14150 13587
+ 14150 51
+ 122 14163
+ 14156 51
+ 137 14165
= 14166 138
= 14165 1
+ 122 13564
spec 13581 13563 13587
+ 13563 51
+ 122 14171
+ 13835 51
+ 137 14173
= 14174 138
= 14173 1
+ 122 3351
+ 137 2324
= 14178 138
refl 14177
law 14180
subst 14179 3351 2374 3910 14181
spec 13864 51 13868
subst 14176 14177 13574 14182 14183
subst 14176 13574 13564 13588 14184
refl 14172
law 14186
subst 14175 14171 13564 14185 14187
+ 14156 1
+ 137 13862
= 14189 14190
spec 13866 13563 13867
spec 14191 51 14192
subst 14168 14172 14169 14188 14193
subst 14168 14169 14160 14170 14194
refl 14164
law 14196
subst 14167 14163 14160 14195 14197
+ 14157 1
+ 137 14189
= 14199 14200
spec 13866 14150 13867
spec 14201 51 14202
subst 14159 14164 14161 14198 14203
subst 14159 14161 14152 14162 14204
= 13775 4865
= 13774 1
+ 51 3577
+ 51 14208
* 14209 122
* 14209 137
= 14211 1
* 14208 122
+ 13606 14213
* 14208 137
+ 13608 14215
= 14216 1
+ 122 14213
+ 137 14215
= 14219 138
= 14215 1
+ 13606 13881
+ 13608 13882
= 14223 1
+ 122 13881
+ 137 13882
= 14226 138
refl 14225
law 14228
subst 14227 13881 13563 13899 14229
+ 1 13882
= 14223 14231
refl 14222
law 14233
subst 14232 13606 122 13614 14234
subst 14224 14225 14150 14230 14235
* 14208 1
+ 55 3599
= 14237 14238
spec 3605 3577 3606
spec 14239 122 14240
subst 14221 14222 14150 14236 14241
refl 14218
law 14243
subst 14220 14213 14150 14242 14244
+ 1 14215
= 14216 14246
refl 14214
law 14248
subst 14247 13606 122 13614 14249
subst 14217 14218 14151 14245 14250
* 14209 1
+ 55 14237
= 14252 14253
spec 3605 14208 3606
spec 14254 122 14255
subst 14212 14214 14151 14251 14256
= 13774 10226
= 13773 1
+ 14208 51
= 14260 1
+ 3577 51
+ 51 14262
= 14263 226
spec 13657 51 13658
refl 14263
law 14266
subst 14264 14262 14208 14265 14267
+ 14208 1
+ 51 13656
= 14269 14270
spec 4728 3577 4729
spec 14271 51 14272
subst 14261 14263 14209 14268 14273
s 14208
= 1 14260
+ 14208 0
s 14277
= 14278 203
add0 14208
law 14280
refl 14278
law 14282
subst 14279 14277 14208 14281 14283
addS 14208 0
law 14285
subst 14261 14278 14275 14284 14286
refl 14260
law 14288
subst 14276 14260 14275 14287 14289
= 13773 203
= 2033 1
s 3577
= 1 14262
= 14262 1
+ 3577 0
s 14296
= 14297 203
add0 3577
law 14299
refl 14297
law 14301
subst 14298 14296 3577 14300 14302
addS 3577 0
law 14304
subst 14295 14297 14293 14303 14305
refl 14262
law 14307
subst 14294 14262 14293 14306 14308
= 2033 203
refl 2033
law 14311
subst 14310 746 3577 3627 14312
subst 14292 14293 14262 14309 14313
subst 14292 14262 14208 14265 14314
refl 13773
law 14316
subst 14291 2033 14208 14315 14317
subst 14259 14275 14260 14290 14318
subst 14259 14260 14209 14274 14319
refl 13798
law 14321
subst 14258 13773 14209 14320 14322
subst 14207 14210 14151 14257 14323
refl 13799
law 14325
subst 14206 13798 14151 14324 14326
subst 14154 14155 14152 14205 14327
subst 14153 13799 14152 14328 14326
+ 13563 13564
+ 51 13835
+ 13835 14331
= 14332 1
+ 122 14169
+ 137 14331
+ 137 14335
= 14336 138
refl 14334
law 14338
subst 14337 14169 14160 14170 14339
spec 13864 13564 13868
subst 14333 14334 14161 14340 14341
subst 14333 14161 14152 14162 14342
+ 13563 13951
+ 13835 13914
= 14345 13862
= 13914 1
= 13914 4865
subst 14348 13824 13563 13904 14139
subst 14347 14171 13564 14185 14349
refl 14344
law 14351
subst 14346 13951 13564 14350 14352
+ 1 13914
= 13915 14354
refl 13952
law 14356
subst 14355 13824 13563 13904 14357
subst 14146 14344 14330 14353 14358
subst 14146 14330 14152 14343 14359
subst 14146 14152 13799 14329 14360
mp 14145 14149 14361
mp 13920 14144 14362
mp 13807 13913 14363
mp 13784 13801 14364
= 226 51
imp 14366 89
all 14367
imp 14368 89
+ 13774 1
= 14370 17
imp 14371 89
all 14372
imp 14373 89
+ 13785 1
= 14375 122
imp 14376 89
all 14377
imp 14378 89
= 13791 145
imp 14380 89
all 14381
imp 14382 89
imp 239 14383
imp 14379 14384
* 13773 522
+ 14386 1
= 14387 137
imp 14388 89
all 14389
imp 14390 89
+ 14386 17
+ 14392 1
= 14393 4856
imp 14394 89
all 14395
imp 14396 89
imp 118 14397
imp 14391 14398
all 14399
* 13773 529
+ 14401 1
= 14402 122
imp 14403 89
all 14404
imp 14405 89
+ 14401 17
+ 14407 1
= 14408 145
imp 14409 89
all 14410
imp 14411 89
imp 118 14412
imp 14406 14413
all 14414
all 14415
spec 154 13798 3218
spec 14416 5 14417
spec 14400 51 14418
spec 14385 51 14419
* 7233 137
+ 14421 1
= 14422 17
imp 14423 89
all 14424
imp 14425 89
= 14370 14421
imp 14427 89
all 14428
imp 14429 89
* 7150 374
= 14375 14431
imp 14432 89
all 14433
imp 14434 89
+ 14431 1
= 14436 5
imp 14437 89
all 14438
imp 14439 89
= 14375 5
imp 14441 89
all 14442
imp 14443 89
imp 14440 14444
imp 14435 14445
= 14387 17
imp 14447 89
all 14448
imp 14449 89
= 14387 5
imp 14451 89
all 14452
imp 14453 89
imp 118 14454
imp 14450 14455
all 14456
* 2238 122
spec 135 13798 3218
spec 14457 14458 14459
spec 14446 5 14460
* 7866 746
+ 14462 1
= 14463 14421
imp 14464 89
all 14465
imp 14466 89
= 14370 14462
imp 14468 89
all 14469
imp 14470 89
* 7903 746
= 14375 14472
imp 14473 89
all 14474
imp 14475 89
+ 14472 1
= 14477 5
imp 14478 89
all 14479
imp 14480 89
imp 14481 14444
imp 14476 14482
* 13824 746
spec 14457 14484 14459
spec 14483 14458 14485
= 13798 14484
imp 14207 14444
spec 120 13798 3218
spec 14488 14484 14489
= 1 14462
= 14462 1
* 13563 3577
* 13835 3577
= 14494 1
+ 13563 13563
spec 13864 13563 13868
+ 13661 13661
+ 13663 13663
= 14499 1
+ 13563 13661
+ 13835 13663
= 14502 13862
refl 14501
law 14504
subst 14503 13661 13563 13696 14505
= 14499 13700
refl 14498
law 14508
subst 14507 13661 13563 13696 14509
subst 14500 14501 14496 14506 14510
* 13835 1
+ 2407 2407
= 14512 14513
* 485 1
+ 2458 59
= 14515 14516
all 14517
spec 80 122 3218
spec 14518 122 14519
spec 14514 3577 14520
subst 14495 14498 14496 14511 14521
subst 14495 14496 14151 14497 14522
* 13563 746
* 13835 746
= 14525 14512
refl 14524
law 14527
subst 14526 746 3577 3627 14528
= 14462 13731
refl 14484
law 14531
subst 14530 13824 13563 13904 14532
subst 14492 14524 14493 14529 14533
subst 14492 14493 14151 14523 14534
subst 14491 14484 14151 14535 14532
subst 14207 14151 14484 14536 14324
mp 14487 14490 14537
mp 14471 14486 14538
= 14422 14421
imp 14540 89
all 14541
imp 14542 89
= 14477 14431
imp 14544 89
all 14545
imp 14546 89
imp 14440 14481
imp 14547 14548
* 7858 746
+ 14550 1
= 14551 17
imp 14552 89
all 14553
imp 14554 89
= 14551 5
imp 14556 89
all 14557
imp 14558 89
imp 118 14559
imp 14555 14560
all 14561
spec 135 14484 3218
spec 14562 14458 14563
spec 14549 14458 14564
= 13960 7233
imp 14566 89
all 14567
imp 14568 89
= 13965 7150
imp 14570 89
all 14571
imp 14572 89
* 7150 5
= 14477 14574
imp 14575 89
all 14576
imp 14577 89
imp 2299 14578
imp 14573 14579
= 13977 3374
imp 14581 89
all 14582
imp 14583 89
* 7858 17
+ 14585 1
* 3374 5
= 14586 14587
imp 14588 89
all 14589
imp 14590 89
imp 118 14591
imp 14584 14592
all 14593
* 7895 17
+ 14595 1
= 14596 158
imp 14597 89
all 14598
imp 14599 89
imp 118 14600
imp 13996 14601
all 14602
all 14603
spec 167 13824 3218
spec 14604 2238 14605
spec 14594 746 14606
spec 14580 122 14607
= 13965 2092
imp 14609 89
all 14610
imp 14611 89
imp 12118 14612
imp 2373 14613
= 14101 2520
imp 14615 89
all 14616
imp 14617 89
imp 118 14618
imp 2032 14619
all 14620
spec 14116 122 14117
spec 14621 122 14622
spec 14614 122 14623
mp 2272 14624 3218
spec 102 122 3218
mp 13240 14625 14626
mp 14569 14608 14627
mp 2272 14628 3218
mp 14467 14565 14629
= 14458 14458
= 14421 1
imp 14632 14440
spec 120 14458 3218
spec 14633 14458 14634
refl 14458
law 14636
mp 14631 14635 14637
mp 14543 14630 14638
mp 14467 14539 14639
mp 14430 14461 14640
= 179 2033
imp 14642 89
all 14643
imp 14644 89
imp 14645 1103
all 14646
all 14647
* 3374 522
s 14649
+ 14650 1
* 13773 5
s 14652
= 14651 14653
imp 14654 89
all 14655
imp 14656 89
* 1 14653
+ 14658 14649
= 17 14659
imp 14660 89
all 14661
imp 14662 89
imp 14663 89
imp 14657 14664
imp 14665 89
imp 14666 89
imp 14648 14667
imp 14668 89
imp 14669 89
imp 759 14670
imp 14671 89
imp 14672 89
all 14673
imp 14674 89
imp 14675 89
all 14676
imp 14677 89
imp 14645 1533
all 14679
all 14680
* 6003 529
s 14682
+ 14683 1
= 14684 14653
imp 14685 89
all 14686
imp 14687 89
+ 14658 14682
= 17 14689
imp 14690 89
all 14691
imp 14692 89
imp 14693 89
imp 14688 14694
imp 14695 89
imp 14696 89
imp 14681 14697
imp 14698 89
imp 14699 89
imp 759 14700
imp 14701 89
imp 14702 89
all 14703
imp 14704 89
imp 14705 89
all 14706
imp 14707 89
imp 1560 14440
imp 14708 14709
imp 2038 14710
imp 1970 14711
imp 14645 784
all 14713
all 14714
= 572 14653
imp 14716 89
all 14717
imp 14718 89
+ 14658 137
= 17 14720
imp 14721 89
all 14722
imp 14723 89
imp 14724 89
imp 14719 14725
imp 14726 89
imp 14727 89
imp 14715 14728
imp 14729 89
imp 14730 89
imp 759 14731
imp 14732 89
imp 14733 89
all 14734
imp 14735 89
imp 14736 89
all 14737
imp 14738 89
imp 9260 118
imp 14739 14740
imp 2311 14741
imp 1774 14742
all 14743
imp 14645 1331
all 14745
all 14746
imp 14747 14728
imp 14748 89
imp 14749 89
imp 759 14750
imp 14751 89
imp 14752 89
all 14753
imp 14754 89
imp 14755 89
all 14756
imp 14757 89
imp 1345 118
imp 14758 14759
imp 2276 14760
imp 1710 14761
all 14762
all 14763
imp 1517 1181
all 14765
all 14766
imp 14767 1947
imp 14768 89
imp 14769 89
imp 759 14770
imp 14771 89
imp 14772 89
all 14773
imp 14774 89
imp 14775 89
all 14776
imp 14777 89
imp 1195 118
imp 14778 14779
imp 142 14780
imp 3151 14781
all 14782
all 14783
all 14784
spec 1978 122 3218
spec 14785 2033 14786
spec 14764 17 14787
spec 14744 14458 14788
spec 14712 5 14789
mp 369 14790 14125
mp 2276 14791 3218
imp 2234 1103
all 14793
all 14794
s 3374
+ 14796 1
= 14797 2242
imp 14798 89
all 14799
imp 14800 89
+ 2247 3374
= 17 14802
imp 14803 89
all 14804
imp 14805 89
imp 14806 89
imp 14801 14807
imp 14808 89
imp 14809 89
imp 14795 14810
imp 14811 89
imp 14812 89
imp 759 14813
imp 14814 89
imp 14815 89
all 14816
imp 14817 89
imp 14818 89
all 14819
imp 14820 89
imp 2234 1533
all 14822
all 14823
imp 14824 4627
imp 14825 89
imp 14826 89
imp 759 14827
imp 14828 89
imp 14829 89
all 14830
imp 14831 89
imp 14832 89
all 14833
imp 14834 89
s 10315
+ 14836 1
= 14837 14653
imp 14838 89
all 14839
imp 14840 89
+ 14658 10315
= 17 14842
imp 14843 89
all 14844
imp 14845 89
imp 14846 89
imp 14841 14847
imp 14848 89
imp 14849 89
imp 14681 14850
imp 14851 89
imp 14852 89
imp 759 14853
imp 14854 89
imp 14855 89
all 14856
imp 14857 89
imp 14858 89
all 14859
imp 14860 89
imp 14835 14861
imp 693 784
all 14863
all 14864
imp 14865 956
imp 14866 89
imp 14867 89
imp 759 14868
imp 14869 89
imp 14870 89
all 14871
imp 14872 89
imp 14873 89
all 14874
imp 14875 89
imp 972 784
all 14877
all 14878
= 7551 981
imp 14880 89
all 14881
imp 14882 89
+ 986 7549
= 17 14884
imp 14885 89
all 14886
imp 14887 89
imp 14888 89
imp 14883 14889
imp 14890 89
imp 14891 89
imp 14879 14892
imp 14893 89
imp 14894 89
imp 759 14895
imp 14896 89
imp 14897 89
all 14898
imp 14899 89
imp 14900 89
all 14901
imp 14902 89
imp 14876 14903
all 14904
spec 1009 122 3218
spec 14905 746 14906
spec 14862 2238 14907
spec 2267 122 3218
mp 14821 14908 14909
mp 14678 14792 14910
mp 1613 14911 3218
mp 14426 14641 14912
mp 14374 14420 14913
spec 102 51 3218
mp 14369 14914 14915
mp 13780 14365 14916
mp 13517 13772 14917
= 2742 2742
imp 3271 13754
spec 120 2742 3218
spec 14920 2742 14921
mp 14919 14922 3348
mp 13745 14918 14923
mp 13517 13740 14924
mp 13403 13511 14925
intro 14926
intro 14927
intro 14928
intro 14929
gen 14930
gen 14931
gen 14932
gen 14933
mp 2307 13397 14934
intro 14935
imp 1983 1389
all 14937
all 14938
imp 14939 2002
imp 14940 89
imp 14941 89
imp 759 14942
imp 14943 89
imp 14944 89
all 14945
imp 14946 89
imp 14947 89
all 14948
imp 14949 89
imp 2234 1389
all 14951
all 14952
s 9893
+ 14954 1
= 14955 2242
imp 14956 89
all 14957
imp 14958 89
+ 2247 9893
= 17 14960
imp 14961 89
all 14962
imp 14963 89
imp 14964 89
imp 14959 14965
imp 14966 89
imp 14967 89
imp 14953 14968
imp 14969 89
imp 14970 89
imp 759 14971
imp 14972 89
imp 14973 89
all 14974
imp 14975 89
imp 14976 89
all 14977
imp 14978 89
imp 14950 14979
spec 1009 1 3218
spec 1008 51 14981
spec 14980 1 14982
spec 2013 1 3218
mp 2013 14983 14984
gen 14985
mp 2268 14936 14986
intro 14987
all 1264
imp 14989 89
= 1275 358
imp 14991 89
all 14992
imp 14993 89
= 157 1230
imp 14995 89
all 14996
imp 14997 89
+ 1230 1
= 14999 5
imp 15000 89
all 15001
imp 15002 89
= 157 5
imp 15004 89
all 15005
imp 15006 89
imp 15003 15007
imp 14998 15008
= 12694 17
imp 15010 89
all 15011
imp 15012 89
= 12694 5
imp 15014 89
all 15015
imp 15016 89
imp 118 15017
imp 15013 15018
all 15019
spec 135 70 3218
spec 15020 69 15021
spec 15009 122 15022
= 4966 2092
imp 15024 89
all 15025
imp 15026 89
imp 118 15027
imp 12218 15028
all 15029
= 2042 122
imp 15031 89
all 15032
imp 15033 89
= 1776 158
imp 15035 89
all 15036
imp 15037 89
imp 118 15038
imp 15034 15039
all 15040
all 15041
spec 167 17 3218
spec 15042 17 15043
spec 15030 1 15044
spec 13246 5 15045
spec 102 17 3218
mp 13230 15046 15047
mp 214 15048 3218
mp 14994 15023 15049
imp 1241 89
all 15051
imp 15052 89
imp 369 15053
imp 15054 89
imp 4949 15055
imp 15056 89
all 1239
imp 15058 89
imp 15057 15059
= 1293 522
imp 15061 89
imp 433 15062
imp 15063 89
imp 15064 89
all 15065
imp 15066 89
imp 235 15067
imp 15068 89
imp 2181 15069
imp 15070 89
all 15062
imp 15072 89
imp 15071 15073
all 15074
spec 2190 122 3218
spec 15075 17 15076
spec 15060 5 15077
mp 1273 15078 3218
mp 14990 15050 15079
intro 15080
mp 2220 3218 15081
= 572 137
imp 15083 89
all 15084
imp 15085 89
spec 191 122 3218
= 572 158
imp 15088 89
all 15089
imp 15090 89
= 2055 156
imp 15092 89
all 15093
imp 15094 89
= 2055 5
imp 15096 89
all 15097
imp 15098 89
imp 15007 15099
imp 15095 15100
= 1731 17
imp 15102 89
all 15103
imp 15104 89
imp 118 12877
imp 15105 15106
all 15107
spec 135 293 3218
spec 15108 70 15109
spec 15101 122 15110
* 122 178
+ 15112 1
= 15113 158
imp 15114 89
all 15115
imp 15116 89
= 572 15112
imp 15118 89
all 15119
imp 15120 89
* 137 293
= 2055 15122
imp 15123 89
all 15124
imp 15125 89
+ 15122 1
= 15127 5
imp 15128 89
all 15129
imp 15130 89
imp 15131 15099
imp 15126 15132
spec 15108 2208 15109
spec 15133 70 15134
* 137 6
= 2055 15136
imp 15137 89
all 15138
imp 15139 89
imp 15057 15140
imp 369 15141
= 1731 2208
imp 15143 89
all 15144
imp 15145 89
imp 15071 15146
imp 235 15147
all 15148
spec 2216 122 3218
spec 15149 17 15150
spec 15142 5 15151
mp 503 15152 3218
mp 1273 15153 3218
mp 15121 15135 15154
= 675 5
imp 15156 89
all 15157
imp 15158 89
= 15127 1236
imp 15160 89
all 15161
imp 15162 89
imp 15159 15163
imp 13240 15164
spec 15030 6 15044
spec 15165 1 15166
mp 13230 15167 15047
imp 214 89
spec 569 1 3218
spec 568 5 15170
mp 15169 15171 3218
mp 196 15168 15172
mp 15117 15155 15173
mp 15091 15111 15174
mp 2219 15175 3218
mp 15086 15087 15176
intro 15177
dne 15178
intro 15179
mp 2221 15082 15180
intro 15181
intro 15182
intro 15183
gen 15184
gen 15185
gen 15186
gen 15187
mp 2230 14988 15188
intro 15189
mp 2182 3218 3218
intro 15191
intro 15192
mp 2184 3218 15193
intro 15194
dne 15195
mp 235 15196 3218
+ 5 358
s 15198
+ 15199 1
= 15200 15112
imp 15201 89
all 15202
imp 15203 89
= 572 15199
imp 15205 89
all 15206
imp 15207 89
+ 17 1230
s 15209
= 2055 15210
imp 15211 89
all 15212
imp 15213 89
+ 15210 1
= 15215 5
imp 15216 89
all 15217
imp 15218 89
imp 15219 15099
imp 15214 15220
+ 1 69
s 15222
spec 15108 15223 15109
spec 15221 2208 15224
= 293 15223
imp 3906 15099
spec 120 293 3218
spec 15227 15223 15228
= 571 203
= 455 1
+ 1 10082
= 1 15198
= 15198 8
refl 15222
law 15235
subst 15234 69 10082 10094 15236
subst 15233 15222 15232 15237 15236
+ 10082 1
+ 2617 1
+ 1 2617
= 15240 15241
spec 15 10082 3218
spec 15242 1 15243
= 455 13
refl 1293
law 15246
subst 15245 69 10082 10094 15247
subst 15231 15239 15232 15244 15248
subst 15231 15232 15222 15238 15249
= 1 455
subst 15251 1293 122 3218 15247
subst 5061 1293 15222 15250 15252
subst 15230 122 15222 15253 3939
mp 15226 15229 15254
mp 15208 15225 15255
+ 122 358
+ 15257 1
= 15258 15112
imp 15259 89
all 15260
imp 15261 89
= 15200 15257
imp 15263 89
all 15264
imp 15265 89
+ 137 1230
= 15215 15267
imp 15268 89
all 15269
imp 15270 89
+ 15267 1
= 15272 5
imp 15273 89
all 15274
imp 15275 89
imp 15276 15219
imp 15271 15277
+ 122 9692
s 15279
+ 15280 1
= 15281 17
imp 15282 89
all 15283
imp 15284 89
= 15281 5
imp 15286 89
all 15287
imp 15288 89
imp 118 15289
imp 15285 15290
all 15291
+ 17 69
spec 135 15223 3218
spec 15292 15293 15294
spec 15278 2208 15295
= 1262 358
imp 15297 89
all 15298
imp 15299 89
= 179 137
imp 15301 89
all 15302
imp 15303 89
= 15215 4856
imp 15305 89
all 15306
imp 15307 89
imp 15003 15308
imp 15304 15309
s 2490
+ 15311 1
= 15312 485
imp 15313 89
all 15314
imp 15315 89
imp 118 15316
imp 1229 15317
all 15318
spec 2206 1 3218
spec 2205 17 15320
spec 15319 69 15321
spec 15310 69 15322
mp 433 15323 3218
spec 102 69 3218
mp 15300 15324 15325
mp 15266 15296 15326
= 15293 2208
= 15257 1
imp 15329 15276
spec 120 15293 3218
spec 15330 2208 15331
+ 10082 17
= 1 15112
= 15112 1
* 17 2080
* 122 1759
= 15337 1
+ 17 10082
spec 4707 10082 4708
+ 13152 69
+ 8951 358
= 15342 1
= 15257 123
refl 15293
law 15345
subst 15344 69 10082 10094 15346
+ 1 358
= 15342 15348
spec 53 17 3218
refl 15341
law 15351
subst 15349 13152 17 15350 15352
subst 15343 15293 15339 15347 15353
* 122 226
+ 8951 248
= 15355 15356
spec 10042 51 10043
spec 15357 5 15358
subst 15338 15341 15339 15354 15359
subst 15338 15339 15333 15340 15360
= 15112 248
= 178 1
= 10689 203
refl 8651
law 15365
subst 15364 8650 5 8849 15366
addS 5 0
law 15368
subst 3271 8651 6 15367 15369
subst 3270 2742 6 15370 3348
subst 15363 2742 2080 3345 15371
refl 2208
law 15373
subst 15362 6 2080 15372 15374
subst 15335 15336 15333 15361 15375
subst 15334 2208 15333 15376 15374
subst 15329 15339 15333 15340 15347
subst 15329 15333 2208 15377 15378
mp 15328 15332 15379
mp 15262 15327 15380
mp 15204 15256 15381
intro 15382
mp 1294 3218 3218
intro 15384
intro 15385
mp 1296 3218 15386
intro 15387
dne 15388
mp 1294 15383 15389
intro 15390
mp 433 3218 3218
intro 15392
intro 15393
mp 1296 3218 15394
intro 15395
dne 15396
mp 433 15391 15397
intro 15398
mp 1297 15399 3218
mp 15121 3218 15400
intro 15401
gen 15402
mp 2122 15197 15403
intro 15404
dne 15405
intro 15406
intro 15407
gen 15408
gen 15409
gen 15410
mp 2217 15190 15411
intro 15412
+ 571 17
+ 15414 1
= 15415 145
imp 15416 89
all 15417
imp 15418 89
= 2197 15414
imp 15420 89
all 15421
imp 15422 89
s 2540
+ 15424 1
+ 573 122
= 15425 15426
imp 15427 89
all 15428
imp 15429 89
+ 15426 1
= 15431 5
imp 15432 89
all 15433
imp 15434 89
= 15425 5
imp 15436 89
all 15437
imp 15438 89
imp 15435 15439
imp 15430 15440
+ 1912 1
= 15442 17
imp 15443 89
all 15444
imp 15445 89
= 15442 5
imp 15447 89
all 15448
imp 15449 89
imp 118 15450
imp 15446 15451
all 15452
+ 293 5
s 145
spec 135 15455 3218
spec 15453 15454 15456
spec 15441 25 15457
= 15455 15454
= 2196 1
imp 15460 15439
spec 120 15455 3218
spec 15461 15454 15462
= 1 15414
s 138
= 572 15465
spec 11 122 3218
spec 15466 5 15467
refl 15454
law 15469
subst 15464 15454 15455 15468 15470
mp 15459 15463 15471
mp 15423 15458 15472
= 2055 137
imp 15474 89
all 15475
imp 15476 89
= 15431 4856
imp 15478 89
all 15479
imp 15480 89
imp 131 15481
imp 15477 15482
= 1731 374
imp 15484 89
all 15485
imp 15486 89
+ 968 17
+ 15488 1
= 15489 485
imp 15490 89
all 15491
imp 15492 89
imp 118 15493
imp 15487 15494
all 15495
= 2889 122
imp 15497 89
all 15498
imp 15499 89
+ 1620 17
+ 15501 1
= 15502 145
imp 15503 89
all 15504
imp 15505 89
imp 118 15506
imp 15500 15507
all 15508
all 15509
spec 154 293 3218
spec 15510 17 15511
spec 15496 5 15512
spec 15483 1 15513
mp 2195 15514 3218
mp 118 15515 3218
mp 15419 15473 15516
intro 15517
intro 15518
gen 15519
gen 15520
gen 15521
gen 15522
mp 2207 15413 15523
intro 15524
imp 2143 89
all 15526
imp 1256 5111
= 2151 374
imp 15529 89
all 15530
imp 15531 89
imp 15532 89
imp 389 15533
imp 15534 89
imp 235 15535
imp 15536 89
imp 15528 15537
imp 15538 89
imp 15539 89
all 15540
imp 15541 89
spec 2166 17 3218
spec 15542 5 15543
spec 1264 1 3218
imp 2382 1255
= 14999 374
imp 15547 89
imp 1164 15548
imp 15549 89
imp 15550 89
all 15551
imp 15552 89
imp 369 15553
imp 15554 89
imp 15546 15555
imp 15556 89
imp 2382 5111
+ 2407 5
= 15559 374
imp 15560 89
all 15561
imp 15562 89
imp 15563 89
imp 1261 15564
imp 15565 89
imp 369 15566
imp 15567 89
imp 15558 15568
imp 15569 89
imp 15570 1263
imp 15557 15571
= 4966 522
imp 15573 89
imp 1031 15574
imp 15575 89
imp 15576 89
all 15577
imp 15578 89
imp 1970 15579
imp 15580 89
imp 4964 15581
imp 15582 89
imp 2047 5602
+ 2458 5
= 15585 522
imp 15586 89
all 15587
imp 15588 89
imp 15589 89
imp 1164 15590
imp 15591 89
imp 1970 15592
imp 15593 89
imp 15584 15594
imp 15595 89
imp 15596 1238
imp 15583 15597
all 15598
= 1262 529
imp 15600 89
imp 1261 15601
imp 15602 89
imp 15603 89
all 15604
imp 15605 89
imp 503 15606
imp 15607 89
imp 1257 15608
imp 15609 89
imp 1255 3375
= 2132 529
imp 15612 89
all 15613
imp 15614 89
imp 15615 89
imp 433 15616
imp 15617 89
imp 503 15618
imp 15619 89
imp 15611 15620
imp 15621 89
imp 15622 15061
imp 15610 15623
all 15624
all 15625
spec 2179 122 3218
spec 15626 17 15627
spec 15599 5 15628
spec 15572 1 15629
mp 1273 15630 3218
mp 2143 15631 3218
mp 1294 15545 15632
intro 15633
mp 14990 3218 15634
intro 15635
gen 15636
mp 15527 15544 15637
intro 15638
dne 15639
intro 15640
gen 15641
gen 15642
gen 15643
mp 2191 15525 15644
intro 15645
imp 1255 89
imp 15570 1266
imp 15557 15648
imp 369 15649
imp 15596 1241
imp 15583 15651
imp 1970 15652
all 15653
imp 15622 15064
imp 15610 15655
imp 503 15656
all 15657
all 15658
spec 2173 122 3218
spec 15659 17 15660
spec 15654 5 15661
spec 15650 1 15662
= 0 17
imp 15664 89
= 2 122
imp 15666 89
all 15667
imp 15668 89
spec 12793 17 12794
spec 107 17 3218
mp 15669 15670 15671
subst 201 0 17 3218 12799
mp 1255 3218 15673
intro 15674
mp 15665 15672 15675
mp 503 15663 15676
mp 1273 15677 3218
mp 2143 15678 3218
mp 1296 15679 15386
intro 15680
dne 15681
mp 1294 3218 15682
intro 15683
mp 2131 3218 3218
intro 15685
intro 15686
mp 2142 3218 15687
intro 15688
dne 15689
mp 1255 15690 3218
spec 3 1 3218
= 358 1
= 358 7821
refl 69
law 15695
subst 15694 17 0 3218 15696
subst 15693 12829 0 12842 15697
subst 15245 69 0 15698 15247
subst 15231 2 1 15692 15699
subst 15231 1 122 15691 15700
mp 1294 3218 15701
intro 15702
mp 15647 15684 15703
intro 15704
dne 15705
intro 15706
intro 15707
gen 15708
gen 15709
gen 15710
gen 15711
mp 2180 15646 15712
intro 15713
mp 1270 3218 3218
intro 15715
intro 15716
mp 1272 3218 15717
intro 15718
dne 15719
mp 503 15720 3218
= 455 137
imp 15722 89
imp 15304 15723
imp 15724 89
+ 2407 17
= 15726 374
imp 15727 89
all 15728
imp 15729 89
imp 15730 89
imp 15304 15731
imp 15732 89
imp 1229 15728
imp 15734 89
+ 9692 1
= 15736 522
imp 15737 89
imp 1031 15738
imp 15739 89
= 5 17
imp 15741 89
imp 12446 15742
+ 1230 5
= 15744 374
imp 15745 89
imp 521 15746
imp 15747 89
= 675 522
imp 15749 89
all 15750
imp 15751 89
+ 9692 17
= 15753 522
imp 15754 89
imp 15752 15755
imp 15756 89
= 2093 522
imp 15758 89
imp 1031 15759
imp 15760 89
= 137 5
imp 15762 1244
imp 15763 89
imp 15761 15764
imp 15757 15765
= 572 529
imp 15767 89
all 15768
imp 15769 89
+ 2952 122
= 15771 529
imp 15772 89
imp 15770 15773
imp 15774 89
= 12720 529
imp 15776 89
imp 1457 15777
imp 15778 89
= 374 5
imp 12446 89
imp 15780 15781
imp 15782 89
imp 15779 15783
imp 15775 15784
all 15785
= 675 700
imp 15787 89
all 15788
imp 15789 89
+ 4919 17
= 15791 700
imp 15792 89
imp 15790 15793
imp 15794 89
= 12921 700
imp 15796 89
imp 1803 15797
imp 15798 89
= 522 5
imp 15800 1244
imp 15801 89
imp 15799 15802
imp 15795 15803
all 15804
all 15805
= 675 902
imp 15807 89
all 15808
imp 15809 89
+ 11469 17
= 15811 902
imp 15812 89
imp 15810 15813
imp 15814 89
= 12972 902
imp 15816 89
imp 12495 15817
imp 15818 89
imp 15819 1246
imp 15815 15820
all 15821
all 15822
all 15823
= 1231 764
imp 15825 89
imp 1229 15826
imp 15827 89
= 1237 764
imp 15829 89
imp 1164 15830
imp 15831 89
imp 15832 1246
imp 15828 15833
all 15834
all 15835
all 15836
all 15837
spec 1253 374 3218
spec 15838 137 15839
spec 15824 122 15840
spec 15806 5 15841
spec 15786 1 15842
spec 15766 17 15843
mp 15748 15844 3218
mp 15735 15845 3218
mp 15741 3218 3218
intro 15847
intro 15848
mp 15743 15846 15849
intro 15850
dne 15851
subst 15740 5 17 15852 3218
intro 15853
mp 1229 3218 3218
mp 15727 15855 3218
intro 15856
mp 15735 15854 15857
mp 1235 3218 15858
intro 15859
gen 15860
mp 15729 3218 15861
intro 15862
dne 15863
intro 15864
mp 15730 3218 3218
intro 15866
intro 15867
mp 15732 3218 15868
intro 15869
dne 15870
mp 15730 15865 15871
intro 15872
mp 15304 3218 3218
intro 15874
intro 15875
mp 15732 3218 15876
intro 15877
dne 15878
mp 15304 15873 15879
intro 15880
= 5 137
imp 2382 15882
imp 369 15733
imp 15884 89
imp 15883 15885
mp 15884 3218 3218
intro 15887
intro 15888
mp 15886 3218 15889
intro 15890
dne 15891
mp 369 15892 3218
mp 15733 15881 15893
intro 15894
mp 1263 3218 3218
intro 15896
intro 15897
mp 1265 3218 15898
intro 15899
dne 15900
mp 1263 15895 15901
intro 15902
mp 1261 3218 3218
intro 15904
intro 15905
mp 1265 3218 15906
intro 15907
dne 15908
mp 1261 15903 15909
intro 15910
mp 1266 15911 3218
mp 15725 3218 15912
intro 15913
gen 15914
mp 1268 15721 15915
intro 15916
dne 15917
intro 15918
intro 15919
intro 15920
gen 15921
gen 15922
gen 15923
gen 15924
mp 2174 15714 15925
intro 15926
imp 5034 89
all 15928
imp 15929 89
imp 15930 89
all 15931
imp 15932 89
imp 239 15933
spec 2128 5 3218
spec 15934 1 15935
spec 12793 1 12794
mp 107 15937 12365
subst 201 0 1 3218 12799
mp 201 3218 15939
intro 15940
mp 12791 15938 15941
mp 239 15936 15942
imp 15527 89
imp 15570 89
all 15945
imp 15946 89
spec 15945 1 3218
imp 1266 15570
imp 1241 15596
all 15950
imp 15064 15622
all 15952
all 15953
spec 2147 122 3218
spec 15954 17 15955
spec 15951 5 15956
spec 15949 1 15957
mp 1297 15958 3218
mp 2143 15948 15959
intro 15960
mp 15947 3218 15961
intro 15962
gen 15963
mp 2122 3218 15964
intro 15965
dne 15966
mp 15944 3218 15967
intro 15968
gen 15969
mp 2125 15943 15970
intro 15971
dne 15972
mp 2165 3218 15973
intro 15974
= 5 5
imp 201 15976
+ 59 17
= 15978 17
imp 15979 89
all 15980
imp 15981 89
imp 15982 89
imp 196 15983
imp 15984 89
imp 239 15985
imp 15986 89
imp 15977 15987
imp 15988 89
spec 2163 5 3218
intro 9097
mp 15977 3218 15991
imp 239 12791
spec 199 0 3218
spec 15993 1 15994
mp 239 15995 3218
subst 9107 1 0 3218 9124
mp 12790 15996 15997
intro 15998
dne 15999
intro 16000
mp 15986 15992 16001
intro 16002
mp 15989 15990 16003
intro 16004
mp 2165 3218 16005
intro 16006
mp 202 15975 16007
intro 16008
dne 16009
gen 16010
gen 16011
mp 2167 15927 16012
intro 16013
spec 15993 17 15994
= 226 178
imp 16016 89
all 16017
imp 16018 89
imp 196 239
imp 16019 16020
spec 5085 203 5086
spec 16021 17 16022
imp 107 230
spec 185 0 3218
spec 16024 1 16025
mp 107 16026 12365
mp 230 16023 16027
mp 433 16028 15397
mp 503 16015 16029
mp 15664 16030 12017
intro 16031
dne 16032
intro 16033
mp 2131 3218 16034
mp 433 3218 15397
spec 2134 5 3218
mp 1294 16037 15389
intro 16038
mp 2136 16036 16039
intro 16040
intro 16041
mp 2140 16035 16042
intro 16043
intro 16044
gen 16045
gen 16046
gen 16047
gen 16048
mp 2148 16014 16049
intro 16050
spec 347 1 3218
mp 239 16052 3218
imp 1282 89
all 16054
imp 16055 89
imp 12776 89
all 16057
imp 16058 89
imp 16059 89
all 16060
imp 16061 89
subst 2149 5 203 3218 9097
= 7 178
imp 16064 89
all 16065
imp 16066 89
* 178 1
+ 16068 5
= 16069 137
imp 16070 89
all 16071
imp 16072 89
imp 16073 89
imp 16067 16074
imp 16075 89
imp 16076 89
all 16077
spec 310 1 3218
spec 309 17 16079
= 7 571
imp 16081 89
all 16082
imp 16083 89
+ 2705 1
= 16085 374
imp 16086 89
imp 16084 16087
imp 16088 89
imp 16089 89
all 16090
imp 16091 89
imp 16092 89
all 16093
imp 16094 89
= 2283 522
imp 16096 89
imp 1424 16097
imp 16098 89
imp 16099 89
all 16100
imp 16101 89
imp 16102 89
all 16103
imp 16104 89
spec 16103 1 3218
imp 596 16071
imp 16107 89
spec 16090 5 3218
mp 596 3218 3218
mp 16070 16110 3218
intro 16111
mp 16108 16109 16112
intro 16113
mp 16092 16106 16114
intro 16115
mp 16105 3218 16116
intro 16117
gen 16118
mp 16072 3218 16119
intro 16120
dne 16121
intro 16122
mp 16073 3218 3218
intro 16124
intro 16125
mp 16075 3218 16126
intro 16127
dne 16128
mp 16073 16123 16129
intro 16130
mp 16067 3218 3218
intro 16132
intro 16133
mp 16075 3218 16134
intro 16135
dne 16136
mp 16067 16131 16137
intro 16138
mp 16076 16139 3218
mp 16095 3218 16140
intro 16141
gen 16142
mp 16078 16080 16143
intro 16144
dne 16145
subst 16062 203 5 16063 16146
mp 16056 3218 16147
intro 16148
gen 16149
mp 206 16053 16150
intro 16151
dne 16152
intro 16153
gen 16154
gen 16155
mp 2129 16051 16156
intro 16157
imp 1859 89
all 16159
imp 1164 12520
all 16161
imp 16162 89
imp 689 16163
imp 16164 89
imp 16165 89
imp 741 16166
imp 16167 89
imp 16168 89
all 16169
imp 16170 89
imp 16171 89
all 16172
imp 16173 89
imp 16174 89
all 16175
imp 16176 89
spec 1224 374 3218
spec 16177 122 16178
imp 2833 1255
= 12200 137
imp 16181 89
imp 1803 16182
imp 16183 89
imp 16184 89
all 16185
imp 16186 89
imp 1710 16187
imp 16188 89
imp 16180 16189
imp 16190 89
imp 7631 12523
imp 16192 89
imp 16193 89
imp 741 16194
imp 16195 89
imp 16196 89
all 16197
imp 16198 89
imp 16199 89
all 16200
imp 16201 89
imp 16202 1243
imp 16191 16203
imp 2386 16204
imp 12919 16205
imp 12908 16206
imp 12897 16207
imp 2828 1256
= 12245 374
imp 16210 89
imp 12495 16211
imp 16212 89
imp 16213 89
all 16214
imp 16215 89
imp 3151 16216
imp 16217 89
imp 16209 16218
imp 16219 89
imp 13036 12561
all 16221
imp 16222 89
imp 7690 16223
imp 16224 89
imp 16225 89
imp 741 16226
imp 16227 89
imp 16228 89
all 16229
imp 16230 89
imp 16231 89
all 16232
imp 16233 89
imp 16234 114
imp 16220 16235
imp 2051 16236
imp 12970 16237
imp 2832 16238
imp 12942 16239
all 16240
= 3055 13006
imp 16242 89
all 16243
imp 16244 89
+ 13011 902
= 17 16246
imp 16247 89
all 16248
imp 16249 89
imp 16250 89
imp 16245 16251
imp 16252 89
imp 16253 89
imp 13005 16254
imp 16255 89
imp 16256 89
imp 759 16257
imp 16258 89
imp 16259 89
all 16260
imp 16261 89
imp 16262 89
all 16263
imp 16264 89
= 1759 522
imp 1710 16266
imp 1718 1255
imp 16268 89
imp 16267 16269
imp 16270 89
imp 2990 1256
* 902 17
+ 16273 1
= 16274 122
imp 16275 89
imp 13036 16276
imp 16277 89
imp 16278 89
all 16279
imp 16280 89
imp 2819 16281
imp 16282 89
imp 16272 16283
imp 16284 89
= 675 13006
imp 16286 89
all 16287
imp 16288 89
+ 13011 122
= 17 16290
imp 16291 89
all 16292
imp 16293 89
imp 16294 89
imp 16289 16295
imp 16296 89
imp 2842 12594
all 16298
imp 16299 89
imp 16297 16300
imp 16301 89
imp 16302 89
imp 741 16303
imp 16304 89
imp 16305 89
all 16306
imp 16307 89
imp 16308 89
all 16309
imp 16310 89
imp 16311 114
imp 16285 16312
imp 16271 16313
imp 16265 16314
imp 2994 16315
imp 12994 16316
all 16317
all 16318
= 1731 3021
imp 16320 89
all 16321
imp 16322 89
+ 3026 522
= 17 16324
imp 16325 89
all 16326
imp 16327 89
imp 16328 89
imp 16323 16329
imp 16330 89
imp 16331 89
imp 3017 16332
imp 16333 89
imp 16334 89
imp 759 16335
imp 16336 89
imp 16337 89
all 16338
imp 16339 89
imp 16340 89
all 16341
imp 16342 89
imp 2773 1256
* 764 17
+ 16345 1
= 16346 122
imp 16347 89
imp 2842 16348
imp 16349 89
imp 16350 89
all 16351
imp 16352 89
imp 2838 16353
imp 16354 89
imp 16344 16355
imp 16356 89
= 675 3021
imp 16358 89
all 16359
imp 16360 89
+ 3026 122
= 17 16362
imp 16363 89
all 16364
imp 16365 89
imp 16366 89
imp 16361 16367
imp 16368 89
imp 6552 803
imp 16370 89
imp 16371 89
imp 759 16372
imp 16373 89
imp 16374 89
all 16375
imp 16376 89
imp 16377 89
all 16378
imp 16379 89
imp 16380 833
imp 16381 89
imp 16382 89
imp 479 16383
imp 16384 89
imp 16385 89
all 16386
imp 16387 89
imp 16388 89
all 16389
imp 16390 89
imp 6344 16391
all 16392
imp 16393 89
imp 16369 16394
imp 16395 89
imp 16396 89
imp 741 16397
imp 16398 89
imp 16399 89
all 16400
imp 16401 89
imp 16402 89
all 16403
imp 16404 89
imp 16405 114
imp 16357 16406
imp 1769 16407
imp 16343 16408
imp 13074 16409
imp 13064 16410
all 16411
all 16412
all 16413
= 5249 1315
imp 2764 16415
imp 2772 6339
imp 16417 89
imp 16416 16418
imp 16419 89
imp 1727 1820
all 16421
all 16422
imp 16423 1747
imp 16424 89
imp 16425 89
imp 759 16426
imp 16427 89
imp 16428 89
all 16429
imp 16430 89
imp 16431 89
all 16432
imp 16433 89
imp 6339 1256
* 1315 17
+ 16436 1
= 16437 122
imp 16438 89
imp 6344 16439
imp 16440 89
imp 16441 89
all 16442
imp 16443 89
imp 2981 16444
imp 16445 89
imp 16435 16446
imp 16447 89
v n21
* 5 16449
s 16450
+ 16451 1
= 16452 770
imp 16453 89
all 16454
imp 16455 89
+ 775 16450
= 137 16457
imp 16458 89
all 16459
imp 16460 89
imp 16461 89
imp 16456 16462
imp 16463 89
imp 335 16464
imp 763 16465
all 16466
all 16467
imp 16468 803
imp 16469 89
imp 16470 89
imp 759 16471
imp 16472 89
imp 16473 89
all 16474
imp 16475 89
imp 16476 89
all 16477
imp 16478 89
imp 16479 833
imp 16480 89
imp 16481 89
imp 479 16482
imp 16483 89
imp 16484 89
all 16485
imp 16486 89
imp 16487 89
all 16488
imp 16489 89
imp 1803 16490
all 16491
imp 16492 89
imp 1799 16493
imp 16494 89
imp 16495 89
imp 741 16496
imp 16497 89
imp 16498 89
all 16499
imp 16500 89
imp 16501 89
all 16502
imp 16503 89
imp 16504 114
imp 16448 16505
imp 1769 16506
imp 16434 16507
imp 16420 16508
imp 2756 16509
all 16510
all 16511
all 16512
all 16513
= 1711 1165
imp 6391 16515
imp 6398 1719
imp 16517 89
imp 16516 16518
imp 16519 89
imp 1727 3319
all 16521
all 16522
imp 16523 1747
imp 16524 89
imp 16525 89
imp 759 16526
imp 16527 89
imp 16528 89
all 16529
imp 16530 89
imp 16531 89
all 16532
imp 16533 89
v n22
* 5 16535
s 16536
+ 16537 1
= 16538 770
imp 16539 89
all 16540
imp 16541 89
+ 775 16536
= 137 16543
imp 16544 89
all 16545
imp 16546 89
imp 16547 89
imp 16542 16548
imp 16549 89
imp 335 16550
imp 763 16551
all 16552
all 16553
imp 16554 803
imp 16555 89
imp 16556 89
imp 759 16557
imp 16558 89
imp 16559 89
all 16560
imp 16561 89
imp 16562 89
all 16563
imp 16564 89
imp 16565 833
imp 16566 89
imp 16567 89
imp 479 16568
imp 16569 89
imp 16570 89
all 16571
imp 16572 89
imp 16573 89
all 16574
imp 16575 89
imp 1803 16576
all 16577
imp 16578 89
imp 1799 16579
imp 16580 89
imp 16581 89
imp 741 16582
imp 16583 89
imp 16584 89
all 16585
imp 16586 89
imp 16587 89
all 16588
imp 16589 89
imp 16590 114
imp 1787 16591
imp 1769 16592
imp 16534 16593
imp 16520 16594
imp 6292 16595
all 16596
all 16597
all 16598
all 16599
all 16600
spec 1871 522 3218
spec 16601 374 16602
spec 16514 137 16603
spec 16414 122 16604
spec 16319 17 16605
spec 16241 5 16606
spec 16208 1 16607
mp 1706 16608 3218
mp 1723 16609 3218
mp 1758 16610 3218
mp 1769 16611 3218
mp 1787 16612 3218
mp 1859 16613 3218
subst 2149 5 1 16614 9097
imp 16202 12877
imp 2032 16616
imp 12897 16617
imp 1164 12561
all 16619
imp 16620 89
imp 689 16621
imp 16622 89
imp 16623 89
imp 741 16624
imp 16625 89
imp 16626 89
all 16627
imp 16628 89
imp 16629 89
all 16630
imp 16631 89
imp 16632 196
imp 2022 16633
imp 12942 16634
all 16635
spec 2027 522 3218
spec 16636 137 16637
spec 16618 1 16638
mp 1706 16639 3218
= 747 2033
imp 16641 89
all 16642
imp 16643 89
= 2034 5
imp 16645 89
all 16646
imp 16647 89
imp 16648 2299
imp 16644 16649
spec 14033 2033 14034
spec 16650 137 16651
spec 112 746 3218
mp 16644 16652 16653
mp 2311 16654 3218
mp 2373 16640 16655
mp 1859 16656 3218
subst 12877 1 5 16615 16657
mp 12869 3218 16658
intro 16659
gen 16660
mp 16160 16179 16661
intro 16662
dne 16663
intro 16664
intro 16665
intro 16666
intro 16667
intro 16668
intro 16669
gen 16670
gen 16671
gen 16672
gen 16673
gen 16674
gen 16675
mp 2120 16158 16676
intro 16677
= 17 203
imp 16679 89
all 16680
spec 347 5 3218
spec 5082 5 5087
mp 5080 16683 5089
mp 2022 16684 3218
mp 235 16682 16685
= 675 17
imp 16687 89
all 16688
imp 16689 89
imp 1031 12395
all 16691
imp 16692 89
imp 1027 16693
imp 16694 89
imp 16695 89
imp 741 16696
imp 16697 89
imp 16698 89
all 16699
imp 16700 89
imp 16701 89
all 16702
imp 16703 89
= 122 8
imp 16705 89
imp 814 16706
imp 16707 89
imp 16708 89
imp 16704 16709
imp 16710 89
imp 16711 89
all 16712
imp 16713 89
imp 16714 89
all 16715
= 572 8881
imp 16717 89
all 16718
imp 16719 89
+ 8886 137
= 17 16721
imp 16722 89
all 16723
imp 16724 89
imp 16725 89
imp 16720 16726
imp 16727 89
imp 16084 1073
all 16729
imp 16730 89
imp 16728 16731
imp 16732 89
imp 16733 89
imp 741 16734
imp 16735 89
imp 16736 89
all 16737
imp 16738 89
imp 16739 89
all 16740
imp 16741 89
imp 1424 1499
all 16743
imp 16744 89
imp 1420 16745
imp 16746 89
imp 16747 89
imp 741 16748
imp 16749 89
imp 16750 89
all 16751
imp 16752 89
imp 16753 89
all 16754
imp 16755 89
imp 1457 1845
all 16757
imp 16758 89
imp 1453 16759
imp 16760 89
imp 16761 89
imp 741 16762
imp 16763 89
imp 16764 89
all 16765
imp 16766 89
imp 16767 89
all 16768
imp 16769 89
imp 1517 1331
all 16771
all 16772
imp 16773 1549
imp 16774 89
imp 16775 89
imp 759 16776
imp 16777 89
imp 16778 89
all 16779
imp 16780 89
imp 16781 89
all 16782
imp 16783 89
imp 16784 1562
imp 16785 89
imp 16786 89
imp 16770 16787
imp 16788 89
imp 16789 89
all 16790
imp 16791 89
imp 16792 89
all 16793
imp 16794 89
imp 16756 16795
imp 1424 12395
all 16797
imp 16798 89
imp 1420 16799
imp 16800 89
imp 16801 89
imp 741 16802
imp 16803 89
imp 16804 89
all 16805
imp 16806 89
imp 16807 89
all 16808
imp 16809 89
imp 1457 12520
all 16811
imp 16812 89
imp 1453 16813
imp 16814 89
imp 16815 89
imp 741 16816
imp 16817 89
imp 16818 89
all 16819
imp 16820 89
imp 16821 89
all 16822
imp 16823 89
imp 14767 1549
imp 16825 89
imp 16826 89
imp 759 16827
imp 16828 89
imp 16829 89
all 16830
imp 16831 89
imp 16832 89
all 16833
imp 16834 89
imp 16835 1562
imp 16836 89
imp 16837 89
imp 16824 16838
imp 16839 89
imp 16840 89
all 16841
imp 16842 89
imp 16843 89
all 16844
imp 16845 89
imp 16810 16846
all 16847
spec 1576 122 3218
spec 16848 1 16849
spec 16796 5 16850
= 2055 2706
imp 16852 89
all 16853
imp 16854 89
+ 2711 374
= 17 16856
imp 16857 89
all 16858
imp 16859 89
imp 16860 89
imp 16855 16861
imp 16862 89
imp 1261 1499
all 16864
imp 16865 89
imp 16863 16866
imp 16867 89
imp 16868 89
imp 741 16869
imp 16870 89
imp 16871 89
all 16872
imp 16873 89
imp 16874 89
all 16875
imp 16876 89
subst 16877 17 203 3218 3218
mp 16742 16851 16878
subst 5602 137 178 3218 5948
+ 122 746
+ 16881 1
= 16882 137
imp 16883 89
all 16884
imp 16885 89
+ 817 1
= 16887 16881
imp 16888 89
all 16889
imp 16890 89
+ 979 1
+ 137 746
= 16892 16893
imp 16894 89
all 16895
imp 16896 89
+ 16893 1
= 16898 5
imp 16899 89
all 16900
imp 16901 89
= 16892 5
imp 16903 89
all 16904
imp 16905 89
imp 16902 16906
imp 16897 16907
+ 1121 1
= 16909 17
imp 16910 89
all 16911
imp 16912 89
= 16909 5
imp 16914 89
all 16915
imp 16916 89
imp 118 16917
imp 16913 16918
all 16919
+ 17 746
spec 135 768 3218
spec 16920 16921 16922
spec 16908 122 16923
= 768 16921
= 817 1
imp 16926 16906
spec 120 768 3218
spec 16927 16921 16928
+ 51 1759
= 1 16881
= 16881 1
+ 17 3577
= 13845 1
+ 51 2284
= 13851 226
refl 16935
law 16937
subst 16936 2284 1759 4709 16938
spec 4797 51 4803
subst 16934 16935 16930 16939 16940
= 16881 123
refl 16921
law 16943
subst 16942 746 3577 3627 16944
subst 16932 16933 16930 16941 16945
subst 16931 16921 16930 16946 16944
+ 1759 51
+ 2374 51
= 16949 1
spec 4724 51 4730
subst 16950 16935 16930 16939 16951
s 1759
= 1 16949
+ 1759 0
s 16955
+ 2374 0
s 16957
= 16958 203
add0 1759
law 16960
refl 16956
law 16962
subst 16959 16955 1759 16961 16963
addS 1759 0
law 16965
subst 16950 16956 16953 16964 16966
refl 16948
law 16968
subst 16954 16948 16953 16967 16969
= 817 203
refl 768
law 16972
subst 16971 178 1759 10700 16973
subst 16926 16953 16948 16970 16974
subst 16926 16948 16930 16952 16975
subst 16926 16930 16921 16947 16976
mp 16925 16929 16977
mp 16891 16924 16978
= 19 137
imp 16980 89
all 16981
imp 16982 89
= 16882 18
imp 16984 89
all 16985
imp 16986 89
= 16898 2490
imp 16988 89
all 16989
imp 16990 89
+ 2490 1
= 16992 5
imp 16993 89
all 16994
imp 16995 89
imp 16996 16902
imp 16991 16997
+ 374 746
+ 16999 1
= 17000 17
imp 17001 89
all 17002
imp 17003 89
= 17000 5
imp 17005 89
all 17006
imp 17007 89
imp 118 17008
imp 17004 17009
all 17010
spec 135 16921 3218
spec 17011 8 17012
spec 16998 122 17013
= 16898 145
imp 17015 89
all 17016
imp 17017 89
imp 2299 17018
imp 142 17019
= 2377 137
imp 17021 89
all 17022
imp 17023 89
+ 11066 1
= 17025 4856
imp 17026 89
all 17027
imp 17028 89
imp 118 17029
imp 17024 17030
all 17031
+ 11064 1
= 17033 145
imp 17034 89
all 17035
imp 17036 89
imp 118 17037
imp 15034 17038
all 17039
all 17040
spec 154 17 3218
spec 17041 5 17042
spec 17032 746 17043
spec 17020 1 17044
imp 1548 16759
imp 17046 89
imp 17047 89
imp 741 17048
imp 17049 89
imp 17050 89
all 17051
imp 17052 89
imp 17053 89
all 17054
imp 17055 89
imp 17056 645
imp 16174 118
all 17058
spec 1876 374 3218
mp 1774 17060 12459
spec 17059 17 17061
spec 17057 5 17062
mp 16704 17063 3218
mp 127 17045 17064
= 2042 5
imp 17066 89
all 17067
imp 17068 89
= 1714 5
imp 17070 89
all 17071
imp 17072 89
imp 17073 2299
imp 1706 17074
spec 14033 374 14034
spec 17075 1 17076
mp 2032 17077 3218
imp 1983 784
all 17079
all 17080
= 3091 1988
imp 17082 89
all 17083
imp 17084 89
+ 1993 700
= 17 17086
imp 17087 89
all 17088
imp 17089 89
imp 17090 89
imp 17085 17091
imp 17092 89
imp 17093 89
imp 17081 17094
imp 17095 89
imp 17096 89
imp 759 17097
imp 17098 89
imp 17099 89
all 17100
imp 17101 89
imp 17102 89
all 17103
imp 17104 89
imp 1983 1331
all 17106
all 17107
= 3055 1988
imp 17109 89
all 17110
imp 17111 89
+ 1993 902
= 17 17113
imp 17114 89
all 17115
imp 17116 89
imp 17117 89
imp 17112 17118
imp 17119 89
imp 17120 89
imp 17108 17121
imp 17122 89
imp 17123 89
imp 759 17124
imp 17125 89
imp 17126 89
all 17127
imp 17128 89
imp 17129 89
all 17130
imp 17131 89
imp 16784 17073
imp 17132 17133
imp 369 17134
imp 1710 17135
imp 1983 1181
all 17137
all 17138
= 572 1988
imp 17140 89
all 17141
imp 17142 89
+ 1993 137
= 17 17144
imp 17145 89
all 17146
imp 17147 89
imp 17148 89
imp 17143 17149
imp 17150 89
imp 17151 89
imp 17139 17152
imp 17153 89
imp 17154 89
imp 759 17155
imp 17156 89
imp 17157 89
all 17158
imp 17159 89
imp 17160 89
all 17161
imp 17162 89
imp 1727 1181
all 17164
all 17165
imp 17166 9194
imp 17167 89
imp 17168 89
imp 759 17169
imp 17170 89
imp 17171 89
all 17172
imp 17173 89
imp 17174 89
all 17175
imp 17176 89
imp 17177 118
imp 17163 17178
imp 1970 17179
imp 3151 17180
all 17181
imp 1983 1048
all 17183
all 17184
imp 17185 17152
imp 17186 89
imp 17187 89
imp 759 17188
imp 17189 89
imp 17190 89
all 17191
imp 17192 89
imp 17193 89
all 17194
imp 17195 89
imp 1062 118
imp 17196 17197
imp 503 17198
imp 2819 17199
all 17200
all 17201
imp 1517 1474
all 17203
all 17204
imp 17205 1947
imp 17206 89
imp 17207 89
imp 759 17208
imp 17209 89
imp 17210 89
all 17211
imp 17212 89
imp 17213 89
all 17214
imp 17215 89
imp 1488 118
imp 17216 17217
imp 142 17218
imp 2838 17219
all 17220
all 17221
all 17222
spec 1978 374 3218
spec 17223 51 17224
spec 17202 17 17225
spec 17182 374 17226
spec 17136 1 17227
mp 1774 17228 12459
= 747 293
imp 17230 89
all 17231
imp 17232 89
spec 5526 17 5527
subst 2299 137 178 3218 3218
mp 17233 17234 17235
mp 503 17229 17236
spec 2013 374 3218
mp 17105 17237 17238
mp 814 17239 3218
mp 17069 17078 17240
mp 2299 17065 17241
mp 16987 17014 17242
= 18 1
imp 17244 16996
spec 120 8 3218
spec 17245 122 17246
subst 5111 122 8 3218 5217
mp 271 17247 17248
mp 16983 17243 17249
mp 16886 16979 17250
subst 1164 178 137 16880 17251
intro 17252
mp 16705 3218 3218
intro 17254
intro 17255
mp 16707 3218 17256
intro 17257
dne 17258
mp 16705 17253 17259
intro 17260
mp 814 3218 3218
intro 17262
intro 17263
mp 16707 3218 17264
intro 17265
dne 17266
mp 814 17261 17267
intro 17268
mp 16708 3218 3218
intro 17270
intro 17271
mp 16710 3218 17272
intro 17273
dne 17274
mp 16708 17269 17275
intro 17276
mp 16704 3218 3218
intro 17278
intro 17279
mp 16710 3218 17280
intro 17281
dne 17282
mp 16704 17277 17283
intro 17284
mp 16711 17285 3218
mp 15477 3218 17286
intro 17287
gen 17288
mp 16713 3218 17289
intro 17290
dne 17291
mp 2195 3218 17292
intro 17293
gen 17294
mp 16716 16879 17295
intro 17296
dne 17297
mp 16690 3218 17298
intro 17299
gen 17300
mp 16681 16686 17301
intro 17302
dne 17303
intro 17304
intro 17305
intro 17306
gen 17307
gen 17308
gen 17309
mp 2028 16678 17310
intro 17311
= 14955 1988
imp 17313 89
all 17314
imp 17315 89
+ 1993 9893
= 17 17317
imp 17318 89
all 17319
imp 17320 89
imp 17321 89
imp 17316 17322
imp 17323 89
imp 17324 89
imp 14939 17325
imp 17326 89
imp 17327 89
imp 759 17328
imp 17329 89
imp 17330 89
all 17331
imp 17332 89
imp 17333 89
all 17334
imp 17335 89
imp 1404 17336
spec 1008 0 14981
spec 17337 51 17338
spec 894 1 3218
mp 894 17339 17340
subst 14950 55 1 8589 17341
gen 17342
mp 2014 17312 17343
intro 17344
imp 202 131
imp 2434 17346
spec 1884 5 3218
spec 17347 1 17348
= 2055 1733
imp 17350 89
all 17351
imp 17352 89
+ 1738 374
= 17 17354
imp 17355 89
all 17356
imp 17357 89
imp 17358 89
imp 17353 17359
imp 17360 89
imp 17361 89
imp 7548 17362
imp 17363 89
imp 17364 89
imp 759 17365
imp 17366 89
imp 17367 89
all 17368
imp 17369 89
imp 17370 89
all 17371
imp 17372 89
imp 9152 2434
imp 17373 17374
imp 17024 17375
= 2042 374
imp 17377 89
all 17378
imp 17379 89
imp 12491 89
imp 7593 17381
imp 17382 89
imp 17383 89
imp 759 17384
imp 17385 89
imp 17386 89
all 17387
imp 17388 89
imp 17389 89
all 17390
imp 17391 89
imp 9205 1881
imp 17392 17393
imp 17380 17394
all 17395
= 1714 122
imp 17397 89
all 17398
imp 17399 89
imp 1195 1881
imp 7678 17401
imp 17400 17402
all 17403
all 17404
imp 1517 1048
all 17406
all 17407
imp 17408 1947
imp 17409 89
imp 17410 89
imp 759 17411
imp 17412 89
imp 17413 89
all 17414
imp 17415 89
imp 17416 89
all 17417
imp 17418 89
imp 1062 1881
imp 17419 17420
imp 142 17421
all 17422
all 17423
all 17424
spec 1965 137 3218
spec 17425 122 17426
spec 17405 17 17427
spec 17396 5 17428
spec 17376 1 17429
mp 142 17430 3218
mp 1958 17431 3218
mp 1687 17432 3218
mp 1881 17349 17433
imp 9152 239
imp 693 1331
all 17436
all 17437
imp 17438 956
imp 17439 89
imp 17440 89
imp 759 17441
imp 17442 89
imp 17443 89
all 17444
imp 17445 89
imp 17446 89
all 17447
imp 17448 89
imp 17449 239
all 17450
spec 1701 137 3218
mp 1970 17452 3218
spec 17451 17 17453
spec 17435 1 17454
mp 1687 17455 3218
mp 239 15995 17456
mp 12790 17457 15997
intro 17458
mp 202 17434 17459
intro 17460
intro 17461
intro 17462
intro 17463
gen 17464
gen 17465
gen 17466
gen 17467
gen 17468
mp 1979 17345 17469
intro 17470
imp 17449 89
all 17472
imp 7985 89
all 17474
imp 17475 89
spec 1014 374 3218
spec 17476 1 17477
imp 1730 17362
imp 17479 89
imp 17480 89
imp 759 17481
imp 17482 89
imp 17483 89
all 17484
imp 17485 89
imp 17486 89
all 17487
imp 17488 89
s 9461
+ 17490 1
= 17491 1733
imp 17492 89
all 17493
imp 17494 89
+ 1738 9461
= 17 17496
imp 17497 89
all 17498
imp 17499 89
imp 17500 89
imp 17495 17501
imp 17502 89
imp 17503 89
imp 1730 17504
imp 17505 89
imp 17506 89
imp 759 17507
imp 17508 89
imp 17509 89
all 17510
imp 17511 89
imp 17512 89
all 17513
imp 17514 89
* 529 137
s 17516
+ 17517 1
= 17518 7594
imp 17519 89
all 17520
imp 17521 89
+ 7599 17516
= 17 17523
imp 17524 89
all 17525
imp 17526 89
imp 17527 89
imp 17522 17528
imp 17529 89
imp 17530 89
imp 9538 17531
imp 17532 89
imp 17533 89
imp 759 17534
imp 17535 89
imp 17536 89
all 17537
imp 17538 89
imp 17539 89
all 17540
imp 17541 89
imp 12545 11926
imp 17542 17543
imp 9574 7691
imp 17545 89
imp 17546 89
imp 759 17547
imp 17548 89
imp 17549 89
all 17550
imp 17551 89
imp 17552 89
all 17553
imp 17554 89
imp 17555 114
imp 9585 17556
all 17557
imp 1488 114
imp 13331 17559
all 17560
all 17561
spec 1618 522 3218
spec 17562 137 17563
spec 17558 248 17564
spec 17544 17 17565
imp 521 1181
all 17567
all 17568
= 17518 2706
imp 17570 89
all 17571
imp 17572 89
+ 2711 17516
= 17 17574
imp 17575 89
all 17576
imp 17577 89
imp 17578 89
imp 17573 17579
imp 17580 89
imp 17581 89
imp 17569 17582
imp 17583 89
imp 17584 89
imp 759 17585
imp 17586 89
imp 17587 89
all 17588
imp 17589 89
imp 17590 89
all 17591
imp 17592 89
+ 1315 529
= 179 17594
imp 17595 89
all 17596
imp 17597 89
imp 17598 1181
all 17599
all 17600
s 11459
+ 17602 1
+ 902 374
s 17604
* 17605 5
s 17606
= 17603 17607
imp 17608 89
all 17609
imp 17610 89
* 1 17607
+ 17612 11459
= 17 17613
imp 17614 89
all 17615
imp 17616 89
imp 17617 89
imp 17611 17618
imp 17619 89
imp 17620 89
imp 17601 17621
imp 17622 89
imp 17623 89
imp 759 17624
imp 17625 89
imp 17626 89
all 17627
imp 17628 89
imp 17629 89
all 17630
imp 17631 89
imp 1195 17632
+ 1165 522
= 179 17634
imp 17635 89
all 17636
imp 17637 89
imp 17638 1048
all 17639
all 17640
s 11469
+ 17642 1
+ 764 137
s 17644
* 17645 5
s 17646
= 17643 17647
imp 17648 89
all 17649
imp 17650 89
* 1 17647
+ 17652 11469
= 17 17653
imp 17654 89
all 17655
imp 17656 89
imp 17657 89
imp 17651 17658
imp 17659 89
imp 17660 89
imp 17641 17661
imp 17662 89
imp 17663 89
imp 759 17664
imp 17665 89
imp 17666 89
all 17667
imp 17668 89
imp 17669 89
all 17670
imp 17671 89
imp 10876 17672
all 17673
= 1731 7594
imp 17675 89
all 17676
imp 17677 89
+ 7599 522
= 17 17679
imp 17680 89
all 17681
imp 17682 89
imp 17683 89
imp 17678 17684
imp 17685 89
imp 17686 89
imp 7593 17687
imp 17688 89
imp 17689 89
imp 759 17690
imp 17691 89
imp 17692 89
all 17693
imp 17694 89
imp 17695 89
all 17696
imp 17697 89
+ 1032 522
= 179 17699
imp 17700 89
all 17701
imp 17702 89
imp 17703 1474
all 17704
all 17705
+ 1315 137
s 17707
* 17708 5
s 17709
= 1910 17710
imp 17711 89
all 17712
imp 17713 89
* 1 17710
+ 17715 1908
= 17 17716
imp 17717 89
all 17718
imp 17719 89
imp 17720 89
imp 17714 17721
imp 17722 89
imp 17723 89
imp 17706 17724
imp 17725 89
imp 17726 89
imp 759 17727
imp 17728 89
imp 17729 89
all 17730
imp 17731 89
imp 17732 89
all 17733
imp 17734 89
imp 10932 17735
all 17736
all 17737
imp 7702 17738
imp 693 3014
all 17740
all 17741
imp 17742 956
imp 17743 89
imp 17744 89
imp 759 17745
imp 17746 89
imp 17747 89
all 17748
imp 17749 89
imp 17750 89
all 17751
imp 17752 89
imp 1904 3014
all 17754
all 17755
imp 17756 1928
imp 17757 89
imp 17758 89
imp 759 17759
imp 17760 89
imp 17761 89
all 17762
imp 17763 89
imp 17764 89
all 17765
imp 17766 89
imp 17753 17767
all 17768
all 17769
imp 10876 17770
all 17771
spec 1945 522 3218
spec 17772 374 17773
spec 17739 122 17774
mp 17698 17775 3218
spec 17674 5 17776
spec 17633 1 17777
mp 17449 17778 3218
subst 17593 485 137 3218 17779
mp 17515 17566 17780
mp 17489 17781 3218
= 248 248
= 2407 1236
imp 17784 89
spec 17785 1 3218
mp 17783 17786 12809
intro 17787
subst 11888 248 17 17782 17788
mp 11875 3218 17789
intro 17790
gen 17791
mp 17473 17478 17792
intro 17793
dne 17794
mp 252 3218 17795
intro 17796
gen 17797
mp 141 3218 17798
intro 17799
dne 17800
intro 17801
intro 17802
intro 17803
gen 17804
gen 17805
gen 17806
gen 17807
gen 17808
mp 1966 17471 17809
intro 17810
+ 700 968
= 179 17812
imp 17813 89
all 17814
imp 17815 89
imp 17816 1533
all 17817
all 17818
+ 522 571
s 17820
* 17821 5
s 17822
= 1910 17823
imp 17824 89
all 17825
imp 17826 89
* 1 17823
+ 17828 1908
= 17 17829
imp 17830 89
all 17831
imp 17832 89
imp 17833 89
imp 17827 17834
imp 17835 89
imp 17836 89
imp 17819 17837
imp 17838 89
imp 17839 89
imp 759 17840
imp 17841 89
imp 17842 89
all 17843
imp 17844 89
imp 17845 89
all 17846
imp 17847 89
imp 10529 17848
all 17849
imp 1941 17850
all 17851
= 179 5962
imp 17853 89
all 17854
imp 17855 89
imp 17856 1103
all 17857
all 17858
* 7388 5
s 17860
= 10721 17861
imp 17862 89
all 17863
imp 17864 89
* 1 17861
+ 17866 1230
= 17 17867
imp 17868 89
all 17869
imp 17870 89
imp 17871 89
imp 17865 17872
imp 17873 89
imp 17874 89
imp 17859 17875
imp 17876 89
imp 17877 89
imp 759 17878
imp 17879 89
imp 17880 89
all 17881
imp 17882 89
imp 17883 89
all 17884
imp 17885 89
imp 9118 17886
all 17887
ind 1941
= 179 4149
imp 17890 89
all 17891
imp 17892 89
imp 17893 1533
all 17894
all 17895
* 7390 5
s 17897
= 675 17898
imp 17899 89
all 17900
imp 17901 89
* 1 17898
+ 17903 122
= 17 17904
imp 17905 89
all 17906
imp 17907 89
imp 17908 89
imp 17902 17909
imp 17910 89
imp 17911 89
imp 17896 17912
imp 17913 89
imp 17914 89
imp 759 17915
imp 17916 89
imp 17917 89
all 17918
imp 17919 89
imp 17920 89
all 17921
imp 17922 89
= 1 69
= 70 17
spec 9092 1 9093
mp 9118 17926 3218
subst 9107 1 51 17927 9124
subst 17925 51 1 17928 13188
subst 17924 59 5 17929 13377
imp 16863 89
imp 10486 17931
imp 17932 89
imp 17933 89
imp 759 17934
imp 17935 89
imp 17936 89
all 17937
imp 17938 89
imp 17939 89
all 17940
imp 17941 89
= 1 3913
refl 10688
law 17944
subst 17943 10688 17 10692 17945
subst 17942 17 10688 17946 3218
subst 17923 5 59 17930 17947
intro 17948
gen 17949
mp 17888 17889 17950
imp 1624 784
all 17952
all 17953
imp 17954 1640
imp 17955 89
imp 17956 89
imp 759 17957
imp 17958 89
imp 17959 89
all 17960
imp 17961 89
imp 17962 89
all 17963
imp 17964 89
imp 16784 9207
imp 17966 89
imp 17967 89
all 17968
imp 17969 89
imp 17965 17970
spec 9236 5 9237
spec 17971 1 17972
mp 10529 17973 3218
+ 902 1620
= 179 17975
imp 17976 89
all 17977
imp 17978 89
imp 17979 784
all 17980
all 17981
+ 2566 1
+ 529 573
s 17984
* 17985 5
s 17986
= 17983 17987
imp 17988 89
all 17989
imp 17990 89
* 1 17987
+ 17992 2565
= 17 17993
imp 17994 89
all 17995
imp 17996 89
imp 17997 89
imp 17991 17998
imp 17999 89
imp 18000 89
imp 17982 18001
imp 18002 89
imp 18003 89
imp 759 18004
imp 18005 89
imp 18006 89
all 18007
imp 18008 89
imp 18009 89
all 18010
imp 18011 89
+ 764 2318
= 179 18013
imp 18014 89
all 18015
imp 18016 89
imp 18017 1331
all 18018
all 18019
s 17812
* 18021 5
s 18022
= 675 18023
imp 18024 89
all 18025
imp 18026 89
* 1 18023
+ 18028 122
= 17 18029
imp 18030 89
all 18031
imp 18032 89
imp 18033 89
imp 18027 18034
imp 18035 89
imp 18036 89
imp 18020 18037
imp 18038 89
imp 18039 89
imp 759 18040
imp 18041 89
imp 18042 89
all 18043
imp 18044 89
imp 18045 89
all 18046
imp 18047 89
* 248 374
* 1236 522
= 18050 1
* 122 7545
* 137 1374
= 18053 2407
subst 2149 5 7545 3218 9097
refl 18052
law 18056
subst 18054 7545 5 18055 18057
* 1 976
= 1 18053
= 18053 1
* 1590 374
* 5 137
* 18063 1
* 5 2407
= 18064 18065
spec 85 122 9965
spec 18066 374 18067
= 18050 6837
refl 18049
law 18070
subst 18069 248 1590 11937 18071
= 1 18050
spec 4307 1 4308
spec 10024 374 18074
subst 18073 18049 18052 18075 18071
subst 18061 18049 18062 18072 18076
subst 18061 18062 18059 18068 18077
subst 18060 18052 18059 18078 18057
subst 18051 18062 18059 18068 18072
subst 18051 18059 18052 18079 18080
subst 18051 18052 158 18058 18081
* 17516 902
s 18083
+ 18084 1
= 18085 2706
imp 18086 89
all 18087
imp 18088 89
+ 2711 18083
= 17 18090
imp 18091 89
all 18092
imp 18093 89
imp 18094 89
imp 18089 18095
imp 18096 89
imp 18097 89
imp 7728 18098
imp 18099 89
imp 18100 89
imp 759 18101
imp 18102 89
imp 18103 89
all 18104
imp 18105 89
imp 18106 89
all 18107
imp 18108 89
+ 137 178
= 15424 1
+ 51 2504
+ 374 293
= 1 18113
= 18113 1
+ 137 1759
+ 374 2374
= 18117 1
+ 51 143
+ 51 2540
= 18120 226
refl 18119
law 18122
subst 18121 143 2504 11356 18123
+ 374 226
+ 51 2377
= 18125 18126
spec 11507 51 11508
spec 18127 17 18128
subst 18118 18119 18112 18124 18129
= 18113 2377
refl 18110
law 18132
subst 18131 178 1759 10700 18133
subst 18115 18116 18112 18130 18134
subst 18114 18110 18112 18135 18133
+ 2504 51
+ 11155 51
= 18138 1
+ 17 2039
spec 4797 137 4803
+ 17 2324
+ 122 7241
= 18143 123
refl 18142
law 18145
subst 18144 2324 2039 12619 18146
spec 11258 51 11259
subst 18139 18142 18140 18147 18148
subst 18139 18140 18112 18141 18149
s 2504
= 1 18138
+ 2504 0
s 18153
+ 11155 0
s 18155
= 18156 203
add0 2504
law 18158
refl 18154
law 18160
subst 18157 18153 2504 18159 18161
addS 2504 0
law 18163
subst 18139 18154 18151 18162 18164
refl 18137
law 18166
subst 18152 18137 18151 18165 18167
= 15424 203
refl 2196
law 18170
subst 18169 143 2504 11356 18171
subst 18111 18151 18137 18168 18172
subst 18111 18137 18112 18150 18173
subst 18111 18112 18110 18136 18174
+ 902 529
= 179 18176
imp 18177 89
all 18178
imp 18179 89
imp 18180 784
all 18181
all 18182
s 11042
* 18184 5
s 18185
= 17491 18186
imp 18187 89
all 18188
imp 18189 89
* 1 18186
+ 18191 9461
= 17 18192
imp 18193 89
all 18194
imp 18195 89
imp 18196 89
imp 18190 18197
imp 18198 89
imp 18199 89
imp 18183 18200
imp 18201 89
imp 18202 89
imp 759 18203
imp 18204 89
imp 18205 89
all 18206
imp 18207 89
imp 18208 89
all 18209
imp 18210 89
+ 764 700
= 179 18212
imp 18213 89
all 18214
imp 18215 89
imp 18216 1331
all 18217
all 18218
s 1900
* 18220 5
s 18221
= 675 18222
imp 18223 89
all 18224
imp 18225 89
* 1 18222
+ 18227 122
= 17 18228
imp 18229 89
all 18230
imp 18231 89
imp 18232 89
imp 18226 18233
imp 18234 89
imp 18235 89
imp 18219 18236
imp 18237 89
imp 18238 89
imp 759 18239
imp 18240 89
imp 18241 89
all 18242
imp 18243 89
imp 18244 89
all 18245
imp 18246 89
s 18212
= 179 18248
imp 18249 89
all 18250
imp 18251 89
imp 18252 1331
all 18253
all 18254
s 18220
* 18256 5
s 18257
= 7942 18258
imp 18259 89
all 18260
imp 18261 89
* 1 18258
+ 18263 7940
= 17 18264
imp 18265 89
all 18266
imp 18267 89
imp 18268 89
imp 18262 18269
imp 18270 89
imp 18271 89
imp 18255 18272
imp 18273 89
imp 18274 89
imp 759 18275
imp 18276 89
imp 18277 89
all 18278
imp 18279 89
imp 18280 89
all 18281
imp 18282 89
imp 18247 18283
spec 8016 143 8017
spec 18284 248 18285
= 17603 18222
imp 18287 89
all 18288
imp 18289 89
+ 18227 11459
= 17 18291
imp 18292 89
all 18293
imp 18294 89
imp 18295 89
imp 18290 18296
imp 18297 89
imp 18298 89
imp 18219 18299
imp 18300 89
imp 18301 89
imp 759 18302
imp 18303 89
imp 18304 89
all 18305
imp 18306 89
imp 18307 89
all 18308
imp 18309 89
imp 16784 18310
spec 18311 1 3218
mp 814 18312 3218
mp 18211 18286 18313
subst 18109 2196 18110 18175 18314
subst 18048 18049 158 18082 18315
intro 18316
mp 10530 3218 3218
intro 18318
intro 18319
mp 10532 3218 18320
intro 18321
dne 18322
mp 10530 18317 18323
intro 18324
mp 10532 3218 17264
intro 18326
dne 18327
mp 814 18325 18328
intro 18329
mp 10533 18330 3218
mp 18012 3218 18331
intro 18332
gen 18333
mp 10535 17974 18334
intro 18335
dne 18336
intro 18337
gen 18338
intro 18339
gen 18340
mp 17852 17951 18341
intro 18342
gen 18343
gen 18344
gen 18345
mp 1946 17811 18346
intro 18347
all 2355
imp 18349 89
= 123 158
imp 18351 89
all 18352
imp 18353 89
= 138 156
imp 18355 89
all 18356
imp 18357 89
imp 15007 645
imp 18358 18359
imp 118 12118
imp 12049 18361
all 18362
spec 135 17 3218
spec 18363 70 18364
spec 18360 5 18365
= 138 1236
imp 18367 89
all 18368
imp 18369 89
imp 239 18370
spec 269 17 3218
spec 18371 1 18372
mp 239 18373 15942
mp 18354 18366 18374
imp 8827 15007
spec 120 70 3218
spec 18376 5 18377
mp 1878 18378 3218
mp 18350 18375 18379
intro 18380
= 158 248
subst 18382 1 0 3218 8845
subst 8827 8821 0 8852 18383
subst 1243 70 0 18384 8846
mp 1256 3218 18385
intro 18386
mp 202 18381 18387
mp 127 3218 18388
intro 18389
gen 18390
mp 1880 3218 18391
intro 18392
dne 18393
intro 18394
intro 18395
gen 18396
gen 18397
mp 1885 18348 18398
intro 18399
imp 1438 196
all 18401
imp 1874 18402
all 18403
imp 1370 107
all 18405
ind 1874
intro 12365
gen 18408
mp 18406 18407 18409
imp 1639 1143
imp 18411 89
imp 18412 89
imp 741 18413
imp 18414 89
imp 18415 89
all 18416
imp 18417 89
imp 18418 89
all 18419
imp 18420 89
imp 1803 12395
all 18422
imp 18423 89
imp 9523 18424
imp 18425 89
imp 18426 89
imp 741 18427
imp 18428 89
imp 18429 89
all 18430
imp 18431 89
imp 18432 89
all 18433
imp 18434 89
imp 9260 1562
imp 18436 89
imp 18437 89
imp 18435 18438
imp 18439 89
imp 18440 89
all 18441
imp 18442 89
imp 18443 89
all 18444
imp 18445 89
imp 18421 18446
all 16796
spec 1576 17 3218
spec 18448 5 18449
spec 18447 1 18450
mp 1438 18451 3218
subst 2130 17 8 3218 9366
+ 2324 1
= 18454 18
imp 18455 89
all 18456
imp 18457 89
= 572 2324
imp 18459 89
all 18460
imp 18461 89
= 2055 7241
imp 18463 89
all 18464
imp 18465 89
+ 7241 1
= 18467 5
imp 18468 89
all 18469
imp 18470 89
imp 18471 15099
imp 18466 18472
spec 15108 3351 15109
spec 18473 8 18474
= 293 3351
spec 15227 3351 15228
subst 3911 3351 2374 3910 3927
subst 3906 2374 3351 18478 3929
mp 18476 18477 18479
mp 18462 18475 18480
= 19 18
imp 18482 89
all 18483
imp 18484 89
= 18467 2490
imp 18486 89
all 18487
imp 18488 89
imp 16996 18471
imp 18489 18490
+ 7286 1
= 18492 17
imp 18493 89
all 18494
imp 18495 89
= 18492 5
imp 18497 89
all 18498
imp 18499 89
imp 118 18500
imp 18496 18501
all 18502
spec 135 3351 3218
spec 18503 8 18504
spec 18491 8 18505
= 18467 145
imp 18507 89
all 18508
imp 18509 89
imp 239 18510
imp 13251 18511
= 2042 137
imp 18513 89
all 18514
imp 18515 89
= 17033 4856
imp 18517 89
all 18518
imp 18519 89
imp 118 18520
imp 18516 18521
all 18522
+ 11076 1
= 18524 145
imp 18525 89
all 18526
imp 18527 89
imp 118 18528
imp 17400 18529
all 18530
all 18531
spec 154 122 3218
spec 18532 5 18533
spec 18523 51 18534
spec 18512 1 18535
imp 1799 18424
imp 18537 89
imp 18538 89
imp 741 18539
imp 18540 89
imp 18541 89
all 18542
imp 18543 89
imp 18544 89
all 18545
imp 18546 89
imp 18547 12118
spec 18548 5 3218
mp 1513 18549 3218
mp 13176 18536 18550
imp 9260 239
spec 17451 122 17453
spec 18552 1 18553
mp 1560 18554 3218
mp 239 18551 18555
mp 18458 18506 18556
= 8 8
spec 17245 8 17246
refl 8
law 18560
mp 18558 18559 18561
mp 18485 18557 18562
mp 18458 18481 18563
subst 15099 8 17 18453 18564
intro 18565
mp 1561 3218 3218
intro 18567
intro 18568
mp 1563 3218 18569
intro 18570
dne 18571
mp 1561 18566 18572
intro 18573
mp 1560 3218 3218
intro 18575
intro 18576
mp 1563 3218 18577
intro 18578
dne 18579
mp 1560 18574 18580
intro 18581
mp 1564 3218 3218
intro 18583
intro 18584
mp 1566 3218 18585
intro 18586
dne 18587
mp 1564 18582 18588
intro 18589
mp 1513 3218 3218
intro 18591
intro 18592
mp 1566 3218 18593
intro 18594
dne 18595
mp 1513 18590 18596
intro 18597
mp 1567 18598 3218
mp 2195 3218 18599
intro 18600
gen 18601
mp 1569 3218 18602
intro 18603
dne 18604
mp 16690 3218 18605
intro 18606
gen 18607
mp 1572 18452 18608
intro 18609
dne 18610
intro 18611
gen 18612
intro 18613
gen 18614
mp 18404 18410 18615
intro 18616
gen 18617
mp 1877 18400 18618
intro 18619
= 12720 122
imp 18621 89
imp 1457 18622
imp 18623 89
imp 18624 89
all 18625
imp 18626 89
imp 1774 18627
imp 18628 89
imp 12719 18629
imp 18630 89
imp 12932 1243
imp 16191 18632
= 12972 374
imp 18634 89
imp 12495 18635
imp 18636 89
imp 18637 89
all 18638
imp 18639 89
imp 3151 18640
imp 18641 89
imp 12971 18642
imp 18643 89
imp 18644 114
imp 16220 18645
all 18646
spec 12760 374 12761
spec 18647 5 18648
spec 18633 1 18649
mp 1787 18650 3218
+ 2458 0
= 18652 17
imp 18653 89
imp 1774 18654
imp 18655 89
imp 2833 1256
= 12233 137
imp 18658 89
imp 1803 18659
imp 18660 89
imp 18661 89
all 18662
imp 18663 89
imp 1710 18664
imp 18665 89
imp 18657 18666
imp 18667 89
imp 18624 18668
imp 12925 16220
all 18670
spec 12779 374 12780
spec 18671 1 18672
spec 18669 0 18673
= 747 968
imp 18675 89
all 18676
imp 18677 89
spec 5526 374 5527
= 1 12902
mp 1713 3218 3218
intro 18681
intro 18682
mp 1722 3218 18683
intro 18684
dne 18685
spec 5082 522 5087
mp 5080 18687 5089
mp 1706 18688 3218
mp 1710 18686 18689
refl 1711
law 18691
subst 18680 1711 522 18690 18692
subst 3859 1711 573 7406 18693
subst 2299 522 573 18694 3218
mp 18678 18679 18695
mp 1774 3218 18696
+ 2520 0
= 18698 1
+ 2458 51
= 18700 2284
= 12720 123
= 2520 122
imp 18702 18703
= 12233 8
imp 18705 12289
all 18706
spec 40 2458 3218
spec 18707 17 18708
spec 18704 51 18709
imp 12545 239
imp 10876 239
all 18712
spec 1701 522 3218
mp 1710 18714 18689
spec 18713 137 18715
spec 18711 122 18716
mp 1758 18717 3218
mp 369 5072 18718
subst 5066 1759 122 18719 5098
subst 5061 1759 2284 5065 18720
imp 7666 16223
imp 18722 89
imp 18723 89
imp 741 18724
imp 18725 89
imp 18726 89
all 18727
imp 18728 89
imp 18729 89
all 18730
imp 18731 89
imp 17555 12577
imp 18732 18733
all 18734
+ 6694 51
= 18736 1
imp 1488 18737
imp 12608 18738
all 18739
all 18740
= 522 573
= 529 203
imp 1031 16391
all 18744
imp 18745 89
imp 1027 18746
imp 18747 89
imp 18748 89
imp 741 18749
imp 18750 89
imp 18751 89
all 18752
imp 18753 89
imp 18754 89
all 18755
imp 18756 89
imp 12384 1689
imp 18757 18758
all 18759
all 18760
all 18761
imp 18743 18762
spec 1696 522 3218
spec 18763 374 18764
mp 18742 18765 18694
spec 18741 137 18766
spec 18735 1 18767
spec 12549 122 18768
mp 1859 18769 3218
mp 1758 18770 3218
subst 12547 122 2284 18721 18771
mp 18701 18710 18772
= 1 2520
refl 2458
law 18775
subst 18774 2458 7545 9971 18776
+ 7545 0
add0 7545
law 18779
= 18698 7099
refl 18652
law 18782
subst 18781 2458 7545 9971 18783
subst 18699 18778 7545 18780 18784
subst 18699 7545 2458 18777 18785
subst 18699 2458 17 18773 18786
mp 18653 18697 18787
intro 18788
mp 18656 18674 18789
mp 18631 18651 18790
intro 18791
intro 18792
intro 18793
intro 18794
intro 18795
intro 18796
gen 18797
gen 18798
gen 18799
gen 18800
gen 18801
gen 18802
gen 18803
mp 1872 18620 18804
intro 18805
imp 1589 239
all 18807
imp 1699 18808
all 18809
imp 1404 239
all 18811
ind 1699
subst 239 51 1 10483 14915
intro 18814
gen 18815
mp 18812 18813 18816
subst 2149 5 1590 10970 9097
spec 246 1 3218
spec 245 122 18819
imp 1560 239
spec 18821 1 3218
mp 1117 18822 10978
mp 239 18820 18823
mp 369 18824 3218
subst 239 1590 5 18818 18825
mp 235 3218 18826
intro 18827
gen 18828
mp 1596 10542 18829
intro 18830
dne 18831
intro 18832
gen 18833
intro 18834
gen 18835
mp 18810 18817 18836
intro 18837
gen 18838
mp 1702 18806 18839
intro 18840
imp 1140 1499
all 18842
imp 18843 89
imp 9004 18844
imp 18845 89
imp 18846 89
imp 741 18847
imp 18848 89
imp 18849 89
all 18850
imp 18851 89
imp 18852 89
all 18853
imp 18854 89
imp 8992 1640
imp 18856 89
imp 18857 89
imp 759 18858
imp 18859 89
imp 18860 89
all 18861
imp 18862 89
imp 18863 89
all 18864
imp 18865 89
imp 18866 1689
imp 18855 18867
all 18868
all 18869
imp 1693 18870
all 18871
imp 745 1073
all 18873
imp 18874 89
imp 9037 18875
imp 18876 89
imp 18877 89
imp 741 18878
imp 18879 89
imp 18880 89
all 18881
imp 18882 89
imp 18883 89
all 18884
imp 18885 89
+ 69 51
= 18887 1
imp 9118 18888
imp 18886 18889
all 18890
all 18891
ind 1693
+ 358 51
= 18894 1
+ 8821 51
+ 8814 51
= 18897 1
+ 0 51
spec 3 51 3218
= 18897 4865
refl 18896
law 18902
subst 18901 8821 0 8852 18903
subst 18898 18899 51 18900 18904
subst 18898 51 1 17928 18905
+ 248 51
= 18894 18907
imp 745 1499
all 18909
imp 18910 89
imp 1314 18911
imp 18912 89
imp 18913 89
imp 741 18914
imp 18915 89
imp 18916 89
all 18917
imp 18918 89
imp 18919 89
all 18920
imp 18921 89
imp 18922 201
spec 1372 122 3218
spec 18923 5 18924
mp 18886 18925 3218
refl 18887
law 18927
subst 18908 5 0 18926 18928
subst 18895 18896 1 18906 18929
intro 18930
intro 18931
gen 18932
gen 18933
mp 18892 18893 18934
imp 9205 16706
imp 18936 89
imp 18937 89
imp 12477 18938
imp 18939 89
imp 18940 89
all 18941
imp 18942 89
imp 18943 89
all 18944
imp 13448 12395
all 18946
imp 18947 89
imp 9181 18948
imp 18949 89
imp 18950 89
imp 741 18951
imp 18952 89
imp 18953 89
all 18954
imp 18955 89
imp 18956 89
all 18957
imp 18958 89
imp 12545 1562
imp 18960 89
imp 18961 89
imp 12534 18962
imp 18963 89
imp 18964 89
all 18965
imp 18966 89
imp 18967 89
all 18968
imp 18969 89
imp 18959 18970
imp 1424 1845
all 18972
imp 18973 89
imp 1420 18974
imp 18975 89
imp 18976 89
imp 741 18977
imp 18978 89
imp 18979 89
all 18980
imp 18981 89
imp 18982 89
all 18983
imp 18984 89
imp 1457 12561
all 18986
imp 18987 89
imp 1453 18988
imp 18989 89
imp 18990 89
imp 741 18991
imp 18992 89
imp 18993 89
all 18994
imp 18995 89
imp 18996 89
all 18997
imp 18998 89
imp 17408 1549
imp 19000 89
imp 19001 89
imp 759 19002
imp 19003 89
imp 19004 89
all 19005
imp 19006 89
imp 19007 89
all 19008
imp 19009 89
imp 19010 1562
imp 19011 89
imp 19012 89
imp 18999 19013
imp 19014 89
imp 19015 89
all 19016
imp 19017 89
imp 19018 89
all 19019
imp 19020 89
imp 18985 19021
all 19022
spec 1576 137 3218
spec 19023 17 19024
spec 18971 5 19025
mp 18855 19026 3218
+ 156 51
= 19028 5
+ 1908 51
= 19030 17
+ 2565 51
= 19032 1
+ 13689 51
* 522 18
+ 19035 51
= 19036 1
+ 12444 2458
+ 1775 51
+ 19039 2520
= 19040 1
+ 1 2458
+ 5 2520
= 19043 1
* 1 573
* 5 968
= 19046 1
imp 9295 1331
all 19048
all 19049
= 2055 9301
imp 19051 89
all 19052
imp 19053 89
+ 9306 374
= 17 19055
imp 19056 89
all 19057
imp 19058 89
imp 19059 89
imp 19054 19060
imp 19061 89
imp 19062 89
imp 19050 19063
imp 19064 89
imp 19065 89
imp 759 19066
imp 19067 89
imp 19068 89
all 19069
imp 19070 89
imp 19071 89
all 19072
imp 19073 89
imp 9538 17381
imp 19075 89
imp 19076 89
imp 759 19077
imp 19078 89
imp 19079 89
all 19080
imp 19081 89
imp 19082 89
all 19083
imp 19084 89
= 179 3018
imp 19086 89
all 19087
imp 19088 89
imp 19089 1181
all 19090
all 19091
s 2318
* 19093 5
s 19094
= 675 19095
imp 19096 89
all 19097
imp 19098 89
* 1 19095
+ 19100 122
= 17 19101
imp 19102 89
all 19103
imp 19104 89
imp 19105 89
imp 19099 19106
imp 19107 89
imp 19108 89
imp 19092 19109
imp 19110 89
imp 19111 89
imp 759 19112
imp 19113 89
imp 19114 89
all 19115
imp 19116 89
imp 19117 89
all 19118
imp 19119 89
= 1 937
imp 19120 19121
imp 19085 19122
= 179 2786
imp 19124 89
all 19125
imp 19126 89
imp 19127 1048
all 19128
all 19129
* 5101 5
s 19131
= 675 19132
imp 19133 89
all 19134
imp 19135 89
* 1 19132
+ 19137 122
= 17 19138
imp 19139 89
all 19140
imp 19141 89
imp 19142 89
imp 19136 19143
imp 19144 89
imp 19145 89
imp 19130 19146
imp 19147 89
imp 19148 89
imp 759 19149
imp 19150 89
imp 19151 89
all 19152
imp 19153 89
imp 19154 89
all 19155
imp 19156 89
= 1 1088
imp 19157 19158
imp 9585 19159
all 19160
imp 1624 1474
all 19162
all 19163
imp 19164 1640
imp 19165 89
imp 19166 89
imp 759 19167
imp 19168 89
imp 19169 89
all 19170
imp 19171 89
imp 19172 89
all 19173
imp 19174 89
= 1 1518
imp 19175 19176
imp 13331 19177
all 19178
all 19179
spec 1658 522 3218
spec 19180 137 19181
spec 19161 1 19182
spec 19123 17 19183
mp 9205 19184 3218
mp 19074 19185 3218
subst 2130 17 6837 19186 9366
= 19046 59
subst 3858 522 573 3218 4246
refl 19045
law 19190
subst 19188 573 522 19189 19191
subst 19047 6837 17 19187 19192
+ 1 7545
= 1 19046
* 1 1711
* 5 12902
= 19197 1
+ 52 7545
+ 2686 1374
+ 1 1374
= 19200 19201
refl 19199
law 19203
subst 19202 52 1 8720 19204
spec 8726 374 8728
subst 19198 19199 19194 19205 19206
subst 19188 573 1711 7403 19191
subst 19047 19196 19194 19207 19208
subst 19195 19045 19194 19209 19191
= 19043 8
refl 19042
law 19212
subst 19211 2458 7545 9971 19213
subst 19044 19194 19045 19210 19214
subst 19044 19045 17 19193 19215
= 19040 11309
imp 9550 12523
imp 19218 89
imp 19219 89
imp 741 19220
imp 19221 89
imp 19222 89
all 19223
imp 19224 89
imp 19225 89
all 19226
imp 19227 89
= 19039 1
imp 12545 19229
imp 19228 19230
spec 18735 5 3218
spec 19231 1 19232
mp 12477 19233 3218
mp 9205 19234 3218
refl 19038
law 19236
subst 19217 12444 1 19235 19237
subst 19041 19042 17 19216 19238
+ 7545 864
+ 51 19240
= 1 19040
+ 51 864
+ 19243 7545
+ 51 10071
+ 19245 1374
= 19246 1
+ 864 7545
+ 51 19248
+ 10071 1374
+ 51 19250
= 19251 226
+ 1 10071
= 10110 19253
spec 15 864 3218
spec 19254 7545 19255
refl 19249
law 19257
subst 19252 19248 19240 19256 19258
+ 19245 1
+ 51 10110
= 19260 19261
spec 4728 864 4729
spec 19262 7545 19263
subst 19247 19249 19241 19259 19264
+ 19243 2458
+ 19245 2520
= 19267 19260
refl 19266
law 19269
subst 19268 2458 7545 9971 19270
+ 864 51
spec 19254 51 19255
= 19039 4865
refl 12444
law 19275
subst 19274 2092 864 10124 19276
subst 19229 19272 19243 19273 19277
subst 19217 12444 19243 19278 19237
subst 19041 19266 19244 19271 19279
subst 19041 19244 19241 19265 19280
subst 19242 19038 19241 19281 19237
+ 19240 51
+ 1374 10071
+ 19284 51
= 19285 1
+ 7545 19243
+ 1374 226
+ 51 10035
= 19288 19289
+ 10263 1
+ 5 19291
= 11331 19292
all 19293
spec 34 7545 3218
spec 19294 51 19295
spec 19290 864 19296
+ 7545 19272
+ 10071 51
+ 1374 19299
= 19300 10035
refl 19298
law 19302
subst 19301 19272 19243 19273 19303
+ 19284 1
+ 1374 10110
= 19305 19306
spec 11333 864 11334
spec 19307 51 19308
subst 19286 19298 19287 19304 19309
subst 19286 19287 19241 19297 19310
= 19036 4865
= 19035 1
* 374 13
* 522 11965
= 19315 1
+ 2458 2092
+ 2520 1775
= 19318 1
+ 7545 2092
+ 1374 1775
= 19321 10035
refl 19320
law 19323
subst 19322 2092 864 10124 19324
= 19318 11374
refl 19317
law 19327
subst 19326 2458 7545 9971 19328
subst 19319 19320 19240 19325 19329
spec 12314 1 12315
spec 10679 5 19331
subst 19316 19317 19240 19330 19332
= 19035 2522
refl 13689
law 19335
subst 19334 8 13 11995 19336
subst 19313 19314 19240 19333 19337
refl 19034
law 19339
subst 19312 13689 19240 19338 19340
subst 19037 19283 19241 19311 19341
subst 19037 19241 19038 19282 19342
subst 19037 19038 17 19239 19343
+ 2522 51
= 19032 19345
refl 19030
law 19347
subst 19346 122 8 3218 19348
subst 19033 19034 17 19344 19349
intro 19350
mp 18936 3218 17256
intro 19352
dne 19353
mp 16705 19351 19354
intro 19355
mp 9205 3218 3218
intro 19357
intro 19358
mp 18936 3218 19359
intro 19360
dne 19361
mp 9205 19356 19362
intro 19363
mp 18937 3218 3218
intro 19365
intro 19366
mp 18939 3218 19367
intro 19368
dne 19369
mp 18937 19364 19370
intro 19371
mp 12477 3218 3218
intro 19373
intro 19374
mp 18939 3218 19375
intro 19376
dne 19377
mp 12477 19372 19378
intro 19379
mp 18940 19380 3218
mp 19031 3218 19381
intro 19382
gen 19383
mp 18942 3218 19384
intro 19385
dne 19386
mp 19029 3218 19387
intro 19388
gen 19389
mp 18945 19027 19390
intro 19391
dne 19392
intro 19393
intro 19394
gen 19395
gen 19396
intro 19397
gen 19398
mp 18872 18935 19399
intro 19400
gen 19401
gen 19402
mp 1697 18841 19403
intro 19404
s 9902
+ 19406 1
= 19407 1123
imp 19408 89
all 19409
imp 19410 89
+ 1128 9902
= 17 19412
imp 19413 89
all 19414
imp 19415 89
imp 19416 89
imp 19411 19417
imp 19418 89
imp 19419 89
imp 1627 19420
imp 19421 89
imp 19422 89
imp 759 19423
imp 19424 89
imp 19425 89
all 19426
imp 19427 89
imp 19428 89
all 19429
imp 19430 89
imp 9267 9182
imp 19432 89
imp 19433 89
imp 759 19434
imp 19435 89
imp 19436 89
all 19437
imp 19438 89
imp 19439 89
all 19440
imp 19441 89
imp 19442 114
imp 9291 19443
= 572 9301
imp 19445 89
all 19446
imp 19447 89
+ 9306 137
= 17 19449
imp 19450 89
all 19451
imp 19452 89
imp 19453 89
imp 19448 19454
imp 19455 89
imp 19456 89
imp 9298 19457
imp 19458 89
imp 19459 89
imp 759 19460
imp 19461 89
imp 19462 89
all 19463
imp 19464 89
imp 19465 89
all 19466
imp 19467 89
imp 9326 114
imp 19468 19469
all 19470
imp 1334 1602
imp 19472 89
imp 19473 89
imp 759 19474
imp 19475 89
imp 19476 89
all 19477
imp 19478 89
imp 19479 89
all 19480
imp 19481 89
imp 1345 114
imp 19482 19483
all 19484
all 19485
spec 1618 122 3218
spec 19486 178 19487
spec 19471 1 19488
spec 19444 1652 19489
mp 1651 19490 3218
= 14837 9168
imp 19492 89
all 19493
imp 19494 89
+ 9173 10315
= 17 19496
imp 19497 89
all 19498
imp 19499 89
imp 19500 89
imp 19495 19501
imp 19502 89
imp 19503 89
imp 9267 19504
imp 19505 89
imp 19506 89
imp 759 19507
imp 19508 89
imp 19509 89
all 19510
imp 19511 89
imp 19512 89
all 19513
imp 19514 89
imp 1560 19515
spec 14905 17 14906
spec 19516 5 19517
mp 1613 19518 3218
mp 19431 19491 19519
intro 19520
intro 19521
gen 19522
gen 19523
gen 19524
gen 19525
mp 1659 19405 19526
intro 19527
imp 1627 9005
imp 19529 89
imp 19530 89
imp 759 19531
imp 19532 89
imp 19533 89
all 19534
imp 19535 89
imp 19536 89
all 19537
imp 19538 89
imp 1651 114
imp 19539 19540
all 19541
all 19542
imp 1617 19543
all 19544
imp 9052 9038
imp 19546 89
imp 19547 89
imp 759 19548
imp 19549 89
imp 19550 89
all 19551
imp 19552 89
imp 19553 89
all 19554
imp 19555 89
imp 9063 114
imp 19556 19557
all 19558
all 19559
ind 1617
spec 9119 5 9120
mp 19556 19562 3218
subst 1243 51 1 9125 19563
intro 19564
intro 19565
gen 19566
gen 19567
mp 19560 19561 19568
= 17 10226
imp 19570 89
imp 1560 19571
imp 19572 89
imp 19573 89
all 19574
imp 9260 10531
imp 19576 89
imp 19577 89
all 19578
imp 19579 89
imp 19442 19580
imp 14879 1578
imp 19582 89
imp 19583 89
imp 759 19584
imp 19585 89
imp 19586 89
all 19587
imp 19588 89
imp 19589 89
all 19590
imp 19591 89
imp 1345 9207
imp 19593 89
imp 19594 89
all 19595
imp 19596 89
imp 19592 19597
all 19598
spec 1600 122 3218
spec 19599 17 19600
spec 19581 5 19601
mp 19539 19602 3218
= 122 17
= 10071 1
subst 2130 17 7545 9603 9366
= 10071 6837
imp 7548 9524
imp 19608 89
imp 19609 89
imp 759 19610
imp 19611 89
imp 19612 89
all 19613
imp 19614 89
imp 19615 89
all 19616
imp 19617 89
imp 7593 9551
imp 19619 89
imp 19620 89
imp 759 19621
imp 19622 89
imp 19623 89
all 19624
imp 19625 89
imp 19626 89
all 19627
imp 19628 89
imp 7643 1243
imp 19629 19630
spec 7705 5 3218
spec 19631 1 19632
= 122 864
imp 19634 89
imp 19618 19635
mp 19618 3218 3218
intro 19637
intro 19638
mp 19636 3218 19639
intro 19640
dne 19641
mp 19618 19633 19642
mp 9260 19643 9611
refl 864
law 19645
subst 19607 5 1 19644 19646
subst 19605 7545 17 19606 19647
mp 19634 3218 3218
intro 19649
intro 19650
mp 19636 3218 19651
intro 19652
dne 19653
subst 5061 864 17 19648 19654
mp 19604 3218 19655
intro 19656
gen 19657
mp 9264 9335 19658
intro 19659
dne 19660
mp 37 3218 19661
intro 19662
gen 19663
mp 19575 19603 19664
intro 19665
dne 19666
intro 19667
intro 19668
gen 19669
gen 19670
intro 19671
gen 19672
mp 19545 19569 19673
gen 19674
mp 1619 19528 19675
intro 19676
imp 19575 89
= 122 7545
imp 19679 89
imp 9260 19680
imp 19681 89
imp 19682 89
all 19683
imp 19684 89
s 13414
= 7 19686
imp 19687 89
all 19688
imp 19689 89
* 1 19686
+ 19691 5
= 122 19692
imp 19693 89
all 19694
imp 19695 89
imp 19696 89
imp 19690 19697
imp 19698 89
imp 19699 89
all 19700
= 374 328
imp 19702 89
all 19703
imp 19704 89
imp 19705 89
imp 317 19706
imp 19707 89
imp 19708 89
all 19709
imp 19710 89
all 19711
spec 345 5 3218
spec 19712 1 19713
spec 343 122 19714
= 137 6837
imp 19716 89
imp 7643 19717
imp 19718 89
imp 19719 89
all 19720
imp 19721 89
spec 19720 1 3218
= 137 752
imp 19724 89
all 19725
imp 19726 89
imp 19727 89
imp 751 19728
imp 19729 89
= 522 328
imp 19731 89
all 19732
imp 19733 89
imp 19734 89
imp 317 19735
imp 19736 89
= 522 1525
imp 19738 89
all 19739
imp 19740 89
imp 19741 89
imp 1524 19742
imp 19743 89
imp 19737 19744
imp 1517 19745
all 19746
all 19747
= 179 1440
imp 19749 89
all 19750
imp 19751 89
+ 1445 17
= 137 19753
imp 19754 89
all 19755
imp 19756 89
imp 19757 89
imp 19752 19758
imp 19759 89
imp 19760 89
imp 19748 19761
imp 19762 89
imp 19763 89
imp 19730 19764
imp 19765 89
imp 19766 89
all 19767
imp 19768 89
spec 9258 17 3218
s 7803
= 747 19771
imp 19772 89
all 19773
imp 19774 89
* 1 19771
+ 19776 51
= 122 19777
imp 19778 89
all 19779
imp 19780 89
imp 19781 89
imp 19775 19782
imp 19783 89
* 768 137
s 19785
= 1090 19786
imp 19787 89
all 19788
imp 19789 89
* 1 19786
+ 19791 1088
= 374 19792
imp 19793 89
all 19794
imp 19795 89
imp 19796 89
imp 19790 19797
imp 19798 89
imp 926 19799
imp 763 19800
all 19801
all 19802
imp 19803 19700
imp 19804 89
imp 19805 89
imp 19784 19806
imp 19807 89
spec 19767 5 3218
mp 19784 3218 3218
= 675 2318
imp 19811 89
all 19812
imp 19813 89
= 7 394
imp 19815 89
all 19816
imp 19817 89
* 1 394
+ 19819 5
= 522 19820
imp 19821 89
all 19822
imp 19823 89
imp 19824 89
imp 19818 19825
imp 19826 89
* 817 374
s 19828
= 1520 19829
imp 19830 89
all 19831
imp 19832 89
* 1 19829
+ 19834 1518
= 522 19835
imp 19836 89
all 19837
imp 19838 89
imp 19839 89
imp 19833 19840
imp 19841 89
imp 19827 19842
imp 19814 19843
* 768 522
s 19845
= 767 19846
imp 19847 89
all 19848
imp 19849 89
* 1 19846
+ 19851 765
= 529 19852
imp 19853 89
all 19854
imp 19855 89
imp 19856 89
imp 19850 19857
imp 19858 89
imp 538 19859
imp 9295 19860
all 19861
spec 19862 5 3218
spec 19844 1 19863
= 1714 1620
imp 19865 89
all 19866
imp 19867 89
= 3154 5
imp 19869 89
all 19870
imp 19871 89
imp 19872 15159
imp 15790 19873
= 572 17
imp 19875 89
all 19876
imp 19877 89
imp 118 2108
imp 19878 19879
all 19880
spec 135 6 3218
spec 19881 522 19882
spec 19874 968 19883
mp 763 19884 3218
spec 112 522 3218
mp 19868 19885 19886
mp 1624 19864 19887
mp 926 19888 3218
intro 19889
intro 19890
gen 19891
gen 19892
mp 19803 3218 19893
mp 19699 19894 3218
intro 19895
mp 19805 19810 19896
intro 19897
mp 19808 19809 19898
intro 19899
mp 19769 19770 19900
intro 19901
mp 9260 3218 19902
* 1121 17
s 19904
= 1376 19905
imp 19906 89
all 19907
imp 19908 89
* 1 19905
+ 19910 1374
= 122 19911
imp 19912 89
all 19913
imp 19914 89
imp 19915 89
imp 19909 19916
imp 19917 89
= 572 19905
imp 19919 89
all 19920
imp 19921 89
+ 19910 137
= 122 19923
imp 19924 89
all 19925
imp 19926 89
imp 19927 89
imp 19922 19928
imp 19929 89
* 9166 122
s 19931
= 2055 19932
imp 19933 89
all 19934
imp 19935 89
* 1 19932
+ 19937 374
= 137 19938
imp 19939 89
all 19940
imp 19941 89
imp 19942 89
imp 19936 19943
imp 19944 89
= 7 19932
imp 19946 89
all 19947
imp 19948 89
+ 19937 5
= 137 19950
imp 19951 89
all 19952
imp 19953 89
imp 19954 89
imp 19949 19955
imp 19956 89
imp 19957 5061
imp 19945 19958
* 9299 137
s 19960
= 179 19961
imp 19962 89
all 19963
imp 19964 89
* 1 19961
+ 19966 17
= 374 19967
imp 19968 89
all 19969
imp 19970 89
imp 19971 89
imp 19965 19972
imp 19973 89
= 7 19961
imp 19975 89
all 19976
imp 19977 89
+ 19966 5
= 374 19979
imp 19980 89
all 19981
imp 19982 89
imp 19983 89
imp 19978 19984
imp 19985 89
imp 19986 114
imp 19974 19987
all 19988
= 179 394
imp 19990 89
all 19991
imp 19992 89
+ 19819 17
= 522 19994
imp 19995 89
all 19996
imp 19997 89
imp 19998 89
imp 19993 19999
imp 20000 89
imp 19827 114
imp 20001 20002
all 20003
all 20004
= 529 472
imp 20006 89
all 20007
imp 20008 89
imp 20009 89
imp 470 20010
imp 20011 89
= 529 627
imp 20013 89
all 20014
imp 20015 89
imp 20016 89
imp 626 20017
imp 20018 89
imp 20019 114
imp 20012 20020
all 20021
all 20022
all 20023
spec 640 17 3218
spec 20024 5 20025
spec 20005 571 20026
spec 19989 122 20027
spec 19959 7545 20028
mp 19930 20029 3218
= 2055 573
imp 20031 89
all 20032
imp 20033 89
= 1731 968
imp 20035 89
all 20036
imp 20037 89
* 968 122
s 20039
= 7 20040
imp 20041 89
all 20042
imp 20043 89
* 1 20040
+ 20045 5
= 137 20046
imp 20047 89
all 20048
imp 20049 89
imp 20050 89
imp 20044 20051
imp 20052 89
= 939 19932
imp 20054 89
all 20055
imp 20056 89
+ 19937 937
= 137 20058
imp 20059 89
all 20060
imp 20061 89
imp 20062 89
imp 20057 20063
imp 20064 89
imp 20053 20065
imp 20038 20066
imp 1624 19800
all 20068
spec 20069 137 3218
spec 20067 1 20070
spec 102 571 3218
mp 20034 20071 20072
mp 19699 20073 3218
mp 19918 20030 20074
mp 19679 19903 20075
intro 20076
mp 19682 19723 20077
intro 20078
mp 19722 3218 20079
intro 20080
gen 20081
mp 19701 19715 20082
intro 20083
dne 20084
intro 20085
mp 1420 3218 3218
intro 20087
intro 20088
mp 1579 3218 20089
intro 20090
dne 20091
mp 1420 20086 20092
intro 20093
mp 975 3218 3218
intro 20095
intro 20096
mp 1579 3218 20097
intro 20098
dne 20099
mp 975 20094 20100
intro 20101
mp 1580 3218 3218
intro 20103
intro 20104
mp 1582 3218 20105
intro 20106
dne 20107
mp 1580 20102 20108
intro 20109
mp 759 3218 3218
intro 20111
intro 20112
mp 1582 3218 20113
intro 20114
dne 20115
mp 759 20110 20116
intro 20117
mp 1583 20118 3218
mp 19685 3218 20119
intro 20120
gen 20121
mp 1585 3218 20122
intro 20123
dne 20124
mp 19678 3218 20125
intro 20126
gen 20127
mp 1588 3218 20128
intro 20129
dne 20130
intro 20131
gen 20132
gen 20133
gen 20134
mp 1601 19677 20135
intro 20136
imp 9260 16706
imp 20138 89
imp 20139 89
imp 18435 20140
imp 20141 89
imp 20142 89
all 20143
imp 20144 89
imp 20145 89
all 20146
imp 20147 89
imp 12495 1845
all 20149
imp 20150 89
imp 12491 20151
imp 20152 89
imp 20153 89
imp 741 20154
imp 20155 89
imp 20156 89
all 20157
imp 20158 89
imp 20159 89
all 20160
imp 20161 89
= 137 8
imp 20163 89
imp 7643 20164
imp 20165 89
imp 20166 89
imp 20162 20167
imp 20168 89
imp 20169 89
all 20170
imp 20171 89
imp 20172 89
all 20173
imp 20174 89
= 179 20040
imp 20176 89
all 20177
imp 20178 89
+ 20045 17
= 137 20180
imp 20181 89
all 20182
imp 20183 89
imp 20184 89
imp 20179 20185
imp 20186 89
= 816 19932
imp 20188 89
all 20189
imp 20190 89
+ 19937 18
= 137 20192
imp 20193 89
all 20194
imp 20195 89
imp 20196 89
imp 20191 20197
imp 20198 89
imp 20199 89
imp 7643 20200
imp 20201 89
imp 20202 89
imp 20187 20203
imp 20204 89
imp 20205 89
all 20206
imp 20207 89
imp 20208 89
all 20209
= 572 571
imp 20211 89
all 20212
imp 20213 89
spec 1425 122 3218
spec 102 293 3218
mp 20214 20215 20216
imp 13036 12520
all 20218
imp 20219 89
imp 7666 20220
imp 20221 89
imp 20222 89
imp 741 20223
imp 20224 89
imp 20225 89
all 20226
imp 20227 89
imp 20228 89
all 20229
imp 20230 89
= 374 8
imp 20232 89
imp 7702 20233
imp 20234 89
imp 20235 89
imp 20231 20236
imp 20237 89
imp 20238 89
all 20239
imp 20240 89
imp 20241 89
all 20242
imp 20243 89
= 572 13006
imp 20245 89
all 20246
imp 20247 89
+ 13011 137
= 17 20249
imp 20250 89
all 20251
imp 20252 89
imp 20253 89
imp 20248 20254
imp 20255 89
imp 2842 12561
all 20257
imp 20258 89
imp 20256 20259
imp 20260 89
imp 20261 89
imp 741 20262
imp 20263 89
imp 20264 89
all 20265
imp 20266 89
imp 20267 89
all 20268
imp 20269 89
imp 13002 1048
all 20271
all 20272
imp 16297 89
imp 20273 20274
imp 20275 89
imp 20276 89
imp 759 20277
imp 20278 89
imp 20279 89
all 20280
imp 20281 89
imp 20282 89
all 20283
imp 20284 89
= 522 8
imp 20286 89
imp 20285 20287
imp 20288 89
imp 20289 89
imp 20270 20290
imp 20291 89
imp 20292 89
all 20293
imp 20294 89
imp 20295 89
all 20296
imp 20297 89
= 2055 7653
imp 20299 89
all 20300
imp 20301 89
+ 7658 374
= 17 20303
imp 20304 89
all 20305
imp 20306 89
imp 20307 89
imp 20302 20308
imp 20309 89
imp 20310 20220
imp 20311 89
imp 20312 89
imp 741 20313
imp 20314 89
imp 20315 89
all 20316
imp 20317 89
imp 20318 89
all 20319
imp 20320 89
= 374 25
imp 20322 89
imp 7702 20323
imp 20324 89
imp 20325 89
imp 20321 20326
imp 20327 89
imp 20328 89
all 20329
imp 20330 89
spec 20296 5 3218
spec 20329 1 3218
= 374 734
imp 20334 89
all 20335
imp 20336 89
imp 20337 89
imp 732 20338
imp 20339 89
= 374 1792
imp 20341 89
all 20342
imp 20343 89
imp 20344 89
imp 1791 20345
imp 20346 89
= 700 472
imp 20348 89
all 20349
imp 20350 89
imp 20351 89
imp 470 20352
imp 20353 89
= 700 825
imp 20355 89
all 20356
imp 20357 89
imp 20358 89
imp 823 20359
imp 20360 89
imp 20361 89
imp 12384 20362
imp 20363 89
imp 20364 89
imp 20354 20365
imp 20366 89
imp 20367 89
all 20368
imp 20369 89
imp 20370 89
all 20371
imp 20372 89
imp 1803 20373
all 20374
imp 20375 89
imp 20347 20376
imp 20377 89
imp 20378 89
imp 20340 20379
imp 20380 89
imp 20381 89
all 20382
imp 20383 89
spec 20160 122 3218
s 13606
= 226 20386
imp 20387 89
all 20388
imp 20389 89
* 1 20386
+ 20391 0
= 137 20392
imp 20393 89
all 20394
imp 20395 89
imp 20396 89
imp 20390 20397
imp 20398 89
* 293 522
s 20400
= 179 20401
imp 20402 89
all 20403
imp 20404 89
* 1 20401
+ 20406 17
= 529 20407
imp 20408 89
all 20409
imp 20410 89
imp 20411 89
imp 20405 20412
imp 20413 89
* 817 522
s 20415
= 816 20416
imp 20417 89
all 20418
imp 20419 89
* 1 20416
+ 20421 18
= 529 20422
imp 20423 89
all 20424
imp 20425 89
imp 20426 89
imp 20420 20427
imp 20428 89
imp 20429 89
imp 1488 20430
imp 20431 89
imp 20432 89
imp 20414 20433
imp 20434 89
imp 20435 89
all 20436
imp 20437 89
imp 20438 89
all 20439
imp 20440 89
imp 1457 20441
all 20442
imp 20443 89
imp 20187 20444
imp 20445 89
imp 20446 89
imp 20399 20447
imp 20448 89
spec 20382 17 3218
mp 20399 3218 3218
mp 20187 3218 3218
* 293 529
s 20453
= 179 20454
imp 20455 89
all 20456
imp 20457 89
* 1 20454
+ 20459 17
= 700 20460
imp 20461 89
all 20462
imp 20463 89
imp 20464 89
imp 20458 20465
imp 20466 89
* 817 529
s 20468
= 816 20469
imp 20470 89
all 20471
imp 20472 89
* 1 20469
+ 20474 18
= 700 20475
imp 20476 89
all 20477
imp 20478 89
imp 20479 89
imp 20473 20480
imp 20481 89
imp 20482 89
imp 12384 20483
imp 20484 89
imp 20485 89
imp 20467 20486
imp 20487 89
imp 20488 89
all 20489
imp 20490 89
imp 20491 89
all 20492
imp 20493 89
imp 2322 20494
spec 20495 1 3218
imp 19872 196
imp 1517 20497
imp 118 15159
imp 16690 20499
all 20500
spec 135 203 3218
spec 20501 522 20502
spec 20498 968 20503
mp 1457 20504 3218
mp 19868 20505 19886
mp 13448 20496 20506
intro 20507
gen 20508
mp 20443 20452 20509
intro 20510
mp 20446 20451 20511
intro 20512
mp 20449 20450 20513
intro 20514
mp 20384 20385 20515
intro 20516
mp 20162 3218 20517
mp 7643 3218 3218
= 1731 19961
imp 20520 89
all 20521
imp 20522 89
+ 19966 522
= 374 20524
imp 20525 89
all 20526
imp 20527 89
imp 20528 89
imp 20523 20529
imp 20530 89
imp 19986 4639
imp 20531 20532
* 19093 374
s 20534
= 179 20535
imp 20536 89
all 20537
imp 20538 89
* 1 20535
+ 20540 17
= 522 20541
imp 20542 89
all 20543
imp 20544 89
imp 20545 89
imp 20539 20546
imp 20547 89
= 7 20535
imp 20549 89
all 20550
imp 20551 89
+ 20540 5
= 522 20553
imp 20554 89
all 20555
imp 20556 89
imp 20557 89
imp 20552 20558
imp 20559 89
imp 20560 114
imp 20548 20561
all 20562
= 7 20401
imp 20564 89
all 20565
imp 20566 89
+ 20406 5
= 529 20568
imp 20569 89
all 20570
imp 20571 89
imp 20572 89
imp 20567 20573
imp 20574 89
imp 20575 114
imp 20414 20576
all 20577
all 20578
= 700 627
imp 20580 89
all 20581
imp 20582 89
imp 20583 89
imp 626 20584
imp 20585 89
imp 20586 114
imp 20354 20587
all 20588
all 20589
all 20590
spec 640 122 3218
spec 20591 17 20592
spec 20579 573 20593
spec 20563 137 20594
spec 20533 8 20595
mp 19945 20596 3218
mp 20199 20597 3218
mp 20163 20519 20598
intro 20599
mp 20166 20518 20600
intro 20601
mp 20169 20333 20602
intro 20603
mp 20331 20332 20604
intro 20605
intro 20606
mp 20199 3218 3218
intro 20608
intro 20609
mp 20201 3218 20610
intro 20611
dne 20612
mp 20199 20607 20613
intro 20614
intro 20519
intro 20616
mp 20201 3218 20617
intro 20618
dne 20619
mp 7643 20615 20620
intro 20621
mp 20202 3218 3218
intro 20623
intro 20624
mp 20204 3218 20625
intro 20626
dne 20627
mp 20202 20622 20628
intro 20629
intro 20452
intro 20631
mp 20204 3218 20632
intro 20633
dne 20634
mp 20187 20630 20635
intro 20636
mp 20205 20637 3218
mp 20298 3218 20638
intro 20639
gen 20640
mp 20207 3218 20641
intro 20642
dne 20643
mp 20244 3218 20644
intro 20645
gen 20646
mp 20210 20217 20647
intro 20648
dne 20649
intro 20650
mp 1426 3218 3218
intro 20652
intro 20653
mp 1428 3218 20654
intro 20655
dne 20656
mp 1426 20651 20657
intro 20658
mp 1428 3218 20089
intro 20660
dne 20661
mp 1420 20659 20662
intro 20663
mp 1429 3218 3218
intro 20665
intro 20666
mp 1431 3218 20667
intro 20668
dne 20669
mp 1429 20664 20670
intro 20671
mp 741 3218 3218
intro 20673
intro 20674
mp 1431 3218 20675
intro 20676
dne 20677
mp 741 20672 20678
intro 20679
mp 1432 20680 3218
mp 20175 3218 20681
intro 20682
gen 20683
mp 1434 3218 20684
intro 20685
dne 20686
mp 20148 3218 20687
intro 20688
gen 20689
mp 1437 3218 20690
intro 20691
dne 20692
intro 20693
gen 20694
gen 20695
gen 20696
mp 1577 20137 20697
intro 20698
= 5 51
= 17 51
= 572 19771
imp 20702 89
all 20703
imp 20704 89
+ 19776 137
= 122 20706
imp 20707 89
all 20708
imp 20709 89
imp 20710 89
imp 20705 20711
imp 20712 89
= 7 19771
imp 20714 89
all 20715
imp 20716 89
+ 19776 5
= 122 20718
imp 20719 89
all 20720
imp 20721 89
imp 20722 89
imp 20717 20723
imp 20724 89
imp 20725 12446
imp 20713 20726
= 179 20386
imp 20728 89
all 20729
imp 20730 89
+ 20391 17
= 137 20732
imp 20733 89
all 20734
imp 20735 89
imp 20736 89
imp 20731 20737
imp 20738 89
= 7 20386
imp 20740 89
all 20741
imp 20742 89
+ 20391 5
= 137 20744
imp 20745 89
all 20746
imp 20747 89
imp 20748 89
imp 20743 20749
imp 20750 89
imp 20751 114
imp 20739 20752
all 20753
= 522 472
imp 20755 89
all 20756
imp 20757 89
imp 20758 89
imp 470 20759
imp 20760 89
= 522 627
imp 20762 89
all 20763
imp 20764 89
imp 20765 89
imp 626 20766
imp 20767 89
imp 20768 114
imp 20761 20769
all 20770
all 20771
all 20772
spec 640 5 3218
spec 20773 1 20774
spec 638 0 20775
spec 20754 17 20776
spec 20727 51 20777
mp 1314 20778 3218
mp 759 20779 3218
intro 20780
mp 1314 3218 3218
intro 20782
intro 20783
mp 1394 3218 20784
intro 20785
dne 20786
mp 1314 20781 20787
intro 20788
mp 1392 3218 3218
intro 20790
intro 20791
mp 1394 3218 20792
intro 20793
dne 20794
mp 1392 20789 20795
intro 20796
mp 1395 3218 3218
intro 20798
intro 20799
mp 1397 3218 20800
intro 20801
dne 20802
mp 1395 20797 20803
intro 20804
mp 1397 3218 20113
intro 20806
dne 20807
mp 759 20805 20808
intro 20809
mp 1398 20810 3218
mp 20701 3218 20811
intro 20812
gen 20813
mp 1400 3218 20814
intro 20815
dne 20816
mp 20700 3218 20817
intro 20818
gen 20819
mp 1403 3218 20820
intro 20821
dne 20822
intro 20823
gen 20824
gen 20825
mp 1408 20699 20826
intro 20827
spec 20727 0 20777
mp 1314 20829 3218
mp 741 20830 3218
intro 20831
mp 1358 3218 3218
intro 20833
intro 20834
mp 1360 3218 20835
intro 20836
dne 20837
mp 1358 20832 20838
intro 20839
mp 1360 3218 20784
intro 20841
dne 20842
mp 1314 20840 20843
intro 20844
mp 1361 3218 3218
intro 20846
intro 20847
mp 1363 3218 20848
intro 20849
dne 20850
mp 1361 20845 20851
intro 20852
mp 1363 3218 20675
intro 20854
dne 20855
mp 741 20853 20856
intro 20857
mp 1364 20858 3218
mp 1255 3218 20859
intro 20860
gen 20861
mp 1366 3218 20862
intro 20863
dne 20864
mp 1256 3218 20865
intro 20866
gen 20867
mp 1369 3218 20868
intro 20869
dne 20870
intro 20871
gen 20872
gen 20873
mp 1373 20828 20874
intro 20875
mp 1257 3218 16034
spec 1267 1 3218
mp 1297 20878 3218
intro 20879
intro 20880
mp 1270 20877 20881
intro 20882
intro 20883
gen 20884
gen 20885
gen 20886
gen 20887
mp 1302 20876 20888
intro 20889
mp 503 15720 15676
= 157 374
imp 20892 89
imp 1164 20893
imp 20894 89
imp 20895 89
all 20896
imp 20897 89
imp 369 20898
imp 20899 89
imp 12681 20900
mp 20899 3218 3218
intro 20902
intro 20903
mp 20901 3218 20904
intro 20905
dne 20906
mp 369 20907 12803
imp 19604 197
= 12694 522
imp 20910 89
imp 1031 20911
imp 20912 89
= 137 122
imp 20914 1244
imp 20915 89
imp 20913 20916
imp 15757 20917
spec 15786 17 15842
spec 20918 1 20919
mp 15748 20920 3218
mp 20895 20921 3218
mp 19604 3218 3218
intro 20923
intro 20924
mp 20909 20922 20925
intro 20926
dne 20927
intro 20928
mp 20892 3218 3218
intro 20930
intro 20931
mp 20894 3218 20932
intro 20933
dne 20934
mp 20892 20929 20935
intro 20936
mp 1164 3218 3218
intro 20938
intro 20939
mp 20894 3218 20940
intro 20941
dne 20942
mp 1164 20937 20943
intro 20944
mp 20895 20945 3218
mp 19604 3218 20946
intro 20947
gen 20948
mp 20897 20908 20949
intro 20950
dne 20951
intro 20952
mp 1263 20953 15901
intro 20954
mp 1261 20955 15909
intro 20956
mp 1266 20957 3218
mp 37 3218 20958
intro 20959
gen 20960
mp 1268 20891 20961
intro 20962
dne 20963
mp 114 3218 20964
intro 20965
mp 1274 3218 3218
intro 20967
intro 20968
mp 1285 3218 20969
intro 20970
dne 20971
mp 1255 20972 3218
subst 9107 1 0 20973 9124
mp 1257 3218 3218
intro 20975
intro 20976
mp 1272 3218 20977
intro 20978
dne 20979
mp 1255 20980 3218
subst 1243 0 1 20974 20981
mp 114 3218 20982
intro 20983
mp 15647 20966 20984
intro 20985
dne 20986
intro 20987
intro 20988
gen 20989
gen 20990
gen 20991
gen 20992
mp 1292 20890 20993
intro 20994
= 374 203
imp 20996 89
all 20997
spec 347 137 3218
= 226 293
imp 21000 89
all 21001
imp 21002 89
imp 2108 239
imp 2282 21004
spec 5085 178 5086
spec 21005 137 21006
spec 16024 17 16025
mp 15669 21008 15671
mp 21003 21007 21009
intro 15855
intro 21011
mp 1234 3218 21012
intro 21013
dne 21014
mp 1229 21010 21015
mp 1970 20999 21016
= 137 17
imp 1242 89
imp 21018 21019
imp 21020 89
= 572 6
imp 21022 89
all 21023
imp 21024 89
* 203 137
+ 21026 122
= 21027 522
imp 21028 89
imp 21025 21029
imp 21030 89
* 203 17
+ 21032 5
= 21033 522
imp 21034 89
imp 183 21035
imp 21036 89
= 123 374
imp 21038 89
all 21039
imp 21040 89
= 8 522
imp 21042 89
all 21043
imp 21044 89
imp 21045 4639
imp 17069 21046
spec 224 137 3218
spec 21047 17 21048
= 675 178
imp 21050 89
all 21051
imp 21052 89
* 6 122
+ 21054 17
= 21055 529
+ 58 137
= 21057 529
imp 21058 373
imp 21056 21059
imp 21053 21060
= 572 293
imp 21062 89
all 21063
imp 21064 89
* 178 5
+ 21066 122
= 21067 700
+ 16068 374
= 21069 700
imp 21070 214
imp 21068 21071
imp 21065 21072
all 21073
= 2055 571
imp 21075 89
all 21076
imp 21077 89
+ 2705 137
= 21079 902
= 597 902
imp 21081 214
imp 21080 21082
imp 21078 21083
all 21084
all 21085
= 579 764
= 582 764
imp 21088 214
imp 21087 21089
imp 577 21090
all 21091
all 21092
all 21093
= 579 1315
= 582 1315
imp 21096 214
imp 21095 21097
imp 577 21098
all 21099
all 21100
all 21101
all 21102
spec 591 522 3218
spec 21103 1 21104
spec 21094 5 21105
spec 21086 122 21106
spec 21074 17 21107
spec 21061 137 21108
mp 183 21109 3218
mp 21034 21110 3218
mp 21028 21111 3218
mp 13251 21049 21112
= 2055 178
imp 21114 89
all 21115
imp 21116 89
* 6 374
+ 21118 137
= 21119 529
+ 58 17
= 21121 529
imp 21122 21045
imp 21120 21123
imp 21117 21124
= 1731 293
imp 21126 89
all 21127
imp 21128 89
+ 21066 374
= 21130 700
+ 16068 122
= 21132 700
imp 21133 214
imp 21131 21134
imp 21129 21135
all 21136
= 2889 571
imp 21138 89
all 21139
imp 21140 89
+ 2705 522
= 21142 902
imp 21143 21082
imp 21141 21144
all 21145
all 21146
spec 21094 122 21105
spec 21147 5 21148
spec 21137 137 21149
spec 21125 17 21150
mp 21025 21151 3218
mp 21028 21152 3218
mp 21034 21153 3218
mp 21041 21113 21154
mp 21018 3218 21155
+ 21026 5
= 21027 21157
= 3907 42
imp 21159 21018
= 10119 13
imp 21161 15780
all 21162
spec 46 122 3218
spec 21163 5 21164
spec 21160 21026 21165
= 21119 1
= 21055 21121
subst 5602 137 17 21155 5948
refl 21033
law 21170
subst 21168 17 137 21169 21171
= 1 21055
subst 21173 21033 522 3218 21171
subst 3859 21033 21157 21172 21174
subst 21167 522 21157 21175 3218
mp 21158 21166 21176
mp 1242 21156 21177
intro 21178
intro 21179
mp 21034 3218 3218
intro 21181
intro 21182
mp 21036 3218 21183
intro 21184
dne 21185
mp 21034 21180 21186
intro 21187
mp 183 3218 3218
intro 21189
intro 21190
mp 21036 3218 21191
intro 21192
dne 21193
mp 183 21188 21194
intro 21195
+ 1590 17
= 21197 529
imp 21198 89
imp 15159 21199
imp 21200 89
subst 21201 374 203 3218 3218
mp 21037 21196 21202
intro 21203
mp 21028 3218 3218
intro 21205
intro 21206
mp 21030 3218 21207
intro 21208
dne 21209
mp 21028 21204 21210
intro 21211
mp 21025 3218 3218
intro 21213
intro 21214
mp 21030 3218 21215
intro 21216
dne 21217
mp 21025 21212 21218
intro 21219
+ 7545 137
= 21221 529
imp 21222 89
imp 15099 21223
imp 21224 89
subst 21225 374 203 3218 3218
mp 21031 21220 21226
mp 21021 3218 21227
intro 21228
gen 21229
mp 20998 21017 21230
intro 21231
dne 21232
intro 21233
intro 21234
gen 21235
gen 21236
gen 21237
gen 21238
gen 21239
gen 21240
mp 1254 20995 21241
intro 21242
imp 1438 89
all 21244
imp 21245 89
imp 1223 21246
all 21247
imp 1370 89
all 21249
imp 21250 89
ind 1223
spec 21249 0 3218
spec 858 1 3218
mp 858 21253 21254
intro 21255
mp 21251 21252 21256
imp 18421 89
all 21258
imp 21259 89
imp 1117 89
all 21261
imp 1899 89
all 21263
imp 21264 89
spec 1014 17 3218
spec 21265 5 21266
imp 13448 1499
all 21268
imp 21269 89
imp 9181 21270
imp 21271 89
imp 21272 89
imp 741 21273
imp 21274 89
imp 21275 89
all 21276
imp 21277 89
imp 21278 89
all 21279
imp 21280 89
imp 21281 89
all 21282
imp 21283 89
spec 21282 8 3218
imp 2067 1502
imp 21286 89
imp 21287 89
imp 741 21288
imp 21289 89
imp 21290 89
all 21291
imp 21292 89
imp 21293 89
all 21294
imp 21295 89
= 15425 9168
imp 21297 89
all 21298
imp 21299 89
+ 9173 2540
= 17 21301
imp 21302 89
all 21303
imp 21304 89
imp 21305 89
imp 21300 21306
imp 21307 89
imp 21308 21270
imp 21309 89
imp 21310 89
imp 741 21311
imp 21312 89
imp 21313 89
all 21314
imp 21315 89
imp 21316 89
all 21317
imp 21318 89
imp 1560 21319
imp 21296 21320
= 1120 9301
imp 21322 89
all 21323
imp 21324 89
+ 9306 1118
= 17 21326
imp 21327 89
all 21328
imp 21329 89
imp 21330 89
imp 21325 21331
imp 21332 89
imp 2322 12395
all 21334
imp 21335 89
imp 21333 21336
imp 21337 89
imp 21338 89
imp 741 21339
imp 21340 89
imp 21341 89
all 21342
imp 21343 89
imp 21344 89
all 21345
imp 21346 89
imp 9260 21347
imp 18435 21348
all 21349
imp 1031 1845
all 21351
imp 21352 89
imp 1027 21353
imp 21354 89
imp 21355 89
imp 741 21356
imp 21357 89
imp 21358 89
all 21359
imp 21360 89
imp 21361 89
all 21362
imp 21363 89
imp 1140 1845
all 21365
imp 21366 89
imp 1136 21367
imp 21368 89
imp 21369 89
imp 741 21370
imp 21371 89
imp 21372 89
all 21373
imp 21374 89
imp 21375 89
all 21376
imp 21377 89
imp 1345 21378
imp 21364 21379
all 21380
all 21381
spec 1159 122 3218
spec 21382 17 21383
spec 21350 5 21384
spec 21321 1 21385
mp 1087 21386 3218
mp 1117 21387 3218
mp 1154 21285 21388
intro 21389
mp 21284 3218 21390
intro 21391
gen 21392
mp 21262 21267 21393
intro 21394
dne 21395
mp 21260 3218 21396
intro 21397
gen 21398
mp 1222 3218 21399
intro 21400
dne 21401
intro 21402
gen 21403
mp 21248 21257 21404
gen 21405
mp 1225 21243 21406
intro 21407
s 11016
+ 21409 1
= 21410 9168
imp 21411 89
all 21412
imp 21413 89
+ 9173 11016
= 17 21415
imp 21416 89
all 21417
imp 21418 89
imp 21419 89
imp 21414 21420
imp 21421 89
imp 21422 21270
imp 21423 89
imp 21424 89
imp 741 21425
imp 21426 89
imp 21427 89
all 21428
imp 21429 89
imp 21430 89
all 21431
imp 21432 89
s 12121
+ 21434 1
= 21435 9301
imp 21436 89
all 21437
imp 21438 89
+ 9306 12121
= 17 21440
imp 21441 89
all 21442
imp 21443 89
imp 21444 89
imp 21439 21445
imp 21446 89
imp 21447 21336
imp 21448 89
imp 21449 89
imp 741 21450
imp 21451 89
imp 21452 89
all 21453
imp 21454 89
imp 21455 89
all 21456
imp 21457 89
= 7 391
imp 21459 89
all 21460
imp 21461 89
* 1 391
+ 21463 5
= 522 21464
imp 21465 89
all 21466
imp 21467 89
imp 21468 89
imp 21462 21469
imp 21470 89
imp 21471 335
imp 9295 21472
all 21473
all 21474
imp 21475 89
imp 21447 21476
imp 21477 89
imp 21478 89
all 21479
imp 21480 89
imp 21481 89
all 21482
imp 538 335
imp 19089 21484
all 21485
all 21486
imp 21487 89
imp 19108 21488
imp 21489 89
imp 21490 89
all 21491
imp 21492 89
imp 21493 89
all 21494
imp 21495 89
= 902 702
imp 21497 89
all 21498
imp 21499 89
imp 21500 89
imp 699 21501
imp 21502 89
imp 21503 335
imp 693 21504
all 21505
all 21506
imp 21507 89
imp 689 21508
imp 21509 89
imp 21510 89
all 21511
imp 21512 89
imp 21513 89
all 21514
imp 21515 89
all 21516
all 21517
spec 725 5 3218
spec 21518 1 21519
spec 723 571 21520
spec 21496 2490 21521
+ 529 522
s 21523
+ 21524 1
= 21525 19095
imp 21526 89
all 21527
imp 21528 89
+ 19100 21523
= 17 21530
imp 21531 89
all 21532
imp 21533 89
imp 21534 89
imp 21529 21535
imp 21536 89
imp 13277 1845
all 21538
imp 21539 89
imp 21537 21540
imp 21541 89
imp 21542 89
imp 741 21543
imp 21544 89
imp 21545 89
all 21546
imp 21547 89
imp 21548 89
all 21549
imp 21550 89
+ 700 529
s 21552
+ 21553 1
= 21554 19132
imp 21555 89
all 21556
imp 21557 89
+ 19137 21552
= 17 21559
imp 21560 89
all 21561
imp 21562 89
imp 21563 89
imp 21558 21564
imp 21565 89
imp 13303 12520
all 21567
imp 21568 89
imp 21566 21569
imp 21570 89
imp 21571 89
imp 741 21572
imp 21573 89
imp 21574 89
all 21575
imp 21576 89
imp 21577 89
all 21578
imp 21579 89
= 122 734
imp 21581 89
all 21582
imp 21583 89
imp 21584 89
imp 732 21585
imp 21586 89
= 122 21530
imp 21588 89
all 21589
imp 21590 89
imp 21591 89
imp 21529 21592
imp 21593 89
= 522 825
imp 21595 89
all 21596
imp 21597 89
imp 21598 89
imp 823 21599
imp 21600 89
imp 21601 89
imp 1834 21602
imp 21603 89
imp 21604 89
imp 20761 21605
imp 21606 89
imp 21607 89
all 21608
imp 21609 89
imp 21610 89
all 21611
imp 21612 89
imp 13277 21613
all 21614
imp 21615 89
imp 21594 21616
imp 21617 89
imp 21618 89
imp 21587 21619
imp 21620 89
imp 21621 89
all 21622
imp 21623 89
spec 21578 5 3218
spec 21622 1 3218
s 13608
= 7 21627
imp 21628 89
all 21629
imp 21630 89
* 1 21627
+ 21632 5
= 374 21633
imp 21634 89
all 21635
imp 21636 89
imp 21637 89
imp 21631 21638
imp 21639 89
imp 21640 20725
imp 13273 21641
spec 21474 0 3218
spec 21642 0 21643
spec 230 522 3218
mp 2317 21644 21645
mp 20399 21646 3218
mp 741 3218 21647
mp 21447 3218 3218
imp 3858 89
imp 12384 20430
imp 21651 89
imp 21652 89
imp 20414 21653
imp 21654 89
imp 21655 89
all 21656
imp 21657 89
imp 21658 89
all 21659
imp 1834 20483
imp 21661 89
imp 21662 89
imp 20467 21663
imp 21664 89
imp 21665 89
all 21666
imp 21667 89
imp 21668 89
all 21669
imp 21670 89
imp 12495 21671
spec 21672 1 3218
mp 1803 21673 3218
* 571 374
s 21675
= 179 21676
imp 21677 89
all 21678
imp 21679 89
* 1 21676
+ 21681 17
= 522 21682
imp 21683 89
all 21684
imp 21685 89
imp 21686 89
imp 21680 21687
imp 21688 89
imp 13119 1549
imp 21690 89
imp 21691 89
imp 759 21692
imp 21693 89
imp 21694 89
all 21695
imp 21696 89
imp 21697 89
all 21698
imp 21699 89
* 979 374
s 21701
= 816 21702
imp 21703 89
all 21704
imp 21705 89
* 1 21702
+ 21707 18
= 522 21708
imp 21709 89
all 21710
imp 21711 89
imp 21712 89
imp 21706 21713
imp 21714 89
imp 21715 89
imp 21700 21716
imp 21717 89
imp 21718 89
imp 21689 21719
imp 21720 89
imp 21721 89
all 21722
imp 21723 89
imp 21724 89
all 21725
imp 21726 89
* 573 522
s 21728
= 179 21729
imp 21730 89
all 21731
imp 21732 89
* 1 21729
+ 21734 17
= 529 21735
imp 21736 89
all 21737
imp 21738 89
imp 21739 89
imp 21733 21740
imp 21741 89
imp 16523 9194
imp 21743 89
imp 21744 89
imp 759 21745
imp 21746 89
imp 21747 89
all 21748
imp 21749 89
imp 21750 89
all 21751
imp 21752 89
* 1121 522
s 21754
= 816 21755
imp 21756 89
all 21757
imp 21758 89
* 1 21755
+ 21760 18
= 529 21761
imp 21762 89
all 21763
imp 21764 89
imp 21765 89
imp 21759 21766
imp 21767 89
imp 21768 89
imp 21753 21769
imp 21770 89
imp 21771 89
imp 21742 21772
imp 21773 89
imp 21774 89
all 21775
imp 21776 89
imp 21777 89
all 21778
imp 21779 89
= 675 21676
imp 21781 89
all 21782
imp 21783 89
+ 21681 122
= 522 21785
imp 21786 89
all 21787
imp 21788 89
imp 21789 89
imp 21784 21790
imp 21791 89
+ 15455 1
= 21793 21702
imp 21794 89
all 21795
imp 21796 89
+ 21707 145
= 522 21798
imp 21799 89
all 21800
imp 21801 89
imp 21802 89
imp 21797 21803
imp 21804 89
imp 21805 89
imp 21700 21806
imp 21807 89
imp 21808 89
imp 21792 21809
imp 21810 89
imp 21811 89
all 21812
imp 21813 89
spec 21778 5 3218
spec 21812 1 3218
= 675 3018
imp 21817 89
all 21818
imp 21819 89
= 572 2786
imp 21821 89
all 21822
imp 21823 89
* 571 529
s 21825
= 7 21826
imp 21827 89
all 21828
imp 21829 89
* 1 21826
+ 21831 5
= 700 21832
imp 21833 89
all 21834
imp 21835 89
imp 21836 89
imp 21830 21837
imp 21838 89
= 7 21676
imp 21840 89
all 21841
imp 21842 89
+ 21681 5
= 522 21844
imp 21845 89
all 21846
imp 21847 89
imp 21848 89
imp 21843 21849
imp 21850 89
imp 21839 21851
imp 21824 21852
= 179 2858
imp 21854 89
all 21855
imp 21856 89
imp 21857 912
all 21858
spec 21859 17 3218
spec 21853 5 21860
mp 21820 21861 3218
mp 20414 21862 3218
mp 479 3218 21863
mp 12384 3218 3218
= 16887 3018
imp 21866 89
all 21867
imp 21868 89
= 16892 2786
imp 21870 89
all 21871
imp 21872 89
* 979 529
s 21874
= 7 21875
imp 21876 89
all 21877
imp 21878 89
* 1 21875
+ 21880 5
= 700 21881
imp 21882 89
all 21883
imp 21884 89
imp 21885 89
imp 21879 21886
imp 21887 89
= 7 21702
imp 21889 89
all 21890
imp 21891 89
+ 21707 5
= 522 21893
imp 21894 89
all 21895
imp 21896 89
imp 21897 89
imp 21892 21898
imp 21899 89
imp 21888 21900
imp 21873 21901
spec 21859 178 3218
spec 21902 8 21903
= 675 764
imp 21905 89
all 21906
imp 21907 89
= 16892 6
imp 21909 89
all 21910
imp 21911 89
imp 2108 21912
spec 185 178 3218
spec 21913 902 21914
mp 21908 21915 3218
mp 21869 21904 21916
mp 20429 21917 3218
mp 832 21865 21918
intro 21919
mp 12386 21864 21920
intro 21921
mp 12389 21816 21922
intro 21923
mp 21814 21815 21924
intro 21925
intro 21926
mp 20429 3218 3218
intro 21928
intro 21929
mp 21651 3218 21930
intro 21931
dne 21932
mp 20429 21927 21933
intro 21934
intro 21865
intro 21936
mp 21651 3218 21937
intro 21938
dne 21939
mp 12384 21935 21940
intro 21941
mp 21652 3218 3218
intro 21943
intro 21944
mp 21654 3218 21945
intro 21946
dne 21947
mp 21652 21942 21948
intro 21949
mp 20414 3218 3218
intro 21951
intro 21952
mp 21654 3218 21953
intro 21954
dne 21955
mp 20414 21950 21956
intro 21957
mp 21655 21958 3218
mp 21780 3218 21959
intro 21960
gen 21961
mp 21657 3218 21962
intro 21963
dne 21964
mp 21727 3218 21965
intro 21966
gen 21967
mp 21660 21674 21968
intro 21969
dne 21970
intro 21971
= 8 700
imp 21973 89
all 21974
imp 21975 89
spec 220 1 3218
spec 219 529 21977
spec 262 1 3218
spec 261 529 21979
mp 2322 21980 3218
mp 21976 21978 21981
mp 21650 21982 3218
mp 1803 21972 21983
mp 12395 3218 21984
intro 21985
= 816 19829
imp 21987 89
all 21988
imp 21989 89
+ 19834 18
= 522 21991
imp 21992 89
all 21993
imp 21994 89
imp 21995 89
imp 21990 21996
imp 21997 89
imp 21998 89
imp 1834 21999
imp 22000 89
imp 22001 89
imp 20001 22002
imp 22003 89
imp 22004 89
all 22005
imp 22006 89
imp 22007 89
all 22008
imp 22009 89
subst 9107 1 529 3218 9124
* 3054 122
s 22012
= 3091 22013
imp 22014 89
all 22015
imp 22016 89
* 1 22013
+ 22018 700
= 137 22019
imp 22020 89
all 22021
imp 22022 89
imp 22023 89
imp 22017 22024
imp 22025 89
imp 2998 1474
all 22027
all 22028
imp 16369 89
imp 22029 22030
imp 22031 89
imp 22032 89
imp 759 22033
imp 22034 89
imp 22035 89
all 22036
imp 22037 89
imp 22038 89
all 22039
imp 22040 89
+ 700 5
s 22042
+ 22043 1
* 5101 122
s 22045
= 22044 22046
imp 22047 89
all 22048
imp 22049 89
* 1 22046
+ 22051 22042
= 137 22052
imp 22053 89
all 22054
imp 22055 89
imp 22056 89
imp 22050 22057
imp 22058 89
imp 22059 89
imp 22041 22060
imp 22061 89
imp 22062 89
imp 22026 22063
imp 22064 89
imp 22065 89
all 22066
imp 22067 89
* 3018 137
s 22069
= 179 22070
imp 22071 89
all 22072
imp 22073 89
* 1 22070
+ 22075 17
= 374 22076
imp 22077 89
all 22078
imp 22079 89
imp 22080 89
imp 22074 22081
imp 22082 89
imp 3053 3963
imp 22084 89
imp 22085 89
imp 759 22086
imp 22087 89
imp 22088 89
all 22089
imp 22090 89
imp 22091 89
all 22092
imp 22093 89
* 5104 137
s 22095
= 816 22096
imp 22097 89
all 22098
imp 22099 89
* 1 22096
+ 22101 18
= 374 22102
imp 22103 89
all 22104
imp 22105 89
imp 22106 89
imp 22100 22107
imp 22108 89
imp 22109 89
imp 22094 22110
imp 22111 89
imp 22112 89
imp 22083 22113
imp 22114 89
imp 22115 89
all 22116
imp 22117 89
imp 22118 89
spec 22119 522 3218
* 2318 17
s 22121
= 2889 22122
imp 22123 89
all 22124
imp 22125 89
* 1 22122
+ 22127 529
= 122 22128
imp 22129 89
all 22130
imp 22131 89
imp 22132 89
imp 22126 22133
imp 22134 89
= 3091 13006
imp 22136 89
all 22137
imp 22138 89
+ 13011 700
= 17 22140
imp 22141 89
all 22142
imp 22143 89
imp 22144 89
imp 22139 22145
imp 22146 89
imp 22147 89
imp 20273 22148
imp 22149 89
imp 22150 89
imp 759 22151
imp 22152 89
imp 22153 89
all 22154
imp 22155 89
imp 22156 89
all 22157
imp 22158 89
* 19093 17
s 22160
= 21525 22161
imp 22162 89
all 22163
imp 22164 89
* 1 22161
+ 22166 21523
= 122 22167
imp 22168 89
all 22169
imp 22170 89
imp 22171 89
imp 22165 22172
imp 22173 89
imp 22174 89
imp 22159 22175
imp 22176 89
imp 22177 89
imp 22135 22178
imp 22179 89
spec 22066 374 3218
* 2318 137
s 22182
= 2889 22183
imp 22184 89
all 22185
imp 22186 89
* 1 22183
+ 22188 529
= 374 22189
imp 22190 89
all 22191
imp 22192 89
imp 22193 89
imp 22187 22194
imp 22195 89
= 3091 2318
imp 22197 89
all 22198
imp 22199 89
= 3055 3054
imp 22201 89
all 22202
imp 22203 89
* 3054 374
s 22205
= 7 22206
imp 22207 89
all 22208
imp 22209 89
* 1 22206
+ 22211 5
= 522 22212
imp 22213 89
all 22214
imp 22215 89
imp 22216 89
imp 22210 22217
imp 22218 89
= 7 22013
imp 22220 89
all 22221
imp 22222 89
+ 22018 5
= 137 22224
imp 22225 89
all 22226
imp 22227 89
imp 22228 89
imp 22223 22229
imp 22230 89
imp 22219 22231
imp 22204 22232
imp 538 926
imp 19089 22234
all 22235
spec 22236 529 3218
spec 22233 522 22237
spec 102 1620 3218
mp 22200 22238 22239
mp 22196 22240 3218
mp 22135 3218 22241
mp 22159 3218 3218
mp 22174 22243 3218
intro 22244
mp 22177 22242 22245
intro 22246
mp 22180 22181 22247
intro 22248
mp 22068 22120 22249
intro 22250
subst 22010 529 1 22011 22251
mp 12395 3218 22252
intro 22253
mp 21650 21986 22254
intro 22255
dne 22256
intro 22257
gen 22258
mp 21335 21649 22259
intro 22260
mp 21449 21648 22261
intro 22262
mp 21452 21626 22263
intro 22264
mp 21624 21625 22265
intro 22266
intro 22267
mp 21475 3218 3218
intro 22269
intro 22270
mp 21477 3218 22271
intro 22272
dne 22273
mp 21475 22268 22274
intro 22275
intro 21649
intro 22277
mp 21477 3218 22278
intro 22279
dne 22280
mp 21447 22276 22281
intro 22282
mp 21478 22283 3218
mp 21580 3218 22284
intro 22285
gen 22286
mp 21480 3218 22287
intro 22288
dne 22289
mp 21551 3218 22290
intro 22291
gen 22292
mp 21483 21522 22293
intro 22294
dne 22295
intro 22296
mp 1075 3218 3218
intro 22298
intro 22299
mp 1077 3218 22300
intro 22301
dne 22302
mp 1075 22297 22303
intro 22304
mp 1027 3218 3218
intro 22306
intro 22307
mp 1077 3218 22308
intro 22309
dne 22310
mp 1027 22305 22311
intro 22312
mp 1078 3218 3218
intro 22314
intro 22315
mp 1080 3218 22316
intro 22317
dne 22318
mp 1078 22313 22319
intro 22320
mp 1080 3218 20675
intro 22322
dne 22323
mp 741 22321 22324
intro 22325
mp 1081 22326 3218
mp 21458 3218 22327
intro 22328
gen 22329
mp 1083 3218 22330
intro 22331
dne 22332
mp 21433 3218 22333
intro 22334
gen 22335
mp 1086 3218 22336
intro 22337
dne 22338
intro 22339
intro 22340
gen 22341
gen 22342
gen 22343
gen 22344
mp 1160 21408 22345
intro 22346
imp 1589 89
all 22348
imp 22349 89
imp 1013 22350
all 22351
imp 1404 89
all 22353
imp 22354 89
ind 1013
spec 22353 51 3218
mp 894 22357 17340
intro 22358
mp 22355 22356 22359
imp 1651 89
all 22361
imp 22362 89
spec 22361 7821 3218
s 10244
+ 22365 1
= 22366 1123
imp 22367 89
all 22368
imp 22369 89
+ 1128 10244
= 17 22371
imp 22372 89
all 22373
imp 22374 89
imp 22375 89
imp 22370 22376
imp 22377 89
imp 22378 89
imp 1627 22379
imp 22380 89
imp 22381 89
imp 759 22382
imp 22383 89
imp 22384 89
all 22385
imp 22386 89
imp 22387 89
all 22388
imp 22389 89
imp 1117 22390
= 14837 981
imp 22392 89
all 22393
imp 22394 89
+ 986 10315
= 17 22396
imp 22397 89
all 22398
imp 22399 89
imp 22400 89
imp 22395 22401
imp 22402 89
imp 22403 89
imp 10518 22404
imp 22405 89
imp 22406 89
imp 759 22407
imp 22408 89
imp 22409 89
all 22410
imp 22411 89
imp 22412 89
all 22413
imp 22414 89
imp 1899 22415
all 22416
spec 1009 17 3218
spec 22417 5 22418
spec 22391 1 22419
mp 967 22420 3218
mp 1006 22364 22421
intro 22422
mp 22363 3218 22423
intro 22424
gen 22425
mp 1012 3218 22426
intro 22427
dne 22428
intro 22429
gen 22430
mp 22352 22360 22431
gen 22432
mp 1015 22347 22433
intro 22434
* 374 529
s 22436
+ 22437 1
= 22438 9168
imp 22439 89
all 22440
imp 22441 89
+ 9173 22436
= 17 22443
imp 22444 89
all 22445
imp 22446 89
imp 22447 89
imp 22442 22448
imp 22449 89
imp 22450 89
imp 9267 22451
imp 22452 89
imp 22453 89
imp 759 22454
imp 22455 89
imp 22456 89
all 22457
imp 22458 89
imp 22459 89
all 22460
imp 22461 89
imp 9162 21472
all 22463
all 22464
imp 22465 89
imp 22450 22466
imp 22467 89
imp 22468 89
all 22469
imp 22470 89
imp 22471 89
all 22472
imp 9295 21484
all 22474
all 22475
imp 22476 89
imp 9314 22477
imp 22478 89
imp 22479 89
all 22480
imp 22481 89
imp 22482 89
all 22483
imp 22484 89
spec 723 293 21520
spec 22485 2615 22486
* 522 700
s 22488
+ 22489 1
= 22490 9301
imp 22491 89
all 22492
imp 22493 89
+ 9306 22488
= 17 22495
imp 22496 89
all 22497
imp 22498 89
imp 22499 89
imp 22494 22500
imp 22501 89
imp 22502 89
imp 9298 22503
imp 22504 89
imp 22505 89
imp 759 22506
imp 22507 89
imp 22508 89
all 22509
imp 22510 89
imp 22511 89
all 22512
imp 22513 89
imp 19089 1331
all 22515
all 22516
* 529 902
s 22518
+ 22519 1
= 22520 19095
imp 22521 89
all 22522
imp 22523 89
+ 19100 22518
= 17 22525
imp 22526 89
all 22527
imp 22528 89
imp 22529 89
imp 22524 22530
imp 22531 89
imp 22532 89
imp 22517 22533
imp 22534 89
imp 22535 89
imp 759 22536
imp 22537 89
imp 22538 89
all 22539
imp 22540 89
imp 22541 89
all 22542
imp 22543 89
= 122 752
imp 22545 89
all 22546
imp 22547 89
imp 22548 89
imp 751 22549
imp 22550 89
= 374 776
imp 22552 89
all 22553
imp 22554 89
imp 22555 89
imp 774 22556
imp 22557 89
imp 19708 22558
imp 9295 22559
all 22560
all 22561
= 122 22495
imp 22563 89
all 22564
imp 22565 89
imp 22566 89
imp 22494 22567
imp 22568 89
imp 22569 89
imp 22562 22570
imp 22571 89
imp 22572 89
imp 22551 22573
imp 22574 89
imp 22575 89
all 22576
imp 22577 89
spec 22542 5 3218
spec 22576 1 3218
= 747 20386
imp 22581 89
all 22582
imp 22583 89
+ 20391 51
= 137 22585
imp 22586 89
all 22587
imp 22588 89
imp 22589 89
imp 22584 22590
imp 22591 89
imp 2317 21641
spec 22464 0 3218
spec 22593 51 22594
spec 230 374 3218
mp 13442 22595 22596
mp 22592 22597 3218
mp 759 3218 22598
= 5 529
imp 22600 89
* 768 374
s 22602
= 1520 22603
imp 22604 89
all 22605
imp 22606 89
* 1 22603
+ 22608 1518
= 522 22609
imp 22610 89
all 22611
imp 22612 89
imp 22613 89
imp 22607 22614
imp 22615 89
+ 768 1
= 22617 2318
imp 22618 89
all 22619
imp 22620 89
= 16887 3054
imp 22622 89
all 22623
imp 22624 89
= 7 20416
imp 22626 89
all 22627
imp 22628 89
+ 20421 5
= 529 22630
imp 22631 89
all 22632
imp 22633 89
imp 22634 89
imp 22629 22635
imp 22636 89
= 7 819
imp 22638 89
all 22639
imp 22640 89
+ 824 5
= 374 22642
imp 22643 89
all 22644
imp 22645 89
imp 22646 89
imp 22641 22647
imp 22648 89
imp 22637 22649
imp 22625 22650
imp 709 21471
imp 19089 22652
all 22653
spec 22654 6 3218
spec 22651 11524 22655
= 16887 6
imp 22657 89
all 22658
imp 22659 89
imp 15159 22660
spec 185 6 3218
spec 22661 529 22662
mp 1517 22663 3218
mp 22621 22656 22664
= 767 20416
imp 22666 89
all 22667
imp 22668 89
+ 20421 765
= 529 22670
imp 22671 89
all 22672
imp 22673 89
imp 22674 89
imp 22669 22675
imp 22676 89
imp 20575 22677
imp 15810 22678
* 768 529
s 22680
= 1318 22681
imp 22682 89
all 22683
imp 22684 89
* 1 22681
+ 22686 1316
= 700 22687
imp 22688 89
all 22689
imp 22690 89
imp 22691 89
imp 22685 22692
imp 22693 89
imp 709 22694
imp 7590 22695
all 22696
spec 22697 5 3218
spec 22679 1 22698
mp 1517 22699 3218
all 22654
imp 19127 912
all 22702
all 22703
= 675 3054
imp 22705 89
all 22706
imp 22707 89
imp 634 20575
imp 22708 22709
imp 22704 22710
* 178 902
s 22712
= 7 22713
imp 22714 89
all 22715
imp 22716 89
* 1 22713
+ 22718 5
= 764 22719
imp 22720 89
all 22721
imp 22722 89
imp 22723 89
imp 22717 22724
imp 22725 89
imp 22726 709
imp 21857 22727
all 22728
all 22729
imp 21471 709
imp 19089 22731
imp 22730 22732
all 22733
* 178 764
s 22735
= 7 22736
imp 22737 89
all 22738
imp 22739 89
* 1 22736
+ 22741 5
= 1315 22742
imp 22743 89
all 22744
imp 22745 89
imp 22746 89
imp 22740 22747
imp 22748 89
imp 22749 911
imp 521 22750
all 22751
all 22752
imp 538 911
imp 919 22754
imp 22753 22755
all 22756
all 22757
* 178 1315
s 22759
= 7 22760
imp 22761 89
all 22762
imp 22763 89
* 1 22760
+ 22765 5
= 1165 22766
imp 22767 89
all 22768
imp 22769 89
imp 22770 89
imp 22764 22771
imp 22772 89
= 764 531
imp 22774 89
all 22775
imp 22776 89
imp 22777 89
imp 528 22778
imp 22779 89
imp 22773 22780
imp 521 22781
all 22782
all 22783
= 700 653
imp 22785 89
all 22786
imp 22787 89
imp 22788 89
imp 651 22789
imp 22790 89
imp 22791 22726
imp 919 22792
imp 22784 22793
all 22794
all 22795
all 22796
* 178 1165
s 22798
= 7 22799
imp 22800 89
all 22801
imp 22802 89
* 1 22799
+ 22804 5
= 1032 22805
imp 22806 89
all 22807
imp 22808 89
imp 22809 89
imp 22803 22810
imp 22811 89
imp 22812 538
imp 521 22813
all 22814
all 22815
imp 926 22749
imp 919 22817
imp 22816 22818
all 22819
all 22820
all 22821
all 22822
= 1458 904
imp 22824 89
all 22825
imp 22826 89
imp 22827 89
imp 901 22828
imp 22829 89
imp 22830 538
imp 521 22831
all 22832
all 22833
= 1165 531
imp 22835 89
all 22836
imp 22837 89
imp 22838 89
imp 528 22839
imp 22840 89
imp 926 22841
imp 919 22842
imp 22834 22843
all 22844
all 22845
all 22846
all 22847
all 22848
spec 935 374 3218
spec 22849 137 22850
spec 22823 122 22851
spec 22797 17 22852
spec 22758 1620 22853
spec 22734 5 22854
spec 22711 1 22855
mp 22701 22856 3218
mp 9162 22857 3218
mp 335 22858 3218
mp 21471 22700 22859
mp 22616 22665 22860
intro 22861
= 25 700
imp 22863 89
all 22864
imp 22865 89
imp 1244 15159
imp 131 22867
spec 220 5 3218
spec 22868 529 22869
= 675 6
imp 22871 89
all 22872
imp 22873 89
imp 22874 131
spec 262 5 3218
spec 22875 529 22876
mp 9162 22877 3218
mp 22866 22870 22878
mp 22601 22879 3218
mp 1517 22862 22880
mp 1532 3218 22881
intro 22882
* 17 764
s 22884
+ 22885 1
* 8550 137
s 22887
= 22886 22888
imp 22889 89
all 22890
imp 22891 89
* 1 22888
+ 22893 22884
= 374 22894
imp 22895 89
all 22896
imp 22897 89
imp 22898 89
imp 22892 22899
imp 22900 89
subst 2149 5 529 3218 9097
* 5101 137
s 22903
= 767 22904
imp 22905 89
all 22906
imp 22907 89
* 1 22904
+ 22909 765
= 374 22910
imp 22911 89
all 22912
imp 22913 89
imp 22914 89
imp 22908 22915
imp 22916 89
* 2318 122
s 22918
= 7 22919
imp 22920 89
all 22921
imp 22922 89
* 1 22919
+ 22924 5
= 137 22925
imp 22926 89
all 22927
imp 22928 89
imp 22929 89
imp 22923 22930
imp 22931 89
= 2889 22919
imp 22933 89
all 22934
imp 22935 89
+ 22924 529
= 137 22937
imp 22938 89
all 22939
imp 22940 89
imp 22941 89
imp 22936 22942
imp 22943 89
* 3054 137
s 22945
= 3091 22946
imp 22947 89
all 22948
imp 22949 89
* 1 22946
+ 22951 700
= 374 22952
imp 22953 89
all 22954
imp 22955 89
imp 22956 89
imp 22950 22957
imp 22958 89
= 7 22946
imp 22960 89
all 22961
imp 22962 89
+ 22951 5
= 374 22964
imp 22965 89
all 22966
imp 22967 89
imp 22968 89
imp 22963 22969
imp 22970 89
imp 22971 3859
imp 22959 22972
* 3018 374
s 22974
= 179 22975
imp 22976 89
all 22977
imp 22978 89
* 1 22975
+ 22980 17
= 522 22981
imp 22982 89
all 22983
imp 22984 89
imp 22985 89
imp 22979 22986
imp 22987 89
= 7 22975
imp 22989 89
all 22990
imp 22991 89
+ 22980 5
= 522 22993
imp 22994 89
all 22995
imp 22996 89
imp 22997 89
imp 22992 22998
imp 22999 89
imp 23000 114
imp 22988 23001
all 23002
spec 20579 529 20593
spec 23003 522 23004
spec 22973 1 23005
* 2318 374
s 23007
= 2889 23008
imp 23009 89
all 23010
imp 23011 89
* 1 23008
+ 23013 529
= 522 23014
imp 23015 89
all 23016
imp 23017 89
imp 23018 89
imp 23012 23019
imp 23020 89
* 3054 522
s 23022
= 7 23023
imp 23024 89
all 23025
imp 23026 89
* 1 23023
+ 23028 5
= 529 23029
imp 23030 89
all 23031
imp 23032 89
imp 23033 89
imp 23027 23034
imp 23035 89
imp 23036 22971
imp 22204 23037
spec 22654 529 3218
spec 23038 522 23039
mp 22200 23040 22239
mp 23021 23041 3218
mp 22944 23006 23042
= 179 435
imp 23044 89
all 23045
imp 23046 89
* 1 435
+ 23048 17
= 374 23049
imp 23050 89
all 23051
imp 23052 89
imp 23053 89
imp 23047 23054
imp 23055 89
subst 23056 5 529 3218 3218
mp 22932 23043 23057
subst 22917 522 1 23058 3218
subst 22901 529 5 22902 23059
mp 1532 3218 23060
intro 23061
mp 22601 22883 23062
intro 23063
dne 23064
intro 23065
intro 23066
gen 23067
gen 23068
mp 9267 3218 23069
mp 22450 23070 3218
intro 23071
mp 22453 22599 23072
intro 23073
mp 22456 22580 23074
intro 23075
mp 22578 22579 23076
intro 23077
intro 23078
mp 22465 3218 3218
intro 23080
intro 23081
mp 22467 3218 23082
intro 23083
dne 23084
mp 22465 23079 23085
intro 23086
mp 22450 3218 3218
intro 23088
intro 23089
mp 22467 3218 23090
intro 23091
dne 23092
mp 22450 23087 23093
intro 23094
mp 22468 23095 3218
mp 22544 3218 23096
intro 23097
gen 23098
mp 22470 3218 23099
intro 23100
dne 23101
mp 22514 3218 23102
intro 23103
gen 23104
mp 22473 22487 23105
intro 23106
dne 23107
intro 23108
mp 689 3218 3218
intro 23110
intro 23111
mp 957 3218 23112
intro 23113
dne 23114
mp 689 23109 23115
intro 23116
mp 955 3218 3218
intro 23118
intro 23119
mp 957 3218 23120
intro 23121
dne 23122
mp 955 23117 23123
intro 23124
mp 958 3218 3218
intro 23126
intro 23127
mp 960 3218 23128
intro 23129
dne 23130
mp 958 23125 23131
intro 23132
mp 960 3218 20113
intro 23134
dne 23135
mp 759 23133 23136
intro 23137
mp 961 23138 3218
mp 22462 3218 23139
intro 23140
gen 23141
mp 963 3218 23142
intro 23143
dne 23144
mp 19431 3218 23145
intro 23146
gen 23147
mp 966 3218 23148
intro 23149
dne 23150
intro 23151
gen 23152
gen 23153
gen 23154
mp 1010 22435 23155
intro 23156
= 7 20454
imp 23158 89
all 23159
imp 23160 89
+ 20459 5
= 700 23162
imp 23163 89
all 23164
imp 23165 89
imp 23166 89
imp 23161 23167
imp 23168 89
imp 23169 89
all 23170
imp 911 89
all 23172
imp 23173 89
= 764 328
imp 23175 89
all 23176
imp 23177 89
imp 23178 89
imp 317 23179
imp 23180 89
imp 23181 89
all 23182
imp 23183 89
all 23184
spec 345 522 3218
spec 23185 374 23186
spec 23174 5 23187
* 571 700
s 23189
= 7 23190
imp 23191 89
all 23192
imp 23193 89
* 1 23190
+ 23195 5
= 902 23196
imp 23197 89
all 23198
imp 23199 89
imp 23200 89
imp 23194 23201
imp 23202 89
* 571 522
s 23204
= 179 23205
imp 23206 89
all 23207
imp 23208 89
* 1 23205
+ 23210 17
= 529 23211
imp 23212 89
all 23213
imp 23214 89
imp 23215 89
imp 23209 23216
imp 23217 89
= 7 23205
imp 23219 89
all 23220
imp 23221 89
+ 23210 5
= 529 23223
imp 23224 89
all 23225
imp 23226 89
imp 23227 89
imp 23222 23228
imp 23229 89
imp 23230 114
imp 23218 23231
* 573 529
s 23233
= 179 23234
imp 23235 89
all 23236
imp 23237 89
* 1 23234
+ 23239 17
= 700 23240
imp 23241 89
all 23242
imp 23243 89
imp 23244 89
imp 23238 23245
imp 23246 89
= 7 23234
imp 23248 89
all 23249
imp 23250 89
+ 23239 5
= 700 23252
imp 23253 89
all 23254
imp 23255 89
imp 23256 89
imp 23251 23257
imp 23258 89
imp 23259 114
imp 23247 23260
all 23261
* 293 700
s 23263
= 179 23264
imp 23265 89
all 23266
imp 23267 89
* 1 23264
+ 23269 17
= 902 23270
imp 23271 89
all 23272
imp 23273 89
imp 23274 89
imp 23268 23275
imp 23276 89
= 7 23264
imp 23278 89
all 23279
imp 23280 89
+ 23269 5
= 902 23282
imp 23283 89
all 23284
imp 23285 89
imp 23286 89
imp 23281 23287
imp 23288 89
imp 23289 114
imp 23277 23290
all 23291
all 23292
= 764 472
imp 23294 89
all 23295
imp 23296 89
imp 23297 89
imp 470 23298
imp 23299 89
= 764 627
imp 23301 89
all 23302
imp 23303 89
imp 23304 89
imp 626 23305
imp 23306 89
imp 23307 114
imp 23300 23308
all 23309
all 23310
all 23311
spec 640 374 3218
spec 23312 137 23313
spec 23293 17 23314
spec 23262 1 23315
spec 23232 5 23316
= 675 137
imp 23318 89
all 23319
imp 23320 89
= 572 374
imp 23322 89
all 23323
imp 23324 89
imp 23203 23230
imp 23325 23326
imp 693 22727
all 23328
spec 23329 17 3218
spec 23327 1 23330
mp 23321 23331 3218
mp 23169 23332 3218
mp 19827 23317 23333
mp 20001 23334 3218
subst 23203 1 5 23335 3218
mp 20467 3218 23336
intro 23337
gen 23338
mp 23171 23188 23339
intro 23340
dne 23341
intro 23342
intro 23343
intro 23344
gen 23345
gen 23346
gen 23347
gen 23348
gen 23349
gen 23350
gen 23351
mp 936 23157 23352
intro 23353
= 51 752
imp 23355 89
all 23356
imp 23357 89
imp 23358 89
imp 751 23359
imp 23360 89
= 51 328
imp 23362 89
all 23363
imp 23364 89
imp 23365 89
imp 317 23366
imp 23367 89
s 18063
+ 23369 1
= 23370 770
imp 23371 89
all 23372
imp 23373 89
+ 775 18063
= 51 23375
imp 23376 89
all 23377
imp 23378 89
imp 23379 89
imp 23374 23380
imp 23381 89
imp 23368 23382
imp 863 23383
all 23384
all 23385
imp 23361 89
imp 23386 23387
imp 23388 89
imp 23389 89
imp 23361 23390
imp 23391 89
imp 23392 89
all 23393
imp 23394 89
spec 892 51 3218
s 5322
= 747 23397
imp 23398 89
all 23399
imp 23400 89
* 1 23397
+ 23402 51
= 51 23403
imp 23404 89
all 23405
imp 23406 89
imp 23407 89
imp 23401 23408
imp 23409 89
* 178 51
s 23411
= 7 23412
imp 23413 89
all 23414
imp 23415 89
* 1 23412
+ 23417 5
= 51 23418
imp 23419 89
all 23420
imp 23421 89
imp 23422 89
imp 23416 23423
imp 23424 89
s 1652
+ 23426 1
* 768 51
s 23428
= 23427 23429
imp 23430 89
all 23431
imp 23432 89
* 1 23429
+ 23434 1652
= 51 23435
imp 23436 89
all 23437
imp 23438 89
imp 23439 89
imp 23433 23440
imp 23441 89
imp 23425 23442
imp 863 23443
all 23444
all 23445
imp 23410 89
imp 23446 23447
imp 23448 89
imp 23449 89
imp 23410 23450
imp 23451 89
spec 23393 51 3218
+ 746 0
= 23454 23397
spec 23399 0 3218
= 23454 1
= 1 23397
= 23397 1
= 23397 203
refl 23397
law 23461
subst 23460 5322 51 5333 23462
subst 23459 746 3577 3627 23463
subst 23458 23397 3577 23464 23462
= 23454 7099
refl 23454
law 23467
subst 23466 746 3577 3627 23468
subst 23457 14296 3577 14300 23469
subst 23457 3577 23397 23465 23470
mp 23455 23456 23471
intro 23472
mp 23401 3218 23473
* 0 23397
+ 23475 51
= 51 23476
spec 23405 0 3218
= 1 23476
= 23476 1
= 23476 4865
= 23475 1
* 0 3577
spec 49 3577 3218
= 23475 48
refl 23475
law 23486
subst 23485 23397 3577 23464 23487
subst 23482 23483 0 23484 23488
refl 23476
law 23490
subst 23481 23475 0 23489 23491
subst 23480 18899 51 18900 23492
subst 23479 23476 51 23493 23491
mp 23477 23478 23494
intro 23495
mp 23407 23474 23496
intro 23497
mp 23410 3218 23498
= 179 17
imp 23500 89
all 23501
imp 23502 89
spec 191 5 3218
= 2 17
imp 23505 89
all 23506
imp 23507 89
= 675 0
imp 23509 89
all 23510
imp 23511 89
imp 107 15159
imp 23512 23513
spec 19881 0 19882
spec 23514 5 23515
mp 863 23516 3218
spec 107 5 3218
mp 23508 23517 23518
mp 23503 23504 23519
intro 23520
dne 23521
intro 23522
intro 23523
gen 23524
gen 23525
mp 23446 3218 23526
mp 23410 23527 23498
intro 23528
mp 23449 23499 23529
intro 23530
mp 23452 23453 23531
intro 23532
mp 23395 23396 23533
intro 23534
gen 23535
mp 895 23354 23536
intro 23537
= 0 734
imp 23539 89
all 23540
imp 23541 89
imp 23542 89
imp 732 23543
imp 23544 89
= 0 472
imp 23546 89
all 23547
imp 23548 89
imp 23549 89
imp 470 23550
imp 23551 89
= 0 825
imp 23553 89
all 23554
imp 23555 89
imp 23556 89
imp 823 23557
imp 23558 89
imp 23559 89
imp 1687 23560
imp 23561 89
imp 23562 89
imp 23552 23563
imp 23564 89
imp 23565 89
all 23566
imp 23567 89
imp 23568 89
all 23569
imp 23570 89
imp 745 23571
all 23572
imp 23573 89
imp 23545 23574
imp 23575 89
imp 23576 89
imp 23545 23577
imp 23578 89
imp 23579 89
all 23580
imp 23581 89
spec 856 0 3218
* 51 0
s 23584
= 226 23585
imp 23586 89
all 23587
imp 23588 89
* 1 23585
+ 23590 0
= 0 23591
imp 23592 89
all 23593
imp 23594 89
imp 23595 89
imp 23589 23596
imp 23597 89
s 8539
= 179 23599
imp 23600 89
all 23601
imp 23602 89
* 1 23599
+ 23604 17
= 0 23605
imp 23606 89
all 23607
imp 23608 89
imp 23609 89
imp 23603 23610
imp 23611 89
* 817 0
s 23613
= 816 23614
imp 23615 89
all 23616
imp 23617 89
* 1 23614
+ 23619 18
= 0 23620
imp 23621 89
all 23622
imp 23623 89
imp 23624 89
imp 23618 23625
imp 23626 89
imp 23627 89
imp 1117 23628
imp 23629 89
imp 23630 89
imp 23612 23631
imp 23632 89
imp 23633 89
all 23634
imp 23635 89
imp 23636 89
all 23637
imp 23638 89
imp 745 23639
all 23640
imp 23641 89
imp 23598 23642
imp 23643 89
imp 23644 89
imp 23598 23645
imp 23646 89
spec 23580 0 3218
spec 230 23584 3218
mp 23589 3218 23649
* 0 23585
+ 23651 0
= 0 23652
spec 23593 0 3218
= 1 23652
= 23652 1
+ 0 0
add0 0
law 23658
= 23652 7099
= 23651 1
* 0 51
spec 49 51 3218
= 23651 48
= 23585 203
mul0 51
law 23666
refl 23585
law 23668
subst 23665 23584 0 23667 23669
refl 23651
law 23671
subst 23664 23585 51 23670 23672
subst 23661 23662 0 23663 23673
refl 23652
law 23675
subst 23660 23651 0 23674 23676
subst 23656 23657 0 23659 23677
subst 23655 23652 0 23678 23676
mp 23653 23654 23679
intro 23680
mp 23595 23650 23681
intro 23682
mp 23598 3218 23683
spec 191 1 3218
imp 107 196
imp 863 23686
spec 20501 0 20502
spec 23687 1 23688
mp 745 23689 3218
mp 107 23690 12365
mp 190 23685 23691
intro 23692
dne 23693
intro 23694
gen 23695
mp 23641 23684 23696
intro 23697
mp 23644 23684 23698
intro 23699
mp 23647 23648 23700
intro 23701
mp 23582 23583 23702
intro 23703
gen 23704
mp 859 23538 23705
intro 23706
imp 373 278
imp 239 23708
all 23709
= 17025 5
imp 23711 89
all 23712
imp 23713 89
imp 23714 89
imp 23710 23715
imp 23716 89
imp 23717 89
imp 239 23718
imp 23719 89
imp 23720 89
all 23721
+ 522 122
+ 23723 1
= 23724 5
imp 23725 89
all 23726
imp 23727 89
imp 23728 89
imp 281 23729
imp 23730 89
imp 23731 89
imp 239 23732
imp 23733 89
imp 23734 89
all 23735
imp 23736 89
spec 291 123 3218
spec 23737 5 23738
imp 911 335
imp 763 23740
all 23741
all 23742
imp 23743 89
imp 1027 23744
imp 23745 89
imp 23746 89
all 23747
imp 23748 89
imp 23749 89
all 23750
imp 23751 89
imp 709 660
imp 693 23753
all 23754
all 23755
imp 23756 89
all 23757
= 8 374
imp 23759 89
all 23760
imp 23761 89
imp 23762 278
imp 239 23763
all 23764
imp 911 660
imp 763 23766
all 23767
all 23768
imp 23769 89
all 23770
imp 23771 89
imp 17069 23772
imp 23765 23773
imp 239 23774
imp 22726 660
imp 521 23776
all 23777
all 23778
imp 23779 89
all 23780
imp 23781 89
imp 17073 23782
imp 281 23783
imp 239 23784
all 23785
= 1315 531
imp 23787 89
all 23788
imp 23789 89
imp 23790 89
imp 528 23791
imp 23792 89
imp 23793 660
imp 521 23794
all 23795
all 23796
imp 23797 89
all 23798
imp 23799 89
imp 19872 23800
imp 281 23801
imp 239 23802
all 23803
all 23804
spec 673 137 3218
spec 23805 122 23806
spec 23786 17 23807
spec 23775 1 23808
mp 239 23809 3218
mp 23710 23810 3218
= 2377 11066
imp 23812 89
all 23813
imp 23814 89
= 2042 23723
imp 23816 89
all 23817
imp 23818 89
imp 23728 17069
imp 23819 23820
= 1714 17
imp 23822 89
all 23823
imp 23824 89
imp 118 17073
imp 23825 23826
all 23827
spec 135 137 3218
spec 23828 4856 23829
spec 23821 1 23830
= 4856 4856
spec 23813 5 3218
refl 4856
law 23834
mp 23832 23833 23835
intro 23836
mp 23815 23831 23837
mp 23714 23838 3218
mp 12118 23811 23839
imp 22726 335
imp 1517 23841
all 23842
all 23843
imp 23844 89
imp 2067 23845
imp 23846 89
imp 23847 89
all 23848
imp 23849 89
imp 23850 89
all 23851
imp 23852 89
* 573 122
s 23854
= 572 23855
imp 23856 89
all 23857
imp 23858 89
* 1 23855
+ 23860 137
= 5 23861
imp 23862 89
all 23863
imp 23864 89
imp 23865 89
imp 23859 23866
imp 23867 89
= 137 21464
imp 23869 89
all 23870
imp 23871 89
imp 23872 89
imp 21462 23873
imp 23874 89
= 122 21464
imp 23876 89
all 23877
imp 23878 89
imp 23879 89
imp 21462 23880
imp 23881 89
imp 23875 23882
imp 763 23883
all 23884
all 23885
imp 23886 89
imp 23868 23887
imp 23888 89
imp 23889 89
all 23890
imp 23762 426
imp 239 23892
all 23893
imp 21045 507
imp 239 23895
all 23896
* 968 137
s 23898
= 179 23899
imp 23900 89
all 23901
imp 23902 89
* 1 23899
+ 23904 17
= 5 23905
imp 23906 89
all 23907
imp 23908 89
imp 23909 89
imp 23903 23910
imp 23911 89
= 374 531
imp 23913 89
all 23914
imp 23915 89
imp 23916 89
imp 528 23917
imp 23918 89
imp 23919 545
imp 1517 23920
all 23921
all 23922
imp 23923 89
imp 23912 23924
imp 23925 89
imp 23926 89
all 23927
imp 23928 89
imp 274 23929
imp 23897 23930
imp 503 23931
imp 274 378
imp 239 23933
all 23934
= 5 19994
imp 23936 89
all 23937
imp 23938 89
imp 23939 89
imp 19993 23940
imp 23941 89
= 522 702
imp 23943 89
all 23944
imp 23945 89
imp 23946 89
imp 699 23947
imp 23948 89
= 122 702
imp 23950 89
all 23951
imp 23952 89
imp 23953 89
imp 699 23954
imp 23955 89
imp 23949 23956
imp 521 23957
all 23958
all 23959
imp 23960 89
imp 23942 23961
imp 23962 89
imp 23963 89
all 23964
imp 23965 89
imp 373 23966
imp 23935 23967
imp 369 23968
all 23969
spec 561 1 3218
spec 560 5 23971
spec 23970 122 23972
spec 23932 17 23973
mp 235 23974 3218
mp 23894 23975 3218
= 23724 17
imp 23977 89
all 23978
imp 23979 89
= 123 23723
imp 23981 89
all 23982
imp 23983 89
+ 529 137
= 138 23985
imp 23986 89
all 23987
imp 23988 89
+ 23985 1
= 23990 5
imp 23991 89
all 23992
imp 23993 89
imp 23994 645
imp 23989 23995
spec 18363 11066 18364
spec 23996 5 23997
= 11116 11066
spec 23982 374 3218
spec 4707 374 4708
mp 23999 24000 24001
intro 24002
mp 23984 23998 24003
mp 23980 24004 3218
mp 127 23976 24005
imp 22749 335
imp 1727 24007
all 24008
all 24009
imp 24010 89
imp 1746 24011
imp 24012 89
imp 24013 89
all 24014
imp 24015 89
imp 24016 89
all 24017
imp 24018 89
spec 24017 1 3218
imp 911 23882
imp 763 24021
all 24022
all 24023
imp 24024 89
imp 23868 24025
imp 24026 89
spec 23848 17 3218
mp 23868 3218 3218
= 374 20568
imp 24030 89
all 24031
imp 24032 89
imp 24033 89
imp 20567 24034
imp 24035 89
= 137 20568
imp 24037 89
all 24038
imp 24039 89
imp 24040 89
imp 20567 24041
imp 24042 89
imp 24036 24043
imp 15790 24044
= 374 702
imp 24046 89
all 24047
imp 24048 89
imp 24049 89
imp 699 24050
imp 24051 89
imp 23949 24052
imp 1727 24053
all 24054
spec 24055 5 3218
spec 24045 1 24056
mp 763 24057 3218
* 293 902
s 24059
= 7 24060
imp 24061 89
all 24062
imp 24063 89
* 1 24060
+ 24065 5
= 764 24066
imp 24067 89
all 24068
imp 24069 89
imp 24070 89
imp 24064 24071
imp 24072 89
imp 24073 24036
imp 15790 24074
imp 22749 23949
imp 1727 24076
all 24077
spec 24078 5 3218
spec 24075 1 24079
mp 763 24080 3218
mp 911 24081 3218
mp 23875 24058 24082
intro 24083
intro 24084
gen 24085
gen 24086
mp 24024 24029 24087
intro 24088
mp 24027 24028 24089
intro 24090
mp 23850 24020 24091
intro 24092
intro 24093
mp 23886 3218 3218
intro 24095
intro 24096
mp 23888 3218 24097
intro 24098
dne 24099
mp 23886 24094 24100
intro 24101
intro 24029
intro 24103
mp 23888 3218 24104
intro 24105
dne 24106
mp 23868 24102 24107
intro 24108
mp 23889 24109 3218
mp 24019 3218 24110
intro 24111
gen 24112
mp 23891 24006 24113
intro 24114
dne 24115
mp 23853 3218 24116
intro 24117
gen 24118
mp 23758 23840 24119
intro 24120
dne 24121
intro 24122
mp 23714 3218 3218
intro 24124
intro 24125
mp 23716 3218 24126
intro 24127
dne 24128
mp 23714 24123 24129
intro 24130
mp 23710 3218 3218
intro 24132
intro 24133
mp 23716 3218 24134
intro 24135
dne 24136
mp 23710 24131 24137
intro 24138
mp 23717 3218 3218
intro 24140
intro 24141
mp 23719 3218 24142
intro 24143
dne 24144
mp 23717 24139 24145
intro 24146
mp 239 3218 3218
intro 24148
intro 24149
mp 23719 3218 24150
intro 24151
dne 24152
mp 239 24147 24153
intro 24154
mp 23720 24155 3218
mp 23752 3218 24156
intro 24157
gen 24158
mp 23722 23739 24159
intro 24160
dne 24161
gen 24162
gen 24163
gen 24164
gen 24165
mp 726 23707 24166
intro 24167
imp 709 23882
imp 15304 24169
all 24170
all 24171
imp 24172 89
all 24173
imp 24174 89
imp 274 24175
all 24176
spec 24176 5 3218
mp 13226 24178 13264
intro 24179
= 179 571
imp 24181 89
all 24182
imp 24183 89
imp 24184 24169
all 24185
all 24186
imp 24187 89
all 24188
imp 24189 89
imp 433 24190
imp 24176 24191
all 24192
imp 863 661
all 24194
all 24195
imp 24196 89
all 24197
imp 24198 89
imp 23508 24199
ind 24176
= 0 328
imp 24202 89
all 24203
imp 24204 89
imp 24205 89
imp 317 24206
imp 24207 89
imp 21471 24208
imp 863 24209
all 24210
all 24211
spec 24197 0 3218
mp 24212 24213 23526
intro 24214
intro 24215
mp 24200 24201 24216
mp 274 3218 3218
imp 911 545
imp 8876 24219
all 24220
all 24221
imp 24222 89
all 24223
imp 24224 89
imp 20575 89
all 24226
imp 709 89
all 24228
imp 24229 89
= 902 328
imp 24231 89
all 24232
imp 24233 89
imp 24234 89
imp 317 24235
imp 24236 89
imp 24237 89
all 24238
imp 24239 89
all 24240
spec 345 374 3218
spec 24241 137 24242
spec 24230 5 24243
imp 22726 23956
imp 972 24245
all 24246
all 24247
imp 24248 89
all 24249
imp 24250 89
= 5 21682
imp 24252 89
all 24253
imp 24254 89
imp 24255 89
imp 21680 24256
imp 24257 89
imp 24052 23956
imp 693 24259
all 24260
all 24261
imp 24262 89
imp 24258 24263
imp 24264 89
imp 24265 89
all 24266
= 59 522
imp 24268 89
all 24269
imp 24270 89
imp 23762 24271
imp 239 24272
all 24273
= 5 21735
imp 24275 89
all 24276
imp 24277 89
imp 24278 89
imp 21733 24279
imp 24280 89
= 522 904
imp 24282 89
all 24283
imp 24284 89
imp 24285 89
imp 901 24286
imp 24287 89
= 122 904
imp 24289 89
all 24290
imp 24291 89
imp 24292 89
imp 901 24293
imp 24294 89
imp 24288 24295
imp 763 24296
all 24297
all 24298
imp 24299 89
imp 24281 24300
imp 24301 89
imp 24302 89
all 24303
imp 24304 89
imp 23762 24305
imp 24274 24306
imp 1970 24307
= 59 529
imp 24309 89
all 24310
imp 24311 89
imp 274 24312
imp 239 24313
all 24314
= 5 20460
imp 24316 89
all 24317
imp 24318 89
imp 24319 89
imp 20458 24320
imp 24321 89
= 529 22719
imp 24323 89
all 24324
imp 24325 89
imp 24326 89
imp 22717 24327
imp 24328 89
= 122 22719
imp 24330 89
all 24331
imp 24332 89
imp 24333 89
imp 22717 24334
imp 24335 89
imp 24329 24336
imp 521 24337
all 24338
all 24339
imp 24340 89
imp 24322 24341
imp 24342 89
imp 24343 89
all 24344
imp 24345 89
imp 21045 24346
imp 24315 24347
imp 1774 24348
all 24349
= 700 531
imp 24351 89
all 24352
imp 24353 89
imp 24354 89
imp 528 24355
imp 24356 89
imp 24357 545
imp 521 24358
all 24359
all 24360
imp 24361 89
imp 517 24362
imp 24363 89
imp 24364 89
all 24365
imp 24366 89
imp 274 24367
imp 510 24368
imp 503 24369
all 24370
all 24371
spec 561 5 3218
spec 24372 122 24373
spec 24350 17 24374
spec 24308 1 24375
mp 369 24376 3218
= 8 529
imp 24378 89
all 24379
imp 24380 89
imp 24381 24271
imp 239 24382
spec 24383 1 3218
mp 239 24384 3218
= 138 522
imp 24386 89
all 24387
imp 24388 89
= 25 374
imp 24390 89
all 24391
imp 24392 89
imp 12118 118
imp 24393 24394
spec 135 1 3218
spec 134 122 24396
spec 24395 374 24397
mp 373 24398 3218
mp 24389 24399 3218
mp 21045 24385 24400
intro 24401
intro 24402
gen 24403
mp 381 24377 24404
= 1714 137
imp 24406 89
all 24407
imp 24408 89
imp 19872 118
imp 22866 24410
spec 134 522 24396
spec 24411 122 24412
imp 21839 21976
= 8 902
imp 24415 89
all 24416
imp 24417 89
imp 911 24418
all 24419
= 8 764
imp 24421 89
all 24422
imp 24423 89
imp 23181 24424
all 24425
all 24426
spec 566 522 3218
spec 24427 374 24428
spec 24420 17 24429
spec 24414 1 24430
mp 20575 24431 3218
mp 24381 24413 24432
mp 24409 24433 3218
mp 373 24405 24434
imp 22749 24295
imp 1624 24436
all 24437
all 24438
imp 24439 89
all 24440
imp 24441 89
spec 24440 1 3218
= 5 374
imp 24444 89
= 675 529
imp 24446 89
all 24447
imp 24448 89
= 522 23282
imp 24450 89
all 24451
imp 24452 89
imp 24453 89
imp 23281 24454
imp 24455 89
= 137 23282
imp 24457 89
all 24458
imp 24459 89
imp 24460 89
imp 23281 24461
imp 24462 89
imp 24456 24463
imp 24449 24464
= 374 22719
imp 24466 89
all 24467
imp 24468 89
imp 24469 89
imp 22717 24470
imp 24471 89
imp 24329 24472
imp 1517 24473
all 24474
spec 24475 5 3218
spec 24465 1 24476
mp 693 24477 3218
s 3863
= 7 24479
imp 24480 89
all 24481
imp 24482 89
* 1 24479
+ 24484 5
= 1315 24485
imp 24486 89
all 24487
imp 24488 89
imp 24489 89
imp 24483 24490
imp 24491 89
imp 24492 24456
imp 24449 24493
imp 22773 24329
imp 1517 24495
all 24496
spec 24497 5 3218
spec 24494 1 24498
mp 693 24499 3218
mp 22726 24500 3218
mp 24052 24478 24501
intro 24502
= 25 522
imp 24504 89
all 24505
imp 24506 89
spec 22868 374 22869
spec 22875 374 22876
mp 972 24509 3218
mp 24507 24508 24510
mp 24445 24511 3218
mp 693 24503 24512
mp 23956 3218 24513
intro 24514
* 6 700
s 24516
= 179 24517
imp 24518 89
all 24519
imp 24520 89
* 1 24517
+ 24522 17
= 137 24523
imp 24524 89
all 24525
imp 24526 89
imp 24527 89
imp 24521 24528
imp 24529 89
subst 2149 5 374 3218 9097
* 968 902
s 24532
= 7 24533
imp 24534 89
all 24535
imp 24536 89
* 1 24533
+ 24538 5
= 764 24539
imp 24540 89
all 24541
imp 24542 89
imp 24543 89
imp 24537 24544
imp 24545 89
* 1620 700
s 24547
= 7 24548
imp 24549 89
all 24550
imp 24551 89
* 1 24548
+ 24553 5
= 137 24554
imp 24555 89
all 24556
imp 24557 89
imp 24558 89
imp 24552 24559
imp 24560 89
= 572 24533
imp 24562 89
all 24563
imp 24564 89
+ 24538 137
= 764 24566
imp 24567 89
all 24568
imp 24569 89
imp 24570 89
imp 24565 24571
imp 24572 89
* 1620 764
s 24574
= 2055 24575
imp 24576 89
all 24577
imp 24578 89
* 1 24575
+ 24580 374
= 1315 24581
imp 24582 89
all 24583
imp 24584 89
imp 24585 89
imp 24579 24586
imp 24587 89
= 7 24575
imp 24589 89
all 24590
imp 24591 89
+ 24580 5
= 1315 24593
imp 24594 89
all 24595
imp 24596 89
imp 24597 89
imp 24592 24598
imp 24599 89
imp 24600 5061
imp 24588 24601
* 2318 1315
s 24603
= 179 24604
imp 24605 89
all 24606
imp 24607 89
* 1 24604
+ 24609 17
= 1165 24610
imp 24611 89
all 24612
imp 24613 89
imp 24614 89
imp 24608 24615
imp 24616 89
= 7 24604
imp 24618 89
all 24619
imp 24620 89
+ 24609 5
= 1165 24622
imp 24623 89
all 24624
imp 24625 89
imp 24626 89
imp 24621 24627
imp 24628 89
imp 24629 114
imp 24617 24630
all 24631
* 293 1165
s 24633
= 179 24634
imp 24635 89
all 24636
imp 24637 89
* 1 24634
+ 24639 17
= 1032 24640
imp 24641 89
all 24642
imp 24643 89
imp 24644 89
imp 24638 24645
imp 24646 89
= 7 24634
imp 24648 89
all 24649
imp 24650 89
+ 24639 5
= 1032 24652
imp 24653 89
all 24654
imp 24655 89
imp 24656 89
imp 24651 24657
imp 24658 89
imp 24659 114
imp 24647 24660
all 24661
all 24662
= 1458 472
imp 24664 89
all 24665
imp 24666 89
imp 24667 89
imp 470 24668
imp 24669 89
= 1458 627
imp 24671 89
all 24672
imp 24673 89
imp 24674 89
imp 626 24675
imp 24676 89
imp 24677 114
imp 24670 24678
all 24679
all 24680
all 24681
spec 640 902 3218
spec 24682 700 24683
spec 24663 374 24684
spec 24632 122 24685
spec 24602 1 24686
mp 24573 24687 3218
mp 24546 24688 3218
subst 24561 122 1 24689 3218
intro 24690
* 6 764
s 24692
= 179 24693
imp 24694 89
all 24695
imp 24696 89
* 1 24693
+ 24698 17
= 1315 24699
imp 24700 89
all 24701
imp 24702 89
imp 24703 89
imp 24697 24704
imp 24705 89
subst 3375 374 5 24531 3854
subst 24706 5 374 24707 3218
mp 24546 24691 24708
subst 24530 374 5 24531 24709
mp 23956 3218 24710
intro 24711
mp 24445 24515 24712
intro 24713
dne 24714
intro 24715
intro 24716
gen 24717
gen 24718
mp 24248 24443 24719
intro 24720
intro 24721
mp 24262 3218 3218
intro 24723
intro 24724
mp 24264 3218 24725
intro 24726
dne 24727
mp 24262 24722 24728
intro 24729
mp 24258 3218 3218
intro 24731
intro 24732
mp 24264 3218 24733
intro 24734
dne 24735
mp 24258 24730 24736
intro 24737
mp 24265 24738 3218
mp 24442 3218 24739
intro 24740
gen 24741
mp 24267 24435 24742
intro 24743
dne 24744
mp 24251 3218 24745
intro 24746
gen 24747
mp 24227 24244 24748
intro 24749
dne 24750
mp 24225 3218 24751
intro 24752
gen 24753
mp 24174 24218 24754
intro 24755
dne 24756
intro 24757
= 25 178
imp 24759 89
all 24760
imp 24761 89
imp 196 118
imp 24762 24763
spec 134 203 24396
spec 24764 17 24765
spec 112 1 3218
mp 112 24766 24767
mp 433 24768 3218
mp 274 24758 24769
intro 24770
intro 24771
gen 24772
mp 24193 24217 24773
mp 24177 24180 24774
intro 24775
intro 24776
intro 24777
gen 24778
gen 24779
gen 24780
gen 24781
mp 674 24168 24782
intro 24783
+ 480 5
= 24785 374
imp 24786 89
all 24787
imp 24788 89
imp 24789 89
imp 626 24790
imp 24791 89
+ 480 17
= 24793 374
imp 24794 89
all 24795
imp 24796 89
imp 24797 89
imp 470 24798
imp 24799 89
* 21676 1
+ 24801 122
= 24802 522
imp 24803 89
all 24804
imp 24805 89
imp 24806 89
imp 21784 24807
imp 24808 89
+ 24801 5
= 24810 522
imp 24811 89
all 24812
imp 24813 89
imp 24814 89
imp 21843 24815
imp 24816 89
imp 24817 1243
imp 24809 24818
* 21729 1
+ 24820 17
= 24821 529
imp 24822 89
all 24823
imp 24824 89
imp 24825 89
imp 21733 24826
imp 24827 89
= 7 21729
imp 24829 89
all 24830
imp 24831 89
+ 24820 5
= 24833 529
imp 24834 89
all 24835
imp 24836 89
imp 24837 89
imp 24832 24838
imp 24839 89
imp 24840 114
imp 24828 24841
all 24842
= 597 700
imp 24844 89
all 24845
imp 24846 89
imp 24847 89
imp 596 24848
imp 24849 89
= 299 700
imp 24851 89
all 24852
imp 24853 89
imp 24854 89
imp 297 24855
imp 24856 89
imp 24857 114
imp 24850 24858
all 24859
all 24860
spec 616 137 3218
spec 24861 312 24862
spec 24843 5 24863
spec 24819 1 24864
imp 21851 24817
* 524 1
+ 24867 5
= 24868 529
imp 24869 89
all 24870
imp 24871 89
imp 24872 89
imp 528 24873
imp 24874 89
imp 538 24875
all 24876
= 700 328
imp 24878 89
all 24879
imp 24880 89
imp 24881 89
imp 317 24882
imp 24883 89
= 319 700
imp 24885 89
all 24886
imp 24887 89
imp 24888 89
imp 317 24889
imp 24890 89
imp 24884 24891
all 24892
all 24893
spec 621 137 3218
spec 24894 122 24895
spec 24877 17 24896
spec 24866 5 24897
mp 479 24898 3218
mp 24800 24865 24899
spec 24866 1 24897
mp 634 24901 3218
mp 24792 24900 24902
intro 24903
intro 24904
gen 24905
gen 24906
gen 24907
gen 24908
gen 24909
mp 641 24784 24910
intro 24911
mp 317 3218 3218
intro 24913
intro 24914
mp 334 3218 24915
intro 24916
dne 24917
mp 317 3218 24918
mp 332 3218 3218
intro 24920
intro 24921
mp 334 3218 24922
intro 24923
dne 24924
spec 24795 1 3218
* 438 5
+ 24927 17
= 24928 1
subst 5602 137 328 3218 5948
= 24928 42
= 480 471
spec 66 313 3218
spec 24932 1 24933
refl 319
law 24935
subst 24931 318 327 24934 24936
subst 24929 328 137 24930 24937
mp 320 24926 24938
intro 24939
mp 24797 3218 24940
intro 24941
gen 24942
mp 331 24925 24943
intro 24944
dne 24945
mp 323 24919 24946
intro 24947
intro 24948
gen 24949
gen 24950
gen 24951
gen 24952
mp 622 24912 24953
intro 24954
imp 583 89
all 24956
+ 578 17
= 579 24958
= 3907 4706
imp 24960 20914
spec 21163 17 21164
spec 24961 578 24962
+ 13414 137
= 24964 1
+ 7152 122
+ 13414 122
= 24966 24967
imp 274 1243
imp 131 24969
spec 224 5 3218
spec 24970 1 24971
= 675 573
imp 24973 89
all 24974
imp 24975 89
= 572 968
imp 24977 89
all 24978
imp 24979 89
+ 788 122
= 24981 522
+ 7152 137
= 24983 522
imp 24984 214
imp 24982 24985
imp 24980 24986
= 2055 1620
imp 24988 89
all 24989
imp 24990 89
+ 1439 137
= 24992 529
+ 7236 374
= 24994 529
imp 24995 214
imp 24993 24996
imp 24991 24997
all 24998
= 1731 2318
imp 25000 89
all 25001
imp 25002 89
+ 1732 374
= 25004 700
+ 7243 17
= 25006 700
imp 25007 214
imp 25005 25008
imp 25003 25009
all 25010
all 25011
= 572 3054
imp 25013 89
all 25014
imp 25015 89
+ 7252 122
= 25017 902
+ 7254 17
= 25019 902
imp 25020 214
imp 25018 25021
imp 25016 25022
all 25023
all 25024
all 25025
all 21094
spec 591 374 3218
spec 25027 137 25028
spec 25026 17 25029
spec 25012 122 25030
spec 24999 1 25031
spec 24987 5 25032
mp 24976 25033 3218
mp 583 25034 3218
mp 580 25035 3218
mp 118 24972 25036
= 2055 968
imp 25038 89
all 25039
imp 25040 89
= 24964 522
= 24966 522
imp 25043 274
imp 25042 25044
imp 25041 25045
= 1731 1620
imp 25047 89
all 25048
imp 25049 89
+ 1439 374
= 25051 529
+ 7236 137
= 25053 529
imp 25054 214
imp 25052 25055
imp 25050 25056
all 25057
= 2889 2318
imp 25059 89
all 25060
imp 25061 89
+ 1732 522
= 25063 700
imp 25064 25008
imp 25062 25065
all 25066
all 25067
spec 25026 122 25029
spec 25068 17 25069
spec 25058 5 25070
spec 25046 1 25071
mp 577 25072 3218
mp 580 25073 3218
mp 583 25074 3218
mp 214 25037 25075
subst 2149 5 1 25076 9097
subst 9107 1 5 25077 9124
refl 24958
law 25079
subst 24968 5 1 25078 25080
= 1 24981
refl 582
law 25083
subst 25082 582 374 3218 25084
subst 3427 582 24958 25081 25085
subst 24965 374 24958 25086 3218
mp 24959 24963 25087
mp 19604 3218 25088
intro 25089
gen 25090
mp 24957 3218 25091
intro 25092
dne 25093
mp 37 3218 25094
intro 25095
gen 25096
mp 600 3218 25097
intro 25098
dne 25099
intro 25100
mp 608 3218 3218
intro 25102
intro 25103
mp 610 3218 25104
intro 25105
dne 25106
mp 608 25101 25107
intro 25108
mp 297 3218 3218
intro 25110
intro 25111
mp 610 3218 25112
intro 25113
dne 25114
mp 297 25109 25115
intro 25116
mp 611 25117 3218
intro 25118
mp 601 3218 3218
intro 25120
intro 25121
mp 603 3218 25122
intro 25123
dne 25124
mp 601 25119 25125
intro 25126
intro 16110
intro 25128
mp 603 3218 25129
intro 25130
dne 25131
mp 596 25127 25132
intro 25133
mp 604 25134 3218
intro 25135
intro 25136
gen 25137
gen 25138
gen 25139
gen 25140
mp 617 24955 25141
intro 25142
s 24964
+ 25144 1
= 25145 24964
imp 25146 89
all 25147
imp 25148 89
spec 191 579 3218
+ 24981 1
= 25151 24964
imp 25152 89
all 25153
imp 25154 89
= 25145 24981
imp 25156 89
all 25157
imp 25158 89
+ 20039 374
s 25160
+ 25161 1
+ 13449 137
= 25162 25163
imp 25164 89
all 25165
imp 25166 89
+ 25163 1
= 25168 5
imp 25169 89
all 25170
imp 25171 89
= 25162 5
imp 25173 89
all 25174
imp 25175 89
imp 25172 25176
imp 25167 25177
* 1620 137
+ 25179 522
s 25180
+ 25181 1
= 25182 17
imp 25183 89
all 25184
imp 25185 89
= 25182 5
imp 25187 89
all 25188
imp 25189 89
imp 118 25190
imp 25186 25191
all 25192
s 579
spec 135 25194 3218
spec 25193 582 25195
spec 25178 579 25196
+ 13414 573
+ 25198 1
= 25199 24981
imp 25200 89
all 25201
imp 25202 89
= 25145 25198
imp 25204 89
all 25205
imp 25206 89
+ 20039 968
= 25162 25208
imp 25209 89
all 25210
imp 25211 89
+ 25208 1
= 25213 5
imp 25214 89
all 25215
imp 25216 89
imp 25217 25176
imp 25212 25218
+ 578 571
spec 25193 25220 25195
spec 25219 582 25221
+ 13414 571
+ 25223 1
= 25224 25198
imp 25225 89
all 25226
imp 25227 89
= 25145 25223
imp 25229 89
all 25230
imp 25231 89
+ 20039 573
= 25162 25233
imp 25234 89
all 25235
imp 25236 89
+ 25233 1
= 25238 5
imp 25239 89
all 25240
imp 25241 89
imp 25242 25176
imp 25237 25243
+ 578 293
spec 25193 25245 25195
spec 25244 25220 25246
= 25194 25245
= 25144 1
imp 25249 25176
spec 120 25194 3218
spec 25250 25245 25251
= 1 25223
addS 578 122
law 25254
refl 25245
law 25256
subst 25253 25245 25194 25255 25257
mp 25248 25252 25258
mp 25232 25247 25259
= 13415 13414
imp 25261 89
all 25262
imp 25263 89
+ 20039 1
= 25265 20039
imp 25266 89
all 25267
imp 25268 89
+ 20039 5
= 25238 25270
imp 25271 89
all 25272
imp 25273 89
imp 15099 25274
imp 25269 25275
+ 25179 1
= 25277 25179
imp 25278 89
all 25279
imp 25280 89
+ 25179 17
+ 25282 1
+ 25179 5
= 25283 25284
imp 25285 89
all 25286
imp 25287 89
imp 118 25288
imp 25281 25289
all 25290
+ 23007 1
= 25292 122
imp 25293 89
all 25294
imp 25295 89
+ 23007 17
+ 25297 1
= 25298 145
imp 25299 89
all 25300
imp 25301 89
imp 118 25302
imp 25296 25303
all 25304
all 25305
spec 154 578 3218
spec 25306 578 25307
spec 25291 293 25308
spec 25276 571 25309
spec 102 578 3218
mp 25264 25310 25311
mp 577 25312 3218
mp 25228 25260 25313
mp 25207 25222 25314
= 13427 24981
imp 25316 89
all 25317
imp 25318 89
= 25199 788
imp 25320 89
all 25321
imp 25322 89
= 25213 13449
imp 25324 89
all 25325
imp 25326 89
= 13450 5
imp 25328 89
all 25329
imp 25330 89
imp 25331 25217
imp 25327 25332
+ 25179 1620
+ 25334 1
= 25335 17
imp 25336 89
all 25337
imp 25338 89
= 25335 5
imp 25340 89
all 25341
imp 25342 89
imp 118 25343
imp 25339 25344
all 25345
spec 135 25220 3218
spec 25346 581 25347
spec 25333 582 25348
* 573 178
+ 25350 1
= 25351 788
imp 25352 89
all 25353
imp 25354 89
= 25199 25350
imp 25356 89
all 25357
imp 25358 89
* 968 293
= 25213 25360
imp 25361 89
all 25362
imp 25363 89
+ 25360 1
= 25365 5
imp 25366 89
all 25367
imp 25368 89
imp 25369 25217
imp 25364 25370
* 571 6
spec 25346 25372 25347
spec 25371 581 25373
= 25220 25372
= 25198 1
imp 25376 25217
spec 120 25220 3218
spec 25377 25372 25378
= 1 25350
mulS 571 5
law 25381
refl 25372
law 25383
subst 25380 25372 25220 25382 25384
mp 25375 25379 25385
mp 25359 25374 25386
= 25365 1439
imp 25388 89
all 25389
imp 25390 89
imp 15159 25391
imp 20038 25392
= 2889 1620
imp 25394 89
all 25395
imp 25396 89
* 1620 17
+ 25398 1
= 25399 1732
imp 25400 89
all 25401
imp 25402 89
imp 118 25403
imp 25397 25404
all 25405
= 3091 122
imp 25407 89
all 25408
imp 25409 89
+ 22121 1
= 25411 158
imp 25412 89
all 25413
imp 25414 89
imp 118 25415
imp 25410 25416
all 25417
all 25418
spec 167 571 3218
spec 25419 571 25420
spec 25406 6 25421
spec 25393 1 25422
mp 20034 25423 20072
mp 196 25424 3218
mp 25355 25387 25425
mp 25323 25349 25426
= 582 582
spec 25317 17 3218
mp 25428 25429 25084
intro 25430
mp 25319 25427 25431
mp 25203 25315 25432
mp 25159 25197 25433
= 582 579
= 24981 1
imp 25436 25172
spec 120 582 3218
spec 25437 579 25438
= 1 24964
refl 579
law 25441
subst 25440 579 374 3218 25442
subst 25436 374 579 25443 3218
mp 25435 25439 25444
mp 25155 25434 25445
mp 25149 25150 25446
intro 25447
mp 196 25448 15172
intro 25449
dne 25450
intro 25451
intro 25452
intro 25453
gen 25454
gen 25455
gen 25456
gen 25457
gen 25458
gen 25459
mp 592 25143 25460
intro 25461
imp 9107 89
spec 219 5 21977
mp 214 25464 12263
spec 13184 1 13185
subst 9107 1 5 3218 9124
mp 114 25466 25467
mp 118 3218 25468
intro 25469
mp 25463 25465 25470
intro 25471
gen 25472
gen 25473
mp 570 25462 25474
intro 25475
+ 5 327
= 25477 137
spec 24391 327 3218
* 5 438
+ 17 25480
= 25481 1
spec 3343 327 3344
subst 25482 328 137 24930 25483
mp 25478 25479 25484
intro 25485
mp 24393 3218 25486
intro 25487
gen 25488
mp 331 24925 25489
intro 25490
dne 25491
intro 25492
gen 25493
gen 25494
gen 25495
gen 25496
mp 567 25476 25497
intro 25498
s 21118
* 25500 1
* 21676 17
s 25502
= 25501 25503
imp 25504 89
all 25505
imp 25506 89
imp 1261 25507
all 25508
imp 25509 89
all 25510
imp 214 378
imp 239 25512
all 25513
* 6 522
s 25515
* 25516 1
* 20401 17
s 25518
= 25517 25519
imp 25520 89
all 25521
imp 25522 89
imp 433 25523
all 25524
imp 25525 89
all 25526
imp 25527 89
imp 25514 25528
imp 369 25529
spec 452 17 3218
spec 25530 5 25531
mp 503 25532 3218
mp 510 25533 3218
= 5 21785
imp 25535 89
all 25536
imp 25537 89
imp 25538 89
imp 21784 25539
imp 25540 89
imp 709 23956
imp 693 25542
all 25543
all 25544
imp 25545 89
imp 25541 25546
imp 25547 89
imp 25548 89
all 25549
imp 25550 89
s 24927
* 437 374
+ 25553 17
* 25552 25554
+ 374 25555
= 25556 472
imp 25557 89
all 25558
imp 25559 89
imp 25560 89
imp 470 25561
imp 25562 89
* 21729 122
s 25564
* 21728 529
+ 25566 137
* 25565 25567
+ 529 25568
= 25569 531
imp 25570 89
all 25571
imp 25572 89
imp 25573 89
imp 528 25574
imp 25575 89
imp 538 25576
imp 521 25577
all 25578
all 25579
imp 25580 89
imp 25563 25581
imp 25582 89
s 318
* 312 137
+ 25585 5
* 25584 25586
+ 137 25587
spec 25549 25588 3218
= 25 437
imp 25590 89
all 25591
imp 25592 89
imp 131 22874
spec 185 5 3218
spec 25594 312 25595
= 138 437
imp 25597 89
all 25598
imp 25599 89
= 25 137
imp 25601 89
all 25602
imp 25603 89
imp 12118 131
imp 21041 25605
spec 13179 122 13180
spec 25606 312 25607
mp 25604 25608 3218
+ 13608 1
= 25610 437
imp 25611 89
all 25612
imp 25613 89
= 138 13608
imp 25615 89
all 25616
imp 25617 89
= 2377 6808
imp 25619 89
all 25620
imp 25621 89
+ 6808 1
= 25623 5
imp 25624 89
all 25625
imp 25626 89
imp 25627 12118
imp 25622 25628
= 2042 17
imp 25630 89
all 25631
imp 25632 89
imp 118 17069
imp 25633 25634
all 25635
spec 135 122 3218
spec 25636 13606 25637
spec 25629 312 25638
= 122 13606
spec 12139 13606 12140
= 1 13608
refl 13606
law 25643
subst 25642 13606 122 13614 25644
mp 25640 25641 25645
mp 25618 25639 25646
= 25623 578
imp 25648 89
all 25649
imp 25650 89
imp 12118 25651
imp 2282 25652
+ 7803 1
= 25654 788
imp 25655 89
all 25656
imp 25657 89
imp 118 25658
imp 13411 25659
all 25660
= 25654 158
imp 25662 89
all 25663
imp 25664 89
imp 118 25665
imp 503 25666
all 25667
all 25668
spec 167 51 3218
spec 25669 178 25670
spec 25661 122 25671
spec 25653 122 25672
spec 230 17 3218
mp 21003 25673 25674
mp 13240 25675 14626
mp 25614 25647 25676
mp 25600 25609 25677
mp 25593 25596 25678
mp 470 3218 25679
* 1 25586
+ 25681 137
* 25682 313
+ 25683 5
= 25588 25684
spec 25558 25682 3218
s 480
* 25687 25554
+ 374 25688
* 1 25554
+ 25690 374
* 25691 438
+ 25692 17
= 25689 25693
s 24801
* 21675 522
+ 25696 5
* 25695 25697
+ 522 25698
* 1 25697
+ 25700 522
* 25701 21676
+ 25702 5
= 25699 25703
all 25704
s 24820
* 21728 17
+ 25707 5
* 25706 25708
+ 17 25709
* 1 25708
+ 25711 17
* 25712 21729
+ 25713 5
= 25710 25714
all 25715
all 25716
spec 465 312 3218
spec 25717 137 25718
spec 25705 5 25719
spec 25694 1 25720
mp 25685 25686 25721
intro 25722
mp 25560 25680 25723
intro 25724
mp 25563 3218 25725
= 24867 25568
imp 25727 89
all 25728
imp 25729 89
* 20454 1
= 25731 5
imp 25732 89
all 25733
imp 25734 89
= 22042 20460
imp 25736 89
all 25737
imp 25738 89
imp 25739 89
imp 20458 25740
imp 25741 89
imp 25735 25742
imp 20467 25743
+ 25696 122
* 25503 25745
= 179 23190
imp 25747 89
all 25748
imp 25749 89
+ 23195 17
= 902 25751
imp 25752 89
all 25753
imp 25754 89
imp 25755 89
imp 25750 25756
imp 25757 89
* 23190 1
= 25759 5
imp 25760 89
all 25761
imp 25762 89
= 6141 25751
imp 25764 89
all 25765
imp 25766 89
imp 25767 89
imp 25750 25768
imp 25769 89
imp 25763 25770
imp 25758 25771
all 25772
= 179 24060
imp 25774 89
all 25775
imp 25776 89
+ 24065 17
= 764 25778
imp 25779 89
all 25780
imp 25781 89
imp 25782 89
imp 25777 25783
imp 25784 89
* 24060 1
= 25786 5
imp 25787 89
all 25788
imp 25789 89
+ 764 5
= 25791 25778
imp 25792 89
all 25793
imp 25794 89
imp 25795 89
imp 25777 25796
imp 25797 89
imp 25790 25798
imp 25785 25799
all 25800
all 25801
= 1315 472
imp 25803 89
all 25804
imp 25805 89
imp 25806 89
imp 470 25807
imp 25808 89
= 5412 472
imp 25810 89
all 25811
imp 25812 89
imp 25813 89
imp 470 25814
imp 25815 89
imp 484 25816
imp 25809 25817
all 25818
all 25819
all 25820
spec 498 522 3218
spec 25821 374 25822
spec 25802 5 25823
spec 25773 1 25824
spec 25744 25746 25825
mp 538 25826 3218
= 24867 25565
imp 25828 89
all 25829
imp 25830 89
* 968 529
s 25832
* 25833 137
s 25834
= 25731 25835
imp 25836 89
all 25837
imp 25838 89
* 25835 5
= 25731 25840
imp 25841 89
all 25842
imp 25843 89
imp 25839 25844
= 25759 17
imp 25846 89
all 25847
imp 25848 89
= 25759 69
imp 25850 89
all 25851
imp 25852 89
imp 25849 25853
all 25854
spec 259 25500 3218
spec 25855 25503 25856
spec 25845 25745 25857
* 6 529
s 25859
* 25860 1
= 25861 25835
imp 25862 89
all 25863
imp 25864 89
imp 1031 25865
spec 25866 5 3218
mp 521 25867 3218
mp 25831 25858 25868
mp 25730 25827 25869
intro 25870
intro 25871
gen 25872
gen 25873
mp 25580 25726 25874
intro 25875
mp 25583 25589 25876
intro 25877
mp 25551 3218 25878
intro 25879
gen 25880
mp 25511 25534 25881
intro 25882
dne 25883
intro 25884
intro 25885
intro 25886
gen 25887
gen 25888
gen 25889
gen 25890
mp 562 25499 25891
intro 25892
mp 470 3218 3218
intro 25894
intro 25895
mp 478 3218 25896
intro 25897
dne 25898
mp 470 3218 25899
mp 476 3218 3218
intro 25901
intro 25902
mp 478 3218 25903
intro 25904
dne 25905
= 11064 21785
imp 25907 89
all 25908
imp 25909 89
= 24801 17
imp 25911 89
all 25912
+ 21734 137
= 7463 25914
imp 25915 89
all 25916
imp 25917 89
* 8 21676
+ 25919 122
= 11064 25920
spec 25916 8 3218
* 18 21729
+ 25923 137
= 4706 25924
* 5 21676
+ 25926 122
subst 3858 522 25927 3218 4246
* 17 21729
+ 25929 137
+ 25930 1
= 25931 25924
* 21729 5
= 1 25933
refl 24801
law 25935
subst 25934 24801 17 3218 25936
subst 2130 17 24801 25937 9366
+ 25930 25933
= 25939 1
* 1 9904
* 5 9904
+ 864 122
+ 25942 25943
+ 5 25944
+ 7545 25945
+ 25941 25946
+ 1 25947
= 1 25924
= 25924 1
+ 25942 864
+ 5 25951
+ 7545 25952
+ 25941 25953
+ 1 25954
+ 25955 122
* 5 6666
+ 7089 10071
+ 17 25958
+ 1374 25959
+ 25957 25960
+ 5 25961
+ 25962 137
= 25963 1
+ 25954 122
+ 1 25965
+ 25961 137
+ 5 25967
= 25968 8
= 25967 1
+ 25953 122
+ 25941 25971
+ 25960 137
+ 25957 25973
+ 25957 1
= 25974 25975
= 25973 1
+ 25952 122
+ 7545 25978
+ 25959 137
+ 1374 25980
= 25981 10035
= 25980 1
+ 25951 122
+ 5 25984
+ 25958 137
+ 17 25986
= 25987 25
+ 25958 1
+ 7089 10110
= 25989 25990
* 122 6668
+ 25992 5
+ 25993 1
+ 25992 8
= 25994 25995
all 25996
spec 23 25942 3218
spec 25997 864 25998
spec 25991 122 25999
refl 25985
law 26001
subst 25988 25984 25944 26000 26002
+ 25959 1
+ 17 25989
= 26004 26005
spec 7791 25951 7792
spec 26006 122 26007
subst 25983 25985 25945 26003 26008
refl 25979
law 26010
subst 25982 25978 25945 26009 26011
+ 25960 1
+ 1374 26004
= 26013 26014
spec 11333 25952 11334
spec 26015 122 26016
subst 25977 25979 25946 26012 26017
refl 25972
law 26019
subst 25976 25971 25946 26018 26020
+ 25961 1
+ 25957 26013
= 26022 26023
* 17 6668
+ 26025 5
+ 26026 1
+ 26025 8
= 26027 26028
all 26029
spec 23 25941 3218
spec 26030 25953 26031
spec 26024 122 26032
subst 25970 25972 25947 26021 26033
refl 25966
law 26035
subst 25969 25965 25947 26034 26036
+ 25962 1
+ 5 26022
= 26038 26039
spec 23 1 3218
spec 22 25954 26041
spec 26040 122 26042
subst 25964 25966 25948 26037 26043
= 25924 3907
= 25923 1
+ 9904 374
+ 51 26047
* 13 26048
+ 6666 522
+ 51 26050
* 11965 26051
= 26052 1
+ 25941 7545
+ 1 26054
+ 26055 25952
+ 25957 1374
+ 5 26057
+ 26058 25959
= 26059 1
+ 26054 25952
+ 1 26061
+ 26057 25959
+ 5 26063
= 26064 8
+ 26057 1
+ 25957 10035
= 26066 26067
spec 26030 7545 26031
spec 26068 25952 26069
refl 26062
law 26071
subst 26065 26061 25954 26070 26072
+ 26058 1
+ 5 26066
= 26074 26075
spec 22 26054 26041
spec 26076 25952 26077
subst 26060 26062 25955 26073 26078
* 1 26048
* 5 26048
+ 26080 26081
* 5 26051
* 17 26051
+ 26083 26084
= 26085 1
+ 26055 26081
+ 26058 26084
= 26088 26074
= 26084 1
* 5 26047
+ 2686 26091
* 17 26050
+ 13152 26093
= 26094 1
+ 5 26091
+ 17 26093
= 26097 25
+ 6666 1
* 17 26099
+ 7089 70
= 26100 26101
* 122 8
+ 158 248
= 26103 26104
all 26105
spec 74 5 3218
spec 26106 9904 26107
spec 26102 374 26108
refl 26096
law 26110
subst 26098 26091 25951 26109 26111
+ 1 26093
= 26094 26113
refl 26092
law 26115
subst 26114 2686 5 13188 26116
subst 26095 26096 25952 26112 26117
* 17 226
+ 13152 70
= 26119 26120
spec 26106 51 26107
spec 26121 26047 26122
subst 26090 26092 25952 26118 26123
refl 26087
law 26125
subst 26089 26081 25952 26124 26126
+ 1 26084
= 26085 26128
= 26083 1
* 1 26047
+ 52 26131
* 5 26050
+ 2686 26133
= 26134 1
+ 1 26131
+ 5 26133
= 26137 8
* 5 26099
+ 25957 59
= 26139 26140
spec 73 9904 8727
spec 26141 374 26142
refl 26136
law 26144
subst 26138 26131 26054 26143 26145
+ 1 26133
= 26134 26147
refl 26132
law 26149
subst 26148 52 1 8720 26150
subst 26135 26136 26055 26146 26151
spec 8726 26047 8728
subst 26130 26132 26055 26152 26153
refl 26082
law 26155
subst 26129 26080 26055 26154 26156
subst 26086 26087 26056 26127 26157
* 11965 1
+ 59 70
= 26159 26160
spec 80 1 3218
spec 79 5 26162
spec 26161 26048 26163
subst 26053 26082 26056 26158 26164
subst 26053 26056 25955 26079 26165
* 13 21676
* 11965 21729
= 26168 26159
= 21729 1
+ 26047 51
+ 26050 51
= 26172 1
+ 9904 1711
+ 6666 226
+ 51 26099
= 26175 26176
+ 6668 8
+ 6668 1
+ 5 26179
= 26178 26180
all 26181
spec 34 9904 3218
spec 26182 51 26183
spec 26177 374 26184
+ 9904 7241
+ 6666 7286
= 26187 26099
refl 26186
law 26189
subst 26188 7241 1711 7385 26190
+ 26050 1
+ 6666 2042
= 26192 26193
+ 6668 5
+ 26195 1
= 26196 26178
all 26197
spec 23 9904 3218
spec 26198 374 26199
spec 26194 51 26200
subst 26173 26186 26174 26191 26201
subst 26173 26174 26048 26185 26202
s 26047
= 1 26172
+ 26047 0
s 26206
+ 26050 0
s 26208
= 26209 203
add0 26047
law 26211
refl 26207
law 26213
subst 26210 26206 26047 26212 26214
addS 26047 0
law 26216
subst 26173 26207 26204 26215 26217
refl 26171
law 26219
subst 26205 26171 26204 26218 26220
= 21729 203
= 21728 1
* 2039 374
* 1711 522
= 26225 1
+ 374 9904
spec 7383 9904 7384
+ 6808 9904
+ 6811 6666
+ 1 6666
= 26230 26231
refl 26229
law 26233
subst 26232 6808 374 6826 26234
* 1711 1
+ 55 2458
= 26236 26237
spec 3605 137 3606
spec 26238 374 26239
subst 26226 26229 26227 26235 26240
subst 26226 26227 26047 26228 26241
= 21728 6837
refl 21675
law 26244
subst 26243 571 2039 12634 26245
subst 26223 26224 26047 26242 26246
refl 21676
law 26248
subst 26222 21675 26047 26247 26249
subst 26170 26204 26171 26221 26250
subst 26170 26171 26048 26203 26251
refl 26167
law 26253
subst 26169 21676 26048 26252 26254
= 25923 21734
refl 25919
law 26257
subst 26256 8 13 11995 26258
subst 26046 26167 26049 26255 26259
subst 26046 26049 25955 26166 26260
refl 25920
law 26262
subst 26045 25919 25955 26261 26263
subst 25950 25956 25948 26044 26264
subst 25949 25920 25948 26265 26263
+ 25945 26055
+ 10071 137
+ 7089 26268
+ 17 26269
+ 26270 26058
= 26271 1
+ 7545 25944
+ 25941 26273
+ 1 26274
+ 5 26275
+ 1374 26269
+ 25957 26277
+ 5 26278
+ 17 26279
= 26280 1
+ 5 26274
+ 1 26282
+ 17 26278
+ 5 26284
= 26285 8
= 26284 1
+ 5 26273
+ 25941 26288
+ 17 26277
+ 25957 26290
= 26291 25975
+ 17 10035
+ 1374 25
= 26293 26294
spec 7777 7545 7778
spec 26295 25944 26296
refl 26289
law 26298
subst 26292 26288 25946 26297 26299
+ 17 25975
+ 25957 25
= 26301 26302
spec 7777 25941 7778
spec 26303 26273 26304
subst 26287 26289 25947 26300 26305
refl 26283
law 26307
subst 26286 26282 25947 26306 26308
spec 7777 1 7778
spec 32 26274 26310
subst 26281 26283 25948 26309 26311
+ 25944 26055
+ 5 26313
+ 26269 26058
+ 17 26315
= 26316 25
= 26315 1
+ 7545 25943
+ 25941 26319
+ 1 26320
+ 25942 26321
+ 1374 26268
+ 25957 26323
+ 5 26324
+ 7089 26325
= 26326 1
+ 25942 26320
+ 1 26328
+ 7089 26324
+ 5 26330
= 26331 8
= 26330 1
+ 25942 26319
+ 25941 26334
+ 7089 26323
+ 25957 26336
= 26337 25975
+ 7089 10035
+ 7089 1
+ 1374 26340
= 26339 26341
+ 25992 1
+ 5 26343
= 25995 26344
all 26345
spec 34 25942 3218
spec 26346 7545 26347
spec 26342 25943 26348
refl 26335
law 26350
subst 26338 26334 26273 26349 26351
+ 7089 25975
+ 25957 26340
= 26353 26354
spec 26346 25941 26347
spec 26355 26319 26356
subst 26333 26335 26274 26352 26357
refl 26329
law 26359
subst 26332 26328 26274 26358 26360
+ 7089 8
+ 5 26340
= 26362 26363
spec 26346 1 26347
spec 26364 26320 26365
subst 26327 26329 26275 26361 26366
+ 25943 26055
+ 25942 26368
+ 26268 26058
+ 7089 26370
= 26371 26340
= 26370 1
+ 25941 9995
+ 1 26374
+ 864 26375
+ 25957 9997
+ 5 26377
+ 10071 26378
= 26379 1
+ 864 26374
+ 1 26381
+ 10071 26377
+ 5 26383
= 26384 8
= 26383 1
+ 864 9995
+ 25941 26387
+ 10071 9997
+ 25957 26389
= 26390 25975
+ 10071 10035
= 26392 19306
+ 10315 1
+ 5 26394
= 11364 26395
all 26396
spec 34 864 3218
spec 26397 7545 26398
spec 26393 122 26399
refl 26388
law 26401
subst 26391 26387 26319 26400 26402
+ 10071 25975
+ 25957 10110
= 26404 26405
spec 26397 25941 26398
spec 26406 9995 26407
subst 26386 26388 26320 26403 26408
refl 26382
law 26410
subst 26385 26381 26320 26409 26411
+ 10071 8
+ 5 10110
= 26413 26414
spec 26397 1 26398
spec 26415 26374 26416
subst 26380 26382 26321 26412 26417
+ 122 26055
+ 864 26419
+ 137 26058
+ 10071 26421
= 26422 10110
= 26421 1
+ 122 26054
+ 1 26425
+ 137 26057
+ 5 26427
= 26428 8
= 26427 1
+ 25941 10049
+ 25957 11205
= 26432 25975
refl 26431
law 26434
subst 26433 10049 9995 10050 26435
+ 137 25975
+ 25957 138
= 26437 26438
spec 13585 25941 13586
spec 26439 7545 26440
subst 26430 26431 26374 26436 26441
refl 26426
law 26443
subst 26429 26425 26374 26442 26444
spec 13585 1 13586
spec 4800 26054 26446
subst 26424 26426 26375 26445 26447
refl 26420
law 26449
subst 26423 26419 26375 26448 26450
+ 26268 1
+ 10071 138
= 26452 26453
spec 11366 122 11367
spec 26454 26055 26455
subst 26373 26420 26376 26451 26456
subst 26373 26376 26321 26418 26457
refl 26369
law 26459
subst 26372 26368 26321 26458 26460
+ 26269 1
+ 7089 26452
= 26462 26463
spec 25997 25943 25998
spec 26464 26055 26465
subst 26318 26369 26322 26461 26466
subst 26318 26322 26275 26367 26467
refl 26314
law 26469
subst 26317 26313 26275 26468 26470
+ 26270 1
+ 17 26462
= 26472 26473
spec 7791 25944 7792
spec 26474 26055 26475
subst 26272 26314 26276 26471 26476
subst 26272 26276 25948 26312 26477
+ 25945 24801
+ 26270 25933
= 26480 26472
= 25933 1
* 26048 1
* 26051 5
= 26484 1
* 26047 1
+ 55 26486
* 26050 5
+ 727 26488
= 26489 1
+ 1 26486
+ 5 26488
= 26492 8
= 26488 1
* 9904 1
+ 26495 2458
* 6666 5
+ 26497 2520
= 26498 1
+ 25941 2458
+ 25957 2520
= 26501 25975
refl 26500
law 26503
subst 26502 2458 7545 9971 26504
= 26498 11309
= 26497 1
* 137 7545
* 374 1374
= 26509 1
* 10226 374
* 864 1
* 5 2458
= 26512 26513
spec 85 137 9965
spec 26514 374 26515
* 2407 374
* 2092 522
= 26518 6837
spec 10298 1 10299
refl 26517
law 26521
subst 26519 2407 10226 26520 26522
= 1 26518
all 9978
spec 86 137 3218
spec 26525 1 26526
spec 4306 374 26527
subst 26524 26517 26508 26528 26522
subst 26510 26517 26511 26523 26529
subst 26510 26511 25941 26516 26530
* 137 2458
* 374 2520
= 26533 2458
refl 26532
law 26535
subst 26534 2458 7545 9971 26536
* 6666 1
* 374 2522
= 26538 26539
spec 26525 374 26526
spec 26540 1 26541
subst 26507 26532 26508 26537 26542
subst 26507 26508 25941 26531 26543
refl 26496
law 26545
subst 26506 26495 25941 26544 26546
subst 26499 26500 26054 26505 26547
* 26050 1
+ 26538 2522
= 26549 26550
* 26195 1
+ 6669 59
= 26552 26553
all 26554
spec 80 9904 3218
spec 26555 374 26556
spec 26551 1 26557
subst 26494 26496 26054 26548 26558
refl 26491
law 26560
subst 26493 26486 26054 26559 26561
+ 1 26488
= 26489 26563
refl 26487
law 26565
subst 26564 55 1 8589 26566
subst 26490 26491 26055 26562 26567
* 26051 1
+ 55 26549
= 26569 26570
spec 3605 26047 3606
spec 26571 1 26572
subst 26485 26487 26055 26568 26573
= 25933 64
subst 26575 21676 26048 26252 25936
subst 26482 26483 26055 26574 26576
refl 26479
law 26578
subst 26481 24801 26055 26577 26579
+ 1 25933
= 25939 26581
= 25930 1
= 25930 3907
= 25929 1
= 25929 70
refl 25926
law 26587
subst 26586 21676 26048 26252 26588
subst 26585 26081 25952 26124 26589
refl 25927
law 26591
subst 26584 25926 25952 26590 26592
subst 26583 25978 25945 26009 26593
+ 25927 24801
refl 26595
law 26596
subst 26582 25927 25945 26594 26597
subst 25940 26479 26267 26580 26598
subst 25940 26267 25948 26478 26599
subst 25940 25948 25920 26266 26600
subst 25932 24801 17 25938 26601
subst 25925 25927 522 25928 26602
mp 25921 25922 26603
intro 26604
mp 25918 3218 26605
intro 26606
gen 26607
mp 25913 3218 26608
intro 26609
dne 26610
mp 25910 3218 26611
intro 26612
gen 26613
mp 475 25906 26614
intro 26615
dne 26616
mp 489 25900 26617
intro 26618
intro 26619
intro 26620
gen 26621
gen 26622
gen 26623
gen 26624
gen 26625
mp 499 25893 26626
intro 26627
* 676 1231
+ 122 26629
= 26630 1
* 1 1652
* 1 2617
* 17 2238
* 1 26634
+ 17 2617
+ 5 26636
+ 26635 26637
+ 26633 26638
+ 26632 26639
+ 64 26640
* 5 1231
+ 26642 122
* 26643 571
+ 26644 17
= 1 26645
= 26645 1
+ 26635 26636
+ 26633 26648
+ 26632 26649
+ 64 26650
+ 26651 5
* 5 2615
* 5 9893
* 122 7233
* 5 26655
+ 122 9893
+ 26656 26657
+ 26654 26658
+ 26653 26659
+ 10082 26660
+ 26661 17
= 26662 1
+ 26650 5
+ 64 26664
+ 26660 17
+ 10082 26666
= 26667 15239
= 26666 1
+ 26649 5
+ 26632 26670
+ 26659 17
+ 26653 26672
+ 26653 1
= 26673 26674
= 26672 1
+ 26648 5
+ 26633 26677
+ 26658 17
+ 26654 26679
+ 26654 1
= 26680 26681
= 26679 1
+ 26636 5
+ 26635 26684
+ 26657 17
+ 26656 26686
+ 26656 1
= 26687 26688
= 26686 1
+ 5 2617
+ 17 26691
+ 122 25
+ 17 123
= 26693 26694
spec 4801 5 4802
spec 26695 2617 26696
+ 2617 5
+ 17 26698
+ 9893 17
+ 122 26700
= 26701 123
spec 9944 5 9945
refl 26699
law 26704
subst 26702 26698 26691 26703 26705
+ 26657 1
+ 122 9942
= 26707 26708
spec 4859 2617 4860
spec 26709 5 26710
subst 26690 26699 26692 26706 26711
subst 26690 26692 26637 26697 26712
refl 26685
law 26714
subst 26689 26684 26637 26713 26715
+ 26658 1
+ 26656 26707
= 26717 26718
* 137 7150
* 17 26720
+ 26721 5
+ 26722 1
+ 26721 8
= 26723 26724
all 26725
spec 23 26635 3218
spec 26726 26636 26727
spec 26719 5 26728
subst 26683 26685 26638 26716 26729
refl 26678
law 26731
subst 26682 26677 26638 26730 26732
+ 26659 1
+ 26654 26717
= 26734 26735
* 17 9904
+ 26737 5
+ 26738 1
+ 26737 8
= 26739 26740
all 26741
spec 23 26633 3218
spec 26742 26648 26743
spec 26736 5 26744
subst 26676 26678 26639 26733 26745
refl 26671
law 26747
subst 26675 26670 26639 26746 26748
+ 26660 1
+ 26653 26734
= 26750 26751
* 17 976
+ 26753 5
+ 26754 1
+ 26753 8
= 26755 26756
all 26757
spec 23 26632 3218
spec 26758 26649 26759
spec 26752 5 26760
subst 26669 26671 26640 26749 26761
refl 26665
law 26763
subst 26668 26664 26640 26762 26764
+ 26661 1
+ 10082 26750
= 26766 26767
+ 26698 1
+ 2617 8
= 26769 26770
all 26771
spec 23 64 3218
spec 26772 26650 26773
spec 26768 5 26774
subst 26663 26665 26641 26765 26775
= 26645 42
= 26644 1
+ 26633 17
+ 64 26779
* 26780 2374
+ 26654 122
+ 10082 26782
* 26783 2039
= 26784 1
+ 64 26632
+ 26786 26649
+ 10082 26653
+ 26788 1
+ 10082 26674
= 26789 26790
spec 26772 26632 26773
spec 26791 26649 26792
* 64 2374
* 26779 2374
+ 26794 26795
* 10082 2039
* 26782 2039
+ 26797 26798
= 26799 1
+ 26786 26795
+ 26788 26798
= 26802 26789
= 26798 1
+ 26633 26635
+ 26805 26636
+ 26654 26656
+ 26807 1
+ 26654 26688
= 26808 26809
spec 26742 26635 26743
spec 26810 26636 26811
* 26633 2374
* 17 2374
+ 26813 26814
* 26654 2039
* 122 2039
+ 26816 26817
= 26818 1
+ 26805 26814
+ 26807 26817
= 26821 26808
= 26817 1
+ 13152 2617
+ 8951 9893
= 26825 9943
refl 26824
law 26827
subst 26826 13152 17 15350 26828
spec 15357 122 15358
subst 26823 26824 26636 26829 26830
refl 26820
law 26832
subst 26822 26814 26636 26831 26833
+ 1 26817
= 26818 26835
= 26816 1
* 26633 51
* 26633 122
+ 26838 26839
* 26654 51
* 26654 137
+ 26841 26842
= 26843 1
+ 26633 26839
+ 26654 26842
= 26846 26681
= 26842 1
* 2617 122
* 1 26849
* 9893 137
* 5 26851
= 26852 59
* 9893 1
* 122 2407
= 26854 26855
spec 10025 122 10026
spec 26856 122 26857
refl 26850
law 26859
subst 26853 26849 26634 26858 26860
* 26654 1
* 5 26854
= 26862 26863
spec 85 2617 9965
spec 26864 122 26865
subst 26848 26850 26635 26861 26866
refl 26845
law 26868
subst 26847 26839 26635 26867 26869
+ 1 26842
= 26843 26871
spec 53 26633 3218
refl 26840
law 26874
subst 26872 26838 26633 26873 26875
subst 26844 26845 26805 26870 26876
* 26654 226
+ 26841 26862
= 26878 26879
* 26737 8
* 26737 5
* 26737 1
+ 26882 26883
= 26881 26884
all 26885
spec 74 26633 3218
spec 26886 51 26887
spec 26880 122 26888
subst 26837 26840 26805 26877 26889
refl 26815
law 26891
subst 26836 26813 26805 26890 26892
subst 26819 26820 26806 26834 26893
* 26782 1
+ 26862 248
= 26895 26896
* 26738 1
+ 26883 59
= 26898 26899
all 26900
spec 80 26633 3218
spec 26901 17 26902
spec 26897 2374 26903
subst 26804 26815 26806 26894 26904
subst 26804 26806 26649 26812 26905
refl 26801
law 26907
subst 26803 26795 26649 26906 26908
+ 1 26798
= 26799 26910
= 26797 1
* 64 51
* 64 122
+ 26913 26914
* 10082 51
* 10082 137
+ 26916 26917
= 26918 1
+ 64 26914
+ 10082 26917
= 26921 15239
* 10082 1
* 5 70
= 26923 26924
spec 85 5 9965
spec 26925 122 26926
refl 26920
law 26928
subst 26922 26914 26632 26927 26929
+ 1 26917
= 26918 26931
spec 53 64 3218
refl 26915
law 26934
subst 26932 26913 64 26933 26935
subst 26919 26920 26786 26930 26936
* 10082 226
+ 26916 26923
= 26938 26939
* 2617 8
* 2617 5
+ 26942 10084
= 26941 26943
all 26944
spec 74 64 3218
spec 26945 51 26946
spec 26940 122 26947
subst 26912 26915 26786 26937 26948
refl 26796
law 26950
subst 26911 26794 26786 26949 26951
subst 26800 26801 26787 26909 26952
* 26783 1
+ 26923 26895
= 26954 26955
* 26698 1
+ 10084 59
= 26957 26958
all 26959
spec 80 64 3218
spec 26960 26779 26961
spec 26956 2374 26962
subst 26785 26796 26787 26953 26963
subst 26785 26787 26651 26793 26964
* 26780 293
* 26783 571
= 26967 26954
refl 26966
law 26969
subst 26968 293 2374 3929 26970
= 26644 13644
= 26643 1
+ 64 26633
+ 26974 17
+ 10082 26654
+ 26976 1
+ 10082 26681
= 26977 26978
spec 26772 26633 26773
spec 26979 17 26980
= 26643 4706
= 26642 1
* 1 26691
* 5 25
+ 10082 59
= 26985 26986
spec 73 5 8727
spec 26987 2617 26988
= 26642 59
= 1231 1
= 1231 42
refl 455
law 26993
subst 26992 358 2617 10229 26994
subst 26991 26698 26691 26703 26995
refl 458
law 26997
subst 26990 455 26691 26996 26998
subst 26983 26984 26974 26989 26999
refl 459
law 27001
subst 26982 458 26974 27000 27002
subst 26973 26975 26780 26981 27003
refl 460
law 27005
subst 26972 459 26780 27004 27006
subst 26778 26966 26781 26971 27007
subst 26778 26781 26651 26965 27008
refl 461
law 27010
subst 26777 460 26651 27009 27011
subst 26647 26652 26641 26776 27012
subst 26646 461 26641 27013 27011
+ 26635 26691
+ 26633 27015
+ 26632 27016
+ 64 27017
+ 17 27018
+ 17 9893
+ 26656 27020
+ 26654 27021
+ 26653 27022
+ 10082 27023
+ 122 27024
= 27025 1
+ 17 27017
+ 64 27027
+ 122 27023
+ 10082 27029
= 27030 15239
= 27029 1
+ 17 27016
+ 26632 27033
+ 122 27022
+ 26653 27035
= 27036 26674
= 27035 1
+ 17 27015
+ 26633 27039
+ 122 27021
+ 26654 27041
= 27042 26681
= 27041 1
+ 26635 26692
+ 122 27020
+ 26656 27046
= 27047 26688
refl 27045
law 27049
subst 27048 26692 26637 26697 27050
+ 122 26688
+ 26656 123
= 27052 27053
spec 4801 26635 4802
spec 27054 26691 27055
subst 27044 27045 26638 27051 27056
refl 27040
law 27058
subst 27043 27039 26638 27057 27059
+ 122 26681
+ 26654 123
= 27061 27062
spec 4801 26633 4802
spec 27063 27015 27064
subst 27038 27040 26639 27060 27065
refl 27034
law 27067
subst 27037 27033 26639 27066 27068
+ 122 26674
+ 26653 123
= 27070 27071
spec 4801 26632 4802
spec 27072 27016 27073
subst 27032 27034 26640 27069 27074
refl 27028
law 27076
subst 27031 27027 26640 27075 27077
+ 122 15239
+ 10082 123
= 27079 27080
spec 4801 64 4802
spec 27081 27017 27082
subst 27026 27028 26641 27078 27083
= 26630 123
= 26629 1
+ 1 1590
+ 51 27087
* 27088 26691
+ 5 18063
+ 51 27090
* 27091 27020
= 27092 1
+ 26632 26805
+ 64 27094
+ 26691 27095
+ 26653 26807
+ 10082 27097
+ 27020 27098
= 27099 1
+ 26635 2617
+ 26633 27101
+ 26632 27102
+ 64 27103
+ 5 27104
+ 26656 9893
+ 26654 27106
+ 26653 27107
+ 10082 27108
+ 17 27109
= 27110 1
+ 5 27103
+ 64 27112
+ 17 27108
+ 10082 27114
= 27115 15239
= 27114 1
+ 5 27102
+ 26632 27118
+ 17 27107
+ 26653 27120
= 27121 26674
= 27120 1
+ 5 27101
+ 26633 27124
+ 17 27106
+ 26654 27126
= 27127 26681
+ 17 26688
+ 26656 25
= 27129 27130
spec 7777 26635 7778
spec 27131 2617 27132
refl 27125
law 27134
subst 27128 27124 27015 27133 27135
+ 17 26681
+ 26654 25
= 27137 27138
spec 7777 26633 7778
spec 27139 27101 27140
subst 27123 27125 27016 27136 27141
refl 27119
law 27143
subst 27122 27118 27016 27142 27144
+ 17 26674
+ 26653 25
= 27146 27147
spec 7777 26632 7778
spec 27148 27102 27149
subst 27117 27119 27017 27145 27150
refl 27113
law 27152
subst 27116 27112 27017 27151 27153
+ 17 15239
+ 10082 25
= 27155 27156
spec 7777 64 7778
spec 27157 27103 27158
subst 27111 27113 27018 27154 27159
+ 2617 27095
+ 5 27161
+ 9893 27098
+ 17 27163
= 27164 25
= 27163 1
+ 2617 27094
+ 64 27167
+ 9893 27097
+ 10082 27169
= 27170 15239
= 27169 1
+ 2617 26805
+ 26632 27173
+ 9893 26807
+ 26653 27175
= 27176 26674
= 27175 1
+ 2617 26635
+ 26633 27179
+ 9893 26656
+ 26654 27181
= 27182 26681
spec 9944 26635 9945
refl 27180
law 27185
subst 27183 27179 27101 27184 27186
+ 9893 26681
+ 26654 9942
= 27188 27189
+ 9904 8
+ 9904 1
+ 5 27192
= 27191 27193
all 27194
spec 34 2617 3218
spec 27195 26633 27196
spec 27190 26635 27197
subst 27178 27180 27102 27187 27198
refl 27174
law 27200
subst 27177 27173 27102 27199 27201
+ 9893 26674
+ 26653 9942
= 27203 27204
spec 27195 26632 27196
spec 27205 26805 27206
subst 27172 27174 27103 27202 27207
refl 27168
law 27209
subst 27171 27167 27103 27208 27210
+ 9893 15239
+ 10082 9942
= 27212 27213
spec 27195 64 27196
spec 27214 27094 27215
subst 27166 27168 27104 27211 27216
refl 27162
law 27218
subst 27165 27161 27104 27217 27219
+ 27020 1
+ 17 9942
= 27221 27222
spec 7791 2617 7792
spec 27223 27095 27224
subst 27100 27162 27105 27220 27225
subst 27100 27105 27018 27160 27226
* 51 26691
* 27087 26691
+ 27228 27229
* 51 27020
* 27090 27020
+ 27231 27232
= 27233 1
+ 26691 27229
+ 27020 27232
= 27236 27221
= 27232 1
+ 26632 26635
+ 26974 27239
+ 26653 26656
+ 26976 27241
= 27242 1
+ 26633 27239
+ 64 27244
+ 26654 27241
+ 10082 27246
= 27247 15239
+ 26654 26674
+ 26653 26681
= 27249 27250
+ 26737 1
+ 5 27252
= 26740 27253
all 27254
spec 34 26633 3218
spec 27255 26632 27256
spec 27251 26635 27257
refl 27245
law 27259
subst 27248 27244 27094 27258 27260
spec 26979 27239 26980
subst 27243 27245 27095 27261 27262
* 1590 26691
+ 26984 27264
* 5 27020
* 18063 27020
+ 27266 27267
= 27268 1
+ 26974 27264
+ 26976 27267
= 27271 26977
= 27267 1
* 1590 5
* 1590 2617
+ 27274 27275
* 18063 17
* 18063 9893
+ 27277 27278
= 27279 1
+ 26632 27275
+ 26653 27278
= 27282 26674
= 27278 1
* 122 2617
* 1 27285
* 137 9893
* 5 27287
= 27288 59
= 27287 1
* 358 122
* 1230 137
= 27292 10226
refl 27291
law 27294
subst 27293 358 2617 10229 27295
= 1 27292
* 1230 1
* 137 248
= 27298 27299
spec 4307 17 4308
spec 27300 122 27301
subst 27297 27291 27285 27302 27295
subst 27290 27291 26849 27296 27303
subst 27290 26849 26634 26858 27304
refl 27286
law 27306
subst 27289 27285 26634 27305 27307
spec 18066 2617 18067
subst 27284 27286 26635 27308 27309
refl 27281
law 27311
subst 27283 27275 26635 27310 27312
+ 1 27278
= 27279 27314
= 27277 1
* 1 158
* 5 156
= 27318 59
spec 10227 5 10228
refl 27317
law 27321
subst 27319 158 1652 27320 27322
spec 18066 5 18067
subst 27316 27317 26632 27323 27324
refl 27276
law 27326
subst 27315 27274 26632 27325 27327
subst 27280 27281 27239 27313 27328
* 18063 25
+ 27277 18064
= 27330 27331
* 9853 8
* 9853 5
* 9853 1
+ 27334 27335
= 27333 27336
all 27337
spec 74 1590 3218
spec 27338 5 27339
spec 27332 2617 27340
subst 27273 27276 27239 27329 27341
refl 27270
law 27343
subst 27272 27264 27239 27342 27344
+ 1 27267
= 27268 27346
refl 27265
law 27348
subst 27347 26984 26974 26989 27349
subst 27269 27270 27240 27345 27350
* 27090 1
+ 59 18064
= 27352 27353
spec 79 1590 26162
spec 27354 26691 27355
subst 27238 27265 27240 27351 27356
subst 27238 27240 27095 27263 27357
refl 27235
law 27359
subst 27237 27229 27095 27358 27360
+ 1 27232
= 27233 27362
= 27231 1
* 51 2617
+ 727 27365
* 51 9893
+ 7803 27367
= 27368 1
+ 5 27365
+ 17 27367
= 27371 25
spec 56 2617 3218
refl 27370
law 27374
subst 27372 27365 2617 27373 27375
+ 1 27367
= 27368 27377
refl 27366
law 27379
subst 27378 727 5 7809 27380
subst 27369 27370 26691 27376 27381
* 51 25
+ 7803 55
= 27383 27384
spec 5344 5 5345
spec 27385 2617 27386
subst 27364 27366 26691 27382 27387
refl 27230
law 27389
subst 27363 27228 26691 27388 27390
subst 27234 27235 27096 27361 27391
* 27091 1
+ 55 27352
= 27393 27394
spec 3605 27087 3606
spec 27395 26691 27396
subst 27093 27230 27096 27392 27397
subst 27093 27096 27018 27227 27398
* 27088 455
* 27091 1231
= 27401 27393
refl 27400
law 27403
subst 27402 455 26691 26996 27404
* 1 1231
= 26629 27406
= 676 1
+ 27087 51
+ 27090 51
= 27410 1
+ 51 1590
+ 1 27412
+ 5 226
= 27414 4726
spec 34 1 3218
spec 33 51 27416
spec 27415 1590 27417
+ 1590 51
+ 1 27419
+ 18063 51
+ 5 27421
= 27422 8
+ 18063 1
+ 1 18063
= 27424 27425
spec 15 1590 3218
spec 27426 51 27427
refl 27420
law 27429
subst 27423 27419 27412 27428 27430
+ 27090 1
+ 5 27424
= 27432 27433
spec 22 1590 26041
spec 27434 51 27435
subst 27411 27420 27413 27431 27436
subst 27411 27413 27088 27418 27437
s 27087
= 1 27410
+ 27087 0
s 27441
+ 27090 0
s 27443
= 27444 203
add0 27087
law 27446
refl 27442
law 27448
subst 27445 27441 27087 27447 27449
addS 27087 0
law 27451
subst 27411 27442 27439 27450 27452
refl 27409
law 27454
subst 27440 27409 27439 27453 27455
= 676 203
= 578 1
* 2374 1
* 2039 5
= 27460 1
+ 55 248
+ 727 1236
= 27463 1
+ 1 248
+ 5 1236
= 27466 8
refl 27465
law 27468
subst 27467 248 1590 11937 27469
+ 1 1236
= 27463 27471
refl 27462
law 27473
subst 27472 55 1 8589 27474
subst 27464 27465 27087 27470 27475
spec 3900 1 3901
subst 27461 27462 27087 27476 27477
= 578 64
refl 298
law 27480
subst 27479 293 2374 3929 27481
subst 27458 27459 27087 27478 27482
refl 454
law 27484
subst 27457 298 27087 27483 27485
subst 27408 27439 27409 27456 27486
subst 27408 27409 27088 27438 27487
refl 456
law 27489
subst 27407 454 27088 27488 27490
subst 27086 27400 27089 27405 27491
subst 27086 27089 27018 27399 27492
refl 457
law 27494
subst 27085 456 27018 27493 27495
subst 26631 27019 26641 27084 27496
subst 26631 26641 461 27014 27497
gen 27498
gen 27499
gen 27500
gen 27501
mp 466 26628 27502
intro 27503
imp 433 25507
all 27505
imp 27506 89
all 27507
imp 27508 89
imp 214 27509
all 27510
spec 27510 1 3218
spec 102 1 3218
mp 102 27512 27513
intro 27514
imp 297 25507
all 27516
imp 27517 89
all 27518
imp 27519 89
imp 389 27520
imp 27510 27521
all 27522
imp 745 444
all 27524
imp 27525 89
all 27526
imp 27527 89
imp 107 27528
ind 27510
s 21054
* 27531 1
* 313 0
s 27533
= 27532 27534
imp 27535 89
all 27536
imp 27537 89
imp 745 27538
all 27539
spec 27526 0 3218
mp 27540 27541 23696
intro 27542
intro 27543
mp 27529 27530 27544
spec 24764 5 24765
mp 112 27546 24767
mp 389 27547 3218
mp 214 3218 27548
* 21729 17
s 27550
= 25517 27551
imp 27552 89
all 27553
imp 27554 89
imp 16084 27555
all 27556
imp 27557 89
all 27558
imp 27559 89
* 394 5
= 27561 25695
imp 27562 89
all 27563
imp 27564 89
imp 27565 89
all 27566
* 524 5
= 27568 25706
imp 27569 89
all 27570
imp 27571 89
imp 27572 89
all 27573
imp 27574 89
imp 1261 27575
imp 13240 27576
imp 24274 27577
imp 1970 27578
imp 21045 24312
imp 239 27580
all 27581
* 695 5
s 25731
= 27583 27584
imp 27585 89
all 27586
imp 27587 89
imp 27588 89
all 27589
imp 27590 89
imp 389 27591
imp 24393 27592
imp 27582 27593
imp 1774 27594
all 27595
= 59 700
imp 27597 89
all 27598
imp 27599 89
imp 373 27600
imp 239 27601
all 27602
* 897 5
* 23264 1
s 27605
= 27604 27606
imp 27607 89
all 27608
imp 27609 89
imp 27610 89
all 27611
imp 27612 89
imp 389 27613
imp 385 27614
imp 27603 27615
imp 1710 27616
all 27617
all 27618
spec 410 122 3218
spec 27619 17 27620
spec 27596 17 27621
spec 27579 5 27622
mp 369 27623 3218
mp 381 27624 3218
mp 13230 27625 15047
mp 919 27626 3218
* 25833 17
s 27628
= 25861 27629
imp 27630 89
all 27631
imp 27632 89
imp 1424 27633
all 27634
imp 27635 89
all 27636
imp 27637 89
* 24517 1
* 24548 17
s 27640
= 27639 27641
imp 27642 89
all 27643
imp 27644 89
imp 1140 27645
all 27646
imp 27647 89
all 27648
imp 27649 89
* 137 27629
+ 27651 17
* 25833 27652
s 27653
= 25861 27654
imp 27655 89
all 27656
imp 27657 89
imp 1424 27658
all 27659
* 17 25695
+ 27661 1
spec 27648 27662 3218
* 897 1
= 27664 5
imp 27665 89
all 27666
imp 27667 89
s 25933
* 25565 27669
* 122 27669
+ 27671 5
* 21729 27672
s 27673
= 1 27654
* 25833 1
s 27676
* 137 27677
+ 27678 1
* 25833 27679
s 27680
* 25835 27677
= 27681 27682
* 24548 1
s 27684
* 5 27685
+ 27686 1
* 24548 27687
s 27688
* 24548 5
s 27690
* 27691 27685
= 27689 27692
all 27693
spec 421 21729 3218
spec 27694 122 27695
spec 27683 5 27696
refl 27674
law 27698
subst 27675 27674 27670 27697 27699
imp 5111 89
* 25835 27629
= 25861 27702
imp 27703 89
all 27704
imp 27705 89
* 24548 374
s 27707
= 27664 27708
imp 27709 89
all 27710
imp 27711 89
* 27708 5
= 27664 27713
imp 27714 89
all 27715
imp 27716 89
imp 27712 27717
= 25786 17
imp 27719 89
all 27720
imp 27721 89
= 25786 69
imp 27723 89
all 27724
imp 27725 89
imp 27722 27726
all 27727
* 203 522
s 27729
spec 259 27730 3218
spec 27728 25565 27731
spec 27718 27669 27732
= 27639 27708
imp 27734 89
all 27735
imp 27736 89
imp 1031 27737
spec 27738 1 3218
spec 219 137 21977
spec 261 137 21979
mp 1424 27741 3218
mp 23762 27740 27742
mp 27701 27743 3218
mp 1164 27739 27744
mp 25865 27733 27745
mp 27706 3218 27746
intro 27747
* 24548 122
s 27749
* 27708 27750
= 27639 27751
imp 27752 89
all 27753
imp 27754 89
subst 9107 1 137 3218 9124
* 968 700
s 27757
* 27758 1
= 27759 5
imp 27760 89
all 27761
imp 27762 89
* 27669 25565
= 1 27702
* 25835 1
* 1 25835
= 27766 27767
spec 66 25565 3218
spec 27768 27669 27769
refl 27670
law 27771
subst 27765 27670 27764 27770 27772
* 23234 1
= 27774 27629
imp 27775 89
all 27776
imp 27777 89
= 27759 27750
imp 27779 89
all 27780
imp 27781 89
* 27750 5
= 27759 27783
imp 27784 89
all 27785
imp 27786 89
imp 27782 27787
* 1620 902
s 27789
* 27790 1
= 27791 17
imp 27792 89
all 27793
imp 27794 89
= 27791 69
imp 27796 89
all 27797
imp 27798 89
imp 27795 27799
all 27800
spec 259 23205 3218
spec 27801 27669 27802
spec 27788 25565 27803
* 23205 17
= 27805 27669
spec 27776 17 3218
mp 27806 27807 3218
intro 27808
mp 27778 27804 27809
subst 27763 27764 27670 27773 27810
subst 27755 137 1 27756 27811
mp 27706 3218 27812
intro 27813
mp 27701 27748 27814
intro 27815
dne 27816
subst 27668 27670 27674 27700 27817
intro 27818
gen 27819
mp 27660 27663 27820
intro 27821
mp 27650 3218 27822
intro 27823
gen 27824
mp 27564 3218 27825
intro 27826
dne 27827
mp 27638 3218 27828
intro 27829
gen 27830
mp 27567 27627 27831
intro 27832
dne 27833
mp 27560 3218 27834
intro 27835
gen 27836
mp 27508 27549 27837
intro 27838
dne 27839
intro 27840
intro 27841
gen 27842
mp 27523 27545 27843
mp 27511 27515 27844
intro 27845
intro 27846
gen 27847
gen 27848
mp 453 27504 27849
intro 27850
s 158
* 17 27852
+ 27853 5
* 122 27854
s 27855
= 27856 1
* 17 17
* 5 27858
* 1 27859
+ 7821 10082
+ 27860 27861
+ 51 27862
s 358
* 27864 27852
= 1 27865
= 27865 1
+ 51 10082
+ 51 7821
* 27868 27869
+ 51 2617
+ 51 1652
* 27871 27872
= 27873 1
+ 27860 10082
+ 27869 27875
* 5 26634
+ 27877 2617
+ 27872 27878
= 27879 1
+ 7821 27875
+ 51 27881
+ 1652 27878
+ 51 27883
= 27884 226
+ 27877 1
+ 1652 27886
+ 1652 1
+ 27877 27888
= 27887 27889
+ 2615 8
+ 2615 1
+ 5 27892
= 27891 27893
all 27894
spec 34 7821 3218
spec 27895 27860 27896
spec 27890 10082 27897
refl 27882
law 27899
subst 27885 27881 27862 27898 27900
+ 27872 1
+ 51 27888
= 27902 27903
spec 4728 7821 4729
spec 27904 27875 27905
subst 27880 27882 27863 27901 27906
* 51 27869
* 10082 27869
+ 27908 27909
* 51 27872
* 2617 27872
+ 27911 27912
= 27913 1
+ 27869 27909
+ 27872 27912
= 27916 27902
= 27912 1
+ 10082 27860
spec 15242 27860 15243
* 10082 7821
+ 26916 27921
* 2617 51
* 2617 1652
+ 27923 27924
= 27925 1
+ 10082 27921
+ 2617 27924
= 27928 15240
= 27924 1
* 1 27858
* 5 27931
* 5 2238
* 17 27933
= 27934 1
* 64 27858
spec 26925 27858 26926
* 59 27858
* 69 2238
* 1 2238
= 27939 27940
= 70 7821
spec 66 5 3218
spec 27942 1 27943
refl 27938
law 27945
subst 27941 59 64 27944 27946
= 1 27939
spec 10087 1 10088
spec 84 27858 27949
subst 27948 27938 27932 27950 27946
subst 27935 27938 27936 27947 27951
subst 27935 27936 27860 27937 27952
* 17 7821
* 5 27954
* 122 1652
* 17 27956
= 27957 70
= 27956 1
* 7821 17
spec 10009 17 10010
* 70 17
* 158 122
= 27963 1590
refl 27962
law 27965
subst 27964 70 7821 8836 27966
= 1 27963
spec 10021 17 10027
subst 27968 27962 27954 27969 27966
subst 27959 27962 27960 27967 27970
subst 27959 27960 27931 27961 27971
refl 27955
law 27973
subst 27958 27954 27931 27972 27974
spec 10086 7821 10089
subst 27930 27955 27932 27975 27976
subst 27930 27932 27860 27953 27977
refl 27927
law 27979
subst 27929 27921 27860 27978 27980
+ 1 27924
= 27925 27982
spec 53 10082 3218
refl 27922
law 27985
subst 27983 26916 10082 27984 27986
subst 27926 27927 27919 27981 27987
* 2617 226
+ 27923 10084
= 27989 27990
* 9893 8
* 9893 5
+ 27993 26854
= 27992 27994
all 27995
spec 74 10082 3218
spec 27996 51 27997
spec 27991 7821 27998
subst 27918 27922 27919 27988 27999
subst 27918 27919 27875 27920 28000
refl 27915
law 28002
subst 27917 27909 27875 28001 28003
+ 1 27912
= 27913 28005
= 27911 1
* 51 7821
+ 5322 28008
* 51 1652
+ 5322 28010
= 28011 1
+ 51 28008
+ 51 28010
= 28014 226
spec 56 7821 3218
refl 28013
law 28017
subst 28015 28008 7821 28016 28018
+ 1 28010
= 28011 28020
refl 28009
law 28022
subst 28021 5322 51 5333 28023
subst 28012 28013 27869 28019 28024
spec 5340 7821 5346
subst 28007 28009 27869 28025 28026
refl 27910
law 28028
subst 28006 27908 27869 28027 28029
subst 27914 27915 27876 28004 28030
* 27871 1
+ 55 10084
= 28032 28033
spec 3605 10082 3606
spec 28034 27869 28035
subst 27874 27910 27876 28031 28036
subst 27874 27876 27863 27907 28037
* 27868 412
* 27871 27852
= 28040 28032
= 27852 1
+ 7821 51
+ 1 1652
= 27888 28044
spec 15 7821 3218
spec 28045 51 28046
s 7821
+ 1652 51
= 1 28049
= 28049 1
+ 7821 0
s 28052
+ 1652 0
s 28054
= 28055 203
add0 7821
law 28057
refl 28053
law 28059
subst 28056 28052 7821 28058 28060
addS 7821 0
law 28062
subst 28051 28053 28048 28061 28063
refl 28043
law 28065
subst 28050 28043 28048 28064 28066
= 27852 203
refl 412
law 28069
subst 28068 70 7821 8836 28070
subst 28042 28048 28043 28067 28071
subst 28042 28043 27869 28047 28072
refl 28039
law 28074
subst 28041 412 27869 28073 28075
* 1 27852
= 27865 28077
= 27864 1
+ 10082 51
spec 15242 51 15243
s 10082
+ 2617 51
= 1 28083
= 28083 1
+ 10082 0
s 28086
+ 2617 0
s 28088
= 28089 203
add0 10082
law 28091
refl 28087
law 28093
subst 28090 28086 10082 28092 28094
addS 10082 0
law 28096
subst 28085 28087 28082 28095 28097
refl 28080
law 28099
subst 28084 28080 28082 28098 28100
= 27864 203
refl 417
law 28103
subst 28102 69 10082 10094 28104
subst 28079 28082 28080 28101 28105
subst 28079 28080 27868 28081 28106
refl 418
law 28108
subst 28078 417 27868 28107 28109
subst 27867 28039 27870 28076 28110
subst 27867 27870 27863 28038 28111
subst 27866 418 27863 28112 28109
+ 27862 51
+ 1652 2617
+ 27877 28115
+ 28116 51
= 28117 1
+ 51 27861
+ 27860 28119
+ 27877 226
+ 51 27886
= 28121 28122
* 17 26655
+ 28124 8
+ 28124 1
+ 5 28126
= 28125 28127
all 28128
spec 34 27860 3218
spec 28129 51 28130
spec 28123 27861 28131
+ 27861 51
+ 27860 28133
+ 28115 51
+ 27877 28135
= 28136 27886
= 28135 1
+ 7821 27868
+ 1652 226
= 28140 27903
spec 27895 51 27896
spec 28141 10082 28142
+ 7821 28080
+ 1652 28083
= 28145 27888
refl 28144
law 28147
subst 28146 28080 27868 28081 28148
+ 28115 1
+ 1652 15240
= 28150 28151
+ 2615 5
+ 28153 1
= 28154 27891
all 28155
spec 23 7821 3218
spec 28156 10082 28157
spec 28152 51 28158
subst 28138 28144 28139 28149 28159
subst 28138 28139 28119 28143 28160
refl 28134
law 28162
subst 28137 28133 28119 28161 28163
+ 28116 1
+ 27877 28150
= 28165 28166
+ 28124 5
+ 28168 1
= 28169 28125
all 28170
spec 23 27860 3218
spec 28171 27861 28172
spec 28167 51 28173
subst 28118 28134 28120 28164 28174
subst 28118 28120 27863 28132 28175
s 27862
= 1 28117
+ 27862 0
s 28179
+ 28116 0
s 28181
= 28182 203
add0 27862
law 28184
refl 28180
law 28186
subst 28183 28179 27862 28185 28187
addS 27862 0
law 28189
subst 28118 28180 28177 28188 28190
refl 28114
law 28192
subst 28178 28114 28177 28191 28193
= 27856 203
= 27855 1
* 1 10082
+ 28197 5
+ 1 28198
* 17 28199
* 5 2617
+ 28201 17
+ 5 28202
* 122 28203
= 28204 1
* 17 28198
+ 70 28206
* 122 28202
+ 158 28208
= 28209 1
+ 7821 28206
+ 1652 28208
= 28212 27888
= 28208 1
* 17 28197
+ 28215 69
* 122 28201
+ 28217 358
= 28218 1
+ 27860 69
+ 27877 358
= 28221 27886
refl 28220
law 28223
subst 28222 69 10082 10094 28224
= 28218 15348
= 28217 1
* 17 10082
* 1 28228
* 5 27285
= 28230 59
= 27285 1
* 10082 17
spec 10086 17 10089
* 69 17
= 27291 1590
refl 28235
law 28237
subst 28236 69 10082 10094 28238
= 1 27291
spec 10101 17 10102
subst 28240 28235 28228 28241 28238
subst 28232 28235 28233 28239 28242
subst 28232 28233 27859 28234 28243
refl 28229
law 28245
subst 28231 28228 27859 28244 28246
* 7821 10082
spec 10009 10082 10010
* 70 10082
* 158 2617
= 28251 26633
refl 28250
law 28253
subst 28252 70 7821 8836 28254
= 1 28251
spec 10021 10082 10027
subst 28256 28250 28215 28257 28254
subst 28227 28250 28248 28255 28258
subst 28227 28248 28229 28249 28259
subst 28227 28229 27860 28247 28260
refl 28216
law 28262
subst 28226 28215 27860 28261 28263
subst 28219 28220 27875 28225 28264
+ 28201 1
* 122 28266
+ 28217 248
= 28267 28268
spec 10042 28197 10043
spec 28269 5 28270
subst 28214 28216 27875 28265 28271
refl 28211
law 28273
subst 28213 28206 27875 28272 28274
+ 1 28208
= 28209 28276
refl 28207
law 28278
subst 28277 70 7821 8836 28279
subst 28210 28211 27881 28275 28280
spec 10042 1 10043
spec 26105 28198 28282
subst 28205 28207 27881 28281 28283
subst 28205 27881 27862 27898 28284
= 27855 248
= 27854 1
+ 28198 1
+ 28202 5
= 28289 1
+ 28197 13
+ 28201 8
+ 5 28266
= 28292 28293
* 17 9893
+ 28295 8
+ 28295 1
+ 5 28297
= 28296 28298
all 28299
spec 34 28197 3218
spec 28300 1 28301
spec 28294 5 28302
+ 28197 8
+ 28201 18
= 28305 28266
refl 28304
law 28307
subst 28306 8 13 11995 28308
+ 28202 1
+ 28201 25
= 28310 28311
+ 28295 5
+ 28313 1
= 28314 28296
all 28315
spec 23 28197 3218
spec 28316 5 28317
spec 28312 1 28318
subst 28290 28304 28291 28309 28319
subst 28290 28291 28199 28303 28320
= 27854 13
= 27853 1
* 5 27869
* 17 27872
= 28325 1
+ 5 28197
spec 3343 28197 3344
* 5 7821
+ 2686 28329
* 17 1652
+ 13152 28331
= 28332 1
+ 5 28329
+ 17 28331
= 28335 25
= 28331 1
* 64 17
spec 26925 17 26926
* 59 17
* 69 122
= 28341 1590
refl 28340
law 28343
subst 28342 59 64 27944 28344
= 1 28341
spec 84 17 27949
subst 28346 28340 28329 28347 28344
subst 28337 28340 28338 28345 28348
subst 28337 28338 28197 28339 28349
refl 28334
law 28351
subst 28336 28329 28197 28350 28352
+ 1 28331
= 28332 28354
refl 28330
law 28356
subst 28355 2686 5 13188 28357
subst 28333 28334 28327 28353 28358
spec 26121 7821 26122
subst 28326 28330 28327 28359 28360
subst 28326 28327 28198 28328 28361
= 27853 70
refl 413
law 28364
subst 28363 412 27869 28073 28365
subst 28323 28324 28198 28362 28366
refl 414
law 28368
subst 28322 413 28198 28367 28369
subst 28287 28288 28199 28321 28370
refl 415
law 28372
subst 28286 414 28199 28371 28373
subst 28196 28200 27862 28285 28374
refl 416
law 28376
subst 28195 415 27862 28375 28377
subst 27857 28177 28114 28194 28378
subst 27857 28114 27863 28176 28379
subst 27857 27863 418 28113 28380
gen 28381
gen 28382
gen 28383
mp 422 27851 28384
intro 28385
* 20401 5
* 23205 1
s 28388
= 28387 28389
imp 28390 89
all 28391
imp 28392 89
imp 28393 89
all 28394
imp 28395 89
= 58 374
imp 28397 89
all 28398
spec 24273 203 3218
spec 230 1 3218
mp 230 28400 28401
= 123 137
imp 28403 89
all 28404
imp 28405 89
imp 645 196
imp 15304 28407
spec 20501 17 20502
spec 28408 122 28409
+ 203 5
= 28411 17
spec 431 5 3218
+ 6 17
= 28414 1
+ 51 13
+ 178 5
= 1 28417
= 28417 1
+ 1759 5
= 28420 1
+ 51 18
= 28422 226
refl 4726
law 28424
subst 28423 8 13 11995 28425
+ 1759 1
= 28427 7772
spec 4728 5 4729
spec 28428 1 28429
subst 28421 4726 28416 28426 28430
= 28417 13
refl 7
law 28433
subst 28432 6 2080 15372 28434
subst 28419 4725 28416 28431 28435
subst 28418 7 28416 28436 28434
+ 226 5
spec 4727 5 8624
= 28414 42
refl 28411
law 28441
subst 28440 203 226 8664 28442
subst 28415 28438 28416 28439 28443
subst 28415 28416 7 28437 28444
subst 28415 7 17 3218 28445
mp 28412 28413 28446
intro 28447
mp 433 28410 28448
mp 28406 28449 3218
mp 1261 28402 28450
* 21826 5
s 27774
= 28452 28453
imp 28454 89
all 28455
imp 28456 89
imp 28457 89
all 28458
imp 28459 89
* 20401 1
* 20400 20400
* 20400 28462
s 28463
= 28461 28464
imp 28465 89
all 28466
= 226 20400
imp 28468 89
all 28469
imp 28470 89
spec 356 390 3218
= 226 578
imp 28473 89
all 28474
imp 28475 89
imp 239 28476
imp 2282 28477
spec 246 178 3218
spec 28478 374 28479
mp 21003 28480 25674
mp 1774 28481 3218
mp 28471 28472 28482
* 573 700
s 28484
* 28485 5
s 27759
= 28486 28487
imp 28488 89
all 28489
imp 28490 89
imp 28491 89
all 28492
imp 28493 89
* 571 17
* 571 21825
* 28495 28496
+ 28497 5
* 21826 28498
= 28499 28453
imp 28500 89
all 28501
imp 28502 89
* 293 20400
* 2705 28504
+ 28505 1
spec 28492 28506 3218
* 20401 28506
* 23205 28505
s 28509
= 28508 28510
spec 28501 28505 3218
= 28499 1
* 20401 28505
+ 28514 28461
* 21826 28497
+ 28516 28452
= 28517 1
+ 28514 28464
* 21825 21825
* 21825 28520
s 28521
+ 28516 28522
= 28523 1
* 523 28505
s 28525
+ 28514 28526
* 20453 28497
s 28528
+ 28516 28529
= 28530 1
+ 20401 523
* 28532 28505
s 28533
+ 21826 20453
* 28535 28497
s 28536
* 1 28497
s 28538
= 28537 28539
= 1 23234
= 23234 1
+ 293 178
* 28543 522
s 28544
+ 571 293
* 28546 529
s 28547
= 28548 1
+ 20400 523
s 28550
= 1 28535
+ 21826 1
+ 21825 1
s 28554
= 28553 28555
spec 11 20400 3218
spec 28556 523 28557
refl 28532
law 28559
subst 28552 28532 28551 28558 28560
= 28548 203
* 28546 1
+ 581 298
= 28563 28564
+ 573 5
* 28566 1
+ 7152 59
= 28567 28568
all 28569
spec 80 293 3218
spec 28570 178 28571
spec 28565 522 28572
refl 28545
law 28574
subst 28562 28544 28550 28573 28575
subst 28549 28551 28532 28561 28576
s 6683
= 23234 28578
+ 293 17
s 28580
= 1 28546
addS 293 17
law 28583
refl 28543
law 28585
subst 28582 28543 28581 28584 28586
= 573 203
+ 571 122
= 1 28589
refl 28580
law 28591
subst 28590 28580 137 3218 28592
subst 28588 137 28580 28593 12636
subst 12618 28581 28543 28587 28594
refl 23205
law 28596
subst 28579 571 28543 28595 28597
subst 28542 28545 28532 28577 28598
subst 28541 23205 28532 28599 28597
refl 28534
law 28601
subst 28540 28532 23205 28600 28602
+ 28514 28525
s 28604
+ 28516 28528
s 28606
= 28607 203
= 1 28536
* 28535 1
* 21826 1
* 20453 1
+ 28611 28612
= 28610 28613
+ 28485 5
* 28615 1
* 28485 1
+ 28617 59
= 28616 28618
all 28619
spec 80 20401 3218
spec 28620 523 28621
spec 28614 28505 28622
refl 28533
law 28624
subst 28609 28533 28604 28623 28625
refl 28605
law 28627
subst 28608 28604 28533 28626 28628
addS 28514 28525
law 28630
subst 28531 28605 28534 28629 28631
subst 28531 28534 28510 28603 28632
+ 28516 203
= 28523 28634
= 1 28528
= 28528 1
* 178 2705
* 522 28504
* 28638 28639
* 529 28496
* 1 28641
= 28642 28521
* 293 28495
= 1 28644
= 28644 1
* 293 21066
* 293 17
* 571 28648
= 28649 581
refl 28647
law 28651
subst 28650 21066 522 3218 28652
+ 28201 1652
+ 10082 28654
+ 5 28655
= 1 28649
= 28649 1
+ 5 10082
* 2374 28659
* 2039 26636
= 28661 1
+ 28659 28654
+ 26636 1
+ 17 15240
= 28664 28665
spec 7791 10082 7792
spec 28666 28654 28667
* 51 28659
* 122 28659
+ 28669 28670
* 51 26636
* 137 26636
+ 28672 28673
= 28674 1
+ 28659 28670
+ 26636 28673
= 28677 28664
= 28673 1
+ 1652 28201
+ 1 2615
= 27892 28681
spec 15 1652 3218
spec 28682 28201 28683
* 122 10082
+ 158 28685
* 137 2617
+ 156 28687
= 28688 1
+ 1652 28685
+ 2615 28687
= 28691 27892
= 28687 1
* 5 358
* 17 1230
= 28695 70
refl 28694
law 28697
subst 28696 358 2617 10229 28698
* 1652 17
* 2615 1
* 17 2407
= 28701 28702
spec 10087 122 10088
spec 28703 17 28704
* 158 17
* 156 122
= 28707 1590
refl 28706
law 28709
subst 28708 158 1652 27320 28710
= 1 28707
* 156 1
* 137 70
= 28713 28714
spec 4307 5 4308
spec 28715 17 28716
subst 28712 28706 28685 28717 28710
subst 28693 28706 28700 28711 28718
subst 28693 28700 28694 28705 28719
subst 28693 28694 28201 28699 28720
refl 28690
law 28722
subst 28692 28685 28201 28721 28723
+ 1 28687
= 28688 28725
refl 28686
law 28727
subst 28726 158 1652 27320 28728
subst 28689 28690 28680 28724 28729
* 137 25
+ 156 2407
= 28731 28732
spec 13692 5 13693
spec 28733 10082 28734
subst 28679 28686 28680 28730 28735
subst 28679 28680 28654 28684 28736
refl 28676
law 28738
subst 28678 28670 28654 28737 28739
+ 1 28673
= 28674 28741
= 28672 1
* 51 10082
+ 727 28744
+ 7803 27365
= 28746 1
+ 5 28744
+ 17 27365
= 28749 25
spec 56 10082 3218
refl 28748
law 28752
subst 28750 28744 10082 28751 28753
+ 1 27365
= 28746 28755
refl 28745
law 28757
subst 28756 727 5 7809 28758
subst 28747 28748 28659 28754 28759
spec 27385 10082 27386
subst 28743 28745 28659 28760 28761
refl 28671
law 28763
subst 28742 28669 28659 28762 28764
subst 28675 28676 28663 28740 28765
spec 3900 28659 3901
subst 28662 28671 28663 28766 28767
subst 28662 28663 28656 28668 28768
* 2374 21066
* 2039 28648
= 28771 3898
= 28648 1
* 1759 5
* 2374 17
= 28775 1
+ 727 69
+ 7803 358
= 28778 1
+ 5 69
+ 17 358
= 28781 25
refl 28780
law 28783
subst 28782 69 10082 10094 28784
= 28778 15348
refl 28777
law 28787
subst 28786 727 5 7809 28788
subst 28779 28780 28659 28785 28789
= 27459 27462
spec 3605 17 3606
spec 28791 5 28792
subst 28776 28777 28659 28790 28793
= 28648 7821
refl 21066
law 28796
subst 28795 178 1759 10700 28797
subst 28773 28774 28659 28794 28798
refl 28770
law 28800
subst 28772 21066 28659 28799 28801
* 1 28648
= 28649 28803
subst 28804 293 2374 3929 28652
subst 28658 28770 28660 28802 28805
subst 28658 28660 28656 28769 28806
subst 28657 28647 28656 28807 28652
+ 5 1652
* 1759 28809
+ 17 2615
* 2374 28811
= 28812 1
+ 10082 28201
+ 28809 28814
+ 2617 28295
+ 28811 28816
= 28817 1
+ 1652 28814
+ 5 28819
+ 2615 28816
+ 17 28821
= 28822 25
= 28821 1
+ 10082 28680
+ 2615 28295
+ 2617 28826
= 28827 15240
refl 28825
law 28829
subst 28828 28680 28654 28684 28830
+ 2615 15240
+ 2617 27892
= 28832 28833
+ 976 8
+ 5 10133
= 28835 28836
all 28837
spec 34 1652 3218
spec 28838 10082 28839
spec 28834 28201 28840
subst 28824 28825 28655 28831 28841
refl 28820
law 28843
subst 28823 28819 28655 28842 28844
+ 28811 1
+ 17 27892
= 28846 28847
spec 7791 1652 7792
spec 28848 28814 28849
subst 28818 28820 28656 28845 28850
* 51 28809
* 17 28809
+ 28852 28853
* 51 28811
* 122 28811
+ 28855 28856
= 28857 1
+ 28809 28853
+ 28811 28856
= 28860 28846
= 28856 1
+ 69 28331
* 122 2615
+ 358 28864
= 28865 1
+ 10082 28331
+ 2617 28864
= 28868 15240
= 28864 1
* 10082 122
spec 10086 122 10089
* 358 137
= 28873 10226
refl 28341
law 28875
subst 28874 69 10082 10094 28876
= 1 28873
spec 10101 122 10102
subst 28878 28341 28331 28879 28876
subst 28870 28341 28871 28877 28880
subst 28870 28871 28201 28872 28881
refl 28867
law 28883
subst 28869 28331 28201 28882 28884
+ 1 28864
= 28865 28886
refl 28863
law 28888
subst 28887 69 10082 10094 28889
subst 28866 28867 28814 28885 28890
* 122 25
+ 358 248
= 28892 28893
spec 10042 5 10043
spec 28894 1652 28895
subst 28862 28863 28814 28891 28896
refl 28859
law 28898
subst 28861 28853 28814 28897 28899
+ 1 28856
= 28857 28901
= 28855 1
+ 727 28010
* 51 2615
+ 7803 28905
= 28906 1
+ 5 28010
+ 17 28905
= 28909 25
spec 56 1652 3218
refl 28908
law 28912
subst 28910 28010 1652 28911 28913
+ 1 28905
= 28906 28915
refl 28904
law 28917
subst 28916 727 5 7809 28918
subst 28907 28908 28809 28914 28919
spec 27385 1652 27386
subst 28903 28904 28809 28920 28921
refl 28854
law 28923
subst 28902 28852 28809 28922 28924
subst 28858 28859 28815 28900 28925
spec 28791 28809 28792
subst 28813 28854 28815 28926 28927
subst 28813 28815 28656 28851 28928
* 1759 2705
* 2374 28495
= 28931 27459
= 28495 1
* 2374 5
* 2039 17
= 28935 1
+ 727 158
+ 7803 156
= 28938 1
+ 5 158
+ 17 156
= 28941 25
refl 28940
law 28943
subst 28942 158 1652 27320 28944
+ 1 156
= 28938 28946
refl 28937
law 28948
subst 28947 727 5 7809 28949
subst 28939 28940 28809 28945 28950
spec 3900 5 3901
subst 28936 28937 28809 28951 28952
= 28495 7821
refl 2705
law 28955
subst 28954 293 2374 3929 28956
subst 28933 28934 28809 28953 28957
refl 28930
law 28959
subst 28932 2705 28809 28958 28960
* 1 28495
= 28644 28962
refl 28638
law 28964
subst 28963 178 1759 10700 28965
subst 28646 28930 28810 28961 28966
subst 28646 28810 28656 28929 28967
subst 28646 28656 28647 28808 28968
subst 28646 28647 20400 28653 28969
subst 28645 28638 20400 28970 28965
* 21825 1
= 28972 28521
= 1 28641
= 28641 1
* 522 293
* 28976 20400
* 529 571
* 28978 21825
* 1 21825
= 28979 28980
spec 6684 293 6685
refl 28977
law 28983
subst 28981 28976 20400 28982 28984
= 1 28979
* 28978 1
* 529 581
= 28987 28988
spec 6698 293 6699
spec 28989 20400 28990
subst 28986 28977 28639 28991 28984
subst 28975 28977 28462 28985 28992
refl 28639
law 28994
subst 28974 28639 28462 28993 28995
refl 28463
law 28997
subst 28973 28462 28639 28996 28998
subst 28643 20400 28638 28971 28999
* 28495 1
* 20453 29001
* 28644 2668
= 29002 29003
* 23189 59
* 578 6039
= 29005 29006
all 29007
* 13414 59
* 788 70
= 29009 29010
all 29011
all 29012
spec 364 178 3218
spec 29013 522 29014
spec 29008 2705 29015
spec 29004 28504 29016
subst 28637 28640 28463 29000 29017
refl 28525
law 29019
subst 28636 28525 28463 29018 29020
refl 28519
law 29022
subst 28635 28463 28525 29021 29023
subst 28524 28527 28510 28633 29024
+ 28516 1
= 28517 29026
refl 28515
law 29028
subst 29027 28461 28464 3218 29029
subst 28518 28519 28510 29025 29030
+ 28497 1
* 21826 29032
+ 28516 28611
= 29033 29034
* 28485 8
+ 28486 28617
= 29036 29037
all 29038
spec 74 20401 3218
spec 29039 28505 29040
spec 29035 1 29041
subst 28513 28515 28510 29031 29042
mp 28511 28512 29043
intro 29044
mp 28503 28507 29045
intro 29046
mp 28494 3218 29047
intro 29048
gen 29049
mp 28467 28483 29050
intro 29051
dne 29052
mp 28460 3218 29053
intro 29054
gen 29055
mp 28399 28451 29056
intro 29057
dne 29058
mp 28396 3218 29059
intro 29060
gen 29061
mp 388 3218 29062
intro 29063
dne 29064
intro 29065
intro 29066
intro 29067
intro 29068
gen 29069
gen 29070
gen 29071
gen 29072
mp 411 28386 29073
intro 29074
* 1230 69
= 29076 1
* 122 83
* 122 69
* 137 29079
= 29080 1
* 122 26924
* 156 158
= 1 29083
spec 28715 70 28716
refl 360
law 29086
subst 29084 360 29082 29085 29087
= 29080 2407
= 29079 1
* 17 158
= 1 29091
= 29091 1
= 29091 70
refl 26924
law 29095
subst 29094 70 7821 8836 29096
subst 29093 28329 28197 28350 29097
subst 29092 26924 28197 29098 29096
* 17 64
= 28685 1
* 1 69
= 28694 59
refl 29102
law 29104
subst 29103 69 10082 10094 29105
* 7821 5
spec 10009 5 10010
* 70 5
= 28706 7821
refl 29109
law 29111
subst 29110 70 7821 8836 29112
= 1 28706
spec 10021 5 10027
subst 29114 29109 29100 29115 29112
subst 29101 29109 29107 29113 29116
subst 29101 29107 29102 29108 29117
subst 29101 29102 28197 29106 29118
= 29079 248
refl 83
law 29121
subst 29120 59 64 27944 29122
subst 29090 29100 28197 29119 29123
subst 29090 28197 26924 29099 29124
refl 29078
law 29126
subst 29089 83 26924 29125 29127
subst 29081 29082 360 29088 29128
spec 27300 59 27301
subst 29077 29078 360 29129 29130
gen 29131
gen 29132
gen 29133
gen 29134
mp 365 29075 29135
intro 29136
* 17 27858
s 29138
= 16068 29139
imp 29140 89
all 29141
imp 29142 89
s 59
* 6 29144
= 29145 351
spec 29141 29144 3218
s 64
* 203 29148
* 1 3856
s 29150
= 29149 29151
* 6 5
s 29153
* 8550 29154
= 29155 1
+ 3856 29150
+ 3856 29157
+ 3856 29158
+ 1 29159
+ 1 29160
+ 1 29161
+ 51 29162
+ 51 29163
* 203 8545
s 29165
* 6 8549
s 29167
= 1 29168
= 29168 1
+ 29163 51
+ 349 350
+ 349 29172
+ 349 29173
+ 5 29174
+ 5 29175
+ 5 29176
+ 51 29177
+ 29178 51
= 29179 1
+ 29162 51
+ 51 29181
+ 29177 51
+ 51 29183
= 29184 226
= 29183 1
+ 51 29161
+ 1 29187
spec 27415 29161 27417
+ 29161 51
+ 1 29190
+ 29176 51
+ 5 29192
= 29193 8
= 29192 1
+ 51 29160
+ 1 29196
spec 27415 29160 27417
+ 29160 51
+ 1 29199
+ 29175 51
+ 5 29201
= 29202 8
= 29201 1
+ 51 29159
+ 1 29205
spec 27415 29159 27417
+ 29159 51
+ 1 29208
+ 29174 51
+ 5 29210
= 29211 8
= 29210 1
+ 51 29158
+ 3856 29214
+ 349 226
+ 349 1
+ 51 29217
= 29216 29218
+ 27858 8
+ 27858 1
+ 5 29221
= 29220 29222
all 29223
spec 34 3856 3218
spec 29224 51 29225
spec 29219 29158 29226
+ 29158 51
+ 3856 29228
+ 29173 51
+ 349 29230
= 29231 29217
= 29230 1
+ 51 29157
+ 3856 29234
spec 29219 29157 29226
+ 29157 51
+ 3856 29237
+ 29172 51
+ 349 29239
= 29240 29217
= 29239 1
+ 51 29150
+ 3856 29243
spec 29219 29150 29226
+ 29150 51
+ 3856 29246
+ 350 51
+ 349 29248
= 29249 29217
+ 350 1
+ 1 350
= 29251 29252
spec 15 29150 3218
spec 29253 51 29254
refl 29247
law 29256
subst 29250 29246 29243 29255 29257
+ 29172 1
+ 349 29251
= 29259 29260
+ 27858 5
+ 29262 1
= 29263 29220
all 29264
spec 23 3856 3218
spec 29265 29150 29266
spec 29261 51 29267
subst 29242 29247 29244 29258 29268
subst 29242 29244 29234 29245 29269
refl 29238
law 29271
subst 29241 29237 29234 29270 29272
+ 29173 1
+ 349 29259
= 29274 29275
spec 29265 29157 29266
spec 29276 51 29277
subst 29233 29238 29235 29273 29278
subst 29233 29235 29214 29236 29279
refl 29229
law 29281
subst 29232 29228 29214 29280 29282
+ 29174 1
+ 349 29274
= 29284 29285
spec 29265 29158 29266
spec 29286 51 29287
subst 29213 29229 29215 29283 29288
subst 29213 29215 29205 29227 29289
refl 29209
law 29291
subst 29212 29208 29205 29290 29292
+ 29175 1
+ 5 29284
= 29294 29295
spec 22 29159 26041
spec 29296 51 29297
subst 29204 29209 29206 29293 29298
subst 29204 29206 29196 29207 29299
refl 29200
law 29301
subst 29203 29199 29196 29300 29302
+ 29176 1
+ 5 29294
= 29304 29305
spec 22 29160 26041
spec 29306 51 29307
subst 29195 29200 29197 29303 29308
subst 29195 29197 29187 29198 29309
refl 29191
law 29311
subst 29194 29190 29187 29310 29312
+ 29177 1
+ 5 29304
= 29314 29315
spec 22 29161 26041
spec 29316 51 29317
subst 29186 29191 29188 29313 29318
subst 29186 29188 29163 29189 29319
refl 29182
law 29321
subst 29185 29181 29163 29320 29322
+ 29178 1
+ 51 29314
= 29324 29325
spec 4728 29162 4729
spec 29326 51 29327
subst 29180 29182 29164 29323 29328
s 29163
= 1 29179
+ 29163 0
s 29332
+ 29178 0
s 29334
= 29335 203
add0 29163
law 29337
refl 29333
law 29339
subst 29336 29332 29163 29338 29340
addS 29163 0
law 29342
subst 29180 29333 29330 29341 29343
refl 29171
law 29345
subst 29331 29171 29330 29344 29346
= 29168 203
= 29167 1
* 226 8567
* 2080 8682
= 29351 1
+ 1 29158
+ 8567 29353
+ 5 29173
+ 8682 29355
= 29356 1
+ 8566 29353
+ 51 29358
+ 8681 29355
+ 51 29360
= 29361 226
= 29360 1
+ 8565 29353
+ 1 29364
+ 8680 29355
+ 5 29366
= 29367 8
= 29366 1
+ 3856 29353
+ 1 29370
+ 349 29355
+ 5 29372
= 29373 8
+ 349 8
+ 5 29217
= 29375 29376
spec 29224 1 29225
spec 29377 29158 29378
refl 29371
law 29380
subst 29374 29370 29160 29379 29381
+ 8680 1
= 29383 29376
spec 22 3856 26041
spec 29384 29353 29385
subst 29369 29371 29161 29382 29386
refl 29365
law 29388
subst 29368 29364 29161 29387 29389
+ 8681 1
+ 5 29383
= 29391 29392
spec 22 8565 26041
spec 29393 29353 29394
subst 29363 29365 29162 29390 29395
refl 29359
law 29397
subst 29362 29358 29162 29396 29398
+ 51 29391
= 8684 29400
spec 4728 8566 4729
spec 29401 29353 29402
subst 29357 29359 29163 29399 29403
* 51 8567
* 1 8567
+ 29405 29406
* 51 8682
* 5 8682
+ 29408 29409
= 29410 1
+ 8567 29406
+ 8682 29409
= 29413 8684
= 29409 1
* 1 8566
+ 52 29416
* 5 8681
+ 2686 29418
= 29419 1
+ 1 29416
+ 5 29418
= 29422 8
= 29418 1
* 1 8565
+ 3856 29425
* 5 8680
+ 349 29427
= 29428 29217
* 5 8
+ 349 59
= 29430 29431
spec 73 1 8727
spec 29432 3856 29433
refl 29426
law 29435
subst 29429 29425 29157 29434 29436
spec 29432 8565 29433
subst 29424 29426 29158 29437 29438
refl 29421
law 29440
subst 29423 29416 29158 29439 29441
+ 1 29418
= 29419 29443
refl 29417
law 29445
subst 29444 52 1 8720 29446
subst 29420 29421 29353 29442 29447
spec 8726 8566 8728
subst 29415 29417 29353 29448 29449
refl 29412
law 29451
subst 29414 29406 29353 29450 29452
+ 1 29409
= 29410 29454
= 29408 1
* 51 8566
+ 5322 29457
* 51 8681
+ 5322 29459
= 29460 1
+ 51 29457
+ 51 29459
= 29463 226
= 29459 1
* 51 8565
+ 55 29466
* 51 8680
+ 727 29468
= 29469 1
+ 1 29466
+ 5 29468
= 29472 8
= 29468 1
* 51 3856
+ 55 29475
* 51 349
+ 727 29477
= 29478 1
+ 1 29475
+ 5 29477
= 29481 8
spec 56 3856 3218
refl 29480
law 29484
subst 29482 29475 3856 29483 29485
+ 1 29477
= 29478 29487
refl 29476
law 29489
subst 29488 55 1 8589 29490
subst 29479 29480 8565 29486 29491
spec 5344 1 5345
spec 5343 3856 29493
subst 29474 29476 8565 29492 29494
refl 29471
law 29496
subst 29473 29466 8565 29495 29497
+ 1 29468
= 29469 29499
refl 29467
law 29501
subst 29500 55 1 8589 29502
subst 29470 29471 8566 29498 29503
spec 5343 8565 29493
subst 29465 29467 8566 29504 29505
refl 29462
law 29507
subst 29464 29457 8566 29506 29508
+ 1 29459
= 29460 29510
refl 29458
law 29512
subst 29511 5322 51 5333 29513
subst 29461 29462 8567 29509 29514
spec 5340 8566 5346
subst 29456 29458 8567 29515 29516
refl 29407
law 29518
subst 29455 29405 8567 29517 29519
subst 29411 29412 29354 29453 29520
spec 3604 8567 8593
subst 29352 29407 29354 29521 29522
subst 29352 29354 29163 29404 29523
* 226 8545
* 2080 8549
= 29526 3602
refl 29525
law 29528
subst 29527 8545 8567 8772 29529
* 1 8549
= 29167 29531
refl 29165
law 29533
subst 29532 203 226 8664 29534
subst 29349 29525 29350 29530 29535
subst 29349 29350 29163 29524 29536
refl 29166
law 29538
subst 29348 29165 29163 29537 29539
subst 29170 29330 29171 29347 29540
subst 29170 29171 29164 29329 29541
subst 29169 29166 29164 29542 29539
+ 51 8565
* 8571 29544
+ 51 8680
* 8573 29546
= 29547 1
+ 1 29353
+ 51 29549
+ 29544 29550
+ 5 29355
+ 51 29552
+ 29546 29553
= 29554 1
+ 8565 29550
+ 51 29556
+ 8680 29553
+ 51 29558
= 29559 226
= 29558 1
+ 3856 29550
+ 1 29562
+ 349 29553
+ 5 29564
= 29565 8
= 29564 1
+ 3856 29549
+ 51 29568
+ 349 29552
+ 51 29570
= 29571 226
= 29570 1
spec 29377 29353 29378
subst 29573 29371 29161 29382 29574
refl 29569
law 29576
subst 29572 29568 29161 29575 29577
spec 29219 29549 29226
subst 29567 29569 29187 29578 29579
refl 29563
law 29581
subst 29566 29562 29187 29580 29582
spec 29384 29550 29385
subst 29561 29563 29188 29583 29584
subst 29561 29188 29163 29189 29585
refl 29557
law 29587
subst 29560 29556 29163 29586 29588
+ 29546 1
+ 51 29383
= 29590 29591
spec 4728 8565 4729
spec 29592 29550 29593
subst 29555 29557 29164 29589 29594
* 51 29544
* 226 29544
+ 29596 29597
* 51 29546
* 2080 29546
+ 29599 29600
= 29601 1
+ 29544 29597
+ 29546 29600
= 29604 29590
= 29600 1
+ 1 29157
+ 29544 29607
+ 5 29172
+ 29546 29609
= 29610 1
+ 8565 29607
+ 51 29612
+ 8680 29609
+ 51 29614
= 29615 226
= 29614 1
+ 3856 29607
+ 1 29618
+ 349 29609
+ 5 29620
= 29621 8
spec 29377 29157 29378
refl 29619
law 29624
subst 29622 29618 29353 29623 29625
spec 29384 29607 29385
subst 29617 29619 29549 29626 29627
refl 29613
law 29629
subst 29616 29612 29549 29628 29630
spec 29592 29607 29593
subst 29611 29613 29550 29631 29632
* 1 29544
+ 29596 29634
* 5 29546
+ 29599 29636
= 29637 1
+ 29544 29634
+ 29546 29636
= 29640 29590
= 29636 1
+ 52 29425
+ 2686 29427
= 29644 1
+ 1 29425
+ 5 29427
= 29647 8
refl 29646
law 29649
subst 29648 29425 29157 29434 29650
+ 1 29427
= 29644 29652
refl 29643
law 29654
subst 29653 52 1 8720 29655
subst 29645 29646 29607 29651 29656
spec 8726 8565 8728
subst 29642 29643 29607 29657 29658
refl 29639
law 29660
subst 29641 29634 29607 29659 29661
+ 1 29636
= 29637 29663
= 29599 1
+ 5322 29466
+ 5322 29468
= 29667 1
+ 51 29466
+ 51 29468
= 29670 226
refl 29669
law 29672
subst 29671 29466 8565 29495 29673
= 29667 29499
refl 29666
law 29676
subst 29675 5322 51 5333 29677
subst 29668 29669 29544 29674 29678
spec 5340 8565 5346
subst 29665 29666 29544 29679 29680
refl 29635
law 29682
subst 29664 29596 29544 29681 29683
subst 29638 29639 29608 29662 29684
spec 3604 29544 8593
subst 29606 29635 29608 29685 29686
subst 29606 29608 29550 29633 29687
refl 29603
law 29689
subst 29605 29597 29550 29688 29690
+ 1 29600
= 29601 29692
refl 29598
law 29694
subst 29693 29596 29544 29681 29695
subst 29602 29603 29551 29691 29696
spec 8607 29544 8608
subst 29548 29598 29551 29697 29698
subst 29548 29551 29164 29595 29699
* 203 1
s 29701
* 8571 29702
* 8573 29154
= 29704 8605
= 29154 1
+ 8565 51
+ 8680 51
= 29708 1
+ 51 3856
+ 1 29710
spec 27415 3856 27417
+ 3856 51
+ 1 29713
+ 349 51
+ 5 29715
= 29716 8
= 29217 8587
spec 15 3856 3218
spec 29718 51 29719
refl 29714
law 29721
subst 29717 29713 29710 29720 29722
spec 29384 51 29385
subst 29709 29714 29711 29723 29724
subst 29709 29711 29544 29712 29725
s 8565
= 1 29708
+ 8565 0
s 29729
+ 8680 0
s 29731
= 29732 203
add0 8565
law 29734
refl 29730
law 29736
subst 29733 29729 8565 29735 29737
addS 8565 0
law 29739
subst 29709 29730 29727 29738 29740
refl 29707
law 29742
subst 29728 29707 29727 29741 29743
= 29154 203
= 29153 1
= 29153 64
refl 29701
law 29748
subst 29747 203 226 8664 29749
subst 29746 8576 8565 8595 29750
refl 29702
law 29752
subst 29745 29701 8565 29751 29753
subst 29706 29727 29707 29744 29754
subst 29706 29707 29544 29726 29755
refl 29703
law 29757
subst 29705 29702 29544 29756 29758
* 1 29154
= 29155 29760
* 8546 29702
refl 29762
law 29763
subst 29761 8546 8571 8669 29764
subst 29156 29703 29545 29759 29765
subst 29156 29545 29164 29700 29766
subst 29156 29164 29166 29543 29767
subst 29152 203 5 16063 29768
mp 29146 29147 29769
intro 29770
mp 29143 3218 29771
intro 29772
gen 29773
mp 206 16053 29774
intro 29775
dne 29776
intro 29777
gen 29778
mp 357 29137 29779
intro 29780
spec 208 1 3218
mp 202 29782 15999
intro 29783
gen 29784
mp 348 29781 29785
intro 29786
imp 326 89
all 29788
= 24785 17
imp 29790 89
all 29791
imp 29792 89
imp 29793 89
imp 626 29794
imp 29795 89
imp 29796 89
all 29797
imp 29798 89
spec 310 8558 3218
spec 29799 17 29800
imp 634 89
all 29802
imp 29803 89
spec 29802 1 3218
imp 24792 634
* 391 1
+ 29807 5
= 29808 522
imp 29809 89
all 29810
imp 29811 89
imp 29812 89
imp 21462 29813
imp 29814 89
imp 29815 21471
all 29816
= 319 529
imp 29818 89
all 29819
imp 29820 89
imp 29821 89
imp 317 29822
imp 29823 89
= 529 328
imp 29825 89
all 29826
imp 29827 89
imp 29828 89
imp 317 29829
imp 29830 89
imp 29824 29831
all 29832
all 29833
spec 339 122 3218
spec 29834 17 29835
spec 29817 5 29836
spec 29806 1 29837
mp 326 29838 3218
mp 335 29805 29839
intro 29840
mp 29804 3218 29841
intro 29842
gen 29843
mp 29789 29801 29844
intro 29845
dne 29846
gen 29847
gen 29848
gen 29849
mp 346 29787 29850
intro 29851
mp 325 3218 24915
intro 29853
dne 29854
mp 317 3218 29855
mp 323 3218 3218
intro 29857
intro 29858
mp 325 3218 29859
intro 29860
dne 29861
spec 474 1 3218
= 1 24928
subst 29864 319 137 3218 24936
subst 4639 319 328 24937 29865
mp 329 29863 29866
intro 29867
mp 476 3218 29868
intro 29869
gen 29870
mp 322 29862 29871
intro 29872
dne 29873
mp 332 29856 29874
intro 29875
intro 29876
gen 29877
gen 29878
gen 29879
gen 29880
mp 340 29852 29881
intro 29882
= 299 178
imp 29884 89
all 29885
imp 29886 89
imp 29887 89
imp 297 29888
imp 29889 89
imp 29890 89
all 29891
imp 29892 89
imp 309 29893
all 29894
= 16069 0
imp 29896 89
all 29897
imp 29898 89
imp 29899 89
imp 16067 29900
imp 29901 89
imp 29902 89
all 29903
imp 29904 89
ind 309
+ 58 0
= 29907 0
imp 29908 89
all 29909
imp 29910 89
imp 29911 89
imp 230 29912
imp 29913 89
spec 29903 0 3218
mp 230 3218 28401
+ 8780 0
= 29917 0
spec 29909 0 3218
* 6 0
+ 29920 0
= 29921 1
mul0 203
law 29923
add0 8780
law 29925
subst 29922 8780 0 29924 29926
mp 29918 29919 29927
intro 29928
mp 29911 29916 29929
intro 29930
mp 29914 29915 29931
intro 29932
mp 29905 29906 29933
+ 581 5
= 29935 293
imp 29936 89
all 29937
imp 29938 89
imp 29939 89
imp 16084 29940
imp 29941 89
imp 29942 89
all 29943
imp 29944 89
mp 303 3218 3218
intro 29946
intro 29947
mp 305 3218 29948
intro 29949
dne 29950
+ 7152 5
= 29952 571
imp 29953 89
all 29954
imp 29955 89
imp 29956 89
imp 1424 29957
imp 29958 89
imp 29959 89
all 29960
imp 29961 89
= 6 293
imp 29963 89
= 22617 571
imp 29965 89
all 29966
imp 29967 89
+ 581 178
= 29969 293
imp 29970 89
all 29971
imp 29972 89
imp 29973 89
imp 29968 29974
imp 29975 89
spec 29960 6 3218
imp 15363 89
= 16887 5
imp 29979 89
all 29980
imp 29981 89
imp 29978 29982
imp 15159 29983
spec 220 6 3218
spec 29984 293 29985
mp 24184 29986 3218
mp 29964 29987 3218
mp 29968 3218 29988
+ 298 6
= 29990 178
spec 29971 1 3218
+ 578 178
= 29993 1
s 299
s 24958
= 29996 203
refl 29995
law 29998
subst 29997 299 17 3218 29999
addS 298 5
law 30001
subst 29994 29995 178 30000 30002
mp 29991 29992 30003
intro 30004
mp 29973 29989 30005
intro 30006
mp 29976 29977 30007
intro 30008
mp 29962 3218 30009
intro 30010
+ 581 0
= 30012 293
imp 30013 89
all 30014
imp 30015 89
imp 30016 89
imp 2282 30017
imp 30018 89
spec 29960 0 3218
mp 2282 3218 13503
* 293 203
+ 30022 0
= 30023 178
spec 30014 203 3218
+ 25372 0
= 30026 1
+ 298 293
= 25220 1
+ 64 1
+ 64 178
= 30030 30031
= 1 178
refl 6
law 30034
subst 30033 6 293 3218 30035
subst 3937 293 6 30036 3939
+ 58 6
refl 30038
law 30039
subst 30032 6 293 30037 30040
subst 30029 29990 178 30003 30041
mulS 293 1
law 30043
add0 30022
law 30045
subst 30027 30022 30028 30044 30046
subst 30027 30028 178 30042 30047
mp 30024 30025 30048
intro 30049
mp 30016 30021 30050
intro 30051
mp 30019 30020 30052
intro 30053
mp 29962 3218 30054
intro 30055
mp 29964 30011 30056
intro 30057
dne 30058
mp 29962 3218 30059
intro 30060
gen 30061
mp 302 29951 30062
intro 30063
dne 30064
intro 30065
mp 305 3218 25112
intro 30067
dne 30068
mp 297 30066 30069
mp 29945 3218 30070
intro 30071
gen 30072
mp 308 3218 30073
intro 30074
dne 30075
intro 30076
gen 30077
mp 29895 29934 30078
gen 30079
mp 311 29883 30080
intro 30081
= 8 293
imp 30083 89
all 30084
imp 30085 89
imp 30086 278
imp 239 30087
all 30088
imp 30089 282
imp 30090 89
imp 30091 89
imp 239 30092
imp 30093 89
imp 30094 89
all 30095
imp 30096 89
imp 290 30097
all 30098
imp 2424 278
imp 239 30100
all 30101
imp 30102 210
imp 30103 89
imp 30104 89
imp 239 30105
imp 30106 89
imp 30107 89
all 30108
imp 30109 89
ind 290
= 59 178
imp 30112 89
all 30113
imp 30114 89
imp 2424 30115
imp 239 30116
all 30117
imp 112 89
imp 30118 30119
imp 30120 89
imp 30121 89
imp 230 30122
imp 30123 89
spec 30108 203 3218
= 226 0
imp 30126 89
all 30127
imp 30128 89
spec 191 0 3218
spec 5085 1 5086
spec 5084 0 30131
mp 239 30132 3218
mp 2424 30133 3218
mp 30129 30130 30134
intro 30135
dne 30136
intro 30137
intro 30138
gen 30139
mp 30118 3218 30140
mp 112 30141 24767
intro 30142
mp 30121 29916 30143
intro 30144
mp 30124 30125 30145
intro 30146
mp 30110 30111 30147
= 8 571
imp 30149 89
all 30150
imp 30151 89
imp 30152 278
imp 239 30153
all 30154
imp 645 89
imp 30155 30156
imp 30157 89
imp 30158 89
imp 239 30159
imp 30160 89
imp 30161 89
all 30162
imp 30163 89
* 5 178
= 226 30165
imp 30166 89
all 30167
imp 30168 89
* 17 293
= 59 30170
imp 30171 89
all 30172
imp 30173 89
imp 30086 30174
imp 239 30175
all 30176
= 123 30165
imp 30178 89
all 30179
imp 30180 89
imp 30181 89
imp 30177 30182
imp 30183 89
imp 30184 89
imp 30169 30185
imp 30186 89
spec 30162 8766 3218
spec 245 6 18819
mp 239 30189 3218
spec 230 5 3218
mp 16019 30190 30191
mp 30169 3218 30192
imp 30033 89
= 70 122
imp 30195 89
all 30196
imp 30197 89
= 70 158
imp 30199 89
all 30200
imp 30201 89
imp 30198 30202
spec 259 1 3218
spec 258 5 30204
spec 30203 178 30205
imp 373 426
imp 239 30207
spec 30208 1 3218
mp 239 30209 3218
spec 261 17 21979
spec 219 178 21977
mp 30086 30212 3218
mp 30194 30213 3218
mp 297 30211 30214
mp 274 30210 30215
mp 278 30206 30216
mp 30174 3218 30217
intro 30218
= 64 30165
spec 30172 5 3218
= 7821 30170
subst 9107 1 178 3218 9124
* 1 293
= 298 30224
spec 66 178 3218
spec 30225 5 30226
subst 30222 178 1 30223 30227
mp 30220 30221 30228
intro 30229
mp 30174 3218 30230
intro 30231
mp 30194 30219 30232
intro 30233
dne 30234
intro 30235
intro 30236
gen 30237
mp 30177 3218 30238
= 8 30165
imp 30240 89
all 30241
imp 30242 89
spec 18363 1 18364
spec 13178 8766 30244
mp 131 30245 3218
spec 269 1 3218
spec 268 6 30247
mp 16019 30248 30191
mp 30243 30246 30249
mp 30181 30239 30250
intro 30251
mp 30184 30193 30252
intro 30253
mp 30187 30188 30254
intro 30255
intro 30256
mp 131 3218 3218
intro 30258
intro 30259
mp 283 3218 30260
intro 30261
dne 30262
mp 131 30257 30263
intro 30264
mp 281 3218 3218
intro 30266
intro 30267
mp 283 3218 30268
intro 30269
dne 30270
mp 281 30265 30271
intro 30272
mp 284 3218 3218
intro 30274
intro 30275
mp 286 3218 30276
intro 30277
dne 30278
mp 284 30273 30279
intro 30280
mp 286 3218 24150
intro 30282
dne 30283
mp 239 30281 30284
intro 30285
mp 287 30286 3218
mp 30164 3218 30287
intro 30288
gen 30289
mp 289 3218 30290
intro 30291
dne 30292
intro 30293
gen 30294
mp 30099 30148 30295
gen 30296
mp 292 30082 30297
intro 30298
mp 239 13265 3218
mp 13157 13193 30300
intro 30301
gen 30302
gen 30303
mp 270 30299 30304
intro 30305
= 13741 2742
imp 30307 89
all 30308
imp 30309 89
= 4857 18
imp 30311 89
all 30312
imp 30313 89
imp 30314 13176
all 30315
spec 176 5 3218
spec 30316 1 30317
spec 174 51 30318
= 179 2742
imp 30320 89
all 30321
imp 30322 89
= 13741 178
imp 30324 89
all 30325
imp 30326 89
= 13750 293
imp 30328 89
all 30329
imp 30330 89
imp 15159 13754
imp 30331 30332
= 18454 17
imp 30334 89
all 30335
imp 30336 89
= 18454 5
imp 30338 89
all 30339
imp 30340 89
imp 118 30341
imp 30337 30342
all 30343
spec 135 2742 3218
spec 30344 6 30345
spec 30333 4865 30346
= 2742 6
spec 14920 6 14921
subst 30033 6 2080 15372 30035
subst 3271 2080 6 30350 3345
mp 30348 30349 30351
mp 30327 30347 30352
= 7 2742
imp 30354 89
all 30355
imp 30356 89
imp 196 15159
imp 21053 30358
spec 19881 203 19882
spec 30359 4865 30360
mp 183 30361 3218
= 203 4865
imp 8646 196
spec 120 203 3218
spec 30364 4865 30365
subst 8647 4865 226 8620 8662
subst 8646 226 4865 30367 8664
mp 30363 30366 30368
mp 30357 30362 30369
mp 30323 30353 30370
mp 30310 30319 30371
intro 30372
gen 30373
gen 30374
mp 263 30306 30375
intro 30376
= 2407 358
imp 30378 89
all 30379
imp 30380 89
* 122 64
= 30382 69
spec 30379 64 3218
* 137 10082
= 30385 1
* 248 5
* 1236 17
= 30388 7821
refl 30387
law 30390
subst 30389 248 17 3218 30391
= 1 30388
spec 10024 5 18074
subst 30393 30387 30382 30394 30391
subst 30386 30387 69 30392 30395
mp 30383 30384 30396
intro 30397
mp 30381 3218 30398
intro 30399
gen 30400
mp 251 3218 30401
intro 30402
dne 30403
intro 30404
gen 30405
gen 30406
gen 30407
mp 260 30377 30408
intro 30409
+ 5322 1
= 30411 69
imp 30412 89
all 30413
imp 30414 89
= 226 5322
imp 30416 89
all 30417
imp 30418 89
= 30411 5
imp 30420 89
all 30421
imp 30422 89
imp 30423 239
imp 30419 30424
spec 5085 5322 5086
spec 30425 59 30426
= 51 5322
= 51 1
imp 30429 239
spec 120 51 3218
spec 30430 5322 30431
= 1 5322
refl 5322
law 30434
subst 30433 5322 51 5333 30435
mp 30428 30432 30436
mp 30419 30427 30437
= 30411 158
imp 30439 89
all 30440
imp 30441 89
imp 239 30442
imp 503 30443
= 25654 1236
imp 30445 89
all 30446
imp 30447 89
imp 118 30448
imp 369 30449
all 30450
spec 25669 5 25670
spec 30451 51 30452
spec 30444 1 30453
mp 235 30454 3218
mp 239 30455 3218
mp 30415 30438 30456
intro 30457
intro 30458
gen 30459
gen 30460
mp 247 30410 30461
intro 30462
gen 16027
mp 231 30463 30464
intro 30465
spec 19881 1 19882
spec 20500 5 30467
spec 22868 1 22869
mp 118 30469 3218
mp 197 30470 3218
mp 196 30468 30471
mp 214 30472 3218
mp 23503 23504 30473
intro 30474
dne 30475
intro 30476
intro 30477
gen 30478
gen 30479
mp 225 30466 30480
intro 30481
mp 202 29782 3218
spec 2193 1 3218
+ 571 5
= 30485 1
= 1 143
refl 145
law 30488
subst 30487 145 17 3218 30489
subst 2130 17 145 30490 9366
= 30485 138
+ 51 4706
+ 122 203
+ 137 6
= 1 30495
= 30495 1
+ 137 2080
= 30498 1
+ 51 4856
= 30500 226
spec 3908 1 3909
refl 4723
law 30503
subst 30501 123 4706 30502 30504
spec 13581 1 13587
subst 30499 4723 30493 30505 30506
= 30495 138
refl 30494
law 30509
subst 30508 203 226 8664 30510
subst 30497 4796 30493 30507 30511
subst 30496 30494 30493 30512 30510
+ 2039 5
= 30514 1
spec 13593 1 13594
subst 30515 4723 30493 30505 30516
= 30485 13
refl 675
law 30519
subst 30518 293 2374 3929 30520
subst 30486 4722 30493 30517 30521
subst 30486 30493 30494 30513 30522
subst 30492 203 5 16063 30523
subst 30486 145 17 30491 30524
mp 16687 30484 30525
intro 30526
mp 2195 3218 30527
intro 30528
gen 30529
mp 206 30483 30530
intro 30531
dne 30532
mp 16690 3218 30533
intro 30534
= 122 123
subst 30536 0 1 15997 17946
subst 12446 25 5 3218 30537
mp 37 3218 30538
intro 30539
dne 30540
mp 16690 3218 30541
intro 30542
mp 202 30535 30543
intro 30544
dne 30545
mp 16690 3218 30546
intro 30547
gen 30548
mp 117 3218 30549
intro 30550
dne 30551
intro 30552
intro 30553
gen 30554
gen 30555
mp 221 30482 30556
intro 30557
imp 196 89
= 8 178
imp 30560 89
all 30561
imp 30562 89
imp 30559 30563
all 30564
imp 216 30565
all 30566
imp 107 89
imp 30568 2424
all 30569
ind 216
mp 107 3218 12365
intro 30572
dne 30573
intro 30574
gen 30575
mp 30570 30571 30576
= 25 293
imp 30578 89
all 30579
imp 30580 89
spec 185 1 3218
spec 184 17 30582
imp 30156 373
spec 30584 1 3218
imp 645 21025
spec 185 17 3218
spec 30586 1 30587
mp 131 30588 3218
subst 2108 203 5 16063 30589
mp 16690 3218 30590
intro 30591
mp 282 30585 30592
mp 274 30583 30593
subst 30152 203 5 16063 30594
mp 30581 3218 30595
intro 30596
gen 30597
mp 206 30483 30598
intro 30599
dne 30600
mp 30563 3218 30601
intro 30602
spec 107 6 3218
subst 30086 0 1 15997 30604
mp 30563 3218 30605
intro 30606
mp 202 30603 30607
intro 30608
dne 30609
intro 30610
gen 30611
intro 30612
gen 30613
mp 30567 30577 30614
mp 217 30558 30615
intro 30616
= 203 0
imp 30618 89
= 6 203
imp 30620 89
all 30621
imp 30622 89
imp 30619 30623
imp 208 30624
all 30625
= 0 0
imp 30627 89
= 0 203
imp 30629 89
all 30630
imp 30631 89
imp 30628 30632
ind 208
mp 30627 3218 12799
intro 30635
dne 30636
intro 30637
mp 30633 30634 30638
= 203 203
spec 30621 1 3218
refl 203
law 30642
mp 30640 30641 30643
intro 30644
intro 30645
intro 30646
gen 30647
mp 30626 30639 30648
mp 209 30617 30649
intro 30650
mp 196 30468 3218
spec 120 1 3218
spec 119 5 30653
subst 2149 5 1 3218 9097
mp 9107 30654 30655
mp 214 30652 30656
mp 23503 23504 30657
intro 30658
intro 30659
gen 30660
gen 30661
mp 200 30651 30662
intro 30663
nz 1
law 30665
+ 5 203
= 30667 8650
+ 1 6
= 30669 7099
= 6 0
imp 30670 30671
+ 1 178
= 30673 13
= 178 5
imp 30674 30675
all 30676
spec 46 203 3218
spec 30677 0 30678
spec 30672 5 30679
+ 17 6
= 30681 1
= 1 10688
refl 8650
law 30684
subst 30683 8650 5 8849 30685
subst 28419 5 8650 30686 3218
+ 17 2080
= 30688 1
spec 7773 1 7779
subst 30689 4726 28416 28426 30690
= 30681 25
refl 30667
law 30693
subst 30692 203 226 8664 30694
subst 30682 27414 28416 30691 30695
subst 30682 28416 7 28437 30696
subst 30682 7 8650 30687 30697
mp 30668 30680 30698
mp 30618 30666 30699
mp 89 3218 30700
intro 30701
gen 30702
mp 189 3218 30703
intro 30704
dne 30705
intro 30706
gen 30707
mp 192 30664 30708
intro 30709
spec 21051 1 3218
= 15454 203
= 1 145
refl 25
law 30714
subst 30713 25 5 3218 30715
subst 2149 5 25 30716 9097
= 15454 1
+ 51 42
s 25
= 1 15455
= 15455 1
+ 42 51
+ 11515 51
= 30724 1
+ 1 1759
spec 27415 17 27417
+ 1 2284
+ 5 3351
= 30729 8
refl 30728
law 30731
subst 30730 2284 1759 4709 30732
+ 11515 1
= 30734 7775
spec 22 17 26041
spec 30735 51 30736
subst 30725 30728 30726 30733 30737
subst 30725 30726 30719 30727 30738
s 42
= 1 30724
+ 42 0
s 30742
+ 11515 0
s 30744
= 30745 203
add0 42
law 30747
refl 30743
law 30749
subst 30746 30742 42 30748 30750
addS 42 0
law 30752
subst 30725 30743 30740 30751 30753
refl 30723
law 30755
subst 30741 30723 30740 30754 30756
= 15455 203
refl 30720
law 30759
subst 30758 25 42 11545 30760
subst 30722 30740 30723 30757 30761
subst 30722 30723 30719 30739 30762
subst 30721 30720 30719 30763 30760
+ 2374 5
= 30765 1
+ 51 145
= 30767 226
refl 7772
law 30769
subst 30768 25 42 11545 30770
spec 4724 1 4730
subst 30766 7772 30719 30771 30772
= 15454 13
refl 179
law 30775
subst 30774 178 1759 10700 30776
subst 30718 28427 30719 30773 30777
subst 30718 30719 30720 30764 30778
subst 30712 25 5 30717 30779
mp 180 30711 30780
intro 30781
mp 21053 3218 30782
intro 30783
gen 30784
mp 117 3218 30785
intro 30786
dne 30787
intro 30788
gen 30789
gen 30790
mp 186 30710 30791
intro 30792
spec 140 1 3218
+ 123 5
= 30795 18
= 4857 123
= 4856 122
imp 30797 30798
= 17025 8
= 11066 5
imp 30800 30801
all 30802
spec 40 123 3218
spec 30803 17 30804
spec 30799 5 30805
+ 4856 17
= 30807 1
+ 1 11515
+ 143 5
= 1 30810
= 30810 1
+ 2504 5
= 30813 1
+ 5 4706
spec 32 122 26310
+ 17 4856
= 30817 25
refl 7775
law 30819
subst 30818 123 4706 30502 30820
+ 2504 1
+ 17 138
= 30822 30823
spec 7791 122 7792
spec 30824 1 30825
subst 30814 7775 30815 30821 30826
subst 30814 30815 30809 30816 30827
= 30810 13
refl 169
law 30830
subst 30829 145 11515 11825 30831
subst 30812 30734 30809 30828 30832
subst 30811 169 30809 30833 30831
+ 4706 5
+ 5 137
+ 30836 17
= 30837 1
+ 1 145
+ 5 143
= 30840 8
refl 30839
law 30842
subst 30841 145 11515 11825 30843
+ 30836 1
= 30845 4799
spec 22 122 26041
spec 30846 5 30847
subst 30838 30839 30809 30844 30848
= 30807 42
refl 30795
law 30851
subst 30850 123 4706 30502 30852
subst 30808 30835 30809 30849 30853
subst 30808 30809 169 30834 30854
subst 30808 169 18 3218 30855
mp 30796 30806 30856
mp 124 30794 30857
intro 30858
mp 142 3218 30859
intro 30860
gen 30861
mp 172 3218 30862
intro 30863
dne 30864
intro 30865
gen 30866
gen 30867
gen 30868
mp 177 30793 30869
intro 30870
= 12694 156
imp 30872 89
all 30873
imp 30874 89
+ 2565 1
= 30876 1908
imp 30877 89
all 30878
imp 30879 89
+ 1652 2407
+ 1908 30881
= 30882 156
spec 30878 30881 3218
+ 2615 64
+ 2565 30885
= 30886 1590
= 1 11064
refl 485
law 30889
subst 30888 485 137 3218 30890
subst 5602 137 485 30891 5948
* 11064 5
+ 2615 30893
+ 2565 30894
* 11064 1
= 30895 30896
= 1 4856
refl 123
law 30899
subst 30898 123 17 3218 30900
subst 2130 17 123 30901 9366
= 30895 1
+ 1652 976
+ 7545 30904
+ 64 30905
* 485 123
* 11064 4856
= 1 30908
= 30908 1
+ 5 374
* 30911 4706
+ 17 522
* 30913 30836
= 30914 1
+ 64 1652
+ 7545 976
+ 30916 30917
+ 10082 2615
+ 1374 9902
+ 30919 30920
= 30921 1
+ 1652 30917
+ 64 30923
+ 2615 30920
+ 10082 30925
= 30926 15239
+ 2615 10035
+ 1374 27892
= 30928 30929
spec 28838 7545 28839
spec 30930 976 30931
refl 30924
law 30933
subst 30927 30923 30905 30932 30934
+ 30919 1
+ 10082 27892
= 30936 30937
spec 26772 1652 26773
spec 30938 30917 30939
subst 30922 30924 30906 30935 30940
* 5 4706
* 374 4706
+ 30942 30943
* 17 30836
* 522 30836
+ 30945 30946
= 30947 1
+ 30916 30943
+ 30919 30946
= 30950 30936
= 30946 1
+ 2458 1908
+ 2520 2565
= 30954 1
+ 7545 1908
+ 1374 2565
= 30957 10035
spec 9955 122 9956
refl 30956
law 30960
subst 30958 1908 976 30959 30961
+ 1 2565
= 30954 30963
refl 30953
law 30965
subst 30964 2458 7545 9971 30966
subst 30955 30956 30917 30962 30967
spec 10679 122 19331
subst 30952 30953 30917 30968 30969
refl 30949
law 30971
subst 30951 30943 30917 30970 30972
+ 1 30946
= 30947 30974
= 30945 1
+ 59 1652
+ 69 2615
= 30978 28681
refl 30977
law 30980
subst 30979 59 64 27944 30981
spec 26106 1 26107
spec 72 122 30983
subst 30976 30977 30916 30982 30984
refl 30944
law 30986
subst 30975 30942 30916 30985 30987
subst 30948 30949 30918 30973 30988
* 30913 1
+ 70 2522
= 30990 30991
* 145 1
+ 248 59
= 30993 30994
all 30995
spec 80 5 3218
spec 30996 374 30997
spec 30992 4706 30998
subst 30915 30944 30918 30989 30999
subst 30915 30918 30906 30941 31000
* 30911 123
* 30913 4856
= 31003 30990
refl 31002
law 31005
subst 31004 123 4706 30502 31006
* 1 4856
= 30908 31008
spec 7383 5 7384
refl 30907
law 31011
subst 31009 485 30911 31010 31012
subst 30910 31002 30912 31007 31013
subst 30910 30912 30906 31001 31014
subst 30909 30907 30906 31015 31012
+ 7545 1652
+ 64 31017
+ 976 31018
+ 1374 2615
+ 10082 31020
+ 9902 31021
= 31022 1
+ 976 31017
+ 64 31024
+ 9902 31020
+ 10082 31026
= 31027 15239
= 31026 1
+ 976 1652
+ 7545 31030
+ 9902 2615
+ 1374 31032
= 31033 10035
+ 9902 1
+ 1 9902
= 31035 31036
spec 15 976 3218
spec 31037 1652 31038
refl 31031
law 31040
subst 31034 31030 30904 31039 31041
+ 9902 10035
+ 1374 31035
= 31043 31044
+ 22436 8
+ 22436 1
+ 5 31047
= 31046 31048
all 31049
spec 34 976 3218
spec 31050 7545 31051
spec 31045 1652 31052
subst 31029 31031 30905 31042 31053
refl 31025
law 31055
subst 31028 31024 30905 31054 31056
+ 9902 15239
+ 10082 31035
= 31058 31059
spec 31050 64 31051
spec 31060 31017 31061
subst 31023 31025 30906 31057 31062
+ 1652 14515
+ 976 31064
+ 9902 30894
= 31066 31035
= 30894 1
+ 64 7545
+ 1652 31069
+ 10082 1374
+ 2615 31071
= 31072 1
+ 1652 7545
+ 64 31074
+ 2615 1374
+ 10082 31076
= 31077 15239
spec 28682 7545 28683
refl 31075
law 31080
subst 31078 31074 31017 31079 31081
+ 2615 15239
= 31083 30937
spec 28838 64 28839
spec 31084 7545 31085
subst 31073 31075 31018 31082 31086
= 30894 27892
= 30893 1
* 30911 1
* 30913 5
= 31091 1
+ 59 2458
+ 69 2520
= 31094 1
+ 64 2458
+ 10082 2520
= 31097 15239
refl 31096
law 31099
subst 31098 2458 7545 9971 31100
= 31094 11309
refl 31093
law 31103
subst 31102 59 64 27944 31104
subst 31095 31096 31069 31101 31105
spec 30992 1 30998
subst 31092 31093 31069 31106 31107
= 30893 64
refl 14515
law 31110
subst 31109 485 30911 31010 31111
subst 31089 31090 31069 31108 31112
refl 31064
law 31114
subst 31088 14515 31069 31113 31115
subst 31068 31070 31018 31087 31116
refl 31065
law 31118
subst 31067 31064 31018 31117 31119
+ 1 30894
= 30895 31121
+ 1908 31064
refl 31123
law 31124
subst 31122 1908 976 30959 31125
subst 30903 31065 31019 31120 31126
subst 30903 31019 30906 31063 31127
subst 30903 30906 30907 31016 31128
subst 30897 123 17 30902 31129
subst 30887 485 137 30892 31130
mp 30883 30884 31131
intro 31132
mp 30880 3218 31133
intro 31134
gen 31135
mp 126 3218 31136
intro 31137
dne 31138
mp 30875 3218 31139
intro 31140
gen 31141
mp 141 3218 31142
intro 31143
dne 31144
intro 31145
intro 31146
gen 31147
gen 31148
gen 31149
gen 31150
mp 168 30871 31151
intro 31152
+ 2540 1
= 31154 143
imp 31155 89
all 31156
imp 31157 89
+ 1911 1
= 31159 2540
imp 31160 89
all 31161
imp 31162 89
+ 2540 8
= 31164 143
spec 31161 8 3218
+ 1911 18
= 31167 4706
= 31167 17033
= 31167 1
+ 5 11155
+ 1 31171
+ 485 123
+ 11064 4856
= 1 31174
= 31174 1
+ 30911 4706
+ 30913 30836
= 31178 1
+ 1 11155
+ 5 31180
spec 32 11155 26310
+ 374 4706
+ 5 31183
+ 522 30836
+ 17 31185
= 31186 25
= 31185 1
+ 1 2540
+ 5 1911
= 31190 8
spec 7383 122 7384
refl 31189
law 31193
subst 31191 2540 11155 31192 31194
+ 529 8
+ 5 1714
= 31196 31197
all 31198
spec 34 374 3218
spec 31199 1 31200
spec 11506 122 31201
subst 31188 31189 31180 31195 31202
refl 31184
law 31204
subst 31187 31183 31180 31203 31205
+ 30913 1
+ 17 2042
= 31207 31208
spec 7791 374 7792
spec 31209 4706 31210
subst 31179 31184 31181 31206 31211
subst 31179 31181 31172 31182 31212
+ 30911 123
+ 30913 4856
= 31215 31207
refl 31214
law 31217
subst 31216 123 4706 30502 31218
+ 1 4856
= 31174 31220
refl 31173
law 31222
subst 31221 485 30911 31010 31223
subst 31176 31214 31177 31219 31224
subst 31176 31177 31172 31213 31225
subst 31175 31173 31172 31226 31223
+ 11155 13
+ 11166 11965
= 31229 1
+ 1 30911
+ 122 31231
+ 5 30913
+ 137 31233
= 31234 1
+ 122 30911
+ 1 31236
+ 137 30913
+ 5 31238
= 31239 8
+ 137 25
= 31241 30823
spec 13585 5 13586
spec 31242 374 31243
refl 31237
law 31245
subst 31240 31236 31171 31244 31246
spec 4800 30911 26446
subst 31235 31237 31172 31247 31248
+ 374 13
+ 122 31250
+ 522 11965
+ 137 31252
= 31253 138
= 31252 1
+ 1 485
+ 5 11064
= 31257 8
refl 31256
law 31259
subst 31258 485 30911 31010 31260
spec 11506 5 31201
subst 31255 31256 31231 31261 31262
refl 31251
law 31264
subst 31254 31250 31231 31263 31265
+ 11166 1
+ 137 2042
= 31267 31268
spec 13866 374 13867
spec 31269 13 31270
subst 31230 31251 31232 31266 31271
subst 31230 31232 31172 31249 31272
+ 11155 8
+ 11166 18
= 31275 31267
refl 31274
law 31277
subst 31276 8 13 11995 31278
+ 1 18
= 31167 31280
refl 31164
law 31282
subst 31281 2540 11155 31192 31283
subst 31170 31274 31228 31279 31284
subst 31170 31228 31172 31273 31285
subst 31170 31172 31173 31227 31286
subst 31169 123 17 30902 31287
subst 31168 485 137 30892 31288
mp 31165 31166 31289
intro 31290
mp 31163 3218 31291
intro 31292
gen 31293
mp 126 3218 31294
intro 31295
dne 31296
mp 31158 3218 31297
intro 31298
gen 31299
mp 141 3218 31300
intro 31301
dne 31302
intro 31303
intro 31304
gen 31305
gen 31306
gen 31307
gen 31308
mp 155 31153 31309
intro 31310
= 4798 17
spec 13249 8 3218
+ 374 18
= 31314 1
= 31314 13
= 1 11066
subst 31317 4856 122 3218 23835
subst 5111 122 4856 31318 5217
+ 1 30836
+ 11066 5
= 1 31321
= 31321 1
+ 11116 5
= 31324 1
+ 5 3907
spec 32 137 26310
+ 17 485
= 31328 25
spec 10120 1 10121
refl 4799
law 31331
subst 31329 138 3907 31330 31332
+ 11116 1
+ 17 2377
= 31334 31335
spec 7791 137 7792
spec 31336 1 31337
subst 31325 4799 31326 31333 31338
subst 31325 31326 31320 31327 31339
= 31321 13
spec 10120 5 10121
refl 4857
law 31343
subst 31341 4856 30836 31342 31344
subst 31323 30845 31320 31340 31345
subst 31322 4857 31320 31346 31344
+ 137 13
+ 374 11965
= 31349 1
+ 5 11066
= 31351 8
refl 31220
law 31353
subst 31352 4856 30836 31342 31354
spec 11507 1 11508
spec 13584 5 31356
subst 31350 31220 31320 31355 31357
= 31314 2377
refl 4798
law 31360
subst 31359 8 13 11995 31361
subst 31315 31348 31320 31358 31362
subst 31315 31320 4857 31347 31363
subst 31316 4856 122 31319 31364
subst 31315 123 17 30902 31365
mp 31312 31313 31366
intro 31367
mp 13251 3218 31368
intro 31369
gen 31370
mp 126 3218 31371
intro 31372
dne 31373
mp 13176 3218 31374
intro 31375
gen 31376
mp 126 3218 31377
intro 31378
dne 31379
intro 31380
intro 31381
gen 31382
gen 31383
gen 31384
mp 136 31311 31385
intro 31386
= 8650 1
spec 116 0 3218
= 10688 1
subst 31390 5 1 3218 8849
mp 31388 31389 31391
intro 31392
intro 31393
gen 31394
gen 31395
mp 121 31387 31396
intro 31397
= 4865 203
spec 110 51 3218
= 1 6
subst 31401 203 226 8664 30643
subst 8648 226 203 31402 8620
mp 31399 31400 31403
intro 31404
gen 31405
mp 113 31398 31406
intro 31407
spec 105 1 3218
mp 3 31409 15692
intro 31410
gen 31411
mp 108 31408 31412
intro 31413
= 7099 1
spec 100 0 3218
mp 31415 31416 8654
intro 31417
gen 31418
mp 103 31414 31419
intro 31420
= 8690 0
spec 95 0 3218
mul0 1
law 31424
mp 31422 31423 31425
intro 31426
gen 31427
mp 98 31421 31428
intro 31429
spec 90 51 3218
mp 53 31431 8720
intro 31432
gen 31433
mp 93 31430 31434
intro 31435
* 69 203
* 5 203
* 17 31438
= 31437 31439
imp 84 31440
all 31441
* 59 0
* 5 8690
= 31443 31444
ind 84
* 69 0
= 31447 1
= 8821 70
= 1 9661
refl 8690
law 31451
subst 31450 8690 0 31425 31452
refl 9661
law 31454
subst 31449 0 8690 31453 31455
= 1 8821
mul0 5
law 31458
subst 31457 9661 0 31459 31455
subst 12790 9661 31444 31456 31460
mul0 59
law 31462
subst 31448 0 31444 31461 31463
mp 31445 31446 31464
* 358 6
= 31466 1
+ 82 69
* 358 5
+ 31469 358
= 31470 1
+ 83 69
+ 29079 358
= 31473 1
+ 59 5
* 17 31475
+ 69 17
* 122 31477
= 31478 248
= 1 2208
mulS 5 1
law 31481
refl 31438
law 31483
subst 31480 31438 31475 31482 31484
refl 31476
law 31486
subst 31479 31475 31438 31485 31487
= 1 31478
* 122 1293
+ 29079 248
= 31490 31491
spec 10042 59 10043
spec 31492 5 31493
subst 31489 31476 31472 31494 31487
subst 31474 31476 31439 31488 31495
= 31470 15348
refl 31468
law 31498
subst 31497 82 83 3218 31499
subst 31471 31472 31439 31496 31500
mulS 69 1
law 31502
subst 31467 31468 31439 31501 31503
intro 31504
gen 31505
mp 31442 31465 31506
gen 31507
gen 31508
mp 87 31436 31509
intro 31510
* 2490 5
= 31512 1
* 1 18
* 5 2490
= 31515 1
+ 7821 64
+ 1652 10082
= 31518 1
+ 70 64
+ 158 10082
= 31521 1275
spec 66 1 3218
spec 65 5 31523
refl 31520
law 31525
subst 31522 64 59 31524 31526
= 31518 15232
spec 65 17 31523
refl 31517
law 31530
subst 31528 7821 70 31529 31531
subst 31519 31520 77 31527 31532
* 5 123
+ 1652 59
= 31534 31535
spec 73 17 8727
spec 31536 5 31537
subst 31516 31517 77 31533 31538
* 2490 1
* 1 2490
= 31540 31541
spec 66 18 3218
spec 31542 1 31543
subst 31513 31514 77 31539 31544
gen 31545
gen 31546
gen 31547
mp 81 31511 31548
intro 31549
* 17 30667
* 17 203
+ 69 31552
= 31551 31553
imp 72 31554
all 31555
* 5 7099
+ 59 9661
= 31557 31558
ind 72
* 17 8650
= 31561 1
+ 59 0
+ 69 0
= 31564 1293
refl 31563
law 31566
subst 31565 0 9661 31460 31567
= 1 31564
add0 59
law 31570
subst 31569 31563 59 31571 31567
subst 13372 31563 31558 31568 31572
= 31561 70
refl 31557
law 31575
subst 31574 7099 1 8654 31576
subst 31562 59 31558 31573 31577
mp 31559 31560 31578
* 122 30681
= 31580 1
* 17 9
* 122 815
= 31583 1
+ 68 17
* 122 18
+ 31586 122
= 31587 1
+ 71 17
+ 358 158
+ 31590 122
= 31591 1
+ 70 17
+ 69 31593
+ 158 122
+ 358 31595
= 31596 1262
* 122 6
= 1 31598
mulS 17 1
law 31600
refl 31552
law 31602
subst 31599 31552 31593 31601 31603
refl 31594
law 31605
subst 31597 31593 31552 31604 31606
+ 31590 1
+ 358 1275
= 31608 31609
+ 15744 1
+ 1230 8
= 31611 31612
all 31613
spec 23 69 3218
spec 31614 70 31615
spec 31610 17 31616
subst 31592 31594 31553 31607 31617
= 31587 4706
refl 31585
law 31620
subst 31619 68 71 3218 31621
subst 31588 31589 31553 31618 31622
mulS 17 8
law 31624
subst 31584 31585 31553 31623 31625
= 31580 248
addS 5 1
law 31628
refl 31551
law 31630
subst 31627 30667 9 31629 31631
subst 31581 31582 31553 31626 31632
intro 31633
gen 31634
mp 31556 31579 31635
gen 31636
gen 31637
mp 75 31550 31638
intro 31639
= 31438 8558
imp 65 31641
all 31642
= 8690 48
ind 65
= 9661 1
subst 31646 0 48 12841 31425
mp 31644 31645 31647
= 2208 1
= 31477 1
+ 64 5
* 6 17
= 1 31652
spec 62 1 3218
spec 61 5 31654
refl 8558
law 31656
subst 31653 8558 31651 31655 31657
= 31477 42
refl 31475
law 31660
subst 31659 59 64 3218 31661
subst 31650 31651 8558 31658 31662
subst 31649 31475 8558 31663 31482
intro 31664
gen 31665
mp 31643 31648 31666
gen 31667
mp 67 31640 31668
intro 31669
* 6 203
+ 31438 203
= 31671 31672
imp 61 31673
all 31674
+ 8690 0
= 8780 31676
ind 61
= 29920 1
+ 9661 0
= 1 31680
add0 8690
law 31682
refl 31676
law 31684
subst 31681 31676 8690 31683 31685
subst 12790 8690 31676 31686 31453
subst 31679 0 31676 31687 29924
mp 31677 31678 31688
* 178 6
= 31690 1
+ 21066 178
= 31692 1
+ 60 6
+ 69 5
+ 31695 178
= 31696 1
+ 60 5
s 31698
+ 31695 17
s 31700
= 31701 1
+ 31475 1
s 31703
+ 31477 5
s 31705
= 31706 1
+ 31475 203
+ 31477 6
= 31709 30669
refl 31708
law 31711
subst 31710 31475 31438 31485 31712
= 1 31709
addS 31475 1
law 31715
subst 31714 31708 31704 31716 31712
subst 31707 31708 31672 31713 31717
= 31701 203
+ 31695 1
+ 1293 5
= 31720 31721
+ 455 1
+ 1262 5
= 31723 31724
all 31725
spec 29 59 3218
spec 31726 1 31727
spec 31722 5 31728
refl 31699
law 31730
subst 31719 31698 31703 31729 31731
subst 31702 31704 31672 31718 31732
addS 60 5
law 31734
subst 31697 31699 31672 31733 31735
= 31692 30673
subst 31737 58 60 3218 30040
subst 31693 31694 31672 31736 31738
mulS 6 1
law 31740
subst 31691 30038 31672 31739 31741
intro 31742
gen 31743
mp 31675 31689 31744
gen 31745
mp 63 31670 31746
intro 31747
* 51 203
= 31749 203
imp 56 31750
all 31751
= 23584 0
ind 56
mp 31753 31754 23667
* 51 6
= 31756 1
+ 55 51
+ 727 51
= 31759 1
+ 55 0
s 31761
+ 727 0
s 31763
= 31764 1
s 55
= 728 203
refl 31766
law 31768
subst 31767 55 1 3218 31769
= 31764 203
add0 55
law 31772
refl 31762
law 31774
subst 31771 31761 55 31773 31775
subst 31765 31766 203 31770 31776
addS 55 0
law 31778
subst 31760 31762 203 31777 31779
mulS 51 1
law 31781
subst 31757 31758 203 31780 31782
intro 31783
gen 31784
mp 31752 31755 31785
mp 57 31748 31786
intro 31787
= 2686 1
+ 8690 1
+ 9661 5
= 31791 1
= 31791 13
refl 31790
law 31794
subst 31793 8690 0 31425 31795
subst 31792 2 1 15692 31796
mulS 1 0
law 31798
subst 31789 31790 1 31797 31799
gen 31800
mp 54 31788 31801
intro 31802
* 0 203
= 31804 0
imp 49 31805
all 31806
* 0 0
= 31808 0
ind 49
mul0 0
law 31811
mp 31809 31810 31812
* 0 6
= 31814 1
+ 48 0
+ 12829 0
= 31817 1
add0 48
law 31819
subst 31818 48 0 3218 31820
mulS 0 1
law 31822
subst 31815 31816 0 31821 31823
intro 31824
gen 31825
mp 31807 31813 31826
mp 50 31803 31827
intro 31828
= 123 25
imp 31830 19604
= 138 8
imp 31832 15762
all 31833
spec 40 17 3218
spec 31834 5 31835
spec 31831 1 31836
= 11515 1
spec 14 5 8619
subst 31838 13 8 31839 3218
subst 3247 42 8 31840 11545
mp 36 31837 31841
intro 31842
gen 31843
gen 31844
gen 31845
mp 47 31829 31846
intro 31847
+ 17 203
= 31849 30667
imp 31850 37
imp 38 31851
all 31852
= 8650 7099
imp 31854 114
ind 38
subst 31390 7099 1 8654 3218
subst 1243 8650 1 31857 30686
intro 31858
mp 31855 31856 31859
= 30720 9
inj 25 8
law 31862
+ 122 6
= 31864 1
subst 31865 30667 9 31629 3218
= 1 31864
addS 17 1
law 31868
refl 31849
law 31870
subst 31867 31849 30720 31869 31871
subst 30722 31849 9 31866 31872
mp 31861 31863 31873
mp 36 3218 31874
intro 31875
intro 31876
gen 31877
mp 31853 31860 31878
gen 31879
gen 31880
mp 41 31848 31881
intro 31882
+ 122 18
= 31884 1
+ 2490 5
= 31886 1
+ 11965 1
+ 2506 1
= 31889 26694
spec 7791 17 7792
spec 31890 1 31891
= 31886 13
spec 4707 5 4708
refl 19
law 31895
subst 31893 18 11965 31894 31896
subst 31887 31888 31 31892 31897
= 1 31886
= 16992 26693
spec 4859 5 4860
spec 31900 1 31901
subst 31899 19 20 31902 31896
subst 31885 19 31 31898 31903
gen 31904
gen 31905
gen 31906
mp 35 31883 31907
intro 31908
+ 17 13
+ 145 17
= 1 31911
spec 4859 1 4860
spec 7790 5 31913
refl 26
law 31915
subst 31912 26 31910 31914 31916
= 31884 123
refl 20
law 31919
subst 31918 8 13 11995 31920
subst 31885 31910 26 31917 31921
subst 31887 20 26 31922 31902
gen 31923
gen 31924
gen 31925
mp 30 31909 31926
intro 31927
+ 18 203
+ 17 30667
= 31929 31930
imp 21 31931
all 31932
+ 8 0
+ 5 7099
= 31934 31935
ind 21
+ 18 0
= 31938 1
= 18 25
= 1 8650
refl 7099
law 31942
subst 31941 7099 1 8654 31943
subst 31940 1 7099 31944 18561
add0 8
law 31946
subst 31939 8 31935 31945 31947
mp 31936 31937 31948
+ 2490 6
= 31950 1
s 19
s 31886
= 31953 1
s 20
s 31884
= 31956 1
+ 17 9
+ 122 815
= 31959 123
= 1 30681
subst 31961 30667 9 31629 30694
refl 31958
law 31963
subst 31960 9 30667 31962 31964
= 1 31959
addS 17 8
law 31967
subst 31966 31958 31955 31968 31964
subst 31957 31958 31930 31965 31969
= 31953 203
refl 31952
law 31972
subst 31971 19 20 3218 31973
subst 31954 31955 31930 31970 31974
addS 18 1
law 31976
subst 31951 31952 31930 31975 31977
intro 31978
gen 31979
mp 31933 31949 31980
gen 31981
gen 31982
mp 24 31928 31983
intro 31984
= 30667 28411
imp 14 31986
all 31987
= 7099 2
ind 14
= 1 12031
refl 2
law 31992
subst 31991 2 1 15692 31993
subst 31388 1 2 31994 8654
mp 31989 31990 31995
= 815 1
s 13
= 1 28414
spec 11 1 3218
spec 10 5 32000
subst 31999 28411 31998 32001 28442
= 815 203
refl 9
law 32004
subst 32003 8 13 3218 32005
subst 31997 31998 28411 32002 32006
subst 30682 9 28411 32007 31629
intro 32008
gen 32009
mp 31988 31996 32010
gen 32011
mp 16 31985 32012
intro 32013
+ 6 203
s 30667
= 32015 32016
imp 10 32017
all 32018
+ 203 0
= 32020 8649
ind 10
+ 6 0
= 32023 1
subst 30620 1 7099 31944 30643
add0 203
law 32026
subst 32024 203 8649 32025 32027
mp 32021 32022 32028
+ 178 6
= 32030 1
s 7
s 28417
= 32033 1
s 9
s 815
= 32036 203
refl 32035
law 32038
subst 32037 9 30667 31962 32039
= 32033 203
refl 32032
law 32042
subst 32041 7 9 3218 32043
subst 32034 32035 32016 32040 32044
addS 6 1
law 32046
subst 32031 32032 32016 32045 32047
intro 32048
gen 32049
mp 32019 32029 32050
gen 32051
mp 12 32014 32052
intro 32053
+ 0 203
= 32055 203
imp 3 32056
all 32057
= 23657 0
ind 3
mp 32059 32060 23659
+ 0 6
= 32062 1
s 2
s 12031
= 32065 203
refl 32064
law 32067
subst 32066 2 1 3218 32068
addS 0 1
law 32070
subst 32063 32064 203 32069 32071
intro 32072
gen 32073
mp 32058 32061 32074
mp 4 32054 32075"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n6) = n2) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → (((Nat.succ 0) + n1) = n0)) → ((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → (((Nat.succ 0) + n4) = n3)) → ((((∀ n6 : Nat, (((n3 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → (((((n1 = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → ((((n1 * n5) + n6) = n4) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n2) + n6) = n5) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((Nat.succ n0) = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ n0)) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) * n3) + n4) = (n2 + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n7) = n2) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → (((Nat.succ 0) + n1) = n0)) → ((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n3) → False)) → False) → (((Nat.succ 0) + n4) = n3)) → ((((∀ n7 : Nat, (((n3 + n7) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → (((((n1 = 0) → (n5 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n1) → False)) → False) → ((((n1 * n5) + n7) = n4) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ n0) = 0) → (n6 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ n0)) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) * n6) + n7) = (n3 + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (n5 * n6)) → False)) → False))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = n0) → False)) → False) → (((∀ n12 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n12) + (Nat.succ 0))) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n0) → False)) → False) → (((Nat.succ 0) + n2) = n0)) → ((((∀ n12 : Nat, (((n0 + n12) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n0)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n3) + n14) = (Nat.succ ((Nat.succ n1) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n3) → False)) → False) → (((Nat.succ 0) + n4) = n3)) → ((((∀ n12 : Nat, (((n3 + n12) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → (((((n2 = 0) → (n5 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n2) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n2) → False)) → False) → ((((n2 * n5) + n12) = n4) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ n0) = 0) → (n6 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ n0)) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) * n6) + n12) = (n3 + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = ((Nat.succ (Nat.succ 0)) * n1)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n0)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n7) + n14) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n13))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n0)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n13))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n8) → False)) → False) → (((Nat.succ 0) + n9) = n8)) → ((((∀ n12 : Nat, (((n8 + n12) = (Nat.succ 0)) → False)) → False) → (n9 = 0)) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n7) → False)) → False) → (((Nat.succ 0) + n10) = n7)) → ((((∀ n12 : Nat, (((n7 + n12) = (Nat.succ 0)) → False)) → False) → (n10 = 0)) → False)) → False) → (((((n9 = 0) → (n11 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n9) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n9) → False)) → False) → ((((n9 * n11) + n12) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((n5 * n6) = n11))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n0) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n1) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n1) → False)) → False) → (((Nat.succ 0) + n2) = n1)) → ((((∀ n11 : Nat, (((n1 + n11) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n0)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n3) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n0)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n4) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = ((Nat.succ (Nat.succ 0)) * n1)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n0)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n5) + n13) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n12))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n0)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n6) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n12))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n3) → False)) → False) → (((Nat.succ 0) + n7) = n3)) → ((((∀ n11 : Nat, (((n3 + n11) = (Nat.succ 0)) → False)) → False) → (n7 = 0)) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n6) → False)) → False) → (((Nat.succ 0) + n8) = n6)) → ((((∀ n11 : Nat, (((n6 + n11) = (Nat.succ 0)) → False)) → False) → (n8 = 0)) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n5) → False)) → False) → (((Nat.succ 0) + n9) = n5)) → ((((∀ n11 : Nat, (((n5 + n11) = (Nat.succ 0)) → False)) → False) → (n9 = 0)) → False)) → False) → ((((((∀ n11 : Nat, (((n8 + n11) = n9) → False)) → False) → ((n8 + n10) = n9)) → ((((∀ n11 : Nat, (((n9 + n11) = n8) → False)) → False) → (n10 = 0)) → False)) → False) → (n10 = ((n0 * n7) * (n4 + n0))))))))))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n6) = n2)) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → (((Nat.succ 0) + n1) = n0)) ∧ ((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n1 = 0))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)))))))) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) → (((Nat.succ 0) + n4) = n3)) ∧ ((∃ n6 : Nat, ((n3 + n6) = (Nat.succ 0))) → (n4 = 0))) → ((((n1 = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) ∧ (((n1 * n5) + n6) = n4))))) → (∃ n6 : Nat, (((Nat.succ n2) + n6) = n5)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n4) = n1)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → (((((Nat.succ n0) = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ n0))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ n0))) ∧ ((((Nat.succ n0) * n3) + n4) = (n2 + (Nat.succ 0))))))) → (∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n7) = n2)) → ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → (((Nat.succ 0) + n1) = n0)) ∧ ((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n1 = 0))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n3)))))))) → ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = n3)) → (((Nat.succ 0) + n4) = n3)) ∧ ((∃ n7 : Nat, ((n3 + n7) = (Nat.succ 0))) → (n4 = 0))) → ((((n1 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n1)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n1)) ∧ (((n1 * n5) + n7) = n4))))) → (((((Nat.succ n0) = 0) → (n6 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ n0))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ n0))) ∧ ((((Nat.succ n0) * n6) + n7) = (n3 + (Nat.succ 0))))))) → (∃ n7 : Nat, (((Nat.succ n2) + n7) = (n5 * n6))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = n0)) → ((∃ n12 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n12) + (Nat.succ 0)))) → ((((∃ n12 : Nat, (((Nat.succ 0) + n12) = n0)) → (((Nat.succ 0) + n2) = n0)) ∧ ((∃ n12 : Nat, ((n0 + n12) = (Nat.succ 0))) → (n2 = 0))) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n0)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n0))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n3) + n14) = (Nat.succ ((Nat.succ n1) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n3)))))))) → ((((∃ n12 : Nat, (((Nat.succ 0) + n12) = n3)) → (((Nat.succ 0) + n4) = n3)) ∧ ((∃ n12 : Nat, ((n3 + n12) = (Nat.succ 0))) → (n4 = 0))) → ((((n2 = 0) → (n5 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n2)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n2)) ∧ (((n2 * n5) + n12) = n4))))) → (((((Nat.succ n0) = 0) → (n6 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ n0))) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ n0))) ∧ ((((Nat.succ n0) * n6) + n12) = (n3 + (Nat.succ 0))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = ((Nat.succ (Nat.succ 0)) * n1))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n0)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n0))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n7) + n14) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n13))) + n7)))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ (Nat.succ 0)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n0)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n0))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n13))) + n8)))))))) → ((((∃ n12 : Nat, (((Nat.succ 0) + n12) = n8)) → (((Nat.succ 0) + n9) = n8)) ∧ ((∃ n12 : Nat, ((n8 + n12) = (Nat.succ 0))) → (n9 = 0))) → ((((∃ n12 : Nat, (((Nat.succ 0) + n12) = n7)) → (((Nat.succ 0) + n10) = n7)) ∧ ((∃ n12 : Nat, ((n7 + n12) = (Nat.succ 0))) → (n10 = 0))) → ((((n9 = 0) → (n11 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n9)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n9)) ∧ (((n9 * n11) + n12) = n10))))) → ((n5 * n6) = n11))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n0)) → ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n1)) → ((((∃ n11 : Nat, (((Nat.succ 0) + n11) = n1)) → (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n11 : Nat, ((n1 + n11) = (Nat.succ 0))) → (n2 = 0))) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n0)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n0))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n3) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n3)))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n0)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n0))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n4) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n4)))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = ((Nat.succ (Nat.succ 0)) * n1))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n0)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n0))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n5) + n13) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n12))) + n5)))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n0)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n0))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n6) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n12))) + n6)))))))) → ((((∃ n11 : Nat, (((Nat.succ 0) + n11) = n3)) → (((Nat.succ 0) + n7) = n3)) ∧ ((∃ n11 : Nat, ((n3 + n11) = (Nat.succ 0))) → (n7 = 0))) → ((((∃ n11 : Nat, (((Nat.succ 0) + n11) = n6)) → (((Nat.succ 0) + n8) = n6)) ∧ ((∃ n11 : Nat, ((n6 + n11) = (Nat.succ 0))) → (n8 = 0))) → ((((∃ n11 : Nat, (((Nat.succ 0) + n11) = n5)) → (((Nat.succ 0) + n9) = n5)) ∧ ((∃ n11 : Nat, ((n5 + n11) = (Nat.succ 0))) → (n9 = 0))) → ((((∃ n11 : Nat, ((n8 + n11) = n9)) → ((n8 + n10) = n9)) ∧ ((∃ n11 : Nat, ((n9 + n11) = n8)) → (n10 = 0))) → (n10 = ((n0 * n7) * (n4 + n0)))))))))))))))))))))))))))))) :=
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
