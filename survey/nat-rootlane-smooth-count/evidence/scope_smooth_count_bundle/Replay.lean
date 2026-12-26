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
= 32 24
imp 82 10
all 83
imp 84 10
+ 6 2
= 86 14
imp 87 10
all 88
imp 89 10
imp 85 90
imp 90 85
imp 92 10
imp 91 93
imp 94 10
all 95
all 96
z
s 98
+ 99 2
* 99 26
s 101
= 100 102
imp 103 10
all 104
imp 105 10
* 2 102
+ 107 98
= 33 108
imp 109 10
all 110
imp 111 10
imp 112 10
imp 106 113
imp 114 10
* 99 4
s 116
= 100 117
imp 118 10
all 119
imp 120 10
v n5
* 2 117
+ 123 98
= 122 124
imp 125 10
all 126
imp 127 10
imp 128 10
imp 121 129
imp 130 10
* 1 26
s 132
= 25 133
imp 134 10
all 135
imp 136 10
* 2 133
+ 138 14
= 33 139
imp 140 10
all 141
imp 142 10
imp 143 10
imp 137 144
imp 145 10
* 1 4
s 147
= 32 148
imp 149 10
all 150
imp 151 10
* 2 148
+ 153 6
= 122 154
imp 155 10
all 156
imp 157 10
imp 158 10
imp 152 159
imp 160 10
s 122
+ 162 2
= 163 40
imp 164 10
all 165
imp 166 10
+ 5 2
v n11
* 162 169
s 170
= 168 171
imp 172 10
all 173
imp 174 10
v n12
* 2 171
+ 177 4
= 176 178
imp 179 10
all 180
imp 181 10
imp 182 10
imp 175 183
imp 184 10
v n9
* 162 186
s 187
= 3 188
imp 189 10
all 190
imp 191 10
v n10
* 2 188
+ 194 0
= 193 195
imp 196 10
all 197
imp 198 10
imp 199 10
imp 192 200
imp 201 10
s 162
* 203 169
s 204
= 25 205
imp 206 10
all 207
imp 208 10
* 2 205
+ 210 14
= 176 211
imp 212 10
all 213
imp 214 10
imp 215 10
imp 209 216
imp 217 10
* 203 186
s 219
= 32 220
imp 221 10
all 222
imp 223 10
* 2 220
+ 225 6
= 193 226
imp 227 10
all 228
imp 229 10
imp 230 10
imp 224 231
imp 232 10
+ 0 14
s 234
= 86 235
imp 233 236
imp 218 237
imp 202 238
imp 185 239
imp 167 240
all 241
all 242
all 243
all 244
all 245
imp 246 87
imp 161 247
imp 146 248
imp 131 249
imp 115 250
all 251
all 252
all 253
all 254
all 255
all 256
all 257
imp 258 10
imp 97 259
imp 260 10
imp 261 10
imp 81 262
imp 263 10"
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
= 7 168
imp 717 89
all 718
imp 719 89
imp 720 204
imp 204 720
imp 722 89
imp 721 723
imp 724 89
all 725
all 726
* 51 512
s 728
= 216 729
imp 730 89
all 731
imp 732 89
* 1 729
+ 734 0
= 519 735
imp 736 89
all 737
imp 738 89
imp 739 89
imp 733 740
imp 741 89
* 51 127
s 743
= 216 744
imp 745 89
all 746
imp 747 89
* 1 744
+ 749 0
= 364 750
imp 751 89
all 752
imp 753 89
imp 754 89
imp 748 755
imp 756 89
* 283 512
s 758
= 169 759
imp 760 89
all 761
imp 762 89
* 1 759
+ 764 17
= 519 765
imp 766 89
all 767
imp 768 89
imp 769 89
imp 763 770
imp 771 89
+ 563 1
= 773 690
imp 774 89
all 775
imp 776 89
v n11
* 563 778
s 779
= 562 780
imp 781 89
all 782
imp 783 89
v n12
* 1 780
+ 786 127
= 785 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 784 792
imp 793 89
v n9
* 563 795
s 796
= 665 797
imp 798 89
all 799
imp 800 89
v n10
* 1 797
+ 803 112
= 802 804
imp 805 89
all 806
imp 807 89
imp 808 89
imp 801 809
imp 810 89
s 563
* 812 778
s 813
= 169 814
imp 815 89
all 816
imp 817 89
* 1 814
+ 819 17
= 785 820
imp 821 89
all 822
imp 823 89
imp 824 89
imp 818 825
imp 826 89
* 812 795
s 828
= 7 829
imp 830 89
all 831
imp 832 89
* 1 829
+ 834 5
= 802 835
imp 836 89
all 837
imp 838 89
imp 839 89
imp 833 840
imp 841 89
+ 112 17
s 843
= 8 844
imp 842 845
imp 827 846
imp 811 847
imp 794 848
imp 777 849
all 850
all 851
all 852
all 853
all 854
imp 855 201
imp 624 856
imp 772 857
imp 757 858
imp 742 859
all 860
all 861
all 862
all 863
all 864
all 865
all 866
imp 867 89
imp 727 868
imp 869 89
hyp
mp 716 871 871
mp 727 871 871
mp 867 873 871
intro 874
mp 870 872 875
intro 876
intro 877
= 113 112
imp 879 89
all 880
imp 881 89
= 128 127
imp 883 89
all 884
imp 885 89
* 561 519
s 887
= 665 888
imp 889 89
all 890
imp 891 89
* 1 888
+ 893 112
= 690 894
imp 895 89
all 896
imp 897 89
imp 898 89
imp 892 899
imp 900 89
* 561 364
s 902
= 7 903
imp 904 89
all 905
imp 906 89
* 1 903
+ 908 5
= 512 909
imp 910 89
all 911
imp 912 89
imp 913 89
imp 907 914
imp 915 89
imp 916 372
imp 901 917
imp 886 918
+ 364 1
= 920 364
imp 921 89
all 922
imp 923 89
* 563 690
s 925
= 169 926
imp 927 89
all 928
imp 929 89
* 1 926
+ 931 17
= 795 932
imp 933 89
all 934
imp 935 89
imp 936 89
imp 930 937
imp 938 89
* 563 512
s 940
= 7 941
imp 942 89
all 943
imp 944 89
* 1 941
+ 946 5
= 519 947
imp 948 89
all 949
imp 950 89
imp 951 89
imp 945 952
imp 953 89
imp 954 360
imp 939 955
imp 924 956
all 957
= 113 512
imp 959 89
all 960
imp 961 89
* 283 795
s 963
= 169 964
imp 965 89
all 966
imp 967 89
* 1 964
+ 969 17
= 802 970
imp 971 89
all 972
imp 973 89
imp 974 89
imp 968 975
imp 976 89
* 283 519
s 978
= 7 979
imp 980 89
all 981
imp 982 89
* 1 979
+ 984 5
= 690 985
imp 986 89
all 987
imp 988 89
imp 989 89
imp 983 990
imp 991 89
imp 992 201
imp 977 993
imp 962 994
all 995
all 996
= 665 512
imp 998 89
all 999
imp 1000 89
s 283
* 1002 795
s 1003
= 169 1004
imp 1005 89
all 1006
imp 1007 89
* 1 1004
+ 1009 17
= 802 1010
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 1008 1015
imp 1016 89
* 1002 519
s 1018
= 7 1019
imp 1020 89
all 1021
imp 1022 89
* 1 1019
+ 1024 5
= 690 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
imp 1023 1030
imp 1031 89
= 8 168
imp 1032 1033
imp 1017 1034
imp 1001 1035
all 1036
all 1037
imp 997 1038
all 1039
= 2 364
imp 1041 89
all 1042
imp 1043 89
* 51 690
s 1045
= 169 1046
imp 1047 89
all 1048
imp 1049 89
* 1 1046
+ 1051 17
= 795 1052
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
imp 1050 1057
imp 1058 89
= 7 729
imp 1060 89
all 1061
imp 1062 89
+ 734 5
= 519 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1063 1069
imp 1070 89
= 8 0
imp 1071 1072
imp 1059 1073
imp 1044 1074
all 1075
all 1076
ind 997
= 18 1
+ 0 5
= 1080 1
+ 0 0
add0 0
law 1083
= 1080 2
* 51 519
s 1086
= 169 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 17
= 690 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
= 7 1087
imp 1101 89
all 1102
imp 1103 89
+ 1092 5
= 690 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 1104 1110
imp 1111 89
imp 1112 104
imp 1100 1113
= 7 1046
imp 1115 89
all 1116
imp 1117 89
+ 1051 5
= 795 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
imp 1118 1124
imp 1125 89
imp 1126 104
imp 1059 1127
all 1128
= 7 964
imp 1130 89
all 1131
imp 1132 89
+ 969 5
= 802 1134
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
imp 1133 1139
imp 1140 89
imp 1141 104
imp 977 1142
all 1143
all 1144
= 778 462
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
imp 460 1150
imp 1151 89
= 778 617
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
imp 616 1157
imp 1158 89
imp 1159 104
imp 1152 1160
all 1161
all 1162
all 1163
spec 630 512 871
spec 1164 364 1165
spec 1145 0 1166
spec 1129 1 1167
spec 1114 0 1168
mp 1071 1169 871
mp 742 1170 871
refl 2
law 1172
subst 1085 1 0 1171 1173
subst 1081 1082 0 1084 1174
= 18 13
= 216 1046
imp 1177 89
all 1178
imp 1179 89
+ 1051 0
= 795 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1180 1186
imp 1187 89
* 51 795
s 1189
= 665 1190
imp 1191 89
all 1192
imp 1193 89
* 1 1190
+ 1195 112
= 802 1196
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
imp 1194 1201
imp 1202 89
= 7 1190
imp 1204 89
all 1205
imp 1206 89
+ 1195 5
= 802 1208
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
imp 1207 1213
imp 1214 89
= 17 1
imp 1215 1216
imp 1203 1217
* 51 802
s 1219
= 169 1220
imp 1221 89
all 1222
imp 1223 89
* 1 1220
+ 1225 17
= 778 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1224 1231
imp 1232 89
= 7 1220
imp 1234 89
all 1235
imp 1236 89
+ 1225 5
= 778 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1237 1243
imp 1244 89
imp 1245 104
imp 1233 1246
all 1247
* 283 778
s 1249
= 169 1250
imp 1251 89
all 1252
imp 1253 89
* 1 1250
+ 1255 17
= 785 1256
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
imp 1254 1261
imp 1262 89
= 7 1250
imp 1264 89
all 1265
imp 1266 89
+ 1255 5
= 785 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1267 1273
imp 1274 89
imp 1275 104
imp 1263 1276
all 1277
all 1278
v n13
= 1280 462
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
imp 460 1285
imp 1286 89
= 1280 617
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
imp 616 1292
imp 1293 89
imp 1294 104
imp 1287 1295
all 1296
all 1297
all 1298
spec 630 690 871
spec 1299 519 1300
spec 1279 0 1301
spec 1248 5 1302
spec 1218 0 1303
mp 1059 1304 871
mp 1188 1305 871
refl 8
law 1307
subst 1176 5 0 1306 1308
subst 1079 2 0 1175 1309
intro 1310
intro 1311
intro 1312
gen 1313
gen 1314
mp 1077 1078 1315
* 561 802
s 1317
= 7 1318
imp 1319 89
all 1320
imp 1321 89
* 1 1318
+ 1323 5
= 778 1324
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
imp 1322 1329
imp 1330 89
imp 1331 89
all 1332
* 168 778
s 1334
= 7 1335
imp 1336 89
all 1337
imp 1338 89
* 1 1335
+ 1340 5
= 785 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
imp 1339 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
= 1280 318
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
imp 307 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
all 1361
spec 335 795 871
spec 1362 690 1363
spec 1351 17 1364
= 18 283
= 7 797
imp 1367 89
all 1368
imp 1369 89
+ 803 5
= 802 1371
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
imp 1370 1376
imp 1377 89
imp 1378 89
all 1379
* 168 802
s 1381
= 7 1382
imp 1383 89
all 1384
imp 1385 89
* 1 1382
+ 1387 5
= 778 1388
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
imp 1386 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
= 785 318
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
imp 307 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
all 1408
spec 335 690 871
spec 1409 519 1410
spec 1398 112 1411
= 843 561
+ 127 112
= 1414 1
s 18
= 1416 193
= 169 780
imp 1418 89
all 1419
imp 1420 89
+ 786 17
= 785 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1421 1427
imp 1428 89
= 920 690
imp 1430 89
all 1431
imp 1432 89
+ 512 1
= 1434 795
imp 1435 89
all 1436
imp 1437 89
s 512
* 1439 785
s 1440
= 665 1441
imp 1442 89
all 1443
imp 1444 89
* 1 1441
+ 1446 112
= 1280 1447
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
imp 1445 1452
imp 1453 89
* 1439 802
s 1455
= 7 1456
imp 1457 89
all 1458
imp 1459 89
* 1 1456
+ 1461 5
= 778 1462
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
imp 1460 1467
imp 1468 89
= 25 364
imp 1469 1470
imp 1454 1471
imp 1438 1472
+ 519 1
= 1474 802
imp 1475 89
all 1476
imp 1477 89
s 519
* 1479 1280
s 1480
= 169 1481
imp 1482 89
all 1483
imp 1484 89
v n14
* 1 1481
+ 1487 17
= 1486 1488
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
imp 1485 1493
imp 1494 89
* 1479 778
s 1496
= 7 1497
imp 1498 89
all 1499
imp 1500 89
* 1 1497
+ 1502 5
= 785 1503
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
imp 1501 1508
imp 1509 89
= 8 512
imp 1510 1511
imp 1495 1512
imp 1478 1513
all 1514
spec 1515 5 871
spec 1473 1 1516
= 920 563
imp 1518 89
all 1519
imp 1520 89
= 1434 1439
imp 1522 89
all 1523
imp 1524 89
+ 1439 1
= 1526 5
imp 1527 89
all 1528
imp 1529 89
= 1434 5
imp 1531 89
all 1532
imp 1533 89
imp 1530 1534
imp 1525 1535
= 1474 17
imp 1537 89
all 1538
imp 1539 89
= 1474 5
imp 1541 89
all 1542
imp 1543 89
imp 108 1544
imp 1540 1545
all 1546
spec 125 127 871
spec 1547 561 1548
spec 1536 519 1549
spec 102 127 871
mp 1521 1550 1551
mp 777 1552 871
mp 1433 1517 1553
mp 1429 1554 871
mp 1378 1555 871
refl 9
law 1557
subst 1417 8 127 1556 1558
= 665 829
imp 1560 89
all 1561
imp 1562 89
+ 834 112
= 802 1564
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
imp 1563 1569
imp 1570 89
= 562 814
imp 1572 89
all 1573
imp 1574 89
+ 819 127
= 785 1576
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
imp 1575 1581
imp 1582 89
= 1526 795
imp 1584 89
all 1585
imp 1586 89
= 169 1456
imp 1588 89
all 1589
imp 1590 89
+ 1461 17
= 778 1592
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
imp 1591 1597
imp 1598 89
s 1439
* 1600 785
s 1601
= 773 1602
imp 1603 89
all 1604
imp 1605 89
* 1 1602
+ 1607 364
= 1280 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 1606 1613
imp 1614 89
* 1600 802
s 1616
= 7 1617
imp 1618 89
all 1619
imp 1620 89
* 1 1617
+ 1622 5
= 778 1623
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
imp 1621 1628
imp 1629 89
= 128 1416
imp 1630 1631
imp 1615 1632
imp 1599 1633
imp 1454 1634
imp 1587 1635
+ 1479 1
= 1637 802
imp 1638 89
all 1639
imp 1640 89
= 562 1481
imp 1642 89
all 1643
imp 1644 89
+ 1487 127
= 1486 1646
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
imp 1645 1651
imp 1652 89
= 665 1497
imp 1654 89
all 1655
imp 1656 89
+ 1502 112
= 785 1658
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
imp 1657 1663
imp 1664 89
s 1479
* 1666 1280
s 1667
= 169 1668
imp 1669 89
all 1670
imp 1671 89
* 1 1668
+ 1673 17
= 1486 1674
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
imp 1672 1679
imp 1680 89
* 1666 778
s 1682
= 7 1683
imp 1684 89
all 1685
imp 1686 89
* 1 1683
+ 1688 5
= 785 1689
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
imp 1687 1694
imp 1695 89
imp 1696 845
imp 1681 1697
imp 1665 1698
imp 1653 1699
imp 1641 1700
all 1701
s 690
+ 1703 1
= 1704 778
imp 1705 89
all 1706
imp 1707 89
* 1703 1486
s 1709
= 773 1710
imp 1711 89
all 1712
imp 1713 89
v n15
* 1 1710
+ 1716 364
= 1715 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1714 1722
imp 1723 89
* 1703 785
s 1725
= 665 1726
imp 1727 89
all 1728
imp 1729 89
* 1 1726
+ 1731 112
= 1280 1732
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
imp 1730 1737
imp 1738 89
s 1703
* 1740 1486
s 1741
= 169 1742
imp 1743 89
all 1744
imp 1745 89
* 1 1742
+ 1747 17
= 1715 1748
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 1746 1753
imp 1754 89
* 1740 785
s 1756
= 7 1757
imp 1758 89
all 1759
imp 1760 89
* 1 1757
+ 1762 5
= 1280 1763
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
imp 1761 1768
imp 1769 89
s 133
= 8 1771
imp 1770 1772
imp 1755 1773
imp 1739 1774
imp 1724 1775
imp 1708 1776
all 1777
all 1778
s 795
+ 1780 1
= 1781 785
imp 1782 89
all 1783
imp 1784 89
* 1780 1715
s 1786
= 562 1787
imp 1788 89
all 1789
imp 1790 89
v n16
* 1 1787
+ 1793 127
= 1792 1794
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
imp 1791 1799
imp 1800 89
* 1780 1280
s 1802
= 665 1803
imp 1804 89
all 1805
imp 1806 89
* 1 1803
+ 1808 112
= 1486 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 1807 1814
imp 1815 89
s 1780
* 1817 1715
s 1818
= 169 1819
imp 1820 89
all 1821
imp 1822 89
* 1 1819
+ 1824 17
= 1792 1825
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
imp 1823 1830
imp 1831 89
* 1817 1280
s 1833
= 7 1834
imp 1835 89
all 1836
imp 1837 89
* 1 1834
+ 1839 5
= 1486 1840
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
imp 1838 1845
imp 1846 89
imp 1847 845
imp 1832 1848
imp 1816 1849
imp 1801 1850
imp 1785 1851
all 1852
all 1853
all 1854
= 773 1280
imp 1856 89
all 1857
imp 1858 89
* 563 1792
s 1860
= 562 1861
imp 1862 89
all 1863
imp 1864 89
v n17
* 1 1861
+ 1867 127
= 1866 1868
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
imp 1865 1873
imp 1874 89
* 563 1486
s 1876
= 665 1877
imp 1878 89
all 1879
imp 1880 89
* 1 1877
+ 1882 112
= 1715 1883
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
imp 1881 1888
imp 1889 89
* 812 1792
s 1891
= 169 1892
imp 1893 89
all 1894
imp 1895 89
* 1 1892
+ 1897 17
= 1866 1898
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
imp 1896 1903
imp 1904 89
* 812 1486
s 1906
= 7 1907
imp 1908 89
all 1909
imp 1910 89
* 1 1907
+ 1912 5
= 1715 1913
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 1911 1918
imp 1919 89
imp 1920 845
imp 1905 1921
imp 1890 1922
imp 1875 1923
imp 1859 1924
all 1925
all 1926
all 1927
all 1928
spec 1929 127 871
spec 1855 5 1930
spec 1779 1 1931
spec 1702 112 1932
spec 1636 17 1933
mp 777 1934 871
mp 1429 1935 871
mp 1378 1936 871
mp 1583 1937 871
mp 1571 1938 871
subst 1415 9 561 1559 1939
mp 1413 871 1940
intro 1941
gen 1942
mp 1380 1412 1943
intro 1944
dne 1945
mp 1366 871 1946
intro 1947
gen 1948
mp 1333 1365 1949
intro 1950
dne 1951
intro 1952
intro 1953
intro 1954
gen 1955
gen 1956
intro 1957
gen 1958
mp 1040 1316 1959
spec 997 17 1960
spec 958 5 1961
spec 919 1 1962
spec 92 17 871
mp 882 1963 1964
mp 772 1965 871
mp 624 1966 871
intro 1967
intro 1968
intro 1969
intro 1970
intro 1971
gen 1972
gen 1973
gen 1974
gen 1975
gen 1976
gen 1977
gen 1978
mp 867 878 1979
intro 1980
spec 252 1 871
spec 251 5 1982
mp 720 1983 871
intro 1984
mp 721 871 1985
spec 175 1 871
spec 174 5 1987
mp 204 1988 871
intro 1989
mp 722 1986 1990
intro 1991
gen 1992
gen 1993
mp 727 1981 1994
intro 1995
imp 363 268
imp 229 1997
all 1998
+ 364 17
+ 2000 1
= 2001 5
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
imp 1999 2006
imp 2007 89
imp 2008 89
imp 229 2009
imp 2010 89
imp 2011 89
all 2012
+ 512 112
+ 2014 1
= 2015 5
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
imp 271 2020
imp 2021 89
imp 2022 89
imp 229 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
spec 281 113 871
spec 2028 5 2029
* 563 5
s 2031
= 562 2032
imp 2033 89
all 2034
imp 2035 89
* 1 2032
+ 2037 127
= 17 2038
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
imp 2036 2043
imp 2044 89
= 169 519
imp 2046 89
all 2047
imp 2048 89
* 168 690
s 2050
= 7 2051
imp 2052 89
all 2053
imp 2054 89
* 1 2051
+ 2056 5
= 795 2057
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
imp 2055 2062
imp 2063 89
imp 2064 325
imp 2049 2065
all 2066
all 2067
imp 2068 89
imp 2045 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 699 650
imp 683 2078
all 2079
all 2080
imp 2081 89
all 2082
= 920 5
imp 2084 89
all 2085
imp 2086 89
= 8 364
imp 2088 89
all 2089
imp 2090 89
imp 2091 268
imp 229 2092
all 2093
imp 2064 650
imp 2049 2095
all 2096
all 2097
imp 2098 89
all 2099
imp 2100 89
imp 1534 2101
imp 2094 2102
imp 229 2103
* 168 795
s 2105
= 7 2106
imp 2107 89
all 2108
imp 2109 89
* 1 2106
+ 2111 5
= 802 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 2110 2117
imp 2118 89
imp 2119 650
imp 511 2120
all 2121
all 2122
imp 2123 89
all 2124
imp 2125 89
imp 1544 2126
imp 271 2127
imp 229 2128
all 2129
+ 690 1
= 2131 5
imp 2132 89
all 2133
imp 2134 89
= 778 521
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
imp 518 2140
imp 2141 89
imp 2142 650
imp 511 2143
all 2144
all 2145
imp 2146 89
all 2147
imp 2148 89
imp 2135 2149
imp 271 2150
imp 229 2151
all 2152
all 2153
spec 663 127 871
spec 2154 112 2155
spec 2130 17 2156
spec 2104 1 2157
mp 229 2158 871
mp 1999 2159 871
= 920 2000
imp 2161 89
all 2162
imp 2163 89
= 1434 2014
imp 2165 89
all 2166
imp 2167 89
imp 2019 1534
imp 2168 2169
+ 127 5
spec 1547 2171 1548
spec 2170 1 2172
= 2171 2171
spec 2162 5 871
refl 2171
law 2176
mp 2174 2175 2177
intro 2178
mp 2164 2173 2179
mp 2005 2180 871
mp 2087 2160 2181
* 1439 5
s 2183
= 773 2184
imp 2185 89
all 2186
imp 2187 89
* 1 2184
+ 2189 364
= 17 2190
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
imp 2188 2195
imp 2196 89
= 169 690
imp 2198 89
all 2199
imp 2200 89
imp 2119 325
imp 2201 2202
all 2203
all 2204
imp 2205 89
imp 2197 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
* 563 112
s 2215
= 562 2216
imp 2217 89
all 2218
imp 2219 89
* 1 2216
+ 2221 127
= 5 2222
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
imp 2220 2227
imp 2228 89
= 7 381
imp 2230 89
all 2231
imp 2232 89
* 1 381
+ 2234 5
= 127 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 2233 2240
imp 2241 89
= 112 2235
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
imp 2233 2247
imp 2248 89
imp 2242 2249
imp 2049 2250
all 2251
all 2252
imp 2253 89
imp 2229 2254
imp 2255 89
imp 2256 89
all 2257
imp 2091 416
imp 229 2259
all 2260
imp 1511 89
all 2262
imp 2263 89
imp 2264 497
imp 229 2265
all 2266
* 1439 127
s 2268
= 169 2269
imp 2270 89
all 2271
imp 2272 89
* 1 2269
+ 2274 17
= 5 2275
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 2273 2280
imp 2281 89
= 364 521
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
imp 518 2287
imp 2288 89
imp 2289 535
imp 2201 2290
all 2291
all 2292
imp 2293 89
imp 2282 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 264 2299
imp 2267 2300
imp 493 2301
imp 264 368
imp 229 2303
all 2304
= 169 384
imp 2306 89
all 2307
imp 2308 89
* 1 384
+ 2310 17
= 5 2311
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
imp 2309 2316
imp 2317 89
= 512 692
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 689 2323
imp 2324 89
= 112 692
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 689 2330
imp 2331 89
imp 2325 2332
imp 511 2333
all 2334
all 2335
imp 2336 89
imp 2318 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 363 2342
imp 2305 2343
imp 359 2344
all 2345
spec 551 1 871
spec 550 5 2347
spec 2346 112 2348
spec 2302 17 2349
mp 225 2350 871
mp 2261 2351 871
= 2015 17
imp 2353 89
all 2354
imp 2355 89
= 113 2014
imp 2357 89
all 2358
imp 2359 89
+ 519 127
= 128 2361
imp 2362 89
all 2363
imp 2364 89
+ 2361 1
= 2366 5
imp 2367 89
all 2368
imp 2369 89
imp 2370 635
imp 2365 2371
= 920 17
imp 2373 89
all 2374
imp 2375 89
imp 108 2087
imp 2376 2377
all 2378
spec 125 17 871
spec 2379 2000 2380
spec 2372 5 2381
+ 17 364
= 2383 2000
spec 2358 364 871
+ 1 112
= 113 2386
spec 15 17 871
spec 2387 364 2388
mp 2384 2385 2389
intro 2390
mp 2360 2382 2391
mp 2356 2392 871
mp 117 2352 2393
* 1479 5
s 2395
= 1526 2396
imp 2397 89
all 2398
imp 2399 89
* 1 2396
+ 2401 512
= 17 2402
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
imp 2400 2407
imp 2408 89
= 169 795
imp 2410 89
all 2411
imp 2412 89
imp 1395 325
imp 2413 2414
all 2415
all 2416
imp 2417 89
imp 2409 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
spec 2424 1 871
imp 2064 2249
imp 2049 2428
all 2429
all 2430
imp 2431 89
imp 2229 2432
imp 2433 89
spec 2209 17 871
mp 2229 871 871
= 665 690
imp 2437 89
all 2438
imp 2439 89
= 7 759
imp 2441 89
all 2442
imp 2443 89
+ 764 5
= 364 2445
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
imp 2444 2450
imp 2451 89
= 127 2445
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
imp 2444 2457
imp 2458 89
imp 2452 2459
imp 2440 2460
= 364 692
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
imp 689 2466
imp 2467 89
imp 2325 2468
imp 2413 2469
all 2470
spec 2471 5 871
spec 2461 1 2472
mp 2049 2473 871
imp 1141 2452
imp 2440 2475
imp 1395 2325
imp 2413 2477
all 2478
spec 2479 5 871
spec 2476 1 2480
mp 2049 2481 871
mp 2064 2482 871
mp 2242 2474 2483
intro 2484
intro 2485
gen 2486
gen 2487
mp 2431 2436 2488
intro 2489
mp 2434 2435 2490
intro 2491
mp 2211 2427 2492
intro 2493
intro 2494
mp 2253 871 871
intro 2496
intro 2497
mp 2255 871 2498
intro 2499
dne 2500
mp 2253 2495 2501
intro 2502
intro 2436
intro 2504
mp 2255 871 2505
intro 2506
dne 2507
mp 2229 2503 2508
intro 2509
mp 2256 2510 871
mp 2426 871 2511
intro 2512
gen 2513
mp 2258 2394 2514
intro 2515
dne 2516
mp 2214 871 2517
intro 2518
gen 2519
mp 2083 2182 2520
intro 2521
dne 2522
intro 2523
mp 2005 871 871
intro 2525
intro 2526
mp 2007 871 2527
intro 2528
dne 2529
mp 2005 2524 2530
intro 2531
mp 1999 871 871
intro 2533
intro 2534
mp 2007 871 2535
intro 2536
dne 2537
mp 1999 2532 2538
intro 2539
mp 2008 871 871
intro 2541
intro 2542
mp 2010 871 2543
intro 2544
dne 2545
mp 2008 2540 2546
intro 2547
mp 229 871 871
intro 2549
intro 2550
mp 2010 871 2551
intro 2552
dne 2553
mp 229 2548 2554
intro 2555
mp 2011 2556 871
mp 2077 871 2557
intro 2558
gen 2559
mp 2013 2030 2560
intro 2561
dne 2562
gen 2563
gen 2564
gen 2565
gen 2566
mp 716 1996 2567
intro 2568
= 169 127
imp 2570 89
all 2571
imp 2572 89
imp 699 2249
imp 2573 2574
all 2575
all 2576
imp 2577 89
all 2578
imp 2579 89
imp 264 2580
all 2581
= 25 17
imp 2583 89
all 2584
imp 2585 89
spec 2581 5 871
spec 92 5 871
mp 2586 2587 2588
intro 2589
= 169 561
imp 2591 89
all 2592
imp 2593 89
imp 2594 2574
all 2595
all 2596
imp 2597 89
all 2598
imp 2599 89
imp 423 2600
imp 2581 2601
all 2602
= 2 17
imp 2604 89
all 2605
imp 2606 89
= 169 0
imp 2608 89
all 2609
imp 2610 89
imp 2611 651
all 2612
all 2613
imp 2614 89
all 2615
imp 2616 89
imp 2607 2617
ind 2581
= 512 2235
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
imp 2233 2624
imp 2625 89
= 0 318
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
imp 307 2631
imp 2632 89
imp 2626 2633
imp 2611 2634
all 2635
all 2636
spec 2615 0 871
= 169 17
imp 2639 89
all 2640
imp 2641 89
spec 181 5 871
= 665 0
imp 2644 89
all 2645
imp 2646 89
= 665 5
imp 2648 89
all 2649
imp 2650 89
imp 97 2651
imp 2647 2652
= 562 17
imp 2654 89
all 2655
imp 2656 89
= 562 5
imp 2658 89
all 2659
imp 2660 89
imp 108 2661
imp 2657 2662
all 2663
spec 125 6 871
spec 2664 0 2665
spec 2653 5 2666
mp 2611 2667 871
spec 97 5 871
mp 2607 2668 2669
mp 2642 2643 2670
intro 2671
dne 2672
intro 2673
intro 2674
gen 2675
gen 2676
mp 2637 2638 2677
intro 2678
intro 2679
mp 2618 2619 2680
mp 264 871 871
= 169 563
imp 2683 89
all 2684
imp 2685 89
imp 2064 535
imp 2686 2687
all 2688
all 2689
imp 2690 89
all 2691
imp 2692 89
= 519 2445
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 2444 2698
imp 2699 89
imp 2700 89
all 2701
imp 699 89
all 2703
imp 2704 89
= 795 318
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 307 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
all 2715
spec 335 364 871
spec 2716 127 2717
spec 2705 5 2718
= 169 1439
imp 2720 89
all 2721
imp 2722 89
imp 2119 2332
imp 2723 2724
all 2725
all 2726
imp 2727 89
all 2728
imp 2729 89
= 169 903
imp 2731 89
all 2732
imp 2733 89
+ 908 17
= 5 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 2734 2740
imp 2741 89
imp 2468 2332
imp 683 2743
all 2744
all 2745
imp 2746 89
imp 2742 2747
imp 2748 89
imp 2749 89
all 2750
= 216 364
imp 2752 89
all 2753
imp 2754 89
= 59 512
imp 2756 89
all 2757
imp 2758 89
imp 2091 2759
imp 229 2760
all 2761
= 169 941
imp 2763 89
all 2764
imp 2765 89
+ 946 17
= 5 2767
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 2766 2772
imp 2773 89
= 512 2057
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
imp 2055 2779
imp 2780 89
= 112 2057
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
imp 2055 2786
imp 2787 89
imp 2781 2788
imp 2049 2789
all 2790
all 2791
imp 2792 89
imp 2774 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2091 2798
imp 2762 2799
imp 2755 2800
= 216 512
imp 2802 89
all 2803
imp 2804 89
= 59 519
imp 2806 89
all 2807
imp 2808 89
imp 264 2809
imp 229 2810
all 2811
= 169 979
imp 2813 89
all 2814
imp 2815 89
+ 984 17
= 5 2817
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
imp 2816 2822
imp 2823 89
= 519 2112
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 2110 2829
imp 2830 89
= 112 2112
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
imp 2110 2836
imp 2837 89
imp 2831 2838
imp 511 2839
all 2840
all 2841
imp 2842 89
imp 2824 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
imp 2264 2848
imp 2812 2849
imp 2805 2850
all 2851
= 690 521
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
imp 518 2857
imp 2858 89
imp 2859 535
imp 511 2860
all 2861
all 2862
imp 2863 89
imp 507 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 264 2869
imp 500 2870
imp 493 2871
all 2872
all 2873
spec 551 5 871
spec 2874 112 2875
spec 2852 17 2876
spec 2801 1 2877
mp 359 2878 871
= 8 519
imp 2880 89
all 2881
imp 2882 89
imp 2883 2759
imp 229 2884
spec 2885 1 871
mp 229 2886 871
= 128 512
imp 2888 89
all 2889
imp 2890 89
imp 1470 89
all 2892
imp 2893 89
imp 2087 108
imp 2894 2895
spec 125 1 871
spec 124 112 2897
spec 2896 364 2898
mp 363 2899 871
mp 2891 2900 871
mp 2264 2887 2901
intro 2902
intro 2903
gen 2904
mp 371 2879 2905
= 1474 127
imp 2907 89
all 2908
imp 2909 89
= 25 690
imp 2911 89
all 2912
imp 2913 89
imp 2135 108
imp 2914 2915
spec 124 512 2897
spec 2916 112 2917
= 7 888
imp 2919 89
all 2920
imp 2921 89
+ 893 5
= 690 2923
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
imp 2922 2928
imp 2929 89
= 8 690
imp 2931 89
all 2932
imp 2933 89
imp 2930 2934
= 8 795
imp 2936 89
all 2937
imp 2938 89
imp 2064 2939
all 2940
= 802 318
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
imp 307 2946
imp 2947 89
= 8 802
imp 2949 89
all 2950
imp 2951 89
imp 2948 2952
all 2953
all 2954
spec 556 512 871
spec 2955 364 2956
spec 2941 17 2957
spec 2935 1 2958
mp 2700 2959 871
mp 2883 2918 2960
mp 2910 2961 871
mp 363 2906 2962
= 169 1479
imp 2964 89
all 2965
imp 2966 89
imp 1395 2788
imp 2967 2968
all 2969
all 2970
imp 2971 89
all 2972
imp 2973 89
spec 2972 1 871
= 5 364
imp 2976 89
= 665 519
imp 2978 89
all 2979
imp 2980 89
* 283 690
s 2982
= 7 2983
imp 2984 89
all 2985
imp 2986 89
* 1 2983
+ 2988 5
= 512 2989
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
imp 2987 2994
imp 2995 89
= 127 2989
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
imp 2987 3001
imp 3002 89
imp 2996 3003
imp 2981 3004
= 364 2112
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 2110 3010
imp 3011 89
imp 2831 3012
imp 2201 3013
all 3014
spec 3015 5 871
spec 3005 1 3016
mp 683 3017 871
* 283 802
s 3019
= 7 3020
imp 3021 89
all 3022
imp 3023 89
* 1 3020
+ 3025 5
= 778 3026
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
imp 3024 3031
imp 3032 89
imp 3033 2996
imp 2981 3034
imp 1348 2831
imp 2201 3036
all 3037
spec 3038 5 871
spec 3035 1 3039
mp 683 3040 871
mp 2119 3041 871
mp 2468 3018 3042
intro 3043
= 25 512
imp 3045 89
all 3046
imp 3047 89
imp 1216 89
imp 3049 2651
imp 121 3050
spec 210 5 871
spec 3051 364 3052
= 665 6
imp 3054 89
all 3055
imp 3056 89
imp 3057 121
spec 252 5 871
spec 3058 364 3059
mp 2723 3060 871
mp 3048 3053 3061
mp 2977 3062 871
mp 683 3044 3063
mp 2332 871 3064
intro 3065
* 6 690
s 3067
= 169 3068
imp 3069 89
all 3070
imp 3071 89
* 1 3068
+ 3073 17
= 127 3074
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
imp 3072 3079
imp 3080 89
= 1 17
refl 5
law 3083
subst 3082 5 364 871 3084
* 1439 795
s 3086
= 7 3087
imp 3088 89
all 3089
imp 3090 89
* 1 3087
+ 3092 5
= 802 3093
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 3091 3098
imp 3099 89
* 1479 690
s 3101
= 7 3102
imp 3103 89
all 3104
imp 3105 89
* 1 3102
+ 3107 5
= 127 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
imp 3106 3113
imp 3114 89
= 562 3087
imp 3116 89
all 3117
imp 3118 89
+ 3092 127
= 802 3120
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
imp 3119 3125
imp 3126 89
* 1479 802
s 3128
= 773 3129
imp 3130 89
all 3131
imp 3132 89
* 1 3129
+ 3134 364
= 778 3135
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
imp 3133 3140
imp 3141 89
= 7 3129
imp 3143 89
all 3144
imp 3145 89
+ 3134 5
= 778 3147
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
imp 3146 3152
imp 3153 89
= 127 1
imp 3154 3155
imp 3142 3156
* 1703 778
s 3158
= 169 3159
imp 3160 89
all 3161
imp 3162 89
* 1 3159
+ 3164 17
= 785 3165
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
imp 3163 3170
imp 3171 89
= 7 3159
imp 3173 89
all 3174
imp 3175 89
+ 3164 5
= 785 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 3176 3182
imp 3183 89
imp 3184 104
imp 3172 3185
all 3186
* 283 785
s 3188
= 169 3189
imp 3190 89
all 3191
imp 3192 89
* 1 3189
+ 3194 17
= 1280 3195
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
imp 3193 3200
imp 3201 89
= 7 3189
imp 3203 89
all 3204
imp 3205 89
+ 3194 5
= 1280 3207
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
imp 3206 3212
imp 3213 89
imp 3214 104
imp 3202 3215
all 3216
all 3217
= 1486 462
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
imp 460 3223
imp 3224 89
= 1486 617
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
imp 616 3230
imp 3231 89
imp 3232 104
imp 3225 3233
all 3234
all 3235
all 3236
spec 630 795 871
spec 3237 690 3238
spec 3218 364 3239
spec 3187 112 3240
spec 3157 1 3241
mp 3127 3242 871
mp 3100 3243 871
subst 3115 112 1 3244 871
intro 3245
* 6 802
s 3247
= 169 3248
imp 3249 89
all 3250
imp 3251 89
* 1 3248
+ 3253 17
= 778 3254
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
imp 3252 3259
imp 3260 89
= 1 512
refl 364
law 3263
subst 3262 364 5 3085 3264
subst 3261 5 364 3265 871
mp 3100 3246 3266
subst 3081 364 5 3085 3267
mp 2332 871 3268
intro 3269
mp 2977 3066 3270
intro 3271
dne 3272
intro 3273
intro 3274
gen 3275
gen 3276
mp 2727 2975 3277
intro 3278
intro 3279
mp 2746 871 871
intro 3281
intro 3282
mp 2748 871 3283
intro 3284
dne 3285
mp 2746 3280 3286
intro 3287
mp 2742 871 871
intro 3289
intro 3290
mp 2748 871 3291
intro 3292
dne 3293
mp 2742 3288 3294
intro 3295
mp 2749 3296 871
mp 2974 871 3297
intro 3298
gen 3299
mp 2751 2963 3300
intro 3301
dne 3302
mp 2730 871 3303
intro 3304
gen 3305
mp 2702 2719 3306
intro 3307
dne 3308
mp 2693 871 3309
intro 3310
gen 3311
mp 2579 2682 3312
intro 3313
dne 3314
intro 3315
= 25 168
imp 3317 89
all 3318
imp 3319 89
imp 186 108
imp 3320 3321
spec 124 193 2897
spec 3322 17 3323
spec 102 1 871
mp 102 3324 3325
mp 423 3326 871
mp 264 3316 3327
intro 3328
intro 3329
gen 3330
mp 2603 2681 3331
mp 2582 2590 3332
intro 3333
intro 3334
intro 3335
gen 3336
gen 3337
gen 3338
gen 3339
mp 664 2569 3340
intro 3341
+ 470 5
= 3343 364
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
imp 616 3348
imp 3349 89
+ 470 17
= 3351 364
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
imp 460 3356
imp 3357 89
= 665 903
imp 3359 89
all 3360
imp 3361 89
* 903 1
+ 3363 112
= 3364 512
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
imp 3362 3369
imp 3370 89
+ 3363 5
= 3372 512
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
imp 907 3377
imp 3378 89
imp 3379 1216
imp 3371 3380
* 941 1
+ 3382 17
= 3383 519
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
imp 2766 3388
imp 3389 89
+ 3382 5
= 3391 519
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
imp 945 3396
imp 3397 89
imp 3398 104
imp 3390 3399
all 3400
= 587 690
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
imp 586 3406
imp 3407 89
= 289 690
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 287 3413
imp 3414 89
imp 3415 104
imp 3408 3416
all 3417
all 3418
spec 606 127 871
spec 3419 302 3420
spec 3401 5 3421
spec 3381 1 3422
imp 916 3379
* 514 1
+ 3425 5
= 3426 519
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
imp 518 3431
imp 3432 89
imp 528 3433
all 3434
= 690 318
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
imp 307 3440
imp 3441 89
= 309 690
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
imp 307 3447
imp 3448 89
imp 3442 3449
all 3450
all 3451
spec 611 127 871
spec 3452 112 3453
spec 3435 17 3454
spec 3424 5 3455
mp 469 3456 871
mp 3358 3423 3457
spec 3424 1 3455
mp 624 3459 871
mp 3350 3458 3460
intro 3461
intro 3462
gen 3463
gen 3464
gen 3465
gen 3466
gen 3467
mp 631 3342 3468
intro 3469
mp 307 871 871
intro 3471
intro 3472
mp 324 871 3473
intro 3474
dne 3475
mp 307 871 3476
mp 322 871 871
intro 3478
intro 3479
mp 324 871 3480
intro 3481
dne 3482
spec 3353 1 871
* 428 5
+ 3485 17
= 3486 1
= 1 364
refl 127
law 3489
subst 3488 127 318 871 3490
= 3486 42
= 470 461
spec 66 303 871
spec 3493 1 3494
refl 309
law 3496
subst 3492 308 317 3495 3497
subst 3487 318 127 3491 3498
mp 310 3484 3499
intro 3500
mp 3355 871 3501
intro 3502
gen 3503
mp 321 3483 3504
intro 3505
dne 3506
mp 313 3477 3507
intro 3508
intro 3509
gen 3510
gen 3511
gen 3512
gen 3513
mp 612 3470 3514
intro 3515
imp 573 89
all 3517
= 112 17
+ 568 17
= 569 3520
+ 1 127
= 3522 2386
= 127 112
imp 3523 3524
+ 1 364
= 3526 13
= 364 5
imp 3527 3528
all 3529
spec 46 112 871
spec 3530 17 3531
spec 3525 568 3532
* 563 17
+ 3534 127
= 3535 1
= 512 1
* 563 1
+ 3538 112
+ 3534 112
= 3539 3540
= 1 5
imp 264 1216
imp 121 3543
spec 214 5 871
spec 3544 1 3545
= 665 563
imp 3547 89
all 3548
imp 3549 89
= 562 1439
imp 3551 89
all 3552
imp 3553 89
+ 2031 112
= 3555 512
+ 3538 127
= 3557 512
imp 3558 204
imp 3556 3559
imp 3554 3560
= 773 1479
imp 3562 89
all 3563
imp 3564 89
+ 2183 127
= 3566 519
* 1439 1
+ 3568 364
= 3569 519
imp 3570 204
imp 3567 3571
imp 3565 3572
all 3573
= 1526 1703
imp 3575 89
all 3576
imp 3577 89
+ 2395 364
= 3579 690
* 1479 1
+ 3581 17
= 3582 690
imp 3583 204
imp 3580 3584
imp 3578 3585
all 3586
all 3587
= 562 1780
imp 3589 89
all 3590
imp 3591 89
* 1703 5
+ 3593 112
= 3594 795
* 1703 1
+ 3596 17
= 3597 795
imp 3598 204
imp 3595 3599
imp 3592 3600
all 3601
all 3602
all 3603
= 569 802
= 572 802
imp 3606 204
imp 3605 3607
imp 567 3608
all 3609
all 3610
all 3611
all 3612
spec 581 364 871
spec 3613 127 3614
spec 3604 17 3615
spec 3588 112 3616
spec 3574 1 3617
spec 3561 5 3618
mp 3550 3619 871
mp 573 3620 871
mp 570 3621 871
mp 108 3546 3622
= 773 1439
imp 3624 89
all 3625
imp 3626 89
= 3535 512
= 3539 512
imp 3629 264
imp 3628 3630
imp 3627 3631
= 1526 1479
imp 3633 89
all 3634
imp 3635 89
+ 2183 364
= 3637 519
+ 3568 127
= 3639 519
imp 3640 204
imp 3638 3641
imp 3636 3642
all 3643
= 1637 1703
imp 3645 89
all 3646
imp 3647 89
+ 2395 512
= 3649 690
imp 3650 3584
imp 3648 3651
all 3652
all 3653
spec 3604 112 3615
spec 3654 17 3655
spec 3644 5 3656
spec 3632 1 3657
mp 567 3658 871
mp 570 3659 871
mp 573 3660 871
mp 204 3623 3661
subst 3082 5 1 3662 3084
refl 1
law 3664
subst 3542 1 5 3663 3665
refl 3520
law 3667
subst 3541 5 1 3666 3668
= 1 3555
refl 572
law 3671
subst 3670 572 364 871 3672
subst 3537 572 3520 3669 3673
subst 3536 364 3520 3674 871
mp 3521 3533 3675
mp 3519 871 3676
intro 3677
gen 3678
mp 3518 871 3679
intro 3680
dne 3681
mp 37 871 3682
intro 3683
gen 3684
mp 590 871 3685
intro 3686
dne 3687
intro 3688
mp 598 871 871
intro 3690
intro 3691
mp 600 871 3692
intro 3693
dne 3694
mp 598 3689 3695
intro 3696
mp 287 871 871
intro 3698
intro 3699
mp 600 871 3700
intro 3701
dne 3702
mp 287 3697 3703
intro 3704
mp 601 3705 871
intro 3706
mp 591 871 871
intro 3708
intro 3709
mp 593 871 3710
intro 3711
dne 3712
mp 591 3707 3713
intro 3714
mp 586 871 871
intro 3716
intro 3717
mp 593 871 3718
intro 3719
dne 3720
mp 586 3715 3721
intro 3722
mp 594 3723 871
intro 3724
intro 3725
gen 3726
gen 3727
gen 3728
gen 3729
mp 607 3516 3730
intro 3731
s 3535
+ 3733 1
= 3734 3535
imp 3735 89
all 3736
imp 3737 89
spec 181 569 871
+ 3555 1
= 3740 3535
imp 3741 89
all 3742
imp 3743 89
= 3734 3555
imp 3745 89
all 3746
imp 3747 89
* 1439 112
+ 3749 364
s 3750
+ 3751 1
* 1439 17
+ 3753 127
= 3752 3754
imp 3755 89
all 3756
imp 3757 89
+ 3754 1
= 3759 5
imp 3760 89
all 3761
imp 3762 89
= 3752 5
imp 3764 89
all 3765
imp 3766 89
imp 3763 3767
imp 3758 3768
* 1479 127
+ 3770 512
s 3771
+ 3772 1
= 3773 17
imp 3774 89
all 3775
imp 3776 89
= 3773 5
imp 3778 89
all 3779
imp 3780 89
imp 108 3781
imp 3777 3782
all 3783
s 569
spec 125 3785 871
spec 3784 572 3786
spec 3769 569 3787
+ 3534 563
+ 3789 1
= 3790 3555
imp 3791 89
all 3792
imp 3793 89
= 3734 3789
imp 3795 89
all 3796
imp 3797 89
+ 3749 1439
= 3752 3799
imp 3800 89
all 3801
imp 3802 89
+ 3799 1
= 3804 5
imp 3805 89
all 3806
imp 3807 89
imp 3808 3767
imp 3803 3809
+ 568 561
spec 3784 3811 3786
spec 3810 572 3812
+ 3534 561
+ 3814 1
= 3815 3789
imp 3816 89
all 3817
imp 3818 89
= 3734 3814
imp 3820 89
all 3821
imp 3822 89
+ 3749 563
= 3752 3824
imp 3825 89
all 3826
imp 3827 89
+ 3824 1
= 3829 5
imp 3830 89
all 3831
imp 3832 89
imp 3833 3767
imp 3828 3834
+ 568 283
spec 3784 3836 3786
spec 3835 3811 3837
= 3785 3836
= 3733 1
imp 3840 3767
spec 110 3785 871
spec 3841 3836 3842
= 1 3814
addS 568 112
law 3845
refl 3836
law 3847
subst 3844 3836 3785 3846 3848
mp 3839 3843 3849
mp 3823 3838 3850
+ 3534 1
= 3852 3534
imp 3853 89
all 3854
imp 3855 89
+ 3749 1
= 3857 3749
imp 3858 89
all 3859
imp 3860 89
= 773 5
imp 3862 89
all 3863
imp 3864 89
+ 3749 5
= 3829 3866
imp 3867 89
all 3868
imp 3869 89
imp 3865 3870
imp 3861 3871
+ 3770 1
= 3873 3770
imp 3874 89
all 3875
imp 3876 89
+ 3770 17
+ 3878 1
+ 3770 5
= 3879 3880
imp 3881 89
all 3882
imp 3883 89
imp 108 3884
imp 3877 3885
all 3886
* 1703 364
+ 3888 1
= 3889 112
imp 3890 89
all 3891
imp 3892 89
+ 3888 17
+ 3894 1
= 3895 135
imp 3896 89
all 3897
imp 3898 89
imp 108 3899
imp 3893 3900
all 3901
all 3902
spec 144 568 871
spec 3903 568 3904
spec 3887 283 3905
spec 3872 561 3906
spec 92 568 871
mp 3856 3907 3908
mp 567 3909 871
mp 3819 3851 3910
mp 3798 3813 3911
+ 2031 1
= 3913 3555
imp 3914 89
all 3915
imp 3916 89
= 3790 2031
imp 3918 89
all 3919
imp 3920 89
= 3804 3753
imp 3922 89
all 3923
imp 3924 89
+ 3753 1
= 3926 5
imp 3927 89
all 3928
imp 3929 89
imp 3930 3808
imp 3925 3931
+ 3770 1479
+ 3933 1
= 3934 17
imp 3935 89
all 3936
imp 3937 89
= 3934 5
imp 3939 89
all 3940
imp 3941 89
imp 108 3942
imp 3938 3943
all 3944
spec 125 3811 871
spec 3945 571 3946
spec 3932 572 3947
* 563 168
+ 3949 1
= 3950 2031
imp 3951 89
all 3952
imp 3953 89
= 3790 3949
imp 3955 89
all 3956
imp 3957 89
* 1439 283
= 3804 3959
imp 3960 89
all 3961
imp 3962 89
+ 3959 1
= 3964 5
imp 3965 89
all 3966
imp 3967 89
imp 3968 3808
imp 3963 3969
* 561 6
spec 3945 3971 3946
spec 3970 571 3972
= 3811 3971
= 3789 1
imp 3975 3808
spec 110 3811 871
spec 3976 3971 3977
= 1 3949
mulS 561 5
law 3980
refl 3971
law 3982
subst 3979 3971 3811 3981 3983
mp 3974 3978 3984
mp 3958 3973 3985
= 773 563
imp 3987 89
all 3988
imp 3989 89
= 1526 1439
imp 3991 89
all 3992
imp 3993 89
= 3964 2183
imp 3995 89
all 3996
imp 3997 89
imp 2651 3998
imp 3994 3999
= 1637 1479
imp 4001 89
all 4002
imp 4003 89
* 1479 17
+ 4005 1
= 4006 2395
imp 4007 89
all 4008
imp 4009 89
imp 108 4010
imp 4004 4011
all 4012
= 1704 112
imp 4014 89
all 4015
imp 4016 89
* 1703 17
+ 4018 1
= 4019 148
imp 4020 89
all 4021
imp 4022 89
imp 108 4023
imp 4017 4024
all 4025
all 4026
spec 157 561 871
spec 4027 561 4028
spec 4013 6 4029
spec 4000 1 4030
spec 92 561 871
mp 3990 4031 4032
mp 186 4033 871
mp 3954 3986 4034
mp 3921 3948 4035
= 572 572
spec 3915 17 871
mp 4037 4038 3672
intro 4039
mp 3917 4036 4040
mp 3794 3912 4041
mp 3748 3788 4042
= 572 569
= 3555 1
imp 4045 3763
spec 110 572 871
spec 4046 569 4047
= 1 3535
refl 569
law 4050
subst 4049 569 364 871 4051
subst 4045 364 569 4052 871
mp 4044 4048 4053
mp 3744 4043 4054
mp 3738 3739 4055
intro 4056
imp 204 89
spec 559 1 871
spec 558 5 4059
mp 4058 4060 871
mp 186 4057 4061
intro 4062
dne 4063
intro 4064
intro 4065
intro 4066
gen 4067
gen 4068
gen 4069
gen 4070
gen 4071
gen 4072
mp 582 3732 4073
intro 4074
imp 3542 89
spec 210 1 871
spec 209 5 4077
imp 272 264
spec 206 5 871
spec 4079 1 4080
mp 200 4081 871
mp 204 4078 4082
imp 1216 121
spec 110 5 871
spec 4084 1 4085
subst 3542 1 5 871 3665
mp 104 4086 4087
mp 108 871 4088
intro 4089
mp 4076 4083 4090
intro 4091
gen 4092
gen 4093
mp 560 4075 4094
intro 4095
+ 5 317
= 4097 127
spec 2892 317 871
* 5 428
+ 17 4100
= 4101 1
= 25 42
spec 15 5 871
spec 4103 317 4104
subst 4102 318 127 3491 4105
mp 4098 4099 4106
intro 4107
mp 2894 871 4108
intro 4109
gen 4110
mp 321 3483 4111
intro 4112
dne 4113
intro 4114
gen 4115
gen 4116
gen 4117
gen 4118
mp 557 4096 4119
intro 4120
= 7 127
imp 4122 89
all 4123
imp 4124 89
* 6 364
s 4126
* 4127 1
* 903 17
s 4129
= 4128 4130
imp 4131 89
all 4132
imp 4133 89
imp 4125 4134
all 4135
imp 4136 89
all 4137
imp 204 368
imp 229 4139
all 4140
* 6 512
s 4142
* 4143 1
* 759 17
s 4145
= 4144 4146
imp 4147 89
all 4148
imp 4149 89
imp 423 4150
all 4151
imp 4152 89
all 4153
imp 4154 89
imp 4141 4155
imp 359 4156
spec 442 17 871
spec 4157 5 4158
mp 493 4159 871
mp 500 4160 871
+ 908 112
= 5 4162
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 3362 4167
imp 4168 89
imp 699 2332
imp 683 4170
all 4171
all 4172
imp 4173 89
imp 4169 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
s 3485
* 427 364
+ 4181 17
* 4180 4182
+ 364 4183
= 4184 462
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
imp 460 4189
imp 4190 89
* 941 112
s 4192
* 940 519
+ 4194 127
* 4193 4195
+ 519 4196
= 4197 521
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
imp 518 4202
imp 4203 89
imp 528 4204
imp 511 4205
all 4206
all 4207
imp 4208 89
imp 4191 4209
imp 4210 89
s 308
* 302 127
+ 4213 5
* 4212 4214
+ 127 4215
spec 4177 4216 871
= 25 427
imp 4218 89
all 4219
imp 4220 89
imp 121 3057
spec 175 5 871
spec 4222 302 4223
= 128 427
imp 4225 89
all 4226
imp 4227 89
= 25 127
imp 4229 89
all 4230
imp 4231 89
= 113 364
imp 4233 89
all 4234
imp 4235 89
imp 2087 121
imp 4236 4237
= 128 17
imp 4239 89
all 4240
imp 4241 89
imp 108 635
imp 4242 4243
all 4244
spec 125 5 871
spec 4245 112 4246
spec 4238 302 4247
mp 4232 4248 871
+ 743 1
= 4250 427
imp 4251 89
all 4252
imp 4253 89
= 128 743
imp 4255 89
all 4256
imp 4257 89
* 51 364
= 920 4259
imp 4260 89
all 4261
imp 4262 89
+ 4259 1
= 4264 5
imp 4265 89
all 4266
imp 4267 89
imp 4268 2087
imp 4263 4269
= 1434 17
imp 4271 89
all 4272
imp 4273 89
imp 108 1534
imp 4274 4275
all 4276
* 51 112
spec 125 112 871
spec 4277 4278 4279
spec 4270 302 4280
= 112 4278
imp 3155 2087
spec 110 112 871
spec 4283 4278 4284
= 1 743
spec 56 112 871
refl 4278
law 4288
subst 4286 4278 112 4287 4289
mp 4282 4285 4290
mp 4258 4281 4291
= 216 283
imp 4293 89
all 4294
imp 4295 89
= 216 561
imp 4297 89
all 4298
imp 4299 89
= 4264 568
imp 4301 89
all 4302
imp 4303 89
imp 2087 4304
imp 4300 4305
= 216 563
imp 4307 89
all 4308
imp 4309 89
* 51 17
+ 4311 1
= 4312 2031
imp 4313 89
all 4314
imp 4315 89
imp 108 4316
imp 4310 4317
all 4318
= 4312 148
imp 4320 89
all 4321
imp 4322 89
imp 108 4323
imp 493 4324
all 4325
all 4326
spec 157 51 871
spec 4327 168 4328
spec 4319 112 4329
spec 4306 112 4330
spec 220 17 871
mp 4296 4331 4332
spec 92 112 871
mp 886 4333 4334
mp 4254 4292 4335
mp 4228 4249 4336
mp 4221 4224 4337
mp 460 871 4338
* 1 4214
+ 4340 127
* 4341 303
+ 4342 5
= 4216 4343
spec 4186 4341 871
s 470
* 4346 4182
+ 364 4347
* 1 4182
+ 4349 364
* 4350 428
+ 4351 17
= 4348 4352
s 3363
* 902 512
+ 4355 5
* 4354 4356
+ 512 4357
* 1 4356
+ 4359 512
* 4360 903
+ 4361 5
= 4358 4362
all 4363
s 3382
* 940 17
+ 4366 5
* 4365 4367
+ 17 4368
* 1 4367
+ 4370 17
* 4371 941
+ 4372 5
= 4369 4373
all 4374
all 4375
spec 455 302 871
spec 4376 127 4377
spec 4364 5 4378
spec 4353 1 4379
mp 4344 4345 4380
intro 4381
mp 4188 4339 4382
intro 4383
mp 4191 871 4384
= 3425 4196
imp 4386 89
all 4387
imp 4388 89
= 690 2817
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
imp 2816 4394
imp 4395 89
* 979 1
= 4397 5
imp 4398 89
all 4399
imp 4400 89
+ 690 5
= 4402 2817
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
imp 2816 4407
imp 4408 89
imp 4401 4409
imp 4396 4410
+ 4355 112
* 4130 4412
* 561 690
s 4414
= 169 4415
imp 4416 89
all 4417
imp 4418 89
* 1 4415
+ 4420 17
= 795 4421
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
imp 4419 4426
imp 4427 89
* 4415 1
= 4429 5
imp 4430 89
all 4431
imp 4432 89
+ 795 5
= 4434 4421
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
imp 4419 4439
imp 4440 89
imp 4433 4441
imp 4428 4442
all 4443
* 964 1
= 4445 5
imp 4446 89
all 4447
imp 4448 89
+ 802 5
= 4450 970
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
imp 968 4455
imp 4456 89
imp 4449 4457
imp 977 4458
all 4459
all 4460
+ 778 5
= 4462 462
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
imp 460 4467
imp 4468 89
imp 474 4469
imp 1152 4470
all 4471
all 4472
all 4473
spec 488 512 871
spec 4474 364 4475
spec 4461 5 4476
spec 4444 1 4477
spec 4411 4413 4478
mp 528 4479 871
= 3425 4193
imp 4481 89
all 4482
imp 4483 89
* 1439 519
s 4485
* 4486 127
s 4487
= 4397 4488
imp 4489 89
all 4490
imp 4491 89
* 4488 5
= 4397 4493
imp 4494 89
all 4495
imp 4496 89
imp 4492 4497
= 4429 17
imp 4499 89
all 4500
imp 4501 89
= 4429 69
imp 4503 89
all 4504
imp 4505 89
imp 4502 4506
all 4507
spec 249 4127 871
spec 4508 4130 4509
spec 4498 4412 4510
= 7 512
imp 4512 89
all 4513
imp 4514 89
* 6 519
s 4516
* 4517 1
= 4518 4488
imp 4519 89
all 4520
imp 4521 89
imp 4515 4522
spec 4523 5 871
mp 511 4524 871
mp 4484 4511 4525
mp 4389 4480 4526
intro 4527
intro 4528
gen 4529
gen 4530
mp 4208 4385 4531
intro 4532
mp 4211 4217 4533
intro 4534
mp 4179 871 4535
intro 4536
gen 4537
mp 4138 4161 4538
intro 4539
dne 4540
intro 4541
intro 4542
intro 4543
gen 4544
gen 4545
gen 4546
gen 4547
mp 552 4121 4548
intro 4549
mp 460 871 871
intro 4551
intro 4552
mp 468 871 4553
intro 4554
dne 4555
mp 460 871 4556
mp 466 871 871
intro 4558
intro 4559
mp 468 871 4560
intro 4561
dne 4562
+ 512 17
= 4564 4162
imp 4565 89
all 4566
imp 4567 89
= 3363 17
imp 4569 89
all 4570
+ 519 112
+ 946 127
= 4572 4573
imp 4574 89
all 4575
imp 4576 89
* 8 903
+ 4578 112
= 4564 4579
spec 4575 8 871
* 18 941
+ 4582 127
= 2386 4583
* 5 903
+ 4585 112
= 1 519
refl 512
law 4588
subst 4587 512 4586 871 4589
* 17 941
+ 4591 127
+ 4592 1
= 4593 4583
= 1 112
* 941 5
= 1 4596
refl 3363
law 4598
subst 4597 3363 17 871 4599
refl 17
law 4601
subst 4595 17 3363 4600 4602
+ 4592 4596
= 4604 1
* 127 364
* 1 4606
* 1 364
* 5 4606
* 5 364
+ 4610 112
+ 4609 4611
+ 5 4612
+ 4608 4613
+ 4607 4614
+ 1 4615
= 1 4583
= 4583 1
+ 4609 4610
+ 5 4619
+ 4608 4620
+ 4607 4621
+ 1 4622
+ 4623 112
* 364 512
* 5 4625
* 5 512
* 17 4625
* 17 512
+ 4628 4629
+ 17 4630
+ 4627 4631
+ 4626 4632
+ 5 4633
+ 4634 127
= 4635 1
+ 4622 112
+ 1 4637
+ 4633 127
+ 5 4639
= 4640 8
= 4639 1
+ 4621 112
+ 4607 4643
+ 4632 127
+ 4626 4645
+ 4626 1
= 4646 4647
= 4645 1
+ 4620 112
+ 4608 4650
+ 4631 127
+ 4627 4652
+ 4627 1
= 4653 4654
= 4652 1
+ 4619 112
+ 5 4657
+ 4630 127
+ 17 4659
= 4660 25
+ 4630 1
+ 4629 1
+ 4628 4663
= 4662 4664
* 512 519
* 112 4666
+ 4667 5
+ 4668 1
+ 4667 8
= 4669 4670
all 4671
spec 23 4609 871
spec 4672 4610 4673
spec 4665 112 4674
refl 4658
law 4676
subst 4661 4657 4612 4675 4677
+ 4631 1
+ 17 4662
= 4679 4680
+ 112 8
= 159 4682
all 4683
spec 23 5 871
spec 4684 4619 4685
spec 4681 112 4686
subst 4656 4658 4613 4678 4687
refl 4651
law 4689
subst 4655 4650 4613 4688 4690
+ 4632 1
+ 4627 4679
= 4692 4693
* 17 519
+ 4695 5
+ 4696 1
+ 4695 8
= 4697 4698
all 4699
spec 23 4608 871
spec 4700 4620 4701
spec 4694 112 4702
subst 4649 4651 4614 4691 4703
refl 4644
law 4705
subst 4648 4643 4614 4704 4706
+ 4633 1
+ 4626 4692
= 4708 4709
* 17 4666
+ 4711 5
+ 4712 1
+ 4711 8
= 4713 4714
all 4715
spec 23 4607 871
spec 4716 4621 4717
spec 4710 112 4718
subst 4642 4644 4615 4707 4719
refl 4638
law 4721
subst 4641 4637 4615 4720 4722
+ 4634 1
+ 5 4708
= 4724 4725
spec 23 1 871
spec 22 4622 4727
spec 4726 112 4728
subst 4636 4638 4616 4723 4729
= 4583 3522
= 4582 1
+ 4606 364
+ 51 4733
* 13 4734
+ 5 17
+ 4625 512
+ 51 4737
* 4736 4738
= 4739 1
+ 4607 4608
+ 1 4741
+ 4742 4620
+ 4626 4627
+ 5 4744
+ 4745 4631
= 4746 1
+ 4741 4620
+ 1 4748
+ 4744 4631
+ 5 4750
= 4751 8
+ 4744 1
+ 4626 4654
= 4753 4754
spec 4716 4608 4717
spec 4755 4620 4756
refl 4749
law 4758
subst 4752 4748 4622 4757 4759
+ 4745 1
+ 5 4753
= 4761 4762
spec 22 4741 4727
spec 4763 4620 4764
subst 4747 4749 4623 4760 4765
* 1 4734
* 5 4734
+ 4767 4768
* 5 4738
* 17 4738
+ 4770 4771
= 4772 1
+ 4742 4768
+ 4745 4771
= 4775 4761
= 4771 1
* 5 51
* 5 4733
+ 4778 4779
* 17 51
* 17 4737
+ 4781 4782
= 4783 1
+ 5 4779
+ 17 4782
= 4786 25
+ 4625 1
* 17 4788
+ 4628 70
= 4789 4790
* 112 8
+ 148 238
= 4792 4793
all 4794
spec 74 5 871
spec 4795 4606 4796
spec 4791 364 4797
refl 4785
law 4799
subst 4787 4779 4619 4798 4800
+ 1 4782
= 4783 4802
spec 53 5 871
refl 4780
law 4805
subst 4803 4778 5 4804 4806
subst 4784 4785 4620 4801 4807
* 17 216
+ 4781 70
= 4809 4810
spec 4795 51 4796
spec 4811 4733 4812
subst 4777 4780 4620 4808 4813
refl 4774
law 4815
subst 4776 4768 4620 4814 4816
+ 1 4771
= 4772 4818
= 4770 1
* 1 4733
+ 52 4821
* 5 4737
+ 4778 4823
= 4824 1
+ 1 4821
+ 5 4823
= 4827 8
* 5 4788
+ 4626 59
= 4829 4830
spec 74 1 871
spec 73 4606 4832
spec 4831 364 4833
refl 4826
law 4835
subst 4828 4821 4741 4834 4836
+ 1 4823
= 4824 4838
spec 53 1 871
refl 4822
law 4841
subst 4839 52 1 4840 4842
subst 4825 4826 4742 4837 4843
* 5 216
+ 4778 59
= 4845 4846
spec 73 51 4832
spec 4847 4733 4848
subst 4820 4822 4742 4844 4849
refl 4769
law 4851
subst 4819 4767 4742 4850 4852
subst 4773 4774 4743 4817 4853
* 4736 1
+ 59 70
= 4855 4856
spec 80 1 871
spec 79 5 4858
spec 4857 4734 4859
subst 4740 4769 4743 4854 4860
subst 4740 4743 4623 4766 4861
* 13 903
* 4736 941
= 4864 4855
= 941 1
+ 4733 51
+ 4737 51
= 4868 1
+ 51 364
+ 4606 4870
+ 4625 216
+ 51 4788
= 4872 4873
+ 4666 8
+ 4666 1
+ 5 4876
= 4875 4877
all 4878
spec 34 4606 871
spec 4879 51 4880
spec 4874 364 4881
+ 364 51
+ 4606 4883
+ 512 51
+ 4625 4885
= 4886 4788
+ 1 512
= 1434 4888
spec 15 364 871
spec 4889 51 4890
refl 4884
law 4892
subst 4887 4883 4870 4891 4893
+ 4737 1
+ 4625 1434
= 4895 4896
+ 4666 5
+ 4898 1
= 4899 4875
all 4900
spec 23 4606 871
spec 4901 364 4902
spec 4897 51 4903
subst 4869 4884 4871 4894 4904
subst 4869 4871 4734 4882 4905
s 4733
= 1 4868
+ 4733 0
s 4909
+ 4737 0
s 4911
= 4912 193
add0 4733
law 4914
refl 4910
law 4916
subst 4913 4909 4733 4915 4917
addS 4733 0
law 4919
subst 4869 4910 4907 4918 4920
refl 4867
law 4922
subst 4908 4867 4907 4921 4923
= 941 193
= 940 1
+ 51 127
* 4927 364
* 4870 512
= 4929 1
+ 364 4606
spec 4889 4606 4890
+ 4259 4606
+ 728 4625
+ 1 4625
= 4934 4935
spec 56 364 871
refl 4933
law 4938
subst 4936 4259 364 4937 4939
* 4870 1
* 364 1
+ 55 4942
= 4941 4943
+ 51 5
* 4945 1
+ 55 59
= 4946 4947
all 4948
spec 80 51 871
spec 4949 127 4950
spec 4944 364 4951
subst 4930 4933 4931 4940 4952
subst 4930 4931 4733 4932 4953
* 1 512
= 940 4955
= 563 1
+ 127 51
= 920 3526
spec 15 127 871
spec 4959 51 4960
= 1 4883
= 4883 1
+ 127 0
s 4964
+ 364 0
s 4966
= 4967 193
add0 127
law 4969
refl 4965
law 4971
subst 4968 4964 127 4970 4972
addS 127 0
law 4974
subst 4963 4965 561 4973 4975
refl 4958
law 4977
subst 4962 4958 561 4976 4978
subst 4957 4958 4927 4961 4979
refl 902
law 4981
subst 4956 561 4927 4980 4982
subst 4926 4928 4733 4954 4983
refl 903
law 4985
subst 4925 902 4733 4984 4986
subst 4866 4907 4867 4924 4987
subst 4866 4867 4734 4906 4988
refl 4863
law 4990
subst 4865 903 4734 4989 4991
= 4582 946
spec 4103 1 4104
refl 4578
law 4995
subst 4993 8 13 4994 4996
subst 4732 4863 4735 4992 4997
subst 4732 4735 4623 4862 4998
refl 4579
law 5000
subst 4731 4578 4623 4999 5001
subst 4618 4624 4616 4730 5002
subst 4617 4579 4616 5003 5001
+ 4613 4742
+ 4629 127
+ 4628 5006
+ 17 5007
+ 5008 4745
= 5009 1
+ 4608 4612
+ 4607 5011
+ 1 5012
+ 5 5013
+ 4627 5007
+ 4626 5015
+ 5 5016
+ 17 5017
= 5018 1
+ 5 5012
+ 1 5020
+ 17 5016
+ 5 5022
= 5023 8
= 5022 1
+ 5 5011
+ 4607 5026
+ 17 5015
+ 4626 5028
= 5029 4647
+ 17 4654
+ 4627 25
= 5031 5032
+ 5 113
= 4682 5034
all 5035
spec 34 5 871
spec 5036 4608 5037
spec 5033 4612 5038
refl 5027
law 5040
subst 5030 5026 4614 5039 5041
+ 17 4647
+ 4626 25
= 5043 5044
spec 5036 4607 5037
spec 5045 5011 5046
subst 5025 5027 4615 5042 5047
refl 5021
law 5049
subst 5024 5020 4615 5048 5050
spec 5036 1 5037
spec 32 5012 5052
subst 5019 5021 4616 5051 5053
+ 4612 4742
+ 5 5055
+ 5007 4745
+ 17 5057
= 5058 25
= 5057 1
+ 4608 4611
+ 4607 5061
+ 1 5062
+ 4609 5063
+ 4627 5006
+ 4626 5065
+ 5 5066
+ 4628 5067
= 5068 1
+ 4609 5062
+ 1 5070
+ 4628 5066
+ 5 5072
= 5073 8
= 5072 1
+ 4609 5061
+ 4607 5076
+ 4628 5065
+ 4626 5078
= 5079 4647
+ 4628 4654
+ 4628 1
+ 4627 5082
= 5081 5083
+ 4667 1
+ 5 5085
= 4670 5086
all 5087
spec 34 4609 871
spec 5088 4608 5089
spec 5084 4611 5090
refl 5077
law 5092
subst 5080 5076 5011 5091 5093
+ 4628 4647
+ 4626 5082
= 5095 5096
spec 5088 4607 5089
spec 5097 5061 5098
subst 5075 5077 5012 5094 5099
refl 5071
law 5101
subst 5074 5070 5012 5100 5102
+ 4628 8
+ 5 5082
= 5104 5105
spec 5088 1 5089
spec 5106 5062 5107
subst 5069 5071 5013 5103 5108
+ 4611 4742
+ 4609 5110
+ 5006 4745
+ 4628 5112
= 5113 5082
= 5112 1
+ 4608 112
+ 4607 5116
+ 1 5117
+ 4610 5118
+ 4627 127
+ 4626 5120
+ 5 5121
+ 4629 5122
= 5123 1
+ 4610 5117
+ 1 5125
+ 4629 5121
+ 5 5127
= 5128 8
= 5127 1
+ 4610 5116
+ 4607 5131
+ 4629 5120
+ 4626 5133
= 5134 4647
+ 4629 4654
+ 4627 4663
= 5136 5137
* 112 519
+ 5139 8
+ 5139 1
+ 5 5141
= 5140 5142
all 5143
spec 34 4610 871
spec 5144 4608 5145
spec 5138 112 5146
refl 5132
law 5148
subst 5135 5131 5061 5147 5149
+ 4629 4647
+ 4626 4663
= 5151 5152
spec 5144 4607 5145
spec 5153 5116 5154
subst 5130 5132 5062 5150 5155
refl 5126
law 5157
subst 5129 5125 5062 5156 5158
+ 4629 8
+ 5 4663
= 5160 5161
spec 5144 1 5145
spec 5162 5117 5163
subst 5124 5126 5063 5159 5164
+ 112 4742
+ 4610 5166
+ 127 4745
+ 4629 5168
= 5169 4663
= 5168 1
+ 112 4741
+ 1 5172
+ 127 4744
+ 5 5174
= 5175 8
= 5174 1
+ 112 4608
+ 4607 5178
+ 127 4627
+ 4626 5180
= 5181 4647
= 128 3522
spec 15 112 871
spec 5183 4608 5184
refl 5179
law 5186
subst 5182 5178 5116 5185 5187
+ 127 4647
+ 4626 128
= 5189 5190
+ 364 8
+ 5 920
= 5192 5193
all 5194
spec 34 112 871
spec 5195 4607 5196
spec 5191 4608 5197
subst 5177 5179 5117 5188 5198
refl 5173
law 5200
subst 5176 5172 5117 5199 5201
+ 127 8
+ 5 128
= 5203 5204
spec 5195 1 5196
spec 5205 4741 5206
subst 5171 5173 5118 5202 5207
refl 5167
law 5209
subst 5170 5166 5118 5208 5210
+ 5006 1
+ 4629 128
= 5212 5213
+ 5139 5
+ 5215 1
= 5216 5140
all 5217
spec 23 4610 871
spec 5218 112 5219
spec 5214 4742 5220
subst 5115 5167 5119 5211 5221
subst 5115 5119 5063 5165 5222
refl 5111
law 5224
subst 5114 5110 5063 5223 5225
+ 5007 1
+ 4628 5212
= 5227 5228
spec 4672 4611 4673
spec 5229 4742 5230
subst 5060 5111 5064 5226 5231
subst 5060 5064 5013 5109 5232
refl 5056
law 5234
subst 5059 5055 5013 5233 5235
+ 5008 1
+ 17 5227
= 5237 5238
spec 4684 4612 4685
spec 5239 4742 5240
subst 5010 5056 5014 5236 5241
subst 5010 5014 4616 5054 5242
+ 4613 3363
+ 5008 4596
= 5245 5237
= 4596 1
* 4734 1
* 4738 5
= 5249 1
* 4733 1
+ 55 5251
* 51 5
* 4737 5
+ 5253 5254
= 5255 1
+ 1 5251
+ 5 5254
= 5258 8
= 5254 1
* 4606 1
+ 5261 4942
* 4625 5
* 512 5
+ 5263 5264
= 5265 1
+ 4607 4942
+ 4626 5264
= 5268 4647
* 512 1
= 5270 4955
spec 66 364 871
spec 5271 1 5272
refl 5267
law 5274
subst 5269 4942 4608 5273 5275
+ 1 5264
= 5265 5277
= 5263 1
* 127 4608
* 364 4627
= 5281 1
* 1 127
* 5283 364
* 4610 1
* 5 4942
= 5285 5286
spec 86 1 871
spec 85 127 5288
spec 5287 364 5289
* 127 1
* 5291 364
* 364 5
* 5293 512
= 5294 4955
= 4942 4608
spec 66 127 871
spec 5296 1 5297
refl 5292
law 5299
subst 5295 5291 5283 5298 5300
= 1 5294
* 5293 1
* 364 59
= 5303 5304
* 5264 1
* 512 59
= 5306 5307
all 5308
spec 86 127 871
spec 5309 1 5310
spec 5305 364 5311
subst 5302 5292 5280 5312 5300
subst 5282 5292 5284 5301 5313
subst 5282 5284 4607 5290 5314
* 127 4942
* 364 5264
= 5317 4942
refl 5316
law 5319
subst 5318 4942 4608 5273 5320
* 4625 1
* 364 5270
= 5322 5323
spec 5309 364 5310
spec 5324 1 5325
subst 5279 5316 5280 5321 5326
subst 5279 5280 4607 5315 5327
refl 5262
law 5329
subst 5278 5261 4607 5328 5330
subst 5266 5267 4741 5276 5331
* 4737 1
+ 5322 5270
= 5333 5334
* 4898 1
* 4666 1
+ 5337 59
= 5336 5338
all 5339
spec 80 4606 871
spec 5340 364 5341
spec 5335 1 5342
subst 5260 5262 4741 5332 5343
refl 5257
law 5345
subst 5259 5251 4741 5344 5346
+ 1 5254
= 5255 5348
spec 56 1 871
refl 5252
law 5351
subst 5349 55 1 5350 5352
subst 5256 5257 4742 5347 5353
* 4738 1
+ 55 5333
= 5355 5356
spec 4949 4733 4950
spec 5357 1 5358
subst 5250 5252 4742 5354 5359
= 4596 64
subst 5361 903 4734 4989 4599
subst 5247 5248 4742 5360 5362
refl 5244
law 5364
subst 5246 3363 4742 5363 5365
+ 1 4596
= 4604 5367
= 4592 1
= 4592 3522
= 4591 1
= 4591 70
refl 4585
law 5373
subst 5372 903 4734 4989 5374
subst 5371 4768 4620 4814 5375
refl 4586
law 5377
subst 5370 4585 4620 5376 5378
subst 5369 4650 4613 4688 5379
+ 4586 3363
refl 5381
law 5382
subst 5368 4586 4613 5380 5383
subst 4605 5244 5005 5366 5384
subst 4605 5005 4616 5243 5385
subst 4605 4616 4579 5004 5386
subst 4594 3363 17 4603 5387
subst 4584 4586 512 4590 5388
mp 4580 4581 5389
intro 5390
mp 4577 871 5391
intro 5392
gen 5393
mp 4571 871 5394
intro 5395
dne 5396
mp 4568 871 5397
intro 5398
gen 5399
mp 465 4563 5400
intro 5401
dne 5402
mp 479 4557 5403
intro 5404
intro 5405
intro 5406
gen 5407
gen 5408
gen 5409
gen 5410
gen 5411
mp 489 4550 5412
intro 5413
* 127 112
+ 5415 17
* 666 5416
+ 112 5417
= 5418 1
* 5 112
* 1 5420
* 17 112
* 1 5422
* 112 112
* 17 5424
* 1 5425
+ 17 5422
+ 5 5427
+ 5426 5428
+ 5423 5429
+ 5421 5430
+ 64 5431
* 5 5416
+ 5433 112
* 5434 561
+ 5435 17
= 1 5436
= 5436 1
+ 5426 5427
+ 5423 5439
+ 5421 5440
+ 64 5441
+ 5442 5
* 5 17
* 17 127
* 5 5445
* 112 127
* 5 5447
* 127 127
* 112 5449
* 5 5450
+ 112 5447
+ 5451 5452
+ 5448 5453
+ 5446 5454
+ 5444 5455
+ 5456 17
= 5457 1
+ 5441 5
+ 64 5459
+ 5455 17
+ 5444 5461
+ 5444 1
= 5462 5463
= 5461 1
+ 5440 5
+ 5421 5466
+ 5454 17
+ 5446 5468
+ 5446 1
= 5469 5470
= 5468 1
+ 5439 5
+ 5423 5473
+ 5453 17
+ 5448 5475
+ 5448 1
= 5476 5477
= 5475 1
+ 5427 5
+ 5426 5480
+ 5452 17
+ 5451 5482
+ 5451 1
= 5483 5484
= 5482 1
+ 5 5422
+ 17 5487
+ 112 25
+ 17 113
= 5489 5490
all 5205
spec 34 17 871
spec 5492 5 5493
spec 5491 5422 5494
+ 5422 5
+ 17 5496
+ 5447 17
+ 112 5498
= 5499 113
+ 5447 1
+ 1 5447
= 5501 5502
spec 15 5422 871
spec 5503 5 5504
refl 5497
law 5506
subst 5500 5496 5487 5505 5507
+ 5452 1
+ 112 5501
= 5509 5510
+ 2171 1
= 5512 5203
all 5513
spec 23 17 871
spec 5514 5422 5515
spec 5511 5 5516
subst 5486 5497 5488 5508 5517
subst 5486 5488 5428 5495 5518
refl 5481
law 5520
subst 5485 5480 5428 5519 5521
+ 5453 1
+ 5451 5509
= 5523 5524
* 364 364
* 127 5526
* 17 5527
+ 5528 5
+ 5529 1
+ 5528 8
= 5530 5531
all 5532
spec 23 5426 871
spec 5533 5427 5534
spec 5525 5 5535
subst 5479 5481 5429 5522 5536
refl 5474
law 5538
subst 5478 5473 5429 5537 5539
+ 5454 1
+ 5448 5523
= 5541 5542
* 17 4606
+ 5544 5
+ 5545 1
+ 5544 8
= 5546 5547
all 5548
spec 23 5423 871
spec 5549 5439 5550
spec 5543 5 5551
subst 5472 5474 5430 5540 5552
refl 5467
law 5554
subst 5471 5466 5430 5553 5555
+ 5455 1
+ 5446 5541
= 5557 5558
* 112 364
* 17 5560
+ 5561 5
+ 5562 1
+ 5561 8
= 5563 5564
all 5565
spec 23 5421 871
spec 5566 5440 5567
spec 5559 5 5568
subst 5465 5467 5431 5556 5569
refl 5460
law 5571
subst 5464 5459 5431 5570 5572
+ 5456 1
+ 5444 5557
= 5574 5575
+ 5496 1
+ 5422 8
= 5577 5578
all 5579
spec 23 64 871
spec 5580 5441 5581
spec 5576 5 5582
subst 5458 5460 5432 5573 5583
= 5436 42
= 5435 1
+ 5423 17
+ 64 5587
+ 51 112
* 5588 5589
+ 5448 112
+ 5444 5591
* 5592 4927
= 5593 1
+ 64 5421
+ 5595 5440
+ 5444 5446
+ 5597 1
+ 5444 5470
= 5598 5599
spec 5580 5421 5581
spec 5600 5440 5601
* 64 5589
* 5587 5589
+ 5603 5604
* 5444 4927
* 5591 4927
+ 5606 5607
= 5608 1
+ 5595 5604
+ 5597 5607
= 5611 5598
= 5607 1
+ 5423 5426
+ 5614 5427
+ 5448 5451
+ 5616 1
+ 5448 5484
= 5617 5618
spec 5549 5426 5550
spec 5619 5427 5620
* 5423 5589
* 17 5589
+ 5622 5623
* 5448 4927
* 112 4927
+ 5625 5626
= 5627 1
+ 5614 5623
+ 5616 5626
= 5630 5617
= 5626 1
+ 4781 5422
* 112 51
+ 5634 5447
= 5635 5502
spec 53 17 871
refl 5633
law 5638
subst 5636 4781 17 5637 5639
* 112 216
+ 5634 238
= 5641 5642
* 127 8
* 127 5
+ 5645 5291
= 5644 5646
all 5647
spec 74 17 871
spec 5648 51 5649
spec 5643 112 5650
subst 5632 5633 5427 5640 5651
refl 5629
law 5653
subst 5631 5623 5427 5652 5654
+ 1 5626
= 5627 5656
= 5625 1
* 5423 51
* 5423 112
+ 5659 5660
* 5448 51
* 5448 127
+ 5662 5663
= 5664 1
+ 5423 5660
+ 5448 5663
= 5667 5477
= 5663 1
* 5422 112
* 1 5670
* 5447 127
* 5 5672
= 5673 59
* 5447 1
* 112 5291
= 5675 5676
* 5645 1
* 127 59
= 5678 5679
all 5680
spec 86 17 871
spec 5681 112 5682
spec 5677 112 5683
refl 5671
law 5685
subst 5674 5670 5425 5684 5686
* 5448 1
* 5 5675
= 5688 5689
spec 85 5422 5288
spec 5690 112 5691
subst 5669 5671 5426 5687 5692
refl 5666
law 5694
subst 5668 5660 5426 5693 5695
+ 1 5663
= 5664 5697
spec 53 5423 871
refl 5661
law 5700
subst 5698 5659 5423 5699 5701
subst 5665 5666 5614 5696 5702
* 5448 216
+ 5662 5688
= 5704 5705
* 5544 8
* 5544 5
* 5544 1
+ 5708 5709
= 5707 5710
all 5711
spec 74 5423 871
spec 5712 51 5713
spec 5706 112 5714
subst 5658 5661 5614 5703 5715
refl 5624
law 5717
subst 5657 5622 5614 5716 5718
subst 5628 5629 5615 5655 5719
* 5591 1
+ 5688 238
= 5721 5722
* 5545 1
+ 5709 59
= 5724 5725
all 5726
spec 80 5423 871
spec 5727 17 5728
spec 5723 5589 5729
subst 5613 5624 5615 5720 5730
subst 5613 5615 5440 5621 5731
refl 5610
law 5733
subst 5612 5604 5440 5732 5734
+ 1 5607
= 5608 5736
= 5606 1
* 64 51
* 64 112
+ 5739 5740
* 5444 51
* 5444 127
+ 5742 5743
= 5744 1
+ 64 5740
+ 5444 5743
= 5747 5463
* 5444 1
* 5 70
= 5749 5750
spec 85 5 5288
spec 5751 112 5752
refl 5746
law 5754
subst 5748 5740 5421 5753 5755
+ 1 5743
= 5744 5757
spec 53 64 871
refl 5741
law 5760
subst 5758 5739 64 5759 5761
subst 5745 5746 5595 5756 5762
* 5444 216
+ 5742 5749
= 5764 5765
* 5422 8
* 5422 5
* 5422 1
+ 5768 5769
= 5767 5770
all 5771
spec 74 64 871
spec 5772 51 5773
spec 5766 112 5774
subst 5738 5741 5595 5763 5775
refl 5605
law 5777
subst 5737 5603 5595 5776 5778
subst 5609 5610 5596 5735 5779
* 5592 1
+ 5749 5721
= 5781 5782
* 5496 1
+ 5769 59
= 5784 5785
all 5786
spec 80 64 871
spec 5787 5587 5788
spec 5783 5589 5789
subst 5594 5605 5596 5780 5790
subst 5594 5596 5442 5602 5791
* 5588 283
* 5592 561
= 5794 5781
= 561 1
+ 112 51
spec 5183 51 5184
= 1 4958
= 4958 1
+ 112 0
s 5801
= 4965 193
add0 112
law 5804
refl 5802
law 5806
subst 5803 5801 112 5805 5807
addS 112 0
law 5809
subst 5800 5802 283 5808 5810
refl 5797
law 5812
subst 5799 5797 283 5811 5813
subst 5796 5797 5589 5798 5814
refl 5793
law 5816
subst 5795 283 5589 5815 5817
* 1 561
= 5435 5819
= 5434 1
+ 64 5423
+ 5822 17
+ 5444 5448
+ 5824 1
+ 5444 5477
= 5825 5826
spec 5580 5423 5581
spec 5827 17 5828
= 5434 2386
= 5433 1
* 1 5487
* 5 25
+ 5444 59
= 5833 5834
spec 73 5 4832
spec 5835 5422 5836
= 5433 59
= 5416 1
= 5416 42
= 5291 5283
spec 66 112 871
spec 5841 17 5842
refl 445
law 5844
subst 5840 348 5422 5843 5845
subst 5839 5496 5487 5505 5846
refl 448
law 5848
subst 5838 445 5487 5847 5849
subst 5831 5832 5822 5837 5850
refl 449
law 5852
subst 5830 448 5822 5851 5853
subst 5821 5823 5588 5829 5854
refl 450
law 5856
subst 5820 449 5588 5855 5857
subst 5586 5793 5590 5818 5858
subst 5586 5590 5442 5792 5859
refl 451
law 5861
subst 5585 450 5442 5860 5862
subst 5438 5443 5432 5584 5863
subst 5437 451 5432 5864 5862
+ 5426 5487
+ 5423 5866
+ 5421 5867
+ 64 5868
+ 17 5869
+ 17 5447
+ 5451 5871
+ 5448 5872
+ 5446 5873
+ 5444 5874
+ 112 5875
= 5876 1
+ 17 5868
+ 64 5878
+ 112 5874
+ 5444 5880
= 5881 5463
= 5880 1
+ 17 5867
+ 5421 5884
+ 112 5873
+ 5446 5886
= 5887 5470
= 5886 1
+ 17 5866
+ 5423 5890
+ 112 5872
+ 5448 5892
= 5893 5477
= 5892 1
+ 5426 5488
+ 112 5871
+ 5451 5897
= 5898 5484
refl 5896
law 5900
subst 5899 5488 5428 5495 5901
+ 112 5484
+ 5451 113
= 5903 5904
spec 5492 5426 5493
spec 5905 5487 5906
subst 5895 5896 5429 5902 5907
refl 5891
law 5909
subst 5894 5890 5429 5908 5910
+ 112 5477
+ 5448 113
= 5912 5913
spec 5492 5423 5493
spec 5914 5866 5915
subst 5889 5891 5430 5911 5916
refl 5885
law 5918
subst 5888 5884 5430 5917 5919
+ 112 5470
+ 5446 113
= 5921 5922
spec 5492 5421 5493
spec 5923 5867 5924
subst 5883 5885 5431 5920 5925
refl 5879
law 5927
subst 5882 5878 5431 5926 5928
+ 112 5463
+ 5444 113
= 5930 5931
spec 5492 64 5493
spec 5932 5868 5933
subst 5877 5879 5432 5929 5934
= 5418 113
= 5417 1
* 1 112
+ 1 5938
+ 51 5939
* 5940 5487
* 5 127
+ 5 5942
+ 51 5943
* 5944 5871
= 5945 1
+ 5421 5614
+ 64 5947
+ 5487 5948
+ 5446 5616
+ 5444 5950
+ 5871 5951
= 5952 1
+ 5426 5422
+ 5423 5954
+ 5421 5955
+ 64 5956
+ 5 5957
+ 5451 5447
+ 5448 5959
+ 5446 5960
+ 5444 5961
+ 17 5962
= 5963 1
+ 5 5956
+ 64 5965
+ 17 5961
+ 5444 5967
= 5968 5463
= 5967 1
+ 5 5955
+ 5421 5971
+ 17 5960
+ 5446 5973
= 5974 5470
= 5973 1
+ 5 5954
+ 5423 5977
+ 17 5959
+ 5448 5979
= 5980 5477
+ 17 5484
+ 5451 25
= 5982 5983
spec 5036 5426 5037
spec 5984 5422 5985
refl 5978
law 5987
subst 5981 5977 5866 5986 5988
+ 17 5477
+ 5448 25
= 5990 5991
spec 5036 5423 5037
spec 5992 5954 5993
subst 5976 5978 5867 5989 5994
refl 5972
law 5996
subst 5975 5971 5867 5995 5997
+ 17 5470
+ 5446 25
= 5999 6000
spec 5036 5421 5037
spec 6001 5955 6002
subst 5970 5972 5868 5998 6003
refl 5966
law 6005
subst 5969 5965 5868 6004 6006
+ 17 5463
+ 5444 25
= 6008 6009
spec 5036 64 5037
spec 6010 5956 6011
subst 5964 5966 5869 6007 6012
+ 5422 5948
+ 5 6014
+ 5447 5951
+ 17 6016
= 6017 25
= 6016 1
+ 5422 5947
+ 64 6020
+ 5447 5950
+ 5444 6022
= 6023 5463
= 6022 1
+ 5422 5614
+ 5421 6026
+ 5447 5616
+ 5446 6028
= 6029 5470
= 6028 1
+ 5422 5426
+ 5423 6032
+ 5447 5451
+ 5448 6034
= 6035 5477
spec 5503 5426 5504
refl 6033
law 6038
subst 6036 6032 5954 6037 6039
+ 5447 5477
+ 5448 5501
= 6041 6042
+ 4606 8
+ 4606 1
+ 5 6045
= 6044 6046
all 6047
spec 34 5422 871
spec 6048 5423 6049
spec 6043 5426 6050
subst 6031 6033 5955 6040 6051
refl 6027
law 6053
subst 6030 6026 5955 6052 6054
+ 5447 5470
+ 5446 5501
= 6056 6057
spec 6048 5421 6049
spec 6058 5614 6059
subst 6025 6027 5956 6055 6060
refl 6021
law 6062
subst 6024 6020 5956 6061 6063
+ 5447 5463
+ 5444 5501
= 6065 6066
spec 6048 64 6049
spec 6067 5947 6068
subst 6019 6021 5957 6064 6069
refl 6015
law 6071
subst 6018 6014 5957 6070 6072
+ 5871 1
+ 17 5501
= 6074 6075
spec 4684 5422 4685
spec 6076 5948 6077
subst 5953 6015 5958 6073 6078
subst 5953 5958 5869 6013 6079
* 51 5487
* 5939 5487
+ 6081 6082
* 51 5871
* 5943 5871
+ 6084 6085
= 6086 1
+ 5487 6082
+ 5871 6085
= 6089 6074
= 6085 1
+ 5421 5426
+ 5822 6092
+ 5446 5451
+ 5824 6094
= 6095 1
+ 5423 6092
+ 64 6097
+ 5448 6094
+ 5444 6099
= 6100 5463
+ 5448 5470
+ 5446 5477
= 6102 6103
+ 5544 1
+ 5 6105
= 5547 6106
all 6107
spec 34 5423 871
spec 6108 5421 6109
spec 6104 5426 6110
refl 6098
law 6112
subst 6101 6097 5947 6111 6113
spec 5827 6092 5828
subst 6096 6098 5948 6114 6115
* 5938 5487
+ 5832 6117
* 5 5871
* 5942 5871
+ 6119 6120
= 6121 1
+ 5822 6117
+ 5824 6120
= 6124 5825
= 6120 1
* 5938 5
* 5938 5422
+ 6127 6128
* 5942 17
* 5942 5447
+ 6130 6131
= 6132 1
+ 5421 6128
+ 5446 6131
= 6135 5470
= 6131 1
* 112 5422
* 1 6138
* 127 5447
* 5 6140
= 6141 59
= 6140 1
* 348 112
* 5415 127
= 6145 5283
refl 6144
law 6147
subst 6146 348 5422 5843 6148
= 1 6145
* 5415 1
* 127 238
= 6151 6152
all 5305
spec 86 112 871
spec 6154 17 6155
spec 6153 112 6156
subst 6150 6144 6138 6157 6148
subst 6143 6144 5670 6149 6158
subst 6143 5670 5425 5684 6159
refl 6139
law 6161
subst 6142 6138 5425 6160 6162
* 5942 1
* 5 5291
= 6164 6165
spec 85 112 5288
spec 6166 5422 6167
subst 6137 6139 5426 6163 6168
refl 6134
law 6170
subst 6136 6128 5426 6169 6171
+ 1 6131
= 6132 6173
= 6130 1
* 1 148
* 5 146
= 6177 59
spec 5841 5 5842
refl 6176
law 6180
subst 6178 148 5420 6179 6181
spec 6166 5 6167
subst 6175 6176 5421 6182 6183
refl 6129
law 6185
subst 6174 6127 5421 6184 6186
subst 6133 6134 6092 6172 6187
* 5942 25
+ 6130 6164
= 6189 6190
* 17 364
* 6192 8
* 6192 5
* 6192 1
+ 6194 6195
= 6193 6196
all 6197
spec 74 5938 871
spec 6198 5 6199
spec 6191 5422 6200
subst 6126 6129 6092 6188 6201
refl 6123
law 6203
subst 6125 6117 6092 6202 6204
+ 1 6120
= 6121 6206
refl 6118
law 6208
subst 6207 5832 5822 5837 6209
subst 6122 6123 6093 6205 6210
* 5943 1
+ 59 6164
= 6212 6213
spec 79 5938 4858
spec 6214 5487 6215
subst 6091 6118 6093 6211 6216
subst 6091 6093 5948 6116 6217
refl 6088
law 6219
subst 6090 6082 5948 6218 6220
+ 1 6085
= 6086 6222
= 6084 1
* 51 5422
+ 5253 6225
* 51 5447
+ 4311 6227
= 6228 1
+ 5 6225
+ 17 6227
= 6231 25
spec 56 5422 871
refl 6230
law 6234
subst 6232 6225 5422 6233 6235
+ 1 6227
= 6228 6237
spec 56 5 871
refl 6226
law 6240
subst 6238 5253 5 6239 6241
subst 6229 6230 5487 6236 6242
* 51 25
+ 4311 55
= 6244 6245
* 51 8
+ 5253 55
= 6247 6248
all 6249
spec 74 51 871
spec 6250 5 6251
spec 6246 5422 6252
subst 6224 6226 5487 6243 6253
refl 6083
law 6255
subst 6223 6081 5487 6254 6256
subst 6087 6088 5949 6221 6257
* 5944 1
+ 55 6212
= 6259 6260
spec 4949 5939 4950
spec 6261 5487 6262
subst 5946 6083 5949 6258 6263
subst 5946 5949 5869 6080 6264
* 5940 445
* 5944 5416
= 6267 6259
refl 6266
law 6269
subst 6268 445 5487 5847 6270
* 1 5416
= 5417 6272
= 666 1
+ 5939 51
+ 5943 51
= 6276 1
+ 51 5938
+ 1 6278
+ 5 216
+ 51 8
= 6280 6281
spec 34 1 871
spec 33 51 6283
spec 6282 5938 6284
+ 5938 51
+ 1 6286
+ 5942 51
+ 5 6288
= 6289 8
+ 5942 1
+ 1 5942
= 6291 6292
spec 15 5938 871
spec 6293 51 6294
refl 6287
law 6296
subst 6290 6286 6278 6295 6297
+ 5943 1
+ 5 6291
= 6299 6300
spec 22 5938 4727
spec 6301 51 6302
subst 6277 6287 6279 6298 6303
subst 6277 6279 5940 6285 6304
s 5939
= 1 6276
+ 5939 0
s 6308
+ 5943 0
s 6310
= 6311 193
add0 5939
law 6313
refl 6309
law 6315
subst 6312 6308 5939 6314 6316
addS 5939 0
law 6318
subst 6277 6309 6306 6317 6319
refl 6275
law 6321
subst 6307 6275 6306 6320 6322
= 666 193
= 568 1
* 5589 1
* 4927 5
= 6327 1
+ 55 238
+ 5253 5645
= 6330 1
+ 1 238
+ 5 5645
= 6333 8
spec 5841 1 5842
refl 6332
law 6336
subst 6334 238 5938 6335 6337
+ 1 5645
= 6330 6339
refl 6329
law 6341
subst 6340 55 1 5350 6342
subst 6331 6332 5939 6338 6343
* 4927 1
+ 55 5291
= 6345 6346
spec 4949 112 4950
spec 6347 1 6348
subst 6328 6329 5939 6344 6349
= 568 64
refl 288
law 6352
subst 6351 283 5589 5815 6353
subst 6325 6326 5939 6350 6354
refl 444
law 6356
subst 6324 288 5939 6355 6357
subst 6274 6306 6275 6323 6358
subst 6274 6275 5940 6305 6359
refl 446
law 6361
subst 6273 444 5940 6360 6362
subst 5937 6266 5941 6271 6363
subst 5937 5941 5869 6265 6364
refl 447
law 6366
subst 5936 446 5869 6365 6367
subst 5419 5870 5432 5935 6368
subst 5419 5432 451 5865 6369
gen 6370
gen 6371
gen 6372
gen 6373
mp 456 5414 6374
intro 6375
imp 423 4134
all 6377
imp 6378 89
all 6379
imp 6380 89
imp 204 6381
all 6382
spec 6382 1 871
spec 92 1 871
mp 92 6384 6385
intro 6386
imp 287 4134
all 6388
imp 6389 89
all 6390
imp 6391 89
imp 379 6392
imp 6382 6393
all 6394
= 7 0
imp 6396 89
all 6397
imp 6398 89
imp 6399 434
all 6400
imp 6401 89
all 6402
imp 6403 89
imp 97 6404
ind 6382
* 6 112
s 6407
* 6408 1
* 303 0
s 6410
= 6409 6411
imp 6412 89
all 6413
imp 6414 89
imp 6399 6415
all 6416
spec 6402 0 871
spec 181 1 871
imp 97 186
imp 2611 6420
= 665 17
imp 6422 89
all 6423
imp 6424 89
imp 108 2651
imp 6425 6426
all 6427
spec 125 193 871
spec 6428 0 6429
spec 6421 1 6430
mp 6399 6431 871
spec 97 1 871
mp 97 6432 6433
mp 180 6419 6434
intro 6435
dne 6436
intro 6437
gen 6438
mp 6417 6418 6439
intro 6440
intro 6441
mp 6405 6406 6442
spec 3322 5 3323
mp 102 6444 3325
mp 379 6445 871
mp 204 871 6446
= 7 561
imp 6448 89
all 6449
imp 6450 89
* 941 17
s 6452
= 4144 6453
imp 6454 89
all 6455
imp 6456 89
imp 6451 6457
all 6458
imp 6459 89
all 6460
imp 6461 89
* 384 5
= 6463 4354
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
all 6468
= 169 112
imp 6470 89
all 6471
imp 6472 89
* 514 5
= 6474 4365
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
imp 4125 6481
imp 886 6482
imp 2762 6483
imp 2755 6484
imp 2264 2809
imp 229 6486
all 6487
* 685 5
s 4397
= 6489 6490
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
imp 379 6497
imp 2894 6498
imp 6488 6499
imp 2805 6500
all 6501
= 216 519
imp 6503 89
all 6504
imp 6505 89
= 59 690
imp 6507 89
all 6508
imp 6509 89
imp 363 6510
imp 229 6511
all 6512
* 2051 5
* 2983 1
s 6515
= 6514 6516
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 379 6523
imp 375 6524
imp 6513 6525
imp 6506 6526
all 6527
all 6528
spec 400 112 871
spec 6529 17 6530
spec 6502 17 6531
spec 6485 5 6532
mp 359 6533 871
mp 371 6534 871
mp 882 6535 1964
mp 6473 6536 871
= 7 563
imp 6538 89
all 6539
imp 6540 89
* 4486 17
s 6542
= 4518 6543
imp 6544 89
all 6545
imp 6546 89
imp 6541 6547
all 6548
imp 6549 89
all 6550
imp 6551 89
= 7 1439
imp 6553 89
all 6554
imp 6555 89
* 3068 1
* 3102 17
s 6558
= 6557 6559
imp 6560 89
all 6561
imp 6562 89
imp 6556 6563
all 6564
imp 6565 89
all 6566
imp 6567 89
* 127 6543
+ 6569 17
* 4486 6570
s 6571
= 4518 6572
imp 6573 89
all 6574
imp 6575 89
imp 6541 6576
all 6577
* 17 4354
+ 6579 1
spec 6566 6580 871
* 2051 1
= 6582 5
imp 6583 89
all 6584
imp 6585 89
s 4596
* 4193 6587
* 112 6587
+ 6589 5
* 941 6590
s 6591
= 1 6572
* 4486 1
s 6594
* 127 6595
+ 6596 1
* 4486 6597
s 6598
* 4488 6595
= 6599 6600
* 3102 1
s 6602
* 5 6603
+ 6604 1
* 3102 6605
s 6606
* 3102 5
s 6608
* 6609 6603
= 6607 6610
all 6611
spec 411 941 871
spec 6612 112 6613
spec 6601 5 6614
refl 6592
law 6616
subst 6593 6592 6588 6615 6617
= 1 127
imp 6619 89
* 4488 6543
= 4518 6621
imp 6622 89
all 6623
imp 6624 89
* 3102 364
s 6626
= 6582 6627
imp 6628 89
all 6629
imp 6630 89
* 6627 5
= 6582 6632
imp 6633 89
all 6634
imp 6635 89
imp 6631 6636
= 4445 17
imp 6638 89
all 6639
imp 6640 89
= 4445 69
imp 6642 89
all 6643
imp 6644 89
imp 6641 6645
all 6646
* 193 512
s 6648
spec 249 6649 871
spec 6647 4193 6650
spec 6637 6587 6651
= 7 364
imp 6653 89
all 6654
imp 6655 89
= 6557 6627
imp 6657 89
all 6658
imp 6659 89
imp 4515 6660
spec 6661 1 871
spec 209 127 4077
spec 251 127 1982
mp 6541 6664 871
mp 2091 6663 6665
mp 6620 6666 871
mp 6656 6662 6667
mp 4522 6652 6668
mp 6625 871 6669
intro 6670
* 3102 112
s 6672
* 6627 6673
= 6557 6674
imp 6675 89
all 6676
imp 6677 89
subst 3542 1 127 871 3665
* 1439 690
s 6680
* 6681 1
= 6682 5
imp 6683 89
all 6684
imp 6685 89
* 6587 4193
= 1 6621
* 4488 1
* 1 4488
= 6689 6690
spec 66 4193 871
spec 6691 6587 6692
refl 6588
law 6694
subst 6688 6588 6687 6693 6695
* 563 519
s 6697
* 6698 1
= 6699 6543
imp 6700 89
all 6701
imp 6702 89
= 6682 6673
imp 6704 89
all 6705
imp 6706 89
* 6673 5
= 6682 6708
imp 6709 89
all 6710
imp 6711 89
imp 6707 6712
* 1479 795
s 6714
* 6715 1
= 6716 17
imp 6717 89
all 6718
imp 6719 89
= 6716 69
imp 6721 89
all 6722
imp 6723 89
imp 6720 6724
all 6725
* 561 512
s 6727
spec 249 6728 871
spec 6726 6587 6729
spec 6713 4193 6730
* 6728 17
= 6732 6587
spec 6701 17 871
mp 6733 6734 871
intro 6735
mp 6703 6731 6736
subst 6686 6687 6588 6696 6737
subst 6678 127 1 6679 6738
mp 6625 871 6739
intro 6740
mp 6620 6671 6741
intro 6742
dne 6743
subst 6586 6588 6592 6618 6744
intro 6745
gen 6746
mp 6578 6581 6747
intro 6748
mp 6568 871 6749
intro 6750
gen 6751
mp 6466 871 6752
intro 6753
dne 6754
mp 6552 871 6755
intro 6756
gen 6757
mp 6469 6537 6758
intro 6759
dne 6760
mp 6462 871 6761
intro 6762
gen 6763
mp 6380 6447 6764
intro 6765
dne 6766
intro 6767
intro 6768
gen 6769
mp 6395 6443 6770
mp 6383 6387 6771
intro 6772
intro 6773
gen 6774
gen 6775
mp 443 6376 6776
intro 6777
s 148
* 17 6779
+ 6780 5
* 112 6781
s 6782
= 6783 1
* 17 17
* 5 6785
* 1 6786
* 1 17
+ 6788 5444
+ 6787 6789
+ 51 6790
s 348
* 6792 6779
= 1 6793
= 6793 1
+ 51 5444
+ 51 6788
* 6796 6797
+ 51 5422
+ 51 5420
* 6799 6800
= 6801 1
+ 6787 5444
+ 6797 6803
* 5 5425
+ 6805 5422
+ 6800 6806
= 6807 1
+ 6788 6803
+ 51 6809
+ 5420 6806
+ 51 6811
= 6812 216
+ 6805 1
+ 5420 6814
+ 5420 1
+ 6805 6816
= 6815 6817
+ 5445 8
+ 5445 1
+ 5 6820
= 6819 6821
all 6822
spec 34 6788 871
spec 6823 6787 6824
spec 6818 5444 6825
refl 6810
law 6827
subst 6813 6809 6790 6826 6828
+ 6800 1
+ 51 6816
= 6830 6831
+ 4945 1
= 6833 6281
all 6834
spec 23 51 871
spec 6835 6788 6836
spec 6832 6803 6837
subst 6808 6810 6791 6829 6838
* 51 6797
* 5444 6797
+ 6840 6841
* 51 6800
* 5422 6800
+ 6843 6844
= 6845 1
+ 6797 6841
+ 6800 6844
= 6848 6830
= 6844 1
+ 5444 6787
+ 5422 1
+ 1 5422
= 6852 6853
spec 15 5444 871
spec 6854 6787 6855
* 5444 6788
+ 5742 6857
* 5422 51
* 5422 5420
+ 6859 6860
= 6861 1
+ 5444 6857
+ 5422 6860
= 6864 6852
= 6860 1
* 1 6785
* 5 6867
* 5 5424
* 17 6869
= 6870 1
* 64 6785
spec 5751 6785 5752
* 59 6785
* 69 5424
* 1 5424
= 6875 6876
= 70 6788
spec 66 5 871
spec 6878 1 6879
refl 6874
law 6881
subst 6877 59 64 6880 6882
= 1 6875
* 148 1
* 112 59
= 6885 6886
all 6887
spec 86 5 871
spec 6888 1 6889
spec 84 6785 6890
subst 6884 6874 6868 6891 6882
subst 6871 6874 6872 6883 6892
subst 6871 6872 6787 6873 6893
* 17 6788
* 5 6895
* 112 5420
* 17 6897
= 6898 70
= 6897 1
* 6788 17
* 5420 1
* 5 238
= 6902 6903
spec 85 17 5288
spec 6904 17 6905
* 70 17
* 148 112
= 6908 5938
= 238 5938
spec 66 17 871
spec 6910 1 6911
refl 6907
law 6913
subst 6909 70 6788 6912 6914
= 1 6908
spec 5681 1 5682
spec 6887 17 6917
subst 6916 6907 6895 6918 6914
subst 6900 6907 6901 6915 6919
subst 6900 6901 6867 6906 6920
refl 6896
law 6922
subst 6899 6895 6867 6921 6923
* 17 238
= 5769 6925
spec 6888 17 6889
spec 6926 6788 6927
subst 6866 6896 6868 6924 6928
subst 6866 6868 6787 6894 6929
refl 6863
law 6931
subst 6865 6857 6787 6930 6932
+ 1 6860
= 6861 6934
spec 53 5444 871
refl 6858
law 6937
subst 6935 5742 5444 6936 6938
subst 6862 6863 6851 6933 6939
* 5422 216
+ 6859 5769
= 6941 6942
* 5447 8
* 5447 5
+ 6945 5675
= 6944 6946
all 6947
spec 74 5444 871
spec 6948 51 6949
spec 6943 6788 6950
subst 6850 6858 6851 6940 6951
subst 6850 6851 6803 6856 6952
refl 6847
law 6954
subst 6849 6841 6803 6953 6955
+ 1 6844
= 6845 6957
= 6843 1
* 51 51
* 51 6788
+ 6960 6961
* 51 5420
+ 6960 6963
= 6964 1
+ 51 6961
+ 51 6963
= 6967 216
spec 56 6788 871
refl 6966
law 6970
subst 6968 6961 6788 6969 6971
+ 1 6963
= 6964 6973
spec 56 51 871
refl 6962
law 6976
subst 6974 6960 51 6975 6977
subst 6965 6966 6797 6972 6978
* 51 216
+ 6960 55
= 6980 6981
spec 6250 51 6251
spec 6982 6788 6983
subst 6959 6962 6797 6979 6984
refl 6842
law 6986
subst 6958 6840 6797 6985 6987
subst 6846 6847 6804 6956 6988
* 6799 1
+ 55 5769
= 6990 6991
spec 4949 5444 4950
spec 6992 6797 6993
subst 6802 6842 6804 6989 6994
subst 6802 6804 6791 6839 6995
* 6796 402
* 6799 6779
= 6998 6990
= 6779 1
+ 6788 51
+ 1 5420
= 6816 7002
spec 15 6788 871
spec 7003 51 7004
s 6788
+ 5420 51
= 1 7007
= 7007 1
+ 6788 0
s 7010
+ 5420 0
s 7012
= 7013 193
add0 6788
law 7015
refl 7011
law 7017
subst 7014 7010 6788 7016 7018
addS 6788 0
law 7020
subst 7009 7011 7006 7019 7021
refl 7001
law 7023
subst 7008 7001 7006 7022 7024
= 6779 193
refl 402
law 7027
subst 7026 70 6788 6912 7028
subst 7000 7006 7001 7025 7029
subst 7000 7001 6797 7005 7030
refl 6997
law 7032
subst 6999 402 6797 7031 7033
* 1 6779
= 6793 7035
= 6792 1
+ 5444 51
spec 6854 51 6855
s 5444
+ 5422 51
= 1 7041
= 7041 1
+ 5444 0
s 7044
+ 5422 0
s 7046
= 7047 193
add0 5444
law 7049
refl 7045
law 7051
subst 7048 7044 5444 7050 7052
addS 5444 0
law 7054
subst 7043 7045 7040 7053 7055
refl 7038
law 7057
subst 7042 7038 7040 7056 7058
= 6792 193
spec 6910 5 6911
refl 407
law 7062
subst 7060 69 5444 7061 7063
subst 7037 7040 7038 7059 7064
subst 7037 7038 6796 7039 7065
refl 408
law 7067
subst 7036 407 6796 7066 7068
subst 6795 6997 6798 7034 7069
subst 6795 6798 6791 6996 7070
subst 6794 408 6791 7071 7068
+ 6790 51
+ 5420 5422
+ 6805 7074
+ 7075 51
= 7076 1
+ 51 6789
+ 6787 7078
+ 6805 216
+ 51 6814
= 7080 7081
* 17 5450
+ 7083 8
+ 7083 1
+ 5 7085
= 7084 7086
all 7087
spec 34 6787 871
spec 7088 51 7089
spec 7082 6789 7090
+ 6789 51
+ 6787 7092
+ 7074 51
+ 6805 7094
= 7095 6814
= 7094 1
+ 6788 6796
+ 5420 216
= 7099 6831
spec 6823 51 6824
spec 7100 5444 7101
+ 6788 7038
+ 5420 7041
= 7104 6816
refl 7103
law 7106
subst 7105 7038 6796 7039 7107
+ 7074 1
+ 5420 6852
= 7109 7110
+ 5445 5
+ 7112 1
= 7113 6819
all 7114
spec 23 6788 871
spec 7115 5444 7116
spec 7111 51 7117
subst 7097 7103 7098 7108 7118
subst 7097 7098 7078 7102 7119
refl 7093
law 7121
subst 7096 7092 7078 7120 7122
+ 7075 1
+ 6805 7109
= 7124 7125
+ 7083 5
+ 7127 1
= 7128 7084
all 7129
spec 23 6787 871
spec 7130 6789 7131
spec 7126 51 7132
subst 7077 7093 7079 7123 7133
subst 7077 7079 6791 7091 7134
s 6790
= 1 7076
+ 6790 0
s 7138
+ 7075 0
s 7140
= 7141 193
add0 6790
law 7143
refl 7139
law 7145
subst 7142 7138 6790 7144 7146
addS 6790 0
law 7148
subst 7077 7139 7136 7147 7149
refl 7073
law 7151
subst 7137 7073 7136 7150 7152
= 6783 193
= 6782 1
* 1 5444
+ 7156 5
+ 1 7157
* 17 7158
* 5 5422
+ 7160 17
+ 5 7161
* 112 7162
= 7163 1
* 17 7157
+ 70 7165
* 112 7161
+ 148 7167
= 7168 1
+ 6788 7165
+ 5420 7167
= 7171 6816
= 7167 1
* 17 7156
+ 7174 69
* 112 7160
+ 7176 348
= 7177 1
+ 6787 69
+ 6805 348
= 7180 6814
refl 7179
law 7182
subst 7181 69 5444 7061 7183
+ 1 348
= 7177 7185
= 7176 1
* 17 5444
* 1 7188
* 5 6138
= 7190 59
= 6138 1
* 5444 17
spec 6926 17 6927
* 69 17
= 6144 5938
refl 7195
law 7197
subst 7196 69 5444 7061 7198
= 1 6144
* 348 1
* 112 70
= 7201 7202
spec 5681 5 5682
spec 7203 17 7204
subst 7200 7195 7188 7205 7198
subst 7192 7195 7193 7199 7206
subst 7192 7193 6786 7194 7207
refl 7189
law 7209
subst 7191 7188 6786 7208 7210
* 6788 5444
spec 6904 5444 6905
* 70 5444
* 148 5422
= 7215 5423
refl 7214
law 7217
subst 7216 70 6788 6912 7218
= 1 7215
spec 6887 5444 6917
subst 7220 7214 7174 7221 7218
subst 7187 7214 7212 7219 7222
subst 7187 7212 7189 7213 7223
subst 7187 7189 6787 7211 7224
refl 7175
law 7226
subst 7186 7174 6787 7225 7227
subst 7178 7179 6803 7184 7228
+ 7160 1
* 112 7230
+ 7176 238
= 7231 7232
spec 5648 7156 5649
spec 7233 5 7234
subst 7173 7175 6803 7229 7235
refl 7170
law 7237
subst 7172 7165 6803 7236 7238
+ 1 7167
= 7168 7240
refl 7166
law 7242
subst 7241 70 6788 6912 7243
subst 7169 7170 6809 7239 7244
spec 5648 1 5649
spec 4794 7157 7246
subst 7164 7166 6809 7245 7247
subst 7164 6809 6790 6826 7248
= 6782 238
= 6781 1
+ 7157 1
+ 7161 5
= 7253 1
+ 7156 13
+ 7160 8
+ 5 7230
= 7256 7257
* 17 5447
+ 7259 8
+ 7259 1
+ 5 7261
= 7260 7262
all 7263
spec 34 7156 871
spec 7264 1 7265
spec 7258 5 7266
+ 7156 8
+ 7160 18
= 7269 7230
refl 7268
law 7271
subst 7270 8 13 4994 7272
+ 7161 1
+ 7160 25
= 7274 7275
+ 7259 5
+ 7277 1
= 7278 7260
all 7279
spec 23 7156 871
spec 7280 5 7281
spec 7276 1 7282
subst 7254 7268 7255 7273 7283
subst 7254 7255 7158 7267 7284
= 6781 13
= 6780 1
* 5 6797
* 17 6800
= 7289 1
+ 5 7156
spec 4103 7156 4104
* 5 6788
+ 4778 7293
* 17 5420
+ 4781 7295
= 7296 1
+ 5 7293
+ 17 7295
= 7299 25
= 7295 1
* 64 17
spec 5751 17 5752
* 59 17
* 69 112
= 7305 5938
refl 7304
law 7307
subst 7306 59 64 6880 7308
= 1 7305
spec 84 17 6890
subst 7310 7304 7293 7311 7308
subst 7301 7304 7302 7309 7312
subst 7301 7302 7156 7303 7313
refl 7298
law 7315
subst 7300 7293 7156 7314 7316
+ 1 7295
= 7296 7318
refl 7294
law 7320
subst 7319 4778 5 4804 7321
subst 7297 7298 7291 7317 7322
spec 4811 6788 4812
subst 7290 7294 7291 7323 7324
subst 7290 7291 7157 7292 7325
= 6780 70
refl 403
law 7328
subst 7327 402 6797 7031 7329
subst 7287 7288 7157 7326 7330
refl 404
law 7332
subst 7286 403 7157 7331 7333
subst 7251 7252 7158 7285 7334
refl 405
law 7336
subst 7250 404 7158 7335 7337
subst 7155 7159 6790 7249 7338
refl 406
law 7340
subst 7154 405 6790 7339 7341
subst 6784 7136 7073 7153 7342
subst 6784 7073 6791 7135 7343
subst 6784 6791 408 7072 7344
gen 7345
gen 7346
gen 7347
mp 412 6778 7348
intro 7349
* 759 5
* 6728 1
s 7352
= 7351 7353
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
= 58 364
imp 7361 89
all 7362
spec 2761 193 871
spec 220 1 871
mp 220 7364 7365
= 113 127
imp 7367 89
all 7368
imp 7369 89
imp 635 186
imp 2573 7371
spec 6428 17 6429
spec 7372 112 7373
+ 193 5
= 7375 17
spec 421 5 871
+ 6 17
= 7378 1
+ 51 13
+ 168 5
= 1 7381
= 7381 1
+ 51 17
+ 7384 5
= 7385 1
+ 51 18
= 7387 216
refl 6281
law 7389
subst 7388 8 13 4994 7390
+ 7384 1
+ 51 25
= 7392 7393
spec 6835 5 6836
spec 7394 1 7395
subst 7386 6281 7380 7391 7396
= 7381 13
= 168 1
+ 5 51
spec 4103 51 4104
+ 17 51
= 1 7402
= 7402 1
+ 5 0
s 7405
+ 17 0
s 7407
= 7408 193
add0 5
law 7410
refl 7406
law 7412
subst 7409 7405 5 7411 7413
addS 5 0
law 7415
subst 7404 7406 6 7414 7416
refl 7400
law 7418
subst 7403 7400 6 7417 7419
subst 7399 7400 4945 7401 7420
refl 7
law 7422
subst 7398 6 4945 7421 7423
subst 7383 6833 7380 7397 7424
subst 7382 7 7380 7425 7423
+ 216 5
spec 6835 1 6836
spec 6834 5 7428
= 7378 42
= 6 1
+ 1 51
spec 15 1 871
spec 14 51 7433
= 1 7400
= 7400 1
+ 1 0
s 7437
= 7406 193
add0 1
law 7440
refl 7438
law 7442
subst 7439 7437 1 7441 7443
addS 1 0
law 7445
subst 7436 7438 193 7444 7446
refl 7432
law 7448
subst 7435 7432 193 7447 7449
subst 7431 7432 216 7434 7450
refl 7375
law 7452
subst 7430 193 216 7451 7453
subst 7379 7427 7380 7429 7454
subst 7379 7380 7 7426 7455
subst 7379 7 17 871 7456
mp 7376 7377 7457
intro 7458
mp 423 7374 7459
mp 7370 7460 871
mp 4125 7366 7461
* 888 5
s 6699
= 7463 7464
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
* 759 1
* 758 758
* 758 7473
s 7474
= 7472 7475
imp 7476 89
all 7477
= 216 758
imp 7479 89
all 7480
imp 7481 89
spec 346 380 871
= 216 568
imp 7484 89
all 7485
imp 7486 89
imp 229 7487
imp 4300 7488
spec 236 168 871
spec 7489 364 7490
mp 4296 7491 4332
mp 2805 7492 871
mp 7482 7483 7493
* 926 5
s 6682
= 7495 7496
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
* 561 17
* 561 887
* 7504 7505
+ 7506 5
* 888 7507
= 7508 7464
imp 7509 89
all 7510
imp 7511 89
* 283 5
* 283 758
* 7513 7514
+ 7515 1
spec 7501 7516 871
* 759 7516
* 6728 7515
s 7519
= 7518 7520
spec 7510 7515 871
= 7508 1
* 759 7515
+ 7524 7472
* 888 7506
+ 7526 7463
= 7527 1
+ 7524 7475
* 887 887
* 887 7530
s 7531
+ 7526 7532
= 7533 1
* 513 7515
s 7535
+ 7524 7536
* 978 7506
s 7538
+ 7526 7539
= 7540 1
+ 759 513
* 7542 7515
s 7543
+ 888 978
* 7545 7506
s 7546
* 1 7506
s 7548
= 7547 7549
= 1 6698
= 6698 1
+ 283 168
* 7553 512
s 7554
+ 561 283
* 7556 519
s 7557
= 7558 1
+ 758 513
s 7560
= 1 7545
+ 888 1
+ 887 1
s 7564
= 7563 7565
spec 11 758 871
spec 7566 513 7567
refl 7542
law 7569
subst 7562 7542 7561 7568 7570
= 7558 193
* 7556 1
+ 571 288
= 7573 7574
+ 563 5
* 7576 1
+ 3538 59
= 7577 7578
all 7579
spec 80 283 871
spec 7580 168 7581
spec 7575 512 7582
refl 7555
law 7584
subst 7572 7554 7560 7583 7585
subst 7559 7561 7542 7571 7586
* 1 519
s 7588
= 6698 7589
+ 283 17
s 7591
= 1 7556
addS 283 17
law 7594
refl 7553
law 7596
subst 7593 7553 7592 7595 7597
= 563 193
+ 561 112
= 1 7600
refl 7591
law 7602
subst 7601 7591 127 871 7603
refl 561
law 7605
subst 7599 127 7591 7604 7606
subst 4957 7592 7553 7598 7607
refl 6728
law 7609
subst 7590 561 7553 7608 7610
subst 7552 7555 7542 7587 7611
subst 7551 6728 7542 7612 7610
refl 7544
law 7614
subst 7550 7542 6728 7613 7615
+ 7524 7535
s 7617
+ 7526 7538
s 7619
= 7620 193
= 1 7546
* 7545 1
* 888 1
* 978 1
+ 7624 7625
= 7623 7626
+ 926 5
* 7628 1
* 926 1
+ 7630 59
= 7629 7631
all 7632
spec 80 759 871
spec 7633 513 7634
spec 7627 7515 7635
refl 7543
law 7637
subst 7622 7543 7617 7636 7638
refl 7618
law 7640
subst 7621 7617 7543 7639 7641
addS 7524 7535
law 7643
subst 7541 7618 7544 7642 7644
subst 7541 7544 7520 7616 7645
+ 7526 193
= 7533 7647
= 1 7538
= 7538 1
* 168 7513
* 512 7514
* 7651 7652
* 519 7505
* 1 7654
= 7655 7531
* 283 7504
= 1 7657
= 7657 1
* 168 5
* 283 7660
* 283 17
* 561 7662
= 7663 571
refl 7661
law 7665
subst 7664 7660 512 871 7666
+ 7160 5420
+ 5444 7668
+ 5 7669
= 1 7663
= 7663 1
+ 5 5444
* 5589 7673
* 4927 5427
= 7675 1
+ 7673 7668
+ 5427 1
+ 17 6852
= 7678 7679
spec 4684 5444 4685
spec 7680 7668 7681
* 51 7673
* 112 7673
+ 7683 7684
* 51 5427
* 127 5427
+ 7686 7687
= 7688 1
+ 7673 7684
+ 5427 7687
= 7691 7678
= 7687 1
+ 5420 7160
+ 1 5445
= 6820 7695
spec 15 5420 871
spec 7696 7160 7697
* 112 5444
+ 148 7699
* 127 5422
+ 146 7701
= 7702 1
+ 5420 7699
+ 5445 7701
= 7705 6820
= 7701 1
* 5 348
* 17 5415
= 7709 70
refl 7708
law 7711
subst 7710 348 5422 5843 7712
* 5420 17
* 5445 1
* 17 5291
= 7715 7716
spec 6888 112 6889
spec 7717 17 7718
* 148 17
* 146 112
= 7721 5938
refl 7720
law 7723
subst 7722 148 5420 6179 7724
= 1 7721
* 146 1
* 127 70
= 7727 7728
spec 6154 5 6155
spec 7729 17 7730
subst 7726 7720 7699 7731 7724
subst 7707 7720 7714 7725 7732
subst 7707 7714 7708 7719 7733
subst 7707 7708 7160 7713 7734
refl 7704
law 7736
subst 7706 7699 7160 7735 7737
+ 1 7701
= 7702 7739
refl 7700
law 7741
subst 7740 148 5420 6179 7742
subst 7703 7704 7694 7738 7743
* 127 25
+ 146 5291
= 7745 7746
* 364 8
+ 5293 4942
= 7748 7749
all 7750
spec 74 112 871
spec 7751 5 7752
spec 7747 5444 7753
subst 7693 7700 7694 7744 7754
subst 7693 7694 7668 7698 7755
refl 7690
law 7757
subst 7692 7684 7668 7756 7758
+ 1 7687
= 7688 7760
= 7686 1
* 51 5444
+ 5253 7763
+ 4311 6225
= 7765 1
+ 5 7763
+ 17 6225
= 7768 25
spec 56 5444 871
refl 7767
law 7771
subst 7769 7763 5444 7770 7772
+ 1 6225
= 7765 7774
refl 7764
law 7776
subst 7775 5253 5 6239 7777
subst 7766 7767 7673 7773 7778
spec 6246 5444 6252
subst 7762 7764 7673 7779 7780
refl 7685
law 7782
subst 7761 7683 7673 7781 7783
subst 7689 7690 7677 7759 7784
spec 6347 7673 6348
subst 7676 7685 7677 7785 7786
subst 7676 7677 7670 7682 7787
* 5589 7660
* 4927 7662
= 7790 6345
= 7662 1
* 7384 5
* 5589 17
= 7794 1
+ 5253 69
+ 4311 348
= 7797 1
+ 5 69
+ 17 348
= 7800 25
refl 7799
law 7802
subst 7801 69 5444 7061 7803
= 7797 7185
refl 7796
law 7806
subst 7805 5253 5 6239 7807
subst 7798 7799 7673 7804 7808
= 6326 6329
spec 4949 17 4950
spec 7810 5 7811
subst 7795 7796 7673 7809 7812
= 7662 6788
= 283 1
spec 2387 51 2388
= 1 5797
= 5797 1
= 5802 193
add0 17
law 7820
refl 7408
law 7822
subst 7819 7407 17 7821 7823
addS 17 0
law 7825
subst 7818 7408 168 7824 7826
refl 7402
law 7828
subst 7817 7402 168 7827 7829
subst 7815 7402 7384 7816 7830
refl 7660
law 7832
subst 7814 168 7384 7831 7833
subst 7792 7793 7673 7813 7834
refl 7789
law 7836
subst 7791 7660 7673 7835 7837
* 1 7662
= 7663 7839
subst 7840 283 5589 5815 7666
subst 7672 7789 7674 7838 7841
subst 7672 7674 7670 7788 7842
subst 7671 7661 7670 7843 7666
+ 5 5420
* 7384 7845
+ 17 5445
* 5589 7847
= 7848 1
+ 5444 7160
+ 7845 7850
+ 5422 7259
+ 7847 7852
= 7853 1
+ 5420 7850
+ 5 7855
+ 5445 7852
+ 17 7857
= 7858 25
= 7857 1
+ 5444 7694
+ 5445 7259
+ 5422 7862
= 7863 6852
refl 7861
law 7865
subst 7864 7694 7668 7698 7866
+ 5445 6852
+ 5422 6820
= 7868 7869
+ 5560 8
+ 5560 1
+ 5 7872
= 7871 7873
all 7874
spec 34 5420 871
spec 7875 5444 7876
spec 7870 7160 7877
subst 7860 7861 7669 7867 7878
refl 7856
law 7880
subst 7859 7855 7669 7879 7881
+ 7847 1
+ 17 6820
= 7883 7884
spec 4684 5420 4685
spec 7885 7850 7886
subst 7854 7856 7670 7882 7887
* 51 7845
* 17 7845
+ 7889 7890
* 51 7847
* 112 7847
+ 7892 7893
= 7894 1
+ 7845 7890
+ 7847 7893
= 7897 7883
= 7893 1
+ 69 7295
* 112 5445
+ 348 7901
= 7902 1
+ 5444 7295
+ 5422 7901
= 7905 6852
= 7901 1
* 5444 112
spec 6926 112 6927
* 348 127
= 7910 5283
refl 7305
law 7912
subst 7911 69 5444 7061 7913
= 1 7910
spec 7203 112 7204
subst 7915 7305 7295 7916 7913
subst 7907 7305 7908 7914 7917
subst 7907 7908 7160 7909 7918
refl 7904
law 7920
subst 7906 7295 7160 7919 7921
+ 1 7901
= 7902 7923
refl 7900
law 7925
subst 7924 69 5444 7061 7926
subst 7903 7904 7850 7922 7927
* 112 25
+ 348 238
= 7929 7930
spec 5648 5 5649
spec 7931 5420 7932
subst 7899 7900 7850 7928 7933
refl 7896
law 7935
subst 7898 7890 7850 7934 7936
+ 1 7893
= 7894 7938
= 7892 1
+ 5253 6963
* 51 5445
+ 4311 7942
= 7943 1
+ 5 6963
+ 17 7942
= 7946 25
spec 56 5420 871
refl 7945
law 7949
subst 7947 6963 5420 7948 7950
+ 1 7942
= 7943 7952
refl 7941
law 7954
subst 7953 5253 5 6239 7955
subst 7944 7945 7845 7951 7956
spec 6246 5420 6252
subst 7940 7941 7845 7957 7958
refl 7891
law 7960
subst 7939 7889 7845 7959 7961
subst 7895 7896 7851 7937 7962
spec 7810 7845 7811
subst 7849 7891 7851 7963 7964
subst 7849 7851 7670 7888 7965
* 7384 7513
* 5589 7504
= 7968 6326
= 7504 1
* 5589 5
* 4927 17
= 7972 1
+ 5253 148
+ 4311 146
= 7975 1
+ 5 148
+ 17 146
= 7978 25
refl 7977
law 7980
subst 7979 148 5420 6179 7981
+ 1 146
= 7975 7983
refl 7974
law 7985
subst 7984 5253 5 6239 7986
subst 7976 7977 7845 7982 7987
spec 6347 5 6348
subst 7973 7974 7845 7988 7989
= 7504 6788
refl 7513
law 7992
subst 7991 283 5589 5815 7993
subst 7970 7971 7845 7990 7994
refl 7967
law 7996
subst 7969 7513 7845 7995 7997
* 1 7504
= 7657 7999
refl 7651
law 8001
subst 8000 168 7384 7831 8002
subst 7659 7967 7846 7998 8003
subst 7659 7846 7670 7966 8004
subst 7659 7670 7661 7844 8005
subst 7659 7661 758 7667 8006
subst 7658 7651 758 8007 8002
* 887 1
= 8009 7531
= 1 7654
= 7654 1
* 512 283
* 8013 758
* 519 561
* 8015 887
* 1 887
= 8016 8017
* 519 1
= 8019 7588
spec 66 512 871
spec 8020 283 8021
refl 8014
law 8023
subst 8018 8013 758 8022 8024
= 1 8016
* 8015 1
* 519 571
= 8027 8028
* 690 5
* 8030 1
* 690 59
= 8031 8032
all 8033
spec 86 512 871
spec 8034 283 8035
spec 8029 758 8036
subst 8026 8014 7652 8037 8024
subst 8012 8014 7473 8025 8038
refl 7652
law 8040
subst 8011 7652 7473 8039 8041
refl 7474
law 8043
subst 8010 7473 7652 8042 8044
subst 7656 758 7651 8008 8045
* 7504 1
* 978 8047
* 7657 8019
= 8048 8049
* 4414 59
* 690 1
* 568 8052
= 8051 8053
all 8054
* 3534 59
* 2031 70
= 8056 8057
all 8058
all 8059
spec 354 168 871
spec 8060 512 8061
spec 8055 7513 8062
spec 8050 7514 8063
subst 7650 7653 7474 8046 8064
refl 7535
law 8066
subst 7649 7535 7474 8065 8067
refl 7529
law 8069
subst 7648 7474 7535 8068 8070
subst 7534 7537 7520 7646 8071
+ 7526 1
= 7527 8073
refl 7525
law 8075
subst 8074 7472 7475 871 8076
subst 7528 7529 7520 8072 8077
+ 7506 1
* 888 8079
+ 7526 7624
= 8080 8081
* 926 8
+ 7495 7630
= 8083 8084
all 8085
spec 74 759 871
spec 8086 7515 8087
spec 8082 1 8088
subst 7523 7525 7520 8078 8089
mp 7521 7522 8090
intro 8091
mp 7512 7517 8092
intro 8093
mp 7503 871 8094
intro 8095
gen 8096
mp 7478 7494 8097
intro 8098
dne 8099
mp 7471 871 8100
intro 8101
gen 8102
mp 7363 7462 8103
intro 8104
dne 8105
mp 7360 871 8106
intro 8107
gen 8108
mp 378 871 8109
intro 8110
dne 8111
intro 8112
intro 8113
intro 8114
intro 8115
gen 8116
gen 8117
gen 8118
gen 8119
mp 401 7350 8120
intro 8121
* 5415 69
= 8123 1
* 112 83
* 112 69
* 127 8126
= 8127 1
* 112 5750
* 146 148
= 1 8130
spec 7729 70 7730
refl 350
law 8133
subst 8131 350 8129 8132 8134
= 8127 5291
= 8126 1
* 17 148
= 1 8138
= 8138 1
= 8138 70
refl 5750
law 8142
subst 8141 70 6788 6912 8143
subst 8140 7293 7156 7314 8144
subst 8139 5750 7156 8145 8143
* 17 64
= 7699 1
* 1 69
= 7708 59
refl 8149
law 8151
subst 8150 69 5444 7061 8152
* 6788 5
spec 6904 5 6905
* 70 5
= 7720 6788
refl 8156
law 8158
subst 8157 70 6788 6912 8159
= 1 7720
spec 6887 5 6917
subst 8161 8156 8147 8162 8159
subst 8148 8156 8154 8160 8163
subst 8148 8154 8149 8155 8164
subst 8148 8149 7156 8153 8165
= 8126 238
refl 83
law 8168
subst 8167 59 64 6880 8169
subst 8137 8147 7156 8166 8170
subst 8137 7156 5750 8146 8171
refl 8125
law 8173
subst 8136 83 5750 8172 8174
subst 8128 8129 350 8135 8175
spec 6153 59 6156
subst 8124 8125 350 8176 8177
gen 8178
gen 8179
gen 8180
gen 8181
mp 355 8122 8182
intro 8183
spec 337 1 871
mp 229 8185 871
* 168 1
* 17 6785
s 8188
= 8187 8189
imp 8190 89
all 8191
imp 8192 89
s 59
* 6 8194
= 8195 341
spec 8191 8194 871
s 64
* 193 8198
* 1 1
* 1 8200
s 8201
= 8199 8202
subst 3082 5 193 871 3084
s 6
* 6 5
s 8206
* 8205 8207
= 8208 1
+ 8200 8201
+ 8200 8210
+ 8200 8211
+ 1 8212
+ 1 8213
+ 1 8214
+ 51 8215
+ 51 8216
* 193 193
* 193 8218
s 8219
* 6 6
* 6 8221
s 8222
= 1 8223
= 8223 1
+ 8216 51
+ 339 340
+ 339 8227
+ 339 8228
+ 5 8229
+ 5 8230
+ 5 8231
+ 51 8232
+ 8233 51
= 8234 1
+ 8215 51
+ 51 8236
+ 8232 51
+ 51 8238
= 8239 216
= 8238 1
+ 51 8214
+ 1 8242
spec 6282 8214 6284
+ 8214 51
+ 1 8245
+ 8231 51
+ 5 8247
= 8248 8
= 8247 1
+ 51 8213
+ 1 8251
spec 6282 8213 6284
+ 8213 51
+ 1 8254
+ 8230 51
+ 5 8256
= 8257 8
= 8256 1
+ 51 8212
+ 1 8260
spec 6282 8212 6284
+ 8212 51
+ 1 8263
+ 8229 51
+ 5 8265
= 8266 8
= 8265 1
+ 51 8211
+ 8200 8269
+ 339 216
+ 339 1
+ 51 8272
= 8271 8273
+ 6785 8
+ 6785 1
+ 5 8276
= 8275 8277
all 8278
spec 34 8200 871
spec 8279 51 8280
spec 8274 8211 8281
+ 8211 51
+ 8200 8283
+ 8228 51
+ 339 8285
= 8286 8272
= 8285 1
+ 51 8210
+ 8200 8289
spec 8274 8210 8281
+ 8210 51
+ 8200 8292
+ 8227 51
+ 339 8294
= 8295 8272
= 8294 1
+ 51 8201
+ 8200 8298
spec 8274 8201 8281
+ 8201 51
+ 8200 8301
+ 340 51
+ 339 8303
= 8304 8272
+ 340 1
+ 1 340
= 8306 8307
spec 15 8201 871
spec 8308 51 8309
refl 8302
law 8311
subst 8305 8301 8298 8310 8312
+ 8227 1
+ 339 8306
= 8314 8315
+ 6785 5
+ 8317 1
= 8318 8275
all 8319
spec 23 8200 871
spec 8320 8201 8321
spec 8316 51 8322
subst 8297 8302 8299 8313 8323
subst 8297 8299 8289 8300 8324
refl 8293
law 8326
subst 8296 8292 8289 8325 8327
+ 8228 1
+ 339 8314
= 8329 8330
spec 8320 8210 8321
spec 8331 51 8332
subst 8288 8293 8290 8328 8333
subst 8288 8290 8269 8291 8334
refl 8284
law 8336
subst 8287 8283 8269 8335 8337
+ 8229 1
+ 339 8329
= 8339 8340
spec 8320 8211 8321
spec 8341 51 8342
subst 8268 8284 8270 8338 8343
subst 8268 8270 8260 8282 8344
refl 8264
law 8346
subst 8267 8263 8260 8345 8347
+ 8230 1
+ 5 8339
= 8349 8350
spec 22 8212 4727
spec 8351 51 8352
subst 8259 8264 8261 8348 8353
subst 8259 8261 8251 8262 8354
refl 8255
law 8356
subst 8258 8254 8251 8355 8357
+ 8231 1
+ 5 8349
= 8359 8360
spec 22 8213 4727
spec 8361 51 8362
subst 8250 8255 8252 8358 8363
subst 8250 8252 8242 8253 8364
refl 8246
law 8366
subst 8249 8245 8242 8365 8367
+ 8232 1
+ 5 8359
= 8369 8370
spec 22 8214 4727
spec 8371 51 8372
subst 8241 8246 8243 8368 8373
subst 8241 8243 8216 8244 8374
refl 8237
law 8376
subst 8240 8236 8216 8375 8377
+ 8233 1
+ 51 8369
= 8379 8380
spec 6835 8215 6836
spec 8381 51 8382
subst 8235 8237 8217 8378 8383
s 8216
= 1 8234
+ 8216 0
s 8387
+ 8233 0
s 8389
= 8390 193
add0 8216
law 8392
refl 8388
law 8394
subst 8391 8387 8216 8393 8395
addS 8216 0
law 8397
subst 8235 8388 8385 8396 8398
refl 8226
law 8400
subst 8386 8226 8385 8399 8401
= 8223 193
= 8222 1
+ 1 8200
+ 1 8405
+ 51 8406
* 216 8407
+ 5 339
+ 5 8409
+ 51 8410
* 4945 8411
= 8412 1
+ 1 8211
+ 8407 8414
+ 5 8228
+ 8411 8416
= 8417 1
+ 8406 8414
+ 51 8419
+ 8410 8416
+ 51 8421
= 8422 216
= 8421 1
+ 8405 8414
+ 1 8425
+ 8409 8416
+ 5 8427
= 8428 8
= 8427 1
+ 8200 8414
+ 1 8431
+ 339 8416
+ 5 8433
= 8434 8
+ 339 8
+ 5 8272
= 8436 8437
spec 8279 1 8280
spec 8438 8211 8439
refl 8432
law 8441
subst 8435 8431 8213 8440 8442
+ 8409 1
= 8444 8437
spec 22 8200 4727
spec 8445 8414 8446
subst 8430 8432 8214 8443 8447
refl 8426
law 8449
subst 8429 8425 8214 8448 8450
+ 8410 1
+ 5 8444
= 8452 8453
spec 22 8405 4727
spec 8454 8414 8455
subst 8424 8426 8215 8451 8456
refl 8420
law 8458
subst 8423 8419 8215 8457 8459
+ 8411 1
+ 51 8452
= 8461 8462
spec 6835 8406 6836
spec 8463 8414 8464
subst 8418 8420 8216 8460 8465
* 51 8407
* 1 8407
+ 8467 8468
* 51 8411
* 5 8411
+ 8470 8471
= 8472 1
+ 8407 8468
+ 8411 8471
= 8475 8461
= 8471 1
* 1 8406
+ 52 8478
* 5 8410
+ 4778 8480
= 8481 1
+ 1 8478
+ 5 8480
= 8484 8
= 8480 1
* 1 8405
+ 8200 8487
* 5 8409
+ 339 8489
= 8490 8272
* 5 8
+ 339 59
= 8492 8493
spec 73 1 4832
spec 8494 8200 8495
refl 8488
law 8497
subst 8491 8487 8210 8496 8498
spec 8494 8405 8495
subst 8486 8488 8211 8499 8500
refl 8483
law 8502
subst 8485 8478 8211 8501 8503
+ 1 8480
= 8481 8505
refl 8479
law 8507
subst 8506 52 1 4840 8508
subst 8482 8483 8414 8504 8509
spec 4847 8406 4848
subst 8477 8479 8414 8510 8511
refl 8474
law 8513
subst 8476 8468 8414 8512 8514
+ 1 8471
= 8472 8516
= 8470 1
* 51 8406
+ 6960 8519
* 51 8410
+ 6960 8521
= 8522 1
+ 51 8519
+ 51 8521
= 8525 216
= 8521 1
* 51 8405
+ 55 8528
* 51 8409
+ 5253 8530
= 8531 1
+ 1 8528
+ 5 8530
= 8534 8
= 8530 1
* 51 8200
+ 55 8537
* 51 339
+ 5253 8539
= 8540 1
+ 1 8537
+ 5 8539
= 8543 8
spec 56 8200 871
refl 8542
law 8546
subst 8544 8537 8200 8545 8547
+ 1 8539
= 8540 8549
refl 8538
law 8551
subst 8550 55 1 5350 8552
subst 8541 8542 8405 8548 8553
spec 6250 1 6251
spec 6249 8200 8555
subst 8536 8538 8405 8554 8556
refl 8533
law 8558
subst 8535 8528 8405 8557 8559
+ 1 8530
= 8531 8561
refl 8529
law 8563
subst 8562 55 1 5350 8564
subst 8532 8533 8406 8560 8565
spec 6249 8405 8555
subst 8527 8529 8406 8566 8567
refl 8524
law 8569
subst 8526 8519 8406 8568 8570
+ 1 8521
= 8522 8572
refl 8520
law 8574
subst 8573 6960 51 6975 8575
subst 8523 8524 8407 8571 8576
spec 6982 8406 6983
subst 8518 8520 8407 8577 8578
refl 8469
law 8580
subst 8517 8467 8407 8579 8581
subst 8473 8474 8415 8515 8582
spec 4949 1 4950
spec 4948 8407 8584
subst 8413 8469 8415 8583 8585
subst 8413 8415 8216 8466 8586
* 216 8218
* 4945 8221
= 8589 4946
= 8221 1
* 216 216
* 4945 4945
= 8593 1
+ 216 8405
spec 6834 8405 7428
* 1 216
+ 6980 8597
* 51 4945
* 5 4945
+ 8599 8600
= 8601 1
+ 216 8597
+ 4945 8600
= 8604 6833
= 8600 1
+ 52 8200
+ 4778 339
+ 1 339
= 8608 8609
refl 8607
law 8611
subst 8610 52 1 4840 8612
spec 4847 1 4848
subst 8606 8607 8405 8613 8614
refl 8603
law 8616
subst 8605 8597 8405 8615 8617
+ 1 8600
= 8601 8619
= 8599 1
+ 6960 5253
= 8622 1
+ 51 55
+ 51 5253
= 8625 216
refl 8624
law 8627
subst 8626 55 1 5350 8628
+ 1 5253
= 8622 8630
refl 6981
law 8632
subst 8631 6960 51 6975 8633
subst 8623 8624 216 8629 8634
spec 6982 1 6983
subst 8621 6981 216 8635 8636
refl 8598
law 8638
subst 8620 6980 216 8637 8639
subst 8602 8603 8595 8618 8640
spec 4948 216 8584
subst 8594 8598 8595 8641 8642
subst 8594 8595 8407 8596 8643
* 216 193
* 4945 6
= 8646 4946
refl 8645
law 8648
subst 8647 193 216 7451 8649
* 1 6
= 8221 8651
refl 8218
law 8653
subst 8652 193 216 7451 8654
subst 8591 8645 8592 8650 8655
subst 8591 8592 8407 8644 8656
refl 8588
law 8658
subst 8590 8218 8407 8657 8659
* 1 8221
= 8222 8661
refl 8219
law 8663
subst 8662 193 216 7451 8664
subst 8404 8588 8408 8660 8665
subst 8404 8408 8216 8587 8666
refl 8220
law 8668
subst 8403 8219 8216 8667 8669
subst 8225 8385 8226 8402 8670
subst 8225 8226 8217 8384 8671
subst 8224 8220 8217 8672 8669
+ 51 216
+ 51 8405
* 8674 8675
+ 51 4945
+ 51 8409
* 8677 8678
= 8679 1
+ 1 8414
+ 51 8681
+ 8675 8682
+ 5 8416
+ 51 8684
+ 8678 8685
= 8686 1
+ 8405 8682
+ 51 8688
+ 8409 8685
+ 51 8690
= 8691 216
= 8690 1
+ 8200 8682
+ 1 8694
+ 339 8685
+ 5 8696
= 8697 8
= 8696 1
+ 8200 8681
+ 51 8700
+ 339 8684
+ 51 8702
= 8703 216
= 8702 1
spec 8438 8414 8439
subst 8705 8432 8214 8443 8706
refl 8701
law 8708
subst 8704 8700 8214 8707 8709
spec 8274 8681 8281
subst 8699 8701 8242 8710 8711
refl 8695
law 8713
subst 8698 8694 8242 8712 8714
spec 8445 8682 8446
subst 8693 8695 8243 8715 8716
subst 8693 8243 8216 8244 8717
refl 8689
law 8719
subst 8692 8688 8216 8718 8720
+ 8678 1
+ 51 8444
= 8722 8723
spec 6835 8405 6836
spec 8724 8682 8725
subst 8687 8689 8217 8721 8726
* 51 8675
* 216 8675
+ 8728 8729
* 51 8678
* 4945 8678
+ 8731 8732
= 8733 1
+ 8675 8729
+ 8678 8732
= 8736 8722
= 8732 1
+ 1 8210
+ 8675 8739
+ 5 8227
+ 8678 8741
= 8742 1
+ 8405 8739
+ 51 8744
+ 8409 8741
+ 51 8746
= 8747 216
= 8746 1
+ 8200 8739
+ 1 8750
+ 339 8741
+ 5 8752
= 8753 8
spec 8438 8210 8439
refl 8751
law 8756
subst 8754 8750 8414 8755 8757
spec 8445 8739 8446
subst 8749 8751 8681 8758 8759
refl 8745
law 8761
subst 8748 8744 8681 8760 8762
spec 8724 8739 8725
subst 8743 8745 8682 8763 8764
* 1 8675
+ 8728 8766
* 5 8678
+ 8731 8768
= 8769 1
+ 8675 8766
+ 8678 8768
= 8772 8722
= 8768 1
+ 52 8487
+ 4778 8489
= 8776 1
+ 1 8487
+ 5 8489
= 8779 8
refl 8778
law 8781
subst 8780 8487 8210 8496 8782
+ 1 8489
= 8776 8784
refl 8775
law 8786
subst 8785 52 1 4840 8787
subst 8777 8778 8739 8783 8788
spec 4847 8405 4848
subst 8774 8775 8739 8789 8790
refl 8771
law 8792
subst 8773 8766 8739 8791 8793
+ 1 8768
= 8769 8795
= 8731 1
+ 6960 8528
+ 6960 8530
= 8799 1
+ 51 8528
+ 51 8530
= 8802 216
refl 8801
law 8804
subst 8803 8528 8405 8557 8805
= 8799 8561
refl 8798
law 8808
subst 8807 6960 51 6975 8809
subst 8800 8801 8675 8806 8810
spec 6982 8405 6983
subst 8797 8798 8675 8811 8812
refl 8767
law 8814
subst 8796 8728 8675 8813 8815
subst 8770 8771 8740 8794 8816
spec 4948 8675 8584
subst 8738 8767 8740 8817 8818
subst 8738 8740 8682 8765 8819
refl 8735
law 8821
subst 8737 8729 8682 8820 8822
+ 1 8732
= 8733 8824
refl 8730
law 8826
subst 8825 8728 8675 8813 8827
subst 8734 8735 8683 8823 8828
* 8677 1
+ 55 4946
= 8830 8831
spec 4949 216 4950
spec 8832 8675 8833
subst 8680 8730 8683 8829 8834
subst 8680 8683 8217 8727 8835
* 193 1
s 8837
* 8674 8838
* 8677 8207
= 8840 8830
= 8207 1
+ 8405 51
+ 8409 51
= 8844 1
+ 51 8200
+ 1 8846
spec 6282 8200 6284
+ 8200 51
+ 1 8849
+ 339 51
+ 5 8851
= 8852 8
= 8272 8609
spec 15 8200 871
spec 8854 51 8855
refl 8850
law 8857
subst 8853 8849 8846 8856 8858
spec 8445 51 8446
subst 8845 8850 8847 8859 8860
subst 8845 8847 8675 8848 8861
s 8405
= 1 8844
+ 8405 0
s 8865
+ 8409 0
s 8867
= 8868 193
add0 8405
law 8870
refl 8866
law 8872
subst 8869 8865 8405 8871 8873
addS 8405 0
law 8875
subst 8845 8866 8863 8874 8876
refl 8843
law 8878
subst 8864 8843 8863 8877 8879
= 8207 193
= 8206 1
* 216 1
* 4945 5
= 8884 1
+ 55 8200
+ 5253 339
= 8887 8609
refl 8886
law 8889
subst 8888 55 1 5350 8890
spec 4948 1 8584
subst 8885 8886 8405 8891 8892
= 8206 64
refl 8837
law 8895
subst 8894 193 216 7451 8896
subst 8882 8883 8405 8893 8897
refl 8838
law 8899
subst 8881 8837 8405 8898 8900
subst 8842 8863 8843 8880 8901
subst 8842 8843 8675 8862 8902
refl 8839
law 8904
subst 8841 8838 8675 8903 8905
* 1 8207
= 8208 8907
s 193
= 8205 1
+ 216 51
+ 4945 51
= 8912 1
+ 51 7432
+ 51 7400
= 8915 216
refl 8914
law 8917
subst 8916 7432 216 7434 8918
spec 6834 51 7428
subst 8913 8914 8674 8919 8920
s 216
= 1 8912
+ 216 0
s 8924
+ 4945 0
s 8926
= 8927 193
add0 216
law 8929
refl 8925
law 8931
subst 8928 8924 216 8930 8932
addS 216 0
law 8934
subst 8913 8925 8922 8933 8935
refl 8911
law 8937
subst 8923 8911 8922 8936 8938
= 8205 193
refl 8909
law 8941
subst 8940 193 216 7451 8942
subst 8910 8922 8911 8939 8943
subst 8910 8911 8674 8921 8944
* 8909 8838
refl 8946
law 8947
subst 8908 8909 8674 8945 8948
subst 8209 8839 8676 8906 8949
subst 8209 8676 8217 8836 8950
subst 8209 8217 8220 8673 8951
subst 8203 193 5 8204 8952
mp 8196 8197 8953
intro 8954
mp 8193 871 8955
intro 8956
gen 8957
mp 196 8186 8958
intro 8959
dne 8960
intro 8961
gen 8962
mp 347 8184 8963
intro 8964
spec 198 1 871
= 0 1
imp 8967 89
imp 229 8968
spec 189 0 871
spec 8969 1 8970
mp 229 8971 871
subst 3542 1 0 871 3665
mp 8967 8972 8973
intro 8974
mp 192 8966 8975
intro 8976
gen 8977
mp 338 8965 8978
intro 8979
imp 316 89
all 8981
= 3343 17
imp 8983 89
all 8984
imp 8985 89
imp 8986 89
imp 616 8987
imp 8988 89
imp 8989 89
all 8990
imp 8991 89
* 193 5
spec 300 8993 871
spec 8992 17 8994
imp 624 89
all 8996
imp 8997 89
spec 8996 1 871
imp 3350 624
* 381 1
+ 9001 5
= 9002 512
imp 9003 89
all 9004
imp 9005 89
imp 9006 89
imp 2233 9007
imp 9008 89
imp 9009 2626
all 9010
= 309 519
imp 9012 89
all 9013
imp 9014 89
imp 9015 89
imp 307 9016
imp 9017 89
= 519 318
imp 9019 89
all 9020
imp 9021 89
imp 9022 89
imp 307 9023
imp 9024 89
imp 9018 9025
all 9026
all 9027
spec 329 112 871
spec 9028 17 9029
spec 9011 5 9030
spec 9000 1 9031
mp 316 9032 871
mp 325 8999 9033
intro 9034
mp 8998 871 9035
intro 9036
gen 9037
mp 8982 8995 9038
intro 9039
dne 9040
gen 9041
gen 9042
gen 9043
mp 336 8980 9044
intro 9045
mp 315 871 3473
intro 9047
dne 9048
mp 307 871 9049
mp 313 871 871
intro 9051
intro 9052
mp 315 871 9053
intro 9054
dne 9055
spec 464 1 871
= 364 1
= 1 3486
subst 9059 309 127 871 3497
subst 9058 309 318 3498 9060
mp 319 9057 9061
intro 9062
mp 466 871 9063
intro 9064
gen 9065
mp 312 9056 9066
intro 9067
dne 9068
mp 322 9050 9069
intro 9070
intro 9071
gen 9072
gen 9073
gen 9074
gen 9075
mp 330 9046 9076
intro 9077
= 289 168
imp 9079 89
all 9080
imp 9081 89
imp 9082 89
imp 287 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
imp 299 9088
all 9089
+ 8187 5
= 9091 0
imp 9092 89
all 9093
imp 9094 89
imp 9095 89
imp 720 9096
imp 9097 89
imp 9098 89
all 9099
imp 9100 89
ind 299
+ 58 0
= 9103 0
imp 9104 89
all 9105
imp 9106 89
imp 9107 89
imp 220 9108
imp 9109 89
spec 9099 0 871
mp 220 871 7365
* 193 0
+ 9113 0
= 9114 0
spec 9105 0 871
* 6 0
+ 9117 0
= 9118 1
mul0 193
law 9120
add0 9113
law 9122
subst 9119 9113 0 9121 9123
mp 9115 9116 9124
intro 9125
mp 9107 9112 9126
intro 9127
mp 9110 9111 9128
intro 9129
mp 9101 9102 9130
+ 571 5
= 9132 283
imp 9133 89
all 9134
imp 9135 89
imp 9136 89
imp 6451 9137
imp 9138 89
imp 9139 89
all 9140
imp 9141 89
mp 293 871 871
intro 9143
intro 9144
mp 295 871 9145
intro 9146
dne 9147
+ 3538 5
= 9149 561
imp 9150 89
all 9151
imp 9152 89
imp 9153 89
imp 6541 9154
imp 9155 89
imp 9156 89
all 9157
imp 9158 89
= 6 283
imp 9160 89
s 168
+ 9162 1
= 9163 561
imp 9164 89
all 9165
imp 9166 89
+ 571 168
= 9168 283
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
imp 9167 9173
imp 9174 89
spec 9157 6 871
imp 7399 89
+ 1002 1
= 9178 5
imp 9179 89
all 9180
imp 9181 89
imp 9177 9182
imp 2651 9183
spec 210 6 871
spec 9184 283 9185
mp 2594 9186 871
mp 9161 9187 871
mp 9167 871 9188
+ 288 6
= 9190 168
spec 9170 1 871
+ 568 168
= 9193 1
s 289
s 3520
= 9196 193
refl 9195
law 9198
subst 9197 289 17 871 9199
addS 288 5
law 9201
subst 9194 9195 168 9200 9202
mp 9191 9192 9203
intro 9204
mp 9172 9189 9205
intro 9206
mp 9175 9176 9207
intro 9208
mp 9159 871 9209
intro 9210
+ 571 0
= 9212 283
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
imp 4300 9217
imp 9218 89
spec 9157 0 871
spec 220 112 871
mp 4300 871 9221
* 283 193
+ 9223 0
= 9224 168
spec 9214 193 871
+ 3971 0
= 9227 1
+ 288 283
= 3811 1
+ 64 1
+ 64 168
= 9231 9232
= 1 561
= 1 168
refl 6
law 9236
subst 9235 6 283 871 9237
refl 283
law 9239
subst 9234 283 6 9238 9240
+ 58 6
refl 9242
law 9243
subst 9233 6 283 9241 9244
subst 9230 9190 168 9203 9245
mulS 283 1
law 9247
add0 9223
law 9249
subst 9228 9223 9229 9248 9250
subst 9228 9229 168 9246 9251
mp 9225 9226 9252
intro 9253
mp 9216 9222 9254
intro 9255
mp 9219 9220 9256
intro 9257
mp 9159 871 9258
intro 9259
mp 9161 9211 9260
intro 9261
dne 9262
mp 9159 871 9263
intro 9264
gen 9265
mp 292 9148 9266
intro 9267
dne 9268
intro 9269
mp 295 871 3700
intro 9271
dne 9272
mp 287 9270 9273
mp 9142 871 9274
intro 9275
gen 9276
mp 298 871 9277
intro 9278
dne 9279
intro 9280
gen 9281
mp 9090 9131 9282
gen 9283
mp 301 9078 9284
intro 9285
= 8 283
imp 9287 89
all 9288
imp 9289 89
imp 9290 268
imp 229 9291
all 9292
imp 9293 272
imp 9294 89
imp 9295 89
imp 229 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
imp 280 9301
all 9302
imp 1072 89
all 9304
imp 9305 89
imp 9306 268
imp 229 9307
all 9308
imp 9309 200
imp 9310 89
imp 9311 89
imp 229 9312
imp 9313 89
imp 9314 89
all 9315
imp 9316 89
ind 280
= 59 168
imp 9319 89
all 9320
imp 9321 89
imp 9306 9322
imp 229 9323
all 9324
imp 102 89
imp 9325 9326
imp 9327 89
imp 9328 89
imp 220 9329
imp 9330 89
spec 9315 193 871
= 216 0
imp 9333 89
all 9334
imp 9335 89
spec 181 0 871
imp 108 229
imp 225 9338
all 9339
spec 125 51 871
spec 9340 1 9341
spec 9339 0 9342
mp 229 9343 871
mp 9306 9344 871
mp 9336 9337 9345
intro 9346
dne 9347
intro 9348
intro 9349
gen 9350
mp 9325 871 9351
mp 102 9352 3325
intro 9353
mp 9328 9112 9354
intro 9355
mp 9331 9332 9356
intro 9357
mp 9317 9318 9358
= 8 561
imp 9360 89
all 9361
imp 9362 89
imp 9363 268
imp 229 9364
all 9365
imp 635 89
imp 9366 9367
imp 9368 89
imp 9369 89
imp 229 9370
imp 9371 89
imp 9372 89
all 9373
imp 9374 89
* 5 168
= 216 9376
imp 9377 89
all 9378
imp 9379 89
* 17 283
= 59 9381
imp 9382 89
all 9383
imp 9384 89
imp 9290 9385
imp 229 9386
all 9387
= 113 9376
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
imp 9388 9393
imp 9394 89
imp 9395 89
imp 9380 9396
imp 9397 89
spec 9373 8651 871
= 216 168
imp 9400 89
all 9401
imp 9402 89
spec 236 1 871
spec 235 6 9404
mp 229 9405 871
spec 220 5 871
mp 9403 9406 9407
mp 9380 871 9408
imp 9235 89
= 70 112
imp 9411 89
all 9412
imp 9413 89
= 70 148
imp 9415 89
all 9416
imp 9417 89
imp 9414 9418
spec 249 1 871
spec 248 5 9420
spec 9419 168 9421
imp 363 416
imp 229 9423
spec 9424 1 871
mp 229 9425 871
spec 251 17 1982
spec 209 168 4077
mp 9290 9428 871
mp 9410 9429 871
mp 287 9427 9430
mp 264 9426 9431
mp 268 9422 9432
mp 9385 871 9433
intro 9434
= 64 9376
spec 9383 5 871
= 6788 9381
subst 3542 1 168 871 3665
* 1 283
= 288 9440
spec 66 168 871
spec 9441 5 9442
subst 9438 168 1 9439 9443
mp 9436 9437 9444
intro 9445
mp 9385 871 9446
intro 9447
mp 9410 9435 9448
intro 9449
dne 9450
intro 9451
intro 9452
gen 9453
mp 9388 871 9454
= 8 9376
imp 9456 89
all 9457
imp 9458 89
spec 2379 1 2380
spec 4244 8651 9460
mp 121 9461 871
spec 259 1 871
spec 258 6 9463
mp 9403 9464 9407
mp 9459 9462 9465
mp 9392 9455 9466
intro 9467
mp 9395 9409 9468
intro 9469
mp 9398 9399 9470
intro 9471
intro 9472
mp 121 871 871
intro 9474
intro 9475
mp 273 871 9476
intro 9477
dne 9478
mp 121 9473 9479
intro 9480
mp 271 871 871
intro 9482
intro 9483
mp 273 871 9484
intro 9485
dne 9486
mp 271 9481 9487
intro 9488
mp 274 871 871
intro 9490
intro 9491
mp 276 871 9492
intro 9493
dne 9494
mp 274 9489 9495
intro 9496
mp 276 871 2551
intro 9498
dne 9499
mp 229 9497 9500
intro 9501
mp 277 9502 871
mp 9375 871 9503
intro 9504
gen 9505
mp 279 871 9506
intro 9507
dne 9508
intro 9509
gen 9510
mp 9303 9359 9511
gen 9512
mp 282 9286 9513
intro 9514
+ 4781 1
= 9516 69
imp 9517 89
all 9518
imp 9519 89
= 25 4781
imp 9521 89
all 9522
imp 9523 89
= 113 5634
imp 9525 89
all 9526
imp 9527 89
+ 5634 1
= 9529 5
imp 9530 89
all 9531
imp 9532 89
imp 9533 121
imp 9528 9534
spec 4245 4778 4246
spec 9535 59 9536
= 5 4778
spec 4084 4778 4085
= 1 4781
refl 4778
law 9541
subst 9540 4778 5 4804 9542
mp 9538 9539 9543
mp 9524 9537 9544
= 9529 148
imp 9546 89
all 9547
imp 9548 89
imp 229 9549
imp 882 9550
= 147 5645
imp 9552 89
all 9553
imp 9554 89
imp 108 9555
imp 886 9556
all 9557
= 920 112
imp 9559 89
all 9560
imp 9561 89
* 364 17
+ 9563 1
= 9564 148
imp 9565 89
all 9566
imp 9567 89
imp 108 9568
imp 9562 9569
all 9570
all 9571
spec 157 5 871
spec 9572 5 9573
spec 9558 51 9574
spec 9551 1 9575
mp 2586 9576 2588
mp 229 9577 871
mp 9520 9545 9578
intro 9579
gen 9580
gen 9581
mp 260 9515 9582
intro 9583
+ 7402 1
= 9585 7400
imp 9586 89
all 9587
imp 9588 89
= 5512 18
imp 9590 89
all 9591
imp 9592 89
imp 9593 4242
all 9594
spec 166 5 871
spec 9595 1 9596
spec 164 51 9597
= 169 7400
imp 9599 89
all 9600
imp 9601 89
= 9585 168
imp 9603 89
all 9604
imp 9605 89
+ 5797 1
= 9607 283
imp 9608 89
all 9609
imp 9610 89
= 9607 5
imp 9612 89
all 9613
imp 9614 89
imp 2651 9615
imp 9611 9616
+ 4958 1
= 9618 17
imp 9619 89
all 9620
imp 9621 89
= 9618 5
imp 9623 89
all 9624
imp 9625 89
imp 108 9626
imp 9622 9627
all 9628
spec 125 7400 871
spec 9629 6 9630
spec 9617 7432 9631
= 7400 6
imp 7404 9615
spec 110 7400 871
spec 9634 6 9635
subst 9235 6 4945 7421 9237
subst 7404 4945 6 9637 7401
mp 9633 9636 9638
mp 9606 9632 9639
= 7 7400
imp 9641 89
all 9642
imp 9643 89
= 665 168
imp 9645 89
all 9646
imp 9647 89
imp 186 2651
imp 9648 9649
spec 2664 193 2665
spec 9650 7432 9651
mp 173 9652 871
= 193 7432
imp 7431 186
spec 110 193 871
spec 9655 7432 9656
subst 7435 7432 216 7434 7449
subst 7431 216 7432 9658 7451
mp 9654 9657 9659
mp 9644 9653 9660
mp 9602 9640 9661
mp 9589 9598 9662
intro 9663
gen 9664
gen 9665
mp 253 9584 9666
intro 9667
= 5291 348
imp 9669 89
all 9670
imp 9671 89
* 112 64
= 9673 69
spec 9670 64 871
* 127 5444
= 9676 1
* 238 5
* 5645 17
= 9679 6788
refl 9678
law 9681
subst 9680 238 17 871 9682
= 1 9679
spec 6154 1 6155
spec 5680 5 9685
subst 9684 9678 9673 9686 9682
subst 9677 9678 69 9683 9687
mp 9674 9675 9688
intro 9689
mp 9672 871 9690
intro 9691
gen 9692
mp 241 871 9693
intro 9694
dne 9695
intro 9696
gen 9697
gen 9698
gen 9699
mp 250 9668 9700
intro 9701
+ 6960 1
= 9703 69
imp 9704 89
all 9705
imp 9706 89
= 216 6960
imp 9708 89
all 9709
imp 9710 89
= 9703 5
imp 9712 89
all 9713
imp 9714 89
imp 9715 229
imp 9711 9716
spec 9340 6960 9341
spec 9717 59 9718
= 51 6960
= 51 1
imp 9721 229
spec 110 51 871
spec 9722 6960 9723
= 1 6960
refl 6960
law 9726
subst 9725 6960 51 6975 9727
mp 9720 9724 9728
mp 9711 9719 9729
= 9703 148
imp 9731 89
all 9732
imp 9733 89
imp 229 9734
imp 493 9735
= 4312 5645
imp 9737 89
all 9738
imp 9739 89
imp 108 9740
imp 359 9741
all 9742
spec 4327 5 4328
spec 9743 51 9744
spec 9736 1 9745
mp 225 9746 871
mp 229 9747 871
mp 9707 9730 9748
intro 9749
intro 9750
gen 9751
gen 9752
mp 237 9702 9753
intro 9754
imp 97 220
spec 175 0 871
spec 9756 1 9757
mp 97 9758 6433
gen 9759
mp 221 9755 9760
intro 9761
spec 2664 1 2665
spec 6427 5 9763
spec 3051 1 3052
mp 108 9765 871
mp 187 9766 871
mp 186 9764 9767
mp 204 9768 871
mp 2642 2643 9769
intro 9770
dne 9771
intro 9772
intro 9773
gen 9774
gen 9775
mp 215 9762 9776
intro 9777
mp 192 8966 871
= 562 112
imp 9780 89
all 9781
imp 9782 89
spec 9781 1 871
+ 561 5
= 9785 1
= 1 133
refl 135
law 9788
subst 9787 135 17 871 9789
subst 4595 17 135 9790 4602
= 9785 128
+ 51 2386
+ 112 193
+ 127 6
= 1 9795
= 9795 1
+ 112 216
+ 127 4945
= 9799 1
+ 51 113
+ 51 2171
= 9802 216
spec 5183 1 5184
refl 9801
law 9805
subst 9803 113 2386 9804 9806
+ 127 216
+ 51 128
= 9808 9809
spec 5195 51 5196
spec 9810 1 9811
subst 9800 9801 9793 9807 9812
= 9795 128
refl 9794
law 9815
subst 9814 193 216 7451 9816
subst 9797 9798 9793 9813 9817
subst 9796 9794 9793 9818 9816
+ 5589 1
+ 4927 5
= 9821 1
+ 4927 1
= 9823 9809
spec 6835 112 6836
spec 9824 1 9825
subst 9822 9801 9793 9807 9826
= 9785 13
refl 665
law 9829
subst 9828 283 5589 5815 9830
subst 9786 9820 9793 9827 9831
subst 9786 9793 9794 9819 9832
subst 9792 193 5 8204 9833
subst 9786 135 17 9791 9834
mp 6422 9784 9835
intro 9836
mp 9783 871 9837
intro 9838
gen 9839
mp 196 9779 9840
intro 9841
dne 9842
mp 6425 871 9843
intro 9844
= 112 1
= 112 113
= 1 5801
refl 7407
law 9849
subst 9848 7407 17 7821 9850
subst 9847 0 1 8973 9851
subst 9846 25 5 871 9852
mp 37 871 9853
intro 9854
dne 9855
mp 6425 871 9856
intro 9857
mp 192 9845 9858
intro 9859
dne 9860
mp 6425 871 9861
intro 9862
gen 9863
mp 107 871 9864
intro 9865
dne 9866
intro 9867
intro 9868
gen 9869
gen 9870
mp 211 9778 9871
intro 9872
imp 186 89
imp 1033 89
all 9875
imp 9876 89
imp 9874 9877
all 9878
imp 206 9879
all 9880
imp 97 89
imp 9882 9306
all 9883
ind 206
mp 97 871 6433
intro 9886
dne 9887
intro 9888
gen 9889
mp 9884 9885 9890
= 25 283
imp 9892 89
all 9893
imp 9894 89
spec 174 17 1987
imp 9367 363
spec 9897 1 871
= 562 6
imp 9899 89
all 9900
imp 9901 89
imp 635 9902
spec 175 17 871
spec 9903 1 9904
mp 121 9905 871
subst 2661 193 5 8204 9906
mp 6425 871 9907
intro 9908
mp 272 9898 9909
mp 264 9896 9910
subst 9363 193 5 8204 9911
mp 9895 871 9912
intro 9913
gen 9914
mp 196 9779 9915
intro 9916
dne 9917
mp 9877 871 9918
intro 9919
spec 97 6 871
subst 9290 0 1 8973 9921
mp 9877 871 9922
intro 9923
mp 192 9920 9924
intro 9925
dne 9926
intro 9927
gen 9928
intro 9929
gen 9930
mp 9881 9891 9931
mp 207 9873 9932
intro 9933
= 193 0
imp 9935 89
= 6 193
imp 9937 89
all 9938
imp 9939 89
imp 9936 9940
imp 198 9941
all 9942
= 0 0
imp 9944 89
= 0 193
imp 9946 89
all 9947
imp 9948 89
imp 9945 9949
ind 198
refl 0
law 9952
mp 9944 871 9953
intro 9954
dne 9955
intro 9956
mp 9950 9951 9957
= 193 193
spec 9938 1 871
refl 193
law 9961
mp 9959 9960 9962
intro 9963
intro 9964
intro 9965
gen 9966
mp 9943 9958 9967
mp 199 9934 9968
intro 9969
mp 186 9764 871
spec 110 1 871
spec 109 5 9972
subst 3082 5 1 871 3084
mp 3542 9973 9974
mp 204 9971 9975
mp 2642 2643 9976
intro 9977
intro 9978
gen 9979
gen 9980
mp 190 9970 9981
intro 9982
nz 1
law 9984
+ 5 193
= 9986 7405
+ 1 6
= 9988 7437
= 6 0
imp 9989 9990
+ 1 168
= 9992 13
= 168 5
imp 9993 9994
all 9995
spec 46 193 871
spec 9996 0 9997
spec 9991 5 9998
+ 17 6
= 10000 1
= 1 7407
refl 7405
law 10003
subst 10002 7405 5 7411 10004
subst 7383 5 7405 10005 871
+ 17 4945
= 10007 1
+ 17 216
= 10009 7393
spec 5036 51 5037
spec 10010 1 10011
subst 10008 6281 7380 7391 10012
= 10000 25
refl 9986
law 10015
subst 10014 193 216 7451 10016
subst 10001 6280 7380 10013 10017
subst 10001 7380 7 7426 10018
subst 10001 7 7405 10006 10019
mp 9987 9999 10020
mp 9935 9985 10021
mp 89 871 10022
intro 10023
gen 10024
mp 179 871 10025
intro 10026
dne 10027
intro 10028
gen 10029
mp 182 9983 10030
intro 10031
spec 9646 1 871
+ 283 5
= 10034 193
= 1 135
refl 25
law 10037
subst 10036 25 5 871 10038
subst 3082 5 25 10039 3084
= 10034 1
+ 51 42
s 25
s 135
= 1 10044
= 10044 1
+ 42 51
+ 5 112
+ 10048 51
= 10049 1
+ 1 7384
spec 6282 17 6284
+ 1 7402
+ 5 5797
= 10054 8
refl 10053
law 10056
subst 10055 7402 7384 7816 10057
+ 10048 1
= 10059 5034
spec 22 17 4727
spec 10060 51 10061
subst 10050 10053 10051 10058 10062
subst 10050 10051 10042 10052 10063
s 42
= 1 10049
+ 42 0
s 10067
+ 10048 0
s 10069
= 10070 193
add0 42
law 10072
refl 10068
law 10074
subst 10071 10067 42 10073 10075
addS 42 0
law 10077
subst 10050 10068 10065 10076 10078
refl 10047
law 10080
subst 10066 10047 10065 10079 10081
= 10044 193
spec 2387 1 2388
refl 10043
law 10085
subst 10083 25 42 10084 10086
subst 10046 10065 10047 10082 10087
subst 10046 10047 10042 10064 10088
subst 10045 10043 10042 10089 10086
+ 5589 5
= 10091 1
+ 51 135
= 10093 216
refl 7393
law 10095
subst 10094 25 42 10084 10096
= 9820 9801
spec 6835 17 6836
spec 10098 1 10099
subst 10092 7393 10042 10097 10100
= 10034 13
refl 169
law 10103
subst 10102 168 7384 7831 10104
subst 10041 7392 10042 10101 10105
subst 10041 10042 10043 10090 10106
subst 10035 25 5 10040 10107
mp 170 10033 10108
intro 10109
mp 9648 871 10110
intro 10111
gen 10112
mp 107 871 10113
intro 10114
dne 10115
intro 10116
gen 10117
gen 10118
mp 176 10032 10119
intro 10120
spec 130 1 871
+ 113 5
= 10123 18
= 5512 113
= 2171 112
imp 10125 10126
= 2001 8
= 2000 5
imp 10128 10129
all 10130
spec 40 113 871
spec 10131 17 10132
spec 10127 5 10133
+ 2171 17
= 10135 1
+ 1 10048
+ 133 5
= 1 10138
= 10138 1
+ 17 127
+ 10141 5
= 10142 1
+ 5 2386
spec 32 112 5052
+ 17 2171
= 10146 25
refl 5034
law 10148
subst 10147 113 2386 9804 10149
+ 10141 1
+ 17 128
= 10151 10152
spec 4684 112 4685
spec 10153 1 10154
subst 10143 5034 10144 10150 10155
subst 10143 10144 10137 10145 10156
= 10138 13
spec 5183 5 5184
refl 159
law 10160
subst 10158 135 10048 10159 10161
subst 10140 10059 10137 10157 10162
subst 10139 159 10137 10163 10161
+ 2386 5
+ 5 127
+ 10166 17
= 10167 1
+ 1 135
+ 5 133
= 10170 8
refl 10169
law 10172
subst 10171 135 10048 10159 10173
+ 10166 1
= 10175 5204
spec 22 112 4727
spec 10176 5 10177
subst 10168 10169 10137 10174 10178
= 10135 42
refl 10123
law 10181
subst 10180 113 2386 9804 10182
subst 10136 10165 10137 10179 10183
subst 10136 10137 159 10164 10184
subst 10136 159 18 871 10185
mp 10124 10134 10186
mp 114 10122 10187
intro 10188
mp 132 871 10189
intro 10190
gen 10191
mp 162 871 10192
intro 10193
dne 10194
intro 10195
gen 10196
gen 10197
gen 10198
mp 167 10121 10199
intro 10200
* 364 112
+ 10202 1
= 10203 146
imp 10204 89
all 10205
imp 10206 89
* 512 127
+ 10208 1
= 10209 10202
imp 10210 89
all 10211
imp 10212 89
+ 5420 5291
+ 10202 10214
= 10215 146
spec 10211 10214 871
+ 5445 64
+ 10208 10218
= 10219 5938
= 1 4564
refl 475
law 10222
subst 10221 475 127 871 10223
subst 3488 127 475 10224 3490
* 4564 5
+ 5445 10226
+ 10208 10227
* 4564 1
= 10228 10229
= 1 2171
refl 113
law 10232
subst 10231 113 17 871 10233
subst 4595 17 113 10234 4602
= 10228 1
+ 5420 5560
+ 4608 10237
+ 64 10238
* 475 113
* 4564 2171
= 1 10241
= 10241 1
+ 5 364
* 10244 2386
+ 17 512
* 10246 10166
= 10247 1
+ 64 5420
+ 4608 5560
+ 10249 10250
+ 5444 5445
* 127 512
+ 4627 10253
+ 10252 10254
= 10255 1
+ 5420 10250
+ 64 10257
+ 5445 10254
+ 5444 10259
= 10260 5463
+ 5445 4654
+ 4627 6820
= 10262 10263
spec 7875 4608 7876
spec 10264 5560 10265
refl 10258
law 10267
subst 10261 10257 10238 10266 10268
+ 10252 1
+ 5444 6820
= 10270 10271
spec 5580 5420 5581
spec 10272 10250 10273
subst 10256 10258 10239 10269 10274
* 5 2386
* 364 2386
+ 10276 10277
* 17 10166
* 512 10166
+ 10279 10280
= 10281 1
+ 10249 10277
+ 10252 10280
= 10284 10270
= 10280 1
+ 4942 10202
+ 5264 10208
= 10288 1
+ 4608 10202
+ 4627 10208
= 10291 4654
spec 5271 112 5272
refl 10290
law 10294
subst 10292 10202 5560 10293 10295
+ 1 10208
= 10288 10297
refl 10287
law 10299
subst 10298 4942 4608 5273 10300
subst 10289 10290 10250 10296 10301
* 512 8
+ 5264 5270
= 10303 10304
* 519 8
* 519 5
+ 10307 8019
= 10306 10308
all 10309
spec 74 364 871
spec 10310 1 10311
spec 10305 112 10312
subst 10286 10287 10250 10302 10313
refl 10283
law 10315
subst 10285 10277 10250 10314 10316
+ 1 10280
= 10281 10318
= 10279 1
+ 59 5420
+ 69 5445
= 10322 7695
refl 10321
law 10324
subst 10323 59 64 6880 10325
spec 4795 1 4796
spec 72 112 10327
subst 10320 10321 10249 10326 10328
refl 10278
law 10330
subst 10319 10276 10249 10329 10331
subst 10282 10283 10251 10317 10332
* 10246 1
+ 70 5270
= 10334 10335
* 135 1
+ 238 59
= 10337 10338
all 10339
spec 80 5 871
spec 10340 364 10341
spec 10336 2386 10342
subst 10248 10278 10251 10333 10343
subst 10248 10251 10239 10275 10344
* 10244 113
* 10246 2171
= 10347 10334
refl 10346
law 10349
subst 10348 113 2386 9804 10350
* 1 2171
= 10241 10352
spec 4889 5 4890
refl 10240
law 10355
subst 10353 475 10244 10354 10356
subst 10243 10346 10245 10351 10357
subst 10243 10245 10239 10345 10358
subst 10242 10240 10239 10359 10356
+ 4608 5420
+ 64 10361
+ 5560 10362
+ 4627 5445
+ 5444 10364
+ 10253 10365
= 10366 1
+ 5560 10361
+ 64 10368
+ 10253 10364
+ 5444 10370
= 10371 5463
= 10370 1
+ 5560 5420
+ 4608 10374
+ 10253 5445
+ 4627 10376
= 10377 4654
+ 10253 1
+ 1 10253
= 10379 10380
spec 15 5560 871
spec 10381 5420 10382
refl 10375
law 10384
subst 10378 10374 10237 10383 10385
+ 10253 4654
+ 4627 10379
= 10387 10388
* 364 519
+ 10390 8
+ 10390 1
+ 5 10392
= 10391 10393
all 10394
spec 34 5560 871
spec 10395 4608 10396
spec 10389 5420 10397
subst 10373 10375 10238 10386 10398
refl 10369
law 10400
subst 10372 10368 10238 10399 10401
+ 10253 5463
+ 5444 10379
= 10403 10404
spec 10395 64 10396
spec 10405 10361 10406
subst 10367 10369 10239 10402 10407
* 475 1
+ 5420 10409
+ 5560 10410
+ 10253 10227
= 10412 10379
= 10227 1
+ 64 4608
+ 5420 10415
+ 5444 4627
+ 5445 10417
= 10418 1
+ 5420 4608
+ 64 10420
+ 5445 4627
+ 5444 10422
= 10423 5463
spec 7696 4608 7697
refl 10421
law 10426
subst 10424 10420 10361 10425 10427
+ 5445 5463
= 10429 10271
spec 7875 64 7876
spec 10430 4608 10431
subst 10419 10421 10362 10428 10432
= 10227 6820
= 10226 1
* 10244 1
* 10246 5
= 10437 1
+ 59 4942
+ 69 5264
= 10440 1
+ 64 4942
+ 5444 5264
= 10443 5463
refl 10442
law 10445
subst 10444 4942 4608 5273 10446
= 10440 5277
refl 10439
law 10449
subst 10448 59 64 6880 10450
subst 10441 10442 10415 10447 10451
spec 10336 1 10342
subst 10438 10439 10415 10452 10453
= 10226 64
refl 10409
law 10456
subst 10455 475 10244 10354 10457
subst 10435 10436 10415 10454 10458
refl 10410
law 10460
subst 10434 10409 10415 10459 10461
subst 10414 10416 10362 10433 10462
refl 10411
law 10464
subst 10413 10410 10362 10463 10465
+ 1 10227
= 10228 10467
+ 10202 10410
refl 10469
law 10470
subst 10468 10202 5560 10293 10471
subst 10236 10411 10363 10466 10472
subst 10236 10363 10239 10408 10473
subst 10236 10239 10240 10360 10474
subst 10230 113 17 10235 10475
subst 10220 475 127 10225 10476
mp 10216 10217 10477
intro 10478
mp 10213 871 10479
intro 10480
gen 10481
mp 116 871 10482
intro 10483
dne 10484
mp 10207 871 10485
intro 10486
gen 10487
mp 131 871 10488
intro 10489
dne 10490
intro 10491
intro 10492
gen 10493
gen 10494
gen 10495
gen 10496
mp 158 10201 10497
intro 10498
+ 364 112
+ 10500 1
= 10501 133
imp 10502 89
all 10503
imp 10504 89
+ 512 127
+ 10506 1
= 10507 10500
imp 10508 89
all 10509
imp 10510 89
+ 10500 8
= 10512 133
spec 10509 8 871
+ 10506 18
= 10515 2386
+ 4564 1
= 10515 10517
= 10515 1
+ 112 364
+ 5 10520
+ 1 10521
+ 475 113
+ 4564 2171
= 1 10524
= 10524 1
+ 10244 2386
+ 10246 10166
= 10528 1
+ 1 10520
+ 5 10530
spec 32 10520 5052
+ 364 2386
+ 5 10533
+ 512 10166
+ 17 10535
= 10536 25
= 10535 1
+ 1 10500
+ 5 10506
= 10540 8
spec 4889 112 4890
refl 10539
law 10543
subst 10541 10500 10520 10542 10544
+ 512 8
+ 5 1434
= 10546 10547
+ 519 8
+ 5 1474
= 10549 10550
all 10551
spec 34 364 871
spec 10552 1 10553
spec 10548 112 10554
subst 10538 10539 10530 10545 10555
refl 10534
law 10557
subst 10537 10533 10530 10556 10558
+ 10246 1
+ 17 1434
= 10560 10561
spec 4684 364 4685
spec 10562 2386 10563
subst 10529 10534 10531 10559 10564
subst 10529 10531 10522 10532 10565
+ 10244 113
+ 10246 2171
= 10568 10560
refl 10567
law 10570
subst 10569 113 2386 9804 10571
+ 1 2171
= 10524 10573
refl 10523
law 10575
subst 10574 475 10244 10354 10576
subst 10526 10567 10527 10572 10577
subst 10526 10527 10522 10566 10578
subst 10525 10523 10522 10579 10576
+ 10520 13
+ 127 512
+ 10582 4736
= 10583 1
+ 1 10244
+ 112 10585
+ 5 10246
+ 127 10587
= 10588 1
+ 112 10244
+ 1 10590
+ 127 10246
+ 5 10592
= 10593 8
+ 127 25
= 10595 10152
spec 5195 5 5196
spec 10596 364 10597
refl 10591
law 10599
subst 10594 10590 10521 10598 10600
spec 5205 10244 5206
subst 10589 10591 10522 10601 10602
+ 364 13
+ 112 10604
+ 512 4736
+ 127 10606
= 10607 128
= 10606 1
+ 1 475
+ 5 4564
= 10611 8
refl 10610
law 10613
subst 10612 475 10244 10354 10614
spec 10548 5 10554
subst 10609 10610 10585 10615 10616
refl 10605
law 10618
subst 10608 10604 10585 10617 10619
+ 10582 1
+ 127 1434
= 10621 10622
+ 475 1
= 10624 5192
all 10625
spec 23 112 871
spec 10626 364 10627
spec 10623 13 10628
subst 10584 10605 10586 10620 10629
subst 10584 10586 10522 10603 10630
+ 10520 8
+ 10582 18
= 10633 10621
refl 10632
law 10635
subst 10634 8 13 4994 10636
+ 1 18
= 10515 10638
refl 10512
law 10640
subst 10639 10500 10520 10542 10641
subst 10519 10632 10581 10637 10642
subst 10519 10581 10522 10631 10643
subst 10519 10522 10523 10580 10644
subst 10518 113 17 10235 10645
subst 10516 475 127 10225 10646
mp 10513 10514 10647
intro 10648
mp 10511 871 10649
intro 10650
gen 10651
mp 116 871 10652
intro 10653
dne 10654
mp 10505 871 10655
intro 10656
gen 10657
mp 131 871 10658
intro 10659
dne 10660
intro 10661
intro 10662
gen 10663
gen 10664
gen 10665
gen 10666
mp 145 10499 10667
intro 10668
= 5203 17
spec 9560 8 871
+ 364 18
= 10672 1
= 10672 13
= 1 2000
subst 10675 2171 112 871 2177
refl 112
law 10677
subst 6619 112 2171 10676 10678
+ 1 10166
+ 2000 5
= 1 10681
= 10681 1
+ 2383 5
= 10684 1
+ 5 3522
spec 32 127 5052
+ 17 475
= 10688 25
spec 4959 1 4960
refl 5204
law 10691
subst 10689 128 3522 10690 10692
+ 2383 1
+ 17 920
= 10694 10695
spec 4684 127 4685
spec 10696 1 10697
subst 10685 5204 10686 10693 10698
subst 10685 10686 10680 10687 10699
= 10681 13
spec 4959 5 4960
refl 5512
law 10703
subst 10701 2171 10166 10702 10704
subst 10683 10175 10680 10700 10705
subst 10682 5512 10680 10706 10704
+ 127 13
+ 364 4736
= 10709 1
+ 5 2000
= 10711 8
refl 10573
law 10713
subst 10712 2171 10166 10702 10714
all 10548
spec 34 127 871
spec 10716 1 10717
spec 5194 5 10718
subst 10710 10573 10680 10715 10719
= 10672 920
refl 5203
law 10722
subst 10721 8 13 4994 10723
subst 10673 10708 10680 10720 10724
subst 10673 10680 5512 10707 10725
subst 10674 2171 112 10679 10726
subst 10673 113 17 10235 10727
mp 10670 10671 10728
intro 10729
mp 9562 871 10730
intro 10731
gen 10732
mp 116 871 10733
intro 10734
dne 10735
mp 4242 871 10736
intro 10737
gen 10738
mp 116 871 10739
intro 10740
dne 10741
intro 10742
intro 10743
gen 10744
gen 10745
gen 10746
mp 126 10669 10747
intro 10748
= 7405 1
spec 106 0 871
= 7407 1
subst 10752 5 1 871 7411
mp 10750 10751 10753
intro 10754
intro 10755
gen 10756
gen 10757
mp 111 10749 10758
intro 10759
= 7432 193
spec 100 51 871
= 1 6
subst 10763 193 216 7451 9962
subst 7436 216 193 10764 7434
mp 10761 10762 10765
intro 10766
gen 10767
mp 103 10760 10768
intro 10769
spec 95 1 871
spec 3 1 871
mp 3 10771 10772
intro 10773
gen 10774
mp 98 10770 10775
intro 10776
= 7437 1
spec 90 0 871
mp 10778 10779 7441
intro 10780
gen 10781
mp 93 10777 10782
intro 10783
* 69 193
* 5 193
* 17 10786
= 10785 10787
imp 84 10788
all 10789
* 59 0
* 1 0
* 5 10792
= 10791 10793
ind 84
* 69 0
= 10796 1
* 5 0
* 17 0
= 10799 70
= 1 10798
mul0 1
law 10802
refl 10792
law 10804
subst 10801 10792 0 10803 10805
refl 10798
law 10807
subst 10800 0 10792 10806 10808
= 1 10799
mul0 5
law 10811
subst 10810 10798 0 10812 10808
subst 8967 10798 10793 10809 10813
mul0 59
law 10815
subst 10797 0 10793 10814 10816
mp 10794 10795 10817
* 348 6
= 10819 1
+ 82 69
* 348 5
+ 10822 348
= 10823 1
+ 83 69
+ 8126 348
= 10826 1
+ 59 5
* 17 10828
+ 69 17
* 112 10830
= 10831 238
* 17 6
= 1 10833
mulS 5 1
law 10835
refl 10786
law 10837
subst 10834 10786 10828 10836 10838
refl 10829
law 10840
subst 10832 10828 10786 10839 10841
= 1 10831
+ 69 1
* 112 10844
+ 8126 238
= 10845 10846
spec 5648 59 5649
spec 10847 5 10848
subst 10843 10829 10825 10849 10841
subst 10827 10829 10787 10842 10850
= 10823 7185
refl 10821
law 10853
subst 10852 82 83 871 10854
subst 10824 10825 10787 10851 10855
mulS 69 1
law 10857
subst 10820 10821 10787 10856 10858
intro 10859
gen 10860
mp 10790 10818 10861
gen 10862
gen 10863
mp 87 10784 10864
intro 10865
* 843 5
= 10867 1
* 1 18
* 5 843
= 10870 1
+ 6788 64
+ 5420 5444
= 10873 1
+ 70 64
+ 148 5444
+ 148 1
= 10876 10877
spec 66 1 871
spec 65 5 10879
refl 10875
law 10881
subst 10878 64 59 10880 10882
+ 1 5444
= 10873 10884
spec 65 17 10879
refl 10872
law 10887
subst 10885 6788 70 10886 10888
subst 10874 10875 77 10883 10889
* 5 113
+ 5420 59
= 10891 10892
spec 73 17 4832
spec 10893 5 10894
subst 10871 10872 77 10890 10895
* 843 1
* 1 843
= 10897 10898
spec 66 18 871
spec 10899 1 10900
subst 10868 10869 77 10896 10901
gen 10902
gen 10903
gen 10904
mp 81 10866 10905
intro 10906
* 17 9986
* 17 193
+ 69 10909
= 10908 10910
imp 72 10911
all 10912
* 5 7437
+ 59 10798
= 10914 10915
ind 72
* 17 7405
= 10918 1
= 69 1
+ 59 0
+ 69 0
= 10922 10844
refl 10921
law 10924
subst 10923 0 10798 10813 10925
= 1 10922
add0 59
law 10928
subst 10927 10921 59 10929 10925
subst 10920 10921 10915 10926 10930
= 10918 70
refl 10914
law 10933
subst 10932 7437 1 7441 10934
subst 10919 59 10915 10931 10935
mp 10916 10917 10936
* 112 10000
= 10938 1
* 17 9
* 112 1416
= 10941 1
+ 68 17
* 112 18
+ 10944 112
= 10945 1
+ 71 17
+ 348 148
+ 10948 112
= 10949 1
+ 70 17
+ 69 10951
+ 148 112
+ 348 10953
+ 348 1
= 10954 10955
* 112 6
= 1 10957
mulS 17 1
law 10959
refl 10909
law 10961
subst 10958 10909 10951 10960 10962
refl 10952
law 10964
subst 10956 10951 10909 10963 10965
+ 10948 1
+ 348 10877
= 10967 10968
+ 5415 5
+ 10970 1
+ 5415 8
= 10971 10972
all 10973
spec 23 69 871
spec 10974 70 10975
spec 10969 17 10976
subst 10950 10952 10910 10966 10977
= 10945 2386
refl 10943
law 10980
subst 10979 68 71 871 10981
subst 10946 10947 10910 10978 10982
mulS 17 8
law 10984
subst 10942 10943 10910 10983 10985
= 10938 238
addS 5 1
law 10988
refl 10908
law 10990
subst 10987 9986 9 10989 10991
subst 10939 10940 10910 10986 10992
intro 10993
gen 10994
mp 10913 10937 10995
gen 10996
gen 10997
mp 75 10907 10998
intro 10999
= 10786 8993
imp 65 11001
all 11002
= 10792 48
ind 65
= 10798 1
* 0 5
= 1 11007
spec 49 1 871
refl 48
law 11010
subst 11008 48 0 11009 11011
subst 11006 0 48 11012 10803
mp 11004 11005 11013
= 10833 1
= 10830 1
+ 64 5
* 6 17
= 1 11018
spec 62 1 871
spec 61 5 11020
refl 8993
law 11022
subst 11019 8993 11017 11021 11023
= 10830 42
refl 10828
law 11026
subst 11025 59 64 871 11027
subst 11016 11017 8993 11024 11028
subst 11015 10828 8993 11029 10836
intro 11030
gen 11031
mp 11003 11014 11032
gen 11033
mp 67 11000 11034
intro 11035
* 6 193
+ 10786 193
= 11037 11038
imp 61 11039
all 11040
+ 10792 0
= 9113 11042
ind 61
= 9117 1
+ 10798 0
= 1 11046
add0 10792
law 11048
refl 11042
law 11050
subst 11047 11042 10792 11049 11051
subst 8967 10792 11042 11052 10806
subst 11045 0 11042 11053 9121
mp 11043 11044 11054
* 168 6
= 11056 1
+ 7660 168
= 11058 1
+ 60 6
+ 69 5
+ 11061 168
= 11062 1
+ 60 5
s 11064
+ 11061 17
s 11066
= 11067 1
+ 10828 1
s 11069
+ 10830 5
s 11071
= 11072 1
+ 10828 193
+ 10830 6
= 11075 9988
refl 11074
law 11077
subst 11076 10828 10786 10839 11078
= 1 11075
addS 10828 1
law 11081
subst 11080 11074 11070 11082 11078
subst 11073 11074 11038 11079 11083
= 11067 193
+ 11061 1
+ 10844 5
= 11086 11087
+ 445 1
+ 10955 5
= 11089 11090
all 11091
spec 29 59 871
spec 11092 1 11093
spec 11088 5 11094
refl 11065
law 11096
subst 11085 11064 11069 11095 11097
subst 11068 11070 11038 11084 11098
addS 60 5
law 11100
subst 11063 11065 11038 11099 11101
= 11058 9992
subst 11103 58 60 871 9244
subst 11059 11060 11038 11102 11104
mulS 6 1
law 11106
subst 11057 9242 11038 11105 11107
intro 11108
gen 11109
mp 11041 11055 11110
gen 11111
mp 63 11036 11112
intro 11113
* 51 193
= 11115 193
imp 56 11116
all 11117
* 51 0
= 11119 0
ind 56
mul0 51
law 11122
mp 11120 11121 11123
* 51 6
= 11125 1
+ 55 51
+ 5253 51
= 11128 1
+ 55 0
s 11130
+ 5253 0
s 11132
= 11133 1
s 55
s 5253
= 11136 193
refl 11135
law 11138
subst 11137 55 1 871 11139
= 11133 193
add0 55
law 11142
refl 11131
law 11144
subst 11141 11130 55 11143 11145
subst 11134 11135 193 11140 11146
addS 55 0
law 11148
subst 11129 11131 193 11147 11149
mulS 51 1
law 11151
subst 11126 11127 193 11150 11152
intro 11153
gen 11154
mp 11118 11124 11155
mp 57 11114 11156
intro 11157
= 4778 1
+ 10792 1
+ 10798 5
= 11161 1
= 11161 13
refl 11160
law 11164
subst 11163 10792 0 10803 11165
subst 11162 2 1 10772 11166
mulS 1 0
law 11168
subst 11159 11160 1 11167 11169
gen 11170
mp 54 11158 11171
intro 11172
* 0 193
= 11174 0
imp 49 11175
all 11176
* 0 0
= 11178 0
ind 49
mul0 0
law 11181
mp 11179 11180 11182
* 0 6
= 11184 1
+ 48 0
+ 11007 0
= 11187 1
add0 48
law 11189
subst 11188 48 0 871 11190
mulS 0 1
law 11192
subst 11185 11186 0 11191 11193
intro 11194
gen 11195
mp 11177 11183 11196
mp 50 11173 11197
intro 11198
= 113 25
imp 11200 3519
= 128 8
= 127 5
imp 11202 11203
all 11204
spec 40 17 871
spec 11205 5 11206
spec 11201 1 11207
= 135 1
= 10048 1
spec 14 5 7433
subst 11210 13 8 11211 871
subst 11209 42 8 11212 10084
mp 36 11208 11213
intro 11214
gen 11215
gen 11216
gen 11217
mp 47 11199 11218
intro 11219
+ 17 193
= 11221 9986
imp 11222 37
imp 38 11223
all 11224
= 7405 7437
imp 11226 104
ind 38
subst 10752 7437 1 7441 871
subst 1216 7405 1 11229 10005
intro 11230
mp 11227 11228 11231
= 10043 9
inj 25 8
law 11234
+ 112 6
= 11236 1
subst 11237 9986 9 10989 871
= 1 11236
addS 17 1
law 11240
refl 11221
law 11242
subst 11239 11221 10043 11241 11243
subst 10046 11221 9 11238 11244
mp 11233 11235 11245
mp 36 871 11246
intro 11247
intro 11248
gen 11249
mp 11225 11232 11250
gen 11251
gen 11252
mp 41 11220 11253
intro 11254
+ 112 18
= 11256 1
+ 843 5
= 11258 1
+ 4736 1
+ 17 112
+ 11261 1
= 11262 5490
spec 4684 17 4685
spec 11263 1 11264
= 11258 13
spec 2387 5 2388
refl 19
law 11268
subst 11266 18 4736 11267 11269
subst 11259 11260 31 11265 11270
= 1 11258
+ 843 1
= 11273 5489
spec 5514 5 5515
spec 11274 1 11275
subst 11272 19 20 11276 11269
subst 11257 19 31 11271 11277
gen 11278
gen 11279
gen 11280
mp 35 11255 11281
intro 11282
+ 17 13
+ 135 17
= 1 11285
spec 5514 1 5515
spec 4683 5 11287
refl 26
law 11289
subst 11286 26 11284 11288 11290
= 11256 113
refl 20
law 11293
subst 11292 8 13 4994 11294
subst 11257 11284 26 11291 11295
subst 11259 20 26 11296 11276
gen 11297
gen 11298
gen 11299
mp 30 11283 11300
intro 11301
+ 18 193
+ 17 9986
= 11303 11304
imp 21 11305
all 11306
+ 8 0
+ 5 7437
= 11308 11309
ind 21
+ 18 0
= 11312 1
= 18 25
= 1 7405
refl 7437
law 11316
subst 11315 7437 1 7441 11317
subst 11314 1 7437 11318 1308
add0 8
law 11320
subst 11313 8 11309 11319 11321
mp 11310 11311 11322
+ 843 6
= 11324 1
s 19
s 11258
= 11327 1
s 20
s 11256
= 11330 1
+ 17 9
+ 112 1416
= 11333 113
= 1 10000
subst 11335 9986 9 10989 10016
refl 11332
law 11337
subst 11334 9 9986 11336 11338
= 1 11333
addS 17 8
law 11341
subst 11340 11332 11329 11342 11338
subst 11331 11332 11304 11339 11343
= 11327 193
refl 11326
law 11346
subst 11345 19 20 871 11347
subst 11328 11329 11304 11344 11348
addS 18 1
law 11350
subst 11325 11326 11304 11349 11351
intro 11352
gen 11353
mp 11307 11323 11354
gen 11355
gen 11356
mp 24 11302 11357
intro 11358
= 9986 7375
imp 14 11360
all 11361
= 7437 2
ind 14
= 1 1080
subst 11365 2 1 10772 1173
subst 10750 1 2 11366 7441
mp 11363 11364 11367
= 1416 1
s 13
= 1 7378
spec 11 1 871
spec 10 5 11372
subst 11371 7375 11370 11373 7453
subst 1417 8 13 871 1558
subst 11369 11370 7375 11374 11375
subst 10001 9 7375 11376 10989
intro 11377
gen 11378
mp 11362 11368 11379
gen 11380
mp 16 11359 11381
intro 11382
+ 6 193
s 9986
= 11384 11385
imp 10 11386
all 11387
+ 193 0
= 11389 7438
ind 10
+ 6 0
= 11392 1
subst 9937 1 7437 11318 9962
add0 193
law 11395
subst 11393 193 7438 11394 11396
mp 11390 11391 11397
+ 168 6
= 11399 1
s 7
s 7381
= 11402 1
s 9
s 1416
= 11405 193
refl 11404
law 11407
subst 11406 9 9986 11336 11408
= 11402 193
refl 11401
law 11411
subst 11410 7 9 871 11412
subst 11403 11404 11385 11409 11413
addS 6 1
law 11415
subst 11400 11401 11385 11414 11416
intro 11417
gen 11418
mp 11388 11398 11419
gen 11420
mp 12 11383 11421
intro 11422
+ 0 193
= 11424 193
imp 3 11425
all 11426
= 1082 0
ind 3
mp 11428 11429 1084
+ 0 6
= 11431 1
s 2
s 1080
= 11434 193
refl 11433
law 11436
subst 11435 2 1 871 11437
addS 0 1
law 11439
subst 11432 11433 193 11438 11440
intro 11441
gen 11442
mp 11427 11430 11443
mp 4 11423 11444"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ n0)) → False)) → False) → ((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False)) → ((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ n0)) → False)) → False)) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n7) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → ((n10 + n11) = (Nat.succ (n8 + n9))))))))))))) → ((n5 + n6) = n4))))))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ n0))) → (∃ n2 : Nat, ((n1 + n2) = n0))) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ n0))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n7) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)))) → ((n10 + n11) = (Nat.succ (n8 + n9))))))))))))) → ((n5 + n6) = n4))))))))))))))) :=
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
